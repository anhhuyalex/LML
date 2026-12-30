/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.SpinIndependence
import LeanMachineLearning.ForMathlib.Topology.ContinuousMap.SumProdApproximation
import LeanMachineLearning.ForMathlib.Algebra.MvPolynomial.LinearSubstitutionLipschitz
import LeanMachineLearning.ForMathlib.Data.Finset.SumBound
import LeanMachineLearning.ForMathlib.Topology.ContinuousMap.MvPolynomialApproximation
import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.GibbsSiteDensity

/-!
# Theorem 6.7.8: asymptotic independence of finitely many spins

The reductions of the proof of Theorem 6.7.8 (source lines 15463-15540), in the version averaged
over the sites: a continuous `V` is approximated by a polynomial on a cube (Weierstrass,
`ContinuousMap.exists_mvPolynomial_abs_sub_lt`); the bounded continuous observables `U_j` are
approximated by finite sums of products of smooth compactly supported functions with an error
`η + m ∑_s exp |x_s|` (`ContinuousMap.exists_sum_prod_contDiff_abs_sub_le_add_exp`), which is
controlled by Lemma 6.7.3 (`exists_integral_integral_exp_abs_le`); the polynomial of the sums is
again a polynomial of the products (`MvPolynomial.exists_eval_comp_linear`), to which the core
estimate applies (`exists_abs_coupledAverage_sub_decoupledAverage_sum_prod_le`).
`exists_abs_coupledAverage_sub_decoupledAverage_le` is the conclusion (6.193).
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory Real Function
open scoped NNReal

universe u1 v

namespace SpinGlasses

/-- **Carathéodory form of joint measurability.** A term `θ t s` that is measurable in the parameter
`t` and `A`-Lipschitz (6.173) in the clause spins `s` is jointly measurable. -/
theorem measurable_uncurry_of_abs_sub_le {T : Type*} [MeasurableSpace T] {p : ℕ}
    {θ : T → (Fin p → ℝ) → ℝ} {A : ℝ≥0}
    (hθm : ∀ s, Measurable fun t => θ t s)
    (hA : ∀ t (s s' : Fin p → ℝ), |θ t s - θ t s'| ≤ A * ∑ j, dist (s j) (s' j)) :
    Measurable (Function.uncurry θ) :=
  (measurable_uncurry_of_continuous_of_measurable (u := fun (s : Fin p → ℝ) (t : T) => θ t s)
    (fun t => continuous_of_abs_sub_le_mul_sum_dist (hA t)) hθm).comp measurable_swap

section Main

variable {J : Type*} {S : Type*} [Fintype J] [Fintype S] [DecidableEq S] {T : Type v}
  [MeasurableSpace T]

open scoped ContDiff in
omit [Fintype J] in
/-- **Theorem 6.7.8 (6.193) for a polynomial `V` and sums of products.** If every observable is a
finite sum `∑ a, c j a * ∏ s, g a s (x s)` with smooth compactly supported `g a s`, and `V` is a
polynomial, then the coupled and the decoupled average differ by at most `ε` as soon as `N` is
large, uniformly in the rates with `lam binom(N - 1, p - 1) ≤ γ₀`. -/
theorem exists_abs_coupledAverage_sub_decoupledAverage_sum_prod_le [Finite J] {p : ℕ} (hp : 1 ≤ p)
    {θ : T → (Fin p → ℝ) → ℝ} {A : ℝ≥0} (hθm : Measurable (Function.uncurry θ))
    (hθc : ∀ t, ConcaveOn ℝ Set.univ (θ t))
    (hA : ∀ t (s s' : Fin p → ℝ), |θ t s - θ t s'| ≤ A * ∑ j, dist (s j) (s' j))
    (hθ0 : ∀ t s, θ t s ≤ 0) (ν : Measure T) [IsProbabilityMeasure ν]
    (hM : Integrable (fun t => θ t 0 ^ 2) ν) {w : ℝ≥0} (hw : w ≠ 0) {K : Type*} [Fintype K]
    (c : J → K → ℝ) {g : K → S → ℝ → ℝ} (hg : ∀ a s, ContDiff ℝ ∞ (g a s))
    (hgc : ∀ a s, HasCompactSupport (g a s)) (Q : MvPolynomial J ℝ) {γ₀ : ℝ} (hγ₀ : 0 ≤ γ₀) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ (ι : Type u1) [Fintype ι] [LinearOrder ι], N₀ ≤ Fintype.card ι →
      0 < Fintype.card ι →
      ∀ lam : ℝ≥0, (lam : ℝ) * ((Fintype.card ι - 1).choose (p - 1) : ℝ) ≤ γ₀ →
      |coupledAverage p θ w (dilutedDisorder ι p ν lam)
          (fun j (x : S → ℝ) => ∑ a, c j a * ∏ s, g a s (x s)) (fun y => MvPolynomial.eval y Q) -
        decoupledAverage p θ w (dilutedDisorder ι p ν lam)
          (fun j (x : S → ℝ) => ∑ a, c j a * ∏ s, g a s (x s))
          (fun y => MvPolynomial.eval y Q)| ≤ ε := by
  cases nonempty_fintype J
  -- one bound for the factors and their first two derivatives
  choose Dg hDg0 hDg1 hDg2 hDg3 using fun (a : K) (s : S) =>
    exists_abs_le_of_contDiff_hasCompactSupport (hg a s) (hgc a s)
  have hDle (a : K) (s : S) : Dg a s ≤ ∑ a, ∑ s, Dg a s :=
    (single_le_sum (f := fun s' => Dg a s') (fun s' _ => hDg0 a s') (mem_univ s)).trans
      (single_le_sum (f := fun a' => ∑ s', Dg a' s')
        (fun a' _ => sum_nonneg fun s' _ => hDg0 a' s') (mem_univ a))
  obtain ⟨Q', hQ'⟩ := MvPolynomial.exists_eval_comp_linear Q c
  obtain ⟨K', -, hK'⟩ := exists_abs_coupledAverage_sub_decoupledAverage_eval_le hp hθm hθc hA hθ0
    ν hM hw (f := g) (fun a s => (hg a s).of_le (by norm_cast))
    (fun a s x => (hDg1 a s x).trans (hDle a s)) (fun a s x => (hDg2 a s x).trans (hDle a s))
    (fun a s x => (hDg3 a s x).trans (hDle a s)) hγ₀ Q'
  have hlim : Filter.Tendsto (fun N : ℕ => K' / √(√(N : ℝ))) Filter.atTop (nhds 0) :=
    (tendsto_sqrt_atTop.comp
      (tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)).const_div_atTop K'
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.1 (hlim.eventually_le_const hε)
  refine ⟨N₀, fun ι _ _ hNι hN lam hlam => ?_⟩
  have hUm (a : K) : Measurable fun x : S → ℝ => ∏ s, g a s (x s) :=
    Finset.measurable_prod _ fun s _ => (hg a s).continuous.measurable.comp (measurable_pi_apply s)
  have hUb (a : K) (x : S → ℝ) : |∏ s, g a s (x s)| ≤ (∑ a, ∑ s, Dg a s) ^ Fintype.card S :=
    Finset.univ.abs_prod_le_pow_card fun s _ => (hDg1 a s _).trans (hDle a s)
  rw [coupledAverage_sum_eq _ hUm hUb, decoupledAverage_sum_eq _ hUm hUb]
  simp only [← hQ']
  exact (hK' ι hN lam hlam).trans (hN₀ _ hNι)

omit [Fintype J] in
/-- **Theorem 6.7.8 (6.193), averaged over the sites.** Let `θ` be concave and non positive,
`A`-Lipschitz (6.173) and measurable in the parameter, with `E θ(0)² < ∞` (6.178), `p ≥ 1`,
`lam binom(N - 1, p - 1) ≤ γ₀` (for `γ₀ < 0` there is no `lam`), `U j`
continuous bounded observables of `|S|` spins and `V` continuous. Then the quenched average
`N^{-|S|} ∑_i E V (⟨U j (σ_{i_s})⟩)` and the decoupled one (independent disorders, i.e. i.i.d.
random densities of the sites) differ by at most `ε` as soon as `N` is large, uniformly in
the sites. -/
theorem exists_abs_coupledAverage_sub_decoupledAverage_le [Finite J] {p : ℕ} (hp : 1 ≤ p)
    {θ : T → (Fin p → ℝ) → ℝ} {A : ℝ≥0} (hθm₀ : ∀ s, Measurable fun t => θ t s)
    (hθc : ∀ t, ConcaveOn ℝ Set.univ (θ t))
    (hA : ∀ t (s s' : Fin p → ℝ), |θ t s - θ t s'| ≤ A * ∑ j, dist (s j) (s' j))
    (hθ0 : ∀ t s, θ t s ≤ 0) (ν : Measure T) [IsProbabilityMeasure ν]
    (hM : Integrable (fun t => θ t 0 ^ 2) ν) {w : ℝ≥0} (hw : w ≠ 0)
    {U : J → (S → ℝ) → ℝ} (hUc : ∀ j, Continuous (U j)) {C : ℝ} (hUb : ∀ j x, |U j x| ≤ C)
    {V : (J → ℝ) → ℝ} (hV : Continuous V) {γ₀ : ℝ} {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ (ι : Type u1) [Fintype ι] [LinearOrder ι], N₀ ≤ Fintype.card ι →
      ∀ lam : ℝ≥0, (lam : ℝ) * ((Fintype.card ι - 1).choose (p - 1) : ℝ) ≤ γ₀ →
      |coupledAverage p θ w (dilutedDisorder ι p ν lam) U V -
        decoupledAverage p θ w (dilutedDisorder ι p ν lam) U V| ≤ ε := by
  rcases lt_or_ge γ₀ 0 with hneg | hγ₀
  · exact ⟨0, fun ι _ _ _ lam hlam => absurd (hlam.trans_lt hneg) (not_lt.2 (by positivity))⟩
  have hθm := measurable_uncurry_of_abs_sub_le hθm₀ hA
  cases nonempty_fintype J
  -- Weierstrass approximation of `V` by a polynomial on the cube
  obtain ⟨PV, hPV⟩ := ContinuousMap.exists_mvPolynomial_abs_sub_lt hV
    (K := Set.pi Set.univ fun _ : J => Set.Icc (-(|C| + 1)) (|C| + 1))
    (isCompact_univ_pi fun _ => isCompact_Icc) (ε := ε / 8) (by positivity)
  obtain ⟨L, hL0, hLip⟩ := MvPolynomial.exists_norm_eval_sub_eval_le PV
    (by positivity : 0 ≤ |C| + 1)
  obtain ⟨Kt, hKt0, hKt⟩ := exists_integral_integral_exp_abs_le (θ := θ) (A := A) hw γ₀
  -- the accuracy `q` of the approximation of the observables by sums of products
  obtain ⟨q, hq0, hq1, hq⟩ : ∃ q : ℝ, 0 < q ∧ q ≤ 1 ∧
      L * (Fintype.card J * (q + q * (Fintype.card S * Kt))) ≤ ε / 8 := by
    obtain ⟨q, hq0, hq⟩ := exists_pos_mul_lt (show 0 < ε / 8 by positivity)
      (L * (Fintype.card J * (1 + Fintype.card S * Kt)))
    refine ⟨min 1 q, lt_min one_pos hq0, min_le_left _ _, le_trans ?_ hq.le⟩
    calc _ = L * (Fintype.card J * (1 + Fintype.card S * Kt)) * min 1 q := by ring
      _ ≤ _ := by gcongr; exact min_le_right _ _
  obtain ⟨A', _, c, g, hg, hgc, hŨb, hpt⟩ :=
    ContinuousMap.exists_sum_prod_contDiff_abs_sub_le_add_exp hUc (abs_nonneg C)
      (fun j x => (hUb j x).trans (le_abs_self C)) hq0 hq0
  obtain ⟨N₀, hN₀⟩ := exists_abs_coupledAverage_sub_decoupledAverage_sum_prod_le hp hθm hθc hA hθ0
    ν hM hw c hg hgc PV hγ₀ (ε := ε / 4) (by positivity)
  refine ⟨N₀ + 1, fun ι _ _ hNι lam hlam => ?_⟩
  have hN : 0 < Fintype.card ι := by omega
  have hT := hKt ι hθm hA hθ0 ν lam hlam
  have hŨm (j : J) : Measurable fun x : S → ℝ => ∑ a, c j a * ∏ s, g a s (x s) :=
    Finset.measurable_sum _ fun a _ => measurable_const.mul (Finset.measurable_prod _ fun s _ =>
      (hg a s).continuous.measurable.comp (measurable_pi_apply s))
  have hŨb' (j : J) (x : S → ℝ) := (hŨb j x).trans (add_le_add_right hq1 _)
  have hUb₁ (j : J) (x : S → ℝ) : |U j x| ≤ |C| + 1 := by linarith [hUb j x, le_abs_self C]
  have hVc := MvPolynomial.continuous_eval PV
  have hUm (j : J) := (hUc j).measurable
  have hbox (a : J → ℝ) (ha : ∀ j, |a j| ≤ |C| + 1) : |V a - MvPolynomial.eval a PV| ≤ ε / 8 :=
    (abs_sub_comm _ _).trans_le (hPV a fun j _ => abs_le.1 (ha j)).le
  -- replace `V` by the polynomial, then the observables by sums of products
  have t1 := abs_le.1 (abs_coupledAverage_sub_le (w := w) hθm hθ0 hN (dilutedDisorder ι p ν lam)
    hUm hUb₁ hV hVc hbox)
  have t2 := abs_le.1 ((abs_coupledAverage_sub_coupledAverage_le (w := w) hθm hθ0 hN
    (dilutedDisorder ι p ν lam) hUm hŨm hUb₁ hŨb' hVc.measurable hL0
    hLip (fun ω i => (hT i).1 ω) (fun i => (hT i).2.1) (fun i => (hT i).2.2) hq0.le hpt).trans hq)
  have t3 := abs_le.1 (hN₀ ι (by omega) hN lam hlam)
  have t4 := abs_le.1 ((abs_decoupledAverage_sub_decoupledAverage_le (w := w) hθm hθ0 hN
    (dilutedDisorder ι p ν lam) hUm hŨm hUb₁ hŨb' hVc.measurable hL0
    hLip (fun ω i => (hT i).1 ω) (fun i => (hT i).2.1) (fun i => (hT i).2.2) hq0.le hpt).trans hq)
  have t5 := abs_le.1 (abs_decoupledAverage_sub_le (w := w) hθm hθ0 hN (dilutedDisorder ι p ν lam)
    hUm hUb₁ hV hVc hbox)
  exact abs_le.2 ⟨by linarith [t1.1, t2.1, t3.1, t4.2, t5.2],
    by linarith [t1.2, t2.2, t3.2, t4.1, t5.1]⟩

end Main

end SpinGlasses
