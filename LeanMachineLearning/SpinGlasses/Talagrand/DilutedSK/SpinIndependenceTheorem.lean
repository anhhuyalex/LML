/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.SpinIndependence
public import LeanMachineLearning.ForMathlib.Topology.ContinuousMap.SumProdApproximation
public import LeanMachineLearning.ForMathlib.Algebra.MvPolynomial.LinearSubstitutionLipschitz

/-!
# Theorem 6.7.8: asymptotic independence of finitely many spins

The reductions of the proof of Theorem 6.7.8 (source lines 15463-15540), in the version averaged
over the sites: a continuous `V` is approximated by a polynomial on a cube (Weierstrass,
`ContinuousMap.exists_mvPolynomial_abs_sub_lt`); the bounded continuous observables `U_j` are
truncated by a product of smooth cut-offs, which costs `C ∑_s exp (|x_s| - R)` and is controlled by
Lemma 6.7.3 (`exists_integral_integral_exp_abs_le`), and approximated by finite sums of products of
smooth compactly supported functions
(`ContinuousMap.exists_sum_prod_contDiff_hasCompactSupport_abs_sub_le`);
the polynomial of the sums is again a polynomial of the products
(`MvPolynomial.exists_eval_comp_linear`), to which the core estimate
(`exists_abs_coupledAverage_sub_decoupledAverage_eval_le`) applies.
`exists_abs_coupledAverage_sub_decoupledAverage_le` is the conclusion (6.193).
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory Real Function
open scoped NNReal

universe u1 v

namespace SpinGlasses

/-- For `A₀ ≥ 0` and `θ > 0` there is `R ≥ 0` with `A₀ exp (-(R + 1)) ≤ θ`. -/
theorem exists_mul_exp_neg_le {A₀ θ : ℝ} (hA₀ : 0 ≤ A₀) (hθ : 0 < θ) :
    ∃ R : ℝ, 0 ≤ R ∧ A₀ * exp (-(R + 1)) ≤ θ := by
  refine ⟨A₀ / θ, by positivity, ?_⟩
  rw [exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos _)]
  have h := add_one_le_exp (A₀ / θ + 1)
  have h2 : A₀ ≤ θ * (A₀ / θ + 1 + 1) := by
    rw [mul_add, mul_add, mul_div_cancel₀ _ hθ.ne']
    linarith
  calc A₀ ≤ θ * (A₀ / θ + 1 + 1) := h2
    _ ≤ θ * exp (A₀ / θ + 1) := mul_le_mul_of_nonneg_left h hθ.le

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
  · exact ⟨0, fun ι _ _ _ lam hlam => absurd (hlam.trans_lt hneg)
      (not_lt.2 (mul_nonneg lam.2 (Nat.cast_nonneg _)))⟩
  have hθm := measurable_uncurry_of_abs_sub_le hθm₀ hA
  cases nonempty_fintype J
  set C₁ : ℝ := |C| + 2 with hC₁
  have hC₁0 : 0 ≤ C₁ := by positivity
  -- Weierstrass approximation of `V` by a polynomial on the cube
  obtain ⟨PV, hPV⟩ := ContinuousMap.exists_mvPolynomial_abs_sub_lt hV
    (K := Set.pi Set.univ fun _ : J => Set.Icc (-C₁) C₁)
    (isCompact_univ_pi fun _ => isCompact_Icc) (ε := ε / 8) (by positivity)
  obtain ⟨L, hL0, hLip⟩ := MvPolynomial.exists_abs_eval_sub_eval_le PV hC₁0
  obtain ⟨Kt, hKt0, hKt⟩ := exists_integral_integral_exp_abs_le (θ := θ) (A := A) hw γ₀
  have hCa : 0 ≤ |C| := abs_nonneg C
  set cJ : ℝ := (Fintype.card J : ℝ) with hcJ
  set cS : ℝ := (Fintype.card S : ℝ) with hcS
  -- the accuracy `η` of the approximation and the cut-off radius `R`
  set η : ℝ := min 1 (ε / (16 * (L * cJ + 1))) with hη
  have hη0 : 0 < η := lt_min one_pos (by positivity)
  have hη1 : η ≤ 1 := min_le_left _ _
  have hLη : L * (cJ * η) ≤ ε / 16 := by
    have h1 : η ≤ ε / (16 * (L * cJ + 1)) := min_le_right _ _
    have h2 : 0 ≤ L * cJ := by positivity
    calc L * (cJ * η) = (L * cJ) * η := by ring
      _ ≤ (L * cJ) * (ε / (16 * (L * cJ + 1))) := mul_le_mul_of_nonneg_left h1 h2
      _ ≤ ε / 16 := by
          rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
          nlinarith [hε]
  obtain ⟨R, hR0, hR⟩ := exists_mul_exp_neg_le (A₀ := L * (cJ * (|C| * (cS * Kt))))
    (θ := ε / 16) (by positivity) (by positivity)
  set m : ℝ := |C| * exp (-(R + 1)) with hm
  have hm0 : 0 ≤ m := by positivity
  have hLm : L * (cJ * (m * (cS * Kt))) ≤ ε / 16 := by
    calc L * (cJ * (m * (cS * Kt))) = L * (cJ * (|C| * (cS * Kt))) * exp (-(R + 1)) := by
          rw [hm]; ring
      _ ≤ ε / 16 := hR
  -- the truncated observables and their approximation by sums of products
  set Ucut : J → (S → ℝ) → ℝ := fun j x => U j x * ∏ s, ContinuousMap.cutoff R (x s) with hUcut
  have hcont : ∀ s, Continuous fun x : S → ℝ => ContinuousMap.cutoff R (x s) := fun s =>
    (ContinuousMap.cutoff R).continuous.comp (continuous_apply s)
  have hUcutc : ∀ j, Continuous (Ucut j) := fun j =>
    (hUc j).mul (continuous_finsetProd _ fun s _ => hcont s)
  have hUcutv : ∀ j (x : S → ℝ), (∃ s, |R| + 2 ≤ |x s|) → Ucut j x = 0 := fun j x ⟨s, hs⟩ => by
    have : ContinuousMap.cutoff R (x s) = 0 := by
      apply (ContinuousMap.cutoff R).zero_of_le_dist
      simpa [Real.dist_eq, ContinuousMap.cutoff_rOut] using hs
    simp only [hUcut]
    rw [Finset.prod_eq_zero (Finset.mem_univ s) this, mul_zero]
  obtain ⟨A', _, c, g, hg, hgc, happ⟩ :=
    ContinuousMap.exists_sum_prod_contDiff_hasCompactSupport_abs_sub_le hUcutc hUcutv hη0
  set Ũ : J → (S → ℝ) → ℝ := fun j x => ∑ a, c j a * ∏ s, g a s (x s) with hŨ
  set U' : A' → (S → ℝ) → ℝ := fun a x => ∏ s, g a s (x s) with hU'
  have hgm : ∀ a s, Measurable (g a s) := fun a s => (hg a s).continuous.measurable
  have hU'm : ∀ a, Measurable (U' a) := fun a =>
    Finset.measurable_prod _ fun s _ => (hgm a s).comp (measurable_pi_apply s)
  have hŨm : ∀ j, Measurable (Ũ j) := fun j =>
    Finset.measurable_sum _ fun a _ => measurable_const.mul (hU'm a)
  have hUm : ∀ j, Measurable (U j) := fun j => (hUc j).measurable
  have hUcutb : ∀ j x, |Ucut j x| ≤ |C| := fun j x => by
    have hχ0 : ∀ t, 0 ≤ ContinuousMap.cutoff R t := fun t => (ContinuousMap.cutoff R).nonneg
    have hχ1 : ∀ t, ContinuousMap.cutoff R t ≤ 1 := fun t => (ContinuousMap.cutoff R).le_one
    have hp0 : 0 ≤ ∏ s, ContinuousMap.cutoff R (x s) := Finset.prod_nonneg fun s _ => hχ0 _
    have hp1 : ∏ s, ContinuousMap.cutoff R (x s) ≤ 1 :=
      Finset.prod_le_one₀ (fun s _ => hχ0 _) fun s _ => hχ1 _
    simp only [hUcut]
    rw [abs_mul, abs_of_nonneg hp0]
    calc |U j x| * ∏ s, ContinuousMap.cutoff R (x s) ≤ |U j x| * 1 :=
          mul_le_mul_of_nonneg_left hp1 (abs_nonneg _)
      _ ≤ |C| := by rw [mul_one]; exact (hUb j x).trans (le_abs_self C)
  have hŨb : ∀ j x, |Ũ j x| ≤ C₁ := fun j x => by
    have h1 := happ j x
    have h2 := abs_sub_abs_le_abs_sub (Ũ j x) (Ucut j x)
    rw [abs_sub_comm] at h2
    linarith [hUcutb j x]
  have hUb₁ : ∀ j x, |U j x| ≤ C₁ := fun j x => by linarith [hUb j x, le_abs_self C]
  have hpt : ∀ j (x : S → ℝ), |U j x - Ũ j x| ≤ η + m * ∑ s, exp |x s| := fun j x => by
    have h1 := abs_sub_mul_prod_cutoff_le (U := U j) hCa (fun y => (hUb j y).trans (le_abs_self C))
      R x
    have h2 := happ j x
    have h3 : |C| * ∑ s, exp (|x s| - (|R| + 1)) = m * ∑ s, exp |x s| := by
      rw [hm, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [sub_eq_add_neg, exp_add, abs_of_nonneg hR0]
      ring
    calc |U j x - Ũ j x| = |(U j x - Ucut j x) + (Ucut j x - Ũ j x)| := by ring_nf
      _ ≤ |U j x - Ucut j x| + |Ucut j x - Ũ j x| := abs_add_le _ _
      _ ≤ η + m * ∑ s, exp |x s| := by
          rw [abs_of_nonneg hR0] at h1 h3
          linarith
  -- bounds on the one-variable factors
  choose Dg hDg0 hDg1 hDg2 hDg3 using fun (a : A') (s : S) =>
    exists_abs_le_of_contDiff_hasCompactSupport (hg a s) (hgc a s)
  set D : ℝ := ∑ a, ∑ s, Dg a s with hD
  have hDle : ∀ a s, Dg a s ≤ D := fun a s => by
    calc Dg a s ≤ ∑ s', Dg a s' :=
          Finset.single_le_sum (f := fun s' => Dg a s') (fun s' _ => hDg0 a s') (Finset.mem_univ s)
      _ ≤ D := Finset.single_le_sum (f := fun a' => ∑ s', Dg a' s')
          (fun a' _ => Finset.sum_nonneg fun s' _ => hDg0 a' s') (Finset.mem_univ a)
  have hU'b : ∀ a x, |U' a x| ≤ D ^ Fintype.card S := fun a x =>
    abs_prod_le_pow_card_of_abs_le (f := g a) (fun s y => (hDg1 a s y).trans (hDle a s)) x
  obtain ⟨P', hP'⟩ := MvPolynomial.exists_eval_comp_linear PV c
  obtain ⟨K', hK'0, hK'⟩ := exists_abs_coupledAverage_sub_decoupledAverage_eval_le hp hθm hθc hA hθ0
    ν hM hw (f := g) (D := D) (fun a s => (hg a s).of_le (by norm_cast))
    (fun a s x => (hDg1 a s x).trans (hDle a s)) (fun a s x => (hDg2 a s x).trans (hDle a s))
    (fun a s x => (hDg3 a s x).trans (hDle a s)) hγ₀ P'
  refine ⟨⌈(4 * K' / ε) ^ 4⌉₊ + 1, fun ι _ _ hNι lam hlam => ?_⟩
  have hN : 0 < Fintype.card ι := by omega
  have hNr : (0 : ℝ) < Fintype.card ι := by exact_mod_cast hN
  have hT := fun i : ι => hKt ι hθm hA hθ0 ν lam hlam i
  have hGp : ∀ ω : {I : Finset ι // I.card = p} → ℕ × (ℕ → T),
      IsProbabilityMeasure (dilutedGibbs p θ w ω) := fun ω =>
    isProbabilityMeasure_dilutedGibbs hθm hθ0 ω
  set P := dilutedDisorder ι p ν lam with hP
  set V₀ : (J → ℝ) → ℝ := fun a => MvPolynomial.eval a PV with hV₀
  have hV₀c : Continuous V₀ := MvPolynomial.continuous_eval PV
  have hbox : ∀ a : J → ℝ, (∀ j, |a j| ≤ C₁) → |V a - V₀ a| ≤ ε / 8 := fun a ha => by
    have := hPV a (fun j _ => abs_le.1 (ha j))
    rw [abs_sub_comm]
    exact this.le
  have hstab : L * (cJ * (η + m * (cS * Kt))) ≤ ε / 8 := by
    have : L * (cJ * (η + m * (cS * Kt))) = L * (cJ * η) + L * (cJ * (m * (cS * Kt))) := by ring
    linarith
  have t1 := abs_coupledAverage_sub_le (w := w) hθm hθ0 hN P hUm hUb₁ hV hV₀c (δ := ε / 8) hbox
  have t5 := abs_decoupledAverage_sub_le (w := w) hθm hθ0 hN P hUm hUb₁ hV hV₀c (δ := ε / 8) hbox
  have hV₀m : Measurable V₀ := hV₀c.measurable
  have hLip' : ∀ a b : J → ℝ, (∀ j, |a j| ≤ C₁) → (∀ j, |b j| ≤ C₁) →
      |V₀ a - V₀ b| ≤ L * ∑ j, |a j - b j| := hLip
  have t2 := abs_coupledAverage_sub_coupledAverage_le (w := w) hθm hθ0 hN P hUm hŨm hC₁0 hUb₁ hŨb
    hV₀m hL0 hLip' (fun ω i => (hT i).1 ω) (fun i => (hT i).2.1) (Kt := Kt)
    (fun i => (hT i).2.2) hm0 hpt
  have t4 := abs_decoupledAverage_sub_decoupledAverage_le (w := w) hθm hθ0 hN P hUm hŨm hC₁0 hUb₁
    hŨb hV₀m hL0 hLip' (fun ω i => (hT i).1 ω) (fun i => (hT i).2.1) (Kt := Kt)
    (fun i => (hT i).2.2) hm0 hpt
  have e1 : coupledAverage p θ w P Ũ V₀ =
      coupledAverage p θ w P U' (fun y => MvPolynomial.eval y P') := by
    rw [show Ũ = fun j x => ∑ k, c j k * U' k x from rfl,
      coupledAverage_sum_eq P hU'm hU'b c V₀]
    congr 1
    funext y
    exact (hP' y).symm
  have e2 : decoupledAverage p θ w P Ũ V₀ =
      decoupledAverage p θ w P U' (fun y => MvPolynomial.eval y P') := by
    rw [show Ũ = fun j x => ∑ k, c j k * U' k x from rfl,
      decoupledAverage_sum_eq P hU'm hU'b c V₀]
    congr 1
    funext y
    exact (hP' y).symm
  have hcore := hK' ι hN lam hlam
  have hKN : K' / √(√(Fintype.card ι : ℝ)) ≤ ε / 4 := by
    have hN4 : (4 * K' / ε) ^ 4 ≤ (Fintype.card ι : ℝ) := by
      have := Nat.le_ceil ((4 * K' / ε) ^ 4)
      have h2 : ((⌈(4 * K' / ε) ^ 4⌉₊ : ℕ) : ℝ) ≤ (Fintype.card ι : ℝ) := by
        exact_mod_cast (by omega : ⌈(4 * K' / ε) ^ 4⌉₊ ≤ Fintype.card ι)
      linarith
    have hsq : 4 * K' / ε ≤ √(√(Fintype.card ι : ℝ)) := by
      have h0 : 0 ≤ 4 * K' / ε := by positivity
      have h1 : (4 * K' / ε) ^ 2 ≤ √(Fintype.card ι : ℝ) := by
        refine Real.le_sqrt_of_sq_le ?_
        calc ((4 * K' / ε) ^ 2) ^ 2 = (4 * K' / ε) ^ 4 := by ring
          _ ≤ _ := hN4
      exact Real.le_sqrt_of_sq_le h1
    have hs0 : 0 < √(√(Fintype.card ι : ℝ)) := by positivity
    rw [div_le_iff₀ hs0]
    have : K' ≤ ε / 4 * (4 * K' / ε) := le_of_eq (by field_simp)
    calc K' ≤ ε / 4 * (4 * K' / ε) := this
      _ ≤ ε / 4 * √(√(Fintype.card ι : ℝ)) := mul_le_mul_of_nonneg_left hsq (by positivity)
  have hcd : |coupledAverage p θ w P Ũ V₀ - decoupledAverage p θ w P Ũ V₀| ≤ ε / 4 := by
    rw [e1, e2]
    exact hcore.trans hKN
  have : coupledAverage p θ w P U V - decoupledAverage p θ w P U V =
      (coupledAverage p θ w P U V - coupledAverage p θ w P U V₀) +
      (coupledAverage p θ w P U V₀ - coupledAverage p θ w P Ũ V₀) +
      (coupledAverage p θ w P Ũ V₀ - decoupledAverage p θ w P Ũ V₀) +
      (decoupledAverage p θ w P Ũ V₀ - decoupledAverage p θ w P U V₀) +
      (decoupledAverage p θ w P U V₀ - decoupledAverage p θ w P U V) := by ring
  rw [this]
  have b1 := abs_le.1 t1
  have b2 := abs_le.1 (t2.trans hstab)
  have b3 := abs_le.1 hcd
  have b4 := abs_le.1 (t4.trans hstab)
  have b5 := abs_le.1 t5
  exact abs_le.2 ⟨by linarith [b1.1, b2.1, b3.1, b4.1, b5.1],
    by linarith [b1.2, b2.2, b3.2, b4.2, b5.2]⟩

end Main

end SpinGlasses
