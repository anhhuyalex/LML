/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.LinearAlgebra.Matrix.Elliptope
public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.LogTsum
public import LeanMachineLearning.ForMathlib.Probability.Moments.GaussianExp
public import LeanMachineLearning.SpinGlasses.Panchenko.ParisiFormula.PositivityComparison

/-!
# Guerra's interpolation for a weighted set

Guerra's upper bound for the free energy compares two Gaussian fields on pairs `(s, a)`: a spin
configuration `s`, and a leaf `a` of a Ruelle cascade. At one end of the interpolation the energies
of `s` and of `a` are added, so the partition function is a product. At the other end the energy is
linear in the spins, with an external field that depends on `a`.

The comparison does not use the structure of the two sets. It holds for every finite set `S` with an
overlap that is a kernel of scalar products, and for every countable set `A` with positive weights
and an overlap with values in `[0, 1]`. It is proved for finite subsets of `A` by the Gaussian
comparison up to negative overlaps (`PositivityComparison.lean`), and then for `A` by a limit.

The function `ξ` enters through one inequality, which follows from the existence of supporting lines
on `[0, 1]`. Neither derivatives nor power series are needed.

## Main declarations

* `SpinGlasses.integrable_log_tsum_mul_sum_exp`: free energies of countable weighted families are
  limits of the free energies of finite ones.
* `SpinGlasses.exists_forall_integral_log_sum_exp_add_integral_log_tsum_le`: the interpolation
  bound.
* `SpinGlasses.mul_sub_sub_le_mul_negPart`: the inequality for `ξ`.

## References

* [D. Panchenko, *The Sherrington-Kirkpatrick Model*, Springer, 2013], Section 3.4.
* [F. Guerra, *Broken replica symmetry bounds in the mean field spin glass model*,
  Comm. Math. Phys. 233, 2003].
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset Filter Topology
open scoped Matrix

namespace SpinGlasses

/-- **The free energy of a countable weighted family of finite Gaussian systems.**  Let `X a s` be
Gaussian variables with second moments at most `v`, and let `w a` be nonnegative weights with a
finite sum, not all zero. Then `log ∑ₐ w(a) ∑ₛ exp X(a, s)` is integrable, and its mean is the limit
of the means for finite sets of indices `a`. -/
theorem integrable_log_tsum_mul_sum_exp {A S Ω : Type*} [Countable A] [Fintype S] [Nonempty S]
    [MeasurableSpace Ω] {P : Measure Ω} {X : A → S → Ω → ℝ} {v : ℝ}
    (hX : ∀ a s, HasGaussianLaw (X a s) P) (hv : ∀ a s, ∫ ω, X a s ω ^ 2 ∂P ≤ v) {w : A → ℝ}
    (hw0 : ∀ a, 0 ≤ w a) (hw : Summable w) {a₀ : A} (ha₀ : 0 < w a₀) :
    Integrable (fun ω => Real.log (∑' a, w a * ∑ s, Real.exp (X a s ω))) P ∧
      Tendsto (fun F : Finset A => ∫ ω, Real.log (∑ a ∈ F, w a * ∑ s, Real.exp (X a s ω)) ∂P)
        atTop (𝓝 (∫ ω, Real.log (∑' a, w a * ∑ s, Real.exp (X a s ω)) ∂P)) := by
  have hP := (hX a₀ (Classical.arbitrary S)).isProbabilityMeasure
  have hpos : ∀ a ω, 0 < ∑ s, Real.exp (X a s ω) := fun a ω => by positivity
  have hi : ∀ a s, Integrable (fun ω => Real.exp (X a s ω)) P := fun a s => by
    simpa using integrable_exp_mul_of_hasGaussianLaw (hX a s) 1
  have hI : ∀ a, Integrable (fun ω => w a * ∑ s, Real.exp (X a s ω)) P := fun a =>
    (integrable_finsetSum _ fun s _ => hi a s).const_mul _
  refine integrable_log_tsum_and_tendsto_integral_log_sum (a₀ := a₀)
    (fun a => ae_of_all _ fun ω => mul_nonneg (hw0 a) (hpos a ω).le) hI ?_
    (ae_of_all _ fun ω => mul_pos ha₀ (hpos a₀ ω)) ?_
  · refine .of_nonneg_of_le (fun a => integral_nonneg fun ω => mul_nonneg (hw0 a) (hpos a ω).le)
      (fun a => ?_) (hw.mul_right (∑ _s : S, Real.exp (√v + v / 2)))
    rw [integral_const_mul, integral_finsetSum _ fun s _ => hi a s]
    exact mul_le_mul_of_nonneg_left (sum_le_sum fun s _ => (hX a s).integral_exp_le (hv a s))
      (hw0 a)
  · simp_rw [Real.log_mul ha₀.ne' (hpos a₀ _).ne']
    exact (integrable_const _).add (integrable_log_sum_exp fun s => (hX a₀ s).integrable)

universe u v w z₁ z₂ z₃

/-- **Guerra's interpolation for any weighted set.**  Let `S` be a finite set with an overlap `R`
(`R s s = 1`, and the powers of `R` are kernels of scalar products), and let `A` be a countable set
with positive weights `w` of finite sum and with an overlap `Q` in `[0, 1]`, `Q a a = 1`. Let `H`,
`W` and `X` be centered Gaussian fields on `S`, `A` and `S × A` with the covariances `N ξ(R)`, `N
θ(Q)` and `N R ξ'(Q)`. If `x ξ'(q) - ξ(x) - θ(q) ≤ L x⁻` for `x ∈ [-1, 1]` and `q ∈ [0, 1]`, with
`ξ(1) + θ(1) = ξ'(1)`, then

`𝔼 log ∑ₛ exp H(s) + 𝔼 log ∑ₐ w(a) exp W(a) ≤ 𝔼 log ∑ₐ w(a) ∑ₛ exp X(s, a) + N L δ + C`,

where `C` depends only on `δ > 0`. In the proof of Theorem 3.5 of the book, `S` is the set of spin
configurations and `A` the set of leaves of a Ruelle cascade; neither is needed for this step. -/
theorem exists_forall_integral_log_sum_exp_add_integral_log_tsum_le {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, ∀ {S : Type u} [Fintype S] [Nonempty S] {ρ : ℕ → Type w} [∀ p, Fintype (ρ p)]
      {c : S → ∀ p, ρ p → ℝ} {R : S → S → ℝ},
      (∀ s s' p, c s p ⬝ᵥ c s' p = R s s' ^ (p + 1)) → (∀ s, R s s = 1) →
      ∀ {A : Type v} [Countable A] [Nonempty A] {Q : A → A → ℝ}, (∀ a b, Q a b ∈ Set.Icc 0 1) →
      (∀ a, Q a a = 1) →
      ∀ {ξ ξ' θ : ℝ → ℝ} {L : ℝ}, ξ 1 + θ 1 = ξ' 1 → 0 ≤ L →
      (∀ x ∈ Set.Icc (-1) 1, ∀ q ∈ Set.Icc 0 1, x * ξ' q - ξ x - θ q ≤ L * x⁻) →
      ∀ {Ω₁ : Type z₁} {Ω₂ : Type z₂} {Ω₃ : Type z₃} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
        [MeasurableSpace Ω₃] {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} {P₃ : Measure Ω₃}
        {H : S → Ω₁ → ℝ} {W : A → Ω₂ → ℝ} {X : S × A → Ω₃ → ℝ} {N : ℝ}, 0 ≤ N →
      HasGaussianLaw (fun ω s => H s ω) P₁ → IsGaussianProcess W P₂ → IsGaussianProcess X P₃ →
      (∀ s, ∫ ω, H s ω ∂P₁ = 0) → (∀ a, ∫ ω, W a ω ∂P₂ = 0) → (∀ x, ∫ ω, X x ω ∂P₃ = 0) →
      (∀ s s', ∫ ω, H s ω * H s' ω ∂P₁ = N * ξ (R s s')) →
      (∀ a b, ∫ ω, W a ω * W b ω ∂P₂ = N * θ (Q a b)) →
      (∀ x y, ∫ ω, X x ω * X y ω ∂P₃ = N * (R x.1 y.1 * ξ' (Q x.2 y.2))) →
      ∀ {w : A → ℝ}, (∀ a, 0 < w a) → Summable w →
        ∫ ω, Real.log (∑ s, Real.exp (H s ω)) ∂P₁ +
            ∫ ω, Real.log (∑' a, w a * Real.exp (W a ω)) ∂P₂ ≤
          ∫ ω, Real.log (∑' a, w a * ∑ s, Real.exp (X (s, a) ω)) ∂P₃ + N * L * δ + C := by
  obtain ⟨C, hC⟩ :=
    exists_forall_integral_log_sum_exp_le_of_covariance_le_negPart.{max u v, w, z₃, max z₁ z₂} hδ
  refine ⟨C, fun {S} _ _ ρ _ c R hc hR A _ _ Q hQ hQ1 ξ ξ' θ L h1 hL hξ Ω₁ Ω₂ Ω₃ _ _ _ P₁ P₂ P₃ H W
    X N hN hH hW hX hH0 hW0 hX0 hHc hWc hXc w hw0 hw => ?_⟩
  have := hH.isProbabilityMeasure
  have := hW.isProbabilityMeasure
  have := hX.isProbabilityMeasure
  have hHi : ∀ s, MemLp (H s) 2 P₁ := fun s => (hH.eval s).memLp_two
  have hWi : ∀ a, MemLp (W a) 2 P₂ := fun a => (hW.hasGaussianLaw_eval a).memLp_two
  have hpsd : (Matrix.of R).PosSemidef := by
    simpa [hc] using Matrix.posSemidef_of_const_mul_dotProduct (fun s => c s 0) zero_le_one
  have hR1 : ∀ s s', R s s' ∈ Set.Icc (-1) 1 := fun s s' =>
    abs_le.1 (Matrix.abs_apply_le_one_of_posSemidef_of_diag_eq_one hpsd hR s s')
  -- the inequality for a finite set of indices
  have hfin : ∀ F : Finset A, F.Nonempty → ∫ ω, Real.log (∑ s, Real.exp (H s ω)) ∂P₁ +
      ∫ ω, Real.log (∑ a ∈ F, w a * Real.exp (W a ω)) ∂P₂ ≤
        ∫ ω, Real.log (∑ a ∈ F, w a * ∑ s, Real.exp (X (s, a) ω)) ∂P₃ + N * L * δ + C := by
    intro F hF
    have := hF.to_subtype
    have hWF : HasGaussianLaw (fun ω (a : F) => W a ω) P₂ :=
      (hW.comp_right ((↑) : F → A)).hasGaussianLaw_pi
    have hXF : HasGaussianLaw (fun ω (x : S × F) => X (x.1, x.2) ω) P₃ :=
      (hX.comp_right fun x : S × F => (x.1, (x.2 : A))).hasGaussianLaw_pi
    have hcov : ∀ x y : S × F, ∫ ω, (H x.1 ω.1 + W x.2 ω.2) * (H y.1 ω.1 + W y.2 ω.2)
        ∂(P₁.prod P₂) = N * ξ (R x.1 y.1) + N * θ (Q x.2 y.2) := fun x y => by
      rw [integral_add_mul_add_prod (hHi _) (hHi _) (hWi _) (hWi _) (hW0 _) (hW0 _), hHc, hWc]
    have key := hC (α := S × F) (c := fun x => c x.1) (K := fun x y => R x.1 y.1)
      (fun x y p => hc _ _ p) (fun x => hR _) hXF (hH.add_prod hWF Prod.fst Prod.snd)
      (fun x => hX0 _) (fun x => by
        rw [integral_add (((hHi _).integrable one_le_two).comp_fst P₂)
          (((hWi _).integrable one_le_two).comp_snd P₁), integral_fun_fst, integral_fun_snd, hH0,
          hW0, smul_zero, smul_zero, add_zero]) (M := N * L) (by positivity)
      (fun x y => by
        rw [hcov, hcov, hXc, hXc, hR, hQ1, one_mul, ← h1]
        nlinarith [mul_le_mul_of_nonneg_left (hξ _ (hR1 x.1 y.1) _ (hQ x.2 y.2)) hN])
      fun x => Real.log (w x.2)
    have hlog : ∀ (a : A) (t : ℝ), Real.exp (t + Real.log (w a)) = w a * Real.exp t := fun a t => by
      rw [Real.exp_add, Real.exp_log (hw0 a), mul_comm]
    have hsplit := integral_log_sum_exp_add_prod (Y₁ := H)
      (Y₂ := fun (a : F) ω => W a ω + Real.log (w a)) (fun s => (hHi s).integrable one_le_two)
      fun a => ((hWi a).integrable one_le_two).add (integrable_const _)
    simp only [← add_assoc] at hsplit
    rw [hsplit] at key
    simp only [hlog, Fintype.sum_prod_type_right, ← mul_sum] at key
    simp only [← sum_coe_sort F]
    exact key
  obtain ⟨a₀⟩ := ‹Nonempty A›
  have hlW := integrable_log_tsum_mul_sum_exp (S := Unit) (X := fun a _ => W a) (v := N * θ 1)
    (fun a _ => hW.hasGaussianLaw_eval a) (fun a _ => by simp only [sq, hWc, hQ1, le_refl])
    (fun a => (hw0 a).le) hw (hw0 a₀)
  have hlX := integrable_log_tsum_mul_sum_exp (X := fun a s => X (s, a)) (v := N * ξ' 1)
    (fun a s => hX.hasGaussianLaw_eval (s, a))
    (fun a s => by simp only [sq, hXc, hQ1, hR, one_mul, le_refl])
    (fun a => (hw0 a).le) hw (hw0 a₀)
  simp only [univ_unique, sum_singleton] at hlW
  exact le_of_tendsto_of_tendsto (hlW.2.const_add _) ((hlX.2.add_const _).add_const _)
    ((eventually_ge_atTop {a₀}).mono fun F hF => hfin F ⟨a₀, singleton_subset_iff.1 hF⟩)

section Subgradient

variable {ξ ξ' : ℝ → ℝ}

/-- If `ξ' b` is the slope of a line below the graph of `ξ` that touches it at `b`, for all `b` in
`[0, 1]`, then `ξ'` and `θ(x) = x ξ'(x) - ξ(x)` are nondecreasing on `[0, 1]`. -/
theorem mul_sub_le_of_subgradient (h : ∀ a ∈ Set.Icc (0 : ℝ) 1, ∀ b ∈ Set.Icc (0 : ℝ) 1,
    ξ b + ξ' b * (a - b) ≤ ξ a) {a b : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1)
    (hb : b ∈ Set.Icc (0 : ℝ) 1) (hab : a ≤ b) :
    ξ' a ≤ ξ' b ∧ a * ξ' a - ξ a ≤ b * ξ' b - ξ b := by
  have h1 := h a ha b hb
  have h2 := h b hb a ha
  have hm : ξ' a ≤ ξ' b := by
    rcases hab.eq_or_lt with rfl | hlt
    · exact le_rfl
    · refine le_of_mul_le_mul_right ?_ (sub_pos.2 hlt)
      linarith
  exact ⟨hm, by nlinarith [mul_le_mul_of_nonneg_left hm ha.1]⟩

/-- **The sign of the derivative in Guerra's interpolation.**  If `ξ` has supporting lines with the
slopes `ξ'` on `[0, 1]`, `ξ(0) = 0` and `ξ'(0) ≥ 0`, then `x ξ'(q) - ξ(x) - θ(q) ≤ 0` for `x ∈ [0,
1]`. On `[-1, 0]`, where `ξ` need not be convex, the bound is `L |x|`. -/
theorem mul_sub_sub_le_mul_negPart (h : ∀ a ∈ Set.Icc (0 : ℝ) 1, ∀ b ∈ Set.Icc (0 : ℝ) 1,
    ξ b + ξ' b * (a - b) ≤ ξ a) (h0 : ξ 0 = 0) (h0' : 0 ≤ ξ' 0) {L : ℝ}
    (hL : ∀ x ∈ Set.Icc (-1 : ℝ) 0, -ξ x ≤ L * -x) {x q : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1)
    (hq : q ∈ Set.Icc (0 : ℝ) 1) : x * ξ' q - ξ x - (q * ξ' q - ξ q) ≤ L * x⁻ := by
  rcases le_total 0 x with h0x | hx0
  · rw [negPart_eq_zero.2 h0x, mul_zero]
    linarith [h x ⟨h0x, hx.2⟩ q hq]
  · have hm := mul_sub_le_of_subgradient h (Set.left_mem_Icc.2 zero_le_one) hq hq.1
    rw [negPart_eq_neg.2 hx0]
    have := mul_nonpos_of_nonpos_of_nonneg hx0 (h0'.trans hm.1)
    rw [h0] at hm
    linarith [hL x ⟨hx.1, hx0⟩, hm.2]

end Subgradient

end SpinGlasses
