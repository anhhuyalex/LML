/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Gibbs.HalfspaceFactorReplacementTail
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import LeanMachineLearning.ForMathlib.Probability.Concentration.ProductSmallBall

/-!
# Replacement of the factors of a partition function over a product measure

Consider the partition function `∫ W σ ∏ j, w j (n ^ (-1/2) σ ⬝ᵥ x j)`, where `σ` has `n`
independent coordinates with bounded densities and with Gaussian tails, for example a Gaussian
vector, and where the rows `x j` have independent coordinates with mean `0`, variance `1` and
bounded third absolute moments. The weight `W` has values in `[0, 1]`, for example the indicator of
a spherical shell. If the functions `w j` are replaced by smaller functions that are equal to `1` on
`[τ, ∞)` and that differ from `w j` by at most a small `ε`, then the mean of the logarithm changes
little for every row, provided that the logarithm is truncated at `exp (-κ n)`. The laws of the
entries are arbitrary, and the coordinates of `σ` are not bounded.

## Main results

* `ProbabilityTheory.exists_forall_integral_log_max_sub_log_max_prod_pi_le_of_moments`: the bound.

## References

* M. Shcherbina, B. Tirozzi, *Rigorous solution of the Gardner problem*, Comm. Math. Phys. 234
  (2003), for Gaussian reference measures and hard constraints.
-/

public section

open MeasureTheory Set
open scoped NNReal Matrix

namespace ProbabilityTheory

/-- A truncated normalized point: the condition of
`exists_forall_integral_log_max_sub_log_max_prod_le_of_truncated` on the distances for the reference
measure `Measure.pi π`, from the bound for small balls. -/
private theorem measureReal_sum_sq_clip_sub_le {ι : Type*} [Fintype ι] {π : ι → Measure ℝ}
    {R θ B N : ℝ} (hN : 0 < N) {I : Finset ι} (t : ι → ℝ)
    (h : ∀ c : ι → ℝ, (Measure.pi π).real
      {w | ∑ i ∈ I, (max (-R) (min R (w i)) - c i) ^ 2 ≤ θ * N ^ 2} ≤ B) :
    (Measure.pi π).real {w | ∑ i ∈ I, (max (-(R / N)) (min (R / N) (N⁻¹ * t i)) -
      max (-(R / N)) (min (R / N) (N⁻¹ * w i))) ^ 2 ≤ θ} ≤ B := by
  have e (y : ℝ) : max (-(R / N)) (min (R / N) (N⁻¹ * y)) = N⁻¹ * max (-R) (min R y) := by
    rw [mul_max_of_nonneg _ _ (inv_nonneg.2 hN.le), mul_min_of_nonneg _ _ (inv_nonneg.2 hN.le)]
    ring_nf
  refine (congrArg _ (congrArg _ (funext fun w => propext ?_))).trans_le
    (h fun i => max (-R) (min R (t i)))
  have h1 : ∑ i ∈ I, (N⁻¹ * max (-R) (min R (t i)) - N⁻¹ * max (-R) (min R (w i))) ^ 2 =
      (∑ i ∈ I, (max (-R) (min R (w i)) - max (-R) (min R (t i))) ^ 2) / N ^ 2 := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    field_simp
    ring
  simp only [e, h1, div_le_iff₀ (pow_pos hN 2)]

/-- **The replacement of all factors, for a product reference measure.** Let the `n` coordinates of
`σ` be independent with densities of at most `D` and with `E exp (s σ_i ^ 2) ≤ C`. Let the
coordinates of the rows `x j` be independent with mean `0`, variance `1` and third absolute moments
at most `m`. For every `η > 0` there is an `ε > 0` such that, for all large `n`, the replacement of
functions `w j` by functions `w' j` with `1_[τ, ∞) ≤ w' j ≤ w j ≤ min 1 (w' j + ε)` changes the mean
of the logarithm of the partition function, truncated at some `b ≥ exp (-κ n)`, by at most `η` for
every row. The weight `W` is any measurable function with values in `[0, 1]`. The laws of all the
coordinates may differ, and the bounds for `ε` and `n` do not depend on them. -/
theorem exists_forall_integral_log_max_sub_log_max_prod_pi_le_of_moments {s η : ℝ} (C : ℝ)
    (D : ℝ≥0) (τ m κ : ℝ) (hs : 0 < s) (hη : 0 < η) :
    ∃ ε > 0, ∃ n₀ : ℕ, ∀ {ι : Type*} [Fintype ι] {J : Type*} [Fintype J] {π : ι → Measure ℝ}
      [∀ i, IsProbabilityMeasure (π i)] {μ : J → ι → Measure ℝ}
      [∀ j i, IsProbabilityMeasure (μ j i)] {b : ℝ} {W : (ι → ℝ) → ℝ} {w w' : J → ℝ → ℝ},
      n₀ ≤ Fintype.card ι →
      (∀ i, π i ≤ D • volume) → (∀ i, Integrable (fun x => Real.exp (s * x ^ 2)) (π i)) →
      (∀ i, ∫ x, Real.exp (s * x ^ 2) ∂π i ≤ C) →
      0 < b → b ≤ 1 → -Real.log b ≤ κ * Fintype.card ι →
      (∀ j i, Integrable (fun x => |x| ^ 3) (μ j i)) → (∀ j i, ∫ x, x ∂μ j i = 0) →
      (∀ j i, ∫ x, x ^ 2 ∂μ j i = 1) → (∀ j i, ∫ x, |x| ^ 3 ∂μ j i ≤ m) →
      (∀ j, Measurable (w j)) → (∀ j, Measurable (w' j)) → (∀ j x, 0 ≤ w' j x) →
      (∀ j x, w' j x ≤ w j x) → (∀ j x, w j x ≤ 1) → (∀ j x, τ ≤ x → w' j x = 1) →
      (∀ j x, w j x ≤ w' j x + ε) → Measurable W → (∀ σ, 0 ≤ W σ) → (∀ σ, W σ ≤ 1) →
      ∫ x, (Real.log (max b
          (∫ σ, W σ * ∏ j, w j ((√(Fintype.card ι))⁻¹ * (σ ⬝ᵥ x j)) ∂Measure.pi π)) -
        Real.log (max b
          (∫ σ, W σ * ∏ j, w' j ((√(Fintype.card ι))⁻¹ * (σ ⬝ᵥ x j)) ∂Measure.pi π)))
          ∂Measure.pi (fun j => Measure.pi (μ j)) ≤ Fintype.card J * η := by
  obtain ⟨p, hp, θ, hθ, hball⟩ := exists_forall_measureReal_sum_sq_sub_le_mul_card_le
    (ρ := 1 / 2) D (κ + 1) (by norm_num)
  obtain ⟨R, hR0, hR⟩ := exists_forall_measureReal_lt_abs_le_of_integral_exp_sq C hs hp
  obtain ⟨ε, hε, n₀, h⟩ := exists_forall_integral_log_max_sub_log_max_prod_le_of_truncated
    (d := max 1 ((κ + 1 + C) / s)) (δ := 1) (ρ := 1 / 2) τ R m κ (by positivity) hθ one_pos
    (by norm_num) hη
  refine ⟨ε, hε, max n₀ 1, ?_⟩
  intro ι _ J _ π _ μ _ b W w w' hn hD hi hC hb hb1 hbκ hμ hμ1 hμ2 hμ3
  have hn1 : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 (le_trans (le_max_right _ _) hn)
  have hbe : Real.exp (-((κ + 1) * Fintype.card ι)) ≤ b * Real.exp (-(1 * Fintype.card ι)) := by
    calc _ ≤ Real.exp (Real.log b + -(1 * Fintype.card ι)) := Real.exp_le_exp.2 (by linarith)
      _ = _ := by rw [Real.exp_add, Real.exp_log hb]
  have hN : 0 < √(Fintype.card ι : ℝ) := Real.sqrt_pos.2 hn1
  have hsq : √(Fintype.card ι : ℝ) ^ 2 = Fintype.card ι := Real.sq_sqrt hn1.le
  have h' := h (ν := Measure.pi π) (a := fun σ => (√(Fintype.card ι : ℝ))⁻¹ • σ) (μ := μ) (b := b)
    (g := fun _ y => max (-(R / √(Fintype.card ι))) (min (R / √(Fintype.card ι)) y)) (W := W)
    (w := w) (w' := w') (le_trans (le_max_left _ _) hn) (measurable_const_smul _) hb hb1 hbκ ?_
    (fun _ => (LipschitzWith.id.const_min _).const_max _) (fun _ x y => ?_) (fun I hI t => ?_)
    hμ hμ1 hμ2 hμ3
  · simpa only [smul_dotProduct, smul_eq_mul] using h'
  · refine (measureReal_mono fun σ hσ => ?_).trans
      ((measureReal_mul_card_le_sum_sq_le hs hi hC (κ + 1)).trans hbe)
    rw [mem_ofPred_eq] at hσ
    have h1 := (le_max_right 1 _).trans_lt hσ
    rw [smul_dotProduct, dotProduct_smul, smul_smul, ← mul_inv, ← sq, hsq, smul_eq_mul,
      ← div_eq_inv_mul, lt_div_iff₀ hn1] at h1
    simpa only [mem_ofPred_eq, dotProduct, ← sq] using h1.le
  · have hr : 0 ≤ R / √(Fintype.card ι) := by positivity
    have h1 (z : ℝ) := le_max_left (-(R / √(Fintype.card ι))) (min (R / √(Fintype.card ι)) z)
    have h2 (z : ℝ) := max_le (neg_le_self hr) (min_le_left (R / √(Fintype.card ι)) z)
    exact abs_le.2 ⟨by linarith [h1 x, h2 y], by linarith [h1 y, h2 x]⟩
  · refine (measureReal_sum_sq_clip_sub_le hN t fun c => ?_).trans hbe
    rw [hsq]
    refine hball hD (fun _ => measurable_const.max (measurable_const.min measurable_id))
      (fun i => (measureReal_mono fun x hx => ?_).trans (hR (hi i) (hC i))) c I hI
    rw [mem_ofPred_eq] at hx ⊢
    by_contra hxR
    obtain ⟨h1, h2⟩ := abs_le.1 (not_lt.1 hxR)
    exact hx (by rw [id_eq, min_eq_right h2, max_eq_right h1])

end ProbabilityTheory
