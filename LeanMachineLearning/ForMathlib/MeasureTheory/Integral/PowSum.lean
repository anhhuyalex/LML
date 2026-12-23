/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Probability.Moments.Variance

/-!
# Integrals of powers of sums

* `MeasureTheory.integral_one_add_norm_sq_le`: `E (1 + ‖X‖)² ≤ 2 (1 + E ‖X‖²)`;
* `ProbabilityTheory.integral_norm_weighted_sum_sq_le` and its real forms
  (`integral_sq_weighted_sum_le`, `integral_sq_finset_sum_le`, `integral_sq_fintype_sum_le`): the
  square of a weighted finite sum, by Cauchy–Schwarz on the weights;
* `ProbabilityTheory.integral_norm_add_pow_le`: `E ‖X + Y‖^p ≤ 2^{p-1} (E ‖X‖^p + E ‖Y‖^p)` in
  any normed group;
* `ProbabilityTheory.integral_add_pow_two_mul_le`: even moments of a sum
  (`integral_add_pow_two_mul_le_four_pow_mul`: `E (X + Y)^{2k} ≤ 4^k C` from a common bound `C`;
  `integral_sub_sub_integral_pow_two_mul_le`: the same for centred moments of `X - Y`).
-/

@[expose] public section

namespace MeasureTheory

open ProbabilityTheory

/-- For a square integrable `X` valued in a normed group, under a probability measure,
`E (1 + ‖X‖)² ≤ 2 (1 + E ‖X‖²)`. -/
theorem integral_one_add_norm_sq_le {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → E} (hX : MemLp X 2 μ) :
    ∫ ω, (1 + ‖X ω‖) ^ 2 ∂μ ≤ 2 * (1 + ∫ ω, ‖X ω‖ ^ 2 ∂μ) := by
  have hX2 : Integrable (fun ω => ‖X ω‖ ^ 2) μ := hX.norm.integrable_sq
  have hq : Integrable (fun ω => 2 * (1 + ‖X ω‖ ^ 2)) μ :=
    ((integrable_const 1).add hX2).const_mul 2
  have hpt : ∀ ω, (1 + ‖X ω‖) ^ 2 ≤ 2 * (1 + ‖X ω‖ ^ 2) := fun ω => by
    nlinarith [sq_nonneg (1 - ‖X ω‖)]
  refine (integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _) hq (ae_of_all _ hpt)).trans
    (le_of_eq ?_)
  rw [integral_const_mul, integral_add (integrable_const 1) hX2, integral_const]
  simp

/-- For a square integrable `X` under a probability measure, `E (1 + |X|)² ≤ 2 (1 + E X²)`.
Real case of `integral_one_add_norm_sq_le`. -/
theorem integral_one_add_abs_sq_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : MemLp X 2 μ) :
    ∫ ω, (1 + |X ω|) ^ 2 ∂μ ≤ 2 * (1 + ∫ ω, X ω ^ 2 ∂μ) := by
  simpa only [Real.norm_eq_abs, sq_abs] using integral_one_add_norm_sq_le hX

end MeasureTheory

namespace ProbabilityTheory

open MeasureTheory

/-- The square-norm integral of a weighted finite sum of vectors in a real normed space is
bounded by the sum of absolute weights times the weighted sum of square-norm integrals. No
probability or independence assumption is needed. -/
theorem integral_norm_weighted_sum_sq_le {Ω I E : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset I) (c : I → ℝ) (X : I → Ω → E) (hX : ∀ i ∈ s, MemLp (X i) 2 μ) :
    (∫ ω, ‖∑ i ∈ s, c i • X i ω‖ ^ 2 ∂μ) ≤
      (∑ i ∈ s, |c i|) * ∑ i ∈ s, |c i| * ∫ ω, ‖X i ω‖ ^ 2 ∂μ := by
  have hs : MemLp (fun ω => ∑ i ∈ s, c i • X i ω) 2 μ :=
    memLp_finsetSum s fun i hi => (hX i hi).const_smul _
  calc
    (∫ ω, ‖∑ i ∈ s, c i • X i ω‖ ^ 2 ∂μ) ≤
        ∫ ω, (∑ i ∈ s, |c i|) * ∑ i ∈ s, |c i| * ‖X i ω‖ ^ 2 ∂μ := by
      refine integral_mono hs.norm.integrable_sq
        ((integrable_finsetSum s fun i hi =>
          (hX i hi).norm.integrable_sq.const_mul _).const_mul _) (fun ω => ?_)
      have h1 : ‖∑ i ∈ s, c i • X i ω‖ ≤ ∑ i ∈ s, |c i| * ‖X i ω‖ :=
        (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun i _ => by
          rw [norm_smul, Real.norm_eq_abs])
      refine (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans ?_
      apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul s
        (fun i _ => abs_nonneg (c i)) (fun i _ => mul_nonneg (abs_nonneg _) (sq_nonneg _))
      intro i _
      apply le_of_eq
      rw [mul_pow, ← mul_assoc, ← sq]
    _ = _ := by
      rw [integral_const_mul, integral_finsetSum s fun i hi =>
        (hX i hi).norm.integrable_sq.const_mul _]
      simp_rw [integral_const_mul]

/-- The square integral of a weighted finite sum is bounded by the sum of absolute weights
times the weighted sum of square integrals. No probability or independence assumption is needed.
Real case of `integral_norm_weighted_sum_sq_le`. -/
theorem integral_sq_weighted_sum_le {Ω I : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset I) (c : I → ℝ) (X : I → Ω → ℝ) (hX : ∀ i ∈ s, MemLp (X i) 2 μ) :
    (∫ ω, (∑ i ∈ s, c i * X i ω) ^ 2 ∂μ) ≤
      (∑ i ∈ s, |c i|) * ∑ i ∈ s, |c i| * ∫ ω, X i ω ^ 2 ∂μ := by
  simpa only [smul_eq_mul, Real.norm_eq_abs, sq_abs] using
    integral_norm_weighted_sum_sq_le s c X hX

/-- The square integral of a finite sum over a `Finset` is bounded by the number of terms times
the sum of their square integrals. No probability or independence assumption is needed. -/
theorem integral_sq_finset_sum_le {Ω I : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset I) (X : I → Ω → ℝ) (hX : ∀ i ∈ s, MemLp (X i) 2 μ) :
    (∫ ω, (∑ i ∈ s, X i ω) ^ 2 ∂μ) ≤
      (s.card : ℝ) * ∑ i ∈ s, ∫ ω, X i ω ^ 2 ∂μ := by
  simpa using integral_sq_weighted_sum_le s (fun _ => 1) X hX

/-- The square integral of a finite sum is bounded by the number of terms times
the sum of their square integrals. No probability or independence assumption is needed. -/
theorem integral_sq_fintype_sum_le {Ω I : Type*} [MeasurableSpace Ω] [Fintype I]
    {μ : Measure Ω} {X : I → Ω → ℝ} (hX : ∀ i, MemLp (X i) 2 μ) :
    (∫ ω, (∑ i, X i ω) ^ 2 ∂μ) ≤
      (Fintype.card I : ℝ) * ∑ i, ∫ ω, X i ω ^ 2 ∂μ := by
  simpa using integral_sq_finset_sum_le Finset.univ X (fun i _ => hX i)

/-- **Moments of the norm of a sum:** `∫ ‖X + Y‖^p ≤ 2^{p-1} (∫ ‖X‖^p + ∫ ‖Y‖^p)` for `X, Y`
valued in any normed group, on an arbitrary measure space, with integrability of the left-hand
side. -/
theorem integral_norm_add_pow_le {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup E] {X Y : Ω → E} (hX : AEStronglyMeasurable X μ)
    (hY : AEStronglyMeasurable Y μ) {p : ℕ}
    (hXi : Integrable (fun ω => ‖X ω‖ ^ p) μ) (hYi : Integrable (fun ω => ‖Y ω‖ ^ p) μ) :
    Integrable (fun ω => ‖X ω + Y ω‖ ^ p) μ ∧
      ∫ ω, ‖X ω + Y ω‖ ^ p ∂μ ≤
        2 ^ (p - 1) * ((∫ ω, ‖X ω‖ ^ p ∂μ) + ∫ ω, ‖Y ω‖ ^ p ∂μ) := by
  have hpt : ∀ ω, ‖X ω + Y ω‖ ^ p ≤ 2 ^ (p - 1) * (‖X ω‖ ^ p + ‖Y ω‖ ^ p) := fun ω =>
    (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) _).trans
      (add_pow_le (norm_nonneg _) (norm_nonneg _) _)
  have hdom := (hXi.add hYi).const_mul (2 ^ (p - 1) : ℝ)
  have hi : Integrable (fun ω => ‖X ω + Y ω‖ ^ p) μ := by
    refine Integrable.mono' hdom ((hX.add hY).norm.pow p) (ae_of_all _ fun ω => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    exact hpt ω
  refine ⟨hi, (integral_mono hi hdom hpt).trans_eq ?_⟩
  simp only [Pi.add_apply]
  rw [integral_const_mul, integral_add hXi hYi]

/-- **Even moments of a sum:** `∫ (X + Y)^{2k} ≤ 2^{2k-1} (∫ X^{2k} + ∫ Y^{2k})` on an arbitrary
measure space, with integrability of the left-hand side. Real even-power case of
`integral_norm_add_pow_le`. -/
theorem integral_add_pow_two_mul_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X Y : Ω → ℝ} (hX : AEStronglyMeasurable X μ) (hY : AEStronglyMeasurable Y μ) {k : ℕ}
    (hXi : Integrable (fun ω => X ω ^ (2 * k)) μ) (hYi : Integrable (fun ω => Y ω ^ (2 * k)) μ) :
    Integrable (fun ω => (X ω + Y ω) ^ (2 * k)) μ ∧
      ∫ ω, (X ω + Y ω) ^ (2 * k) ∂μ ≤
        2 ^ (2 * k - 1) * ((∫ ω, X ω ^ (2 * k) ∂μ) + ∫ ω, Y ω ^ (2 * k) ∂μ) := by
  have heven : Even (2 * k) := even_two_mul k
  simpa only [Real.norm_eq_abs, heven.pow_abs] using integral_norm_add_pow_le hX hY (p := 2 * k)
    (by simpa only [Real.norm_eq_abs, heven.pow_abs] using hXi)
    (by simpa only [Real.norm_eq_abs, heven.pow_abs] using hYi)

/-- **Even moments of a sum, with a common bound.** If `E X^{2k} ≤ C` and `E Y^{2k} ≤ C` with
`k ≥ 1`, then `E (X + Y)^{2k} ≤ 4^k C`. -/
theorem integral_add_pow_two_mul_le_four_pow_mul {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {X Y : Ω → ℝ} (hX : AEStronglyMeasurable X μ) (hY : AEStronglyMeasurable Y μ)
    {k : ℕ} (hk : k ≠ 0) (hXi : Integrable (fun ω => X ω ^ (2 * k)) μ)
    (hYi : Integrable (fun ω => Y ω ^ (2 * k)) μ) {C : ℝ} (hXC : ∫ ω, X ω ^ (2 * k) ∂μ ≤ C)
    (hYC : ∫ ω, Y ω ^ (2 * k) ∂μ ≤ C) :
    Integrable (fun ω => (X ω + Y ω) ^ (2 * k)) μ ∧ ∫ ω, (X ω + Y ω) ^ (2 * k) ∂μ ≤ 4 ^ k * C := by
  have h := integral_add_pow_two_mul_le hX hY hXi hYi
  refine ⟨h.1, h.2.trans ((mul_le_mul_of_nonneg_left (add_le_add hXC hYC)
    (by positivity)).trans_eq ?_)⟩
  rw [← two_mul, ← mul_assoc, ← pow_succ, show 2 * k - 1 + 1 = 2 * k by omega, pow_mul]
  norm_num

/-- Centred even moments of a difference: if the `2 k`-th centred moments of `X` and `Y` are at most
`C`, then that of `X - Y` is at most `4 ^ k C`. -/
theorem integral_sub_sub_integral_pow_two_mul_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X Y : Ω → ℝ} (hX : Integrable X μ) (hY : Integrable Y μ) {k : ℕ} (hk : k ≠ 0)
    (hXi : Integrable (fun ω => (X ω - ∫ ω', X ω' ∂μ) ^ (2 * k)) μ)
    (hYi : Integrable (fun ω => (Y ω - ∫ ω', Y ω' ∂μ) ^ (2 * k)) μ) {C : ℝ}
    (hXC : ∫ ω, (X ω - ∫ ω', X ω' ∂μ) ^ (2 * k) ∂μ ≤ C)
    (hYC : ∫ ω, (Y ω - ∫ ω', Y ω' ∂μ) ^ (2 * k) ∂μ ≤ C) :
    ∫ ω, (X ω - Y ω - ∫ ω', (X ω' - Y ω') ∂μ) ^ (2 * k) ∂μ ≤ 4 ^ k * C := by
  have h := (integral_add_pow_two_mul_le_four_pow_mul (X := fun ω => X ω - ∫ ω', X ω' ∂μ)
    (Y := fun ω => -(Y ω - ∫ ω', Y ω' ∂μ)) (hX.1.sub aestronglyMeasurable_const)
    (hY.1.sub aestronglyMeasurable_const).neg hk hXi
    (by simpa only [(even_two_mul k).neg_pow] using hYi) hXC
    (by simpa only [(even_two_mul k).neg_pow] using hYC)).2
  rw [integral_sub hX hY]
  refine (le_of_eq (integral_congr_ae (ae_of_all _ fun ω => ?_))).trans h
  ring

end ProbabilityTheory
