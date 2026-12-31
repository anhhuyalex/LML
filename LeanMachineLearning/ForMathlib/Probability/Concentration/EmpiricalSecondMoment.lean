/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Algebra.BigOperators.ConstantSum
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import LeanMachineLearning.ForMathlib.Probability.Concentration.WeightedSupremum
import LeanMachineLearning.ForMathlib.Probability.Moments.CenteredContraction
import Mathlib.Probability.Moments.Variance

/-!
# Uniform approximation of second moments by empirical second moments

Let `f t`, `t : T`, be a countable family of centered functions with `|f t| ≤ M`. The empirical
second moments `n⁻¹ ∑ i, f t (y i) ^ 2` approximate all second moments `𝔼 (f t)²` with a small
relative error, except for the functions with a very small second moment. In the language of metric
spaces, the random empirical metric approximates the `L²` metric above a certain scale.

## Main results

* `ProbabilityTheory.one_sub_le_measureReal_pi_forall_abs_average_sq_sub_le`: the error is at most
  `ε (r² + 𝔼 (f t)²)` for all `t`.
* `ProbabilityTheory.one_sub_le_measureReal_pi_forall_abs_average_sq_div_sub_one_le`: the relative
  error is at most `2 ε` for all `t` with a second moment above an explicit threshold.

## References

* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities*, Oxford University Press
  (2013), Theorem 13.20.
-/

public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace ProbabilityTheory

variable {ι T β : Type*} [Fintype ι] [Nonempty ι] [Countable T] [MeasurableSpace β] {P : Measure β}
  [IsProbabilityMeasure P] {f : T → β → ℝ} {r : ℝ}

omit [Countable T] in
/-- The variance of the square of a function bounded by `M` is at most `M² 𝔼 g²`. -/
private theorem integral_sq_sq_sub_integral_le {g : β → ℝ} (hg : Measurable g) {M : ℝ}
    (hle : ∀ᵐ y ∂P, |g y| ≤ M) :
    ∫ y, (g y ^ 2 - ∫ x, g x ^ 2 ∂P) ^ 2 ∂P ≤ M ^ 2 * ∫ y, g y ^ 2 ∂P := by
  have h2 : ∀ᵐ y ∂P, g y ^ 2 ≤ M ^ 2 :=
    hle.mono fun y hy ↦ sq_le_sq' (abs_le.1 hy).1 (abs_le.1 hy).2
  have hm : Measurable fun y ↦ g y ^ 2 := hg.pow_const 2
  have hi : Integrable (fun y ↦ g y ^ 2) P := .of_bound hm.aestronglyMeasurable (M ^ 2)
    (h2.mono fun y hy ↦ by rwa [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)])
  rw [← variance_eq_integral hm.aemeasurable, ← integral_const_mul]
  refine (variance_le_expectation_sq hm.aestronglyMeasurable).trans
    (integral_mono_of_nonneg (ae_of_all _ fun y ↦ sq_nonneg _) (hi.const_mul _) ?_)
  filter_upwards [h2] with y hy
  simpa only [Pi.pow_apply, sq (g y ^ 2)] using mul_le_mul_of_nonneg_right hy (sq_nonneg (g y))

/-- **The empirical second moments approximate the second moments uniformly** (Boucheron, Lugosi and
Massart, Theorem 13.20, with corrected constants). Let `f t`, `t : T`, be a countable family of
centered functions with `|f t| ≤ M`, and let `√n φ u` bound the mean of the supremum of
`|∑ i, f t (y i)|` over the `t` with `𝔼 (f t)² ≤ u²`, for `u ≥ r`, where `φ u / u ≤ φ r / r`. If
`128 M φ r + M r √(2 log (1 / δ)) + 4 M² log (1 / δ) / (3 √n) ≤ √n ε r²`, then with probability at
least `1 - δ` all empirical second moments satisfy
`|n⁻¹ ∑ i, f t (y i) ^ 2 - 𝔼 (f t)²| ≤ ε (r² + 𝔼 (f t)²)`. -/
theorem one_sub_le_measureReal_pi_forall_abs_average_sq_sub_le (hfm : ∀ t, Measurable (f t))
    (h0 : ∀ t, ∫ y, f t y ∂P = 0) {M : ℝ≥0} (hM : 0 < M) (hle : ∀ᵐ y ∂P, ∀ t, |f t y| ≤ M)
    (hr : 0 < r) {φ : ℝ → ℝ} (hφ0 : 0 ≤ φ r) (hφ : ∀ u, r ≤ u → φ u / u ≤ φ r / r)
    (hmean : ∀ u, r ≤ u → ∫⁻ y : ι → β, ⨆ t, ⨆ _ : ∫ x, f t x ^ 2 ∂P ≤ u ^ 2,
      ‖∑ i, f t (y i)‖ₑ ∂Measure.pi (fun _ ↦ P) ≤ ENNReal.ofReal (√(Fintype.card ι) * φ u))
    {ε δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hd : 128 * M * φ r + M * r * √(2 * Real.log (1 / δ)) +
      4 * M ^ 2 * Real.log (1 / δ) / (3 * √(Fintype.card ι)) ≤ √(Fintype.card ι) * ε * r ^ 2) :
    1 - δ ≤ (Measure.pi fun _ : ι ↦ P).real {y | ∀ t,
      |(Fintype.card ι : ℝ)⁻¹ * ∑ i, f t (y i) ^ 2 - ∫ x, f t x ^ 2 ∂P| ≤
        ε * (r ^ 2 + ∫ x, f t x ^ 2 ∂P)} := by
  have hn : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have hL (t : T) : 0 ≤ ∫ x, f t x ^ 2 ∂P := integral_nonneg fun x ↦ sq_nonneg _
  have hsq (t : T) : ∀ᵐ y ∂P, f t y ^ 2 ≤ M ^ 2 := hle.mono fun y hy ↦
    sq_le_sq' (abs_le.1 (hy t)).1 (abs_le.1 (hy t)).2
  have hLM (t : T) : ∫ x, f t x ^ 2 ∂P ≤ M ^ 2 := by
    simpa using integral_mono_of_nonneg (ae_of_all _ fun x ↦ sq_nonneg _) (integrable_const _)
      (hsq t)
  have hsqi (t : T) : Integrable (fun y ↦ f t y ^ 2) P :=
    .of_bound ((hfm t).pow_const 2).aestronglyMeasurable (M ^ 2)
      ((hsq t).mono fun y hy ↦ by rwa [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)])
  have key := one_sub_le_measureReal_pi_forall_abs_average_le (P := P) (ι := ι) (r := r)
    (f := fun t y ↦ f t y ^ 2 - ∫ x, f t x ^ 2 ∂P) (L := fun t ↦ ∫ x, f t x ^ 2 ∂P)
    (b := M ^ 2) (ρ := fun u ↦ M * u) (φ := fun u ↦ 16 * M * φ u) (ε := ε) (δ := δ)
    (fun t ↦ ((hfm t).pow_const 2).sub_const _)
    (fun t ↦ by rw [integral_sub (hsqi t) (integrable_const _)]; simp) (by positivity)
    ((ae_all_iff.2 hsq).mono fun y hy t ↦ ?_) hL hr
    (fun t ↦ ?_) (fun u hu ↦ by positivity) (fun u _ hu ↦ by gcongr)
    (fun u hu ↦ ?_) (by positivity) (fun u hu ↦ ?_) (fun u hu ↦ ?_) hδ hδ1 ?_
  · refine key.trans_eq (congrArg _ (Set.ext fun y ↦ forall_congr' fun t ↦ ?_))
    rw [Finset.inv_natCast_mul_sum_sub_const Finset.card_univ hn]
  · push_cast
    exact abs_le.2 ⟨by linarith [sq_nonneg (f t y), hLM t], by linarith [hy t, hL t]⟩
  · rw [mul_pow, Real.sq_sqrt (hL t)]
    exact integral_sq_sq_sub_integral_le (hfm t) (hle.mono fun y hy ↦ hy t)
  · rw [mul_div_cancel_right₀ _ (hr.trans_le hu).ne', mul_div_cancel_right₀ _ hr.ne']
  · simp only [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (hφ u hu) (by positivity)
  · have h1 := lintegral_iSup_enorm_sum_sq_sub_integral_le (fun _ : ι ↦ P)
      (f := fun (t : {t // ∫ x, f t x ^ 2 ∂P ≤ u ^ 2}) (_ : ι) ↦ f t) (M := M)
      (fun t _ ↦ hfm t) (fun _ ↦ hle.mono fun y hy t ↦ hy t) (fun t _ ↦ h0 t) M.coe_nonneg
    have h2 := hmean u hu
    rw [lintegral_congr fun y ↦ iSup_subtype'] at h2 ⊢
    refine h1.trans ((mul_le_mul_right h2 _).trans_eq ?_)
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  · push_cast
    linarith

/-- The radius of the corollary satisfies the condition of the theorem. -/
private theorem radius_condition {n x q ε r : ℝ} (hn : 0 < n) (hx : 0 ≤ x) (hε : 0 < ε)
    (hε1 : ε ≤ 1) (hq : 0 < q) (hr : r = (16 * q + 5 / 2 * √(x / n)) / ε) :
    16 * √n * q * r + r * √(2 * x) + 4 * x / (3 * √n) ≤ √n * ε * r ^ 2 := by
  have hs : 0 < √n := Real.sqrt_pos.2 hn
  set w := √(x / n) with hw
  have hw0 : 0 ≤ w := Real.sqrt_nonneg _
  have h1 : √x = √n * w := by
    rw [hw, ← Real.sqrt_mul hn.le, mul_div_cancel₀ _ hn.ne']
  have h2 : √(2 * x) ≤ 3 / 2 * (√n * w) := by
    rw [Real.sqrt_mul zero_le_two, h1]
    exact mul_le_mul_of_nonneg_right (Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩)
      (by positivity)
  have h3 : 4 * x / (3 * √n) = 4 / 3 * (√n * w ^ 2) := by
    rw [← Real.sq_sqrt hx, h1]
    field_simp
  have h4 : ε * r = 16 * q + 5 / 2 * w := by rw [hr, mul_div_cancel₀ _ hε.ne']
  have h5 : 16 * q + 5 / 2 * w ≤ r := by
    rw [hr]
    exact le_div_self (by positivity) hε hε1
  have hr0 : 0 ≤ r := by linarith
  have h6 : 4 / 3 * w ^ 2 ≤ r * w := by nlinarith
  calc 16 * √n * q * r + r * √(2 * x) + 4 * x / (3 * √n)
      ≤ 16 * √n * q * r + r * (3 / 2 * (√n * w)) + √n * (r * w) := by
        rw [h3, mul_left_comm (4 / 3)]
        gcongr
    _ = √n * (16 * q + 5 / 2 * w) * r := by ring
    _ = √n * ε * r ^ 2 := by
        rw [← h4]
        ring

/-- **The relative error of the empirical second moments** (Boucheron, Lugosi and Massart, the
consequence of Theorem 13.20, with a corrected threshold). Let `f t`, `t : T`, be a countable family
of centered functions with `|f t| ≤ 1`, and let `√n φ u` bound the mean of the supremum of
`|∑ i, f t (y i)|` over the `t` with `𝔼 (f t)² ≤ u²`, for `u ≥ q`, where `φ u / u` is decreasing and
`8 φ q ≤ √n q²`. Then with probability at least `1 - δ`, the empirical second moment differs from
`𝔼 (f t)²` by at most `2 ε 𝔼 (f t)²` for all `t` with
`𝔼 (f t)² ≥ ((16 q + 5 / 2 √(log (1 / δ) / n)) / ε)²`. -/
theorem one_sub_le_measureReal_pi_forall_abs_average_sq_div_sub_one_le
    (hfm : ∀ t, Measurable (f t)) (h0 : ∀ t, ∫ y, f t y ∂P = 0) (hle : ∀ᵐ y ∂P, ∀ t, |f t y| ≤ 1)
    {q : ℝ} (hq : 0 < q) {φ : ℝ → ℝ} (hφ0 : ∀ u, q ≤ u → 0 ≤ φ u)
    (hφ : AntitoneOn (fun u ↦ φ u / u) (Ici q)) (hφq : 8 * φ q ≤ √(Fintype.card ι) * q ^ 2)
    (hmean : ∀ u, q ≤ u → ∫⁻ y : ι → β, ⨆ t, ⨆ _ : ∫ x, f t x ^ 2 ∂P ≤ u ^ 2,
      ‖∑ i, f t (y i)‖ₑ ∂Measure.pi (fun _ ↦ P) ≤ ENNReal.ofReal (√(Fintype.card ι) * φ u))
    {ε δ : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    1 - δ ≤ (Measure.pi fun _ : ι ↦ P).real {y | ∀ t,
      ((16 * q + 5 / 2 * √(Real.log (1 / δ) / Fintype.card ι)) / ε) ^ 2 ≤ ∫ x, f t x ^ 2 ∂P →
        |((Fintype.card ι : ℝ)⁻¹ * ∑ i, f t (y i) ^ 2) / ∫ x, f t x ^ 2 ∂P - 1| ≤ 2 * ε} := by
  have hn : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 Fintype.card_pos
  have hx : 0 ≤ Real.log (1 / δ) := Real.log_nonneg ((one_le_div hδ).2 hδ1)
  set r := (16 * q + 5 / 2 * √(Real.log (1 / δ) / Fintype.card ι)) / ε with hr
  have hqr : q ≤ r := by
    rw [hr, le_div_iff₀ hε]
    nlinarith [Real.sqrt_nonneg (Real.log (1 / δ) / Fintype.card ι)]
  have hr0 : 0 < r := hq.trans_le hqr
  have h1 : φ r ≤ √(Fintype.card ι) * q * r / 8 := by
    have h2 := (div_le_iff₀ hr0).1 (hφ self_mem_Ici hqr hqr)
    refine h2.trans ?_
    rw [div_mul_eq_mul_div, div_le_iff₀ hq]
    nlinarith
  refine (one_sub_le_measureReal_pi_forall_abs_average_sq_sub_le (M := 1) (r := r) (φ := φ)
    (ε := ε) hfm h0 one_pos (by simpa using hle) hr0 (hφ0 r hqr)
    (fun u hu ↦ hφ hqr (hqr.trans hu) hu)
    (fun u hu ↦ hmean u (hqr.trans hu)) hδ hδ1 ?_).trans
      (measureReal_mono fun y hy t ht ↦ ?_)
  · refine le_trans ?_ (radius_condition hn hx hε hε1 hq hr)
    simp only [NNReal.coe_one, one_pow, mul_one, one_mul]
    linarith
  · have hpos : 0 < ∫ x, f t x ^ 2 ∂P := (sq_pos_of_pos hr0).trans_le ht
    rw [div_sub_one hpos.ne', abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
    refine (hy t).trans ?_
    rw [mul_comm 2 ε, mul_assoc, two_mul]
    gcongr

end ProbabilityTheory
