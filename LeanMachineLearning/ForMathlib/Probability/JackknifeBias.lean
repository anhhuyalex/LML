/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# The bias of the jackknife estimate

The jackknife corrects an estimate from `n + 1` observations by the mean of the estimates that omit
one observation. If the original estimate has the bias `b n` for `n` observations, then the
corrected one has the bias `(n + 1) b (n + 1) - n b n`. This removes a term `c / n` of the bias. The
rest is `O(n⁻²)` if the bias has an expansion up to `O(n⁻³)`, but not if only
`b n = c / n + O(n⁻²)`.

## Main results

* `ProbabilityTheory.integral_jackknife_sub_eq`: the bias of the jackknife estimate.
* `ProbabilityTheory.isBigO_jackknife_bias`: its order under an expansion.
* `ProbabilityTheory.not_isBigO_jackknife_bias`: a counterexample without the expansion.

## References

* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities*, Oxford University Press
  (2013), Exercise 3.4.
-/

public section

open Asymptotics Filter Function MeasureTheory

namespace ProbabilityTheory

variable {α : Type*} [MeasurableSpace α] (ν : Measure α) [IsProbabilityMeasure ν]

/-- **The mean of the jackknife estimate.** Let `f` estimate `θ` from `n` observations and `F` from
`n + 1` observations, with the biases `b n` and `b (n + 1)`. The jackknife estimate subtracts from
`F` the estimate `n (mean of the leave-one-out values of f - F)` of its bias. Its own bias is
`(n + 1) b (n + 1) - n b n`. -/
theorem integral_jackknife_sub_eq (n : ℕ) (θ : ℝ) {f : (Fin n → α) → ℝ} {F : (Fin (n + 1) → α) → ℝ}
    (hf : Integrable f (Measure.pi fun _ ↦ ν)) (hF : Integrable F (Measure.pi fun _ ↦ ν)) :
    ∫ x, (F x - n * ((∑ i : Fin (n + 1), f (x ∘ i.succAbove)) / (n + 1) - F x))
        ∂Measure.pi (fun _ ↦ ν) - θ =
      (n + 1) * (∫ x, F x ∂Measure.pi (fun _ ↦ ν) - θ) -
        n * (∫ x, f x ∂Measure.pi (fun _ ↦ ν) - θ) := by
  have hmp (i : Fin (n + 1)) : MeasurePreserving (fun x : Fin (n + 1) → α ↦ x ∘ i.succAbove)
      (Measure.pi fun _ ↦ ν) (Measure.pi fun _ ↦ ν) :=
    measurePreserving_snd.comp (measurePreserving_piFinSuccAbove (fun _ ↦ ν) i)
  have hi (i : Fin (n + 1)) : Integrable (fun x : Fin (n + 1) → α ↦ f fun j ↦ x (i.succAbove j))
      (Measure.pi fun _ ↦ ν) := (hmp i).integrable_comp_of_integrable hf
  have he (i : Fin (n + 1)) : ∫ x : Fin (n + 1) → α, f (x ∘ i.succAbove) ∂Measure.pi (fun _ ↦ ν) =
      ∫ x, f x ∂Measure.pi (fun _ ↦ ν) := by
    rw [← (hmp i).map_eq, integral_map (hmp i).aemeasurable]
    rw [(hmp i).map_eq]
    exact hf.aestronglyMeasurable
  have hs := integrable_finsetSum Finset.univ fun i _ ↦ hi i
  simp only [comp_def] at hs he ⊢
  have hd : Integrable (fun x : Fin (n + 1) → α ↦
      (∑ i : Fin (n + 1), f fun j ↦ x (i.succAbove j)) / (n + 1) - F x) (Measure.pi fun _ ↦ ν) :=
    (hs.div_const _).sub hF
  rw [integral_sub hF (hd.const_mul _), integral_const_mul, integral_sub (hs.div_const _) hF]
  simp only [integral_div, integral_finsetSum _ fun i _ ↦ hi i, he, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  field_simp
  ring

/-- **The jackknife reduces the bias** (corrected form of Boucheron, Lugosi and Massart, Exercise
3.4). If the bias has the expansion `b n = c / n + d / n² + O(n⁻³)`, then the bias
`(n + 1) b (n + 1) - n b n` of the jackknife estimate is `O(n⁻²)`. -/
theorem isBigO_jackknife_bias {b : ℕ → ℝ} {c d : ℝ}
    (h : (fun n : ℕ ↦ b n - c / n - d / n ^ 2) =O[atTop] fun n : ℕ ↦ ((n : ℝ) ^ 3)⁻¹) :
    (fun n : ℕ ↦ (n + 1) * b (n + 1) - n * b n) =O[atTop] fun n : ℕ ↦ ((n : ℝ) ^ 2)⁻¹ := by
  obtain ⟨C, hC⟩ := h.bound
  refine .of_bound (|d| + 2 * |C|) ?_
  filter_upwards [hC, (tendsto_add_atTop_nat 1).eventually hC, eventually_gt_atTop 0]
    with n h1 h2 hn
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 hn
  push_cast at h2
  rw [Real.norm_of_nonneg (by positivity : 0 ≤ ((n : ℝ) ^ 3)⁻¹)] at h1
  rw [Real.norm_of_nonneg (by positivity : 0 ≤ (((n : ℝ) + 1) ^ 3)⁻¹)] at h2
  rw [Real.norm_of_nonneg (by positivity : 0 ≤ ((n : ℝ) ^ 2)⁻¹)]
  set r₁ := b n - c / n - d / n ^ 2 with hr₁
  set r₂ := b (n + 1) - c / (n + 1) - d / ((n : ℝ) + 1) ^ 2 with hr₂
  have e : (n + 1) * b (n + 1) - n * b n = (n + 1) * r₂ - n * r₁ - d / (n * (n + 1)) := by
    rw [hr₁, hr₂]
    field_simp
    ring
  have b1 : ‖(n : ℝ) * r₁‖ ≤ |C| * ((n : ℝ) ^ 2)⁻¹ := by
    rw [norm_mul, Real.norm_of_nonneg hn0.le]
    refine (mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_right (le_abs_self C)
      (by positivity))) hn0.le).trans_eq ?_
    field_simp
  have b2 : ‖((n : ℝ) + 1) * r₂‖ ≤ |C| * ((n : ℝ) ^ 2)⁻¹ := by
    rw [norm_mul, Real.norm_of_nonneg (by positivity)]
    refine (mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_right (le_abs_self C)
      (by positivity))) (by positivity)).trans ?_
    have : ((n : ℝ) + 1) * (|C| * (((n : ℝ) + 1) ^ 3)⁻¹) = |C| * (((n : ℝ) + 1) ^ 2)⁻¹ := by
      field_simp
    rw [this]
    gcongr
    linarith
  have b3 : ‖d / (n * ((n : ℝ) + 1))‖ ≤ |d| * ((n : ℝ) ^ 2)⁻¹ := by
    rw [norm_div, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ n * (n + 1)), div_eq_mul_inv,
      Real.norm_eq_abs]
    gcongr
    nlinarith
  rw [e]
  refine (norm_sub_le _ _).trans ((add_le_add (norm_sub_le _ _) le_rfl).trans ?_)
  linarith

/-- **A counterexample to Exercise 3.4 as printed:** a bias `b n = c / n + O(n⁻²)` is not enough.
For `b n = (-1)ⁿ / n²`, where `c = 0`, the bias of the jackknife estimate has the order `1 / n`. -/
theorem not_isBigO_jackknife_bias :
    (fun n : ℕ ↦ (-1 : ℝ) ^ n / (n : ℝ) ^ 2) =O[atTop] (fun n : ℕ ↦ ((n : ℝ) ^ 2)⁻¹) ∧
      ¬ (fun n : ℕ ↦ ((n : ℝ) + 1) * ((-1 : ℝ) ^ (n + 1) / ((n : ℝ) + 1) ^ 2) -
        n * ((-1 : ℝ) ^ n / (n : ℝ) ^ 2)) =O[atTop] fun n : ℕ ↦ ((n : ℝ) ^ 2)⁻¹ := by
  refine ⟨.of_bound 1 (.of_forall fun n ↦ by simp), fun h ↦ ?_⟩
  obtain ⟨C, hC⟩ := h.bound
  obtain ⟨n, h1, hn, hnC⟩ := (hC.and ((eventually_gt_atTop 0).and
    (tendsto_natCast_atTop_atTop.eventually_gt_atTop C))).exists
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have e : ((n : ℝ) + 1) * ((-1 : ℝ) ^ (n + 1) / ((n : ℝ) + 1) ^ 2) - n * ((-1 : ℝ) ^ n / n ^ 2) =
      -((-1) ^ n * (((n : ℝ) + 1)⁻¹ + (n : ℝ)⁻¹)) := by
    rw [pow_succ]
    field_simp
    ring
  have hpos : 0 ≤ ((n : ℝ) + 1)⁻¹ + (n : ℝ)⁻¹ := by positivity
  simp only [e, norm_neg, norm_mul, norm_pow, norm_one, one_pow, one_mul,
    Real.norm_of_nonneg hpos, Real.norm_of_nonneg (inv_nonneg.2 (sq_nonneg (n : ℝ)))] at h1
  have h2 : (n : ℝ)⁻¹ < C * ((n : ℝ) ^ 2)⁻¹ :=
    (lt_add_of_pos_left _ (by positivity)).trans_le h1
  have h3 := mul_lt_mul_of_pos_right h2 (pow_pos hn0 2)
  rw [mul_assoc, inv_mul_cancel₀ (by positivity), sq, inv_mul_cancel_left₀ hn0.ne'] at h3
  linarith

end ProbabilityTheory
