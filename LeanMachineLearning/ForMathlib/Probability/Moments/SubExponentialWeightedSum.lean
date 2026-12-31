/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Moments.SubExponential

/-!
# Weighted sums of sub-exponential variables

For independent sub-exponential variables `X i` with the parameters `V i` and `b`, the sum
`∑ a i * X i` is sub-exponential with the parameters `∑ (a i)² V i` and `c b`, where `c` bounds the
weights. If the weights are small, the second parameter is small. So the exponential moments of
the sum exist up to an order of about `1 / (c b)`.

## Main results

* `ProbabilityTheory.HasSubexponentialMGF.integral_exp_mul_abs_le`: the exponential moments of the
  absolute value.
* `ProbabilityTheory.HasSubexponentialMGF.fun_sum_mul_of_iIndepFun`: weighted sums.

## References

* R. Vershynin, *High-Dimensional Probability*, 2018, Section 2.8 (Bernstein's inequality for
  weighted sums).
-/

public section

open MeasureTheory

namespace ProbabilityTheory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {b : ℝ}

/-- **Exponential moments of `|X|`.** If `X` is sub-exponential with the parameters `V` and `b`,
and `b |t| ≤ 1`, then `𝔼 exp (t |X|) ≤ 2 exp (V t² / 2)`. -/
theorem HasSubexponentialMGF.integral_exp_mul_abs_le {X : Ω → ℝ} {V : ℝ}
    (h : HasSubexponentialMGF X V b P) {t : ℝ} (ht : b * |t| ≤ 1) :
    Integrable (fun ω => Real.exp (t * |X ω|)) P ∧
      ∫ ω, Real.exp (t * |X ω|) ∂P ≤ 2 * Real.exp (V * t ^ 2 / 2) := by
  have ht' : b * |-t| ≤ 1 := by rwa [abs_neg]
  have hle (ω : Ω) : Real.exp (t * |X ω|) ≤ Real.exp (t * X ω) + Real.exp (-t * X ω) := by
    rcases abs_choice (X ω) with h | h <;> rw [h]
    · linarith [Real.exp_pos (-t * X ω)]
    · rw [mul_neg, ← neg_mul]
      linarith [Real.exp_pos (t * X ω)]
  have hi := (h.integrable_exp_mul t ht).add (h.integrable_exp_mul (-t) ht')
  have hI : Integrable (fun ω => Real.exp (t * |X ω|)) P :=
    hi.mono' (continuous_abs.measurable.comp_aemeasurable
      h.aemeasurable |>.const_mul t).exp.aestronglyMeasurable (ae_of_all _ fun ω => by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]; exact hle ω)
  refine ⟨hI, (integral_mono hI hi hle).trans ?_⟩
  have h1 := h.mgf_le t ht
  have h2 := h.mgf_le (-t) ht'
  rw [mgf] at h1 h2
  rw [neg_sq] at h2
  simp only [Pi.add_apply]
  rw [integral_add (h.integrable_exp_mul t ht) (h.integrable_exp_mul (-t) ht')]
  linarith

/-- **Weighted sums of independent sub-exponential variables.** If the `X i` are independent and
sub-exponential with the parameters `V i` and `b`, and `|a i| ≤ c`, then `∑ i, a i * X i` is
sub-exponential with the parameters `∑ i, (a i)² V i` and `c b`. -/
theorem HasSubexponentialMGF.fun_sum_mul_of_iIndepFun {ι : Type*} [Fintype ι] {X : ι → Ω → ℝ}
    (hind : iIndepFun X P) {V : ι → ℝ} (hb : 0 ≤ b)
    (h : ∀ i, HasSubexponentialMGF (X i) (V i) b P) {a : ι → ℝ} {c : ℝ} (ha : ∀ i, |a i| ≤ c) :
    HasSubexponentialMGF (fun ω => ∑ i, a i * X i ω) (∑ i, a i ^ 2 * V i) (c * b) P :=
  HasSubexponentialMGF.fun_sum_of_iIndepFun
    (hind.comp (fun i y => a i * y) fun i => measurable_const_mul (a i)) fun i =>
      ((h i).const_mul (a i)).mono le_rfl (mul_le_mul_of_nonneg_right (ha i) hb)

end ProbabilityTheory
