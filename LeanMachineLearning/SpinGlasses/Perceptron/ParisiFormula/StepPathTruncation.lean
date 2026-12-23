/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Panchenko.ParisiFormula.RecursionDerivativeIncrement
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.StepPathVariance

/-!
# The first part of a step path

Let `q` be a step path with the partition `0 = ζ 0 < … < ζ k = 1`, and let `m = ζ j > 0`. The first
part of the path, rescaled to the unit interval, is the step path `u ↦ q(m u)` with the partition
`ζ p / m`, `p ≤ j`. This file compares the values of the recursion at the two paths, for a function
`f ≤ 0`: `V(q) ≥ m⁻¹ V(q(m ·))`.

The proof uses that the recursion is nondecreasing in the function and in the weights. Since
`f ≤ 0`, `f ≥ m⁻¹ f`, and the recursion of `m⁻¹ f` with the weights `ζ` is `m⁻¹` times the recursion
of `f` with the weights `ζ / m`. The weights `ζ / m` that are at least `1` are replaced by `1`, and
the levels with the weight `1` are one level.

## Main results

* `SpinGlasses.parisiRecursion_const_mul`: the recursion of a multiple of a function.
* `SpinGlasses.IsStepPath.div_weight`: the first part of a step path is a step path.
* `SpinGlasses.IsStepPath.mul_integral_div_weight_le`: integrals over the first part.
* `SpinGlasses.inv_mul_stepPathRecursion_div_weight_le`: the comparison of the two values.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Asymptotics Set

namespace SpinGlasses

variable {f : ℝ → ℝ} {T : ℝ} {k j : ℕ} {ζ q : ℕ → ℝ}

/-- **The log-mean-exponential of a multiple:** the factor also multiplies the weight. -/
theorem _root_.ProbabilityTheory.logMeanExp_const_mul {Ω : Type*} [MeasurableSpace Ω]
    (X : Ω → ℝ) (μ : Measure Ω) [IsProbabilityMeasure μ] (a t : ℝ) :
    logMeanExp (fun ω => a * X ω) μ t = a * logMeanExp X μ (a * t) := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  rcases eq_or_ne t 0 with rfl | ht
  · simp [integral_const_mul]
  · rw [logMeanExp_of_ne_zero ht, logMeanExp_of_ne_zero (mul_ne_zero ha ht), mul_inv, ← mul_assoc,
      mul_inv_cancel_left₀ ha]
    simp only [← mul_assoc, mul_comm t a]

/-- **The recursion of a multiple of a function:** the factor also multiplies the weights. -/
theorem parisiRecursion_const_mul (f : ℝ → ℝ) (a : ℝ) : ∀ (r : ℕ) (ζ δ : ℕ → ℝ) (x : ℝ),
    parisiRecursion (fun x => a * f x) r ζ δ x = a * parisiRecursion f r (fun p => a * ζ p) δ x
  | 0, _, _, _ => rfl
  | r + 1, ζ, δ, x => by
    simp only [parisiRecursion_succ, parisiRecursion_const_mul f a r, logMeanExp_const_mul]

/-- **The first part of a step path,** up to the node `ζ j > 0`, rescaled to the unit interval. -/
theorem IsStepPath.div_weight (h : IsStepPath k ζ q) (hj : j ≤ k) (h0 : 0 < ζ j) :
    IsStepPath j (fun p => ζ p / ζ j) q where
  weight_zero := by rw [h.weight_zero, zero_div]
  weight_last := div_self h0.ne'
  strictMonoOn_weight := fun _ ha _ hb hab => div_lt_div_of_pos_right
    (h.strictMonoOn_weight (mem_Iic.2 (le_trans ha hj)) (mem_Iic.2 (le_trans hb hj)) hab) h0
  value_zero := h.value_zero
  monotoneOn_value := h.monotoneOn_value.mono (Iic_subset_Iic.2 hj)

/-- **Integrals over the first part of a step path:** the integral of a nonnegative function of the
path over the first part is at most the integral over the unit interval. -/
theorem IsStepPath.mul_integral_div_weight_le (h : IsStepPath k ζ q) (hj : j ≤ k) (h0 : 0 < ζ j)
    {g : ℝ → ℝ} (hg : ∀ x, 0 ≤ g x) :
    ζ j * ∫ u in (0 : ℝ)..1, g (stepPath j (fun p => ζ p / ζ j) q u) ≤
      ∫ u in (0 : ℝ)..1, g (stepPath k ζ q u) := by
  rw [(h.div_weight hj h0).integral_comp_eq_sum, h.integral_comp_eq_sum, Finset.mul_sum]
  refine (Finset.sum_congr rfl fun p _ => ?_).trans_le (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.range_subset_range.2 hj) fun p hp _ =>
      mul_nonneg (h.weight_sub_nonneg (Finset.mem_range.1 hp)) (hg _))
  rw [← sub_div, ← mul_assoc, mul_div_cancel₀ _ h0.ne']

/-- The recursion of the first part of a step path, as a recursion with the levels of the whole
path. The weights that are at least `1` are replaced by `1`. -/
private theorem stepPathRecursion_div_weight_eq (hf : Measurable f)
    (hO : f =O[⊤] fun x => 1 + |x|) (h : IsStepPath k ζ q) (hT : q k ≤ T) (hj : j ≤ k)
    (h0 : 0 < ζ j) : stepPathRecursion f T j (fun p => ζ p / ζ j) q =
      parisiRecursion f (k + 1) (fun p => min (ζ p / ζ j) 1)
        (fun p => √(Function.update q (k + 1) T (p + 1) - q p)) 0 := by
  have hjT : q j ≤ T := (h.monotoneOn_value (mem_Iic.2 hj) (mem_Iic.2 le_rfl) hj).trans hT
  have hw {p : ℕ} (hp : p < j) : ζ p / ζ j ≤ 1 := (div_le_one h0).2
    (h.strictMonoOn_weight.monotoneOn (mem_Iic.2 (hp.le.trans hj)) (mem_Iic.2 hj) hp.le)
  have hw' {p : ℕ} (hp : j + p ≤ k) : 1 ≤ ζ (j + p) / ζ j := (one_le_div h0).2
    (h.strictMonoOn_weight.monotoneOn (mem_Iic.2 hj) (mem_Iic.2 hp) (Nat.le_add_right j p))
  rw [stepPathRecursion_def, show parisiRecursion f (k + 1) =
      parisiRecursion f (j + (k + 1 - j)) from
    congrArg _ (by omega), parisiRecursion_add_levels, parisiRecursion_add_levels]
  have hu {p : ℕ} (hp : p ≤ k) : Function.update q (k + 1) T p = q p :=
    Function.update_of_ne (by omega) _ _
  have h1 : parisiRecursion f 1 (fun p => ζ (j + p) / ζ j)
        (fun p => √(Function.update q (j + 1) T (j + p + 1) - q (j + p))) =
      parisiRecursion f (k + 1 - j) (fun p => min (ζ (j + p) / ζ j) 1)
        (fun p => √(Function.update q (k + 1) T (j + p + 1) - q (j + p))) := by
    refine parisiRecursion_eq_of_sum_sq_eq hf hO (t := 1)
      (fun p hp => by rw [Nat.lt_one_iff.1 hp, add_zero, div_self h0.ne'])
      (fun p hp => min_eq_right (hw' (by omega))) ?_
    rw [Finset.sum_range_one, add_zero, Function.update_self, Real.sq_sqrt (sub_nonneg.2 hjT)]
    symm
    calc ∑ p ∈ Finset.range (k + 1 - j),
          √(Function.update q (k + 1) T (j + p + 1) - q (j + p)) ^ 2
        = ∑ p ∈ Finset.range (k + 1 - j), (Function.update q (k + 1) T (j + (p + 1)) -
            Function.update q (k + 1) T (j + p)) := Finset.sum_congr rfl fun p hp => by
          have hp' := Finset.mem_range.1 hp
          rw [Real.sq_sqrt (h.increment_nonneg hT (by omega)), hu (p := j + p)
              (by omega), add_assoc]
      _ = T - q j := by
          rw [Finset.sum_range_sub fun p => Function.update q (k + 1) T (j + p), add_zero, hu hj,
            show j + (k + 1 - j) = k + 1 by omega, Function.update_self]
  rw [h1]
  refine congrFun (parisiRecursion_congr _ (fun p hp => (min_eq_left (hw hp)).symm)
    fun p hp => ?_) 0
  rw [Function.update_of_ne (by omega), hu (by omega)]

/-- **The value of the recursion at the first part of a path.** Let `f ≤ 0`, and let `m = ζ j > 0`
be a node of the partition of the step path `q`. Then `V(q) ≥ m⁻¹ V(q(m ·))`. -/
theorem inv_mul_stepPathRecursion_div_weight_le (hf : Measurable f)
    (hO : f =O[⊤] fun x => 1 + |x|) (hf0 : ∀ x, f x ≤ 0) (h : IsStepPath k ζ q) (hT : q k ≤ T)
    (hj : j ≤ k) (h0 : 0 < ζ j) :
    (ζ j)⁻¹ * stepPathRecursion f T j (fun p => ζ p / ζ j) q ≤ stepPathRecursion f T k ζ q := by
  have hj1 : 1 ≤ (ζ j)⁻¹ := (one_le_inv₀ h0).2 (h.weight_le_one hj)
  calc (ζ j)⁻¹ * stepPathRecursion f T j (fun p => ζ p / ζ j) q
      ≤ (ζ j)⁻¹ * parisiRecursion f (k + 1) (fun p => (ζ j)⁻¹ * ζ p)
          (fun p => √(Function.update q (k + 1) T (p + 1) - q p)) 0 := by
        rw [stepPathRecursion_div_weight_eq hf hO h hT hj h0]
        exact mul_le_mul_of_nonneg_left (parisiRecursion_le_parisiRecursion hf hO hf hO
          (fun _ => le_rfl) _ (fun p _ => (min_le_left _ _).trans_eq (div_eq_inv_mul _ _)) 0)
            (inv_nonneg.2 h0.le)
    _ = parisiRecursion (fun x => (ζ j)⁻¹ * f x) (k + 1) ζ
          (fun p => √(Function.update q (k + 1) T (p + 1) - q p)) 0 :=
        (parisiRecursion_const_mul f _ _ _ _ 0).symm
    _ ≤ stepPathRecursion f T k ζ q := by
        rw [stepPathRecursion_def]
        exact parisiRecursion_le_parisiRecursion (hf.const_mul _) (hO.const_mul_left _) hf hO
          (fun x => by linarith [mul_le_mul_of_nonpos_right hj1 (hf0 x)]) _ (fun _ _ => le_rfl) 0

end SpinGlasses
