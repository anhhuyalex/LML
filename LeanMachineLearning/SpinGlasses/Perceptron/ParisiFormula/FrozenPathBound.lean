/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Hyperbolic.GaussianCosh
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Hyperbolic.GaussianCoshRpow
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.FieldFunctionalVariation
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.MonotonePath
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.ReplicaSymmetryLowDensity
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.TwoValuePath
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.ChangeOfVariables
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.StandardVector.GaussianPiExp

/-!
# The bound from the overlap path with the values `0` and `1`

Let `0 < m < 1`. The overlap path with the value `0` on `[0, m)` and the value `1` on `[m, 1)`
describes a model that splits into independent clusters of one configuration each. This file
evaluates the variational functional of the Ising perceptron at this path. It gives

`𝒫(α) ≤ (α / m) log 𝔼 exp (m f(G)) + ((1 - m) / m) log 2`

for every measurable activation of linear growth. For `m = 1` the right side would be the annealed
value `α log 𝔼 exp f(G)`, which is the value of the constant path `0`.

## Main results

* `SpinGlasses.isingEntropy_zero_top`: the entropy of a path with the values `0` and `v`, as a
  supremum over one number.
* `SpinGlasses.isingEntropy_zero_one_le`: the entropy of the path is at most `((1 - m) / m) log 2`.
* `SpinGlasses.perceptronParisiValue_le_div_mul_log_integral_exp_mul`: the bound.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Asymptotics Filter Topology Set

namespace SpinGlasses

variable {f : ℝ → ℝ} {α a b m v : ℝ}

/-- The recursion at the path with the value `0` on `[0, m)` and the value `b` on `[m, 1)`, with the
total variance `b`, is `m⁻¹ log 𝔼 exp (m f(√b G))`. -/
theorem stepPathRecursion_zero_top (f : ℝ → ℝ) (hm : m ≠ 0) (b : ℝ) :
    stepPathRecursion f b 2 (twoValues m 1) (twoValues 0 b) =
      m⁻¹ * Real.log (∫ y, Real.exp (m * f (√b * y)) ∂gaussianReal 0 1) := by
  simp [stepPathRecursion_def, parisiRecursion_succ, parisiRecursion_zero, logMeanExp_of_ne_zero hm]

/-- The path as a function. -/
theorem stepPath_zero_top (m b : ℝ) :
    stepPath 2 (twoValues m 1) (twoValues 0 b) = (Ici m).indicator fun _ => b :=
  funext fun u => by simp [stepPath_def, Finset.sum_range_succ, indicator_apply]

/-- The integral of the path over `[m, 1]`. -/
private theorem integral_stepPath_zero_top (hm : m ≤ 1) (b : ℝ) :
    ∫ u in m..1, stepPath 2 (twoValues m 1) (twoValues 0 b) u = (1 - m) * b := by
  rw [intervalIntegral.integral_congr (g := fun _ => b) fun u hu => ?_]
  · simp
  · rw [uIcc_of_le hm] at hu
    simp only [stepPath_zero_top]
    exact indicator_of_mem (mem_Ici.2 hu.1) _

/-- The integral of the product of the path with the values `0` and `b` and another function. -/
private theorem integral_stepPath_zero_top_mul (hm : m ∈ Ioo (0 : ℝ) 1) (hb : 0 ≤ b) {q : ℝ → ℝ}
    (hq : IntervalIntegrable q volume 0 1) :
    ∫ u in (0 : ℝ)..1, stepPath 2 (twoValues m 1) (twoValues 0 b) u * q u =
      b * ∫ u in m..1, q u := by
  rw [(isStepPath_twoValues_weight hm le_rfl hb).integral_mul_eq_sum_tail hq]
  simp [Finset.sum_range_succ]

/-- **The field functional** at the field path with the values `0` on `[0, m)` and `b` on `[m, 1)`
is `m⁻¹ log 𝔼 cosh(√b G) ^ m - b / 2`. -/
theorem isingFieldFunctional_zero_top (hm : m ≠ 0) (b : ℝ) :
    isingFieldFunctional 2 (twoValues m 1) (twoValues 0 b) =
      m⁻¹ * Real.log (∫ y, Real.cosh (√b * y) ^ m ∂gaussianReal 0 1) - b / 2 := by
  have e (y : ℝ) : Real.exp (m * (Real.log (Real.cosh (√b * y)) - b / 2)) =
      Real.exp (-(m * b / 2)) * Real.cosh (√b * y) ^ m := by
    rw [Real.rpow_def_of_pos (Real.cosh_pos _), ← Real.exp_add]
    ring_nf
  have hpos := integral_cosh_rpow_gaussianReal_pos (m := 0) (v := 1) m √b 0
  simp only [add_zero] at hpos
  simp only [isingFieldFunctional_def, twoValues_two]
  rw [stepPathRecursion_zero_top _ hm b]
  simp only [e, integral_const_mul]
  rw [Real.log_mul (Real.exp_pos _).ne' hpos.ne', Real.log_exp]
  field_simp
  ring

/-- **The entropy of the path** with the value `0` on `[0, m)` and the value `v ≥ 0` on `[m, 1)` is
a supremum over one number `b ≥ 0`, the value on `[m, 1)` of the field path. For a field path `h`
with the mean `b` on `[m, 1)`, the path with the values `0` and `b` has a larger field functional
and the same pairing with the overlap path. -/
theorem isingEntropy_zero_top (hm : m ∈ Ioo (0 : ℝ) 1) (hv : 0 ≤ v) :
    isingEntropy (stepPath 2 (twoValues m 1) (twoValues 0 v)) = ⨆ b : Ici (0 : ℝ),
      ((m⁻¹ * Real.log (∫ y, Real.cosh (√(b : ℝ) * y) ^ m ∂gaussianReal 0 1) -
        b * (1 - (1 - m) * v) / 2 : ℝ) : EReal) := by
  refine le_antisymm (iSup₂_le fun k ζ => iSup₂_le fun h hh => ?_) (iSup_le fun b => ?_)
  · have hi := hh.monotone_stepPath.intervalIntegrable (μ := volume) (a := 0) (b := 1)
    have hsub {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) :
        IntervalIntegrable (stepPath k ζ h) volume s t :=
      hi.mono_set (uIcc_subset_uIcc (Icc_subset_uIcc hs) (Icc_subset_uIcc ht))
    have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    have hm' : m ∈ Icc (0 : ℝ) 1 := ⟨hm.1.le, hm.2.le⟩
    have hm1 : 0 < 1 - m := sub_pos.2 hm.2
    set t := ∫ u in m..1, stepPath k ζ h u with ht
    have ht0 : 0 ≤ t := intervalIntegral.integral_nonneg hm.2.le fun u _ => hh.stepPath_nonneg u
    have hb : 0 ≤ t / (1 - m) := by positivity
    have hbt : (1 - m) * (t / (1 - m)) = t := mul_div_cancel₀ _ hm1.ne'
    have hp := isStepPath_twoValues_weight hm le_rfl hb
    have hle : t ≤ ∫ u in (0 : ℝ)..1, stepPath k ζ h u := by
      rw [← intervalIntegral.integral_add_adjacent_intervals (hsub h0 hm')
        (hsub hm' ⟨zero_le_one, le_rfl⟩)]
      exact le_add_of_nonneg_left
        (intervalIntegral.integral_nonneg hm.1.le fun u _ => hh.stepPath_nonneg u)
    have h1 := isingFieldFunctional_le_of_forall_integral_le hp hh (hp.integral_le_of_forall_node
      (hh.monotone_stepPath.monotoneOn _) hi fun j hj => by
        interval_cases j
        · have h2 := integral_stepPath_zero_top_mul hm hb (q := fun _ => 1) intervalIntegrable_const
          simp only [mul_one, intervalIntegral.integral_const, smul_eq_mul] at h2
          simp only [twoValues_zero]
          rw [h2, mul_comm, hbt]
          exact hle
        · simp only [twoValues_one]
          rw [integral_stepPath_zero_top hm.2.le, hbt]
        · simp)
    refine le_iSup_of_le ⟨t / (1 - m), hb⟩ (EReal.coe_le_coe_iff.2 ?_)
    rw [isingFieldFunctional_zero_top hm.1.ne'] at h1
    simp only [mul_comm (stepPath k ζ h _)]
    rw [integral_stepPath_zero_top_mul hm hv hi, ← ht]
    linear_combination h1 - v / 2 * hbt
  · refine le_of_eq_of_le ?_
      (le_stepPathConjugate _ _ (isStepPath_twoValues_weight hm le_rfl b.property))
    have hi := (isStepPath_twoValues_weight hm le_rfl hv).monotone_stepPath.intervalIntegrable
      (μ := volume) (a := 0) (b := 1)
    rw [integral_stepPath_zero_top_mul hm b.property hi, integral_stepPath_zero_top hm.2.le,
      isingFieldFunctional_zero_top hm.1.ne', EReal.coe_eq_coe_iff]
    ring

/-- **The entropy of the path with the values `0` and `1`** is at most `((1 - m) / m) log 2`. -/
theorem isingEntropy_zero_one_le (hm : m ∈ Ioo (0 : ℝ) 1) :
    isingEntropy (stepPath 2 (twoValues m 1) (twoValues 0 1)) ≤
      (((1 - m) / m * Real.log 2 : ℝ) : EReal) := by
  rw [isingEntropy_zero_top hm zero_le_one]
  refine iSup_le fun b => EReal.coe_le_coe_iff.2 ?_
  have h0 := integral_cosh_rpow_gaussianReal_pos (m := 0) (v := 1) m √(b : ℝ) 0
  simp only [add_zero] at h0
  have h1 := Real.log_le_log h0
    (integral_cosh_rpow_gaussianReal_le hm.1.le hm.2.le √(b : ℝ))
  rw [Real.sq_sqrt b.property, Real.log_mul (by positivity) (Real.exp_pos _).ne',
    Real.log_rpow two_pos, Real.log_exp] at h1
  have hm0 := hm.1
  refine (sub_le_sub_right (mul_le_mul_of_nonneg_left h1 (inv_pos.2 hm0).le) _).trans_eq ?_
  field_simp
  ring

/-- **The bound from the path with the values `0` and `1`:** for `0 < m < 1` the variational value
of the Ising perceptron is at most `(α / m) log 𝔼 exp (m f(G)) + ((1 - m) / m) log 2`. -/
theorem perceptronParisiValue_le_div_mul_log_integral_exp_mul (hf : Measurable f)
    (hO : f =O[⊤] fun x => 1 + |x|) (hα : 0 ≤ α) (hm : m ∈ Ioo (0 : ℝ) 1) :
    perceptronParisiValue f α ≤ α / m * Real.log (∫ y, Real.exp (m * f y) ∂gaussianReal 0 1) +
      (1 - m) / m * Real.log 2 := by
  have h := perceptronParisiValue_le_stepPathRecursion_add_isingEntropy hf hO hα
    (isStepPath_twoValues_weight hm le_rfl zero_le_one) (by simp)
  have h1 := h.trans (add_le_add_right (isingEntropy_zero_one_le hm) _)
  rw [stepPathRecursion_zero_top f hm.1.ne', ← EReal.coe_add, EReal.coe_le_coe_iff] at h1
  simpa [div_eq_mul_inv, mul_assoc] using h1

end SpinGlasses
