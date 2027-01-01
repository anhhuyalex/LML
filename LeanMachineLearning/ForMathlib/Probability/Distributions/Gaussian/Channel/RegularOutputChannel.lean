/-
Copyright (c) 2027 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Analysis.Calculus.LogBoundedDeriv
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Regular output channels

An output channel is a family of probability densities `f · s` on a space of observations, where
the real number `s` is the input. The channel is regular if, for every observation `y`, the function
`f y` has positive bounds `m y` and `M y`, its first two derivatives are at most `C y * f y`, and
one function of these bounds is integrable over the observations.

This is the assumption on the channel of a generalized linear model under which the free entropy
converges to the replica-symmetric formula. A nonlinear function of the input with Gaussian noise
is an example.

## Main definitions

* `ProbabilityTheory.IsRegularOutputChannel`: the assumptions on the channel.

## Main results

* `ProbabilityTheory.IsRegularOutputChannel.integrable_of_le`: functions below the integrable
  function of the bounds are integrable.

## References

* J. Barbier, F. Krzakala, N. Macris, L. Miolane and L. Zdeborová, *Optimal errors and phase
  transitions in high-dimensional generalized linear models*, PNAS (2019), arXiv:1708.03395,
  the hypotheses of Section 4.
-/

public section

open MeasureTheory Real Set

namespace ProbabilityTheory

variable {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} {f : Y → ℝ → ℝ} {C m M : Y → ℝ}

private theorem one_le_one_add_abs_log_add (a b : ℝ) : 1 ≤ 1 + |log a| + |log b| := by
  linarith [abs_nonneg (log a), abs_nonneg (log b)]

/-- **A regular output channel.** The functions `f · s` are probability densities with respect to
`ν`. For every observation `y` the function `f y` is between `m y > 0` and `M y`, and its first two
derivatives are at most `C y * f y`. The function
`(1 + C) ^ 4 * M * (1 + |log m| + |log M|) ^ 2` is integrable. -/
structure IsRegularOutputChannel (ν : Measure Y) (f : Y → ℝ → ℝ) (C m M : Y → ℝ) : Prop where
  measurable_density : Measurable (Function.uncurry f)
  measurable_derivBound : Measurable C
  measurable_lower : Measurable m
  measurable_upper : Measurable M
  hasLogBoundedDerivs : ∀ y, HasLogBoundedDerivs (f y) (C y)
  lower_pos : ∀ y, 0 < m y
  mem_Icc : ∀ y s, f y s ∈ Icc (m y) (M y)
  integral_eq_one : ∀ s, ∫ y, f y s ∂ν = 1
  integrable_bound :
    Integrable (fun y => (1 + C y) ^ 4 * (M y * (1 + |log (m y)| + |log (M y)|) ^ 2)) ν

namespace IsRegularOutputChannel

variable (hf : IsRegularOutputChannel ν f C m M)
include hf

theorem upper_pos (y : Y) : 0 < M y :=
  (hf.lower_pos y).trans_le ((hf.mem_Icc y 0).1.trans (hf.mem_Icc y 0).2)

theorem density_pos (y : Y) (s : ℝ) : 0 < f y s := (hf.lower_pos y).trans_le (hf.mem_Icc y s).1

theorem integrable_density (s : ℝ) : Integrable (fun y => f y s) ν :=
  .of_integral_ne_zero ((hf.integral_eq_one s).trans_ne one_ne_zero)

theorem neZero : NeZero ν := ⟨fun h => by simpa [h] using hf.integral_eq_one 0⟩

theorem derivBound_nonneg (y : Y) : 0 ≤ C y := (hf.hasLogBoundedDerivs y).nonneg

/-- A measurable function of the form `u * M` is integrable if `u` is at most
`(1 + C) ^ 4 * (1 + |log m| + |log M|) ^ 2`. -/
theorem integrable_of_le {u : Y → ℝ} (hu : Measurable u) (hu0 : ∀ y, 0 ≤ u y)
    (h : ∀ y, u y ≤ (1 + C y) ^ 4 * (1 + |log (m y)| + |log (M y)|) ^ 2) :
    Integrable (fun y => u y * M y) ν :=
  hf.integrable_bound.mono' (hu.mul hf.measurable_upper).aestronglyMeasurable
    (.of_forall fun y => by
      rw [norm_of_nonneg (mul_nonneg (hu0 y) (hf.upper_pos y).le)]
      exact (mul_le_mul_of_nonneg_right (h y) (hf.upper_pos y).le).trans_eq (by ring))

theorem measurable_apply (y : Y) : Measurable (f y) := hf.measurable_density.of_uncurry_left

theorem integrable_upper : Integrable M ν := by
  refine (hf.integrable_of_le (u := fun _ => 1) measurable_const (fun _ => zero_le_one)
    fun y => ?_).congr (.of_forall fun y => one_mul _)
  exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith [hf.derivBound_nonneg y]))
    (one_le_pow₀ (one_le_one_add_abs_log_add _ _))

/-- The product of the bound of the score and the bound of the density is integrable. -/
theorem integrable_derivBound_mul_upper : Integrable (fun y => C y * M y) ν := by
  refine hf.integrable_of_le hf.measurable_derivBound hf.derivBound_nonneg fun y => ?_
  have hC := hf.derivBound_nonneg y
  exact ((le_add_of_nonneg_left zero_le_one).trans (le_self_pow₀ (by linarith) (by norm_num))).trans
    (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (one_le_one_add_abs_log_add _ _)))

/-- The integrability condition for the derivative of the free entropy. -/
theorem integrable_sq_mul : Integrable
    (fun y => (1 + C y) ^ 2 * (M y * (1 + |log (m y)| + |log (M y)|))) ν := by
  have h1 := hf.measurable_derivBound
  have h2 := hf.measurable_lower
  have h3 := hf.measurable_upper
  refine (hf.integrable_of_le
    (u := fun y => (1 + C y) ^ 2 * (1 + |log (m y)| + |log (M y)|)) (by fun_prop)
    (fun y => by positivity) fun y => ?_).congr (.of_forall fun y => by ring)
  have hC := hf.derivBound_nonneg y
  have hL := one_le_one_add_abs_log_add (m y) (M y)
  exact mul_le_mul (pow_le_pow_right₀ (by linarith) (by norm_num))
    (le_self_pow₀ hL two_ne_zero) (by positivity) (by positivity)

/-- The fourth moment of the bound of the score. -/
theorem integrable_pow_four_mul : Integrable (fun y => C y ^ 4 * M y) ν := by
  refine hf.integrable_of_le (hf.measurable_derivBound.pow_const 4)
    (fun y => by positivity) fun y => ?_
  have hC := hf.derivBound_nonneg y
  have hL := one_le_one_add_abs_log_add (m y) (M y)
  exact (pow_le_pow_left₀ hC (by linarith) 4).trans
    (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hL))

/-- The second moment of the logarithm of the density. -/
theorem integrable_mul_sq_log :
    Integrable (fun y => M y * (|log (m y)| + |log (M y)|) ^ 2) ν := by
  have h2 := hf.measurable_lower
  have h3 := hf.measurable_upper
  refine (hf.integrable_of_le (u := fun y => (|log (m y)| + |log (M y)|) ^ 2) (by fun_prop)
    (fun y => by positivity) fun y => ?_).congr (.of_forall fun y => mul_comm _ _)
  exact (pow_le_pow_left₀ (by positivity) (by linarith) 2).trans
    (le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by linarith [hf.derivBound_nonneg y])))

/-- The first moment of the logarithm of the density. -/
theorem integrable_mul_log : Integrable (fun y => M y * (|log (m y)| + |log (M y)|)) ν := by
  have h2 := hf.measurable_lower
  have h3 := hf.measurable_upper
  refine (hf.integrable_of_le (u := fun y => |log (m y)| + |log (M y)|) (by fun_prop)
    (fun y => by positivity) fun y => ?_).congr (.of_forall fun y => mul_comm _ _)
  have hL := one_le_one_add_abs_log_add (m y) (M y)
  exact ((by linarith : _ ≤ 1 + |log (m y)| + |log (M y)|).trans
    (le_self_pow₀ hL two_ne_zero)).trans
      (le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by linarith [hf.derivBound_nonneg y])))

/-- The integrability condition for the variance of the log-partition function. -/
theorem integrable_derivBound_mul : Integrable
    (fun y => C y * M y * (|log (m y)| + |log (M y)| + C y)) ν := by
  have h1 := hf.measurable_derivBound
  have h2 := hf.measurable_lower
  have h3 := hf.measurable_upper
  refine (hf.integrable_of_le (u := fun y => C y * (|log (m y)| + |log (M y)| + C y))
    (by fun_prop) (fun y => ?_) fun y => ?_).congr (.of_forall fun y => by ring)
  · have hC := hf.derivBound_nonneg y
    positivity
  have hC := hf.derivBound_nonneg y
  have hL := one_le_one_add_abs_log_add (m y) (M y)
  calc C y * (|log (m y)| + |log (M y)| + C y)
      ≤ (1 + C y) * ((1 + C y) * (1 + |log (m y)| + |log (M y)|)) := by
        refine mul_le_mul (by linarith) ?_ (by positivity) (by linarith)
        nlinarith [mul_nonneg hC (sub_nonneg.2 hL)]
    _ = (1 + C y) ^ 2 * (1 + |log (m y)| + |log (M y)|) := by ring
    _ ≤ _ := mul_le_mul (pow_le_pow_right₀ (by linarith) (by norm_num))
        (le_self_pow₀ hL two_ne_zero) (by positivity) (by positivity)

end IsRegularOutputChannel

end ProbabilityTheory
