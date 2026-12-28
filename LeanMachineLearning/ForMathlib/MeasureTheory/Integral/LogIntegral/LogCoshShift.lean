/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Analysis.Calculus.ParametricIntegral
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.Tanh
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.TanhSigmoid
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Moment.MeanAbsoluteDeviation
import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.Bernstein

/-!
# The mean of `log (2 cosh)` as a function of a shift

For a finite measure `μ` and an integrable `g`, the function
`Λ y = ∫ log (2 cosh (g a + y)) dμ` is the cumulant function of a two-state spin in the random
field `g`. For a probability measure it appears as the single-site free entropy of every mean-field
model with random fields (Krzakala--Zdeborová, Section 2.2; Curie--Weiss is `μ = δ`).

* `MeasureTheory.hasDerivAt_integral_log_two_mul_cosh_add`: `Λ' y = ∫ tanh (g a + y) dμ`.
* `MeasureTheory.integral_log_two_mul_cosh_add_ge`: the tangent line of `Λ` lies below `Λ`.
* `MeasureTheory.integral_log_two_mul_cosh_add_le`,
  `MeasureTheory.abs_sub_integral_abs_le_integral_log_two_mul_cosh_add`: for a probability measure,
  `|y| - ∫ |g| dμ ≤ Λ y ≤ log 2 + ∫ |g| dμ + |y|`.
* `MeasureTheory.mul_add_integral_abs_sub_log_two_le_integral_log_cosh`: a lower bound for the mean
  of `log (cosh (x + y))` for a symmetric law, with a linear term in `y`.
* `MeasureTheory.exists_integral_tanh_add_eq`: `∫ tanh (g a + y) dμ` takes every value in `(-1, 1)`.
-/

@[expose] public section

open MeasureTheory Filter Topology

namespace MeasureTheory

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ] {g : α → ℝ}

theorem integrable_log_two_mul_cosh_add (hg : Integrable g μ) (y : ℝ) :
    Integrable (fun a => Real.log (2 * Real.cosh (g a + y))) μ := by
  refine Integrable.mono' ((integrable_const (Real.log 2 + |y|)).add hg.abs)
    (Real.continuous_log_two_mul_cosh.comp_aestronglyMeasurable
      (hg.aestronglyMeasurable.add aestronglyMeasurable_const)) (Eventually.of_forall fun a => ?_)
  refine (Real.abs_log_two_mul_cosh_le _).trans ?_
  have := abs_add_le (g a) y
  simp only [Pi.add_apply]
  linarith

theorem integrable_tanh_add (hg : AEStronglyMeasurable g μ) (y : ℝ) :
    Integrable (fun a => Real.tanh (g a + y)) μ := by
  refine Integrable.mono' (integrable_const (1 : ℝ))
    (Real.continuous_tanh.comp_aestronglyMeasurable (hg.add aestronglyMeasurable_const))
    (Eventually.of_forall fun a => ?_)
  simpa using (Real.abs_tanh_lt_one _).le

/-- **The derivative of the mean of `log (2 cosh)` in the shift** is the mean of `tanh`. -/
theorem hasDerivAt_integral_log_two_mul_cosh_add (hg : Integrable g μ) (y : ℝ) :
    HasDerivAt (fun y => ∫ a, Real.log (2 * Real.cosh (g a + y)) ∂μ)
      (∫ a, Real.tanh (g a + y) ∂μ) y := by
  refine hasDerivAt_integral_of_norm_deriv_le_const
    (F := fun y a => Real.log (2 * Real.cosh (g a + y)))
    (F' := fun y a => Real.tanh (g a + y)) 1
    (fun x => Real.continuous_log_two_mul_cosh.comp_aestronglyMeasurable
      (hg.aestronglyMeasurable.add aestronglyMeasurable_const))
    (integrable_log_two_mul_cosh_add hg y)
    (Eventually.of_forall fun a x => by simpa using (Real.abs_tanh_lt_one _).le)
    (Eventually.of_forall fun a x => ?_)
  exact (Real.hasDerivAt_log_two_mul_cosh (g a + x)).comp_const_add (g a) x

/-- **Tangent inequality** for `Λ y = ∫ log (2 cosh (g a + y)) dμ`: `Λ` lies above its tangent
lines, as `Λ' = ∫ tanh (g a + y) dμ`. -/
theorem integral_log_two_mul_cosh_add_ge (hg : Integrable g μ) (y₀ y : ℝ) :
    ∫ a, Real.log (2 * Real.cosh (g a + y₀)) ∂μ + (y - y₀) * ∫ a, Real.tanh (g a + y₀) ∂μ ≤
      ∫ a, Real.log (2 * Real.cosh (g a + y)) ∂μ := by
  have h1 := integrable_log_two_mul_cosh_add hg y₀
  have h2 := (integrable_tanh_add hg.aestronglyMeasurable y₀).const_mul (y - y₀)
  rw [← integral_const_mul, ← integral_add h1 h2]
  refine integral_mono (h1.add h2) (integrable_log_two_mul_cosh_add hg y) fun a => ?_
  have := Real.log_two_mul_cosh_add_tanh_mul_sub_le (g a + y₀) (g a + y)
  nlinarith [this]

theorem continuous_integral_tanh_add (hg : AEStronglyMeasurable g μ) :
    Continuous fun y => ∫ a, Real.tanh (g a + y) ∂μ := by
  refine continuous_of_dominated (bound := fun _ => 1)
    (fun y => (integrable_tanh_add hg y).1)
    (fun y => Eventually.of_forall fun a => by simpa using (Real.abs_tanh_lt_one _).le)
    (integrable_const _) (Eventually.of_forall fun a => ?_)
  exact Real.continuous_tanh.comp (continuous_const.add continuous_id)

section Probability

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ] {g : α → ℝ}

/-- `Λ y ≤ log 2 + ∫ |g| dμ + |y|` for the mean `Λ` of `log (2 cosh)` over a probability measure. -/
theorem integral_log_two_mul_cosh_add_le (hg : Integrable g μ) (y : ℝ) :
    ∫ a, Real.log (2 * Real.cosh (g a + y)) ∂μ ≤ Real.log 2 + ∫ a, |g a| ∂μ + |y| := by
  calc ∫ a, Real.log (2 * Real.cosh (g a + y)) ∂μ
      ≤ ∫ a, (|g a| + (Real.log 2 + |y|)) ∂μ := by
        refine integral_mono (integrable_log_two_mul_cosh_add hg y)
          (hg.abs.add (integrable_const _)) fun a => ?_
        linarith [le_of_abs_le (Real.abs_log_two_mul_cosh_le (g a + y)), abs_add_le (g a) y]
    _ = Real.log 2 + ∫ a, |g a| ∂μ + |y| := by
        rw [integral_add hg.abs (integrable_const _), integral_const, probReal_univ, one_smul]
        ring

/-- `|y| - ∫ |g| dμ ≤ Λ y` for the mean `Λ` of `log (2 cosh)` over a probability measure. -/
theorem abs_sub_integral_abs_le_integral_log_two_mul_cosh_add (hg : Integrable g μ) (y : ℝ) :
    |y| - ∫ a, |g a| ∂μ ≤ ∫ a, Real.log (2 * Real.cosh (g a + y)) ∂μ := by
  calc |y| - ∫ a, |g a| ∂μ = ∫ a, (|y| - |g a|) ∂μ := by
        rw [integral_sub (integrable_const _) hg.abs, integral_const, probReal_univ, one_smul]
    _ ≤ ∫ a, Real.log (2 * Real.cosh (g a + y)) ∂μ := by
        refine integral_mono ((integrable_const _).sub hg.abs)
          (integrable_log_two_mul_cosh_add hg y) fun a => ?_
        have h := abs_sub_abs_le_abs_sub y (-g a)
        rw [abs_neg, sub_neg_eq_add, add_comm y] at h
        exact h.trans (Real.abs_le_log_two_mul_cosh _)

/-- **A lower bound with a linear term for a symmetric law.** Let `μ` be a symmetric
probability law on `ℝ` with a finite mean, and let `|m| ≤ 1`. Then
`y m + (1 - |m|) ∫ |x| dμ - log 2 ≤ ∫ log (cosh (x + y)) dμ` for every `y`. -/
theorem mul_add_integral_abs_sub_log_two_le_integral_log_cosh {μ : Measure ℝ}
    [IsProbabilityMeasure μ] [μ.IsNegInvariant] (hμ : Integrable (fun x => x) μ) {m : ℝ}
    (hm : |m| ≤ 1) (y : ℝ) : y * m + (1 - |m|) * ∫ x, |x| ∂μ - Real.log 2 ≤
      ∫ x, Real.log (Real.cosh (x + y)) ∂μ := by
  have hi : Integrable (fun x => x + y) μ := hμ.add (integrable_const y)
  -- the mean of `|x + y|` is at least `|y|` and at least the mean of `|x|`
  have h1 : |y| ≤ ∫ x, |x + y| ∂μ := by
    have h := abs_integral_le_integral_abs (f := fun x => x + y) (μ := μ)
    have h0 : ∫ x, x ∂μ = 0 := by
      have := integral_neg_eq_self (fun x : ℝ => x) μ
      rw [integral_neg] at this
      linarith
    rwa [integral_add hμ (integrable_const y), h0, zero_add, integral_const, probReal_univ,
      one_smul] at h
  have h2 : ∫ x, |x| ∂μ ≤ ∫ x, |x + y| ∂μ := by
    simpa only [Real.norm_eq_abs, add_comm y] using integral_norm_le_integral_norm_const_add hμ y
  have h3 : ∫ x, |x + y| ∂μ ≤ Real.log 2 + ∫ x, Real.log (Real.cosh (x + y)) ∂μ := by
    have h := integrable_log_two_mul_cosh_add hμ y
    have h' : Integrable (fun x => Real.log (Real.cosh (x + y))) μ := by
      refine (h.sub (integrable_const (Real.log 2))).congr (.of_forall fun x => ?_)
      simp [Real.log_two_mul_cosh]
    refine (integral_mono hi.abs h fun x => Real.abs_le_log_two_mul_cosh (x + y)).trans_eq ?_
    simp only [Real.log_two_mul_cosh]
    rw [integral_add (integrable_const _) h', integral_const, probReal_univ, one_smul]
  have h4 : y * m ≤ |m| * |y| := by
    rw [mul_comm, ← abs_mul]
    exact le_abs_self _
  linarith [mul_le_mul_of_nonneg_left h1 (abs_nonneg m),
    mul_le_mul_of_nonneg_left h2 (sub_nonneg.2 hm)]

theorem tendsto_integral_tanh_add_atTop (hg : AEStronglyMeasurable g μ) :
    Tendsto (fun y => ∫ a, Real.tanh (g a + y) ∂μ) atTop (𝓝 1) := by
  have := tendsto_integral_filter_of_dominated_convergence (μ := μ) (l := atTop)
    (F := fun y a => Real.tanh (g a + y)) (f := fun _ => (1 : ℝ)) (bound := fun _ => 1)
    (Eventually.of_forall fun y => (integrable_tanh_add hg y).1)
    (Eventually.of_forall fun y => Eventually.of_forall fun a => by
      simpa using (Real.abs_tanh_lt_one _).le)
    (integrable_const _)
    (Eventually.of_forall fun a => Real.tendsto_tanh_atTop.comp
      (tendsto_atTop_add_const_left atTop (g a) tendsto_id))
  simpa using this

theorem tendsto_integral_tanh_add_atBot (hg : AEStronglyMeasurable g μ) :
    Tendsto (fun y => ∫ a, Real.tanh (g a + y) ∂μ) atBot (𝓝 (-1)) := by
  have := tendsto_integral_filter_of_dominated_convergence (μ := μ) (l := atBot)
    (F := fun y a => Real.tanh (g a + y)) (f := fun _ => (-1 : ℝ)) (bound := fun _ => 1)
    (Eventually.of_forall fun y => (integrable_tanh_add hg y).1)
    (Eventually.of_forall fun y => Eventually.of_forall fun a => by
      simpa using (Real.abs_tanh_lt_one _).le)
    (integrable_const _)
    (Eventually.of_forall fun a => Real.tendsto_tanh_atBot.comp
      (tendsto_atBot_add_const_left atBot (g a) tendsto_id))
  simpa using this

/-- Every value in `(-1, 1)` is the mean of `tanh (g a + y)` for some shift `y`. -/
theorem exists_integral_tanh_add_eq (hg : AEStronglyMeasurable g μ) {m : ℝ} (hm : |m| < 1) :
    ∃ y, ∫ a, Real.tanh (g a + y) ∂μ = m := by
  obtain ⟨hm1, hm2⟩ := abs_lt.1 hm
  obtain ⟨b, hb⟩ := ((tendsto_order.1 (tendsto_integral_tanh_add_atTop hg)).1 m hm2).exists
  obtain ⟨a, ha⟩ := ((tendsto_order.1 (tendsto_integral_tanh_add_atBot hg)).2 m hm1).exists
  exact mem_range_of_exists_le_of_exists_ge (continuous_integral_tanh_add hg) ⟨a, ha.le⟩ ⟨b, hb.le⟩

end Probability

end MeasureTheory
