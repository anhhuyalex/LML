/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Analysis.Calculus.ParametricIntegral
public import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.Tanh
public import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.TanhSigmoid
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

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
* `MeasureTheory.exists_integral_tanh_add_eq`: `∫ tanh (g a + y) dμ` takes every value in `(-1, 1)`.
-/

@[expose] public section

open MeasureTheory Filter Topology

namespace Real

/-- The tangent line of `log (2 cosh)` at `x` lies below the graph. -/
theorem log_two_mul_cosh_add_tanh_mul_sub_le (x y : ℝ) :
    Real.log (2 * Real.cosh x) + Real.tanh x * (y - x) ≤ Real.log (2 * Real.cosh y) := by
  simp only [Real.log_two_mul_cosh]
  linarith [Real.log_cosh_add_tanh_mul_sub_le_log_cosh x y]

/-- `log (2 cosh)` is `1`-Lipschitz. -/
theorem abs_log_two_mul_cosh_sub_le (x y : ℝ) :
    |Real.log (2 * Real.cosh x) - Real.log (2 * Real.cosh y)| ≤ |x - y| := by
  have key (x y : ℝ) : Real.log (2 * Real.cosh x) - Real.log (2 * Real.cosh y) ≤ |x - y| := by
    have h : |Real.tanh x * (x - y)| ≤ |x - y| := by
      rw [abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) (Real.abs_tanh_lt_one x).le
    linarith [log_two_mul_cosh_add_tanh_mul_sub_le x y, le_abs_self (Real.tanh x * (x - y))]
  exact abs_sub_le_iff.2 ⟨key x y, abs_sub_comm x y ▸ key y x⟩

/-- `log (2 cosh)` is `1`-Lipschitz, as a statement about the function. -/
theorem lipschitzWith_log_two_mul_cosh :
    LipschitzWith 1 fun x : ℝ => Real.log (2 * Real.cosh x) :=
  .of_dist_le_mul fun x y => by simpa [Real.dist_eq] using abs_log_two_mul_cosh_sub_le x y

/-- The function `log cosh` has the Lipschitz constant `1`. -/
theorem lipschitzWith_log_cosh : LipschitzWith 1 fun x => Real.log (Real.cosh x) := by
  have e : (fun x => Real.log (Real.cosh x)) = fun x => Real.log (2 * Real.cosh x) - Real.log 2 :=
    funext fun x => by rw [Real.log_mul two_ne_zero (Real.cosh_pos x).ne']; ring
  rw [e]
  exact .of_dist_le_mul fun x y => by
    simpa using lipschitzWith_log_two_mul_cosh.dist_le_mul x y

theorem continuous_log_two_mul_cosh : Continuous fun x : ℝ => Real.log (2 * Real.cosh x) :=
  (continuous_const.mul Real.continuous_cosh).log fun x => (mul_pos two_pos (Real.cosh_pos x)).ne'

/-- `0 ≤ log (2 cosh x) ≤ log 2 + |x|`. -/
theorem abs_log_two_mul_cosh_le (x : ℝ) : |Real.log (2 * Real.cosh x)| ≤ Real.log 2 + |x| := by
  have h0 : 0 ≤ Real.log (2 * Real.cosh x) := by
    rw [Real.log_two_mul_cosh]
    exact add_nonneg (Real.log_nonneg one_le_two) (Real.log_cosh_nonneg x)
  rw [abs_of_nonneg h0, Real.log_two_mul_cosh]
  exact by linarith [Real.log_cosh_le_abs x]

/-- `|x| ≤ log (2 cosh x)`. -/
theorem abs_le_log_two_mul_cosh (x : ℝ) : |x| ≤ Real.log (2 * Real.cosh x) := by
  have h2 : 0 < 2 * Real.cosh x := mul_pos two_pos (Real.cosh_pos x)
  rw [Real.le_log_iff_exp_le h2, Real.cosh_eq]
  have h3 := Real.exp_pos x
  have h4 := Real.exp_pos (-x)
  rcases abs_cases x with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> linarith

end Real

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
