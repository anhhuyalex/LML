/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.LogIntegral.LogIntegralExp
public import Mathlib.Probability.Moments.IntegrableExpMul
public import Mathlib.Probability.Moments.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Probability.Moments.SubGaussian
public import TauCeti.Probability.Moments.Convex
import TauCeti.Analysis.Real.Sqrt

/-!
# Convexity of the cumulant-generating function

For a random variable `X` on a measure space, the cumulant-generating function
`t ↦ log 𝔼 exp (t X)` is convex on the interval `integrableExpSet X μ` where the exponential
moments are finite.  This is Hölder's inequality `𝔼 exp ((a s + b t) X) ≤ (𝔼 exp (s X))^a
(𝔼 exp (t X))^b` for `a + b = 1`.

## Main declarations

* `ProbabilityTheory.mgf_add_le_rpow_mul_rpow`: the Hölder inequality for the moment-generating
  function.
* `ProbabilityTheory.monotoneOn_inv_mul_cgf_sub_log_real`: `t ↦ t⁻¹ (cgf X μ t - log (μ univ))` is
  nondecreasing, for every finite measure.
* `ProbabilityTheory.integral_rpow_eq_mgf_log` and
  `ProbabilityTheory.convexOn_log_integral_rpow`: the same for the real moments `t ↦ log 𝔼 Z^t` of a
  positive random variable `Z`.
* `ProbabilityTheory.integral_le_add_sqrt_of_forall_mgf_le`: a bound for the mean from bounds for
  the exponential moments.
* `ProbabilityTheory.mul_integral_le_cgf`: Jensen lower bound `t * 𝔼 X ≤ cgf X μ t`, and its case
  `t = 1`, `MeasureTheory.integral_le_log_integral_exp`: `∫ A dμ ≤ log ∫ exp A dμ`.
* `ConvexOn.le_log_integral_exp_comp_add`: `f x ≤ log 𝔼 exp f(x + X)` for a convex continuous `f` on
  a Banach space and an integrable `X` with mean `0`.
* `ProbabilityTheory.mul_integral_abs_le_log_two_add_max_cgf`: the bound
  `t 𝔼|X| ≤ log 2 + max (cgf X μ t) (cgf X μ (-t))` for `t ≥ 0`.
* `ProbabilityTheory.mul_integral_max_zero_le_log_two_add_max_cgf`: the bound
  `t 𝔼 X⁺ ≤ log 2 + max (cgf X μ t) 0` for `t ≥ 0`.
* `ProbabilityTheory.cgf_add_const`: translation `cgf (X + c) μ t = cgf X μ t + t * c`.
* `ProbabilityTheory.cgf_sandwich_of_hasSubgaussianMGF`: quadratic sandwich
  `t * 𝔼 X ≤ cgf X μ t ≤ t * 𝔼 X + c * t² / 2` for centered sub-Gaussian variables.
-/

@[expose] public section

open MeasureTheory Real
open scoped ENNReal NNReal

namespace ProbabilityTheory

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → ℝ}

/-- **Hölder's inequality for the moment-generating function:** for `a, b ≥ 0` with `a + b = 1`,
`mgf X μ (a s + b t) ≤ (mgf X μ s) ^ a * (mgf X μ t) ^ b` when both exponential moments are
finite. (The endpoint cases `a = 0` and `b = 0` are equalities.) -/
theorem mgf_add_le_rpow_mul_rpow {a b s t : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (hs : Integrable (fun ω => Real.exp (s * X ω)) μ)
    (ht : Integrable (fun ω => Real.exp (t * X ω)) μ) :
    mgf X μ (a * s + b * t) ≤ mgf X μ s ^ a * mgf X μ t ^ b := by
  rcases ha.eq_or_lt with rfl | ha
  · obtain rfl : b = 1 := by linarith
    simp
  rcases hb.eq_or_lt with rfl | hb
  · obtain rfl : a = 1 := by linarith
    simp
  have h := integral_exp_add_le_rpow_mul_rpow ha hb hab hs ht
  simp only [mgf, add_mul, mul_assoc]
  exact h

/-- The real moment `∫ Z^t` of a positive random variable is the moment-generating function of
`log Z` at `t`. -/
theorem integral_rpow_eq_mgf_log {Z : Ω → ℝ} (hZ : ∀ᵐ ω ∂μ, 0 < Z ω) (t : ℝ) :
    ∫ ω, Z ω ^ t ∂μ = mgf (fun ω => Real.log (Z ω)) μ t := by
  refine integral_congr_ae ?_
  filter_upwards [hZ] with ω hω
  rw [Real.rpow_def_of_pos hω, mul_comm]

/-- **Convexity of the log real moments:** for a positive random variable `Z`, the map
`t ↦ log ∫ Z^t ∂μ` is convex on the interval where `Z^t` is integrable. -/
theorem convexOn_log_integral_rpow {Z : Ω → ℝ}
    (hZ : ∀ᵐ ω ∂μ, 0 < Z ω) :
    ConvexOn ℝ (integrableExpSet (fun ω => Real.log (Z ω)) μ)
      (fun t => Real.log (∫ ω, Z ω ^ t ∂μ)) := by
  have h := TauCeti.convexOn_cgf (μ := μ) (X := fun ω => Real.log (Z ω))
  refine h.congr fun t _ => ?_
  rw [cgf, integral_rpow_eq_mgf_log hZ]

/-- Jensen lower bound for the cumulant-generating function: `t * 𝔼 X ≤ cgf X μ t`. -/
theorem mul_integral_le_cgf [IsProbabilityMeasure μ] (hX : Integrable X μ) {t : ℝ}
    (hint : Integrable (fun ω => Real.exp (t * X ω)) μ) :
    t * ∫ ω, X ω ∂μ ≤ cgf X μ t := by
  have hj := convexOn_exp.map_integral_le (μ := μ)
    continuous_exp.continuousOn isClosed_univ (ae_of_all _ fun _ => Set.mem_univ _)
    (hX.const_mul t) hint
  have hl := Real.log_le_log (Real.exp_pos _) hj
  simpa only [integral_const_mul, Real.log_exp, cgf, mgf] using hl

/-- **From exponential moments to the mean**: if `𝔼 exp (t X) ≤ K exp (t m + v t² / 2)` for all
`t ≥ 0`, where `K ≥ 1`, then `𝔼 X ≤ m + √(2 v log K)`. For a supremum of sub-Gaussian variables `K`
is the number of the variables. -/
theorem integral_le_add_sqrt_of_forall_mgf_le [IsProbabilityMeasure μ] (hX : Integrable X μ)
    {K m v : ℝ} (hK : 1 ≤ K) (hv : 0 ≤ v)
    (hint : ∀ t, 0 ≤ t → Integrable (fun ω => Real.exp (t * X ω)) μ)
    (h : ∀ t, 0 ≤ t → mgf X μ t ≤ K * Real.exp (t * m + v * t ^ 2 / 2)) :
    ∫ ω, X ω ∂μ ≤ m + √(2 * v * Real.log K) := by
  rw [← sub_le_iff_le_add', TauCeti.le_sqrt_two_mul_iff_forall_mul_le (Real.log_nonneg hK) hv]
  intro t ht
  have h₁ := (mul_integral_le_cgf hX (hint t ht)).trans
    (Real.log_le_log (mgf_pos (hint t ht)) (h t ht))
  rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp] at h₁
  linarith

/-- **The mean absolute value is bounded by the cumulant-generating function**, for every random
variable with the two exponential moments: `t 𝔼|X| ≤ log 2 + max (cgf X μ t) (cgf X μ (-t))` for
`t ≥ 0`. This is Jensen's inequality for `exp (t |X|) ≤ exp (t X) + exp (-t X)`. -/
theorem mul_integral_abs_le_log_two_add_max_cgf [IsProbabilityMeasure μ] {t : ℝ} (ht : 0 ≤ t)
    (h1 : Integrable (fun ω => Real.exp (t * X ω)) μ)
    (h2 : Integrable (fun ω => Real.exp (-t * X ω)) μ) :
    t * ∫ ω, |X ω| ∂μ ≤ Real.log 2 + max (cgf X μ t) (cgf X μ (-t)) := by
  rcases ht.eq_or_lt with rfl | ht
  · simpa using Real.log_nonneg one_le_two
  have hexp : Integrable (fun ω => Real.exp (t * |X ω|)) μ := integrable_exp_mul_abs h1 h2
  have hp1 := mgf_pos h1
  have hp2 := mgf_pos h2
  have hle : mgf (fun ω => |X ω|) μ t ≤ mgf X μ t + mgf X μ (-t) := by
    rw [mgf, mgf, mgf, ← integral_add h1 h2]
    refine integral_mono hexp (h1.add h2) fun ω => ?_
    rcases abs_cases (X ω) with ⟨h, -⟩ | ⟨h, -⟩ <;> simp only [h]
    · exact le_add_of_nonneg_right (Real.exp_pos _).le
    · rw [mul_neg, ← neg_mul]
      exact le_add_of_nonneg_left (Real.exp_pos _).le
  refine (mul_integral_le_cgf (integrable_of_mem_interior_integrableExpSet ?_).abs hexp).trans
    ((Real.log_le_log (mgf_pos hexp) hle).trans ?_)
  · exact interior_mono ((convex_integrableExpSet (X := X) (μ := μ)).ordConnected.out h2 h1)
      (by rw [interior_Icc]; exact ⟨neg_lt_zero.2 ht, ht⟩)
  rw [← Real.log_exp (max _ _), ← Real.log_mul two_ne_zero (Real.exp_pos _).ne', two_mul]
  refine Real.log_le_log (add_pos hp1 hp2) (add_le_add ?_ ?_)
  · rw [← Real.log_le_iff_le_exp hp1]
    exact le_max_left _ _
  · rw [← Real.log_le_iff_le_exp hp2]
    exact le_max_right _ _

/-- **The mean of the positive part is bounded by the cumulant-generating function**, for every
random variable with one exponential moment: `t 𝔼 X⁺ ≤ log 2 + max (cgf X μ t) 0` for `t ≥ 0`. This
is Jensen's inequality for `exp (t X⁺) ≤ 1 + exp (t X)`. -/
theorem mul_integral_max_zero_le_log_two_add_max_cgf [IsProbabilityMeasure μ] {t : ℝ} (ht : 0 ≤ t)
    (h : Integrable (fun ω => Real.exp (t * X ω)) μ) :
    t * ∫ ω, max (X ω) 0 ∂μ ≤ Real.log 2 + max (cgf X μ t) 0 := by
  have hp := mgf_pos h
  have hK : 0 < 1 + mgf X μ t := by linarith
  have h1 : Integrable (fun ω => (1 + Real.exp (t * X ω)) / (1 + mgf X μ t)) μ :=
    ((integrable_const (1 : ℝ)).add h).div_const _
  have hi : Integrable (fun ω => (1 + Real.exp (t * X ω)) / (1 + mgf X μ t) - 1) μ :=
    h1.sub (integrable_const _)
  -- the tangent of the logarithm at the mean `1 + mgf X μ t`
  have hle (ω : Ω) : t * max (X ω) 0 ≤ Real.log (1 + mgf X μ t) +
      ((1 + Real.exp (t * X ω)) / (1 + mgf X μ t) - 1) := by
    have h1 := Real.add_one_le_exp (t * max (X ω) 0 - Real.log (1 + mgf X μ t))
    rw [Real.exp_sub, Real.exp_log hK] at h1
    have h2 : Real.exp (t * max (X ω) 0) ≤ 1 + Real.exp (t * X ω) := by
      rcases max_cases (X ω) 0 with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h]
      · exact le_add_of_nonneg_left zero_le_one
      · simpa using (Real.exp_pos (t * X ω)).le
    linarith [div_le_div_of_nonneg_right h2 hK.le]
  have hint : ∫ ω, ((1 + Real.exp (t * X ω)) / (1 + mgf X μ t) - 1) ∂μ = 0 := by
    rw [integral_sub h1 (integrable_const _), integral_div, integral_add (integrable_const _) h]
    have hmgf : ∫ ω, Real.exp (t * X ω) ∂μ = mgf X μ t := rfl
    simp [hmgf, hK.ne']
  calc t * ∫ ω, max (X ω) 0 ∂μ
      = ∫ ω, t * max (X ω) 0 ∂μ := (integral_const_mul _ _).symm
    _ ≤ ∫ ω, (Real.log (1 + mgf X μ t) +
          ((1 + Real.exp (t * X ω)) / (1 + mgf X μ t) - 1)) ∂μ :=
        integral_mono_of_nonneg (ae_of_all _ fun _ => mul_nonneg ht (le_max_right _ _))
          ((integrable_const _).add hi) (ae_of_all _ hle)
    _ = Real.log (1 + mgf X μ t) := by
        rw [integral_add (integrable_const _) hi, hint]
        simp
    _ ≤ Real.log (2 * Real.exp (max (cgf X μ t) 0)) := by
        refine Real.log_le_log hK ?_
        rw [two_mul]
        refine add_le_add (Real.one_le_exp (le_max_right _ _)) ?_
        rw [← Real.log_le_iff_le_exp hp]
        exact le_max_left _ _
    _ = Real.log 2 + max (cgf X μ t) 0 := by
        rw [Real.log_mul two_ne_zero (Real.exp_pos _).ne', Real.log_exp]

/-- Shift property of the cumulant-generating function: `cgf (X + c) μ t = cgf X μ t + t * c`.
It holds for every nonzero measure (not only probability measures) once `exp (t X)` is
integrable; for the zero measure both sides would differ. -/
theorem cgf_add_const [NeZero μ] {t : ℝ}
    (hint : Integrable (fun ω => Real.exp (t * X ω)) μ) (c : ℝ) :
    cgf (fun ω => X ω + c) μ t = cgf X μ t + t * c := by
  simp only [cgf, mgf_add_const]
  rw [Real.log_mul (mgf_pos' (NeZero.ne μ) hint).ne' (Real.exp_pos _).ne', Real.log_exp]

/-- Upper bound on the CGF for a random variable with centered sub-Gaussian MGF:
`cgf X μ t ≤ t * 𝔼 X + c * t² / 2`. -/
theorem cgf_le_mul_integral_add_of_hasSubgaussianMGF [IsProbabilityMeasure μ] {c : ℝ≥0}
    (h : HasSubgaussianMGF (fun ω => X ω - ∫ ω', X ω' ∂μ) c μ) (t : ℝ) :
    cgf X μ t ≤ t * (∫ ω, X ω ∂μ) + (c : ℝ) * t ^ 2 / 2 := by
  have hshift := cgf_add_const (h.integrable_exp_mul t) (∫ ω, X ω ∂μ)
  simp only [sub_add_cancel] at hshift
  rw [hshift]
  linarith [h.cgf_le t]

/-- Lower bound on the CGF for a random variable with centered sub-Gaussian MGF:
`t * 𝔼 X ≤ cgf X μ t`. -/
theorem mul_integral_le_cgf_of_hasSubgaussianMGF [IsProbabilityMeasure μ] {c : ℝ≥0}
    (h : HasSubgaussianMGF (fun ω => X ω - ∫ ω', X ω' ∂μ) c μ) (t : ℝ) :
    t * (∫ ω, X ω ∂μ) ≤ cgf X μ t := by
  have hX : Integrable X μ := by
    simpa only [sub_add_cancel] using
      (integrable_add_const_iff (f := fun ω => X ω - ∫ ω', X ω' ∂μ)
        (c := ∫ ω, X ω ∂μ)).2 h.integrable
  have hint := (h.integrable_exp_mul t).mul_const (Real.exp (t * ∫ ω, X ω ∂μ))
  simp only [← Real.exp_add, ← mul_add, sub_add_cancel] at hint
  exact mul_integral_le_cgf hX hint

/-- Quadratic sandwich on the CGF of a random variable with centered sub-Gaussian MGF:
`t * 𝔼 X ≤ cgf X μ t ≤ t * 𝔼 X + c * t² / 2`. -/
theorem cgf_sandwich_of_hasSubgaussianMGF [IsProbabilityMeasure μ] {c : ℝ≥0}
    (h : HasSubgaussianMGF (fun ω => X ω - ∫ ω', X ω' ∂μ) c μ) (t : ℝ) :
    t * (∫ ω, X ω ∂μ) ≤ cgf X μ t ∧ cgf X μ t ≤ t * (∫ ω, X ω ∂μ) + (c : ℝ) * t ^ 2 / 2 :=
  ⟨mul_integral_le_cgf_of_hasSubgaussianMGF h t,
   cgf_le_mul_integral_add_of_hasSubgaussianMGF h t⟩

/-- **Lyapunov monotonicity:** for a finite measure, `t ↦ t⁻¹ (cgf X μ t - log (μ univ))` is
nondecreasing on the nonzero points where the exponential moment is finite. For a probability
measure the second term is `0`. -/
theorem monotoneOn_inv_mul_cgf_sub_log_real [IsFiniteMeasure μ] (X : Ω → ℝ) :
    MonotoneOn (fun t => t⁻¹ * (cgf X μ t - Real.log (μ.real Set.univ)))
      (integrableExpSet X μ \ {0}) := by
  have h0 : (0 : ℝ) ∈ integrableExpSet X μ := by simp [integrableExpSet]
  refine ((TauCeti.convexOn_cgf (X := X)).slope_mono h0).congr fun t _ => ?_
  rw [slope_def_field, sub_zero, div_eq_inv_mul]
  congr 3
  simp [cgf, mgf]

end ProbabilityTheory

namespace MeasureTheory

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {A : α → ℝ}

/-- **Jensen's inequality for the log-partition function:** `∫ A dμ ≤ log ∫ exp A dμ` for a
probability measure `μ`, when `A` and `exp A` are integrable. This is the case `t = 1` of
`ProbabilityTheory.mul_integral_le_cgf`, and the case `Q = μ` of the Gibbs variational inequality
`InformationTheory.integral_sub_integral_llr_le_log_integral_exp`. -/
theorem integral_le_log_integral_exp [IsProbabilityMeasure μ] (hA : Integrable A μ)
    (hexp : Integrable (fun x => Real.exp (A x)) μ) :
    ∫ x, A x ∂μ ≤ Real.log (∫ x, Real.exp (A x) ∂μ) := by
  simpa only [ProbabilityTheory.cgf, ProbabilityTheory.mgf, one_mul] using
    ProbabilityTheory.mul_integral_le_cgf hA (t := 1) (by simpa only [one_mul] using hexp)

/-- **A convex function is at most its exponential smoothing.** Let `X` be an integrable variable
with the mean `0` in a Banach space, and let `f` be convex and continuous. If `f(x + X)` and
`exp f(x + X)` are integrable, then `f x ≤ log 𝔼 exp f(x + X)`. -/
theorem _root_.ConvexOn.le_log_integral_exp_comp_add [IsProbabilityMeasure μ] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {f : E → ℝ}
    (hf : ConvexOn ℝ Set.univ f) (hc : Continuous f) {X : α → E} (hX : Integrable X μ)
    (h0 : ∫ ω, X ω ∂μ = 0) {x : E} (hi : Integrable (fun ω => f (x + X ω)) μ)
    (he : Integrable (fun ω => Real.exp (f (x + X ω))) μ) :
    f x ≤ Real.log (∫ ω, Real.exp (f (x + X ω)) ∂μ) := by
  have h := hf.map_integral_le hc.continuousOn isClosed_univ (.of_forall fun _ => Set.mem_univ _)
    ((integrable_const x).add hX) hi
  have e : ∫ ω, (x + X ω) ∂μ = x := by simp [integral_add (integrable_const x) hX, h0]
  exact (congrArg f e).symm.trans_le (h.trans (integral_le_log_integral_exp hi he))

/-- **The gradient inequality for the log-partition function.** The mean of `g - f` under the
Gibbs measure of `f` is at most `log ∫ e^g - log ∫ e^f`. -/
theorem integral_tilted_sub_le_log_integral_exp_sub [NeZero μ] {f g : α → ℝ}
    (hf : Integrable (fun x => Real.exp (f x)) μ) (hg : Integrable (fun x => Real.exp (g x)) μ)
    (hfg : Integrable (g - f) (μ.tilted f)) :
    ∫ x, (g - f) x ∂μ.tilted f ≤
      Real.log (∫ x, Real.exp (g x) ∂μ) - Real.log (∫ x, Real.exp (f x) ∂μ) := by
  have : IsProbabilityMeasure (μ.tilted f) := isProbabilityMeasure_tilted hf
  have hexp : Integrable (fun x => Real.exp ((g - f) x)) (μ.tilted f) := by
    rw [integrable_tilted_iff hf]
    refine hg.congr (.of_forall fun x => ?_)
    simp only [smul_eq_mul, Pi.sub_apply, ← Real.exp_add, add_sub_cancel]
  refine (integral_le_log_integral_exp hfg hexp).trans_eq ?_
  have hg0 : μ ≠ 0 := NeZero.ne μ
  rw [integral_exp_tilted, add_sub_cancel,
    Real.log_div (integral_exp_pos hg).ne' (integral_exp_pos hf).ne']

end MeasureTheory
