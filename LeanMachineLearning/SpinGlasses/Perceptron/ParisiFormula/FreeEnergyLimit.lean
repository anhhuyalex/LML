/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.MeanSquareConvergence
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.ContactPointUpperBound
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.LowerBound

/-!
# The Parisi formula for the Ising perceptron

Let `f` be a measurable activation function of linear growth, for example a bounded one. The free
energy per spin of the perceptron with `N` Ising spins and `M N` Gaussian patterns, `M N / N → α`,
converges to the variational value `perceptronParisiValue f α` in mean, in mean square and in
probability.

For smooth `f` with compact support, the limit in mean is the combination of the upper bound of
`ContactPointUpperBound.lean` and of the lower bound of `LowerBound.lean`. General activation
functions are approximated by smooth ones, with an error that is uniform in `N`. The convergence in
mean square follows from the bound of the variance.

The paper states the theorem for bounded Borel functions, `α > 0` and `M N = ⌊α N⌋`. Here `f` may
have linear growth, `α = 0` is allowed, and `M N` is any sequence with `M N / N → α`.

## Main results

* `SpinGlasses.tendsto_integral_perceptronFreeEnergy`: convergence in mean.
* `SpinGlasses.tendsto_integral_sq_perceptronFreeEnergy_sub`: convergence in mean square.
* `SpinGlasses.tendsto_measureReal_perceptronFreeEnergy_sub`: convergence in probability.

## References

* OpenAI, *The free energy of the Ising random perceptron*, 2026, Theorem 2.3.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics
open scoped NNReal

namespace SpinGlasses

variable {f : ℝ → ℝ} {α : ℝ} {M : ℕ → ℕ}

/-- The limit for smooth activations with compact support. -/
theorem tendsto_integral_perceptronFreeEnergy_of_contDiff (hf : ContDiff ℝ 3 f)
    (hfc : HasCompactSupport f) (hα : 0 ≤ α)
    (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α)) :
    Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * ∫ x, perceptronFreeEnergy f x ∂patternLaw[M N, N]) atTop
      (𝓝 (perceptronParisiValue f α)) := by
  obtain ⟨B, hB⟩ := hfc.exists_bound_of_continuous hf.continuous
  have hB (x : ℝ) : |f x| ≤ B.toNNReal := (hB x).trans (Real.le_coe_toNNReal B)
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  filter_upwards [eventually_integral_perceptronFreeEnergy_le hf.continuous.measurable hB hα hM
    (half_pos hε), eventually_le_integral_perceptronFreeEnergy_of_contDiff hf hfc hα hM
      (half_pos hε)] with N h1 h2
  rw [integral_perceptronFreeEnergy_infinitePi (M N) hf.continuous.measurable] at h1
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- **The Parisi formula for the Ising perceptron** (OpenAI, Theorem 2.3). -/
theorem tendsto_integral_perceptronFreeEnergy (hf : Measurable f)
    (hfO : f =O[⊤] fun x => 1 + |x|) (hα : 0 ≤ α)
    (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α)) :
    Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * ∫ x, perceptronFreeEnergy f x ∂patternLaw[M N, N]) atTop
      (𝓝 (perceptronParisiValue f α)) := by
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨δ, hδ, hδε⟩ : ∃ δ > 0, (α + 1) * δ + α * δ + δ < ε := by
    refine ⟨ε / (2 * (2 * α + 2)), by positivity, ?_⟩
    have : (α + 1) * (ε / (2 * (2 * α + 2))) + α * (ε / (2 * (2 * α + 2))) +
        ε / (2 * (2 * α + 2)) = ε / 2 := by field_simp; ring
    linarith
  obtain ⟨g, hg, hgc, h1, h2⟩ := exists_contDiff_forall_abs_perceptronFreeEnergy_sub_le hf hfO hδ
  filter_upwards [Metric.tendsto_nhds.1 (tendsto_integral_perceptronFreeEnergy_of_contDiff
    (hg.of_le (by norm_cast)) hgc hα hM) δ hδ, eventually_ne_atTop 0,
    hM.eventually_le_const (lt_add_one α)] with N h3 hN hMN
  have hN0 : (0 : ℝ) < (N : ℝ)⁻¹ := inv_pos.2 (Nat.cast_pos.2 (Nat.pos_of_ne_zero hN))
  have h4 := mul_le_mul_of_nonneg_left (h1 N (M N) hN) hN0.le
  have h5 : (N : ℝ)⁻¹ * (δ * M N) ≤ (α + 1) * δ := by
    rw [show (N : ℝ)⁻¹ * (δ * M N) = (M N : ℝ) / N * δ by ring]
    gcongr
  rw [← abs_of_pos hN0, ← abs_mul, abs_of_pos hN0, mul_sub] at h4
  rw [Real.dist_eq] at h3 ⊢
  have h6 := abs_le.1 (h4.trans h5)
  have h7 := abs_le.1 (h2 α hα)
  have h8 := abs_lt.1 h3
  rw [abs_lt]
  constructor <;> linarith

/-- The exponential of the absolute value of an activation of linear growth is integrable. -/
theorem integrable_exp_abs_of_isBigO (hf : Measurable f) (hfO : f =O[⊤] fun x => 1 + |x|) :
    Integrable (fun y => Real.exp |f y|) (gaussianReal 0 1) := by
  simpa using integrable_exp_mul_comp_gaussianReal_of_isBigO (U := fun y => |f y|)
    (continuous_abs.measurable.comp hf) (isBigO_abs_left.2 hfO) 1 0 1

/-- **The free energy per spin converges in mean square** to the variational value. -/
theorem tendsto_integral_sq_perceptronFreeEnergy_sub (hf : Measurable f)
    (hfO : f =O[⊤] fun x => 1 + |x|) (hα : 0 ≤ α)
    (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α)) :
    Tendsto (fun N : ℕ => ∫ x, ((N : ℝ)⁻¹ * perceptronFreeEnergy f x -
      perceptronParisiValue f α) ^ 2 ∂patternLaw[M N, N]) atTop (𝓝 0) := by
  have hV (N : ℕ) (hN : N ≠ 0) :=
    variance_perceptronFreeEnergy_le hN hf (integrable_exp_abs_of_isBigO hf hfO) (M N)
  have hlim := (hM.mul tendsto_inv_atTop_nhds_zero_nat).mul_const
    (∫ y, Real.exp |f y| ∂gaussianReal 0 1)
  rw [mul_zero, zero_mul] at hlim
  refine tendsto_integral_sq_sub_of_tendsto_variance
    ((eventually_ne_atTop 0).mono fun N hN => (hV N hN).1.const_mul (N : ℝ)⁻¹)
    (by simpa only [integral_const_mul] using tendsto_integral_perceptronFreeEnergy hf hfO hα hM)
    (squeeze_zero' (.of_forall fun N => variance_nonneg _ _)
      ((eventually_ne_atTop 0).mono fun N hN => ?_) hlim)
  rw [variance_const_mul]
  exact (mul_le_mul_of_nonneg_left (hV N hN).2 (sq_nonneg _)).trans_eq (by ring)

/-- **The free energy per spin converges in probability** to the variational value. -/
theorem tendsto_measureReal_perceptronFreeEnergy_sub (hf : Measurable f)
    (hfO : f =O[⊤] fun x => 1 + |x|) (hα : 0 ≤ α)
    (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun N : ℕ => patternLaw[M N, N].real {x | ε ≤ |(N : ℝ)⁻¹ * perceptronFreeEnergy f x -
      perceptronParisiValue f α|}) atTop (𝓝 0) :=
  tendsto_measureReal_le_abs_of_tendsto_integral_sq ((eventually_ne_atTop 0).mono fun N hN =>
    ((variance_perceptronFreeEnergy_le hN hf (integrable_exp_abs_of_isBigO hf hfO)
      (M N)).1.const_mul (N : ℝ)⁻¹).sub (memLp_const _))
    (tendsto_integral_sq_perceptronFreeEnergy_sub hf hfO hα hM) hε

end SpinGlasses
