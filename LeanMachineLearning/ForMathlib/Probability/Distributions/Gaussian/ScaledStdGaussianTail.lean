/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import LeanMachineLearning.ForMathlib.MeasureTheory.Group.ConvolutionSetBound
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.ScaledStdGaussian

/-!
# Radius tail of a rescaled standard Gaussian

For `a > 0`, the Gaussian `γ` of variance `1 / a` on a finite-dimensional real inner product space
`E` of dimension `d` satisfies `∫ exp (a ‖z‖² / 4) dγ = 2 ^ (d / 2)`, hence
`γ {‖z‖ ≥ ρ} ≤ 2 ^ (d / 2) exp (-a ρ² / 4)`.

* `ProbabilityTheory.measureReal_scaled_stdGaussian_norm_ge_le`.
* `ProbabilityTheory.measureReal_scaled_stdGaussian_norm_ge_le_exp`: when `d ≤ a ρ² / 4` the
  dimension factor is absorbed, `γ {‖z‖ ≥ ρ} ≤ exp (-a ρ² / 8)`.
-/

@[expose] public section

open MeasureTheory Module ProbabilityTheory
open scoped ENNReal RealInnerProductSpace

namespace ProbabilityTheory

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Radius tail of a rescaled standard Gaussian** (Talagrand (4.55)). For `a > 0` and `ρ ≥ 0`,
the Gaussian of variance `1 / a` gives mass at most `2 ^ (d / 2) exp (-a ρ² / 4)` to
`{z | ρ ≤ ‖z‖}`. -/
theorem measureReal_scaled_stdGaussian_norm_ge_le {a ρ : ℝ} (ha : 0 < a) (hρ : 0 ≤ ρ) :
    ((stdGaussian E).map fun g => (Real.sqrt a)⁻¹ • g).real {z | ρ ≤ ‖z‖} ≤
      2 ^ ((finrank ℝ E : ℝ) / 2) * Real.exp (-(a * ρ ^ 2 / 4)) := by
  set W : ℝ := (a / (2 * Real.pi)) ^ ((finrank ℝ E : ℝ) / 2) with hW
  have hW0 : 0 ≤ W := by positivity
  have hS : MeasurableSet {z : E | ρ ≤ ‖z‖} := measurableSet_le measurable_const measurable_norm
  -- the integral of the dominating Gaussian
  have hI : ∫ z : E, Real.exp (-(a / 4) * ‖z‖ ^ 2) =
      (Real.pi / (a / 4)) ^ ((finrank ℝ E : ℝ) / 2) :=
    GaussianFourier.integral_rexp_neg_mul_sq_norm (by positivity)
  have hint : Integrable fun z : E => Real.exp (-(a / 4) * ‖z‖ ^ 2) :=
    Integrable.of_integral_ne_zero (by rw [hI]; positivity)
  set g : E → ℝ := fun z => W * Real.exp (-(ρ ^ 2 * a / 4)) * Real.exp (-(a / 4) * ‖z‖ ^ 2)
    with hg
  have hgint : Integrable g := hint.const_mul _
  have hg0 : ∀ z, 0 ≤ g z := fun z => by positivity
  have hWI : W * (Real.pi / (a / 4)) ^ ((finrank ℝ E : ℝ) / 2) =
      2 ^ ((finrank ℝ E : ℝ) / 2) := by
    rw [hW, ← Real.mul_rpow (by positivity) (by positivity)]
    congr 1
    field_simp
    ring
  have hconst : ∫ z, g z = 2 ^ ((finrank ℝ E : ℝ) / 2) * Real.exp (-(a * ρ ^ 2 / 4)) := by
    rw [hg, integral_const_mul, hI, ← hWI]
    have : ρ ^ 2 * a / 4 = a * ρ ^ 2 / 4 := by ring
    rw [this]
    ring
  have key : ((stdGaussian E).map fun g => (Real.sqrt a)⁻¹ • g) {z | ρ ≤ ‖z‖} ≤
      ENNReal.ofReal (2 ^ ((finrank ℝ E : ℝ) / 2) * Real.exp (-(a * ρ ^ 2 / 4))) := by
    rw [map_inv_sqrt_smul_stdGaussian_eq_withDensity ha, withDensity_apply _ hS]
    calc ∫⁻ z in {z : E | ρ ≤ ‖z‖}, ENNReal.ofReal (W * Real.exp (-(a * ‖z‖ ^ 2 / 2)))
        ≤ ∫⁻ z in {z : E | ρ ≤ ‖z‖}, ENNReal.ofReal (g z) := by
          refine setLIntegral_mono' hS fun z hz => ENNReal.ofReal_le_ofReal ?_
          have hz2 : ρ ^ 2 ≤ ‖z‖ ^ 2 := pow_le_pow_left₀ hρ hz 2
          have h1 : Real.exp (-(a * ‖z‖ ^ 2 / 2)) ≤
              Real.exp (-(ρ ^ 2 * a / 4)) * Real.exp (-(a / 4) * ‖z‖ ^ 2) := by
            rw [← Real.exp_add]
            exact Real.exp_le_exp.2 (by nlinarith)
          calc W * Real.exp (-(a * ‖z‖ ^ 2 / 2)) ≤ W * (Real.exp (-(ρ ^ 2 * a / 4)) *
              Real.exp (-(a / 4) * ‖z‖ ^ 2)) := mul_le_mul_of_nonneg_left h1 hW0
            _ = g z := by rw [hg]; ring
      _ ≤ ∫⁻ z, ENNReal.ofReal (g z) := setLIntegral_le_lintegral _ _
      _ = ENNReal.ofReal (∫ z, g z) :=
          (ofReal_integral_eq_lintegral_ofReal hgint (ae_of_all _ hg0)).symm
      _ = _ := by rw [hconst]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) key

/-- **Radius tail, dimension absorbed.** If the dimension satisfies `d ≤ a ρ² / 4`, the Gaussian of
variance `1 / a` gives mass at most `exp (-a ρ² / 8)` to `{z | ρ ≤ ‖z‖}`, as
`2 ^ (d / 2) ≤ e ^ (d / 2)` and `d / 2 ≤ a ρ² / 8`. -/
theorem measureReal_scaled_stdGaussian_norm_ge_le_exp {a ρ : ℝ} (ha : 0 < a) (hρ : 0 ≤ ρ)
    (hd : (finrank ℝ E : ℝ) ≤ a * ρ ^ 2 / 4) :
    ((stdGaussian E).map fun g => (Real.sqrt a)⁻¹ • g).real {z | ρ ≤ ‖z‖} ≤
      Real.exp (-(a * ρ ^ 2 / 8)) := by
  refine (measureReal_scaled_stdGaussian_norm_ge_le ha hρ).trans ?_
  rw [Real.rpow_def_of_pos (by norm_num), ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have hlog : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith
  nlinarith [mul_le_mul_of_nonneg_right hlog (Nat.cast_nonneg (finrank ℝ E) : (0 : ℝ) ≤ _)]

/-- **The Gaussian of variance `1 / a` charges the ball of radius `2 √(d / a)`** (Talagrand
(4.56)): the mass of the closed ball of radius `2 √(d / a)`, `d = dim E`, is at least `2 / 5`.
The radius is the one with `a ρ² / 4 = d`. The book assumes `d ≥ 1`; for `d = 0` the ball is the
whole space. -/
theorem two_fifths_le_measureReal_scaled_stdGaussian_closedBall {a : ℝ} (ha : 0 < a) :
    2 / 5 ≤ ((stdGaussian E).map fun g => (Real.sqrt a)⁻¹ • g).real
      (Metric.closedBall 0 (2 * Real.sqrt (finrank ℝ E / a))) := by
  set γ := (stdGaussian E).map fun g => (Real.sqrt a)⁻¹ • g with hγ
  have hprob : IsProbabilityMeasure γ := inferInstance
  rcases Nat.eq_zero_or_pos (finrank ℝ E) with hd | hd
  · have : Subsingleton E := Module.finrank_zero_iff.1 hd
    have huniv : Metric.closedBall (0 : E) (2 * Real.sqrt (finrank ℝ E / a)) = Set.univ :=
      Set.eq_univ_of_forall fun z => by
        rw [Subsingleton.elim z 0]; exact Metric.mem_closedBall_self (by positivity)
    rw [huniv, probReal_univ]
    norm_num
  set d : ℕ := finrank ℝ E with hd'
  set ρ : ℝ := 2 * Real.sqrt (d / a) with hρ
  have hρ0 : 0 ≤ ρ := by positivity
  have hρ2 : a * ρ ^ 2 / 4 = d := by
    rw [hρ, mul_pow, Real.sq_sqrt (by positivity)]
    field_simp
    ring
  have htail := measureReal_scaled_stdGaussian_norm_ge_le (E := E) ha hρ0
  rw [hρ2] at htail
  have hq : 2 ^ ((d : ℝ) / 2) * Real.exp (-(d : ℝ)) ≤ 3 / 5 := by
    have h1 : 2 ^ ((d : ℝ) / 2) * Real.exp (-(d : ℝ)) =
        (Real.sqrt 2 * Real.exp (-1)) ^ d := by
      rw [mul_pow, ← Real.exp_nat_mul, Real.sqrt_eq_rpow, ← Real.rpow_natCast,
        ← Real.rpow_mul (by norm_num)]
      congr 2
      · ring
      · ring
    have hs : Real.sqrt 2 * Real.exp (-1) ≤ 3 / 5 := by
      have h2 : Real.sqrt 2 ≤ 3 / 2 := by
        rw [Real.sqrt_le_left (by norm_num)]; norm_num
      have h3 : Real.exp (-1) ≤ 10 / 27 := by
        rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 1) (by norm_num)]
        linarith [Real.exp_one_gt_d9]
      calc Real.sqrt 2 * Real.exp (-1) ≤ 3 / 2 * (10 / 27) :=
          mul_le_mul h2 h3 (Real.exp_pos _).le (by norm_num)
        _ ≤ 3 / 5 := by norm_num
    rw [h1]
    exact (pow_le_of_le_one (by positivity) (hs.trans (by norm_num)) (by omega)).trans hs
  have hcompl : γ.real (Metric.closedBall 0 ρ)ᶜ ≤ γ.real {z | ρ ≤ ‖z‖} :=
    measureReal_mono fun z hz => by
      simp only [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le] at hz
      exact hz.le
  rw [measureReal_compl Metric.isClosed_closedBall.measurableSet] at hcompl
  have h1 : γ.real Set.univ = 1 := by simp [Measure.real]
  linarith

/-- **A perturbation by a Gaussian of variance `1 / a` costs a factor `5 / 2`** (Talagrand (4.57)).
For a finite measure `μ` on `E` (of any dimension `d`) and sets with
`A + closedBall 0 (2 √(d / a)) ⊆ C`, `μ A ≤ (5 / 2) (μ ∗ γ) C`, where `γ` is the Gaussian of
variance `1 / a`. -/
theorem measureReal_le_five_halves_mul_measureReal_conv_scaled_stdGaussian {a : ℝ} (ha : 0 < a)
    (μ : Measure E) [IsFiniteMeasure μ] {A C : Set E}
    (h : ∀ x ∈ A, ∀ y ∈ Metric.closedBall (0 : E) (2 * Real.sqrt (finrank ℝ E / a)), x + y ∈ C) :
    μ.real A ≤ 5 / 2 *
      (μ ∗ (stdGaussian E).map fun g => (Real.sqrt a)⁻¹ • g).real C := by
  have hprob : IsProbabilityMeasure ((stdGaussian E).map fun g => (Real.sqrt a)⁻¹ • g) :=
    inferInstance
  have := Measure.measureReal_le_inv_mul_measureReal_conv μ
    ((stdGaussian E).map fun g => (Real.sqrt a)⁻¹ • g) h (by norm_num : (0 : ℝ) < 2 / 5)
    (two_fifths_le_measureReal_scaled_stdGaussian_closedBall ha)
  simpa using this

end ProbabilityTheory
