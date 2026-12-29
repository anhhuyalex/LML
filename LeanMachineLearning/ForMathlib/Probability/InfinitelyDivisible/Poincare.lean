/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.Moments.Variance
public import TauCeti.Probability.InfinitelyDivisible.Exponent
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.GaussianPoincare
import LeanMachineLearning.ForMathlib.Probability.Distributions.Poisson.CompoundPoincare
import LeanMachineLearning.ForMathlib.Probability.InfinitelyDivisible.PoincareLimit
import LeanMachineLearning.ForMathlib.Probability.Moments.EVarianceLowerSemicontinuity
import Mathlib.MeasureTheory.Measure.LevyConvergence
import TauCeti.Probability.InfinitelyDivisible.Existence
import TauCeti.Probability.InfinitelyDivisible.Gamma
import TauCeti.Probability.InfinitelyDivisible.Gaussian
import TauCeti.Probability.Moments.Variance

/-!
# The Poincaré inequality for infinitely divisible laws

Let `X` have an infinitely divisible law on `ℝ` with Lévy measure `ν` and without a Gaussian part.
Then `Var f(X) ≤ 𝔼 ∫ (f (X + y) - f X)² ν(dy)` for every measurable `f`.

The law with the jumps of size at least `1 / (k + 1)` is a translated compound Poisson law, for
which the inequality is known. The remaining small jumps have a law which converges to the point
mass at the origin, and the inequality passes to the limit.

## Main results

* `ProbabilityTheory.evariance_le_of_hasLevyTriplet`: the Poincaré inequality.
* `ProbabilityTheory.evariance_le_of_hasLevyTriplet_of_locallyLipschitz`: with a Gaussian part,
  which adds `σ² 𝔼 f'(X)²`.
* `ProbabilityTheory.evariance_le_of_charFun_eq_exp_integral`: the form with `∫ (e^{i u y} - 1) dν`.
* `ProbabilityTheory.evariance_gammaMeasure_le`, `ProbabilityTheory.evariance_expMeasure_le`: the
  gamma and the one-sided exponential law.

## References

* R. van Handel, *Probability in High Dimension*, version of December 2016, Problem 2.12 (d). There
  the Lévy measure integrates `min 1 |x|`; here it is an arbitrary Lévy measure.
-/

open MeasureTheory Filter TauCeti TauCeti.Probability Set
open scoped ENNReal NNReal Topology MeasureTheory

public section

namespace ProbabilityTheory

variable {μ : Measure ℝ} {T : LevyTriplet} {f : ℝ → ℝ}

/-- The inequality for a finite Lévy measure. -/
private theorem evariance_le_of_isFiniteMeasure (h : HasLevyTriplet μ T) (h0 : T.gaussVar = 0)
    [IsFiniteMeasure T.levyMeasure] (hf : Measurable f) :
    evariance f μ ≤ ∫⁻ x, ∫⁻ y, ENNReal.ofReal ((f (x + y) - f x) ^ 2) ∂T.levyMeasure ∂μ := by
  rw [h.measure_eq (hasLevyTriplet_gaussianReal_conv_compoundPoissonMeasure T), h0,
    gaussianReal_zero_var, Measure.dirac_conv]
  set b := T.drift - ∫ x, Real.truncate 1 x ∂T.levyMeasure
  have hD : Measurable fun z ↦ ∫⁻ y, ENNReal.ofReal ((f (z + y) - f z) ^ 2) ∂T.levyMeasure :=
    Measurable.lintegral_prod_right'
      (f := fun p : ℝ × ℝ ↦ ENNReal.ofReal ((f (p.1 + p.2) - f p.1) ^ 2)) (by fun_prop)
  rw [evariance_map (by fun_prop) (by fun_prop), lintegral_map hD (by fun_prop)]
  simpa only [Function.comp_def, ← add_assoc] using
    evariance_compoundPoissonMeasure_cond_le T.levyMeasure (hf.comp (measurable_const_add b))

/-- The laws of the small jumps concentrate at the origin. -/
private theorem tendsto_measure_norm_ge_of_tendsto_exponent {ρ : ℕ → Measure ℝ}
    {T : ℕ → LevyTriplet} (h : ∀ k, HasLevyTriplet (ρ k) (T k))
    (hT : ∀ t, Tendsto (fun k ↦ (T k).exponent t) atTop (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun k ↦ ρ k {x | ε ≤ ‖x‖}) atTop (𝓝 0) := by
  let P (k : ℕ) : ProbabilityMeasure ℝ := ⟨ρ k, (h k).isProbabilityMeasure⟩
  have hP : Tendsto P atTop (𝓝 ⟨.dirac 0, inferInstance⟩) := by
    refine ProbabilityMeasure.tendsto_iff_tendsto_charFun.2 fun t ↦ ?_
    have h1 := (Complex.continuous_exp.tendsto 0).comp (hT t)
    simpa [P, Function.comp_def, (h _).charFun_eq, charFun_dirac] using h1
  have h2 := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hP
    (E := {x : ℝ | ε ≤ ‖x‖}) ?_
  · simpa [P, hε.not_ge] using h2
  · refine measure_mono_null (frontier_le_subset_eq continuous_const continuous_norm) ?_
    simp [hε.ne']

/-- **The Poincaré inequality for infinitely divisible laws without a Gaussian part.** Let `X` have
the Lévy-Khintchine triplet `(b, 0, ν)`. Then `Var f(X) ≤ 𝔼 ∫ (f (X + y) - f X)² ν(dy)` for every
measurable `f`. Both sides may be infinite. -/
theorem evariance_le_of_hasLevyTriplet (h : HasLevyTriplet μ T) (h0 : T.gaussVar = 0)
    (hf : Measurable f) :
    evariance f μ ≤ ∫⁻ x, ∫⁻ y, ENNReal.ofReal ((f (x + y) - f x) ^ 2) ∂T.levyMeasure ∂μ := by
  have := h.isProbabilityMeasure
  let s (k : ℕ) : Set ℝ := {x | ((k : ℝ) + 1)⁻¹ ≤ |x|}
  have hs (k : ℕ) : MeasurableSet (s k) := measurableSet_le measurable_const measurable_norm
  have hadd (k : ℕ) : T.restrict (s k) + T.jumpPart.restrict (s k)ᶜ = T := by
    ext1
    · simp
    · simp
    · simp [Measure.restrict_add_restrict_compl (hs k)]
  choose κ hκ using fun k ↦ (T.restrict (s k)).exists_hasLevyTriplet
  choose ρ hρ using fun k ↦ (T.jumpPart.restrict (s k)ᶜ).exists_hasLevyTriplet
  have (k : ℕ) := (hκ k).2.isProbabilityMeasure
  have (k : ℕ) := (hρ k).2.isProbabilityMeasure
  have hT (t : ℝ) : Tendsto (fun k ↦ (T.jumpPart.restrict (s k)ᶜ).exponent t) atTop (𝓝 0) := by
    have h1 := (T.tendsto_exponent_restrict t).const_sub (T.exponent t)
    rw [sub_self] at h1
    refine h1.congr fun k ↦ ?_
    conv_lhs => enter [1]; rw [← hadd k, LevyTriplet.exponent_add]
    exact add_sub_cancel_left _ _
  refine evariance_le_of_conv_eq (l := atTop) (κ := κ) (ρ := ρ)
    (fun k ↦ ((hκ k).2.conv (hρ k).2).measure_eq (by rwa [hadd k]))
    (fun ε hε ↦ tendsto_measure_norm_ge_of_tendsto_exponent (fun k ↦ (hρ k).2) hT hε)
    (fun k g hg _ ↦ ?_) hf
  have := T.isFiniteMeasure_restrict_levyMeasure (r := ((k : ℝ) + 1)⁻¹) (by positivity)
  exact (evariance_le_of_isFiniteMeasure (hκ k).2 (by simpa using h0) hg).trans
    (lintegral_mono fun x ↦ lintegral_mono'
      (T.restrict_levyMeasure (s k) ▸ Measure.restrict_le_self) le_rfl)

/-- **The Poincaré inequality for infinitely divisible laws.** Let `X` have the Lévy-Khintchine
triplet `(b, σ², ν)`. Then
`Var f(X) ≤ σ² 𝔼 f'(X)² + 𝔼 ∫ (f (X + y) - f X)² ν(dy)` for every locally Lipschitz `f`. The
right-hand side may be infinite. -/
theorem evariance_le_of_hasLevyTriplet_of_locallyLipschitz (h : HasLevyTriplet μ T)
    (hf : LocallyLipschitz f) :
    evariance f μ ≤ T.gaussVar * ∫⁻ x, ENNReal.ofReal (deriv f x ^ 2) ∂μ +
      ∫⁻ x, ∫⁻ y, ENNReal.ofReal ((f (x + y) - f x) ^ 2) ∂T.levyMeasure ∂μ := by
  obtain ⟨π, hπd, hπ⟩ := T.jumpPart.exists_hasLevyTriplet
  have := hπ.isProbabilityMeasure
  have hfm : Measurable f := hf.continuous.measurable
  have hT : LevyTriplet.gaussian T.drift T.gaussVar + T.jumpPart = T := by
    ext1 <;> simp
  have hμ : μ = gaussianReal T.drift T.gaussVar ∗ π :=
    h.measure_eq (by simpa only [hT] using
      (hasLevyTriplet_gaussianReal T.drift T.gaussVar).conv hπ)
  have hd : Measurable fun x ↦ ENNReal.ofReal (deriv f x ^ 2) := by fun_prop
  have hD : Measurable fun z ↦ ∫⁻ y, ENNReal.ofReal ((f (z + y) - f z) ^ 2) ∂T.levyMeasure :=
    Measurable.lintegral_prod_right'
      (f := fun p : ℝ × ℝ ↦ ENNReal.ofReal ((f (p.1 + p.2) - f p.1) ^ 2)) (by fun_prop)
  rw [hμ, Measure.lintegral_conv hD, Measure.conv_comm, Measure.lintegral_conv hd]
  rw [Measure.conv_comm, Measure.conv, evariance_map (by fun_prop) (by fun_prop), add_comm]
  refine (evariance_prod_le (hfm.comp measurable_add).aestronglyMeasurable).trans
    (add_le_add (lintegral_mono fun x ↦ ?_) ?_)
  · have h1 := evariance_le_of_hasLevyTriplet hπ (by simp) (hfm.comp (measurable_const_add x))
    simpa only [Function.comp_def, ← add_assoc, LevyTriplet.jumpPart_levyMeasure] using h1
  · rw [← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
    refine lintegral_mono fun y ↦ ?_
    have h2 := evariance_gaussianReal_le (f := fun x ↦ f (x + y))
      (hf.comp (LipschitzWith.id.add (.const y)).locallyLipschitz) T.drift T.gaussVar
    simpa only [deriv_comp_add_const, Function.comp_def, add_comm y] using h2

/-- **The Poincaré inequality for a law given by its characteristic function**
`exp ∫ (e^{i u y} - 1) ν(dy)`, where `ν` is any measure with `∫ min 1 |y| ν(dy) < ∞`. -/
theorem evariance_le_of_charFun_eq_exp_integral {ν : Measure ℝ}
    (hν : Integrable (fun x : ℝ ↦ min 1 |x|) ν)
    (h : ∀ u : ℝ, charFun μ u = Complex.exp (∫ y, (Complex.exp (u * y * Complex.I) - 1) ∂ν))
    (hf : Measurable f) :
    evariance f μ ≤ ∫⁻ x, ∫⁻ y, ENNReal.ofReal ((f (x + y) - f x) ^ 2) ∂ν ∂μ := by
  let T : LevyTriplet :=
    { drift := ∫ x, Real.truncate 1 x ∂ν.restrict {0}ᶜ
      gaussVar := 0
      levyMeasure := ν.restrict {0}ᶜ
      measure_zero := by simp
      lintegral_min_lt_top := by
        refine (hν.restrict (s := {0}ᶜ)).lintegral_lt_top.trans_le' (lintegral_mono fun x ↦ ?_)
        refine ENNReal.ofReal_le_ofReal (le_min (min_le_left _ _) ?_)
        rcases le_total 1 |x| with hx | hx
        · exact (min_le_left _ _).trans hx
        · rw [← sq_abs]
          exact (min_le_right _ _).trans (by nlinarith [abs_nonneg x]) }
  have htr : Integrable (Real.truncate 1) T.levyMeasure :=
    (hν.restrict (s := {0}ᶜ)).mono' (Real.measurable_truncate 1).aestronglyMeasurable
      (ae_of_all _ fun x ↦ by
        rw [Real.truncate_apply]
        split_ifs with hx <;> simp_all)
  have hT : HasLevyTriplet μ T := hasLevyTriplet_iff.2 fun u ↦ by
    rw [h, T.exponent_eq_of_integrable_truncate htr]
    have h0 : ∫ y, (Complex.exp (u * y * Complex.I) - 1) ∂ν =
        ∫ y in {0}ᶜ, (Complex.exp (u * y * Complex.I) - 1) ∂ν :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ by simp_all).symm
    simp [T, h0]
  exact (evariance_le_of_hasLevyTriplet hT rfl hf).trans
    (lintegral_mono fun x ↦ lintegral_mono' Measure.restrict_le_self le_rfl)

/-- **The Poincaré inequality for the gamma law** with shape `a` and rate `r`, for jumps with the
density `a y⁻¹ e^{-r y}` on the positive half-line:
`Var f(X) ≤ a 𝔼 ∫_0^∞ (f (X + y) - f X)² y⁻¹ e^{-r y} dy` for every measurable `f`. -/
theorem evariance_gammaMeasure_le {a : ℝ≥0} (ha : 0 < a) {r : ℝ} (hr : 0 < r)
    (hf : Measurable f) : evariance f (gammaMeasure a r) ≤
      a * ∫⁻ x, ∫⁻ y in Ioi 0, ENNReal.ofReal (y⁻¹ * Real.exp (-(r * y))) *
        ENNReal.ofReal ((f (x + y) - f x) ^ 2) ∂volume ∂gammaMeasure a r := by
  have hx (x : ℝ) : ∫⁻ y, ENNReal.ofReal ((f (x + y) - f x) ^ 2)
      ∂(LevyTriplet.gamma a hr).levyMeasure =
      a * ∫⁻ y in Ioi 0, ENNReal.ofReal (y⁻¹ * Real.exp (-(r * y))) *
        ENNReal.ofReal ((f (x + y) - f x) ^ 2) := by
    rw [LevyTriplet.gamma_levyMeasure, gammaLevyMeasure_def, lintegral_smul_measure,
      lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) (by fun_prop)]
    rfl
  refine (evariance_le_of_hasLevyTriplet (hasLevyTriplet_gammaMeasure ha hr)
    (LevyTriplet.gamma_gaussVar a hr) hf).trans_eq ?_
  simp only [hx]
  exact lintegral_const_mul' _ _ ENNReal.coe_ne_top

/-- **The Poincaré inequality for jumps of the one-sided exponential law** with rate `r`:
`Var f(X) ≤ 𝔼 ∫_0^∞ (f (X + y) - f X)² y⁻¹ e^{-r y} dy` for every measurable `f`. -/
theorem evariance_expMeasure_le {r : ℝ} (hr : 0 < r) (hf : Measurable f) :
    evariance f (expMeasure r) ≤
      ∫⁻ x, ∫⁻ y in Ioi 0, ENNReal.ofReal (y⁻¹ * Real.exp (-(r * y))) *
        ENNReal.ofReal ((f (x + y) - f x) ^ 2) ∂volume ∂expMeasure r := by
  simpa [expMeasure] using evariance_gammaMeasure_le one_pos hr hf

end ProbabilityTheory
