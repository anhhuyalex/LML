/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Analysis.Convex.DerivEndpoint
import LeanMachineLearning.ForMathlib.Analysis.Convex.InteriorUpperBounds
import LeanMachineLearning.ForMathlib.Probability.Moments.LogMeanExp.CGFConvex
import TauCeti.Probability.Moments.Convex
public import Mathlib.Probability.Moments.MGFAnalytic
public import Mathlib.Probability.Moments.IntegrableExpMul
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Difference quotients of cumulant-generating functions and real moments

This file develops the limit of `(1 / t) * cgf X μ t` and `(1 / t) * log ∫ Z^t ∂μ` as `t → 0+`.

When `0 ∈ interior (integrableExpSet X μ)` on a probability space, `cgf X μ` is analytic at 0,
`cgf X μ 0 = 0`, and `deriv (cgf X μ) 0 = ∫ X ∂μ`. By the definition of derivative as the limit of
difference quotients, `(cgf X μ t) / t → ∫ X ∂μ` as `t → 0`.

For a positive random variable `Z`, this yields the finite-system real-moment limit
`(1 / t) * log ∫ Z^t ∂μ → ∫ log Z ∂μ` as `t → 0+`.

The limits from the right only need the mean of `X` and one positive rate in `integrableExpSet X μ`.

## References

* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities*, Oxford University Press
  (2013), Exercise 2.6.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology

namespace ProbabilityTheory

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → ℝ}

/-- If `exp (t * X)` is integrable for all `t` in an open ball around `0`, then `0` belongs to
the interior of the exponential integrability set. -/
lemma mem_interior_integrableExpSet_of_ball {ε : ℝ} (hε : 0 < ε)
    (h : ∀ t ∈ Metric.ball (0 : ℝ) ε, Integrable (fun ω => Real.exp (t * X ω)) μ) :
    0 ∈ interior (integrableExpSet X μ) := by
  have hsub : Metric.ball (0 : ℝ) ε ⊆ integrableExpSet X μ := fun t ht => h t ht
  exact interior_maximal hsub Metric.isOpen_ball (Metric.mem_ball_self hε)

/-- If `exp (t * X)` is integrable for all `t : ℝ`, then `0` belongs to the interior of
`integrableExpSet X μ`. -/
lemma mem_interior_integrableExpSet_of_forall
    (h : ∀ t : ℝ, Integrable (fun ω => Real.exp (t * X ω)) μ) :
    0 ∈ interior (integrableExpSet X μ) := by
  have : integrableExpSet X μ = Set.univ := Set.eq_univ_of_forall h
  rw [this, interior_univ]
  exact Set.mem_univ 0

/-- **Exponential moments pass to affinely dominated variables.** If `|X| ≤ C + R |Y|` almost
everywhere and `exp (ε |Y|)` is integrable for some `ε > 0`, then `exp (t * X)` is integrable for
all `t` near `0`. The measure is arbitrary and no sign is assumed for `C` or `R`. -/
theorem zero_mem_interior_integrableExpSet_of_abs_le {Y : Ω → ℝ} {C R ε : ℝ}
    (hX : AEMeasurable X μ) (hXY : ∀ᵐ ω ∂μ, |X ω| ≤ C + R * |Y ω|) (hε : 0 < ε)
    (hY : Integrable (fun ω => Real.exp (ε * |Y ω|)) μ) :
    0 ∈ interior (integrableExpSet X μ) := by
  refine mem_interior_integrableExpSet_of_ball (ε := ε / (|R| + 1)) (by positivity) fun t ht => ?_
  have htε : |t| * |R| ≤ ε := by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, lt_div_iff₀ (by positivity)] at ht
    nlinarith [abs_nonneg t, abs_nonneg R]
  refine (hY.const_mul (Real.exp (|t| * C))).mono'
    (Real.measurable_exp.comp_aemeasurable (hX.const_mul t)).aestronglyMeasurable
    (hXY.mono fun ω hω => ?_)
  rw [Real.norm_eq_abs, Real.abs_exp, ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  calc t * X ω ≤ |t| * |X ω| := (le_abs_self _).trans_eq (abs_mul _ _)
    _ ≤ |t| * (C + |R| * |Y ω|) := by gcongr; exact hω.trans (by gcongr; exact le_abs_self R)
    _ = |t| * C + |t| * |R| * |Y ω| := by ring
    _ ≤ |t| * C + ε * |Y ω| := by gcongr

/-- On a probability space, the derivative of `cgf X μ` at 0 is the expectation `∫ X ∂μ`. -/
theorem hasDerivAt_cgf_zero [IsProbabilityMeasure μ]
    (h : 0 ∈ interior (integrableExpSet X μ)) :
    HasDerivAt (cgf X μ) (∫ ω, X ω ∂μ) 0 := by
  simpa only [deriv_cgf_zero h, probReal_univ, div_one]
    using (analyticAt_cgf h).differentiableAt.hasDerivAt

/-- **The right derivative of the cumulant-generating function at zero is the mean**, for an
integrable variable with an exponential moment at one positive rate. Exponential moments at negative
rates are not needed. -/
theorem hasDerivWithinAt_cgf_zero [IsProbabilityMeasure μ] (hX : Integrable X μ) {r : ℝ}
    (hr : 0 < r) (hexp : Integrable (fun ω => Real.exp (r * X ω)) μ) :
    HasDerivWithinAt (cgf X μ) (∫ ω, X ω ∂μ) (Ici 0) 0 :=
  ((TauCeti.hasDerivWithinAt_mgf_zero hX hr hexp).log (by simp)).congr_deriv (by simp)

/-- **The cumulant-generating function is continuously differentiable up to zero** (Boucheron,
Lugosi and Massart, Exercise 2.6, for any mean): its derivative at `t` tends to the mean as
`t → 0+`, for an integrable variable with an exponential moment at one positive rate. -/
theorem tendsto_deriv_cgf_nhdsGT_zero [IsProbabilityMeasure μ] (hX : Integrable X μ) {r : ℝ}
    (hr : 0 < r) (hexp : Integrable (fun ω => Real.exp (r * X ω)) μ) :
    Tendsto (deriv (cgf X μ)) (𝓝[>] 0) (𝓝 (∫ ω, X ω ∂μ)) := by
  have hsub : Icc 0 r ⊆ integrableExpSet X μ := fun t ht =>
    integrable_exp_mul_of_nonneg_of_le hexp ht.1 ht.2
  have hint : Ioo 0 r ⊆ interior (integrableExpSet X μ) :=
    interior_maximal (Ioo_subset_Icc_self.trans hsub) isOpen_Ioo
  refine ConvexOn.tendsto_deriv_nhdsGT hr ?_ (fun t ht => ?_)
    (hasDerivWithinAt_cgf_zero hX hr hexp)
  · exact TauCeti.convexOn_cgf.subset (Ico_subset_Icc_self.trans hsub) (convex_Ico 0 r)
  · exact (analyticAt_cgf (hint ht)).differentiableAt.differentiableWithinAt

/-- **The Cramér transform is a supremum over the open interval** (Boucheron, Lugosi and Massart,
Exercise 2.6): in `sup (l t - log E exp (l X))` over all rates `l ≥ 0` with a finite exponential
moment, the rate `0` and the largest rate can be omitted. Some positive rate must be admissible. -/
theorem upperBounds_mul_sub_cgf_image_interior {r : ℝ} (hr : 0 < r)
    (hexp : Integrable (fun ω => Real.exp (r * X ω)) μ) [IsFiniteMeasure μ] (t : ℝ) :
    upperBounds ((fun l => l * t - cgf X μ l) '' interior (integrableExpSet X μ ∩ Ici 0)) =
      upperBounds ((fun l => l * t - cgf X μ l) '' (integrableExpSet X μ ∩ Ici 0)) := by
  have hc : Convex ℝ (integrableExpSet X μ ∩ Ici 0) :=
    convex_integrableExpSet.inter (convex_Ici 0)
  have hsub : Ioo 0 r ⊆ interior (integrableExpSet X μ ∩ Ici 0) := interior_maximal
    (fun l hl => ⟨integrable_exp_mul_of_nonneg_of_le hexp hl.1.le hl.2.le, hl.1.le⟩) isOpen_Ioo
  exact (((LinearMap.mulRight ℝ t).concaveOn hc).sub
    (TauCeti.convexOn_cgf.subset inter_subset_left hc)).upperBounds_image_interior
    ((nonempty_Ioo.2 hr).mono hsub)

/-- **The replica limit from one positive moment.** For a positive random variable `Z` with
`E |log Z| < ∞` and `E Z^r < ∞` for some `r > 0`, `(1 / t) * log ∫ Z^t ∂μ` tends to `∫ log Z ∂μ`
as `t → 0+`. Negative moments of `Z` are not needed. -/
theorem tendsto_log_integral_rpow_div_zero_pos_of_integrable [IsProbabilityMeasure μ]
    {Z : Ω → ℝ} (hZ : ∀ᵐ ω ∂μ, 0 < Z ω) (hlog : Integrable (fun ω => Real.log (Z ω)) μ) {r : ℝ}
    (hr : 0 < r) (hmom : Integrable (fun ω => Z ω ^ r) μ) :
    Tendsto (fun t => Real.log (∫ ω, Z ω ^ t ∂μ) / t)
      (𝓝[>] 0) (𝓝 (∫ ω, Real.log (Z ω) ∂μ)) := by
  have hexp : Integrable (fun ω => Real.exp (r * Real.log (Z ω))) μ := hmom.congr <| by
    filter_upwards [hZ] with ω hω
    rw [Real.rpow_def_of_pos hω, mul_comm]
  have h := hasDerivWithinAt_iff_tendsto_slope.1 (hasDerivWithinAt_cgf_zero hlog hr hexp)
  rw [Ici_sdiff_left] at h
  refine h.congr fun t => ?_
  rw [slope_def_field, cgf_zero, sub_zero]
  rw [sub_zero, integral_rpow_eq_mgf_log hZ]
  rfl

/-- For a positive random variable `Z`, `(1 / t) * log ∫ Z^t ∂μ` tends to `∫ log Z ∂μ`
as `t → 0+`, if `Z^t` is integrable for all `t` near `0`. -/
theorem tendsto_log_integral_rpow_div_zero_pos [IsProbabilityMeasure μ]
    {Z : Ω → ℝ} (hZ : ∀ᵐ ω ∂μ, 0 < Z ω)
    (h : 0 ∈ interior (integrableExpSet (fun ω => Real.log (Z ω)) μ)) :
    Tendsto (fun t => Real.log (∫ ω, Z ω ^ t ∂μ) / t)
      (𝓝[>] 0) (𝓝 (∫ ω, Real.log (Z ω) ∂μ)) := by
  have hev : ∀ᶠ r : ℝ in 𝓝[>] 0, r ∈ integrableExpSet (fun ω => Real.log (Z ω)) μ :=
    nhdsWithin_le_nhds (mem_interior_iff_mem_nhds.1 h)
  obtain ⟨r, hr, hr0⟩ := (hev.and self_mem_nhdsWithin).exists
  refine tendsto_log_integral_rpow_div_zero_pos_of_integrable hZ
    (integrable_of_mem_interior_integrableExpSet h) hr0 (hr.congr ?_)
  filter_upwards [hZ] with ω hω
  rw [Real.rpow_def_of_pos hω, mul_comm]

/-- The moment `t ↦ ∫ Z^t ∂μ` of a positive random variable has derivative `∫ log Z ∂μ` at `0`.
This is the "replica trick" `𝔼 log Z = d/dn 𝔼 Z^n |_{n = 0}`; its hypothesis is exactly that
`Z^t` is integrable for all `t` near `0`. -/
theorem hasDerivAt_integral_rpow_zero
    {Z : Ω → ℝ} (hZ : ∀ᵐ ω ∂μ, 0 < Z ω)
    (h : 0 ∈ interior (integrableExpSet (fun ω => Real.log (Z ω)) μ)) :
    HasDerivAt (fun t : ℝ => ∫ ω, Z ω ^ t ∂μ) (∫ ω, Real.log (Z ω) ∂μ) 0 := by
  have hd := (analyticAt_mgf h).differentiableAt.hasDerivAt
  rw [deriv_mgf_zero h] at hd
  refine hd.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
  beta_reduce
  rw [integral_rpow_eq_mgf_log hZ]

/-- **The replica trick.** For a positive random variable `Z` such that `Z^t` is integrable for
`t` near `0`, `(∫ Z^t ∂μ - 1) / t` tends to `∫ log Z ∂μ` as `t → 0`. -/
theorem tendsto_integral_rpow_sub_one_div_zero [IsProbabilityMeasure μ]
    {Z : Ω → ℝ} (hZ : ∀ᵐ ω ∂μ, 0 < Z ω)
    (h : 0 ∈ interior (integrableExpSet (fun ω => Real.log (Z ω)) μ)) :
    Tendsto (fun t : ℝ => ((∫ ω, Z ω ^ t ∂μ) - 1) / t) (𝓝[≠] 0)
      (𝓝 (∫ ω, Real.log (Z ω) ∂μ)) := by
  have h0 : (∫ ω, Z ω ^ (0 : ℝ) ∂μ) = 1 := by simp
  simpa [h0, div_eq_mul_inv, mul_comm] using (hasDerivAt_integral_rpow_zero hZ h).tendsto_slope_zero

end ProbabilityTheory
