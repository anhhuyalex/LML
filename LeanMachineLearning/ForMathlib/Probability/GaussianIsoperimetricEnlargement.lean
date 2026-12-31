/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Probability.CDF
public import Mathlib.Topology.MetricSpace.Thickening
public import TauCeti.Probability.Distributions.Gaussian.IsoperimetricProfile
import LeanMachineLearning.ForMathlib.Probability.IsoperimetricBoundaryMeasure
import LeanMachineLearning.ForMathlib.Probability.IsoperimetricEnlargement
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.Gaussian.Quantile
import TauCeti.Topology.MetricSpace.Thickening

/-!
# From Bobkov's inequality to the Gaussian isoperimetric theorem

Let `Φ` be the distribution function of the standard Gaussian law and let `I = φ ∘ Φ⁻¹` be the
Gaussian isoperimetric function. A probability measure `μ` on a normed space satisfies Bobkov's
inequality if `I (∫ f ∂μ) ≤ ∫ √(I (f) ^ 2 + ‖f'‖ ^ 2) ∂μ` for all Lipschitz functions `f` with
values in `[0, 1]`. We show that then `Φ (a) ≤ μ (A)` implies `Φ (a + t) ≤ μ (A_t)`, where `A_t` is
the enlargement of `A` by `t`. For the standard Gaussian measure this is the Gaussian isoperimetric
theorem, because half-spaces give equality.

## The proof

The general result of `IsoperimetricBoundaryMeasure.lean` for inequalities with a function in place
of `I` bounds the growth of `μ (B_d)` at `d = 0` from below by `I (μ (B))`. The general result of
`IsoperimetricEnlargement.lean` then gives the statement for enlargements of any size. Neither a
covering argument nor the differentiability of `μ (A_s)` is needed, and `A` can be any set.

## Main results

* `ProbabilityTheory.cdf_gaussianReal_add_le_measureReal_cthickening` and
  `ProbabilityTheory.cdf_gaussianReal_add_le_measureReal_thickening`: closed and open enlargements.
* `ProbabilityTheory.ofReal_gaussianIsoperimetricProfile_le_liminf_measure_thickening_sdiff`: the
  boundary measure.
* `ProbabilityTheory.measureReal_add_le_le_one_sub_cdf_of_lipschitzWith`: Lipschitz functions.

## References

* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities*, Oxford University Press
  (2013), Sections 10.4 and 10.5.
-/

public section

open MeasureTheory Filter Set Metric TauCeti.Probability
open scoped NNReal Topology

namespace ProbabilityTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [IsProbabilityMeasure μ] {A : Set E}

/-- **Bobkov's inequality implies the Gaussian isoperimetric theorem**, for closed enlargements
(Boucheron, Lugosi and Massart, Theorem 10.15). Let `μ` be a probability measure on a normed space
with `I (∫ f ∂μ) ≤ ∫ √(I (f) ^ 2 + ‖f'‖ ^ 2) ∂μ` for all Lipschitz functions `f` with values in
`[0, 1]`. If `Φ (a) ≤ μ (A)`, then `Φ (a + t) ≤ μ {x | dist (x, A) ≤ t}` for all `t ≥ 0`. The set
`A` does not need to be measurable. -/
theorem cdf_gaussianReal_add_le_measureReal_cthickening
    (hμ : ∀ f : E → ℝ, (∃ K, LipschitzWith K f) → (∀ x, f x ∈ Icc (0 : ℝ) 1) →
      gaussianIsoperimetricProfile (∫ x, f x ∂μ) ≤
        ∫ x, √(gaussianIsoperimetricProfile (f x) ^ 2 + ‖fderiv ℝ f x‖ ^ 2) ∂μ)
    {a t : ℝ} (ha : cdf (gaussianReal 0 1) a ≤ μ.real A) (ht : 0 ≤ t) :
    cdf (gaussianReal 0 1) (a + t) ≤ μ.real (cthickening t A) := by
  have h := le_measureReal_cthickening_of_frequently (F := cdf (gaussianReal 0 1)) (c := 1)
    (cdf_le_one _) (hasDerivAt_cdf_gaussianReal 0 one_ne_zero)
    (fun x _ _ ↦ gaussianPDFReal_pos 0 1 x one_ne_zero) (fun B hB x hx _ _ r hr ↦ ?_)
    (cdf_gaussianReal_pos 0 one_ne_zero a) ha ht
  · rwa [one_mul] at h
  · refine (eventually_mul_lt_measureReal_cthickening_sub_of_functional
      continuous_gaussianIsoperimetricProfile gaussianIsoperimetricProfile_nonneg
      gaussianIsoperimetricProfile_zero gaussianIsoperimetricProfile_one hμ hB ?_).frequently
    rwa [hx, gaussianIsoperimetricProfile_cdf, ← one_mul (gaussianPDFReal 0 1 x)]

/-- **Bobkov's inequality implies the Gaussian isoperimetric theorem** (Boucheron, Lugosi and
Massart, Theorem 10.15): the version of
`ProbabilityTheory.cdf_gaussianReal_add_le_measureReal_cthickening` for the open enlargement
`{x | dist (x, A) < t}`, for `t > 0`. -/
theorem cdf_gaussianReal_add_le_measureReal_thickening
    (hμ : ∀ f : E → ℝ, (∃ K, LipschitzWith K f) → (∀ x, f x ∈ Icc (0 : ℝ) 1) →
      gaussianIsoperimetricProfile (∫ x, f x ∂μ) ≤
        ∫ x, √(gaussianIsoperimetricProfile (f x) ^ 2 + ‖fderiv ℝ f x‖ ^ 2) ∂μ)
    {a t : ℝ} (ha : cdf (gaussianReal 0 1) a ≤ μ.real A) (ht : 0 < t) :
    cdf (gaussianReal 0 1) (a + t) ≤ μ.real (thickening t A) := by
  have hc := (lipschitzWith_cdf_gaussianReal 0 (one_ne_zero (α := NNReal))).continuous.comp
    (continuous_const.add continuous_id : Continuous fun s => a + s)
  refine le_of_tendsto ((hc.tendsto t).mono_left nhdsWithin_le_nhds) (x := 𝓝[<] t) ?_
  filter_upwards [Ioo_mem_nhdsLT ht] with s hs
  exact (cdf_gaussianReal_add_le_measureReal_cthickening hμ ha hs.1.le).trans
    (measureReal_mono (cthickening_subset_thickening' ht hs.2 A))

/-- The increments of the Gaussian distribution function from the right, as extended nonnegative
numbers. -/
theorem tendsto_ofReal_cdf_gaussianReal_add_sub_div (a : ℝ) :
    Tendsto (fun t => ENNReal.ofReal (cdf (gaussianReal 0 1) (a + t) - cdf (gaussianReal 0 1) a) /
      ENNReal.ofReal t) (𝓝[>] 0) (𝓝 (ENNReal.ofReal (gaussianPDFReal 0 1 a))) := by
  have h := (hasDerivAt_iff_tendsto_slope_zero.1 (hasDerivAt_cdf_gaussianReal 0 one_ne_zero a))
    |>.mono_left (nhdsWithin_mono 0 fun t ht => (mem_Ioi.1 ht).ne')
  refine (ENNReal.tendsto_ofReal h).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [← ENNReal.ofReal_div_of_pos ht, smul_eq_mul, div_eq_inv_mul]

/-- **Bobkov's inequality implies the Gaussian isoperimetric inequality for the boundary measure**
(Boucheron, Lugosi and Massart, Theorem 10.14). The lower limit of `μ (A_t \ A) / t` for `t → 0` is
at least `I (μ (A))`. The set `A` does not need to be measurable. -/
theorem ofReal_gaussianIsoperimetricProfile_le_liminf_measure_thickening_sdiff
    (hμ : ∀ f : E → ℝ, (∃ K, LipschitzWith K f) → (∀ x, f x ∈ Icc (0 : ℝ) 1) →
      gaussianIsoperimetricProfile (∫ x, f x ∂μ) ≤
        ∫ x, √(gaussianIsoperimetricProfile (f x) ^ 2 + ‖fderiv ℝ f x‖ ^ 2) ∂μ) (A : Set E) :
    ENNReal.ofReal (gaussianIsoperimetricProfile (μ.real A)) ≤
      liminf (fun t => μ (thickening t A \ A) / ENNReal.ofReal t) (𝓝[>] 0) :=
  ofReal_apply_le_liminf_measure_thickening_sdiff continuous_gaussianIsoperimetricProfile
    gaussianIsoperimetricProfile_nonneg gaussianIsoperimetricProfile_zero
    gaussianIsoperimetricProfile_one hμ A

/-- **Lipschitz functions under Bobkov's inequality** (Boucheron, Lugosi and Massart,
Theorem 10.17). Let `f` be Lipschitz with constant `K`. If `f ≤ m` has probability at least `Φ (a)`,
then `f ≥ m + t` has probability at most `1 - Φ (a + t / K)` for all `t > 0`. The book states the
case `a = 0`, in which `m` is a median. -/
theorem measureReal_add_le_le_one_sub_cdf_of_lipschitzWith
    (hμ : ∀ f : E → ℝ, (∃ K, LipschitzWith K f) → (∀ x, f x ∈ Icc (0 : ℝ) 1) →
      gaussianIsoperimetricProfile (∫ x, f x ∂μ) ≤
        ∫ x, √(gaussianIsoperimetricProfile (f x) ^ 2 + ‖fderiv ℝ f x‖ ^ 2) ∂μ)
    {f : E → ℝ} {K : ℝ≥0} (hf : LipschitzWith K f) {a m t : ℝ}
    (hm : cdf (gaussianReal 0 1) a ≤ μ.real {x | f x ≤ m}) (ht : 0 < t) :
    μ.real {x | m + t ≤ f x} ≤ 1 - cdf (gaussianReal 0 1) (a + t / K) := by
  rcases eq_or_ne K 0 with rfl | hK
  · have he : {x | m + t ≤ f x} = ∅ := by
      obtain ⟨y, hy⟩ : {x | f x ≤ m}.Nonempty := ne_empty_iff_nonempty.1 fun h => by
        rw [h, measureReal_empty] at hm
        exact hm.not_gt (cdf_gaussianReal_pos 0 one_ne_zero a)
      refine eq_empty_of_forall_notMem fun x hx => ?_
      have := (le_abs_self _).trans (hf.dist_le_mul x y)
      simp only [NNReal.coe_zero, zero_mul, mem_ofPred_eq] at this hx hy
      linarith
    rw [he, measureReal_empty]
    exact sub_nonneg.2 (cdf_le_one _ _)
  · have hsub : {x | m + t ≤ f x} ⊆ (thickening (t / K) {x | f x ≤ m})ᶜ := fun x hx hxt => ?_
    · exact (measureReal_mono hsub).trans ((probReal_compl_eq_one_sub
        isOpen_thickening.measurableSet).trans_le (sub_le_sub_left
          (cdf_gaussianReal_add_le_measureReal_thickening hμ hm (by positivity)) 1))
    obtain ⟨y, hy, hxy⟩ := mem_thickening_iff.1
      (hf.thickening_preimage_subset_preimage_thickening (R := t) (Iic m) hxt)
    simp only [mem_ofPred_eq, mem_Iic] at hx hy
    linarith [(le_abs_self _).trans_lt hxy]

end ProbabilityTheory
