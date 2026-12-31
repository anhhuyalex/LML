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
import LeanMachineLearning.ForMathlib.Probability.IsoperimetricEnlargement
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
import Mathlib.Topology.MetricSpace.ThickenedIndicator
import TauCeti.Analysis.Real.Sqrt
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

Bobkov's inequality for a function that is `1` on a closed set `B`, is `0` outside `B_d` and is an
affine function of the distance to `B` in between bounds the growth of `μ (B_d)` at `d = 0` from
below by `I (μ (B))`. The general result of `IsoperimetricEnlargement.lean` then gives the
statement for enlargements of any size. Neither a covering argument nor the differentiability of
`μ (A_s)` is needed, and `A` can be any set.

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

/-- Bobkov's inequality for an affine function of the distance to `A` between two enlargements. -/
private lemma exists_gaussianIsoperimetricProfile_le_mul_measureReal
    (hμ : ∀ f : E → ℝ, (∃ K, LipschitzWith K f) → (∀ x, f x ∈ Icc (0 : ℝ) 1) →
      gaussianIsoperimetricProfile (∫ x, f x ∂μ) ≤
        ∫ x, √(gaussianIsoperimetricProfile (f x) ^ 2 + ‖fderiv ℝ f x‖ ^ 2) ∂μ)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) :
    ∃ m ∈ Icc (μ.real (cthickening s A)) (μ.real (cthickening t A)),
      gaussianIsoperimetricProfile m ≤ (gaussianPDFReal 0 1 0 + (t - s)⁻¹) *
        (μ.real (cthickening t A) - μ.real (cthickening s A)) := by
  have hts : 0 < t - s := sub_pos.2 hst
  let f : E → ℝ := fun x => thickenedIndicator hts (cthickening s A) x
  have hf0 (x : E) : 0 ≤ f x := NNReal.coe_nonneg _
  have hf1 (x : E) : f x ≤ 1 := NNReal.coe_le_one.2 (thickenedIndicator_le_one hts _ x)
  have hfL : LipschitzWith (t - s).toNNReal⁻¹ f := lipschitzWith_thickenedIndicator hts _
  have hone {x : E} (hx : x ∈ cthickening s A) : f x = 1 :=
    congrArg NNReal.toReal (thickenedIndicator_one hts _ hx)
  have hzero {x : E} (hx : x ∉ cthickening t A) : f x = 0 :=
    congrArg NNReal.toReal (thickenedIndicator_zero hts _ fun h => hx
      (thickening_subset_cthickening t A (by simpa using thickening_cthickening_subset _ hs A h)))
  have hms (r : ℝ) : MeasurableSet (cthickening r A) := isClosed_cthickening.measurableSet
  have hfi : Integrable f μ := .of_bound hfL.continuous.aestronglyMeasurable 1
    (.of_forall fun x => (Real.norm_of_nonneg (hf0 x)).trans_le (hf1 x))
  refine ⟨∫ x, f x ∂μ, ⟨?_, ?_⟩, (hμ f ⟨_, hfL⟩ fun x => ⟨hf0 x, hf1 x⟩).trans ?_⟩
  · rw [← integral_indicator_one (hms s)]
    refine integral_mono ((integrable_const 1).indicator (hms s)) hfi fun x => ?_
    exact indicator_le' (g := f) (fun x hx => (hone hx).ge) (fun x _ => hf0 x) x
  · rw [← integral_indicator_one (hms t)]
    refine integral_mono hfi ((integrable_const 1).indicator (hms t)) fun x => ?_
    exact le_indicator (f := f) (fun x _ => hf1 x) (fun x hx => (hzero hx).le) x
  · rw [← measureReal_sdiff (cthickening_mono hst.le A) (hms s), mul_comm, ← smul_eq_mul,
      ← integral_indicator_const _ ((hms t).diff (hms s))]
    refine integral_mono_of_nonneg (.of_forall fun x => Real.sqrt_nonneg _)
      ((integrable_const _).indicator ((hms t).diff (hms s))) (.of_forall fun x => ?_)
    refine le_indicator (f := fun x => √(gaussianIsoperimetricProfile (f x) ^ 2 +
      ‖fderiv ℝ f x‖ ^ 2)) (fun x _ => ?_) (fun x hx => ?_) x
    · refine (Real.sqrt_add_le_add_sqrt _ _).trans ?_
      rw [Real.sqrt_sq (gaussianIsoperimetricProfile_nonneg _), Real.sqrt_sq (norm_nonneg _)]
      refine add_le_add (gaussianIsoperimetricProfile_le _)
        ((norm_fderiv_le_of_lipschitz ℝ hfL).trans_eq ?_)
      rw [NNReal.coe_inv, Real.coe_toNNReal _ hts.le]
    · have hext : gaussianIsoperimetricProfile (f x) = 0 ∧ fderiv ℝ f x = 0 := by
        by_cases hxt : x ∈ cthickening t A
        · have h1 := hone (not_not.1 fun h => hx ⟨hxt, h⟩)
          exact ⟨by rw [h1, gaussianIsoperimetricProfile_one],
            IsLocalMax.fderiv_eq_zero (.of_forall fun y => (hf1 y).trans_eq h1.symm)⟩
        · have h0 := hzero hxt
          exact ⟨by rw [h0, gaussianIsoperimetricProfile_zero],
            IsLocalMin.fderiv_eq_zero (.of_forall fun y => h0.trans_le (hf0 y))⟩
      simp [hext.1, hext.2]

/-- Bobkov's inequality bounds the growth of the enlargements of a closed set at the radius `0`. -/
private lemma eventually_mul_lt_measureReal_cthickening_sub
    (hμ : ∀ f : E → ℝ, (∃ K, LipschitzWith K f) → (∀ x, f x ∈ Icc (0 : ℝ) 1) →
      gaussianIsoperimetricProfile (∫ x, f x ∂μ) ≤
        ∫ x, √(gaussianIsoperimetricProfile (f x) ^ 2 + ‖fderiv ℝ f x‖ ^ 2) ∂μ)
    (hA : IsClosed A) {r : ℝ} (hr : r < gaussianIsoperimetricProfile (μ.real A)) :
    ∀ᶠ d in 𝓝[>] 0, r * d < μ.real (cthickening d A) - μ.real A := by
  have hG : Tendsto (fun d ↦ μ.real (cthickening d A)) (𝓝[>] 0) (𝓝 (μ.real A)) :=
    ((ENNReal.tendsto_toReal (measure_ne_top μ A)).comp (tendsto_measure_cthickening_of_isClosed
      ⟨1, one_pos, measure_ne_top _ _⟩ hA)).mono_left nhdsWithin_le_nhds
  have h0 : cthickening 0 A = A := by rw [cthickening_zero, hA.closure_eq]
  choose! m hm hle using fun d (hd : d ∈ Ioi (0 : ℝ)) ↦
    exists_gaussianIsoperimetricProfile_le_mul_measureReal (A := A) hμ le_rfl hd
  simp only [h0, sub_zero] at hm hle
  have hmA : Tendsto m (𝓝[>] 0) (𝓝 (μ.real A)) := tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds hG (eventually_mem_nhdsWithin.mono fun d hd ↦ (hm d hd).1)
    (eventually_mem_nhdsWithin.mono fun d hd ↦ (hm d hd).2)
  have hlim : Tendsto (fun d ↦ r + gaussianPDFReal 0 1 0 * (r * d)) (𝓝[>] 0) (𝓝 r) := by
    have : Continuous fun d ↦ r + gaussianPDFReal 0 1 0 * (r * d) := by fun_prop
    simpa using (this.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  filter_upwards [hlim.eventually_lt
    ((continuous_gaussianIsoperimetricProfile.tendsto _).comp hmA) hr, self_mem_nhdsWithin]
    with d hd hd0
  have hd0' : 0 < d := hd0
  have hc : 0 < gaussianPDFReal 0 1 0 + d⁻¹ :=
    add_pos (gaussianPDFReal_pos 0 1 0 one_ne_zero) (inv_pos.2 hd0')
  refine lt_of_mul_lt_mul_left (lt_of_eq_of_lt ?_ (hd.trans_le (hle d hd0))) hc.le
  field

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
    (monotone_cdf _) (cdf_le_one _) (hasDerivAt_cdf_gaussianReal 0 one_ne_zero)
    (fun x _ _ ↦ gaussianPDFReal_pos 0 1 x one_ne_zero) zero_le_one (fun B hB x hx _ _ r hr ↦ ?_)
    (cdf_gaussianReal_pos 0 one_ne_zero a) ha ht
  · rwa [one_mul] at h
  · refine (eventually_mul_lt_measureReal_cthickening_sub hμ hB ?_).frequently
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
      liminf (fun t => μ (thickening t A \ A) / ENNReal.ofReal t) (𝓝[>] 0) := by
  rcases measureReal_nonneg.eq_or_lt with h0 | h0
  · rw [← h0, gaussianIsoperimetricProfile_zero, ENNReal.ofReal_zero]
    exact zero_le
  rcases (measureReal_le_one (μ := μ) (s := A)).eq_or_lt with h1 | h1
  · rw [h1, gaussianIsoperimetricProfile_one, ENNReal.ofReal_zero]
    exact zero_le
  obtain ⟨a, ha⟩ : ∃ a, cdf (gaussianReal 0 1) a = μ.real A :=
    ⟨_, cdf_quantile_gaussianReal 0 one_ne_zero ⟨h0, h1⟩⟩
  rw [← ha, gaussianIsoperimetricProfile_cdf,
    ← (tendsto_ofReal_cdf_gaussianReal_add_sub_div a).liminf_eq]
  refine liminf_le_liminf ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  refine ENNReal.div_le_div_right (ENNReal.ofReal_le_of_le_toReal ?_) _
  rw [ha]
  exact (sub_le_sub_right (cdf_gaussianReal_add_le_measureReal_thickening hμ ha.le ht) _).trans
    le_measureReal_sdiff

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
