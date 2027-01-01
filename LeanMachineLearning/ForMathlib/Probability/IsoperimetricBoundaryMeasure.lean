/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.MetricSpace.Thickening
import LeanMachineLearning.ForMathlib.Analysis.Calculus.ThickenedIndicatorDeriv
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.MetricSpace.ThickenedIndicator
import TauCeti.Analysis.Real.Sqrt
import TauCeti.Topology.MetricSpace.Thickening

/-!
# From an inequality for functions to the boundary measure of sets

Let `α` be a nonnegative continuous function with `α (0) = α (1) = 0`, and let `μ` be a probability
measure on a normed space with `α (∫ f ∂μ) ≤ ∫ √(α (f) ^ 2 + ‖f'‖ ^ 2) ∂μ` for all Lipschitz
functions `f` with values in `[0, 1]`. Then the lower limit of `μ (A_t \ A) / t` for `t → 0` is at
least `α (μ (A))` for every set `A`, where `A_t` is the enlargement of `A` by `t`.

For the Gaussian isoperimetric function `α = I` this is the way from Bobkov's inequality to the
Gaussian isoperimetric theorem. For `α (x) = c x (1 - x)` it gives a bound for the Cheeger constant.

## The proof

For a closed set `A` the inequality is applied to a function that is `1` on `A`, is `0` outside
`A_t` and is an affine function of the distance to `A` in between. If the closure of `A` has a
larger measure than `A`, then the lower limit is infinite.

## Main results

* `ProbabilityTheory.eventually_mul_lt_measureReal_cthickening_sub_of_functional`: the growth of the
  enlargements of a closed set.
* `ProbabilityTheory.ofReal_apply_le_liminf_measure_thickening_sdiff`: the boundary measure of any
  set.

## References

* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities*, Oxford University Press
  (2013), Section 10.4.
-/

public section

open MeasureTheory Filter Set Metric
open scoped NNReal Topology

namespace ProbabilityTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [IsProbabilityMeasure μ] {α : ℝ → ℝ}

/-- The inequality for an affine function of the distance to `A` between two enlargements. -/
private lemma exists_apply_le_mul_measureReal {A : Set E} {B : ℝ} (hαn : ∀ x, 0 ≤ α x)
    (hα0 : α 0 = 0) (hα1 : α 1 = 0) (hB : ∀ x ∈ Icc (0 : ℝ) 1, α x ≤ B)
    (hμ : ∀ f : E → ℝ, (∃ K, LipschitzWith K f) → (∀ x, f x ∈ Icc (0 : ℝ) 1) →
      α (∫ x, f x ∂μ) ≤ ∫ x, √(α (f x) ^ 2 + ‖fderiv ℝ f x‖ ^ 2) ∂μ)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) :
    ∃ m ∈ Icc (μ.real (cthickening s A)) (μ.real (cthickening t A)),
      α m ≤ (B + (t - s)⁻¹) * (μ.real (cthickening t A) - μ.real (cthickening s A)) := by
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
    refine le_indicator (f := fun x => √(α (f x) ^ 2 +
      ‖fderiv ℝ f x‖ ^ 2)) (fun x _ => ?_) (fun x hx => ?_) x
    · refine (Real.sqrt_add_le_add_sqrt _ _).trans ?_
      rw [Real.sqrt_sq (hαn _), Real.sqrt_sq (norm_nonneg _)]
      exact add_le_add (hB _ ⟨hf0 x, hf1 x⟩) (norm_fderiv_thickenedIndicator_le hts _ x)
    · have hα : α (f x) = 0 := by
        by_cases hxt : x ∈ cthickening t A
        · rw [hone (not_not.1 fun h => hx ⟨hxt, h⟩), hα1]
        · rw [hzero hxt, hα0]
      have hfd : fderiv ℝ f x = 0 := fderiv_thickenedIndicator_of_notMem hts fun h =>
        hx ⟨thickening_subset_cthickening t A
          (by simpa using thickening_cthickening_subset _ hs A h.1), h.2⟩
      simp [hα, hfd]

/-- **From an inequality for functions to small enlargements.** Suppose that
`α (∫ f ∂μ) ≤ ∫ √(α (f) ^ 2 + ‖f'‖ ^ 2) ∂μ` for all Lipschitz functions `f` with values in `[0, 1]`.
If `A` is closed and `r < α (μ (A))`, then `μ (A_d) - μ (A) > r d` for all small `d > 0`. -/
theorem eventually_mul_lt_measureReal_cthickening_sub_of_functional (hα : Continuous α)
    (hαn : ∀ x, 0 ≤ α x) (hα0 : α 0 = 0) (hα1 : α 1 = 0)
    (hμ : ∀ f : E → ℝ, (∃ K, LipschitzWith K f) → (∀ x, f x ∈ Icc (0 : ℝ) 1) →
      α (∫ x, f x ∂μ) ≤ ∫ x, √(α (f x) ^ 2 + ‖fderiv ℝ f x‖ ^ 2) ∂μ)
    {A : Set E} (hA : IsClosed A) {r : ℝ} (hr : r < α (μ.real A)) :
    ∀ᶠ d in 𝓝[>] 0, r * d < μ.real (cthickening d A) - μ.real A := by
  obtain ⟨y, hy, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 (zero_le_one' ℝ))
    hα.continuousOn
  obtain ⟨B, hB0, hB⟩ : ∃ B, 0 ≤ B ∧ ∀ x ∈ Icc (0 : ℝ) 1, α x ≤ B :=
    ⟨α y, hαn y, fun x hx => hmax hx⟩
  have hG : Tendsto (fun d ↦ μ.real (cthickening d A)) (𝓝[>] 0) (𝓝 (μ.real A)) :=
    ((ENNReal.tendsto_toReal (measure_ne_top μ A)).comp (tendsto_measure_cthickening_of_isClosed
      ⟨1, one_pos, measure_ne_top _ _⟩ hA)).mono_left nhdsWithin_le_nhds
  have h0 : cthickening 0 A = A := by rw [cthickening_zero, hA.closure_eq]
  choose! m hm hle using fun d (hd : d ∈ Ioi (0 : ℝ)) ↦
    exists_apply_le_mul_measureReal (A := A) hαn hα0 hα1 hB hμ le_rfl hd
  simp only [h0, sub_zero] at hm hle
  have hmA : Tendsto m (𝓝[>] 0) (𝓝 (μ.real A)) := tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds hG (eventually_mem_nhdsWithin.mono fun d hd ↦ (hm d hd).1)
    (eventually_mem_nhdsWithin.mono fun d hd ↦ (hm d hd).2)
  have hlim : Tendsto (fun d ↦ r + B * (r * d)) (𝓝[>] 0) (𝓝 r) := by
    have : Continuous fun d ↦ r + B * (r * d) := by fun_prop
    simpa using (this.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  filter_upwards [hlim.eventually_lt
    ((hα.tendsto _).comp hmA) hr, self_mem_nhdsWithin]
    with d hd hd0
  have hd0' : 0 < d := hd0
  have hc : 0 < B + d⁻¹ := add_pos_of_nonneg_of_pos hB0 (inv_pos.2 hd0')
  refine lt_of_mul_lt_mul_left (lt_of_eq_of_lt ?_ (hd.trans_le (hle d hd0))) hc.le
  field

/-- **From an inequality for functions to the boundary measure.** Suppose that
`α (∫ f ∂μ) ≤ ∫ √(α (f) ^ 2 + ‖f'‖ ^ 2) ∂μ` for all Lipschitz functions `f` with values in `[0, 1]`.
Then the lower limit of `μ (A_t \ A) / t` for `t → 0` is at least `α (μ (A))`. The set `A` does not
need to be measurable. -/
theorem ofReal_apply_le_liminf_measure_thickening_sdiff (hα : Continuous α)
    (hαn : ∀ x, 0 ≤ α x) (hα0 : α 0 = 0) (hα1 : α 1 = 0)
    (hμ : ∀ f : E → ℝ, (∃ K, LipschitzWith K f) → (∀ x, f x ∈ Icc (0 : ℝ) 1) →
      α (∫ x, f x ∂μ) ≤ ∫ x, √(α (f x) ^ 2 + ‖fderiv ℝ f x‖ ^ 2) ∂μ) (A : Set E) :
    ENNReal.ofReal (α (μ.real A)) ≤
      liminf (fun t => μ (thickening t A \ A) / ENNReal.ofReal t) (𝓝[>] 0) := by
  have hsub (t : ℝ) (ht : 0 < t) : closure A ⊆ thickening t A := closure_subset_thickening ht A
  rcases (measureReal_mono (μ := μ) (subset_closure (s := A))).eq_or_lt with heq | hlt
  · refine le_of_forall_lt fun q hq => ?_
    obtain ⟨r, hr0, rfl⟩ : ∃ r : ℝ, 0 ≤ r ∧ ENNReal.ofReal r = q :=
      ⟨q.toReal, ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hq.ne_top⟩
    obtain ⟨r', hrr', hr'⟩ := exists_between ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg hr0).1 hq)
    refine ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg hr0).2 hrr').trans_le
      (le_liminf_of_le (by isBoundedDefault) ?_)
    have h := eventually_mul_lt_measureReal_cthickening_sub_of_functional hα hαn hα0 hα1 hμ
      (isClosed_closure (s := A)) (heq ▸ hr')
    simp only [cthickening_closure, ← heq] at h
    obtain ⟨δ, hδ, hsδ⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 h
    filter_upwards [Ioo_mem_nhdsGT hδ] with t ht
    have ht0 : 0 < t := ht.1
    rw [ENNReal.le_div_iff_mul_le (.inl (ENNReal.ofReal_pos.2 ht0).ne')
      (.inl ENNReal.ofReal_ne_top),
      ← ENNReal.ofReal_mul (hr0.trans hrr'.le)]
    refine ENNReal.ofReal_le_of_le_toReal (le_trans ?_ le_measureReal_sdiff)
    refine le_of_tendsto (x := 𝓝[<] t) ((tendsto_const_nhds.mul tendsto_id).mono_left
      nhdsWithin_le_nhds) ?_
    filter_upwards [Ioo_mem_nhdsLT ht0] with d hd
    exact (hsδ ⟨hd.1, hd.2.trans ht.2⟩).le.trans
      (sub_le_sub_right (measureReal_mono (cthickening_subset_thickening' ht0 hd.2 A)) _)
  · have h0 : Tendsto (fun t => ENNReal.ofReal (μ.real (closure A) - μ.real A) / ENNReal.ofReal t)
        (𝓝[>] 0) (𝓝 ⊤) := by
      have h := ENNReal.Tendsto.const_div (a := ENNReal.ofReal (μ.real (closure A) - μ.real A))
        ((ENNReal.continuous_ofReal.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0)))
        (.inr ENNReal.ofReal_ne_top)
      rwa [ENNReal.ofReal_zero, ENNReal.div_zero (ENNReal.ofReal_pos.2 (sub_pos.2 hlt)).ne'] at h
    refine le_top.trans (h0.liminf_eq.ge.trans (liminf_le_liminf ?_))
    filter_upwards [self_mem_nhdsWithin] with t ht
    refine ENNReal.div_le_div_right (ENNReal.ofReal_le_of_le_toReal ?_) _
    exact (sub_le_sub_right (measureReal_mono (hsub t ht)) _).trans le_measureReal_sdiff

end ProbabilityTheory
