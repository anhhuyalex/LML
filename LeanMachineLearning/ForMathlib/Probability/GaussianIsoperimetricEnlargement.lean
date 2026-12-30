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
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.MetricSpace.ThickenedIndicator
import TauCeti.Analysis.Real.Sqrt
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Topology.MetricSpace.Thickening
import TauCeti.Topology.Order.LocalMonotone

/-!
# From Bobkov's inequality to the Gaussian isoperimetric theorem

Let `Φ` be the distribution function of the standard Gaussian law and let `I = φ ∘ Φ⁻¹` be the
Gaussian isoperimetric function. A probability measure `μ` on a normed space satisfies Bobkov's
inequality if `I (∫ f ∂μ) ≤ ∫ √(I (f) ^ 2 + ‖f'‖ ^ 2) ∂μ` for all Lipschitz functions `f` with
values in `[0, 1]`. We show that then `Φ (a) ≤ μ (A)` implies `Φ (a + t) ≤ μ (A_t)`, where `A_t` is
the enlargement of `A` by `t`. For the standard Gaussian measure this is the Gaussian isoperimetric
theorem, because half-spaces give equality.

## The proof

Bobkov's inequality for a function that is `1` on `A_s`, is `0` outside `A_t` and is an affine
function of the distance to `A` in between bounds the growth of `μ (A_s)` from below. In terms of
`a (s) = Φ⁻¹ (μ (A_s))` the bound is `a (t) - a (s) ≥ (t - s) (1 - O (t - s))`, uniformly in `s`.
Hence `a (s) - c s` is increasing for every `c < 1`. Neither a covering argument nor the
differentiability of `μ (A_s)` is needed, and `A` can be any set.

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

/-- The standard Gaussian distribution function takes all values in `(0, 1)`. -/
private lemma exists_cdf_gaussianReal_eq {m : ℝ} (hm : m ∈ Ioo 0 1) :
    ∃ z, cdf (gaussianReal 0 1) z = m :=
  mem_range_of_exists_le_of_exists_ge (lipschitzWith_cdf_gaussianReal 0 one_ne_zero).continuous
    ((tendsto_cdf_atBot _).eventually_le_const hm.1).exists
    ((tendsto_cdf_atTop _).eventually_const_le hm.2).exists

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

/-- The Gaussian density at two points of `[-M, M]`. -/
private lemma gaussianPDFReal_le_mul_exp {M x y : ℝ} (hx : |x| ≤ M) (hy : |y| ≤ M) :
    gaussianPDFReal 0 1 x ≤ gaussianPDFReal 0 1 y * Real.exp (M * |x - y|) := by
  simp only [gaussianPDFReal_def, sub_zero, NNReal.coe_one, mul_one]
  rw [mul_assoc, ← Real.exp_add]
  gcongr
  have h : (y - x) * (y + x) ≤ |x - y| * (2 * M) := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul, abs_sub_comm]
    exact mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (by linarith)) (abs_nonneg _)
  nlinarith

/-- The increment of the distribution function between two points of `[-M, M]`. -/
private lemma cdf_sub_cdf_le_mul_exp {M x y z : ℝ} (hx : |x| ≤ M) (hy : |y| ≤ M)
    (hz : z ∈ Icc x y) : cdf (gaussianReal 0 1) y - cdf (gaussianReal 0 1) x ≤
      gaussianPDFReal 0 1 z * Real.exp (M * (y - x)) * (y - x) := by
  have hxy := hz.1.trans hz.2
  have hM {w : ℝ} (hw : w ∈ Icc x y) : |w| ≤ M :=
    abs_le.2 ⟨(abs_le.1 hx).1.trans hw.1, hw.2.trans (abs_le.1 hy).2⟩
  have hd (w : ℝ) := hasDerivAt_cdf_gaussianReal 0 one_ne_zero w
  have h := (convex_Icc x y).norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ)
    (f := cdf (gaussianReal 0 1)) (C := gaussianPDFReal 0 1 z * Real.exp (M * (y - x)))
    (fun w _ => (hd w).differentiableAt) (fun w hw => ?_) (left_mem_Icc.2 hxy)
    (right_mem_Icc.2 hxy)
  · rw [Real.norm_of_nonneg (sub_nonneg.2 hxy)] at h
    exact (Real.le_norm_self _).trans h
  · rw [(hd w).deriv, Real.norm_of_nonneg (gaussianPDFReal_nonneg _ _ _)]
    refine (gaussianPDFReal_le_mul_exp (hM hw) (hM hz)).trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_ ((abs_nonneg x).trans hx)))
      (gaussianPDFReal_nonneg _ _ _))
    exact abs_sub_le_iff.2 ⟨by linarith [hw.2, hz.1], by linarith [hz.2, hw.1]⟩

/-- One step of length `d`: the increment of `Φ` bounds the increment of its argument. -/
private lemma mul_le_sub_of_gaussianPDFReal_le {M u v z c c₀ d : ℝ} (hu : |u| ≤ M) (hv : |v| ≤ M)
    (hz : z ∈ Icc u v) (hd : 0 < d) (hc : c ≤ 1)
    (hle : gaussianPDFReal 0 1 z ≤
      (c₀ + d⁻¹) * (cdf (gaussianReal 0 1) v - cdf (gaussianReal 0 1) u))
    (hsmall : c * ((c₀ * d + 1) * Real.exp (M * d)) < 1) : c * d ≤ v - u := by
  have huv := hz.1.trans hz.2
  have hzpos := gaussianPDFReal_pos 0 1 z one_ne_zero
  by_contra! hlt
  have hexp : Real.exp (M * (v - u)) ≤ Real.exp (M * d) :=
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left
      (hlt.le.trans (mul_le_of_le_one_left hd.le hc)) ((abs_nonneg u).trans hu))
  have hcoef : 0 < c₀ + d⁻¹ :=
    pos_of_mul_pos_left (hzpos.trans_le hle) (sub_nonneg.2 (monotone_cdf _ huv))
  have hcoef' : (c₀ + d⁻¹) * d = c₀ * d + 1 := by rw [add_mul, inv_mul_cancel₀ hd.ne']
  refine absurd hle (not_le.2 ?_)
  calc (c₀ + d⁻¹) * (cdf (gaussianReal 0 1) v - cdf (gaussianReal 0 1) u)
      ≤ (c₀ + d⁻¹) * (gaussianPDFReal 0 1 z * Real.exp (M * d) * (c * d)) := by
        refine mul_le_mul_of_nonneg_left ((cdf_sub_cdf_le_mul_exp hu hv hz).trans ?_) hcoef.le
        have := sub_nonneg.2 huv
        gcongr
    _ = gaussianPDFReal 0 1 z * (c * ((c₀ * d + 1) * Real.exp (M * d))) := by
        rw [← hcoef']; ring
    _ < gaussianPDFReal 0 1 z := mul_lt_of_lt_one_right hzpos hsmall

/-- An increasing function `a` for which the increments of `Φ ∘ a` are bounded from below by the
Gaussian density has at least the slope `1`. -/
private lemma add_le_of_gaussianPDFReal_mul_sub_le {a : ℝ → ℝ} {T c₀ : ℝ} (hT : 0 ≤ T)
    (ha : MonotoneOn a (Icc 0 T))
    (h : ∀ y ∈ Icc 0 T, ∀ x ∈ Icc 0 T, y < x → ∃ z ∈ Icc (a y) (a x),
      gaussianPDFReal 0 1 z ≤ (c₀ + (x - y)⁻¹) *
        (cdf (gaussianReal 0 1) (a x) - cdf (gaussianReal 0 1) (a y))) :
    a 0 + T ≤ a T := by
  have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT⟩
  have hT' : T ∈ Icc 0 T := ⟨hT, le_rfl⟩
  set M := max |a 0| |a T|
  have hM {x : ℝ} (hx : x ∈ Icc 0 T) : |a x| ≤ M :=
    abs_le_max_abs_abs (ha h0 hx hx.1) (ha hx hT' hx.2)
  refine le_of_tendsto (x := 𝓝[<] (1 : ℝ)) (f := fun c => a 0 + c * T) ?_ ?_
  · have := ((tendsto_id (x := 𝓝 (1 : ℝ))).mul_const T).const_add (a 0)
    rw [one_mul] at this
    exact this.mono_left nhdsWithin_le_nhds
  filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with c hc
  have hlim : Tendsto (fun d : ℝ => c * ((c₀ * d + 1) * Real.exp (M * d))) (𝓝 0) (𝓝 c) := by
    have : Continuous fun d : ℝ => c * ((c₀ * d + 1) * Real.exp (M * d)) := by fun_prop
    simpa using this.tendsto 0
  obtain ⟨δ, hδ, hδc⟩ := Metric.eventually_nhds_iff.1 (hlim.eventually_lt_const hc.2)
  have hloc {x y : ℝ} (hy : y ∈ Icc 0 T) (hx : x ∈ Icc 0 T) (hyx : y < x) (hd : x < y + δ) :
      a y - c * y ≤ a x - c * x := by
    have hxy : 0 < x - y := sub_pos.2 hyx
    obtain ⟨z, hz, hle⟩ := h y hy x hx hyx
    have := mul_le_sub_of_gaussianPDFReal_le (hM hy) (hM hx) hz hxy hc.2.le hle
      (hδc (y := x - y) (by rw [Real.dist_eq, sub_zero, abs_of_pos hxy]; linarith))
    linarith
  have hmono := TauCeti.monotoneOn_Icc_of_eventually_le (f := fun x => a x - c * x) (a := 0)
    (b := T) (fun x hx => ?_) fun x hx => ?_
  · linarith [hmono h0 hT' hT]
  · filter_upwards [Ioo_mem_nhdsGT (lt_min hx.2 (lt_add_of_pos_right x hδ))] with y hy
    exact hloc ⟨hx.1, hx.2.le⟩ ⟨hx.1.trans hy.1.le, (hy.2.trans_le (min_le_left _ _)).le⟩ hy.1
      (hy.2.trans_le (min_le_right _ _))
  · filter_upwards [Ioo_mem_nhdsLT (max_lt hx.1 (sub_lt_self x hδ))] with y hy
    exact hloc ⟨(le_max_left _ _).trans hy.1.le, hy.2.le.trans hx.2⟩ ⟨hx.1.le, hx.2⟩ hy.2
      (sub_lt_iff_lt_add.1 ((le_max_right _ _).trans_lt hy.1))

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
  have hpos := cdf_gaussianReal_pos 0 one_ne_zero a
  have hA : A.Nonempty := ne_empty_iff_nonempty.1 fun h => by
    rw [h, measureReal_empty] at ha
    exact ha.not_gt hpos
  rcases (measureReal_le_one (μ := μ) (s := cthickening t A)).eq_or_lt with h1 | h1
  · rw [h1]
    exact cdf_le_one _ _
  have hG : Monotone fun s => μ.real (cthickening s A) := fun s s' h =>
    measureReal_mono (cthickening_mono h A)
  have haG (s : ℝ) : cdf (gaussianReal 0 1) a ≤ μ.real (cthickening s A) :=
    ha.trans (measureReal_mono (self_subset_cthickening A))
  have hstrict := strictMono_cdf_gaussianReal 0 (one_ne_zero (α := NNReal))
  choose! b hb using fun s (hs : s ∈ Icc 0 t) =>
    exists_cdf_gaussianReal_eq ⟨hpos.trans_le (haG s), (hG hs.2).trans_lt h1⟩
  have h0 : (0 : ℝ) ∈ Icc 0 t := ⟨le_rfl, ht⟩
  have ht' : t ∈ Icc 0 t := ⟨ht, le_rfl⟩
  have key := add_le_of_gaussianPDFReal_mul_sub_le (a := b) (c₀ := gaussianPDFReal 0 1 0) ht
    (fun s hs s' hs' h => hstrict.le_iff_le.1 (by rw [hb s hs, hb s' hs']; exact hG h))
    fun y hy x hx hyx => by
      obtain ⟨m, hm, hle⟩ := exists_gaussianIsoperimetricProfile_le_mul_measureReal hμ hy.1 hyx
      obtain ⟨z, rfl⟩ := exists_cdf_gaussianReal_eq ⟨(hpos.trans_le (haG y)).trans_le hm.1,
        hm.2.trans_lt ((hG hx.2).trans_lt h1)⟩
      rw [← hb y hy, ← hb x hx] at hm hle
      rw [gaussianIsoperimetricProfile_cdf] at hle
      exact ⟨z, ⟨hstrict.le_iff_le.1 hm.1, hstrict.le_iff_le.1 hm.2⟩, hle⟩
  rw [← hb t ht']
  refine hstrict.monotone (le_trans ?_ key)
  have hab : a ≤ b 0 := hstrict.le_iff_le.1 ((haG 0).trans_eq (hb 0 h0).symm)
  linarith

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
  obtain ⟨a, ha⟩ := exists_cdf_gaussianReal_eq ⟨h0, h1⟩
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
