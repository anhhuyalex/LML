/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Function.EssSup
public import Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.Topology.MetricSpace.Thickening
public import TauCeti.Probability.Quantile.Median
import LeanMachineLearning.ForMathlib.Analysis.Calculus.ThickenedIndicatorDeriv
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Calculus.Monotone
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Probability.CDF
import Mathlib.Topology.MetricSpace.ThickenedIndicator
import TauCeti.MeasureTheory.Measure.Decomposition.Atomic
import TauCeti.Topology.MetricSpace.Thickening

/-!
# The Cheeger constant of a measure

The Cheeger constant of a finite measure `μ` on a metric space is the largest `κ` for which every
measurable set `A` has a boundary measure of at least `κ min (μ (A), μ (Aᶜ))`. The boundary measure
of `A` is the lower limit of `μ (A_t \ A) / t` for `t → 0`, where `A_t` is the enlargement of `A` by
`t`.

For a probability measure `P` on the line the Cheeger constant is the essential infimum of
`f (x) / min (F (x), 1 - F (x))` over the points with `0 < F (x) < 1`, where `F` is the distribution
function and `f` is the density of the absolutely continuous part of `P`. The measure `P` can have a
singular part.

## The proof

The lower bound for the line comes from an inequality for functions. If `m` is a median, then a
point `y` separates `m` from a random point with a probability of at most `min (F (y), 1 - F (y))`.
We write `f x - f m` as an integral of the derivative and exchange the integrals. This gives
`κ ∫ |f - f m| ∂P ≤ ∫ |f'| ∂P`. For a function that is `1` on `A` and `0` outside `A_t` it is the
inequality for sets. The upper bound comes from half-lines, since `F` is differentiable almost
everywhere.

## Main results

* `ProbabilityTheory.le_cheegerConstant_iff`: the inequality for sets.
* `ProbabilityTheory.ofReal_le_cheegerConstant_of_apply_le`: a lower bound for the boundary measure
  in terms of the measure of the set gives a lower bound for the Cheeger constant.
* `ProbabilityTheory.le_cheegerConstant_of_lintegral_le`: an inequality for Lipschitz functions
  gives a lower bound, on every normed space.
* `ProbabilityTheory.mul_lintegral_eNorm_sub_median_le`: the inequality for functions on the line.
* `ProbabilityTheory.le_cheegerConstant_iff_ae_le_rnDeriv`,
  `ProbabilityTheory.cheegerConstant_eq_essInf`: the Cheeger constant of a measure on the line.

## References

* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities*, Oxford University Press
  (2013), Exercise 10.2.
-/

public section

open MeasureTheory Filter Set Metric Measure
open scoped Interval NNReal ENNReal Topology

namespace ProbabilityTheory

/-- **The Cheeger constant** of a measure (Boucheron, Lugosi and Massart, Exercise 10.2): the
infimum of the ratio of the boundary measure of `A` to `min (μ (A), μ (Aᶜ))` over the measurable
sets `A` for which neither `A` nor its complement is a null set. -/
noncomputable def cheegerConstant {X : Type*} [PseudoEMetricSpace X] [MeasurableSpace X]
    (μ : Measure X) : ℝ≥0∞ :=
  ⨅ (A : Set X) (_ : MeasurableSet A) (_ : μ A ≠ 0) (_ : μ Aᶜ ≠ 0),
    liminf (fun t => μ (thickening t A \ A) / ENNReal.ofReal t) (𝓝[>] 0) / min (μ A) (μ Aᶜ)

/-- A number is a lower bound for the Cheeger constant if and only if the isoperimetric inequality
with this constant holds for all measurable sets. -/
theorem le_cheegerConstant_iff {X : Type*} [PseudoEMetricSpace X] [MeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] {κ : ℝ≥0∞} :
    κ ≤ cheegerConstant μ ↔ ∀ A, MeasurableSet A → κ * min (μ A) (μ Aᶜ) ≤
      liminf (fun t => μ (thickening t A \ A) / ENNReal.ofReal t) (𝓝[>] 0) := by
  simp only [cheegerConstant, le_iInf_iff]
  refine forall₂_congr fun A _ => ⟨fun h => ?_, fun h h1 h2 => ?_⟩
  · by_cases h1 : μ A = 0
    · simp [h1]
    by_cases h2 : μ Aᶜ = 0
    · simp [h2]
    exact (ENNReal.le_div_iff_mul_le (.inl (by simp [h1, h2]))
      (.inl (min_lt_of_left_lt (measure_lt_top μ A)).ne)).1 (h h1 h2)
  · exact (ENNReal.le_div_iff_mul_le (.inl (by simp [h1, h2]))
      (.inl (min_lt_of_left_lt (measure_lt_top μ A)).ne)).2 h

section Functional

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [IsProbabilityMeasure μ]

/-- **From an isoperimetric profile to the Cheeger constant.** If the boundary measure of every
measurable set `A` is at least `α (μ (A))` and `c min (p, 1 - p) ≤ α (p)` on `[0, 1]`, then the
Cheeger constant is at least `c`. -/
theorem ofReal_le_cheegerConstant_of_apply_le {X : Type*} [PseudoEMetricSpace X]
    [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ] {α : ℝ → ℝ} {c : ℝ}
    (hc : ∀ p ∈ Icc (0 : ℝ) 1, c * min p (1 - p) ≤ α p)
    (hμ : ∀ A, MeasurableSet A → ENNReal.ofReal (α (μ.real A)) ≤
      liminf (fun t => μ (thickening t A \ A) / ENNReal.ofReal t) (𝓝[>] 0)) :
    ENNReal.ofReal c ≤ cheegerConstant μ := by
  refine le_cheegerConstant_iff.2 fun A hA => le_trans ?_ (hμ A hA)
  have hmin : min (μ A) (μ Aᶜ) = ENNReal.ofReal (min (μ.real A) (1 - μ.real A)) := by
    rw [ENNReal.ofReal_min, ofReal_measureReal, ← probReal_compl_eq_one_sub hA, ofReal_measureReal]
  rw [hmin, ← ENNReal.ofReal_mul' (le_min measureReal_nonneg (sub_nonneg.2 measureReal_le_one))]
  exact ENNReal.ofReal_le_ofReal (hc _ ⟨measureReal_nonneg, measureReal_le_one⟩)

/-- A function that is `1` on `A` and `0` on `B` is on average far from every constant. -/
private lemma min_measure_le_lintegral_eNorm_sub {X : Type*} [MeasurableSpace X] {ν : Measure X}
    {A B : Set X} (hA : MeasurableSet A) (hB : MeasurableSet B) (hAB : Disjoint A B) {f : X → ℝ}
    (h1 : ∀ x ∈ A, f x = 1) (h0 : ∀ x ∈ B, f x = 0) (c : ℝ) :
    min (ν A) (ν B) ≤ ∫⁻ x, ‖f x - c‖ₑ ∂ν :=
  calc min (ν A) (ν B)
      ≤ (‖1 - c‖ₑ + ‖0 - c‖ₑ) * min (ν A) (ν B) := by
        refine le_mul_of_one_le_left' ?_
        simpa using eNorm_sub_le (a := 1 - c) (b := 0 - c)
    _ ≤ ‖1 - c‖ₑ * ν A + ‖0 - c‖ₑ * ν B := by
        rw [add_mul]
        gcongr
        · exact min_le_left _ _
        · exact min_le_right _ _
    _ = ∫⁻ x in A ∪ B, ‖f x - c‖ₑ ∂ν := by
        rw [lintegral_union hB hAB, setLIntegral_congr_fun hA fun x hx => by rw [h1 x hx],
          setLIntegral_congr_fun hB fun x hx => by rw [h0 x hx] ]
        simp only [setLIntegral_const]
    _ ≤ ∫⁻ x, ‖f x - c‖ₑ ∂ν := setLIntegral_le_lintegral _ _

/-- **From functions to sets.** If each Lipschitz function `f` with values in `[0, 1]` satisfies
`κ ∫ |f - c| ∂μ ≤ ∫ ‖f'‖ ∂μ` for some number `c`, then the Cheeger constant is at least `κ`. -/
theorem le_cheegerConstant_of_lintegral_le {κ : ℝ≥0∞}
    (h : ∀ f : E → ℝ, (∃ K, LipschitzWith K f) → (∀ x, f x ∈ Icc (0 : ℝ) 1) →
      ∃ c, κ * ∫⁻ x, ‖f x - c‖ₑ ∂μ ≤ ∫⁻ x, ‖fderiv ℝ f x‖ₑ ∂μ) : κ ≤ cheegerConstant μ := by
  refine ENNReal.le_of_forall_nnreal_lt fun r hr => le_cheegerConstant_iff.2 fun A hA => ?_
  have key {t : ℝ} (ht : 0 < t) :
      r * min (μ A) (μ Aᶜ) ≤ (1 + r * ENNReal.ofReal t) *
        (μ (thickening t A \ A) / ENNReal.ofReal t) := by
    have hT : MeasurableSet (thickening t A) := isOpen_thickening.measurableSet
    set D := μ (thickening t A \ A) / ENNReal.ofReal t with hDdef
    have hD : ENNReal.ofReal t * D = μ (thickening t A \ A) :=
      ENNReal.mul_div_cancel (ENNReal.ofReal_pos.2 ht).ne' ENNReal.ofReal_ne_top
    obtain ⟨c, hc⟩ := h (fun x => thickenedIndicator ht A x)
      ⟨_, lipschitzWith_thickenedIndicator ht A⟩
      fun x => ⟨NNReal.coe_nonneg _, NNReal.coe_le_one.2 (thickenedIndicator_le_one ht A x)⟩
    have hgrad : ∫⁻ x, ‖fderiv ℝ (fun x => (thickenedIndicator ht A x : ℝ)) x‖ₑ ∂μ ≤ D := by
      rw [hDdef, ENNReal.div_eq_inv_mul, ← lintegral_indicator_const (hT.diff hA)]
      refine lintegral_mono fun x => le_indicator
        (f := fun x => ‖fderiv ℝ (fun x => (thickenedIndicator ht A x : ℝ)) x‖ₑ)
        (fun x _ => ?_) (fun x hx => ?_) x
      · rw [← ofReal_norm, ← ENNReal.ofReal_inv_of_pos ht]
        exact ENNReal.ofReal_le_ofReal (norm_fderiv_thickenedIndicator_le ht A x)
      · rw [fderiv_thickenedIndicator_of_notMem ht hx, ← ofReal_norm, norm_zero,
          ENNReal.ofReal_zero]
    have hmin := min_measure_le_lintegral_eNorm_sub (ν := μ) hA hT.compl
      (disjoint_compl_right.mono_left (self_subset_thickening ht A))
      (f := fun x => thickenedIndicator ht A x)
      (fun x hx => congrArg NNReal.toReal (thickenedIndicator_one ht A hx))
      (fun x hx => congrArg NNReal.toReal (thickenedIndicator_zero ht A hx)) c
    have hcompl : μ Aᶜ ≤ μ (thickening t A)ᶜ + ENNReal.ofReal t * D := by
      rw [hD]
      refine (measure_mono fun x hx => ?_).trans (measure_union_le _ _)
      by_cases h : x ∈ thickening t A
      · exact .inr ⟨h, hx⟩
      · exact .inl h
    calc r * min (μ A) (μ Aᶜ)
        ≤ r * (min (μ A) (μ (thickening t A)ᶜ) + ENNReal.ofReal t * D) := by
          gcongr
          rw [min_add]
          exact min_le_min le_self_add hcompl
      _ ≤ D + r * (ENNReal.ofReal t * D) := by
          rw [mul_add]
          gcongr
          exact (mul_le_mul' hr.le hmin).trans (hc.trans hgrad)
      _ = (1 + r * ENNReal.ofReal t) * D := by ring
  have hlim : Tendsto (fun t : ℝ => 1 + r * ENNReal.ofReal t) (𝓝[>] 0) (𝓝 1) := by
    simpa using (((ENNReal.continuous_const_mul ENNReal.coe_ne_top).comp
      ENNReal.continuous_ofReal).const_add 1).tendsto 0 |>.mono_left nhdsWithin_le_nhds
  have hdiv : Tendsto (fun t : ℝ => r * min (μ A) (μ Aᶜ) / (1 + r * ENNReal.ofReal t)) (𝓝[>] 0)
      (𝓝 (r * min (μ A) (μ Aᶜ))) := by
    simpa using ENNReal.Tendsto.const_div (a := r * min (μ A) (μ Aᶜ)) hlim (.inl ENNReal.one_ne_top)
  refine hdiv.liminf_eq.ge.trans (liminf_le_liminf ?_)
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact ENNReal.div_le_of_le_mul' (key ht)

end Functional

variable {P : Measure ℝ} [IsProbabilityMeasure P]

/-- The probability that `y` separates the median from a random point. -/
private lemma measure_setOf_mem_uIoc_le {m : ℝ} (hm : P.IsMedian m) :
    ∀ᵐ y, P {x | y ∈ Ι m x} ≤ min (P (Iic y)) (P (Ioi y)) := by
  have hIci : ∀ᵐ y, P (Ici y) = P (Ioi y) := by
    filter_upwards [Measure.ae_measure_singleton_eq_zero (μ := volume) P] with y hy
    refine le_antisymm ?_ (measure_mono Ioi_subset_Ici_self)
    rw [← Ioi_union_left]
    exact (measure_union_le _ _).trans_eq (by rw [hy, add_zero])
  have h1 : P (Ioi m) ≤ P (Iic m) := by
    rw [← ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)]
    exact hm.measureReal_Ioi_le.trans (isMedian_iff.1 hm).1
  have h2 : P (Iio m) ≤ P (Ici m) := by
    rw [← ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)]
    exact hm.measureReal_Iio_le.trans (isMedian_iff.1 hm).2
  filter_upwards [hIci] with y hy
  rcases lt_or_ge m y with h | h
  · have hs : {x | y ∈ Ι m x} ⊆ Ici y := fun x hx => by
      rcases mem_uIoc.1 hx with hx | hx
      · exact hx.2
      · exact absurd hx.2 h.not_ge
    refine le_min ?_ ((measure_mono hs).trans hy.le)
    exact ((measure_mono hs).trans hy.le).trans ((measure_mono (Ioi_subset_Ioi h.le)).trans
      (h1.trans (measure_mono (Iic_subset_Iic.2 h.le))))
  · have hs : {x | y ∈ Ι m x} ⊆ Iio y := fun x hx => by
      rcases mem_uIoc.1 hx with hx | hx
      · exact absurd hx.1 h.not_gt
      · exact hx.1
    refine le_min ((measure_mono hs).trans (measure_mono Iio_subset_Iic_self)) ?_
    exact ((measure_mono hs).trans (measure_mono (Iio_subset_Iio h))).trans
      (h2.trans ((measure_mono (Ici_subset_Ici.2 h)).trans hy.le))

/-- **An inequality for functions on the line.** Let `F` be the distribution function of `P` and `m`
a median, and suppose that the measure with the density `κ min (F, 1 - F)` is at most `P`. Let `G`
be a bound for the derivative of `f`, in the form that `|f x - f m|` is at most the integral of `G`
between `m` and `x`. Then `κ ∫ |f - f m| ∂P ≤ ∫ G ∂P`. -/
theorem mul_lintegral_eNorm_sub_median_le {κ : ℝ≥0∞} {m : ℝ} (hm : P.IsMedian m)
    (hκ : volume.withDensity (fun x => κ * min (P (Iic x)) (P (Ioi x))) ≤ P)
    {f : ℝ → ℝ} {G : ℝ → ℝ≥0∞} (hG : Measurable G)
    (hf : ∀ x, ‖f x - f m‖ₑ ≤ ∫⁻ y in Ι m x, G y) :
    κ * ∫⁻ x, ‖f x - f m‖ₑ ∂P ≤ ∫⁻ x, G x ∂P := by
  have hS : MeasurableSet {p : ℝ × ℝ | p.2 ∈ Ι m p.1} := by
    simp only [mem_uIoc]
    exact ((measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_le measurable_snd measurable_fst)).union
        ((measurableSet_lt measurable_fst measurable_snd).inter
          (measurableSet_le measurable_snd measurable_const))
  have hw : Measurable fun x => κ * min (P (Iic x)) (P (Ioi x)) :=
    ((show Monotone fun x => P (Iic x) from fun a b h =>
      measure_mono (Iic_subset_Iic.2 h)).measurable.min
        (show Antitone fun x => P (Ioi x) from fun a b h =>
          measure_mono (Ioi_subset_Ioi h)).measurable).const_mul κ
  have hsw : ∫⁻ x, (∫⁻ y in Ι m x, G y) ∂P = ∫⁻ y, G y * P {x | y ∈ Ι m x} := by
    have h (x : ℝ) : ∫⁻ y in Ι m x, G y =
        ∫⁻ y, {p : ℝ × ℝ | p.2 ∈ Ι m p.1}.indicator (fun p => G p.2) (x, y) :=
      (lintegral_indicator measurableSet_uIoc G).symm
    refine (lintegral_congr h).trans ?_
    rw [lintegral_lintegral_swap (f := fun x y =>
      {p : ℝ × ℝ | p.2 ∈ Ι m p.1}.indicator (fun p => G p.2) (x, y))
      ((hG.comp measurable_snd).indicator hS).aemeasurable]
    exact lintegral_congr fun y =>
      lintegral_indicator_const (hS.preimage measurable_prodMk_right) (G y)
  calc κ * ∫⁻ x, ‖f x - f m‖ₑ ∂P
      ≤ κ * ∫⁻ y, G y * P {x | y ∈ Ι m x} := by
        rw [← hsw]
        exact mul_le_mul_right (lintegral_mono hf) κ
    _ ≤ κ * ∫⁻ y, G y * min (P (Iic y)) (P (Ioi y)) := by
        gcongr 1
        exact lintegral_mono_ae ((measure_setOf_mem_uIoc_le hm).mono fun y hy => by gcongr)
    _ ≤ ∫⁻ y, κ * (G y * min (P (Iic y)) (P (Ioi y))) := lintegral_const_mul_le _ _
    _ = ∫⁻ y, G y ∂volume.withDensity fun x => κ * min (P (Iic x)) (P (Ioi x)) := by
        rw [lintegral_withDensity_eq_lintegral_mul _ hw hG]
        exact lintegral_congr fun y => by simp only [Pi.mul_apply]; ring
    _ ≤ ∫⁻ y, G y ∂P := lintegral_mono' hκ le_rfl

/-- Half-lines give an upper bound for the Cheeger constant. -/
private theorem ae_mul_min_le_rnDeriv_of_le_cheegerConstant {κ : ℝ≥0∞}
    (hκ : κ ≤ cheegerConstant P) :
    ∀ᵐ x, κ * min (P (Iic x)) (P (Ioi x)) ≤ P.rnDeriv volume x := by
  have hd := (cdf P).ae_hasDerivAt
  rw [measure_cdf] at hd
  filter_upwards [hd, P.rnDeriv_lt_top volume] with x hx hx'
  have h := le_cheegerConstant_iff.1 hκ (Iic x) measurableSet_Iic
  rw [compl_Iic] at h
  refine h.trans ?_
  have hlim : Tendsto (fun t => ENNReal.ofReal ((cdf P (x + t) - cdf P x) / t)) (𝓝[>] 0)
      (𝓝 (P.rnDeriv volume x)) := by
    have h1 := (hasDerivAt_iff_tendsto_slope_zero.1 hx).mono_left
      (nhdsWithin_mono 0 fun t ht => (mem_Ioi.1 ht).ne')
    have h2 := ENNReal.tendsto_ofReal h1
    rw [ENNReal.ofReal_toReal hx'.ne] at h2
    exact h2.congr fun t => by rw [smul_eq_mul, div_eq_inv_mul]
  refine (liminf_le_liminf ?_).trans hlim.liminf_eq.le
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht : 0 < t := ht
  have hF : ENNReal.ofReal (cdf P (x + t) - cdf P x) = P (Iic (x + t) \ Iic x) := by
    rw [cdf_eq_real, cdf_eq_real, ← measureReal_sdiff (Iic_subset_Iic.2 (by linarith))
      measurableSet_Iic, ofReal_measureReal]
  rw [ENNReal.ofReal_div_of_pos ht, hF]
  refine ENNReal.div_le_div_right (measure_mono (sdiff_subset_sdiff_left fun y hy => ?_)) _
  obtain ⟨z, hz, hyz⟩ := mem_thickening_iff.1 hy
  have hz : z ≤ x := hz
  exact (by linarith [(abs_lt.1 (Real.dist_eq y z ▸ hyz)).2] : y ≤ x + t)

/-- **Lower bounds for the Cheeger constant of a measure on the line** (Boucheron, Lugosi and
Massart, Exercise 10.2): `κ` is a lower bound if and only if `κ min (F, 1 - F)` is almost everywhere
at most the density of `P`. The measure `P` can have a singular part. -/
theorem le_cheegerConstant_iff_ae_le_rnDeriv {κ : ℝ≥0∞} : κ ≤ cheegerConstant P ↔
    ∀ᵐ x, κ * min (P (Iic x)) (P (Ioi x)) ≤ P.rnDeriv volume x := by
  refine ⟨ae_mul_min_le_rnDeriv_of_le_cheegerConstant, fun h => ?_⟩
  refine le_cheegerConstant_of_lintegral_le fun f ⟨K, hf⟩ _ =>
    ⟨f (P.quantile 2⁻¹), ?_⟩
  have hd (x : ℝ) : ‖fderiv ℝ f x‖ₑ = ‖deriv f x‖ₑ := by
    rw [← ofReal_norm, ← ofReal_norm, norm_deriv_eq_norm_fderiv]
  simp only [hd]
  refine mul_lintegral_eNorm_sub_median_le (isMedian_quantile_half P)
    ((withDensity_mono h).trans (withDensity_rnDeriv_le P volume)) (measurable_deriv f).eNorm
      fun x => ?_
  rw [← (hf.lipschitzOnWith.absolutelyContinuousOnInterval (a := P.quantile 2⁻¹)
    (b := x)).integral_deriv_eq_sub]
  rw [← eNorm_norm, intervalIntegral.norm_intervalIntegral_eq, eNorm_norm]
  exact eNorm_integral_le_lintegral_eNorm _

/-- **The Cheeger constant of a measure on the line** (Boucheron, Lugosi and Massart, Exercise 10.2)
is the essential infimum of the density divided by `min (F, 1 - F)`, over the points where this
minimum is positive. The book assumes that `P` is absolutely continuous. -/
theorem cheegerConstant_eq_essInf : cheegerConstant P =
    essInf (fun x => P.rnDeriv volume x / min (P (Iic x)) (P (Ioi x)))
      (volume.restrict {x | P (Iic x) ≠ 0 ∧ P (Ioi x) ≠ 0}) := by
  have hs : MeasurableSet {x | P (Iic x) ≠ 0 ∧ P (Ioi x) ≠ 0} :=
    (show Monotone fun x => P (Iic x) from fun a b h =>
      measure_mono (Iic_subset_Iic.2 h)).measurable (measurableSet_singleton 0).compl |>.inter <|
        (show Antitone fun x => P (Ioi x) from fun a b h =>
          measure_mono (Ioi_subset_Ioi h)).measurable (measurableSet_singleton 0).compl
  have hiff (κ : ℝ≥0∞) (x : ℝ) : κ * min (P (Iic x)) (P (Ioi x)) ≤ P.rnDeriv volume x ↔
      (P (Iic x) ≠ 0 ∧ P (Ioi x) ≠ 0 →
        κ ≤ P.rnDeriv volume x / min (P (Iic x)) (P (Ioi x))) := by
    by_cases hx : P (Iic x) ≠ 0 ∧ P (Ioi x) ≠ 0
    · rw [ENNReal.le_div_iff_mul_le (.inl (by simpa using hx))
        (.inl (min_lt_of_left_lt (measure_lt_top P _)).ne)]
      simp [hx]
    · have h0 : min (P (Iic x)) (P (Ioi x)) = 0 := by
        rw [not_and_or, not_not, not_not] at hx
        rcases hx with h | h <;> simp [h]
      simp [hx, h0]
  refine eq_of_forall_le_iff fun κ => ?_
  rw [le_cheegerConstant_iff_ae_le_rnDeriv]
  simp only [hiff]
  refine (ae_restrict_iff' (p := fun x => κ ≤ P.rnDeriv volume x / min (P (Iic x)) (P (Ioi x)))
    hs).symm.trans ?_
  exact ⟨fun h => le_essInf_of_ae_le κ h, fun h =>
    Eventually.mono (ae_essInf_le (μ := volume.restrict _)) fun x hx => h.trans hx⟩

end ProbabilityTheory
