/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anh Nguyen
-/
module

public import TauCeti.MeasureTheory.Measure.ResolventTransform.Density
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Complex.Convex
public import Mathlib.Topology.Algebra.Group.Order

/-!
# The right edge of a measure is a critical value of the inverse of its Stieltjes transform

Let `ν` be a finite measure on `ℝ` with `ν (s, ∞) = 0`, and `p x = ∫ (x - t)⁻¹ ∂ν` for `x > s`.
Suppose `F (p x) = x` there, for an analytic function `F` commuting with complex conjugation, and
`p x → P` as `x → s+`. If `F' P ≠ 0`, then `ν` gives no mass to `(a, ∞)` for some `a < s`: the
local inverse of `F` continues the transform analytically across `s`, with real values on the real
axis. Hence at the true right edge of `ν` the derivative `F' P` vanishes.

## Main results

* `MeasureTheory.exists_lt_measure_Ioi_eq_zero_of_deriv_ne_zero`: the right edge.
* `MeasureTheory.exists_lt_measure_Iio_eq_zero_of_deriv_ne_zero`: the left edge.

## References

No source states the lemma in this form. It is the standard argument behind the description of
spectral edges as critical values; compare J. W. Silverstein and S.-I. Choi, *Analysis of the
limiting spectral distribution of large dimensional random matrices*, Journal of Multivariate
Analysis 54 (1995), Theorem 4.1.
-/

public section

open Filter Set Complex
open scoped Topology ComplexConjugate

namespace MeasureTheory

/-- A local inverse of `F` at a real point, which is real on the real axis and agrees with `p` to
the right of `F P`. -/
private lemma exists_analyticAt_real_inverse {F : ℂ → ℂ} {s P : ℝ} (hF : AnalyticAt ℂ F P)
    (hF' : deriv F P ≠ 0) (hconj : ∀ᶠ z in 𝓝 (P : ℂ), F (conj z) = conj (F z))
    {p : ℝ → ℝ} (hp : Tendsto p (𝓝[>] s) (𝓝 P)) (heq : ∀ᶠ x in 𝓝[>] s, F (p x) = x) :
    ∃ h : ℂ → ℂ, AnalyticAt ℂ h s ∧ (∀ᶠ z in 𝓝 (s : ℂ), z.im = 0 → (h z).im = 0)
      ∧ ∀ᶠ x : ℝ in 𝓝[>] s, h x = p x := by
  have hpC : Tendsto (fun x => (p x : ℂ)) (𝓝[>] s) (𝓝 (P : ℂ)) :=
    (continuous_ofReal.tendsto P).comp hp
  have hFP : F P = s := by
    refine tendsto_nhds_unique_of_eventuallyEq (hF.continuousAt.tendsto.comp hpC) ?_ heq
    exact (continuous_ofReal.tendsto s).mono_left nhdsWithin_le_nhds
  set h : ℂ → ℂ := hF.hasStrictDerivAt.localInverse _ _ _ hF' with hh
  have han : AnalyticAt ℂ h s := hFP ▸ hF.analyticAt_localInverse hF'
  have hhs : h s = P := by
    rw [hh, ← hFP]; exact HasStrictFDerivAt.localInverse_apply_image ..
  have hleft : ∀ᶠ z in 𝓝 (P : ℂ), h (F z) = z := HasStrictDerivAt.eventually_left_inverse ..
  have hright : ∀ᶠ w in 𝓝 (s : ℂ), F (h w) = w :=
    hFP ▸ HasStrictDerivAt.eventually_right_inverse ..
  have hcont : Tendsto h (𝓝 (s : ℂ)) (𝓝 (P : ℂ)) := hhs ▸ han.continuousAt.tendsto
  have hconjP : Tendsto (fun w => conj (h w)) (𝓝 (s : ℂ)) (𝓝 (P : ℂ)) := by
    simpa [Function.comp_def] using (continuous_conj.tendsto (P : ℂ)).comp hcont
  refine ⟨h, han, ?_, ?_⟩
  · filter_upwards [hright, hcont.eventually hconj, hconjP.eventually hleft] with w h1 h2 h3 hw
    have hwc : conj w = w := conj_eq_iff_im.2 hw
    rw [h2, h1, hwc] at h3
    exact conj_eq_iff_im.1 h3.symm
  · filter_upwards [heq, hpC.eventually hleft] with x h1 h2
    rwa [h1] at h2

/-- To the right of the mass of `ν`, the transform at a real point is `-∫ (x - t)⁻¹`. -/
private lemma resolventTransform_ofReal_eq_neg (ν : Measure ℝ) (x : ℝ) :
    resolventTransform ν (x : ℂ) = -((∫ t, (x - t)⁻¹ ∂ν : ℝ) : ℂ) := by
  rw [resolventTransform_apply, ← integral_complex_ofReal, ← integral_neg]
  refine integral_congr_ae (.of_forall fun t => ?_)
  simp only [resolvent, Ring.inverse_eq_inv']
  push_cast
  rw [← neg_sub (x : ℂ), inv_neg]
  rfl

/-- The transform of a measure with no mass above `s` is analytic on `{z | s < re z}`. -/
private lemma analyticOnNhd_resolventTransform_setOf_lt_re {ν : Measure ℝ} [IsFiniteMeasure ν]
    {s : ℝ} (hs : ν (Ioi s) = 0) :
    AnalyticOnNhd ℂ (resolventTransform ν) {z : ℂ | s < z.re} := by
  have hsupp : ν.support ⊆ Iic s :=
    Measure.support_subset_of_isClosed isClosed_Iic (by
      rw [mem_ae_iff, compl_Iic]; exact hs)
  refine (isOpen_lt continuous_const Complex.continuous_re).analyticOn_iff_analyticOnNhd.1
    (analyticOn_resolventTransform.mono fun z hz => ?_)
  rintro ⟨t, ht, rfl⟩
  exact (not_lt.2 (hsupp ht)) (by simpa using hz)

/-- **Analytic continuation of the transform across the edge.** If the Stieltjes transform
agrees with `-h` on the real axis to the right of `s`, where `h` is analytic at `s`, then it
agrees with `-h` on a half disc above `s`. -/
private lemma exists_eqOn_resolventTransform_halfDisc {ν : Measure ℝ} [IsFiniteMeasure ν]
    {s : ℝ} (hs : ν (Ioi s) = 0) {h : ℂ → ℂ} (han : AnalyticAt ℂ h s)
    (hreal : ∀ᶠ z in 𝓝 (s : ℂ), z.im = 0 → (h z).im = 0)
    (hp : ∀ᶠ x : ℝ in 𝓝[>] s, h x = ((∫ t, (x - t)⁻¹ ∂ν : ℝ) : ℂ)) :
    ∃ ε > 0, (∀ z ∈ Metric.ball (s : ℂ) ε, z.im = 0 → (h z).im = 0)
      ∧ (∀ z ∈ Metric.ball (s : ℂ) ε, AnalyticAt ℂ h z)
      ∧ EqOn (resolventTransform ν) (-h) (Metric.ball (s : ℂ) ε ∩ {z | 0 < z.im}) := by
  obtain ⟨ε₁, hε₁, hball⟩ := Metric.eventually_nhds_iff_ball.1
    (hreal.and han.eventually_analyticAt)
  obtain ⟨u, hu, hIoo⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hp
  set ε := min ε₁ (u - s) with hε
  have hε0 : 0 < ε := lt_min hε₁ (sub_pos.2 hu)
  have hsub : Metric.ball (s : ℂ) ε ⊆ Metric.ball (s : ℂ) ε₁ :=
    Metric.ball_subset_ball (min_le_left _ _)
  have hhan : AnalyticOnNhd ℂ (-h) (Metric.ball (s : ℂ) ε) :=
    fun z hz => (hball z (hsub hz)).2.neg
  set x₀ : ℝ := s + ε / 2 with hx₀
  have hB : Metric.ball (x₀ : ℂ) (ε / 2) ⊆ Metric.ball (s : ℂ) ε := by
    refine Metric.ball_subset_ball' (le_of_eq ?_)
    rw [dist_eq_norm, hx₀]
    push_cast
    rw [add_sub_cancel_left, norm_div, norm_real, Real.norm_of_nonneg hε0.le]
    norm_num
  have hBre : ∀ z ∈ Metric.ball (x₀ : ℂ) (ε / 2), s < z.re := fun z hz => by
    have h1 := (abs_re_le_norm (z - x₀)).trans_lt (mem_ball_iff_norm.1 hz)
    rw [sub_re, ofReal_re, abs_lt] at h1
    linarith [h1.1]
  have hGB : AnalyticOnNhd ℂ (resolventTransform ν) (Metric.ball (x₀ : ℂ) (ε / 2)) :=
    (analyticOnNhd_resolventTransform_setOf_lt_re hs).mono hBre
  have heqB : EqOn (resolventTransform ν) (-h) (Metric.ball (x₀ : ℂ) (ε / 2)) := by
    refine AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq hGB (hhan.mono hB)
      (convex_ball _ _).isPreconnected (Metric.mem_ball_self (half_pos hε0)) ?_
    have ht : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[>] x₀) (𝓝[≠] (x₀ : ℂ)) :=
      tendsto_nhdsWithin_iff.2 ⟨(continuous_ofReal.tendsto _).mono_left nhdsWithin_le_nhds,
        eventually_mem_nhdsWithin.mono fun x (hx : x₀ < x) => by
          simpa using hx.ne'⟩
    refine ht.frequently (Eventually.frequently ?_)
    have hx₀u : x₀ < u := by
      have : ε ≤ u - s := min_le_right _ _
      linarith
    filter_upwards [Ioo_mem_nhdsGT hx₀u] with x hx
    have h1 : h x = _ := hIoo ⟨lt_trans (by linarith) hx.1, hx.2⟩
    rw [resolventTransform_ofReal_eq_neg, Pi.neg_apply, h1]
  refine ⟨ε, hε0, fun z hz => (hball z (hsub hz)).1, fun z hz => (hball z (hsub hz)).2, ?_⟩
  set z₀ : ℂ := x₀ + (ε / 4 : ℝ) * I with hz₀
  have hz₀B : z₀ ∈ Metric.ball (x₀ : ℂ) (ε / 2) := by
    rw [mem_ball_iff_norm, hz₀, add_sub_cancel_left, norm_mul, norm_real, norm_I, mul_one,
      Real.norm_of_nonneg (by linarith)]
    linarith
  refine AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq
    (analyticOnNhd_resolventTransform_setOf_im_pos.mono inter_subset_right)
    (hhan.mono inter_subset_left)
    ((convex_ball _ _).inter (convex_halfSpace_im_gt 0)).isPreconnected
    (z₀ := z₀) ⟨hB hz₀B, by simp [hz₀]; linarith⟩ ?_
  exact heqB.eventuallyEq_of_mem (Metric.isOpen_ball.mem_nhds hz₀B)

/-- **The right edge of a measure is a critical value.** Let `ν (s, ∞) = 0` and suppose the
transform `p x = ∫ (x - t)⁻¹ ∂ν`, `x > s`, solves `F (p x) = x` near `s` for an analytic `F`
commuting with conjugation, with `p x → P`. If `F' P ≠ 0`, then `ν (a, ∞) = 0` for some
`a < s`. -/
theorem exists_lt_measure_Ioi_eq_zero_of_deriv_ne_zero {ν : Measure ℝ} [IsFiniteMeasure ν]
    {s P : ℝ} (hs : ν (Ioi s) = 0) {F : ℂ → ℂ} (hF : AnalyticAt ℂ F P) (hF' : deriv F P ≠ 0)
    (hconj : ∀ᶠ z in 𝓝 (P : ℂ), F (conj z) = conj (F z))
    (hp : Tendsto (fun x => ∫ t, (x - t)⁻¹ ∂ν) (𝓝[>] s) (𝓝 P))
    (heq : ∀ᶠ x in 𝓝[>] s, F (∫ t, (x - t)⁻¹ ∂ν : ℝ) = x) : ∃ a < s, ν (Ioi a) = 0 := by
  obtain ⟨h, han, hreal, hph⟩ := exists_analyticAt_real_inverse hF hF' hconj hp heq
  obtain ⟨ε, hε, hre, hhan, hG⟩ := exists_eqOn_resolventTransform_halfDisc hs han hreal hph
  have h0 : ν (Ioo (s - ε) (s + ε)) = 0 := by
    refine measure_eq_zero_of_tendsto_im_resolventTransform_zero fun x hx => ?_
    have hxB : (x : ℂ) ∈ Metric.ball (s : ℂ) ε := by
      rw [mem_ball_iff_norm, ← ofReal_sub, norm_real, Real.norm_eq_abs, abs_lt]
      exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hz : Tendsto (fun η : ℝ => (x : ℂ) + η * I) (𝓝[>] 0) (𝓝 (x : ℂ)) := by
      have hc : Continuous fun η : ℝ => (x : ℂ) + η * I := by fun_prop
      simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    have hlim : Tendsto (fun η : ℝ => ((-h) (x + η * I)).im) (𝓝[>] 0) (𝓝 0) := by
      have e : ((-h) x).im = 0 := by simp [hre x hxB (by simp)]
      have := (Complex.continuous_im.tendsto ((-h) x)).comp
        ((hhan x hxB).neg.continuousAt.tendsto.comp hz)
      rwa [e] at this
    refine hlim.congr' ?_
    filter_upwards [hz.eventually (Metric.isOpen_ball.mem_nhds hxB), self_mem_nhdsWithin]
      with η hη (hη0 : 0 < η)
    rw [hG ⟨hη, by simpa using hη0⟩]
  refine ⟨s - ε / 2, by linarith, measure_mono_null (fun t (ht : s - ε / 2 < t) => ?_)
    (measure_union_null h0 hs)⟩
  by_cases hts : s < t
  · exact .inr hts
  · exact .inl ⟨by linarith, by linarith [not_lt.1 hts]⟩

/-- **The left edge of a measure is a critical value**: the mirror image of
`exists_lt_measure_Ioi_eq_zero_of_deriv_ne_zero`. -/
theorem exists_lt_measure_Iio_eq_zero_of_deriv_ne_zero {ν : Measure ℝ} [IsFiniteMeasure ν]
    {s P : ℝ} (hs : ν (Iio s) = 0) {F : ℂ → ℂ} (hF : AnalyticAt ℂ F P) (hF' : deriv F P ≠ 0)
    (hconj : ∀ᶠ z in 𝓝 (P : ℂ), F (conj z) = conj (F z))
    (hp : Tendsto (fun x => ∫ t, (x - t)⁻¹ ∂ν) (𝓝[<] s) (𝓝 P))
    (heq : ∀ᶠ x in 𝓝[<] s, F (∫ t, (x - t)⁻¹ ∂ν : ℝ) = x) : ∃ a, s < a ∧ ν (Iio a) = 0 := by
  -- reflect `ν` and `F` through the origin
  have hint : ∀ y : ℝ, ∫ t, (y - t)⁻¹ ∂(ν.map Neg.neg) = -∫ t, (-y - t)⁻¹ ∂ν := fun y => by
    rw [integral_map (by fun_prop)
      (by fun_prop : Measurable fun t : ℝ => (y - t)⁻¹).aestronglyMeasurable, ← integral_neg]
    refine integral_congr_ae (.of_forall fun t => ?_)
    change (y - -t)⁻¹ = -(-y - t)⁻¹
    rw [← inv_neg, neg_sub, sub_neg_eq_add, sub_neg_eq_add, add_comm]
  have hP : -((-P : ℝ) : ℂ) = (P : ℂ) := by push_cast; ring
  have hG : HasDerivAt (fun w => -F (-w)) (deriv F P) ((-P : ℝ) : ℂ) := by
    have h1 : HasDerivAt F (deriv F P) (-((-P : ℝ) : ℂ)) := by
      rw [hP]; exact hF.differentiableAt.hasDerivAt
    exact ((h1.comp _ (hasDerivAt_neg _)).neg).congr_deriv (by ring)
  have hGan : AnalyticAt ℂ (fun w => -F (-w)) ((-P : ℝ) : ℂ) := by
    have h1 : AnalyticAt ℂ F (-((-P : ℝ) : ℂ)) := by rw [hP]; exact hF
    exact (h1.comp analyticAt_id.neg).neg
  have hsm : (ν.map Neg.neg) (Ioi (-s)) = 0 := by
    rw [Measure.map_apply measurable_neg measurableSet_Ioi]
    exact measure_mono_null (fun t (ht : -s < -t) => neg_lt_neg_iff.1 ht) hs
  have hneg : Tendsto (fun z : ℂ => -z) (𝓝 ((-P : ℝ) : ℂ)) (𝓝 (P : ℂ)) :=
    hP ▸ continuous_neg.tendsto _
  obtain ⟨a, ha, hνa⟩ := exists_lt_measure_Ioi_eq_zero_of_deriv_ne_zero
    (ν := ν.map Neg.neg) (s := -s) (P := -P) hsm hGan (by rwa [hG.deriv])
    (by
      filter_upwards [hneg.eventually hconj] with z hz
      rw [show -conj z = conj (-z) by rw [map_neg], hz, map_neg])
    (by simpa only [hint, Function.comp_def] using (hp.comp (tendsto_neg_nhdsGT_neg (a := s))).neg)
    (by
      filter_upwards [(tendsto_neg_nhdsGT_neg (a := s)).eventually heq] with y hy
      rw [hint, show -((-∫ t, (-y - t)⁻¹ ∂ν : ℝ) : ℂ) = (∫ t, (-y - t)⁻¹ ∂ν : ℝ) by
        push_cast; ring, hy]
      push_cast
      ring)
  refine ⟨-a, by linarith, ?_⟩
  rw [Measure.map_apply measurable_neg measurableSet_Ioi] at hνa
  exact measure_mono_null (fun t (ht : t < -a) => show a < -t by linarith) hνa

end MeasureTheory
