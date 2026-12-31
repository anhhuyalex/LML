/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.ConvexCombination
public import Mathlib.MeasureTheory.Integral.Layercake
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Portmanteau
public import Mathlib.Probability.CDF
public import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Cdf
public import TauCeti.Probability.Cdf
public import TauCeti.Probability.Quantile

/-!
# Convergence in law and convergence in `L¹` for monotone functions

For two monotone functions `p` and `q` on the same linearly ordered probability space, the `L¹`
distance is the `L¹` distance of the distribution functions of their laws. So for uniformly bounded
monotone functions convergence in law and convergence in `L¹` are the same. On the unit interval
this says that weak convergence of laws on a bounded interval is the `L¹` convergence of their
quantile functions.

## Main results

* `MeasureTheory.lintegral_ofReal_abs_sub_eq_of_monotoneOn`: the formula for the `L¹` distance.
* `MeasureTheory.ae_tendsto_of_monotoneOn_of_tendsto_map`: on `(0, 1)`, convergence in law gives
  almost everywhere convergence.
* `MeasureTheory.tendsto_integral_abs_sub_of_tendsto_map`: convergence in law gives convergence in
  `L¹`.
* `MeasureTheory.ae_eq_of_monotoneOn_of_map_eq`: a monotone function is determined almost everywhere
  by its law.
* `MeasureTheory.exists_monotoneOn_map_restrict_Ioo_eq`: every probability measure on a bounded
  interval is the law of a monotone function on `(0, 1)`, its quantile function.
-/

@[expose] public section

open Filter ProbabilityTheory Set Topology
open scoped ENNReal NNReal

namespace MeasureTheory

variable {S : Type*} [LinearOrder S] [MeasurableSpace S] {μ : Measure S} [IsFiniteMeasure μ]
  {p q : S → ℝ} {s : Set S}

omit [LinearOrder S] in
/-- If one of the two sublevel sets `{p ≤ x} ⊆ {q ≤ x}` contains the other one up to a null set,
then the points at which `x` lies between `p` and `q` have the measure `|μ {p ≤ x} - μ {q ≤ x}|`. -/
private theorem measure_mem_Ico_min_max_eq {x : ℝ} (hpx : NullMeasurableSet {u | p u ≤ x} μ)
    (h : {u | p u ≤ x} ≤ᵐ[μ] {u | q u ≤ x}) :
    μ {u | x ∈ Ico (min (p u) (q u)) (max (p u) (q u))} =
      ENNReal.ofReal |μ.real {u | p u ≤ x} - μ.real {u | q u ≤ x}| := by
  have hle : μ.real {u | p u ≤ x} ≤ μ.real {u | q u ≤ x} :=
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae h)
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hle), ENNReal.ofReal_sub _ measureReal_nonneg,
    ofReal_measureReal, ofReal_measureReal]
  have hi : μ ({u | q u ≤ x} ∩ {u | p u ≤ x}) = μ {u | p u ≤ x} :=
    measure_congr (by
      filter_upwards [h] with u hu
      exact ⟨fun h => h.2, fun h => ⟨hu h, h⟩⟩)
  rw [← measure_inter_add_sdiff₀ {u | q u ≤ x} hpx, hi,
    ENNReal.add_sub_cancel_left (measure_ne_top _ _)]
  refine measure_congr ?_
  filter_upwards [h] with u hu
  change (min (p u) (q u) ≤ x ∧ x < max (p u) (q u)) ↔ (q u ≤ x ∧ ¬ p u ≤ x)
  have hu' : p u ≤ x → q u ≤ x := hu
  rw [min_le_iff, lt_max_iff, not_le]
  constructor
  · rintro ⟨h1 | h1, h2 | h2⟩
    · exact absurd h2 (not_lt.2 h1)
    · exact absurd h2 (not_lt.2 (hu' h1))
    · exact ⟨h1, h2⟩
    · exact absurd h2 (not_lt.2 h1)
  · exact fun h => ⟨.inr h.1, .inl h.2⟩

/-- **The `L¹` distance of two monotone functions** is the `L¹` distance of the distribution
functions of their laws. -/
theorem lintegral_ofReal_abs_sub_eq_of_monotoneOn (hp : AEMeasurable p μ) (hq : AEMeasurable q μ)
    (hs : ∀ᵐ u ∂μ, u ∈ s) (hpm : MonotoneOn p s) (hqm : MonotoneOn q s) :
    ∫⁻ u, ENNReal.ofReal |p u - q u| ∂μ =
      ∫⁻ x, ENNReal.ofReal |(μ.map p).real (Iic x) - (μ.map q).real (Iic x)| := by
  have hpx : ∀ x, NullMeasurableSet {u | p u ≤ x} μ := fun x =>
    hp.nullMeasurableSet_preimage measurableSet_Iic
  have hqx : ∀ x, NullMeasurableSet {u | q u ≤ x} μ := fun x =>
    hq.nullMeasurableSet_preimage measurableSet_Iic
  have h1 : ∀ u, ENNReal.ofReal |p u - q u| =
      ∫⁻ x, (Ico (min (p u) (q u)) (max (p u) (q u))).indicator 1 x := fun u => by
    rw [lintegral_indicator_one measurableSet_Ico, Real.volume_Ico, max_sub_min_eq_abs',
      abs_sub_comm]
  have h2 : ∀ x, μ {u | x ∈ Ico (min (p u) (q u)) (max (p u) (q u))} =
      ENNReal.ofReal |(μ.map p).real (Iic x) - (μ.map q).real (Iic x)| := fun x => by
    have e : ∀ {r : S → ℝ}, AEMeasurable r μ → (μ.map r).real (Iic x) = μ.real {u | r u ≤ x} :=
      fun hr => by rw [Measure.real, Measure.map_apply_of_aemeasurable hr measurableSet_Iic]; rfl
    rw [e hp, e hq]
    by_cases hc : ∃ v ∈ s, q v ≤ x ∧ x < p v
    · obtain ⟨v, hv, hqv, hpv⟩ := hc
      refine measure_mem_Ico_min_max_eq (hpx x) ?_
      filter_upwards [hs] with u hu (hpu : p u ≤ x)
      exact (hqm hu hv (le_of_not_ge fun h => (hpv.trans_le (hpm hv hu h)).not_ge hpu)).trans hqv
    · simp only [min_comm (p _), max_comm (p _), abs_sub_comm (μ.real {u | p u ≤ x})]
      refine measure_mem_Ico_min_max_eq (hqx x) ?_
      filter_upwards [hs] with u hu (hqu : q u ≤ x)
      exact not_lt.1 fun h => hc ⟨u, hu, hqu, h⟩
  simp only [h1]
  rw [lintegral_lintegral_swap]
  · refine lintegral_congr fun x => ?_
    rw [← h2 x, ← lintegral_indicator_one₀]
    · rfl
    · exact ((hp.min hq).nullMeasurableSet_preimage measurableSet_Iic).inter
        ((hp.max hq).nullMeasurableSet_preimage measurableSet_Ioi)
  · exact (aemeasurable_const (b := (1 : ℝ≥0∞))).indicator₀ <|
      (nullMeasurableSet_le ((hp.min hq).comp_fst) measurable_snd.aemeasurable).inter
      (nullMeasurableSet_lt measurable_snd.aemeasurable ((hp.max hq).comp_fst))

omit [LinearOrder S] [IsFiniteMeasure μ] in
/-- Outside `[a, b]` the distribution function of the law of a function with values in `[a, b]` is
`0` or `1`. -/
private theorem real_map_Iic_eq_ite [IsProbabilityMeasure μ] {r : S → ℝ} (hr : AEMeasurable r μ)
    (hs : ∀ᵐ u ∂μ, u ∈ s) {a b x : ℝ} (hrb : ∀ u ∈ s, r u ∈ Icc a b) (hx : x ∉ Icc a b) :
    (μ.map r).real (Iic x) = if x < a then 0 else 1 := by
  rw [Measure.real, Measure.map_apply_of_aemeasurable hr measurableSet_Iic]
  split_ifs with hxa
  · rw [measure_eq_zero_iff_ae_notMem.2 (hs.mono fun u hu h =>
      absurd (h : r u ≤ x) (not_le.2 (hxa.trans_le (hrb u hu).1))), ENNReal.toReal_zero]
  · have hbx : b < x := not_le.1 fun h => hx ⟨not_lt.1 hxa, h⟩
    rw [prob_compl_eq_zero_iff₀ (hr.nullMeasurableSet_preimage measurableSet_Iic) |>.1
      (measure_eq_zero_iff_ae_notMem.2 (hs.mono fun u hu h => h ((hrb u hu).2.trans hbx.le))),
      ENNReal.toReal_one]

/-- **Convergence in law of monotone functions is convergence in `L¹`.** Let `p i` and `q` be
monotone functions with values in `[a, b]` on a linearly ordered probability space. If the laws of
`p i` converge weakly to the law of `q`, then `∫ |p i - q| → 0`. -/
theorem tendsto_integral_abs_sub_of_tendsto_map [IsProbabilityMeasure μ] {ι : Type*} {l : Filter ι}
    [l.IsCountablyGenerated] {p : ι → S → ℝ}
    (hp : ∀ i, AEMeasurable (p i) μ) (hq : AEMeasurable q μ) (hs : ∀ᵐ u ∂μ, u ∈ s)
    (hpm : ∀ i, MonotoneOn (p i) s) (hqm : MonotoneOn q s) {a b : ℝ}
    (hpb : ∀ i, ∀ u ∈ s, p i u ∈ Icc a b) (hqb : ∀ u ∈ s, q u ∈ Icc a b)
    {ν : ι → ProbabilityMeasure ℝ} {ν' : ProbabilityMeasure ℝ}
    (hν : ∀ i, (ν i : Measure ℝ) = μ.map (p i)) (hν' : (ν' : Measure ℝ) = μ.map q)
    (h : Tendsto ν l (𝓝 ν')) :
    Tendsto (fun i => ∫ u, |p i u - q u| ∂μ) l (𝓝 0) := by
  have e : ∀ i, ∫ u, |p i u - q u| ∂μ = (∫⁻ x,
      ENNReal.ofReal |(ν i : Measure ℝ).real (Iic x) - (ν' : Measure ℝ).real (Iic x)|).toReal :=
    fun i => by
      rw [hν, hν', ← lintegral_ofReal_abs_sub_eq_of_monotoneOn (hp i) hq hs (hpm i) hqm,
        integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun u => abs_nonneg (p i u - q u))
          ((hp i).sub hq).norm.aestronglyMeasurable]
  simp only [e]
  rw [← ENNReal.toReal_zero]
  refine (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp ?_
  -- the distribution functions converge at the points that have the mass `0`
  have h0 : ∀ᵐ x : ℝ, (ν' : Measure ℝ) {x} = 0 := by
    filter_upwards [meas_le_ae_eq_meas_lt (ν' : Measure ℝ) volume id] with x hx
    have : ({x} : Set ℝ) = {y | x ≤ id y} \ {y | x < id y} := by
      ext y
      simp [le_antisymm_iff, and_comm]
    rw [this, measure_sdiff (show {y | x < id y} ⊆ {y | x ≤ id y} from fun y hy => by
      simp only [mem_ofPred_eq] at hy ⊢
      exact hy.le)
      measurableSet_Ioi.nullMeasurableSet
      (measure_ne_top _ _), hx, tsub_self]
  have hlim : ∀ᵐ x : ℝ, Tendsto (fun i => ENNReal.ofReal
      |(ν i : Measure ℝ).real (Iic x) - (ν' : Measure ℝ).real (Iic x)|) l (𝓝 0) := by
    filter_upwards [h0] with x hx
    have h1 := (ENNReal.tendsto_toReal (measure_ne_top (ν' : Measure ℝ) (Iic x))).comp
      (ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' h (E := Iic x)
        (by rwa [frontier_Iic]))
    have h2 := (h1.sub_const ((ν' : Measure ℝ).real (Iic x))).abs
    simpa [Measure.real] using ENNReal.tendsto_ofReal h2
  -- outside `[a, b]` the distribution functions are equal
  have hout : ∀ i, ∀ᵐ x : ℝ, ENNReal.ofReal
      |(ν i : Measure ℝ).real (Iic x) - (ν' : Measure ℝ).real (Iic x)| ≤
        (Icc a b).indicator 1 x := fun i => ae_of_all _ fun x => by
    by_cases hx : x ∈ Icc a b
    · rw [indicator_of_mem hx, Pi.one_apply, ENNReal.ofReal_le_one, abs_sub_le_iff]
      constructor <;> linarith [measureReal_nonneg (μ := (ν i : Measure ℝ)) (s := Iic x),
        measureReal_nonneg (μ := (ν' : Measure ℝ)) (s := Iic x),
        measureReal_le_one (μ := (ν i : Measure ℝ)) (s := Iic x),
        measureReal_le_one (μ := (ν' : Measure ℝ)) (s := Iic x)]
    · have h1 := real_map_Iic_eq_ite (hp i) hs (hpb i) hx
      have h2 := real_map_Iic_eq_ite hq hs hqb hx
      simp [hν, hν', h1, h2]
  have hm : ∀ i, Measurable fun x => ENNReal.ofReal
      |(ν i : Measure ℝ).real (Iic x) - (ν' : Measure ℝ).real (Iic x)| := fun i => by
    have hmono : ∀ ρ : ProbabilityMeasure ℝ, Measurable fun x => (ρ : Measure ℝ).real (Iic x) :=
      fun ρ => Monotone.measurable fun x y hxy => measureReal_mono (Iic_subset_Iic.2 hxy)
    exact ((hmono _).sub (hmono _)).norm.ennreal_ofReal
  simpa using tendsto_lintegral_filter_of_dominated_convergence _ (.of_forall hm)
    (.of_forall hout) (by simp [lintegral_indicator_one measurableSet_Icc]) hlim

/-- **A monotone function is determined almost everywhere by its law.** -/
theorem ae_eq_of_monotoneOn_of_map_eq (hp : AEMeasurable p μ) (hq : AEMeasurable q μ)
    (hs : ∀ᵐ u ∂μ, u ∈ s) (hpm : MonotoneOn p s) (hqm : MonotoneOn q s)
    (h : μ.map p = μ.map q) : p =ᵐ[μ] q := by
  have h0 := lintegral_ofReal_abs_sub_eq_of_monotoneOn hp hq hs hpm hqm
  simp only [h, sub_self, abs_zero, ENNReal.ofReal_zero, lintegral_zero] at h0
  filter_upwards [(lintegral_eq_zero_iff' (hp.sub hq).norm.ennreal_ofReal).1 h0] with u hu
  exact sub_eq_zero.1 (abs_nonpos_iff.1 (ENNReal.ofReal_eq_zero.1 hu))

/-- **Mixing laws is a contraction in `L¹`** for monotone functions. If the laws of the monotone
functions `q` and `r` are the combinations `a μ_p + b μ_p'` and `a μ_g + b μ_g'` of laws of monotone
functions, then `∫ |q - r| ≤ a ∫ |p - g| + b ∫ |p' - g'|`. -/
theorem lintegral_ofReal_abs_sub_le_of_map_eq_add {q r p p' g g' : S → ℝ} {a b : ℝ≥0∞}
    (ha : a ≠ ∞) (hb : b ≠ ∞) (hs : ∀ᵐ u ∂μ, u ∈ s)
    (hq : AEMeasurable q μ) (hqs : MonotoneOn q s) (hr : AEMeasurable r μ) (hrs : MonotoneOn r s)
    (hp : AEMeasurable p μ) (hps : MonotoneOn p s) (hp' : AEMeasurable p' μ)
    (hps' : MonotoneOn p' s) (hg : AEMeasurable g μ) (hgs : MonotoneOn g s)
    (hg' : AEMeasurable g' μ) (hgs' : MonotoneOn g' s)
    (h : μ.map q = a • μ.map p + b • μ.map p') (h' : μ.map r = a • μ.map g + b • μ.map g') :
    ∫⁻ u, ENNReal.ofReal |q u - r u| ∂μ ≤ a * ∫⁻ u, ENNReal.ofReal |p u - g u| ∂μ +
      b * ∫⁻ u, ENNReal.ofReal |p' u - g' u| ∂μ := by
  have hm (ν : Measure ℝ) [IsFiniteMeasure ν] : Measurable fun x => ν.real (Iic x) :=
    Monotone.measurable fun x y hxy => measureReal_mono (Iic_subset_Iic.2 hxy)
  have hd (ν ν' : Measure ℝ) [IsFiniteMeasure ν] [IsFiniteMeasure ν'] :
      Measurable fun x => ENNReal.ofReal |ν.real (Iic x) - ν'.real (Iic x)| := by
    have := hm ν
    have := hm ν'
    fun_prop
  rw [lintegral_ofReal_abs_sub_eq_of_monotoneOn hq hr hs hqs hrs,
    lintegral_ofReal_abs_sub_eq_of_monotoneOn hp hg hs hps hgs,
    lintegral_ofReal_abs_sub_eq_of_monotoneOn hp' hg' hs hps' hgs']
  rw [← lintegral_const_mul _ (hd _ _), ← lintegral_const_mul _ (hd _ _),
    ← lintegral_add_left ((hd _ _).const_mul _)]
  refine lintegral_mono fun x => ?_
  lift a to ℝ≥0 using ha
  lift b to ℝ≥0 using hb
  rw [h, h', measureReal_smul_add_smul ENNReal.coe_ne_top ENNReal.coe_ne_top,
    measureReal_smul_add_smul ENNReal.coe_ne_top ENNReal.coe_ne_top]
  simp only [ENNReal.coe_toReal]
  simp only [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul NNReal.zero_le_coe]
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  calc _ = |(a : ℝ) * ((μ.map p).real (Iic x) - (μ.map g).real (Iic x)) +
        b * ((μ.map p').real (Iic x) - (μ.map g').real (Iic x))| := by congr 1; ring
    _ ≤ _ := (abs_add_le _ _).trans_eq (by
      rw [abs_mul, abs_mul, NNReal.abs_eq, NNReal.abs_eq])

/-- **Convergence in law of monotone functions on `(0, 1)` is almost everywhere convergence.** The
functions need not have a common bound. Both sides agree almost everywhere with the quantile
functions of the laws. -/
theorem ae_tendsto_of_monotoneOn_of_tendsto_map {ι : Type*} {l : Filter ι} {p : ι → ℝ → ℝ}
    {q : ℝ → ℝ} [Countable ι] (hpm : ∀ i, MonotoneOn (p i) (Ioo 0 1))
    (hqm : MonotoneOn q (Ioo 0 1)) {ν : ι → ProbabilityMeasure ℝ} {ν' : ProbabilityMeasure ℝ}
    (hν : ∀ i, (ν i : Measure ℝ) = (volume.restrict (Ioo 0 1)).map (p i))
    (hν' : (ν' : Measure ℝ) = (volume.restrict (Ioo 0 1)).map q) (h : Tendsto ν l (𝓝 ν')) :
    ∀ᵐ u ∂volume.restrict (Ioo (0 : ℝ) 1), Tendsto (fun i => p i u) l (𝓝 (q u)) := by
  have hae {r : ℝ → ℝ} (hr : MonotoneOn r (Ioo 0 1)) {ρ : Measure ℝ} [IsProbabilityMeasure ρ]
      (hρ : ρ = (volume.restrict (Ioo 0 1)).map r) :
      ρ.quantile =ᵐ[volume.restrict (Ioo 0 1)] r :=
    ae_eq_of_monotoneOn_of_map_eq ρ.measurable_quantile.aemeasurable
      (aemeasurable_restrict_of_monotoneOn measurableSet_Ioo hr) (ae_restrict_mem measurableSet_Ioo)
      ρ.monotoneOn_quantile hr (ρ.measurePreserving_quantile.map_eq.trans hρ)
  filter_upwards [Measure.ae_tendsto_quantile_of_tendsto_cdf volume (fun i => (ν i : Measure ℝ)) ν'
    (dense_setOf_continuousAt_cdf (ν' : Measure ℝ)) fun x hx =>
      ProbabilityMeasure.tendsto_cdf_of_tendsto_of_continuousAt h hx,
    ae_all_iff.2 fun i => hae (hpm i) (hν i), hae hqm hν'] with u hu hp hq
  simpa only [hp, hq] using hu

/-- **The quantile function.** Every probability measure on an interval `[a, b]` is the law of a
monotone function on `(0, 1)` with values in `[a, b]`, for the uniform law on `(0, 1)`. -/
theorem exists_monotoneOn_map_restrict_Ioo_eq {ν : Measure ℝ} [IsProbabilityMeasure ν] {a b : ℝ}
    (h : ∀ᵐ x ∂ν, x ∈ Icc a b) :
    ∃ p : ℝ → ℝ, MonotoneOn p (Ioo 0 1) ∧ (∀ u ∈ Ioo (0 : ℝ) 1, p u ∈ Icc a b) ∧
      (volume.restrict (Ioo 0 1)).map p = ν :=
  ⟨ν.quantile, ν.monotoneOn_quantile, fun _ hu => ordConnected_Icc.quantile_mem h hu.1 hu.2,
    ν.measurePreserving_quantile.map_eq⟩

end MeasureTheory
