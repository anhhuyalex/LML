/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Layercake
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Portmanteau
public import Mathlib.Probability.CDF

/-!
# Convergence in law and convergence in `L¹` for monotone functions

For two monotone functions `p` and `q` on the same linearly ordered probability space, the `L¹`
distance is the `L¹` distance of the distribution functions of their laws. So for uniformly bounded
monotone functions convergence in law and convergence in `L¹` are the same. On the unit interval
this says that weak convergence of laws on a bounded interval is the `L¹` convergence of their
quantile functions.

## Main results

* `MeasureTheory.lintegral_ofReal_abs_sub_eq_of_monotoneOn`: the formula for the `L¹` distance.
* `MeasureTheory.exists_seq_tendsto_ae_of_tendsto_map`: convergence in law gives almost everywhere
  convergence along a subsequence.
* `MeasureTheory.tendsto_integral_abs_sub_of_tendsto_map`: convergence in law gives convergence in
  `L¹`.
* `MeasureTheory.ae_eq_of_monotoneOn_of_map_eq`: a monotone function is determined almost everywhere
  by its law.
* `MeasureTheory.exists_monotoneOn_map_restrict_Ioo_eq`: every probability measure on a bounded
  interval is the law of a monotone function on `(0, 1)`, its quantile function.
-/

@[expose] public section

open Filter Set Topology
open scoped ENNReal

namespace MeasureTheory

variable {S : Type*} [LinearOrder S] [MeasurableSpace S] {μ : Measure S} [IsFiniteMeasure μ]
  {p q : S → ℝ} {s : Set S}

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
    -- one of the two sublevel sets contains the other one, up to a null set
    have key : ∀ {p q : S → ℝ}, (∀ x, NullMeasurableSet {u | p u ≤ x} μ) →
        {u | p u ≤ x} ≤ᵐ[μ] {u | q u ≤ x} →
        μ {u | x ∈ Ico (min (p u) (q u)) (max (p u) (q u))} =
          ENNReal.ofReal |μ.real {u | p u ≤ x} - μ.real {u | q u ≤ x}| := fun {p q} hpx h => by
      have hle : μ.real {u | p u ≤ x} ≤ μ.real {u | q u ≤ x} :=
        ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae h)
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hle), ENNReal.ofReal_sub _ measureReal_nonneg,
        ofReal_measureReal, ofReal_measureReal]
      have hi : μ ({u | q u ≤ x} ∩ {u | p u ≤ x}) = μ {u | p u ≤ x} :=
        measure_congr (by
          filter_upwards [h] with u hu
          exact ⟨fun h => h.2, fun h => ⟨hu h, h⟩⟩)
      rw [← measure_inter_add_sdiff₀ {u | q u ≤ x} (hpx x), hi,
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
    by_cases hc : ∃ v ∈ s, q v ≤ x ∧ x < p v
    · obtain ⟨v, hv, hqv, hpv⟩ := hc
      refine key hpx ?_
      filter_upwards [hs] with u hu (hpu : p u ≤ x)
      exact (hqm hu hv (le_of_not_ge fun h => (hpv.trans_le (hpm hv hu h)).not_ge hpu)).trans hqv
    · simp only [min_comm (p _), max_comm (p _), abs_sub_comm (μ.real {u | p u ≤ x})]
      refine key hqx ?_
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
    have hF : ∀ {r : S → ℝ}, AEMeasurable r μ → (∀ u ∈ s, r u ∈ Icc a b) → x ∉ Icc a b →
        (μ.map r).real (Iic x) = if x < a then 0 else 1 := fun {r} hr hrb hx => by
      rw [Measure.real, Measure.map_apply_of_aemeasurable hr measurableSet_Iic]
      split_ifs with hxa
      · rw [measure_eq_zero_iff_ae_notMem.2 (hs.mono fun u hu h =>
          absurd (h : r u ≤ x) (not_le.2 (hxa.trans_le (hrb u hu).1))), ENNReal.toReal_zero]
      · have hbx : b < x := not_le.1 fun h => hx ⟨not_lt.1 hxa, h⟩
        rw [prob_compl_eq_zero_iff₀ (hr.nullMeasurableSet_preimage measurableSet_Iic) |>.1
          (measure_eq_zero_iff_ae_notMem.2 (hs.mono fun u hu h => h ((hrb u hu).2.trans hbx.le))),
          ENNReal.toReal_one]
    by_cases hx : x ∈ Icc a b
    · rw [indicator_of_mem hx, Pi.one_apply, ENNReal.ofReal_le_one, abs_sub_le_iff]
      constructor <;> linarith [measureReal_nonneg (μ := (ν i : Measure ℝ)) (s := Iic x),
        measureReal_nonneg (μ := (ν' : Measure ℝ)) (s := Iic x),
        measureReal_le_one (μ := (ν i : Measure ℝ)) (s := Iic x),
        measureReal_le_one (μ := (ν' : Measure ℝ)) (s := Iic x)]
    · rw [hν, hν', hF (hp i) (hpb i) hx, hF hq hqb hx, sub_self, abs_zero, ENNReal.ofReal_zero]
      exact zero_le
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

/-- **Convergence in law of monotone functions gives almost everywhere convergence along a
subsequence.** This is `tendsto_integral_abs_sub_of_tendsto_map` with the usual passage from `L¹` to
almost everywhere convergence. -/
theorem exists_seq_tendsto_ae_of_tendsto_map [IsProbabilityMeasure μ] {p : ℕ → S → ℝ}
    (hp : ∀ n, AEMeasurable (p n) μ) (hq : AEMeasurable q μ) (hs : ∀ᵐ u ∂μ, u ∈ s)
    (hpm : ∀ n, MonotoneOn (p n) s) (hqm : MonotoneOn q s) {a b : ℝ}
    (hpb : ∀ n, ∀ u ∈ s, p n u ∈ Icc a b) (hqb : ∀ u ∈ s, q u ∈ Icc a b)
    {ν : ℕ → ProbabilityMeasure ℝ} {ν' : ProbabilityMeasure ℝ}
    (hν : ∀ n, (ν n : Measure ℝ) = μ.map (p n)) (hν' : (ν' : Measure ℝ) = μ.map q)
    (h : Tendsto ν atTop (𝓝 ν')) :
    ∃ ns : ℕ → ℕ, StrictMono ns ∧ ∀ᵐ u ∂μ, Tendsto (fun n => p (ns n) u) atTop (𝓝 (q u)) := by
  have hint {p : S → ℝ} (hp : AEMeasurable p μ) (hb : ∀ u ∈ s, p u ∈ Icc a b) : Integrable p μ :=
    Integrable.of_mem_Icc a b hp (hs.mono fun u hu => hb u hu)
  have hd (n : ℕ) := (hint (hp n) (hpb n)).sub (hint hq hqb)
  refine TendstoInMeasure.exists_seq_tendsto_ae
    (tendstoInMeasure_of_tendsto_eLpNorm (E := ℝ) one_ne_zero ?_)
  simp_rw [fun n => eLpNorm_one_eq_lintegral_eNorm (hd n).aestronglyMeasurable]
  exact (ENNReal.ofReal_zero ▸ ENNReal.tendsto_ofReal
    (tendsto_integral_abs_sub_of_tendsto_map hp hq hs hpm hqm hpb hqb hν hν' h)).congr fun n =>
      ofReal_integral_norm_eq_lintegral_eNorm (hd n)

/-- **The quantile function.** Every probability measure on an interval `[a, b]` is the law of a
monotone function on `(0, 1)` with values in `[a, b]`, for the uniform law on `(0, 1)`. -/
theorem exists_monotoneOn_map_restrict_Ioo_eq {ν : Measure ℝ} [IsProbabilityMeasure ν] {a b : ℝ}
    (h : ∀ᵐ x ∂ν, x ∈ Icc a b) :
    ∃ p : ℝ → ℝ, MonotoneOn p (Ioo 0 1) ∧ (∀ u ∈ Ioo (0 : ℝ) 1, p u ∈ Icc a b) ∧
      (volume.restrict (Ioo 0 1)).map p = ν := by
  set F := ProbabilityTheory.cdf ν
  have hF : ∀ x, F x = ν.real (Iic x) := ProbabilityTheory.cdf_eq_real ν
  have hFb : F b = 1 := by
    rw [hF, Measure.real, (prob_compl_eq_zero_iff measurableSet_Iic).1
      (measure_eq_zero_iff_ae_notMem.2 (h.mono fun x hx h => h hx.2)), ENNReal.toReal_one]
  have hFa : ∀ x < a, F x = 0 := fun x hx => by
    rw [hF, Measure.real, measure_eq_zero_iff_ae_notMem.2 (h.mono fun y hy h =>
      absurd (h : y ≤ x) (not_le.2 (hx.trans_le hy.1))), ENNReal.toReal_zero]
  -- the infimum of `{x | u ≤ F x}` is attained
  have hbd : ∀ {u : ℝ}, 0 < u → BddBelow {x | u ≤ F x} := fun hu =>
    ⟨a, fun x hx => not_lt.1 fun hxa => absurd (hFa x hxa ▸ hx : _ ≤ (0 : ℝ)) (not_le.2 hu)⟩
  have hne : ∀ {u : ℝ}, u < 1 → {x | u ≤ F x}.Nonempty := fun {u} hu =>
    ⟨b, (hu.le.trans_eq hFb.symm : u ≤ F b)⟩
  have key : ∀ u ∈ Ioo (0 : ℝ) 1, ∀ x, sInf {x | u ≤ F x} ≤ x ↔ u ≤ F x := fun u hu x => by
    refine ⟨fun hx => ?_, fun hx => csInf_le (hbd hu.1) hx⟩
    refine ge_of_tendsto ((F.right_continuous x).tendsto.mono_left
      (nhdsWithin_mono _ Ioi_subset_Ici_self)) ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    obtain ⟨z, hz, hzy⟩ := exists_lt_of_csInf_lt (hne hu.2) (lt_of_le_of_lt hx hy)
    exact le_trans hz (F.mono hzy.le)
  have hmono : MonotoneOn (fun u => sInf {x | u ≤ F x}) (Ioo (0 : ℝ) 1) := fun u hu v hv huv =>
    csInf_le_csInf (hbd hu.1) (hne hv.2) fun x hx => huv.trans hx
  refine ⟨fun u => sInf {x | u ≤ F x}, hmono, fun u hu => ⟨?_, ?_⟩, ?_⟩
  · refine le_csInf (hne hu.2) fun x hx => not_lt.1 fun hxa => ?_
    exact absurd (hFa x hxa ▸ hx : _ ≤ (0 : ℝ)) (not_le.2 hu.1)
  · exact (key u hu b).2 (hFb.symm ▸ hu.2.le)
  · have hm : AEMeasurable (fun u => sInf {x | u ≤ F x}) (volume.restrict (Ioo (0 : ℝ) 1)) :=
      aemeasurable_restrict_of_monotoneOn measurableSet_Ioo hmono
    have : IsProbabilityMeasure (volume.restrict (Ioo (0 : ℝ) 1)) := ⟨by simp⟩
    refine Measure.ext_of_Iic _ _ fun x => ?_
    have h1 : (fun u => sInf {x | u ≤ F x}) ⁻¹' Iic x ∩ Ioo (0 : ℝ) 1 = Iic (F x) ∩ Ioo 0 1 := by
      ext u
      exact and_congr_left fun hu => key u hu x
    have hFx : F x ∈ Icc (0 : ℝ) 1 := ⟨ProbabilityTheory.cdf_nonneg ν x,
      ProbabilityTheory.cdf_le_one ν x⟩
    rw [Measure.map_apply_of_aemeasurable hm measurableSet_Iic,
      Measure.restrict_apply' measurableSet_Ioo, h1]
    have h2 : (Iic (F x) ∩ Ioo (0 : ℝ) 1 : Set ℝ) =ᵐ[volume] Ioc 0 (F x) := by
      filter_upwards [Measure.ae_ne volume (1 : ℝ)] with u hu
      refine ⟨fun h => ⟨h.2.1, h.1⟩, fun h => ⟨h.2, h.1, ?_⟩⟩
      exact lt_of_le_of_ne (h.2.trans hFx.2) hu
    rw [measure_congr h2, Real.volume_Ioc, sub_zero, hF, ofReal_measureReal]

end MeasureTheory
