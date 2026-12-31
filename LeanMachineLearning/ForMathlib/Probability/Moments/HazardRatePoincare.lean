/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Probability.Moments.Variance
import LeanMachineLearning.ForMathlib.Probability.Moments.EVarianceLowerSemicontinuity
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.MeasureTheory.Function.LpSeminorm.Lintegral
import TauCeti.MeasureTheory.Integral.Lebesgue.Support
import TauCeti.MeasureTheory.Integral.MeanInequalities

/-!
# A Poincaré inequality from a lower bound on the hazard rate

Let `μ` be a law on the real line whose absolutely continuous part has a density of at least `q`.
Suppose that both tails, seen from a point `m`, are bounded by the density:
`μ [s, ∞) ≤ c q(s)` for `s > m` and `μ (-∞, s] ≤ c q(s)` for `s < m`.
The first condition says that the hazard rate is at least `1 / c`. Then
`Var f ≤ 4 c² 𝔼 f' ^ 2`.
This covers the one-sided and the two-sided exponential law.

For the proof let `g = f - f m`. Then `g(x)² = 2 ∫ g g'` over `[m, x]`, and by Tonelli's theorem
`∫ g² dμ ≤ 2 ∫ |g g'| μ[s, ∞) ds ≤ 2 c ∫ |g g'| dμ`. The Cauchy-Schwarz inequality finishes the
proof. The first integral must be finite here, so the argument is carried out on compact intervals.

## Main results

* `MeasureTheory.Measure.ae_measure_Ici_ne_zero`: almost every point has a tail of positive mass.
* `ProbabilityTheory.setLIntegral_sub_sq_le_of_measure_Ici_le`: the bound on an upper half-line.
* `ProbabilityTheory.setLIntegral_sub_sq_le_of_measure_Iic_le`: the bound on a lower half-line.
* `ProbabilityTheory.evariance_le_lintegral_deriv_sq_of_tail_le`: the Poincaré inequality.

## References

* R. van Handel, *Probability in High Dimension*, version of December 2016, Problem 2.9(b), for the
  exponential law.
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal Topology

/-- Almost every point `x` has a tail `[x, ∞)` of positive mass. -/
theorem MeasureTheory.Measure.ae_measure_Ici_ne_zero {α : Type*} [LinearOrder α]
    [TopologicalSpace α] [OrderTopology α] [SecondCountableTopology α] [MeasurableSpace α]
    (μ : Measure α) : ∀ᵐ x ∂μ, μ (Ici x) ≠ 0 := by
  change μ {x | ¬ μ (Ici x) ≠ 0} = 0
  simp only [not_not]
  by_cases h : ∃ x, μ (Ici x) = 0 ∧ ∀ y, μ (Ici y) = 0 → x ≤ y
  · obtain ⟨x, hx, hmin⟩ := h
    exact measure_mono_null (fun y hy => hmin y hy) hx
  · push Not at h
    refine measure_null_of_locally_null _ fun x hx => ?_
    obtain ⟨y, hy, hyx⟩ := h x hx
    exact ⟨Ici y, mem_nhdsWithin_of_mem_nhds (Ici_mem_nhds hyx), hy⟩

namespace ProbabilityTheory

variable {μ : Measure ℝ} {I : Set ℝ} {m : ℝ} {f : ℝ → ℝ} {q : ℝ → ℝ≥0∞} {c : ℝ≥0∞}

/-- A bound on all intervals `(m, N]` with `N ∈ I` gives the bound on the part of `I` above `m`. -/
private lemma setLIntegral_inter_Ioi_le (hI : I.OrdConnected) {F : ℝ → ℝ≥0∞} {R : ℝ≥0∞}
    (h : ∀ N ∈ I, ∫⁻ x in Ioc m N, F x ∂μ ≤ R) :
    ∫⁻ x in I ∩ Ioi m, F x ∂μ ≤ R := by
  by_cases hmax : ∃ N ∈ I, ∀ y ∈ I, y ≤ N
  · obtain ⟨N, hN, hle⟩ := hmax
    exact (lintegral_mono_set (show I ∩ Ioi m ⊆ Ioc m N from fun x hx => ⟨hx.2, hle x hx.1⟩)).trans
      (h N hN)
  · push Not at hmax
    have hsub : I ∩ Ioi m ⊆ ⋃ r : {r : ℚ // (r : ℝ) ∈ I}, Ioc m (r : ℝ) := by
      intro x hx
      obtain ⟨y, hy, hxy⟩ := hmax x hx.1
      obtain ⟨r, hr, hr'⟩ := exists_rat_btwn hxy
      exact mem_iUnion.2 ⟨⟨r, hI.out hx.1 hy ⟨hr.le, hr'.le⟩⟩, hx.2, hr.le⟩
    refine (lintegral_mono_set hsub).trans ?_
    have hmono : Monotone fun r : {r : ℚ // (r : ℝ) ∈ I} => Ioc m (r : ℝ) :=
      fun r s hrs => Ioc_subset_Ioc_right (Rat.cast_le.2 hrs)
    rw [setLIntegral_iUnion_of_directed F hmono.directed_le]
    exact iSup_le fun r => h r r.property

private lemma eNorm_sub_sq_le_two_mul_lintegral {x : ℝ} (hmx : m ≤ x)
    (hf : ContinuousOn f (Icc m x)) (hd : ∀ s ∈ Ioo m x, DifferentiableAt ℝ f s)
    (hi : IntervalIntegrable (deriv f) volume m x) :
    ‖f x - f m‖ₑ ^ 2 ≤ 2 * ∫⁻ s in Ioc m x, ‖f s - f m‖ₑ * ‖deriv f s‖ₑ := by
  have hc : ContinuousOn (fun s => f s - f m) (Icc m x) := hf.sub continuousOn_const
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hmx (hc.pow 2)
    (fun s hs => ((hd s hs).hasDerivAt.sub_const (f m)).pow 2)
    (by
      simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
      exact hi.continuousOn_mul (by rw [uIcc_of_le hmx]; exact continuousOn_const.mul hc))
  simp only [Pi.pow_apply, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    sub_zero, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one] at hFTC
  rw [← eNorm_pow, ← hFTC, intervalIntegral.integral_of_le hmx,
    ← lintegral_const_mul' _ _ ENNReal.ofNat_ne_top]
  refine (eNorm_integral_le_lintegral_eNorm _).trans_eq (lintegral_congr fun s => ?_)
  simp only [eNorm_mul, mul_assoc, Real.eNorm_of_nonneg zero_le_two, ENNReal.ofReal_ofNat]

private lemma intervalIntegrable_deriv_of_tail {x : ℝ} (hI : I.OrdConnected) (hm : m ∈ I)
    (hx : x ∈ I) (hmx : m ≤ x) (hq : Measurable q) (hμ : volume.withDensity q ≤ μ)
    (htail : ∀ s ∈ I, m < s → μ (Ici s) ≤ c * q s) (hc : c ≠ ∞)
    (hfin : ∫⁻ s in I ∩ Ioi m, ‖deriv f s‖ₑ ^ 2 ∂μ ≠ ∞) (hx0 : μ (Ici x) ≠ 0) :
    IntervalIntegrable (deriv f) volume m x := by
  have hF : Measurable fun s => ‖deriv f s‖ₑ ^ 2 := (measurable_deriv f).eNorm.pow_const 2
  have hsub : Ioc m x ⊆ I ∩ Ioi m := fun s hs => ⟨hI.out hm hx ⟨hs.1.le, hs.2⟩, hs.1⟩
  have h1 : μ (Ici x) * ∫⁻ s in Ioc m x, ‖deriv f s‖ₑ ^ 2 ≤
      c * ∫⁻ s in I ∩ Ioi m, ‖deriv f s‖ₑ ^ 2 ∂μ := by
    calc μ (Ici x) * ∫⁻ s in Ioc m x, ‖deriv f s‖ₑ ^ 2
        ≤ ∫⁻ s in Ioc m x, c * (q s * ‖deriv f s‖ₑ ^ 2) := by
          rw [← lintegral_const_mul _ hF]
          refine setLIntegral_mono' measurableSet_Ioc fun s hs => ?_
          rw [← mul_assoc]
          gcongr
          exact (measure_mono (Ici_subset_Ici.2 hs.2)).trans (htail s (hsub hs).1 hs.1)
      _ = c * ∫⁻ s in Ioc m x, ‖deriv f s‖ₑ ^ 2 ∂volume.withDensity q := by
          rw [lintegral_const_mul' _ _ hc, setLIntegral_withDensity_eq_setLIntegral_mul _ hq hF
            measurableSet_Ioc]
          rfl
      _ ≤ _ := by
          gcongr
  have hL : MemLp (deriv f) 2 (volume.restrict (Ioc m x)) :=
    (AEStronglyMeasurable.memLp_two_iff_lintegral_enorm_sq_lt_top
      (measurable_deriv f).aestronglyMeasurable).2
      (ENNReal.lt_top_of_mul_ne_top_right (ne_top_of_le_ne_top (ENNReal.mul_ne_top hc hfin) h1) hx0)
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hmx).2 (hL.integrable one_le_two)

/-- Tonelli's theorem for the tail: the mean of `∫ h` over `(m, x]` is at most `c ∫ h dμ`. -/
private lemma lintegral_lintegral_Ioc_le [SFinite μ] {N : ℝ} (hq : Measurable q)
    (hμ : volume.withDensity q ≤ μ) (htail : ∀ s ∈ Ioc m N, μ (Ici s) ≤ c * q s) (hc : c ≠ ∞)
    {h : ℝ → ℝ≥0∞} (hh : Measurable h) :
    ∫⁻ x in Ioc m N, (∫⁻ s in Ioc m x, h s) ∂μ ≤ c * ∫⁻ x in Ioc m N, h x ∂μ := by
  have hset : MeasurableSet {z : ℝ × ℝ | z.2 ≤ z.1} :=
    measurableSet_le measurable_snd measurable_fst
  calc ∫⁻ x in Ioc m N, (∫⁻ s in Ioc m x, h s) ∂μ
      = ∫⁻ x in Ioc m N, (∫⁻ s in Ioc m N, {z : ℝ × ℝ | z.2 ≤ z.1}.indicator
          (fun z => h z.2) (x, s)) ∂μ := by
        refine setLIntegral_congr_fun measurableSet_Ioc fun x hx => ?_
        have hx' : Ioc m x = Ioc m N ∩ Iic x := by rw [Ioc_inter_Iic, min_eq_right hx.2]
        rw [hx', inter_comm, ← Measure.restrict_restrict (measurableSet_Iic (a := x)),
          ← lintegral_indicator (measurableSet_Iic (a := x))]
        rfl
    _ = ∫⁻ s in Ioc m N, (∫⁻ x in Ioc m N, {z : ℝ × ℝ | z.2 ≤ z.1}.indicator
          (fun z => h z.2) (x, s) ∂μ) :=
        lintegral_lintegral_swap ((hh.comp measurable_snd).indicator hset).aemeasurable
    _ ≤ ∫⁻ s in Ioc m N, c * (q s * h s) := by
        refine setLIntegral_mono' measurableSet_Ioc fun s hs => ?_
        have hind (x : ℝ) : {z : ℝ × ℝ | z.2 ≤ z.1}.indicator (fun z => h z.2) (x, s) =
            (Ici s).indicator (fun _ => h s) x := rfl
        simp only [hind]
        rw [lintegral_indicator_const measurableSet_Ici, mul_comm, ← mul_assoc]
        gcongr
        exact (Measure.restrict_apply_le _ _).trans (htail s hs)
    _ = c * ∫⁻ s in Ioc m N, h s ∂volume.withDensity q := by
        rw [lintegral_const_mul' _ _ hc, setLIntegral_withDensity_eq_setLIntegral_mul _ hq hh
          measurableSet_Ioc]
        rfl
    _ ≤ _ := by
        gcongr

private lemma setLIntegral_eNorm_sub_sq_ne_top [IsFiniteMeasure μ] {N : ℝ}
    (hf : ContinuousOn f (Icc m N)) : ∫⁻ x in Ioc m N, ‖f x - f m‖ₑ ^ 2 ∂μ ≠ ∞ := by
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hf.sub continuousOn_const : ContinuousOn (fun x => f x - f m) (Icc m N))
  refine ne_top_of_le_ne_top ?_ (setLIntegral_mono' (g := fun _ => ENNReal.ofReal K ^ 2)
    measurableSet_Ioc fun x hx => pow_le_pow_left ?_ 2)
  · rw [setLIntegral_const]
    exact ENNReal.mul_ne_top (by simp) (measure_ne_top _ _)
  · rw [Real.eNorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal (hK x (Ioc_subset_Icc_self hx))

/-- **Hardy's inequality for a law with a hazard rate of at least `1 / c`.** Suppose that `μ` has a
density of at least `q`, and `μ [s, ∞) ≤ c q(s)` for all `s > m` in the interval `I`. Then
`∫ (f - f m) ^ 2 dμ ≤ 4 c² ∫ f' ^ 2 dμ`, where both integrals are over the part of `I` above `m`. -/
theorem setLIntegral_sub_sq_le_of_measure_Ici_le [IsFiniteMeasure μ] (hI : I.OrdConnected)
    (hm : m ∈ I) (hq : Measurable q) (hμ : volume.withDensity q ≤ μ) (hc : c ≠ ∞)
    (htail : ∀ s ∈ I, m < s → μ (Ici s) ≤ c * q s) (hf : ContinuousOn f I)
    (hd : ∀ s ∈ I, m < s → DifferentiableAt ℝ f s) :
    ∫⁻ x in I ∩ Ioi m, ‖f x - f m‖ₑ ^ 2 ∂μ ≤
      4 * c ^ 2 * ∫⁻ x in I ∩ Ioi m, ‖deriv f x‖ₑ ^ 2 ∂μ := by
  refine setLIntegral_inter_Ioi_le hI fun N hN => ?_
  set B := ∫⁻ x in I ∩ Ioi m, ‖deriv f x‖ₑ ^ 2 ∂μ
  set A := ∫⁻ x in Ioc m N, ‖f x - f m‖ₑ ^ 2 ∂μ
  have hsub : Icc m N ⊆ I := hI.out hm hN
  have hA : A ≠ ∞ := setLIntegral_eNorm_sub_sq_ne_top (hf.mono hsub)
  by_cases hB : c ≠ 0 ∧ B = ∞
  · rw [hB.2, ENNReal.mul_top (by simp [hB.1])]
    exact le_top
  set g : ℝ → ℝ≥0∞ := (Ioc m N).indicator fun x => ‖f x - f m‖ₑ
  have hg : Measurable g := by
    simp only [g, ← piecewise_eq_indicator]
    exact ContinuousOn.measurable_piecewise (continuous_eNorm.comp_continuousOn
      ((hf.mono (Ioc_subset_Icc_self.trans hsub)).sub continuousOn_const)) continuousOn_const
      measurableSet_Ioc
  have hF : Measurable fun s => ‖deriv f s‖ₑ := (measurable_deriv f).eNorm
  have hpt : ∀ᵐ x ∂μ.restrict (Ioc m N), ‖f x - f m‖ₑ ^ 2 ≤
      2 * ∫⁻ s in Ioc m x, g s * ‖deriv f s‖ₑ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc,
      ae_restrict_of_ae μ.ae_measure_Ici_ne_zero] with x hx hx0
    have hxI : x ∈ I := hsub ⟨hx.1.le, hx.2⟩
    have hc0 : c ≠ 0 := fun h => hx0 (by simpa [h] using htail x hxI hx.1)
    refine (eNorm_sub_sq_le_two_mul_lintegral hx.1.le (hf.mono (hI.out hm hxI))
      (fun s hs => hd s (hI.out hm hxI ⟨hs.1.le, hs.2.le⟩) hs.1)
      (intervalIntegrable_deriv_of_tail hI hm hxI hx.1.le hq hμ htail hc
        (fun h => hB ⟨hc0, h⟩) hx0)).trans_eq ?_
    congr 1
    exact setLIntegral_congr_fun measurableSet_Ioc fun s hs => by
      simp only [g, indicator_of_mem (show s ∈ Ioc m N from ⟨hs.1, hs.2.trans hx.2⟩)]
  have h1 : A ≤ 2 * (c * ∫⁻ x in Ioc m N, g x * ‖deriv f x‖ₑ ∂μ) := by
    refine (lintegral_mono_ae hpt).trans ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofNat_ne_top]
    gcongr
    exact lintegral_lintegral_Ioc_le (h := fun s => g s * ‖deriv f s‖ₑ) hq hμ
      (fun s hs => htail s (hsub ⟨hs.1.le, hs.2⟩) hs.1) hc (hg.mul hF)
  have h2 : (∫⁻ x in Ioc m N, g x * ‖deriv f x‖ₑ ∂μ) ^ 2 ≤ A * B := by
    refine (sq_lintegral_le (hg.pow_const 2).aemeasurable (hF.pow_const 2).aemeasurable
      (.of_forall fun x => (mul_pow _ _ _).le)).trans ?_
    refine mul_le_mul' (setLIntegral_congr_fun measurableSet_Ioc fun x hx => ?_).le
      (lintegral_mono_set fun x hx => ⟨hsub ⟨hx.1.le, hx.2⟩, hx.1⟩)
    simp only [g, indicator_of_mem hx]
  rcases eq_or_ne A 0 with hA0 | hA0
  · exact hA0 ▸ zero_le
  refine (ENNReal.mul_le_mul_iff_right hA0 hA).1 ?_
  calc A * A ≤ (2 * (c * ∫⁻ x in Ioc m N, g x * ‖deriv f x‖ₑ ∂μ)) ^ 2 := by
        rw [← sq]; exact pow_le_pow_left h1 2
    _ = 4 * c ^ 2 * (∫⁻ x in Ioc m N, g x * ‖deriv f x‖ₑ ∂μ) ^ 2 := by ring
    _ ≤ 4 * c ^ 2 * (A * B) := by gcongr
    _ = A * (4 * c ^ 2 * B) := by ring

/-- The reflected form of `setLIntegral_sub_sq_le_of_measure_Ici_le`, for the lower tail. -/
theorem setLIntegral_sub_sq_le_of_measure_Iic_le [IsFiniteMeasure μ] (hI : I.OrdConnected)
    (hm : m ∈ I) (hq : Measurable q) (hμ : volume.withDensity q ≤ μ) (hc : c ≠ ∞)
    (htail : ∀ s ∈ I, s < m → μ (Iic s) ≤ c * q s) (hf : ContinuousOn f I)
    (hd : ∀ s ∈ I, s < m → DifferentiableAt ℝ f s) :
    ∫⁻ x in I ∩ Iio m, ‖f x - f m‖ₑ ^ 2 ∂μ ≤
      4 * c ^ 2 * ∫⁻ x in I ∩ Iio m, ‖deriv f x‖ₑ ^ 2 ∂μ := by
  have hneg : MeasurableEmbedding (Neg.neg : ℝ → ℝ) := (MeasurableEquiv.neg ℝ).measurableEmbedding
  have hpre : Neg.neg ⁻¹' (Neg.neg ⁻¹' I ∩ Ioi (-m)) = I ∩ Iio m := by ext x; simp
  have hset (F : ℝ → ℝ≥0∞) : ∫⁻ x in Neg.neg ⁻¹' I ∩ Ioi (-m), F x ∂μ.map Neg.neg =
      ∫⁻ x in I ∩ Iio m, F (-x) ∂μ := by
    rw [hneg.restrict_map, hneg.lintegral_map, hpre]
  have hdens : volume.withDensity (fun x => q (-x)) ≤ μ.map Neg.neg := by
    refine Measure.le_iff.2 fun s hs => ?_
    rw [withDensity_apply _ hs, Measure.map_apply measurable_neg hs]
    refine le_trans (le_of_eq ?_) (hμ _)
    rw [withDensity_apply _ (measurable_neg hs),
      ← (Measure.measurePreserving_neg volume).setLIntegral_comp_preimage_emb hneg]
    simp
  have h := setLIntegral_sub_sq_le_of_measure_Ici_le (μ := μ.map Neg.neg) (I := Neg.neg ⁻¹' I)
    (m := -m) (f := fun x => f (-x)) (q := fun x => q (-x)) (c := c)
    ⟨fun x hx y hy z hz => hI.out hy hx ⟨neg_le_neg hz.2, neg_le_neg hz.1⟩⟩ (by simpa using hm)
    (hq.comp measurable_neg) hdens hc
    (fun s hs hms => by
      have hpreI : Neg.neg ⁻¹' Ici s = Iic (-s) := by ext x; simp
      rw [Measure.map_apply measurable_neg measurableSet_Ici, hpreI]
      exact htail (-s) hs (neg_lt.1 hms))
    (hf.comp continuousOn_neg fun _ hx => hx)
    fun s hs hms => (hd (-s) hs (neg_lt.1 hms)).comp s differentiableAt_id.neg
  simpa only [hset, deriv_comp_neg, eNorm_neg, neg_neg] using h

/-- **A Poincaré inequality from a lower bound on the hazard rate.** Let the law `μ` live on the
interval `I` and have a density of at least `q`. Suppose that there is a point `m` of `I` with
`μ [s, ∞) ≤ c q(s)` for all `s > m` in `I`, and `μ (-∞, s] ≤ c q(s)` for all `s < m` in `I`. Then
`Var f ≤ 4 c² 𝔼 f' ^ 2` for every function `f` that is continuous on `I` and differentiable at all
points of `I` other than `m`. -/
theorem evariance_le_lintegral_deriv_sq_of_tail_le [IsProbabilityMeasure μ] (hI : I.OrdConnected)
    (hμI : ∀ᵐ x ∂μ, x ∈ I) (hm : m ∈ I) (hq : Measurable q) (hμ : volume.withDensity q ≤ μ)
    (hc : c ≠ ∞) (hIci : ∀ s ∈ I, m < s → μ (Ici s) ≤ c * q s)
    (hIic : ∀ s ∈ I, s < m → μ (Iic s) ≤ c * q s) (hf : ContinuousOn f I)
    (hd : ∀ s ∈ I, s ≠ m → DifferentiableAt ℝ f s) :
    evariance f μ ≤ 4 * c ^ 2 * ∫⁻ x, ‖deriv f x‖ₑ ^ 2 ∂μ := by
  have hIm : MeasurableSet I := hI.measurableSet
  have hrestr : μ.restrict I = μ := Measure.restrict_eq_self_of_ae_mem hμI
  have hdisj : Disjoint (I ∩ Ioi m) (I ∩ Iio m) :=
    disjoint_left.2 fun x hx hx' => lt_asymm hx.2 hx'.2
  have hfm : AEStronglyMeasurable f μ := hrestr ▸ hf.aestronglyMeasurable hIm
  have hsplit : ∫⁻ x, ‖f x - f m‖ₑ ^ 2 ∂μ =
      ∫⁻ x in I ∩ Ioi m, ‖f x - f m‖ₑ ^ 2 ∂μ + ∫⁻ x in I ∩ Iio m, ‖f x - f m‖ₑ ^ 2 ∂μ := by
    rw [← lintegral_union (hIm.inter measurableSet_Iio) hdisj]
    refine (setLIntegral_eq_lintegral_of_ae_compl_eq_zero ?_).symm
    filter_upwards [hμI] with x hx hxm
    have : x = m := by
      by_contra h
      exact hxm ((lt_or_gt_of_ne h).elim (fun h => .inr ⟨hx, h⟩) fun h => .inl ⟨hx, h⟩)
    simp [this]
  calc evariance f μ ≤ ∫⁻ x, ‖f x - f m‖ₑ ^ 2 ∂μ := evariance_le_lintegral_eNorm_sub_sq hfm _
    _ ≤ 4 * c ^ 2 * ∫⁻ x in I ∩ Ioi m, ‖deriv f x‖ₑ ^ 2 ∂μ +
          4 * c ^ 2 * ∫⁻ x in I ∩ Iio m, ‖deriv f x‖ₑ ^ 2 ∂μ := by
        rw [hsplit]
        exact add_le_add
          (setLIntegral_sub_sq_le_of_measure_Ici_le hI hm hq hμ hc hIci hf
            fun s hs h => hd s hs h.ne')
          (setLIntegral_sub_sq_le_of_measure_Iic_le hI hm hq hμ hc hIic hf
            fun s hs h => hd s hs h.ne)
    _ = 4 * c ^ 2 * ∫⁻ x in I ∩ Ioi m ∪ I ∩ Iio m, ‖deriv f x‖ₑ ^ 2 ∂μ := by
        rw [lintegral_union (hIm.inter measurableSet_Iio) hdisj, mul_add]
    _ ≤ _ := by
        gcongr
        exact Measure.restrict_le_self

end ProbabilityTheory
