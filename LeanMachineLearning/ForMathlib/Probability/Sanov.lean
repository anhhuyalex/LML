/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.MeasureTheory.Measure.Tight
public import TauCeti.Probability.LargeDeviations.Weak
public import TauCeti.Probability.Process.EmpiricalMeasure
import TauCeti.InformationTheory.KullbackLeibler.Variational
import TauCeti.MeasureTheory.Constructions.Pi
public import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Borel
public import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Separable
import LeanMachineLearning.ForMathlib.Probability.Concentration.ProductChernoff
import LeanMachineLearning.ForMathlib.Probability.LargeDeviationsRandomMeasure
import LeanMachineLearning.ForMathlib.Probability.SanovLowerBound
import LeanMachineLearning.ForMathlib.Probability.SanovUpperBound
import Mathlib.Probability.Moments.Variance

/-!
# Sanov's theorem

The empirical measure of `n` independent samples of a tight probability measure `μ` on a separable
metrizable space satisfies the large deviation principle in the topology of weak convergence, with
the speed `n` and the good rate function `ν ↦ D(ν ‖ μ)`. Every probability measure on a Polish space
is tight.

The bounds for open and for compact sets are in `SanovLowerBound.lean` and `SanovUpperBound.lean`.
The step from compact to closed sets is exponential tightness. A tight measure integrates `exp V`
for some `V` with relatively compact sublevel sets, so by the exponential Chebyshev inequality the
empirical mean of `V` is large only with exponentially small probability.

## Main results

* `MeasureTheory.IsTightMeasureSet.exists_measurable_integrable_exp`: the function `V`.
* `ProbabilityTheory.isExponentiallyTight_map_empiricalMeasure`: exponential tightness.
* `ProbabilityTheory.hasLDP_map_empiricalMeasure`: Sanov's theorem.
* `ProbabilityTheory.isGoodRateFunction_klDiv`: the relative entropy is a good rate function.

## References

* R. van Handel, *Probability in High Dimension*, Theorem 4.32 and Problem 4.12.
-/

open Filter InformationTheory MeasureTheory Set TauCeti.Probability
open scoped ENNReal NNReal Topology

public section

namespace MeasureTheory

variable {X : Type*} [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [OpensMeasurableSpace X]

/-- A tight finite measure has a finite exponential moment of some function with relatively compact
sublevel sets. The function may take the value `∞` on a null set. -/
theorem IsTightMeasureSet.exists_measurable_integrable_exp {μ : Measure X} [IsFiniteMeasure μ]
    (h : IsTightMeasureSet {μ}) : ∃ V : X → ℝ≥0∞, Measurable V ∧
      (∀ r : ℝ≥0, ∃ K, IsCompact K ∧ {x | V x ≤ r} ⊆ K) ∧ (∀ᵐ x ∂μ, V x ≠ ∞) ∧
        Integrable (fun x => Real.exp (V x).toReal) μ := by
  obtain ⟨δ, hδ, hδsum⟩ := ENNReal.exists_pos_sum_of_countable (ε := 1) one_ne_zero ℕ
  have hK (m : ℕ) : ∃ K, IsCompact K ∧ μ Kᶜ ≤ δ m / ENNReal.ofReal (Real.exp m) := by
    simpa using isTightMeasureSet_iff_exists_isCompact_measure_compl_le.1 h _
      (ENNReal.div_pos (ENNReal.coe_ne_zero.2 (hδ m).ne') ENNReal.ofReal_ne_top)
  choose K hK hμK using hK
  have hKm (m : ℕ) : MeasurableSet (K m)ᶜ := (hK m).measurableSet.compl
  let W (x : X) : ℝ≥0∞ := 1 + ∑' m, (K m)ᶜ.indicator (fun _ => ENNReal.ofReal (Real.exp m)) x
  have hW : Measurable W := by
    exact measurable_const.add (.tsum (f := fun m : ℕ =>
      (K m)ᶜ.indicator fun _ => ENNReal.ofReal (Real.exp m)) fun m =>
        measurable_const.indicator (hKm m))
  have hWint : ∫⁻ x, W x ∂μ ≠ ∞ := by
    rw [lintegral_add_left measurable_const,
      lintegral_tsum fun m => (measurable_const.indicator (hKm m)).aemeasurable]
    refine ENNReal.add_ne_top.2 ⟨by simp, ne_top_of_le_ne_top hδsum.ne_top ?_⟩
    refine tsum_le_tsum fun m => ?_
    rw [lintegral_indicator_const (hKm m)]
    exact (mul_le_mul_right (hμK m) _).trans ENNReal.mul_div_le
  have hWtop : ∀ᵐ x ∂μ, W x ≠ ∞ := (ae_lt_top hW hWint).mono fun _ => ne_of_lt
  let V (x : X) : ℝ≥0∞ := ⨆ m : ℕ, (K m)ᶜ.indicator (fun _ => (m : ℝ≥0∞)) x
  have hV : Measurable V := .iSup fun m => measurable_const.indicator (hKm m)
  have hVW (x : X) (hx : W x ≠ ∞) : V x ≤ ENNReal.ofReal (Real.log (W x).toReal) := by
    refine iSup_le fun m => ?_
    by_cases hm : x ∈ (K m)ᶜ
    · have hle : ENNReal.ofReal (Real.exp m) ≤ W x := by
        refine le_trans ?_ le_add_self
        simpa [hm] using le_tsum
          (fun m : ℕ => (K m)ᶜ.indicator (fun _ => ENNReal.ofReal (Real.exp m)) x) m
      have hle' := (ENNReal.ofReal_le_iff_le_toReal hx).1 hle
      rw [indicator_of_mem hm, ← ENNReal.ofReal_natCast]
      exact ENNReal.ofReal_le_ofReal
        ((Real.le_log_iff_exp_le ((Real.exp_pos _).trans_le hle')).2 hle')
    · simp [indicator_of_notMem hm]
  refine ⟨V, hV, fun r => ?_, hWtop.mono fun x hx =>
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hVW x hx), ?_⟩
  · obtain ⟨m, hm⟩ := exists_nat_gt r
    refine ⟨K m, hK m, fun x hx => by_contra fun hxm => ?_⟩
    have h1 : (m : ℝ≥0∞) ≤ V x := by
      simpa [indicator_of_mem (mem_compl hxm)] using
        le_iSup (fun m : ℕ => (K m)ᶜ.indicator (fun _ => (m : ℝ≥0∞)) x) m
    exact absurd (h1.trans hx) (not_le.2 (by exact_mod_cast hm))
  · refine (integrable_toReal_of_lintegral_ne_top hW.aemeasurable hWint).mono'
      hV.ennreal_toReal.exp.aestronglyMeasurable (hWtop.mono fun x hx => ?_)
    have h1 : 1 ≤ (W x).toReal := by
      simpa using (ENNReal.toReal_le_toReal ENNReal.one_ne_top hx).2 le_self_add
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.le_log_iff_exp_le (one_pos.trans_le h1)]
    exact ENNReal.toReal_le_of_le_ofReal (Real.log_nonneg h1) (hVW x hx)

end MeasureTheory

namespace ProbabilityTheory

section Chernoff

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

/-- The exponential Chebyshev inequality for the empirical mean of a nonnegative function. -/
theorem pi_lt_lintegral_empiricalMeasure_le {V : X → ℝ≥0∞} (hV : Measurable V)
    (hVtop : ∀ᵐ x ∂μ, V x ≠ ∞) (hint : Integrable (fun x => Real.exp (V x).toReal) μ) (r : ℝ≥0)
    {ι : Type*} [Fintype ι] [Nonempty ι] :
    Measure.pi (fun _ : ι => μ) {x | r < ∫⁻ y, V y ∂(empiricalMeasureOfFintype x : Measure X)} ≤
      ENNReal.ofReal
        (Real.exp (-(Fintype.card ι * (r - Real.log (∫ x, Real.exp (V x).toReal ∂μ))))) := by
  have hpos := integral_exp_pos hint
  have hcard : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 Fintype.card_pos
  have h := measureReal_le_sum_le_exp_neg_mul_pow (μ := fun _ : ι => μ)
    (f := fun _ x => (V x).toReal) (I := Finset.univ) (fun _ _ => hint) (fun _ _ => le_rfl)
    (Fintype.card ι * r)
  rw [Finset.card_univ, ← Real.exp_log (pow_pos hpos _), Real.log_pow, ← Real.exp_add] at h
  refine (measure_mono_ae ?_).trans (((ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _)
    (Real.exp_pos _).le).2 h).trans_eq (by congr 2; ring))
  filter_upwards [Measure.ae_pi_of_ae fun _ : ι => hVtop] with x hx hr
  have hr' : (r : ℝ≥0∞) < ∫⁻ y, V y ∂(empiricalMeasureOfFintype x : Measure X) := hr
  have hsum : ∑ i, V (x i) ≠ ∞ := ENNReal.sum_ne_top.2 fun i _ => hx i
  rw [lintegral_empiricalMeasureOfFintype hV, mul_comm, ← div_eq_mul_inv,
    ENNReal.lt_div_iff_mul_lt (by simp) (by simp)] at hr'
  have h2 := (ENNReal.toReal_lt_toReal (by finiteness) hsum).2 hr'
  rw [ENNReal.toReal_sum fun i _ => hx i] at h2
  change (Fintype.card ι * r : ℝ) ≤ ∑ i, (V (x i)).toReal
  simpa [mul_comm] using h2.le

end Chernoff

/-- **Exponential tightness in Sanov's theorem:** the laws of the empirical measures of independent
samples of a tight probability measure on a Hausdorff space are exponentially tight. -/
theorem isExponentiallyTight_map_empiricalMeasure {X : Type*} [TopologicalSpace X] [T2Space X]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    (h : IsTightMeasureSet {μ}) :
    IsExponentiallyTight atTop (fun n : ℕ => (n + 1 : ℝ≥0)⁻¹) fun n =>
      (Measure.pi fun _ : Fin (n + 1) => μ).map empiricalMeasureOfFintype := by
  obtain ⟨V, hV, hK, hVtop, hint⟩ := h.exists_measurable_integrable_exp
  set c := Real.log (∫ x, Real.exp (V x).toReal ∂μ) with hc
  refine isExponentiallyTight_of_lintegral hV hK fun L => ⟨(L + c).toNNReal, ?_⟩
  refine limsup_le_of_le (by isBoundedDefault) (.of_forall fun n => ?_)
  have hs : MeasurableSet {ν : ProbabilityMeasure X |
      ((L + c).toNNReal : ℝ≥0∞) < ∫⁻ x, V x ∂(ν : Measure X)} :=
    measurableSet_lt measurable_const
      ((Measure.measurable_lintegral hV).comp measurable_subtypeVal)
  rw [Measure.map_apply measurable_empiricalMeasureOfFintype hs]
  refine (mul_le_mul_of_nonneg_left (ENNReal.log_le_log
    (pi_lt_lintegral_empiricalMeasure_le hV hVtop hint _)) (EReal.coe_nonneg.2
      NNReal.zero_le_coe)).trans ?_
  rw [ENNReal.log_ofReal_of_pos (Real.exp_pos _), Real.log_exp, Fintype.card_fin, ← hc]
  have hn : (0 : ℝ) < n + 1 := by positivity
  refine EReal.coe_le_coe_iff.2 ?_
  push_cast
  rw [mul_neg, inv_mul_cancel_left₀ hn.ne']
  linarith [Real.le_coe_toNNReal (L + c)]

variable {X : Type*} [TopologicalSpace X] [TopologicalSpace.MetrizableSpace X]
  [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] {μ : Measure X}
  [IsProbabilityMeasure μ] [OpensMeasurableSpace (ProbabilityMeasure X)]

/-- The large deviation principle on compact and open sets, without tightness. -/
theorem hasWeakLDP_map_empiricalMeasure (μ : Measure X) [IsProbabilityMeasure μ] :
    HasWeakLDP atTop (fun n : ℕ => (n + 1 : ℝ≥0)⁻¹)
      (fun n => (Measure.pi fun _ : Fin (n + 1) => μ).map empiricalMeasureOfFintype)
      fun ν => klDiv (ν : Measure X) μ where
  lowerSemicontinuous := TauCeti.lowerSemicontinuous_klDiv_probabilityMeasure.comp
    (continuous_id.prodMk (continuous_const (y := ⟨μ, inferInstance⟩)))
  lower_bound G hG := by
    refine (neg_iInf_klDiv_le_liminf_log_pi_empiricalMeasure hG).trans_eq ?_
    simp [Measure.map_apply measurable_empiricalMeasureOfFintype hG.measurableSet]
    rfl
  upper_bound C hC := by
    refine Eq.trans_le ?_ (limsup_log_pi_empiricalMeasure_le_neg_iInf_klDiv hC)
    simp [Measure.map_apply measurable_empiricalMeasureOfFintype hC.measurableSet]
    rfl

private lemma tendsto_inv_natCast_add_one_nnreal :
    Tendsto (fun n : ℕ => (n + 1 : ℝ≥0)⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add_nonneg fun _ => zero_le_one)

/-- **Sanov's theorem** for a tight probability measure: the empirical measure of independent
samples satisfies the large deviation principle in the topology of weak convergence, with the rate
function `ν ↦ D(ν ‖ μ)`. -/
theorem hasLDP_map_empiricalMeasure (h : IsTightMeasureSet {μ}) :
    HasLDP atTop (fun n : ℕ => (n + 1 : ℝ≥0)⁻¹)
      (fun n => (Measure.pi fun _ : Fin (n + 1) => μ).map empiricalMeasureOfFintype)
      fun ν => klDiv (ν : Measure X) μ :=
  (hasWeakLDP_map_empiricalMeasure μ).hasLDP (isExponentiallyTight_map_empiricalMeasure h)
    tendsto_inv_natCast_add_one_nnreal

/-- The relative entropy with respect to a tight probability measure is a good rate function. -/
theorem isGoodRateFunction_klDiv (h : IsTightMeasureSet {μ}) :
    IsGoodRateFunction fun ν : ProbabilityMeasure X => klDiv (ν : Measure X) μ :=
  (hasWeakLDP_map_empiricalMeasure μ).isGoodRateFunction
    (isExponentiallyTight_map_empiricalMeasure h)

end ProbabilityTheory

end
