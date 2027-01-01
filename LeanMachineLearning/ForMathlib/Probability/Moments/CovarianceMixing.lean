/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Probability.Moments.Covariance
public import TauCeti.Probability.Quantile
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.HalfLineFolding
import Mathlib.MeasureTheory.Function.L2Space
import TauCeti.Probability.Moments.Covariance.Basic
import TauCeti.Probability.Moments.Covariance.Hoeffding

/-!
# Rio's covariance inequality

Let `X` and `Y` be random variables such that `|P (X ≤ x, Y ≤ y) - P (X ≤ x) P (Y ≤ y)| ≤ α` for all
`x` and `y`. Rio's inequality bounds their covariance by the integral of the product of the quantile
functions of `|X|` and `|Y|` over the levels of order `α` at the upper end.

Hoeffding's identity writes the covariance as the integral over the plane of the covariances of the
indicators of `X ≤ x` and `Y ≤ y`. Folded onto the positive quadrant, the integrand at `(u, v)` is
at most `2 min (2 α) (P (|X| ≥ u)) (P (|Y| ≥ v))`, and the integral of this minimum is computed in
layers.

Only half-lines enter the hypothesis, so it is weaker than a bound for the strong mixing
coefficient, which is the supremum over all Borel sets.

## Main results

* `ProbabilityTheory.abs_covariance_le_two_mul_integral_quantile`: Rio's inequality.
* `ProbabilityTheory.abs_covariance_le_integral_quantile_of_nonneg`: the form for nonnegative
  variables.
* `ProbabilityTheory.ofReal_abs_covariance_le_two_mul_lintegral_quantile`,
  `ProbabilityTheory.ofReal_abs_covariance_le_lintegral_quantile_of_nonneg`: the same bounds for
  integrable variables with an integrable product.

## References

* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities*, Oxford University Press
  (2013), Exercise 8.6.
* E. Rio, *Covariance inequalities for strongly mixing processes*, Ann. Inst. H. Poincaré Probab.
  Statist. 29 (1993), 587--597.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace ProbabilityTheory

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X Y : Ω → ℝ}

/-- Folding an integral over the plane onto the positive quadrant. -/
private theorem enorm_integral_prod_le {D : ℝ × ℝ → ℝ} (hD : Integrable D) :
    ‖∫ p, D p‖ₑ ≤ ∫⁻ x in Ioi (0 : ℝ), ∫⁻ y in Ioi (0 : ℝ),
      ‖D (x, y) + D (x, -y) + (D (-x, y) + D (-x, -y))‖ₑ := by
  rw [Measure.volume_eq_prod] at hD ⊢
  rw [integral_prod D hD,
    integral_eq_setIntegral_Ioi_add_neg (measure_singleton 0) hD.integral_prod_left]
  refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono_ae (ae_restrict_of_ae ?_))
  have h1 : ∀ᵐ x : ℝ, Integrable fun y ↦ D (x, y) := hD.prod_right_ae
  filter_upwards [h1, (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving.ae
    h1] with x hx hx'
  rw [integral_eq_setIntegral_Ioi_add_neg (measure_singleton 0) hx,
    integral_eq_setIntegral_Ioi_add_neg (measure_singleton 0) hx', ← integral_add]
  · exact eNorm_integral_le_lintegral_eNorm _
  · exact (hx.add hx.comp_neg).integrableOn
  · exact (hx'.add hx'.comp_neg).integrableOn

/-- The length of the part of `(0, a)` below `b`. -/
private theorem volume_Iio_inter_Ioo_zero (a b : ℝ) :
    volume (Iio b ∩ Ioo 0 a) = ENNReal.ofReal (min a b) := by
  have h : Iio b ∩ Ioo 0 a = Ioo 0 (min a b) := by
    ext t
    simp only [mem_inter_iff, mem_Iio, mem_Ioo, lt_min_iff]
    tauto
  rw [h, Real.volume_Ioo, sub_zero]

/-- The minimum of `a` and two tail functions, integrated over the positive quadrant, is at most the
integral over the levels `t < a` of the product of the quantiles at the level `1 - t`. -/
private theorem lintegral_min_measureReal_le (μ ν : Measure ℝ) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (a : ℝ) :
    ∫⁻ u in Ioi (0 : ℝ), ∫⁻ v in Ioi (0 : ℝ),
        ENNReal.ofReal (min a (min (μ.real (Ici u)) (ν.real (Ici v)))) ≤
      ∫⁻ t in Ioo 0 a, ENNReal.ofReal (μ.quantile (1 - t)) *
        ENNReal.ofReal (ν.quantile (1 - t)) := by
  have hanti (ρ : Measure ℝ) [IsProbabilityMeasure ρ] : Measurable fun u ↦ ρ.real (Ici u) :=
    Antitone.measurable fun u v huv ↦ measureReal_mono (Ici_subset_Ici.2 huv)
  let I (ρ : Measure ℝ) (t u : ℝ) : ℝ≥0∞ := {p : ℝ × ℝ | p.1 < ρ.real (Ici p.2)}.indicator 1 (t, u)
  have hI (ρ : Measure ℝ) [IsProbabilityMeasure ρ] : Measurable fun p : ℝ × ℝ ↦ I ρ p.1 p.2 :=
    measurable_one.indicator (measurableSet_lt measurable_fst ((hanti ρ).comp measurable_snd))
  have hQ (ρ : Measure ℝ) [IsProbabilityMeasure ρ] {t : ℝ} (ht : 0 < t) :
      ∫⁻ u in Ioi (0 : ℝ), I ρ t u ≤ ENNReal.ofReal (ρ.quantile (1 - t)) := by
    have h1 : ∀ u ∈ Ioi (0 : ℝ), I ρ t u ≤ (Ioc 0 (ρ.quantile (1 - t))).indicator 1 u := by
      intro u hu
      refine indicator_apply_le' (fun hut ↦ ?_) fun _ ↦ zero_le
      have hut : t < ρ.real (Ici u) := hut
      suffices hle : u ≤ ρ.quantile (1 - t) by rw [indicator_of_mem (mem_Ioc.2 ⟨hu, hle⟩)]; rfl
      by_contra! hlt
      have h2 := (not_congr (Measure.lt_quantile_one_sub_iff ρ (x := ρ.quantile (1 - t)) ht
        (hut.trans_le measureReal_le_one))).1 (lt_irrefl _)
      exact h2 (hut.trans_le (measureReal_mono (Ici_subset_Ioi.2 hlt)))
    refine (setLIntegral_mono' measurableSet_Ioi h1).trans
      ((setLIntegral_le_lintegral _ _).trans ?_)
    rw [lintegral_indicator_one measurableSet_Ioc, Real.volume_Ioc, sub_zero]
  have hmin (u v : ℝ) : ENNReal.ofReal (min a (min (μ.real (Ici u)) (ν.real (Ici v)))) =
      ∫⁻ t in Ioo 0 a, I μ t u * I ν t v := by
    have h1 (t : ℝ) : I μ t u * I ν t v =
        (Iio (min (μ.real (Ici u)) (ν.real (Ici v)))).indicator 1 t := by
      simp only [I, indicator_apply, mem_ofPred_eq, mem_Iio, lt_min_iff, Pi.one_apply]
      split_ifs <;> simp_all
    simp only [h1]
    rw [lintegral_indicator_one measurableSet_Iio, Measure.restrict_apply measurableSet_Iio,
      volume_Iio_inter_Ioo_zero]
  have hmeas2 : Measurable fun p : (ℝ × ℝ) × ℝ ↦ I μ p.2 p.1.1 * I ν p.2 p.1.2 :=
    ((hI μ).comp (measurable_snd.prodMk (measurable_fst.comp measurable_fst))).mul
      ((hI ν).comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst)))
  have hone (ρ : Measure ℝ) [IsProbabilityMeasure ρ] (t : ℝ) : Measurable (I ρ t) :=
    (hI ρ).comp measurable_prodMk_left
  calc _ = ∫⁻ u in Ioi (0 : ℝ), ∫⁻ t in Ioo 0 a, I μ t u * ∫⁻ v in Ioi (0 : ℝ), I ν t v := by
        refine lintegral_congr fun u ↦ ?_
        simp only [hmin]
        rw [lintegral_lintegral_swap]
        · exact lintegral_congr fun t ↦ lintegral_const_mul _ (hone ν t)
        · exact (hmeas2.comp (measurable_const.prodMk measurable_fst |>.prodMk
            measurable_snd)).aemeasurable
    _ = ∫⁻ t in Ioo 0 a, (∫⁻ u in Ioi (0 : ℝ), I μ t u) * ∫⁻ v in Ioi (0 : ℝ), I ν t v := by
        rw [lintegral_lintegral_swap]
        · exact lintegral_congr fun t ↦ lintegral_mul_const _ (hone μ t)
        · refine Measurable.aemeasurable (((hI μ).comp measurable_swap).mul ?_)
          exact ((hI ν).lintegral_prod_right').comp measurable_snd
    _ ≤ _ := setLIntegral_mono' measurableSet_Ioo fun t ht ↦
        mul_le_mul' (hQ μ ht.1) (hQ ν ht.1)

omit [IsProbabilityMeasure P] in
/-- Indicators are square integrable under a finite measure. -/
private theorem memLp_two_indicator_one [IsFiniteMeasure P] {A : Set Ω}
    (hA : NullMeasurableSet A P) : MemLp (A.indicator (1 : Ω → ℝ)) 2 P := by
  refine .of_bound ((aemeasurable_const (b := (1 : ℝ))).indicator₀ hA).aestronglyMeasurable 1
    (.of_forall fun ω ↦ ?_)
  by_cases h : ω ∈ A <;> simp [h]

/-- The covariance of two sums of two indicators has four terms. -/
private theorem covariance_indicator_add_indicator_add {A A' B B' : Set Ω}
    (hA : NullMeasurableSet A P) (hA' : NullMeasurableSet A' P) (hB : NullMeasurableSet B P)
    (hB' : NullMeasurableSet B' P) :
    cov[A.indicator 1 + A'.indicator 1, B.indicator 1 + B'.indicator 1; P] =
      cov[A.indicator 1, B.indicator 1; P] + cov[A.indicator 1, B'.indicator 1; P] +
        (cov[A'.indicator 1, B.indicator 1; P] + cov[A'.indicator 1, B'.indicator 1; P]) := by
  have hA2 := memLp_two_indicator_one hA
  have hA2' := memLp_two_indicator_one hA'
  have hB2 := memLp_two_indicator_one hB
  have hB2' := memLp_two_indicator_one hB'
  rw [covariance_add_left hA2 hA2' (hB2.add hB2'), covariance_add_right hA2 hB2 hB2',
    covariance_add_right hA2' hB2 hB2']

/-- The covariance of `U` and `W` is at most `c` times the mean distance of `U` from any number `a`,
if the distance of `W` from its mean is at most `c`. -/
theorem abs_covariance_le_mul_integral {U W : Ω → ℝ} {a c : ℝ} (hU : MemLp U 2 P)
    (hW : MemLp W 2 P) (hc : ∀ᵐ ω ∂P, |W ω - ∫ x, W x ∂P| ≤ c) :
    |cov[U, W; P]| ≤ c * ∫ ω, |U ω - a| ∂P := by
  have hU1 := hU.integrable one_le_two
  have hW1 := hW.integrable one_le_two
  have hUa : MemLp (fun ω ↦ U ω - a) 2 P := hU.sub (memLp_const a)
  have h1 : cov[U, W; P] = ∫ ω, (U ω - a) * (W ω - ∫ x, W x ∂P) ∂P := by
    have h2 : Integrable (fun ω ↦ (U ω - a) * W ω) P := hUa.integrable_mul hW
    have h3 : cov[fun ω ↦ U ω - a, W; P] = cov[U, W; P] := covariance_sub_const_left hU1 a
    rw [← h3, covariance_eq_sub hUa hW]
    simp only [mul_sub]
    rw [integral_sub h2 ((hUa.integrable one_le_two).mul_const _), integral_mul_const]
    rfl
  rw [h1, ← integral_const_mul]
  refine (abs_integral_le_integral_abs).trans (integral_mono_of_nonneg (.of_forall fun _ ↦
    abs_nonneg _) ((hU1.sub (integrable_const a)).abs.const_mul c) ?_)
  filter_upwards [hc] with ω hω
  rw [abs_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right hω (abs_nonneg _)

/-- Hoeffding's identity, folded onto the positive quadrant, together with a bound for the
covariances of the folded indicators. -/
private theorem ofReal_abs_covariance_le (hX : Integrable X P) (hY : Integrable Y P)
    (hXY : Integrable (X * Y) P) {K a : ℝ} (hK : 0 ≤ K)
    (h : ∀ u > 0, ∀ v > 0,
      |cov[{ω | X ω ≤ u}.indicator 1 + {ω | X ω ≤ -u}.indicator 1,
        {ω | Y ω ≤ v}.indicator 1 + {ω | Y ω ≤ -v}.indicator 1; P]| ≤
        K * min a (min (P.real {ω | u ≤ |X ω|}) (P.real {ω | v ≤ |Y ω|}))) :
    ENNReal.ofReal |cov[X, Y; P]| ≤ ENNReal.ofReal K *
      ∫⁻ t in Ioo 0 a, ENNReal.ofReal ((P.map fun ω ↦ |X ω|).quantile (1 - t)) *
        ENNReal.ofReal ((P.map fun ω ↦ |Y ω|).quantile (1 - t)) := by
  have hmX : AEMeasurable (fun ω ↦ |X ω|) P := hX.abs.aemeasurable
  have hmY : AEMeasurable (fun ω ↦ |Y ω|) P := hY.abs.aemeasurable
  obtain ⟨hD, hcov⟩ := TauCeti.hoeffding_covariance hX hY hXY
  refine le_trans ?_ (mul_le_mul_right (lintegral_min_measureReal_le (P.map fun ω ↦ |X ω|)
    (P.map fun ω ↦ |Y ω|) a) _)
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← Real.eNorm_eq_ofReal_abs, hcov]
  refine (enorm_integral_prod_le hD).trans (setLIntegral_mono' measurableSet_Ioi fun u hu ↦ ?_)
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_mono' measurableSet_Ioi fun v hv ↦ ?_
  have hsX (x : ℝ) : NullMeasurableSet {ω | X ω ≤ x} P :=
    nullMeasurableSet_le hX.aemeasurable aemeasurable_const
  have hsY (y : ℝ) : NullMeasurableSet {ω | Y ω ≤ y} P :=
    nullMeasurableSet_le hY.aemeasurable aemeasurable_const
  have h1 (x y : ℝ) := TauCeti.covariance_indicator_one (hsX x) (hsY y)
  have h2 := h u hu v hv
  rw [covariance_indicator_add_indicator_add (hsX _) (hsX _) (hsY _) (hsY _)] at h2
  rw [h1, h1, h1, h1] at h2
  rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_mul hK,
    map_measureReal_apply_of_aemeasurable hmX measurableSet_Ici,
    map_measureReal_apply_of_aemeasurable hmY measurableSet_Ici]
  exact ENNReal.ofReal_le_ofReal h2

omit [MeasurableSpace Ω] in
/-- An indicator has values in `[0, 1]`. -/
private theorem indicator_one_mem_Icc (A : Set Ω) (ω : Ω) :
    A.indicator (1 : Ω → ℝ) ω ∈ Icc 0 1 := by
  by_cases h : ω ∈ A <;> simp [h]

/-- If `U` is `1` outside `C` and within `1` of it on `C`, and `W` has values in `[0, c]`, then the
covariance is at most `c * P C`. -/
private theorem abs_covariance_le_mul_measureReal {U W : Ω → ℝ} {c : ℝ} {C : Set Ω}
    (hU : MemLp U 2 P) (hW : MemLp W 2 P) (hC : NullMeasurableSet C P)
    (hUC : ∀ ω, |U ω - 1| ≤ C.indicator 1 ω) (hWc : ∀ ω, W ω ∈ Icc 0 c) :
    |cov[U, W; P]| ≤ c * P.real C := by
  have hm0 : 0 ≤ ∫ ω, W ω ∂P := integral_nonneg fun ω ↦ (hWc ω).1
  have hmc : ∫ ω, W ω ∂P ≤ c := by
    simpa using integral_mono (hW.integrable one_le_two) (integrable_const c) fun ω ↦ (hWc ω).2
  refine (abs_covariance_le_mul_integral (a := 1) hU hW (.of_forall fun ω ↦ ?_)).trans
    (mul_le_mul_of_nonneg_left ?_ (hm0.trans hmc))
  · rw [abs_le]
    constructor <;> linarith [(hWc ω).1, (hWc ω).2]
  · have h1 : ∫ ω, C.indicator (1 : Ω → ℝ) ω ∂P = P.real C := by
      rw [integral_indicator₀ hC]
      simp
    rw [← h1]
    exact integral_mono ((hU.sub (memLp_const 1)).integrable one_le_two).abs
      ((memLp_two_indicator_one hC).integrable one_le_two) hUC

/-- The bound by the probability of a tail for the folded indicators. -/
private theorem abs_covariance_indicator_add_le {A A' B B' C : Set Ω} (hA : NullMeasurableSet A P)
    (hA' : NullMeasurableSet A' P) (hB : NullMeasurableSet B P) (hB' : NullMeasurableSet B' P)
    (hC : NullMeasurableSet C P) (hAC : Aᶜ ⊆ C) (hAC' : A' ⊆ C) (hAA : A' ⊆ A) :
    |cov[A.indicator 1 + A'.indicator 1, B.indicator 1 + B'.indicator 1; P]| ≤ 2 * P.real C := by
  refine abs_covariance_le_mul_measureReal
    ((memLp_two_indicator_one hA).add (memLp_two_indicator_one hA'))
    ((memLp_two_indicator_one hB).add (memLp_two_indicator_one hB')) hC (fun ω ↦ ?_) fun ω ↦ ?_
  · by_cases h1 : ω ∈ A <;> by_cases h2 : ω ∈ A'
    · simp [h1, h2, hAC' h2]
    · simp [h1, h2, indicator_nonneg]
    · exact absurd (hAA h2) h1
    · simp [h1, h2, hAC h1]
  · have h1 := indicator_one_mem_Icc B ω
    have h2 := indicator_one_mem_Icc B' ω
    exact ⟨add_nonneg h1.1 h2.1, (add_le_add h1.2 h2.2).trans_eq one_add_one_eq_two⟩

/-- **Rio's covariance inequality**, without second moments: let the joint distribution function of
`X` and `Y` differ from the product of the marginal ones by at most `α`. Then the covariance is at
most twice the integral over `t < 2 α` of the product of the quantiles of `|X|` and `|Y|` at the
level `1 - t`. The integral may be infinite. -/
theorem ofReal_abs_covariance_le_two_mul_lintegral_quantile (hX : Integrable X P)
    (hY : Integrable Y P) (hXY : Integrable (X * Y) P) {α : ℝ}
    (h : ∀ x y, |P.real {ω | X ω ≤ x ∧ Y ω ≤ y} -
      P.real {ω | X ω ≤ x} * P.real {ω | Y ω ≤ y}| ≤ α) :
    ENNReal.ofReal |cov[X, Y; P]| ≤
      2 * ∫⁻ t in Ioo 0 (2 * α), ENNReal.ofReal ((P.map fun ω ↦ |X ω|).quantile (1 - t)) *
        ENNReal.ofReal ((P.map fun ω ↦ |Y ω|).quantile (1 - t)) := by
  have hsX (x : ℝ) : NullMeasurableSet {ω | X ω ≤ x} P :=
    nullMeasurableSet_le hX.aemeasurable aemeasurable_const
  have hsY (y : ℝ) : NullMeasurableSet {ω | Y ω ≤ y} P :=
    nullMeasurableSet_le hY.aemeasurable aemeasurable_const
  have key := ofReal_abs_covariance_le hX hY hXY (K := 2) (a := 2 * α) zero_le_two
    fun u hu v hv ↦ ?_
  · simpa using key
  have hsub (Z : Ω → ℝ) {u : ℝ} (hu : 0 < u) : {ω | Z ω ≤ u}ᶜ ⊆ {ω | u ≤ |Z ω|} ∧
      {ω | Z ω ≤ -u} ⊆ {ω | u ≤ |Z ω|} ∧ {ω | Z ω ≤ -u} ⊆ {ω | Z ω ≤ u} := by
    refine ⟨fun ω hω ↦ ?_, fun ω hω ↦ ?_, fun ω hω ↦ ?_⟩ <;>
      simp only [mem_compl_iff, mem_ofPred_eq, not_le] at hω ⊢
    · exact hω.le.trans (le_abs_self _)
    · exact le_abs.2 (.inr (by linarith))
    · linarith
  rw [mul_min_of_nonneg _ _ zero_le_two, mul_min_of_nonneg _ _ zero_le_two]
  refine le_min ?_ (le_min ?_ ?_)
  · rw [covariance_indicator_add_indicator_add (hsX _) (hsX _) (hsY _) (hsY _)]
    have h1 (x y : ℝ) : |cov[{ω | X ω ≤ x}.indicator 1, {ω | Y ω ≤ y}.indicator 1; P]| ≤ α := by
      rw [TauCeti.covariance_indicator_one (hsX x) (hsY y)]
      exact h x y
    refine ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) (abs_add_le _ _))).trans ?_
    linarith [h1 u v, h1 u (-v), h1 (-u) v, h1 (-u) (-v)]
  · exact abs_covariance_indicator_add_le (hsX _) (hsX _) (hsY _) (hsY _)
      (nullMeasurableSet_le aemeasurable_const hX.abs.aemeasurable) (hsub X hu).1 (hsub X hu).2.1
      (hsub X hu).2.2
  · rw [covariance_comm]
    exact abs_covariance_indicator_add_le (hsY _) (hsY _) (hsX _) (hsX _)
      (nullMeasurableSet_le aemeasurable_const hY.abs.aemeasurable) (hsub Y hv).1 (hsub Y hv).2.1
      (hsub Y hv).2.2

/-- **Rio's covariance inequality for nonnegative variables**, without second moments. The integral
of the product of the quantiles extends over `t < α`, and there is no factor `2`. -/
theorem ofReal_abs_covariance_le_lintegral_quantile_of_nonneg (hX : Integrable X P)
    (hY : Integrable Y P) (hXY : Integrable (X * Y) P) (hX0 : 0 ≤ᵐ[P] X) (hY0 : 0 ≤ᵐ[P] Y) {α : ℝ}
    (h : ∀ x y, |P.real {ω | X ω ≤ x ∧ Y ω ≤ y} -
      P.real {ω | X ω ≤ x} * P.real {ω | Y ω ≤ y}| ≤ α) :
    ENNReal.ofReal |cov[X, Y; P]| ≤
      ∫⁻ t in Ioo 0 α, ENNReal.ofReal ((P.map X).quantile (1 - t)) *
        ENNReal.ofReal ((P.map Y).quantile (1 - t)) := by
  have hsX (x : ℝ) : NullMeasurableSet {ω | X ω ≤ x} P :=
    nullMeasurableSet_le hX.aemeasurable aemeasurable_const
  have hsY (y : ℝ) : NullMeasurableSet {ω | Y ω ≤ y} P :=
    nullMeasurableSet_le hY.aemeasurable aemeasurable_const
  have habs {Z : Ω → ℝ} (hZ : 0 ≤ᵐ[P] Z) : (fun ω ↦ |Z ω|) =ᵐ[P] Z :=
    hZ.mono fun ω hω ↦ abs_of_nonneg hω
  have hzero {Z : Ω → ℝ} (hZ : 0 ≤ᵐ[P] Z) {u : ℝ} (hu : 0 < u) :
      {ω | Z ω ≤ u}.indicator (1 : Ω → ℝ) + {ω | Z ω ≤ -u}.indicator 1 =ᵐ[P]
        {ω | Z ω ≤ u}.indicator 1 := by
    filter_upwards [hZ] with ω hω
    have h1 : ω ∉ {ω | Z ω ≤ -u} := fun h ↦ by
      have h2 : Z ω ≤ -u := h
      have h3 : 0 ≤ Z ω := hω
      linarith
    simp [h1]
  have hone {Z W : Ω → ℝ} (hZ : AEMeasurable Z P) (hW : AEMeasurable W P) (u v : ℝ) :
      |cov[{ω | Z ω ≤ u}.indicator 1, {ω | W ω ≤ v}.indicator 1; P]| ≤ P.real {ω | u ≤ |Z ω|} := by
    refine (abs_covariance_le_mul_measureReal (c := 1)
      (memLp_two_indicator_one (nullMeasurableSet_le hZ aemeasurable_const))
      (memLp_two_indicator_one (nullMeasurableSet_le hW aemeasurable_const))
      (nullMeasurableSet_le aemeasurable_const (by fun_prop)) (fun ω ↦ ?_)
      (indicator_one_mem_Icc _)).trans_eq (one_mul _)
    rcases le_or_gt (Z ω) u with h1 | h1
    · simp [h1, indicator_nonneg]
    · simp [h1.not_ge, h1.le.trans (le_abs_self _)]
  have key := ofReal_abs_covariance_le hX hY hXY (K := 1) (a := α) zero_le_one fun u hu v hv ↦ ?_
  · rw [Measure.map_congr (habs hX0), Measure.map_congr (habs hY0)] at key
    simpa using key
  rw [TauCeti.covariance_congr_ae (hzero hX0 hu) (hzero hY0 hv), one_mul]
  refine le_min ?_ (le_min (hone hX.aemeasurable hY.aemeasurable u v) ?_)
  · rw [TauCeti.covariance_indicator_one (hsX u) (hsY v)]
    exact h u v
  · rw [covariance_comm]
    exact hone hY.aemeasurable hX.aemeasurable v u

/-- The quantiles at the level `1 - t` are square integrable in `t`. -/
private theorem memLp_quantile_one_sub {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : MemLp id 2 μ) (a : ℝ) :
    MemLp (fun t ↦ μ.quantile (1 - t)) 2 (volume.restrict (Ioo 0 a)) := by
  have h1 : MemLp μ.quantile 2 (volume.restrict (Ioo 0 1)) :=
    hμ.comp_measurePreserving (Measure.measurePreserving_quantile μ)
  have h2 : MeasurePreserving (fun t : ℝ ↦ 1 - t) (volume.restrict (Ioo 0 1))
      (volume.restrict (Ioo 0 1)) := by
    simpa using ((volume : Measure ℝ).measurePreserving_sub_left 1).restrict_preimage
      (measurableSet_Ioo (a := (0 : ℝ)) (b := 1))
  have h3 : MemLp (fun t : ℝ ↦ μ.quantile (1 - t)) 2 (volume.restrict (Ioo 0 1)) :=
    h1.comp_measurePreserving h2
  have h4 : MemLp ((Ioo (0 : ℝ) 1).indicator fun t ↦ μ.quantile (1 - t)) 2 volume :=
    (memLp_indicator_iff_restrict measurableSet_Ioo.nullMeasurableSet).2 h3
  refine MemLp.ae_eq ?_ (h4.restrict (Ioo 0 a))
  refine (ae_restrict_iff' measurableSet_Ioo).2 (.of_forall fun t ht ↦ ?_)
  rcases lt_or_ge t 1 with h | h
  · rw [indicator_of_mem (mem_Ioo.2 ⟨ht.1, h⟩)]
  · rw [indicator_of_notMem fun h' : t ∈ Ioo (0 : ℝ) 1 ↦ h.not_gt h'.2]
    exact (Measure.quantile_of_nonpos μ (sub_nonpos.2 h)).symm

/-- From integrals with values in `[0, ∞]` to real integrals. -/
private theorem le_mul_integral_quantile {μ ν : Measure ℝ} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hμ : MemLp id 2 μ) (hν : MemLp id 2 ν) (hμ0 : ∀ᵐ x ∂μ, x ∈ Ici 0)
    (hν0 : ∀ᵐ x ∂ν, x ∈ Ici 0) {K a c : ℝ} (hK : 0 ≤ K)
    (h : ENNReal.ofReal c ≤ ENNReal.ofReal K * ∫⁻ t in Ioo 0 a,
      ENNReal.ofReal (μ.quantile (1 - t)) * ENNReal.ofReal (ν.quantile (1 - t))) :
    c ≤ K * ∫ t in Ioo 0 a, μ.quantile (1 - t) * ν.quantile (1 - t) := by
  have h0 {ρ : Measure ℝ} [IsProbabilityMeasure ρ] (hρ : ∀ᵐ x ∂ρ, x ∈ Ici 0) {t : ℝ}
      (ht : 0 < t) : 0 ≤ ρ.quantile (1 - t) := by
    rcases lt_or_ge t 1 with h1 | h1
    · exact ordConnected_Ici.quantile_mem hρ (sub_pos.2 h1) (by linarith)
    · exact (Measure.quantile_of_nonpos ρ (sub_nonpos.2 h1)).ge
  have hnn : 0 ≤ᵐ[volume.restrict (Ioo 0 a)] fun t ↦ μ.quantile (1 - t) * ν.quantile (1 - t) :=
    ae_restrict_of_forall_mem measurableSet_Ioo fun t ht ↦
      mul_nonneg (h0 hμ0 ht.1) (h0 hν0 ht.1)
  have hint : Integrable (fun t ↦ μ.quantile (1 - t) * ν.quantile (1 - t))
      (volume.restrict (Ioo 0 a)) :=
    (memLp_quantile_one_sub hμ a).integrable_mul (memLp_quantile_one_sub hν a)
  rw [setLIntegral_congr_fun measurableSet_Ioo fun t ht ↦ (ENNReal.ofReal_mul (h0 hμ0 ht.1)).symm,
    ← ofReal_integral_eq_lintegral_ofReal hint hnn,
    ← ENNReal.ofReal_mul hK] at h
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hK (integral_nonneg_of_ae hnn))).1 h

/-- **Rio's covariance inequality** (Boucheron, Lugosi and Massart, Exercise 8.6): let `X` and `Y`
be square integrable, and let their joint distribution function differ from the product of the
marginal ones by at most `α`. This holds if `α` is the strong mixing coefficient. Then the
covariance is at most `2 ∫₀^{2α} Q_{|X|}(1 - t) Q_{|Y|}(1 - t) dt`, where `Q` is the quantile
function. -/
theorem abs_covariance_le_two_mul_integral_quantile (hX : MemLp X 2 P) (hY : MemLp Y 2 P) {α : ℝ}
    (h : ∀ x y, |P.real {ω | X ω ≤ x ∧ Y ω ≤ y} -
      P.real {ω | X ω ≤ x} * P.real {ω | Y ω ≤ y}| ≤ α) :
    |cov[X, Y; P]| ≤ 2 * ∫ t in Ioo 0 (2 * α),
      (P.map fun ω ↦ |X ω|).quantile (1 - t) * (P.map fun ω ↦ |Y ω|).quantile (1 - t) := by
  have hlaw {Z : Ω → ℝ} (hZ : MemLp Z 2 P) : MemLp id 2 (P.map fun ω ↦ |Z ω|) ∧
      ∀ᵐ x ∂P.map fun ω ↦ |Z ω|, x ∈ Ici 0 :=
    ⟨(memLp_map_measure_iff aestronglyMeasurable_id hZ.abs.aemeasurable).2 hZ.abs,
      (ae_map_iff hZ.abs.aemeasurable measurableSet_Ici).2 (.of_forall fun ω ↦ abs_nonneg _)⟩
  refine le_mul_integral_quantile (hlaw hX).1 (hlaw hY).1 (hlaw hX).2 (hlaw hY).2 zero_le_two ?_
  simpa using ofReal_abs_covariance_le_two_mul_lintegral_quantile (hX.integrable one_le_two)
    (hY.integrable one_le_two) (hX.integrable_mul hY) h

/-- **Rio's covariance inequality for nonnegative variables** (Boucheron, Lugosi and Massart,
Exercise 8.6): the covariance is at most `∫₀^α Q_X(1 - t) Q_Y(1 - t) dt`. -/
theorem abs_covariance_le_integral_quantile_of_nonneg (hX : MemLp X 2 P) (hY : MemLp Y 2 P)
    (hX0 : 0 ≤ᵐ[P] X) (hY0 : 0 ≤ᵐ[P] Y) {α : ℝ}
    (h : ∀ x y, |P.real {ω | X ω ≤ x ∧ Y ω ≤ y} -
      P.real {ω | X ω ≤ x} * P.real {ω | Y ω ≤ y}| ≤ α) :
    |cov[X, Y; P]| ≤ ∫ t in Ioo 0 α,
      (P.map X).quantile (1 - t) * (P.map Y).quantile (1 - t) := by
  have hlaw {Z : Ω → ℝ} (hZ : MemLp Z 2 P) (hZ0 : 0 ≤ᵐ[P] Z) : MemLp id 2 (P.map Z) ∧
      ∀ᵐ x ∂P.map Z, x ∈ Ici 0 :=
    ⟨(memLp_map_measure_iff aestronglyMeasurable_id hZ.aemeasurable).2 hZ,
      (ae_map_iff hZ.aemeasurable measurableSet_Ici).2 hZ0⟩
  rw [← one_mul (∫ t in Ioo 0 α, _)]
  refine le_mul_integral_quantile (hlaw hX hX0).1 (hlaw hY hY0).1 (hlaw hX hX0).2
    (hlaw hY hY0).2 zero_le_one ?_
  simpa using ofReal_abs_covariance_le_lintegral_quantile_of_nonneg (hX.integrable one_le_two)
    (hY.integrable one_le_two) (hX.integrable_mul hY) hX0 hY0 h

end ProbabilityTheory
