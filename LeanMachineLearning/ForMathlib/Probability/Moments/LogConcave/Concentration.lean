/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Analysis.Convex.Strong
public import Mathlib.MeasureTheory.Measure.Tilted
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Analysis.Convex.Measure
public import LeanMachineLearning.ForMathlib.Analysis.Convex.PrekopaLeindler
public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.ExpMoment
public import LeanMachineLearning.ForMathlib.Probability.Median
public import LeanMachineLearning.ForMathlib.Probability.Moments.SecondMoment
public import LeanMachineLearning.ForMathlib.Probability.Moments.SubGaussian.Symmetrization

/-!
# Concentration for uniformly log-concave measures (Maurey)

Let `E` be a finite-dimensional real normed space with an additive Haar measure `μ₀`, let `C` be a
convex set and `H` a potential which is uniformly midpoint convex on `C`:
`κ ‖(x - y) / 2‖² ≤ (H x + H y) / 2 - H ((x + y) / 2)` for `x, y ∈ C`. The probability measure
`μ = (μ₀.restrict C).tilted (-H)`, with density proportional to `exp (-H)` on `C`, then satisfies
dimension-free concentration inequalities (Talagrand, *Spin Glasses*, Vol. I, Theorem 3.1.4 and
Eq. (3.21)). The proof applies the Prékopa--Leindler inequality.

## Main declarations

* `MeasureTheory.lintegral_mul_lintegral_le_sq_of_midpoint_gap`: the single Prékopa--Leindler
  step, `(∫_C u W) (∫_C v W) ≤ (∫_C W)²` for `W = exp (-H)` and `u x * v y ≤ exp (κ ‖x - y‖² / 2)`;
  it is used for Maurey's inequality here and for the Poincaré inequality in `Poincare.lean`.
* `MeasureTheory.lintegral_exp_infDist_sq_mul_le`: the unnormalized distance inequality.
* `MeasureTheory.integral_exp_infDist_sq_le_inv`: `∫ exp (κ d(x, B)² / 2) dμ ≤ 1 / μ B`.
* `MeasureTheory.integral_exp_sq_sub_median_le_four`: Eq. (3.19), around a median.
* `MeasureTheory.integral_exp_sq_sub_integral_le_four`: Eq. (3.16),
  `∫ exp (κ (f - ∫ f)² / (8 A²)) dμ ≤ 4` for `A`-Lipschitz `f`.
* `MeasureTheory.integral_sub_integral_pow_le_of_lipschitz`: Eq. (3.17),
  `∫ (f - ∫ f) ^ (2 k) dμ ≤ 4 (8 k A² / κ) ^ k`.
* `MeasureTheory.norm_integral_smul_sub_integral_le_of_lipschitz`: the covariance bound with a
  Lipschitz function with values in a Banach space (Lemmas 3.1.13 and 3.1.15).
* `StrongConvexOn.midpoint_gap_le` (in `ForMathlib/Analysis/Convex/Strong.lean`): strong convexity
  implies the midpoint hypothesis.
-/

@[expose] public section

open Set Metric
open scoped ENNReal

namespace MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ₀ : Measure E} [μ₀.IsAddHaarMeasure] {C : Set E}
  {H : E → ℝ} {κ : ℝ}

/-- **Prékopa--Leindler for a uniformly midpoint convex potential.** Let `W = exp (-H)` and let
`H` satisfy the midpoint gap `κ ‖(x - y) / 2‖² ≤ (H x + H y) / 2 - H ((x + y) / 2)` on the
convex set `C`. If `u x * v y ≤ exp (κ ‖x - y‖² / 2)` for `x, y ∈ C`, then
`(∫_C u W) (∫_C v W) ≤ (∫_C W)²`. Neither `u` nor `v` needs to be measurable, and `κ` may have
either sign. Maurey's inequality (`lintegral_exp_infDist_sq_mul_le`) is the case
`u = 1_B`, `v = exp (κ d(·, B)² / 2)`, and the Brascamp--Lieb Poincaré inequality uses
`u = exp U`, `v = exp V` with `U x + V y ≤ κ ‖x - y‖² / 2`. -/
theorem lintegral_mul_lintegral_le_sq_of_midpoint_gap (hC : Convex ℝ C)
    (hW : AEMeasurable (fun x => ENNReal.ofReal (Real.exp (-H x))) (μ₀.restrict C))
    (hmid : ∀ x ∈ C, ∀ y ∈ C,
      κ * ‖(1 / 2 : ℝ) • (x - y)‖ ^ 2 ≤ (H x + H y) / 2 - H ((1 / 2 : ℝ) • (x + y)))
    {u v : E → ℝ≥0∞}
    (huv : ∀ x ∈ C, ∀ y ∈ C,
      u x * v y ≤ ENNReal.ofReal (Real.exp (κ / 2 * ‖x - y‖ ^ 2))) :
    (∫⁻ x in C, u x * ENNReal.ofReal (Real.exp (-H x)) ∂μ₀) *
        (∫⁻ y in C, v y * ENNReal.ofReal (Real.exp (-H y)) ∂μ₀) ≤
      (∫⁻ x in C, ENNReal.ofReal (Real.exp (-H x)) ∂μ₀) ^ 2 := by
  have hCn : NullMeasurableSet C μ₀ := hC.nullMeasurableSet μ₀
  let W : E → ℝ≥0∞ := fun x => ENNReal.ofReal (Real.exp (-H x))
  have hhalf : (1 - 1 / 2 : ℝ) = 1 / 2 := by norm_num
  have key := lintegral_prekopa_leindler_addHaar μ₀ (s := 1 / 2) (by norm_num) (by norm_num)
    (U := C.indicator fun x => u x * W x) (V := C.indicator fun x => v x * W x)
    (W := C.indicator W) ((aemeasurable_indicator_iff₀ hCn).2 hW) fun x y => by
      rw [hhalf]
      by_cases hx : x ∈ C
      swap
      · simp [hx]
      by_cases hy : y ∈ C
      swap
      · simp [hy]
      have hm : (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y ∈ C :=
        hC hx hy (by norm_num) (by norm_num) (by norm_num)
      rw [indicator_of_mem hx, indicator_of_mem hy, indicator_of_mem hm]
      rw [← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2),
        mul_mul_mul_comm,
        ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      have h1 : (u x * v y) ^ (1 / 2 : ℝ) ≤
          ENNReal.ofReal (Real.exp (κ / 4 * ‖x - y‖ ^ 2)) := by
        refine (ENNReal.rpow_le_rpow (huv x hx y hy) (by norm_num)).trans_eq ?_
        rw [ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ← Real.exp_mul]
        congr 2
        ring
      have h2 : (W x * W y) ^ (1 / 2 : ℝ) =
          ENNReal.ofReal (Real.exp (-(H x + H y) / 2)) := by
        simp only [W]
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add,
          ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ← Real.exp_mul]
        congr 2
        ring
      rw [h2]
      refine (mul_le_mul_left h1 _).trans ?_
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
      refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
      have h := hmid x hx y hy
      rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), smul_add] at h
      linarith
  rw [hhalf, lintegral_indicator₀ hCn, lintegral_indicator₀ hCn, lintegral_indicator₀ hCn] at key
  have h2 := ENNReal.rpow_le_rpow key (by norm_num : (0 : ℝ) ≤ 2)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
    show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one, ENNReal.rpow_one,
    ENNReal.rpow_two] at h2
  exact h2

/-- **Maurey's inequality, unnormalized form.** For `B ⊆ C`,
`(∫_C exp (κ d(x, B)² / 2 - H)) (∫_B exp (-H)) ≤ (∫_C exp (-H))²`. -/
theorem lintegral_exp_infDist_sq_mul_le (hC : Convex ℝ C)
    (hW : AEMeasurable (fun x => ENNReal.ofReal (Real.exp (-H x))) (μ₀.restrict C))
    (hκ : 0 ≤ κ)
    (hconv : ∀ x ∈ C, ∀ y ∈ C,
      κ * ‖(1 / 2 : ℝ) • (x - y)‖ ^ 2 ≤ (H x + H y) / 2 - H ((1 / 2 : ℝ) • (x + y)))
    {B : Set E} (hBm : MeasurableSet B) (hBC : B ⊆ C) :
    (∫⁻ x in C, ENNReal.ofReal (Real.exp (κ / 2 * infDist x B ^ 2 - H x)) ∂μ₀) *
        (∫⁻ x in B, ENNReal.ofReal (Real.exp (-H x)) ∂μ₀) ≤
      (∫⁻ x in C, ENNReal.ofReal (Real.exp (-H x)) ∂μ₀) ^ 2 := by
  have h := lintegral_mul_lintegral_le_sq_of_midpoint_gap hC hW hconv
    (u := B.indicator 1)
    (v := fun y => ENNReal.ofReal (Real.exp (κ / 2 * infDist y B ^ 2))) fun x _ y _ => by
      by_cases hx : x ∈ B
      swap
      · simp [hx]
      rw [indicator_of_mem hx, Pi.one_apply, one_mul]
      refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_
        (by positivity)))
      have h2 : infDist y B ≤ ‖x - y‖ := by
        rw [← dist_eq_norm, dist_comm]
        exact infDist_le_dist_of_mem hx
      exact pow_le_pow_left₀ infDist_nonneg h2 2
  have hB : ∫⁻ x in C, B.indicator 1 x * ENNReal.ofReal (Real.exp (-H x)) ∂μ₀ =
      ∫⁻ x in B, ENNReal.ofReal (Real.exp (-H x)) ∂μ₀ := by
    have e : (fun x => B.indicator 1 x * ENNReal.ofReal (Real.exp (-H x))) =
        B.indicator fun x => ENNReal.ofReal (Real.exp (-H x)) := by
      funext x
      by_cases hx : x ∈ B <;> simp [hx]
    rw [e, lintegral_indicator hBm, Measure.restrict_restrict hBm, inter_eq_left.2 hBC]
  have hV : ∫⁻ x in C, ENNReal.ofReal (Real.exp (κ / 2 * infDist x B ^ 2)) *
      ENNReal.ofReal (Real.exp (-H x)) ∂μ₀ =
      ∫⁻ x in C, ENNReal.ofReal (Real.exp (κ / 2 * infDist x B ^ 2 - H x)) ∂μ₀ := by
    refine lintegral_congr fun x => ?_
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, sub_eq_add_neg]
  rw [hB, hV] at h
  rwa [mul_comm]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E]
  [μ₀.IsAddHaarMeasure] in
/-- The measure with density proportional to `exp (-H)` on `C` is concentrated on `C`. -/
theorem ae_mem_of_tilted_restrict (hCm : NullMeasurableSet C μ₀) :
    ∀ᵐ x ∂(μ₀.restrict C).tilted (fun x => -H x), x ∈ C :=
  (tilted_absolutelyContinuous _ _).ae_le (ae_restrict_mem₀ hCm)

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- A function satisfying `‖F x - F y‖ ≤ A ‖x - y‖` on `C` is continuous on `C`. -/
private theorem continuousOn_of_norm_sub_le {V : Type*} [SeminormedAddCommGroup V] {F : E → V}
    {A : ℝ} (hlip : ∀ x ∈ C, ∀ y ∈ C, ‖F x - F y‖ ≤ A * ‖x - y‖) : ContinuousOn F C :=
  (LipschitzOnWith.of_dist_le' (K := A) fun x hx y hy => by
    rw [dist_eq_norm, dist_eq_norm]
    exact hlip x hx y hy).continuousOn

omit [μ₀.IsAddHaarMeasure] in
/-- A function which is Lipschitz on the null measurable set `C` is a.e. strongly measurable for the
measure concentrated on `C`; no measurability hypothesis on the function is needed. -/
theorem aestronglyMeasurable_tilted_restrict_of_norm_sub_le {V : Type*} [NormedAddCommGroup V]
    (hCm : NullMeasurableSet C μ₀) {F : E → V} {A : ℝ}
    (hlip : ∀ x ∈ C, ∀ y ∈ C, ‖F x - F y‖ ≤ A * ‖x - y‖) :
    AEStronglyMeasurable F ((μ₀.restrict C).tilted fun x => -H x) := by
  have := FiniteDimensional.proper_real E
  obtain ⟨t, htC, htm, hte⟩ := hCm.exists_measurable_subset_ae_eq
  rw [← Measure.restrict_congr_set hte]
  exact ((continuousOn_of_norm_sub_le hlip).mono htC |>.aestronglyMeasurable htm).mono_ac
    (tilted_absolutelyContinuous _ _)

section Probability

variable (hC : Convex ℝ C) (hCm : MeasurableSet C) (hC0 : μ₀ C ≠ 0)
  (hint : IntegrableOn (fun x => Real.exp (-H x)) C μ₀)
  (hconv : ∀ x ∈ C, ∀ y ∈ C,
    κ * ‖(1 / 2 : ℝ) • (x - y)‖ ^ 2 ≤ (H x + H y) / 2 - H ((1 / 2 : ℝ) • (x + y)))

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E]
  [μ₀.IsAddHaarMeasure] in
include hC0 hint in
/-- The measure with density proportional to `exp (-H)` on `C` is a probability measure. -/
theorem isProbabilityMeasure_tilted_restrict :
    IsProbabilityMeasure ((μ₀.restrict C).tilted fun x => -H x) := by
  have : NeZero (μ₀.restrict C) := ⟨mt Measure.restrict_eq_zero.1 hC0⟩
  exact isProbabilityMeasure_tilted hint

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E]
  [μ₀.IsAddHaarMeasure] in
/-- A nonzero tilted restriction comes from a set of positive measure and an integrable density:
otherwise Mathlib's `Measure.tilted` is the zero measure. -/
theorem ne_zero_and_integrableOn_of_tilted_restrict_ne_zero
    (h : (μ₀.restrict C).tilted (fun x => -H x) ≠ 0) :
    μ₀ C ≠ 0 ∧ IntegrableOn (fun x => Real.exp (-H x)) C μ₀ := by
  refine ⟨fun h0 => h ?_, by_contra fun hi => h (tilted_of_not_integrable hi)⟩
  rw [Measure.restrict_eq_zero.2 h0, tilted_zero_measure]

include hC hconv

/-- **Maurey's distance-to-set inequality** (Talagrand, Theorem 3.1.4, Eq. (3.14)):
`∫ exp (κ d(x, B)² / 2) dμ ≤ 1 / μ B` for the probability measure `μ` with density proportional to
`exp (-H)` on `C` and `B ⊆ C` of positive measure. The normalizability of `exp (-H)` on `C` and
`μ₀ C ≠ 0` are not assumed: they follow from `μ B > 0`. -/
theorem integral_exp_infDist_sq_le_inv (hκ : 0 ≤ κ) {B : Set E} (hBm : MeasurableSet B)
    (hBC : B ⊆ C) (hB : 0 < ((μ₀.restrict C).tilted fun x => -H x).real B) :
    Integrable (fun x => Real.exp (κ / 2 * infDist x B ^ 2))
        ((μ₀.restrict C).tilted fun x => -H x) ∧
      ∫ x, Real.exp (κ / 2 * infDist x B ^ 2) ∂((μ₀.restrict C).tilted fun x => -H x) ≤
        (((μ₀.restrict C).tilted fun x => -H x).real B)⁻¹ := by
  obtain ⟨hC0, hint⟩ := ne_zero_and_integrableOn_of_tilted_restrict_ne_zero fun h => by
    rw [h] at hB
    simp at hB
  have : NeZero (μ₀.restrict C) := ⟨mt Measure.restrict_eq_zero.1 hC0⟩
  have := isProbabilityMeasure_tilted_restrict hC0 hint
  set G := (μ₀.restrict C).tilted fun x => -H x with hG
  set Z : ℝ := ∫ x, Real.exp (-H x) ∂μ₀.restrict C with hZ
  have hZ0 : 0 < Z := integral_exp_pos hint
  set z : ℝ≥0∞ := ENNReal.ofReal Z⁻¹ with hz
  have hW : AEMeasurable (fun x => ENNReal.ofReal (Real.exp (-H x))) (μ₀.restrict C) :=
    hint.aemeasurable.ennreal_ofReal
  have hF : Measurable fun x => Real.exp (κ / 2 * infDist x B ^ 2) :=
    Real.measurable_exp.comp (((continuous_infDist_pt B).measurable.pow_const 2).const_mul _)
  have hdens : ∀ x, ENNReal.ofReal (Real.exp (-H x) / Z) =
      z * ENNReal.ofReal (Real.exp (-H x)) := fun x => by
    rw [hz, ← ENNReal.ofReal_mul (inv_nonneg.2 hZ0.le), div_eq_inv_mul]
  have hI : ∫⁻ x, ENNReal.ofReal (Real.exp (κ / 2 * infDist x B ^ 2)) ∂G =
      z * ∫⁻ x in C, ENNReal.ofReal (Real.exp (κ / 2 * infDist x B ^ 2 - H x)) ∂μ₀ := by
    rw [hG, lintegral_tilted, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun x => ?_
    rw [← hZ, hdens, mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add,
      neg_add_eq_sub]
  have hGB : G B = z * ∫⁻ x in B, ENNReal.ofReal (Real.exp (-H x)) ∂μ₀ := by
    rw [hG, tilted_apply' _ _ hBm, Measure.restrict_restrict hBm, inter_eq_left.2 hBC, ← hZ,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact lintegral_congr fun x => hdens x
  have hZl : ∫⁻ x in C, ENNReal.ofReal (Real.exp (-H x)) ∂μ₀ = ENNReal.ofReal Z :=
    (ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun x => (Real.exp_pos _).le)).symm
  have hzZ : z * ENNReal.ofReal Z = 1 := by
    rw [hz, ← ENNReal.ofReal_mul (inv_nonneg.2 hZ0.le), inv_mul_cancel₀ hZ0.ne',
      ENNReal.ofReal_one]
  have hprod : (∫⁻ x, ENNReal.ofReal (Real.exp (κ / 2 * infDist x B ^ 2)) ∂G) * G B ≤ 1 := by
    rw [hI, hGB, mul_mul_mul_comm]
    refine (mul_le_mul_right (lintegral_exp_infDist_sq_mul_le (μ₀ := μ₀) hC hW hκ hconv hBm
      hBC) _).trans_eq ?_
    rw [hZl, ← sq, ← mul_pow, hzZ, one_pow]
  have hGB0 : G B ≠ 0 := fun h => by simp [measureReal_def, h] at hB
  have hle : ∫⁻ x, ENNReal.ofReal (Real.exp (κ / 2 * infDist x B ^ 2)) ∂G ≤ (G B)⁻¹ :=
    ENNReal.le_inv_iff_mul_le.2 hprod
  have hfin : (G B)⁻¹ ≠ ∞ := ENNReal.inv_ne_top.2 hGB0
  have hnn : 0 ≤ᵐ[G] fun x => Real.exp (κ / 2 * infDist x B ^ 2) :=
    ae_of_all _ fun x => (Real.exp_pos _).le
  have hintF : Integrable (fun x => Real.exp (κ / 2 * infDist x B ^ 2)) G :=
    (lintegral_ofReal_ne_top_iff_integrable hF.aestronglyMeasurable hnn).1
      (ne_top_of_le_ne_top hfin hle)
  refine ⟨hintF, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae hnn hF.aestronglyMeasurable, measureReal_def,
    ← ENNReal.toReal_inv]
  exact ENNReal.toReal_mono hfin hle

/-- **Concentration around a median** (Talagrand, Eq. (3.19)): if `f` is `A`-Lipschitz on `C`
and `m` is a median of `f`, then `∫ exp (κ (f - m)² / (2 A²)) dμ ≤ 4`. As in
`integral_exp_infDist_sq_le_inv`, normalizability and `μ₀ C ≠ 0` follow from the median
conditions. -/
theorem integral_exp_sq_sub_median_le_four (hκ : 0 ≤ κ) {f : E → ℝ} {A : ℝ}
    (hA : 0 < A) (hlip : ∀ x ∈ C, ∀ y ∈ C, |f x - f y| ≤ A * ‖x - y‖) {m : ℝ}
    (hlo : 1 / 2 ≤ ((μ₀.restrict C).tilted fun x => -H x).real {x | f x ≤ m})
    (hhi : 1 / 2 ≤ ((μ₀.restrict C).tilted fun x => -H x).real {x | m ≤ f x}) :
    Integrable (fun x => Real.exp (κ / (2 * A ^ 2) * (f x - m) ^ 2))
        ((μ₀.restrict C).tilted fun x => -H x) ∧
      ∫ x, Real.exp (κ / (2 * A ^ 2) * (f x - m) ^ 2)
        ∂((μ₀.restrict C).tilted fun x => -H x) ≤ 4 := by
  classical
  -- the interior of `C` is measurable and carries the same measure
  wlog hCm : MeasurableSet C generalizing C
  · rw [← Measure.restrict_congr_set
      (interior_ae_eq_of_null_frontier (hC.addHaar_frontier μ₀))] at hlo hhi ⊢
    exact this hC.interior
      (fun x hx y hy => hconv x (interior_subset hx) y (interior_subset hy))
      (fun x hx y hy => hlip x (interior_subset hx) y (interior_subset hy)) hlo hhi
      isOpen_interior.measurableSet
  obtain ⟨hC0, hint⟩ := ne_zero_and_integrableOn_of_tilted_restrict_ne_zero fun h => by
    rw [h] at hlo
    norm_num at hlo
  have := isProbabilityMeasure_tilted_restrict hC0 hint
  set G := (μ₀.restrict C).tilted fun x => -H x with hG
  have haeC : ∀ᵐ x ∂G, x ∈ C := ae_mem_of_tilted_restrict (hC.nullMeasurableSet μ₀)
  have hlip' : ∀ x ∈ C, ∀ y ∈ C, ‖f x - f y‖ ≤ A * ‖x - y‖ := fun x hx y hy => by
    simpa only [Real.norm_eq_abs] using hlip x hx y hy
  have hfae : AEStronglyMeasurable f G :=
    aestronglyMeasurable_tilted_restrict_of_norm_sub_le
      (hC.nullMeasurableSet μ₀) hlip'
  have hlevel : ∀ t : Set ℝ, MeasurableSet t → MeasurableSet (C ∩ f ⁻¹' t) := fun t ht => by
    have e : C ∩ f ⁻¹' t = C ∩ (C.piecewise f 0) ⁻¹' t := by
      ext x
      by_cases hx : x ∈ C <;> simp [hx]
    rw [e]
    exact hCm.inter (((continuousOn_of_norm_sub_le hlip').measurable_piecewise
      continuousOn_const hCm) ht)
  have hhalf : ∀ S : Set E, 1 / 2 ≤ G.real S → 1 / 2 ≤ G.real (C ∩ S) := fun S hS => by
    have : G (C ∩ S) = G S := by
      rw [inter_comm]
      exact measure_inter_conull haeC
    rwa [measureReal_def, this]
  set Blo := C ∩ {x | f x ≤ m} with hBlo
  set Bhi := C ∩ {x | m ≤ f x} with hBhi
  have hBlom : MeasurableSet Blo := hlevel (Iic m) measurableSet_Iic
  have hBhim : MeasurableSet Bhi := hlevel (Ici m) measurableSet_Ici
  have hlo' : 1 / 2 ≤ G.real Blo := hhalf _ hlo
  have hhi' : 1 / 2 ≤ G.real Bhi := hhalf _ hhi
  have hdist : ∀ B : Set E, MeasurableSet B → B ⊆ C → 1 / 2 ≤ G.real B →
      Integrable (fun x => Real.exp (κ / 2 * infDist x B ^ 2)) G ∧
        ∫ x, Real.exp (κ / 2 * infDist x B ^ 2) ∂G ≤ 2 := fun B hBm hBC hB => by
    have h := integral_exp_infDist_sq_le_inv hC hconv hκ hBm hBC
      (lt_of_lt_of_le (by norm_num) hB)
    refine ⟨h.1, h.2.trans ?_⟩
    rw [← hG]
    exact (inv_anti₀ (by norm_num) hB).trans_eq (by norm_num)
  have hlo2 := hdist Blo hBlom inter_subset_left hlo'
  have hhi2 := hdist Bhi hBhim inter_subset_left hhi'
  have hne : ∀ B : Set E, 1 / 2 ≤ G.real B → B.Nonempty := fun B hB => by
    refine ne_empty_iff_nonempty.1 fun h => ?_
    rw [h, measureReal_empty] at hB
    norm_num at hB
  -- the distance to a median level set dominates the deviation
  have hfar : ∀ (B : Set E), B.Nonempty → ∀ x, (∀ y ∈ B, |f x - m| ≤ A * dist x y) →
      κ / (2 * A ^ 2) * (f x - m) ^ 2 ≤ κ / 2 * infDist x B ^ 2 := fun B hB x h => by
    have h1 : |f x - m| / A ≤ infDist x B :=
      (le_infDist hB).2 fun y hy => (div_le_iff₀' hA).2 (h y hy)
    have h2 : (|f x - m| / A) ^ 2 ≤ infDist x B ^ 2 :=
      pow_le_pow_left₀ (div_nonneg (abs_nonneg _) hA.le) h1 2
    rw [div_pow, sq_abs] at h2
    have h3 := mul_le_mul_of_nonneg_left h2 (by linarith : (0 : ℝ) ≤ κ / 2)
    refine le_trans (le_of_eq ?_) h3
    field_simp
  have hpt : ∀ᵐ x ∂G, Real.exp (κ / (2 * A ^ 2) * (f x - m) ^ 2) ≤
      Real.exp (κ / 2 * infDist x Blo ^ 2) + Real.exp (κ / 2 * infDist x Bhi ^ 2) := by
    filter_upwards [haeC] with x hx
    rcases le_total m (f x) with h | h
    · refine le_add_of_le_of_nonneg (Real.exp_le_exp.2 (hfar Blo (hne _ hlo') x fun y hy => ?_))
        (Real.exp_pos _).le
      have hy2 : f y ≤ m := hy.2
      rw [abs_of_nonneg (sub_nonneg.2 h), dist_eq_norm]
      exact (sub_le_sub_left hy2 _).trans ((le_abs_self _).trans (hlip x hx y hy.1))
    · refine le_add_of_nonneg_of_le (Real.exp_pos _).le
        (Real.exp_le_exp.2 (hfar Bhi (hne _ hhi') x fun y hy => ?_))
      have hy2 : m ≤ f y := hy.2
      rw [abs_of_nonpos (sub_nonpos.2 h), neg_sub, dist_eq_norm]
      refine (sub_le_sub_right hy2 _).trans ((le_abs_self _).trans ?_)
      rw [abs_sub_comm]
      exact hlip x hx y hy.1
  have hsum := hlo2.1.add hhi2.1
  have hi : Integrable (fun x => Real.exp (κ / (2 * A ^ 2) * (f x - m) ^ 2)) G := by
    refine Integrable.mono' hsum (Real.continuous_exp.comp_aestronglyMeasurable
      (((hfae.sub aestronglyMeasurable_const).pow 2).const_mul _)) ?_
    filter_upwards [hpt] with x hx
    rwa [Real.norm_of_nonneg (Real.exp_pos _).le]
  refine ⟨hi, (integral_mono_ae hi hsum hpt).trans ?_⟩
  rw [integral_add' hlo2.1 hhi2.1]
  linarith [hlo2.2, hhi2.2]

include hC0 hint

include hCm in
/-- **Gaussian concentration of Lipschitz functions under a uniformly log-concave measure**
(Talagrand, Theorem 3.1.4, Eq. (3.16)): `∫ exp (κ (f - ∫ f)² / (8 A²)) dμ ≤ 4`. -/
theorem integral_exp_sq_sub_integral_le_four (hκ : 0 < κ) {f : E → ℝ}
    {A : ℝ} (hA : 0 < A) (hlip : ∀ x ∈ C, ∀ y ∈ C, |f x - f y| ≤ A * ‖x - y‖) :
    Integrable (fun x => Real.exp (κ / (8 * A ^ 2) *
          (f x - ∫ y, f y ∂((μ₀.restrict C).tilted fun x => -H x)) ^ 2))
        ((μ₀.restrict C).tilted fun x => -H x) ∧
      ∫ x, Real.exp (κ / (8 * A ^ 2) *
          (f x - ∫ y, f y ∂((μ₀.restrict C).tilted fun x => -H x)) ^ 2)
        ∂((μ₀.restrict C).tilted fun x => -H x) ≤ 4 := by
  classical
  have := isProbabilityMeasure_tilted_restrict hC0 hint
  have hlip' : ∀ x ∈ C, ∀ y ∈ C, ‖f x - f y‖ ≤ A * ‖x - y‖ := fun x hx y hy => by
    simpa only [Real.norm_eq_abs] using hlip x hx y hy
  -- a measurable function which agrees with `f` on `C` provides the median
  obtain ⟨m, hlo, hhi⟩ := ProbabilityTheory.exists_median
    ((μ₀.restrict C).tilted fun x => -H x)
    ((continuousOn_of_norm_sub_le hlip').measurable_piecewise
      (continuousOn_const (c := (0 : ℝ))) hCm).aemeasurable
  rw [probReal_univ] at hlo hhi
  have hae : C.piecewise f (fun _ => 0) =ᵐ[(μ₀.restrict C).tilted fun x => -H x] f :=
    (ae_mem_of_tilted_restrict (hC.nullMeasurableSet μ₀)).mono fun x hx =>
      piecewise_eq_of_mem _ _ _ hx
  have hlevel : ∀ t : Set ℝ, ((μ₀.restrict C).tilted fun x => -H x).real
      ((C.piecewise f fun _ => 0) ⁻¹' t) =
      ((μ₀.restrict C).tilted fun x => -H x).real (f ⁻¹' t) := fun t =>
    measureReal_congr (hae.mono fun x hx => by
      change (C.piecewise f (fun _ => 0) x ∈ t) ↔ (f x ∈ t)
      rw [hx])
  have hmed := integral_exp_sq_sub_median_le_four hC hconv hκ.le hA hlip
    (hlo.trans_eq (hlevel (Iic m))) (hhi.trans_eq (hlevel (Ici m)))
  have h := ProbabilityTheory.integral_exp_mul_sq_sub_integral_le
    (aestronglyMeasurable_tilted_restrict_of_norm_sub_le
      (hC.nullMeasurableSet μ₀) hlip')
    (by positivity : 0 < κ / (2 * A ^ 2)) hmed.1
  have e : κ / (2 * A ^ 2) / 4 = κ / (8 * A ^ 2) := by ring
  rw [e] at h
  exact ⟨h.1, h.2.trans hmed.2⟩

include hCm in
/-- **Moments of Lipschitz functions under a uniformly log-concave measure** (Talagrand,
Theorem 3.1.4, Eq. (3.17)): `∫ (f - ∫ f) ^ (2 k) dμ ≤ 4 (8 k A² / κ) ^ k`, a bound which does not
depend on the dimension. Integrability is part of the conclusion. -/
theorem integral_sub_integral_pow_le_of_lipschitz (hκ : 0 < κ) {f : E → ℝ}
    {A : ℝ} (hA : 0 ≤ A) (hlip : ∀ x ∈ C, ∀ y ∈ C, |f x - f y| ≤ A * ‖x - y‖) (k : ℕ) :
    Integrable (fun x => (f x - ∫ y, f y ∂((μ₀.restrict C).tilted fun x => -H x)) ^ (2 * k))
        ((μ₀.restrict C).tilted fun x => -H x) ∧
      ∫ x, (f x - ∫ y, f y ∂((μ₀.restrict C).tilted fun x => -H x)) ^ (2 * k)
        ∂((μ₀.restrict C).tilted fun x => -H x) ≤ 4 * (8 * k * A ^ 2 / κ) ^ k := by
  have := isProbabilityMeasure_tilted_restrict hC0 hint
  set G := (μ₀.restrict C).tilted fun x => -H x with hG
  rcases hA.eq_or_lt with rfl | hA
  · -- a function with Lipschitz constant `0` is constant on `C`
    obtain ⟨x0, hx0⟩ : C.Nonempty := nonempty_of_measure_ne_zero hC0
    have hconst : ∀ᵐ x ∂G, f x = f x0 := by
      filter_upwards [ae_mem_of_tilted_restrict (H := H) (hC.nullMeasurableSet μ₀)] with x hx
      have := hlip x hx x0 hx0
      rw [zero_mul, abs_nonpos_iff, sub_eq_zero] at this
      exact this
    have hmean : ∫ y, f y ∂G = f x0 := by
      rw [integral_congr_ae hconst, integral_const, probReal_univ, one_smul]
    have hz : (fun x => (f x - ∫ y, f y ∂G) ^ (2 * k)) =ᵐ[G] fun _ => (0 : ℝ) ^ (2 * k) := by
      filter_upwards [hconst] with x hx
      rw [hmean, hx, sub_self]
    refine ⟨(integrable_const _).congr hz.symm, ?_⟩
    rw [integral_congr_ae hz, integral_const, probReal_univ, one_smul]
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · norm_num
    · simp [hk.ne']
  have hfae : AEStronglyMeasurable f G :=
    aestronglyMeasurable_tilted_restrict_of_norm_sub_le
      (hC.nullMeasurableSet μ₀) (A := A) fun x hx y hy => by
      simpa only [Real.norm_eq_abs] using hlip x hx y hy
  have h := integral_exp_sq_sub_integral_le_four hC hCm hC0 hint hconv hκ hA hlip
  rw [← hG] at h
  set c : ℝ := κ / (8 * A ^ 2) with hc
  have hc0 : 0 < c := by positivity
  set e : ℝ := ∫ y, f y ∂G with he
  have hpt : ∀ x, (f x - e) ^ (2 * k) ≤ ((k : ℝ) / c) ^ k * Real.exp (c * (f x - e) ^ 2) :=
    fun x => by
      have h1 := Real.pow_le_natCast_pow_mul_exp
        (mul_nonneg hc0.le (sq_nonneg (f x - e))) k
      rw [mul_pow, ← pow_mul] at h1
      rw [div_pow, div_mul_eq_mul_div, le_div_iff₀' (pow_pos hc0 k)]
      exact h1
  have hdom : Integrable (fun x => ((k : ℝ) / c) ^ k * Real.exp (c * (f x - e) ^ 2)) G :=
    h.1.const_mul _
  have hi : Integrable (fun x => (f x - e) ^ (2 * k)) G := by
    refine Integrable.mono' hdom ((hfae.sub aestronglyMeasurable_const).pow _)
      (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg ((even_two_mul k).pow_nonneg _)]
    exact hpt x
  refine ⟨hi, (integral_mono hi hdom hpt).trans ?_⟩
  rw [integral_const_mul]
  refine (mul_le_mul_of_nonneg_left h.2 (by positivity)).trans_eq ?_
  have : (k : ℝ) / c = 8 * k * A ^ 2 / κ := by
    rw [hc]
    field_simp
  rw [this, mul_comm]

/-- A Lipschitz function has finite moments of every even order under a uniformly log-concave
measure; in particular it is square integrable. -/
theorem memLp_two_of_lipschitz (hκ : 0 < κ) {f : E → ℝ} {A : ℝ}
    (hA : 0 ≤ A) (hlip : ∀ x ∈ C, ∀ y ∈ C, |f x - f y| ≤ A * ‖x - y‖) :
    MemLp f 2 ((μ₀.restrict C).tilted fun x => -H x) := by
  wlog hCm : MeasurableSet C generalizing C
  · rw [← Measure.restrict_congr_set
      (interior_ae_eq_of_null_frontier (hC.addHaar_frontier μ₀))]
    rw [← measure_interior_of_null_frontier (hC.addHaar_frontier μ₀)] at hC0
    exact this hC.interior hC0 (hint.mono_set interior_subset)
      (fun x hx y hy => hconv x (interior_subset hx) y (interior_subset hy))
      (fun x hx y hy => hlip x (interior_subset hx) y (interior_subset hy))
      isOpen_interior.measurableSet
  have := isProbabilityMeasure_tilted_restrict hC0 hint
  have hfae : AEStronglyMeasurable f ((μ₀.restrict C).tilted fun x => -H x) :=
    aestronglyMeasurable_tilted_restrict_of_norm_sub_le
      (hC.nullMeasurableSet μ₀) (A := A) fun x hx y hy => by
      simpa only [Real.norm_eq_abs] using hlip x hx y hy
  have h := (integral_sub_integral_pow_le_of_lipschitz hC hCm hC0 hint hconv hκ hA hlip 1).1
  have h2 : MemLp (fun x => f x - ∫ y, f y ∂((μ₀.restrict C).tilted fun x => -H x)) 2
      ((μ₀.restrict C).tilted fun x => -H x) :=
    (memLp_two_iff_integrable_sq (hfae.sub aestronglyMeasurable_const)).2 (by simpa using h)
  have h3 := h2.add (memLp_const (∫ y, f y ∂((μ₀.restrict C).tilted fun x => -H x)))
  have e : (fun x => f x - ∫ y, f y ∂((μ₀.restrict C).tilted fun x => -H x)) +
      (fun _ => ∫ y, f y ∂((μ₀.restrict C).tilted fun x => -H x)) = f := by
    funext x
    simp
  rwa [e] at h3

/-- A function with values in a normed space which is Lipschitz on `C` is square integrable under
a uniformly log-concave measure on `C`. -/
theorem memLp_two_of_norm_sub_le {V : Type*} [NormedAddCommGroup V] (hκ : 0 < κ) {F : E → V}
    {A : ℝ} (hlip : ∀ x ∈ C, ∀ y ∈ C, ‖F x - F y‖ ≤ A * ‖x - y‖) :
    MemLp F 2 ((μ₀.restrict C).tilted fun x => -H x) := by
  have := isProbabilityMeasure_tilted_restrict hC0 hint
  obtain ⟨x₀, hx₀⟩ : C.Nonempty := nonempty_of_measure_ne_zero hC0
  have hdist : MemLp (fun x => ‖x - x₀‖) 2 ((μ₀.restrict C).tilted fun x => -H x) :=
    memLp_two_of_lipschitz hC hC0 hint hconv hκ zero_le_one fun x _ y _ => by
      rw [one_mul]
      refine (abs_norm_sub_norm_le _ _).trans_eq ?_
      rw [sub_sub_sub_cancel_right]
  refine ((memLp_const ‖F x₀‖).add (hdist.const_mul A)).mono'
    (aestronglyMeasurable_tilted_restrict_of_norm_sub_le
      (hC.nullMeasurableSet μ₀) hlip) ?_
  filter_upwards [ae_mem_of_tilted_restrict (H := H) (hC.nullMeasurableSet μ₀)] with x hx
  exact (norm_le_norm_add_norm_sub' (F x) (F x₀)).trans
    (add_le_add le_rfl (hlip x hx x₀ hx₀))

include hCm in
/-- **Maurey's inequality for covariances with a Lipschitz vector function:** if `F`, with
values in a real normed space (completeness is not needed), is `A`-Lipschitz on `C`, then every
`f ∈ L²` satisfies `‖∫ f (F - ∫ F) dμ‖ ≤ A √(32 ∫ f² dμ / κ)`. -/
theorem norm_integral_smul_sub_integral_le_of_lipschitz {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] (hκ : 0 < κ) {F : E → V} {A : ℝ} (hA : 0 ≤ A)
    (hlip : ∀ x ∈ C, ∀ y ∈ C, ‖F x - F y‖ ≤ A * ‖x - y‖) {f : E → ℝ}
    (hf : MemLp f 2 ((μ₀.restrict C).tilted fun x => -H x)) :
    ‖∫ x, f x • (F x - ∫ y, F y ∂((μ₀.restrict C).tilted fun x => -H x))
        ∂((μ₀.restrict C).tilted fun x => -H x)‖ ≤
      A * Real.sqrt (32 / κ * ∫ x, f x ^ 2 ∂((μ₀.restrict C).tilted fun x => -H x)) := by
  by_cases hV : CompleteSpace V
  swap
  · rw [integral_of_not_completeSpace hV, norm_zero]
    positivity
  have := isProbabilityMeasure_tilted_restrict hC0 hint
  have hF : MemLp F 2 ((μ₀.restrict C).tilted fun x => -H x) :=
    memLp_two_of_norm_sub_le hC hC0 hint hconv hκ hlip
  set G := (μ₀.restrict C).tilted fun x => -H x with hG
  refine (ProbabilityTheory.norm_integral_smul_sub_le_of_integral_dual_sq_le hf
    (hF.sub (memLp_const _)) (C := 32 * A ^ 2 / κ) fun φ => ?_).trans_eq ?_
  · -- Maurey's inequality for the composition with `φ`
    have hlipφ : ∀ x ∈ C, ∀ y ∈ C, |φ (F x) - φ (F y)| ≤ A * ‖φ‖ * ‖x - y‖ :=
      fun x hx y hy => by
        rw [← map_sub, ← Real.norm_eq_abs]
        refine (φ.le_opNorm _).trans ?_
        refine (mul_le_mul_of_nonneg_left (hlip x hx y hy) (norm_nonneg φ)).trans_eq ?_
        ring
    have key := (integral_sub_integral_pow_le_of_lipschitz hC hCm hC0 hint hconv hκ
      (f := fun x => φ (F x)) (mul_nonneg hA (norm_nonneg φ)) hlipφ 1).2
    rw [← hG, φ.integral_comp_comm (hF.integrable one_le_two)] at key
    simp_rw [← map_sub] at key
    simp only [mul_one, pow_one, Nat.cast_one] at key
    exact key.trans_eq (by ring)
  · rw [show 32 * A ^ 2 / κ * ∫ x, f x ^ 2 ∂G = A ^ 2 * (32 / κ * ∫ x, f x ^ 2 ∂G) by ring,
      Real.sqrt_mul (sq_nonneg A), Real.sqrt_sq hA]

end Probability

/-- **Maurey's moment inequality (3.17) for a strongly concave log-density.** Notice `hconc` already
supplies convexity of `C` and the midpoint gap of `-g`. -/
theorem ConcaveOn.integral_sub_integral_pow_le_of_lipschitz {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ₀ : Measure E} [μ₀.IsAddHaarMeasure] {C : Set E} (hCm : MeasurableSet C) (hC0 : μ₀ C ≠ 0)
    {g : E → ℝ} (hint : IntegrableOn (fun x => Real.exp (g x)) C μ₀)
    {κ : ℝ} (hκ : 0 < κ) (hconc : ConcaveOn ℝ C fun z => g z + κ * ‖z‖ ^ 2)
    {f : E → ℝ} {A : ℝ} (hA : 0 ≤ A) (hlip : ∀ x ∈ C, ∀ y ∈ C, |f x - f y| ≤ A * ‖x - y‖)
    (k : ℕ) :
    Integrable (fun x => (f x - ∫ y, f y ∂(μ₀.restrict C).tilted g) ^ (2 * k))
        ((μ₀.restrict C).tilted g) ∧
      ∫ x, (f x - ∫ y, f y ∂(μ₀.restrict C).tilted g) ^ (2 * k)
          ∂(μ₀.restrict C).tilted g ≤
        4 * (8 * k * A ^ 2 / κ) ^ k := by
  have hint' : IntegrableOn (fun x => Real.exp (-(-g x))) C μ₀ := by simpa using hint
  simpa using MeasureTheory.integral_sub_integral_pow_le_of_lipschitz (μ₀ := μ₀) hconc.1 hCm
    hC0 hint' (fun _ hx _ hy => hconc.midpoint_gap_le_neg hx hy) hκ hA hlip k

end MeasureTheory
