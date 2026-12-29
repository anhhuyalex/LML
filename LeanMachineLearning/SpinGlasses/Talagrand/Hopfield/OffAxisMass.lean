/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Analysis.InnerProductSpace.QuadraticFormBound
import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.LocalConvexity
import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.LogWeightUpperBounds
import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.ScaledMassBound
public import LeanMachineLearning.ForMathlib.Analysis.InnerProductSpace.OrthogonalScaling
public import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.GaussianConvolution
public import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.PivotSignArray
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.TanhRootEstimates
import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.PatternConcentration

/-!
# Points far from the pivot axis whose image is near the selected state

Let `S` fix the pivot axis `e` and multiply the orthogonal complement by `s ∈ [0, 1]`. The
localization theorems for the rows `S (η i)` control the image `S z` of a point `z` under the
smoothed Gibbs measure. When `s` is small, `S z` can be near `m e` although `z` is far from the
axis. Here the weight `-β N (1 - s²) (‖z‖² - ⟪e, z⟫²) / 2` of `sum_log_cosh_scaledRows_sub_eq` is
large, and the set has exponentially small mass. There is no such set for `s = 1`, the
model of the book.

* `SpinGlasses.exists_const_measureReal_scaledRows_offAxis_le`: fixed rows with a bound for the
  operator norm of `∑ i, (η i ⊗ η i - id)`.
* `SpinGlasses.exists_const_integral_measureReal_smoothedGibbs_offAxis_le`: the expected mass for
  the sign patterns.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Module
open Submodule (orthogonalScaling)
open scoped InnerProductSpace RealInnerProductSpace

universe u v w

namespace SpinGlasses

/-- The quadratic form `∑ i, ⟪η i, w⟫² - N ‖w‖²` vanishes on the axis `e`, so at a point `w` at
distance at most `R` from the axis, with `|⟪e, w⟫| ≤ 2` and `R ≥ ρ₀`, it is at most `N R² / 8` if
the operator norm of `∑ i, (η i ⊗ η i - id)` is at most `N ρ₀ / 40`. -/
private theorem sum_sq_inner_sub_le_of_near_axis {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (η : ι → E) {ρ₀ R : ℝ} {e w : E} (he : ‖e‖ = 1)
    (hηe : ∀ i, ⟪η i, e⟫ = 1) (hρ₀ : 0 < ρ₀) (hρ1 : ρ₀ ≤ 1) (hρR : ρ₀ ≤ R)
    (hop : ‖∑ i, ((innerSL ℝ (η i)).smulRight (η i) - ContinuousLinearMap.id ℝ E)‖ ≤
      Fintype.card ι * ρ₀ / 40) (hp : |⟪e, w⟫| ≤ 2) (hw : ‖w‖ ^ 2 - ⟪e, w⟫ ^ 2 ≤ R ^ 2) :
    ∑ i, ⟪η i, w⟫ ^ 2 - Fintype.card ι * ‖w‖ ^ 2 ≤ Fintype.card ι * R ^ 2 / 8 := by
  have hR0 : 0 ≤ R := hρ₀.le.trans hρR
  have hdist : ‖w - ⟪e, w⟫ • e‖ ≤ R := by
    refine le_of_sq_le_sq ?_ hR0
    have h1 := norm_sq_sub_smul_sub_sq_inner he ⟪e, w⟫ w
    rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, he] at h1
    linarith
  have hc : ∑ i, ⟪η i, ⟪e, w⟫ • e⟫ ^ 2 ≤ Fintype.card ι * ‖⟪e, w⟫ • e‖ ^ 2 := by
    simp [inner_smul_right, hηe, norm_smul, he]
  have hQ := sum_sq_inner_sub_le_of_opNorm_le η hop hc hdist
  rw [norm_smul, he, mul_one, Real.norm_eq_abs] at hQ
  refine hQ.trans ?_
  calc _ ≤ Fintype.card ι * ρ₀ / 40 * (2 * 2 * R + R ^ 2) := by gcongr
    _ = Fintype.card ι / 40 * (4 * (ρ₀ * R) + ρ₀ * R ^ 2) := by ring
    _ ≤ Fintype.card ι / 40 * (4 * (R * R) + 1 * R ^ 2) := by gcongr
    _ = _ := by ring

/-- The pointwise bound for `exists_const_measureReal_scaledRows_offAxis_le`. -/
private theorem sum_log_cosh_scaledRows_le_of_offAxis {ι E : Type*} [Fintype ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (η : ι → E) {β h m ρ₀ s : ℝ} (hβ : 1 ≤ β)
    (hh : 0 ≤ h) (hm : 0 < m) (hroot : Real.tanh (β * m + h) = m) {e : E} (he : ‖e‖ = 1)
    (hηe : ∀ i, ⟪η i, e⟫ = 1) (hρ₀ : 0 < ρ₀) (hρm : ρ₀ ≤ m) (hs : s ^ 2 ≤ 1 / 2)
    (hop : ‖∑ i, ((innerSL ℝ (η i)).smulRight (η i) - ContinuousLinearMap.id ℝ E)‖ ≤
      Fintype.card ι * ρ₀ / 40) {z : E} (hz1 : dist ((ℝ ∙ e).orthogonalScaling s z) (m • e) ≤ ρ₀)
    (hz2 : ρ₀ ^ 2 ≤ ‖z‖ ^ 2 - ⟪e, z⟫ ^ 2) :
    ∑ i, Real.log (Real.cosh (β * ⟪η i, (ℝ ∙ e).orthogonalScaling s z⟫ + h)) -
        β * Fintype.card ι / 2 * ‖(ℝ ∙ e).orthogonalScaling s z‖ ^ 2 ≤
      Fintype.card ι * (Real.log (Real.cosh (β * m + h)) - β * m ^ 2 / 2) -
        β * (Fintype.card ι * ρ₀ ^ 2) / 16 -
        β * Fintype.card ι * (1 - β * (1 - m ^ 2)) / 16 *
          ‖(ℝ ∙ e).orthogonalScaling s z - m • e‖ ^ 2 +
        β * Fintype.card ι * (1 / 2 - 1 / 16) * (1 - s ^ 2) * (‖z‖ ^ 2 - ⟪e, z⟫ ^ 2) := by
  have hβ0 : 0 < β := by linarith
  have hm1 : m ≤ 1 := (hroot ▸ Real.tanh_lt_one _).le
  have ha1 : 1 - β * (1 - m ^ 2) ≤ 1 :=
    sub_le_self _ (mul_nonneg hβ0.le (sub_nonneg.2 (pow_le_one₀ hm.le hm1)))
  set w : E := (ℝ ∙ e).orthogonalScaling s z with hw
  obtain ⟨R, hR⟩ : ∃ R, R = √(‖z‖ ^ 2 - ⟪e, z⟫ ^ 2) := ⟨_, rfl⟩
  have hR2 : R ^ 2 = ‖z‖ ^ 2 - ⟪e, z⟫ ^ 2 := hR ▸ Real.sq_sqrt ((sq_nonneg ρ₀).trans hz2)
  have hR0 : 0 ≤ R := hR ▸ Real.sqrt_nonneg _
  have hρR : ρ₀ ≤ R := hR ▸ Real.le_sqrt_of_sq_le hz2
  rw [← hR2]
  -- the projection of `S z` on the axis
  have hp : |⟪e, w⟫| ≤ 2 := by
    have h1 : |⟪e, w - m • e⟫| ≤ ρ₀ := by
      refine (abs_real_inner_le_norm _ _).trans ?_
      rwa [he, one_mul, ← dist_eq_norm]
    rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, he] at h1
    rw [abs_le] at h1 ⊢
    constructor <;> linarith
  have hQ' := sum_sq_inner_sub_le_of_near_axis η he hηe hρ₀ (hρm.trans hm1) hρR hop hp (by
    rw [hw, Submodule.inner_orthogonalScaling_of_mem _ (Submodule.mem_span_singleton_self e),
      Submodule.norm_sq_orthogonalScaling_singleton he, hR2]
    linarith [mul_le_mul_of_nonneg_right hs ((sq_nonneg ρ₀).trans hz2), sq_nonneg ρ₀])
  have h1 := sum_log_cosh_sub_le_of_root η hβ hh hm hroot w
  have hpen : 0 ≤ β / 512 * ∑ i, min 1 ((⟪η i, w⟫ ^ 2 - m ^ 2) ^ 2) :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => le_min zero_le_one (sq_nonneg _))
  have h2 := mul_le_mul_of_nonneg_left hQ' (by positivity : 0 ≤ β / 2)
  have hBN : 0 ≤ β * Fintype.card ι := by positivity
  have hv : ‖w - m • e‖ ^ 2 ≤ R ^ 2 := by
    rw [← dist_eq_norm]
    exact pow_le_pow_left₀ dist_nonneg (hz1.trans hρR) 2
  have h3 : β * Fintype.card ι * (1 - β * (1 - m ^ 2)) / 16 * ‖w - m • e‖ ^ 2 ≤
      β * Fintype.card ι / 16 * R ^ 2 := by
    refine mul_le_mul ?_ hv (sq_nonneg _) (by positivity)
    exact div_le_div_of_nonneg_right (mul_le_of_le_one_right hBN ha1) (by norm_num)
  have h4 : β * Fintype.card ι * (7 / 32) * R ^ 2 ≤
      β * Fintype.card ι * (1 / 2 - 1 / 16) * (1 - s ^ 2) * R ^ 2 := by
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg R)
    rw [mul_assoc (β * Fintype.card ι)]
    exact mul_le_mul_of_nonneg_left (by linarith) hBN
  have h5 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hρ₀.le hρR 2) hBN
  have h6 := mul_nonneg hBN (sq_nonneg R)
  linarith

/-- **Points far from the axis with image near `m e`, fixed rows.** There is a universal `L ≥ 1`
such that the following holds. Let `η` be rows with a unit vector `e` with `⟪η i, e⟫ = 1`, with the
row-norm conditions of (4.71) and with `‖∑ i, (η i ⊗ η i - id)‖ ≤ N ρ₀ / 40`. Let `β ≥ 1`, `h ≥ 0`,
`m = tanh (β m + h) > 0`, `0 < ρ₀ ≤ m`, `dim E ≤ N m⁴` and `dim E ≤ N ρ₀² / L`. Let `0 ≤ s`,
`s² ≤ 1 / 2` and `S = (ℝ ∙ e).orthogonalScaling s`. Then the smoothed Gibbs measure for the rows
`S (η i)` gives to the points `z` with `S z` at distance at most `ρ₀` from `m e` and `z` at distance
at least `ρ₀` from the axis a mass at most `(2 / m) exp (-N ρ₀² / 32)`. -/
theorem exists_const_measureReal_scaledRows_offAxis_le :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ {ι : Type u} {E : Type v} [Fintype ι]
      [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
      [MeasurableSpace E] [BorelSpace E] (η : ι → E) {β : ℝ}, 1 ≤ β → 0 < Fintype.card ι →
      ∀ {h m ρ₀ : ℝ}, 0 ≤ h → 0 < m → 0 < ρ₀ → ρ₀ ≤ m → ∀ {e : E}, ‖e‖ = 1 →
      (∀ i, ⟪η i, e⟫ = 1) → Real.tanh (β * m + h) = m →
      Fintype.card ι * (finrank ℝ E : ℝ) ≤ ∑ i, ‖η i‖ ^ 2 →
      ∑ i, ‖η i‖ ^ 4 ≤ Fintype.card ι * (finrank ℝ E : ℝ) ^ 2 →
      ‖∑ i, ((innerSL ℝ (η i)).smulRight (η i) - ContinuousLinearMap.id ℝ E)‖ ≤
        Fintype.card ι * ρ₀ / 40 →
      (finrank ℝ E : ℝ) ≤ Fintype.card ι * m ^ 4 →
      (finrank ℝ E : ℝ) ≤ Fintype.card ι * ρ₀ ^ 2 / L → ∀ {s : ℝ}, 0 ≤ s → s ^ 2 ≤ 1 / 2 →
      (hopfieldSmoothedGibbs β (fun _ => h) fun i => (ℝ ∙ e).orthogonalScaling s (η i)).real
          {z | dist ((ℝ ∙ e).orthogonalScaling s z) (m • e) ≤ ρ₀ ∧ ρ₀ ^ 2 ≤ ‖z‖ ^ 2 - ⟪e, z⟫ ^ 2} ≤
        2 / m * Real.exp (-(Fintype.card ι * ρ₀ ^ 2 / 32)) := by
  obtain ⟨L, hL0, hL⟩ := exists_const_measureReal_scaledRows_smoothedGibbs_le.{u, v}
  refine ⟨max 1 (256 * L), le_max_left _ _, ?_⟩
  intro ι E _ _ _ _ _ _ η β hβ hN h m ρ₀ hh hm hρ₀ hρm e he hηe hroot hrow2 hrow4 hop hα hload s
    hs0 hs
  have hβ0 : 0 < β := by linarith
  have hm1 : m ≤ 1 := (hroot ▸ Real.tanh_lt_one _).le
  have hs1 : s ≤ 1 := by nlinarith
  have hmeas : MeasurableSet
      {z : E | dist ((ℝ ∙ e).orthogonalScaling s z) (m • e) ≤ ρ₀ ∧ ρ₀ ^ 2 ≤ ‖z‖ ^ 2 - ⟪e, z⟫ ^ 2} :=
    ((isClosed_le (f := fun z : E => dist ((ℝ ∙ e).orthogonalScaling s z) (m • e)) (by fun_prop)
      continuous_const).inter (isClosed_le (g := fun z : E => ‖z‖ ^ 2 - ⟪e, z⟫ ^ 2)
        continuous_const (by fun_prop))).measurableSet
  have hmain := hL η hβ0 hN hh hm he hηe hroot hrow2 hrow4 hα hs0 hs1 (c := m • e) (D := 16)
    (X := β * (Fintype.card ι * ρ₀ ^ 2) / 16) hmeas (by norm_num) fun z hz =>
      sum_log_cosh_scaledRows_le_of_offAxis η hβ hh hm hroot he hηe hρ₀ hρm hs hop hz.1 hz.2
  refine hmain.trans ?_
  rw [mul_assoc]
  refine mul_le_mul (sqrt_sq_add_div_le hs0 hs1 hm hm1
    (Real.two_thirds_mul_sq_le_one_sub_mul_one_sub_sq_of_root hβ0 hh hm hroot)) ?_ (by positivity)
    (by positivity)
  rw [Real.rpow_def_of_pos (by positivity), ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have hd0 : 0 ≤ (finrank ℝ E : ℝ) := Nat.cast_nonneg _
  have hNρ : 0 ≤ Fintype.card ι * ρ₀ ^ 2 := by positivity
  have h1 : (finrank ℝ E : ℝ) * (256 * L) ≤ Fintype.card ι * ρ₀ ^ 2 :=
    (mul_le_mul_of_nonneg_left (le_max_right 1 _) hd0).trans
      ((le_div_iff₀ (lt_of_lt_of_le one_pos (le_max_left _ _))).1 hload)
  have h2 : Real.log (L * 16) * ((finrank ℝ E : ℝ) / 2) ≤ L * 16 * ((finrank ℝ E : ℝ) / 2) :=
    mul_le_mul_of_nonneg_right (Real.log_le_self (by positivity)) (by positivity)
  linarith [mul_le_mul_of_nonneg_right hβ hNρ]

/-- **Points far from the pivot axis with image near `m e_{k₀}`: the expected mass.** There is a
universal `L ≥ 1` such that the following holds. Let the first pattern be one and the other entries
independent uniform signs, `β ≥ 1`, `h ≥ 0`, `m = tanh (β m + h) > 0`, `0 < ρ₀ ≤ m` and
`M ≤ N ρ₀² m² / L`. Let `0 ≤ s` with `s² ≤ 1 / 2`, and let `S` fix `e_{k₀}` and multiply the other
coordinates by `s`. The smoothed Gibbs measure for the rows `S (η i)` gives to the points `z` with
`S z` at distance at most `ρ₀` from `m e_{k₀}` and `z` at distance at least `ρ₀` from the axis an
expected mass at most `4 exp (-6 N (ρ₀ / 51200)²) + (2 / m) exp (-N ρ₀² / 32)`. -/
theorem exists_const_integral_measureReal_smoothedGibbs_offAxis_le :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ {Ω : Type w} {ι : Type u} {κ : Type v} [MeasurableSpace Ω]
      {P : Measure Ω} [IsProbabilityMeasure P] [Fintype ι] [Fintype κ] [DecidableEq κ] (k₀ : κ)
      {ζ : ι × κ → Ω → ℤˣ}, IsPivotSignArray k₀ ζ P →
      ∀ {β h m ρ₀ : ℝ}, 1 ≤ β → 0 ≤ h → 0 < m → 0 < ρ₀ → ρ₀ ≤ m →
      Real.tanh (β * m + h) = m → 0 < Fintype.card ι →
      (Fintype.card κ : ℝ) ≤ Fintype.card ι * ρ₀ ^ 2 * m ^ 2 / L →
      ∀ {s : ℝ}, 0 ≤ s → s ^ 2 ≤ 1 / 2 →
      ∫ ω, (hopfieldSmoothedGibbs β (fun _ => h) mappedPatternRows[
          orthogonalScaling (ℝ ∙ EuclideanSpace.single k₀ (1 : ℝ)) s; ζ, ω]).real
          {z | dist (orthogonalScaling (ℝ ∙ EuclideanSpace.single k₀ (1 : ℝ)) s z)
              (m • EuclideanSpace.single k₀ (1 : ℝ)) ≤ ρ₀ ∧
            ρ₀ ^ 2 ≤ ‖z‖ ^ 2 - ⟪EuclideanSpace.single k₀ (1 : ℝ), z⟫ ^ 2} ∂P ≤
        4 * Real.exp (-(6 * (Fintype.card ι * (ρ₀ / 51200) ^ 2))) +
          2 / m * Real.exp (-(Fintype.card ι * ρ₀ ^ 2 / 32)) := by
  obtain ⟨L, hL1, hL⟩ := exists_const_measureReal_scaledRows_offAxis_le.{u, v}
  refine ⟨max L (51200 ^ 2), hL1.trans (le_max_left _ _), ?_⟩
  intro Ω ι κ mΩ P _ _ _ _ k₀ ζ hζ β h m ρ₀ hβ hh hm hρ₀ hρm hroot hN hload s hs0 hs
  have hm1 : m ≤ 1 := (hroot ▸ Real.tanh_lt_one _).le
  have hL0 : 0 < L := by linarith
  have hNρ : 0 ≤ Fintype.card ι * ρ₀ ^ 2 := by positivity
  have hle : Fintype.card ι * ρ₀ ^ 2 * m ^ 2 ≤ Fintype.card ι * ρ₀ ^ 2 :=
    mul_le_of_le_one_right hNρ (pow_le_one₀ hm.le hm1)
  have hload1 : (Fintype.card κ : ℝ) ≤ Fintype.card ι * ρ₀ ^ 2 / L :=
    hload.trans (div_le_div₀ hNρ hle hL0 (le_max_left _ _))
  have hload2 : (Fintype.card κ : ℝ) ≤ Fintype.card ι * (ρ₀ / 51200) ^ 2 := by
    rw [div_pow, ← mul_div_assoc]
    exact hload.trans (div_le_div₀ hNρ hle (by norm_num) (le_max_right _ _))
  have hload3 : (Fintype.card κ : ℝ) ≤ Fintype.card ι * m ^ 4 := by
    refine (hload.trans (div_le_self (by positivity) (hL1.trans (le_max_left _ _)))).trans ?_
    rw [mul_assoc, show m ^ 4 = m ^ 2 * m ^ 2 by ring]
    gcongr
  have hop := measureReal_opNorm_sum_rankOne_sub_id_gt_le_of_load k₀ hζ
    (a := ρ₀ / 51200) (by positivity) (by linarith) hload2
  have hmeas : MeasurableSet {z : EuclideanSpace ℝ κ |
      dist (orthogonalScaling (ℝ ∙ EuclideanSpace.single k₀ (1 : ℝ)) s z)
        (m • EuclideanSpace.single k₀ (1 : ℝ)) ≤ ρ₀ ∧
      ρ₀ ^ 2 ≤ ‖z‖ ^ 2 - ⟪EuclideanSpace.single k₀ (1 : ℝ), z⟫ ^ 2} :=
    ((isClosed_le (f := fun z : EuclideanSpace ℝ κ =>
      dist (orthogonalScaling (ℝ ∙ EuclideanSpace.single k₀ (1 : ℝ)) s z)
        (m • EuclideanSpace.single k₀ (1 : ℝ))) (by fun_prop) continuous_const).inter
      (isClosed_le (g := fun z : EuclideanSpace ℝ κ =>
        ‖z‖ ^ 2 - ⟪EuclideanSpace.single k₀ (1 : ℝ), z⟫ ^ 2) continuous_const
        (by fun_prop))).measurableSet
  have h1 := integral_measureReal_hopfieldSmoothedGibbs_le_measureReal_lt_add (P := P)
    (aemeasurable_pivot_array k₀ hζ.apply_pivot hζ.aemeasurable) (by linarith : 0 < β) hN
    (fun _ => h) (fun a i => orthogonalScaling (ℝ ∙ EuclideanSpace.single k₀ (1 : ℝ)) s
      (WithLp.toLp 2 fun k => ((a (i, k) : ℤ) : ℝ) : EuclideanSpace ℝ κ)) hmeas
    (δ := 2 / m * Real.exp (-(Fintype.card ι * ρ₀ ^ 2 / 32))) (by positivity)
  refine h1.trans (add_le_add ((measureReal_mono fun ω hω => ?_).trans hop) le_rfl)
  by_contra hnot
  rw [Set.mem_ofPred_eq, not_lt] at hnot
  obtain ⟨-, hrow2, hrow4, hηe⟩ := sign_rows_conditions (fun i k => ζ (i, k) ω) (hζ.apply_pivot · ω)
    patternRows[ζ, ω] fun i => rfl
  exact absurd hω (not_lt.2 (hL patternRows[ζ, ω] hβ hN hh hm hρ₀ hρm (by simp) hηe hroot hrow2
    hrow4 (hnot.trans_eq (by ring)) (by rwa [finrank_euclideanSpace])
    (by rwa [finrank_euclideanSpace]) hs0 hs))

end SpinGlasses
