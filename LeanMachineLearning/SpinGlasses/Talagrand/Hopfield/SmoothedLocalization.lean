/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.ExternalFieldSelection
import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.OffAxisMass
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Units
public import LeanMachineLearning.ForMathlib.Analysis.InnerProductSpace.OrthogonalScaling
public import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.GaussianConvolution
public import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.PivotSignArray
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.ExponentialRate
import LeanMachineLearning.ForMathlib.MeasureTheory.Group.ConvolutionSetBound
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.StandardVector.ScaledStdGaussianTail
import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.PatternConcentration

/-!
# The smoothed Gibbs measure near the selected state (Talagrand (4.125))

Talagrand, *Spin Glasses*, start of Section 4.5. With a positive external field, Theorem 4.4.4 puts
the magnetization law `G'` in the ball of radius `ρ₀` around `m e₁`, and (4.55) puts the Gaussian
`γ` of variance `1 / (β N)` in the ball of radius `ρ₀` around `0`. So `Ḡ = G' ∗ γ` lies in the ball
of radius `2 ρ₀` around `m e₁`, outside an exponentially small expected mass.

The statements are for the rows `S (η i)`, where `S` fixes `e₁` and multiplies the other coordinates
by `s ∈ [0, 1]`, with constants that do not depend on `s`. The argument of the book bounds the image
`S z`. For `s² ≥ 1 / 2` this controls `z`, and for `s² ≤ 1 / 2` the remaining points are far from
the axis and are controlled by `exists_const_integral_measureReal_smoothedGibbs_offAxis_le`.

* `SpinGlasses.measureReal_smoothedGibbs_dist_map_ge_le`: the convolution step, for fixed rows.
* `SpinGlasses.measureReal_smoothedGibbs_dist_axis_ge_le`: the reduction to the image `S z` and to
  the points far from the axis, for fixed rows
  (`SpinGlasses.integral_measureReal_smoothedGibbs_dist_axis_ge_le`: its disorder average).
* `SpinGlasses.exists_const_integral_measureReal_smoothedGibbs_notNear_le`: the step before (4.125),
  for any radius `2 ρ₀` with `0 < ρ₀ ≤ m` and load `M ≤ N ρ₀² m² / L`.
* `SpinGlasses.exists_const_integral_measureReal_smoothedGibbs_notNear_div_sqrt_le`: (4.125), the
  radius `m / (L √β)` for any given `L ≥ 1`, under the load `M ≤ N m⁴ / (L₀ L² β)`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Module
open Submodule (orthogonalScaling)
open scoped InnerProductSpace RealInnerProductSpace

namespace SpinGlasses

universe u v w

/-- **The image of the smoothed Gibbs measure near `m e_{k₀}`.** For fixed rows, a linear
contraction `S` and `β N > 0`, if `dim ≤ β N ρ₀² / 4` then the smoothed Gibbs mass of `{z | 2 ρ₀ ≤
dist (S z) c}` is at most the mass of `{x | ρ₀ ≤ dist (S x) c}` under the magnetization law plus
`exp (-β N ρ₀² / 8)`. -/
theorem measureReal_smoothedGibbs_dist_map_ge_le {ι E F : Type*} [Fintype ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F] [BorelSpace F]
    {β ρ₀ : ℝ} (hβN : 0 < β * Fintype.card ι) (hρ₀ : 0 ≤ ρ₀) (h : ι → ℝ) (x : ι → E)
    (S : E →L[ℝ] F) (hS : ∀ y, ‖S y‖ ≤ ‖y‖) (c : F)
    (hd : (finrank ℝ E : ℝ) ≤ β * Fintype.card ι * ρ₀ ^ 2 / 4) :
    (hopfieldSmoothedGibbs β h x).real {z | 2 * ρ₀ ≤ dist (S z) c} ≤
      (hopfieldMagnetizationGibbs β h x).real {z | ρ₀ ≤ dist (S z) c} +
        Real.exp (-(β * Fintype.card ι * ρ₀ ^ 2 / 8)) := by
  rw [hopfieldSmoothedGibbs_def, two_mul]
  exact (Measure.measureReal_conv_dist_map_ge_le _ _ (S : E →+ F) S.continuous.measurable hS c ρ₀
    ρ₀).trans (add_le_add le_rfl (measureReal_scaled_stdGaussian_norm_ge_le_exp hβN hρ₀ hd))

/-- **Points far from `t e` under the smoothed Gibbs measure, fixed rows.** Let
`S = (ℝ ∙ e).orthogonalScaling s` with `0 ≤ s ≤ 1`. The points `z` at distance at least `2 ρ₀` from
`t e` have an image `S z` at distance at least `ρ₀` from `t e`, or `s² ≤ 1 / 2` and `z` is at
distance at least `ρ₀` from the axis. The first set is bounded by
`measureReal_smoothedGibbs_dist_map_ge_le`. -/
theorem measureReal_smoothedGibbs_dist_axis_ge_le {ι E : Type*} [Fintype ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] {β ρ₀ s : ℝ} (hβN : 0 < β * Fintype.card ι) (hρ₀ : 0 ≤ ρ₀) (h : ι → ℝ)
    (x : ι → E) {e : E} (he : ‖e‖ = 1) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (t : ℝ)
    (hd : (finrank ℝ E : ℝ) ≤ β * Fintype.card ι * (ρ₀ / 2) ^ 2 / 4) :
    (hopfieldSmoothedGibbs β h x).real {z | 2 * ρ₀ ≤ dist z (t • e)} ≤
      (hopfieldMagnetizationGibbs β h x).real
          {z | ρ₀ / 2 ≤ dist ((ℝ ∙ e).orthogonalScaling s z) (t • e)} +
        Real.exp (-(β * Fintype.card ι * (ρ₀ / 2) ^ 2 / 8)) +
        (hopfieldSmoothedGibbs β h x).real {z | s ^ 2 ≤ 1 / 2 ∧
          dist ((ℝ ∙ e).orthogonalScaling s z) (t • e) ≤ ρ₀ ∧ ρ₀ ^ 2 ≤ ‖z‖ ^ 2 - ⟪e, z⟫ ^ 2} := by
  have h1 := measureReal_smoothedGibbs_dist_map_ge_le hβN (by positivity) h x
    ((ℝ ∙ e).orthogonalScaling s)
    (Submodule.norm_orthogonalScaling_le _ (abs_le.2 ⟨by linarith, hs1⟩)) (t • e) hd
  rw [mul_div_cancel₀ ρ₀ two_ne_zero] at h1
  refine (measureReal_mono fun z hz => ?_).trans
    ((measureReal_union_le _ _).trans (add_le_add h1 le_rfl))
  have h2 := Submodule.le_dist_orthogonalScaling_or (s := s) hρ₀
    (Submodule.smul_mem _ t (Submodule.mem_span_singleton_self e)) hz
  rwa [norm_sq_starProjection_unit_singleton he, Real.norm_eq_abs, sq_abs] at h2

/-- The disorder average of `measureReal_smoothedGibbs_dist_axis_ge_le` for the rows `S (η i)`,
where `S` fixes `e_{k₀}` and multiplies the other coordinates by `s ∈ [0, 1]`. -/
theorem integral_measureReal_smoothedGibbs_dist_axis_ge_le {Ω ι κ : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [Fintype ι] [Fintype κ] [DecidableEq κ] (k₀ : κ)
    {ζ : ι × κ → Ω → ℤˣ} (hpiv : ∀ i ω, ζ (i, k₀) ω = 1)
    (hm : ∀ q : {p : ι × κ // p.2 ≠ k₀}, AEMeasurable (ζ q.val) P) {β ρ₀ s : ℝ}
    (hβN : 0 < β * Fintype.card ι) (hρ₀ : 0 ≤ ρ₀) (h : ι → ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (t : ℝ)
    (hd : (Fintype.card κ : ℝ) ≤ β * Fintype.card ι * (ρ₀ / 2) ^ 2 / 4) :
    ∫ ω, (hopfieldSmoothedGibbs β h mappedPatternRows[
        orthogonalScaling (ℝ ∙ EuclideanSpace.single k₀ (1 : ℝ)) s; ζ, ω]).real
        {z | 2 * ρ₀ ≤ dist z (t • EuclideanSpace.single k₀ (1 : ℝ))} ∂P ≤
      ∫ ω, (hopfieldMagnetizationGibbs β h mappedPatternRows[
          orthogonalScaling (ℝ ∙ EuclideanSpace.single k₀ (1 : ℝ)) s; ζ, ω]).real
          {z | ρ₀ / 2 ≤ dist (orthogonalScaling (ℝ ∙ EuclideanSpace.single k₀ (1 : ℝ)) s z)
              (t • EuclideanSpace.single k₀ (1 : ℝ))} ∂P +
        Real.exp (-(β * Fintype.card ι * (ρ₀ / 2) ^ 2 / 8)) +
        ∫ ω, (hopfieldSmoothedGibbs β h mappedPatternRows[
              orthogonalScaling (ℝ ∙ EuclideanSpace.single k₀ (1 : ℝ)) s; ζ, ω]).real
          {z | s ^ 2 ≤ 1 / 2 ∧
          dist (orthogonalScaling (ℝ ∙ EuclideanSpace.single k₀ (1 : ℝ)) s z)
            (t • EuclideanSpace.single k₀ (1 : ℝ)) ≤ ρ₀ ∧
          ρ₀ ^ 2 ≤ ‖z‖ ^ 2 - ⟪EuclideanSpace.single k₀ (1 : ℝ), z⟫ ^ 2} ∂P := by
  have hint : ∀ (μ : (ι → EuclideanSpace ℝ κ) → Measure (EuclideanSpace ℝ κ))
      (A : Set (EuclideanSpace ℝ κ)),
      Integrable (fun ω => (μ mappedPatternRows[
          orthogonalScaling (ℝ ∙ EuclideanSpace.single k₀ (1 : ℝ)) s; ζ, ω]).real A) P := fun μ A =>
    integrable_comp_pivot_array k₀ hpiv hm
      (fun a : ι × κ → ℤˣ => (μ fun i => orthogonalScaling (ℝ ∙ EuclideanSpace.single k₀ (1 : ℝ)) s
        (WithLp.toLp 2 fun k => ((a (i, k) : ℤ) : ℝ) : EuclideanSpace ℝ κ)).real A)
  have hA := (hint (hopfieldMagnetizationGibbs β h) {z | ρ₀ / 2 ≤
    dist (orthogonalScaling (ℝ ∙ EuclideanSpace.single k₀ (1 : ℝ)) s z)
      (t • EuclideanSpace.single k₀ (1 : ℝ))}).add
    (integrable_const (Real.exp (-(β * Fintype.card ι * (ρ₀ / 2) ^ 2 / 8))))
  refine (integral_mono (hint (hopfieldSmoothedGibbs β h) _)
    (hA.add (hint (hopfieldSmoothedGibbs β h) _)) fun ω =>
      measureReal_smoothedGibbs_dist_axis_ge_le hβN hρ₀ h mappedPatternRows[
          orthogonalScaling (ℝ ∙ EuclideanSpace.single k₀ (1 : ℝ)) s; ζ, ω]
        (by simp) hs0 hs1 t (by rwa [finrank_euclideanSpace])).trans_eq ?_
  rw [integral_add' hA (hint _ _), integral_add' (hint _ _) (integrable_const _)]
  simp only [integral_const, probReal_univ, one_smul]

/-- **The smoothed Gibbs measure near `m e_{k₀}` (Talagrand, the step before (4.125)).** There is a
universal `L ≥ 1` such that for `0 < ρ₀ ≤ m`, `β ≥ 1`,
`h > 0` and the positive root `m = tanh (β m + h)` there is `K > 0` with the following property.
Let the first pattern be identically one, the other entries independent uniform signs, `N ≥ 1` and
`M ≤ N ρ₀² m² / L`. For every `s ∈ [0, 1]`, the smoothed Gibbs measure for the rows `S (η i)`, where
`S` fixes `e_{k₀}` and multiplies the other coordinates by `s`, gives expected mass at most
`K exp (-N / K)` to the set at distance at least `2 ρ₀` from `m e_{k₀}`. The book has `s = 1`. -/
theorem exists_const_integral_measureReal_smoothedGibbs_notNear_le :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ {m ρ₀ : ℝ}, 0 < m → 0 < ρ₀ → ρ₀ ≤ m → ∀ {β h : ℝ}, 1 ≤ β → 0 < h →
      Real.tanh (β * m + h) = m → ∃ K : ℝ, 0 < K ∧
      ∀ {Ω : Type w} {ι : Type u} {κ : Type v} [MeasurableSpace Ω]
      {P : Measure Ω} [IsProbabilityMeasure P] [Fintype ι] [Fintype κ] [DecidableEq κ] (k₀ : κ)
      {ζ : ι × κ → Ω → ℤˣ}, IsPivotSignArray k₀ ζ P →
      0 < Fintype.card ι → (Fintype.card κ : ℝ) ≤ Fintype.card ι * ρ₀ ^ 2 * m ^ 2 / L →
      ∀ {s : ℝ}, 0 ≤ s → s ≤ 1 →
      ∫ ω, (hopfieldSmoothedGibbs β (fun _ => h) mappedPatternRows[
          orthogonalScaling (ℝ ∙ EuclideanSpace.single k₀ (1 : ℝ)) s; ζ, ω]).real
          {z | 2 * ρ₀ ≤ dist z (m • EuclideanSpace.single k₀ (1 : ℝ))} ∂P ≤
        K * Real.exp (-(Fintype.card ι / K)) := by
  obtain ⟨L₀, hL₀1, hL₀⟩ :=
    exists_const_integral_measureReal_magnetizationGibbs_notNear_le.{u, v, w}
  obtain ⟨L₁, hL₁1, hL₁⟩ := exists_const_integral_measureReal_smoothedGibbs_offAxis_le.{u, v, w}
  refine ⟨max (16 * L₀) L₁, hL₁1.trans (le_max_right _ _),
    fun {m ρ₀} hm hρ₀ hρm {β h} hβ hh hroot => ?_⟩
  obtain ⟨K₁, hK₁0, hK₁⟩ := hL₀ hm (half_pos hρ₀) (by linarith) hβ hh hroot
  have hr : 0 < ρ₀ ^ 2 / 32 := by positivity
  obtain ⟨K, hK0, hK⟩ := Real.exists_add_le_mul_exp_neg_div
    (Real.exists_add_le_mul_exp_neg_div ⟨K₁, hK₁0, fun _ _ => le_rfl⟩
      (Real.exists_add_mul_mul_exp_neg_le hr zero_le_one le_rfl))
    (Real.exists_mul_exp_neg_div_ge_add zero_le_four (by positivity : 0 ≤ 2 / m)
      (by positivity : 0 < 6 * (ρ₀ / 51200) ^ 2) hr)
  refine ⟨K, hK0, ?_⟩
  intro Ω ι κ mΩ P _ _ _ _ k₀ ζ hζ hN hload s hs0 hs1
  have hNr : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 hN
  have hm1 : m ≤ 1 := (hroot ▸ Real.tanh_lt_one _).le
  have hload₀ : (Fintype.card κ : ℝ) ≤ Fintype.card ι * ρ₀ ^ 2 * m ^ 2 / (16 * L₀) :=
    hload.trans (div_le_div_of_nonneg_left (by positivity) (by linarith) (le_max_left _ _))
  have hload₁ : (Fintype.card κ : ℝ) ≤ Fintype.card ι * ρ₀ ^ 2 * m ^ 2 / L₁ :=
    hload.trans (div_le_div_of_nonneg_left (by positivity) (by linarith) (le_max_right _ _))
  have hload₂ : (Fintype.card κ : ℝ) ≤ Fintype.card ι * (ρ₀ / 2) ^ 2 * m ^ 2 / L₀ :=
    hload₀.trans ((le_mul_of_one_le_left (by positivity) (by norm_num : (1 : ℝ) ≤ 4)).trans_eq
      (by field_simp; ring))
  have hMρ : (Fintype.card κ : ℝ) ≤ β * Fintype.card ι * (ρ₀ / 2) ^ 2 / 4 := by
    refine hload₀.trans ((div_le_div_of_nonneg_left (by positivity) (by norm_num)
      (by linarith : (16 : ℝ) ≤ 16 * L₀)).trans ?_)
    linarith [mul_le_mul_of_nonneg_left ((pow_le_one₀ hm.le hm1).trans hβ : m ^ 2 ≤ β)
      (by positivity : 0 ≤ Fintype.card ι * ρ₀ ^ 2)]
  -- the points far from the axis with image near `m e`
  have hoff : ∫ ω, (hopfieldSmoothedGibbs β (fun _ => h) mappedPatternRows[
      orthogonalScaling (ℝ ∙ EuclideanSpace.single k₀ (1 : ℝ)) s; ζ, ω]).real
      {z | s ^ 2 ≤ 1 / 2 ∧ dist (orthogonalScaling (ℝ ∙ EuclideanSpace.single k₀ (1 : ℝ)) s z)
        (m • EuclideanSpace.single k₀ (1 : ℝ)) ≤ ρ₀ ∧
        ρ₀ ^ 2 ≤ ‖z‖ ^ 2 - ⟪EuclideanSpace.single k₀ (1 : ℝ), z⟫ ^ 2} ∂P ≤
      4 * Real.exp (-(6 * (Fintype.card ι * (ρ₀ / 51200) ^ 2))) +
        2 / m * Real.exp (-(Fintype.card ι * ρ₀ ^ 2 / 32)) := by
    by_cases hs : s ^ 2 ≤ 1 / 2
    · simp only [hs, true_and]
      exact hL₁ k₀ hζ hβ hh.le hm hρ₀ hρm hroot hN hload₁ hs0 hs
    · simp only [hs, false_and, Set.ofPred_false, measureReal_empty, integral_zero]
      positivity
  have hexp : Real.exp (-(β * Fintype.card ι * (ρ₀ / 2) ^ 2 / 8)) ≤
      Real.exp (-(ρ₀ ^ 2 / 32 * Fintype.card ι)) := by
    refine Real.exp_le_exp.2 (neg_le_neg ?_)
    have : 0 ≤ Fintype.card ι * ρ₀ ^ 2 := by positivity
    linarith [mul_le_mul_of_nonneg_right hβ this]
  refine (integral_measureReal_smoothedGibbs_dist_axis_ge_le k₀ hζ.apply_pivot
    hζ.aemeasurable (by positivity) hρ₀.le (fun _ => h) hs0 hs1 m hMρ).trans
    (((add_le_add (add_le_add (hK₁ k₀ hζ hN hload₂ hs0 hs1) hexp) hoff).trans_eq
      (by ring_nf)).trans (hK _ hNr.le))

/-- **Talagrand (4.125).** There is a universal `L₀ ≥ 1` such that for every `L ≥ 1`, `β ≥ 1`, `h >
0` and the positive root `m = tanh (β m + h)` there is `K > 0` with the following property. Let the
first pattern be identically one, the other entries independent uniform signs, `N ≥ 1` and `M ≤ N m⁴
/ (L₀ L² β)`. For every `s ∈ [0, 1]`, the smoothed Gibbs measure for the rows `S (η i)`, where `S`
fixes `e_{k₀}` and multiplies the other coordinates by `s`, gives expected mass at most `K exp (-N /
K)` to the set at distance at least `m / (L √β)` from `m e_{k₀}`. The book has `s = 1`. The radius
denominator `L` is chosen first, as Section 4.5 needs it small enough for the curvature theorem. -/
theorem exists_const_integral_measureReal_smoothedGibbs_notNear_div_sqrt_le :
    ∃ L₀ : ℝ, 1 ≤ L₀ ∧ ∀ {L : ℝ}, 1 ≤ L → ∀ {β h m : ℝ}, 1 ≤ β → 0 < h → 0 < m →
      Real.tanh (β * m + h) = m → ∃ K : ℝ, 0 < K ∧
      ∀ {Ω : Type w} {ι : Type u} {κ : Type v} [MeasurableSpace Ω]
      {P : Measure Ω} [IsProbabilityMeasure P] [Fintype ι] [Fintype κ] [DecidableEq κ] (k₀ : κ)
      {ζ : ι × κ → Ω → ℤˣ}, IsPivotSignArray k₀ ζ P →
      0 < Fintype.card ι → (Fintype.card κ : ℝ) ≤ Fintype.card ι * m ^ 4 / (L₀ * L ^ 2 * β) →
      ∀ {s : ℝ}, 0 ≤ s → s ≤ 1 →
      ∫ ω, (hopfieldSmoothedGibbs β (fun _ => h) mappedPatternRows[
          orthogonalScaling (ℝ ∙ EuclideanSpace.single k₀ (1 : ℝ)) s; ζ, ω]).real
          {z | m / (L * Real.sqrt β) ≤ dist z (m • EuclideanSpace.single k₀ (1 : ℝ))} ∂P ≤
        K * Real.exp (-(Fintype.card ι / K)) := by
  obtain ⟨L₁, hL₁1, hL₁⟩ := exists_const_integral_measureReal_smoothedGibbs_notNear_le.{u, v, w}
  refine ⟨4 * L₁, by linarith, fun {L} hL {β h m} hβ hh hm hroot => ?_⟩
  have hsβ : 1 ≤ Real.sqrt β := Real.one_le_sqrt.2 hβ
  have hLs : 0 < L * Real.sqrt β := by positivity
  set ρ₀ : ℝ := m / (2 * (L * Real.sqrt β)) with hρ₀
  have hρ₀0 : 0 < ρ₀ := by positivity
  have hρm : ρ₀ ≤ m := by
    rw [hρ₀, div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul hL hsβ zero_le_one (by linarith)]
  obtain ⟨K, hK0, hK⟩ := hL₁ hm hρ₀0 hρm hβ hh hroot
  refine ⟨K, hK0, ?_⟩
  intro Ω ι κ mΩ P _ _ _ _ k₀ ζ hζ hN hload s hs0 hs1
  have h2ρ : 2 * ρ₀ = m / (L * Real.sqrt β) := by rw [hρ₀]; field_simp
  rw [← h2ρ]
  refine hK k₀ hζ hN (hload.trans (le_of_eq ?_)) hs0 hs1
  have hsq : Real.sqrt β ^ 2 = β := Real.sq_sqrt (by linarith)
  simp only [hρ₀, div_pow, mul_pow, hsq]
  field_simp
  ring

end SpinGlasses
