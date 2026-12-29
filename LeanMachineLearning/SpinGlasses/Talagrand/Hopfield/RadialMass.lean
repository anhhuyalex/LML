/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Tilted.QuadraticTilt
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Moment.MeanLeTail
import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.LocalConvexity
import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.LogWeightUpperBounds
import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.ScaledMassBound
public import LeanMachineLearning.ForMathlib.Analysis.InnerProductSpace.OrthogonalScaling
public import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.GaussianConvolution
public import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.PivotSignArray
import LeanMachineLearning.ForMathlib.Analysis.InnerProductSpace.RankOne
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.TanhRootEstimates
import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.PatternConcentration

/-!
# The mass of the smoothed Hopfield Gibbs measure outside the ball of radius `2 m`

Talagrand, Section 4.3, Proposition 4.3.6. With
`ψ z = ∑ i, log cosh (β ⟪η i, z⟫ + h) - β N ‖z‖² / 2`, `N = card ι`, `a = 1 - β (1 - m²)` and
`b = log cosh (β m + h) - β m² / 2` for a positive root `m = tanh (β m + h)`:

* `SpinGlasses.exists_const_measureReal_scaledRows_far_le`: on the event (4.76) that the row Gram
  form is at most `(1 + a / 8) N ‖z‖²`, and for a small load `d ≤ N m⁴ / L`, the mass of
  `{‖z‖ ≥ 2 m}` is at most `exp (-N m⁴ / 24)`;
* `SpinGlasses.exists_const_measureReal_far_mass_gt_le`: **Proposition 4.3.6** for the smoothed
  Gibbs measure of the Hopfield model with independent sign patterns: the mass of `{‖z‖ ≥ 2 m}`
  exceeds `exp (-N m⁴ / 24)` with probability at most `4 exp (-6 N (m² / 15360)²)`.

All statements are for the rows `S (η i)`, where `S = (ℝ ∙ e).orthogonalScaling s` fixes the pivot
direction `e` and multiplies its orthogonal complement by `s ∈ [0, 1]`, and for the set
`{‖S z‖ ≥ 2 m}`. The bounds have the additional factor `√(s² + (1 - s²) / a)`, which is `1` for
`s = 1`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Module Set
open Submodule (orthogonalScaling)
open scoped InnerProductSpace RealInnerProductSpace

universe u v w

namespace SpinGlasses

/-- Numerics of the far-mass bound: `a ≥ 2 m² / 3`, `β ≥ 1`, `12 ℓ ≤ L` and `d L ≤ N m⁴` give
`-(N β a m² / 8) + (d / 2) ℓ ≤ -(N m⁴ / 24)`. -/
private theorem neg_mul_add_le_neg_div {N m β a d L ℓ : ℝ} (hN : 0 ≤ N) (hβ : 1 ≤ β)
    (ha : 2 / 3 * m ^ 2 ≤ a) (hd : 0 ≤ d) (hℓL : 12 * ℓ ≤ L)
    (hdL : d * L ≤ N * m ^ 4) :
    -(N * β * a * m ^ 2 / 8) + d / 2 * ℓ ≤ -(N * m ^ 4 / 24) := by
  have ha0 : 0 ≤ a := le_trans (by positivity) ha
  have hβa : 2 / 3 * m ^ 2 ≤ β * a := by nlinarith [mul_nonneg (sub_nonneg.2 hβ) ha0]
  have h2 := mul_le_mul_of_nonneg_left hβa (by positivity : 0 ≤ N * m ^ 2)
  have h3 := mul_le_mul_of_nonneg_left hℓL hd
  linarith

/-- **The far mass is exponentially small (Proposition 4.3.6, deterministic part).** There is a
universal `L ≥ 1` such that for `β ≥ 1`, `h ≥ 0`, a root `m = tanh (β m + h) > 0`, rows with a
common unit direction `e` (`⟪η i, e⟫ = 1`), `N d ≤ ∑ ‖η i‖²`, `∑ ‖η i‖⁴ ≤ N d²`, the small load
`d ≤ N m⁴ / L`, and the Gram bound (4.76) `∑ i, ⟪η i, z⟫² ≤ (1 + a / 8) N ‖z‖²` for all `z`, where
`a = 1 - β (1 - m²)`, the following holds. For `0 ≤ s ≤ 1` and `S = (ℝ ∙ e).orthogonalScaling s`,
the smoothed Gibbs measure for the rows `S (η i)` gives to `{z | 2 m ≤ ‖S z‖}` at most the mass
`√(s² + (1 - s²) / a) exp (-N m⁴ / 24)`. The book has `s = 1`, where the square root is `1`. -/
theorem exists_const_measureReal_scaledRows_far_le :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ {ι : Type u} {E : Type v} [Fintype ι]
      [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
      [MeasurableSpace E] [BorelSpace E] (η : ι → E) {β : ℝ}, 1 ≤ β → 0 < Fintype.card ι →
      ∀ {h m : ℝ}, 0 ≤ h → 0 < m → ∀ {e : E}, ‖e‖ = 1 → (∀ i, ⟪η i, e⟫ = 1) →
      Real.tanh (β * m + h) = m →
      Fintype.card ι * (finrank ℝ E : ℝ) ≤ ∑ i, ‖η i‖ ^ 2 →
      ∑ i, ‖η i‖ ^ 4 ≤ Fintype.card ι * (finrank ℝ E : ℝ) ^ 2 →
      (finrank ℝ E : ℝ) ≤ Fintype.card ι * m ^ 4 / L →
      (∀ z : E, ∑ i, ⟪η i, z⟫ ^ 2 ≤
        (1 + (1 - β * (1 - m ^ 2)) / 8) * Fintype.card ι * ‖z‖ ^ 2) →
      ∀ {s : ℝ}, 0 ≤ s → s ≤ 1 →
      (hopfieldSmoothedGibbs β (fun _ => h) fun i => (ℝ ∙ e).orthogonalScaling s (η i)).real
          {z | 2 * m ≤ ‖(ℝ ∙ e).orthogonalScaling s z‖} ≤
        √(s ^ 2 + (1 - s ^ 2) / (1 - β * (1 - m ^ 2))) *
          Real.exp (-(Fintype.card ι * m ^ 4 / 24)) := by
  obtain ⟨L₀, hL₀, hL₀h⟩ := exists_const_measureReal_scaledRows_smoothedGibbs_le
  set ℓ : ℝ := max 0 (Real.log (L₀ * 32)) with hℓ
  refine ⟨max 1 (12 * ℓ), le_max_left _ _, ?_⟩
  intro ι E _ _ _ _ _ _ η β hβ hN h m hh hm e he hηe hroot hrow2 hrow4 hα hgram s hs0 hs1
  have hβ0 : 0 < β := by linarith
  have hNr : (0 : ℝ) < Fintype.card ι := by exact_mod_cast hN
  have ha23 : 2 / 3 * m ^ 2 ≤ 1 - β * (1 - m ^ 2) :=
    Real.two_thirds_mul_sq_le_one_sub_mul_one_sub_sq_of_root hβ0 hh hm hroot
  have hs2 : 0 ≤ 1 - s ^ 2 := by nlinarith
  have hL1 : 1 ≤ max 1 (12 * ℓ) := le_max_left _ _
  have hα' : (finrank ℝ E : ℝ) ≤ Fintype.card ι * m ^ 4 :=
    hα.trans (div_le_self (by positivity) hL1)
  have hmeas : MeasurableSet {z : E | 2 * m ≤ ‖(ℝ ∙ e).orthogonalScaling s z‖} :=
    (isClosed_le continuous_const (by fun_prop)).measurableSet
  have hmain := hL₀h η hβ0 hN hh hm he hηe hroot hrow2 hrow4 hα' hs0 hs1 (c := 0) (D := 32)
    (X := Fintype.card ι * β * (1 - β * (1 - m ^ 2)) * m ^ 2 / 8) hmeas (by norm_num) fun z hz => by
      have hp := sum_log_cosh_sub_le_of_root_of_two_mul_le_norm η hβ0 hh hm hroot hN hz (hgram _)
      have h4m : (2 * m) ^ 2 ≤ ‖(ℝ ∙ e).orthogonalScaling s z‖ ^ 2 :=
        pow_le_pow_left₀ (by positivity) hz 2
      have hc : 0 ≤ Fintype.card ι * β * (1 - β * (1 - m ^ 2)) :=
        mul_nonneg (by positivity) ((by positivity : 0 ≤ 2 / 3 * m ^ 2).trans ha23)
      have hq : 0 ≤ β * Fintype.card ι * (1 / 2 - 1 / 32) * (1 - s ^ 2) *
          (‖z‖ ^ 2 - ⟪e, z⟫ ^ 2) := mul_nonneg (mul_nonneg (by positivity) hs2)
        (sub_nonneg.2 (sq_inner_le_norm_sq_of_norm_eq_one he z))
      rw [sub_zero]
      linarith [mul_le_mul_of_nonneg_left h4m hc]
  refine hmain.trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
  rw [Real.rpow_def_of_pos (by positivity), ← Real.exp_add]
  refine Real.exp_le_exp.2 (le_trans ?_ (neg_mul_add_le_neg_div hNr.le hβ ha23
    (Nat.cast_nonneg (finrank ℝ E)) (le_max_right 1 (12 * ℓ))
    ((le_div_iff₀ (by linarith)).1 hα)))
  rw [add_comm]
  exact add_le_add_right ((mul_comm _ _).trans_le
    (mul_le_mul_of_nonneg_left (le_max_right 0 _) (by positivity))) _

/-- **Proposition 4.3.6 (tail form).** There is a universal `L ≥ 1` such that the following holds.
Let `ζ : ι × κ → Ω → ℤˣ` have the first pattern `k₀` identically one and the other entries
independent uniform signs, with rows `η i ω = (ζ (i, k))ₖ`. Let `β ≥ 1`, `h ≥ 0` and `m = tanh (β m
+ h) > 0`, and suppose `M ≤ N m⁴ / L` (`N = |ι|`, `M = |κ|`). Let `0 ≤ s ≤ 1`, let `S` fix `e_{k₀}`
and multiply the other coordinates by `s`, and let `a = 1 - β (1 - m²)`. Then the smoothed Gibbs
measure for the rows `S (η i)` gives to `{z | 2 m ≤ ‖S z‖}` more than `√(s² + (1 - s²) / a) exp (-N
m⁴ / 24)` with probability at most `4 exp (-6 N (m² / 15360)²)`. -/
theorem exists_const_measureReal_far_mass_gt_le :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ {Ω : Type w} {ι : Type u} {κ : Type v} [MeasurableSpace Ω]
      {P : Measure Ω} [IsProbabilityMeasure P] [Fintype ι] [Fintype κ] [DecidableEq κ] (k₀ : κ)
      {ζ : ι × κ → Ω → ℤˣ}, IsPivotSignArray k₀ ζ P →
      ∀ {β h m : ℝ}, 1 ≤ β → 0 ≤ h → 0 < m → Real.tanh (β * m + h) = m →
      0 < Fintype.card ι → (Fintype.card κ : ℝ) ≤ Fintype.card ι * m ^ 4 / L →
      ∀ {s : ℝ}, 0 ≤ s → s ≤ 1 →
      P.real {ω | √(s ^ 2 + (1 - s ^ 2) / (1 - β * (1 - m ^ 2))) *
          Real.exp (-(Fintype.card ι * m ^ 4 / 24)) <
        (hopfieldSmoothedGibbs β (fun _ => h) mappedPatternRows[
            orthogonalScaling (ℝ ∙ EuclideanSpace.single k₀ (1 : ℝ)) s; ζ, ω]).real
          {z | 2 * m ≤ ‖orthogonalScaling (ℝ ∙ EuclideanSpace.single k₀ (1 : ℝ)) s z‖}} ≤
        4 * Real.exp (-(6 * (Fintype.card ι * (m ^ 2 / 15360) ^ 2))) := by
  obtain ⟨L₁, hL₁1, hL₁⟩ := exists_const_measureReal_scaledRows_far_le.{u, v}
  refine ⟨max L₁ (15360 ^ 2), hL₁1.trans (le_max_left _ _), ?_⟩
  intro Ω ι κ mΩ P _ _ _ _ k₀ ζ hζ β h m hβ hh hm hroot hN hload s hs0 hs1
  have hβ0 : 0 < β := by linarith
  have hNr : (0 : ℝ) < Fintype.card ι := by exact_mod_cast hN
  set N : ℝ := (Fintype.card ι : ℝ) with hNdef
  set a' : ℝ := m ^ 2 / 15360 with ha'
  have hm1 : m < 1 := hroot ▸ Real.tanh_lt_one _
  have ha'0 : 0 < a' := by positivity
  have ha'1 : a' ≤ 1 := by
    rw [ha']
    linarith only [pow_le_one₀ (n := 2) hm.le hm1.le]
  have hL₁0 : 0 < L₁ := by linarith
  have hL₁' : (Fintype.card κ : ℝ) ≤ N * m ^ 4 / L₁ :=
    hload.trans (div_le_div_of_nonneg_left (by positivity) hL₁0 (le_max_left _ _))
  have hL₂ : (Fintype.card κ : ℝ) ≤ N * a' ^ 2 := by
    refine hload.trans ?_
    rw [ha', div_pow, ← mul_div_assoc, show (m ^ 2) ^ 2 = m ^ 4 by ring]
    exact div_le_div_of_nonneg_left (by positivity) (by norm_num) (le_max_right _ _)
  have hA55 := measureReal_opNorm_sum_rankOne_sub_id_gt_le_of_load k₀ hζ ha'0 ha'1 hL₂
  refine le_trans (measureReal_mono ?_) hA55
  intro ω hω
  by_contra hnot
  simp only [Set.mem_ofPred_eq, not_lt] at hnot
  set rows : ι → EuclideanSpace ℝ κ := fun i => WithLp.toLp 2 fun k => (((ζ (i, k) ω : ℤˣ) : ℤ) : ℝ)
    with hrows
  have ha23 : 2 / 3 * m ^ 2 ≤ 1 - β * (1 - m ^ 2) :=
    Real.two_thirds_mul_sq_le_one_sub_mul_one_sub_sq_of_root hβ0 hh hm hroot
  have hcoef : 1280 * (N * a') ≤ N * (1 - β * (1 - m ^ 2)) / 8 := by
    rw [ha']
    linarith only [mul_le_mul_of_nonneg_left ha23 hNr.le, hNr, mul_nonneg hNr.le (sq_nonneg m)]
  have hgram : ∀ z : EuclideanSpace ℝ κ, ∑ i, ⟪rows i, z⟫ ^ 2 ≤
      (1 + (1 - β * (1 - m ^ 2)) / 8) * N * ‖z‖ ^ 2 := fun z => by
    have h1 := sum_sq_inner_le_of_norm_sum_rankOne_sub_id_le rows Finset.univ
      (t := 1280 * (N * a')) hnot z
    rw [Finset.card_univ] at h1
    refine h1.trans ?_
    linarith only [mul_le_mul_of_nonneg_right hcoef (sq_nonneg ‖z‖)]
  obtain ⟨-, hrow2, hrow4, hηe⟩ := sign_rows_conditions (fun i k => ζ (i, k) ω) (hζ.apply_pivot · ω)
    rows fun i => rfl
  exact absurd hω (not_lt.2 (hL₁ rows hβ hN hh hm (e := EuclideanSpace.single k₀ (1 : ℝ))
    (by simp) hηe hroot hrow2 hrow4 (by rwa [finrank_euclideanSpace]) hgram hs0 hs1))

/-- **Proposition 4.3.6 (expected-mass form, `E Ḡ(A) ≤ K exp (-N / K)`).** In the setting of
`exists_const_measureReal_far_mass_gt_le`, if moreover every `ζ p` is measurable, the expected
smoothed Gibbs mass of `{z | 2 m ≤ ‖S z‖}` for the rows `S (η i)` is at most
`4 exp (-6 N (m² / 15360)²) + √(s² + (1 - s²) / a) exp (-N m⁴ / 24)`. -/
theorem exists_const_integral_measureReal_far_mass_le :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ {Ω : Type w} {ι : Type u} {κ : Type v} [MeasurableSpace Ω]
      {P : Measure Ω} [IsProbabilityMeasure P] [Fintype ι] [Fintype κ] [DecidableEq κ] (k₀ : κ)
      {ζ : ι × κ → Ω → ℤˣ}, IsPivotSignArray k₀ ζ P →
      ∀ {β h m : ℝ}, 1 ≤ β → 0 ≤ h → 0 < m → Real.tanh (β * m + h) = m →
      0 < Fintype.card ι → (Fintype.card κ : ℝ) ≤ Fintype.card ι * m ^ 4 / L →
      ∀ {s : ℝ}, 0 ≤ s → s ≤ 1 →
      ∫ ω, (hopfieldSmoothedGibbs β (fun _ => h) mappedPatternRows[
          orthogonalScaling (ℝ ∙ EuclideanSpace.single k₀ (1 : ℝ)) s; ζ, ω]).real
          {z | 2 * m ≤ ‖orthogonalScaling (ℝ ∙ EuclideanSpace.single k₀ (1 : ℝ)) s z‖} ∂P ≤
        4 * Real.exp (-(6 * (Fintype.card ι * (m ^ 2 / 15360) ^ 2))) +
          √(s ^ 2 + (1 - s ^ 2) / (1 - β * (1 - m ^ 2))) * Real.exp (-(Fintype.card ι * m ^ 4 / 24))
              := by
  obtain ⟨L, hL1, hL⟩ := exists_const_measureReal_far_mass_gt_le.{u, v, w}
  refine ⟨L, hL1, ?_⟩
  intro Ω ι κ mΩ P _ _ _ _ k₀ ζ hζ β h m hβ hh hm hroot hN hload s hs0 hs1
  have hβ0 : 0 < β := by linarith
  have htail := hL k₀ hζ hβ hh hm hroot hN hload hs0 hs1
  have hmeas : MeasurableSet {z : EuclideanSpace ℝ κ |
      2 * m ≤ ‖orthogonalScaling (ℝ ∙ EuclideanSpace.single k₀ (1 : ℝ)) s z‖} :=
    (isClosed_le continuous_const (by fun_prop)).measurableSet
  have h1 := integral_measureReal_hopfieldSmoothedGibbs_le_measureReal_lt_add (P := P)
    (aemeasurable_pivot_array k₀ hζ.apply_pivot hζ.aemeasurable) hβ0 hN
    (fun _ => h) (fun a i => orthogonalScaling (ℝ ∙ EuclideanSpace.single k₀ (1 : ℝ)) s
      (WithLp.toLp 2 fun k => ((a (i, k) : ℤ) : ℝ) : EuclideanSpace ℝ κ)) hmeas
    (δ := √(s ^ 2 + (1 - s ^ 2) / (1 - β * (1 - m ^ 2))) *
      Real.exp (-(Fintype.card ι * m ^ 4 / 24))) (by positivity)
  linarith [htail]

end SpinGlasses
