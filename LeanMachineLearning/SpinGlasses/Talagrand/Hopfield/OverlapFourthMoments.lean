/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.LocalizedFourthMoment
import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.OverlapSecondMoments
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Units
public import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.LocalizedOverlapRate
public import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.RestrictedPartition
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.MulExpNegBound
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Iterated.IteratedTransfer
import LeanMachineLearning.ForMathlib.Probability.Moments.ConditionalTransfer
import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.CurvatureConcentration
import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.LoadCondition
import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.LocalizedDisorderVariance
import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.MagnetizationOverlap
import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.NormMoments
import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.PatternConcentration
import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.SpinOverlap

/-!
# Fourth moments of the magnetizations of the Hopfield model

Let `N` be the number of sites and `M ≤ m⁴ N / (L β)` the number of patterns. The fourth moment of
`m_k - 𝔼 ⟨m_k⟩` is at most `K / N²` for every pattern `k`. For `k ≠ k₀` the mean vanishes, hence
`𝔼 ⟨m_k⁴⟩ ≤ K / N²` and `∑_{k ≠ k₀} 𝔼 ⟨m_k⁴⟩ ≤ K / N`.

## Main results

* `SpinGlasses.exists_const_localizedGibbs_pow_four_sub_mean_le`: fourth moments of Lipschitz
  functions for the localized Gibbs measure.
* `SpinGlasses.exists_const_scaledHopfieldGibbs_magnetization_pow_four_le`: fourth moments of the
  magnetizations when the patterns other than `k₀` are multiplied by `s ∈ [0, 1]`, with a constant
  that does not depend on `s`.
* `SpinGlasses.exists_const_hopfieldGibbs_magnetization_pow_four_le`: fourth moments of the
  magnetizations for the Gibbs measure.

## References

* M. Talagrand, *Mean Field Models for Spin Glasses*, Volume II, Theorem 10.4.1. The book proves
  `𝔼 ⟨exp (N m_k² / K)⟩ ≤ K`, which implies the bound of the fourth moment.
-/

public section

open MeasureTheory ProbabilityTheory Metric
open Submodule (orthogonalScaling)
open scoped RealInnerProductSpace

namespace SpinGlasses

universe u v w

/-- The error for the fourth moment of a Lipschitz function is of order `N⁻²`. -/
private theorem fourth_moment_error_le {κ' N C K A D β : ℝ} (hκ' : 0 < κ') (hN : 1 ≤ N)
    (hC : 0 ≤ C) (hK : 0 ≤ K) :
    8 * (4 * (16 * A ^ 2 / (κ' * N)) ^ 2 + (2 * D) ^ 4 * (K / N ^ 3)) +
        8 * (33 * (((32 / κ') ^ 2 * C * A ^ 2 + 16 * K * D ^ 2) / N) ^ 2 +
          N * (2 * ((32 * A / (κ' * N)) ^ 4 * (24 * β ^ 2 * C)) + (2 * D) ^ 4 * (K / N ^ 3))) ≤
      (8 * (32 / κ') ^ 2 + 256 * K + 264 * ((32 / κ') ^ 2 * C + 16 * K) ^ 2 +
        384 * (32 / κ') ^ 4 * β ^ 2 * C) * (A ^ 2 + D ^ 2) ^ 2 / N ^ 2 := by
  have hN0 : 0 < N := one_pos.trans_le hN
  set u := 32 / κ' with hu
  have hu0 : 0 ≤ u := by positivity
  have h3 : ∀ x : ℝ, 0 ≤ x → x / N ^ 3 ≤ x / N ^ 2 := fun x hx =>
    div_le_div_of_nonneg_left hx (by positivity) (pow_le_pow_right₀ hN (by norm_num))
  have hA : (A ^ 2) ^ 2 ≤ (A ^ 2 + D ^ 2) ^ 2 :=
    pow_le_pow_left₀ (sq_nonneg _) (le_add_of_nonneg_right (sq_nonneg D)) 2
  have hD : (D ^ 2) ^ 2 ≤ (A ^ 2 + D ^ 2) ^ 2 :=
    pow_le_pow_left₀ (sq_nonneg _) (le_add_of_nonneg_left (sq_nonneg A)) 2
  have hV : (u ^ 2 * C * A ^ 2 + 16 * K * D ^ 2) ^ 2 ≤
      (u ^ 2 * C + 16 * K) ^ 2 * (A ^ 2 + D ^ 2) ^ 2 := by
    rw [← mul_pow]
    gcongr
    have h1 : 0 ≤ u ^ 2 * C * D ^ 2 := by positivity
    have h2 : 0 ≤ 16 * K * A ^ 2 := by positivity
    linarith
  calc _ = 8 * u ^ 2 * (A ^ 2) ^ 2 / N ^ 2 + 128 * K * (D ^ 2) ^ 2 / N ^ 3 +
        264 * (u ^ 2 * C * A ^ 2 + 16 * K * D ^ 2) ^ 2 / N ^ 2 +
        384 * u ^ 4 * β ^ 2 * C * (A ^ 2) ^ 2 / N ^ 3 + 128 * K * (D ^ 2) ^ 2 / N ^ 2 := by
        rw [hu]
        field_simp
        ring
    _ ≤ 8 * u ^ 2 * (A ^ 2) ^ 2 / N ^ 2 + 128 * K * (D ^ 2) ^ 2 / N ^ 2 +
        264 * (u ^ 2 * C * A ^ 2 + 16 * K * D ^ 2) ^ 2 / N ^ 2 +
        384 * u ^ 4 * β ^ 2 * C * (A ^ 2) ^ 2 / N ^ 2 + 128 * K * (D ^ 2) ^ 2 / N ^ 2 := by
        gcongr ?_ + ?_ + _ + ?_ + _
        · exact le_rfl
        · exact h3 _ (by positivity)
        · exact h3 _ (by positivity)
    _ = (8 * u ^ 2 * (A ^ 2) ^ 2 + 256 * K * (D ^ 2) ^ 2 +
        264 * (u ^ 2 * C * A ^ 2 + 16 * K * D ^ 2) ^ 2 +
        384 * u ^ 4 * β ^ 2 * C * (A ^ 2) ^ 2) / N ^ 2 := by ring
    _ ≤ _ := by
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        rw [add_mul, add_mul, add_mul, mul_assoc 264]
        gcongr

/-- **Fourth moments of order `K / N²` for the localized Gibbs measure.** For every sufficiently
large `L`, for `β > 1`, `h ≥ 0` and the positive root `m = tanh (β m + h)` there is `K` with the
following property. Let `N ≥ 1` and `M ≤ m⁴ N / (L β)`, let `B` be the ball of radius `m / (L √β)`
around `m e_{k₀}`, and let `⟨·⟩` be the average for the smoothed Gibbs measure conditioned on `B`,
with the rows `A (pivotRow k₀ (e j))` for a linear contraction `A` that fixes `e_{k₀}`. If `F` is
`a`-Lipschitz and `|F| ≤ D` on `B`, then `𝔼 ⟨(F - 𝔼 ⟨F⟩)⁴⟩ ≤ K (a² + D²)² / N²`. The constant `K`
does not depend on `A`. -/
theorem exists_const_localizedGibbs_pow_four_sub_mean_le :
    ∃ L₀ : ℝ, 1 ≤ L₀ ∧ ∀ L : ℝ, L₀ ≤ L → ∀ β : ℝ, 1 < β → ∀ h m : ℝ, 0 ≤ h → 0 < m →
      Real.tanh (β * m + h) = m → ∃ K : ℝ, 0 < K ∧
      ∀ (ι : Type u) (κ : Type v) [Fintype ι] [Fintype κ] [DecidableEq κ] (k₀ : κ),
      0 < Fintype.card ι → (Fintype.card κ : ℝ) ≤ m ^ 4 / (L * β) * Fintype.card ι →
      ∀ {A : EuclideanSpace ℝ κ →L[ℝ] EuclideanSpace ℝ κ}, ‖A‖ ≤ 1 →
      A (EuclideanSpace.single k₀ 1) = EuclideanSpace.single k₀ 1 →
      ∀ (F : EuclideanSpace ℝ κ → ℝ) (a D : ℝ), Continuous F → 0 ≤ a →
      (∀ y ∈ hopfieldBall[L, β, m; k₀], ∀ z ∈ hopfieldBall[L, β, m; k₀],
        |F y - F z| ≤ a * ‖y - z‖) → (∀ z ∈ hopfieldBall[L, β, m; k₀], |F z| ≤ D) →
      ∫ e, ∫ z, (F z - ∫ e', ∫ z, F z
            ∂hopfieldLocalizedGibbs[ι, β, h, hopfieldBall[L, β, m; k₀], k₀, A; e']
            ∂signMatrixLaw[ι, κ]) ^ 4
          ∂hopfieldLocalizedGibbs[ι, β, h, hopfieldBall[L, β, m; k₀], k₀, A; e]
          ∂signMatrixLaw[ι, κ] ≤ K * (a ^ 2 + D ^ 2) ^ 2 / Fintype.card ι ^ 2 := by
  obtain ⟨L₀, hL₀, H⟩ := exists_const_measureReal_pivotRow_not_concaveOn_or_gt_le.{u, v}
  refine ⟨L₀, hL₀, fun L hL β hβ h m hh hm hroot => ?_⟩
  obtain ⟨κ', hκ', H⟩ := H L hL β hβ
  replace hL := hL₀.trans hL
  obtain ⟨K, hK, H⟩ := H h m hh hm hroot
  have hC := rowMomentBound_pos β h 2
  refine ⟨8 * (32 / κ') ^ 2 + 256 * K + 264 * ((32 / κ') ^ 2 * rowMomentBound β h 2 + 16 * K) ^ 2 +
    384 * (32 / κ') ^ 4 * β ^ 2 * rowMomentBound β h 2, by positivity,
    fun ι κ _ _ _ k₀ hN hM A hA hAk F a D hF ha hlip hD => ?_⟩
  have : Nonempty ι := Fintype.card_pos_iff.1 hN
  have hN1 : (1 : ℝ) ≤ Fintype.card ι := Nat.one_le_cast.2 hN
  have hNr : (0 : ℝ) < Fintype.card ι := one_pos.trans_le hN1
  have hδ : signMatrixLaw[ι, κ].real {e | ¬ ConcaveOn ℝ hopfieldBall[L, β, m; k₀] fun z =>
      ∑ j, Real.log (Real.cosh (β * ⟪A (pivotRow k₀ (e j)), z⟫ + h)) -
        β * Fintype.card ι / 2 * ‖z‖ ^ 2 + κ' * Fintype.card ι * ‖z‖ ^ 2} ≤
      K / Fintype.card ι ^ 3 := by
    refine le_trans (measureReal_mono ?_) (H ι κ k₀ hN hM hA hAk)
    exact fun e he hc => he hc.1
  refine (integral_integral_pow_four_sub_mean_localizedGibbs_le
    (integral_exp_inner_map_pivotRow_le k₀ hA) (isCompact_closedBall _ _)
    (Metric.measure_closedBall_pos _ _ (by positivity)).ne' (fun z hz =>
      norm_le_two_of_mem_hopfieldBall hL hβ.le hm.le (hroot ▸ (Real.tanh_lt_one _).le) hz)
    (κ := κ' * Fintype.card ι) (δ := K / Fintype.card ι ^ 3) (by positivity) hF ha hlip hD
    (by positivity) hδ ?_).trans
    (fourth_moment_error_le hκ' hN1 hC.le hK.le)
  have h1 : 16 * K * D ^ 2 / (Fintype.card ι : ℝ) ^ 2 ≤ 16 * K * D ^ 2 / Fintype.card ι := by
    gcongr
    exact le_self_pow₀ hN1 two_ne_zero
  calc _ = (32 / κ') ^ 2 * rowMomentBound β h 2 * a ^ 2 / Fintype.card ι +
        16 * K * D ^ 2 / (Fintype.card ι : ℝ) ^ 2 := by
        field_simp
        ring
    _ ≤ _ := by
        rw [add_div]
        gcongr

section Transfer

variable {Ω ι κ : Type*} [Fintype ι] [Fintype κ] [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {ζ : ι × κ → Ω → ℤˣ}

/-- **Fourth moments of a magnetization, from the smoothed Gibbs measure.** If the fourth moment of
`z_j - c` for the smoothed Gibbs measure is at most `S` up to an exponentially small multiple of the
eighth moment, then the fourth moment of `z_j - 𝔼 ⟨z_j⟩` for the magnetization `z = A (m(σ))` of the
rows `A (η i)` is at most `16 S + O(1 / N²)`. -/
private theorem integral_integral_pow_four_magnetization_sub_mean_le (k₀ j : κ)
    (hN : 2 ≤ Fintype.card ι) (hζ : IsPivotSignArray k₀ ζ P)
    (hM : Fintype.card κ ≤ Fintype.card ι) {A : EuclideanSpace ℝ κ →L[ℝ] EuclideanSpace ℝ κ}
    (hA : ‖A‖ ≤ 1) {β : ℝ} (hβ : 1 ≤ β) (h : ι → ℝ) {S D c : ℝ}
    (hD : 0 < D)
    (htrans : (∀ ω, MemLp (fun z : EuclideanSpace ℝ κ => (z j - c) ^ 4) 2
        (hopfieldSmoothedGibbs β h mappedPatternRows[A; ζ, ω])) →
      ∫ ω, ∫ z, (z j - c) ^ 4 ∂hopfieldSmoothedGibbs β h mappedPatternRows[A; ζ, ω] ∂P ≤
        S + D * Real.exp (-(Fintype.card ι / D)) *
          √(∫ ω, ∫ z, ((z j - c) ^ 4) ^ 2
            ∂hopfieldSmoothedGibbs β h mappedPatternRows[A; ζ, ω] ∂P)) :
    ∫ ω, ∫ σ, (A (hopfieldMagnetization (fun i k => ζ (i, k) ω) σ) j -
        ∫ ω, ∫ σ, A (hopfieldMagnetization (fun i k => ζ (i, k) ω) σ) j
          ∂hopfieldRowGibbs[ι, β, h, mappedPatternRows[A; ζ, ω]] ∂P) ^ 4
        ∂hopfieldRowGibbs[ι, β, h, mappedPatternRows[A; ζ, ω]] ∂P ≤
      16 * (S + 2 * D ^ 3 * (1536 * (1 + |c|)) ^ 4 / Fintype.card ι ^ 2) := by
  have : Nonempty κ := ⟨k₀⟩
  have hβ0 : 0 < β := one_pos.trans_le hβ
  have hN0 : 0 < Fintype.card ι := two_pos.trans_le hN
  have hgm : Measurable fun z : EuclideanSpace ℝ κ => z j := Continuous.measurable (by fun_prop)
  have hg : ∀ z : EuclideanSpace ℝ κ, |z j| ≤ 1 * (1 + ‖z‖ ^ 2) := fun z =>
    (abs_apply_le_one_add_norm_sq j z).trans_eq (one_mul _).symm
  have hγ : ∀ j : κ, _ := fun j => integrable_and_integral_coord_map_smul_stdGaussian (κ := κ)
    (c := (√(β * Fintype.card ι))⁻¹) j
  have hint := fun ω =>
    integrable_sub_pow_hopfieldSmoothedGibbs mappedPatternRows[A; ζ, ω] hβ0 hN0 h hgm hg
  have hω := integrable_comp_pivot_array (F := ℝ) k₀ hζ.apply_pivot hζ.aemeasurable
  have hsq : ∀ z : EuclideanSpace ℝ κ, ((z j - c) ^ 4) ^ 2 = (z j - c) ^ (4 * 2) := fun z => by ring
  rw [integral_integral_sub_pow_eq_of_forall_integral_eq _ (fun ω g hg =>
    integral_hopfieldMagnetizationGibbs_map_eq_spin A β h (fun i k => ζ (i, k) ω) (g := g)
      hg.stronglyMeasurable) hgm 4]
  refine (integral_integral_magnetizationGibbs_sub_pow_le k₀ hN0 hζ.apply_pivot hζ.hasLaw A
    hβ0 h hgm hg (fun x => (integrable_and_integral_coord_add_of_centered hγ j x).1)
    (fun x => (integrable_and_integral_coord_add_of_centered hγ j x).2) 2).trans ?_
  refine (integral_integral_sub_mean_pow_le_four_pow_mul c two_ne_zero
    (fun ω => hgm.aestronglyMeasurable) (fun ω => hint ω c (2 * 2))
    (hω fun a => ∫ z, (z j - c) ^ (2 * 2) ∂hopfieldSmoothedGibbs β h fun i =>
      A (WithLp.toLp 2 fun l => ((a (i, l) : ℤ) : ℝ)))
    (hω fun a => ∫ z, z j ∂hopfieldSmoothedGibbs β h fun i =>
      A (WithLp.toLp 2 fun l => ((a (i, l) : ℤ) : ℝ)))).trans ?_
  norm_num only
  refine mul_le_mul_of_nonneg_left ((htrans fun ω => (memLp_two_iff_integrable_sq
    ((hgm.sub_const c).pow_const 4).aestronglyMeasurable).2 ?_).trans ?_) (by norm_num)
  · simpa only [hsq] using hint ω c (4 * 2)
  · simp only [hsq]
    refine add_le_add_right ?_ _
    simpa using Real.mul_exp_mul_sqrt_le_div_pow 2 hD (Nat.cast_pos.2 hN0)
      (by positivity : 0 ≤ (1536 * (1 + |c|)) ^ 4)
      ((integral_integral_sub_pow_hopfieldSmoothedGibbs_le k₀ hN0 hζ hM hA hβ h hgm hg c
        (j := 2) hN).2.trans_eq (by ring))

/-- The fourth central moment of a function bounded by one is at most `16`. -/
private theorem integral_integral_pow_four_sub_mean_le_const {X : Type*} [MeasurableSpace X]
    {μ : Ω → Measure X} [∀ ω, IsProbabilityMeasure (μ ω)] {f : Ω → X → ℝ}
    (hf : ∀ ω x, ‖f ω x‖ ≤ 1) :
    ∫ ω, ∫ x, (f ω x - ∫ ω, ∫ x, f ω x ∂μ ω ∂P) ^ 4 ∂μ ω ∂P ≤ 16 := by
  have h0 (ω : Ω) : ‖∫ x, f ω x ∂μ ω‖ ≤ 1 :=
    (norm_integral_le_of_norm_le_const (.of_forall (hf ω))).trans_eq (by simp)
  have hμ : ‖∫ ω, ∫ x, f ω x ∂μ ω ∂P‖ ≤ 1 :=
    (norm_integral_le_of_norm_le_const (.of_forall h0)).trans_eq (by simp)
  refine (Real.le_norm_self _).trans ((norm_integral_le_of_norm_le_const (C := 16)
    (.of_forall fun ω => ?_)).trans_eq (by simp))
  refine (norm_integral_le_of_norm_le_const (C := 16) (.of_forall fun x => ?_)).trans_eq (by simp)
  rw [norm_pow]
  exact (pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans (add_le_add (hf ω x) hμ))
    4).trans_eq (by norm_num)

/-- The fourth central moment of a scaled magnetization is at most `16`, for arbitrary rows of the
Gibbs measure. -/
private theorem integral_integral_pow_four_scaled_sub_mean_le_const {ι κ : Type*} [Fintype ι]
    [Fintype κ] [DecidableEq κ] (k₀ j : κ) (ζ : ι × κ → Ω → ℤˣ)
    (x : Ω → ι → EuclideanSpace ℝ κ) (β : ℝ) (h : ι → ℝ) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    ∫ ω, ∫ σ, (orthogonalScaling (ℝ ∙ EuclideanSpace.single k₀ (1 : ℝ)) s
        (hopfieldMagnetization (fun i k => ζ (i, k) ω) σ) j -
        ∫ ω, ∫ σ, orthogonalScaling (ℝ ∙ EuclideanSpace.single k₀ (1 : ℝ)) s
            (hopfieldMagnetization (fun i k => ζ (i, k) ω) σ) j
          ∂hopfieldRowGibbs[ι, β, h, x ω] ∂P) ^ 4
      ∂hopfieldRowGibbs[ι, β, h, x ω] ∂P ≤ 16 := by
  have hprob (x : ι → EuclideanSpace ℝ κ) :
      IsProbabilityMeasure hopfieldRowGibbs[ι, β, h, x] :=
    isProbabilityMeasure_tilted .of_finite
  refine integral_integral_pow_four_sub_mean_le_const fun ω σ => ?_
  rw [Submodule.orthogonalScaling_single_apply]
  have h2 := abs_hopfieldMagnetization_apply_le_one (fun i k => ζ (i, k) ω) σ j
  split_ifs
  · exact h2
  · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hs0]
    exact (mul_le_of_le_one_left (abs_nonneg _) hs1).trans h2

end Transfer

/-- The fourth central moments of the magnetization `S (m(σ))` for the rows `S (η i)`, where `S`
fixes `e_{k₀}` and multiplies the other coordinates by `s ∈ [0, 1]`. The constant does not depend on
`s`. -/
private theorem exists_const_scaledHopfieldGibbs_coord_pow_four_le :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ {β h m : ℝ}, 1 < β → 0 < h → 0 < m → Real.tanh (β * m + h) = m →
      ∃ K : ℝ, 0 < K ∧
      ∀ {Ω : Type w} {ι : Type u} {κ : Type v} [MeasurableSpace Ω]
      {P : Measure Ω} [IsProbabilityMeasure P] [Fintype ι] [Fintype κ] [DecidableEq κ] (k₀ : κ)
      {ζ : ι × κ → Ω → ℤˣ}, IsPivotSignArray k₀ ζ P →
      0 < Fintype.card ι → (Fintype.card κ : ℝ) ≤ m ^ 4 / (L * β) * Fintype.card ι →
      ∀ {s : ℝ}, 0 ≤ s → s ≤ 1 →
      ∀ {S : EuclideanSpace ℝ κ →L[ℝ] EuclideanSpace ℝ κ},
        S = orthogonalScaling (ℝ ∙ EuclideanSpace.single k₀ (1 : ℝ)) s → ∀ j,
      ∫ ω, ∫ σ, (S
          (hopfieldMagnetization (fun i k => ζ (i, k) ω) σ) j -
            ∫ ω, ∫ σ, S
                (hopfieldMagnetization (fun i k => ζ (i, k) ω) σ) j
              ∂hopfieldRowGibbs[ι, β, fun _ => h, mappedPatternRows[S; ζ, ω]] ∂P) ^ 4
          ∂hopfieldRowGibbs[ι, β, fun _ => h, mappedPatternRows[S; ζ, ω]] ∂P ≤
            K / Fintype.card ι ^ 2 := by
  obtain ⟨L₀, hL₀, ht⟩ := exists_const_smoothedGibbs_le_localizedGibbs.{u, v, w}
  obtain ⟨L₁, hL₁, hH⟩ := exists_const_localizedGibbs_pow_four_sub_mean_le.{u, v}
  refine ⟨L₀ * L₁ ^ 2, one_le_mul_of_one_le_of_one_le hL₀ (one_le_pow₀ hL₁), fun {β h m} hβ hh hm
      hroot => ?_⟩
  obtain ⟨D, hD, ht⟩ := ht hL₁ hβ.le hh hm hroot
  obtain ⟨K, hK, hH⟩ := hH L₁ le_rfl β hβ h m hh.le hm hroot
  refine ⟨16 + 16 * (K * 25 + 2 * D ^ 3 * (1536 * 3) ^ 4), by positivity, ?_⟩
  intro Ω ι κ _ P _ _ _ _ k₀ ζ hζ hN hM s hs0 hs1 S hSeq j
  subst hSeq
  have hm1 : m < 1 := hroot ▸ Real.tanh_lt_one _
  have hNr : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 hN
  obtain ⟨hl1, hl2⟩ := hopfield_load_of_sq hL₀ le_rfl hL₁ le_rfl (one_pos.trans hβ) hNr.le hM
  have hl4 := le_of_hopfield_load hL₁ hβ.le hm.le hm1.le hNr.le hl1
  have hD0 : 0 < D := one_pos.trans_le hD
  have hA : ‖orthogonalScaling (ℝ ∙ EuclideanSpace.single k₀ (1 : ℝ)) s‖ ≤ 1 :=
    Submodule.opNorm_orthogonalScaling_le_one _ (abs_le.2 ⟨by linarith, hs1⟩)
  rcases (Nat.succ_le_iff.2 hN).eq_or_lt with h1 | h2
  · refine (integral_integral_pow_four_scaled_sub_mean_le_const k₀ j ζ _ β _ hs0 hs1).trans ?_
    rw [← h1]
    norm_num
    positivity
  have hB2 : ∀ z ∈ hopfieldBall[L₁, β, m; k₀], ‖z‖ ≤ 2 := fun z hz =>
    norm_le_two_of_mem_hopfieldBall hL₁ hβ.le hm.le hm1.le hz
  have h3 := hH ι κ k₀ hN hl1 hA (Submodule.orthogonalScaling_of_mem s
      (Submodule.mem_span_singleton_self _)) (fun z => z j) 1 2
    (by fun_prop) zero_le_one
    (fun y _ z _ => by simpa using PiLp.norm_apply_le (y - z) j)
    fun z hz => (PiLp.norm_apply_le z j).trans (hB2 z hz)
  obtain ⟨c, hc⟩ : ∃ c, c = ∫ e, ∫ z, z j ∂hopfieldLocalizedGibbs[ι, β, h,
    hopfieldBall[L₁, β, m; k₀], k₀,
      orthogonalScaling (ℝ ∙ EuclideanSpace.single k₀ (1 : ℝ)) s; e]
        ∂signMatrixLaw[ι, κ] := ⟨_, rfl⟩
  have hc2 : |c| ≤ 2 := hc ▸ (Real.norm_eq_abs _).symm.trans_le
    (norm_integral_integral_localizedGibbs_le (T := fun z => z j) (isCompact_closedBall _ _)
      (Metric.measure_closedBall_pos _ _ (by positivity)).ne'
      (fun z hz => (PiLp.norm_apply_le z j).trans (hB2 z hz)) _ _)
  rw [← hc] at h3
  refine (integral_integral_pow_four_magnetization_sub_mean_le k₀ j h2 hζ
    (by exact_mod_cast hl4) hA hβ.le _ hD0 fun hmem => (ht k₀ hζ hN hl2 hs0 hs1 rfl
      (fun _ z => (z j - c) ^ 4) (fun _ _ => by positivity) hmem).trans
        (add_le_add_left h3 _)).trans ?_
  rw [← add_div, mul_div_assoc']
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have h4 : 2 * D ^ 3 * (1536 * (1 + |c|)) ^ 4 ≤ 2 * D ^ 3 * (1536 * 3) ^ 4 := by
    gcongr
    linarith
  norm_num at h4 ⊢
  linarith

/-- **Fourth moments of order `K / N²` of the magnetizations, for scaled patterns.** Let the
hypotheses be those of `exists_const_hopfieldGibbs_magnetization_pow_four_le` and let `0 ≤ s ≤ 1`.
For the Gibbs measure in which all the patterns except `k₀` are multiplied by `s`,
`𝔼 ⟨(m_{k₀} - 𝔼 ⟨m_{k₀}⟩)⁴⟩ ≤ K / N²`, and `𝔼 ⟨m_j⁴⟩ ≤ K / (s⁴ N²)` for `j ≠ k₀`. The constant `K`
does not depend on `s`. -/
theorem exists_const_scaledHopfieldGibbs_magnetization_pow_four_le :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ {β h m : ℝ}, 1 < β → 0 < h → 0 < m → Real.tanh (β * m + h) = m →
      ∃ K : ℝ, 0 < K ∧
      ∀ {Ω : Type w} {ι : Type u} {κ : Type v} [MeasurableSpace Ω]
      {P : Measure Ω} [IsProbabilityMeasure P] [Fintype ι] [Fintype κ] [DecidableEq κ] (k₀ : κ)
      {ζ : ι × κ → Ω → ℤˣ}, IsPivotSignArray k₀ ζ P →
      0 < Fintype.card ι → (Fintype.card κ : ℝ) ≤ m ^ 4 / (L * β) * Fintype.card ι →
      ∀ {s : ℝ}, 0 ≤ s → s ≤ 1 →
      ∀ {S : EuclideanSpace ℝ κ →L[ℝ] EuclideanSpace ℝ κ},
        S = orthogonalScaling (ℝ ∙ EuclideanSpace.single k₀ (1 : ℝ)) s →
      ∫ ω, ∫ σ, (hopfieldMagnetization (fun i k => ζ (i, k) ω) σ k₀ -
            ∫ ω, ∫ σ, hopfieldMagnetization (fun i k => ζ (i, k) ω) σ k₀
              ∂hopfieldRowGibbs[ι, β, fun _ => h, mappedPatternRows[S; ζ, ω]] ∂P) ^ 4
          ∂hopfieldRowGibbs[ι, β, fun _ => h, mappedPatternRows[S; ζ, ω]] ∂P ≤
            K / Fintype.card ι ^ 2 ∧
      ∀ j ≠ k₀, s ^ 4 * ∫ ω, ∫ σ, hopfieldMagnetization (fun i k => ζ (i, k) ω) σ j ^ 4
          ∂hopfieldRowGibbs[ι, β, fun _ => h, mappedPatternRows[S; ζ, ω]] ∂P ≤
            K / Fintype.card ι ^ 2 := by
  obtain ⟨L, hL, H⟩ := exists_const_scaledHopfieldGibbs_coord_pow_four_le.{u, v, w}
  refine ⟨L, hL, fun {β h m} hβ hh hm hroot => ?_⟩
  obtain ⟨K, hK, H⟩ := H hβ hh hm hroot
  refine ⟨K, hK, ?_⟩
  intro Ω ι κ _ P _ _ _ _ k₀ ζ hζ hN hM s hs0 hs1 S hSeq
  subst hSeq
  have H := H k₀ hζ hN hM hs0 hs1 rfl
  refine ⟨by simpa only [Submodule.orthogonalScaling_single_apply, ite_true] using H k₀,
    fun j hj => ?_⟩
  have h1 := integral_integral_coord_magnetizationGibbs_eq_zero k₀ hζ s β
    (fun _ => h) hj
  have h2 (ω : Ω) := integral_hopfieldMagnetizationGibbs_map_eq_spin
    (orthogonalScaling (ℝ ∙ EuclideanSpace.single k₀ (1 : ℝ)) s) β
    (fun _ => h) (fun i k => ζ (i, k) ω) (g := fun z => z j)
    (Continuous.stronglyMeasurable (by fun_prop))
  simp only [h2] at h1
  have h3 := H j
  rw [h1] at h3
  simpa only [sub_zero, Submodule.orthogonalScaling_single_apply, ite_eq_right hj, mul_pow,
    integral_const_mul]
    using h3

/-- **Fourth moments of order `K / N²` of the magnetizations.** There is `L ≥ 1` such that for
`β > 1`, `h > 0` and the positive root `m = tanh (β m + h)` there is `K` with the following
property. Let the pattern `k₀` be identically one and the other entries of the patterns independent
uniform signs, and let `N ≥ 1` and `M ≤ m⁴ N / (L β)`. Then `𝔼 ⟨(m_j - 𝔼 ⟨m_j⟩)⁴⟩ ≤ K / N²` for
every pattern `j`. For `j ≠ k₀` the mean `𝔼 ⟨m_j⟩` is zero, and `𝔼 ⟨m_j⁴⟩ ≤ K / N²`. -/
theorem exists_const_hopfieldGibbs_magnetization_pow_four_le :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ {β h m : ℝ}, 1 < β → 0 < h → 0 < m → Real.tanh (β * m + h) = m →
      ∃ K : ℝ, 0 < K ∧
      ∀ {Ω : Type w} {ι : Type u} {κ : Type v} [MeasurableSpace Ω]
      {P : Measure Ω} [IsProbabilityMeasure P] [Fintype ι] [Fintype κ] [DecidableEq κ] (k₀ : κ)
      {ζ : ι × κ → Ω → ℤˣ}, IsPivotSignArray k₀ ζ P →
      0 < Fintype.card ι → (Fintype.card κ : ℝ) ≤ m ^ 4 / (L * β) * Fintype.card ι →
      (∀ j, ∫ ω, ∫ σ, (hopfieldMagnetization (fun i k => ζ (i, k) ω) σ j -
            hopfieldMeanMagnetization[P, β, fun _ => h, ζ; j]) ^ 4
          ∂hopfieldGibbs[β, fun _ => h, fun i k => ζ (i, k) ω] ∂P ≤ K / Fintype.card ι ^ 2) ∧
      ∀ j ≠ k₀, ∫ ω, ∫ σ, hopfieldMagnetization (fun i k => ζ (i, k) ω) σ j ^ 4
          ∂hopfieldGibbs[β, fun _ => h, fun i k => ζ (i, k) ω] ∂P ≤ K / Fintype.card ι ^ 2 := by
  obtain ⟨L, hL, H⟩ := exists_const_scaledHopfieldGibbs_magnetization_pow_four_le.{u, v, w}
  refine ⟨L, hL, fun {β h m} hβ hh hm hroot => ?_⟩
  obtain ⟨K, hK, H⟩ := H hβ hh hm hroot
  refine ⟨K, hK, ?_⟩
  intro Ω ι κ _ P _ _ _ _ k₀ ζ hζ hN hM
  have h1 := H k₀ hζ hN hM zero_le_one le_rfl rfl
  simp only [Submodule.orthogonalScaling_one, ContinuousLinearMap.id_apply, one_pow, one_mul,
    ← tilted_neg_hopfieldHamiltonian_eq_rowGibbs _ _ _ hN] at h1
  refine ⟨fun j => ?_, h1.2⟩
  rcases eq_or_ne j k₀ with rfl | hj
  · exact h1.1
  · have h2 := hopfieldMeanMagnetization_eq_zero k₀ hN hζ β (fun _ => h) hj
    simpa only [h2, sub_zero] using h1.2 j hj

end SpinGlasses
