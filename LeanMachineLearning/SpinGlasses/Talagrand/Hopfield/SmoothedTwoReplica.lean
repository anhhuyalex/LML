/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.ProdBound
public import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.TiltedProd
import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.SmoothedOverlap
public import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.TwoReplicaOverlap
import TauCeti.MeasureTheory.Measure.Tilted
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.TiltedBound
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.TiltedSmul
public import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.GaussianConvolution
import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.CurvatureConcentration
import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.LoadCondition
import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.NormMoments
import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.SmoothedTransfer

/-!
# Two replicas under the smoothed Gibbs measure (Talagrand (4.156))

Talagrand, *Spin Glasses*, Section 4.5, Proposition 4.5.10, (4.156). For two replicas the
average `⟨·⟩⁻` is the product `Ḡ ⊗ Ḡ`, and the overlap is `U_{1,2}(z¹, z²) = ∑_{j ≠ k₀} z¹_j z²_j`.

* `integral_tilted_restrict_replicaProj_eq_integral_prod`: the two-replica law of Proposition 4.5.6,
  written on `EuclideanSpace ℝ (Fin 2 × κ)`, is the product `G* ⊗ G*` (through the volume-preserving
  `EuclideanSpace.finTwoProdMeasurableEquiv`).
* The scheme of Proposition 4.5.10 (`integral_integral_pivot_array_sub_pow_le_of_transfer`) is
  applied to `Ḡ ⊗ Ḡ`. With the sup norm on pairs, `|U_{1,2}(z¹, z²)| ≤ ‖z¹‖ ‖z²‖ ≤ ‖(z¹, z²)‖²` has
  quadratic growth, so the crude moments come from Lemma 4.5.9 through
  `integral_integral_sub_pow_prod_hopfieldSmoothedGibbs_le`.
* `exists_const_integral_smoothedGibbs_prod_overlap_sub_pow_le`: (4.156), from Proposition 4.5.6.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Metric Set
open scoped RealInnerProductSpace

namespace SpinGlasses

universe u v w

/-- The two replicas of a point of `EuclideanSpace ℝ (Fin 2 × κ)`. -/
theorem finTwoProdMeasurableEquiv_eq_replicaProj {κ : Type*} (z : EuclideanSpace ℝ (Fin 2 × κ)) :
    EuclideanSpace.finTwoProdMeasurableEquiv κ z = (replicaProj 0 z, replicaProj 1 z) := by
  rw [EuclideanSpace.finTwoProdMeasurableEquiv_apply]
  rfl

/-- **The two-replica law is the product of the one-replica laws.** For a measurable set `B` and
any `ψ`, the law on `{z | ∀ r, replicaProj r z ∈ B}` with density proportional to
`exp (ψ(z¹) + ψ(z²))` (the two-replica law of Proposition 4.5.6) has the integrals of the product
`G* ⊗ G*`, where `G* = (volume|_B)^ψ`. -/
theorem integral_tilted_restrict_replicaProj_eq_integral_prod {κ : Type*} [Fintype κ]
    {B : Set (EuclideanSpace ℝ κ)} (hB : MeasurableSet B) {ψ : EuclideanSpace ℝ κ → ℝ}
    (Φ : EuclideanSpace ℝ κ × EuclideanSpace ℝ κ → ℝ) :
    ∫ z, Φ (replicaProj 0 z, replicaProj 1 z) ∂(volume.restrict
      {z : EuclideanSpace ℝ (Fin 2 × κ) | ∀ r, replicaProj r z ∈ B}).tilted
        (fun z => ψ (replicaProj 0 z) + ψ (replicaProj 1 z)) =
      ∫ p, Φ p ∂((volume.restrict B).tilted ψ).prod ((volume.restrict B).tilted ψ) := by
  set e := EuclideanSpace.finTwoProdMeasurableEquiv κ
  have he : MeasurePreserving e volume (volume.prod volume) :=
    EuclideanSpace.volume_preserving_finTwoProdMeasurableEquiv κ
  have hpre : e ⁻¹' (B ×ˢ B) = {z : EuclideanSpace ℝ (Fin 2 × κ) | ∀ r, replicaProj r z ∈ B} := by
    ext z
    simp only [mem_preimage, finTwoProdMeasurableEquiv_eq_replicaProj, e, mem_prod,
      mem_ofPred_eq, Fin.forall_fin_two]
  have hre := he.restrict_preimage (hB.prod hB)
  rw [hpre] at hre
  rw [Measure.prod_tilted, Measure.prod_restrict]
  have := hre.integral_tilted_comp (fun p => ψ p.1 + ψ p.2) Φ
  simp only [e, finTwoProdMeasurableEquiv_eq_replicaProj] at this
  exact this

/-- The two-replica law of Proposition 4.5.6 on `B × B` is the product `G* ⊗ G*` of the restricted
one-replica laws. -/
theorem integral_hopfieldRestrictedGibbsTwo_eq_integral_prod {Ω ι κ : Type*} [Fintype ι]
    [Fintype κ] [DecidableEq κ] (β h L m : ℝ) (k₀ : κ) (ζ : ι × κ → Ω → ℤˣ) (ω : Ω)
    (Φ : EuclideanSpace ℝ κ × EuclideanSpace ℝ κ → ℝ) :
    ∫ z, Φ (replicaProj 0 z, replicaProj 1 z) ∂hopfieldRestrictedGibbsTwo[ι, β, h, L, m, k₀; ζ, ω] =
      ∫ p, Φ p ∂(hopfieldRestrictedGibbs[ι, β, h, hopfieldBall[L, β, m; k₀]; ζ, ω]).prod
        hopfieldRestrictedGibbs[ι, β, h, hopfieldBall[L, β, m; k₀]; ζ, ω] := by
  rw [← integral_tilted_restrict_replicaProj_eq_integral_prod measurableSet_closedBall Φ]
  congr 2
  funext z
  simp only [Fin.sum_univ_two, Finset.sum_add_distrib, norm_sq_eq_sum_norm_sq_replicaProj z]
  ring

/-- **Talagrand, Proposition 4.5.10 (4.156).** There is `L ≥ 1` such that for `β > 1`, `h > 0` and
the positive root `m = tanh (β m + h)` there is `K` with the following property. Let the pivot
column `k₀` be `1` and the other pattern entries independent uniform signs (measurable), `N ≥ 1`
and `M ≤ m⁴ N / (L β)`, and let `Ḡ` be the smoothed Gibbs measure. For `1 ≤ k ≤ N`,
`E ⟨(U_{1,2} - E ⟨U_{1,2}⟩⁻)^(2k)⟩⁻ ≤ √(K k / N)^k`, where `U_{1,2}(z¹, z²) = ∑_{j ≠ k₀} z¹_j z²_j`
and `⟨·⟩⁻` is the average over two independent replicas, `Ḡ ⊗ Ḡ`. -/
theorem exists_const_integral_smoothedGibbs_prod_overlap_sub_pow_le :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ {β h m : ℝ}, 1 < β → 0 < h → 0 < m → Real.tanh (β * m + h) = m →
      ∃ K : ℝ, 0 < K ∧
      ∀ {Ω : Type w} {ι : Type u} {κ : Type v} [MeasurableSpace Ω]
      {P : Measure Ω} [IsProbabilityMeasure P] [Fintype ι] [Fintype κ] [DecidableEq κ] (k₀ : κ)
      {ζ : ι × κ → Ω → ℤˣ}, IsPivotSignArray k₀ ζ P →
      0 < Fintype.card ι → (Fintype.card κ : ℝ) ≤ m ^ 4 / (L * β) * Fintype.card ι →
      ∀ k : ℕ, 1 ≤ k → k ≤ Fintype.card ι →
      ∫ ω, ∫ p, (∑ j ∈ Finset.univ.filter (· ≠ k₀), p.1 j * p.2 j -
          ∫ ω', ∫ p, ∑ j ∈ Finset.univ.filter (· ≠ k₀), p.1 j * p.2 j
            ∂(hopfieldSmoothedGibbs β (fun _ => h) patternRows[ζ, ω']).prod
              (hopfieldSmoothedGibbs β (fun _ => h) patternRows[ζ, ω']) ∂P) ^ (2 * k)
          ∂(hopfieldSmoothedGibbs β (fun _ => h) patternRows[ζ, ω]).prod
            (hopfieldSmoothedGibbs β (fun _ => h) patternRows[ζ, ω]) ∂P ≤ √(K * k / Fintype.card ι)
                ^ k := by
  obtain ⟨L₀, hL₀, htr⟩ :=
    exists_const_integral_smoothedGibbs_prod_le_integral_restricted_prod_add.{u, v, w}
  obtain ⟨L, hL, hP⟩ := exists_const_integral_twoReplica_overlap_sub_pow_le.{w, u, v}
  refine ⟨L₀ * L ^ 2, one_le_mul_of_one_le_of_one_le hL₀ (one_le_pow₀ hL),
    fun {β h m} hβ hh hm hroot => ?_⟩
  obtain ⟨K, hK, hP⟩ := hP β hβ h m hh.le hm hroot
  obtain ⟨D, hD, htr⟩ := htr hL hβ.le hh hm hroot
  refine ⟨64 * (K + (1536 * (1 + 4)) ^ 4 * D ^ 3), by positivity, ?_⟩
  intro Ω ι κ _ P _ _ _ _ k₀ ζ hζ hN hload k hk hkN
  have hm1 : m < 1 := hroot ▸ Real.tanh_lt_one _
  obtain ⟨hl, hl'⟩ := hopfield_load_of_sq hL₀ le_rfl hL le_rfl (one_pos.trans hβ)
    (Nat.cast_nonneg _) hload
  have hMN : Fintype.card κ ≤ Fintype.card ι := Nat.cast_le.1
    (le_of_hopfield_load hL hβ.le hm.le hm1.le (Nat.cast_nonneg _) hl)
  have htr := htr k₀ hζ hN hl' zero_le_one le_rfl rfl
  simp only [Submodule.orthogonalScaling_one, ContinuousLinearMap.id_apply,
    localizedGibbs_def] at htr
  -- the overlap is at most `4` on `B × B` and at most `1 + ‖p‖²` everywhere
  have hB2 (z : EuclideanSpace ℝ (Fin 2 × κ)) (hz : z ∈ hopfieldBallTwo[L, β, m; k₀]) :
      ‖∑ j ∈ Finset.univ.filter (· ≠ k₀), z (0, j) * z (1, j)‖ ≤ 4 := by
    have h1 := abs_sum_filter_ne_mul_le k₀ (replicaProj 0 z) (replicaProj 1 z)
    simp only [replicaProj_apply] at h1
    have h2 (r) := norm_le_two_of_mem_hopfieldBall hL hβ.le hm.le hm1.le (hz r)
    exact h1.trans ((mul_le_mul (h2 0) (h2 1) (norm_nonneg _) zero_le_two).trans_eq (by norm_num))
  have hgrow (p : EuclideanSpace ℝ κ × EuclideanSpace ℝ κ) :
      |∑ j ∈ Finset.univ.filter (· ≠ k₀), p.1 j * p.2 j| ≤ 1 * (1 + ‖p‖ ^ 2) := by
    refine (abs_sum_filter_ne_mul_le k₀ p.1 p.2).trans ?_
    nlinarith [norm_nonneg p.1, norm_nonneg p.2, norm_nonneg p, norm_fst_le p, norm_snd_le p]
  have hcenter := norm_integral_integral_tilted_restrict_le (P := P) (μ := volume)
    (isClosed_setOf_forall_replicaProj_mem isClosed_closedBall).measurableSet
    (fun ω z => hopfieldReplicaEnergy[ι, β, h, replicaProj; ζ, ω, z]) (by norm_num) hB2
  have hgm : Measurable fun p : EuclideanSpace ℝ κ × EuclideanSpace ℝ κ =>
      ∑ j ∈ Finset.univ.filter (· ≠ k₀), p.1 j * p.2 j := Continuous.measurable (by fun_prop)
  have : Nonempty κ := ⟨k₀⟩
  refine integral_integral_pivot_array_sub_pow_le_of_transfer k₀ hζ.apply_pivot
    hζ.aemeasurable (fun b => (hopfieldSmoothedGibbs β (fun _ => h) fun i =>
      (WithLp.toLp 2 fun l => ((b (i, l) : ℤ) : ℝ) : EuclideanSpace ℝ κ)).prod
        (hopfieldSmoothedGibbs β (fun _ => h) fun i =>
          (WithLp.toLp 2 fun l => ((b (i, l) : ℤ) : ℝ) : EuclideanSpace ℝ κ)))
    _ hgm zero_le_one hcenter
    (fun b n => integrable_sub_pow_prod_hopfieldSmoothedGibbs _ (one_pos.trans hβ) hN _ hgm hgrow
      _ n) hK.le hD
    (fun i hi => (integral_integral_sub_pow_prod_hopfieldSmoothedGibbs_le k₀ hN hζ hMN
      ContinuousLinearMap.norm_id_le hβ.le _ hgm hgrow _ hi).2)
    (fun f hf0 => htr _ fun _ => hf0) (fun j hj => ?_) hk hkN
  refine le_trans (le_of_eq (integral_congr_ae (ae_of_all _ fun ω => ?_)))
    (hP Ω P ι κ k₀ ζ hN hζ hl j hj).2
  exact (integral_hopfieldRestrictedGibbsTwo_eq_integral_prod β h L m k₀ ζ ω fun p =>
    (∑ j ∈ Finset.univ.filter (· ≠ k₀), p.1 j * p.2 j - _) ^ (2 * j)).symm

end SpinGlasses
