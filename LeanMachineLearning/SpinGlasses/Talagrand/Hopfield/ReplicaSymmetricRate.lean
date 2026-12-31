/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.CavityMeanSpinRate
import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.LocalizedMeans
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Units
import LeanMachineLearning.ForMathlib.Probability.Moments.Variance
public import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.AveragedOverlaps
public import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.PivotSignArray
public import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.RestrictedPartition
import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.LoadCondition

/-!
# The equations for the mean magnetization and the mean spin overlap, with error `K / N`

Let `μ`, `q` and `r` be the means of `m_{k₀}`, of `R_{1,2}` and of `∑_{k ≠ k₀} m_k(σ¹) m_k(σ²)` for
the Hopfield model with load `M ≤ m⁴ N / (L β)`. Then `μ = 𝔼 tanh (β (μ + √r g) + h)` and
`q = 𝔼 tanh (β (μ + √r g) + h)²` up to `K / N`, where `g` is a standard Gaussian variable.

The estimate is uniform in a factor `s ∈ [0, 1]` of the patterns other than `k₀`. In that case the
pattern `k₀` keeps the coupling `β`, and the variance of the Gaussian field is `b² r` with
`b = β s²`: the field of a spin is `β ⟪S η_i, z⟫` with `z` close to `S m`, and `S` occurs twice.

## Main results

* `SpinGlasses.exists_const_abs_scaled_mean_sub_integral_tanh_le`: the two equations, uniformly in
  `s ∈ [0, 1]`.
* `SpinGlasses.exists_const_abs_mean_sub_integral_tanh_le`: the case `s = 1`, the Hopfield model.

## References

* M. Talagrand, *Mean Field Models for Spin Glasses*, Volume II, Equations (10.3) and (10.4).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open Submodule (orthogonalScaling)
open scoped RealInnerProductSpace

namespace SpinGlasses

universe u v w

/-- An average of numbers that are all within `b` of `t`, up to an error `a`. -/
private theorem abs_sub_le_of_average {ι : Type*} [Fintype ι] (hN : 0 < Fintype.card ι) {x : ι → ℝ}
    {y t a b : ℝ} (hy : |y - (Fintype.card ι : ℝ)⁻¹ * ∑ i, x i| ≤ a) (hx : ∀ i, |x i - t| ≤ b) :
    |y - t| ≤ a + b := by
  have hNr : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 hN
  have h1 : (Fintype.card ι : ℝ)⁻¹ * ∑ i, x i - t = (Fintype.card ι : ℝ)⁻¹ * ∑ i, (x i - t) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp
  refine (abs_sub_le _ _ _).trans (add_le_add hy ?_)
  rw [h1, abs_mul, abs_of_pos (inv_pos.2 hNr), inv_mul_le_iff₀ hNr]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ => hx i).trans_eq ?_)
  simp

/-- The scaling multiplies the part off `k₀` by `s`. -/
private theorem offPivotProj_orthogonalScaling {κ : Type*} [Fintype κ] [DecidableEq κ] (k₀ : κ)
    (s : ℝ) (z : EuclideanSpace ℝ κ) :
    offPivotProj k₀ (orthogonalScaling (ℝ ∙ EuclideanSpace.single k₀ (1 : ℝ)) s z)
        = s • offPivotProj k₀ z := by
  ext k
  rw [offPivotProj_apply, PiLp.smul_apply, offPivotProj_apply,
    Submodule.orthogonalScaling_single_apply]
  split_ifs <;> simp

/-- **The equations for the mean magnetization and for the mean spin overlap, uniformly in a scaling
of the patterns.** There is `L ≥ 1` such that for `β > 1`, `h > 0` and the positive root
`m = tanh (β m + h)` there is `K` with the following property. Let the pattern `k₀` be identically
one and the other entries of the `M` patterns independent uniform signs, let `N ≥ 1` be the number
of sites and `M ≤ m⁴ N / (L β)`. Multiply all the patterns except `k₀` by `s ∈ [0, 1]` and let
`b = β s²`. Then the means `μ` of `m_{k₀}`, `q` of `R_{1,2}` and `r` of
`∑_{k ≠ k₀} m_k(σ¹) m_k(σ²)` satisfy `μ = 𝔼 tanh (β μ + h + b √r g)` and
`q = 𝔼 tanh (β μ + h + b √r g)²` up to `K / N`. The constant `K` does not depend on `s`. -/
theorem exists_const_abs_scaled_mean_sub_integral_tanh_le :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ {β h m : ℝ}, 1 < β → 0 < h → 0 < m → Real.tanh (β * m + h) = m →
      ∃ K : ℝ, 0 < K ∧
      ∀ {Ω : Type w} {ι : Type u} {κ : Type v} [MeasurableSpace Ω]
      {P : Measure Ω} [IsProbabilityMeasure P] [Fintype ι] [Fintype κ] [DecidableEq κ] (k₀ : κ)
      {ζ : ι × κ → Ω → ℤˣ}, IsPivotSignArray k₀ ζ P →
      0 < Fintype.card ι → (Fintype.card κ : ℝ) ≤ m ^ 4 / (L * β) * Fintype.card ι →
      ∀ {s : ℝ}, 0 ≤ s → s ≤ 1 →
      ∀ {S : EuclideanSpace ℝ κ →L[ℝ] EuclideanSpace ℝ κ},
        S = orthogonalScaling (ℝ ∙ EuclideanSpace.single k₀ (1 : ℝ)) s →
          ∀ {b μ q r : ℝ}, b = β * s ^ 2 →
      ∫ ω, ∫ σ, hopfieldMagnetization (fun i k => ζ (i, k) ω) σ k₀
        ∂hopfieldRowGibbs[ι, β, fun _ => h, mappedPatternRows[S; ζ, ω]] ∂P = μ →
      ∫ ω, ∫ x, (Fintype.card ι : ℝ)⁻¹ * ∑ i, ((x.1 i : ℤ) : ℝ) * ((x.2 i : ℤ) : ℝ)
        ∂(hopfieldRowGibbs[ι, β, fun _ => h, mappedPatternRows[S; ζ, ω]].prod
          hopfieldRowGibbs[ι, β, fun _ => h, mappedPatternRows[S; ζ, ω]]) ∂P = q →
      ∫ ω, ∫ x, ∑ k ∈ Finset.univ.filter (· ≠ k₀),
          hopfieldMagnetization (fun i k => ζ (i, k) ω) x.1 k *
            hopfieldMagnetization (fun i k => ζ (i, k) ω) x.2 k
        ∂(hopfieldRowGibbs[ι, β, fun _ => h, mappedPatternRows[S; ζ, ω]].prod
          hopfieldRowGibbs[ι, β, fun _ => h, mappedPatternRows[S; ζ, ω]]) ∂P = r →
      |μ - ∫ g, Real.tanh (β * μ + h + √(b ^ 2 * r) * g) ∂gaussianReal 0 1| ≤
        K / Fintype.card ι ∧
      |q - ∫ g, Real.tanh (β * μ + h + √(b ^ 2 * r) * g) ^ 2 ∂gaussianReal 0 1| ≤
        K / Fintype.card ι := by
  classical
  obtain ⟨L₀, hL₀, H₀⟩ := exists_const_abs_scaled_overlap_means_sub_localizedGibbs_le.{u, v, w}
  obtain ⟨L₁, hL₁, H₁⟩ := exists_const_abs_integral_localizedGibbs_tanh_pow_sub_le_div.{u, v}
  refine ⟨L₀ * L₁ ^ 2, one_le_mul_of_one_le_of_one_le hL₀ (one_le_pow₀ hL₁), fun {β h m} hβ hh hm
      hroot => ?_⟩
  obtain ⟨K₀, hK₀, H₀⟩ := H₀ hL₁ hβ.le hh hm hroot
  obtain ⟨K₁, hK₁, H₁⟩ := H₁ L₁ le_rfl β hβ h m hh.le hm hroot K₀ hK₀.le
  refine ⟨K₀ + K₁, by positivity, ?_⟩
  intro Ω ι κ _ P _ _ _ _ k₀ ζ hζ hN hM s hs0 hs1 S hSeq b μ q r hb hμ hq hr
  have hm1 : m < 1 := hroot ▸ Real.tanh_lt_one _
  have hNr : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 hN
  obtain ⟨hl1, hl2⟩ := hopfield_load_of_sq hL₀ le_rfl hL₁ le_rfl (one_pos.trans hβ) hNr.le hM
  have hl4 := le_of_hopfield_load hL₁ hβ.le hm.le hm1.le hNr.le hl1
  obtain ⟨a1, a2, a3, a4, a5⟩ := H₀ k₀ hζ hN hl2 (by exact_mod_cast hl4) hs0 hs1 hSeq
  rw [hμ] at a1 a4
  rw [hr] at a2
  rw [hq] at a5
  have hr0 : 0 ≤ r := hr ▸ integral_nonneg fun ω =>
    have : IsProbabilityMeasure hopfieldRowGibbs[ι, β, fun _ => h, mappedPatternRows[S; ζ, ω]] :=
      isProbabilityMeasure_tilted .of_finite
    (integral_prod_sum_mul_nonneg_and_le_of_memLp _ _ (fun k σ =>
      hopfieldMagnetization (fun i k => ζ (i, k) ω) σ k) fun _ _ => .of_discrete).1
  subst hSeq
  have hs2 : 0 ≤ s ^ 2 := sq_nonneg s
  have H₁ := H₁ ι κ k₀ hN hl1
    (Submodule.opNorm_orthogonalScaling_le_one _ (abs_le.2 ⟨by linarith, hs1⟩))
    (Submodule.orthogonalScaling_of_mem s (Submodule.mem_span_singleton_self _)) μ
    (s ^ 2 * (s ^ 2 * r)) (by positivity)
  simp only [Submodule.adjoint_orthogonalScaling, conj_trivial, offPivotProj_orthogonalScaling,
    Submodule.orthogonalScaling_single_apply, ite_true] at H₁
  have hv : β ^ 2 * (s ^ 2 * (s ^ 2 * r)) = b ^ 2 * r := by rw [hb]; ring
  rw [hv] at H₁
  have H₁ := H₁ a1 ?_ fun k hk => ?_
  · refine ⟨(abs_sub_le_of_average hN a4 fun i => ?_).trans_eq (add_div _ _ _).symm,
      (abs_sub_le_of_average hN a5 fun i => H₁ i 2 (.inr rfl)).trans_eq (add_div _ _ _).symm⟩
    simpa only [pow_one] using H₁ i 1 (.inl rfl)
  · simp only [integral_smul, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, integral_const_mul,
      ← mul_sub]
    rw [abs_mul, abs_of_nonneg hs2]
    exact (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ hs0 hs1)).trans a2
  · simp only [hk, ite_false, integral_const_mul]
    rw [abs_mul, abs_of_nonneg hs0]
    exact (mul_le_of_le_one_left (abs_nonneg _) hs1).trans (a3 k hk)

/-- **The equations for the mean magnetization and for the mean spin overlap, with error `K / N`.**
There is `L ≥ 1` such that for `β > 1`, `h > 0` and the positive root `m = tanh (β m + h)` there is
`K` with the following property. Let the pattern `k₀` be identically one and the other entries of
the `M` patterns independent uniform signs, let `N ≥ 1` be the number of sites and
`M ≤ m⁴ N / (L β)`. Then the means `μ` of `m_{k₀}`, `q` of `R_{1,2}` and `r` of the overlap of the
other magnetizations satisfy `μ = 𝔼 tanh (β μ + h + β √r g)` and `q = 𝔼 tanh (β μ + h + β √r g)²` up
to `K / N`. -/
theorem exists_const_abs_mean_sub_integral_tanh_le :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ {β h m : ℝ}, 1 < β → 0 < h → 0 < m → Real.tanh (β * m + h) = m →
      ∃ K : ℝ, 0 < K ∧
      ∀ {Ω : Type w} {ι : Type u} {κ : Type v} [MeasurableSpace Ω]
      {P : Measure Ω} [IsProbabilityMeasure P] [Fintype ι] [Fintype κ] [DecidableEq κ] (k₀ : κ)
      {ζ : ι × κ → Ω → ℤˣ}, IsPivotSignArray k₀ ζ P →
      0 < Fintype.card ι → (Fintype.card κ : ℝ) ≤ m ^ 4 / (L * β) * Fintype.card ι →
      |hopfieldMeanMagnetization[P, β, fun _ => h, ζ; k₀] -
          ∫ g, Real.tanh (β * hopfieldMeanMagnetization[P, β, fun _ => h, ζ; k₀] + h +
            √(β ^ 2 * hopfieldMeanNoiseOverlap[P, β, fun _ => h, ζ; k₀]) * g) ∂gaussianReal 0 1| ≤
        K / Fintype.card ι ∧
      |hopfieldMeanOverlap[P, β, fun _ => h, ζ; (Fintype.card ι : ℝ)] -
          ∫ g, Real.tanh (β * hopfieldMeanMagnetization[P, β, fun _ => h, ζ; k₀] + h +
            √(β ^ 2 * hopfieldMeanNoiseOverlap[P, β, fun _ => h, ζ; k₀]) * g) ^ 2
            ∂gaussianReal 0 1| ≤ K / Fintype.card ι := by
  obtain ⟨L, hL, H⟩ := exists_const_abs_scaled_mean_sub_integral_tanh_le.{u, v, w}
  refine ⟨L, hL, fun {β h m} hβ hh hm hroot => ?_⟩
  obtain ⟨K, hK, H⟩ := H hβ hh hm hroot
  refine ⟨K, hK, ?_⟩
  intro Ω ι κ _ P _ _ _ _ k₀ ζ hζ hN hM
  have h1 := H k₀ hζ hN hM zero_le_one le_rfl rfl (b := β) (by ring) rfl rfl rfl
  simp only [Submodule.orthogonalScaling_one, ContinuousLinearMap.id_apply] at h1
  simpa only [tilted_neg_hopfieldHamiltonian_eq_rowGibbs _ _ _ hN] using h1

end SpinGlasses
