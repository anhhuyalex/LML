/-
Copyright (c) 2026 Anh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anh Nguyen
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.MatrixOps
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.ProdBound
import TauCeti.Analysis.Matrix.MeasurableSpace
import LeanMachineLearning.ForMathlib.LinearAlgebra.Matrix.OrthogonalProjection
import LeanMachineLearning.Optimization.LinearRegression.DoubleDescent.GramInverse
import Mathlib.Algebra.Order.Chebyshev
public import LeanMachineLearning.ForMathlib.LinearAlgebra.Matrix.RidgeResolvent
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.StandardVector.InnerPowMoments
public import LeanMachineLearning.Optimization.LinearRegression.DoubleDescent.AnisotropicProjectorLimit
public import LeanMachineLearning.Optimization.LinearRegression.DoubleDescent.FeatureResidual
public import TauCeti.Analysis.Matrix.SingularValues

/-!
# The distance to the span of anisotropic Gaussian features

Features `F = diag(√s) G` in dimension `d`, with `G` a `d × r` standard Gaussian matrix, `0 < s₀ ≤
sᵢ ≤ s₁` and `r / d → ρ < 1`. Let `κ > 0` solve `∑ᵢ sᵢ / (sᵢ + κ) = r`. For any `H` with `m` columns
of bounded norm, the part of `tr (H Hᵀ) / m` not explained by the span of the features is `κ ∑ᵢ (H
Hᵀ)ᵢᵢ / (sᵢ + κ) / m` to leading order: apply the bound of `AnisotropicProjector` to each column. By
the spectral theorem and the rotation invariance of `G`, features `M G` with any `s₀ ≤ M Mᵀ ≤ s₁`
follow, with the basis-free limit `κ tr (H Hᵀ (M Mᵀ + κ)⁻¹) / m`.

Combined with the residual theorem, this gives the limiting risk of ridgeless regression on such
features when the target has covariance `H Hᵀ / d`.

## Main results

* `LinearRegression.DoubleDescent.tendsto_measure_trace_residual_deviation`: the distance, for a
  diagonal feature covariance.
* `LinearRegression.DoubleDescent.tendsto_measure_trace_residual_deviation_of_covariance`: the
  distance, for any feature covariance.
* `LinearRegression.DoubleDescent.tendsto_measure_anisotropicRisk_deviation`: the risk.

## References

* J. A. Zavatone-Veth, *Statistical mechanics of learning in neural networks*, PhD thesis,
  equations (12.22) and (12.23): the limit of the ridgeless risk with structured feature
  covariances, derived there by the replica method. The proof here is not in the thesis.
-/

public section

open Filter MeasureTheory Matrix ProbabilityTheory
open scoped ENNReal Topology Matrix.Norms.L2Operator

namespace LinearRegression.DoubleDescent

local notation "γ[" a ", " b "]" => Measure.pi fun _ : Fin a => Measure.pi fun _ : Fin b =>
  gaussianReal 0 1

/-- The features `diag(√s) G`. -/
local notation "𝐅[" s ", " G "]" => (diagonal (fun i => √(s i)) * Matrix.of G)

section Diagonal

variable {d : ℕ} {s : Fin d → ℝ}

private lemma inv_diagonal_add_smul_one (hs : ∀ i, 0 ≤ s i) {ν : ℝ} (hν : 0 < ν) :
    (diagonal s + ν • (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹ = diagonal fun i => (s i + ν)⁻¹ := by
  refine inv_eq_right_inv ?_
  rw [smul_one_eq_diagonal, diagonal_add, diagonal_mul_diagonal, ← diagonal_one]
  exact congrArg _ (funext fun i => mul_inv_cancel₀ (by have := hs i; positivity))

private lemma trace_mul_inv_diagonal (hs : ∀ i, 0 ≤ s i) {ν : ℝ} (hν : 0 < ν)
    (A : Matrix (Fin d) (Fin d) ℝ) :
    (A * (diagonal s + ν • (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹).trace =
      ∑ i, A i i / (s i + ν) := by
  rw [inv_diagonal_add_smul_one hs hν]
  exact Finset.sum_congr rfl fun i _ => by rw [diag_apply, mul_diagonal, div_eq_mul_inv]

end Diagonal

/-- **The distance to the span of anisotropic Gaussian features.** For `r / d → ρ < 1`, variances in
`[s₀, s₁]`, `κ` solving `∑ᵢ sᵢ / (sᵢ + κ) = r`, and matrices `H` with `m` columns of squared norm at
most `h`, the normalised trace `tr (Hᵀ (1 - P) H) / m` converges in probability to the limit of
`κ ∑ᵢ (H Hᵀ)ᵢᵢ / (sᵢ + κ) / m`. -/
theorem tendsto_measure_trace_residual_deviation {d r m : ℕ → ℕ} {ρ a h s0 s1 : ℝ} (hρ1 : ρ < 1)
    (hr0 : ∀ k, 0 < r k) (hd : Tendsto d atTop atTop)
    (hratio : Tendsto (fun k => (r k : ℝ) / (d k : ℝ)) atTop (𝓝 ρ)) (s : ∀ k, Fin (d k) → ℝ)
    (hs0 : 0 < s0) (hs : ∀ k i, s k i ∈ Set.Icc s0 s1)
    (H : ∀ k, Matrix (Fin (d k)) (Fin (m k)) ℝ)
    (hH : ∀ k j, (fun i => H k i j) ⬝ᵥ (fun i => H k i j) ≤ h) (κ : ℕ → ℝ)
    (hκ0 : ∀ k, 0 < κ k) (hκ : ∀ k, ∑ i, s k i / (s k i + κ k) = r k)
    (ha : Tendsto (fun k => κ k * (∑ i, (H k * (H k)ᵀ) i i / (s k i + κ k)) / m k) atTop (𝓝 a))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun k => γ[d k, r k] {G | ε ≤
      |((H k)ᵀ * (1 - gramProjector 𝐅[s k, G]) * H k).trace / m k - a|}) atTop (𝓝 0) := by
  set col : ∀ k, Fin (m k) → Fin (d k) → ℝ := fun k j i => H k i j with hcol
  set t : ∀ k, Fin (d k) → ℝ := fun k i => κ k / (s k i + κ k) with ht
  set Y := fun k (j : Fin (m k)) (G : Fin (d k) → Fin (r k) → ℝ) =>
    col k j ⬝ᵥ ((1 - gramProjector 𝐅[s k, G]) *ᵥ col k j) - ∑ i, col k j i ^ 2 * t k i with hY
  have htr (k) (G : Fin (d k) → Fin (r k) → ℝ) :
      ((H k)ᵀ * (1 - gramProjector 𝐅[s k, G]) * H k).trace =
        ∑ j, col k j ⬝ᵥ ((1 - gramProjector 𝐅[s k, G]) *ᵥ col k j) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.diag_apply, Matrix.mul_assoc]
    rfl
  have hb (k) : (∑ j, ∑ i, col k j i ^ 2 * t k i) / m k =
      κ k * (∑ i, (H k * (H k)ᵀ) i i / (s k i + κ k)) / m k := by
    rw [Finset.sum_comm, Finset.mul_sum]
    refine congrArg (· / (m k : ℝ)) (Finset.sum_congr rfl fun i _ => ?_)
    simp only [Matrix.mul_apply, transpose_apply, ← Finset.sum_mul, hcol, ht, ← sq]
    ring
  have hYm (k j) : MemLp (Y k j) 2 γ[d k, r k] :=
    (memLp_projector_quadForm _ _).sub (memLp_const _)
  have hX (k) : MemLp (fun G : Fin (d k) → Fin (r k) → ℝ =>
      ((H k)ᵀ * (1 - gramProjector 𝐅[s k, G]) * H k).trace / (m k : ℝ)) 2 γ[d k, r k] := by
    simp only [htr, div_eq_mul_inv]
    exact (memLp_finsetSum _ fun j _ => memLp_projector_quadForm _ _).mul_const _
  refine tendsto_measure_le_abs_sub_of_tendsto_integral_sq hX ?_ (ha.congr fun k => (hb k).symm) hε
  refine tendsto_order.2 ⟨fun c hc => .of_forall fun k =>
    hc.trans_le (integral_nonneg fun _ => sq_nonneg _), fun c hc => ?_⟩
  filter_upwards [eventually_integral_sq_projector_quadForm_lt hρ1 hr0 hd hratio s hs0 hs κ hκ0 hκ
    (half_pos hc)] with k hk
  have hpt (G : Fin (d k) → Fin (r k) → ℝ) :
      (((H k)ᵀ * (1 - gramProjector 𝐅[s k, G]) * H k).trace / m k -
        (∑ j, ∑ i, col k j i ^ 2 * t k i) / m k) ^ 2 ≤ (∑ j, Y k j G ^ 2) / m k := by
    rw [htr, ← sub_div, ← Finset.sum_sub_distrib]
    rcases (m k).eq_zero_or_pos with hm | hm
    · have : IsEmpty (Fin (m k)) := by rw [hm]; infer_instance
      simp [hm]
    have h := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun j => Y k j G)
    rw [Finset.card_univ, Fintype.card_fin] at h
    have hm' : (0 : ℝ) < m k := Nat.cast_pos.2 hm
    rw [div_pow, div_le_div_iff₀ (pow_pos hm' 2) hm']
    exact (mul_le_mul_of_nonneg_right h hm'.le).trans_eq (by ring)
  have hint : Integrable (fun G => (∑ j, Y k j G ^ 2) / m k) γ[d k, r k] :=
    (integrable_finsetSum _ fun j _ => (hYm k j).integrable_sq).div_const _
  refine (integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _) hint
    (ae_of_all _ hpt)).trans_lt ?_
  rw [integral_div, integral_finsetSum _ fun j _ => (hYm k j).integrable_sq]
  refine (div_le_of_le_mul₀ (Nat.cast_nonneg _) (half_pos hc).le ?_).trans_lt (half_lt_self hc)
  refine (Finset.sum_le_sum fun j _ => (hk (col k j) (hH k j)).le).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [mul_comm]

/-- A bound on the operator norm of `H Hᵀ` bounds the squared norm of every column of `H`. -/
theorem dotProduct_col_le_of_norm_le {d m : ℕ} {H : Matrix (Fin d) (Fin m) ℝ} {h : ℝ}
    (hH : ‖H * Hᵀ‖ ≤ h) (j : Fin m) : (fun i => H i j) ⬝ᵥ (fun i => H i j) ≤ h := by
  have h1 : ‖H‖ * ‖H‖ ≤ h := by
    rw [← conjTranspose_eq_transpose_of_trivial, ← Matrix.l2_opNorm_conjTranspose H,
      ← Matrix.l2_opNorm_conjTranspose_mul_self Hᴴ, conjTranspose_conjTranspose] at *
    exact hH
  have h2 := Matrix.l2_opNorm_mulVec H (EuclideanSpace.single j (1 : ℝ))
  rw [PiLp.norm_single, norm_one, mul_one] at h2
  have h3 := pow_le_pow_left₀ (norm_nonneg _) h2 2
  rw [sq ‖H‖] at h3
  rw [EuclideanSpace.real_norm_sq_eq] at h3
  simpa [dotProduct, sq, Matrix.mulVec_single_one] using h3.trans h1

section Covariance

variable {d r : ℕ} {M : Matrix (Fin d) (Fin d) ℝ} {s0 s1 : ℝ}

/-- A feature matrix in spectral form: `M = U diag(√s) V` with `U`, `V` orthogonal and `s` the
spectrum of `M Mᵀ`. -/
theorem exists_spectral_factor
    (hM0 : (M * Mᵀ - s0 • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef) (hM1 : ‖M * Mᵀ‖ ≤ s1) :
    ∃ (U V : Matrix (Fin d) (Fin d) ℝ) (s : Fin d → ℝ), Uᵀ * U = 1 ∧ Vᵀ * V = 1 ∧
      (∀ i, s i ∈ Set.Icc s0 s1) ∧ M * Mᵀ = U * diagonal s * Uᵀ ∧
      M = U * diagonal (fun i => √(s i)) * V := by
  have hA : (M * Mᵀ).IsHermitian := by
    rw [← conjTranspose_eq_transpose_of_trivial]
    exact isHermitian_mul_conjTranspose_self M
  obtain ⟨⟨U, hU⟩, ⟨V, hV⟩, hsvd⟩ := exists_unitary_mul_diagonal_mul_unitary M
  set σ : Fin d → ℝ := fun i => (toEuclideanLin M).singularValues i
  set s : Fin d → ℝ := fun i => σ i ^ 2
  replace hsvd : M = U * diagonal σ * V := hsvd
  have hUU : Uᵀ * U = 1 := by
    rw [mem_unitaryGroup_iff', star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at hU
    exact hU
  have hVV : V * Vᵀ = 1 := by
    rw [mem_unitaryGroup_iff, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at hV
    exact hV
  have hUU' : U * Uᵀ = 1 := mul_eq_one_comm.1 hUU
  have hspec : M * Mᵀ = U * diagonal s * Uᵀ := by
    have h : diagonal s = diagonal σ * diagonal σ := by
      rw [diagonal_mul_diagonal]
      exact congrArg _ (funext fun i => sq (σ i))
    conv_lhs => rw [hsvd]
    simp only [h, transpose_mul, diagonal_transpose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc V, hVV, Matrix.one_mul]
  have hdiag : Uᵀ * (M * Mᵀ) * U = diagonal s := by
    simp only [hspec, Matrix.mul_assoc, hUU, Matrix.mul_one]
    simp only [← Matrix.mul_assoc, hUU, Matrix.one_mul]
  have hconj (B : Matrix (Fin d) (Fin d) ℝ) (hB : B.PosSemidef) (i) : 0 ≤ (Uᵀ * B * U) i i := by
    have h := hB.conjTranspose_mul_mul_same U
    rw [conjTranspose_eq_transpose_of_trivial] at h
    exact h.diag_nonneg
  have hs (i) : s i ∈ Set.Icc s0 s1 := by
    have h0 := hconj _ hM0 i
    have h1 := hconj _ (posSemidef_smul_one_sub_of_norm_le hA hM1) i
    simp only [Matrix.mul_sub, Matrix.sub_mul, hdiag, Matrix.mul_smul, Matrix.mul_one,
      Matrix.smul_mul, hUU] at h0 h1
    simp only [Matrix.sub_apply, Matrix.smul_apply, diagonal_apply_eq, one_apply_eq, smul_eq_mul,
      mul_one, sub_nonneg] at h0 h1
    exact ⟨h0, h1⟩
  refine ⟨U, V, s, hUU, mul_eq_one_comm.1 hVV, hs, hspec, ?_⟩
  have h : (fun i => √(s i)) = σ :=
    funext fun i => Real.sqrt_sq (LinearMap.singularValues_nonneg _ _)
  rw [h]
  exact hsvd

/-- The trace against the resolvent of `U diag(s) Uᵀ` in the eigenbasis. -/
theorem trace_mul_inv_conj {U : Matrix (Fin d) (Fin d) ℝ} {s : Fin d → ℝ} (hU : Uᵀ * U = 1)
    (hs : ∀ i, 0 ≤ s i) {ν : ℝ} (hν : 0 < ν) (A : Matrix (Fin d) (Fin d) ℝ) :
    (A * (U * diagonal s * Uᵀ + ν • 1)⁻¹).trace = ∑ i, (Uᵀ * A * U) i i / (s i + ν) := by
  have hU' : U * Uᵀ = 1 := mul_eq_one_comm.1 hU
  set D := diagonal s + ν • (1 : Matrix (Fin d) (Fin d) ℝ) with hD
  have hDu : IsUnit D.det := (Matrix.isUnit_iff_isUnit_det _).1
    (PosDef.posSemidef_add (PosSemidef.diagonal hs) (PosDef.one.smul hν)).isUnit
  have e : U * diagonal s * Uᵀ + ν • 1 = U * D * Uᵀ := by
    simp only [hD, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul,
      hU']
  have einv : (U * D * Uᵀ)⁻¹ = U * D⁻¹ * Uᵀ := by
    refine inv_eq_right_inv ?_
    simp only [Matrix.mul_assoc]
    simp only [← Matrix.mul_assoc Uᵀ, hU, Matrix.one_mul, ← Matrix.mul_assoc D,
      mul_nonsing_inv _ hDu, Matrix.one_mul, hU']
  rw [e, einv, ← trace_mul_inv_diagonal hs hν, ← hD]
  simp only [← Matrix.mul_assoc]
  rw [trace_mul_comm]
  simp only [← Matrix.mul_assoc]

/-- Rotating the features away: the residual of `M G` is that of `diag(√s) V G` against the
rotated target. -/
private lemma trace_residual_rotate {U V : Matrix (Fin d) (Fin d) ℝ} {s : Fin d → ℝ}
    (hU : Uᵀ * U = 1) {m : ℕ} (H : Matrix (Fin d) (Fin m) ℝ) (G : Matrix (Fin d) (Fin r) ℝ) :
    (Hᵀ * (1 - gramProjector (U * diagonal (fun i => √(s i)) * V * G)) * H).trace =
      ((Uᵀ * H)ᵀ * (1 - gramProjector (diagonal (fun i => √(s i)) * (V * G))) *
        (Uᵀ * H)).trace := by
  have hU' : U * Uᵀ = 1 := mul_eq_one_comm.1 hU
  have e : U * diagonal (fun i => √(s i)) * V * G = U * (diagonal (fun i => √(s i)) * (V * G)) := by
    simp only [Matrix.mul_assoc]
  rw [e, gramProjector_orthonormal_mul U hU]
  set P := gramProjector (diagonal (fun i => √(s i)) * (V * G))
  have h : Uᵀᵀ * (1 - P) * Uᵀ = 1 - U * P * Uᵀ := by
    simp only [transpose_transpose, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hU']
  rw [← h, transpose_mul]
  simp only [Matrix.mul_assoc]

/-- A feature matrix with `M Mᵀ ≥ s₀ > 0` keeps a Gaussian matrix of full column rank. -/
theorem ae_isUnit_det_gram_mul_gaussian (hs0 : 0 < s0)
    (hM0 : (M * Mᵀ - s0 • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef) (hrd : r ≤ d) :
    ∀ᵐ G ∂γ[d, r], IsUnit ((M * Matrix.of G)ᵀ * (M * Matrix.of G)).det := by
  have hpd : (M * Mᵀ).PosDef := by
    have h := PosDef.posSemidef_add hM0 (PosDef.one.smul (n := Fin d) hs0)
    rwa [sub_add_cancel] at h
  have hMu : IsUnit M := by
    have h := (Matrix.isUnit_iff_isUnit_det _).1 hpd.isUnit
    rw [det_mul, det_transpose] at h
    exact (Matrix.isUnit_iff_isUnit_det _).2 (isUnit_of_mul_isUnit_left h)
  filter_upwards [ae_isUnit_det_gram_gaussianMatrix r d hrd] with G hG
  rw [isUnit_det_gram_iff_injective] at hG ⊢
  intro v w hvw
  simp only [← mulVec_mulVec] at hvw
  exact hG (mulVec_injective_iff_isUnit.2 hMu hvw)

end Covariance

/-- **The distance to the span of Gaussian features of any covariance.** For features `M G` with
`s₀ ≤ M Mᵀ ≤ s₁` and `κ` solving `tr (M Mᵀ (M Mᵀ + κ)⁻¹) = r`, the normalised trace
`tr (Hᵀ (1 - P) H) / d` converges in probability to the limit of
`κ tr (H Hᵀ (M Mᵀ + κ)⁻¹) / d`. -/
theorem tendsto_measure_trace_residual_deviation_of_covariance {d r m : ℕ → ℕ} {ρ a h s0 s1 : ℝ}
    (hρ1 : ρ < 1) (hr0 : ∀ k, 0 < r k) (hd : Tendsto d atTop atTop)
    (hratio : Tendsto (fun k => (r k : ℝ) / (d k : ℝ)) atTop (𝓝 ρ)) (hs0 : 0 < s0)
    (M : ∀ k, Matrix (Fin (d k)) (Fin (d k)) ℝ) (H : ∀ k, Matrix (Fin (d k)) (Fin (m k)) ℝ)
    (hM0 : ∀ k, (M k * (M k)ᵀ - s0 • (1 : Matrix (Fin (d k)) (Fin (d k)) ℝ)).PosSemidef)
    (hM1 : ∀ k, ‖M k * (M k)ᵀ‖ ≤ s1)
    (hH : ∀ k j, (fun i => H k i j) ⬝ᵥ (fun i => H k i j) ≤ h) (κ : ℕ → ℝ)
    (hκ0 : ∀ k, 0 < κ k)
    (hκ : ∀ k, (M k * (M k)ᵀ * (M k * (M k)ᵀ + κ k • 1)⁻¹).trace = r k)
    (ha : Tendsto (fun k => κ k * (H k * (H k)ᵀ * (M k * (M k)ᵀ + κ k • 1)⁻¹).trace / m k)
      atTop (𝓝 a)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun k => γ[d k, r k] {G | ε ≤
      |((H k)ᵀ * (1 - gramProjector (M k * Matrix.of G)) * H k).trace / m k - a|})
      atTop (𝓝 0) := by
  choose U V s hU hV hs hspec hfac using fun k => exists_spectral_factor (hM0 k) (hM1 k)
  have hs' (k i) : 0 ≤ s k i := hs0.le.trans (hs k i).1
  have hH' (k j) : (fun i => ((U k)ᵀ * H k) i j) ⬝ᵥ (fun i => ((U k)ᵀ * H k) i j) ≤ h := by
    change ((U k)ᵀ *ᵥ fun i => H k i j) ⬝ᵥ ((U k)ᵀ *ᵥ fun i => H k i j) ≤ h
    rw [dotProduct_mulVec, ← mulVec_transpose, transpose_transpose, mulVec_mulVec]
    rw [mul_eq_one_comm.1 (hU k), one_mulVec]
    exact hH k j
  have hkappa (k) : ∑ i, s k i / (s k i + κ k) = r k := by
    have e : (U k)ᵀ * (U k * diagonal (s k) * (U k)ᵀ) * U k = diagonal (s k) := by
      simp only [Matrix.mul_assoc, hU k, Matrix.mul_one]
      simp only [← Matrix.mul_assoc, hU k, Matrix.one_mul]
    rw [← hκ k, hspec k, trace_mul_inv_conj (hU k) (hs' k) (hκ0 k), e]
    simp only [diagonal_apply_eq]
  have ha' : Tendsto (fun k => κ k * (∑ i, ((U k)ᵀ * H k * ((U k)ᵀ * H k)ᵀ) i i /
      (s k i + κ k)) / m k) atTop (𝓝 a) := by
    refine ha.congr fun k => ?_
    rw [hspec k, trace_mul_inv_conj (hU k) (hs' k) (hκ0 k)]
    simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc]
  have h := tendsto_measure_trace_residual_deviation hρ1 hr0 hd hratio s hs0 hs
    (fun k => (U k)ᵀ * H k) hH' κ hκ0 hkappa ha' hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => zero_le)
    fun k => ?_
  have hm : Measurable fun W : Fin (d k) → Fin (r k) → ℝ => fun i j => (V k * Matrix.of W) i j :=
    (continuous_const.matrix_mul continuous_id : Continuous fun W : Fin (d k) → Fin (r k) → ℝ =>
      V k * Matrix.of W).measurable
  have hmap := map_gaussianMatrix_orthogonal_mul (κ := Fin (r k)) (V k)
    (mul_eq_one_comm.1 (hV k))
  refine le_trans (measure_mono fun G hG => ?_) ((Measure.le_map_apply hm.aemeasurable _).trans_eq
    (by rw [hmap]))
  simp only [Set.mem_ofPred_eq, Set.preimage_ofPred_eq] at hG ⊢
  rwa [hfac k, trace_residual_rotate (hU k)] at hG

/-- The residual of the random target `H g / √d` is a quadratic form in `g`. -/
private lemma residual_eq_quadForm {d r : ℕ} (H : Matrix (Fin d) (Fin d) ℝ)
    (F : Matrix (Fin d) (Fin r) ℝ) (g : Fin d → ℝ) :
    ((1 - gramProjector F) *ᵥ ((√d)⁻¹ • H *ᵥ g)) ⬝ᵥ
        ((1 - gramProjector F) *ᵥ ((√d)⁻¹ • H *ᵥ g)) =
      g ⬝ᵥ ((Hᵀ * (1 - gramProjector F) * H) *ᵥ g) / d := by
  have hP := (isOrthogonalProjection_gramProjector F).one_sub
  have h := (isStarProjection_matrix_real_iff _).1 hP
  have e (v : Fin d → ℝ) : ((1 - gramProjector F) *ᵥ v) ⬝ᵥ ((1 - gramProjector F) *ᵥ v) =
      v ⬝ᵥ ((1 - gramProjector F) *ᵥ v) := by
    rw [← Matrix.dotProduct_transpose_mulVec, h.1, Matrix.mulVec_mulVec, h.2]
  have hc : (√(d : ℝ))⁻¹ * (√(d : ℝ))⁻¹ = (d : ℝ)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg _)]
  rw [e, mulVec_smul, smul_dotProduct, dotProduct_smul]
  rw [smul_smul, hc, smul_eq_mul, inv_mul_eq_div]
  congr 1
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec g, vecMul_transpose]

/-- The quadratic form of the residual concentrates, uniformly in the features. -/
private lemma measure_residual_quadForm_le {d r : ℕ} (hd : 0 < d)
    {H : Matrix (Fin d) (Fin d) ℝ} {h η : ℝ} (hH : ‖H * Hᵀ‖ ≤ h)
    (F : Matrix (Fin d) (Fin r) ℝ) (hη : 0 < η) :
    (Measure.pi fun _ : Fin d => gaussianReal 0 1)
        {g | η ≤ |g ⬝ᵥ ((Hᵀ * (1 - gramProjector F) * H) *ᵥ g) / d -
          (Hᵀ * (1 - gramProjector F) * H).trace / d|} ≤
      ENNReal.ofReal (2 * h ^ 2 / η ^ 2 / d) := by
  set Q := Hᵀ * (1 - gramProjector F) * H with hQ
  have hd' : (0 : ℝ) < d := Nat.cast_pos.2 hd
  have hQh : ‖Q‖ ≤ h := by
    have h1 : ‖H‖ * ‖H‖ ≤ h := by
      rw [← CStarRing.norm_self_mul_star, star_eq_conjTranspose,
        conjTranspose_eq_transpose_of_trivial]
      exact hH
    have h2 : ‖Hᵀ‖ = ‖H‖ := by
      rw [← conjTranspose_eq_transpose_of_trivial, l2_opNorm_conjTranspose]
    refine le_trans ?_ h1
    refine (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    refine (norm_mul_le _ _).trans ?_
    rw [h2]
    exact mul_le_of_le_one_right (norm_nonneg _)
      (isOrthogonalProjection_gramProjector F).one_sub.norm_le
  have hF : ∑ i, ∑ j, Q i j ^ 2 ≤ d * h ^ 2 := by
    refine (sum_sq_apply_le_card_mul_sq_norm Q).trans ?_
    rw [Fintype.card_fin]
    gcongr
  have hset : {g : Fin d → ℝ | η ≤ |g ⬝ᵥ (Q *ᵥ g) / d - Q.trace / d|} =
      {g | d * η ≤ |g ⬝ᵥ (Q *ᵥ g) - Q.trace|} := by
    ext g
    simp only [Set.mem_ofPred_eq, Set.mem_ofPred_eq, ← sub_div, abs_div, Nat.abs_cast,
      le_div_iff₀' hd']
  rw [hset]
  refine (measure_abs_quadForm_sub_trace_ge_le_pi (fun _ => by simp)
    (fun _ => integral_sq_gaussianReal_zero_one) (fun _ => memLp_id_gaussianReal' 4 (by simp))
    le_rfl (fun _ => by rw [integral_pow_four_gaussianReal_zero_one, add_zero]) Q
    (mul_pos hd' hη)).trans (ENNReal.ofReal_le_ofReal ?_)
  rw [add_zero]
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hF zero_le_two)
    (sq_nonneg _)).trans_eq ?_
  rw [mul_pow, div_div, div_eq_div_iff (by positivity) (by positivity)]
  ring

/-- The distance from the random target to the span of the features converges. -/
private lemma tendsto_measure_random_residual_deviation {d r : ℕ → ℕ} {a h : ℝ}
    (hd : ∀ k, 0 < d k) (hdtop : Tendsto d atTop atTop)
    (F : ∀ k, (Fin (d k) → Fin (r k) → ℝ) → Matrix (Fin (d k)) (Fin (r k)) ℝ)
    (hF : ∀ k, Measurable (F k)) (H : ∀ k, Matrix (Fin (d k)) (Fin (d k)) ℝ)
    (hH : ∀ k, ‖H k * (H k)ᵀ‖ ≤ h)
    (hQ : ∀ η, 0 < η → Tendsto (fun k => γ[d k, r k] {G | η ≤
      |((H k)ᵀ * (1 - gramProjector (F k G)) * H k).trace / d k - a|}) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun k => ((Measure.pi fun _ : Fin (d k) => gaussianReal 0 1).prod γ[d k, r k])
      {ω | ε ≤ |((1 - gramProjector (F k ω.2)) *ᵥ ((√(d k))⁻¹ • H k *ᵥ ω.1)) ⬝ᵥ
        ((1 - gramProjector (F k ω.2)) *ᵥ ((√(d k))⁻¹ • H k *ᵥ ω.1)) - a|}) atTop (𝓝 0) := by
  have hbound : Tendsto (fun k => γ[d k, r k] {G | ε / 2 ≤
      |((H k)ᵀ * (1 - gramProjector (F k G)) * H k).trace / d k - a|} +
      ENNReal.ofReal (2 * h ^ 2 / (ε / 2) ^ 2 / d k)) atTop (𝓝 0) := by
    have h0 := ENNReal.tendsto_ofReal
      ((tendsto_const_div_atTop_nhds_zero_nat (2 * h ^ 2 / (ε / 2) ^ 2)).comp hdtop)
    rw [ENNReal.ofReal_zero] at h0
    simpa using (hQ (ε / 2) (by positivity)).add h0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hbound
    (fun _ => zero_le) fun k => ?_
  set γd := Measure.pi fun _ : Fin (d k) => gaussianReal 0 1
  set E : Set ((Fin (d k) → Fin (r k) → ℝ) × (Fin (d k) → ℝ)) :=
    {z | ε / 2 ≤ |z.2 ⬝ᵥ (((H k)ᵀ * (1 - gramProjector (F k z.1)) * H k) *ᵥ z.2) / d k -
      ((H k)ᵀ * (1 - gramProjector (F k z.1)) * H k).trace / d k|} with hE
  have hEm : MeasurableSet E := by
    have hFz : Measurable fun z : (Fin (d k) → Fin (r k) → ℝ) × (Fin (d k) → ℝ) => F k z.1 :=
      (hF k).comp measurable_fst
    have hinv := TauCeti.measurable_matrix_inv.comp
      (hFz.matrix_transpose.matrix_mul hFz)
    have hP := (hFz.matrix_mul hinv).matrix_mul hFz.matrix_transpose
    have hcont : Continuous fun P : Matrix (Fin (d k)) (Fin (d k)) ℝ =>
        (H k)ᵀ * (1 - P) * H k :=
      (continuous_const.matrix_mul (continuous_const.sub continuous_id)).matrix_mul
        continuous_const
    have hQm := hcont.measurable.comp hP
    have hv := hQm.matrix_mulVec (measurable_snd (α := Fin (d k) → Fin (r k) → ℝ)
      (β := Fin (d k) → ℝ))
    have hform := Finset.measurable_sum (Finset.univ : Finset (Fin (d k))) fun i _ =>
      ((measurable_pi_apply i).comp measurable_snd).mul ((measurable_pi_apply i).comp hv)
    exact measurableSet_le measurable_const (continuous_abs.measurable.comp
      ((hform.div_const _).sub (hQm.matrix_trace.div_const _)))
  have hsec : (γd.prod γ[d k, r k]) {ω | ω.swap ∈ E} ≤
      ENNReal.ofReal (2 * h ^ 2 / (ε / 2) ^ 2 / d k) :=
    (measure_prod_swap_le _ _ _).trans (measure_prod_le_of_ae_section_le _ _ hEm
      (ae_of_all _ fun G => measure_residual_quadForm_le (hd k) (hH k) (F k G) (by positivity)))
  refine le_trans (measure_mono (t := Prod.snd ⁻¹' {G | ε / 2 ≤
      |((H k)ᵀ * (1 - gramProjector (F k G)) * H k).trace / d k - a|} ∪ {ω | ω.swap ∈ E})
    fun ω hω => ?_) ((measure_union_le _ _).trans (add_le_add ?_ hsec))
  · by_contra hc
    rw [Set.mem_union, not_or] at hc
    simp only [hE, Set.mem_preimage, Set.mem_ofPred_eq, Prod.fst_swap, Prod.snd_swap,
      not_le] at hc hω
    rw [residual_eq_quadForm] at hω
    exact hω.not_gt ((abs_sub_le _ _ a).trans_lt
      ((add_lt_add hc.2 hc.1).trans_eq (add_halves ε)))
  · exact (measurePreserving_snd.measure_preimage_le _)

/-- **Ridgeless regression on Gaussian features of any covariance** (the limit of Zavatone-Veth,
equations (12.22)–(12.23), second case, for a random target). The target is `H g / √d` with `g`
standard Gaussian, the features are `M G`, `n = r k` of them, with `mm k` samples. If
`n / mm → δ < 1`, `n / d → ρ < 1`, `κ` solves `tr (M Mᵀ (M Mᵀ + κ)⁻¹) = n` and
`κ tr (H Hᵀ (M Mᵀ + κ)⁻¹) / d → a`, then the risk converges in probability to
`a / (1 - δ) + σ² δ / (1 - δ)`. -/
theorem tendsto_measure_anisotropicRisk_deviation {mm d r : ℕ → ℕ} {δ ρ a h s0 s1 : ℝ}
    (σ_sq : ℝ) (hδ1 : δ < 1) (hnm : ∀ k, r k ≤ mm k)
    (hδ : Tendsto (fun k => (r k : ℝ) / (mm k : ℝ)) atTop (𝓝 δ)) (hρ1 : ρ < 1)
    (hr0 : ∀ k, 0 < r k) (hrd : ∀ k, r k ≤ d k) (hr : Tendsto r atTop atTop)
    (hratio : Tendsto (fun k => (r k : ℝ) / (d k : ℝ)) atTop (𝓝 ρ)) (hs0 : 0 < s0)
    (M H : ∀ k, Matrix (Fin (d k)) (Fin (d k)) ℝ)
    (hM0 : ∀ k, (M k * (M k)ᵀ - s0 • (1 : Matrix (Fin (d k)) (Fin (d k)) ℝ)).PosSemidef)
    (hM1 : ∀ k, ‖M k * (M k)ᵀ‖ ≤ s1) (hH : ∀ k, ‖H k * (H k)ᵀ‖ ≤ h) (κ : ℕ → ℝ)
    (hκ0 : ∀ k, 0 < κ k)
    (hκ : ∀ k, (M k * (M k)ᵀ * (M k * (M k)ᵀ + κ k • 1)⁻¹).trace = r k)
    (ha : Tendsto (fun k => κ k * (H k * (H k)ᵀ * (M k * (M k)ᵀ + κ k • 1)⁻¹).trace / d k)
      atTop (𝓝 a)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun k => (γ[mm k, d k].prod
        ((Measure.pi fun _ : Fin (d k) => gaussianReal 0 1).prod γ[d k, r k]))
      {x | ε ≤ |conditionalRisk σ_sq ((√(d k))⁻¹ • H k *ᵥ x.2.1) (Matrix.of x.1)
          (M k * Matrix.of x.2.2) - (a / (1 - δ) + σ_sq * (δ / (1 - δ)))|}) atTop (𝓝 0) := by
  have hF (k) : Measurable fun G : Fin (d k) → Fin (r k) → ℝ => M k * Matrix.of G :=
    (continuous_const.matrix_mul continuous_id : Continuous fun G : Fin (d k) → Fin (r k) → ℝ =>
      M k * Matrix.of G).measurable
  have hres := fun η (hη : 0 < η) => tendsto_measure_random_residual_deviation
    (a := a) (fun k => (hr0 k).trans_le (hrd k)) (tendsto_atTop_mono hrd hr)
    (fun k G => M k * Matrix.of G) hF H hH
    (fun η hη => tendsto_measure_trace_residual_deviation_of_covariance hρ1 hr0
      (tendsto_atTop_mono hrd hr) hratio hs0 M H hM0 hM1
      (fun k => dotProduct_col_le_of_norm_le (hH k)) κ hκ0 hκ ha hη) hη
  refine tendsto_measure_risk_deviation_of_residual (mm := mm) (nn := r) (n0 := d) σ_sq hδ1 hr0
    hnm hrd hr hδ
    (fun k => (Measure.pi fun _ : Fin (d k) => gaussianReal 0 1).prod γ[d k, r k])
    (fun k ω => (√(d k))⁻¹ • H k *ᵥ ω.1) (fun k ω => M k * Matrix.of ω.2)
    (fun k => (by fun_prop : Continuous fun ω : (Fin (d k) → ℝ) × (Fin (d k) → Fin (r k) → ℝ) =>
      (√(d k))⁻¹ • H k *ᵥ ω.1).measurable)
    (fun k => (hF k).comp measurable_snd) (fun k => ?_) hres hε
  exact (Measure.quasiMeasurePreserving_snd
    (μ := Measure.pi fun _ : Fin (d k) => gaussianReal 0 1) (ν := γ[d k, r k])).ae
    (ae_isUnit_det_gram_mul_gaussian hs0 (hM0 k) (hrd k))

end LinearRegression.DoubleDescent
