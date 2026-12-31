/-
Copyright (c) 2026 Anh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anh Nguyen
-/
module

import LeanMachineLearning.ForMathlib.LinearAlgebra.Matrix.OrthogonalProjection
public import LeanMachineLearning.Optimization.LinearRegression.DoubleDescent.AnisotropicProjectorLimit
public import LeanMachineLearning.Optimization.LinearRegression.DoubleDescent.AnisotropicResidual
public import LeanMachineLearning.Optimization.LinearRegression.DoubleDescent.StructuredDeepFeatures

/-!
# Ridgeless regression on anisotropic Gaussian features with a fixed target

The features are `M G` with `G` a `d × r` standard Gaussian matrix and `s₀ ≤ M Mᵀ ≤ s₁`, and `κ`
solves `tr (M Mᵀ (M Mᵀ + κ)⁻¹) = r`. For a deterministic target `θ`, the part of `‖θ‖²` not
explained by the span of the features is `κ θᵀ (M Mᵀ + κ)⁻¹ θ` to leading order. No condition on
the direction of `θ` is needed.

## Main results

* `LinearRegression.DoubleDescent.tendsto_measure_residual_quadForm_of_covariance`: the distance
  of a fixed target from the span of the features.
* `LinearRegression.DoubleDescent.tendsto_measure_fixedTargetRisk_deviation`: the risk.
* `LinearRegression.DoubleDescent.tendsto_measure_structuredDeepFixedTargetRisk_deviation`: the
  risk of a deep linear network with structured covariances.

## References

* J. A. Zavatone-Veth, *Statistical mechanics of learning in neural networks*, PhD thesis,
  equations (12.22) and (12.23): the limit of the ridgeless risk with structured feature
  covariances, derived there by the replica method. The proof here, by the Sherman-Morrison
  formula and the concentration of a quadratic form, is not in the thesis.
-/

public section

open Filter MeasureTheory Matrix ProbabilityTheory
open scoped ENNReal Topology Matrix.Norms.L2Operator

namespace LinearRegression.DoubleDescent

local notation "γ[" a ", " b "]" => Measure.pi fun _ : Fin a => Measure.pi fun _ : Fin b =>
  gaussianReal 0 1

local notation "Γ[" n ", " L "]" => Measure.pi fun ℓ : Fin L =>
  Measure.pi fun _ : Fin (n (Fin.val ℓ + 1)) => Measure.pi fun _ : Fin (n (Fin.val ℓ)) =>
    gaussianReal 0 1

local notation "⟪" B ", " C ", " Y "⟫" =>
  fun ℓ i j => (B (Fin.val ℓ) * Matrix.of (Y ℓ) * C (Fin.val ℓ)) i j

/-- Rotating the features away: the residual of `θ` for the features `M G`, with
`M = U diag(√s) V`, is that of `Uᵀ θ` for the features `diag(√s) V G`. -/
private lemma quadForm_residual_rotate {d r : ℕ} {U V : Matrix (Fin d) (Fin d) ℝ} {s : Fin d → ℝ}
    (hU : Uᵀ * U = 1) (θ : Fin d → ℝ) (G : Matrix (Fin d) (Fin r) ℝ) :
    θ ⬝ᵥ ((1 - gramProjector (U * diagonal (fun i => √(s i)) * V * G)) *ᵥ θ) =
      (Uᵀ *ᵥ θ) ⬝ᵥ
        ((1 - gramProjector (diagonal (fun i => √(s i)) * (V * G))) *ᵥ (Uᵀ *ᵥ θ)) := by
  have hU' : U * Uᵀ = 1 := mul_eq_one_comm.1 hU
  have e : U * diagonal (fun i => √(s i)) * V * G = U * (diagonal (fun i => √(s i)) * (V * G)) := by
    simp only [Matrix.mul_assoc]
  rw [e, gramProjector_orthonormal_mul U hU]
  set P := gramProjector (diagonal (fun i => √(s i)) * (V * G))
  have h : 1 - U * P * Uᵀ = U * (1 - P) * Uᵀ := by
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hU']
  rw [h, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec]
  rw [← mulVec_transpose]

/-- **The distance of a fixed target from the span of Gaussian features of any covariance.** For
features `M G` with `s₀ ≤ M Mᵀ ≤ s₁`, `κ` solving `tr (M Mᵀ (M Mᵀ + κ)⁻¹) = r`, `r / d → ρ < 1`
and targets `θ` of squared norm at most `h` with `κ θᵀ (M Mᵀ + κ)⁻¹ θ → a`, the quadratic form
`θᵀ (1 - P) θ` converges to `a` in probability. -/
theorem tendsto_measure_residual_quadForm_of_covariance {d r : ℕ → ℕ} {ρ a h s0 s1 : ℝ}
    (hρ1 : ρ < 1) (hr0 : ∀ k, 0 < r k) (hd : Tendsto d atTop atTop)
    (hratio : Tendsto (fun k => (r k : ℝ) / (d k : ℝ)) atTop (𝓝 ρ)) (hs0 : 0 < s0)
    (M : ∀ k, Matrix (Fin (d k)) (Fin (d k)) ℝ)
    (hM0 : ∀ k, (M k * (M k)ᵀ - s0 • (1 : Matrix (Fin (d k)) (Fin (d k)) ℝ)).PosSemidef)
    (hM1 : ∀ k, ‖M k * (M k)ᵀ‖ ≤ s1) (θ : ∀ k, Fin (d k) → ℝ) (hθ : ∀ k, θ k ⬝ᵥ θ k ≤ h)
    (κ : ℕ → ℝ) (hκ0 : ∀ k, 0 < κ k)
    (hκ : ∀ k, (M k * (M k)ᵀ * (M k * (M k)ᵀ + κ k • 1)⁻¹).trace = r k)
    (ha : Tendsto (fun k => κ k * (θ k ⬝ᵥ ((M k * (M k)ᵀ + κ k • 1)⁻¹ *ᵥ θ k))) atTop (𝓝 a))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun k => γ[d k, r k] {G | ε ≤
      |θ k ⬝ᵥ ((1 - gramProjector (M k * Matrix.of G)) *ᵥ θ k) - a|}) atTop (𝓝 0) := by
  choose U V s hU hV hs hspec hfac using fun k => exists_spectral_factor (hM0 k) (hM1 k)
  have hs' (k i) : 0 ≤ s k i := hs0.le.trans (hs k i).1
  set u := fun k => (U k)ᵀ *ᵥ θ k with hu
  have huh (k) : u k ⬝ᵥ u k ≤ h := by
    simp only [hu]
    rw [dotProduct_mulVec, ← mulVec_transpose, transpose_transpose, mulVec_mulVec]
    rw [mul_eq_one_comm.1 (hU k), one_mulVec]
    exact hθ k
  have hkappa (k) : ∑ i, s k i / (s k i + κ k) = r k := by
    have e : (U k)ᵀ * (U k * diagonal (s k) * (U k)ᵀ) * U k = diagonal (s k) := by
      simp only [Matrix.mul_assoc, hU k, Matrix.mul_one]
      simp only [← Matrix.mul_assoc, hU k, Matrix.one_mul]
    rw [← hκ k, hspec k, trace_mul_inv_conj (hU k) (hs' k) (hκ0 k), e]
    simp only [diagonal_apply_eq]
  have hlim : Tendsto (fun k => ∑ i, u k i ^ 2 * (κ k / (s k i + κ k))) atTop (𝓝 a) := by
    refine ha.congr fun k => ?_
    have h := trace_mul_inv_conj (hU k) (hs' k) (hκ0 k) (vecMulVec (θ k) (θ k))
    rw [vecMulVec_mul, trace_vecMulVec, dotProduct_comm, ← dotProduct_mulVec] at h
    rw [hspec k, h, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [hu, mul_vecMulVec, vecMulVec_mul, vecMulVec_apply, ← mulVec_transpose]
    ring
  have hdev := tendsto_measure_projector_quadForm_deviation hρ1 hr0 hd hratio s hs0 hs κ hκ0
    hkappa u huh (half_pos hε)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdev
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [(Metric.tendsto_nhds.1 hlim) (ε / 2) (half_pos hε)] with k hk
  rw [Real.dist_eq] at hk
  have hm : Measurable fun W : Fin (d k) → Fin (r k) → ℝ => fun i j => (V k * Matrix.of W) i j :=
    (continuous_const.matrix_mul continuous_id : Continuous fun W : Fin (d k) → Fin (r k) → ℝ =>
      V k * Matrix.of W).measurable
  have hmap := map_gaussianMatrix_orthogonal_mul (κ := Fin (r k)) (V k)
    (mul_eq_one_comm.1 (hV k))
  refine le_trans (measure_mono fun G hG => ?_) ((Measure.le_map_apply hm.aemeasurable _).trans_eq
    (by rw [hmap]))
  simp only [Set.mem_ofPred_eq, Set.preimage_ofPred_eq] at hG ⊢
  rw [hfac k, quadForm_residual_rotate (hU k)] at hG
  have h := hG.trans (abs_sub_le _ (∑ i, u k i ^ 2 * (κ k / (s k i + κ k))) a)
  simp only [hu] at h hk ⊢
  change ε / 2 ≤ |(U k)ᵀ *ᵥ θ k ⬝ᵥ ((1 - gramProjector (diagonal (fun i => √(s k i)) *
    (V k * Matrix.of G))) *ᵥ ((U k)ᵀ *ᵥ θ k)) - _|
  linarith

/-- **Ridgeless regression on Gaussian features of any covariance, for a fixed target** (the limit
of Zavatone-Veth, equations (12.22)-(12.23), second case). The target `θ` is deterministic with
squared norm at most `h`, the features are `M G`, `n = r k` of them, with `mm k` samples. If
`n / mm → δ < 1`, `n / d → ρ < 1`, `κ` solves `tr (M Mᵀ (M Mᵀ + κ)⁻¹) = n` and
`κ θᵀ (M Mᵀ + κ)⁻¹ θ → a`, then the risk converges in probability to
`a / (1 - δ) + σ² δ / (1 - δ)`. -/
theorem tendsto_measure_fixedTargetRisk_deviation {mm d r : ℕ → ℕ} {δ ρ a h s0 s1 : ℝ}
    (σ_sq : ℝ) (hδ1 : δ < 1) (hnm : ∀ k, r k ≤ mm k)
    (hδ : Tendsto (fun k => (r k : ℝ) / (mm k : ℝ)) atTop (𝓝 δ)) (hρ1 : ρ < 1)
    (hr0 : ∀ k, 0 < r k) (hrd : ∀ k, r k ≤ d k) (hr : Tendsto r atTop atTop)
    (hratio : Tendsto (fun k => (r k : ℝ) / (d k : ℝ)) atTop (𝓝 ρ)) (hs0 : 0 < s0)
    (M : ∀ k, Matrix (Fin (d k)) (Fin (d k)) ℝ)
    (hM0 : ∀ k, (M k * (M k)ᵀ - s0 • (1 : Matrix (Fin (d k)) (Fin (d k)) ℝ)).PosSemidef)
    (hM1 : ∀ k, ‖M k * (M k)ᵀ‖ ≤ s1) (θ : ∀ k, Fin (d k) → ℝ) (hθ : ∀ k, θ k ⬝ᵥ θ k ≤ h)
    (κ : ℕ → ℝ) (hκ0 : ∀ k, 0 < κ k)
    (hκ : ∀ k, (M k * (M k)ᵀ * (M k * (M k)ᵀ + κ k • 1)⁻¹).trace = r k)
    (ha : Tendsto (fun k => κ k * (θ k ⬝ᵥ ((M k * (M k)ᵀ + κ k • 1)⁻¹ *ᵥ θ k))) atTop (𝓝 a))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun k => (γ[mm k, d k].prod γ[d k, r k])
      {x | ε ≤ |conditionalRisk σ_sq (θ k) (Matrix.of x.1) (M k * Matrix.of x.2) -
        (a / (1 - δ) + σ_sq * (δ / (1 - δ)))|}) atTop (𝓝 0) := by
  have hF (k) : Measurable fun G : Fin (d k) → Fin (r k) → ℝ => M k * Matrix.of G :=
    (continuous_const.matrix_mul continuous_id : Continuous fun G : Fin (d k) → Fin (r k) → ℝ =>
      M k * Matrix.of G).measurable
  have hres (η : ℝ) (hη : 0 < η) : Tendsto (fun k => γ[d k, r k] {G | η ≤
      |((1 - gramProjector (M k * Matrix.of G)) *ᵥ θ k) ⬝ᵥ
        ((1 - gramProjector (M k * Matrix.of G)) *ᵥ θ k) - a|}) atTop (𝓝 0) := by
    refine (tendsto_measure_residual_quadForm_of_covariance hρ1 hr0 (tendsto_atTop_mono hrd hr)
      hratio hs0 M hM0 hM1 θ hθ κ hκ0 hκ ha hη).congr fun k => ?_
    congr 1
    ext G
    have h := (isStarProjection_matrix_real_iff _).1
      (isOrthogonalProjection_gramProjector (M k * Matrix.of G)).one_sub
    have e : ((1 - gramProjector (M k * Matrix.of G)) *ᵥ θ k) ⬝ᵥ
        ((1 - gramProjector (M k * Matrix.of G)) *ᵥ θ k) =
          θ k ⬝ᵥ ((1 - gramProjector (M k * Matrix.of G)) *ᵥ θ k) := by
      rw [← Matrix.dotProduct_transpose_mulVec, h.1, mulVec_mulVec, h.2]
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, e]
  exact tendsto_measure_risk_deviation_of_residual (mm := mm) (nn := r) (n0 := d) σ_sq hδ1 hr0
    hnm hrd hr hδ (fun k => γ[d k, r k]) (fun k _ => θ k) (fun k G => M k * Matrix.of G)
    (fun _ => measurable_const) hF
    (fun k => ae_isUnit_det_gram_mul_gaussian hs0 (hM0 k) (hrd k)) hres hε

/-- **The learning curve of a deep linear network with structured covariances below the sample size,
for a fixed target** (Zavatone-Veth, Proposition 12.3.2, second case). Layers `B_ℓ W_ℓ C_ℓ`, data
`Z R`, `d` inputs, narrowest layer `r` (not the input), `mm` samples, `r / mm → δ < 1`,
`r / d → ρ < 1`, `M = R C₀ᵀ` with `s₀ ≤ M Mᵀ ≤ s₁`, and a deterministic target with
`‖R θ‖² ≤ h` and `κ (R θ)ᵀ (M Mᵀ + κ)⁻¹ (R θ) → a`. The risk converges in probability to
`a / (1 - δ) + σ² δ / (1 - δ)`. -/
theorem tendsto_measure_structuredDeepFixedTargetRisk_deviation {n : ℕ → ℕ → ℕ} {l mm : ℕ → ℕ}
    {δ ρ a h s0 s1 : ℝ} (σ_sq : ℝ) (hδ1 : δ < 1)
    (hlow : ∀ k, ∀ j ≤ l k + 1, n k (l k + 1) ≤ n k j) (hpos : ∀ k, 0 < n k (l k + 1))
    (hm : ∀ k, n k (l k + 1) ≤ mm k) (htop : Tendsto (fun k => n k (l k + 1)) atTop atTop)
    (hδ : Tendsto (fun k => (n k (l k + 1) : ℝ) / (mm k : ℝ)) atTop (𝓝 δ)) (hρ1 : ρ < 1)
    (hratio : Tendsto (fun k => (n k (l k + 1) : ℝ) / (n k 0 : ℝ)) atTop (𝓝 ρ))
    (B : ∀ k ℓ, Matrix (Fin (n k (ℓ + 1))) (Fin (n k (ℓ + 1))) ℝ)
    (C : ∀ k ℓ, Matrix (Fin (n k ℓ)) (Fin (n k ℓ)) ℝ) (hB : ∀ k ℓ, IsUnit (B k ℓ).det)
    (hC : ∀ k ℓ, IsUnit (C k ℓ).det) (R M : ∀ k, Matrix (Fin (n k 0)) (Fin (n k 0)) ℝ)
    (hM : ∀ k, M k = R k * (C k 0)ᵀ) (hs0 : 0 < s0)
    (hM0 : ∀ k, (M k * (M k)ᵀ - s0 • (1 : Matrix (Fin (n k 0)) (Fin (n k 0)) ℝ)).PosSemidef)
    (hM1 : ∀ k, ‖M k * (M k)ᵀ‖ ≤ s1) (θ : ∀ k, Fin (n k 0) → ℝ)
    (hθ : ∀ k, (R k *ᵥ θ k) ⬝ᵥ (R k *ᵥ θ k) ≤ h) (κ : ℕ → ℝ) (hκ0 : ∀ k, 0 < κ k)
    (hκ : ∀ k, (M k * (M k)ᵀ * (M k * (M k)ᵀ + κ k • 1)⁻¹).trace = n k (l k + 1))
    (ha : Tendsto (fun k => κ k * ((R k *ᵥ θ k) ⬝ᵥ
      ((M k * (M k)ᵀ + κ k • 1)⁻¹ *ᵥ (R k *ᵥ θ k)))) atTop (𝓝 a)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun k => (γ[mm k, n k 0].prod Γ[n k, l k + 1])
      {x | ε ≤ |conditionalRisk σ_sq (R k *ᵥ θ k) (Matrix.of x.1)
          (R k * (matrixProduct (n k) (l k + 1) ⟪B k, C k, x.2⟫)ᵀ) -
        (a / (1 - δ) + σ_sq * (δ / (1 - δ)))|}) atTop (𝓝 0) := by
  have h := tendsto_measure_fixedTargetRisk_deviation (mm := mm) (d := fun k => n k 0)
    (r := fun k => n k (l k + 1)) σ_sq hδ1 hm hδ hρ1 hpos (fun k => hlow k 0 (Nat.zero_le _))
    htop hratio hs0 M hM0 hM1 (fun k => R k *ᵥ θ k) hθ κ hκ0 hκ ha hε
  refine h.congr fun k => ?_
  simp only [hM k]
  exact (measure_structuredDeepFeatureRisk_eq (n k) (l k) (hlow k) (hm k) (B k) (C k) (hB k)
    (hC k) (R k) σ_sq (R k *ᵥ θ k)
    (s := {y | ε ≤ |y - (a / (1 - δ) + σ_sq * (δ / (1 - δ)))|})
    (measurableSet_le measurable_const (by fun_prop))).symm

end LinearRegression.DoubleDescent

end
