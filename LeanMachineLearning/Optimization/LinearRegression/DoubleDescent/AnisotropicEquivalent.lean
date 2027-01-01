/-
Copyright (c) 2026 Anh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anh Nguyen
-/
module

public import LeanMachineLearning.Optimization.LinearRegression.DoubleDescent.AnisotropicFixedTarget
public import LeanMachineLearning.Optimization.LinearRegression.DoubleDescent.StructuredAnisotropic

/-!
# Deterministic equivalents of the anisotropic ridgeless risk at finite size

The limit theorems of `AnisotropicResidual`, `AnisotropicFixedTarget` and `StructuredAnisotropic`
assume that the deterministic expression for the residual converges. It is bounded, so
`tendsto_measure_le_dist_of_forall_subseq` removes the assumption: the risk is close to the
expression at each size, whether or not the spectrum of the covariance has a limit.

## Main results

* `LinearRegression.DoubleDescent.tendsto_measure_anisotropicRisk_sub_equivalent`: random target.
* `LinearRegression.DoubleDescent.tendsto_measure_fixedTargetRisk_sub_equivalent`: fixed target.
* `LinearRegression.DoubleDescent.tendsto_measure_structuredDeepAnisotropicRisk_sub_equivalent`,
  `LinearRegression.DoubleDescent.tendsto_measure_structuredDeepFixedTargetRisk_sub_equivalent`:
  the same for deep linear networks with structured covariances.

## References

* J. A. Zavatone-Veth, *Statistical mechanics of learning in neural networks*, PhD thesis,
  equations (12.22) and (12.23). The thesis states limits.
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

/-- `κ θᵀ (M Mᵀ + κ)⁻¹ θ` lies between `0` and `‖θ‖²`. -/
private lemma mul_resolvent_quadForm_mem_Icc {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) {κ h : ℝ}
    (hκ : 0 < κ) {θ : Fin d → ℝ} (hθ : θ ⬝ᵥ θ ≤ h) :
    κ * (θ ⬝ᵥ ((M * Mᵀ + κ • 1)⁻¹ *ᵥ θ)) ∈ Set.Icc 0 h := by
  have hK : (M * Mᵀ).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using posSemidef_self_mul_conjTranspose M
  have hN : (M * Mᵀ + κ • 1).PosDef := PosDef.posSemidef_add hK (PosDef.one.smul hκ)
  have hle (v : Fin d → ℝ) : κ * (v ⬝ᵥ v) ≤ v ⬝ᵥ ((M * Mᵀ + κ • 1) *ᵥ v) := by
    have h0 := hK.dotProduct_mulVec_nonneg v
    rw [star_trivial] at h0
    rw [add_mulVec, smul_mulVec, one_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]
    linarith
  have h0 := hN.inv.posSemidef.dotProduct_mulVec_nonneg θ
  rw [star_trivial] at h0
  have h1 := (inv_mulVec_dotProduct_self_le hN hκ hle θ).2
  rw [le_div_iff₀' hκ] at h1
  exact ⟨mul_nonneg hκ.le h0, h1.trans hθ⟩

/-- `κ tr (H Hᵀ (M Mᵀ + κ)⁻¹) / m` is at most the largest squared column norm of `H`. -/
private lemma mul_trace_resolvent_mem_Icc {d m : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) {κ h : ℝ}
    (hκ : 0 < κ) (hm : 0 < m) {H : Matrix (Fin d) (Fin m) ℝ}
    (hH : ∀ j, (fun i => H i j) ⬝ᵥ (fun i => H i j) ≤ h) :
    κ * (H * Hᵀ * (M * Mᵀ + κ • 1)⁻¹).trace / m ∈ Set.Icc 0 h := by
  have e : (H * Hᵀ * (M * Mᵀ + κ • 1)⁻¹).trace =
      ∑ j, Hᵀ j ⬝ᵥ ((M * Mᵀ + κ • 1)⁻¹ *ᵥ Hᵀ j) := by
    rw [trace_mul_cycle, trace_mul_cycle]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.diag_apply, Matrix.mul_assoc]
    rfl
  have hj (j) := mul_resolvent_quadForm_mem_Icc M hκ (hH j)
  have hm' : (0 : ℝ) < m := Nat.cast_pos.2 hm
  rw [e, Finset.mul_sum]
  refine ⟨div_nonneg (Finset.sum_nonneg fun j _ => (hj j).1) hm'.le,
    (div_le_iff₀ hm').2 ((Finset.sum_le_sum fun j _ => (hj j).2).trans_eq ?_)⟩
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]

/-- `tendsto_measure_anisotropicRisk_deviation` at finite size: the risk is close to its
deterministic equivalent, which need not converge. -/
theorem tendsto_measure_anisotropicRisk_sub_equivalent {mm d r : ℕ → ℕ} {δ ρ h s0 s1 : ℝ}
    (σ_sq : ℝ) (hδ1 : δ < 1) (hnm : ∀ k, r k ≤ mm k)
    (hδ : Tendsto (fun k => (r k : ℝ) / (mm k : ℝ)) atTop (𝓝 δ)) (hρ1 : ρ < 1)
    (hr0 : ∀ k, 0 < r k) (hrd : ∀ k, r k ≤ d k) (hr : Tendsto r atTop atTop)
    (hratio : Tendsto (fun k => (r k : ℝ) / (d k : ℝ)) atTop (𝓝 ρ)) (hs0 : 0 < s0)
    (M H : ∀ k, Matrix (Fin (d k)) (Fin (d k)) ℝ)
    (hM0 : ∀ k, (M k * (M k)ᵀ - s0 • (1 : Matrix (Fin (d k)) (Fin (d k)) ℝ)).PosSemidef)
    (hM1 : ∀ k, ‖M k * (M k)ᵀ‖ ≤ s1) (hH : ∀ k, ‖H k * (H k)ᵀ‖ ≤ h) (κ : ℕ → ℝ)
    (hκ0 : ∀ k, 0 < κ k)
    (hκ : ∀ k, (M k * (M k)ᵀ * (M k * (M k)ᵀ + κ k • 1)⁻¹).trace = r k)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun k => (γ[mm k, d k].prod
        ((Measure.pi fun _ : Fin (d k) => gaussianReal 0 1).prod γ[d k, r k]))
      {x | ε ≤ |conditionalRisk σ_sq ((√(d k))⁻¹ • H k *ᵥ x.2.1) (Matrix.of x.1)
          (M k * Matrix.of x.2.2) -
        ((κ k * (H k * (H k)ᵀ * (M k * (M k)ᵀ + κ k • 1)⁻¹).trace / d k)
          / (1 - δ) + σ_sq * (δ / (1 - δ)))|}) atTop (𝓝 0) := by
  refine tendsto_measure_le_dist_of_forall_subseq
    (c := fun k => κ k * (H k * (H k)ᵀ * (M k * (M k)ᵀ + κ k • 1)⁻¹).trace / d k)
    (g := fun a => a / (1 - δ) + σ_sq * (δ / (1 - δ))) (by fun_prop)
    ((Metric.isBounded_Icc (0 : ℝ) h).subset (Set.range_subset_iff.2 fun k =>
      mul_trace_resolvent_mem_Icc (M k) (hκ0 k) ((hr0 k).trans_le (hrd k))
        (dotProduct_col_le_of_norm_le (hH k))))
    (fun φ hφ a ha ε hε => ?_) hε
  exact tendsto_measure_anisotropicRisk_deviation σ_sq hδ1 (fun k => hnm (φ k)) (hδ.comp
    hφ.tendsto_atTop) hρ1
    (fun k => hr0 (φ k)) (fun k => hrd (φ k)) (hr.comp hφ.tendsto_atTop) (hratio.comp
      hφ.tendsto_atTop)
    hs0
    (fun k => M (φ k)) (fun k => H (φ k)) (fun k => hM0 (φ k)) (fun k => hM1 (φ k))
    (fun k => hH (φ k)) (fun k => κ (φ k)) (fun k => hκ0 (φ k)) (fun k => hκ (φ k)) ha hε

/-- `tendsto_measure_fixedTargetRisk_deviation` at finite size. -/
theorem tendsto_measure_fixedTargetRisk_sub_equivalent {mm d r : ℕ → ℕ} {δ ρ h s0 s1 : ℝ}
    (σ_sq : ℝ) (hδ1 : δ < 1) (hnm : ∀ k, r k ≤ mm k)
    (hδ : Tendsto (fun k => (r k : ℝ) / (mm k : ℝ)) atTop (𝓝 δ)) (hρ1 : ρ < 1)
    (hr0 : ∀ k, 0 < r k) (hrd : ∀ k, r k ≤ d k) (hr : Tendsto r atTop atTop)
    (hratio : Tendsto (fun k => (r k : ℝ) / (d k : ℝ)) atTop (𝓝 ρ)) (hs0 : 0 < s0)
    (M : ∀ k, Matrix (Fin (d k)) (Fin (d k)) ℝ)
    (hM0 : ∀ k, (M k * (M k)ᵀ - s0 • (1 : Matrix (Fin (d k)) (Fin (d k)) ℝ)).PosSemidef)
    (hM1 : ∀ k, ‖M k * (M k)ᵀ‖ ≤ s1) (θ : ∀ k, Fin (d k) → ℝ) (hθ : ∀ k, θ k ⬝ᵥ θ k ≤ h)
    (κ : ℕ → ℝ) (hκ0 : ∀ k, 0 < κ k)
    (hκ : ∀ k, (M k * (M k)ᵀ * (M k * (M k)ᵀ + κ k • 1)⁻¹).trace = r k)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun k => (γ[mm k, d k].prod γ[d k, r k])
      {x | ε ≤ |conditionalRisk σ_sq (θ k) (Matrix.of x.1) (M k * Matrix.of x.2) -
        ((κ k * (θ k ⬝ᵥ ((M k * (M k)ᵀ + κ k • 1)⁻¹ *ᵥ θ k))) / (1 - δ) + σ_sq * (δ / (1 - δ)))|})
          atTop (𝓝 0) := by
  refine tendsto_measure_le_dist_of_forall_subseq
    (c := fun k => κ k * (θ k ⬝ᵥ ((M k * (M k)ᵀ + κ k • 1)⁻¹ *ᵥ θ k)))
    (g := fun a => a / (1 - δ) + σ_sq * (δ / (1 - δ))) (by fun_prop)
    ((Metric.isBounded_Icc (0 : ℝ) h).subset (Set.range_subset_iff.2 fun k =>
      mul_resolvent_quadForm_mem_Icc (M k) (hκ0 k) (hθ k)))
    (fun φ hφ a ha ε hε => ?_) hε
  exact tendsto_measure_fixedTargetRisk_deviation σ_sq hδ1 (fun k => hnm (φ k)) (hδ.comp
    hφ.tendsto_atTop) hρ1
    (fun k => hr0 (φ k)) (fun k => hrd (φ k)) (hr.comp hφ.tendsto_atTop) (hratio.comp
      hφ.tendsto_atTop)
    hs0
    (fun k => M (φ k)) (fun k => hM0 (φ k)) (fun k => hM1 (φ k)) (fun k => θ (φ k))
    (fun k => hθ (φ k)) (fun k => κ (φ k)) (fun k => hκ0 (φ k)) (fun k => hκ (φ k)) ha hε

/-- `tendsto_measure_structuredDeepAnisotropicRisk_deviation` at finite size. -/
theorem tendsto_measure_structuredDeepAnisotropicRisk_sub_equivalent {n : ℕ → ℕ → ℕ} {l mm : ℕ → ℕ}
    {δ ρ h s0 s1 : ℝ} (σ_sq : ℝ) (hδ1 : δ < 1)
    (hlow : ∀ k, ∀ j ≤ l k + 1, n k (l k + 1) ≤ n k j) (hpos : ∀ k, 0 < n k (l k + 1))
    (hm : ∀ k, n k (l k + 1) ≤ mm k) (htop : Tendsto (fun k => n k (l k + 1)) atTop atTop)
    (hδ : Tendsto (fun k => (n k (l k + 1) : ℝ) / (mm k : ℝ)) atTop (𝓝 δ)) (hρ1 : ρ < 1)
    (hratio : Tendsto (fun k => (n k (l k + 1) : ℝ) / (n k 0 : ℝ)) atTop (𝓝 ρ))
    (B : ∀ k ℓ, Matrix (Fin (n k (ℓ + 1))) (Fin (n k (ℓ + 1))) ℝ)
    (C : ∀ k ℓ, Matrix (Fin (n k ℓ)) (Fin (n k ℓ)) ℝ) (hB : ∀ k ℓ, IsUnit (B k ℓ).det)
    (hC : ∀ k ℓ, IsUnit (C k ℓ).det) (R H : ∀ k, Matrix (Fin (n k 0)) (Fin (n k 0)) ℝ)
    (M : ∀ k, Matrix (Fin (n k 0)) (Fin (n k 0)) ℝ) (hM : ∀ k, M k = R k * (C k 0)ᵀ)
    (hs0 : 0 < s0)
    (hM0 : ∀ k, (M k * (M k)ᵀ - s0 • (1 : Matrix (Fin (n k 0)) (Fin (n k 0)) ℝ)).PosSemidef)
    (hM1 : ∀ k, ‖M k * (M k)ᵀ‖ ≤ s1) (hH : ∀ k, ‖R k * H k * (R k * H k)ᵀ‖ ≤ h) (κ : ℕ → ℝ)
    (hκ0 : ∀ k, 0 < κ k)
    (hκ : ∀ k, (M k * (M k)ᵀ * (M k * (M k)ᵀ + κ k • 1)⁻¹).trace = n k (l k + 1))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun k => ((Measure.pi fun _ : Fin (n k 0) => gaussianReal 0 1).prod
        (γ[mm k, n k 0].prod Γ[n k, l k + 1]))
      {x | ε ≤ |conditionalRisk σ_sq (R k *ᵥ ((√(n k 0))⁻¹ • H k *ᵥ x.1)) (Matrix.of x.2.1)
          (R k * (matrixProduct (n k) (l k + 1) ⟪B k, C k, x.2.2⟫)ᵀ) -
        ((κ k * (R k * H k * (R k * H k)ᵀ * (M k * (M k)ᵀ + κ k • 1)⁻¹).trace / n k 0) / (1 - δ) +
          σ_sq * (δ / (1 - δ)))|}) atTop (𝓝 0) := by
  refine tendsto_measure_le_dist_of_forall_subseq
    (c := fun k => κ k * (R k * H k * (R k * H k)ᵀ * (M k * (M k)ᵀ + κ k • 1)⁻¹).trace / n k 0)
    (g := fun a => a / (1 - δ) + σ_sq * (δ / (1 - δ))) (by fun_prop)
    ((Metric.isBounded_Icc (0 : ℝ) h).subset (Set.range_subset_iff.2 fun k =>
      mul_trace_resolvent_mem_Icc (M k) (hκ0 k) ((hpos k).trans_le (hlow k 0 (Nat.zero_le _)))
        (dotProduct_col_le_of_norm_le (hH k))))
    (fun φ hφ a ha ε hε => ?_) hε
  exact tendsto_measure_structuredDeepAnisotropicRisk_deviation σ_sq hδ1 (fun k => hlow (φ k)) (fun
    k => hpos (φ k))
    (fun k => hm (φ k)) (htop.comp hφ.tendsto_atTop) (hδ.comp hφ.tendsto_atTop) hρ1
    (hratio.comp hφ.tendsto_atTop) (fun k => B (φ k)) (fun k => C (φ k)) (fun k => hB (φ k))
    (fun k => hC (φ k))
    (fun k => R (φ k)) (fun k => H (φ k)) (fun k => M (φ k)) (fun k => hM (φ k)) hs0
    (fun k => hM0 (φ k)) (fun k => hM1 (φ k)) (fun k => hH (φ k)) (fun k => κ (φ k))
    (fun k => hκ0 (φ k)) (fun k => hκ (φ k)) ha hε

/-- `tendsto_measure_structuredDeepFixedTargetRisk_deviation` at finite size. -/
theorem tendsto_measure_structuredDeepFixedTargetRisk_sub_equivalent {n : ℕ → ℕ → ℕ} {l mm : ℕ → ℕ}
    {δ ρ h s0 s1 : ℝ} (σ_sq : ℝ) (hδ1 : δ < 1)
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
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun k => (γ[mm k, n k 0].prod Γ[n k, l k + 1])
      {x | ε ≤ |conditionalRisk σ_sq (R k *ᵥ θ k) (Matrix.of x.1)
          (R k * (matrixProduct (n k) (l k + 1) ⟪B k, C k, x.2⟫)ᵀ) -
        ((κ k * ((R k *ᵥ θ k) ⬝ᵥ ((M k * (M k)ᵀ + κ k • 1)⁻¹ *ᵥ (R k *ᵥ θ k)))) / (1 - δ) + σ_sq *
          (δ / (1 - δ)))|}) atTop (𝓝 0) := by
  refine tendsto_measure_le_dist_of_forall_subseq
    (c := fun k => κ k * ((R k *ᵥ θ k) ⬝ᵥ ((M k * (M k)ᵀ + κ k • 1)⁻¹ *ᵥ (R k *ᵥ θ k))))
    (g := fun a => a / (1 - δ) + σ_sq * (δ / (1 - δ))) (by fun_prop)
    ((Metric.isBounded_Icc (0 : ℝ) h).subset (Set.range_subset_iff.2 fun k =>
      mul_resolvent_quadForm_mem_Icc (M k) (hκ0 k) (hθ k)))
    (fun φ hφ a ha ε hε => ?_) hε
  exact tendsto_measure_structuredDeepFixedTargetRisk_deviation σ_sq hδ1 (fun k => hlow (φ k)) (fun
    k => hpos (φ k))
    (fun k => hm (φ k)) (htop.comp hφ.tendsto_atTop) (hδ.comp hφ.tendsto_atTop) hρ1
    (hratio.comp hφ.tendsto_atTop) (fun k => B (φ k)) (fun k => C (φ k)) (fun k => hB (φ k))
    (fun k => hC (φ k))
    (fun k => R (φ k)) (fun k => M (φ k)) (fun k => hM (φ k)) hs0 (fun k => hM0 (φ k))
    (fun k => hM1 (φ k)) (fun k => θ (φ k)) (fun k => hθ (φ k)) (fun k => κ (φ k))
    (fun k => hκ0 (φ k)) (fun k => hκ (φ k)) ha hε

end LinearRegression.DoubleDescent

end
