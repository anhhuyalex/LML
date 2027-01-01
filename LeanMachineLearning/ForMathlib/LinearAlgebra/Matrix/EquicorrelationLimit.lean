/-
Copyright (c) 2026 Anh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anh Nguyen
-/
module

import LeanMachineLearning.ForMathlib.LinearAlgebra.Matrix.ReplicaSymmetric
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Topology.Order.LeftRightNhds
public import Mathlib.Topology.Algebra.Order.Field

/-!
# The strongly correlated limit of an equicorrelated precision

For `Ψ = (1 - ρ) I + ρ 1 1ᵀ` the quantity `gᵀ Ψ⁻¹ θ - gᵀ Ψ⁻¹ g / 2` diverges like `1 / (1 - ρ)`
as `ρ ↑ 1`, with a coefficient given by the parts of `g` and `θ` orthogonal to the common mode `1`.
This is the analysis of the first spike of an efficient balanced network sampling an equicorrelated
Gaussian, Eqs. (H.38)-(H.50) of J. Zavatone-Veth, *Statistical mechanics of Bayesian inference and
learning in neural networks* (2024).

## Main results

* `Matrix.tendsto_one_sub_mul_equicorrelation_gap`
* `Matrix.tendsto_equicorrelation_gap_atBot_atTop`
-/

public section

open Filter
open scoped Topology

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]

omit [Nonempty n] in
private lemma equicorrelation_gap_eq {ρ : ℝ} (hρ : ρ ≠ 1)
    (hρ' : 1 - ρ + ρ * Fintype.card n ≠ 0) (g θ : n → ℝ) :
    (1 - ρ) * (g ⬝ᵥ ((1 - ρ) • 1 + vecMulVec (fun _ => ρ) 1 : Matrix n n ℝ)⁻¹ *ᵥ θ
        - g ⬝ᵥ ((1 - ρ) • 1 + vecMulVec (fun _ => ρ) 1 : Matrix n n ℝ)⁻¹ *ᵥ g / 2)
      = g ⬝ᵥ θ - ρ * (∑ i, g i) * (∑ i, θ i) / (1 - ρ + ρ * Fintype.card n)
        - (g ⬝ᵥ g - ρ * (∑ i, g i) ^ 2 / (1 - ρ + ρ * Fintype.card n)) / 2 := by
  have ha : 1 - ρ ≠ 0 := sub_ne_zero.2 hρ.symm
  have hd : (1 : n → ℝ) ⬝ᵥ (fun _ => ρ) = ρ * Fintype.card n := by
    simp [dotProduct, mul_comm]
  have h := smul_one_add_vecMulVec_mul_eq_one (fun _ : n => ρ) 1 (mul_inv_cancel₀ ha)
    (mul_inv_cancel₀ (by rwa [hd] : 1 - ρ + (1 : n → ℝ) ⬝ᵥ (fun _ => ρ) ≠ 0))
  rw [inv_eq_right_inv h]
  have key : ∀ v : n → ℝ, (1 - ρ) * (g ⬝ᵥ ((1 - ρ)⁻¹ • (1 - (1 - ρ + ρ * Fintype.card n)⁻¹
        • vecMulVec (fun _ => ρ) 1) : Matrix n n ℝ) *ᵥ v)
      = g ⬝ᵥ v - ρ * (∑ i, g i) * (∑ i, v i) / (1 - ρ + ρ * Fintype.card n) := fun v => by
    have hv : g ⬝ᵥ vecMulVec (fun _ => ρ) (1 : n → ℝ) *ᵥ v = ρ * (∑ i, g i) * ∑ i, v i := by
      rw [vecMulVec_mulVec, dotProduct_smul]
      simp [dotProduct, Finset.mul_sum, mul_comm, mul_left_comm]
    rw [smul_mulVec, dotProduct_smul, smul_eq_mul, mul_inv_cancel_left₀ ha, sub_mulVec,
      one_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, hv, smul_eq_mul]
    ring
  rw [hd, mul_sub, ← mul_div_assoc, key, key]
  ring

/-- **The coefficient of the divergence**, Eqs. (H.43) and (H.47). -/
theorem tendsto_one_sub_mul_equicorrelation_gap (g θ : n → ℝ) :
    Tendsto (fun ρ : ℝ =>
        (1 - ρ) * (g ⬝ᵥ ((1 - ρ) • 1 + vecMulVec (fun _ => ρ) 1 : Matrix n n ℝ)⁻¹ *ᵥ θ
          - g ⬝ᵥ ((1 - ρ) • 1 + vecMulVec (fun _ => ρ) 1 : Matrix n n ℝ)⁻¹ *ᵥ g / 2))
      (𝓝[<] (1 : ℝ)) (𝓝 (g ⬝ᵥ θ - (∑ i, g i) * (∑ i, θ i) / Fintype.card n
        - (g ⬝ᵥ g - (∑ i, g i) ^ 2 / Fintype.card n) / 2)) := by
  have hN : (Fintype.card n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  set F : ℝ → ℝ := fun ρ => g ⬝ᵥ θ
    - ρ * (∑ i, g i) * (∑ i, θ i) / (1 - ρ + ρ * Fintype.card n)
    - (g ⬝ᵥ g - ρ * (∑ i, g i) ^ 2 / (1 - ρ + ρ * Fintype.card n)) / 2 with hF
  have hden : ContinuousAt (fun ρ : ℝ => 1 - ρ + ρ * Fintype.card n) 1 := by fun_prop
  have h1 : (1 : ℝ) - 1 + 1 * Fintype.card n ≠ 0 := by simp
  have hc : ContinuousAt F 1 := by
    refine (continuousAt_const.sub (ContinuousAt.div (by fun_prop) hden h1)).sub
      ((continuousAt_const.sub (ContinuousAt.div (by fun_prop) hden h1)).div_const 2)
  have hF1 : F 1 = g ⬝ᵥ θ - (∑ i, g i) * (∑ i, θ i) / Fintype.card n
      - (g ⬝ᵥ g - (∑ i, g i) ^ 2 / Fintype.card n) / 2 := by
    simp [hF]
  rw [← hF1]
  refine (hc.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  have hne : ∀ᶠ ρ in 𝓝[<] (1 : ℝ), 1 - ρ + ρ * (Fintype.card n : ℝ) ≠ 0 :=
    (hden.eventually_ne h1).filter_mono nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin, hne] with ρ (hρ : ρ < 1) hρ'
  exact (equicorrelation_gap_eq hρ.ne hρ' g θ).symm

/-- **The sign of the coefficient decides the fate of the first spike**: the gap tends to `-∞` if
the coefficient is negative (`θ` along the common mode, Eq. (H.49)) and to `+∞` if it is positive
(`θ = g`, Eq. (H.50)). -/
theorem tendsto_equicorrelation_gap_atBot_atTop (g θ : n → ℝ) :
    let L := g ⬝ᵥ θ - (∑ i, g i) * (∑ i, θ i) / Fintype.card n
      - (g ⬝ᵥ g - (∑ i, g i) ^ 2 / Fintype.card n) / 2
    let V : ℝ → ℝ := fun ρ =>
      g ⬝ᵥ ((1 - ρ) • 1 + vecMulVec (fun _ => ρ) 1 : Matrix n n ℝ)⁻¹ *ᵥ θ
        - g ⬝ᵥ ((1 - ρ) • 1 + vecMulVec (fun _ => ρ) 1 : Matrix n n ℝ)⁻¹ *ᵥ g / 2
    (L < 0 → Tendsto V (𝓝[<] (1 : ℝ)) atBot) ∧ (0 < L → Tendsto V (𝓝[<] (1 : ℝ)) atTop) := by
  intro L V
  have h := tendsto_one_sub_mul_equicorrelation_gap g θ
  have hinv : Tendsto (fun ρ : ℝ => (1 - ρ)⁻¹) (𝓝[<] (1 : ℝ)) atTop := by
    refine tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
    · have : Tendsto (fun ρ : ℝ => 1 - ρ) (𝓝 1) (𝓝 (1 - 1)) :=
        tendsto_const_nhds.sub tendsto_id
      rw [sub_self] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with ρ (hρ : ρ < 1)
      exact sub_pos.2 hρ
  have hV : ∀ᶠ ρ in 𝓝[<] (1 : ℝ), (1 - ρ)⁻¹ * ((1 - ρ) * V ρ) = V ρ := by
    filter_upwards [self_mem_nhdsWithin] with ρ (hρ : ρ < 1)
    exact inv_mul_cancel_left₀ (sub_ne_zero.2 hρ.ne') _
  exact ⟨fun hL => (hinv.atTop_mul_neg hL h).congr' hV,
    fun hL => (hinv.atTop_mul_pos hL h).congr' hV⟩

end Matrix
