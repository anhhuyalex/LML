/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.SpecificCodomains.Pi
public import Mathlib.Probability.StrongLaw
public import Mathlib.Topology.Instances.Matrix

/-!
# The classical limit of ridge regression

The ridge estimator with regularisation `n κ` on `n` observations is `θ̂ = M (X θ⋆ + ε)` with
`M = (Xᵀ X + n κ)⁻¹ Xᵀ`. In fixed dimension its bias and variance have limits as `n → ∞`.

## Main results

* `LinearRegression.tendsto_ridge_bias_variance`: if `n⁻¹ Xₙᵀ Xₙ → S`, then the bias converges and
  `n` times the variance converges.
* `LinearRegression.ae_tendsto_ridge_bias_variance`: the same almost surely for pairwise
  independent, identically distributed rows with second-moment matrix `S`.
-/

public section

open Matrix MeasureTheory ProbabilityTheory Filter
open scoped Topology

namespace LinearRegression

/-- The matrix `(Aᵀ A + l)⁻¹ Aᵀ` of the ridge estimator with the design `A` and the penalty `l`. -/
local notation "ridgeMatrix[" A ", " l "]" => (Aᵀ * A + l • 1)⁻¹ * Aᵀ

variable {d : Type*} [Fintype d] [DecidableEq d]

/-- **Classical limit of ridge regression.** If the normalised Gram matrices of the designs `X n`
converge to `S` and `S + κ` is invertible, the bias `‖(M X - 1) θ‖²_Σ` of ridge regression with
regularisation `n κ` converges to `κ² ‖(S + κ)⁻¹ θ‖²_Σ`, and `n` times the variance trace
`Tr (M Mᵀ Σ)` converges to `Tr ((S + κ)⁻¹ S (S + κ)⁻¹ Σ)`. -/
theorem tendsto_ridge_bias_variance (Sig S : Matrix d d ℝ) {κ : ℝ} (h : (S + κ • 1).det ≠ 0)
    (X : (n : ℕ) → Matrix (Fin n) d ℝ)
    (hX : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ • ((X n)ᵀ * X n)) atTop (𝓝 S)) (θ : d → ℝ) :
    Tendsto (fun n : ℕ => ((ridgeMatrix[X n, (n : ℝ) * κ] * X n - 1) *ᵥ θ) ⬝ᵥ
        (Sig *ᵥ ((ridgeMatrix[X n, (n : ℝ) * κ] * X n - 1) *ᵥ θ))) atTop
        (𝓝 (κ ^ 2 * (((S + κ • 1)⁻¹ *ᵥ θ) ⬝ᵥ (Sig *ᵥ ((S + κ • 1)⁻¹ *ᵥ θ))))) ∧
      Tendsto (fun n : ℕ => (n : ℝ) *
        trace (ridgeMatrix[X n, (n : ℝ) * κ] * ridgeMatrix[X n, (n : ℝ) * κ]ᵀ * Sig)) atTop
        (𝓝 (trace ((S + κ • 1)⁻¹ * S * (S + κ • 1)⁻¹ * Sig))) := by
  obtain ⟨M, hMdef⟩ : ∃ M : (n : ℕ) → Matrix d (Fin n) ℝ,
      ∀ n : ℕ, M n = ridgeMatrix[X n, (n : ℝ) * κ] := ⟨_, fun _ => rfl⟩
  simp only [← hMdef]
  set G : ℕ → Matrix d d ℝ := fun n : ℕ => (n : ℝ)⁻¹ • ((X n)ᵀ * X n) with hG
  set B : ℕ → Matrix d d ℝ := fun n => (G n + κ • 1)⁻¹ with hBdef
  have hGk : Tendsto (fun n => G n + κ • 1) atTop (𝓝 (S + κ • 1)) := hX.add_const _
  have hB : Tendsto B atTop (𝓝 (S + κ • 1)⁻¹) :=
    (continuousAt_matrix_inv _ (by
      rw [Ring.inverse_eq_inv']
      exact continuousAt_inv₀ h)).tendsto.comp hGk
  have hdet : ∀ᶠ n : ℕ in atTop, (G n + κ • 1).det ≠ 0 :=
    (continuous_id.matrix_det.continuousAt.tendsto.comp hGk).eventually_ne h
  have hM : ∀ᶠ n : ℕ in atTop, M n = (n : ℝ)⁻¹ • (B n * (X n)ᵀ) ∧ M n * X n - 1 = -κ • B n := by
    filter_upwards [hdet, eventually_ne_atTop 0] with n hn h0
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 h0
    have hA : (X n)ᵀ * X n + ((n : ℝ) * κ) • 1 = (n : ℝ) • (G n + κ • 1) := by
      rw [hG, smul_add, smul_inv_smul₀ hn0, smul_smul]
    have hinv : ((X n)ᵀ * X n + ((n : ℝ) * κ) • 1)⁻¹ = (n : ℝ)⁻¹ • B n := by
      refine inv_eq_left_inv ?_
      rw [hA, Matrix.smul_mul, Matrix.mul_smul, inv_smul_smul₀ hn0]
      exact nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hn)
    have hMn : M n = (n : ℝ)⁻¹ • (B n * (X n)ᵀ) := by
      rw [hMdef, hinv, Matrix.smul_mul]
    refine ⟨hMn, ?_⟩
    have h1 : B n * (G n + κ • 1) = 1 := nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hn)
    have h2 : M n * X n = B n * G n := by
      simp only [hMn, hG, Matrix.smul_mul, Matrix.mul_assoc, Matrix.mul_smul]
    have h3 : B n * G n = 1 - κ • B n := eq_sub_of_add_eq <| by
      simpa only [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one] using h1
    rw [h2, h3, sub_sub_cancel_left, neg_smul]
  constructor
  · have hc : Continuous fun C : Matrix d d ℝ => (C *ᵥ θ) ⬝ᵥ (Sig *ᵥ (C *ᵥ θ)) := by fun_prop
    refine ((hc.tendsto _).comp hB |>.const_mul (κ ^ 2)).congr' ?_
    filter_upwards [hM] with n hn
    simp only [Function.comp_apply, hn.2, smul_mulVec, mulVec_smul, smul_dotProduct,
      dotProduct_smul, smul_eq_mul]
    ring
  · have hc : Continuous fun p : Matrix d d ℝ × Matrix d d ℝ => trace (p.1 * p.2 * p.1 * Sig) := by
      fun_prop
    refine ((hc.tendsto ((S + κ • 1)⁻¹, S)).comp (hB.prodMk_nhds hX)).congr' ?_
    filter_upwards [hM, eventually_ne_atTop 0] with n hn h0
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 h0
    have hBt : (B n)ᵀ = B n := by
      simp [hBdef, hG, transpose_nonsing_inv]
    have hMM : M n * (M n)ᵀ = (n : ℝ)⁻¹ • (B n * G n * B n) := by
      simp only [hn.1, transpose_smul, transpose_mul, transpose_transpose, hBt, hG,
        Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc]
    simp only [Function.comp_apply, hMM, Matrix.smul_mul, trace_smul, smul_eq_mul]
    rw [mul_inv_cancel_left₀ hn0]

/-- The design with the first `n` observations `x 0 ω, …, x (n - 1) ω` as rows. -/
local notation "design[" x ", " n ", " ω "]" => Matrix.of fun i : Fin n => x (i : ℕ) ω

/-- **Classical limit of ridge regression for a random design.** For pairwise independent,
identically distributed, square-integrable rows `x i` with second-moment matrix `S`, the limits of
`tendsto_ridge_bias_variance` hold almost surely. -/
theorem ae_tendsto_ridge_bias_variance {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    (x : ℕ → Ω → d → ℝ) (hx : MemLp (x 0) 2 P)
    (hind : Pairwise fun i j => IndepFun (x i) (x j) P)
    (hid : ∀ i, IdentDistrib (x i) (x 0) P P) (Sig S : Matrix d d ℝ)
    (hS : ∀ j k, ∫ ω, x 0 ω j * x 0 ω k ∂P = S j k) {κ : ℝ} (h : (S + κ • 1).det ≠ 0)
    (θ : d → ℝ) :
    ∀ᵐ ω ∂P,
      Tendsto (fun n : ℕ =>
          ((ridgeMatrix[design[x, n, ω], (n : ℝ) * κ] * design[x, n, ω] - 1) *ᵥ θ) ⬝ᵥ
            (Sig *ᵥ ((ridgeMatrix[design[x, n, ω], (n : ℝ) * κ] * design[x, n, ω] - 1) *ᵥ θ)))
          atTop (𝓝 (κ ^ 2 * (((S + κ • 1)⁻¹ *ᵥ θ) ⬝ᵥ (Sig *ᵥ ((S + κ • 1)⁻¹ *ᵥ θ))))) ∧
        Tendsto (fun n : ℕ => (n : ℝ) * trace (ridgeMatrix[design[x, n, ω], (n : ℝ) * κ] *
          ridgeMatrix[design[x, n, ω], (n : ℝ) * κ]ᵀ * Sig)) atTop
          (𝓝 (trace ((S + κ • 1)⁻¹ * S * (S + κ • 1)⁻¹ * Sig))) := by
  let g : (d → ℝ) → (d → d → ℝ) := fun v j k => v j * v k
  have hg : Measurable g := by fun_prop
  have hint (j k : d) : Integrable (fun ω => x 0 ω j * x 0 ω k) P :=
    (hx.eval j).integrable_mul (hx.eval k)
  have hgx : Integrable (g ∘ x 0) P :=
    .of_eval fun j => .of_eval fun k => hint j k
  have hmean : ∫ ω, g (x 0 ω) ∂P = S := by
    funext j k
    rw [eval_integral fun j => Integrable.of_eval fun k => hint j k, eval_integral (hint j)]
    exact hS j k
  filter_upwards [strong_law_ae (fun i => g ∘ x i) hgx (fun i j hij => (hind hij).comp hg hg)
    fun i => (hid i).comp hg] with ω hω
  refine tendsto_ridge_bias_variance Sig S h (fun n => design[x, n, ω]) ?_ θ
  simp only [Function.comp_apply] at hω
  rw [hmean] at hω
  refine hω.congr fun n => congrArg ((n : ℝ)⁻¹ • ·) ?_
  funext j k
  rw [Finset.sum_apply, Finset.sum_apply]
  exact (Fin.sum_univ_eq_sum_range (fun i => x i ω j * x i ω k) n).symm

end LinearRegression
