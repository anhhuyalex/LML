/-
Copyright (c) 2026 Anh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anh Nguyen
-/
module

import LeanMachineLearning.ForMathlib.LinearAlgebra.Matrix.RidgeResolvent
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.GaussianCholesky
import LeanMachineLearning.Optimization.NTK.Foundations.MatrixMeasurability
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Probability.Distributions.Gaussian.Real
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.MatrixOps

/-!
# Whitening a random-feature ridge regression with Gaussian data and features

Data `X = Z₀ S`, features `F = D G C⁻¹`, where `G` is any measurable function of the products
`Zₗ Aₗ` of independent Gaussian matrices, and ridge penalty `lam ‖C⁻¹ v‖²`. In a deep linear
random feature model, `D` and `C` are the square roots of the input covariances of the first layer
and of the penalty, and `G` is the product of the matrices `Zₗ Aₗ`
(see `Matrix.mul_eq_mul_of_chain`).

## Main results

* `LinearRegression.dotProduct_ridgeError_eq_whitened`: the generalization error depends on `Z₀`
  only through `Z₀ (S D)`, on the teacher through `D⁻¹ w`, and `C` cancels.
* `LinearRegression.map_randomFeatureRidgeError_eq`: **Lemma 12.2.1** of Zavatone-Veth's thesis.
  The law of the error is that of the model with isotropic inputs, data covariance
  `(S D)ᵀ (S D)`, teacher `D⁻¹ w`, and layers with the same Gram matrices.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix NTK

namespace LinearRegression

variable {p n q : Type*} [Fintype p] [Fintype n] [Fintype q] [DecidableEq n] [DecidableEq q]

/-- **Whitening identity** for the generalization error of anisotropic ridge regression with
features `D * G * C⁻¹`. -/
theorem dotProduct_ridgeError_eq_whitened (Z : Matrix p n ℝ) (S D : Matrix n n ℝ)
    (hD : IsUnit D.det) (G : Matrix n q ℝ) (C : Matrix q q ℝ) (hC : IsUnit C.det) (lam : ℝ)
    (w : n → ℝ) (ξ : p → ℝ) :
    let H := Z * S * (D * G * C⁻¹)
    let v := (lam • (C * Cᵀ)⁻¹ + Hᵀ * H)⁻¹ *ᵥ (Hᵀ *ᵥ ((Z * S) *ᵥ w + ξ))
    let e := S *ᵥ ((D * G * C⁻¹) *ᵥ v - w)
    let M := Z * (S * D)
    let u := G *ᵥ ((lam • 1 + (M * G)ᵀ * (M * G))⁻¹ *ᵥ
      ((M * G)ᵀ *ᵥ (M *ᵥ (D⁻¹ *ᵥ w) + ξ))) - D⁻¹ *ᵥ w
    e ⬝ᵥ e = u ⬝ᵥ (((S * D)ᵀ * (S * D)) *ᵥ u) := by
  intro H v e M u
  have hHC : H * C = M * G := by
    simp only [H, M, Matrix.mul_assoc, nonsing_inv_mul C hC, Matrix.mul_one]
  have hy : (Z * S) *ᵥ w = M *ᵥ (D⁻¹ *ᵥ w) := by
    simp only [M, mulVec_mulVec, Matrix.mul_assoc, mul_nonsing_inv D hD, Matrix.mul_one]
  have hv : v = C *ᵥ ((lam • 1 + (M * G)ᵀ * (M * G))⁻¹ *ᵥ
      ((M * G)ᵀ *ᵥ (M *ᵥ (D⁻¹ *ᵥ w) + ξ))) := by
    have h := inv_smul_inv_add_transpose_mul_self_mul_transpose hC H lam
    rw [hHC] at h
    change (lam • (C * Cᵀ)⁻¹ + Hᵀ * H)⁻¹ *ᵥ (Hᵀ *ᵥ ((Z * S) *ᵥ w + ξ)) = _
    rw [hy, mulVec_mulVec _ _ Hᵀ, h, ← mulVec_mulVec, ← mulVec_mulVec]
  have he : e = (S * D) *ᵥ u := by
    have hw : w = D *ᵥ (D⁻¹ *ᵥ w) := by rw [mulVec_mulVec, mul_nonsing_inv D hD, one_mulVec]
    simp only [e, u, hv]
    rw [← mulVec_mulVec u, mulVec_sub D, ← hw]
    simp only [mulVec_mulVec, Matrix.mul_assoc, nonsing_inv_mul_cancel_left C _ hC]
  rw [he, ← mulVec_mulVec u (S * D)ᵀ, dotProduct_mulVec u, vecMul_transpose]

omit [DecidableEq n] in
/-- The whitened error is a measurable function of the whitened data, the feature matrix and the
noise. -/
private lemma measurable_whitenedError {Ω : Type*} [MeasurableSpace Ω] {M : Ω → Matrix p n ℝ}
    {G : Ω → Matrix n q ℝ} {ξ : Ω → p → ℝ} (hM : Measurable M) (hG : Measurable G)
    (hξ : Measurable ξ) (lam : ℝ) (w : n → ℝ) (Γ₀ : Matrix n n ℝ) :
    Measurable fun ω =>
      let u := G ω *ᵥ ((lam • 1 + (M ω * G ω)ᵀ * (M ω * G ω))⁻¹ *ᵥ
        ((M ω * G ω)ᵀ *ᵥ (M ω *ᵥ w + ξ ω))) - w
      u ⬝ᵥ (Γ₀ *ᵥ u) := by
  have hMG := Measurable.matrix_mul hM hG
  have hreg : Measurable fun ω => lam • (1 : Matrix q q ℝ) + (M ω * G ω)ᵀ * (M ω * G ω) :=
    Measurable.of_eval_matrix _ fun i j => measurable_const.add
      ((Measurable.matrix_mul (Measurable.matrix_transpose hMG) hMG).eval_matrix (i := i) (j := j))
  have hu := (Measurable.matrix_mulVec hG (Measurable.matrix_mulVec
    (TauCeti.measurable_matrix_inv.comp hreg)
    (Measurable.matrix_mulVec (Measurable.matrix_transpose hMG)
      ((Measurable.matrix_mulVec hM (measurable_const (a := w))).add hξ)))).sub
    (measurable_const (a := w))
  exact Finset.measurable_sum _ fun i _ => ((measurable_pi_apply i).comp hu).mul
    ((measurable_pi_apply i).comp (Measurable.matrix_mulVec (measurable_const (a := Γ₀)) hu))

/-- Multiplying each layer of a family of arrays on the right by a fixed matrix is measurable. -/
private lemma measurable_layerProducts {I : Type*} {ρ K Q : I → Type*} [∀ l, Fintype (K l)]
    (E : ∀ l, Matrix (K l) (Q l) ℝ) :
    Measurable fun (Z : ∀ l, ρ l → K l → ℝ) l i j => (Matrix.of (Z l) * E l) i j :=
  Measurable.of_eval fun l => (Matrix.measurable_array_mul_const (E l)).comp (measurable_pi_apply l)

/-- The law of a function of the three independent pieces, when the first two are transformed. -/
private lemma map_eq_map_map_prod {α β α' β' γ E : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace α'] [MeasurableSpace β'] [MeasurableSpace γ] [MeasurableSpace E]
    {μ : Measure α} {ν : Measure β} [SFinite ν] {ξ : Measure γ} [SFinite ξ]
    {g : α → α'} (hg : Measurable g) {h : β → β'} (hh : Measurable h) {Φ : (α' × β') × γ → E}
    (hΦ : Measurable Φ) {f : (α × β) × γ → E} (hf : ∀ x, f x = Φ ((g x.1.1, h x.1.2), x.2)) :
    Measure.map f ((μ.prod ν).prod ξ) = Measure.map Φ (((μ.map g).prod (ν.map h)).prod ξ) := by
  have h1 := Measure.map_prod_map (μ.prod ν) ξ (hg.prodMap hh) measurable_id
  rw [Measure.map_id, ← Measure.map_prod_map μ ν hg hh] at h1
  rw [h1, Measure.map_map hΦ ((hg.prodMap hh).prodMap measurable_id)]
  exact congrArg (Measure.map · _) (funext hf)

/-- **Lemma 12.2.1 of Zavatone-Veth's thesis.** Input covariances can be absorbed into the data and
feature covariances and into the teacher: at finite size, the generalization error of random
feature ridge regression has the same law as that of the model with identity input covariances,
data covariance square root `S'` with `S'ᵀ S' = (S D)ᵀ (S D)`, teacher `D⁻¹ w`, and feature layers
`Zₗ Bₗ` with `Bₗᵀ Bₗ = Aₗᵀ Aₗ`. -/
theorem map_randomFeatureRidgeError_eq {I : Type*} [Fintype I] {ρ K K' Q : I → Type*}
    [∀ l, Fintype (ρ l)] [∀ l, Fintype (K l)] [∀ l, Fintype (K' l)] [∀ l, Finite (Q l)]
    {A : ∀ l, Matrix (K l) (Q l) ℝ} {B : ∀ l, Matrix (K' l) (Q l) ℝ}
    (hAB : ∀ l, (A l)ᵀ * A l = (B l)ᵀ * B l) {S S' D : Matrix n n ℝ}
    (hS : S'ᵀ * S' = (S * D)ᵀ * (S * D)) (hD : IsUnit D.det) {C : Matrix q q ℝ}
    (hC : IsUnit C.det) {Ψ : (∀ l, ρ l → Q l → ℝ) → Matrix n q ℝ} (hΨ : Measurable Ψ)
    (ν : Measure (p → ℝ)) [SFinite ν] (lam : ℝ) (w : n → ℝ) :
    Measure.map (fun ω : ((p → n → ℝ) × (∀ l, ρ l → K l → ℝ)) × (p → ℝ) =>
        let G := Ψ fun l i j => (Matrix.of (ω.1.2 l) * A l) i j
        let H := Matrix.of ω.1.1 * S * (D * G * C⁻¹)
        let v := (lam • (C * Cᵀ)⁻¹ + Hᵀ * H)⁻¹ *ᵥ (Hᵀ *ᵥ ((Matrix.of ω.1.1 * S) *ᵥ w + ω.2))
        let e := S *ᵥ ((D * G * C⁻¹) *ᵥ v - w)
        e ⬝ᵥ e)
      (((Measure.pi fun _ => Measure.pi fun _ => gaussianReal 0 1).prod
        (Measure.pi fun _ => Measure.pi fun _ => Measure.pi fun _ => gaussianReal 0 1)).prod ν) =
    Measure.map (fun ω : ((p → n → ℝ) × (∀ l, ρ l → K' l → ℝ)) × (p → ℝ) =>
        let G := Ψ fun l i j => (Matrix.of (ω.1.2 l) * B l) i j
        let H := Matrix.of ω.1.1 * S' * G
        let v := (lam • 1 + Hᵀ * H)⁻¹ *ᵥ
          (Hᵀ *ᵥ ((Matrix.of ω.1.1 * S') *ᵥ (D⁻¹ *ᵥ w) + ω.2))
        let e := S' *ᵥ (G *ᵥ v - D⁻¹ *ᵥ w)
        e ⬝ᵥ e)
      (((Measure.pi fun _ => Measure.pi fun _ => gaussianReal 0 1).prod
        (Measure.pi fun _ => Measure.pi fun _ => Measure.pi fun _ => gaussianReal 0 1)).prod ν) :=
  by
  set Φ : ((p → n → ℝ) × (∀ l, ρ l → Q l → ℝ)) × (p → ℝ) → ℝ := fun x =>
    let M := Matrix.of x.1.1
    let G := Ψ x.1.2
    let u := G *ᵥ ((lam • 1 + (M * G)ᵀ * (M * G))⁻¹ *ᵥ
      ((M * G)ᵀ *ᵥ (M *ᵥ (D⁻¹ *ᵥ w) + x.2))) - D⁻¹ *ᵥ w
    u ⬝ᵥ (((S * D)ᵀ * (S * D)) *ᵥ u) with hΦdef
  have hΦ : Measurable Φ :=
    measurable_whitenedError (M := fun x : ((p → n → ℝ) × (∀ l, ρ l → Q l → ℝ)) × (p → ℝ) =>
        Matrix.of x.1.1) (Measurable.matrix_of (measurable_fst.comp measurable_fst))
      (hΨ.comp (measurable_snd.comp measurable_fst)) measurable_snd lam (D⁻¹ *ᵥ w)
      ((S * D)ᵀ * (S * D))
  set γ : Measure (p → n → ℝ) := Measure.pi fun _ => Measure.pi fun _ => gaussianReal 0 1
  rw [map_eq_map_map_prod (Matrix.measurable_array_mul_const (S * D))
      (measurable_layerProducts A) hΦ
      fun ω => ?_,
    map_eq_map_map_prod (Matrix.measurable_array_mul_const S')
      (measurable_layerProducts B) hΦ fun ω => ?_]
  · rw [map_mul_pi_pi_gaussianReal_eq_of_gram_eq (A := S * D) (B := S') hS.symm,
      map_mul_pi_gaussianReal_eq_of_gram_eq hAB]
  · have h := dotProduct_ridgeError_eq_whitened (Matrix.of ω.1.1) S' 1 (by simp)
      (Ψ fun l i j => (Matrix.of (ω.1.2 l) * B l) i j) 1 (by simp) lam (D⁻¹ *ᵥ w) ω.2
    simp only [transpose_one, Matrix.mul_one, Matrix.one_mul, inv_one, one_mulVec, hS] at h
    exact h
  · exact dotProduct_ridgeError_eq_whitened (Matrix.of ω.1.1) S D hD
      (Ψ fun l i j => (Matrix.of (ω.1.2 l) * A l) i j) C hC lam w ω.2

end LinearRegression
