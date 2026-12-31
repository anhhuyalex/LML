/-
Copyright (c) 2026 Anh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anh Nguyen
-/
module

import TauCeti.Analysis.Matrix.MeasurableSpace
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.DotProduct
import LeanMachineLearning.Optimization.LinearRegression.DoubleDescent.GramInverse
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.StandardVector.InnerPowMoments
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.StandardVector.PiMulVec
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.MatrixOps
public import LeanMachineLearning.ForMathlib.LinearAlgebra.Matrix.RidgeResolvent
public import LeanMachineLearning.ForMathlib.LinearAlgebra.Matrix.CoResolvent
public import LeanMachineLearning.ForMathlib.LinearAlgebra.Matrix.GramProjectorRow
import TauCeti.Analysis.Matrix.L2OpNorm
public import LeanMachineLearning.ForMathlib.MeasureTheory.Constructions.PiTranspose
public import LeanMachineLearning.ForMathlib.Probability.Moments.IndependentSum.QuadraticFormVariance
public import LeanMachineLearning.Optimization.LinearRegression.DoubleDescent.AnisotropicRidgeless
public import LeanMachineLearning.Optimization.LinearRegression.DoubleDescent.DoubleDescentLimits
public import LeanMachineLearning.Optimization.LinearRegression.DoubleDescent.FeatureBottleneckLimits
public import LeanMachineLearning.Optimization.LinearRegression.DoubleDescent.GramSmallestSingularValue

/-!
# Ridgeless regression on features of any rank above the sample size

Data `Z : p × n` with independent standard Gaussian entries, deterministic features
`M : n × m`, target `θ`. When `K = M Mᵀ` has rank `r > p`, the minimum norm interpolator on the
features `Z M` depends on `M` only through `K`, and the components of `θ` outside the range of `K`
act as additional Gaussian noise. With `K = U diag(s) Uᵀ`, `a = Uᵀ θ`, `τ² = ‖θ‖² - ‖a‖²`, `κ` the
solution of `∑ sᵢ / (sᵢ + κ) = p` and `S = ∑ sᵢ² / (sᵢ + κ)²`, the risk is close to
`p / (p - S) · (κ² ∑ aᵢ² / (sᵢ + κ)² + τ²) + σ² S / (p - S)`.

## Main results

* `LinearRegression.DoubleDescent.tendsto_measure_lowRankRisk_sub_equivalent`: the limit theorem.

## References

* J. A. Zavatone-Veth, *Statistical mechanics of learning in neural networks*, PhD thesis, the first
  case of equation (12.23): deep linear random features, derived there with the replica method.
* T. Hastie, A. Montanari, S. Rosset, R. J. Tibshirani, *Surprises in high-dimensional ridgeless
  least squares interpolation*, arXiv:1903.08560, Theorem 2, for the bias and variance of the
  minimum norm interpolator. The reduction of rank-deficient features to it is not in either source.
-/

public section

open Filter MeasureTheory Matrix ProbabilityTheory
open scoped ENNReal Topology Matrix.Norms.L2Operator

namespace LinearRegression.DoubleDescent

local notation "γ[" a ", " b "]" => Measure.pi fun _ : Fin a => Measure.pi fun _ : Fin b =>
  gaussianReal 0 1

local notation "γ[" p "]" => Measure.pi fun _ : Fin p => gaussianReal 0 1

/-- The features `diag(√s) G`. -/
local notation "𝐅[" s ", " G "]" => (diagonal (fun i => √(s i)) * Matrix.of G)

/-- `S = ∑ᵢ sᵢ² / (sᵢ + κ)²`. -/
local notation "𝐒[" s ", " κ "]" => ∑ i, s i ^ 2 / (s i + κ) ^ 2

/-- **The joint law of a Gaussian matrix against an orthonormal frame and an orthogonal vector.**
If `Uᵀ U = 1` and `Uᵀ c = 0`, then `((Z U)ᵀ, Z c)` has the law of `(G, ‖c‖ g)` with `G` and `g`
independent and Gaussian. -/
theorem map_frame_gaussianMatrix {p n r : ℕ} (U : Matrix (Fin n) (Fin r) ℝ) (hU : Uᵀ * U = 1)
    (c : Fin n → ℝ) (hc : Uᵀ *ᵥ c = 0) :
    γ[p, n].map (fun Z => (fun (j : Fin r) (i : Fin p) => (Matrix.of Z * U) i j,
        Matrix.of Z *ᵥ c)) =
      (γ[r, p].prod γ[p]).map (fun x => (x.1, √(c ⬝ᵥ c) • x.2)) := by
  have hG : Measurable fun Z : Fin p → Fin n → ℝ =>
      fun (j : Fin r) (i : Fin p) => (Matrix.of Z * U) i j :=
    (measurePreserving_pi_pi_swap fun (_ : Fin p) (_ : Fin r) => gaussianReal 0 1).measurable.comp
      (Matrix.measurable_array_mul_const (m := Fin p) U)
  have hswap := measurePreserving_pi_pi_swap fun (_ : Fin p) (_ : Fin r) => gaussianReal 0 1
  have h0 : 0 ≤ c ⬝ᵥ c := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  rcases eq_or_ne c 0 with rfl | hne
  · have hZU : γ[p, n].map (fun Z => fun (j : Fin r) (i : Fin p) => (Matrix.of Z * U) i j) =
        γ[r, p] :=
      (hswap.comp ⟨Matrix.measurable_array_mul_const (m := Fin p) U,
        map_gaussianMatrix_mul_orthonormal U hU⟩).map_eq
    have e : (fun x : (Fin r → Fin p → ℝ) × (Fin p → ℝ) =>
        (x.1, √((0 : Fin n → ℝ) ⬝ᵥ 0) • x.2)) = (fun G => (G, (0 : Fin p → ℝ))) ∘ Prod.fst := by
      funext x
      simp
    have e' : (fun Z : Fin p → Fin n → ℝ => (fun (j : Fin r) (i : Fin p) =>
        (Matrix.of Z * U) i j, Matrix.of Z *ᵥ (0 : Fin n → ℝ))) =
        (fun G => (G, (0 : Fin p → ℝ))) ∘
          fun Z => fun (j : Fin r) (i : Fin p) => (Matrix.of Z * U) i j := by
      funext Z
      simp
    rw [e, e', ← Measure.map_map (by fun_prop) hG,
      ← Measure.map_map (by fun_prop)       measurable_fst]
    rw [hZU, Measure.map_fst_prod, measure_univ, one_smul]
  have hτ : 0 < √(c ⬝ᵥ c) := Real.sqrt_pos.2 (h0.lt_of_ne' (mt dotProduct_self_eq_zero.1 hne))
  set u : Fin n → ℝ := (√(c ⬝ᵥ c))⁻¹ • c with hu
  have huu : u ⬝ᵥ u = 1 := by
    rw [hu, smul_dotProduct, dotProduct_smul]
    rw [smul_eq_mul, smul_eq_mul, ← mul_assoc]
    rw [← mul_inv, Real.mul_self_sqrt h0, inv_mul_cancel₀ (mt dotProduct_self_eq_zero.1 hne)]
  have hUu : Uᵀ *ᵥ u = 0 := by rw [hu, mulVec_smul, hc, smul_zero]
  have h1 := measurePreserving_mulVec_mul_orthonormal (m := p) U hU u huu hUu
  have h2 : MeasurePreserving
      (fun x : (Fin p → ℝ) × (Fin p → Fin r → ℝ) => ((fun j i => x.2 i j), x.1))
      (γ[p].prod γ[p, r]) (γ[r, p].prod γ[p]) :=
    Measure.measurePreserving_swap.comp ((MeasurePreserving.id γ[p]).prod hswap)
  have h3 := h2.comp h1
  have e : (fun Z : Fin p → Fin n → ℝ => (fun (j : Fin r) (i : Fin p) =>
      (Matrix.of Z * U) i j, Matrix.of Z *ᵥ c)) =
      (fun x => (x.1, √(c ⬝ᵥ c) • x.2)) ∘ (fun Z => ((fun (j : Fin r) (i : Fin p) =>
        (Matrix.of Z * U) i j), Matrix.of Z *ᵥ u)) := by
    funext Z
    simp only [Function.comp_apply, hu, mulVec_smul, smul_inv_smul₀ hτ.ne']
  rw [e, ← Measure.map_map (by fun_prop) (hG.prodMk
    ((h1.measurable.fst : Measurable fun Z : Fin p → Fin n → ℝ => Matrix.of Z *ᵥ u)))]
  exact congrArg _ h3.map_eq

section Identity

variable {p n m r : ℕ}

/-- The minimum norm interpolator on features `M` with `M Mᵀ = U diag(s) Uᵀ` of rank `r > p`, in the
coordinates of `U`: it is `U B` with `B = diag(√s) F (Fᵀ F)⁻¹`, `F = diag(√s) (Z U)ᵀ`. -/
theorem minNormOperator_lowRank (Z : Matrix (Fin p) (Fin n) ℝ) (M : Matrix (Fin n) (Fin m) ℝ)
    (U : Matrix (Fin n) (Fin r) ℝ) (hU : Uᵀ * U = 1) (s : Fin r → ℝ)
    (hM : M * Mᵀ = U * diagonal s * Uᵀ) (hs : ∀ i, 0 < s i) (hpr : p < r)
    (G : Fin r → Fin p → ℝ) (hG : Matrix.of G = (Z * U)ᵀ) :
    minNormOperator Z M =
      U * (diagonal (fun i => √(s i)) * 𝐅[s, G] * (𝐅[s, G]ᵀ * 𝐅[s, G])⁻¹) := by
  have hrn : r ≤ n := by
    have h := rank_mul_le_right Uᵀ U
    rw [hU, rank_one, Fintype.card_fin] at h
    exact h.trans (rank_le_height U)
  have hrm : r ≤ m := by
    have h : (Uᵀ * M) * (Uᵀ * M)ᵀ = diagonal s := by
      rw [transpose_mul, transpose_transpose, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc M, hM]
      simp only [Matrix.mul_assoc, hU, Matrix.mul_one]
      rw [← Matrix.mul_assoc, hU, Matrix.one_mul]
    have h1 := rank_mul_le_left (Uᵀ * M) (Uᵀ * M)ᵀ
    rw [h, rank_of_isUnit _ (posDef_diagonal_iff.2 hs).isUnit, Fintype.card_fin] at h1
    exact h1.trans (rank_le_width _)
  have hsq : diagonal (fun i => √(s i)) * diagonal (fun i => √(s i)) = diagonal s := by
    rw [diagonal_mul_diagonal]
    exact congrArg _ (funext fun i => Real.mul_self_sqrt (hs i).le)
  have hFF : 𝐅[s, G]ᵀ * 𝐅[s, G] = (Z * U) * diagonal s * (Z * U)ᵀ := by
    rw [hG, transpose_mul, diagonal_transpose, transpose_transpose]
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (diagonal _), hsq, ← Matrix.mul_assoc]
  have h1 : M * (Z * M)ᵀ = U * diagonal s * (Z * U)ᵀ := by
    rw [transpose_mul, ← Matrix.mul_assoc, hM]
    rw [transpose_mul, Matrix.mul_assoc]
  have h2 : Z * M * (Z * M)ᵀ = (Z * U) * diagonal s * (Z * U)ᵀ := by
    rw [Matrix.mul_assoc, h1]
    simp only [Matrix.mul_assoc]
  have h3 : U * (diagonal (fun i => √(s i)) * 𝐅[s, G]) = U * diagonal s * (Z * U)ᵀ := by
    rw [hG, ← Matrix.mul_assoc (diagonal _), hsq, Matrix.mul_assoc]
  rw [minNormOperator_of_sample (by omega) (by omega), ← Matrix.mul_assoc M, h1, h2]
  rw [← hFF, ← h3, Matrix.mul_assoc]

/-- **The risk on features of rank above the sample size** splits into the error on the range of
`M Mᵀ`, where the part `e = Z (θ - U a)` of the data orthogonal to the features is extra noise,
and the part `‖θ - U a‖²` of the target outside it. -/
theorem conditionalRisk_lowRank (σ_sq : ℝ) (θ : Fin n → ℝ) (Z : Matrix (Fin p) (Fin n) ℝ)
    (M : Matrix (Fin n) (Fin m) ℝ) (U : Matrix (Fin n) (Fin r) ℝ) (hU : Uᵀ * U = 1)
    (s : Fin r → ℝ) (hM : M * Mᵀ = U * diagonal s * Uᵀ) (hs : ∀ i, 0 < s i) (hpr : p < r)
    (G : Fin r → Fin p → ℝ) (hG : Matrix.of G = (Z * U)ᵀ)
    (B : Matrix (Fin r) (Fin p) ℝ)
    (hB : B = diagonal (fun i => √(s i)) * 𝐅[s, G] * (𝐅[s, G]ᵀ * 𝐅[s, G])⁻¹)
    (a u b : Fin r → ℝ) (ha : a = Uᵀ *ᵥ θ) (hu : u = fun i => a i / √(s i))
    (hb : b = B *ᵥ (𝐅[s, G]ᵀ *ᵥ u) - a) :
    conditionalRisk σ_sq θ Z M =
      (b + B *ᵥ (Z *ᵥ (θ - U *ᵥ a))) ⬝ᵥ (b + B *ᵥ (Z *ᵥ (θ - U *ᵥ a))) +
        (θ - U *ᵥ a) ⬝ᵥ (θ - U *ᵥ a) + σ_sq * (Bᵀ * B).trace := by
  have hop : minNormOperator Z M = U * B := by
    rw [hB, minNormOperator_lowRank Z M U hU s hM hs hpr G hG]
  set c := θ - U *ᵥ a with hc
  have hUc : Uᵀ *ᵥ c = 0 := by
    rw [hc, mulVec_sub, mulVec_mulVec, hU]
    rw [one_mulVec, ha, sub_self]
  have hFu : 𝐅[s, G]ᵀ *ᵥ u = Z *ᵥ (U *ᵥ a) := by
    have h : diagonal (fun i => √(s i)) *ᵥ u = a := by
      funext i
      rw [mulVec_diagonal, hu]
      exact mul_div_cancel₀ _ (Real.sqrt_pos.2 (hs i)).ne'
    rw [transpose_mul, diagonal_transpose, hG, transpose_transpose]
    rw [← mulVec_mulVec, h, mulVec_mulVec]
  have herr : (U * B * Z - 1) *ᵥ θ = U *ᵥ (b + B *ᵥ (Z *ᵥ c)) - c := by
    have hθ : θ = U *ᵥ a + c := by rw [hc, add_sub_cancel]
    rw [sub_mulVec, one_mulVec, hb, hFu]
    conv_lhs => rw [hθ]
    simp only [mulVec_add, mulVec_sub, ← mulVec_mulVec]
    rw [hc]
    abel
  have horth (v : Fin r → ℝ) : (U *ᵥ v) ⬝ᵥ c = 0 := by
    rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose]
    rw [hUc, zero_dotProduct]
  have hiso (v : Fin r → ℝ) : (U *ᵥ v) ⬝ᵥ (U *ᵥ v) = v ⬝ᵥ v := by
    rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec]
    rw [hU, one_mulVec]
  clear_value c
  rw [conditionalRisk_def, hop, herr]
  congr 1
  · rw [sub_dotProduct, dotProduct_sub, dotProduct_sub]
    rw [hiso, dotProduct_comm c, horth]
    ring
  · rw [transpose_mul, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Uᵀ, hU, Matrix.one_mul]

/-- If `‖(Gᵀ G)⁻¹‖ ≤ c₀` and `s ≥ s₀`, then `Fᵀ F ≥ s₀ / c₀` for `F = diag(√s) G`. -/
private lemma le_gram_lowRank {p r : ℕ} {s : Fin r → ℝ} {s0 c0 : ℝ} (hs0 : 0 < s0)
    (hs : ∀ i, s0 ≤ s i) (G : Fin r → Fin p → ℝ)
    (hdet : IsUnit ((Matrix.of G)ᵀ * Matrix.of G).det) (hc0 : 0 < c0)
    (hnorm : ‖((Matrix.of G)ᵀ * Matrix.of G)⁻¹‖ ≤ c0) (v : Fin p → ℝ) :
    s0 / c0 * (v ⬝ᵥ v) ≤ v ⬝ᵥ ((𝐅[s, G]ᵀ * 𝐅[s, G]) *ᵥ v) := by
  set W := Matrix.of G with hW
  have hWW : (Wᵀ * W).PosDef := by
    have h := posSemidef_conjTranspose_mul_self W
    rw [conjTranspose_eq_transpose_of_trivial] at h
    exact h.posDef_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 hdet)
  have hgram (A : Matrix (Fin r) (Fin p) ℝ) : v ⬝ᵥ ((Aᵀ * A) *ᵥ v) = (A *ᵥ v) ⬝ᵥ (A *ᵥ v) := by
    rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
  have hquad (u : Fin p → ℝ) : u ⬝ᵥ ((Wᵀ * W)⁻¹ *ᵥ u) ≤ c0 * (u ⬝ᵥ u) := by
    refine (le_abs_self _).trans ((Matrix.abs_dotProduct_mulVec_le _ u u).trans ?_)
    have hu : 0 ≤ u ⬝ᵥ u := Finset.sum_nonneg fun i _ => mul_self_nonneg (u i)
    rw [Real.mul_self_sqrt hu]
    exact mul_le_mul_of_nonneg_right hnorm hu
  have h1 := hWW.dotProduct_self_le_of_inv_le hc0 hquad v
  rw [hgram] at h1
  have h2 : s0 * ((W *ᵥ v) ⬝ᵥ (W *ᵥ v)) ≤ (𝐅[s, G] *ᵥ v) ⬝ᵥ (𝐅[s, G] *ᵥ v) := by
    rw [dotProduct, dotProduct, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← mulVec_mulVec, mulVec_diagonal, ← hW]
    have e : √(s i) * (W *ᵥ v) i * (√(s i) * (W *ᵥ v) i) = s i * ((W *ᵥ v) i * (W *ᵥ v) i) := by
      linear_combination (W *ᵥ v) i ^ 2 * Real.mul_self_sqrt (hs0.le.trans (hs i))
    rw [e]
    exact mul_le_mul_of_nonneg_right (hs i) (mul_self_nonneg _)
  rw [hgram, div_mul_eq_mul_div, div_le_iff₀ hc0]
  nlinarith [mul_le_mul_of_nonneg_left h1 hs0.le, mul_le_mul_of_nonneg_left h2 hc0.le]

/-- On the event `‖(Gᵀ G)⁻¹‖ ≤ c₀` the operator `B = diag(√s) F (Fᵀ F)⁻¹` is small:
`‖B x‖² ≤ (s₁ c₀ / s₀) ‖x‖²`. -/
private lemma dotProduct_lowRank_operator_le {s : Fin r → ℝ} {s0 s1 c0 : ℝ} (hs0 : 0 < s0)
    (hs : ∀ i, s i ∈ Set.Icc s0 s1) (G : Fin r → Fin p → ℝ)
    (hdet : IsUnit ((Matrix.of G)ᵀ * Matrix.of G).det) (hc0 : 0 < c0)
    (hnorm : ‖((Matrix.of G)ᵀ * Matrix.of G)⁻¹‖ ≤ c0) (x : Fin p → ℝ) :
    (diagonal (fun i => √(s i)) * 𝐅[s, G] * (𝐅[s, G]ᵀ * 𝐅[s, G])⁻¹) *ᵥ x ⬝ᵥ
        (diagonal (fun i => √(s i)) * 𝐅[s, G] * (𝐅[s, G]ᵀ * 𝐅[s, G])⁻¹) *ᵥ x ≤
      s1 * c0 / s0 * (x ⬝ᵥ x) := by
  have hsq (i : Fin r) : √(s i) * √(s i) = s i :=
    Real.mul_self_sqrt (hs0.le.trans (hs i).1)
  have hgram (A : Matrix (Fin r) (Fin p) ℝ) (v : Fin p → ℝ) :
      v ⬝ᵥ ((Aᵀ * A) *ᵥ v) = (A *ᵥ v) ⬝ᵥ (A *ᵥ v) := by
    rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
  set F := 𝐅[s, G] with hF
  have hle : ∀ v, s0 / c0 * (v ⬝ᵥ v) ≤ v ⬝ᵥ ((Fᵀ * F) *ᵥ v) :=
    le_gram_lowRank hs0 (fun i => (hs i).1) G hdet hc0 hnorm
  have hN : (Fᵀ * F).PosDef := by
    refine posDef_of_le_dotProduct_mulVec ?_ (div_pos hs0 hc0) hle
    rw [← conjTranspose_eq_transpose_of_trivial]
    exact isHermitian_conjTranspose_mul_self F
  set y := (Fᵀ * F)⁻¹ *ᵥ x with hy
  have hNy : (Fᵀ * F) *ᵥ y = x := by
    rw [hy, mulVec_mulVec, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 hN.isUnit), one_mulVec]
  have hBx : (diagonal (fun i => √(s i)) * F * (Fᵀ * F)⁻¹) *ᵥ x =
      diagonal (fun i => √(s i)) *ᵥ (F *ᵥ y) := by
    rw [hy, mulVec_mulVec, mulVec_mulVec]
  have h1 := (inv_mulVec_dotProduct_self_le hN (div_pos hs0 hc0) hle x).2
  rw [← hy] at h1
  have h2 : (diagonal (fun i => √(s i)) *ᵥ (F *ᵥ y)) ⬝ᵥ (diagonal (fun i => √(s i)) *ᵥ (F *ᵥ y)) ≤
      s1 * ((F *ᵥ y) ⬝ᵥ (F *ᵥ y)) := by
    rw [dotProduct, dotProduct, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [mulVec_diagonal]
    have e : √(s i) * (F *ᵥ y) i * (√(s i) * (F *ᵥ y) i) =
        s i * ((F *ᵥ y) i * (F *ᵥ y) i) := by
      linear_combination (F *ᵥ y) i ^ 2 * hsq i
    rw [e]
    exact mul_le_mul_of_nonneg_right (hs i).2 (mul_self_nonneg _)
  rcases isEmpty_or_nonempty (Fin r) with hr | ⟨⟨i⟩⟩
  · have hx : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
    rw [dotProduct_of_isEmpty]
    have : F = 0 := Subsingleton.elim _ _
    have hx0 : x = 0 := by rw [← hNy, this, Matrix.mul_zero, zero_mulVec]
    simp [hx0]
  have hs1 : 0 ≤ s1 := hs0.le.trans ((hs i).1.trans (hs i).2)
  rw [hBx]
  refine h2.trans ?_
  rw [← hgram, hNy, dotProduct_comm]
  refine (mul_le_mul_of_nonneg_left h1 hs1).trans_eq ?_
  field_simp

end Identity

section Limit

/-- The risk as a function of the Gaussian matrix `Gᵀ = (Z U)` and of the extra noise `e`. -/
private lemma measure_lowRank_le {p n r : ℕ} (hpr : p ≤ r) (U : Matrix (Fin n) (Fin r) ℝ)
    (hU : Uᵀ * U = 1) (c : Fin n → ℝ) (hc : Uᵀ *ᵥ c = 0)
    (Φ : (Fin r → Fin p → ℝ) × (Fin p → ℝ) → ℝ) (hΦ : Measurable Φ)
    (risk : (Fin p → Fin n → ℝ) → ℝ)
    (hrisk : ∀ (Z : Fin p → Fin n → ℝ) (G : Fin r → Fin p → ℝ), Matrix.of G = (Matrix.of Z * U)ᵀ →
      IsUnit ((Matrix.of G)ᵀ * Matrix.of G).det → risk Z = Φ (G, Matrix.of Z *ᵥ c))
    {T : Set ℝ} (hT : MeasurableSet T) :
    γ[p, n] {Z | risk Z ∈ T} ≤
      (γ[r, p].prod γ[p]) {x | Φ (x.1, √(c ⬝ᵥ c) • x.2) ∈ T} := by
  set Ψ : (Fin p → Fin n → ℝ) → (Fin r → Fin p → ℝ) × (Fin p → ℝ) := fun Z =>
    (fun j i => (Matrix.of Z * U) i j, Matrix.of Z *ᵥ c) with hΨ
  have hΨm : Measurable Ψ := by
    refine Measurable.prodMk ((measurePreserving_pi_pi_swap fun (_ : Fin p) (_ : Fin r) =>
      gaussianReal 0 1).measurable.comp (Matrix.measurable_array_mul_const (m := Fin p) U)) ?_
    exact Measurable.matrix_mulVec (Measurable.of_eval_matrix _ fun i k =>
      (measurable_pi_apply k).comp (measurable_pi_apply i)) measurable_const
  set D : Set ((Fin r → Fin p → ℝ) × (Fin p → ℝ)) :=
    {x | ¬ IsUnit ((Matrix.of x.1)ᵀ * Matrix.of x.1).det} with hD
  have hDm : MeasurableSet D := by
    have h : Measurable fun x : (Fin r → Fin p → ℝ) × (Fin p → ℝ) => Matrix.of x.1 :=
      Measurable.of_eval_matrix _ fun i k =>
        (measurable_pi_apply k).comp ((measurable_pi_apply i).comp measurable_fst)
    have hd : Measurable fun x : (Fin r → Fin p → ℝ) × (Fin p → ℝ) =>
        ((Matrix.of x.1)ᵀ * Matrix.of x.1).det :=
      (Continuous.matrix_det continuous_id).measurable.comp
        (Measurable.matrix_mul (Measurable.matrix_transpose h) h)
    have e : D = (fun x => ((Matrix.of x.1)ᵀ * Matrix.of x.1).det) ⁻¹' {0} := by
      ext x
      simp [hD, isUnit_iff_ne_zero]
    rw [e]
    exact hd (measurableSet_singleton 0)
  have hD0 : (γ[r, p].prod γ[p]).map (fun x => (x.1, √(c ⬝ᵥ c) • x.2)) D = 0 := by
    have hm : Measurable fun x : (Fin r → Fin p → ℝ) × (Fin p → ℝ) =>
        (x.1, √(c ⬝ᵥ c) • x.2) := by fun_prop
    rw [Measure.map_apply hm hDm]
    have e : (fun x : (Fin r → Fin p → ℝ) × (Fin p → ℝ) => (x.1, √(c ⬝ᵥ c) • x.2)) ⁻¹' D =
        {G | ¬ IsUnit ((Matrix.of G)ᵀ * Matrix.of G).det} ×ˢ Set.univ := by
      ext x
      simp [hD]
    rw [e, Measure.prod_prod, ae_iff.1 (ae_isUnit_det_gram_gaussianMatrix p r hpr), zero_mul]
  have hsub : {Z | risk Z ∈ T} ⊆ Ψ ⁻¹' (Φ ⁻¹' T ∪ D) := fun Z hZ => by
    by_cases h : Ψ Z ∈ D
    · exact Or.inr h
    · have h' := not_not.1 h
      refine Or.inl ?_
      change Φ (Ψ Z) ∈ T
      rw [← hrisk Z _ rfl h']
      exact hZ
  refine (measure_mono hsub).trans ((Measure.le_map_apply hΨm.aemeasurable _).trans ?_)
  rw [map_frame_gaussianMatrix U hU c hc]
  refine (measure_union_le _ _).trans_eq ?_
  rw [hD0, add_zero, Measure.map_apply (by fun_prop) (hΦ hT)]
  rfl

/-- The linear and quadratic terms in the extra noise, on the event where `B` is small. -/
private lemma measure_noise_le {p r : ℕ} (B : Matrix (Fin r) (Fin p) ℝ) (b : Fin r → ℝ)
    {c c' τ η : ℝ} (hc : 0 ≤ c) (hB : ∀ x, (B *ᵥ x) ⬝ᵥ (B *ᵥ x) ≤ c * (x ⬝ᵥ x))
    (hb : b ⬝ᵥ b ≤ c') (hη : 0 < η) :
    γ[p] {g | η ≤ |2 * (b ⬝ᵥ (B *ᵥ (τ • g))) +
        ((B *ᵥ (τ • g)) ⬝ᵥ (B *ᵥ (τ • g)) - τ ^ 2 * (Bᵀ * B).trace)|} ≤
      ENNReal.ofReal (16 * (τ ^ 2 * (c * c')) / η ^ 2 + 8 * (τ ^ 4 * (p * c ^ 2)) / η ^ 2) := by
  set A := Bᵀ * B with hA
  set w := Bᵀ *ᵥ b with hw
  have hgram (x y : Fin p → ℝ) : x ⬝ᵥ (A *ᵥ y) = (B *ᵥ x) ⬝ᵥ (B *ᵥ y) := by
    rw [hA, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
  have e (g : Fin p → ℝ) : 2 * (b ⬝ᵥ (B *ᵥ (τ • g))) +
        ((B *ᵥ (τ • g)) ⬝ᵥ (B *ᵥ (τ • g)) - τ ^ 2 * A.trace) =
      2 * ((τ • w) ⬝ᵥ g) + (g ⬝ᵥ ((τ ^ 2 • A) *ᵥ g) - (τ ^ 2 • A).trace) := by
    have h1 : b ⬝ᵥ (B *ᵥ g) = w ⬝ᵥ g := by rw [hw, mulVec_transpose, dotProduct_mulVec]
    rw [smul_mulVec, dotProduct_smul, hgram, trace_smul]
    simp only [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, h1]
    ring
  simp only [e]
  have h := measure_le_abs_two_mul_dotProduct_add_quadForm_pi (ν := fun _ : Fin p =>
    gaussianReal 0 1) (κ := 0) (fun _ => by simp) (fun _ => integral_sq_gaussianReal_zero_one)
    (fun _ => memLp_id_gaussianReal' 4 (by simp)) le_rfl
    (fun _ => by rw [integral_pow_four_gaussianReal_zero_one, add_zero]) (τ • w) (τ ^ 2 • A) hη
  refine h.trans (ENNReal.ofReal_le_ofReal ?_)
  have hT (z : Fin r → ℝ) : (Bᵀ *ᵥ z) ⬝ᵥ (Bᵀ *ᵥ z) ≤ c * (z ⬝ᵥ z) := by
    have h := (forall_sum_norm_sq_mulVec_le_iff_conjTranspose B hc).1
      (fun a => by simpa [dotProduct, sq] using hB a) z
    simpa [dotProduct, sq, conjTranspose_eq_transpose_of_trivial] using h
  have hwb : w ⬝ᵥ w ≤ c * c' := (hT b).trans (mul_le_mul_of_nonneg_left hb hc)
  have hcol (j : Fin p) : ∑ i, A i j ^ 2 ≤ c ^ 2 := by
    have h1 : (fun i => A i j) = Bᵀ *ᵥ (B *ᵥ Pi.single j 1) := by
      rw [mulVec_mulVec, ← hA, mulVec_single_one]
      rfl
    have h2 : (B *ᵥ Pi.single j 1) ⬝ᵥ (B *ᵥ Pi.single j 1) ≤ c := by
      refine (hB _).trans_eq ?_
      simp
    have h3 := (hT (B *ᵥ Pi.single j 1)).trans (mul_le_mul_of_nonneg_left h2 hc)
    rw [← h1, ← sq] at h3
    simpa only [dotProduct, ← sq] using h3
  have hfrob : ∑ i, ∑ j, A i j ^ 2 ≤ p * c ^ 2 := by
    rw [Finset.sum_comm]
    refine (Finset.sum_le_sum fun j _ => hcol j).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have e1 : (τ • w) ⬝ᵥ (τ • w) = τ ^ 2 * (w ⬝ᵥ w) := by
    rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    ring
  have e2 : ∑ i, ∑ j, (τ ^ 2 • A) i j ^ 2 = τ ^ 4 * ∑ i, ∑ j, A i j ^ 2 := by
    simp only [Matrix.smul_apply, smul_eq_mul, mul_pow, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [e1, e2, add_zero, show (4 : ℝ) * 2 = 8 by norm_num]
  gcongr

/-- `S < p` when `∑ᵢ sᵢ / (sᵢ + κ) = p > 0`. -/
private lemma sum_sq_div_lt {r : ℕ} {s : Fin r → ℝ} {κ p : ℝ} (hs : ∀ i, 0 < s i) (hκ : 0 < κ)
    (hsum : ∑ i, s i / (s i + κ) = p) (hp : 0 < p) : 𝐒[s, κ] < p := by
  have hr : (Finset.univ : Finset (Fin r)).Nonempty := by
    rw [← Finset.ne_empty_iff_nonempty]
    rintro h
    rw [← hsum, h, Finset.sum_empty] at hp
    exact lt_irrefl _ hp
  rw [← hsum]
  refine Finset.sum_lt_sum_of_nonempty hr fun i _ => ?_
  have h0 : 0 < s i + κ := add_pos (hs i) hκ
  have h1 : s i / (s i + κ) < 1 := (div_lt_one h0).2 (lt_add_of_pos_right _ hκ)
  rw [← div_pow, sq]
  exact mul_lt_of_lt_one_left (div_pos (hs i) h0) h1

/-- The features `diag(√s) G` have a positive definite Gram matrix if `G` does and `s > 0`. -/
private lemma posDef_gram_lowRank {p r : ℕ} {s : Fin r → ℝ} (hs : ∀ i, 0 < s i)
    (G : Fin r → Fin p → ℝ) (hdet : IsUnit ((Matrix.of G)ᵀ * Matrix.of G).det) :
    (𝐅[s, G]ᵀ * 𝐅[s, G]).PosDef := by
  have hinj : Function.Injective (𝐅[s, G]).mulVec := fun v w h => by
    refine (isUnit_det_gram_iff_injective _).1 hdet (funext fun i => ?_)
    have := congrFun h i
    rw [← mulVec_mulVec, ← mulVec_mulVec, mulVec_diagonal, mulVec_diagonal] at this
    exact mul_left_cancel₀ (Real.sqrt_pos.2 (hs i)).ne' this
  have h := PosDef.conjTranspose_mul_self (𝐅[s, G]) hinj
  rwa [conjTranspose_eq_transpose_of_trivial] at h

/-- The bias, the variance trace and the norm of `b` in terms of the features `F`. -/
private lemma lowRank_bias_variance {p r : ℕ} {s : Fin r → ℝ} (hs : ∀ i, 0 < s i)
    (G : Fin r → Fin p → ℝ) (a u : Fin r → ℝ) (hu : u = fun i => a i / √(s i))
    (B : Matrix (Fin r) (Fin p) ℝ)
    (hB : B = diagonal (fun i => √(s i)) * 𝐅[s, G] * (𝐅[s, G]ᵀ * 𝐅[s, G])⁻¹) :
    (B *ᵥ (𝐅[s, G]ᵀ *ᵥ u) - a) ⬝ᵥ (B *ᵥ (𝐅[s, G]ᵀ *ᵥ u) - a) =
        ∑ i, s i * (((1 - gramProjector 𝐅[s, G]) *ᵥ u) i) ^ 2 ∧
      (Bᵀ * B).trace = Matrix.trace ((𝐅[s, G]ᵀ * 𝐅[s, G])⁻¹ *
        (𝐅[s, G]ᵀ * diagonal s * 𝐅[s, G]) * (𝐅[s, G]ᵀ * 𝐅[s, G])⁻¹) := by
  have hsq : diagonal (fun i => √(s i)) * diagonal (fun i => √(s i)) = diagonal s := by
    rw [diagonal_mul_diagonal]
    exact congrArg _ (funext fun i => Real.mul_self_sqrt (hs i).le)
  set F := 𝐅[s, G] with hF
  clear_value F
  constructor
  · have ha : diagonal (fun i => √(s i)) *ᵥ u = a := by
      funext i
      rw [mulVec_diagonal, hu]
      exact mul_div_cancel₀ _ (Real.sqrt_pos.2 (hs i)).ne'
    have e : B *ᵥ (Fᵀ *ᵥ u) - a =
        -(diagonal (fun i => √(s i)) *ᵥ ((1 - gramProjector F) *ᵥ u)) := by
      rw [sub_mulVec, one_mulVec, mulVec_sub, ha]
      rw [neg_sub, gramProjector_def, hB]
      simp only [mulVec_mulVec, Matrix.mul_assoc]
    rw [e, neg_dotProduct_neg]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mulVec_diagonal]
    linear_combination (((1 - gramProjector F) *ᵥ u) i) ^ 2 *
      Real.mul_self_sqrt (hs i).le
  · have hN : ((Fᵀ * F)⁻¹)ᵀ = (Fᵀ * F)⁻¹ := by
      rw [transpose_nonsing_inv, transpose_mul, transpose_transpose]
    have e : Bᵀ * B = (Fᵀ * F)⁻¹ * (Fᵀ * diagonal s * F) * (Fᵀ * F)⁻¹ := by
      rw [hB, transpose_mul, transpose_mul]
      rw [diagonal_transpose, hN, ← hsq]
      simp only [Matrix.mul_assoc]
    rw [e]

/-- `B = diag(√s) F (Fᵀ F)⁻¹` is a measurable function of `G`. -/
private lemma measurable_lowRank_operator {p r : ℕ} (s : Fin r → ℝ) :
    Measurable fun G : Fin r → Fin p → ℝ =>
      diagonal (fun i => √(s i)) * 𝐅[s, G] * (𝐅[s, G]ᵀ * 𝐅[s, G])⁻¹ := by
  have hG : Measurable fun G : Fin r → Fin p → ℝ => (Matrix.of G : Matrix (Fin r) (Fin p) ℝ) :=
    Measurable.of_eval_matrix _ fun i k => (measurable_pi_apply k).comp (measurable_pi_apply i)
  have hF : Measurable fun G : Fin r → Fin p → ℝ => 𝐅[s, G] :=
    Measurable.matrix_mul measurable_const hG
  exact Measurable.matrix_mul (Measurable.matrix_mul measurable_const hF)
    (TauCeti.measurable_matrix_inv.comp
      (Measurable.matrix_mul (Measurable.matrix_transpose hF) hF))

/-- `‖a / √s‖² ≤ h / s₀` for `‖a‖² ≤ h` and `s ≥ s₀ > 0`. -/
private lemma dotProduct_div_sqrt_le {r : ℕ} {s a : Fin r → ℝ} {s0 h : ℝ} (hs0 : 0 < s0)
    (hs : ∀ i, s0 ≤ s i) (ha : a ⬝ᵥ a ≤ h) :
    (fun i => a i / √(s i)) ⬝ᵥ (fun i => a i / √(s i)) ≤ h / s0 := by
  have h1 : (fun i => a i / √(s i)) ⬝ᵥ (fun i => a i / √(s i)) ≤ (a ⬝ᵥ a) / s0 := by
    rw [dotProduct, dotProduct, Finset.sum_div]
    refine Finset.sum_le_sum fun i _ => ?_
    simp only [div_mul_div_comm, Real.mul_self_sqrt (hs0.le.trans (hs i))]
    exact div_le_div_of_nonneg_left (mul_self_nonneg _) hs0 (hs i)
  exact h1.trans (div_le_div_of_nonneg_right ha hs0.le)

/-- The bias is bounded by `s₁ ‖u‖²`. -/
private lemma dotProduct_lowRank_bias_le {p r : ℕ} {s : Fin r → ℝ} {s1 : ℝ} (hs : ∀ i, 0 < s i)
    (hs' : ∀ i, s i ≤ s1) (hs1 : 0 ≤ s1) (G : Fin r → Fin p → ℝ)
    (hdet : IsUnit ((Matrix.of G)ᵀ * Matrix.of G).det) (u : Fin r → ℝ) :
    ∑ i, s i * (((1 - gramProjector 𝐅[s, G]) *ᵥ u) i) ^ 2 ≤ s1 * (u ⬝ᵥ u) := by
  have hFdet : IsUnit (𝐅[s, G]ᵀ * 𝐅[s, G]).det :=
    (isUnit_iff_isUnit_det _).1 (posDef_gram_lowRank hs G hdet).isUnit
  set v := (1 - gramProjector 𝐅[s, G]) *ᵥ u with hv
  have h1 : v ⬝ᵥ v ≤ u ⬝ᵥ u := by
    have h2 := dotProduct_one_sub_gramProjector_mulVec_le _ hFdet u 0
    rw [mulVec_zero, sub_zero] at h2
    refine le_of_eq_of_le ?_ h2
    rw [hv, dotProduct_one_sub_gramProjector_mulVec_self, sub_mulVec]
    rw [one_mulVec, dotProduct_sub]
  have h3 : ∑ i, s i * v i ^ 2 ≤ s1 * (v ⬝ᵥ v) := by
    rw [dotProduct, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => by
      rw [← sq]
      exact mul_le_mul_of_nonneg_right (hs' i) (sq_nonneg _)
  exact h3.trans (mul_le_mul_of_nonneg_left h1 hs1)

/-- `b = B (Fᵀ u) - a` is a measurable function of `G`. -/
private lemma measurable_lowRank_bias {p r : ℕ} (s u a : Fin r → ℝ) :
    Measurable fun G : Fin r → Fin p → ℝ =>
      (diagonal (fun i => √(s i)) * 𝐅[s, G] * (𝐅[s, G]ᵀ * 𝐅[s, G])⁻¹) *ᵥ (𝐅[s, G]ᵀ *ᵥ u) - a := by
  have hF : Measurable fun G : Fin r → Fin p → ℝ => 𝐅[s, G] :=
    Measurable.matrix_mul measurable_const (Measurable.of_eval_matrix _ fun i k =>
      (measurable_pi_apply k).comp (measurable_pi_apply i))
  exact (Measurable.matrix_mulVec (measurable_lowRank_operator s) (Measurable.matrix_mulVec
    (Measurable.matrix_transpose hF) measurable_const)).sub measurable_const

/-- `tr (Bᵀ B)` is a measurable function of `x` when `B` is. -/
private lemma measurable_trace_gram_comp {α m n : Type*} [MeasurableSpace α] [Fintype m]
    [Fintype n] {B : α → Matrix m n ℝ} (hB : Measurable B) :
    Measurable fun x => ((B x)ᵀ * B x).trace :=
  (Continuous.matrix_trace continuous_id).measurable.comp
    (Measurable.matrix_mul (Measurable.matrix_transpose hB) hB)

/-- The probability that the terms in the extra noise exceed `η`, on the good event for `G`. -/
private lemma measure_prod_noise_le {p r : ℕ} (μ : Measure (Fin r → Fin p → ℝ))
    [IsProbabilityMeasure μ] {B : (Fin r → Fin p → ℝ) → Matrix (Fin r) (Fin p) ℝ}
    (hBm : Measurable B) {b : (Fin r → Fin p → ℝ) → Fin r → ℝ} (hbm : Measurable b)
    {M : Set (Fin r → Fin p → ℝ)} (hM : MeasurableSet M) {c c' τ h η : ℝ} (hc : 0 ≤ c)
    (hc' : 0 ≤ c') (hτ : τ ^ 2 ≤ h) (hη : 0 < η)
    (hB : ∀ G ∉ M, ∀ x, (B G *ᵥ x) ⬝ᵥ (B G *ᵥ x) ≤ c * (x ⬝ᵥ x))
    (hb : ∀ G ∉ M, b G ⬝ᵥ b G ≤ c') :
    (μ.prod γ[p]) {x | x.1 ∉ M ∧ η ≤ |2 * (b x.1 ⬝ᵥ (B x.1 *ᵥ (τ • x.2))) +
        ((B x.1 *ᵥ (τ • x.2)) ⬝ᵥ (B x.1 *ᵥ (τ • x.2)) - τ ^ 2 * ((B x.1)ᵀ * B x.1).trace)|} ≤
      ENNReal.ofReal (16 * (h * (c * c')) / η ^ 2 + 8 * (h ^ 2 * (p * c ^ 2)) / η ^ 2) := by
  have hh : 0 ≤ h := (sq_nonneg τ).trans hτ
  have hBx : Measurable fun x : (Fin r → Fin p → ℝ) × (Fin p → ℝ) => B x.1 *ᵥ (τ • x.2) :=
    Measurable.matrix_mulVec (hBm.comp measurable_fst) (measurable_snd.const_smul τ)
  have hRm := ((Measurable.dotProduct (hbm.comp measurable_fst) hBx).const_mul 2).add
    ((Measurable.dotProduct hBx hBx).sub
      ((measurable_trace_gram_comp (hBm.comp measurable_fst)).const_mul (τ ^ 2)))
  have hm := (hM.compl.preimage measurable_fst).inter
    (measurableSet_le (measurable_const (a := η)) (continuous_abs.measurable.comp hRm))
  refine (Measure.prod_apply_le hm).trans ?_
  refine (lintegral_mono fun G => ?_).trans_eq (lintegral_const _ |>.trans (by
    rw [measure_univ, mul_one]))
  by_cases hGM : G ∈ M
  · refine (measure_mono_null (fun g hg => ?_) measure_empty).trans_le zero_le
    exact hg.1 hGM
  refine (measure_mono fun g hg => ?_).trans ((measure_noise_le (B G) (b G) (τ := τ) hc
    (hB G hGM) (hb G hGM) hη).trans (ENNReal.ofReal_le_ofReal ?_))
  · exact hg.2
  have h4 : τ ^ 4 ≤ h ^ 2 := by
    rw [show τ ^ 4 = (τ ^ 2) ^ 2 by ring]
    exact pow_le_pow_left₀ (sq_nonneg _) hτ 2
  gcongr

/-- The risk minus its equivalent, from the three small errors. -/
private lemma abs_lowRank_risk_sub_lt {bb w q V v τ σ h β ε : ℝ} (hτ : τ ^ 2 ≤ h)
    (h1 : |bb - (1 + v) * β| < ε / 3) (h2 : |V - v| < ε / (3 * (|σ| + h + 1)))
    (h3 : |w + (q - τ ^ 2 * V)| < ε / 3) :
    |bb + w + q + τ ^ 2 + σ * V - ((1 + v) * (β + τ ^ 2) + σ * v)| < ε := by
  have hh : 0 ≤ h := (sq_nonneg τ).trans hτ
  have hmid : |(σ + τ ^ 2) * (V - v)| < ε / 3 := by
    have hK : (0 : ℝ) < |σ| + h + 1 := by positivity
    have h7 : |σ + τ ^ 2| ≤ |σ| + h + 1 :=
      (abs_add_le _ _).trans (by rw [abs_of_nonneg (sq_nonneg τ)]; linarith)
    rw [abs_mul]
    refine (mul_le_mul_of_nonneg_right h7 (abs_nonneg _)).trans_lt ?_
    refine (mul_lt_mul_of_pos_left h2 hK).trans_eq ?_
    field_simp
  have e : bb + w + q + τ ^ 2 + σ * V - ((1 + v) * (β + τ ^ 2) + σ * v) =
      (bb - (1 + v) * β) + (σ + τ ^ 2) * (V - v) + (w + (q - τ ^ 2 * V)) := by ring
  rw [e]
  exact (abs_add_three _ _ _).trans_lt (by linarith)

/-- If the bias, the variance trace and the noise terms are close to their equivalents, so is the
risk. -/
private lemma abs_lowRank_dev_lt {p r : ℕ} {s : Fin r → ℝ} (hs : ∀ i, 0 < s i) (a : Fin r → ℝ)
    {σ_sq τ h κ ε : ℝ} (hτ : τ ^ 2 ≤ h) (hS : 𝐒[s, κ] < p)
    (u : Fin r → ℝ) (hu : u = fun i => a i / √(s i)) {G : Fin r → Fin p → ℝ}
    (B : Matrix (Fin r) (Fin p) ℝ)
    (hB : B = diagonal (fun i => √(s i)) * 𝐅[s, G] * (𝐅[s, G]ᵀ * 𝐅[s, G])⁻¹)
    (b : Fin r → ℝ) (hb : b = B *ᵥ (𝐅[s, G]ᵀ *ᵥ u) - a) (e : Fin p → ℝ)
    (h1 : |∑ i, s i * (((1 - gramProjector 𝐅[s, G]) *ᵥ u) i) ^ 2 -
        (1 + 𝐒[s, κ] / (p - 𝐒[s, κ])) * (κ ^ 2 * ∑ i, u i ^ 2 * s i / (s i + κ) ^ 2)| < ε / 3)
    (h2 : |Matrix.trace ((𝐅[s, G]ᵀ * 𝐅[s, G])⁻¹ * (𝐅[s, G]ᵀ * diagonal s * 𝐅[s, G]) *
        (𝐅[s, G]ᵀ * 𝐅[s, G])⁻¹) - 𝐒[s, κ] / (p - 𝐒[s, κ])| < ε / (3 * (|σ_sq| + h + 1)))
    (h3 : |2 * (b ⬝ᵥ (B *ᵥ e)) + ((B *ᵥ e) ⬝ᵥ (B *ᵥ e) - τ ^ 2 * (Bᵀ * B).trace)| < ε / 3) :
    |(b + B *ᵥ e) ⬝ᵥ (b + B *ᵥ e) + τ ^ 2 + σ_sq * (Bᵀ * B).trace -
      ((p : ℝ) / (p - 𝐒[s, κ]) * (κ ^ 2 * (∑ i, a i ^ 2 / (s i + κ) ^ 2) + τ ^ 2) +
        σ_sq * (𝐒[s, κ] / (p - 𝐒[s, κ])))| < ε := by
  have hus : ∑ i, a i ^ 2 / (s i + κ) ^ 2 = ∑ i, u i ^ 2 * s i / (s i + κ) ^ 2 :=
    Finset.sum_congr rfl fun i _ => by
      rw [hu]
      simp only [div_pow, Real.sq_sqrt (hs i).le, div_mul_cancel₀ _ (hs i).ne']
  obtain ⟨hbias, hvar⟩ := lowRank_bias_variance hs G a u hu B hB
  rw [← hb] at hbias
  rw [← hbias] at h1
  rw [← hvar] at h2
  have h6 := abs_lowRank_risk_sub_lt (w := 2 * (b ⬝ᵥ (B *ᵥ e)))
    (q := (B *ᵥ e) ⬝ᵥ (B *ᵥ e)) hτ h1 h2 h3
  have hpv : (p : ℝ) / (p - 𝐒[s, κ]) = 1 + 𝐒[s, κ] / (p - 𝐒[s, κ]) := by
    have : (p : ℝ) - 𝐒[s, κ] ≠ 0 := (sub_pos.2 hS).ne'
    field_simp
    ring
  have hexp : (b + B *ᵥ e) ⬝ᵥ (b + B *ᵥ e) =
      b ⬝ᵥ b + 2 * (b ⬝ᵥ (B *ᵥ e)) + (B *ᵥ e) ⬝ᵥ (B *ᵥ e) := by
    rw [add_dotProduct, dotProduct_add, dotProduct_add, dotProduct_comm (B *ᵥ e) b]
    ring
  refine lt_of_eq_of_lt (congrArg abs ?_) h6
  rw [hexp, hpv, hus, mul_add (1 + _)]

/-- The three sources of error in the risk at `x = (G, g)`. -/
private lemma measure_lowRank_dev_le {p r : ℕ} (s : Fin r → ℝ) (a : Fin r → ℝ)
    {σ_sq τ h s0 s1 c0 κ ε : ℝ} (hs0 : 0 < s0) (hs : ∀ i, s i ∈ Set.Icc s0 s1) (hc0 : 0 < c0)
    (hκ : 0 < κ) (hp : 0 < p) (hsum : ∑ i, s i / (s i + κ) = p) (hτ : τ ^ 2 ≤ h)
    (ha : a ⬝ᵥ a ≤ h) (hε : 0 < ε)
    (B : (Fin r → Fin p → ℝ) → Matrix (Fin r) (Fin p) ℝ)
    (hB : ∀ G, B G = diagonal (fun i => √(s i)) * 𝐅[s, G] * (𝐅[s, G]ᵀ * 𝐅[s, G])⁻¹)
    (u : Fin r → ℝ) (hu : u = fun i => a i / √(s i))
    (b : (Fin r → Fin p → ℝ) → Fin r → ℝ) (hb : ∀ G, b G = B G *ᵥ (𝐅[s, G]ᵀ *ᵥ u) - a) :
    (γ[r, p].prod γ[p]) {x | ε ≤ |(b x.1 + B x.1 *ᵥ (τ • x.2)) ⬝ᵥ (b x.1 + B x.1 *ᵥ (τ • x.2)) +
        τ ^ 2 + σ_sq * ((B x.1)ᵀ * B x.1).trace -
        ((p : ℝ) / (p - 𝐒[s, κ]) * (κ ^ 2 * (∑ i, a i ^ 2 / (s i + κ) ^ 2) + τ ^ 2) +
          σ_sq * (𝐒[s, κ] / (p - 𝐒[s, κ])))|} ≤
      γ[r, p] {G | ε / 3 ≤ |∑ i, s i * (((1 - gramProjector 𝐅[s, G]) *ᵥ u) i) ^ 2 -
          (1 + 𝐒[s, κ] / (p - 𝐒[s, κ])) * (κ ^ 2 * ∑ i, u i ^ 2 * s i / (s i + κ) ^ 2)|} +
        γ[r, p] {G | ε / (3 * (|σ_sq| + h + 1)) ≤
          |Matrix.trace ((𝐅[s, G]ᵀ * 𝐅[s, G])⁻¹ * (𝐅[s, G]ᵀ * diagonal s * 𝐅[s, G]) *
              (𝐅[s, G]ᵀ * 𝐅[s, G])⁻¹) - 𝐒[s, κ] / (p - 𝐒[s, κ])|} +
        γ[r, p] {G | c0 < ‖((Matrix.of G)ᵀ * Matrix.of G)⁻¹‖} +
        γ[r, p] {G | ¬ IsUnit ((Matrix.of G)ᵀ * Matrix.of G).det} +
        ENNReal.ofReal (16 * (h * (s1 * c0 / s0 * (s1 * h / s0))) / (ε / 3) ^ 2 +
          8 * (h ^ 2 * (p * (s1 * c0 / s0) ^ 2)) / (ε / 3) ^ 2) := by
  have hs' (i) : 0 < s i := hs0.trans_le (hs i).1
  have hh : 0 ≤ h := (sq_nonneg τ).trans hτ
  have hpR : (0 : ℝ) < p := Nat.cast_pos.2 hp
  have hS := sum_sq_div_lt hs' hκ hsum hpR
  have hs1 : 0 ≤ s1 := by
    obtain ⟨i, -, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hsum.trans_ne hpR.ne')
    exact (hs' i).le.trans (hs i).2
  have huu : u ⬝ᵥ u ≤ h / s0 := hu ▸ dotProduct_div_sqrt_le hs0 (fun i => (hs i).1) ha
  have hBm : Measurable B := (funext hB).symm ▸ measurable_lowRank_operator s
  have hbm : Measurable b := (funext fun G => (hb G).trans (by rw [hB])).symm ▸
    measurable_lowRank_bias s u a
  set N := {G : Fin r → Fin p → ℝ | c0 < ‖((Matrix.of G)ᵀ * Matrix.of G)⁻¹‖}
  set D := {G : Fin r → Fin p → ℝ | ¬ IsUnit ((Matrix.of G)ᵀ * Matrix.of G).det}
  set M := toMeasurable γ[r, p] (N ∪ D) with hM
  have hgood (G) (hG : G ∉ M) : IsUnit ((Matrix.of G)ᵀ * Matrix.of G).det ∧
      ‖((Matrix.of G)ᵀ * Matrix.of G)⁻¹‖ ≤ c0 :=
    ⟨not_not.1 fun h => hG (subset_toMeasurable _ _ (Or.inr h)),
      not_lt.1 fun h => hG (subset_toMeasurable _ _ (Or.inl h))⟩
  have hnoise := measure_prod_noise_le γ[r, p] hBm hbm (measurableSet_toMeasurable _ (N ∪ D))
    (c := s1 * c0 / s0) (c' := s1 * (h / s0)) (τ := τ) (h := h) (η := ε / 3)
    (div_nonneg (mul_nonneg hs1 hc0.le) hs0.le) (mul_nonneg hs1 (div_nonneg hh hs0.le)) hτ
    (by positivity)
    (fun G hG x => by
      rw [hB]
      exact dotProduct_lowRank_operator_le hs0 hs G (hgood G hG).1 hc0 (hgood G hG).2 x)
    (fun G hG => by
      rw [hb, (lowRank_bias_variance hs' G a u hu _ (hB G)).1]
      exact (dotProduct_lowRank_bias_le hs' (fun i => (hs i).2) hs1 G (hgood G hG).1 u).trans
        (mul_le_mul_of_nonneg_left huu hs1))
  rw [show s1 * (h / s0) = s1 * h / s0 from (mul_div_assoc _ _ _).symm] at hnoise
  set E1 := {G : Fin r → Fin p → ℝ | ε / 3 ≤
    |∑ i, s i * (((1 - gramProjector 𝐅[s, G]) *ᵥ u) i) ^ 2 -
      (1 + 𝐒[s, κ] / (p - 𝐒[s, κ])) * (κ ^ 2 * ∑ i, u i ^ 2 * s i / (s i + κ) ^ 2)|}
  set E2 := {G : Fin r → Fin p → ℝ | ε / (3 * (|σ_sq| + h + 1)) ≤
    |Matrix.trace ((𝐅[s, G]ᵀ * 𝐅[s, G])⁻¹ * (𝐅[s, G]ᵀ * diagonal s * 𝐅[s, G]) *
        (𝐅[s, G]ᵀ * 𝐅[s, G])⁻¹) - 𝐒[s, κ] / (p - 𝐒[s, κ])|}
  refine (measure_mono (t := ((E1 ∪ E2 ∪ M) ×ˢ Set.univ) ∪ {x | x.1 ∉ M ∧ ε / 3 ≤
    |2 * (b x.1 ⬝ᵥ (B x.1 *ᵥ (τ • x.2))) + ((B x.1 *ᵥ (τ • x.2)) ⬝ᵥ (B x.1 *ᵥ (τ • x.2)) -
      τ ^ 2 * ((B x.1)ᵀ * B x.1).trace)|}) fun x hx => ?_).trans
    ((measure_union_le _ _).trans (add_le_add ?_ hnoise))
  swap
  · rw [Measure.prod_prod, measure_univ, mul_one]
    refine (measure_union_le _ _).trans ?_
    rw [hM, measure_toMeasurable, add_assoc (γ[r, p] E1 + γ[r, p] E2)]
    exact add_le_add (measure_union_le _ _) (measure_union_le _ _)
  by_contra hbad
  simp only [Set.mem_union, Set.mem_prod, Set.mem_univ, and_true, not_or] at hbad
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h5⟩ := hbad
  exact (abs_lowRank_dev_lt hs' a hτ hS u hu (B x.1) (hB x.1) (b x.1) (hb x.1) (τ • x.2)
    (not_le.1 h1) (not_le.1 h2) (not_le.1 fun h => h5 ⟨h3, h⟩)).not_ge hx

end Limit

/-- The orthogonal decomposition of `θ` against the frame `U`. -/
private lemma frame_decomposition {n r : ℕ} (U : Matrix (Fin n) (Fin r) ℝ) (hU : Uᵀ * U = 1)
    (θ : Fin n → ℝ) :
    Uᵀ *ᵥ (θ - U *ᵥ (Uᵀ *ᵥ θ)) = 0 ∧ θ ⬝ᵥ θ = (Uᵀ *ᵥ θ) ⬝ᵥ (Uᵀ *ᵥ θ) +
      (θ - U *ᵥ (Uᵀ *ᵥ θ)) ⬝ᵥ (θ - U *ᵥ (Uᵀ *ᵥ θ)) := by
  set a := Uᵀ *ᵥ θ with ha
  set c := θ - U *ᵥ a with hc
  have horth : Uᵀ *ᵥ c = 0 := by
    rw [hc, mulVec_sub, mulVec_mulVec]
    rw [hU, one_mulVec, ha, sub_self]
  refine ⟨horth, ?_⟩
  have h1 : (U *ᵥ a) ⬝ᵥ c = 0 := by
    rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose]
    rw [horth, zero_dotProduct]
  have h2 : (U *ᵥ a) ⬝ᵥ (U *ᵥ a) = a ⬝ᵥ a := by
    rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec]
    rw [hU, one_mulVec]
  have e : θ = U *ᵥ a + c := by rw [hc]; exact (add_sub_cancel _ _).symm
  clear_value c a
  rw [e, add_dotProduct, dotProduct_add, dotProduct_add]
  rw [h1, h2, dotProduct_comm c, h1]
  ring

/-- The bound on the noise terms vanishes as the rank grows. -/
private lemma tendsto_lowRank_noise_bound {r : ℕ → ℕ} (hr : Tendsto r atTop atTop)
    (C h s0 s1 η : ℝ) :
    Tendsto (fun k => 16 * (h * (s1 * (C / r k) / s0 * (s1 * h / s0))) / η ^ 2 +
      8 * (h ^ 2 * ((r k : ℝ) * (s1 * (C / r k) / s0) ^ 2)) / η ^ 2) atTop (𝓝 0) := by
  have hrR : Tendsto (fun k => (r k : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hr
  set K : ℕ → ℝ := fun k => s1 * (C / r k) / s0 with hK
  have hK0 : Tendsto K atTop (𝓝 0) := by
    have := ((tendsto_const_nhds (x := C)).div_atTop hrR).const_mul s1
    simpa [hK] using this.div_const s0
  have hrK : Tendsto (fun k => (r k : ℝ) * K k ^ 2) atTop (𝓝 0) := by
    have h1 : Tendsto (fun k => K k * (s1 * C / s0)) atTop (𝓝 0) := by
      simpa using hK0.mul_const (s1 * C / s0)
    refine h1.congr' ?_
    filter_upwards [hr.eventually_ge_atTop 1] with k hk
    have : (r k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    rw [hK]
    field_simp
  have h1 := (((hK0.mul_const (s1 * h / s0)).const_mul h).const_mul 16).div_const (η ^ 2)
  have h2 := ((hrK.const_mul (h ^ 2)).const_mul 8).div_const (η ^ 2)
  simpa using h1.add h2

/-- The risk at one size, bounded by the probabilities of the three errors. -/
private lemma measure_lowRankRisk_le {p n m r : ℕ} (hp : 0 < p) (hpr : p < r) {h s0 s1 C κ ε : ℝ}
    (σ_sq : ℝ) (hs0 : 0 < s0) (hC : 0 < C) (U : Matrix (Fin n) (Fin r) ℝ) (hU : Uᵀ * U = 1)
    (s : Fin r → ℝ) (hs : ∀ i, s i ∈ Set.Icc s0 s1) (M : Matrix (Fin n) (Fin m) ℝ)
    (hM : M * Mᵀ = U * diagonal s * Uᵀ) (θ : Fin n → ℝ) (hθ : θ ⬝ᵥ θ ≤ h) (hκ0 : 0 < κ)
    (hκ : ∑ i, s i / (s i + κ) = p) (hε : 0 < ε) (a u : Fin r → ℝ) (ha : a = Uᵀ *ᵥ θ)
    (hu : u = fun i => a i / √(s i)) :
    γ[p, n] {Z | ε ≤ |conditionalRisk σ_sq θ (Matrix.of Z) M -
        ((p : ℝ) / (p - 𝐒[s, κ]) * (κ ^ 2 * (∑ i, a i ^ 2 / (s i + κ) ^ 2) +
          (θ ⬝ᵥ θ - a ⬝ᵥ a)) + σ_sq * (𝐒[s, κ] / (p - 𝐒[s, κ])))|} ≤
      γ[r, p] {G | ε / 3 ≤ |∑ i, s i * (((1 - gramProjector 𝐅[s, G]) *ᵥ u) i) ^ 2 -
          (1 + 𝐒[s, κ] / (p - 𝐒[s, κ])) * (κ ^ 2 * ∑ i, u i ^ 2 * s i / (s i + κ) ^ 2)|} +
        γ[r, p] {G | ε / (3 * (|σ_sq| + h + 1)) ≤
          |Matrix.trace ((𝐅[s, G]ᵀ * 𝐅[s, G])⁻¹ * (𝐅[s, G]ᵀ * diagonal s * 𝐅[s, G]) *
              (𝐅[s, G]ᵀ * 𝐅[s, G])⁻¹) - 𝐒[s, κ] / (p - 𝐒[s, κ])|} +
        γ[r, p] {G | C / r < ‖((Matrix.of G)ᵀ * Matrix.of G)⁻¹‖} +
        γ[r, p] {G | ¬ IsUnit ((Matrix.of G)ᵀ * Matrix.of G).det} +
        ENNReal.ofReal (16 * (h * (s1 * (C / r) / s0 * (s1 * h / s0))) / (ε / 3) ^ 2 +
          8 * (h ^ 2 * ((r : ℝ) * (s1 * (C / r) / s0) ^ 2)) / (ε / 3) ^ 2) := by
  have hs' (i) : 0 < s i := hs0.trans_le (hs i).1
  have hr0 : (0 : ℝ) < r := Nat.cast_pos.2 (hp.trans hpr)
  obtain ⟨horth, hpyth⟩ := frame_decomposition U hU θ
  rw [← ha] at horth hpyth
  set c := θ - U *ᵥ a with hc
  have h0 (v : Fin n → ℝ) : 0 ≤ v ⬝ᵥ v := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  have h0a : 0 ≤ a ⬝ᵥ a := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  have haa : a ⬝ᵥ a ≤ h := by linarith [h0 c]
  have hτ : √(c ⬝ᵥ c) ^ 2 ≤ h := by
    rw [Real.sq_sqrt (h0 _)]
    linarith
  have hτ2 : θ ⬝ᵥ θ - a ⬝ᵥ a = √(c ⬝ᵥ c) ^ 2 := by
    rw [Real.sq_sqrt (h0 _)]
    linarith
  set B : (Fin r → Fin p → ℝ) → Matrix (Fin r) (Fin p) ℝ := fun G =>
    diagonal (fun i => √(s i)) * 𝐅[s, G] * (𝐅[s, G]ᵀ * 𝐅[s, G])⁻¹ with hB
  set b : (Fin r → Fin p → ℝ) → Fin r → ℝ := fun G => B G *ᵥ (𝐅[s, G]ᵀ *ᵥ u) - a with hb
  set Φ : (Fin r → Fin p → ℝ) × (Fin p → ℝ) → ℝ := fun x =>
    (b x.1 + B x.1 *ᵥ x.2) ⬝ᵥ (b x.1 + B x.1 *ᵥ x.2) + c ⬝ᵥ c +
      σ_sq * ((B x.1)ᵀ * B x.1).trace with hΦ
  have hΦm : Measurable Φ := by
    have hBm : Measurable B := measurable_lowRank_operator s
    have hv : Measurable fun x : (Fin r → Fin p → ℝ) × (Fin p → ℝ) => b x.1 + B x.1 *ᵥ x.2 :=
      ((measurable_lowRank_bias s u a).comp measurable_fst).add
        (Measurable.matrix_mulVec (hBm.comp measurable_fst) measurable_snd)
    exact ((Measurable.dotProduct hv hv).add_const _).add
      ((measurable_trace_gram_comp (hBm.comp measurable_fst)).const_mul _)
  set L : ℝ := (p : ℝ) / (p - 𝐒[s, κ]) *
      (κ ^ 2 * (∑ i, a i ^ 2 / (s i + κ) ^ 2) + √(c ⬝ᵥ c) ^ 2) +
    σ_sq * (𝐒[s, κ] / (p - 𝐒[s, κ])) with hL
  have htrans := measure_lowRank_le hpr.le U hU c horth Φ hΦm
    (fun Z => conditionalRisk σ_sq θ (Matrix.of Z) M)
    (fun Z G hG _ => conditionalRisk_lowRank σ_sq θ (Matrix.of Z) M U hU s hM hs' hpr G hG (B G)
      rfl a u (b G) ha hu rfl |>.trans (by rw [← hc]))
    (T := {y | ε ≤ |y - L|}) (measurableSet_le measurable_const
      (continuous_abs.measurable.comp (measurable_id.sub_const L)))
  have hdev := measure_lowRank_dev_le s a (σ_sq := σ_sq) (τ := √(c ⬝ᵥ c)) (h := h) (s1 := s1)
    (c0 := C / r) hs0 hs (div_pos hC hr0) hκ0 hp hκ hτ haa hε B (fun _ => rfl) u hu b
    (fun _ => rfl)
  have hs1 : 0 ≤ s1 := (hs' ⟨0, hp.trans hpr⟩).le.trans (hs ⟨0, hp.trans hpr⟩).2
  have hmono := hdev.trans (add_le_add le_rfl (ENNReal.ofReal_le_ofReal (show _ ≤
      16 * (h * (s1 * (C / r) / s0 * (s1 * h / s0))) / (ε / 3) ^ 2 +
        8 * (h ^ 2 * ((r : ℝ) * (s1 * (C / r) / s0) ^ 2)) / (ε / 3) ^ 2 by
    have hprR : (p : ℝ) ≤ r := by exact_mod_cast hpr.le
    gcongr)))
  rw [hτ2]
  refine htrans.trans (le_trans (le_of_eq ?_) hmono)
  refine congrArg _ (Set.ext fun x => ?_)
  simp only [Set.mem_ofPred_eq, hΦ, hL, Real.sq_sqrt (h0 _)]

/-- **Ridgeless regression on features of any rank above the sample size.** Let `M : n × m` with
`M Mᵀ = U diag(s) Uᵀ` of rank `r`, spectrum in `[s₀, s₁]`, and `p` samples with `p / r → ρ < 1`.
With `a = Uᵀ θ`, `κ` the solution of `∑ᵢ sᵢ / (sᵢ + κ) = p` and `S = ∑ᵢ sᵢ² / (sᵢ + κ)²`, the
risk minus `p / (p - S) · (κ² ∑ aᵢ² / (sᵢ + κ)² + ‖θ‖² - ‖a‖²) + σ² S / (p - S)` tends to `0` in
probability. No condition on `n`, `m` or the factorization of `M` is needed, so `M` may be a
product of weight matrices of any depth. -/
theorem tendsto_measure_lowRankRisk_sub_equivalent {p n m r : ℕ → ℕ} {ρ h s0 s1 : ℝ} (σ_sq : ℝ)
    (hρ1 : ρ < 1) (hp0 : ∀ k, 0 < p k) (hr : Tendsto r atTop atTop)
    (hratio : Tendsto (fun k => (p k : ℝ) / (r k : ℝ)) atTop (𝓝 ρ)) (hs0 : 0 < s0)
    (U : ∀ k, Matrix (Fin (n k)) (Fin (r k)) ℝ) (hU : ∀ k, (U k)ᵀ * U k = 1)
    (s : ∀ k, Fin (r k) → ℝ) (hs : ∀ k i, s k i ∈ Set.Icc s0 s1)
    (M : ∀ k, Matrix (Fin (n k)) (Fin (m k)) ℝ)
    (hM : ∀ k, M k * (M k)ᵀ = U k * diagonal (s k) * (U k)ᵀ)
    (θ : ∀ k, Fin (n k) → ℝ) (hθ : ∀ k, θ k ⬝ᵥ θ k ≤ h) (κ : ℕ → ℝ) (hκ0 : ∀ k, 0 < κ k)
    (hκ : ∀ k, ∑ i, s k i / (s k i + κ k) = p k) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun k => γ[p k, n k] {Z | ε ≤
      |conditionalRisk σ_sq (θ k) (Matrix.of Z) (M k) -
        ((p k : ℝ) / (p k - 𝐒[s k, κ k]) *
            (κ k ^ 2 * (∑ i, ((U k)ᵀ *ᵥ θ k) i ^ 2 / (s k i + κ k) ^ 2) +
              (θ k ⬝ᵥ θ k - ((U k)ᵀ *ᵥ θ k) ⬝ᵥ ((U k)ᵀ *ᵥ θ k))) +
          σ_sq * (𝐒[s k, κ k] / (p k - 𝐒[s k, κ k])))|}) atTop (𝓝 0) := by
  have hh : 0 ≤ h := (Finset.sum_nonneg fun _ _ => mul_self_nonneg _).trans (hθ 0)
  have hlt : ∀ᶠ k in atTop, p k < r k := by
    obtain ⟨c, hc, hc1⟩ := exists_between (max_lt hρ1 one_pos)
    filter_upwards [hratio.eventually_lt_const ((le_max_left _ _).trans_lt hc)] with k hk
    have h1 := hk.trans hc1
    rcases Nat.eq_zero_or_pos (r k) with h0 | h0
    · have := hκ k
      have he : IsEmpty (Fin (r k)) := by rw [h0]; infer_instance
      rw [Finset.univ_eq_empty, Finset.sum_empty] at this
      exact absurd this.symm (Nat.cast_pos.2 (hp0 k)).ne'
    rw [div_lt_one (Nat.cast_pos.2 h0)] at h1
    exact_mod_cast h1
  obtain ⟨C, hC, hN⟩ := exists_tendsto_measure_norm_inv_gram (p := r) (r := p) hρ1
    (hlt.mono fun k hk => hk.le) hr hratio
  set a : ∀ k, Fin (r k) → ℝ := fun k => (U k)ᵀ *ᵥ θ k with ha
  set u : ∀ k, Fin (r k) → ℝ := fun k i => a k i / √(s k i) with hu
  have huu (k) : u k ⬝ᵥ u k ≤ h / s0 := by
    refine dotProduct_div_sqrt_le hs0 (fun i => (hs k i).1) ?_
    have h1 := (frame_decomposition (U k) (hU k) (θ k)).2
    have h2 (v : Fin (n k) → ℝ) : 0 ≤ v ⬝ᵥ v := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
    linarith [hθ k, h2 (θ k - U k *ᵥ ((U k)ᵀ *ᵥ θ k))]
  have hbias := tendsto_measure_interpolationBias_deviation (d := r) (r := p) (h := h / s0)
    hρ1 hp0 hr hratio s hs0 hs u huu κ hκ0 hκ (show (0 : ℝ) < ε / 3 by positivity)
  have hvar := tendsto_measure_interpolationVariance_deviation (d := r) (r := p) hρ1 hp0 hr
    hratio s hs0 hs κ hκ0 hκ (show (0 : ℝ) < ε / (3 * (|σ_sq| + h + 1)) by positivity)
  have hdet := hlt.mono fun k hk =>
    ae_iff.1 (ae_isUnit_det_gram_gaussianMatrix (p k) (r k) hk.le)
  have hsum := (((hbias.add hvar).add hN).add (tendsto_const_nhds (x := (0 : ℝ≥0∞)).congr'
    (hdet.mono fun _ h => h.symm))).add
    (ENNReal.tendsto_ofReal (tendsto_lowRank_noise_bound hr C h s0 s1 (ε / 3)))
  simp only [add_zero, ENNReal.ofReal_zero] at hsum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
    (Eventually.of_forall fun _ => zero_le) (hlt.mono fun k hk => ?_)
  exact measure_lowRankRisk_le (hp0 k) hk σ_sq hs0 hC (U k) (hU k) (s k) (hs k) (M k) (hM k)
    (θ k) (hθ k) (hκ0 k) (hκ k) hε (a k) (u k) rfl rfl

/-- For `K = U diag(s) Uᵀ` with `Uᵀ U = 1`, `s > 0` and `T = K (K + κ)⁻¹`: the traces of `T` and
`T²` and the squared norm of `κ (K + κ)⁻¹ θ` in terms of `s` and `a = Uᵀ θ`. -/
theorem lowRank_resolvent_statistics {n r : ℕ} {U : Matrix (Fin n) (Fin r) ℝ}
    (hU : Uᵀ * U = 1) {s : Fin r → ℝ} (hs : ∀ i, 0 < s i) {κ : ℝ} (hκ : 0 < κ)
    {K : Matrix (Fin n) (Fin n) ℝ} (hK : K = U * diagonal s * Uᵀ) (θ : Fin n → ℝ) :
    (K * (K + κ • 1)⁻¹).trace = ∑ i, s i / (s i + κ) ∧
      (K * (K + κ • 1)⁻¹ * (K * (K + κ • 1)⁻¹)).trace = 𝐒[s, κ] ∧
      (κ • ((K + κ • 1)⁻¹ *ᵥ θ)) ⬝ᵥ (κ • ((K + κ • 1)⁻¹ *ᵥ θ)) =
        κ ^ 2 * (∑ i, (Uᵀ *ᵥ θ) i ^ 2 / (s i + κ) ^ 2) +
          (θ ⬝ᵥ θ - (Uᵀ *ᵥ θ) ⬝ᵥ (Uᵀ *ᵥ θ)) := by
  have hsc (i : Fin r) : s i + κ ≠ 0 := (add_pos (hs i) hκ).ne'
  set f : Fin r → ℝ := fun i => s i / (s i + κ) with hf
  have hres : κ • (K + κ • 1)⁻¹ = 1 - U * diagonal f * Uᵀ := by
    rw [hK]
    exact smul_inv_frame_diagonal_add_smul_one hU s hκ.ne' hsc
  have hUU (d e : Fin r → ℝ) : U * diagonal d * Uᵀ * (U * diagonal e * Uᵀ) =
      U * diagonal (fun i => d i * e i) * Uᵀ := by
    rw [← diagonal_mul_diagonal]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Uᵀ U, hU, Matrix.one_mul]
  have htr (d : Fin r → ℝ) : (U * diagonal d * Uᵀ).trace = ∑ i, d i := by
    rw [trace_mul_cycle, hU, Matrix.one_mul, trace_diagonal]
  have hT : K * (K + κ • 1)⁻¹ = U * diagonal f * Uᵀ := by
    have h : K * (κ • (K + κ • 1)⁻¹) = κ • (U * diagonal f * Uᵀ) := by
      rw [hres, hK, Matrix.mul_sub]
      rw [Matrix.mul_one, hUU, sub_eq_iff_eq_add]
      rw [← Matrix.smul_mul, ← Matrix.mul_smul, ← diagonal_smul]
      rw [← Matrix.add_mul, ← Matrix.mul_add, diagonal_add]
      congr 3
      funext i
      simp only [hf, Pi.smul_apply, smul_eq_mul]
      field_simp [hsc i]
      ring
    rw [Matrix.mul_smul] at h
    exact smul_right_injective _ hκ.ne' h
  refine ⟨by rw [hT, htr], ?_, ?_⟩
  · rw [hT, hUU, htr]
    exact Finset.sum_congr rfl fun i _ => by simp only [hf, div_mul_div_comm, sq]
  set a := Uᵀ *ᵥ θ with ha
  have hv : κ • ((K + κ • 1)⁻¹ *ᵥ θ) = θ - U *ᵥ (fun i => f i * a i) := by
    rw [← smul_mulVec, hres, sub_mulVec, one_mulVec]
    rw [← mulVec_mulVec, ← mulVec_mulVec, ← ha]
    congr 2
    funext i
    rw [mulVec_diagonal]
  have hdot (x : Fin r → ℝ) : θ ⬝ᵥ (U *ᵥ x) = a ⬝ᵥ x := by
    rw [dotProduct_mulVec, ha, mulVec_transpose]
  have hiso (x y : Fin r → ℝ) : (U *ᵥ x) ⬝ᵥ (U *ᵥ y) = x ⬝ᵥ y := by
    rw [dotProduct_mulVec, vecMul_mulVec, hU, vecMul_one]
  rw [hv, sub_dotProduct, dotProduct_sub, dotProduct_sub]
  rw [hiso, dotProduct_comm (U *ᵥ _) θ, hdot]
  have hsum : κ ^ 2 * (∑ i, a i ^ 2 / (s i + κ) ^ 2) =
      a ⬝ᵥ a - 2 * (a ⬝ᵥ fun i => f i * a i) + (fun i => f i * a i) ⬝ᵥ fun i => f i * a i := by
    simp only [dotProduct, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [hf]
    field_simp [hsc i]
    ring
  rw [hsum]
  ring

/-- **The first case of (12.23) in terms of the feature covariance.** With `K = M Mᵀ` of rank `r`,
nonzero spectrum in `[s₀, s₁]`, `κ > 0` solving `tr T = p` for `T = K (K + κ)⁻¹`, and `S = tr T²`,
the risk minus `p / (p - S) · |κ (K + κ)⁻¹ θ|² + σ² S / (p - S)` tends to zero in probability.
The frame `U` and the spectrum `s` enter the hypotheses only. -/
theorem tendsto_measure_lowRankRisk_sub_resolvent {p n m r : ℕ → ℕ} {ρ h s0 s1 : ℝ} (σ_sq : ℝ)
    (hρ1 : ρ < 1) (hp0 : ∀ k, 0 < p k) (hr : Tendsto r atTop atTop)
    (hratio : Tendsto (fun k => (p k : ℝ) / (r k : ℝ)) atTop (𝓝 ρ)) (hs0 : 0 < s0)
    (M : ∀ k, Matrix (Fin (n k)) (Fin (m k)) ℝ)
    (hM : ∀ k, ∃ (U : Matrix (Fin (n k)) (Fin (r k)) ℝ) (s : Fin (r k) → ℝ), Uᵀ * U = 1 ∧
      (∀ i, s i ∈ Set.Icc s0 s1) ∧ M k * (M k)ᵀ = U * diagonal s * Uᵀ)
    (θ : ∀ k, Fin (n k) → ℝ) (hθ : ∀ k, θ k ⬝ᵥ θ k ≤ h) (κ : ℕ → ℝ) (hκ0 : ∀ k, 0 < κ k)
    (hκ : ∀ k, (M k * (M k)ᵀ * (M k * (M k)ᵀ + κ k • 1)⁻¹).trace = (p k : ℝ)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun k => γ[p k, n k] {Z | ε ≤
      |conditionalRisk σ_sq (θ k) (Matrix.of Z) (M k) -
        ((p k : ℝ) / (p k - (M k * (M k)ᵀ * (M k * (M k)ᵀ + κ k • 1)⁻¹ *
              (M k * (M k)ᵀ * (M k * (M k)ᵀ + κ k • 1)⁻¹)).trace) *
            ((κ k • ((M k * (M k)ᵀ + κ k • 1)⁻¹ *ᵥ θ k)) ⬝ᵥ
              (κ k • ((M k * (M k)ᵀ + κ k • 1)⁻¹ *ᵥ θ k))) +
          σ_sq * ((M k * (M k)ᵀ * (M k * (M k)ᵀ + κ k • 1)⁻¹ *
              (M k * (M k)ᵀ * (M k * (M k)ᵀ + κ k • 1)⁻¹)).trace /
            (p k - (M k * (M k)ᵀ * (M k * (M k)ᵀ + κ k • 1)⁻¹ *
              (M k * (M k)ᵀ * (M k * (M k)ᵀ + κ k • 1)⁻¹)).trace)))|}) atTop (𝓝 0) := by
  choose U s hU hs hUs using hM
  have hstat (k : ℕ) := lowRank_resolvent_statistics (hU k)
    (fun i => hs0.trans_le (hs k i).1) (hκ0 k) (hUs k) (θ k)
  have h := tendsto_measure_lowRankRisk_sub_equivalent σ_sq hρ1 hp0 hr hratio hs0 U hU s hs M hUs
    θ hθ κ hκ0 (fun k => (hstat k).1.symm.trans (hκ k)) hε
  refine h.congr fun k => ?_
  rw [(hstat k).2.1, (hstat k).2.2]

end LinearRegression.DoubleDescent
