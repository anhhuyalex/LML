/-
Copyright (c) 2026 Anh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anh Nguyen
-/
module

import TauCeti.Analysis.Matrix.MeasurableSpace
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.StandardVector.PiMulVec
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.MatrixOps
import LeanMachineLearning.Optimization.LinearRegression.DoubleDescent.RandomMatrixFoundations
import LeanMachineLearning.Optimization.LinearRegression.DoubleDescent.GramInverse
import LeanMachineLearning.Optimization.LinearRegression.DoubleDescent.RandomFeatures
public import LeanMachineLearning.ForMathlib.Probability.RandomMatrix.GaussianProduct
public import LeanMachineLearning.ForMathlib.Probability.RandomMatrix.GaussianProductRidge
public import LeanMachineLearning.Optimization.LinearRegression.DoubleDescent.DoubleDescentLimits

/-!
# Ridgeless regression on deep linear random features

The features are `X S` with `S = A B`, where `A = W₁ᵀ ⋯ W_lᵀ` collects the layers up to the
narrowest one, of width `r`, and `B` the layers above it, all Gaussian. Every least squares
solution gives the same predictor, the least squares fit on the column space of `A`; that column
space has the law of the column space of a single Gaussian `n₀ × r` matrix. So the depth one
double descent theorems hold at every depth: with `m` samples, `r / m → δ < 1` and `n₀ / m → γ`,
the risk converges to `(γ - δ) / (γ (1 - δ)) ‖θ‖² + σ² δ / (1 - δ)`.

This proves the two cases `α_min < 1` of the unstructured learning curve of J. Zavatone-Veth's PhD
thesis (Harvard, 2024), (12.25), at every depth; the thesis derives it with the replica method.

## Main results

* `LinearRegression.DoubleDescent.mulVec_eq_of_isMinOn_leastSquaresLoss_mul`: the predictor of
  least squares on the features `X A B`.
* `LinearRegression.DoubleDescent.lintegral_transpose_matrixProduct`: the column space of a product
  of Gaussian layers has the law of the column space of one Gaussian matrix.
* `LinearRegression.DoubleDescent.ae_isUnit_det_gram_matrixProduct`: a product of Gaussian layers
  whose first width is the narrowest has full column rank.
* `LinearRegression.DoubleDescent.ae_mulVec_eq_of_isMinOn_deep`: the least squares predictor of the
  deep network is that of the features `X A`.
* `LinearRegression.DoubleDescent.ae_mulVec_eq_of_isMinOn_network`: the same for the layers of
  one network.
* `LinearRegression.DoubleDescent.tendsto_measure_deepFeatureRisk_deviation`: the risk limit.
-/

public section

open Filter MeasureTheory Matrix ProbabilityTheory
open scoped ENNReal Topology

namespace LinearRegression.DoubleDescent

local notation "γ[" a ", " b "]" => Measure.pi fun _ : Fin a => Measure.pi fun _ : Fin b =>
  gaussianReal 0 1

local notation "Γ[" n ", " L "]" => Measure.pi fun ℓ : Fin L =>
  Measure.pi fun _ : Fin (n (Fin.val ℓ + 1)) => Measure.pi fun _ : Fin (n (Fin.val ℓ)) =>
    gaussianReal 0 1

/-- **Least squares on the features `X A B`**, with `B` of full row rank and `X A` of full column
rank: every solution `β` gives the predictor of least squares on the features `X A`. -/
theorem mulVec_eq_of_isMinOn_leastSquaresLoss_mul {m n₀ r n : Type*} [Fintype m] [Fintype n₀]
    [Fintype r] [Fintype n] [DecidableEq r] (X : Matrix m n₀ ℝ) (A : Matrix n₀ r ℝ)
    (B : Matrix r n ℝ) (hB : IsUnit (B * Bᵀ).det) (hXA : IsUnit ((X * A)ᵀ * (X * A)).det)
    (y : EuclideanSpace ℝ m) {β : EuclideanSpace ℝ n}
    (hβ : IsMinOn (LinearRegression.leastSquaresLoss (X * (A * B)) y) Set.univ β) :
    (A * B) *ᵥ β.ofLp =
      (A * (((X * A)ᵀ * (X * A))⁻¹ * (X * A)ᵀ)) *ᵥ y.ofLp := by
  set γ₀ := (((X * A)ᵀ * (X * A))⁻¹ * (X * A)ᵀ) *ᵥ y.ofLp with hγ
  have hBγ : B *ᵥ ((Bᵀ * (B * Bᵀ)⁻¹) *ᵥ γ₀) = γ₀ := by
    rw [mulVec_mulVec, ← Matrix.mul_assoc, mul_nonsing_inv _ hB, one_mulVec]
  have h := isMinOn_iff.1 ((isMinOn_leastSquaresLoss_iff _ y β).1 hβ)
    (WithLp.toLp 2 ((Bᵀ * (B * Bᵀ)⁻¹) *ᵥ γ₀)) (Set.mem_univ _)
  have hf (v : n → ℝ) : (X * (A * B)) *ᵥ v = (X * A) *ᵥ (B *ᵥ v) := by
    rw [mulVec_mulVec, Matrix.mul_assoc]
  simp only [hf, hBγ] at h
  have he := eq_leftInverse_of_norm_residual_le (X * A) hXA y (WithLp.toLp 2 (B *ᵥ β.ofLp)) h
  have h' : B *ᵥ β.ofLp = γ₀ := congrArg WithLp.ofLp he
  rw [← mulVec_mulVec, h', hγ, mulVec_mulVec]

/-- A Gaussian matrix times a fixed matrix of full column rank has full column rank. -/
theorem ae_isUnit_det_gram_gaussianMatrix_mul {p n r : ℕ} (hr : r ≤ p)
    (A : Matrix (Fin n) (Fin r) ℝ) (hA : IsUnit (Aᵀ * A).det) :
    ∀ᵐ W ∂γ[p, n], IsUnit ((Matrix.of W * A)ᵀ * (Matrix.of W * A)).det := by
  obtain ⟨Q, R, hQ, hR, -, rfl⟩ := exists_orthonormal_factor A hA
  have hmp : MeasurePreserving (fun W : Fin p → Fin n → ℝ => fun i k => (Matrix.of W * Q) i k)
      γ[p, n] γ[p, r] :=
    ⟨Matrix.measurable_array_mul_const Q, map_gaussianMatrix_mul_orthonormal Q hQ⟩
  filter_upwards [hmp.quasiMeasurePreserving.ae (ae_isUnit_det_gram_gaussianMatrix r p hr)]
    with W hW
  have he : Matrix.of W * (Q * R) = (Matrix.of fun i k => (Matrix.of W * Q) i k) * R :=
    (Matrix.mul_assoc _ _ _).symm
  rw [he, transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (Matrix.of _)ᵀ]
  rw [det_mul, det_mul, det_transpose]
  exact hR.mul (hW.mul hR)

private lemma matrixProduct_succ (n : ℕ → ℕ) (L : ℕ)
    (Y : ∀ ℓ : Fin (L + 1), Fin (n (ℓ + 1)) → Fin (n ℓ) → ℝ) :
    matrixProduct n (L + 1) Y = (√(n (L + 1)))⁻¹ •
      (Matrix.of (show Fin (n (L + 1)) → Fin (n L) → ℝ from Y (Fin.last L)) *
        matrixProduct n L fun ℓ => Y ℓ.castSucc) := by
  simp only [matrixProduct]

/-- **A product of Gaussian layers whose input width is the narrowest has full column rank.** -/
theorem ae_isUnit_det_gram_matrixProduct (n : ℕ → ℕ) : ∀ L : ℕ, (∀ j ≤ L, n 0 ≤ n j) →
    ∀ᵐ Y ∂Γ[n, L], IsUnit ((matrixProduct n L Y)ᵀ * matrixProduct n L Y).det
  | 0, _ => .of_forall fun Y => by simp [matrixProduct]
  | L + 1, hn => by
    set c := (√(n (L + 1)))⁻¹ with hc
    set M := fun p : (Fin (n (L + 1)) → Fin (n L) → ℝ) ×
        (∀ ℓ : Fin L, Fin (n (ℓ + 1)) → Fin (n ℓ) → ℝ) =>
      c • (Matrix.of p.1 * matrixProduct n L p.2) with hM
    have hMm : Measurable M := by
      have h : Measurable fun p : (Fin (n (L + 1)) → Fin (n L) → ℝ) ×
          (∀ ℓ : Fin L, Fin (n (ℓ + 1)) → Fin (n ℓ) → ℝ) =>
          Matrix.of p.1 * matrixProduct n L p.2 :=
        measurable_fst.matrix_of.matrix_mul ((measurable_matrixProduct n L).comp measurable_snd)
      exact Measurable.of_eval_matrix _ fun i j => (h.eval_matrix (i := i) (j := j)).const_mul c
    have hmeas : MeasurableSet {p | IsUnit ((M p)ᵀ * M p).det} := by
      simp only [isUnit_iff_ne_zero]
      exact ((measurableSet_singleton (0 : ℝ)).preimage
        (hMm.matrix_transpose.matrix_mul hMm).matrix_det).compl
    have h : ∀ᵐ p ∂(γ[n (L + 1), n L].prod Γ[n, L]), IsUnit ((M p)ᵀ * M p).det := by
      refine (Measure.ae_prod_iff_ae_ae hmeas).2 ((Measure.ae_ae_comm hmeas).2 ?_)
      filter_upwards [ae_isUnit_det_gram_matrixProduct n L fun j hj => hn j (hj.trans L.le_succ)]
        with Y hY
      filter_upwards [ae_isUnit_det_gram_gaussianMatrix_mul (hn (L + 1) le_rfl) _ hY] with W hW
      simp only [hM, transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, det_smul]
      refine IsUnit.mul ?_ hW
      rcases Nat.eq_zero_or_pos (n 0) with h0 | h0
      · simp [h0]
      have hpos : (0 : ℝ) < n (L + 1) := by exact_mod_cast h0.trans_le (hn (L + 1) le_rfl)
      exact (isUnit_iff_ne_zero.2 (by positivity)).pow _
    filter_upwards [(measurePreserving_split_last n L).quasiMeasurePreserving.ae h] with Y hY
    rw [matrixProduct_succ]
    exact hY

/-- A Gaussian layer, transposed and applied to an orthonormal frame, is a Gaussian matrix. -/
theorem measurePreserving_transpose_mul {a b r : ℕ} (Q : Matrix (Fin a) (Fin r) ℝ)
    (hQ : Qᵀ * Q = 1) :
    MeasurePreserving (fun W : Fin a → Fin b → ℝ => fun i k => ((Matrix.of W)ᵀ * Q) i k)
      γ[a, b] γ[b, r] := by
  have h1 : MeasurePreserving (fun W : Fin a → Fin b → ℝ => fun i j => W j i) γ[a, b] γ[b, a] :=
    ⟨by fun_prop, map_gaussianMatrix_transpose (Fin a) (Fin b)⟩
  have h2 : MeasurePreserving (fun W : Fin b → Fin a → ℝ => fun i k => (Matrix.of W * Q) i k)
      γ[b, a] γ[b, r] :=
    ⟨Matrix.measurable_array_mul_const Q, map_gaussianMatrix_mul_orthonormal Q hQ⟩
  exact h2.comp h1

/-- **Peeling one Gaussian layer** off a product `B W C M`, for a function `φ` of the column space:
the layer `W` is replaced by a Gaussian matrix `H` acting on the frame, `φ ((B W C M)ᵀ V)` having
the law of `φ (Mᵀ Cᵀ H)`. Here `M` is any random matrix independent of `W`. -/
theorem lintegral_gaussianLayer_transpose_mul {a b k r : ℕ}
    {φ : Matrix (Fin k) (Fin r) ℝ → ℝ≥0∞}
    (hφm : Measurable fun G : Fin k → Fin r → ℝ => φ (Matrix.of G))
    (hφ : ∀ Q (M : Matrix (Fin r) (Fin r) ℝ), IsUnit M.det → φ (Q * M) = φ Q)
    {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) [SFinite ν] {M : Ω → Matrix (Fin b) (Fin k) ℝ}
    (hM : Measurable M) (B : Matrix (Fin a) (Fin a) ℝ) (C : Matrix (Fin b) (Fin b) ℝ) {c : ℝ}
    (hc : c ^ r ≠ 0) (V : Matrix (Fin a) (Fin r) ℝ) (hV : IsUnit ((Bᵀ * V)ᵀ * (Bᵀ * V)).det) :
    ∫⁻ p, φ ((c • (B * Matrix.of p.1 * C * M p.2))ᵀ * V) ∂γ[a, b].prod ν =
      ∫⁻ H, ∫⁻ y, φ ((M y)ᵀ * (Cᵀ * Matrix.of H)) ∂ν ∂γ[b, r] := by
  obtain ⟨Q, R, hQ, hR, -, hQR⟩ := exists_orthonormal_factor (Bᵀ * V) hV
  have hcR : IsUnit (c • R).det := by
    rw [det_smul, Fintype.card_fin]
    exact (isUnit_iff_ne_zero.2 hc).mul hR
  set F := fun p : (Fin b → Fin r → ℝ) × Ω => φ ((M p.2)ᵀ * (Cᵀ * Matrix.of p.1)) with hFdef
  have hF : Measurable F := hφm.comp ((hM.comp measurable_snd).matrix_transpose.matrix_mul
    (measurable_const.matrix_mul measurable_fst.matrix_of))
  have hmp := (measurePreserving_transpose_mul (b := b) Q hQ).prod (.id ν)
  have hkey (p : (Fin a → Fin b → ℝ) × Ω) :
      φ ((c • (B * Matrix.of p.1 * C * M p.2))ᵀ * V) =
        F (Prod.map (fun W i k => ((Matrix.of W)ᵀ * Q) i k) id p) := by
    refine Eq.trans ?_ (hφ _ _ hcR)
    congr 1
    have he : (Matrix.of fun i k => ((Matrix.of p.1)ᵀ * Q) i k) = (Matrix.of p.1)ᵀ * Q := rfl
    have hV' : (c • (B * Matrix.of p.1 * C * M p.2))ᵀ * V =
        c • ((M p.2)ᵀ * Cᵀ * (Matrix.of p.1)ᵀ * (Bᵀ * V)) := by
      simp only [transpose_smul, transpose_mul, Matrix.smul_mul, Matrix.mul_assoc]
    rw [hV', hQR]
    simp only [Prod.map_fst, Prod.map_snd, id_eq, he, Matrix.mul_smul, Matrix.mul_assoc]
  have h := hmp.lintegral_comp hF
  simp only [← hkey] at h
  rw [h, lintegral_prod _ hF.aemeasurable]

/-- A power of the layer normalisation does not vanish when the width is at least `r`. -/
theorem inv_sqrt_pow_ne_zero {r w : ℕ} (h : r ≤ w) : ((√(w : ℝ))⁻¹) ^ r ≠ 0 := by
  rcases Nat.eq_zero_or_pos r with h0 | h0
  · simp [h0]
  have hpos : (0 : ℝ) < w := by exact_mod_cast h0.trans_le h
  positivity

/-- Peeling the last layer off `(W_{L+1} ⋯ W₁)ᵀ V`. -/
private lemma lintegral_transpose_matrixProduct_succ (n : ℕ → ℕ) (L : ℕ) {r : ℕ}
    (hr : r ≤ n (L + 1)) {φ : Matrix (Fin (n 0)) (Fin r) ℝ → ℝ≥0∞}
    (hφm : Measurable fun G : Fin (n 0) → Fin r → ℝ => φ (Matrix.of G))
    (hφ : ∀ Q (M : Matrix (Fin r) (Fin r) ℝ), IsUnit M.det → φ (Q * M) = φ Q)
    (V : Matrix (Fin (n (L + 1))) (Fin r) ℝ) (hV : IsUnit (Vᵀ * V).det) :
    ∫⁻ Y, φ ((matrixProduct n (L + 1) Y)ᵀ * V) ∂Γ[n, L + 1] =
      ∫⁻ H, ∫⁻ Y, φ ((matrixProduct n L Y)ᵀ * Matrix.of H) ∂Γ[n, L] ∂γ[n L, r] := by
  have h := lintegral_gaussianLayer_transpose_mul (a := n (L + 1)) hφm hφ Γ[n, L]
    (measurable_matrixProduct n L) 1 1 (inv_sqrt_pow_ne_zero hr) V
    (by simpa only [transpose_one, Matrix.one_mul] using hV)
  simp only [Matrix.one_mul, Matrix.mul_one, transpose_one] at h
  have hmeas : Measurable fun p : (Fin (n (L + 1)) → Fin (n L) → ℝ) ×
      (∀ ℓ : Fin L, Fin (n (ℓ + 1)) → Fin (n ℓ) → ℝ) =>
      φ (((√(n (L + 1)))⁻¹ • (Matrix.of p.1 * matrixProduct n L p.2))ᵀ * V) := by
    have hp : Measurable fun p : (Fin (n (L + 1)) → Fin (n L) → ℝ) ×
        (∀ ℓ : Fin L, Fin (n (ℓ + 1)) → Fin (n ℓ) → ℝ) =>
        Matrix.of p.1 * matrixProduct n L p.2 :=
      measurable_fst.matrix_of.matrix_mul ((measurable_matrixProduct n L).comp measurable_snd)
    have hs : Measurable fun p : (Fin (n (L + 1)) → Fin (n L) → ℝ) ×
        (∀ ℓ : Fin L, Fin (n (ℓ + 1)) → Fin (n ℓ) → ℝ) =>
        (√(n (L + 1)))⁻¹ • (Matrix.of p.1 * matrixProduct n L p.2) :=
      Measurable.of_eval_matrix _ fun i j => (hp.eval_matrix (i := i) (j := j)).const_mul _
    exact hφm.comp (hs.matrix_transpose.matrix_mul measurable_const)
  refine Eq.trans (lintegral_congr fun Y => ?_)
    (((measurePreserving_split_last n L).lintegral_comp hmeas).trans h)
  rw [matrixProduct_succ]

/-- **The column space of a product of Gaussian layers** has the law of the column space of one
Gaussian matrix: for a function `φ` of the column space and `V` of full column rank `r`, with all
widths at least `r`, `E φ((W_L ⋯ W₁)ᵀ V) = E φ(G)` with `G` an `n₀ × r` Gaussian matrix. -/
theorem lintegral_transpose_matrixProduct (n : ℕ → ℕ) {r : ℕ}
    {φ : Matrix (Fin (n 0)) (Fin r) ℝ → ℝ≥0∞}
    (hφm : Measurable fun G : Fin (n 0) → Fin r → ℝ => φ (Matrix.of G))
    (hφ : ∀ Q (M : Matrix (Fin r) (Fin r) ℝ), IsUnit M.det → φ (Q * M) = φ Q) :
    ∀ L : ℕ, (∀ j ≤ L, r ≤ n j) → (L = 0 → r = n 0) →
      ∀ V : Matrix (Fin (n L)) (Fin r) ℝ, IsUnit (Vᵀ * V).det →
        ∫⁻ Y, φ ((matrixProduct n L Y)ᵀ * V) ∂Γ[n, L] = ∫⁻ G, φ (Matrix.of G) ∂γ[n 0, r]
  | 0, _, h0, V, hV => by
    obtain rfl := h0 rfl
    have hinv : ∀ M : Matrix (Fin (n 0)) (Fin (n 0)) ℝ, IsUnit M.det → φ M = φ 1 := fun M hM => by
      simpa only [Matrix.one_mul] using hφ 1 M hM
    have hVd : IsUnit V.det := by
      rw [det_mul, det_transpose] at hV
      exact isUnit_of_mul_isUnit_left hV
    have hae : ∀ᵐ G ∂γ[n 0, n 0], φ (Matrix.of G) = φ 1 := by
      filter_upwards [ae_isUnit_det_gram_gaussianMatrix (n 0) (n 0) le_rfl] with G hG
      rw [det_mul, det_transpose] at hG
      exact hinv _ (isUnit_of_mul_isUnit_left hG)
    have he (Y : ∀ ℓ : Fin 0, Fin (n (ℓ + 1)) → Fin (n ℓ) → ℝ) :
        (matrixProduct n 0 Y)ᵀ * V = V := by
      rw [matrixProduct, transpose_one, Matrix.one_mul]
    simp only [he, hinv V hVd, lintegral_congr_ae hae, lintegral_const, measure_univ]
  | L + 1, hn, _, V, hV => by
    rw [lintegral_transpose_matrixProduct_succ n L (hn _ le_rfl) hφm hφ V hV]
    rcases Nat.eq_zero_or_pos L with rfl | hL
    · simp only [matrixProduct, transpose_one, Matrix.one_mul, lintegral_const, measure_univ,
        mul_one]
    have hae : ∀ᵐ H ∂γ[n L, r], ∫⁻ Y, φ ((matrixProduct n L Y)ᵀ * Matrix.of H) ∂Γ[n, L] =
        ∫⁻ G, φ (Matrix.of G) ∂γ[n 0, r] := by
      filter_upwards [ae_isUnit_det_gram_gaussianMatrix r (n L) (hn L L.le_succ)] with H hH
      exact lintegral_transpose_matrixProduct n hφm hφ L (fun j hj => hn j (hj.trans L.le_succ))
        (fun h => absurd h hL.ne') _ hH
    rw [lintegral_congr_ae hae, lintegral_const, measure_univ, mul_one]

/-- Least squares on features `X S` depends on `S` only through its column space. -/
theorem conditionalRisk_mul_of_isUnit_det {m n n₀ : ℕ} (σ_sq : ℝ) (θ : Fin n₀ → ℝ)
    (X : Matrix (Fin m) (Fin n₀) ℝ) (S : Matrix (Fin n₀) (Fin n) ℝ) (h : n ≤ min m n₀)
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : IsUnit M.det) :
    conditionalRisk σ_sq θ X (S * M) = conditionalRisk σ_sq θ X S := by
  have he : minNormOperator X (S * M) = minNormOperator X S := by
    rw [minNormOperator_of_feature h, minNormOperator_of_feature h]
    exact operator_eq_orthonormal_frame X S M hM
  simp only [conditionalRisk, he]

/-- **A product of Gaussian layers whose output width is the narrowest has full row rank.** -/
theorem ae_isUnit_det_gram_transpose_matrixProduct (n : ℕ → ℕ) (L : ℕ) (hn : ∀ j ≤ L, n L ≤ n j) :
    ∀ᵐ Y ∂Γ[n, L], IsUnit ((matrixProduct n L Y)ᵀᵀ * (matrixProduct n L Y)ᵀ).det := by
  classical
  set φ : Matrix (Fin (n 0)) (Fin (n L)) ℝ → ℝ≥0∞ :=
    fun G => if IsUnit (Gᵀ * G).det then 0 else 1 with hφdef
  have hset : MeasurableSet {G : Fin (n 0) → Fin (n L) → ℝ |
      IsUnit ((Matrix.of G)ᵀ * Matrix.of G).det} := by
    have hG : Measurable fun G : Fin (n 0) → Fin (n L) → ℝ => Matrix.of G :=
      measurable_id.matrix_of
    simp only [isUnit_iff_ne_zero]
    exact ((measurableSet_singleton (0 : ℝ)).preimage
      (hG.matrix_transpose.matrix_mul hG).matrix_det).compl
  have hφm : Measurable fun G : Fin (n 0) → Fin (n L) → ℝ => φ (Matrix.of G) :=
    Measurable.ite hset measurable_const measurable_const
  have hφ : ∀ Q (M : Matrix (Fin (n L)) (Fin (n L)) ℝ), IsUnit M.det → φ (Q * M) = φ Q := by
    intro Q M hM
    have h : IsUnit ((Q * M)ᵀ * (Q * M)).det ↔ IsUnit (Qᵀ * Q).det := by
      rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Qᵀ, det_mul]
      rw [det_mul, det_transpose, IsUnit.mul_iff, IsUnit.mul_iff]
      exact ⟨fun h => h.2.1, fun h => ⟨hM, h, hM⟩⟩
    simp only [hφdef, h]
  have hrank : ∀ᵐ G ∂γ[n 0, n L], φ (Matrix.of G) = 0 := by
    filter_upwards [ae_isUnit_det_gram_gaussianMatrix (n L) (n 0) (hn 0 (Nat.zero_le _))]
      with G hG
    simp only [hφdef, hG, ↓reduceIte]
  have h := lintegral_transpose_matrixProduct n hφm hφ L hn (fun h => by rw [h]) 1 (by simp)
  simp only [Matrix.mul_one, lintegral_congr_ae hrank, lintegral_zero] at h
  have hm : Measurable fun Y => φ (matrixProduct n L Y)ᵀ :=
    hφm.comp (measurable_matrixProduct n L).matrix_transpose
  filter_upwards [(lintegral_eq_zero_iff hm).1 h] with Y hY
  by_contra hc
  rw [transpose_transpose] at hc
  simp only [hφdef, transpose_transpose] at hY
  exact hc (isUnit_iff_ne_zero.2 (by simpa using hY))

/-- **The deep network's least squares predictor** is, almost surely, that of the features `X A`,
where `A` collects the layers up to the narrowest one: with `n l` the smallest width, every least
squares solution `β` on the features `X A B` gives `A B β = M y` with `M = minNormOperator X A`. -/
theorem ae_mulVec_eq_of_isMinOn_deep (n : ℕ → ℕ) (l u m : ℕ) (hlow : ∀ j ≤ l, n l ≤ n j)
    (hup : ∀ j ≤ u, n l ≤ n (l + j)) (hm : n l ≤ m) :
    ∀ᵐ x ∂γ[m, n 0].prod (Γ[n, l].prod Γ[fun j => n (l + j), u]),
      ∀ (y : EuclideanSpace ℝ (Fin m)) (β : EuclideanSpace ℝ (Fin (n (l + u)))),
        IsMinOn (LinearRegression.leastSquaresLoss (Matrix.of x.1 *
          ((matrixProduct n l x.2.1)ᵀ * (matrixProduct (fun j => n (l + j)) u x.2.2)ᵀ)) y)
          Set.univ β →
        ((matrixProduct n l x.2.1)ᵀ * (matrixProduct (fun j => n (l + j)) u x.2.2)ᵀ) *ᵥ β.ofLp =
          minNormOperator (Matrix.of x.1) (matrixProduct n l x.2.1)ᵀ *ᵥ y.ofLp := by
  have hA := Measure.quasiMeasurePreserving_fst.comp
    (Measure.quasiMeasurePreserving_snd (μ := γ[m, n 0])
      (ν := Γ[n, l].prod Γ[fun j => n (l + j), u]))
  have hB := Measure.quasiMeasurePreserving_snd.comp
    (Measure.quasiMeasurePreserving_snd (μ := γ[m, n 0])
      (ν := Γ[n, l].prod Γ[fun j => n (l + j), u]))
  have hXA : ∀ᵐ x ∂γ[m, n 0].prod (Γ[n, l].prod Γ[fun j => n (l + j), u]),
      IsUnit ((Matrix.of x.1 * (matrixProduct n l x.2.1)ᵀ)ᵀ *
        (Matrix.of x.1 * (matrixProduct n l x.2.1)ᵀ)).det := by
    have h : ∀ᵐ p ∂γ[m, n 0].prod Γ[n, l],
        IsUnit ((Matrix.of p.1 * (matrixProduct n l p.2)ᵀ)ᵀ *
          (Matrix.of p.1 * (matrixProduct n l p.2)ᵀ)).det := by
      have hM : Measurable fun p : (Fin m → Fin (n 0) → ℝ) ×
          (∀ ℓ : Fin l, Fin (n (ℓ + 1)) → Fin (n ℓ) → ℝ) =>
          Matrix.of p.1 * (matrixProduct n l p.2)ᵀ :=
        measurable_fst.matrix_of.matrix_mul
          ((measurable_matrixProduct n l).comp measurable_snd).matrix_transpose
      have hmeas : MeasurableSet {p : (Fin m → Fin (n 0) → ℝ) ×
          (∀ ℓ : Fin l, Fin (n (ℓ + 1)) → Fin (n ℓ) → ℝ) |
          IsUnit ((Matrix.of p.1 * (matrixProduct n l p.2)ᵀ)ᵀ *
            (Matrix.of p.1 * (matrixProduct n l p.2)ᵀ)).det} := by
        simp only [isUnit_iff_ne_zero]
        exact ((measurableSet_singleton (0 : ℝ)).preimage
          (hM.matrix_transpose.matrix_mul hM).matrix_det).compl
      refine (Measure.ae_prod_iff_ae_ae hmeas).2 ((Measure.ae_ae_comm hmeas).2 ?_)
      filter_upwards [ae_isUnit_det_gram_transpose_matrixProduct n l hlow] with Y hY
      exact ae_isUnit_det_gram_gaussianMatrix_mul hm _ hY
    exact ((MeasurePreserving.id _).prod measurePreserving_fst).quasiMeasurePreserving.ae h
  filter_upwards [hXA, hA.ae (ae_isUnit_det_gram_transpose_matrixProduct n l hlow),
    hB.ae (ae_isUnit_det_gram_matrixProduct (fun j => n (l + j)) u hup)] with x hXAx _ hBx y β hβ
  rw [minNormOperator_of_feature (le_min hm (hlow 0 (Nat.zero_le _)))]
  exact mulVec_eq_of_isMinOn_leastSquaresLoss_mul _ _ _ (by rwa [transpose_transpose]) hXAx y hβ

/-- **The least squares predictor of one deep network.** In a network of `l + u` Gaussian layers
whose narrowest width is at layer `l`, almost surely every least squares solution `β` on the
features of the whole network gives the predictor of the features of its first `l` layers. -/
theorem ae_mulVec_eq_of_isMinOn_network (n : ℕ → ℕ) (l u m : ℕ) (hlow : ∀ j ≤ l, n l ≤ n j)
    (hup : ∀ j ≤ u, n l ≤ n (l + j)) (hm : n l ≤ m) :
    ∀ᵐ x ∂γ[m, n 0].prod Γ[n, l + u],
      ∀ (y : EuclideanSpace ℝ (Fin m)) (β : EuclideanSpace ℝ (Fin (n (l + u)))),
        IsMinOn (LinearRegression.leastSquaresLoss
          (Matrix.of x.1 * (matrixProduct n (l + u) x.2)ᵀ) y) Set.univ β →
        (matrixProduct n (l + u) x.2)ᵀ *ᵥ β.ofLp =
          minNormOperator (Matrix.of x.1)
            (matrixProduct n l fun ℓ => x.2 (Fin.castAdd u ℓ))ᵀ *ᵥ y.ofLp := by
  obtain ⟨g, hg, hprod, hfst⟩ := exists_measurePreserving_join_matrixProduct n l u
  have h := ((MeasurePreserving.id γ[m, n 0]).prod (hg.symm g)).quasiMeasurePreserving.ae
    (ae_mulVec_eq_of_isMinOn_deep n l u m hlow hup hm)
  refine h.mono fun x hx y β hβ => ?_
  simp only [Prod.map_fst, Prod.map_snd, id_eq] at hx
  rw [← g.apply_symm_apply x.2, hprod, transpose_mul] at hβ ⊢
  rw [g.apply_symm_apply, ← hfst]
  exact hx y β hβ

/-- The conditional risk in the feature regime is measurable in the data and the features. -/
lemma measurable_conditionalRisk_of_feature {m n n₀ : ℕ} (σ_sq : ℝ) (h : n ≤ min m n₀)
    {Z : Type*} [MeasurableSpace Z] {θ : Z → Fin n₀ → ℝ} {X : Z → Matrix (Fin m) (Fin n₀) ℝ}
    {S : Z → Matrix (Fin n₀) (Fin n) ℝ} (hθ : Measurable θ) (hX : Measurable X)
    (hS : Measurable S) : Measurable fun z => conditionalRisk σ_sq (θ z) (X z) (S z) := by
  have hZ := hX.matrix_mul hS
  have hM : Measurable fun z => minNormOperator (X z) (S z) := by
    simp only [minNormOperator_of_feature h]
    exact hS.matrix_mul ((TauCeti.measurable_matrix_inv.comp
      (hZ.matrix_transpose.matrix_mul hZ)).matrix_mul hZ.matrix_transpose)
  have hb : Measurable fun z => (minNormOperator (X z) (S z) * X z - 1) *ᵥ θ z := by
    have h1 : Measurable fun z => minNormOperator (X z) (S z) * X z - 1 :=
      Measurable.of_eval_matrix _ fun i j =>
        ((hM.matrix_mul hX).eval_matrix (i := i) (j := j)).sub_const _
    exact h1.matrix_mulVec hθ
  simp only [conditionalRisk_def, dotProduct]
  refine (Finset.measurable_sum _ fun i _ => ?_).add
    ((hM.matrix_transpose.matrix_mul hM).matrix_trace.const_mul σ_sq)
  exact ((measurable_pi_apply i).comp hb).mul ((measurable_pi_apply i).comp hb)

/-- Replacing a product of layers by one Gaussian matrix does not change the law of the risk. -/
theorem measure_deepFeatureRisk_eq {m : ℕ} (n : ℕ → ℕ) (l : ℕ) (hlow : ∀ j ≤ l, n l ≤ n j)
    (hm : n l ≤ m) (σ_sq : ℝ) (θ : Fin (n 0) → ℝ) {s : Set ℝ} (hs : MeasurableSet s) :
    (γ[m, n 0].prod Γ[n, l])
        {x | conditionalRisk σ_sq θ (Matrix.of x.1) (matrixProduct n l x.2)ᵀ ∈ s} =
      (γ[m, n 0].prod γ[n 0, n l])
        {x | conditionalRisk σ_sq θ (Matrix.of x.1) (Matrix.of x.2) ∈ s} := by
  have h : n l ≤ min m (n 0) := le_min hm (hlow 0 (Nat.zero_le _))
  have h1 := hs.preimage (measurable_conditionalRisk_of_feature σ_sq h (measurable_const (a := θ))
    (measurable_fst.matrix_of (m := Fin m) (n := Fin (n 0)))
    ((measurable_matrixProduct n l).comp measurable_snd).matrix_transpose)
  have h2 := hs.preimage (measurable_conditionalRisk_of_feature σ_sq h (measurable_const (a := θ))
    (measurable_fst.matrix_of (m := Fin m) (n := Fin (n 0)))
    (measurable_snd.matrix_of (m := Fin (n 0)) (n := Fin (n l))))
  refine (Measure.prod_apply h1).trans (Eq.trans ?_ (Measure.prod_apply h2).symm)
  refine lintegral_congr fun X => ?_
  set φ : Matrix (Fin (n 0)) (Fin (n l)) ℝ → ℝ≥0∞ :=
    fun G => s.indicator 1 (conditionalRisk σ_sq θ (Matrix.of X) G) with hφdef
  have hr : Measurable fun G : Fin (n 0) → Fin (n l) → ℝ =>
      conditionalRisk σ_sq θ (Matrix.of X) (Matrix.of G) :=
    measurable_conditionalRisk_of_feature σ_sq h (measurable_const (a := θ)) measurable_const
      measurable_id.matrix_of
  have hφm : Measurable fun G : Fin (n 0) → Fin (n l) → ℝ => φ (Matrix.of G) :=
    (measurable_one.indicator hs).comp hr
  have hφ : ∀ Q (M : Matrix (Fin (n l)) (Fin (n l)) ℝ), IsUnit M.det → φ (Q * M) = φ Q :=
    fun Q M hM => by simp only [hφdef, conditionalRisk_mul_of_isUnit_det σ_sq θ _ _ h hM]
  have hkey := lintegral_transpose_matrixProduct n hφm hφ l hlow (fun h0 => by rw [h0]) 1
    (by simp)
  simp only [Matrix.mul_one] at hkey
  have hA : Measurable fun Y => (matrixProduct n l Y)ᵀ :=
    (measurable_matrixProduct n l).matrix_transpose
  rw [← lintegral_indicator_one (h1.preimage measurable_prodMk_left),
    ← lintegral_indicator_one (h2.preimage measurable_prodMk_left)]
  exact hkey

/-- **The learning curve of a deep linear random-feature model, at every depth.** Let `n k` be the
widths and `l k` the index of the narrowest layer below the output (`l k = 0` when the input is the
narrowest). If `n k (l k) → ∞`, `n k (l k) / m k → δ < 1` and `n k 0 / m k → γ`, the risk of the
least squares predictor (`ae_mulVec_eq_of_isMinOn_deep`) converges in probability to
`(γ - δ) / (γ (1 - δ)) r + σ² δ / (1 - δ)`, the two cases `α_min < 1` of J. Zavatone-Veth, PhD
thesis (2024), (12.25). -/
theorem tendsto_measure_deepFeatureRisk_deviation {n : ℕ → ℕ → ℕ} {l mm : ℕ → ℕ} {δ γ r : ℝ}
    (σ_sq : ℝ) (hδ1 : δ < 1) (hγ0 : 0 < γ)
    (hlow : ∀ᶠ k in atTop, ∀ j ≤ l k, n k (l k) ≤ n k j)
    (hpos : ∀ᶠ k in atTop, 0 < n k (l k)) (hm : ∀ᶠ k in atTop, n k (l k) ≤ mm k)
    (htop : Tendsto (fun k => n k (l k)) atTop atTop)
    (hδ : Tendsto (fun k => (n k (l k) : ℝ) / (mm k : ℝ)) atTop (𝓝 δ))
    (hγ : Tendsto (fun k => (n k 0 : ℝ) / (mm k : ℝ)) atTop (𝓝 γ))
    (θ : ∀ k, Fin (n k 0) → ℝ) (hθ : Tendsto (fun k => θ k ⬝ᵥ θ k) atTop (𝓝 r)) {ε : ℝ}
    (hε : 0 < ε) :
    Tendsto (fun k =>
      ((Measure.pi fun _ : Fin (mm k) => Measure.pi fun _ : Fin (n k 0) => gaussianReal 0 1).prod
        Γ[n k, l k])
        {x | ε ≤ |conditionalRisk σ_sq (θ k) (Matrix.of x.1) (matrixProduct (n k) (l k) x.2)ᵀ -
          ((γ - δ) / (γ * (1 - δ)) * r + σ_sq * (δ / (1 - δ)))|}) atTop (𝓝 0) := by
  have h := tendsto_measure_featureRisk_deviation (mm := mm) (nn := fun k => n k (l k))
    (n0 := fun k => n k 0) σ_sq hδ1 hγ0 hpos hm
    (hlow.mono fun k hk => hk 0 (Nat.zero_le _)) htop hδ hγ θ hθ hε
  refine h.congr' ?_
  filter_upwards [hlow, hm] with k hk hkm
  have hs : MeasurableSet {t : ℝ | ε ≤ |t - ((γ - δ) / (γ * (1 - δ)) * r +
      σ_sq * (δ / (1 - δ)))|} :=
    measurableSet_le measurable_const
      (continuous_id.sub continuous_const).abs.measurable
  exact (measure_deepFeatureRisk_eq (n k) (l k) hk hkm σ_sq (θ k) hs).symm

end LinearRegression.DoubleDescent
