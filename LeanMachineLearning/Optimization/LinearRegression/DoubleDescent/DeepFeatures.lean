/-
Copyright (c) 2026 Anh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anh Nguyen
-/
module

public import LeanMachineLearning.ForMathlib.Probability.RandomMatrix.GaussianProduct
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
* `LinearRegression.DoubleDescent.tendsto_measure_deepFeatureRisk_deviation`: the risk limit.
* `LinearRegression.DoubleDescent.risk_structured_eq`: with more samples than dimensions, the risk
  for structured data covariance and arbitrary full rank features is `σ² tr (Zᵀ Z)⁻¹`.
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

private lemma measurable_matrixProduct (n : ℕ → ℕ) (L : ℕ) : Measurable (matrixProduct n L) :=
  Measurable.of_eval_matrix _ fun i j =>
    ((continuous_matrixProduct n L).matrix_elem i j).measurable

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
private lemma measurePreserving_transpose_mul {a b r : ℕ} (Q : Matrix (Fin a) (Fin r) ℝ)
    (hQ : Qᵀ * Q = 1) :
    MeasurePreserving (fun W : Fin a → Fin b → ℝ => fun i k => ((Matrix.of W)ᵀ * Q) i k)
      γ[a, b] γ[b, r] := by
  have h1 : MeasurePreserving (fun W : Fin a → Fin b → ℝ => fun i j => W j i) γ[a, b] γ[b, a] :=
    ⟨by fun_prop, map_gaussianMatrix_transpose (Fin a) (Fin b)⟩
  have h2 : MeasurePreserving (fun W : Fin b → Fin a → ℝ => fun i k => (Matrix.of W * Q) i k)
      γ[b, a] γ[b, r] :=
    ⟨Matrix.measurable_array_mul_const Q, map_gaussianMatrix_mul_orthonormal Q hQ⟩
  exact h2.comp h1

/-- Peeling one layer off `(W_{L+1} ⋯ W₁)ᵀ V` for a function of the column space. -/
private lemma lintegral_transpose_matrixProduct_succ (n : ℕ → ℕ) (L : ℕ) {r : ℕ}
    (hr : r ≤ n (L + 1)) {φ : Matrix (Fin (n 0)) (Fin r) ℝ → ℝ≥0∞}
    (hφm : Measurable fun G : Fin (n 0) → Fin r → ℝ => φ (Matrix.of G))
    (hφ : ∀ Q (M : Matrix (Fin r) (Fin r) ℝ), IsUnit M.det → φ (Q * M) = φ Q)
    (V : Matrix (Fin (n (L + 1))) (Fin r) ℝ) (hV : IsUnit (Vᵀ * V).det) :
    ∫⁻ Y, φ ((matrixProduct n (L + 1) Y)ᵀ * V) ∂Γ[n, L + 1] =
      ∫⁻ H, ∫⁻ Y, φ ((matrixProduct n L Y)ᵀ * Matrix.of H) ∂Γ[n, L] ∂γ[n L, r] := by
  obtain ⟨Q, R, hQ, hR, -, rfl⟩ := exists_orthonormal_factor V hV
  set c := (√(n (L + 1)))⁻¹ with hc
  have hcR : IsUnit (c • R).det := by
    rw [det_smul, Fintype.card_fin]
    refine IsUnit.mul ?_ hR
    rcases Nat.eq_zero_or_pos r with h0 | h0
    · simp [h0]
    have hpos : (0 : ℝ) < n (L + 1) := by exact_mod_cast h0.trans_le hr
    exact (isUnit_iff_ne_zero.2 (by positivity)).pow _
  set F := fun p : (Fin (n L) → Fin r → ℝ) × (∀ ℓ : Fin L, Fin (n (ℓ + 1)) → Fin (n ℓ) → ℝ) =>
    φ ((matrixProduct n L p.2)ᵀ * Matrix.of p.1) with hFdef
  have hF : Measurable F := hφm.comp
    (((measurable_matrixProduct n L).comp measurable_snd).matrix_transpose.matrix_mul
      measurable_fst.matrix_of)
  have hmp := (measurePreserving_transpose_mul (b := n L) Q hQ).prod (.id Γ[n, L])
  have hkey (Y : ∀ ℓ : Fin (L + 1), Fin (n (ℓ + 1)) → Fin (n ℓ) → ℝ) :
      φ ((matrixProduct n (L + 1) Y)ᵀ * (Q * R)) =
        F (Prod.map (fun W i k => ((Matrix.of W)ᵀ * Q) i k) id
          ((show Fin (n (L + 1)) → Fin (n L) → ℝ from Y (Fin.last L)),
            fun ℓ => Y ℓ.castSucc)) := by
    refine Eq.trans ?_ (hφ _ _ hcR)
    congr 1
    have he (W : Fin (n (L + 1)) → Fin (n L) → ℝ) :
        (Matrix.of fun i k => ((Matrix.of W)ᵀ * Q) i k) = (Matrix.of W)ᵀ * Q := rfl
    simp only [Prod.map_apply, id_eq, he, matrixProduct_succ, ← hc, transpose_smul,
      transpose_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]
  have h := (hmp.comp (measurePreserving_split_last n L)).lintegral_comp hF
  simp only [Function.comp_apply, ← hkey] at h
  rw [h, lintegral_prod _ hF.aemeasurable]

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

/-- The conditional risk in the feature regime is measurable in the data and the features. -/
private lemma measurable_conditionalRisk_of_feature {m n n₀ : ℕ} (σ_sq : ℝ) (θ : Fin n₀ → ℝ)
    (h : n ≤ min m n₀) {Z : Type*} [MeasurableSpace Z] {X : Z → Matrix (Fin m) (Fin n₀) ℝ}
    {S : Z → Matrix (Fin n₀) (Fin n) ℝ} (hX : Measurable X) (hS : Measurable S) :
    Measurable fun z => conditionalRisk σ_sq θ (X z) (S z) := by
  have hZ := hX.matrix_mul hS
  have hM : Measurable fun z => minNormOperator (X z) (S z) := by
    simp only [minNormOperator_of_feature h]
    exact hS.matrix_mul ((TauCeti.measurable_matrix_inv.comp
      (hZ.matrix_transpose.matrix_mul hZ)).matrix_mul hZ.matrix_transpose)
  have hb : Measurable fun z => (minNormOperator (X z) (S z) * X z - 1) *ᵥ θ := by
    have h1 : Measurable fun z => minNormOperator (X z) (S z) * X z - 1 :=
      Measurable.of_eval_matrix _ fun i j =>
        ((hM.matrix_mul hX).eval_matrix (i := i) (j := j)).sub_const _
    exact h1.matrix_mulVec measurable_const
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
  have h1 := hs.preimage (measurable_conditionalRisk_of_feature σ_sq θ h
    (measurable_fst.matrix_of (m := Fin m) (n := Fin (n 0)))
    ((measurable_matrixProduct n l).comp measurable_snd).matrix_transpose)
  have h2 := hs.preimage (measurable_conditionalRisk_of_feature σ_sq θ h
    (measurable_fst.matrix_of (m := Fin m) (n := Fin (n 0)))
    (measurable_snd.matrix_of (m := Fin (n 0)) (n := Fin (n l))))
  refine (Measure.prod_apply h1).trans (Eq.trans ?_ (Measure.prod_apply h2).symm)
  refine lintegral_congr fun X => ?_
  set φ : Matrix (Fin (n 0)) (Fin (n l)) ℝ → ℝ≥0∞ :=
    fun G => s.indicator 1 (conditionalRisk σ_sq θ (Matrix.of X) G) with hφdef
  have hr : Measurable fun G : Fin (n 0) → Fin (n l) → ℝ =>
      conditionalRisk σ_sq θ (Matrix.of X) (Matrix.of G) :=
    measurable_conditionalRisk_of_feature σ_sq θ h measurable_const measurable_id.matrix_of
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

/-! ### Structured covariances with more samples than dimensions

Here the features `S` are any matrix of full row rank and the data are `X = Z R`, so the data
covariance is `Rᵀ R`. No Gaussian assumption is needed for the identities. -/

/-- **With more samples than dimensions the features do not matter**, and whitening reduces to
isotropic least squares: for `X = Z R` and `S` of full row rank, every least squares solution `β`
on the features `X S` satisfies `R S β = (Zᵀ Z)⁻¹ Zᵀ y`. -/
theorem mulVec_eq_of_isMinOn_leastSquaresLoss_structured {m n₀ n : Type*} [Fintype m] [Fintype n₀]
    [Fintype n] [DecidableEq n₀] (Z : Matrix m n₀ ℝ) (R : Matrix n₀ n₀ ℝ) (S : Matrix n₀ n ℝ)
    (hZ : IsUnit (Zᵀ * Z).det) (hR : IsUnit R.det) (hS : IsUnit (S * Sᵀ).det)
    (y : EuclideanSpace ℝ m) {β : EuclideanSpace ℝ n}
    (hβ : IsMinOn (LinearRegression.leastSquaresLoss (Z * R * S) y) Set.univ β) :
    R *ᵥ (S *ᵥ β.ofLp) = ((Zᵀ * Z)⁻¹ * Zᵀ) *ᵥ y.ofLp := by
  have hX : IsUnit ((Z * R * (1 : Matrix n₀ n₀ ℝ))ᵀ * (Z * R * (1 : Matrix n₀ n₀ ℝ))).det := by
    simp only [Matrix.mul_one, transpose_mul, Matrix.mul_assoc]
    simp only [← Matrix.mul_assoc Zᵀ, det_mul, det_transpose]
    exact hR.mul (hZ.mul hR)
  have h := mulVec_eq_of_isMinOn_leastSquaresLoss_mul (Z * R) (1 : Matrix n₀ n₀ ℝ) S hS hX y
    (by rwa [Matrix.one_mul])
  have he := operator_eq_orthonormal_frame Z (1 : Matrix n₀ n₀ ℝ) R hR
  simp only [Matrix.one_mul, Matrix.mul_one] at h he
  rw [h, mulVec_mulVec, he]

/-- With the identity as features, the risk is pure variance. -/
theorem conditionalRisk_one {m n₀ : ℕ} (σ_sq : ℝ) (θ : Fin n₀ → ℝ)
    (Z : Matrix (Fin m) (Fin n₀) ℝ) (hm : n₀ ≤ m) (hZ : IsUnit (Zᵀ * Z).det) :
    conditionalRisk σ_sq θ Z (1 : Matrix (Fin n₀) (Fin n₀) ℝ) = σ_sq * ((Zᵀ * Z)⁻¹).trace := by
  have hb : (Zᵀ * Z)⁻¹ * Zᵀ * Z - 1 = 0 := by
    rw [Matrix.mul_assoc, nonsing_inv_mul _ hZ, sub_self]
  rw [conditionalRisk_of_feature σ_sq θ Z (1 : Matrix (Fin n₀) (Fin n₀) ℝ) (le_min hm le_rfl)]
  simp only [Matrix.mul_one, Matrix.one_mul, transpose_one, hb, zero_mulVec, dotProduct_zero,
    zero_add]

/-- **The risk with structured covariances**, third case of (12.23) of J. Zavatone-Veth, PhD thesis
(2024), at finite size: with data `X = Z R`, features of full row rank and centered noise of
covariance `σ² I`, the prediction error `E ‖R (S β - θ)‖²` is `σ² tr (Zᵀ Z)⁻¹`, whatever `θ`, `R`
and `S` are. Its limit for Gaussian `Z` is `tendsto_measure_trace_inv_gram_deviation`. -/
theorem risk_structured_eq {m n₀ n : ℕ} (σ_sq : ℝ) (θ : Fin n₀ → ℝ)
    (Z : Matrix (Fin m) (Fin n₀) ℝ) (R : Matrix (Fin n₀) (Fin n₀) ℝ) (S : Matrix (Fin n₀) (Fin n) ℝ)
    (hm : n₀ ≤ m) (hZ : IsUnit (Zᵀ * Z).det) (hR : IsUnit R.det) (hS : IsUnit (S * Sᵀ).det)
    (P : Measure (Fin m → ℝ)) [IsProbabilityMeasure P]
    (hε : ∀ i, MemLp (fun ε : Fin m → ℝ => ε i) 2 P) (h_mean : ∀ i, ∫ ε, ε i ∂P = 0)
    (h_cov : ∀ i j, ∫ ε, ε i * ε j ∂P = if i = j then σ_sq else 0)
    (β : (Fin m → ℝ) → EuclideanSpace ℝ (Fin n))
    (hβ : ∀ ε, IsMinOn (LinearRegression.leastSquaresLoss (Z * R * S)
      (WithLp.toLp 2 ((Z * R) *ᵥ θ + ε))) Set.univ (β ε)) :
    LinearRegression.risk 1 P (fun ε => WithLp.toLp 2 (R *ᵥ (S *ᵥ (β ε).ofLp)))
      (WithLp.toLp 2 (R *ᵥ θ)) = σ_sq * ((Zᵀ * Z)⁻¹).trace := by
  rw [risk_eq_conditionalRisk σ_sq (WithLp.toLp 2 (R *ᵥ θ)) Z (1 : Matrix (Fin n₀) (Fin n₀) ℝ) P
    hε h_mean h_cov]
  · exact conditionalRisk_one σ_sq _ Z hm hZ
  intro ε
  have hM : minNormOperator Z (1 : Matrix (Fin n₀) (Fin n₀) ℝ) = (Zᵀ * Z)⁻¹ * Zᵀ := by
    rw [minNormOperator_of_feature (le_min hm le_rfl)]
    simp only [Matrix.mul_one, Matrix.one_mul]
  simp only [mulVec_eq_of_isMinOn_leastSquaresLoss_structured Z R S hZ hR hS _ (hβ ε), hM,
    mulVec_mulVec]

end LinearRegression.DoubleDescent
