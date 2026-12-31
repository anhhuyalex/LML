/-
Copyright (c) 2026 Anh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anh Nguyen
-/
module

import LeanMachineLearning.Optimization.LinearRegression.DoubleDescent.BiasProjector
import LeanMachineLearning.Optimization.LinearRegression.DoubleDescent.RandomMatrixFoundations
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.MatrixOps
import LeanMachineLearning.Optimization.LinearRegression.DoubleDescent.GramInverse
public import LeanMachineLearning.Optimization.LinearRegression.DoubleDescent.DeepFeatures
public import LeanMachineLearning.Optimization.LinearRegression.DoubleDescent.FeatureResidual

/-!
# Deep linear random features with structured covariances

The layers are `B_ℓ W_ℓ C_ℓ` with `W_ℓ` standard Gaussian and `B_ℓ`, `C_ℓ` invertible, and the data
are `X = Z R`. Below the sample size, the column space of the weight product depends only on the
input side covariance `C₀`; above it, the features do not matter at all. These are the second and
third cases of the learning curve (12.23) of J. Zavatone-Veth, PhD thesis (Harvard, 2024), which
the thesis derives with the replica method. The second case is proved here when `R C₀ᵀ` is a
multiple of an orthogonal matrix, and in general reduced to the limit of one distance.

## Main results

* `LinearRegression.DoubleDescent.lintegral_transpose_matrixProduct_structured`: the column space of
  a structured product has the law of the column space of `C₀ᵀ G`.
* `LinearRegression.DoubleDescent.tendsto_measure_structuredDeepFeatureRisk_deviation`: the learning
  curve with arbitrary covariances at every layer but the input one.
* `LinearRegression.DoubleDescent.tendsto_measure_structuredDeepFeatureRisk_deviation_of_residual`:
  any spectrum, given the limit of the distance from the teacher to the feature span.
* `LinearRegression.DoubleDescent.risk_structured_eq`: with more samples than dimensions, the risk
  is `σ² tr (Zᵀ Z)⁻¹`.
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

/-- A matrix of full column rank stays so after an invertible change of coordinates. -/
private lemma isUnit_det_gram_mul {a r : ℕ} (C : Matrix (Fin a) (Fin a) ℝ) (hC : IsUnit C.det)
    (H : Matrix (Fin a) (Fin r) ℝ) (hH : IsUnit (Hᵀ * H).det) :
    IsUnit ((C * H)ᵀ * (C * H)).det := by
  rw [isUnit_det_gram_iff_injective] at hH ⊢
  have hCinj : Function.Injective C.mulVec :=
    mulVec_injective_iff_isUnit.2 ((isUnit_iff_isUnit_det C).2 hC)
  have h : (C * H).mulVec = C.mulVec ∘ H.mulVec := funext fun v => (mulVec_mulVec v C H).symm
  rw [h]
  exact hCinj.comp hH

/-- A layer `B W C`, as an array. -/
local notation "⟪" B ", " C ", " Y "⟫" =>
  fun ℓ i j => (B (Fin.val ℓ) * Matrix.of (Y ℓ) * C (Fin.val ℓ)) i j

/-- The layers `B_ℓ Y_ℓ C_ℓ` multiply to a measurable function of the weights `Y`. -/
lemma measurable_structuredLayers (n : ℕ → ℕ) (L : ℕ)
    (B : ∀ ℓ, Matrix (Fin (n (ℓ + 1))) (Fin (n (ℓ + 1))) ℝ)
    (C : ∀ ℓ, Matrix (Fin (n ℓ)) (Fin (n ℓ)) ℝ) :
    Measurable fun Y : (∀ ℓ : Fin L, Fin (n (ℓ + 1)) → Fin (n ℓ) → ℝ) =>
      matrixProduct n L ⟪B, C, Y⟫ := by
  refine (measurable_matrixProduct n L).comp (Measurable.of_eval fun ℓ => ?_)
  have h : Measurable fun Y : (∀ ℓ : Fin L, Fin (n (ℓ + 1)) → Fin (n ℓ) → ℝ) =>
      B ℓ * Matrix.of (Y ℓ) * C ℓ :=
    (measurable_const.matrix_mul (measurable_pi_apply ℓ).matrix_of).matrix_mul measurable_const
  exact Measurable.of_eval fun i => Measurable.of_eval fun j => h.eval_matrix (i := i) (j := j)

/-- Peeling the last structured layer. -/
private lemma lintegral_structured_succ (n : ℕ → ℕ)
    (B : ∀ ℓ, Matrix (Fin (n (ℓ + 1))) (Fin (n (ℓ + 1))) ℝ)
    (C : ∀ ℓ, Matrix (Fin (n ℓ)) (Fin (n ℓ)) ℝ) (hB : ∀ ℓ, IsUnit (B ℓ).det) (L : ℕ) {r : ℕ}
    (hr : r ≤ n (L + 1)) {φ : Matrix (Fin (n 0)) (Fin r) ℝ → ℝ≥0∞}
    (hφm : Measurable fun G : Fin (n 0) → Fin r → ℝ => φ (Matrix.of G))
    (hφ : ∀ Q (M : Matrix (Fin r) (Fin r) ℝ), IsUnit M.det → φ (Q * M) = φ Q)
    (V : Matrix (Fin (n (L + 1))) (Fin r) ℝ) (hV : IsUnit (Vᵀ * V).det) :
    ∫⁻ Y, φ ((matrixProduct n (L + 1) ⟪B, C, Y⟫)ᵀ * V) ∂Γ[n, L + 1] =
      ∫⁻ H, ∫⁻ Y, φ ((matrixProduct n L ⟪B, C, Y⟫)ᵀ * ((C L)ᵀ * Matrix.of H)) ∂Γ[n, L]
        ∂γ[n L, r] := by
  have h := lintegral_gaussianLayer_transpose_mul (a := n (L + 1)) hφm hφ Γ[n, L]
    (measurable_structuredLayers n L B C) (B L) (C L) (inv_sqrt_pow_ne_zero hr) V
    (isUnit_det_gram_mul _ (by simpa only [det_transpose] using hB L) V hV)
  set F := fun p : (Fin (n (L + 1)) → Fin (n L) → ℝ) ×
      (∀ ℓ : Fin L, Fin (n (ℓ + 1)) → Fin (n ℓ) → ℝ) =>
    φ (((√(n (L + 1)))⁻¹ • (B L * Matrix.of p.1 * C L * matrixProduct n L ⟪B, C, p.2⟫))ᵀ * V)
    with hFdef
  have hmeas : Measurable F := by
    have hp : Measurable fun p : (Fin (n (L + 1)) → Fin (n L) → ℝ) ×
        (∀ ℓ : Fin L, Fin (n (ℓ + 1)) → Fin (n ℓ) → ℝ) =>
        B L * Matrix.of p.1 * C L * matrixProduct n L ⟪B, C, p.2⟫ :=
      ((measurable_const.matrix_mul measurable_fst.matrix_of).matrix_mul
        measurable_const).matrix_mul ((measurable_structuredLayers n L B C).comp measurable_snd)
    have hs : Measurable fun p : (Fin (n (L + 1)) → Fin (n L) → ℝ) ×
        (∀ ℓ : Fin L, Fin (n (ℓ + 1)) → Fin (n ℓ) → ℝ) =>
        (√(n (L + 1)))⁻¹ • (B L * Matrix.of p.1 * C L * matrixProduct n L ⟪B, C, p.2⟫) :=
      Measurable.of_eval_matrix _ fun i j => (hp.eval_matrix (i := i) (j := j)).const_mul _
    exact hφm.comp (hs.matrix_transpose.matrix_mul measurable_const)
  refine Eq.trans (lintegral_congr fun Y => ?_)
    (((measurePreserving_split_last n L).lintegral_comp hmeas).trans h)
  simp only [hFdef, matrixProduct]
  rfl

/-- **The column space of a structured product of Gaussian layers** `B_ℓ W_ℓ C_ℓ`, all widths at
least `r`, has the law of the column space of `C₀ᵀ G` with `G` an `n₀ × r` Gaussian matrix: the
covariances of all the other layers drop out. -/
theorem lintegral_transpose_matrixProduct_structured (n : ℕ → ℕ) {r : ℕ}
    (B : ∀ ℓ, Matrix (Fin (n (ℓ + 1))) (Fin (n (ℓ + 1))) ℝ)
    (C : ∀ ℓ, Matrix (Fin (n ℓ)) (Fin (n ℓ)) ℝ) (hB : ∀ ℓ, IsUnit (B ℓ).det)
    (hC : ∀ ℓ, IsUnit (C ℓ).det) {φ : Matrix (Fin (n 0)) (Fin r) ℝ → ℝ≥0∞}
    (hφm : Measurable fun G : Fin (n 0) → Fin r → ℝ => φ (Matrix.of G))
    (hφ : ∀ Q (M : Matrix (Fin r) (Fin r) ℝ), IsUnit M.det → φ (Q * M) = φ Q) :
    ∀ L : ℕ, (∀ j ≤ L + 1, r ≤ n j) →
      ∀ V : Matrix (Fin (n (L + 1))) (Fin r) ℝ, IsUnit (Vᵀ * V).det →
        ∫⁻ Y, φ ((matrixProduct n (L + 1) ⟪B, C, Y⟫)ᵀ * V) ∂Γ[n, L + 1] =
          ∫⁻ G, φ ((C 0)ᵀ * Matrix.of G) ∂γ[n 0, r]
  | 0, hn, V, hV => by
    rw [lintegral_structured_succ n B C hB 0 (hn _ le_rfl) hφm hφ V hV]
    simp only [matrixProduct, transpose_one, Matrix.one_mul, lintegral_const, measure_univ,
      mul_one]
  | L + 1, hn, V, hV => by
    rw [lintegral_structured_succ n B C hB (L + 1) (hn _ le_rfl) hφm hφ V hV]
    have hae : ∀ᵐ H ∂γ[n (L + 1), r],
        ∫⁻ Y, φ ((matrixProduct n (L + 1) ⟪B, C, Y⟫)ᵀ * ((C (L + 1))ᵀ * Matrix.of H))
          ∂Γ[n, L + 1] = ∫⁻ G, φ ((C 0)ᵀ * Matrix.of G) ∂γ[n 0, r] := by
      filter_upwards [ae_isUnit_det_gram_gaussianMatrix r (n (L + 1))
        (hn _ (Nat.le_succ _))] with H hH
      exact lintegral_transpose_matrixProduct_structured n B C hB hC hφm hφ L
        (fun j hj => hn j (hj.trans (Nat.le_succ _))) _
        (isUnit_det_gram_mul _ (by simpa only [det_transpose] using hC (L + 1)) _ hH)
    rw [lintegral_congr_ae hae, lintegral_const, measure_univ, mul_one]

/-- A scalar multiple of a rotation does not change the law of the risk. -/
private lemma lintegral_risk_mul_eq {m n₀ r : ℕ} (σ_sq : ℝ) (θ : Fin n₀ → ℝ)
    (Z : Matrix (Fin m) (Fin n₀) ℝ) (h : r ≤ min m n₀) (K : Matrix (Fin n₀) (Fin n₀) ℝ) {κ : ℝ}
    (hκ : 0 < κ) (hK : K * Kᵀ = κ • 1) {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ G, f (conditionalRisk σ_sq θ Z (K * Matrix.of G)) ∂γ[n₀, r] =
      ∫⁻ G, f (conditionalRisk σ_sq θ Z (Matrix.of G)) ∂γ[n₀, r] := by
  set O := (√κ)⁻¹ • K with hO
  have hs : √κ ≠ 0 := (Real.sqrt_pos.2 hκ).ne'
  have hOO : O * Oᵀ = 1 := by
    rw [hO, transpose_smul, Matrix.smul_mul, Matrix.mul_smul]
    rw [smul_smul, hK, smul_smul, ← mul_inv]
    rw [Real.mul_self_sqrt hκ.le, inv_mul_cancel₀ hκ.ne', one_smul]
  have hKO : K = √κ • O := by rw [hO, smul_smul, mul_inv_cancel₀ hs, one_smul]
  have h1 := measurePreserving_transpose_mul (b := r) Oᵀ
    (by rwa [transpose_transpose])
  have h2 : MeasurePreserving (fun W : Fin r → Fin n₀ → ℝ => fun i j => W j i) γ[r, n₀] γ[n₀, r] :=
    ⟨by fun_prop, map_gaussianMatrix_transpose (Fin r) (Fin n₀)⟩
  have hm : Measurable fun G : Fin n₀ → Fin r → ℝ =>
      f (conditionalRisk σ_sq θ Z (Matrix.of G)) :=
    hf.comp (measurable_conditionalRisk_of_feature σ_sq h (measurable_const (a := θ))
      measurable_const measurable_id.matrix_of)
  refine Eq.trans (lintegral_congr fun G => ?_) ((h2.comp h1).lintegral_comp hm)
  have he : (Matrix.of fun i j => ((Matrix.of G)ᵀ * Oᵀ) j i) =
      O * Matrix.of G := by
    ext i j
    simp only [Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply, mul_comm]
  have hmul : K * Matrix.of G = O * Matrix.of G * (√κ • 1 : Matrix (Fin r) (Fin r) ℝ) := by
    rw [hKO, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one]
  have hd : IsUnit (√κ • 1 : Matrix (Fin r) (Fin r) ℝ).det := by
    rw [det_smul, det_one, mul_one]
    exact (isUnit_iff_ne_zero.2 hs).pow _
  simp only [Function.comp_apply, he, hmul, conditionalRisk_mul_of_isUnit_det σ_sq θ Z _ h hd]

/-- **The risk with structured layers reduces to depth one**: with data `Z R`, it has the law of the
risk on the features `R C₀ᵀ G`, `G` a Gaussian `n₀ × r` matrix. -/
theorem measure_structuredDeepFeatureRisk_eq {m : ℕ} (n : ℕ → ℕ) (L : ℕ)
    (hlow : ∀ j ≤ L + 1, n (L + 1) ≤ n j) (hm : n (L + 1) ≤ m)
    (B : ∀ ℓ, Matrix (Fin (n (ℓ + 1))) (Fin (n (ℓ + 1))) ℝ)
    (C : ∀ ℓ, Matrix (Fin (n ℓ)) (Fin (n ℓ)) ℝ) (hB : ∀ ℓ, IsUnit (B ℓ).det)
    (hC : ∀ ℓ, IsUnit (C ℓ).det) (R : Matrix (Fin (n 0)) (Fin (n 0)) ℝ) (σ_sq : ℝ)
    (θ : Fin (n 0) → ℝ) {s : Set ℝ} (hs : MeasurableSet s) :
    (γ[m, n 0].prod Γ[n, L + 1])
        {x | conditionalRisk σ_sq θ (Matrix.of x.1)
          (R * (matrixProduct n (L + 1) ⟪B, C, x.2⟫)ᵀ) ∈ s} =
      (γ[m, n 0].prod γ[n 0, n (L + 1)])
        {x | conditionalRisk σ_sq θ (Matrix.of x.1) (R * (C 0)ᵀ * Matrix.of x.2) ∈ s} := by
  have h : n (L + 1) ≤ min m (n 0) := le_min hm (hlow 0 (Nat.zero_le _))
  have h1 := hs.preimage (measurable_conditionalRisk_of_feature σ_sq h (measurable_const (a := θ))
    (measurable_fst.matrix_of (m := Fin m) (n := Fin (n 0)))
    (measurable_const.matrix_mul
      ((measurable_structuredLayers n (L + 1) B C).comp measurable_snd).matrix_transpose
      (A := fun _ => R)))
  have h2 := hs.preimage (measurable_conditionalRisk_of_feature σ_sq h (measurable_const (a := θ))
    (measurable_fst.matrix_of (m := Fin m) (n := Fin (n 0)))
    (measurable_const.matrix_mul
      (measurable_snd.matrix_of (m := Fin (n 0)) (n := Fin (n (L + 1))))
      (A := fun _ => R * (C 0)ᵀ)))
  refine (Measure.prod_apply h1).trans (Eq.trans ?_ (Measure.prod_apply h2).symm)
  refine lintegral_congr fun Z => ?_
  set φ : Matrix (Fin (n 0)) (Fin (n (L + 1))) ℝ → ℝ≥0∞ :=
    fun G => s.indicator 1 (conditionalRisk σ_sq θ (Matrix.of Z) (R * G)) with hφdef
  have hr : Measurable fun G : Fin (n 0) → Fin (n (L + 1)) → ℝ =>
      conditionalRisk σ_sq θ (Matrix.of Z) (R * Matrix.of G) :=
    measurable_conditionalRisk_of_feature σ_sq h (measurable_const (a := θ)) measurable_const
      (measurable_const.matrix_mul measurable_id.matrix_of)
  have hφm : Measurable fun G : Fin (n 0) → Fin (n (L + 1)) → ℝ => φ (Matrix.of G) :=
    (measurable_one.indicator hs).comp hr
  have hφ : ∀ Q (M : Matrix (Fin (n (L + 1))) (Fin (n (L + 1))) ℝ), IsUnit M.det →
      φ (Q * M) = φ Q := fun Q M hM => by
    simp only [hφdef, ← Matrix.mul_assoc R, conditionalRisk_mul_of_isUnit_det σ_sq θ _ _ h hM]
  have hkey := lintegral_transpose_matrixProduct_structured n B C hB hC hφm hφ L hlow 1 (by simp)
  simp only [Matrix.mul_one] at hkey
  simp only [hφdef, ← Matrix.mul_assoc R] at hkey
  rw [← lintegral_indicator_one (h1.preimage measurable_prodMk_left),
    ← lintegral_indicator_one (h2.preimage measurable_prodMk_left)]
  exact hkey

/-- When `K` is a multiple of an orthogonal matrix, the features `K G` may be replaced by `G`. -/
private lemma measure_risk_mul_eq {m n₀ r : ℕ} (σ_sq : ℝ) (θ : Fin n₀ → ℝ) (h : r ≤ min m n₀)
    (K : Matrix (Fin n₀) (Fin n₀) ℝ) {κ : ℝ} (hκ : 0 < κ) (hK : K * Kᵀ = κ • 1) {s : Set ℝ}
    (hs : MeasurableSet s) :
    (γ[m, n₀].prod γ[n₀, r])
        {x | conditionalRisk σ_sq θ (Matrix.of x.1) (K * Matrix.of x.2) ∈ s} =
      (γ[m, n₀].prod γ[n₀, r])
        {x | conditionalRisk σ_sq θ (Matrix.of x.1) (Matrix.of x.2) ∈ s} := by
  have h1 := hs.preimage (measurable_conditionalRisk_of_feature σ_sq h (measurable_const (a := θ))
    (measurable_fst.matrix_of (m := Fin m) (n := Fin n₀))
    (measurable_const.matrix_mul (measurable_snd.matrix_of (m := Fin n₀) (n := Fin r))
      (A := fun _ => K)))
  have h2 := hs.preimage (measurable_conditionalRisk_of_feature σ_sq h (measurable_const (a := θ))
    (measurable_fst.matrix_of (m := Fin m) (n := Fin n₀))
    (measurable_snd.matrix_of (m := Fin n₀) (n := Fin r)))
  refine (Measure.prod_apply h1).trans (Eq.trans ?_ (Measure.prod_apply h2).symm)
  refine lintegral_congr fun Z => ?_
  rw [← lintegral_indicator_one (h1.preimage measurable_prodMk_left),
    ← lintegral_indicator_one (h2.preimage measurable_prodMk_left)]
  exact lintegral_risk_mul_eq σ_sq θ (Matrix.of Z) h K hκ hK (f := s.indicator 1)
    (measurable_one.indicator hs)

/-- The features `K G`, with `K` invertible, have full column rank almost surely. -/
private lemma ae_isUnit_det_gram_map_mul {n₀ r : ℕ} (h : r ≤ n₀) (K : Matrix (Fin n₀) (Fin n₀) ℝ)
    (hK : IsUnit K.det) :
    ∀ᵐ S ∂(γ[n₀, r]).map (fun G i j => (K * Matrix.of G) i j),
      IsUnit ((Matrix.of S)ᵀ * Matrix.of S).det := by
  have hf : Measurable fun (G : Fin n₀ → Fin r → ℝ) i j => (K * Matrix.of G) i j := by
    have h' : Measurable fun G : Fin n₀ → Fin r → ℝ => K * Matrix.of G :=
      measurable_const.matrix_mul measurable_id.matrix_of
    exact Measurable.of_eval fun i => Measurable.of_eval fun j => h'.eval_matrix (i := i) (j := j)
  have hmeas : MeasurableSet {S : Fin n₀ → Fin r → ℝ |
      IsUnit ((Matrix.of S)ᵀ * Matrix.of S).det} := by
    have hS : Measurable fun S : Fin n₀ → Fin r → ℝ => Matrix.of S := measurable_id.matrix_of
    simp only [isUnit_iff_ne_zero]
    exact ((measurableSet_singleton (0 : ℝ)).preimage
      (hS.matrix_transpose.matrix_mul hS).matrix_det).compl
  refine (ae_map_iff hf.aemeasurable hmeas).2 ?_
  filter_upwards [ae_isUnit_det_gram_gaussianMatrix r n₀ h] with G hG
  exact isUnit_det_gram_mul K hK _ hG

/-- **The learning curve with arbitrary structured covariances**, second case of (12.23), reduced to
one geometric limit: if the squared distance from `R θ` to the column space of `R C₀ᵀ G` converges
in probability to `a`, the risk converges to `a / (1 - δ) + σ² δ / (1 - δ)`. The thesis' value of
`a` is `κ ψ (κ)`. -/
theorem tendsto_measure_structuredDeepFeatureRisk_deviation_of_residual {n : ℕ → ℕ → ℕ}
    {l mm : ℕ → ℕ} {δ a : ℝ} (σ_sq : ℝ) (hδ1 : δ < 1)
    (hlow : ∀ k, ∀ j ≤ l k + 1, n k (l k + 1) ≤ n k j) (hpos : ∀ k, 0 < n k (l k + 1))
    (hm : ∀ k, n k (l k + 1) ≤ mm k) (htop : Tendsto (fun k => n k (l k + 1)) atTop atTop)
    (hδ : Tendsto (fun k => (n k (l k + 1) : ℝ) / (mm k : ℝ)) atTop (𝓝 δ))
    (B : ∀ k ℓ, Matrix (Fin (n k (ℓ + 1))) (Fin (n k (ℓ + 1))) ℝ)
    (C : ∀ k ℓ, Matrix (Fin (n k ℓ)) (Fin (n k ℓ)) ℝ) (hB : ∀ k ℓ, IsUnit (B k ℓ).det)
    (hC : ∀ k ℓ, IsUnit (C k ℓ).det) (R : ∀ k, Matrix (Fin (n k 0)) (Fin (n k 0)) ℝ)
    (hR : ∀ k, IsUnit (R k).det) (θ : ∀ k, Fin (n k 0) → ℝ)
    (hres : ∀ ε, 0 < ε → Tendsto (fun k => γ[n k 0, n k (l k + 1)]
      {G | ε ≤ |((1 - gramProjector (R k * (C k 0)ᵀ * Matrix.of G)) *ᵥ (R k *ᵥ θ k)) ⬝ᵥ
        ((1 - gramProjector (R k * (C k 0)ᵀ * Matrix.of G)) *ᵥ (R k *ᵥ θ k)) - a|})
      atTop (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun k => (γ[mm k, n k 0].prod Γ[n k, l k + 1])
        {x | ε ≤ |conditionalRisk σ_sq (R k *ᵥ θ k) (Matrix.of x.1)
            (R k * (matrixProduct (n k) (l k + 1) ⟪B k, C k, x.2⟫)ᵀ) -
          (a / (1 - δ) + σ_sq * (δ / (1 - δ)))|}) atTop (𝓝 0) := by
  set K := fun k => R k * (C k 0)ᵀ with hKdef
  have hKu (k : ℕ) : IsUnit (K k).det := by
    rw [hKdef, det_mul, det_transpose]
    exact (hR k).mul (hC k 0)
  set f := fun k (G : Fin (n k 0) → Fin (n k (l k + 1)) → ℝ) => fun i j =>
    (K k * Matrix.of G) i j with hfdef
  have hf (k : ℕ) : Measurable (f k) := by
    have h : Measurable fun G : Fin (n k 0) → Fin (n k (l k + 1)) → ℝ => K k * Matrix.of G :=
      measurable_const.matrix_mul measurable_id.matrix_of
    exact Measurable.of_eval fun i => Measurable.of_eval fun j => h.eval_matrix (i := i) (j := j)
  set μS := fun k => (γ[n k 0, n k (l k + 1)]).map (f k) with hμS
  have hprob (k : ℕ) : IsProbabilityMeasure (μS k) :=
    (Measure.isProbabilityMeasure_map_iff (hf k).aemeasurable).2 inferInstance
  have hnn0 (k : ℕ) : n k (l k + 1) ≤ n k 0 := hlow k 0 (Nat.zero_le _)
  have hfull (k : ℕ) : ∀ᵐ S ∂μS k, IsUnit ((Matrix.of S)ᵀ * Matrix.of S).det :=
    ae_isUnit_det_gram_map_mul (hnn0 k) (K k) (hKu k)
  have hres' : ∀ ε, 0 < ε → Tendsto (fun k => μS k
      {S | ε ≤ |((1 - gramProjector (Matrix.of S)) *ᵥ (R k *ᵥ θ k)) ⬝ᵥ
        ((1 - gramProjector (Matrix.of S)) *ᵥ (R k *ᵥ θ k)) - a|}) atTop (𝓝 0) := by
    intro ε hε
    refine (hres ε hε).congr fun k => ?_
    have hmeas : MeasurableSet {S : Fin (n k 0) → Fin (n k (l k + 1)) → ℝ |
        ε ≤ |((1 - gramProjector (Matrix.of S)) *ᵥ (R k *ᵥ θ k)) ⬝ᵥ
          ((1 - gramProjector (Matrix.of S)) *ᵥ (R k *ᵥ θ k)) - a|} := by
      have h := (measurable_resid (n₀ := n k 0) (n := n k (l k + 1))).comp
        (measurable_id.prodMk (measurable_const (a := R k *ᵥ θ k)))
      exact measurableSet_le measurable_const
        ((continuous_id.sub continuous_const).abs.measurable.comp h)
    exact (Measure.map_apply (hf k) hmeas).symm
  have h := tendsto_measure_risk_deviation_of_residual (mm := mm)
    (nn := fun k => n k (l k + 1)) (n0 := fun k => n k 0) σ_sq hδ1 hpos hm hnn0 htop hδ
    μS (fun k _ => R k *ᵥ θ k) (fun _ S => S) (fun _ => measurable_const)
    (fun _ => measurable_id) hfull hres' hε
  refine h.congr fun k => ?_
  have hs : MeasurableSet {t : ℝ | ε ≤ |t - (a / (1 - δ) + σ_sq * (δ / (1 - δ)))|} :=
    measurableSet_le measurable_const (continuous_id.sub continuous_const).abs.measurable
  have hmeas := hs.preimage (measurable_conditionalRisk_of_feature σ_sq
    (le_min (hm k) (hnn0 k)) (measurable_const (a := R k *ᵥ θ k))
    (measurable_fst.matrix_of (m := Fin (mm k)) (n := Fin (n k 0)))
    (measurable_snd.matrix_of (m := Fin (n k 0)) (n := Fin (n k (l k + 1)))))
  refine Eq.trans ?_ (measure_structuredDeepFeatureRisk_eq (n k) (l k) (hlow k) (hm k) (B k)
    (C k) (hB k) (hC k) (R k) σ_sq (R k *ᵥ θ k) hs).symm
  have hmap : (γ[mm k, n k 0]).prod (μS k) =
      ((γ[mm k, n k 0]).prod γ[n k 0, n k (l k + 1)]).map (Prod.map id (f k)) := by
    rw [hμS, ← Measure.map_prod_map _ _ measurable_id (hf k), Measure.map_id]
  rw [hmap]
  exact Measure.map_apply (measurable_id.prodMap (hf k)) hmeas

/-- **The learning curve with structured covariances**, second and third cases of (12.23) of
J. Zavatone-Veth, PhD thesis (2024), when `R C₀ᵀ` is a multiple of an orthogonal matrix: the
covariances of all other layers are arbitrary and do not appear. The data are `Z R`, the teacher
is `θ` with `‖R θ‖² → r`, and `conditionalRisk σ² (R θ) Z (R A)` is the risk of least squares on the
features `Z R A`, `A` the product of the layers up to the narrowest one. -/
theorem tendsto_measure_structuredDeepFeatureRisk_deviation {n : ℕ → ℕ → ℕ} {l mm : ℕ → ℕ}
    {δ γ r : ℝ} (σ_sq : ℝ) (hδ1 : δ < 1) (hγ0 : 0 < γ)
    (hlow : ∀ᶠ k in atTop, ∀ j ≤ l k + 1, n k (l k + 1) ≤ n k j)
    (hpos : ∀ᶠ k in atTop, 0 < n k (l k + 1)) (hm : ∀ᶠ k in atTop, n k (l k + 1) ≤ mm k)
    (htop : Tendsto (fun k => n k (l k + 1)) atTop atTop)
    (hδ : Tendsto (fun k => (n k (l k + 1) : ℝ) / (mm k : ℝ)) atTop (𝓝 δ))
    (hγ : Tendsto (fun k => (n k 0 : ℝ) / (mm k : ℝ)) atTop (𝓝 γ))
    (B : ∀ k ℓ, Matrix (Fin (n k (ℓ + 1))) (Fin (n k (ℓ + 1))) ℝ)
    (C : ∀ k ℓ, Matrix (Fin (n k ℓ)) (Fin (n k ℓ)) ℝ) (hB : ∀ k ℓ, IsUnit (B k ℓ).det)
    (hC : ∀ k ℓ, IsUnit (C k ℓ).det) (R : ∀ k, Matrix (Fin (n k 0)) (Fin (n k 0)) ℝ)
    (κ : ℕ → ℝ) (hκ : ∀ k, 0 < κ k)
    (hK : ∀ k, R k * (C k 0)ᵀ * (R k * (C k 0)ᵀ)ᵀ = κ k • 1) (θ : ∀ k, Fin (n k 0) → ℝ)
    (hθ : Tendsto (fun k => (R k *ᵥ θ k) ⬝ᵥ (R k *ᵥ θ k)) atTop (𝓝 r)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun k =>
      ((Measure.pi fun _ : Fin (mm k) => Measure.pi fun _ : Fin (n k 0) => gaussianReal 0 1).prod
        Γ[n k, l k + 1])
        {x | ε ≤ |conditionalRisk σ_sq (R k *ᵥ θ k) (Matrix.of x.1)
            (R k * (matrixProduct (n k) (l k + 1) ⟪B k, C k, x.2⟫)ᵀ) -
          ((γ - δ) / (γ * (1 - δ)) * r + σ_sq * (δ / (1 - δ)))|}) atTop (𝓝 0) := by
  have h := tendsto_measure_featureRisk_deviation (mm := mm) (nn := fun k => n k (l k + 1))
    (n0 := fun k => n k 0) σ_sq hδ1 hγ0 hpos hm
    (hlow.mono fun k hk => hk 0 (Nat.zero_le _)) htop hδ hγ (fun k => R k *ᵥ θ k) hθ hε
  refine h.congr' ?_
  filter_upwards [hlow, hm] with k hk hkm
  have hs : MeasurableSet {t : ℝ | ε ≤ |t - ((γ - δ) / (γ * (1 - δ)) * r +
      σ_sq * (δ / (1 - δ)))|} :=
    measurableSet_le measurable_const
      (continuous_id.sub continuous_const).abs.measurable
  exact ((measure_structuredDeepFeatureRisk_eq (n k) (l k) hk hkm (B k) (C k) (hB k) (hC k)
    (R k) σ_sq (R k *ᵥ θ k) hs).trans (measure_risk_mul_eq σ_sq (R k *ᵥ θ k)
    (le_min hkm (hk 0 (Nat.zero_le _))) _ (hκ k) (hK k) hs)).symm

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
