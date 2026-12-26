/-
Copyright (c) 2026 Anh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anh Nguyen
-/
module

public import LeanMachineLearning.ForMathlib.LinearAlgebra.Matrix.CoResolvent
public import LeanMachineLearning.ForMathlib.LinearAlgebra.Matrix.RidgeResolvent
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.GaussianPosterior
public import LeanMachineLearning.ForMathlib.Probability.RandomMatrix.GaussianProductRidge
public import LeanMachineLearning.Optimization.LinearRegression.DoubleDescent.AnisotropicResidual
public import LeanMachineLearning.Optimization.LinearRegression.DoubleDescent.LowRankRandomLayers

/-!
# The thermal variance of the zero temperature Gibbs estimator

Linear regression on features `M u` with a standard Gaussian prior on `u`, data `Z` with rows in
the input space and Gibbs weight `exp (-(β / 2) |y - Z M u|²)`. The test error of one sample of
this posterior is the error of the posterior mean plus the posterior variance
`E |M (u - E u)|²`, the *thermal variance*. Its limit as `β → ∞` depends on `M` only through
`K = M Mᵀ` and is `tr (K - K G (Gᵀ K G)⁻¹ Gᵀ K)` with `G = Zᵀ`. In the proportional regime with
`K` of rank larger than the number `p` of samples, it is asymptotically `p κ`, where
`tr (K (K + κ)⁻¹) = p`; when the rank of `K` is at most `p`, it vanishes.

## Main results

* `tendsto_integral_sq_tilted_linearModel`: the zero temperature limit.
* `tendsto_integral_sq_error_tilted_linearModel`: the Gibbs error is the ridgeless error plus the
  thermal variance.
* `tendsto_integral_sq_tilted_linearModel_zero`: no thermal variance when `rank K ≤ p`.
* `tendsto_measure_thermalVariance_sub`: the proportional regime, `K` deterministic.
* `ae_tendsto_integral_sq_tilted_linearModel_zero`: the same for a Gaussian design.
* `exists_tendsto_measure_thermalVariance_layers`: deep random Gaussian layers.
* `exists_tendsto_measure_thermalVariance_div_layers`: the thermal term of (12.34),
  `∏ (1 - 1 / α_ℓ)`.

## References

* J. A. Zavatone-Veth, *Statistical mechanics of learning in neural networks*, PhD thesis,
  Proposition 12.6.1, the additional term of (12.34), derived there with the replica method.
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

local notation "ν[" n ", " l ", " u "]" =>
  Measure.prod (Γ[n, l]) (Γ[fun j => n (l + j), u])

local notation "𝐌[" n ", " l ", " u ", " y "]" =>
  ((matrixProduct n l (Prod.fst y))ᵀ * (matrixProduct (fun j => n (l + j)) u (Prod.snd y))ᵀ)

/-- The zero temperature thermal variance `tr (K - K G (Gᵀ K G)⁻¹ Gᵀ K)`. -/
local notation "𝐕[" K ", " G "]" =>
  Matrix.trace (K - K * G * (Gᵀ * K * G)⁻¹ * Gᵀ * K)

/-- `t ↦ (t + X)⁻¹` is continuous at `0` when `X` is invertible. -/
private lemma continuousAt_inv_smul_one_add {q : Type*} [Fintype q] [DecidableEq q]
    {X : Matrix q q ℝ} (h : IsUnit X.det) :
    ContinuousAt (fun t : ℝ => (t • 1 + X)⁻¹) 0 := by
  have h0 : ContinuousAt Inv.inv ((0 : ℝ) • 1 + X) := by
    rw [zero_smul, zero_add]
    refine continuousAt_matrix_inv _ ?_
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ h.ne_zero
  exact h0.comp (f := fun t : ℝ => t • (1 : Matrix q q ℝ) + X) (by fun_prop)

/-- `β (1 + β Aᵀ A)⁻¹ Aᵀ = Aᵀ (β⁻¹ + A Aᵀ)⁻¹`, the push-through identity at `z = -β⁻¹`. -/
private lemma smul_inv_one_add_smul_mul_transpose {n q : Type*} [Fintype n] [DecidableEq n]
    [Fintype q] [DecidableEq q] (A : Matrix q n ℝ) {β : ℝ} (hβ : 0 < β) :
    β • ((1 + β • (Aᵀ * A))⁻¹ * Aᵀ) = Aᵀ * (β⁻¹ • 1 + A * Aᵀ)⁻¹ := by
  have h1 : (Aᵀ * A).PosSemidef := by simpa using posSemidef_conjTranspose_mul_self A
  have h2 : (A * Aᵀ).PosSemidef := by simpa using posSemidef_self_mul_conjTranspose A
  have hu : IsUnit (β⁻¹ • 1 + Aᵀ * A : Matrix n n ℝ).det := (isUnit_iff_isUnit_det _).1
    ((PosDef.one.smul (inv_pos.2 hβ)).add_posSemidef h1).isUnit
  have h := inv_mul_sub_smul_one_mul (U := Aᵀ) (V := A) (z := -β⁻¹)
    (neg_ne_zero.2 (inv_ne_zero hβ.ne')) (by
      rw [neg_smul, sub_neg_eq_add, add_comm]
      exact (isUnit_iff_isUnit_det _).1
        ((PosDef.one.smul (inv_pos.2 hβ)).add_posSemidef h2).isUnit)
  simp only [neg_smul, sub_neg_eq_add, add_comm _ (β⁻¹ • (1 : Matrix n n ℝ)),
    add_comm _ (β⁻¹ • (1 : Matrix q q ℝ))] at h
  have e : 1 + β • (Aᵀ * A) = β • (β⁻¹ • 1 + Aᵀ * A) := by rw [smul_add, smul_inv_smul₀ hβ.ne']
  have : Invertible β := invertibleOfNonzero hβ.ne'
  have hinv := Matrix.inv_smul _ β hu
  rw [e, hinv, invOf_eq_inv, Matrix.smul_mul]
  exact (smul_inv_smul₀ hβ.ne' _).trans h

section Finite

variable {d k q : Type*} [Fintype d] [DecidableEq d] [Fintype k] [DecidableEq k] [Fintype q]
  [DecidableEq q]

omit [DecidableEq d] in
/-- The posterior covariance seen through `M`, written with `K = M Mᵀ`. -/
private lemma mul_inv_mul_transpose_eq (M : Matrix d k ℝ) (G : Matrix d q ℝ) {β : ℝ}
    (hβ : 0 < β) :
    M * (1 + β • ((Gᵀ * M)ᵀ * (Gᵀ * M)))⁻¹ * Mᵀ =
      M * Mᵀ - M * Mᵀ * G * (β⁻¹ • 1 + Gᵀ * (M * Mᵀ) * G)⁻¹ * Gᵀ * (M * Mᵀ) := by
  have e : Gᵀ * M * (Gᵀ * M)ᵀ = Gᵀ * (M * Mᵀ) * G := by
    simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc]
  rw [inv_one_add_smul_transpose_mul_self _ hβ, e, Matrix.mul_sub, Matrix.mul_one]
  rw [Matrix.sub_mul, transpose_mul, transpose_transpose]
  simp only [Matrix.mul_assoc]

omit [DecidableEq d] [DecidableEq q] in
/-- The posterior variance seen through `M` at inverse temperature `β`. -/
private lemma integral_sq_tilted_linearModel (M : Matrix d k ℝ) (G : Matrix d q ℝ) (y : q → ℝ)
    {β : ℝ} (hβ : 0 < β) {μ : Measure (EuclideanSpace ℝ k)}
    (hμ : μ = (stdGaussian (EuclideanSpace ℝ k)).tilted fun u =>
      -(β / 2) * ((y - (Gᵀ * M) *ᵥ u.ofLp) ⬝ᵥ (y - (Gᵀ * M) *ᵥ u.ofLp))) :
    ∫ u, (M *ᵥ (u - ∫ v, v ∂μ).ofLp) ⬝ᵥ (M *ᵥ (u - ∫ v, v ∂μ).ofLp) ∂μ =
      (M * (1 + β • ((Gᵀ * M)ᵀ * (Gᵀ * M)))⁻¹ * Mᵀ).trace := by
  rw [hμ, tilted_stdGaussian_sq_residual_eq_multivariateGaussian _ _ hβ.le,
    integral_id_multivariateGaussian]
  refine integral_sq_mulVec_sub_multivariateGaussian M _ (PosSemidef.inv ?_)
  refine PosSemidef.one.add (PosSemidef.smul ?_ hβ.le)
  simpa using posSemidef_conjTranspose_mul_self (Gᵀ * M)

omit [DecidableEq d] [DecidableEq k] in
/-- **The zero temperature limit of the thermal variance.** For `Gᵀ M Mᵀ G` invertible, the
posterior variance `E |M (u - E u)|²` of the Gibbs measure with design `Gᵀ M` tends to
`tr (K - K G (Gᵀ K G)⁻¹ Gᵀ K)`, `K = M Mᵀ`. -/
theorem tendsto_integral_sq_tilted_linearModel (M : Matrix d k ℝ) (G : Matrix d q ℝ) (y : q → ℝ)
    (h : IsUnit (Gᵀ * (M * Mᵀ) * G).det) (μ : ℝ → Measure (EuclideanSpace ℝ k))
    (hμ : ∀ β, μ β = (stdGaussian (EuclideanSpace ℝ k)).tilted fun u =>
      -(β / 2) * ((y - (Gᵀ * M) *ᵥ u.ofLp) ⬝ᵥ (y - (Gᵀ * M) *ᵥ u.ofLp))) :
    Tendsto (fun β => ∫ u, (M *ᵥ (u - ∫ v, v ∂μ β).ofLp) ⬝ᵥ (M *ᵥ (u - ∫ v, v ∂μ β).ofLp) ∂μ β)
      atTop (𝓝 𝐕[M * Mᵀ, G]) := by
  classical
  set K := M * Mᵀ with hK
  have hinv : ContinuousAt (fun t : ℝ => (t • 1 + Gᵀ * K * G)⁻¹) 0 :=
    continuousAt_inv_smul_one_add h
  have hlim : Tendsto (fun β : ℝ => (β⁻¹ • 1 + Gᵀ * K * G)⁻¹) atTop (𝓝 (Gᵀ * K * G)⁻¹) := by
    have := hinv.tendsto.comp tendsto_inv_atTop_zero
    rwa [zero_smul, zero_add] at this
  have hcont : Continuous fun W : Matrix q q ℝ => (K - K * G * W * Gᵀ * K).trace := by fun_prop
  refine ((hcont.tendsto _).comp hlim).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with β hβ
  rw [integral_sq_tilted_linearModel M G y hβ (hμ β), mul_inv_mul_transpose_eq M G hβ]
  rfl

omit [DecidableEq d] [DecidableEq k] in
/-- **The Gibbs estimator at zero temperature** (Zavatone-Veth, Proposition 12.6.1 at finite
size). For `Gᵀ M Mᵀ G` invertible and `A = Gᵀ M`, the mean test error `E |θ - M u|²` of a sample of
the posterior tends to the error of the minimum norm interpolator `Aᵀ (A Aᵀ)⁻¹ y` plus the thermal
variance. -/
theorem tendsto_integral_sq_error_tilted_linearModel (M : Matrix d k ℝ) (G : Matrix d q ℝ)
    (y : q → ℝ) (θ : d → ℝ) (h : IsUnit (Gᵀ * (M * Mᵀ) * G).det)
    (μ : ℝ → Measure (EuclideanSpace ℝ k))
    (hμ : ∀ β, μ β = (stdGaussian (EuclideanSpace ℝ k)).tilted fun u =>
      -(β / 2) * ((y - (Gᵀ * M) *ᵥ u.ofLp) ⬝ᵥ (y - (Gᵀ * M) *ᵥ u.ofLp))) :
    Tendsto (fun β => ∫ u, (θ - M *ᵥ u.ofLp) ⬝ᵥ (θ - M *ᵥ u.ofLp) ∂μ β) atTop (𝓝
      ((θ - M *ᵥ ((Gᵀ * M)ᵀ *ᵥ ((Gᵀ * M * (Gᵀ * M)ᵀ)⁻¹ *ᵥ y))) ⬝ᵥ
          (θ - M *ᵥ ((Gᵀ * M)ᵀ *ᵥ ((Gᵀ * M * (Gᵀ * M)ᵀ)⁻¹ *ᵥ y))) +
        𝐕[M * Mᵀ, G])) := by
  classical
  set A := Gᵀ * M with hA
  have hAA : A * Aᵀ = Gᵀ * (M * Mᵀ) * G := by
    simp only [hA, transpose_mul, transpose_transpose, Matrix.mul_assoc]
  have hdet : IsUnit (A * Aᵀ).det := hAA ▸ h
  have hinv : ContinuousAt (fun t : ℝ => (t • 1 + A * Aᵀ)⁻¹) 0 :=
    continuousAt_inv_smul_one_add hdet
  have hlim : Tendsto (fun β : ℝ => (β⁻¹ • 1 + A * Aᵀ)⁻¹) atTop (𝓝 (A * Aᵀ)⁻¹) := by
    have := hinv.tendsto.comp tendsto_inv_atTop_zero
    rwa [zero_smul, zero_add] at this
  have hcont : Continuous fun W : Matrix q q ℝ =>
      (θ - M *ᵥ (Aᵀ *ᵥ (W *ᵥ y))) ⬝ᵥ (θ - M *ᵥ (Aᵀ *ᵥ (W *ᵥ y))) := by fun_prop
  have hvar : Tendsto (fun β : ℝ => (M * (1 + β • (Aᵀ * A))⁻¹ * Mᵀ).trace) atTop
      (𝓝 𝐕[M * Mᵀ, G]) :=
    (tendsto_integral_sq_tilted_linearModel M G y h μ hμ).congr' <|
      (eventually_gt_atTop 0).mono fun β hβ => integral_sq_tilted_linearModel M G y hβ (hμ β)
  refine (((hcont.tendsto _).comp hlim).add hvar).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with β hβ
  have hpsd : (1 + β • (Aᵀ * A))⁻¹.PosSemidef := by
    refine (PosSemidef.one.add (PosSemidef.smul ?_ hβ.le)).inv
    simpa using posSemidef_conjTranspose_mul_self A
  have hm : β • ((1 + β • (Aᵀ * A))⁻¹ *ᵥ (Aᵀ *ᵥ y)) =
      Aᵀ *ᵥ ((β⁻¹ • 1 + A * Aᵀ)⁻¹ *ᵥ y) := by
    rw [mulVec_mulVec, mulVec_mulVec, ← smul_mulVec, smul_inv_one_add_smul_mul_transpose A hβ]
  rw [hμ β, tilted_stdGaussian_sq_residual_eq_multivariateGaussian _ _ hβ.le,
    integral_sq_sub_mulVec_multivariateGaussian M θ _ hpsd, hm]
  rfl

/-- `(1 + β X)⁻¹ → 0` as `β → ∞` for invertible positive semidefinite `X`. -/
private lemma tendsto_inv_one_add_smul {X : Matrix d d ℝ} (hX : X.PosSemidef)
    (h : IsUnit X.det) : Tendsto (fun β : ℝ => (1 + β • X)⁻¹) atTop (𝓝 0) := by
  have hXpd : X.PosDef := hX.posDef_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 h)
  have hlim := tendsto_inv_atTop_zero.smul
    ((continuousAt_inv_smul_one_add h).tendsto.comp tendsto_inv_atTop_zero)
  rw [zero_smul] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with β hβ
  refine (inv_eq_right_inv ?_).symm
  have hu : IsUnit (β⁻¹ • 1 + X : Matrix d d ℝ).det := (isUnit_iff_isUnit_det _).1
    ((PosDef.one.smul (inv_pos.2 hβ)).add_posSemidef hX).isUnit
  have e : 1 + β • X = β • (β⁻¹ • 1 + X) := by rw [smul_add, smul_inv_smul₀ hβ.ne']
  change (1 + β • X) * (β⁻¹ • (β⁻¹ • 1 + X)⁻¹) = 1
  rw [e, Matrix.smul_mul, Matrix.mul_smul]
  rw [smul_inv_smul₀ hβ.ne', mul_nonsing_inv _ hu]

omit [DecidableEq d] [DecidableEq k] [DecidableEq q] in
/-- **No thermal variance when the features have rank at most the number of samples.** If
`M Mᵀ = U diag s Uᵀ` with `s > 0` and `Uᵀ G` has full row rank, then the posterior variance
tends to zero. -/
theorem tendsto_integral_sq_tilted_linearModel_zero {r : Type*} [Fintype r] [DecidableEq r]
    (M : Matrix d k ℝ) (G : Matrix d q ℝ) (y : q → ℝ) {U : Matrix d r ℝ} {s : r → ℝ}
    (hs : ∀ i, 0 < s i) (hM : M * Mᵀ = U * diagonal s * Uᵀ)
    (hG : IsUnit (Uᵀ * G * (Uᵀ * G)ᵀ).det) (μ : ℝ → Measure (EuclideanSpace ℝ k))
    (hμ : ∀ β, μ β = (stdGaussian (EuclideanSpace ℝ k)).tilted fun u =>
      -(β / 2) * ((y - (Gᵀ * M) *ᵥ u.ofLp) ⬝ᵥ (y - (Gᵀ * M) *ᵥ u.ofLp))) :
    Tendsto (fun β => ∫ u, (M *ᵥ (u - ∫ v, v ∂μ β).ofLp) ⬝ᵥ (M *ᵥ (u - ∫ v, v ∂μ β).ofLp) ∂μ β)
      atTop (𝓝 0) := by
  classical
  set N : Matrix d r ℝ := U * diagonal fun i => √(s i) with hN
  set X := (Gᵀ * N)ᵀ * (Gᵀ * N) with hX
  have hsq : diagonal (fun i => √(s i)) * diagonal (fun i => √(s i)) = diagonal s := by
    rw [diagonal_mul_diagonal]
    exact congrArg diagonal (funext fun i => Real.mul_self_sqrt (hs i).le)
  have hNN : N * Nᵀ = M * Mᵀ := by
    rw [hM, hN, transpose_mul]
    rw [diagonal_transpose, ← hsq]
    simp only [Matrix.mul_assoc]
  have hXpsd : X.PosSemidef := by
    rw [hX]
    simpa using posSemidef_conjTranspose_mul_self (Gᵀ * N)
  have hXdet : IsUnit X.det := by
    have e : X = diagonal (fun i => √(s i)) * (Uᵀ * G * (Uᵀ * G)ᵀ) *
        diagonal fun i => √(s i) := by
      simp only [hX, hN, transpose_mul, transpose_transpose, diagonal_transpose, Matrix.mul_assoc]
    have hD : IsUnit (diagonal fun i => √(s i)).det := by
      rw [det_diagonal, isUnit_iff_ne_zero, Finset.prod_ne_zero_iff]
      exact fun i _ => (Real.sqrt_pos.2 (hs i)).ne'
    rw [e, det_mul, det_mul]
    exact (hD.mul hG).mul hD
  have hcont : Continuous fun W : Matrix r r ℝ => (N * W * Nᵀ).trace := by fun_prop
  have hlim := (hcont.tendsto _).comp (tendsto_inv_one_add_smul hXpsd hXdet)
  rw [Matrix.mul_zero, Matrix.zero_mul, trace_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with β hβ
  rw [integral_sq_tilted_linearModel M G y hβ (hμ β), mul_inv_mul_transpose_eq M G hβ,
    Function.comp]
  rw [mul_inv_mul_transpose_eq N G hβ, hNN]

end Finite

/-- In a frame `K = U diag s Uᵀ` the thermal variance is the distance of `diag √s` to the span of
the Gaussian features `diag √s (Uᵀ G)`. -/
private lemma thermalVariance_eq_trace_residual {d r q : Type*} [Fintype d] [Fintype r]
    [DecidableEq r] [Fintype q] [DecidableEq q] {U : Matrix d r ℝ} (hU : Uᵀ * U = 1) {s : r → ℝ}
    (hs : ∀ i, 0 ≤ s i) {K : Matrix d d ℝ} (hK : K = U * diagonal s * Uᵀ) (G : Matrix d q ℝ) :
    𝐕[K, G] = ((diagonal fun i => √(s i))ᵀ *
      (1 - gramProjector ((diagonal fun i => √(s i)) * (Uᵀ * G))) *
      diagonal fun i => √(s i)).trace := by
  set D := diagonal fun i => √(s i) with hD
  set X := D * (Uᵀ * G) with hX
  have hDD : D * D = diagonal s := by
    rw [hD, diagonal_mul_diagonal]
    exact congrArg diagonal (funext fun i => Real.mul_self_sqrt (hs i))
  have hDT : Dᵀ = D := by rw [hD, diagonal_transpose]
  have hKDD : K = U * (D * D) * Uᵀ := by rw [hDD, hK]
  have hinner : Gᵀ * K * G = Xᵀ * X := by
    simp only [hKDD, hX, transpose_mul, transpose_transpose, hDT, Matrix.mul_assoc]
  have hbig : K - K * G * (Gᵀ * K * G)⁻¹ * Gᵀ * K = U * (Dᵀ * (1 - gramProjector X) * D) * Uᵀ := by
    rw [hinner, gramProjector_def, hDT]
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul]
    rw [Matrix.mul_sub, Matrix.sub_mul, ← hKDD]
    congr 1
    have hXT : Xᵀ = Gᵀ * U * D := by
      rw [hX, transpose_mul, transpose_mul]
      rw [transpose_transpose, hDT]
    rw [show (D * (Uᵀ * G))ᵀ = Gᵀ * U * D from hX ▸ hXT]
    simp only [hKDD, hX, Matrix.mul_assoc]
  rw [hbig, trace_mul_cycle, hU, Matrix.one_mul]

/-- The rotated data `Uᵀ Zᵀ` of a Gaussian design is a Gaussian matrix. -/
private lemma measure_frame_preimage_le {p n r : ℕ} (U : Matrix (Fin n) (Fin r) ℝ)
    (hU : Uᵀ * U = 1) (A : Set (Fin r → Fin p → ℝ)) :
    γ[p, n] {Z | (fun (j : Fin r) (i : Fin p) => (Matrix.of Z * U) i j) ∈ A} ≤ γ[r, p] A := by
  have h := map_frame_gaussianMatrix (p := p) U hU 0 (mulVec_zero _)
  set g := fun Z : Fin p → Fin n → ℝ => fun (j : Fin r) (i : Fin p) => (Matrix.of Z * U) i j
    with hg
  have hgm : Measurable g :=
    (measurePreserving_pi_pi_swap fun (_ : Fin p) (_ : Fin r) => gaussianReal 0 1).measurable.comp
      (Matrix.measurable_array_mul_const (m := Fin p) U)
  have hmap : γ[p, n].map g = γ[r, p] := by
    have h1 := congrArg (Measure.map Prod.fst) h
    rw [Measure.map_map measurable_fst (by fun_prop),
      Measure.map_map measurable_fst (by fun_prop)] at h1
    refine h1.trans ?_
    exact (measurePreserving_fst (μ := γ[r, p])
      (ν := Measure.pi fun _ : Fin p => gaussianReal 0 1)).map_eq
  exact (Measure.le_map_apply hgm.aemeasurable A).trans_eq (by rw [hmap])

/-- The distance-to-span limit along the whole sequence: `tr (D (1 - P) D) / r - κ p / r → 0`
without assuming that `κ p / r` converges. -/
private lemma tendsto_measure_trace_residual_sub {p r : ℕ → ℕ} {ρ s0 s1 : ℝ} (hρ1 : ρ < 1)
    (hp0 : ∀ k, 0 < p k) (hr : Tendsto r atTop atTop)
    (hratio : Tendsto (fun k => (p k : ℝ) / r k) atTop (𝓝 ρ)) (hs0 : 0 < s0)
    (s : ∀ k, Fin (r k) → ℝ) (hs : ∀ k i, s k i ∈ Set.Icc s0 s1) (κ : ℕ → ℝ)
    (hκ0 : ∀ k, 0 < κ k) (hκ : ∀ k, ∑ i, s k i / (s k i + κ k) = p k) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun k => γ[r k, p k] {G | ε ≤
      |((diagonal fun i => √(s k i))ᵀ *
          (1 - gramProjector ((diagonal fun i => √(s k i)) * Matrix.of G)) *
          diagonal fun i => √(s k i)).trace / r k - κ k * p k / r k|}) atTop (𝓝 0) := by
  have hsum (k) : κ k * (∑ i, ((diagonal fun i => √(s k i)) *
      (diagonal fun i => √(s k i))ᵀ) i i / (s k i + κ k)) / r k = κ k * p k / r k := by
    rw [← hκ k]
    congr 2
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [diagonal_transpose, diagonal_mul_diagonal, diagonal_apply_eq,
      Real.mul_self_sqrt (hs0.le.trans (hs k i).1)]
  have hmem (k) : κ k * p k / r k ∈ Set.Icc 0 (max s1 0) := by
    refine ⟨div_nonneg (mul_nonneg (hκ0 k).le (Nat.cast_nonneg _)) (Nat.cast_nonneg _),
      div_le_of_le_mul₀ (Nat.cast_nonneg _) (le_max_right _ _) ?_⟩
    rw [← hκ k, Finset.mul_sum]
    refine (Finset.sum_le_card_nsmul _ _ (max s1 0) fun i _ => ?_).trans_eq
      (by rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm])
    have hsi := hs0.trans_le (hs k i).1
    rw [mul_div_assoc', div_le_iff₀ (add_pos hsi (hκ0 k)), mul_comm]
    exact mul_le_mul ((hs k i).2.trans (le_max_left _ _)) (le_add_of_nonneg_left hsi.le)
      (hκ0 k).le (le_max_right _ _)
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  obtain ⟨a, -, φ, hφ, ha⟩ := isCompact_Icc.tendsto_subseq fun k => hmem (ns k)
  refine ⟨φ, ?_⟩
  have hsub : Tendsto (fun k => ns (φ k)) atTop atTop := hns.comp hφ.tendsto_atTop
  have h := tendsto_measure_trace_residual_deviation (d := fun k => r (ns (φ k)))
    (r := fun k => p (ns (φ k))) (m := fun k => r (ns (φ k))) (ρ := ρ) (a := a) (h := max s1 0)
    (s0 := s0) (s1 := s1) hρ1 (fun k => hp0 _) (hr.comp hsub) (hratio.comp hsub)
    (fun k => s (ns (φ k))) hs0 (fun k => hs _) (fun k => diagonal fun i => √(s (ns (φ k)) i))
    (fun k j => by
      rw [dotProduct, Finset.sum_eq_single j (fun i _ hi => by
        rw [diagonal_apply_ne _ hi, mul_zero]) (by simp), diagonal_apply_eq,
        Real.mul_self_sqrt (hs0.le.trans (hs _ j).1)]
      exact (hs _ j).2.trans (le_max_left _ _))
    (fun k => κ (ns (φ k))) (fun k => hκ0 _) (fun k => hκ _)
    (by simpa only [hsum, Function.comp_def] using ha) (half_pos hε)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (.of_forall fun _ => zero_le) ?_
  have hclose := Metric.tendsto_nhds.1 ha _ (half_pos hε)
  filter_upwards [hclose] with k hk
  refine measure_mono fun G hG => ?_
  rw [Real.dist_eq] at hk
  rw [Set.mem_ofPred_eq] at hG ⊢
  have htri := abs_sub_le (((diagonal fun i => √(s (ns (φ k)) i))ᵀ *
    (1 - gramProjector ((diagonal fun i => √(s (ns (φ k)) i)) * Matrix.of G)) *
    diagonal fun i => √(s (ns (φ k)) i)).trace / r (ns (φ k))) a
    (κ (ns (φ k)) * p (ns (φ k)) / r (ns (φ k)))
  rw [abs_sub_comm a] at htri
  simp only [Function.comp_apply] at hk
  linarith

/-- Passing from the error per sample `t / p - κ` to the error per direction `t / r - κ p / r`,
when `p / r` is bounded below. -/
private lemma le_abs_sub_of_le_abs_div_sub {p r t κ c ε : ℝ} (hp : 0 < p) (hr : 0 < r)
    (hc : c ≤ p / r) (hε : 0 ≤ ε) (h : ε ≤ |t / p - κ|) : ε * c ≤ |t / r - κ * p / r| := by
  have e : t / r - κ * p / r = p / r * (t / p - κ) := by
    field_simp
  rw [e, abs_mul, abs_of_pos (div_pos hp hr), mul_comm ε]
  exact (mul_le_mul_of_nonneg_right hc hε).trans
    (mul_le_mul_of_nonneg_left h (div_pos hp hr).le)

/-- **The thermal variance in the proportional regime** (Zavatone-Veth, Proposition 12.6.1,
deterministic features). Let `p / r → ρ ∈ (0, 1)`, `K = U diag s Uᵀ` of rank `r` with `s` in
`[s₀, s₁]`, and `tr (K (K + κ)⁻¹) = p`. Then the zero temperature thermal variance per sample,
`𝐕[K, Zᵀ] / p`, is asymptotically `κ` in probability over the Gaussian data `Z`. -/
theorem tendsto_measure_thermalVariance_sub {p n r : ℕ → ℕ} {ρ s0 s1 : ℝ} (hρ0 : 0 < ρ)
    (hρ1 : ρ < 1) (hr : Tendsto r atTop atTop)
    (hratio : Tendsto (fun k => (p k : ℝ) / r k) atTop (𝓝 ρ)) (hs0 : 0 < s0)
    (K : ∀ k, Matrix (Fin (n k)) (Fin (n k)) ℝ) (κ : ℕ → ℝ)
    (hK : ∀ᶠ k in atTop, ∃ (U : Matrix (Fin (n k)) (Fin (r k)) ℝ) (s : Fin (r k) → ℝ),
      Uᵀ * U = 1 ∧ (∀ i, s i ∈ Set.Icc s0 s1) ∧ K k = U * diagonal s * Uᵀ)
    (hκ : ∀ᶠ k in atTop, 0 < κ k ∧ (K k * (K k + κ k • 1)⁻¹).trace = (p k : ℝ)) {ε : ℝ}
    (hε : 0 < ε) :
    Tendsto (fun k => γ[p k, n k] {Z | ε ≤ |𝐕[K k, (Matrix.of Z)ᵀ] / p k - κ k|}) atTop (𝓝 0) := by
  have hgt : ∀ᶠ k in atTop, ρ / 2 < (p k : ℝ) / r k :=
    hratio.eventually_const_lt (half_lt_self hρ0)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hK.and (hκ.and (hgt.and (hr.eventually_gt_atTop 0))))
  refine (tendsto_add_atTop_iff_nat N).1 ?_
  have hsh := tendsto_add_atTop_nat N
  have hk (k : ℕ) := hN (k + N) (Nat.le_add_left N k)
  choose U s hU hs hKf using fun k => (hk k).1
  have hp (k : ℕ) : 0 < p (k + N) := by
    refine Nat.pos_of_ne_zero fun h => ?_
    have := (hk k).2.2.1
    rw [h, Nat.cast_zero, zero_div] at this
    exact lt_asymm this (half_pos hρ0)
  have hsum (k : ℕ) : ∑ i, s k i / (s k i + κ (k + N)) = p (k + N) :=
    (lowRank_resolvent_statistics (hU k) (fun i => hs0.trans_le (hs k i).1) (hk k).2.1.1
      (hKf k) 0).1.symm.trans (hk k).2.1.2
  have h := tendsto_measure_trace_residual_sub (p := fun k => p (k + N))
    (r := fun k => r (k + N)) hρ1 hp (hr.comp hsh) (hratio.comp hsh) hs0 s hs
    (fun k => κ (k + N)) (fun k => (hk k).2.1.1) hsum (mul_pos hε (half_pos hρ0))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => zero_le)
    fun k => ?_
  refine (measure_mono fun Z hZ => ?_).trans (measure_frame_preimage_le (U k) (hU k) _)
  rw [Set.mem_ofPred_eq, thermalVariance_eq_trace_residual (hU k)
    (fun i => hs0.le.trans (hs k i).1) (hKf k)] at hZ
  have hG : Matrix.of (fun (j : Fin (r (k + N))) (i : Fin (p (k + N))) =>
      (Matrix.of Z * U k) i j) = (U k)ᵀ * (Matrix.of Z)ᵀ := by
    rw [← transpose_mul]
    rfl
  rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, hG]
  exact le_abs_sub_of_le_abs_div_sub (Nat.cast_pos.2 (hp k))
    (Nat.cast_pos.2 (hN (k + N) (Nat.le_add_left N k)).2.2.2) (hk k).2.2.1.le hε.le hZ

/-- **No thermal variance for rank at most the number of samples**, for almost every Gaussian
design: if `M Mᵀ = U diag s Uᵀ` has rank `r ≤ p`, the posterior variance of the Gibbs measure
tends to zero as `β → ∞` (the second case of (12.34)). -/
theorem ae_tendsto_integral_sq_tilted_linearModel_zero {p n r : ℕ} (hr : r ≤ p) {k : Type*}
    [Fintype k] (M : Matrix (Fin n) k ℝ) {U : Matrix (Fin n) (Fin r) ℝ} (hU : Uᵀ * U = 1)
    {s : Fin r → ℝ} (hs : ∀ i, 0 < s i) (hM : M * Mᵀ = U * diagonal s * Uᵀ) (y : Fin p → ℝ)
    (μ : (Fin p → Fin n → ℝ) → ℝ → Measure (EuclideanSpace ℝ k))
    (hμ : ∀ Z β, μ Z β = (stdGaussian (EuclideanSpace ℝ k)).tilted fun u =>
      -(β / 2) * ((y - (Matrix.of Z * M) *ᵥ u.ofLp) ⬝ᵥ (y - (Matrix.of Z * M) *ᵥ u.ofLp))) :
    ∀ᵐ Z ∂γ[p, n], Tendsto (fun β => ∫ u, (M *ᵥ (u - ∫ v, v ∂μ Z β).ofLp) ⬝ᵥ
      (M *ᵥ (u - ∫ v, v ∂μ Z β).ofLp) ∂μ Z β) atTop (𝓝 0) := by
  set A : Set (Fin r → Fin p → ℝ) :=
    {W | ¬ IsUnit (Matrix.of W * (Matrix.of W)ᵀ).det} with hA
  have hnull : γ[r, p] A = 0 := ae_iff.1 (ae_isUnit_det_mul_transpose_gaussianMatrix hr)
  have h := le_antisymm ((measure_frame_preimage_le (p := p) U hU A).trans_eq hnull) zero_le
  refine (measure_eq_zero_iff_ae_notMem.1 h).mono fun Z hZ => ?_
  have hG : Matrix.of (fun (j : Fin r) (i : Fin p) => (Matrix.of Z * U) i j) =
      Uᵀ * (Matrix.of Z)ᵀ := by
    rw [← transpose_mul]
    rfl
  rw [Set.mem_ofPred_eq, hA, Set.mem_ofPred_eq] at hZ
  rw [not_not, hG] at hZ
  refine tendsto_integral_sq_tilted_linearModel_zero M (Matrix.of Z)ᵀ y hs hM hZ (μ Z) fun β => ?_
  rw [transpose_transpose]
  exact hμ Z β

/-- **The thermal variance for deep random Gaussian layers** (Zavatone-Veth, Proposition 12.6.1,
the first case of (12.34)). If the narrowest width `n_l` is the only narrowest one and exceeds the
number `p` of samples, then outside a set of layers of vanishing probability the thermal variance
per sample is asymptotically `κ`, `tr (K (K + κ)⁻¹) = p`, uniformly in probability over the
data. -/
theorem exists_tendsto_measure_thermalVariance_layers {n : ℕ → ℕ → ℕ} {p : ℕ → ℕ} {α : ℕ → ℝ}
    {l u : ℕ} (hp : Tendsto p atTop atTop) (hα0 : ∀ j ≤ l + u, 0 < α j) (hα1 : 1 < α l)
    (hmin : ∀ j ≤ l + u, j ≠ l → α l < α j)
    (hratio : ∀ j ≤ l + u, Tendsto (fun k => (n k j : ℝ) / p k) atTop (𝓝 (α j)))
    (κ : ∀ k, (∀ ℓ : Fin l, Fin (n k (ℓ + 1)) → Fin (n k ℓ) → ℝ) ×
      (∀ ℓ : Fin u, Fin (n k (l + (ℓ + 1))) → Fin (n k (l + ℓ)) → ℝ) → ℝ)
    (hκ : ∀ k y, (∃ t : ℝ, 0 < t ∧ (𝐌[n k, l, u, y] * (𝐌[n k, l, u, y])ᵀ *
        (𝐌[n k, l, u, y] * (𝐌[n k, l, u, y])ᵀ + t • 1)⁻¹).trace = (p k : ℝ)) →
      0 < κ k y ∧ (𝐌[n k, l, u, y] * (𝐌[n k, l, u, y])ᵀ *
        (𝐌[n k, l, u, y] * (𝐌[n k, l, u, y])ᵀ + κ k y • 1)⁻¹).trace = (p k : ℝ)) :
    ∃ G : ∀ k, Set ((∀ ℓ : Fin l, Fin (n k (ℓ + 1)) → Fin (n k ℓ) → ℝ) ×
        (∀ ℓ : Fin u, Fin (n k (l + (ℓ + 1))) → Fin (n k (l + ℓ)) → ℝ)),
      Tendsto (fun k => ν[n k, l, u] (G k)ᶜ) atTop (𝓝 0) ∧
      ∀ ε > 0, Tendsto (fun k => ⨆ y ∈ G k, γ[p k, n k 0] {Z | ε ≤
        |𝐕[𝐌[n k, l, u, y] * (𝐌[n k, l, u, y])ᵀ, (Matrix.of Z)ᵀ] / p k - κ k y|})
        atTop (𝓝 0) := by
  obtain ⟨s0, s1, hs0, hG⟩ := exists_tendsto_measure_not_frame_layers (l := l) (u := u) hp hα0
    hmin hratio
  set G : ∀ k, Set ((∀ ℓ : Fin l, Fin (n k (ℓ + 1)) → Fin (n k ℓ) → ℝ) ×
      (∀ ℓ : Fin u, Fin (n k (l + (ℓ + 1))) → Fin (n k (l + ℓ)) → ℝ)) := fun k => {y |
    ∃ (U : Matrix (Fin (n k 0)) (Fin (n k l)) ℝ) (s : Fin (n k l) → ℝ), Uᵀ * U = 1 ∧
      (∀ i, s i ∈ Set.Icc s0 s1) ∧
      𝐌[n k, l, u, y] * (𝐌[n k, l, u, y])ᵀ = U * diagonal s * Uᵀ} with hGdef
  have hGc : Tendsto (fun k => ν[n k, l, u] (G k)ᶜ) atTop (𝓝 0) := hG
  refine ⟨G, hGc, fun ε hε => ?_⟩
  refine ENNReal.tendsto_biSup_of_forall_tendsto _ _ (fun _ _ => prob_le_one) fun y hy => ?_
  have hl : l ≤ l + u := Nat.le_add_right l u
  have hrat : Tendsto (fun k => (p k : ℝ) / n k l) atTop (𝓝 (α l)⁻¹) := by
    simpa only [inv_div] using (hratio l hl).inv₀ (hα0 l hl).ne'
  have hα1' : (α l)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hα1
  have htop : Tendsto (fun k => n k l) atTop atTop := by
    refine tendsto_natCast_atTop_iff.1 (((hratio l hl).pos_mul_atTop (hα0 l hl)
      (tendsto_natCast_atTop_atTop.comp hp)).congr' ?_)
    filter_upwards [hp.eventually_gt_atTop 0] with k hk
    exact div_mul_cancel₀ _ (Nat.cast_ne_zero.2 hk.ne')
  have hne := hGc.eventually_lt_const one_pos
  have hframe : ∀ᶠ k in atTop, ∃ (U : Matrix (Fin (n k 0)) (Fin (n k l)) ℝ)
      (s : Fin (n k l) → ℝ), Uᵀ * U = 1 ∧ (∀ i, s i ∈ Set.Icc s0 s1) ∧
      𝐌[n k, l, u, y k] * (𝐌[n k, l, u, y k])ᵀ = U * diagonal s * Uᵀ := by
    refine (hy.and hne).mono fun k h => h.1 (Set.ne_empty_iff_nonempty.1 fun he => ?_)
    have h2 := h.2
    rw [he, Set.compl_empty, measure_univ] at h2
    exact lt_irrefl _ h2
  refine tendsto_measure_thermalVariance_sub (p := p) (n := fun k => n k 0)
    (r := fun k => n k l) (inv_pos.2 (hα0 l hl)) hα1' htop hrat hs0
    (fun k => 𝐌[n k, l, u, y k] * (𝐌[n k, l, u, y k])ᵀ) (fun k => κ k (y k)) hframe ?_ hε
  filter_upwards [hframe, hrat.eventually_lt_const hα1', hp.eventually_gt_atTop 0,
    htop.eventually_gt_atTop 0] with k ⟨U, s, hU, hs, hM⟩ hlt hp0 hn0
  have hpos (i : Fin (n k l)) : 0 < s i := hs0.trans_le (hs i).1
  obtain ⟨t, ⟨ht, hsum⟩, -⟩ := existsUnique_sum_div_add_eq (n := (p k : ℝ)) hpos
    (Nat.cast_pos.2 hp0) (by
      rw [Fintype.card_fin]
      exact_mod_cast (div_lt_one (Nat.cast_pos.2 hn0)).1 hlt)
  exact hκ k (y k) ⟨t, ht, (lowRank_resolvent_statistics hU hpos ht hM 0).1.trans hsum⟩

/-- Outside a set of layers of vanishing probability, the ridge parameter with `p` degrees of
freedom exists and is within `η` of `α₀ ∏ (1 - 1 / α_j)`. -/
private lemma exists_ridgeParameter_layers {n : ℕ → ℕ → ℕ} {p : ℕ → ℕ} {α : ℕ → ℝ} {l u : ℕ}
    (hp : Tendsto p atTop atTop) (hα : ∀ j ≤ l + u, 1 < α j)
    (hmin : ∀ j ≤ l + u, j ≠ l → α l < α j)
    (hratio : ∀ j ≤ l + u, Tendsto (fun k => (n k j : ℝ) / p k) atTop (𝓝 (α j))) {η : ℝ}
    (hη : 0 < η) :
    ∃ F : ∀ k, Set ((∀ ℓ : Fin l, Fin (n k (ℓ + 1)) → Fin (n k ℓ) → ℝ) ×
        (∀ ℓ : Fin u, Fin (n k (l + (ℓ + 1))) → Fin (n k (l + ℓ)) → ℝ)),
      Tendsto (fun k => ν[n k, l, u] (F k)ᶜ) atTop (𝓝 0) ∧
      ∀ᶠ k in atTop, ∀ y ∈ F k, (∃ t : ℝ, 0 < t ∧ (𝐌[n k, l, u, y] * (𝐌[n k, l, u, y])ᵀ *
          (𝐌[n k, l, u, y] * (𝐌[n k, l, u, y])ᵀ + t • 1)⁻¹).trace = (p k : ℝ)) ∧
        ∀ t : ℝ, 0 < t → (𝐌[n k, l, u, y] * (𝐌[n k, l, u, y])ᵀ *
            (𝐌[n k, l, u, y] * (𝐌[n k, l, u, y])ᵀ + t • 1)⁻¹).trace = (p k : ℝ) →
          |t - α 0 * ∏ j ∈ Finset.range (l + u + 1), (1 - (α j)⁻¹)| < η := by
  have hl : l ≤ l + u := Nat.le_add_right l u
  have hα0 (j : ℕ) (hj : j ≤ l + u) : 0 < α j := one_pos.trans (hα j hj)
  obtain ⟨s0, s1, hs0, hframe⟩ := exists_tendsto_measure_not_frame_layers (l := l) (u := u) hp hα0
    hmin hratio
  choose g hg hprod using fun k => exists_measurePreserving_join_matrixProduct (n k) l u
  have hfar := tendsto_measureReal_ridgeParameter_gaussianProduct (L := l + u) hp hα hratio hη
  set T := α 0 * ∏ j ∈ Finset.range (l + u + 1), (1 - (α j)⁻¹)
  set B : ∀ k, Set (∀ ℓ : Fin (l + u), Fin (n k (ℓ + 1)) → Fin (n k ℓ) → ℝ) := fun k =>
    {X | ∃ t : ℝ, 0 < t ∧ ((matrixProduct (n k) (l + u) X)ᵀ * matrixProduct (n k) (l + u) X *
      ((matrixProduct (n k) (l + u) X)ᵀ * matrixProduct (n k) (l + u) X + t • 1)⁻¹).trace =
        (p k : ℝ) ∧ η ≤ |t - T|}
  have hM (k y) : 𝐌[n k, l, u, y] * (𝐌[n k, l, u, y])ᵀ =
      (matrixProduct (n k) (l + u) (g k y))ᵀ * matrixProduct (n k) (l + u) (g k y) := by
    rw [hprod, ← transpose_mul, transpose_transpose]
  have hB : Tendsto (fun k => ν[n k, l, u] (g k ⁻¹' B k)) atTop (𝓝 0) := by
    have h := ENNReal.tendsto_ofReal hfar
    rw [ENNReal.ofReal_zero] at h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => zero_le)
      fun k => ?_
    refine (Measure.le_map_apply (hg k).aemeasurable _).trans_eq ?_
    rw [(hg k).map_eq, ofReal_measureReal]
  set E : ∀ k, Set ((∀ ℓ : Fin l, Fin (n k (ℓ + 1)) → Fin (n k ℓ) → ℝ) ×
      (∀ ℓ : Fin u, Fin (n k (l + (ℓ + 1))) → Fin (n k (l + ℓ)) → ℝ)) := fun k => {y |
    ∃ (U : Matrix (Fin (n k 0)) (Fin (n k l)) ℝ) (s : Fin (n k l) → ℝ), Uᵀ * U = 1 ∧
      (∀ i, s i ∈ Set.Icc s0 s1) ∧ 𝐌[n k, l, u, y] * (𝐌[n k, l, u, y])ᵀ = U * diagonal s * Uᵀ}
  have hE : Tendsto (fun k => ν[n k, l, u] (E k)ᶜ) atTop (𝓝 0) := hframe
  refine ⟨fun k => E k ∩ (g k ⁻¹' B k)ᶜ, ?_, ?_⟩
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using hE.add hB) (fun _ => zero_le) fun k => ?_
    rw [Set.compl_inter, compl_compl]
    exact measure_union_le _ _
  filter_upwards [hp.eventually_gt_atTop 0,
    (hratio l hl).eventually_const_lt (hα l hl)] with k hp0 hlt y ⟨⟨U, s, hU, hs, hUs⟩, hyB⟩
  have hpos (i : Fin (n k l)) : 0 < s i := hs0.trans_le (hs i).1
  have hpR : (0 : ℝ) < p k := Nat.cast_pos.2 hp0
  obtain ⟨t, ⟨ht, hsum⟩, -⟩ := existsUnique_sum_div_add_eq (n := (p k : ℝ)) hpos hpR (by
    rw [Fintype.card_fin]
    exact (one_lt_div hpR).1 hlt)
  refine ⟨⟨t, ht, (lowRank_resolvent_statistics hU hpos ht hUs 0).1.trans hsum⟩,
    fun t' ht' htr => lt_of_not_ge fun hge => hyB ⟨t', ht', ?_, hge⟩⟩
  rw [← hM]
  exact htr

/-- From `t / p ≈ κ ≈ T` and `p / n ≈ a⁻¹` to `t / n ≈ T a⁻¹`. -/
private lemma abs_div_sub_mul_inv_lt {t p n κ T a ε : ℝ} (hp : 0 < p) (hpn : p ≤ n)
    (h1 : |t / p - κ| < ε / 3) (h2 : |κ - T| < ε / 3) (h3 : |p / n - a⁻¹| * |T| < ε / 3) :
    |t / n - T * a⁻¹| < ε := by
  have hn : 0 < n := hp.trans_le hpn
  have hq : |p / n| ≤ 1 := by
    rw [abs_of_pos (div_pos hp hn)]
    exact (div_le_one hn).2 hpn
  have e : t / n - T * a⁻¹ = p / n * (t / p - κ) + p / n * (κ - T) + (p / n - a⁻¹) * T := by
    field_simp
    ring
  rw [e]
  refine (abs_add_three _ _ _).trans_lt ?_
  rw [abs_mul, abs_mul, abs_mul]
  have b1 := mul_le_of_le_one_left (abs_nonneg (t / p - κ)) hq
  have b2 := mul_le_of_le_one_left (abs_nonneg (κ - T)) hq
  linarith

/-- **The thermal term of the Gibbs estimator for deep linear random features** (Zavatone-Veth,
(12.34) with unstructured weights). Under the assumptions of
`exists_tendsto_measure_thermalVariance_layers`, the thermal variance per input direction tends to
`∏_(j ≤ l + u) (1 - 1 / α_j)`, in probability over the layers and the data. -/
theorem exists_tendsto_measure_thermalVariance_div_layers {n : ℕ → ℕ → ℕ} {p : ℕ → ℕ}
    {α : ℕ → ℝ} {l u : ℕ} (hp : Tendsto p atTop atTop) (hα : ∀ j ≤ l + u, 1 < α j)
    (hmin : ∀ j ≤ l + u, j ≠ l → α l < α j)
    (hratio : ∀ j ≤ l + u, Tendsto (fun k => (n k j : ℝ) / p k) atTop (𝓝 (α j))) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ G : ∀ k, Set ((∀ ℓ : Fin l, Fin (n k (ℓ + 1)) → Fin (n k ℓ) → ℝ) ×
        (∀ ℓ : Fin u, Fin (n k (l + (ℓ + 1))) → Fin (n k (l + ℓ)) → ℝ)),
      Tendsto (fun k => ν[n k, l, u] (G k)ᶜ) atTop (𝓝 0) ∧
      Tendsto (fun k => ⨆ y ∈ G k, γ[p k, n k 0] {Z | ε ≤
        |𝐕[𝐌[n k, l, u, y] * (𝐌[n k, l, u, y])ᵀ, (Matrix.of Z)ᵀ] / n k 0 -
          ∏ j ∈ Finset.range (l + u + 1), (1 - (α j)⁻¹)|}) atTop (𝓝 0) := by
  set T := α 0 * ∏ j ∈ Finset.range (l + u + 1), (1 - (α j)⁻¹) with hT
  have hα0 (j : ℕ) (hj : j ≤ l + u) : 0 < α j := one_pos.trans (hα j hj)
  set κ : ∀ k, (∀ ℓ : Fin l, Fin (n k (ℓ + 1)) → Fin (n k ℓ) → ℝ) ×
      (∀ ℓ : Fin u, Fin (n k (l + (ℓ + 1))) → Fin (n k (l + ℓ)) → ℝ) → ℝ := fun k y =>
    Classical.epsilon fun t => 0 < t ∧ (𝐌[n k, l, u, y] * (𝐌[n k, l, u, y])ᵀ *
      (𝐌[n k, l, u, y] * (𝐌[n k, l, u, y])ᵀ + t • 1)⁻¹).trace = (p k : ℝ) with hκdef
  have hκ k y (h : ∃ t : ℝ, 0 < t ∧ (𝐌[n k, l, u, y] * (𝐌[n k, l, u, y])ᵀ *
        (𝐌[n k, l, u, y] * (𝐌[n k, l, u, y])ᵀ + t • 1)⁻¹).trace = (p k : ℝ)) :
      0 < κ k y ∧ (𝐌[n k, l, u, y] * (𝐌[n k, l, u, y])ᵀ *
        (𝐌[n k, l, u, y] * (𝐌[n k, l, u, y])ᵀ + κ k y • 1)⁻¹).trace = (p k : ℝ) :=
    Classical.epsilon_spec h
  obtain ⟨G, hG, hsup⟩ := exists_tendsto_measure_thermalVariance_layers (l := l) (u := u) hp hα0
    (hα l (Nat.le_add_right l u)) hmin hratio κ hκ
  obtain ⟨F, hF, hFκ⟩ := exists_ridgeParameter_layers (l := l) (u := u) hp hα hmin hratio
    (div_pos hε three_pos)
  refine ⟨fun k => G k ∩ F k, ?_, ?_⟩
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using hG.add hF) (fun _ => zero_le) fun k => ?_
    rw [Set.compl_inter]
    exact measure_union_le _ _
  have h0 : 0 ≤ (α 0)⁻¹ := inv_nonneg.2 (hα0 0 (Nat.zero_le _)).le
  have hstar : Tendsto (fun k => (p k : ℝ) / n k 0) atTop (𝓝 (α 0)⁻¹) := by
    simpa only [inv_div] using (hratio 0 (Nat.zero_le _)).inv₀ (hα0 0 (Nat.zero_le _)).ne'
  have hsmall : ∀ᶠ k in atTop, |(p k : ℝ) / n k 0 - (α 0)⁻¹| * |T| < ε / 3 := by
    refine Tendsto.eventually_lt_const (div_pos hε three_pos) ?_
    simpa using (hstar.sub_const (α 0)⁻¹).abs.mul_const |T|
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (hsup _ (div_pos hε three_pos)) (.of_forall fun _ => zero_le) ?_
  filter_upwards [hFκ, hsmall, hp.eventually_gt_atTop 0,
    (hratio 0 (Nat.zero_le _)).eventually_const_lt (hα 0 (Nat.zero_le _))] with k hk h3 hp0 hlt
  refine iSup₂_le fun y hy => le_iSup₂_of_le y hy.1 (measure_mono fun Z hZ => ?_)
  obtain ⟨⟨t, ht, htr⟩, hclose⟩ := hk y hy.2
  have hκy := hclose _ (hκ k y ⟨t, ht, htr⟩).1 (hκ k y ⟨t, ht, htr⟩).2
  rw [Set.mem_ofPred_eq] at hZ ⊢
  refine le_of_not_gt fun hsmallZ => hZ.not_gt ?_
  have hpR : (0 : ℝ) < p k := Nat.cast_pos.2 hp0
  have hn : (0 : ℝ) < n k 0 := by
    refine Nat.cast_pos.2 (Nat.pos_of_ne_zero fun h => ?_)
    rw [h, Nat.cast_zero, zero_div] at hlt
    exact lt_asymm hlt one_pos
  have e : T * (α 0)⁻¹ = ∏ j ∈ Finset.range (l + u + 1), (1 - (α j)⁻¹) := by
    rw [hT, mul_comm (α 0), mul_inv_cancel_right₀ (hα0 0 (Nat.zero_le _)).ne']
  rw [← e]
  exact abs_div_sub_mul_inv_lt hpR ((one_lt_div hpR).1 hlt).le hsmallZ hκy h3

end LinearRegression.DoubleDescent
