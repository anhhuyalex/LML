/-
Copyright (c) 2026 Anh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anh Nguyen
-/
module

public import LeanMachineLearning.ForMathlib.LinearAlgebra.Matrix.RidgeResolvent
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.GaussianGram
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.MultivariateGaussianTilted
public import Mathlib.MeasureTheory.Measure.Tilted
public import Mathlib.Probability.Distributions.Gaussian.Fernique
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

/-!
# The posterior of a Gaussian linear model

A standard Gaussian prior on `u` and observations `y = A u + noise`, the noise having variance
`1 / β` in each coordinate, give the Gibbs measure proportional to
`exp (-(β / 2) |y - A u|²)` times the prior. It is the Gaussian with covariance
`Σ = (1 + β Aᵀ A)⁻¹` and mean `β Σ Aᵀ y`.

## Main results

* `ProbabilityTheory.map_mulVec_tilted_stdGaussian_sq_residual`: the predictive law of further
  linear outputs, in the dual form indexed by the observations.
* `ProbabilityTheory.integral_mulVec_mul_mulVec_tilted_stdGaussian_sq_residual`: their posterior
  second moments.
* `ProbabilityTheory.tilted_stdGaussian_sq_residual_eq_multivariateGaussian`: the posterior.
* `ProbabilityTheory.integral_sq_mulVec_sub_multivariateGaussian`: the posterior variance of a
  linear image, `E |M (u - m)|² = tr (M Σ Mᵀ)`.
* `ProbabilityTheory.integral_sq_sub_mulVec_multivariateGaussian`: its bias-variance
  decomposition.
-/

public section

open MeasureTheory Matrix Real
open scoped InnerProductSpace

namespace ProbabilityTheory

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]

/-- Completing the square: the log density of the posterior of a Gaussian linear model is that of
the Gaussian with covariance `P⁻¹`, `P = 1 + β Aᵀ A`, up to a constant. -/
private lemma neg_sq_residual_eq {A : Matrix κ ι ℝ} {β : ℝ} {P : Matrix ι ι ℝ}
    (hP : P = 1 + β • (Aᵀ * A)) (y : κ → ℝ) (u m : ι → ℝ) (hm : P *ᵥ m = β • (Aᵀ *ᵥ y)) :
    -(u ⬝ᵥ u) / 2 + -(β / 2) * ((y - A *ᵥ u) ⬝ᵥ (y - A *ᵥ u)) =
      -((1 / 2) * ((u - m) ⬝ᵥ (P *ᵥ (u - m)))) +
        (m ⬝ᵥ (P *ᵥ m) - β * (y ⬝ᵥ y)) / 2 := by
  have hPT : Pᵀ = P := by
    rw [hP, transpose_add, transpose_one]
    rw [transpose_smul, transpose_mul, transpose_transpose]
  have hum : m ⬝ᵥ (P *ᵥ u) = u ⬝ᵥ (P *ᵥ m) := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hPT, dotProduct_comm]
  have hA (v : ι → ℝ) (w : κ → ℝ) : v ⬝ᵥ (Aᵀ *ᵥ w) = (A *ᵥ v) ⬝ᵥ w := by
    rw [dotProduct_mulVec, vecMul_transpose]
  have huu : u ⬝ᵥ (P *ᵥ u) = u ⬝ᵥ u + β * ((A *ᵥ u) ⬝ᵥ (A *ᵥ u)) := by
    rw [hP, add_mulVec, one_mulVec]
    rw [dotProduct_add, smul_mulVec, dotProduct_smul]
    rw [← mulVec_mulVec, hA, smul_eq_mul]
  have hu : u ⬝ᵥ (P *ᵥ m) = β * ((A *ᵥ u) ⬝ᵥ y) := by
    rw [hm, dotProduct_smul, hA, smul_eq_mul]
  have e : (u - m) ⬝ᵥ (P *ᵥ (u - m)) =
      u ⬝ᵥ (P *ᵥ u) - 2 * (u ⬝ᵥ (P *ᵥ m)) + m ⬝ᵥ (P *ᵥ m) := by
    simp only [mulVec_sub, sub_dotProduct, dotProduct_sub, hum]
    ring
  rw [e, huu, hu]
  simp only [sub_dotProduct, dotProduct_sub, dotProduct_comm y (A *ᵥ u)]
  ring

/-- **The posterior of a Gaussian linear model.** Tilting the standard Gaussian by
`-(β / 2) |y - A u|²` gives the Gaussian with covariance `Σ = (1 + β Aᵀ A)⁻¹` and mean
`β Σ Aᵀ y`. -/
theorem tilted_stdGaussian_sq_residual_eq_multivariateGaussian (A : Matrix κ ι ℝ) (y : κ → ℝ)
    {β : ℝ} (hβ : 0 ≤ β) :
    ((stdGaussian (EuclideanSpace ℝ ι)).tilted fun u =>
        -(β / 2) * ((y - A *ᵥ u.ofLp) ⬝ᵥ (y - A *ᵥ u.ofLp))) =
      multivariateGaussian (WithLp.toLp 2 (β • ((1 + β • (Aᵀ * A))⁻¹ *ᵥ (Aᵀ *ᵥ y))))
        (1 + β • (Aᵀ * A))⁻¹ := by
  set P := 1 + β • (Aᵀ * A) with hP
  have hPpd : P.PosDef := by
    refine PosDef.one.add_posSemidef (PosSemidef.smul ?_ hβ)
    simpa using posSemidef_conjTranspose_mul_self A
  set m : ι → ℝ := β • (P⁻¹ *ᵥ (Aᵀ *ᵥ y)) with hm
  have hPm : P *ᵥ m = β • (Aᵀ *ᵥ y) := by
    rw [hm, mulVec_smul, mulVec_mulVec]
    rw [mul_nonsing_inv _ (P.isUnit_iff_isUnit_det.1 hPpd.isUnit), one_mulVec]
  have h0 : stdGaussian (EuclideanSpace ℝ ι) =
      (volume : Measure (EuclideanSpace ℝ ι)).tilted fun z => -(z.ofLp ⬝ᵥ z.ofLp) / 2 := by
    rw [← multivariateGaussian_zero_one, multivariateGaussian_eq_tilted_volume 0 PosDef.one]
    refine congrArg _ (funext fun z => ?_)
    rw [sub_zero, inv_one, one_mulVec]
    ring
  have hint : Integrable (fun z : EuclideanSpace ℝ ι => exp (-(z.ofLp ⬝ᵥ z.ofLp) / 2)) := by
    by_contra h
    exact IsProbabilityMeasure.ne_zero (stdGaussian (EuclideanSpace ℝ ι))
      (h0.trans (tilted_of_not_integrable h))
  rw [multivariateGaussian_eq_tilted_volume _ hPpd.inv,
    nonsing_inv_nonsing_inv _ (P.isUnit_iff_isUnit_det.1 hPpd.isUnit), h0, tilted_tilted hint]
  set f : EuclideanSpace ℝ ι → ℝ := fun z =>
    -((1 / 2) * ((z - WithLp.toLp 2 m).ofLp ⬝ᵥ P *ᵥ (z - WithLp.toLp 2 m).ofLp)) with hf
  set c : ℝ := (m ⬝ᵥ (P *ᵥ m) - β * (y ⬝ᵥ y)) / 2
  have hsum : ((fun z : EuclideanSpace ℝ ι => -(z.ofLp ⬝ᵥ z.ofLp) / 2) + fun u =>
      -(β / 2) * ((y - A *ᵥ u.ofLp) ⬝ᵥ (y - A *ᵥ u.ofLp))) = f + fun _ => c := by
    funext z
    exact neg_sq_residual_eq hP y z.ofLp m hPm
  have hfint : Integrable (fun z => exp (f z)) := by
    have h := multivariateGaussian_eq_tilted_volume (WithLp.toLp 2 m) hPpd.inv
    rw [nonsing_inv_nonsing_inv _ (P.isUnit_iff_isUnit_det.1 hPpd.isUnit)] at h
    by_contra hni
    exact IsProbabilityMeasure.ne_zero (multivariateGaussian (WithLp.toLp 2 m) P⁻¹)
      (h.trans (tilted_of_not_integrable hni))
  have := isProbabilityMeasure_tilted hfint
  rw [hsum, ← tilted_tilted hfint, tilted_const]

/-! ### The posterior in the dual form

With `W = (β⁻¹ + A Aᵀ)⁻¹`, indexed by the observations, the posterior mean is `Aᵀ W y` and the
posterior covariance is `1 - Aᵀ W A`. -/

/-- **The posterior mean in the dual form**: `β (1 + β Aᵀ A)⁻¹ Aᵀ y = Aᵀ (β⁻¹ + A Aᵀ)⁻¹ y`. -/
theorem smul_inv_one_add_mulVec_transpose_mulVec [DecidableEq κ] (A : Matrix κ ι ℝ) (y : κ → ℝ)
    {β : ℝ} (hβ : 0 < β) :
    β • ((1 + β • (Aᵀ * A))⁻¹ *ᵥ (Aᵀ *ᵥ y)) = Aᵀ *ᵥ ((β⁻¹ • 1 + A * Aᵀ)⁻¹ *ᵥ y) := by
  set N := β⁻¹ • 1 + A * Aᵀ with hN
  have hpd : N.PosDef := (PosDef.one.smul (inv_pos.2 hβ)).add_posSemidef
    (by simpa using posSemidef_self_mul_conjTranspose A)
  have hN' : IsUnit N.det := N.isUnit_iff_isUnit_det.1 hpd.isUnit
  have h : (1 + β • (Aᵀ * A))⁻¹ * Aᵀ = β⁻¹ • (Aᵀ * N⁻¹) := by
    rw [inv_one_add_smul_transpose_mul_self A hβ, ← hN, Matrix.sub_mul, Matrix.one_mul]
    have : Aᵀ * N⁻¹ * A * Aᵀ = Aᵀ - β⁻¹ • (Aᵀ * N⁻¹) := by
      rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc N⁻¹]
      have e : N⁻¹ * A * Aᵀ = 1 - β⁻¹ • N⁻¹ := by
        rw [Matrix.mul_assoc]
        have h1 : N⁻¹ * (β⁻¹ • 1 + A * Aᵀ) = 1 := nonsing_inv_mul _ hN'
        rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one] at h1
        exact eq_sub_of_add_eq' h1
      rw [e, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul]
    rw [this, sub_sub_cancel]
  rw [mulVec_mulVec, h, smul_mulVec]
  rw [smul_inv_smul₀ hβ.ne', mulVec_mulVec]

omit [DecidableEq ι] in
/-- The predictive covariance `B Bᵀ - (B Aᵀ) (β⁻¹ + A Aᵀ)⁻¹ (A Bᵀ)` is positive semidefinite. -/
theorem posSemidef_mul_transpose_sub_dual [DecidableEq κ] {α : Type*} [Finite α]
    (A : Matrix κ ι ℝ) (B : Matrix α ι ℝ) {β : ℝ} (hβ : 0 < β) :
    (B * Bᵀ - B * Aᵀ * (β⁻¹ • 1 + A * Aᵀ)⁻¹ * (A * Bᵀ)).PosSemidef := by
  classical
  have := Fintype.ofFinite α
  have hpd : (1 + β • (Aᵀ * A)).PosDef := PosDef.one.add_posSemidef (PosSemidef.smul
    (by simpa using posSemidef_conjTranspose_mul_self A) hβ.le)
  have e : B * Bᵀ - B * Aᵀ * (β⁻¹ • 1 + A * Aᵀ)⁻¹ * (A * Bᵀ) =
      B * (1 + β • (Aᵀ * A))⁻¹ * Bᵀ := by
    rw [inv_one_add_smul_transpose_mul_self A hβ, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.mul_one]
    simp only [Matrix.mul_assoc]
  rw [e]
  simpa using hpd.inv.posSemidef.mul_mul_conjTranspose_same B

omit [DecidableEq ι] in
/-- **The predictive law of a Gaussian linear model.** Under the posterior, the outputs `B u` on
further inputs are Gaussian with mean `B Aᵀ W y` and covariance `B Bᵀ - (B Aᵀ) W (A Bᵀ)`. No
condition on the joint design is needed. -/
theorem map_mulVec_tilted_stdGaussian_sq_residual [DecidableEq κ] {α : Type*} [Fintype α]
    [DecidableEq α] (A : Matrix κ ι ℝ) (B : Matrix α ι ℝ) (y : κ → ℝ) {β : ℝ} (hβ : 0 < β) :
    ((stdGaussian (EuclideanSpace ℝ ι)).tilted fun u =>
        -(β / 2) * ((y - A *ᵥ u.ofLp) ⬝ᵥ (y - A *ᵥ u.ofLp))).map
          (fun u => WithLp.toLp 2 (B *ᵥ u.ofLp)) =
      multivariateGaussian (WithLp.toLp 2 ((B * Aᵀ) *ᵥ ((β⁻¹ • 1 + A * Aᵀ)⁻¹ *ᵥ y)))
        (B * Bᵀ - B * Aᵀ * (β⁻¹ • 1 + A * Aᵀ)⁻¹ * (A * Bᵀ)) := by
  classical
  have hpd : (1 + β • (Aᵀ * A)).PosDef := PosDef.one.add_posSemidef (PosSemidef.smul
    (by simpa using posSemidef_conjTranspose_mul_self A) hβ.le)
  rw [tilted_stdGaussian_sq_residual_eq_multivariateGaussian A y hβ.le,
    map_mulVec_multivariateGaussian _ _ hpd.inv.posSemidef,
    smul_inv_one_add_mulVec_transpose_mulVec A y hβ]
  rw [WithLp.ofLp_toLp, mulVec_mulVec _ B Aᵀ, inv_one_add_smul_transpose_mul_self A hβ]
  congr 1
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one]
  simp only [Matrix.mul_assoc]

omit [DecidableEq ι] in
/-- **The posterior second moments of the outputs**:
`E (B u)ₐ (B u)_b = (B Bᵀ + (B Aᵀ) (W y yᵀ W - W) (A Bᵀ))ₐ_b`. -/
theorem integral_mulVec_mul_mulVec_tilted_stdGaussian_sq_residual [DecidableEq κ] {α : Type*}
    [Finite α] (A : Matrix κ ι ℝ) (B : Matrix α ι ℝ) (y : κ → ℝ) {β : ℝ}
    (hβ : 0 < β) (a b : α) :
    ∫ u, (B *ᵥ u.ofLp) a * (B *ᵥ u.ofLp) b
        ∂((stdGaussian (EuclideanSpace ℝ ι)).tilted fun u =>
          -(β / 2) * ((y - A *ᵥ u.ofLp) ⬝ᵥ (y - A *ᵥ u.ofLp))) =
      (B * Bᵀ + B * Aᵀ *
        (vecMulVec ((β⁻¹ • 1 + A * Aᵀ)⁻¹ *ᵥ y) ((β⁻¹ • 1 + A * Aᵀ)⁻¹ *ᵥ y) -
          (β⁻¹ • 1 + A * Aᵀ)⁻¹) * (A * Bᵀ) : Matrix α α ℝ) a b := by
  classical
  have := Fintype.ofFinite α
  set W := (β⁻¹ • 1 + A * Aᵀ)⁻¹ with hW
  set m := (B * Aᵀ) *ᵥ (W *ᵥ y) with hm
  set C := B * Bᵀ - B * Aᵀ * W * (A * Bᵀ) with hC
  have hmap := map_mulVec_tilted_stdGaussian_sq_residual A B y hβ
  rw [← hW, ← hm, ← hC] at hmap
  have hCpsd : C.PosSemidef := posSemidef_mul_transpose_sub_dual A B hβ
  have hWT : Wᵀ = W := by
    rw [hW, transpose_nonsing_inv, transpose_add, transpose_smul]
    rw [transpose_one, transpose_mul, transpose_transpose]
  have hmT : vecMulVec m m = B * Aᵀ * vecMulVec (W *ᵥ y) (W *ᵥ y) * (A * Bᵀ) := by
    rw [mul_vecMulVec, vecMulVec_mul, ← hm, ← mulVec_transpose]
    rw [transpose_mul, transpose_transpose, ← hm]
  have key : ∫ v, v a * v b ∂multivariateGaussian (WithLp.toLp 2 m) C = C a b + m a * m b := by
    have hL (i : α) : MemLp (fun v : EuclideanSpace ℝ α => v i) 2
        (multivariateGaussian (WithLp.toLp 2 m) C) :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).comp_memLp'
        (IsGaussian.memLp_two_id (μ := multivariateGaussian (WithLp.toLp 2 m) C))
    have hmean (i : α) : ∫ v, v i ∂multivariateGaussian (WithLp.toLp 2 m) C = m i := by
      have h := (EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_id_comm
        (IsGaussian.integrable_id (μ := multivariateGaussian (WithLp.toLp 2 m) C))
      rw [integral_id_multivariateGaussian] at h
      simp
    have h := covariance_eq_sub (hL a) (hL b)
    rw [covariance_eval_multivariateGaussian hCpsd, hmean, hmean] at h
    simp only [Pi.mul_apply] at h
    linarith
  calc _ = ∫ v, v a * v b ∂multivariateGaussian (WithLp.toLp 2 m) C := by
        rw [← hmap, integral_map (by fun_prop) (by fun_prop)]
    _ = _ := by
        rw [key, Matrix.mul_sub, Matrix.sub_mul, ← hmT]
        simp only [hC, Matrix.add_apply, Matrix.sub_apply, vecMulVec_apply]
        ring

omit [DecidableEq ι] in
/-- **The predictive characteristic function** of a Gaussian linear model. -/
theorem integral_exp_inner_mul_I_tilted_stdGaussian_sq_residual [DecidableEq κ] {α : Type*}
    [Fintype α] (A : Matrix κ ι ℝ) (B : Matrix α ι ℝ) (y : κ → ℝ) {β : ℝ} (hβ : 0 < β)
    (j : EuclideanSpace ℝ α) :
    ∫ u, Complex.exp (⟪WithLp.toLp 2 (B *ᵥ u.ofLp), j⟫_ℝ * Complex.I)
        ∂((stdGaussian (EuclideanSpace ℝ ι)).tilted fun u =>
          -(β / 2) * ((y - A *ᵥ u.ofLp) ⬝ᵥ (y - A *ᵥ u.ofLp))) =
      Complex.exp
        (⟪WithLp.toLp 2 ((B * Aᵀ) *ᵥ ((β⁻¹ • 1 + A * Aᵀ)⁻¹ *ᵥ y)), j⟫_ℝ * Complex.I -
          j.ofLp ⬝ᵥ (B * Bᵀ - B * Aᵀ * (β⁻¹ • 1 + A * Aᵀ)⁻¹ * (A * Bᵀ)) *ᵥ j.ofLp / 2) := by
  classical
  have h := charFun_multivariateGaussian
    (μ := WithLp.toLp 2 ((B * Aᵀ) *ᵥ ((β⁻¹ • 1 + A * Aᵀ)⁻¹ *ᵥ y)))
    (posSemidef_mul_transpose_sub_dual A B hβ) j
  rw [← map_mulVec_tilted_stdGaussian_sq_residual A B y hβ, charFun_apply,
    integral_map (by fun_prop) (by fun_prop), real_inner_comm _ j] at h
  exact h

/-- **The variance of a linear image of a Gaussian vector**: `E |M (u - m)|² = tr (M Σ Mᵀ)`. -/
theorem integral_sq_mulVec_sub_multivariateGaussian {α : Type*} [Fintype α] (M : Matrix α ι ℝ)
    (m : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosSemidef) :
    ∫ u, (M *ᵥ (u - m).ofLp) ⬝ᵥ (M *ᵥ (u - m).ofLp) ∂multivariateGaussian m S =
      (M * S * Mᵀ).trace := by
  set t : α → EuclideanSpace ℝ ι := fun a => WithLp.toLp 2 (M a) with ht
  have hco (a : α) (u : EuclideanSpace ℝ ι) : (M *ᵥ (u - m).ofLp) a = ⟪t a, u⟫_ℝ - ⟪t a, m⟫_ℝ := by
    rw [← inner_sub_right, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
      dotProduct_comm]
    rfl
  have hlaw (a : α) := measurePreserving_inner_multivariateGaussian (μ := m) hS (t a)
  have hmem (a : α) : MemLp (fun u => ⟪t a, u⟫_ℝ - ⟪t a, m⟫_ℝ) 2 (multivariateGaussian m S) :=
    ((memLp_id_gaussianReal 2).comp_measurePreserving (hlaw a)).sub (memLp_const _)
  have hvar (a : α) : ∫ u, (⟪t a, u⟫_ℝ - ⟪t a, m⟫_ℝ) ^ 2 ∂multivariateGaussian m S =
      (M * S * Mᵀ) a a := by
    have hmean : ∫ u, ⟪t a, u⟫_ℝ ∂multivariateGaussian m S = ⟪t a, m⟫_ℝ := by
      refine (integral_inner IsGaussian.integrable_id (t a)).trans (congrArg _ ?_)
      exact integral_id_multivariateGaussian
    have h := (hlaw a).variance_fun_comp (f := fun x => x) aemeasurable_id
    rw [variance_fun_id_gaussianReal, variance_eq_integral (by fun_prop), hmean] at h
    rw [h, Real.coe_toNNReal _ (by simpa using hS.dotProduct_mulVec_nonneg (t a).ofLp),
      Matrix.mul_assoc]
    rfl
  have hsq (u : EuclideanSpace ℝ ι) : (M *ᵥ (u - m).ofLp) ⬝ᵥ (M *ᵥ (u - m).ofLp) =
      ∑ a, (⟪t a, u⟫_ℝ - ⟪t a, m⟫_ℝ) ^ 2 :=
    Finset.sum_congr rfl fun a _ => by rw [← hco, sq]
  rw [integral_congr_ae (.of_forall hsq), integral_finsetSum _ fun a _ => (hmem a).integrable_sq]
  exact Finset.sum_congr rfl fun a _ => hvar a

/-- **Bias and variance of a linear image of a Gaussian vector**:
`E |θ - M u|² = |θ - M m|² + tr (M Σ Mᵀ)`. -/
theorem integral_sq_sub_mulVec_multivariateGaussian {α : Type*} [Fintype α] (M : Matrix α ι ℝ)
    (θ : α → ℝ) (m : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosSemidef) :
    ∫ u, (θ - M *ᵥ u.ofLp) ⬝ᵥ (θ - M *ᵥ u.ofLp) ∂multivariateGaussian m S =
      (θ - M *ᵥ m.ofLp) ⬝ᵥ (θ - M *ᵥ m.ofLp) + (M * S * Mᵀ).trace := by
  set μ := multivariateGaussian m S with hμ
  set b := θ - M *ᵥ m.ofLp with hb
  have hco (u : EuclideanSpace ℝ ι) (a : α) :
      (M *ᵥ (u - m).ofLp) a = ⟪WithLp.toLp 2 (M a), u - m⟫_ℝ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
    rfl
  have hsub : MemLp (fun u : EuclideanSpace ℝ ι => u - m) 2 μ :=
    IsGaussian.memLp_two_id.sub (memLp_const _)
  have hmem (a : α) : MemLp (fun u => (M *ᵥ (u - m).ofLp) a) 2 μ := by
    simp only [hco]
    exact hsub.const_inner _
  have hzero (a : α) : ∫ u, (M *ᵥ (u - m).ofLp) a ∂μ = 0 := by
    have h0 : ∫ u, u - m ∂μ = 0 := by
      rw [integral_sub IsGaussian.integrable_fun_id (integrable_const _), hμ,
        integral_id_multivariateGaussian, integral_const]
      rw [probReal_univ, one_smul, sub_self]
    simp only [hco]
    rw [integral_inner (hsub.integrable one_le_two), h0, inner_zero_right]
  have hint1 : Integrable (fun u => ∑ a, b a * (M *ᵥ (u - m).ofLp) a) μ :=
    integrable_finsetSum _ fun a _ => ((hmem a).integrable one_le_two).const_mul _
  have hint2 : Integrable (fun u => (M *ᵥ (u - m).ofLp) ⬝ᵥ (M *ᵥ (u - m).ofLp)) μ := by
    refine integrable_finsetSum _ fun a _ => ?_
    simpa only [sq] using (hmem a).integrable_sq
  have hlin : ∫ u, b ⬝ᵥ (M *ᵥ (u - m).ofLp) ∂μ = 0 := by
    simp only [dotProduct]
    rw [integral_finsetSum _ fun a _ => ((hmem a).integrable one_le_two).const_mul _]
    exact Finset.sum_eq_zero fun a _ => by rw [integral_const_mul, hzero, mul_zero]
  have hsq (u : EuclideanSpace ℝ ι) : (θ - M *ᵥ u.ofLp) ⬝ᵥ (θ - M *ᵥ u.ofLp) =
      b ⬝ᵥ b - 2 * (b ⬝ᵥ (M *ᵥ (u - m).ofLp)) +
        (M *ᵥ (u - m).ofLp) ⬝ᵥ (M *ᵥ (u - m).ofLp) := by
    have e : θ - M *ᵥ u.ofLp = b - M *ᵥ (u - m).ofLp := by
      rw [hb, WithLp.ofLp_sub, mulVec_sub]
      abel
    rw [e]
    clear_value b
    simp only [sub_dotProduct, dotProduct_sub, dotProduct_comm (M *ᵥ (u - m).ofLp) b]
    ring
  have hint1' : Integrable (fun u => 2 * (b ⬝ᵥ (M *ᵥ (u - m).ofLp))) μ := hint1.const_mul 2
  have h12 : Integrable (fun u => b ⬝ᵥ b - 2 * (b ⬝ᵥ (M *ᵥ (u - m).ofLp))) μ :=
    (integrable_const _).sub hint1'
  simp only [hsq]
  rw [integral_add h12 hint2, integral_sub (integrable_const _) hint1', integral_const,
    probReal_univ]
  rw [one_smul, integral_const_mul, hlin, mul_zero]
  rw [sub_zero, hμ, integral_sq_mulVec_sub_multivariateGaussian M m hS]

end ProbabilityTheory
