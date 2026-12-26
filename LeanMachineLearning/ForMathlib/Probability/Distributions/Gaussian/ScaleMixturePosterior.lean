/-
Copyright (c) 2026 Anh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anh Nguyen
-/
module

public import LeanMachineLearning.ForMathlib.LinearAlgebra.Matrix.CoResolvent
public import LeanMachineLearning.ForMathlib.LinearAlgebra.Matrix.OrthogonalDiagonalization
public import LeanMachineLearning.ForMathlib.LinearAlgebra.Matrix.RidgeResolvent
public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.IntegralRatio
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.GaussianPosterior
public import
  LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.StandardVector.GaussianQuadraticExp

/-!
# The posterior of a linear model with a Gaussian scale mixture prior

The weight is `w = √s u` with `u` standard Gaussian and the variance `s > 0` of law `ν`; the
observations are `y = A w + noise` with noise variance `1 / β`. The posterior is a mixture over `s`
of Gaussian posteriors, weighted by the evidence. As `β → ∞`, when `A Aᵀ` is positive definite and
`y ≠ 0`, the posterior concentrates on the solutions of `A w = y`: its mean is the minimum norm
solution `w₀ = Aᵀ (A Aᵀ)⁻¹ y`, and its covariance is `E[s]` times the projector on the kernel of
`A`, where `s` is averaged against `s^(-p/2) exp (-yᵀ (A Aᵀ)⁻¹ y / (2 s)) ν(ds)` and `p` is the
number of observations.

When instead `Aᵀ A` is positive definite and `Aᵀ y ≠ 0`, the posterior concentrates on the least
squares solution `(Aᵀ A)⁻¹ Aᵀ y`, so the thermal variance vanishes
(`tendsto_posteriorMean_of_posDef_transpose_mul`,
`tendsto_posteriorSqError_of_posDef_transpose_mul`); no moment of `ν` is needed.

A deep linear Bayesian network with Gaussian priors is the case in which `ν` is the law of the
squared norm produced by the layers after the first one.

## References

* J. Zavatone-Veth, *Statistical mechanics of Bayesian inference and learning in neural networks*,
  PhD thesis, Harvard University, 2024, Section 13.4, equations (13.102)–(13.113).
-/

public section

open Filter MeasureTheory Matrix Real
open scoped InnerProductSpace Topology

namespace ProbabilityTheory

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- `β A (1 + β Aᵀ A)⁻¹ Aᵀ = 1 - (1 + β A Aᵀ)⁻¹`. -/
private lemma smul_mul_inv_mul_transpose (A : Matrix κ ι ℝ) {β : ℝ} (hβ : 0 < β) :
    β • (A * (1 + β • (Aᵀ * A))⁻¹ * Aᵀ) = 1 - (1 + β • (A * Aᵀ))⁻¹ := by
  set P := 1 + β • (Aᵀ * A) with hP
  set N := 1 + β • (A * Aᵀ) with hN
  have hPu : IsUnit P.det := (PosDef.one.add_posSemidef (PosSemidef.smul
    (by simpa using posSemidef_conjTranspose_mul_self A) hβ.le)).det_pos.ne'.isUnit
  have hNu : IsUnit N.det := (PosDef.one.add_posSemidef (PosSemidef.smul
    (by simpa using posSemidef_self_mul_conjTranspose A) hβ.le)).det_pos.ne'.isUnit
  have hcomm : N * A = A * P := by
    rw [hN, hP, Matrix.add_mul]
    rw [Matrix.mul_add, Matrix.one_mul, Matrix.mul_one]
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]
  have h : A * P⁻¹ = N⁻¹ * A := by
    calc A * P⁻¹ = N⁻¹ * (N * A) * P⁻¹ := by rw [nonsing_inv_mul_cancel_left N _ hNu]
      _ = N⁻¹ * A := by
        rw [hcomm, ← Matrix.mul_assoc, mul_nonsing_inv_cancel_right P _ hPu]
  have h1 : β • (A * Aᵀ) = N - 1 := by rw [hN, add_sub_cancel_left]
  rw [h, Matrix.mul_assoc, ← Matrix.mul_smul, h1]
  rw [Matrix.mul_sub, nonsing_inv_mul N hNu, Matrix.mul_one]

omit [DecidableEq ι] in
/-- **The evidence of a Gaussian linear model**:
`E exp (-(β / 2) |y - A u|²) = det (1 + β A Aᵀ)^(-1/2) exp (-(β / 2) yᵀ (1 + β A Aᵀ)⁻¹ y)`. -/
theorem integral_exp_sq_residual_stdGaussian (A : Matrix κ ι ℝ) (y : κ → ℝ) {β : ℝ}
    (hβ : 0 < β) :
    ∫ u, exp (-(β / 2) * ((y - A *ᵥ u.ofLp) ⬝ᵥ (y - A *ᵥ u.ofLp)))
        ∂stdGaussian (EuclideanSpace ℝ ι) =
      (√(1 + β • (A * Aᵀ)).det)⁻¹ * exp (-(β / 2) * (y ⬝ᵥ ((1 + β • (A * Aᵀ))⁻¹ *ᵥ y))) := by
  classical
  set B := β • (Aᵀ * A) with hB
  set b := β • (Aᵀ *ᵥ y) with hb
  have hpd : (1 + B).PosDef := PosDef.one.add_posSemidef (PosSemidef.smul
    (by simpa using posSemidef_conjTranspose_mul_self A) hβ.le)
  have hexp (g : ι → ℝ) : exp (-(β / 2) * ((y - A *ᵥ g) ⬝ᵥ (y - A *ᵥ g))) =
      exp (-(β / 2) * (y ⬝ᵥ y)) * exp (-(1 / 2 * g ⬝ᵥ B *ᵥ g) + b ⬝ᵥ g) := by
    rw [← exp_add]
    congr 1
    have h1 : g ⬝ᵥ B *ᵥ g = β * ((A *ᵥ g) ⬝ᵥ (A *ᵥ g)) := by
      rw [hB, smul_mulVec, dotProduct_smul, smul_eq_mul]
      rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
    have h2 : b ⬝ᵥ g = β * (y ⬝ᵥ (A *ᵥ g)) := by
      rw [hb, smul_dotProduct, smul_eq_mul]
      rw [mulVec_transpose, ← dotProduct_mulVec]
    rw [h1, h2]
    simp only [sub_dotProduct, dotProduct_sub, dotProduct_comm (A *ᵥ g) y]
    ring
  rw [← map_pi_eq_stdGaussian, integral_map (by fun_prop) (by fun_prop)]
  simp only [hexp]
  rw [integral_const_mul,
    integral_exp_neg_half_dotProduct_mulVec_add_dotProduct_pi_gaussianReal hpd]
  have hdet : (1 + B).det = (1 + β • (A * Aᵀ)).det := by
    rw [hB, ← Matrix.smul_mul, det_one_add_mul_comm, Matrix.mul_smul]
  have hquad : b ⬝ᵥ (1 + B)⁻¹ *ᵥ b =
      β * (y ⬝ᵥ y) - β * (y ⬝ᵥ (1 + β • (A * Aᵀ))⁻¹ *ᵥ y) := by
    have h : b ⬝ᵥ (1 + B)⁻¹ *ᵥ b = β * (y ⬝ᵥ (β • (A * (1 + B)⁻¹ * Aᵀ)) *ᵥ y) := by
      rw [hb, smul_dotProduct, mulVec_smul, dotProduct_smul]
      rw [smul_mulVec, dotProduct_smul, ← mulVec_mulVec, ← mulVec_mulVec]
      rw [dotProduct_mulVec y A, ← mulVec_transpose]
      simp only [smul_eq_mul]
    rw [h, smul_mul_inv_mul_transpose A hβ, sub_mulVec]
    rw [one_mulVec, dotProduct_sub, mul_sub]
  rw [hdet, hquad, mul_left_comm, ← exp_add]
  congr 2
  ring

omit [DecidableEq κ] in
/-- The evidence-weighted integral of a function of the posterior of a Gaussian linear model. -/
theorem integral_mul_exp_sq_residual_stdGaussian (A : Matrix κ ι ℝ) (y : κ → ℝ) {β : ℝ}
    (hβ : 0 < β) (f : EuclideanSpace ℝ ι → ℝ) :
    ∫ u, f u * exp (-(β / 2) * ((y - A *ᵥ u.ofLp) ⬝ᵥ (y - A *ᵥ u.ofLp)))
        ∂stdGaussian (EuclideanSpace ℝ ι) =
      (∫ u, exp (-(β / 2) * ((y - A *ᵥ u.ofLp) ⬝ᵥ (y - A *ᵥ u.ofLp)))
          ∂stdGaussian (EuclideanSpace ℝ ι)) *
        ∫ u, f u ∂multivariateGaussian
          (WithLp.toLp 2 (β • ((1 + β • (Aᵀ * A))⁻¹ *ᵥ (Aᵀ *ᵥ y))))
          (1 + β • (Aᵀ * A))⁻¹ := by
  classical
  rw [← tilted_stdGaussian_sq_residual_eq_multivariateGaussian A y hβ.le, integral_tilted]
  have hpos : 0 < ∫ u, exp (-(β / 2) * ((y - A *ᵥ u.ofLp) ⬝ᵥ (y - A *ᵥ u.ofLp)))
      ∂stdGaussian (EuclideanSpace ℝ ι) := by
    rw [integral_exp_sq_residual_stdGaussian A y hβ]
    have hN : (1 + β • (A * Aᵀ)).PosDef := PosDef.one.add_posSemidef (PosSemidef.smul
      (by simpa using posSemidef_self_mul_conjTranspose A) hβ.le)
    exact mul_pos (inv_pos.2 (sqrt_pos.2 hN.det_pos)) (exp_pos _)
  rw [← integral_const_mul]
  refine integral_congr_ae (.of_forall fun u => ?_)
  simp only [smul_eq_mul]
  rw [← mul_assoc, mul_div_cancel₀ _ hpos.ne', mul_comm]

/-- The posterior mean at variance `s` is the ridge solution with penalty `1 / (β s)`. -/
private lemma sqrt_smul_posteriorMean (A : Matrix κ ι ℝ) (y : κ → ℝ) {β s : ℝ} (hβ : 0 < β)
    (hs : 0 < s) :
    √s • (β • ((1 + β • ((√s • A)ᵀ * (√s • A)))⁻¹ *ᵥ ((√s • A)ᵀ *ᵥ y))) =
      Aᵀ *ᵥ ((A * Aᵀ + (β * s)⁻¹ • 1)⁻¹ *ᵥ y) := by
  have hβs : 0 < β * s := mul_pos hβ hs
  have hsq : β • ((√s • A)ᵀ * (√s • A)) = (β * s) • (Aᵀ * A) := by
    rw [transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    rw [smul_smul, mul_assoc, mul_self_sqrt hs.le]
  have hpush : (β * s) • ((1 + (β * s) • (Aᵀ * A))⁻¹ * Aᵀ) =
      Aᵀ * (A * Aᵀ + (β * s)⁻¹ • 1)⁻¹ := by
    have hpsd := posSemidef_conjTranspose_mul_self A
    have hPu : IsUnit (1 + (β * s) • (Aᵀ * A)).det := (PosDef.one.add_posSemidef
      (PosSemidef.smul (by simpa using hpsd) hβs.le)).det_pos.ne'.isUnit
    have hQu : IsUnit (A * Aᵀ - (-(β * s)⁻¹) • 1).det := by
      rw [neg_smul, sub_neg_eq_add, add_comm]
      exact ((PosDef.one.smul (inv_pos.2 hβs)).add_posSemidef
        (by simpa using posSemidef_self_mul_conjTranspose A)).det_pos.ne'.isUnit
    have e : (Aᵀ * A - (-(β * s)⁻¹) • 1)⁻¹ = (β * s) • (1 + (β * s) • (Aᵀ * A))⁻¹ := by
      refine inv_eq_right_inv ?_
      rw [neg_smul, sub_neg_eq_add, Matrix.mul_smul]
      rw [← Matrix.smul_mul, smul_add, smul_smul]
      rw [mul_inv_cancel₀ hβs.ne', one_smul, add_comm]
      exact mul_nonsing_inv _ hPu
    rw [← Matrix.smul_mul, ← e, inv_mul_sub_smul_one_mul (neg_ne_zero.2 (inv_ne_zero hβs.ne')) hQu]
    rw [neg_smul, sub_neg_eq_add]
  rw [hsq, transpose_smul, smul_mulVec, mulVec_smul]
  rw [smul_comm β, smul_smul, mul_self_sqrt hs.le, smul_comm s]
  rw [smul_smul, mulVec_mulVec, mulVec_mulVec, ← hpush]
  rw [smul_mulVec]

/-- `x ^ (p / 2) * exp (-c x)` is bounded on the positive half line. -/
private lemma exists_sqrt_pow_mul_exp_neg_le (p : ℕ) {c : ℝ} (hc : 0 < c) :
    ∃ C, ∀ x : ℝ, 0 ≤ x → √x ^ p * exp (-(c * x)) ≤ C := by
  refine ⟨1 + p.factorial / c ^ p, fun x hx => ?_⟩
  have hsq : √x ^ p ≤ 1 + x ^ p := by
    rcases le_total x 1 with h | h
    · exact (pow_le_one₀ (sqrt_nonneg _) (sqrt_le_one.2 h)).trans
        (le_add_of_nonneg_right (pow_nonneg hx _))
    · have : √x ≤ x := (sqrt_le_left hx).2 (by nlinarith)
      exact (pow_le_pow_left₀ (sqrt_nonneg _) this p).trans (le_add_of_nonneg_left zero_le_one)
  have h1 : exp (-(c * x)) ≤ 1 := exp_le_one_iff.2 (by nlinarith [mul_nonneg hc.le hx])
  have h2 : x ^ p * exp (-(c * x)) ≤ p.factorial / c ^ p := by
    have h := pow_div_factorial_le_exp (c * x) (mul_nonneg hc.le hx) p
    rw [exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (exp_pos _) (pow_pos hc p)]
    rw [div_le_iff₀ (Nat.cast_pos.2 p.factorial_pos), mul_pow] at h
    linarith
  calc √x ^ p * exp (-(c * x)) ≤ (1 + x ^ p) * exp (-(c * x)) :=
        mul_le_mul_of_nonneg_right hsq (exp_pos _).le
    _ = exp (-(c * x)) + x ^ p * exp (-(c * x)) := by ring
    _ ≤ 1 + p.factorial / c ^ p := add_le_add h1 h2

/-- The rescaled evidence `β ^ (p / 2) E exp (-(β / 2) |y - √s A u|²)` in the eigenbasis of
`A Aᵀ`, with eigenvalues `lam` and coordinates `z` of the observations. -/
private noncomputable def mixtureWeight (lam z : κ → ℝ) (β s : ℝ) : ℝ :=
  (√(∏ i, (β⁻¹ + s * lam i)))⁻¹ * exp (-(∑ i, z i ^ 2 / (β⁻¹ + s * lam i)) / 2)

omit [DecidableEq κ] in
private lemma exists_mixtureWeight_le {lam z : κ → ℝ} (hlam : ∀ i, 0 < lam i) (hz : z ≠ 0) :
    ∃ C, ∀ β, 1 ≤ β → ∀ s, 0 < s → mixtureWeight lam z β s ≤ C := by
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hz
  obtain ⟨m, hm0, hm1, hm⟩ : ∃ m : ℝ, 0 < m ∧ m ≤ 1 ∧ ∀ i, m ≤ lam i := by
    have : Nonempty κ := ⟨j⟩
    obtain ⟨i₀, hi₀⟩ := Finite.exists_min lam
    exact ⟨min 1 (lam i₀), lt_min one_pos (hlam i₀), min_le_left _ _,
      fun i => (min_le_right _ _).trans (hi₀ i)⟩
  set M := 1 + ∑ i, lam i with hM
  have hM1 : 1 ≤ M := le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => (hlam i).le)
  have hlamM (i : κ) : lam i ≤ M :=
    (Finset.single_le_sum (fun k _ => (hlam k).le) (Finset.mem_univ i)).trans
      (le_add_of_nonneg_left zero_le_one)
  set c := z j ^ 2 / (2 * M) with hc
  have hc0 : 0 < c := div_pos (pow_two_pos_of_ne_zero hj) (by linarith)
  obtain ⟨C, hC⟩ := exists_sqrt_pow_mul_exp_neg_le (Fintype.card κ) hc0
  refine ⟨(√m ^ Fintype.card κ)⁻¹ * C, fun β hβ s hs => ?_⟩
  set τ := β⁻¹ + s with hτ
  have hτ0 : 0 < τ := add_pos (inv_pos.2 (one_pos.trans_le hβ)) hs
  have hβ0 : 0 ≤ β⁻¹ := inv_nonneg.2 (zero_le_one.trans hβ)
  have hlow (i : κ) : m * τ ≤ β⁻¹ + s * lam i := by
    have h1 := mul_le_of_le_one_left hβ0 hm1
    have h2 := mul_le_mul_of_nonneg_left (hm i) hs.le
    rw [hτ, mul_add, mul_comm m s]
    linarith
  have hpos (i : κ) : 0 < β⁻¹ + s * lam i := (mul_pos hm0 hτ0).trans_le (hlow i)
  have hdet : (√(∏ i, (β⁻¹ + s * lam i)))⁻¹ ≤ (√m ^ Fintype.card κ)⁻¹ * √τ⁻¹ ^ Fintype.card κ := by
    rw [sqrt_inv, inv_pow, ← mul_inv]
    rw [← mul_pow, ← sqrt_mul hm0.le]
    refine inv_anti₀ (pow_pos (sqrt_pos.2 (mul_pos hm0 hτ0)) _) ?_
    refine le_sqrt_of_sq_le ?_
    rw [pow_right_comm, sq_sqrt (mul_pos hm0 hτ0).le, ← Finset.card_univ, ← Finset.prod_const]
    exact Finset.prod_le_prod₀ (fun _ _ => (mul_pos hm0 hτ0).le) fun i _ => hlow i
  have hexp : exp (-(∑ i, z i ^ 2 / (β⁻¹ + s * lam i)) / 2) ≤ exp (-(c * τ⁻¹)) := by
    refine exp_le_exp.2 ?_
    have hj' : z j ^ 2 / (M * τ) ≤ ∑ i, z i ^ 2 / (β⁻¹ + s * lam i) := by
      refine le_trans (div_le_div_of_nonneg_left (sq_nonneg _) (hpos j) ?_)
        (Finset.single_le_sum (fun i _ => div_nonneg (sq_nonneg _) (hpos i).le)
          (Finset.mem_univ j))
      have h1 := le_mul_of_one_le_left hβ0 hM1
      have h2 := mul_le_mul_of_nonneg_left (hlamM j) hs.le
      rw [hτ, mul_add, mul_comm M s]
      linarith
    have e : c * τ⁻¹ = z j ^ 2 / (M * τ) / 2 := by
      rw [hc]
      field_simp
    rw [e, neg_div]
    exact neg_le_neg (div_le_div_of_nonneg_right hj' two_pos.le)
  refine (mul_le_mul hdet hexp (exp_pos _).le (by positivity)).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (hC _ (inv_nonneg.2 hτ0.le)) (by positivity)

omit [DecidableEq κ] in
private lemma tendsto_mixtureWeight {lam : κ → ℝ} (hlam : ∀ i, 0 < lam i) (z : κ → ℝ) {s : ℝ}
    (hs : 0 < s) :
    Tendsto (fun β => mixtureWeight lam z β s) atTop
      (𝓝 ((√(∏ i, lam i))⁻¹ * ((√s)⁻¹ ^ Fintype.card κ *
        exp (-(∑ i, (lam i)⁻¹ * z i ^ 2) / (2 * s))))) := by
  have ht (i : κ) : Tendsto (fun β : ℝ => β⁻¹ + s * lam i) atTop (𝓝 (s * lam i)) := by
    simpa using tendsto_inv_atTop_zero.add_const (s * lam i)
  have hprod : ∏ i, s * lam i = s ^ Fintype.card κ * ∏ i, lam i := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
  have hsum : (∑ i, z i ^ 2 / (s * lam i)) / 2 = (∑ i, (lam i)⁻¹ * z i ^ 2) / (2 * s) := by
    simp only [Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ => by field_simp
  have hpow : √(s ^ Fintype.card κ) = √s ^ Fintype.card κ := by
    refine (sqrt_eq_iff_eq_sq (pow_nonneg hs.le _) (pow_nonneg (sqrt_nonneg _) _)).2 ?_
    rw [pow_right_comm, sq_sqrt hs.le]
  have hne : √(∏ i, s * lam i) ≠ 0 :=
    (sqrt_pos.2 (Finset.prod_pos fun i _ => mul_pos hs (hlam i))).ne'
  have h := ((tendsto_finsetProd Finset.univ fun i _ => ht i).sqrt.inv₀ hne).mul
    ((((tendsto_finsetSum Finset.univ fun i _ =>
      (tendsto_const_nhds (x := z i ^ 2)).div (ht i) (mul_pos hs (hlam i)).ne').neg).div_const
        2).rexp)
  refine h.trans_eq (congrArg 𝓝 ?_)
  rw [neg_div, hsum, ← neg_div, hprod]
  rw [sqrt_mul (pow_nonneg hs.le _), hpow, mul_inv, inv_pow]
  ring

omit [DecidableEq ι] in
/-- The evidence at variance `s` is `β ^ (-p / 2)` times the rescaled evidence. -/
private lemma evidence_eq_mixtureWeight (A : Matrix κ ι ℝ) {β s : ℝ} (hβ : 0 < β) (hs : 0 < s)
    {U : Matrix κ κ ℝ} {lam : κ → ℝ} (hU2 : U * Uᵀ = 1)
    (hlam : ∀ i, 0 < lam i) (hQ : A * Aᵀ = U * diagonal lam * Uᵀ) (y : κ → ℝ) :
    (√(1 + β • ((√s • A) * (√s • A)ᵀ)).det)⁻¹ *
        exp (-(β / 2) * (y ⬝ᵥ (1 + β • ((√s • A) * (√s • A)ᵀ))⁻¹ *ᵥ y)) =
      (√β ^ Fintype.card κ)⁻¹ * mixtureWeight lam (Uᵀ *ᵥ y) β s := by
  have hpos (i : κ) : 0 < β⁻¹ + s * lam i :=
    add_pos (inv_pos.2 hβ) (mul_pos hs (hlam i))
  have hN : 1 + β • ((√s • A) * (√s • A)ᵀ) =
      U * diagonal (fun i => β * (β⁻¹ + s * lam i)) * Uᵀ := by
    have h : diagonal (fun i => β * (β⁻¹ + s * lam i)) =
        1 + (β * s) • diagonal lam := by
      rw [← diagonal_one, ← diagonal_smul, diagonal_add]
      refine congrArg _ (funext fun i => ?_)
      rw [Pi.smul_apply, smul_eq_mul, mul_add]
      rw [mul_inv_cancel₀ hβ.ne', mul_assoc]
    rw [transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    rw [smul_smul, mul_assoc, mul_self_sqrt hs.le, hQ]
    rw [h, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one]
    rw [hU2, Matrix.mul_smul, Matrix.smul_mul]
  have hprod : √(∏ i, β * (β⁻¹ + s * lam i)) =
      √β ^ Fintype.card κ * √(∏ i, (β⁻¹ + s * lam i)) := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      sqrt_mul (pow_nonneg hβ.le _)]
    congr 1
    refine (sqrt_eq_iff_eq_sq (pow_nonneg hβ.le _) (pow_nonneg (sqrt_nonneg _) _)).2 ?_
    rw [pow_right_comm, sq_sqrt hβ.le]
  have hsum : -(β / 2) * ∑ i, (β * (β⁻¹ + s * lam i))⁻¹ * (Uᵀ *ᵥ y) i ^ 2 =
      -(∑ i, (Uᵀ *ᵥ y) i ^ 2 / (β⁻¹ + s * lam i)) / 2 := by
    rw [neg_div, neg_mul, Finset.mul_sum, Finset.sum_div]
    refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
    have := (hpos i).ne'
    field_simp
  rw [hN, Matrix.det_orthogonal_mul_diagonal_mul_transpose hU2,
    Matrix.inv_orthogonal_mul_diagonal_mul_transpose hU2     fun i => (mul_pos hβ (hpos i)).ne']
  rw [Matrix.dotProduct_mul_diagonal_mul_transpose_mulVec, hprod, hsum]
  rw [mixtureWeight, mul_inv, mul_assoc]

/-- The posterior expectation at finite `β` in terms of the rescaled evidence. -/
private lemma posterior_ratio_eq (A : Matrix κ ι ℝ) (y : κ → ℝ) {β c : ℝ} (hβ : 0 < β)
    (hc : c ≠ 0) {w : ℝ → ℝ} (hw : ∀ s, 0 < s →
      (√(1 + β • ((√s • A) * (√s • A)ᵀ)).det)⁻¹ *
        exp (-(β / 2) * (y ⬝ᵥ (1 + β • ((√s • A) * (√s • A)ᵀ))⁻¹ *ᵥ y)) = c * w s)
    {ν : Measure ℝ}
    (hs : ∀ᵐ s ∂ν, 0 < s) (f : ℝ → EuclideanSpace ℝ ι → ℝ) {F : ℝ → ℝ}
    (hF : ∀ s, 0 < s → ∫ u, f s u ∂multivariateGaussian
        (WithLp.toLp 2 (β • ((1 + β • ((√s • A)ᵀ * (√s • A)))⁻¹ *ᵥ ((√s • A)ᵀ *ᵥ y))))
        (1 + β • ((√s • A)ᵀ * (√s • A)))⁻¹ = F s) :
    (∫ s, ∫ u, f s u *
          exp (-(β / 2) * ((y - (√s • A) *ᵥ u.ofLp) ⬝ᵥ (y - (√s • A) *ᵥ u.ofLp)))
            ∂stdGaussian (EuclideanSpace ℝ ι) ∂ν) /
        (∫ s, ∫ u, exp (-(β / 2) * ((y - (√s • A) *ᵥ u.ofLp) ⬝ᵥ (y - (√s • A) *ᵥ u.ofLp)))
            ∂stdGaussian (EuclideanSpace ℝ ι) ∂ν) =
      (∫ s, w s * F s ∂ν) / ∫ s, w s ∂ν := by
  have hZ (s : ℝ) (hs0 : 0 < s) :
      ∫ u, exp (-(β / 2) * ((y - (√s • A) *ᵥ u.ofLp) ⬝ᵥ (y - (√s • A) *ᵥ u.ofLp)))
        ∂stdGaussian (EuclideanSpace ℝ ι) = c * w s := by
    rw [integral_exp_sq_residual_stdGaussian _ y hβ]
    exact hw s hs0
  have hnum : ∀ᵐ s ∂ν, ∫ u, f s u *
        exp (-(β / 2) * ((y - (√s • A) *ᵥ u.ofLp) ⬝ᵥ (y - (√s • A) *ᵥ u.ofLp)))
          ∂stdGaussian (EuclideanSpace ℝ ι) = c * (w s * F s) := by
    filter_upwards [hs] with s hs0
    rw [integral_mul_exp_sq_residual_stdGaussian _ y hβ, hZ s hs0, hF s hs0, mul_assoc]
  rw [integral_congr_ae hnum, integral_congr_ae (hs.mono hZ), integral_const_mul]
  rw [integral_const_mul, mul_div_mul_left _ _ hc]

omit [DecidableEq ι] in
/-- `tendsto_mixtureWeight` with the limit written through the quadratic form of `Q⁻¹`. -/
private lemma tendsto_mixtureWeight_inv {Q U : Matrix κ κ ℝ} {lam : κ → ℝ} (hU2 : U * Uᵀ = 1)
    (hlam : ∀ i, 0 < lam i) (hQ : Q = U * diagonal lam * Uᵀ) (y : κ → ℝ) {s : ℝ} (hs : 0 < s) :
    Tendsto (fun β => mixtureWeight lam (Uᵀ *ᵥ y) β s) atTop (𝓝 ((√(∏ i, lam i))⁻¹ *
      ((√s)⁻¹ ^ Fintype.card κ * exp (-(y ⬝ᵥ Q⁻¹ *ᵥ y) / (2 * s))))) := by
  rw [hQ, Matrix.inv_orthogonal_mul_diagonal_mul_transpose hU2 fun i => (hlam i).ne',
    Matrix.dotProduct_mul_diagonal_mul_transpose_mulVec]
  exact tendsto_mixtureWeight hlam _ hs

/-- The resolvent `(Q + t)⁻¹` of a positive definite matrix on `t ≥ 0`: every continuous function
of it is bounded there and converges as `t = (β s)⁻¹ → 0`. -/
private lemma exists_resolvent_param {Q : Matrix κ κ ℝ} (hQ : Q.PosDef) :
    ∃ R : ℝ → Matrix κ κ ℝ, (∀ t, 0 ≤ t → (Q + t • 1)⁻¹ = R t) ∧
      ∀ H : Matrix κ κ ℝ → ℝ, Continuous H → Measurable (fun t => H (R t)) ∧
        (∃ D, ∀ t, 0 ≤ t → |H (R t)| ≤ D) ∧
        ∀ s : ℝ, 0 < s → Tendsto (fun β => H (R (β * s)⁻¹)) atTop (𝓝 (H (R 0))) := by
  obtain ⟨U, -, hU2, hQU⟩ := hQ.1.exists_orthogonal_mul_diagonal
  set lam := hQ.1.eigenvalues
  have hlam : ∀ i, 0 < lam i := hQ.eigenvalues_pos
  set d : ℝ → κ → ℝ := fun t i => (lam i + t)⁻¹ with hd
  set V : (κ → ℝ) → Matrix κ κ ℝ := fun v => U * diagonal v * Uᵀ with hV
  have hVc : Continuous V :=
    (continuous_const.matrix_mul continuous_id.matrix_diagonal).matrix_mul continuous_const
  have hdm : Measurable d := measurable_pi_iff.2 fun i => (measurable_id.const_add (lam i)).inv
  refine ⟨fun t => V (d t), fun t ht => ?_, fun H hH => ⟨?_, ?_, fun s hs => ?_⟩⟩
  · rw [hQU, Matrix.orthogonal_mul_diagonal_mul_transpose_add_smul_one hU2,
    Matrix.inv_orthogonal_mul_diagonal_mul_transpose hU2
      fun i => (add_pos_of_pos_of_nonneg (hlam i) ht).ne']
  · exact (hH.comp hVc).measurable.comp hdm
  · obtain ⟨D, hD⟩ := (isCompact_univ_pi fun i => isCompact_Icc (a := (0 : ℝ)) (b := (lam i)⁻¹))
      |>.exists_bound_of_continuousOn (hH.comp hVc).continuousOn
    refine ⟨D, fun t ht => hD _ fun i _ => ⟨?_, ?_⟩⟩
    · exact inv_nonneg.2 (add_pos_of_pos_of_nonneg (hlam i) ht).le
    · exact inv_anti₀ (hlam i) (le_add_of_nonneg_right ht)
  · have ht : Tendsto (fun β => (β * s)⁻¹) atTop (𝓝 0) :=
      (tendsto_id.atTop_mul_const hs).inv_tendsto_atTop
    have hdt : Tendsto (fun β => d (β * s)⁻¹) atTop (𝓝 (d 0)) :=
      tendsto_pi_nhds.2 fun i => (tendsto_const_nhds.add ht).inv₀ (by simpa using (hlam i).ne')
    exact ((hH.comp hVc).tendsto _).comp hdt

private lemma abs_mul_add_le_max_mul {s a b D₁ D₂ : ℝ} (hs : 0 ≤ s) (ha : |a| ≤ D₁)
    (hb : |b| ≤ D₂) : |s * a + b| ≤ max D₁ D₂ * (1 + s) := by
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_nonneg hs, mul_add]
  rw [mul_one, add_comm (max D₁ D₂), mul_comm (max D₁ D₂)]
  exact add_le_add (mul_le_mul_of_nonneg_left (ha.trans (le_max_left _ _)) hs)
    (hb.trans (le_max_right _ _))

/-- The limit density `s ^ (-p / 2) exp (-c / (2 s))` is bounded. -/
private lemma exists_limitDensity_le (p : ℕ) {c : ℝ} (hc : 0 < c) :
    ∃ C, ∀ s : ℝ, 0 < s → ‖(√s)⁻¹ ^ p * exp (-c / (2 * s))‖ ≤ C := by
  obtain ⟨C, hC⟩ := exists_sqrt_pow_mul_exp_neg_le p (half_pos hc)
  refine ⟨C, fun s hs0 => ?_⟩
  rw [Real.norm_of_nonneg (by positivity)]
  refine le_of_eq_of_le ?_ (hC s⁻¹ (inv_nonneg.2 hs0.le))
  rw [sqrt_inv]
  congr 2
  field_simp

/-- The limit density is integrable and has positive mass under a nonzero finite law of the
variance. -/
private lemma limitDensity_integrable_pos (p : ℕ) {c : ℝ} (hc : 0 < c) {ν : Measure ℝ}
    [IsFiniteMeasure ν] (hν : ν ≠ 0) (hs : ∀ᵐ s ∂ν, 0 < s) :
    Integrable (fun s => (√s)⁻¹ ^ p * exp (-c / (2 * s))) ν ∧
      0 < ∫ s, (√s)⁻¹ ^ p * exp (-c / (2 * s)) ∂ν := by
  obtain ⟨C, hC⟩ := exists_limitDensity_le p hc
  have hm : Measurable fun s : ℝ => (√s)⁻¹ ^ p * exp (-c / (2 * s)) := by fun_prop
  have hi := Integrable.of_bound hm.aestronglyMeasurable C (hs.mono hC)
  refine ⟨hi, (integral_pos_iff_support_of_nonneg_ae (hs.mono fun s _ => by positivity) hi).2
    (pos_iff_ne_zero.2 fun h0 => hν ?_)⟩
  refine Measure.measure_univ_eq_zero.1 (measure_mono_null_ae ?_ h0)
  filter_upwards [hs] with s hs0 _
  exact (mul_pos (pow_pos (inv_pos.2 (sqrt_pos.2 hs0)) _) (exp_pos _)).ne'

/-- With a first moment, the limit density times the variance is integrable too. -/
private lemma limitDensity_integrable (p : ℕ) {c : ℝ} (hc : 0 < c) {ν : Measure ℝ}
    [IsFiniteMeasure ν] (hν : ν ≠ 0) (hs : ∀ᵐ s ∂ν, 0 < s) (hint : Integrable id ν) :
    Integrable (fun s => (√s)⁻¹ ^ p * exp (-c / (2 * s))) ν ∧
      Integrable (fun s => (√s)⁻¹ ^ p * exp (-c / (2 * s)) * s) ν ∧
      0 < ∫ s, (√s)⁻¹ ^ p * exp (-c / (2 * s)) ∂ν := by
  obtain ⟨hi, hpos⟩ := limitDensity_integrable_pos p hc hν hs
  obtain ⟨C, hC⟩ := exists_limitDensity_le p hc
  have hm : Measurable fun s : ℝ => (√s)⁻¹ ^ p * exp (-c / (2 * s)) := by fun_prop
  exact ⟨hi, hint.bdd_mul hm.aestronglyMeasurable (hs.mono hC), hpos⟩

omit [DecidableEq κ] in
/-- The limit of the rescaled evidence has positive mass when the observations are not zero. -/
private lemma integral_limitWeight_ne_zero (p : ℕ) {lam z : κ → ℝ} (hlam : ∀ i, 0 < lam i)
    (hz : z ≠ 0) {ν : Measure ℝ} [IsFiniteMeasure ν] (hν : ν ≠ 0) (hs : ∀ᵐ s ∂ν, 0 < s) :
    ∫ s, (√(∏ i, lam i))⁻¹ *
      ((√s)⁻¹ ^ p * exp (-(∑ i, (lam i)⁻¹ * z i ^ 2) / (2 * s))) ∂ν ≠ 0 := by
  have hc : 0 < ∑ i, (lam i)⁻¹ * z i ^ 2 := by
    obtain ⟨k, hk⟩ := Function.ne_iff.1 hz
    exact Finset.sum_pos' (fun i _ => mul_nonneg (inv_nonneg.2 (hlam i).le) (sq_nonneg _))
      ⟨k, Finset.mem_univ k, mul_pos (inv_pos.2 (hlam k)) (pow_two_pos_of_ne_zero hk)⟩
  rw [integral_const_mul]
  exact mul_ne_zero (inv_ne_zero (sqrt_pos.2 (Finset.prod_pos fun i _ => hlam i)).ne')
    (limitDensity_integrable_pos p hc hν hs).2.ne'

private lemma transpose_mulVec_ne_zero {U : Matrix κ κ ℝ} (hU : U * Uᵀ = 1) {y : κ → ℝ}
    (hy : y ≠ 0) : Uᵀ *ᵥ y ≠ 0 := fun h => hy (by
  have := congrArg (U *ᵥ ·) h
  simpa only [mulVec_mulVec, hU, one_mulVec, mulVec_zero] using this)

/-- **The zero-temperature posterior under a Gaussian scale mixture prior**, for any observable
whose conditional expectation given the variance `s` is `s H₁ (R) + H₂ (R)` with
`R = (A Aᵀ + (β s)⁻¹)⁻¹` and `H₁`, `H₂` continuous. -/
private lemma tendsto_posterior_of_conditional (A : Matrix κ ι ℝ) {y : κ → ℝ}
    (hQ : (A * Aᵀ).PosDef) (hy : y ≠ 0) {ν : Measure ℝ} [IsFiniteMeasure ν] (hν : ν ≠ 0)
    (hs : ∀ᵐ s ∂ν, 0 < s) (hint : Integrable id ν) (f : ℝ → EuclideanSpace ℝ ι → ℝ)
    {H₁ H₂ : Matrix κ κ ℝ → ℝ} (h1c : Continuous H₁) (h2c : Continuous H₂)
    (hf : ∀ β s : ℝ, 0 < β → 0 < s → ∫ u, f s u ∂multivariateGaussian
        (WithLp.toLp 2 (β • ((1 + β • ((√s • A)ᵀ * (√s • A)))⁻¹ *ᵥ ((√s • A)ᵀ *ᵥ y))))
        (1 + β • ((√s • A)ᵀ * (√s • A)))⁻¹ =
      s * H₁ (A * Aᵀ + (β * s)⁻¹ • 1)⁻¹ + H₂ (A * Aᵀ + (β * s)⁻¹ • 1)⁻¹) :
    Tendsto (fun β => (∫ s, ∫ u, f s u *
          exp (-(β / 2) * ((y - (√s • A) *ᵥ u.ofLp) ⬝ᵥ (y - (√s • A) *ᵥ u.ofLp)))
            ∂stdGaussian (EuclideanSpace ℝ ι) ∂ν) /
        ∫ s, ∫ u, exp (-(β / 2) * ((y - (√s • A) *ᵥ u.ofLp) ⬝ᵥ (y - (√s • A) *ᵥ u.ofLp)))
            ∂stdGaussian (EuclideanSpace ℝ ι) ∂ν) atTop
      (𝓝 ((∫ s, (√s)⁻¹ ^ Fintype.card κ * exp (-(y ⬝ᵥ (A * Aᵀ)⁻¹ *ᵥ y) / (2 * s)) *
            (s * H₁ (A * Aᵀ)⁻¹ + H₂ (A * Aᵀ)⁻¹) ∂ν) /
        ∫ s, (√s)⁻¹ ^ Fintype.card κ * exp (-(y ⬝ᵥ (A * Aᵀ)⁻¹ *ᵥ y) / (2 * s)) ∂ν)) := by
  obtain ⟨U, -, hU2, hQU⟩ := hQ.1.exists_orthogonal_mul_diagonal
  set lam := hQ.1.eigenvalues
  have hlam : ∀ i, 0 < lam i := hQ.eigenvalues_pos
  set z := Uᵀ *ᵥ y with hz
  have hz0 : z ≠ 0 := transpose_mulVec_ne_zero hU2 hy
  obtain ⟨R, hres, hR⟩ := exists_resolvent_param hQ
  have h0 : (A * Aᵀ)⁻¹ = R 0 := by simpa using hres 0 le_rfl
  obtain ⟨h1m, ⟨D₁, hD₁⟩, h1l⟩ := hR H₁ h1c
  obtain ⟨h2m, ⟨D₂, hD₂⟩, h2l⟩ := hR H₂ h2c
  set F : ℝ → ℝ → ℝ := fun β s => s * H₁ (R (β * s)⁻¹) + H₂ (R (β * s)⁻¹) with hF
  have hFb (β : ℝ) (hβ : 1 ≤ β) (s : ℝ) (hs0 : 0 < s) : |F β s| ≤ max D₁ D₂ * (1 + s) := by
    have ht : 0 ≤ (β * s)⁻¹ := inv_nonneg.2 (mul_nonneg (zero_le_one.trans hβ) hs0.le)
    exact abs_mul_add_le_max_mul hs0.le (hD₁ _ ht) (hD₂ _ ht)
  obtain ⟨C, hC⟩ := exists_mixtureWeight_le hlam hz0
  have hw0 (β s : ℝ) : 0 ≤ mixtureWeight lam z β s :=
    mul_nonneg (inv_nonneg.2 (sqrt_nonneg _)) (exp_pos _).le
  set w' : ℝ → ℝ := fun s => (√(∏ i, lam i))⁻¹ *
    ((√s)⁻¹ ^ Fintype.card κ * exp (-(y ⬝ᵥ (A * Aᵀ)⁻¹ *ᵥ y) / (2 * s))) with hw'
  have hdet : 0 < √(∏ i, lam i) := sqrt_pos.2 (Finset.prod_pos fun i _ => hlam i)
  have hwl (s : ℝ) (hs0 : 0 < s) : Tendsto (mixtureWeight lam z · s) atTop (𝓝 (w' s)) :=
    tendsto_mixtureWeight_inv hU2 hlam hQU y hs0
  have hFl (s : ℝ) (hs0 : 0 < s) : Tendsto (fun β => F β s) atTop
      (𝓝 (s * H₁ (A * Aᵀ)⁻¹ + H₂ (A * Aᵀ)⁻¹)) := by
    rw [h0]
    exact ((h1l s hs0).const_mul s).add (h2l s hs0)
  have hlim := MeasureTheory.tendsto_integral_mul_div_integral (l := atTop) hν
    (g := fun s => max D₁ D₂ * (1 + s)) (w := mixtureWeight lam z) (F := F)
    (w' := w') (F' := fun s => s * H₁ (A * Aᵀ)⁻¹ + H₂ (A * Aᵀ)⁻¹)
    (((integrable_const 1).add hint).const_mul _)
    (fun β => by unfold mixtureWeight; fun_prop)
    (fun β => ((measurable_id.mul (h1m.comp ((measurable_const_mul β).inv))).add
      (h2m.comp ((measurable_const_mul β).inv))).aestronglyMeasurable)
    ((eventually_ge_atTop 1).mono fun β hβ => hs.mono fun s hs0 => ⟨hw0 β s, hC β hβ s hs0⟩)
    ((eventually_ge_atTop 1).mono fun β hβ => hs.mono fun s hs0 => hFb β hβ s hs0)
    (hs.mono hwl) (hs.mono hFl)
    (hs.mono fun s hs0 => mul_pos (inv_pos.2 hdet)
      (mul_pos (pow_pos (inv_pos.2 (sqrt_pos.2 hs0)) _) (exp_pos _)))
  have hcancel : (∫ s, w' s * (s * H₁ (A * Aᵀ)⁻¹ + H₂ (A * Aᵀ)⁻¹) ∂ν) / ∫ s, w' s ∂ν =
      (∫ s, (√s)⁻¹ ^ Fintype.card κ * exp (-(y ⬝ᵥ (A * Aᵀ)⁻¹ *ᵥ y) / (2 * s)) *
          (s * H₁ (A * Aᵀ)⁻¹ + H₂ (A * Aᵀ)⁻¹) ∂ν) /
        ∫ s, (√s)⁻¹ ^ Fintype.card κ * exp (-(y ⬝ᵥ (A * Aᵀ)⁻¹ *ᵥ y) / (2 * s)) ∂ν := by
    simp only [hw', mul_assoc, integral_const_mul]
    rw [mul_div_mul_left _ _ (inv_ne_zero hdet.ne')]
  rw [hcancel] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with β hβ
  exact (posterior_ratio_eq A y hβ (inv_ne_zero (pow_ne_zero _ (sqrt_pos.2 hβ).ne'))
    (w := mixtureWeight lam z β)
    (fun s hs0 => evidence_eq_mixtureWeight A hβ hs0 hU2 hlam hQU y) hs f fun s hs0 => by
      rw [hf β s hβ hs0, hres _ (inv_nonneg.2 (mul_pos hβ hs0).le)]).symm

private lemma dotProduct_inv_mulVec_pos {Q : Matrix κ κ ℝ} (hQ : Q.PosDef) {y : κ → ℝ}
    (hy : y ≠ 0) : 0 < y ⬝ᵥ Q⁻¹ *ᵥ y := by
  simpa using hQ.inv.dotProduct_mulVec_pos hy

/-- The squared error of a linear image under the conditional posterior at variance `s`. -/
private lemma integral_sq_error_conditional {α : Type*} [Fintype α] (A : Matrix κ ι ℝ)
    (y : κ → ℝ) {β s : ℝ} (hβ : 0 < β) (hs : 0 < s) (M : Matrix α ι ℝ) (θ : α → ℝ) :
    ∫ u, (θ - M *ᵥ (√s • u.ofLp)) ⬝ᵥ (θ - M *ᵥ (√s • u.ofLp)) ∂multivariateGaussian
        (WithLp.toLp 2 (β • ((1 + β • ((√s • A)ᵀ * (√s • A)))⁻¹ *ᵥ ((√s • A)ᵀ *ᵥ y))))
        (1 + β • ((√s • A)ᵀ * (√s • A)))⁻¹ =
      s * (M * (1 - Aᵀ * (A * Aᵀ + (β * s)⁻¹ • 1)⁻¹ * A) * Mᵀ).trace +
        (θ - M *ᵥ (Aᵀ *ᵥ ((A * Aᵀ + (β * s)⁻¹ • 1)⁻¹ *ᵥ y))) ⬝ᵥ
          (θ - M *ᵥ (Aᵀ *ᵥ ((A * Aᵀ + (β * s)⁻¹ • 1)⁻¹ *ᵥ y))) := by
  have hS : (1 + β • ((√s • A)ᵀ * (√s • A)))⁻¹.PosSemidef :=
    (PosDef.one.add_posSemidef (PosSemidef.smul
      (by simpa using posSemidef_conjTranspose_mul_self (√s • A)) hβ.le)).inv.posSemidef
  have hco (u : ι → ℝ) : M *ᵥ (√s • u) = (√s • M) *ᵥ u := by rw [mulVec_smul, smul_mulVec]
  have hcov : (1 + β • ((√s • A)ᵀ * (√s • A)))⁻¹ =
      1 - Aᵀ * (A * Aᵀ + (β * s)⁻¹ • 1)⁻¹ * A := by
    have h : β • ((√s • A)ᵀ * (√s • A)) = (β * s) • (Aᵀ * A) := by
      rw [transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      rw [smul_smul, mul_assoc, mul_self_sqrt hs.le]
    rw [h, inv_one_add_smul_transpose_mul_self A (mul_pos hβ hs), add_comm (A * Aᵀ)]
  have htr (P : Matrix ι ι ℝ) : (√s • M) * P * (√s • M)ᵀ = s • (M * P * Mᵀ) := by
    rw [transpose_smul, Matrix.smul_mul, Matrix.smul_mul]
    rw [Matrix.mul_smul, smul_smul, mul_self_sqrt hs.le]
  simp only [hco]
  rw [integral_sq_sub_mulVec_multivariateGaussian _ _ _ hS, htr, trace_smul, smul_eq_mul]
  rw [← hco, sqrt_smul_posteriorMean A y hβ hs, hcov, add_comm]

omit [DecidableEq ι] in
/-- **The posterior mean at zero temperature** (Zavatone-Veth, (13.112), for any law of the
variance). Under a Gaussian scale mixture prior, the posterior mean of every linear functional
`a ⬝ w` tends, as `β → ∞`, to its value at the minimum norm solution `Aᵀ (A Aᵀ)⁻¹ y`. -/
theorem tendsto_posteriorMean_gaussianScaleMixture (A : Matrix κ ι ℝ) {y : κ → ℝ}
    (hQ : (A * Aᵀ).PosDef) (hy : y ≠ 0) {ν : Measure ℝ} [IsFiniteMeasure ν] (hν : ν ≠ 0)
    (hs : ∀ᵐ s ∂ν, 0 < s) (hint : Integrable id ν) (a : ι → ℝ) :
    Tendsto (fun β => (∫ s, ∫ u, (a ⬝ᵥ (√s • u.ofLp)) *
          exp (-(β / 2) * ((y - (√s • A) *ᵥ u.ofLp) ⬝ᵥ (y - (√s • A) *ᵥ u.ofLp)))
            ∂stdGaussian (EuclideanSpace ℝ ι) ∂ν) /
        ∫ s, ∫ u, exp (-(β / 2) * ((y - (√s • A) *ᵥ u.ofLp) ⬝ᵥ (y - (√s • A) *ᵥ u.ofLp)))
            ∂stdGaussian (EuclideanSpace ℝ ι) ∂ν) atTop
      (𝓝 (a ⬝ᵥ Aᵀ *ᵥ ((A * Aᵀ)⁻¹ *ᵥ y))) := by
  classical
  have h := tendsto_posterior_of_conditional A hQ hy hν hs hint
    (fun s u => a ⬝ᵥ (√s • u.ofLp)) (H₁ := fun _ => 0)
    (H₂ := fun R => a ⬝ᵥ Aᵀ *ᵥ (R *ᵥ y)) continuous_const
    (continuous_const.dotProduct (continuous_const.matrix_mulVec
      (continuous_id.matrix_mulVec continuous_const))) fun β s hβ hs0 => by
    have hco (u : EuclideanSpace ℝ ι) :
        a ⬝ᵥ (√s • u.ofLp) = ⟪WithLp.toLp 2 (√s • a), u⟫_ℝ := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm u.ofLp]
      rw [WithLp.ofLp_toLp, dotProduct_smul, smul_dotProduct]
    simp only [hco]
    rw [integral_inner IsGaussian.integrable_fun_id, integral_id_multivariateGaussian, ← hco]
    rw [sqrt_smul_posteriorMean A y hβ hs0, mul_zero, zero_add]
  obtain ⟨-, -, hpos⟩ := limitDensity_integrable (Fintype.card κ)
    (dotProduct_inv_mulVec_pos hQ hy) hν hs hint
  simp only [mul_zero, zero_add, integral_mul_const] at h
  rwa [mul_div_cancel_left₀ _ hpos.ne'] at h

/-- **The posterior error at zero temperature** (Zavatone-Veth, (13.110)–(13.113), for any law of
the variance and any linear image `M w`). The mean squared error tends to the error of the minimum
norm solution plus the mean variance times the error of the projector on the kernel of `A`, where
the variance `s` has density proportional to `s ^ (-p / 2) exp (-yᵀ (A Aᵀ)⁻¹ y / (2 s))`
against `ν`. -/
theorem tendsto_posteriorSqError_gaussianScaleMixture {α : Type*} [Fintype α]
    (A : Matrix κ ι ℝ) {y : κ → ℝ} (hQ : (A * Aᵀ).PosDef) (hy : y ≠ 0) {ν : Measure ℝ}
    [IsFiniteMeasure ν] (hν : ν ≠ 0) (hs : ∀ᵐ s ∂ν, 0 < s) (hint : Integrable id ν)
    (M : Matrix α ι ℝ) (θ : α → ℝ) :
    Tendsto (fun β => (∫ s, ∫ u, ((θ - M *ᵥ (√s • u.ofLp)) ⬝ᵥ (θ - M *ᵥ (√s • u.ofLp))) *
          exp (-(β / 2) * ((y - (√s • A) *ᵥ u.ofLp) ⬝ᵥ (y - (√s • A) *ᵥ u.ofLp)))
            ∂stdGaussian (EuclideanSpace ℝ ι) ∂ν) /
        ∫ s, ∫ u, exp (-(β / 2) * ((y - (√s • A) *ᵥ u.ofLp) ⬝ᵥ (y - (√s • A) *ᵥ u.ofLp)))
            ∂stdGaussian (EuclideanSpace ℝ ι) ∂ν) atTop
      (𝓝 ((θ - M *ᵥ (Aᵀ *ᵥ ((A * Aᵀ)⁻¹ *ᵥ y))) ⬝ᵥ
            (θ - M *ᵥ (Aᵀ *ᵥ ((A * Aᵀ)⁻¹ *ᵥ y))) +
          (∫ s, (√s)⁻¹ ^ Fintype.card κ * exp (-(y ⬝ᵥ (A * Aᵀ)⁻¹ *ᵥ y) / (2 * s)) * s ∂ν) /
              (∫ s, (√s)⁻¹ ^ Fintype.card κ * exp (-(y ⬝ᵥ (A * Aᵀ)⁻¹ *ᵥ y) / (2 * s)) ∂ν) *
            (M * (1 - Aᵀ * (A * Aᵀ)⁻¹ * A) * Mᵀ).trace)) := by
  set H₁ : Matrix κ κ ℝ → ℝ := fun R => (M * (1 - Aᵀ * R * A) * Mᵀ).trace with hH1
  set H₂ : Matrix κ κ ℝ → ℝ := fun R =>
    (θ - M *ᵥ (Aᵀ *ᵥ (R *ᵥ y))) ⬝ᵥ (θ - M *ᵥ (Aᵀ *ᵥ (R *ᵥ y))) with hH2
  have h1c : Continuous H₁ := ((continuous_const.matrix_mul (continuous_const.sub
    ((continuous_const.matrix_mul continuous_id).matrix_mul continuous_const))).matrix_mul
      continuous_const).matrix_trace
  have hv : Continuous fun R : Matrix κ κ ℝ => θ - M *ᵥ (Aᵀ *ᵥ (R *ᵥ y)) :=
    continuous_const.sub (continuous_const.matrix_mulVec (continuous_const.matrix_mulVec
      (continuous_id.matrix_mulVec continuous_const)))
  have h := tendsto_posterior_of_conditional A hQ hy hν hs hint
    (fun s u => (θ - M *ᵥ (√s • u.ofLp)) ⬝ᵥ (θ - M *ᵥ (√s • u.ofLp)))
    h1c (hv.dotProduct hv) fun β s hβ hs0 =>
    integral_sq_error_conditional A y hβ hs0 M θ
  obtain ⟨hi, his, hpos⟩ := limitDensity_integrable (Fintype.card κ)
    (dotProduct_inv_mulVec_pos hQ hy) hν hs hint
  simp only [mul_add, ← mul_assoc] at h
  rw [integral_add (his.mul_const _) (hi.mul_const _), integral_mul_const, integral_mul_const,
    add_div] at h
  rw [mul_div_cancel_left₀ _ hpos.ne', mul_div_right_comm, add_comm] at h
  exact h

section Overdetermined

/-! ### More observations than weights: `Aᵀ A` positive definite -/

omit [DecidableEq ι] in
private lemma mul_sum_inv_mul_sq_eq {β s : ℝ} (hβ : 0 < β) (hs : 0 < s) {lam z : ι → ℝ}
    (hlam : ∀ i, 0 < lam i) :
    β * s * ∑ i, (β * (β⁻¹ + s * lam i))⁻¹ * z i ^ 2 =
      ∑ i, z i ^ 2 / lam i - β⁻¹ * ∑ i, (z i / √(lam i)) ^ 2 / (β⁻¹ + s * lam i) := by
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have := (add_pos (inv_pos.2 hβ) (mul_pos hs (hlam i))).ne'
  have := (hlam i).ne'
  have : 1 + β * s * lam i ≠ 0 := (add_pos_of_pos_of_nonneg one_pos
    (mul_nonneg (mul_nonneg hβ.le hs.le) (hlam i).le)).ne'
  rw [div_pow, sq_sqrt (hlam i).le]
  field_simp
  ring

/-- The evidence when `Aᵀ A` is positive definite, in its eigenbasis: the residual of least
squares factors out. -/
private lemma evidence_eq_exp_mul_mixtureWeight (A : Matrix κ ι ℝ) (y : κ → ℝ) {β s : ℝ}
    (hβ : 0 < β) (hs : 0 < s) {U : Matrix ι ι ℝ} {lam : ι → ℝ} (hU2 : U * Uᵀ = 1)
    (hlam : ∀ i, 0 < lam i) (hG : Aᵀ * A = U * diagonal lam * Uᵀ) :
    (√(1 + β • ((√s • A) * (√s • A)ᵀ)).det)⁻¹ *
        exp (-(β / 2) * (y ⬝ᵥ (1 + β • ((√s • A) * (√s • A)ᵀ))⁻¹ *ᵥ y)) =
      exp (-(β / 2) * (y ⬝ᵥ y - ∑ i, (Uᵀ *ᵥ (Aᵀ *ᵥ y)) i ^ 2 / lam i)) *
          (√β ^ Fintype.card ι)⁻¹ *
        mixtureWeight lam (fun i => (Uᵀ *ᵥ (Aᵀ *ᵥ y)) i / √(lam i)) β s := by
  set z := Uᵀ *ᵥ (Aᵀ *ᵥ y) with hz
  have hpos (i : ι) : 0 < β⁻¹ + s * lam i := add_pos (inv_pos.2 hβ) (mul_pos hs (hlam i))
  have hN : 1 + β • ((√s • A)ᵀ * (√s • A)) =
      U * diagonal (fun i => β * (β⁻¹ + s * lam i)) * Uᵀ := by
    have h : diagonal (fun i => β * (β⁻¹ + s * lam i)) = 1 + (β * s) • diagonal lam := by
      rw [← diagonal_one, ← diagonal_smul, diagonal_add]
      refine congrArg _ (funext fun i => ?_)
      rw [Pi.smul_apply, smul_eq_mul, mul_add]
      rw [mul_inv_cancel₀ hβ.ne', mul_assoc]
    rw [transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    rw [smul_smul, mul_assoc, mul_self_sqrt hs.le, hG]
    rw [h, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one]
    rw [hU2, Matrix.mul_smul, Matrix.smul_mul]
  have hdet : (1 + β • ((√s • A) * (√s • A)ᵀ)).det = ∏ i, β * (β⁻¹ + s * lam i) := by
    rw [← Matrix.smul_mul, det_one_add_mul_comm, Matrix.mul_smul]
    rw [hN, Matrix.det_orthogonal_mul_diagonal_mul_transpose hU2]
  have hquad : y ⬝ᵥ (1 + β • ((√s • A) * (√s • A)ᵀ))⁻¹ *ᵥ y =
      y ⬝ᵥ y - β * s * ∑ i, (β * (β⁻¹ + s * lam i))⁻¹ * z i ^ 2 := by
    have h := congrArg (fun M => y ⬝ᵥ M *ᵥ y) (smul_mul_inv_mul_transpose (√s • A) hβ)
    have hco : (√s • A)ᵀ *ᵥ y = √s • (Aᵀ *ᵥ y) := by rw [transpose_smul, smul_mulVec]
    simp only [sub_mulVec, one_mulVec, dotProduct_sub, smul_mulVec, dotProduct_smul,
      ← mulVec_mulVec, smul_eq_mul] at h
    rw [dotProduct_mulVec y A, ← mulVec_transpose, hco, mulVec_smul] at h
    rw [dotProduct_smul, hN,
      Matrix.inv_orthogonal_mul_diagonal_mul_transpose hU2         fun i => (mul_pos hβ (hpos i)).ne',
      Matrix.dotProduct_mul_diagonal_mul_transpose_mulVec] at h
    rw [← hz, smul_eq_mul, ← mul_assoc (√s), mul_self_sqrt hs.le] at h
    rw [← mul_assoc β] at h
    linarith
  have hprod : √(∏ i, β * (β⁻¹ + s * lam i)) =
      √β ^ Fintype.card ι * √(∏ i, (β⁻¹ + s * lam i)) := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      sqrt_mul (pow_nonneg hβ.le _)]
    congr 1
    refine (sqrt_eq_iff_eq_sq (pow_nonneg hβ.le _) (pow_nonneg (sqrt_nonneg _) _)).2 ?_
    rw [pow_right_comm, sq_sqrt hβ.le]
  have hsum : -(β / 2) * (y ⬝ᵥ y - β * s * ∑ i, (β * (β⁻¹ + s * lam i))⁻¹ * z i ^ 2) =
      -(β / 2) * (y ⬝ᵥ y - ∑ i, z i ^ 2 / lam i) +
        -(∑ i, (z i / √(lam i)) ^ 2 / (β⁻¹ + s * lam i)) / 2 := by
    rw [mul_sum_inv_mul_sq_eq hβ hs hlam]
    field_simp
    ring
  rw [hdet, hquad, hsum, exp_add]
  rw [hprod, mixtureWeight, mul_inv]
  ring

omit [DecidableEq κ] in
/-- `(1 + β s Aᵀ A)⁻¹` through the resolvent of `Aᵀ A`. -/
private lemma inv_one_add_smul_eq_smul_resolvent (A : Matrix κ ι ℝ) (hG : (Aᵀ * A).PosDef)
    {β s : ℝ} (hβ : 0 < β) (hs : 0 < s) :
    (1 + β • ((√s • A)ᵀ * (√s • A)))⁻¹ =
      (β * s)⁻¹ • (Aᵀ * A + (β * s)⁻¹ • 1)⁻¹ := by
  have hβs : 0 < β * s := mul_pos hβ hs
  have h : β • ((√s • A)ᵀ * (√s • A)) = (β * s) • (Aᵀ * A) := by
    rw [transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    rw [smul_smul, mul_assoc, mul_self_sqrt hs.le]
  have hu : IsUnit (Aᵀ * A + (β * s)⁻¹ • 1).det :=
    (hG.add_posSemidef (PosSemidef.smul PosSemidef.one (inv_nonneg.2 hβs.le))).det_pos.ne'.isUnit
  refine inv_eq_right_inv ?_
  have e : 1 + (β * s) • (Aᵀ * A) = (β * s) • (Aᵀ * A + (β * s)⁻¹ • 1) := by
    rw [smul_add, smul_smul, mul_inv_cancel₀ hβs.ne']
    rw [one_smul, add_comm]
  rw [h, e, Matrix.smul_mul, Matrix.mul_smul]
  rw [smul_smul, mul_inv_cancel₀ hβs.ne', one_smul]
  exact mul_nonsing_inv _ hu

omit [DecidableEq κ] in
/-- `√s` times the conditional posterior mean, through the resolvent of `Aᵀ A`. -/
private lemma sqrt_smul_posteriorMean_eq_resolvent (A : Matrix κ ι ℝ) (y : κ → ℝ)
    (hG : (Aᵀ * A).PosDef) {β s : ℝ} (hβ : 0 < β) (hs : 0 < s) :
    √s • (β • ((1 + β • ((√s • A)ᵀ * (√s • A)))⁻¹ *ᵥ ((√s • A)ᵀ *ᵥ y))) =
      (Aᵀ * A + (β * s)⁻¹ • 1)⁻¹ *ᵥ (Aᵀ *ᵥ y) := by
  have hc : √s * (β * ((β * s)⁻¹ * √s)) = 1 := by
    have := (sqrt_pos.2 hs).ne'
    field_simp
    rw [sq_sqrt hs.le]
  rw [inv_one_add_smul_eq_smul_resolvent A hG hβ hs, transpose_smul]
  simp only [smul_mulVec, mulVec_smul, smul_smul]
  rw [show √s * (β * (√s * (β * s)⁻¹)) = 1 by rw [← hc]; ring, one_smul]

omit [DecidableEq κ] in
/-- The posterior limit when `Aᵀ A` is positive definite, for an observable whose conditional
expectation given the variance is `β⁻¹ H₁ (R) + H₂ (R)` with `R = (Aᵀ A + (β s)⁻¹)⁻¹`. -/
private lemma tendsto_posterior_of_posDef_transpose_mul (A : Matrix κ ι ℝ) {y : κ → ℝ}
    (hG : (Aᵀ * A).PosDef) (hy : Aᵀ *ᵥ y ≠ 0) {ν : Measure ℝ} [IsFiniteMeasure ν] (hν : ν ≠ 0)
    (hs : ∀ᵐ s ∂ν, 0 < s) (f : ℝ → EuclideanSpace ℝ ι → ℝ) {H₁ H₂ : Matrix ι ι ℝ → ℝ}
    (h1c : Continuous H₁) (h2c : Continuous H₂)
    (hf : ∀ β s : ℝ, 0 < β → 0 < s → ∫ u, f s u ∂multivariateGaussian
        (WithLp.toLp 2 (β • ((1 + β • ((√s • A)ᵀ * (√s • A)))⁻¹ *ᵥ ((√s • A)ᵀ *ᵥ y))))
        (1 + β • ((√s • A)ᵀ * (√s • A)))⁻¹ =
      β⁻¹ * H₁ (Aᵀ * A + (β * s)⁻¹ • 1)⁻¹ + H₂ (Aᵀ * A + (β * s)⁻¹ • 1)⁻¹) :
    Tendsto (fun β => (∫ s, ∫ u, f s u *
          exp (-(β / 2) * ((y - (√s • A) *ᵥ u.ofLp) ⬝ᵥ (y - (√s • A) *ᵥ u.ofLp)))
            ∂stdGaussian (EuclideanSpace ℝ ι) ∂ν) /
        ∫ s, ∫ u, exp (-(β / 2) * ((y - (√s • A) *ᵥ u.ofLp) ⬝ᵥ (y - (√s • A) *ᵥ u.ofLp)))
            ∂stdGaussian (EuclideanSpace ℝ ι) ∂ν) atTop
      (𝓝 (H₂ (Aᵀ * A)⁻¹)) := by
  classical
  obtain ⟨U, -, hU2, hQU⟩ := hG.1.exists_orthogonal_mul_diagonal
  set lam := hG.1.eigenvalues
  have hlam : ∀ i, 0 < lam i := hG.eigenvalues_pos
  set z : ι → ℝ := fun i => (Uᵀ *ᵥ (Aᵀ *ᵥ y)) i / √(lam i) with hz
  have hz0 : z ≠ 0 := fun h => transpose_mulVec_ne_zero hU2 hy (funext fun i =>
    (div_eq_zero_iff.1 (congrFun h i)).resolve_right (sqrt_pos.2 (hlam i)).ne')
  obtain ⟨R, hres, hR⟩ := exists_resolvent_param hG
  have h0 : (Aᵀ * A)⁻¹ = R 0 := by simpa using hres 0 le_rfl
  obtain ⟨h1m, ⟨D₁, hD₁⟩, h1l⟩ := hR H₁ h1c
  obtain ⟨h2m, ⟨D₂, hD₂⟩, h2l⟩ := hR H₂ h2c
  obtain ⟨C, hC⟩ := exists_mixtureWeight_le hlam hz0
  have hw0 (β s : ℝ) : 0 ≤ mixtureWeight lam z β s :=
    mul_nonneg (inv_nonneg.2 (sqrt_nonneg _)) (exp_pos _).le
  set w' : ℝ → ℝ := fun s => (√(∏ i, lam i))⁻¹ *
    ((√s)⁻¹ ^ Fintype.card ι * exp (-(∑ i, (lam i)⁻¹ * z i ^ 2) / (2 * s))) with hw'
  have hw'pos (s : ℝ) (hs0 : 0 < s) : 0 < w' s :=
    mul_pos (inv_pos.2 (sqrt_pos.2 (Finset.prod_pos fun i _ => hlam i)))
      (mul_pos (pow_pos (inv_pos.2 (sqrt_pos.2 hs0)) _) (exp_pos _))
  have hFl (s : ℝ) (hs0 : 0 < s) : Tendsto (fun β => β⁻¹ * H₁ (R (β * s)⁻¹) + H₂ (R (β * s)⁻¹))
      atTop (𝓝 (H₂ (Aᵀ * A)⁻¹)) := by
    rw [h0]
    simpa using (tendsto_inv_atTop_zero.mul (h1l s hs0)).add (h2l s hs0)
  have hFb : ∀ᶠ β : ℝ in atTop, ∀ᵐ s ∂ν,
      |β⁻¹ * H₁ (R (β * s)⁻¹) + H₂ (R (β * s)⁻¹)| ≤ D₁ + D₂ := by
    filter_upwards [eventually_ge_atTop 1] with β hβ
    filter_upwards [hs] with s hs0
    have ht : 0 ≤ (β * s)⁻¹ := inv_nonneg.2 (mul_nonneg (zero_le_one.trans hβ) hs0.le)
    refine (abs_add_le _ _).trans (add_le_add ?_ (hD₂ _ ht))
    rw [abs_mul, abs_of_nonneg (inv_nonneg.2 (zero_le_one.trans hβ))]
    exact (mul_le_of_le_one_left (abs_nonneg _) (inv_le_one_of_one_le₀ hβ)).trans (hD₁ _ ht)
  have hlim := MeasureTheory.tendsto_integral_mul_div_integral (l := atTop) hν
    (w := mixtureWeight lam z)
    (F := fun β s => β⁻¹ * H₁ (R (β * s)⁻¹) + H₂ (R (β * s)⁻¹)) (integrable_const (D₁ + D₂))
    (fun β => by unfold mixtureWeight; fun_prop)
    (fun β => (((h1m.comp ((measurable_const_mul β).inv)).const_mul β⁻¹).add
      (h2m.comp ((measurable_const_mul β).inv))).aestronglyMeasurable)
    ((eventually_ge_atTop 1).mono fun β hβ => hs.mono fun s hs0 => ⟨hw0 β s, hC β hβ s hs0⟩)
    hFb (hs.mono fun s hs0 => tendsto_mixtureWeight hlam z hs0) (hs.mono hFl) (hs.mono hw'pos)
  have hw'i : ∫ s, w' s ∂ν ≠ 0 := integral_limitWeight_ne_zero _ hlam hz0 hν hs
  rw [integral_mul_const, mul_div_cancel_left₀ _ hw'i] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with β hβ
  exact (posterior_ratio_eq A y hβ (mul_ne_zero (exp_pos _).ne' (inv_ne_zero
      (pow_ne_zero _ (sqrt_pos.2 hβ).ne'))) (w := mixtureWeight lam z β)
    (fun s hs0 => evidence_eq_exp_mul_mixtureWeight A y hβ hs0 hU2 hlam hQU) hs f fun s hs0 => by
      rw [hf β s hβ hs0, hres _ (inv_nonneg.2 (mul_pos hβ hs0).le)]).symm

omit [DecidableEq κ] in
/-- **The posterior mean at zero temperature with more observations than weights**
(Zavatone-Veth, (13.110), for any law of the variance): if `Aᵀ A` is positive definite, the
posterior mean tends to the least squares solution `(Aᵀ A)⁻¹ Aᵀ y`. -/
theorem tendsto_posteriorMean_of_posDef_transpose_mul (A : Matrix κ ι ℝ) {y : κ → ℝ}
    (hG : (Aᵀ * A).PosDef) (hy : Aᵀ *ᵥ y ≠ 0) {ν : Measure ℝ} [IsFiniteMeasure ν] (hν : ν ≠ 0)
    (hs : ∀ᵐ s ∂ν, 0 < s) (a : ι → ℝ) :
    Tendsto (fun β => (∫ s, ∫ u, (a ⬝ᵥ (√s • u.ofLp)) *
          exp (-(β / 2) * ((y - (√s • A) *ᵥ u.ofLp) ⬝ᵥ (y - (√s • A) *ᵥ u.ofLp)))
            ∂stdGaussian (EuclideanSpace ℝ ι) ∂ν) /
        ∫ s, ∫ u, exp (-(β / 2) * ((y - (√s • A) *ᵥ u.ofLp) ⬝ᵥ (y - (√s • A) *ᵥ u.ofLp)))
            ∂stdGaussian (EuclideanSpace ℝ ι) ∂ν) atTop
      (𝓝 (a ⬝ᵥ (Aᵀ * A)⁻¹ *ᵥ (Aᵀ *ᵥ y))) := by
  refine tendsto_posterior_of_posDef_transpose_mul A hG hy hν hs
    (fun s u => a ⬝ᵥ (√s • u.ofLp)) (H₁ := fun _ => 0)
    (H₂ := fun R => a ⬝ᵥ R *ᵥ (Aᵀ *ᵥ y)) continuous_const
    (continuous_const.dotProduct (continuous_id.matrix_mulVec continuous_const))
    fun β s hβ hs0 => ?_
  have hco (u : EuclideanSpace ℝ ι) :
      a ⬝ᵥ (√s • u.ofLp) = ⟪WithLp.toLp 2 (√s • a), u⟫_ℝ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm u.ofLp]
    rw [WithLp.ofLp_toLp, dotProduct_smul, smul_dotProduct]
  simp only [hco]
  rw [integral_inner IsGaussian.integrable_fun_id, integral_id_multivariateGaussian, ← hco]
  rw [sqrt_smul_posteriorMean_eq_resolvent A y hG hβ hs0, mul_zero, zero_add]

omit [DecidableEq κ] in
/-- **The posterior error at zero temperature with more observations than weights**
(Zavatone-Veth, (13.110)–(13.111), for any law of the variance): if `Aᵀ A` is positive definite,
the mean squared error of a linear image `M w` tends to the error of the least squares solution,
so that the thermal variance vanishes. -/
theorem tendsto_posteriorSqError_of_posDef_transpose_mul {α : Type*} [Fintype α]
    (A : Matrix κ ι ℝ) {y : κ → ℝ} (hG : (Aᵀ * A).PosDef) (hy : Aᵀ *ᵥ y ≠ 0) {ν : Measure ℝ}
    [IsFiniteMeasure ν] (hν : ν ≠ 0) (hs : ∀ᵐ s ∂ν, 0 < s) (M : Matrix α ι ℝ) (θ : α → ℝ) :
    Tendsto (fun β => (∫ s, ∫ u, ((θ - M *ᵥ (√s • u.ofLp)) ⬝ᵥ (θ - M *ᵥ (√s • u.ofLp))) *
          exp (-(β / 2) * ((y - (√s • A) *ᵥ u.ofLp) ⬝ᵥ (y - (√s • A) *ᵥ u.ofLp)))
            ∂stdGaussian (EuclideanSpace ℝ ι) ∂ν) /
        ∫ s, ∫ u, exp (-(β / 2) * ((y - (√s • A) *ᵥ u.ofLp) ⬝ᵥ (y - (√s • A) *ᵥ u.ofLp)))
            ∂stdGaussian (EuclideanSpace ℝ ι) ∂ν) atTop
      (𝓝 ((θ - M *ᵥ ((Aᵀ * A)⁻¹ *ᵥ (Aᵀ *ᵥ y))) ⬝ᵥ
        (θ - M *ᵥ ((Aᵀ * A)⁻¹ *ᵥ (Aᵀ *ᵥ y))))) := by
  have hv : Continuous fun R : Matrix ι ι ℝ => θ - M *ᵥ (R *ᵥ (Aᵀ *ᵥ y)) :=
    continuous_const.sub (continuous_const.matrix_mulVec
      (continuous_id.matrix_mulVec continuous_const))
  refine tendsto_posterior_of_posDef_transpose_mul A hG hy hν hs
    (fun s u => (θ - M *ᵥ (√s • u.ofLp)) ⬝ᵥ (θ - M *ᵥ (√s • u.ofLp)))
    (H₁ := fun R => (M * R * Mᵀ).trace)
    (H₂ := fun R => (θ - M *ᵥ (R *ᵥ (Aᵀ *ᵥ y))) ⬝ᵥ (θ - M *ᵥ (R *ᵥ (Aᵀ *ᵥ y))))
    ((continuous_const.matrix_mul continuous_id).matrix_mul continuous_const).matrix_trace
    (hv.dotProduct hv) fun β s hβ hs0 => ?_
  have hS : (1 + β • ((√s • A)ᵀ * (√s • A)))⁻¹.PosSemidef :=
    (PosDef.one.add_posSemidef (PosSemidef.smul
      (by simpa using posSemidef_conjTranspose_mul_self (√s • A)) hβ.le)).inv.posSemidef
  have hco (u : ι → ℝ) : M *ᵥ (√s • u) = (√s • M) *ᵥ u := by rw [mulVec_smul, smul_mulVec]
  have htr (P : Matrix ι ι ℝ) : (√s • M) * P * (√s • M)ᵀ = s • (M * P * Mᵀ) := by
    rw [transpose_smul, Matrix.smul_mul, Matrix.smul_mul]
    rw [Matrix.mul_smul, smul_smul, mul_self_sqrt hs0.le]
  simp only [hco]
  rw [integral_sq_sub_mulVec_multivariateGaussian _ _ _ hS, htr, trace_smul, smul_eq_mul]
  have hmean : (√s • M) *ᵥ (β • ((1 + β • ((√s • A)ᵀ * (√s • A)))⁻¹ *ᵥ ((√s • A)ᵀ *ᵥ y))) =
      M *ᵥ ((Aᵀ * A + (β * s)⁻¹ • 1)⁻¹ *ᵥ (Aᵀ *ᵥ y)) := by
    rw [← hco, sqrt_smul_posteriorMean_eq_resolvent A y hG hβ hs0]
  have htrace : s * (M * (1 + β • ((√s • A)ᵀ * (√s • A)))⁻¹ * Mᵀ).trace =
      β⁻¹ * (M * (Aᵀ * A + (β * s)⁻¹ • 1)⁻¹ * Mᵀ).trace := by
    rw [inv_one_add_smul_eq_smul_resolvent A hG hβ hs0, Matrix.mul_smul, Matrix.smul_mul]
    rw [trace_smul, smul_eq_mul, ← mul_assoc]
    congr 1
    field_simp
  rw [hmean, htrace, add_comm]

end Overdetermined

end ProbabilityTheory
