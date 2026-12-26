/-
Copyright (c) 2026 Anh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anh Nguyen
-/
module

public import LeanMachineLearning.ForMathlib.LinearAlgebra.Matrix.CoResolvent
public import LeanMachineLearning.ForMathlib.LinearAlgebra.Matrix.RidgeResolvent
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

/-- A weighted average converges when the weights and the functions converge and both are
dominated. -/
private lemma tendsto_integral_mul_div_integral {ν : Measure ℝ} [IsFiniteMeasure ν] (hν : ν ≠ 0)
    (hs : ∀ᵐ s ∂ν, 0 < s) (hint : Integrable id ν) {w F : ℝ → ℝ → ℝ} {w' F' : ℝ → ℝ} {C D : ℝ}
    (hwm : ∀ β, Measurable (w β)) (hFm : ∀ β, Measurable (F β))
    (hw : ∀ β, 1 ≤ β → ∀ s, 0 < s → 0 ≤ w β s ∧ w β s ≤ C)
    (hF : ∀ β, 1 ≤ β → ∀ s, 0 < s → |F β s| ≤ D * (1 + s))
    (hwl : ∀ s, 0 < s → Tendsto (w · s) atTop (𝓝 (w' s)))
    (hFl : ∀ s, 0 < s → Tendsto (F · s) atTop (𝓝 (F' s))) (hw' : ∀ s, 0 < s → 0 < w' s) :
    Tendsto (fun β => (∫ s, w β s * F β s ∂ν) / ∫ s, w β s ∂ν) atTop
      (𝓝 ((∫ s, w' s * F' s ∂ν) / ∫ s, w' s ∂ν)) := by
  have hnum : Tendsto (fun β => ∫ s, w β s * F β s ∂ν) atTop (𝓝 (∫ s, w' s * F' s ∂ν)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun s => C * (D * (1 + s)))
      (.of_forall fun β => ((hwm β).mul (hFm β)).aestronglyMeasurable) ?_
      ((((integrable_const 1).add hint).const_mul D).const_mul C) ?_
    · filter_upwards [eventually_ge_atTop 1] with β hβ
      filter_upwards [hs] with s hs0
      obtain ⟨h0, h1⟩ := hw β hβ s hs0
      rw [norm_mul, Real.norm_of_nonneg h0]
      exact mul_le_mul h1 (hF β hβ s hs0) (norm_nonneg _) (h0.trans h1)
    · filter_upwards [hs] with s hs0
      exact (hwl s hs0).mul (hFl s hs0)
  have hbound : ∀ᶠ β in atTop, ∀ᵐ s ∂ν, ‖w β s‖ ≤ C := by
    filter_upwards [eventually_ge_atTop 1] with β hβ
    filter_upwards [hs] with s hs0
    rw [Real.norm_of_nonneg (hw β hβ s hs0).1]
    exact (hw β hβ s hs0).2
  have hden : Tendsto (fun β => ∫ s, w β s ∂ν) atTop (𝓝 (∫ s, w' s ∂ν)) :=
    tendsto_integral_filter_of_dominated_convergence (fun _ => C)
      (.of_forall fun β => (hwm β).aestronglyMeasurable) hbound (integrable_const C)
      (hs.mono fun s hs0 => hwl s hs0)
  refine hnum.div hden ?_
  have hm : AEStronglyMeasurable w' ν := aestronglyMeasurable_of_tendsto_ae atTop
    (fun β => (hwm β).aestronglyMeasurable) (hs.mono fun s hs0 => hwl s hs0)
  have hi : Integrable w' ν := by
    refine Integrable.of_bound hm C (hs.mono fun s hs0 => ?_)
    refine le_of_tendsto (hwl s hs0).norm ?_
    filter_upwards [eventually_ge_atTop 1] with β hβ
    rw [Real.norm_of_nonneg (hw β hβ s hs0).1]
    exact (hw β hβ s hs0).2
  refine (integral_pos_iff_support_of_nonneg_ae (hs.mono fun s hs0 => (hw' s hs0).le) hi).2
    (pos_iff_ne_zero.2 fun h0 => hν ?_) |>.ne'
  refine Measure.measure_univ_eq_zero.1 (measure_mono_null_ae ?_ h0)
  filter_upwards [hs] with s hs0 _
  exact (hw' s hs0).ne'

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

/-- A positive definite matrix in diagonal form, together with its shifted inverses. -/
private lemma exists_diagonal_form {Q : Matrix κ κ ℝ} (hQ : Q.PosDef) :
    ∃ (U : Matrix κ κ ℝ) (lam : κ → ℝ), Uᵀ * U = 1 ∧ U * Uᵀ = 1 ∧ (∀ i, 0 < lam i) ∧
      Q = U * diagonal lam * Uᵀ := by
  set U : Matrix κ κ ℝ := (hQ.1.eigenvectorUnitary : Matrix κ κ ℝ) with hU
  have h1 : Uᵀ * U = 1 := by
    have h := mem_unitaryGroup_iff'.1 hQ.1.eigenvectorUnitary.property
    rwa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at h
  refine ⟨U, hQ.1.eigenvalues, h1, mul_eq_one_comm.1 h1, hQ.eigenvalues_pos, ?_⟩
  conv_lhs => rw [hQ.1.spectral_theorem]
  rw [Unitary.conjStarAlgAut_apply, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]
  rfl

section Diagonal

variable {U : Matrix κ κ ℝ} (h1 : Uᵀ * U = 1) (h2 : U * Uᵀ = 1)
include h1 h2

omit h1 in
private lemma det_conj_diagonal (d : κ → ℝ) : (U * diagonal d * Uᵀ).det = ∏ i, d i := by
  rw [det_mul_right_comm, h2, one_mul, det_diagonal]

private lemma inv_conj_diagonal {d : κ → ℝ} (hd : ∀ i, d i ≠ 0) :
    (U * diagonal d * Uᵀ)⁻¹ = U * diagonal (fun i => (d i)⁻¹) * Uᵀ := by
  refine inv_eq_right_inv ?_
  have h : diagonal d * diagonal (fun i => (d i)⁻¹) = (1 : Matrix κ κ ℝ) := by
    rw [diagonal_mul_diagonal, ← diagonal_one]
    exact congrArg _ (funext fun i => mul_inv_cancel₀ (hd i))
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Uᵀ, h1, Matrix.one_mul, ← Matrix.mul_assoc (diagonal d)]
  rw [h, Matrix.one_mul, h2]

omit h1 in
private lemma conj_diagonal_add_smul_one (d : κ → ℝ) (t : ℝ) :
    U * diagonal d * Uᵀ + t • 1 = U * diagonal (fun i => d i + t) * Uᵀ := by
  have h : diagonal (fun i => d i + t) = diagonal d + t • (1 : Matrix κ κ ℝ) := by
    rw [smul_one_eq_diagonal, diagonal_add]
  rw [h, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul]
  rw [Matrix.mul_one, Matrix.smul_mul, h2]

end Diagonal

private lemma dotProduct_conj_diagonal (U : Matrix κ κ ℝ) (d y : κ → ℝ) :
    y ⬝ᵥ (U * diagonal d * Uᵀ) *ᵥ y = ∑ i, d i * (Uᵀ *ᵥ y) i ^ 2 := by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mulVec_diagonal]
  ring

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
    {U : Matrix κ κ ℝ} {lam : κ → ℝ} (hU1 : Uᵀ * U = 1) (hU2 : U * Uᵀ = 1)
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
  rw [hN, det_conj_diagonal hU2, inv_conj_diagonal hU1 hU2     fun i => (mul_pos hβ (hpos i)).ne']
  rw [dotProduct_conj_diagonal, hprod, hsum]
  rw [mixtureWeight, mul_inv, mul_assoc]

/-- The posterior expectation at finite `β` in terms of the rescaled evidence. -/
private lemma posterior_ratio_eq (A : Matrix κ ι ℝ) {y : κ → ℝ} {β : ℝ} (hβ : 0 < β)
    {U : Matrix κ κ ℝ} {lam : κ → ℝ} (hU1 : Uᵀ * U = 1) (hU2 : U * Uᵀ = 1)
    (hlam : ∀ i, 0 < lam i) (hQ : A * Aᵀ = U * diagonal lam * Uᵀ) {ν : Measure ℝ}
    (hs : ∀ᵐ s ∂ν, 0 < s) (f : ℝ → EuclideanSpace ℝ ι → ℝ) {F : ℝ → ℝ}
    (hF : ∀ s, 0 < s → ∫ u, f s u ∂multivariateGaussian
        (WithLp.toLp 2 (β • ((1 + β • ((√s • A)ᵀ * (√s • A)))⁻¹ *ᵥ ((√s • A)ᵀ *ᵥ y))))
        (1 + β • ((√s • A)ᵀ * (√s • A)))⁻¹ = F s) :
    (∫ s, ∫ u, f s u *
          exp (-(β / 2) * ((y - (√s • A) *ᵥ u.ofLp) ⬝ᵥ (y - (√s • A) *ᵥ u.ofLp)))
            ∂stdGaussian (EuclideanSpace ℝ ι) ∂ν) /
        (∫ s, ∫ u, exp (-(β / 2) * ((y - (√s • A) *ᵥ u.ofLp) ⬝ᵥ (y - (√s • A) *ᵥ u.ofLp)))
            ∂stdGaussian (EuclideanSpace ℝ ι) ∂ν) =
      (∫ s, mixtureWeight lam (Uᵀ *ᵥ y) β s * F s ∂ν) /
        ∫ s, mixtureWeight lam (Uᵀ *ᵥ y) β s ∂ν := by
  have hZ (s : ℝ) (hs0 : 0 < s) :
      ∫ u, exp (-(β / 2) * ((y - (√s • A) *ᵥ u.ofLp) ⬝ᵥ (y - (√s • A) *ᵥ u.ofLp)))
        ∂stdGaussian (EuclideanSpace ℝ ι) =
      (√β ^ Fintype.card κ)⁻¹ * mixtureWeight lam (Uᵀ *ᵥ y) β s := by
    rw [integral_exp_sq_residual_stdGaussian _ y hβ]
    exact evidence_eq_mixtureWeight A hβ hs0 hU1 hU2 hlam hQ y
  have hnum : ∀ᵐ s ∂ν, ∫ u, f s u *
        exp (-(β / 2) * ((y - (√s • A) *ᵥ u.ofLp) ⬝ᵥ (y - (√s • A) *ᵥ u.ofLp)))
          ∂stdGaussian (EuclideanSpace ℝ ι) =
      (√β ^ Fintype.card κ)⁻¹ * (mixtureWeight lam (Uᵀ *ᵥ y) β s * F s) := by
    filter_upwards [hs] with s hs0
    rw [integral_mul_exp_sq_residual_stdGaussian _ y hβ, hZ s hs0, hF s hs0, mul_assoc]
  rw [integral_congr_ae hnum, integral_congr_ae (hs.mono hZ), integral_const_mul]
  rw [integral_const_mul, mul_div_mul_left _ _ (inv_ne_zero (pow_ne_zero _ (sqrt_pos.2 hβ).ne'))]

/-- The resolvent `(Q + t)⁻¹` of a positive definite matrix on `t ≥ 0`: every continuous function
of it is bounded there and converges as `t = (β s)⁻¹ → 0`. -/
private lemma exists_resolvent_param {Q : Matrix κ κ ℝ} (hQ : Q.PosDef) :
    ∃ R : ℝ → Matrix κ κ ℝ, (∀ t, 0 ≤ t → (Q + t • 1)⁻¹ = R t) ∧
      ∀ H : Matrix κ κ ℝ → ℝ, Continuous H → Measurable (fun t => H (R t)) ∧
        (∃ D, ∀ t, 0 ≤ t → |H (R t)| ≤ D) ∧
        ∀ s : ℝ, 0 < s → Tendsto (fun β => H (R (β * s)⁻¹)) atTop (𝓝 (H (R 0))) := by
  obtain ⟨U, lam, hU1, hU2, hlam, hQU⟩ := exists_diagonal_form hQ
  set d : ℝ → κ → ℝ := fun t i => (lam i + t)⁻¹ with hd
  set V : (κ → ℝ) → Matrix κ κ ℝ := fun v => U * diagonal v * Uᵀ with hV
  have hVc : Continuous V :=
    (continuous_const.matrix_mul continuous_id.matrix_diagonal).matrix_mul continuous_const
  have hdm : Measurable d := measurable_pi_iff.2 fun i => (measurable_id.const_add (lam i)).inv
  refine ⟨fun t => V (d t), fun t ht => ?_, fun H hH => ⟨?_, ?_, fun s hs => ?_⟩⟩
  · rw [hQU, conj_diagonal_add_smul_one hU2, inv_conj_diagonal hU1 hU2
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
  obtain ⟨U, lam, hU1, hU2, hlam, hQU⟩ := exists_diagonal_form hQ
  set z := Uᵀ *ᵥ y with hz
  have hz0 : z ≠ 0 := fun h => hy (by
    have := congrArg (U *ᵥ ·) h
    simpa [hz, mulVec_mulVec, hU2] using this)
  obtain ⟨R, hres, hR⟩ := exists_resolvent_param hQ
  have h0 : (A * Aᵀ)⁻¹ = R 0 := by simpa using hres 0 le_rfl
  obtain ⟨h1m, ⟨D₁, hD₁⟩, h1l⟩ := hR H₁ h1c
  obtain ⟨h2m, ⟨D₂, hD₂⟩, h2l⟩ := hR H₂ h2c
  set F : ℝ → ℝ → ℝ := fun β s => s * H₁ (R (β * s)⁻¹) + H₂ (R (β * s)⁻¹) with hF
  have hFb (β : ℝ) (hβ : 1 ≤ β) (s : ℝ) (hs0 : 0 < s) : |F β s| ≤ max D₁ D₂ * (1 + s) := by
    have ht : 0 ≤ (β * s)⁻¹ := inv_nonneg.2 (mul_nonneg (zero_le_one.trans hβ) hs0.le)
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_pos hs0, mul_add]
    rw [mul_one, add_comm (max D₁ D₂), mul_comm (max D₁ D₂)]
    exact add_le_add (mul_le_mul_of_nonneg_left ((hD₁ _ ht).trans (le_max_left _ _)) hs0.le)
      ((hD₂ _ ht).trans (le_max_right _ _))
  obtain ⟨C, hC⟩ := exists_mixtureWeight_le hlam hz0
  have hw0 (β s : ℝ) : 0 ≤ mixtureWeight lam z β s :=
    mul_nonneg (inv_nonneg.2 (sqrt_nonneg _)) (exp_pos _).le
  set w' : ℝ → ℝ := fun s => (√(∏ i, lam i))⁻¹ *
    ((√s)⁻¹ ^ Fintype.card κ * exp (-(y ⬝ᵥ (A * Aᵀ)⁻¹ *ᵥ y) / (2 * s))) with hw'
  have hdet : 0 < √(∏ i, lam i) := sqrt_pos.2 (Finset.prod_pos fun i _ => hlam i)
  have hwl (s : ℝ) (hs0 : 0 < s) : Tendsto (mixtureWeight lam z · s) atTop (𝓝 (w' s)) := by
    simp only [hw']
    rw [hQU, inv_conj_diagonal hU1 hU2 fun i => (hlam i).ne', dotProduct_conj_diagonal, ← hz]
    exact tendsto_mixtureWeight hlam z hs0
  have hFl (s : ℝ) (hs0 : 0 < s) : Tendsto (fun β => F β s) atTop
      (𝓝 (s * H₁ (A * Aᵀ)⁻¹ + H₂ (A * Aᵀ)⁻¹)) := by
    rw [h0]
    exact ((h1l s hs0).const_mul s).add (h2l s hs0)
  have hlim := tendsto_integral_mul_div_integral hν hs hint (w := mixtureWeight lam z) (F := F)
    (w' := w') (F' := fun s => s * H₁ (A * Aᵀ)⁻¹ + H₂ (A * Aᵀ)⁻¹)
    (fun β => by unfold mixtureWeight; fun_prop)
    (fun β => (measurable_id.mul (h1m.comp ((measurable_const_mul β).inv))).add
      (h2m.comp ((measurable_const_mul β).inv)))
    (fun β hβ s hs0 => ⟨hw0 β s, hC β hβ s hs0⟩) hFb hwl hFl
    (fun s hs0 => mul_pos (inv_pos.2 hdet)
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
  exact (posterior_ratio_eq A hβ hU1 hU2 hlam hQU hs f fun s hs0 => by
    rw [hf β s hβ hs0, hres _ (inv_nonneg.2 (mul_pos hβ hs0).le)]).symm

/-- The limiting law of the variance, with density `s ^ (-p / 2) exp (-c / (2 s))`, is integrable
together with its first moment and is not zero. -/
private lemma limitDensity_integrable (p : ℕ) {c : ℝ} (hc : 0 < c) {ν : Measure ℝ}
    [IsFiniteMeasure ν] (hν : ν ≠ 0) (hs : ∀ᵐ s ∂ν, 0 < s) (hint : Integrable id ν) :
    Integrable (fun s => (√s)⁻¹ ^ p * exp (-c / (2 * s))) ν ∧
      Integrable (fun s => (√s)⁻¹ ^ p * exp (-c / (2 * s)) * s) ν ∧
      0 < ∫ s, (√s)⁻¹ ^ p * exp (-c / (2 * s)) ∂ν := by
  obtain ⟨C, hC⟩ := exists_sqrt_pow_mul_exp_neg_le p (half_pos hc)
  have hbd : ∀ᵐ s ∂ν, ‖(√s)⁻¹ ^ p * exp (-c / (2 * s))‖ ≤ C := by
    filter_upwards [hs] with s hs0
    rw [Real.norm_of_nonneg (by positivity)]
    refine le_of_eq_of_le ?_ (hC s⁻¹ (inv_nonneg.2 hs0.le))
    rw [sqrt_inv]
    congr 2
    field_simp
  have hm : Measurable fun s : ℝ => (√s)⁻¹ ^ p * exp (-c / (2 * s)) := by fun_prop
  have hi := Integrable.of_bound hm.aestronglyMeasurable C hbd
  refine ⟨hi, ?_, ?_⟩
  · exact hint.bdd_mul hm.aestronglyMeasurable hbd
  · refine (integral_pos_iff_support_of_nonneg_ae (hs.mono fun s _ => by positivity) hi).2
      (pos_iff_ne_zero.2 fun h0 => hν ?_)
    refine Measure.measure_univ_eq_zero.1 (measure_mono_null_ae ?_ h0)
    filter_upwards [hs] with s hs0 _
    exact (mul_pos (pow_pos (inv_pos.2 (sqrt_pos.2 hs0)) _) (exp_pos _)).ne'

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

end ProbabilityTheory
