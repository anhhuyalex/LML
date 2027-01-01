/-
Copyright (c) 2027 Anh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anh Nguyen
-/
module

public import LeanMachineLearning.Optimization.LinearRegression.DoubleDescent.RandomFeatureRidge
import LeanMachineLearning.ForMathlib.LinearAlgebra.Matrix.RidgeResolvent
import LeanMachineLearning.ForMathlib.LinearAlgebra.Matrix.CoResolvent
import LeanMachineLearning.ForMathlib.Probability.RandomMatrix.Ridge.RidgeEffectiveRegularization
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Matrix.GaussianMatrixNorm

/-!
# Ridge regression with a teacher on the latent Gaussian variables

Samples have latent variables `g ∼ N(0, I)`, features `M g` and labels `g · w`. Ridge regression
with penalty `λ > 0` on the features returns `v`, and for an isotropic `w` the mean of
`‖Mᵀ v - w‖²` is `λ² tr (Pᵀ P) / dim g` with `P = (G Σ̂ + λ)⁻¹`, where `G = Mᵀ M` and `Σ̂` is the
empirical covariance of the latent variables. So the error depends on `M` only through `G`, and
`G` may be singular: the features then see only part of the teacher.

For any positive semidefinite `G`, independent of the samples and bounded with probability tending
to one, the error is close in the proportional regime to
`(1 - 2 tr F / n + tr F² / n) / (1 - tr F² / p)`, where `F = G (G + ν)⁻¹` and
`ν - λ = ν tr F / p`, `n` is the latent dimension and `p` the number of samples.

The proof replaces `G` by `G + η`, which is a Gram matrix with a trivial kernel, applies the
deterministic equivalent for a teacher on the features, and lets `η ↓ 0` using that both the error
and its equivalent are Lipschitz in `G`.

## Main results

* `LinearRegression.DoubleDescent.ridge_latent_sub_one_eq`: `Mᵀ v - w` in terms of `G`.
* `LinearRegression.DoubleDescent.tendsto_lintegral_ridge_latentTeacher`

## References

* The deterministic equivalent for a teacher on the features is that of F. Bach, *High-dimensional
  analysis of double descent for linear regression with random projections*, SIAM Journal on
  Mathematics of Data Science 6 (2024). The extension to a teacher on the latent variables by this
  perturbation argument is not taken from a source.
-/

public section

open MeasureTheory ProbabilityTheory Matrix Filter
open scoped Matrix.Norms.L2Operator Topology ENNReal

namespace LinearRegression.DoubleDescent

set_option quotPrecheck false

local notation "𝐅[" M ", " t "]" => (M * (M + t • 1)⁻¹)

universe u

variable {d e : Type*} [Fintype d] [DecidableEq d] [Fintype e] [DecidableEq e]

/-- **Ridge regression with a teacher on the latent variables.** With features `M g`, latent
covariance `Σ̂ = S` and `B = Mᵀ (M S Mᵀ + λ)⁻¹ M S - 1`, which maps the teacher `w` to the error
`Mᵀ v - w`: `(Mᵀ M S + λ) B = -λ`. -/
theorem ridge_latent_sub_one_eq (M : Matrix d e ℝ) {S : Matrix e e ℝ} (hS : S.PosSemidef)
    {lam : ℝ} (hlam : 0 < lam) :
    Mᵀ * M * S + lam • 1 = -lam • (Mᵀ * (M * S * Mᵀ + lam • 1)⁻¹ * M * S - 1)⁻¹ ∧
      IsUnit (Mᵀ * M * S + lam • 1).det ∧
      Mᵀ * (M * S * Mᵀ + lam • 1)⁻¹ * M * S - 1 = -(lam • (Mᵀ * M * S + lam • 1)⁻¹) := by
  set R := (M * S * Mᵀ + lam • 1)⁻¹ with hR
  set B := Mᵀ * R * M * S - 1 with hB
  have hpsd : (M * S * Mᵀ).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using hS.mul_mul_conjTranspose_same M
  have hRinv : (M * S * Mᵀ + lam • 1) * R = 1 := mul_nonsing_inv _
    ((isUnit_iff_isUnit_det _).1 (hpsd.isUnit_add_smul_one hlam))
  have h1 : (Mᵀ * M * S + lam • 1) * (Mᵀ * R * M * S) = Mᵀ * M * S := by
    have h : (Mᵀ * M * S + lam • 1) * Mᵀ = Mᵀ * (M * S * Mᵀ + lam • 1) := by
      simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
        Matrix.mul_one, Matrix.mul_assoc]
    rw [show (Mᵀ * M * S + lam • 1) * (Mᵀ * R * M * S) =
        (Mᵀ * M * S + lam • 1) * Mᵀ * R * M * S by simp only [Matrix.mul_assoc], h,
      Matrix.mul_assoc Mᵀ _ R, hRinv, Matrix.mul_one]
  have h2 : (Mᵀ * M * S + lam • 1) * B = -(lam • 1) := by
    rw [hB, Matrix.mul_sub, h1, Matrix.mul_one]
    abel
  have h3 : (Mᵀ * M * S + lam • 1) * (-lam⁻¹ • B) = 1 := by
    rw [Matrix.mul_smul, h2, smul_neg, neg_smul, neg_neg, smul_smul, inv_mul_cancel₀ hlam.ne',
      one_smul]
  have hunit := isUnit_det_of_right_inverse h3
  have h4 : B = -(lam • (Mᵀ * M * S + lam • 1)⁻¹) := by
    rw [inv_eq_right_inv h3, smul_smul, mul_neg, mul_inv_cancel₀ hlam.ne', neg_one_smul, neg_neg]
  refine ⟨?_, hunit, h4⟩
  have hBinv : B⁻¹ = -lam⁻¹ • (Mᵀ * M * S + lam • 1) := by
    refine inv_eq_left_inv ?_
    rw [Matrix.smul_mul, h2, smul_neg, neg_smul, neg_neg, smul_smul, inv_mul_cancel₀ hlam.ne',
      one_smul]
  rw [hBinv, smul_smul, neg_mul_neg, mul_inv_cancel₀ hlam.ne', one_smul]

/-- A positive semidefinite matrix is a Gram matrix of a square matrix. -/
private lemma exists_transpose_mul_self_eq {e : Type*} [Fintype e]
    {N : Matrix e e ℝ} (hN : N.PosSemidef) : ∃ H : Matrix e e ℝ, Hᵀ * H = N := by
  classical
  open scoped MatrixOrder in
  obtain ⟨H, hH⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.1 hN.nonneg
  exact ⟨H, by rw [hH, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]⟩

/-- The operator norm of `(G S + λ)⁻¹` for positive semidefinite `G = Mᵀ M` and `S`. -/
private lemma norm_inv_mul_add_le (M : Matrix e e ℝ) {S : Matrix e e ℝ} (hS : S.PosSemidef)
    {lam s K : ℝ} (hlam : 0 < lam) (hG : ‖Mᵀ * M‖ ≤ s) (hK : ‖S‖ ≤ K) :
    ‖(Mᵀ * M * S + lam • 1)⁻¹‖ ≤ (s * K / lam + 1) / lam := by
  obtain ⟨-, -, h⟩ := ridge_latent_sub_one_eq M hS hlam
  set R := (M * S * Mᵀ + lam • 1)⁻¹ with hR
  have hpsd : (M * S * Mᵀ).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using hS.mul_mul_conjTranspose_same M
  have hRn : ‖R‖ ≤ lam⁻¹ := hpsd.l2_opNorm_inv_add_smul_one_le hlam
  have hs0 : 0 ≤ s := (norm_nonneg _).trans hG
  have hMn : ‖Mᵀ‖ * ‖M‖ ≤ s := by
    have h := l2_opNorm_conjTranspose_mul_self M
    rw [conjTranspose_eq_transpose_of_trivial] at h
    have ht : ‖Mᵀ‖ = ‖M‖ := by
      rw [← conjTranspose_eq_transpose_of_trivial, l2_opNorm_conjTranspose]
    rwa [ht, ← h]
  have h1 : ‖Mᵀ * R * M * S‖ ≤ s * K / lam := by
    refine (norm_mul_le _ _).trans ?_
    refine (mul_le_mul_of_nonneg_right ((norm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))) (norm_nonneg _)).trans ?_
    calc ‖Mᵀ‖ * ‖R‖ * ‖M‖ * ‖S‖ = (‖Mᵀ‖ * ‖M‖) * ‖R‖ * ‖S‖ := by ring
      _ ≤ s * lam⁻¹ * K := by gcongr
      _ = s * K / lam := by ring
  have h2 : (Mᵀ * M * S + lam • 1)⁻¹ = -lam⁻¹ • (Mᵀ * R * M * S - 1) := by
    rw [h, smul_neg, neg_smul, neg_neg, smul_smul, inv_mul_cancel₀ hlam.ne', one_smul]
  have hone : ‖(1 : Matrix e e ℝ)‖ ≤ 1 := by
    rcases isEmpty_or_nonempty e with h | h
    · rw [Subsingleton.elim (1 : Matrix e e ℝ) 0, norm_zero]
      exact zero_le_one
    · exact norm_one.le
  rw [h2, norm_smul, norm_neg, Real.norm_of_nonneg (inv_nonneg.2 hlam.le), inv_mul_eq_div]
  gcongr
  exact (norm_sub_le _ _).trans (add_le_add h1 hone)

/-- The identities for a teacher on the inputs: with features `M g`, `G = Mᵀ M` invertible and the
signal covariance `M G⁻² Mᵀ`, every trace reduces to one of `G`. -/
private lemma input_teacher_traces {d e : Type*} [Fintype d] [DecidableEq d] [Fintype e]
    [DecidableEq e] (M : Matrix d e ℝ) (hG : IsUnit (Mᵀ * M).det) {t : ℝ} (ht : 0 < t) :
    (M * Mᵀ * (M * Mᵀ + t • 1)⁻¹).trace = 𝐅[Mᵀ * M, t].trace ∧
      (M * Mᵀ * (M * Mᵀ + t • 1)⁻¹ * (M * Mᵀ) * (M * Mᵀ + t • 1)⁻¹).trace =
        (𝐅[Mᵀ * M, t] ^ 2).trace ∧
      (M * (Mᵀ * M)⁻¹ * (Mᵀ * M)⁻¹ * Mᵀ * (M * Mᵀ + t • 1)⁻¹ * (M * Mᵀ) *
          (M * Mᵀ + t • 1)⁻¹).trace =
        ((Mᵀ * M + t • 1)⁻¹ * (Mᵀ * M + t • 1)⁻¹).trace := by
  set G := Mᵀ * M with hGdef
  set T := (M * Mᵀ + t • 1)⁻¹ with hT
  set U := (G + t • 1)⁻¹ with hU
  have hpush : T * M = M * U := by
    have h : IsUnit (Mᵀ * M - (-t) • 1).det := by
      have hpsd : (Mᵀ * M).PosSemidef := by
        simpa only [conjTranspose_eq_transpose_of_trivial] using
          posSemidef_conjTranspose_mul_self M
      rw [neg_smul, sub_neg_eq_add]
      exact (isUnit_iff_isUnit_det _).1 (hpsd.isUnit_add_smul_one ht)
    simpa only [neg_smul, sub_neg_eq_add] using
      inv_mul_sub_smul_one_mul (U := M) (V := Mᵀ) (neg_ne_zero.2 ht.ne') h
  have hkey : Mᵀ * (T * M) = G * U := by rw [hpush, ← Matrix.mul_assoc]
  have hGpsd : G.PosSemidef := by
    simpa [hGdef] using posSemidef_conjTranspose_mul_self M
  have hcomm : U * G = G * U := hGpsd.inv_add_smul_one_mul_comm ht
  have hcyc (B : Matrix e d ℝ) : (M * B * T).trace = (B * (T * M)).trace := by
    rw [Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc]
  refine ⟨?_, ?_, ?_⟩
  · rw [hcyc, hkey]
  · rw [show M * Mᵀ * T * (M * Mᵀ) * T = M * (Mᵀ * T * M * Mᵀ) * T by
      simp only [Matrix.mul_assoc], hcyc,
      show Mᵀ * T * M * Mᵀ * (T * M) = Mᵀ * (T * M) * (Mᵀ * (T * M)) by
        simp only [Matrix.mul_assoc], hkey, sq]
  · rw [show M * G⁻¹ * G⁻¹ * Mᵀ * T * (M * Mᵀ) * T = M * (G⁻¹ * G⁻¹ * Mᵀ * T * M * Mᵀ) * T by
      simp only [Matrix.mul_assoc], hcyc]
    rw [show G⁻¹ * G⁻¹ * Mᵀ * T * M * Mᵀ * (T * M) =
        G⁻¹ * (G⁻¹ * (Mᵀ * (T * M) * (Mᵀ * (T * M)))) by simp only [Matrix.mul_assoc], hkey]
    congr 1
    rw [Matrix.mul_assoc G U, nonsing_inv_mul_cancel_left G _ hG, ← Matrix.mul_assoc U, hcomm,
      Matrix.mul_assoc G, nonsing_inv_mul_cancel_left G _ hG]

/-- `(ν (G + ν)⁻¹)² = (1 - G (G + ν)⁻¹)²`, in traces. -/
private lemma sq_mul_trace_resolvent_sq {d : Type*} [Fintype d] [DecidableEq d] {G : Matrix d d ℝ}
    (hG : G.PosSemidef) {t : ℝ} (ht : 0 < t) :
    t ^ 2 * ((G + t • 1)⁻¹ * (G + t • 1)⁻¹).trace =
      Fintype.card d - 2 * 𝐅[G, t].trace + (𝐅[G, t] ^ 2).trace := by
  have h := (hG.smul_inv_add_smul_one_facts ht).1
  have e : t ^ 2 * ((G + t • 1)⁻¹ * (G + t • 1)⁻¹).trace =
      ((1 - 𝐅[G, t]) * (1 - 𝐅[G, t])).trace := by
    rw [← h, Matrix.smul_mul, Matrix.mul_smul, smul_smul, trace_smul, smul_eq_mul, sq]
  rw [e, sq]
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul, trace_sub, trace_one]
  ring

/-- The error of ridge regression for a noiseless teacher on the inputs. -/
private lemma inputTeacher_error {d e : Type*} [Fintype d] [DecidableEq d] [Fintype e]
    [DecidableEq e] (M : Matrix d e ℝ) (hG : IsUnit (Mᵀ * M).det) {S : Matrix d d ℝ}
    (hS : S.PosSemidef) {lam : ℝ} (hlam : 0 < lam) :
    ((Mᵀ * (S + lam • 1)⁻¹ * S * M * (Mᵀ * M)⁻¹ - 1)ᵀ *
        (Mᵀ * (S + lam • 1)⁻¹ * S * M * (Mᵀ * M)⁻¹ - 1)).trace =
      lam ^ 2 * (M * (Mᵀ * M)⁻¹ * (Mᵀ * M)⁻¹ * Mᵀ * (S + lam • 1)⁻¹ * (M * Mᵀ) *
        (S + lam • 1)⁻¹).trace := by
  set R := (S + lam • 1)⁻¹ with hR
  set G := Mᵀ * M with hGdef
  have hRS : R * S = 1 - lam • R := by
    have h : R * (S + lam • 1) = 1 := nonsing_inv_mul _
      ((isUnit_iff_isUnit_det _).1 (hS.isUnit_add_smul_one hlam))
    rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one] at h
    exact eq_sub_of_add_eq h
  have hB : Mᵀ * R * S * M * G⁻¹ - 1 = -(lam • (Mᵀ * R * M * G⁻¹)) := by
    rw [Matrix.mul_assoc Mᵀ R, hRS, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul,
      Matrix.sub_mul, ← hGdef, mul_nonsing_inv G hG, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.smul_mul]
    abel
  have hRt : Rᵀ = R := hS.transpose_inv_add_smul_one hlam
  have hGt : G⁻¹ᵀ = G⁻¹ := by rw [transpose_nonsing_inv, hGdef, transpose_mul, transpose_transpose]
  rw [hB, transpose_neg, transpose_smul, Matrix.neg_mul, Matrix.mul_neg, neg_neg,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, trace_smul, smul_eq_mul, sq]
  congr 1
  simp only [transpose_mul, transpose_transpose, hRt, hGt]
  rw [show M * G⁻¹ * G⁻¹ * Mᵀ * R * (M * Mᵀ) * R = (M * G⁻¹) * (G⁻¹ * Mᵀ * R * M * Mᵀ * R) by
    simp only [Matrix.mul_assoc], trace_mul_comm (M * G⁻¹)]
  simp only [Matrix.mul_assoc]

/-- The signal covariance of a teacher on the inputs is bounded if the Gram matrix is bounded
below. -/
private lemma norm_inputTeacher_le {d e : Type*} [Fintype d] [DecidableEq d] [Fintype e]
    [DecidableEq e] (M : Matrix d e ℝ) {b : ℝ} (hb : 0 < b)
    (h : ∀ x : e → ℝ, b * (x ⬝ᵥ x) ≤ x ⬝ᵥ (Mᵀ * M) *ᵥ x) :
    IsUnit (Mᵀ * M).det ∧ ‖M * (Mᵀ * M)⁻¹ * (Mᵀ * M)⁻¹ * Mᵀ‖ ≤ b⁻¹ := by
  set G := Mᵀ * M with hGdef
  have hsymm : Gᵀ = G := by rw [hGdef, transpose_mul, transpose_transpose]
  have hP : (G - b • 1).PosSemidef := by
    refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
    · rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, transpose_sub, transpose_smul,
        transpose_one, hsymm]
    · rw [star_trivial, sub_mulVec, dotProduct_sub, smul_mulVec, one_mulVec, dotProduct_smul,
        smul_eq_mul]
      exact sub_nonneg.2 (h x)
  have e1 : G - b • 1 + b • 1 = G := sub_add_cancel _ _
  have hG : IsUnit G.det :=
    (isUnit_iff_isUnit_det _).1 (e1 ▸ hP.isUnit_add_smul_one hb)
  have hnorm : ‖G⁻¹‖ ≤ b⁻¹ := e1 ▸ hP.l2_opNorm_inv_add_smul_one_le hb
  refine ⟨hG, ?_⟩
  have hGt : G⁻¹ᵀ = G⁻¹ := by rw [transpose_nonsing_inv, hsymm]
  set N := M * G⁻¹ with hN
  have hNN : Nᵀ * N = G⁻¹ := by
    rw [hN, transpose_mul, hGt, Matrix.mul_assoc, ← Matrix.mul_assoc Mᵀ, ← hGdef,
      mul_nonsing_inv G hG, Matrix.mul_one]
  have e2 : M * G⁻¹ * G⁻¹ * Mᵀ = N * Nᵀ := by
    rw [hN, transpose_mul, hGt]
    simp only [Matrix.mul_assoc]
  have h1 := l2_opNorm_conjTranspose_mul_self N
  have h2 := l2_opNorm_conjTranspose_mul_self Nᵀ
  rw [conjTranspose_eq_transpose_of_trivial] at h1 h2
  rw [transpose_transpose, show ‖Nᵀ‖ = ‖N‖ by
    rw [← conjTranspose_eq_transpose_of_trivial, l2_opNorm_conjTranspose]] at h2
  rw [e2, h2, ← h1, hNN]
  exact hnorm

/-- **The error is Lipschitz in the latent Gram matrix**, uniformly on bounded sets. -/
private lemma exists_abs_latentError_sub_le {lam s K : ℝ} (hlam : 0 < lam) (hs : 0 ≤ s)
    (hK : 0 ≤ K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (e : Type u) [Fintype e] [DecidableEq e] [Nonempty e]
      (G H S : Matrix e e ℝ), G.PosSemidef → H.PosSemidef → S.PosSemidef → ‖S‖ ≤ K → ‖G‖ ≤ s →
      ‖H‖ ≤ s →
      |lam ^ 2 * ((((G * S + lam • 1)⁻¹)ᵀ * (G * S + lam • 1)⁻¹).trace / Fintype.card e) -
        lam ^ 2 * ((((H * S + lam • 1)⁻¹)ᵀ * (H * S + lam • 1)⁻¹).trace / Fintype.card e)| ≤
        C * ‖G - H‖ := by
  set c := (s * K / lam + 1) / lam with hc
  have hc0 : 0 ≤ c := by positivity
  refine ⟨lam ^ 2 * (2 * c ^ 3 * K), by positivity,
    fun e _ _ _ G H S hG hH hS hSK hGs hHs => ?_⟩
  obtain ⟨M, rfl⟩ := exists_transpose_mul_self_eq hG
  obtain ⟨N, rfl⟩ := exists_transpose_mul_self_eq hH
  set P := (Mᵀ * M * S + lam • 1)⁻¹ with hP
  set Q := (Nᵀ * N * S + lam • 1)⁻¹ with hQ
  have hPn : ‖P‖ ≤ c := norm_inv_mul_add_le M hS hlam hGs hSK
  have hQn : ‖Q‖ ≤ c := norm_inv_mul_add_le N hS hlam hHs hSK
  have hPQ : ‖P - Q‖ ≤ c * (‖Mᵀ * M - Nᵀ * N‖ * K) * c := by
    have h : P - Q = P * ((Nᵀ * N - Mᵀ * M) * S) * Q := by
      rw [inv_sub_inv (iff_of_true
        ((isUnit_iff_isUnit_det _).2 (ridge_latent_sub_one_eq M hS hlam).2.1)
        ((isUnit_iff_isUnit_det _).2 (ridge_latent_sub_one_eq N hS hlam).2.1)),
        add_sub_add_right_eq_sub, ← Matrix.sub_mul]
    rw [h]
    refine (norm_mul_le _ _).trans (mul_le_mul ((norm_mul_le _ _).trans
      (mul_le_mul hPn ?_ (norm_nonneg _) hc0)) hQn (norm_nonneg _) (by positivity))
    rw [norm_sub_rev (Mᵀ * M)]
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left hSK (norm_nonneg _))
  have htr (X : Matrix e e ℝ) : ‖Xᵀ‖ = ‖X‖ := by
    rw [← conjTranspose_eq_transpose_of_trivial, l2_opNorm_conjTranspose]
  have hdiff : ‖Pᵀ * P - Qᵀ * Q‖ ≤ 2 * c * ‖P - Q‖ := by
    rw [show Pᵀ * P - Qᵀ * Q = Pᵀ * (P - Q) + (P - Q)ᵀ * Q by
      rw [transpose_sub, Matrix.mul_sub, Matrix.sub_mul]; abel]
    refine (norm_add_le _ _).trans (((add_le_add (norm_mul_le _ _) (norm_mul_le _ _))).trans ?_)
    rw [htr, htr]
    calc ‖P‖ * ‖P - Q‖ + ‖P - Q‖ * ‖Q‖ ≤ c * ‖P - Q‖ + ‖P - Q‖ * c := by gcongr
      _ = 2 * c * ‖P - Q‖ := by ring
  have hn : (0 : ℝ) < Fintype.card e := Nat.cast_pos.2 Fintype.card_pos
  rw [← mul_sub, ← sub_div, ← trace_sub, abs_mul, abs_of_nonneg (sq_nonneg lam), abs_div,
    Nat.abs_cast, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  rw [div_le_iff₀ hn]
  refine (abs_trace_le _).trans ?_
  rw [mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ hn.le
  calc ‖Pᵀ * P - Qᵀ * Q‖ ≤ 2 * c * (c * (‖Mᵀ * M - Nᵀ * N‖ * K) * c) :=
        hdiff.trans (mul_le_mul_of_nonneg_left hPQ (by positivity))
    _ = 2 * c ^ 3 * K * ‖Mᵀ * M - Nᵀ * N‖ := by ring

/-- The spectral sums `tr F` and `tr F²` of `F = G (G + t)⁻¹`. -/
private lemma trace_resolvent_bounds {G : Matrix e e ℝ} (hG : G.PosSemidef) {t : ℝ} (ht : 0 < t) :
    0 ≤ (𝐅[G, t] ^ 2).trace ∧ (𝐅[G, t] ^ 2).trace ≤ 𝐅[G, t].trace ∧
      0 ≤ (Fintype.card e : ℝ) - 2 * 𝐅[G, t].trace + (𝐅[G, t] ^ 2).trace := by
  have h0 := hG.eigenvalues_nonneg
  set x : e → ℝ := fun i => hG.isHermitian.eigenvalues i / (hG.isHermitian.eigenvalues i + t)
    with hx
  have e1 (j : ℕ) : (𝐅[G, t] ^ j).trace = ∑ i, x i ^ j := by
    simpa [hx] using hG.isHermitian.trace_mul_inv_add_smul_one_pow
      (fun i => (add_pos_of_nonneg_of_pos (h0 i) ht).ne') j
  have e2 : 𝐅[G, t].trace = ∑ i, x i := by simpa only [pow_one] using e1 1
  have hx0 (i : e) : 0 ≤ x i := div_nonneg (h0 i) (add_nonneg (h0 i) ht.le)
  have hx1 (i : e) : x i ≤ 1 :=
    div_le_one_of_le₀ (le_add_of_nonneg_right ht.le) (add_nonneg (h0 i) ht.le)
  rw [e1, e2]
  refine ⟨Finset.sum_nonneg fun i _ => sq_nonneg _,
    Finset.sum_le_sum fun i _ => pow_le_of_le_one (hx0 i) (hx1 i) two_ne_zero, ?_⟩
  have h : (Fintype.card e : ℝ) - 2 * ∑ i, x i + ∑ i, x i ^ 2 = ∑ i, (1 - x i) ^ 2 := by
    simp only [sub_sq, one_pow, mul_one, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact h ▸ Finset.sum_nonneg fun i _ => sq_nonneg _

/-- `F = G (G + t)⁻¹` is Lipschitz in `(G, t)` for `t ≥ λ`. -/
private lemma norm_resolvent_sub_le {G H : Matrix e e ℝ} (hG : G.PosSemidef) (hH : H.PosSemidef)
    {lam t u : ℝ} (hlam : 0 < lam) (ht : lam ≤ t) (hu : lam ≤ u) :
    ‖𝐅[G, t] - 𝐅[H, u]‖ ≤ (‖G - H‖ + 2 * |t - u|) / lam := by
  have ht0 := hlam.trans_le ht
  have hu0 := hlam.trans_le hu
  set R := (G + t • 1)⁻¹ with hR
  set Q := (H + u • 1)⁻¹ with hQ
  have eF : 𝐅[G, t] - 𝐅[H, u] = (u - t) • Q + t • (Q - R) := by
    rw [show 𝐅[G, t] = 1 - t • R by rw [(hG.smul_inv_add_smul_one_facts ht0).1]; abel,
      show 𝐅[H, u] = 1 - u • Q by rw [(hH.smul_inv_add_smul_one_facts hu0).1]; abel]
    module
  have hQR : Q - R = Q * (G - H + (t - u) • 1) * R := by
    rw [inv_sub_inv (iff_of_true (hH.isUnit_add_smul_one hu0) (hG.isUnit_add_smul_one ht0))]
    congr 2
    module
  have hQn : ‖Q‖ ≤ lam⁻¹ :=
    (hH.l2_opNorm_inv_add_smul_one_le hu0).trans (inv_anti₀ hlam hu)
  have htR : t * ‖R‖ ≤ 1 := by
    have h := (hG.smul_inv_add_smul_one_facts ht0).2.2
    rwa [norm_smul, Real.norm_of_nonneg ht0.le] at h
  have hone : ‖(1 : Matrix e e ℝ)‖ ≤ 1 := by
    rcases isEmpty_or_nonempty e with h | h
    · rw [Subsingleton.elim (1 : Matrix e e ℝ) 0, norm_zero]
      exact zero_le_one
    · exact norm_one.le
  have hX : ‖G - H + (t - u) • (1 : Matrix e e ℝ)‖ ≤ ‖G - H‖ + |t - u| := by
    refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg _) hone
  have h2 : t * ‖Q - R‖ ≤ lam⁻¹ * (‖G - H‖ + |t - u|) := by
    rw [hQR]
    calc t * ‖Q * (G - H + (t - u) • 1) * R‖
        ≤ t * (‖Q‖ * ‖G - H + (t - u) • (1 : Matrix e e ℝ)‖ * ‖R‖) :=
          mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans
            (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))) ht0.le
      _ = ‖Q‖ * ‖G - H + (t - u) • (1 : Matrix e e ℝ)‖ * (t * ‖R‖) := by ring
      _ ≤ lam⁻¹ * (‖G - H‖ + |t - u|) * 1 := by gcongr
      _ = lam⁻¹ * (‖G - H‖ + |t - u|) := mul_one _
  rw [eF, div_eq_inv_mul]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_of_nonneg ht0.le, abs_sub_comm u t]
  have h1 : |t - u| * ‖Q‖ ≤ |t - u| * lam⁻¹ := mul_le_mul_of_nonneg_left hQn (abs_nonneg _)
  nlinarith [h1, h2]

/-- The effective ridge lies between `λ` and `λ + tr G / p`. -/
private lemma ridgeRoot_bounds {G : Matrix e e ℝ} (hG : G.PosSemidef) {lam t p s A : ℝ}
    (ht : 0 < t) (hp : 0 < p) (hroot : t - lam = t * 𝐅[G, t].trace / p)
    (hs : ‖G‖ ≤ s) (hA : (Fintype.card e : ℝ) / p ≤ A) :
    lam ≤ t ∧ t ≤ lam + A * s := by
  obtain ⟨h0, h1, -⟩ := trace_resolvent_bounds hG ht
  have hF : 0 ≤ 𝐅[G, t].trace := h0.trans h1
  have htF : t * 𝐅[G, t].trace ≤ Fintype.card e * s := by
    have h := (hG.smul_inv_add_smul_one_facts ht).2.2
    have e1 : t * 𝐅[G, t].trace = (G * (t • (G + t • 1)⁻¹)).trace := by
      rw [Matrix.mul_smul, trace_smul, smul_eq_mul]
    rw [e1]
    refine (le_abs_self _).trans ((abs_trace_mul_le _ _).trans ?_)
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    exact (mul_le_of_le_one_right (norm_nonneg _) h).trans hs
  have hs0 : 0 ≤ s := (norm_nonneg _).trans hs
  refine ⟨by linarith [div_nonneg (mul_nonneg ht.le hF) hp.le], ?_⟩
  have h : t * 𝐅[G, t].trace / p ≤ A * s := by
    refine (div_le_div_of_nonneg_right htF hp.le).trans ?_
    rw [mul_div_right_comm]
    exact mul_le_mul_of_nonneg_right hA hs0
  linarith

/-- **The effective ridge is Lipschitz in `G`.** -/
private lemma abs_ridgeRoot_sub_le {G H : Matrix e e ℝ} (hG : G.PosSemidef) (hH : H.PosSemidef)
    {lam t u p T A : ℝ} (hlam : 0 < lam) (ht : lam ≤ t) (hu : lam ≤ u) (htT : t ≤ T)
    (huT : u ≤ T) (hp : 0 < p) (hA : (Fintype.card e : ℝ) / p ≤ A)
    (hrt : t - lam = t * 𝐅[G, t].trace / p) (hru : u - lam = u * 𝐅[H, u].trace / p) :
    |t - u| ≤ T ^ 2 * A * ‖G - H‖ / lam ^ 2 := by
  have ht0 := hlam.trans_le ht
  have hu0 := hlam.trans_le hu
  have et : 𝐅[G, t].trace / p = 1 - lam / t := by
    field_simp
    field_simp at hrt
    linarith
  have eu : 𝐅[H, u].trace / p = 1 - lam / u := by
    field_simp
    field_simp at hru
    linarith
  have hmid : |𝐅[G, u].trace / p - 𝐅[H, u].trace / p| ≤ A * (‖G - H‖ / lam) := by
    have h := norm_resolvent_sub_le hG hH hlam hu hu
    rw [sub_self, abs_zero, mul_zero, add_zero] at h
    rw [← sub_div, ← trace_sub, abs_div, abs_of_pos hp]
    refine (div_le_div_of_nonneg_right ((abs_trace_le _).trans
      (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _))) hp.le).trans ?_
    rw [mul_div_right_comm]
    exact mul_le_mul_of_nonneg_right hA (div_nonneg (norm_nonneg _) hlam.le)
  have hmono : |lam / u - lam / t| ≤ |𝐅[G, u].trace / p - 𝐅[H, u].trace / p| := by
    rw [eu]
    rcases le_total t u with h | h
    · have hF := hG.antitoneOn_trace_mul_inv_add_smul_one ht0 hu0 h
      have h1 : 𝐅[G, u].trace / p ≤ 1 - lam / t := et ▸ div_le_div_of_nonneg_right hF hp.le
      have h2 : lam / u ≤ lam / t := div_le_div_of_nonneg_left hlam.le ht0 h
      rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
      linarith
    · have hF := hG.antitoneOn_trace_mul_inv_add_smul_one hu0 ht0 h
      have h1 : 1 - lam / t ≤ 𝐅[G, u].trace / p := et ▸ div_le_div_of_nonneg_right hF hp.le
      have h2 : lam / t ≤ lam / u := div_le_div_of_nonneg_left hlam.le hu0 h
      rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
      linarith
  have hlow : lam * |t - u| / T ^ 2 ≤ |lam / u - lam / t| := by
    have hT : 0 < T := ht0.trans_le htT
    rw [div_sub_div _ _ hu0.ne' ht0.ne', mul_comm u lam, ← mul_sub, abs_div, abs_mul,
      abs_of_pos hlam, abs_of_pos (mul_pos hu0 ht0)]
    exact div_le_div_of_nonneg_left (mul_nonneg hlam.le (abs_nonneg _)) (mul_pos hu0 ht0)
      (sq T ▸ mul_le_mul huT htT ht0.le hT.le)
  have h := (hlow.trans hmono).trans hmid
  have hT2 : 0 < T ^ 2 := pow_pos (ht0.trans_le htT) 2
  rw [div_le_iff₀ hT2] at h
  rw [le_div_iff₀ (pow_pos hlam 2)]
  have := mul_le_mul_of_nonneg_left h hlam.le
  calc |t - u| * lam ^ 2 = lam * (lam * |t - u|) := by ring
    _ ≤ lam * (A * (‖G - H‖ / lam) * T ^ 2) := this
    _ = T ^ 2 * A * ‖G - H‖ := by field_simp

/-- Quotients with numerators in `[0, 1]` and denominators bounded below. -/
private lemma abs_div_sub_div_le {N M D E δ : ℝ} (hδ : 0 < δ) (hM0 : 0 ≤ M) (hM1 : M ≤ 1)
    (hD : δ ≤ D) (hE : δ ≤ E) : |N / D - M / E| ≤ |N - M| / δ + |D - E| / δ ^ 2 := by
  have hD0 := hδ.trans_le hD
  have hE0 := hδ.trans_le hE
  have e : N / D - M / E = (N - M) / D + M * (E - D) / (D * E) := by
    field_simp
    ring
  rw [e]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_div, abs_of_pos hD0]
    exact div_le_div_of_nonneg_left (abs_nonneg _) hδ hD
  · rw [abs_div, abs_mul, abs_of_nonneg hM0, abs_of_pos (mul_pos hD0 hE0), abs_sub_comm E]
    exact div_le_div₀ (abs_nonneg _) (mul_le_of_le_one_left (abs_nonneg _) hM1) (pow_pos hδ 2)
      (sq δ ▸ mul_le_mul hD hE hδ.le hD0.le)

/-- `F²` is Lipschitz when `F = G (G + t)⁻¹` is. -/
private lemma norm_sq_resolvent_sub_le {G H : Matrix e e ℝ} (hG : G.PosSemidef)
    (hH : H.PosSemidef) {t u δ : ℝ} [Nonempty e] (ht : 0 < t) (hu : 0 < u)
    (hF : ‖𝐅[G, t] - 𝐅[H, u]‖ ≤ δ) : ‖𝐅[G, t] ^ 2 - 𝐅[H, u] ^ 2‖ ≤ 4 * δ := by
  have hle (X : Matrix e e ℝ) (hX : X.PosSemidef) (v : ℝ) (hv : 0 < v) : ‖𝐅[X, v]‖ ≤ 2 := by
    have h := hX.smul_inv_add_smul_one_facts hv
    rw [show 𝐅[X, v] = 1 - v • (X + v • 1)⁻¹ by rw [h.1]; abel]
    exact (norm_sub_le _ _).trans ((add_le_add norm_one.le h.2.2).trans_eq one_add_one_eq_two)
  have hδ : 0 ≤ δ := (norm_nonneg _).trans hF
  have hX := hle G hG t ht
  have hY := hle H hH u hu
  set X := 𝐅[G, t]
  set Y := 𝐅[H, u]
  rw [show X ^ 2 - Y ^ 2 = X * (X - Y) + (X - Y) * Y by
    rw [sq, sq, Matrix.mul_sub, Matrix.sub_mul]; abel]
  refine (norm_add_le _ _).trans ((add_le_add (norm_mul_le _ _) (norm_mul_le _ _)).trans ?_)
  calc ‖X‖ * ‖X - Y‖ + ‖X - Y‖ * ‖Y‖ ≤ 2 * δ + δ * 2 :=
        add_le_add (mul_le_mul hX hF (norm_nonneg _) two_pos.le)
          (mul_le_mul hF hY (norm_nonneg _) hδ)
    _ = 4 * δ := by ring

/-- The denominator `1 - tr F² / p` is at least `λ / T` at a root `v ≤ T`. -/
private lemma le_one_sub_trace_sq_div {X : Matrix e e ℝ} {lam v T p : ℝ} (hlam : 0 < lam)
    (hv : 0 < v) (hvT : v ≤ T) (hp : 0 < p) (hroot : v - lam = v * 𝐅[X, v].trace / p)
    (hle : (𝐅[X, v] ^ 2).trace ≤ 𝐅[X, v].trace) :
    lam / T ≤ 1 - (𝐅[X, v] ^ 2).trace / p := by
  have h1 : 𝐅[X, v].trace / p = 1 - lam / v := by
    field_simp
    field_simp at hroot
    linarith
  have h2 : lam / T ≤ lam / v := div_le_div_of_nonneg_left hlam.le hv hvT
  linarith [div_le_div_of_nonneg_right hle hp.le]

/-- The numerator `1 - 2 a / n + b / n` lies in `[0, 1]` when `0 ≤ b ≤ a` and it is a sum of
squares. -/
private lemma one_sub_two_mul_div_mem_Icc {a b n : ℝ} (hn : 0 < n) (hb : 0 ≤ b) (hba : b ≤ a)
    (h : 0 ≤ n - 2 * a + b) : 0 ≤ 1 - 2 * (a / n) + b / n ∧ 1 - 2 * (a / n) + b / n ≤ 1 := by
  constructor
  · have := div_nonneg h hn.le
    rwa [add_div, sub_div, div_self hn.ne', mul_div_assoc] at this
  · linarith [div_le_div_of_nonneg_right hba hn.le, div_nonneg (hb.trans hba) hn.le]

/-- **The deterministic equivalent is Lipschitz in the latent Gram matrix**, uniformly on bounded
sets and dimension ratios. -/
private lemma exists_abs_latentEquivalent_sub_le {lam s A : ℝ} (hlam : 0 < lam) (hs : 0 ≤ s)
    (hA : 0 ≤ A) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (e : Type u) [Fintype e] [DecidableEq e] [Nonempty e]
      (G H : Matrix e e ℝ) (p t u : ℝ), G.PosSemidef → H.PosSemidef → ‖G‖ ≤ s → ‖H‖ ≤ s →
      0 < p → (Fintype.card e : ℝ) / p ≤ A → 0 < t → 0 < u →
      t - lam = t * 𝐅[G, t].trace / p → u - lam = u * 𝐅[H, u].trace / p →
      |(1 - 2 * (𝐅[G, t].trace / Fintype.card e) + (𝐅[G, t] ^ 2).trace / Fintype.card e) /
            (1 - (𝐅[G, t] ^ 2).trace / p) -
          (1 - 2 * (𝐅[H, u].trace / Fintype.card e) + (𝐅[H, u] ^ 2).trace / Fintype.card e) /
            (1 - (𝐅[H, u] ^ 2).trace / p)| ≤ C * ‖G - H‖ := by
  set T := lam + A * s with hT
  have hT0 : 0 < T := add_pos_of_pos_of_nonneg hlam (mul_nonneg hA hs)
  set c := (1 + 2 * (T ^ 2 * A / lam ^ 2)) / lam with hc
  have hc0 : 0 ≤ c := by positivity
  set δ := lam / T with hδ
  have hδ0 : 0 < δ := div_pos hlam hT0
  refine ⟨6 * c / δ + A * (4 * c) / δ ^ 2, by positivity,
    fun e _ _ _ G H p t u hG hH hGs hHs hp hpA ht hu hrt hru => ?_⟩
  obtain ⟨ht1, htT⟩ := ridgeRoot_bounds hG ht hp hrt hGs hpA
  obtain ⟨hu1, huT⟩ := ridgeRoot_bounds hH hu hp hru hHs hpA
  have hF : ‖𝐅[G, t] - 𝐅[H, u]‖ ≤ c * ‖G - H‖ := by
    refine (norm_resolvent_sub_le hG hH hlam ht1 hu1).trans ?_
    have h := abs_ridgeRoot_sub_le hG hH hlam ht1 hu1 htT huT hp hpA hrt hru
    rw [hc, div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_right ?_ hlam.le
    calc ‖G - H‖ + 2 * |t - u| ≤ ‖G - H‖ + 2 * (T ^ 2 * A * ‖G - H‖ / lam ^ 2) := by linarith
      _ = (1 + 2 * (T ^ 2 * A / lam ^ 2)) * ‖G - H‖ := by ring
  have hn : (0 : ℝ) < Fintype.card e := Nat.cast_pos.2 Fintype.card_pos
  have htr (X Y : Matrix e e ℝ) :
      |X.trace / Fintype.card e - Y.trace / Fintype.card e| ≤ ‖X - Y‖ := by
    rw [← sub_div, ← trace_sub, abs_div, Nat.abs_cast, div_le_iff₀ hn, mul_comm]
    exact abs_trace_le _
  have hF2 := norm_sq_resolvent_sub_le hG hH ht hu hF
  have ha := (htr 𝐅[G, t] 𝐅[H, u]).trans hF
  have hb := (htr (𝐅[G, t] ^ 2) (𝐅[H, u] ^ 2)).trans hF2
  obtain ⟨-, hG1, -⟩ := trace_resolvent_bounds hG ht
  obtain ⟨hH0, hH1, hH2⟩ := trace_resolvent_bounds hH hu
  have hbp : |(1 - (𝐅[G, t] ^ 2).trace / p) - (1 - (𝐅[H, u] ^ 2).trace / p)| ≤
      A * (4 * c) * ‖G - H‖ := by
    have e1 : (1 - (𝐅[G, t] ^ 2).trace / p) - (1 - (𝐅[H, u] ^ 2).trace / p) =
        -((Fintype.card e / p) * ((𝐅[G, t] ^ 2).trace / Fintype.card e -
          (𝐅[H, u] ^ 2).trace / Fintype.card e)) := by
      field_simp
      ring
    rw [e1, abs_neg, abs_mul, abs_of_nonneg (div_nonneg hn.le hp.le)]
    refine (mul_le_mul hpA hb (abs_nonneg _) hA).trans_eq (by ring)
  have hN : |(1 - 2 * (𝐅[G, t].trace / Fintype.card e) + (𝐅[G, t] ^ 2).trace / Fintype.card e) -
      (1 - 2 * (𝐅[H, u].trace / Fintype.card e) + (𝐅[H, u] ^ 2).trace / Fintype.card e)| ≤
      6 * c * ‖G - H‖ := by
    rw [abs_le] at ha hb ⊢
    constructor <;> linarith [ha.1, ha.2, hb.1, hb.2]
  obtain ⟨hM0, hM1⟩ := one_sub_two_mul_div_mem_Icc hn hH0 hH1 hH2
  refine (abs_div_sub_div_le hδ0 hM0 hM1 (le_one_sub_trace_sq_div hlam ht htT hp hrt hG1)
    (le_one_sub_trace_sq_div hlam hu huT hp hru hH1)).trans ?_
  rw [add_mul, div_mul_eq_mul_div, div_mul_eq_mul_div]
  exact add_le_add (div_le_div_of_nonneg_right hN hδ0.le)
    (div_le_div_of_nonneg_right hbp (pow_pos hδ0 2).le)

/-- The event for the latent variables is contained in the event for the features `H g`, where
`Hᵀ H = N` is the latent Gram matrix. -/
private lemma latentEvent_le {e ι : Type*} [Fintype e] [DecidableEq e] [Fintype ι] [Nonempty e]
    [Nonempty ι] (H : Matrix e e ℝ) {N : Matrix e e ℝ} (hH : Hᵀ * H = N) (hN : N.PosSemidef)
    {η lam ε : ℝ} (hη : 0 < η) (hNη : ∀ x : e → ℝ, η * (x ⬝ᵥ x) ≤ x ⬝ᵥ N *ᵥ x)
    (hlam : 0 < lam) :
    (Measure.pi fun _ : ι => Measure.pi fun _ : e => gaussianReal 0 1)
        {x | ∃ t : ℝ, (0 < t ∧ t - lam = t * 𝐅[N, t].trace / Fintype.card ι) ∧
          ε ≤ |lam ^ 2 * ((((N * ((Fintype.card ι : ℝ)⁻¹ • ∑ i, vecMulVec (x i) (x i)) +
                    lam • 1)⁻¹)ᵀ *
                  (N * ((Fintype.card ι : ℝ)⁻¹ • ∑ i, vecMulVec (x i) (x i)) + lam • 1)⁻¹).trace /
                Fintype.card e) -
              (1 - 2 * (𝐅[N, t].trace / Fintype.card e) +
                  (𝐅[N, t] ^ 2).trace / Fintype.card e) /
                (1 - (𝐅[N, t] ^ 2).trace / Fintype.card ι)|} ≤
      (Measure.pi fun _ : ι => Measure.map (fun g => H *ᵥ g)
          (Measure.pi fun _ : e => gaussianReal 0 1))
        {z | ∃ ν : ℝ, 0 < ν ∧
          ν - lam = ν * (H * Hᵀ * (H * Hᵀ + ν • 1)⁻¹).trace / Fintype.card ι ∧
          ε ≤ |lam ^ 2 * ((H * (Hᵀ * H)⁻¹ * (Hᵀ * H)⁻¹ * Hᵀ *
                  ((Fintype.card ι : ℝ)⁻¹ • ∑ i, vecMulVec (z i) (z i) + lam • 1)⁻¹ * (H * Hᵀ) *
                  ((Fintype.card ι : ℝ)⁻¹ • ∑ i, vecMulVec (z i) (z i) + lam • 1)⁻¹).trace /
                Fintype.card e) -
              ν ^ 2 * ((H * (Hᵀ * H)⁻¹ * (Hᵀ * H)⁻¹ * Hᵀ * (H * Hᵀ + ν • 1)⁻¹ * (H * Hᵀ) *
                    (H * Hᵀ + ν • 1)⁻¹).trace / Fintype.card e) /
                (1 - (H * Hᵀ * (H * Hᵀ + ν • 1)⁻¹ * (H * Hᵀ) * (H * Hᵀ + ν • 1)⁻¹).trace /
                  Fintype.card ι)|} := by
  have hmeas : Measurable fun g : e → ℝ => H *ᵥ g :=
    Measurable.of_eval fun i => by simp only [mulVec, dotProduct]; fun_prop
  have : IsProbabilityMeasure (Measure.map (fun g => H *ᵥ g)
      (Measure.pi fun _ : e => gaussianReal 0 1)) :=
    (Measure.isProbabilityMeasure_map_iff hmeas.aemeasurable).2 inferInstance
  have hΦ : Measurable fun (x : ι → e → ℝ) i => H *ᵥ x i :=
    Measurable.of_eval fun i => hmeas.comp (measurable_pi_apply i)
  rw [← Measure.pi_map_pi fun _ => hmeas.aemeasurable]
  refine le_trans (measure_mono fun x hx => ?_) (Measure.le_map_apply hΦ.aemeasurable _)
  obtain ⟨t, ⟨ht, hroot⟩, hfar⟩ := hx
  set S := (Fintype.card ι : ℝ)⁻¹ • ∑ i, vecMulVec (x i) (x i) with hS
  have hSpsd : S.PosSemidef := posSemidef_smul_sum_vecMulVec (by positivity) x
  have hSz : (Fintype.card ι : ℝ)⁻¹ • ∑ i, vecMulVec (H *ᵥ x i) (H *ᵥ x i) = H * S * Hᵀ := by
    simp only [hS, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum, Matrix.sum_mul,
      mul_vecMulVec, vecMulVec_mul, vecMul_transpose]
  have hu : IsUnit (Hᵀ * H).det := (norm_inputTeacher_le H hη (hH ▸ hNη)).1
  obtain ⟨t1, t2, t3⟩ := input_teacher_traces H hu ht
  have hsq := sq_mul_trace_resolvent_sq (hH ▸ hN) ht
  have hHS : (H * S * Hᵀ).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using hSpsd.mul_mul_conjTranspose_same H
  have herr := inputTeacher_error H hu hHS hlam
  have hB : Hᵀ * (H * S * Hᵀ + lam • 1)⁻¹ * (H * S * Hᵀ) * H * (Hᵀ * H)⁻¹ - 1 =
      -(lam • (Hᵀ * H * S + lam • 1)⁻¹) := by
    rw [← (ridge_latent_sub_one_eq H hSpsd hlam).2.2]
    congr 1
    rw [show Hᵀ * (H * S * Hᵀ + lam • 1)⁻¹ * (H * S * Hᵀ) * H * (Hᵀ * H)⁻¹ =
        Hᵀ * (H * S * Hᵀ + lam • 1)⁻¹ * H * S * (Hᵀ * H) * (Hᵀ * H)⁻¹ by
      simp only [Matrix.mul_assoc], mul_nonsing_inv_cancel_right _ _ hu]
  rw [hB, transpose_neg, transpose_smul, Matrix.neg_mul, Matrix.mul_neg, neg_neg,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, trace_smul, smul_eq_mul, ← sq] at herr
  have hn : (Fintype.card e : ℝ) ≠ 0 := (Nat.cast_pos.2 Fintype.card_pos).ne'
  refine ⟨t, ht, by rwa [t1, hH], ?_⟩
  rw [hSz, t2, t3, ← mul_div_assoc (lam ^ 2), ← herr, mul_div_assoc (lam ^ 2), ← mul_div_assoc
    (t ^ 2),
    hsq,
    hH]
  convert hfar using 4
  rw [add_div, sub_div, div_self hn, mul_div_assoc]

/-- The empirical covariance `p⁻¹ ∑ i, x i (x i)ᵀ` of standard Gaussian vectors is bounded with
probability tending to one when the number of samples is proportional to the dimension. -/
private lemma exists_tendsto_measure_norm_sampleCov {e ι : ℕ → Type*} [∀ k, Fintype (e k)]
    [∀ k, DecidableEq (e k)] [∀ k, Fintype (ι k)] [∀ k, Nonempty (ι k)]
    {α : ℝ} (hα : 0 < α) (hn : Tendsto (fun k => Fintype.card (ι k)) atTop atTop)
    (hratio : Tendsto (fun k => (Fintype.card (e k) : ℝ) / Fintype.card (ι k)) atTop (𝓝 α)) :
    ∃ K : ℝ, 0 ≤ K ∧ Tendsto (fun k => (Measure.pi fun _ : ι k => Measure.pi fun _ : e k =>
        gaussianReal 0 1) {x | K < ‖(Fintype.card (ι k) : ℝ)⁻¹ • ∑ i, vecMulVec (x i) (x i)‖})
      atTop (𝓝 0) ∧ Tendsto (fun k => Fintype.card (e k)) atTop atTop := by
  have he : Tendsto (fun k => (Fintype.card (e k) : ℝ)) atTop atTop := by
    refine (hratio.pos_mul_atTop hα (tendsto_natCast_atTop_atTop.comp hn)).congr fun k => ?_
    exact div_mul_cancel₀ _ (Nat.cast_pos.2 Fintype.card_pos).ne'
  obtain ⟨L, hL, h⟩ := exists_measureReal_l2_opNorm_gaussian_gt_le_exp (2 / α)
  refine ⟨L ^ 2 * (α + 1), by positivity, ?_, tendsto_natCast_atTop_iff.1 he⟩
  have hbnd : Tendsto (fun k => ENNReal.ofReal (L * Real.exp (-(Fintype.card (e k) : ℝ))))
      atTop (𝓝 0) := by
    have := ((Real.tendsto_exp_neg_atTop_nhds_zero.comp he).const_mul L)
    simpa using ENNReal.tendsto_ofReal this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbnd
    (.of_forall fun _ => zero_le) ?_
  filter_upwards [hratio.eventually_lt_const (lt_add_one α),
    hratio.eventually_const_lt (half_lt_self hα)] with k hlt hgt
  have hp : (0 : ℝ) < Fintype.card (ι k) := Nat.cast_pos.2 Fintype.card_pos
  have hcard : (Fintype.card (ι k) : ℝ) ≤ 2 / α * Fintype.card (e k) := by
    rw [lt_div_iff₀ hp] at hgt
    rw [div_mul_eq_mul_div, le_div_iff₀ hα]
    linarith
  rw [← ofReal_measureReal]
  refine ENNReal.ofReal_le_ofReal ((measureReal_mono fun x hx => ?_).trans (h (e k) (ι k) hcard))
  by_contra hcon
  rw [Set.mem_ofPred_eq, not_lt] at hcon
  rw [Set.mem_ofPred_eq] at hx
  refine (not_lt.2 ?_) hx
  have hsum : ∑ i, vecMulVec (x i) (x i) = (Matrix.of x)ᵀ * Matrix.of x := by
    ext a b
    simp [Matrix.sum_apply, Matrix.mul_apply, vecMulVec_apply]
  have hn2 : ‖(Matrix.of x)ᵀ * Matrix.of x‖ = ‖Matrix.of x‖ * ‖Matrix.of x‖ := by
    have h := l2_opNorm_conjTranspose_mul_self (Matrix.of x)
    rwa [conjTranspose_eq_transpose_of_trivial] at h
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hp.le), hsum, hn2, ← sq, inv_mul_eq_div]
  refine (div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hcon 2) hp.le).trans ?_
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), mul_div_assoc]
  exact mul_le_mul_of_nonneg_left hlt.le (sq_nonneg L)

set_option hygiene false in
local notation "γ[" k "]" => Measure.pi fun _ : ι k => Measure.pi fun _ : e k => gaussianReal 0 1
set_option hygiene false in
local notation "Σ̂[" k ", " x "]" => ((Fintype.card (ι k) : ℝ)⁻¹ • ∑ i, vecMulVec (x i) (x i))
set_option hygiene false in
local notation "𝐄[" k ", " N ", " x "]" =>
  (lam ^ 2 * ((((N * Σ̂[k, x] + lam • 1)⁻¹)ᵀ * (N * Σ̂[k, x] + lam • 1)⁻¹).trace /
    Fintype.card (e k)))
set_option hygiene false in
local notation "𝐕[" k ", " N ", " t "]" =>
  ((1 - 2 * (𝐅[N, t].trace / Fintype.card (e k)) + (𝐅[N, t] ^ 2).trace / Fintype.card (e k)) /
    (1 - (𝐅[N, t] ^ 2).trace / Fintype.card (ι k)))

set_option hygiene false in
local notation "𝐁[" k ", " N ", " ε "]" =>
  {x | ∃ t : ℝ, (0 < t ∧ t - lam = t * 𝐅[N, t].trace / Fintype.card (ι k)) ∧
    ε ≤ |𝐄[k, N, x] - 𝐕[k, N, t]|}

variable {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)] {μ : ∀ k, Measure (Ω k)}
  [∀ k, IsProbabilityMeasure (μ k)] {e : ℕ → Type u} {ι : ℕ → Type*} [∀ k, Fintype (e k)]
  [∀ k, DecidableEq (e k)] [∀ k, Fintype (ι k)] [∀ k, Nonempty (e k)] [∀ k, Nonempty (ι k)]
  {G : ∀ k, Ω k → Matrix (e k) (e k) ℝ} {s α lam : ℝ}

/-- The case of a Gram matrix bounded below: features `M g` with `Mᵀ M = G + η`. -/
private lemma tendsto_lintegral_ridge_latentTeacher_of_le (hG : ∀ k ω, (G k ω).PosSemidef)
    (hbad : Tendsto (fun k => μ k {ω | ‖G k ω‖ ≤ s}ᶜ) atTop (𝓝 0))
    (hlam : 0 < lam) (hα : 0 < α) (hn : Tendsto (fun k => Fintype.card (ι k)) atTop atTop)
    (hratio : Tendsto (fun k => (Fintype.card (e k) : ℝ) / Fintype.card (ι k)) atTop (𝓝 α))
    (he : Tendsto (fun k => Fintype.card (e k)) atTop atTop) {η ε : ℝ} (hη : 0 < η)
    (hη1 : η ≤ 1) (hε : 0 < ε) :
    Tendsto (fun k => ∫⁻ ω, γ[k] 𝐁[k, (G k ω + η • 1), ε] ∂μ k) atTop (𝓝 0) := by
  have hpd (k : ℕ) (ω) : (G k ω + η • (1 : Matrix (e k) (e k) ℝ)).PosSemidef :=
    (hG k ω).add (PosSemidef.one.smul hη.le)
  choose H hH using fun k ω => exists_transpose_mul_self_eq (hpd k ω)
  have hbad' : Tendsto (fun k => μ k {ω | ‖H k ω * (H k ω)ᵀ‖ ≤ s + 1 ∧
      ‖H k ω * ((H k ω)ᵀ * H k ω)⁻¹ * ((H k ω)ᵀ * H k ω)⁻¹ * (H k ω)ᵀ‖ ≤ η⁻¹}ᶜ)
      atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hbad
      (fun _ => zero_le) fun k => measure_mono (Set.compl_subset_compl.2 fun ω hω => ⟨?_, ?_⟩)
    · have a1 := l2_opNorm_conjTranspose_mul_self (H k ω)
      have a2 := l2_opNorm_conjTranspose_mul_self (H k ω)ᴴ
      rw [conjTranspose_conjTranspose, l2_opNorm_conjTranspose] at a2
      rw [conjTranspose_eq_transpose_of_trivial] at a1 a2
      rw [a2, ← a1, hH]
      refine (norm_add_le _ _).trans (add_le_add hω ?_)
      rw [norm_smul, Real.norm_of_nonneg hη.le]
      exact (mul_le_of_le_one_right hη.le norm_one.le).trans hη1
    · refine (norm_inputTeacher_le (H k ω) hη fun x => ?_).2
      rw [hH, add_mulVec, dotProduct_add, smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul]
      have := (hG k ω).dotProduct_mulVec_nonneg x
      rw [star_trivial] at this
      linarith
  have hcard : Tendsto (fun k => (Fintype.card (e k) : ℝ) / (Fintype.card (e k) : ℝ) ^ 2)
      atTop (𝓝 0) := by
    refine (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp he)).congr fun k => ?_
    have : (Fintype.card (e k) : ℝ) ≠ 0 := (Nat.cast_pos.2 Fintype.card_pos).ne'
    simp only [Function.comp_apply]
    field_simp
  have hcond := tendsto_lintegral_ridge_bias_randomFeatures (μ := μ) (d := e) (e := e) (ι := ι)
    (M := H) (A := fun k ω => H k ω * ((H k ω)ᵀ * H k ω)⁻¹ * ((H k ω)ᵀ * H k ω)⁻¹ * (H k ω)ᵀ)
    (s := s + 1) (a := η⁻¹) hbad' hlam hα hn hratio hcard hε
  beta_reduce at hcond
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hcond
    (fun _ => zero_le) fun k => lintegral_mono fun ω => ?_
  refine latentEvent_le (H k ω) (hH k ω) (hpd k ω) hη (fun x => ?_) hlam
  rw [add_mulVec, dotProduct_add, smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul]
  have := (hG k ω).dotProduct_mulVec_nonneg x
  rw [star_trivial] at this
  linarith

/-- `G` and `G + η` are `η` apart, and both are bounded by `s' + 1` when `‖G‖ ≤ s'` and
`0 ≤ η ≤ 1`. -/
private lemma norm_add_smul_one_bounds {e : Type*} [Fintype e] [DecidableEq e] [Nonempty e]
    {G : Matrix e e ℝ} {s η : ℝ} (hG : ‖G‖ ≤ s) (hη : 0 ≤ η) (hη1 : η ≤ 1) :
    ‖G - (G + η • 1)‖ ≤ η ∧ ‖G‖ ≤ max s 0 + 1 ∧ ‖G + η • 1‖ ≤ max s 0 + 1 := by
  have h : ‖η • (1 : Matrix e e ℝ)‖ ≤ η := by
    rw [norm_smul, Real.norm_of_nonneg hη]
    exact mul_le_of_le_one_right hη norm_one.le
  have hG' : ‖G‖ ≤ max s 0 := hG.trans (le_max_left _ _)
  refine ⟨?_, hG'.trans (le_add_of_nonneg_right zero_le_one),
    (norm_add_le _ _).trans (add_le_add hG' (h.trans hη1))⟩
  rwa [sub_add_cancel_left, norm_neg]

private lemma half_le_abs_sub_of_close {E E' V V' a b ε : ℝ} (h : ε ≤ |E - V|)
    (hE : |E - E'| ≤ a) (hV : |V - V'| ≤ b) (hab : a + b ≤ ε / 2) : ε / 2 ≤ |E' - V'| := by
  have h1 : |E - V| ≤ |E - E'| + |E' - V'| + |V' - V| := by
    refine (abs_sub_le E E' V).trans ?_
    rw [add_assoc]
    exact add_le_add le_rfl (abs_sub_le E' V' V)
  rw [abs_sub_comm V' V] at h1
  linarith

/-- **Ridge regression with a teacher on the latent Gaussian variables.** Let `G` be a random
positive semidefinite matrix, independent of the samples, possibly singular, with `‖G‖ ≤ s` with
probability tending to one. In the proportional regime `dim / samples → α > 0` the error
`λ² tr (Pᵀ P) / dim`, `P = (G Σ̂ + λ)⁻¹`, is close in probability, on average over `G`, to
`(1 - 2 tr F / dim + tr F² / dim) / (1 - tr F² / samples)` at every root `t` of the effective ridge
equation `t - λ = t tr F / samples`, where `F = G (G + t)⁻¹`. -/
theorem tendsto_lintegral_ridge_latentTeacher (hG : ∀ k ω, (G k ω).PosSemidef)
    (hbad : Tendsto (fun k => μ k {ω | ‖G k ω‖ ≤ s}ᶜ) atTop (𝓝 0))
    (hlam : 0 < lam) (hα : 0 < α) (hn : Tendsto (fun k => Fintype.card (ι k)) atTop atTop)
    (hratio : Tendsto (fun k => (Fintype.card (e k) : ℝ) / Fintype.card (ι k)) atTop (𝓝 α))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun k => ∫⁻ ω, γ[k] 𝐁[k, G k ω, ε] ∂μ k) atTop (𝓝 0) := by
  obtain ⟨K, hK, hsamples, he⟩ := exists_tendsto_measure_norm_sampleCov (e := e) hα hn hratio
  set s' := max s 0 + 1 with hs'
  have hs0 : 0 ≤ s' := add_nonneg (le_max_right _ _) zero_le_one
  obtain ⟨C1, hC1, herr⟩ := exists_abs_latentError_sub_le.{u} hlam hs0 hK
  obtain ⟨C2, hC2, heq⟩ :=
    exists_abs_latentEquivalent_sub_le.{u} hlam hs0 (add_nonneg hα.le zero_le_one)
  set η := min 1 (ε / (2 * (C1 + C2 + 1))) with hηdef
  have hη : 0 < η := lt_min one_pos (by positivity)
  have hηε : (C1 + C2) * η ≤ ε / 2 := (mul_le_mul (le_add_of_nonneg_right zero_le_one)
    (min_le_right _ _) hη.le (by positivity)).trans_eq (by field_simp)
  have hcond := tendsto_lintegral_ridge_latentTeacher_of_le (μ := μ) (G := G) (ι := ι) hG hbad hlam
    hα hn hratio he hη (min_le_left _ _) (half_pos hε)
  have hsum := (hcond.add hsamples).add hbad; simp only [add_zero] at hsum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
    (.of_forall fun _ => zero_le) ?_
  filter_upwards [hratio.eventually_lt_const (lt_add_one α)] with k hk
  set B := toMeasurable (μ k) {ω | ‖G k ω‖ ≤ s}ᶜ with hB
  have hBm : MeasurableSet B := measurableSet_toMeasurable _ _
  set b := γ[k] {x | K < ‖Σ̂[k, x]‖}
  calc ∫⁻ ω, γ[k] 𝐁[k, G k ω, ε] ∂μ k
      ≤ ∫⁻ ω, γ[k] 𝐁[k, (G k ω + η • 1), ε / 2] + (b + B.indicator 1 ω) ∂μ k := by
        refine lintegral_mono fun ω => ?_
        by_cases hω : ω ∈ B
        · rw [Set.indicator_of_mem hω]
          exact prob_le_one.trans (le_add_self.trans le_add_self)
        have hGs : ‖G k ω‖ ≤ s := by_contra fun h => hω (subset_toMeasurable _ _ h)
        refine le_trans (measure_mono fun x hx => ?_) ((measure_union_le _ _).trans
          (add_le_add le_rfl le_self_add))
        by_cases hxK : K < ‖Σ̂[k, x]‖
        · exact Or.inr hxK
        refine Or.inl ?_
        obtain ⟨t, ⟨ht, hroot⟩, hfar⟩ := hx
        have hp : (0 : ℝ) < Fintype.card (ι k) := Nat.cast_pos.2 Fintype.card_pos
        have hpd : (G k ω + η • (1 : Matrix (e k) (e k) ℝ)).PosSemidef :=
          (hG k ω).add (PosSemidef.one.smul hη.le)
        obtain ⟨v, hv, hvroot⟩ := (hpd.existsUnique_ridge_selfConsistent hp hlam).exists
        obtain ⟨hdist, h1s, h2s⟩ :=
          norm_add_smul_one_bounds hGs hη.le (min_le_left _ _)
        have hSpsd : (Σ̂[k, x]).PosSemidef := posSemidef_smul_sum_vecMulVec (by positivity) x
        have h1 := (herr (e k) _ _ _ (hG k ω) hpd hSpsd (not_lt.1 hxK) h1s h2s).trans
          (mul_le_mul_of_nonneg_left hdist hC1)
        have h2 := (heq (e k) _ _ _ t v (hG k ω) hpd h1s h2s hp hk.le ht hv hroot hvroot).trans
          (mul_le_mul_of_nonneg_left hdist hC2)
        exact ⟨v, ⟨hv, hvroot⟩, half_le_abs_sub_of_close hfar h1 h2 (by linarith)⟩
    _ = (∫⁻ ω, γ[k] 𝐁[k, (G k ω + η • 1), ε / 2] ∂μ k) + b + μ k {ω | ‖G k ω‖ ≤ s}ᶜ := by
        rw [lintegral_add_right _ (show Measurable fun ω => b + B.indicator 1 ω from
            measurable_const.add (measurable_one.indicator hBm)),
          lintegral_add_left measurable_const, lintegral_const, measure_univ,
          mul_one, lintegral_indicator_one hBm, measure_toMeasurable, add_assoc]

end LinearRegression.DoubleDescent
