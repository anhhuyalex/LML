/-
Copyright (c) 2027 Anh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anh Nguyen
-/
module

public import LeanMachineLearning.Optimization.LinearRegression.DoubleDescent.GaussianFeatureRidge
import LeanMachineLearning.Optimization.LinearRegression.DoubleDescent.LatentTeacherRidge
import LeanMachineLearning.ForMathlib.LinearAlgebra.Matrix.RidgeResolvent
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.MatrixOps
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Matrix.GaussianMatrixNorm
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.StandardVector.PiMulVec
import LeanMachineLearning.ForMathlib.Probability.RandomMatrix.GaussianProductBias
import LeanMachineLearning.ForMathlib.Probability.RandomMatrix.OrthogonalInvariance

/-!
# Ridge regression on deep linear Gaussian features for a fixed teacher

`tendsto_lintegral_ridge_bias_inputTeacher` averages the error over an isotropic teacher. The joint
law of the layers and the samples is invariant under rotations of the input space, so the error
matrix looks the same in every direction: the same limit holds for every deterministic teacher
`w ≠ 0`, normalised by `|w|²`.

## Main results

* `LinearRegression.DoubleDescent.tendsto_lintegral_ridge_bias_fixedInputTeacher`

## References

* J. Zavatone-Veth, *Statistical mechanics of Bayesian inference and learning in neural networks*,
  PhD thesis, Harvard University, 2024, Proposition 12.3.1 and Corollary 12.3.2, equation (12.25),
  which are stated for any fixed teacher and derived with replicas. The proof here, by rotational
  invariance, is not taken from a source.
-/

public section

open MeasureTheory ProbabilityTheory Matrix Filter
open scoped Matrix.Norms.L2Operator Topology ENNReal

namespace LinearRegression.DoubleDescent

set_option quotPrecheck false

local notation "Γ[" n ", " L "]" => Measure.pi fun ℓ : Fin L =>
  Measure.pi fun _ : Fin (n (Fin.val ℓ + 1)) => Measure.pi fun _ : Fin (n (Fin.val ℓ)) =>
    gaussianReal 0 1
local notation "σ[" c ", " L ", " x "]" =>
  (x - (x⁻¹ + (1 - x)⁻¹ + ∑ ℓ ∈ Finset.range L, c ℓ / (1 - c ℓ * x))⁻¹)
set_option hygiene false in
local notation "γ[" k "]" => Measure.pi fun _ : Fin (p k) => Measure.pi fun _ : Fin (n k 0) =>
  gaussianReal 0 1
set_option hygiene false in
local notation "Σ̂[" k ", " x "]" => ((p k : ℝ)⁻¹ • ∑ i, vecMulVec (x i) (x i))
/-- The matrix which maps a teacher `w` to the error of ridge regression on the features `M g`. -/
local notation "𝐁[" M ", " S ", " lam "]" => (Mᵀ * (M * S * Mᵀ + lam • 1)⁻¹ * M * S - 1)

variable {n : ℕ → ℕ → ℕ} {L : ℕ} {p : ℕ → ℕ} {lam : ℝ}

/-- `λ² Pᵀ P` with `P = (Mᵀ M Σ̂ + λ)⁻¹`, the matrix of the squared error. -/
private noncomputable def errorMatrix (n : ℕ → ℕ) (L : ℕ) {q : ℕ} (lam : ℝ)
    (z : (∀ ℓ : Fin L, Fin (n (ℓ + 1)) → Fin (n ℓ) → ℝ) × (Fin q → Fin (n 0) → ℝ)) :
    Matrix (Fin (n 0)) (Fin (n 0)) ℝ :=
  let P := ((matrixProduct n L z.1)ᵀ * matrixProduct n L z.1 *
    ((q : ℝ)⁻¹ • ∑ i, vecMulVec (z.2 i) (z.2 i)) + lam • 1)⁻¹
  (lam • P)ᵀ * (lam • P)

private lemma errorMatrix_eq_transpose_mul (n : ℕ → ℕ) (L : ℕ) {q : ℕ} (hlam : 0 < lam)
    (X : ∀ ℓ : Fin L, Fin (n (ℓ + 1)) → Fin (n ℓ) → ℝ) (x : Fin q → Fin (n 0) → ℝ) :
    errorMatrix n L lam (X, x) =
      (𝐁[matrixProduct n L X, ((q : ℝ)⁻¹ • ∑ i, vecMulVec (x i) (x i)), lam])ᵀ *
        𝐁[matrixProduct n L X, ((q : ℝ)⁻¹ • ∑ i, vecMulVec (x i) (x i)), lam] := by
  have hS : ((q : ℝ)⁻¹ • ∑ i, vecMulVec (x i) (x i)).PosSemidef :=
    posSemidef_smul_sum_vecMulVec (by positivity) x
  rw [(ridge_latent_sub_one_eq _ hS hlam).2.2, transpose_neg, Matrix.neg_mul, Matrix.mul_neg,
    neg_neg]
  rfl

private lemma measurable_errorMatrix (n : ℕ → ℕ) (L : ℕ) (q : ℕ) (lam : ℝ) :
    Measurable fun z : (∀ ℓ : Fin L, Fin (n (ℓ + 1)) → Fin (n ℓ) → ℝ) ×
      (Fin q → Fin (n 0) → ℝ) => fun i j => errorMatrix n L lam z i j := by
  have hM : Measurable fun z : (∀ ℓ : Fin L, Fin (n (ℓ + 1)) → Fin (n ℓ) → ℝ) ×
      (Fin q → Fin (n 0) → ℝ) => matrixProduct n L z.1 :=
    (measurable_matrixProduct n L).comp measurable_fst
  have hS : Measurable fun z : (∀ ℓ : Fin L, Fin (n (ℓ + 1)) → Fin (n ℓ) → ℝ) ×
      (Fin q → Fin (n 0) → ℝ) => (q : ℝ)⁻¹ • ∑ i, vecMulVec (z.2 i) (z.2 i) := by
    have e1 : Continuous fun x : Fin q → Fin (n 0) → ℝ => ∑ i, vecMulVec (x i) (x i) :=
      continuous_finsetSum _ fun i _ => (continuous_apply i).matrix_vecMulVec (continuous_apply i)
    have e : Continuous fun x : Fin q → Fin (n 0) → ℝ => (q : ℝ)⁻¹ • ∑ i, vecMulVec (x i) (x i) :=
      by exact e1.const_smul ((q : ℝ)⁻¹)
    exact e.measurable.comp measurable_snd
  have hP := TauCeti.measurable_matrix_inv.comp
    (((hM.matrix_transpose.matrix_mul hM).matrix_mul hS).add
      (measurable_const (a := lam • (1 : Matrix (Fin (n 0)) (Fin (n 0)) ℝ))))
  have hQ := hP.const_smul lam
  have hA := hQ.matrix_transpose.matrix_mul hQ
  exact hA

/-- Conjugating the Gram matrix and rotating the samples conjugates the error matrix. -/
private lemma errorMatrix_rotate (n : ℕ → ℕ) (L : ℕ) {q : ℕ} (hlam : 0 < lam)
    (Q : Matrix (Fin (n 0)) (Fin (n 0)) ℝ) (hQ : Qᵀ * Q = 1)
    (X : ∀ ℓ : Fin L, Fin (n (ℓ + 1)) → Fin (n ℓ) → ℝ) (x : Fin q → Fin (n 0) → ℝ)
    {X' : ∀ ℓ : Fin L, Fin (n (ℓ + 1)) → Fin (n ℓ) → ℝ}
    (hX : (matrixProduct n L X')ᵀ * matrixProduct n L X' =
      Qᵀᵀ * ((matrixProduct n L X)ᵀ * matrixProduct n L X) * Qᵀ) :
    errorMatrix n L lam (X', fun i k => (Matrix.of x * Qᵀ) i k) =
      Q * errorMatrix n L lam (X, x) * Qᵀ := by
  have hQ' : Q * Qᵀ = 1 := mul_eq_one_comm.1 hQ
  set K := (matrixProduct n L X)ᵀ * matrixProduct n L X with hKdef
  set S := (q : ℝ)⁻¹ • ∑ i, vecMulVec (x i) (x i) with hSdef
  have hS : S.PosSemidef := posSemidef_smul_sum_vecMulVec (by positivity) x
  have hKp : K.PosSemidef := by
    simpa using posSemidef_conjTranspose_mul_self (matrixProduct n L X)
  have hS' : (q : ℝ)⁻¹ • ∑ i, vecMulVec (fun k => (Matrix.of x * Qᵀ) i k)
      (fun k => (Matrix.of x * Qᵀ) i k) = Q * S * Qᵀ := by
    have hv (i : Fin q) : (fun k => (Matrix.of x * Qᵀ) i k) = Q *ᵥ x i := by
      funext k
      simp only [Matrix.mul_apply, Matrix.of_apply, transpose_apply, mulVec, dotProduct, mul_comm]
    simp only [hv, hSdef, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum, Matrix.sum_mul,
      mul_vecMulVec, vecMulVec_mul, vecMul_transpose]
  have hprod : Q * K * Qᵀ * (Q * S * Qᵀ) + lam • 1 = Q * (K * S + lam • 1) * Qᵀ := by
    have h : Q * K * Qᵀ * (Q * S * Qᵀ) = Q * (K * S) * Qᵀ := by
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Qᵀ Q, hQ, Matrix.one_mul]
    rw [h, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul Q lam, Matrix.smul_mul lam,
      Matrix.mul_one, hQ']
  have hdet : IsUnit (K * S + lam • 1).det := by
    obtain ⟨H, hH⟩ : ∃ H : Matrix (Fin (n L)) (Fin (n 0)) ℝ, Hᵀ * H = K := ⟨_, hKdef.symm⟩
    exact hH ▸ (ridge_latent_sub_one_eq H hS hlam).2.1
  have hinv : (Q * (K * S + lam • 1) * Qᵀ)⁻¹ = Q * (K * S + lam • 1)⁻¹ * Qᵀ := by
    refine inv_eq_right_inv ?_
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Qᵀ Q, hQ, Matrix.one_mul, ← Matrix.mul_assoc (K * S + lam • 1),
      mul_nonsing_inv _ hdet, Matrix.one_mul, hQ']
  simp only [errorMatrix]
  rw [hX, transpose_transpose, hS', hprod, hinv, ← hKdef, ← hSdef]
  rw [show lam • (Q * (K * S + lam • 1)⁻¹ * Qᵀ) = Q * (lam • (K * S + lam • 1)⁻¹) * Qᵀ by
    rw [Matrix.mul_smul Q lam, Matrix.smul_mul lam]]
  simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Qᵀ Q, hQ, Matrix.one_mul]

/-- Rotating the input space conjugates the error matrix and preserves the law. -/
private lemma map_conj_errorMatrix (n : ℕ → ℕ) (L : ℕ) (q : ℕ) (hlam : 0 < lam)
    (Q : Matrix (Fin (n 0)) (Fin (n 0)) ℝ) (hQ : Qᵀ * Q = 1) :
    ((Γ[n, L]).prod (Measure.pi fun _ : Fin q => Measure.pi fun _ : Fin (n 0) =>
        gaussianReal 0 1)).map
        (fun z i j => (Q * Matrix.of (fun i j => errorMatrix n L lam z i j) * Qᵀ) i j) =
      ((Γ[n, L]).prod (Measure.pi fun _ : Fin q => Measure.pi fun _ : Fin (n 0) =>
        gaussianReal 0 1)).map (fun z i j => errorMatrix n L lam z i j) := by
  have hQ' : Q * Qᵀ = 1 := mul_eq_one_comm.1 hQ
  obtain ⟨g, hg, hK⟩ := exists_measurePreserving_matrixProduct_mul_orthogonal n L Qᵀ
    (by rwa [transpose_transpose])
  have hh : MeasurePreserving
      (fun x : Fin q → Fin (n 0) → ℝ => fun i k => (Matrix.of x * Qᵀ) i k)
      (Measure.pi fun _ : Fin q => Measure.pi fun _ : Fin (n 0) => gaussianReal 0 1)
      (Measure.pi fun _ : Fin q => Measure.pi fun _ : Fin (n 0) => gaussianReal 0 1) := by
    refine ⟨?_, map_gaussianMatrix_mul_orthonormal Qᵀ (by rwa [transpose_transpose])⟩
    refine measurable_pi_iff.2 fun i => measurable_pi_iff.2 fun k => ?_
    simp only [Matrix.mul_apply, Matrix.of_apply]
    fun_prop
  have hgh := hg.prod hh
  have e : (fun z i j => (Q * Matrix.of (fun i j => errorMatrix n L lam z i j) * Qᵀ) i j) =
      (fun z i j => errorMatrix n L lam z i j) ∘ Prod.map g
        (fun x : Fin q → Fin (n 0) → ℝ => fun i k => (Matrix.of x * Qᵀ) i k) := by
    funext z i j
    refine congrFun (congrFun ?_ i) j
    exact (errorMatrix_rotate n L hlam Q hQ z.1 z.2 (hK z.1)).symm
  rw [e, ← Measure.map_map (measurable_errorMatrix n L q lam) hgh.measurable, hgh.map_eq]

/-- The error matrix is bounded when the Gram matrix and the empirical covariance are. -/
private lemma norm_errorMatrix_le (n : ℕ → ℕ) (L : ℕ) {q : ℕ} (hlam : 0 < lam)
    (X : ∀ ℓ : Fin L, Fin (n (ℓ + 1)) → Fin (n ℓ) → ℝ) (x : Fin q → Fin (n 0) → ℝ) {s K : ℝ}
    (hs : ‖(matrixProduct n L X)ᵀ * matrixProduct n L X‖ ≤ s)
    (hK : ‖(q : ℝ)⁻¹ • ∑ i, vecMulVec (x i) (x i)‖ ≤ K) :
    ‖errorMatrix n L lam (X, x)‖ ≤ (s * K / lam + 1) ^ 2 := by
  set M := matrixProduct n L X with hM
  set S := (q : ℝ)⁻¹ • ∑ i, vecMulVec (x i) (x i) with hSdef
  have hS : S.PosSemidef := posSemidef_smul_sum_vecMulVec (by positivity) x
  have hs0 : 0 ≤ s := (norm_nonneg _).trans hs
  have hpsd : (M * S * Mᵀ).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using hS.mul_mul_conjTranspose_same M
  have hR : ‖(M * S * Mᵀ + lam • 1)⁻¹‖ ≤ lam⁻¹ := by
    have h := (hpsd.smul_inv_add_smul_one_facts hlam).2.2
    rw [norm_smul, Real.norm_of_nonneg hlam.le] at h
    rwa [inv_eq_one_div lam, le_div_iff₀' hlam]
  have hMM : ‖M‖ * ‖M‖ ≤ s := by
    have e := l2_opNorm_conjTranspose_mul_self M
    rw [conjTranspose_eq_transpose_of_trivial] at e
    exact e ▸ hs
  have hMt : ‖Mᵀ‖ = ‖M‖ := by
    rw [← conjTranspose_eq_transpose_of_trivial, l2_opNorm_conjTranspose]
  have hA : ‖Mᵀ * (M * S * Mᵀ + lam • 1)⁻¹ * M‖ ≤ s / lam := by
    refine (l2_opNorm_mul _ _).trans ?_
    refine (mul_le_mul_of_nonneg_right (l2_opNorm_mul _ _) (norm_nonneg _)).trans ?_
    rw [hMt, mul_right_comm, div_eq_mul_inv]
    exact mul_le_mul hMM hR (norm_nonneg _) hs0
  have hB : ‖𝐁[M, S, lam]‖ ≤ s * K / lam + 1 := by
    refine (norm_sub_le _ _).trans (add_le_add ((l2_opNorm_mul _ _).trans ?_) l2_opNorm_one_le)
    exact (mul_le_mul hA hK (norm_nonneg _) (div_nonneg hs0 hlam.le)).trans_eq (by ring)
  rw [errorMatrix_eq_transpose_mul n L hlam]
  have e := l2_opNorm_conjTranspose_mul_self (𝐁[M, S, lam])
  rw [conjTranspose_eq_transpose_of_trivial] at e
  rw [e, ← sq]
  exact pow_le_pow_left₀ (norm_nonneg _) hB 2

/-- The quadratic form of the error matrix at a deterministic teacher is close to its normalised
trace. -/
private lemma tendsto_measure_quadForm_errorMatrix {c : ℕ → ℝ} {α ε : ℝ}
    (hc : ∀ ℓ < L, 0 < c ℓ) (hα : 0 < α)
    (hn0 : Tendsto (fun k => n k 0) atTop atTop)
    (hratio : ∀ ℓ < L, Tendsto (fun k => (n k 0 : ℝ) / n k (ℓ + 1)) atTop (𝓝 (c ℓ)))
    (hαratio : Tendsto (fun k => (n k 0 : ℝ) / p k) atTop (𝓝 α)) (hlam : 0 < lam)
    {w : ∀ k, Fin (n k 0) → ℝ} (hw : ∀ᶠ k in atTop, w k ≠ 0) (hε : 0 < ε) :
    Tendsto (fun k => ((Γ[n k, L]).prod (γ[k])) {z | ε ≤
      |w k ⬝ᵥ (errorMatrix (n k) L lam z *ᵥ w k) / (w k ⬝ᵥ w k) -
        (errorMatrix (n k) L lam z).trace / n k 0|}) atTop (𝓝 0) := by
  obtain ⟨s, hs⟩ := exists_tendsto_measure_norm_gram_matrixProduct hc hn0 hratio
  obtain ⟨K, -, hK⟩ := exists_tendsto_measure_l2_opNorm_sampleSecondMoment_gt
    (e := fun k => Fin (n k 0)) (ι := fun k => Fin (p k)) hα
    (by simpa only [Fintype.card_fin, Function.comp_def] using tendsto_natCast_atTop_atTop.comp hn0)
    (by simpa only [Fintype.card_fin] using hαratio)
  simp only [Fintype.card_fin] at hK
  have hbad : Tendsto (fun k => ((Γ[n k, L]).prod (γ[k]))
      {z | (s * K / lam + 1) ^ 2 < ‖errorMatrix (n k) L lam z‖}) atTop (𝓝 0) := by
    have h := hs.add hK
    rw [add_zero] at h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
      (fun _ => zero_le) fun k => ?_
    refine (measure_mono (t := ({X | ‖(matrixProduct (n k) L X)ᵀ * matrixProduct (n k) L X‖ ≤ s}ᶜ
      ×ˢ Set.univ) ∪ (Set.univ ×ˢ {x : Fin (p k) → Fin (n k 0) → ℝ | K < ‖Σ̂[k, x]‖}))
      fun z hz => ?_).trans ((measure_union_le _ _).trans_eq ?_)
    · by_contra hcon
      simp only [Set.mem_union, Set.mem_prod, Set.mem_compl_iff, Set.mem_ofPred_eq, Set.mem_univ,
        and_true, true_and, not_or, not_not, not_lt] at hcon
      exact hz.not_ge (norm_errorMatrix_le (n k) L hlam z.1 z.2 hcon.1 hcon.2)
    · rw [Measure.prod_prod, Measure.prod_prod, measure_univ, measure_univ, mul_one, one_mul]
  have h := tendsto_measure_le_abs_quadForm_div_sub_trace_of_orthogonalInvariant
    (l := atTop) (ι := fun k => Fin (n k 0))
    (μ := fun k => (Γ[n k, L]).prod (γ[k]))
    (A := fun k z i j => errorMatrix (n k) L lam z i j)
    (fun k => measurable_errorMatrix (n k) L (p k) lam)
    (fun k Q hQ => map_conj_errorMatrix (n k) L (p k) hlam Q hQ) hbad
    (by simpa only [Fintype.card_fin] using hn0) hw hε
  simp only [Fintype.card_fin] at h
  exact h

/-- **The bias of ridge regression on deep linear Gaussian features for a fixed teacher** on the
inputs: for every deterministic `w ≠ 0` the error `|Mᵀ v - w|² / |w|²` tends in probability to
`(1 - 2 m + σ) / (1 - α σ)`, the same limit as for an isotropic teacher. -/
theorem tendsto_lintegral_ridge_bias_fixedInputTeacher {c : ℕ → ℝ} {α m ν ε : ℝ}
    (hc : ∀ ℓ < L, 0 < c ℓ) (hα : 0 < α)
    (hn0 : Tendsto (fun k => n k 0) atTop atTop) (hpt : Tendsto p atTop atTop)
    (hratio : ∀ ℓ < L, Tendsto (fun k => (n k 0 : ℝ) / n k (ℓ + 1)) atTop (𝓝 (c ℓ)))
    (hαratio : Tendsto (fun k => (n k 0 : ℝ) / p k) atTop (𝓝 α))
    (hlam : 0 < lam) (hm : 0 < m) (hm1 : m < 1) (hcm : ∀ ℓ < L, c ℓ * m < 1)
    (hαm : α * m < 1) (hνlam : ν * (1 - α * m) = lam)
    (heq : ν * m = (1 - m) * ∏ ℓ ∈ Finset.range L, (1 - c ℓ * m))
    {w : ∀ k, Fin (n k 0) → ℝ} (hw : ∀ᶠ k in atTop, w k ≠ 0) (hε : 0 < ε) :
    Tendsto (fun k => ∫⁻ X, γ[k] {x | ε ≤
      |(𝐁[matrixProduct (n k) L X, Σ̂[k, x], lam] *ᵥ w k) ⬝ᵥ
            (𝐁[matrixProduct (n k) L X, Σ̂[k, x], lam] *ᵥ w k) / (w k ⬝ᵥ w k) -
        (1 - 2 * m + σ[c, L, m]) / (1 - α * σ[c, L, m])|} ∂Γ[n k, L]) atTop (𝓝 0) := by
  set v := (1 - 2 * m + σ[c, L, m]) / (1 - α * σ[c, L, m]) with hv
  have hiso := tendsto_lintegral_ridge_bias_inputTeacher (n := n) (p := p) hc hα hn0 hpt hratio
    hαratio hlam hm hm1 hcm hαm hνlam heq (half_pos hε)
  rw [← hv] at hiso
  have hdir := tendsto_measure_quadForm_errorMatrix (n := n) (L := L) (p := p) hc hα hn0
    hratio hαratio hlam hw (half_pos hε)
  have hsum := hdir.add hiso
  rw [add_zero] at hsum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
    (fun _ => zero_le) fun k => ?_
  set E := {z : (∀ ℓ : Fin L, Fin (n k (ℓ + 1)) → Fin (n k ℓ) → ℝ) ×
      (Fin (p k) → Fin (n k 0) → ℝ) | ε / 2 ≤
    |w k ⬝ᵥ (errorMatrix (n k) L lam z *ᵥ w k) / (w k ⬝ᵥ w k) -
      (errorMatrix (n k) L lam z).trace / n k 0|} with hE
  have hEm : MeasurableSet E := by
    have hA := measurable_errorMatrix (n k) L (p k) lam
    refine measurableSet_le measurable_const ?_
    have hij (i j : Fin (n k 0)) : Measurable fun z => errorMatrix (n k) L lam z i j :=
      measurable_pi_iff.1 (measurable_pi_iff.1 hA i) j
    simp only [dotProduct, mulVec, trace, diag_apply]
    fun_prop
  rw [Measure.prod_apply hEm, ← lintegral_add_left (measurable_measure_prodMk_left hEm)]
  refine lintegral_mono fun X => ?_
  refine (measure_mono fun x hx => ?_).trans (measure_union_le _ _)
  have hmul : (𝐁[matrixProduct (n k) L X, Σ̂[k, x], lam] *ᵥ w k) ⬝ᵥ
      (𝐁[matrixProduct (n k) L X, Σ̂[k, x], lam] *ᵥ w k) =
      w k ⬝ᵥ (errorMatrix (n k) L lam (X, x) *ᵥ w k) := by
    rw [errorMatrix_eq_transpose_mul (n k) L hlam, ← mulVec_mulVec, dotProduct_mulVec (w k),
      vecMul_transpose]
  have htr := congrArg Matrix.trace (errorMatrix_eq_transpose_mul (n k) L hlam X x)
  rw [Set.mem_ofPred_eq, hmul] at hx
  by_contra hcon
  simp only [Set.mem_union, not_or, Set.mem_preimage, hE, Set.mem_ofPred_eq, not_le,
    ← htr] at hcon
  exact hx.not_gt ((abs_sub_le _ ((errorMatrix (n k) L lam (X, x)).trace / n k 0) _).trans_lt
    ((add_lt_add hcon.1 hcon.2).trans_eq (add_halves ε)))

end LinearRegression.DoubleDescent
