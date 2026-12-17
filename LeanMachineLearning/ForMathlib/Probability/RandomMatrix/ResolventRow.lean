/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.Constructions.Pi
public import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.MatrixInverse
public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.AverageLipschitz
public import LeanMachineLearning.ForMathlib.Probability.RandomMatrix.CavityResolvent
public import Mathlib.Data.Finset.Sym

/-!
# The diagonal entries of the resolvent of a random matrix with a variance profile

Let `x` be a family of independent real variables indexed by the unordered pairs of indices, `s` a
profile of real numbers on the same pairs, and `W = (s_{ij} x_{ij})` the real symmetric matrix they
define. Put `R = (W - z)⁻¹` with `η = Im z > 0`. If in row `k` the off-diagonal variables are
centred, of unit variance, with fourth moment at most `3 + κ`, the diagonal variable has second
moment at most `τ`, and `|s_{kj}| ≤ σ`, then

`E |R_kk - (-z - ∑_j s_{kj}² R_jj)⁻¹| ≤ η⁻² (σ √τ + σ² (√((2 + κ) N) / η + 1 / η))`

(`ProbabilityTheory.integral_norm_resolvent_apply_sub_le`). No common distribution is assumed.

Wigner matrices are the constant profile `σ = N^(-1/2)`; a block profile gives the linearisation
of a sample covariance matrix, hence the Marchenko–Pastur law.

The proof applies the Schur complement to row `k`. The minor is independent of the row, so the
cavity estimate applies for every value of the minor (`integral_norm_resolvent_apply_sub_minor_le`).
Then the minor is replaced by the full matrix, because removing a row changes a weighted trace of
the resolvent by at most `σ² / η`.
-/

@[expose] public section

open MeasureTheory Matrix Complex Filter

namespace ProbabilityTheory

/-- The matrix of a family of self-adjoint values indexed by unordered pairs is Hermitian. -/
theorem isHermitian_of_sym2 {m α : Type*} [Star α] (y : Sym2 m → α) (hy : ∀ e, star (y e) = y e) :
    (Matrix.of fun i j => y s(i, j)).IsHermitian :=
  Matrix.IsHermitian.ext fun i j => by simp [hy, Sym2.eq_swap]

/-- The entries of the resolvent of a matrix read off from rescaled coordinates of `y` are
measurable in `y`. -/
theorem measurable_resolvent_coord_apply {m E : Type*} [Fintype m] [DecidableEq m]
    (f : m → m → E) (c : m → m → ℝ) (z : ℂ) (i j : m) :
    Measurable fun y : E → ℝ =>
      (Matrix.of (fun a b => ((c a b * y (f a b) : ℝ) : ℂ)) - z • 1)⁻¹ i j := by
  refine (Matrix.measurable_nonsing_inv.comp
    (Measurable.of_eval_matrix _ fun a b => ?_)).eval_matrix
  simp only [Matrix.sub_apply, Matrix.of_apply]
  fun_prop

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {z : ℂ}

/-- The error of the row estimate is integrable for every finite measure: it is measurable and at
most `2 / η`. -/
theorem integrable_norm_resolvent_apply_sub (hz : 0 < z.im) (s : Sym2 ι → ℝ) (k : ι)
    (μ : Measure (Sym2 ι → ℝ)) [IsFiniteMeasure μ] :
    Integrable (fun x : Sym2 ι → ℝ =>
      ‖(Matrix.of (fun i j => ((s s(i, j) * x s(i, j) : ℝ) : ℂ)) - z • 1)⁻¹ k k -
        (-z - ∑ j, (s s(k, j) : ℂ) ^ 2 *
          (Matrix.of (fun i j => ((s s(i, j) * x s(i, j) : ℝ) : ℂ)) - z • 1)⁻¹ j j)⁻¹‖) μ := by
  have hm : ∀ i j, Measurable fun x : Sym2 ι → ℝ =>
      (Matrix.of (fun i j => ((s s(i, j) * x s(i, j) : ℝ) : ℂ)) - z • 1)⁻¹ i j := fun i j =>
    measurable_resolvent_coord_apply (fun a b => s(a, b)) (fun a b => s s(a, b)) z i j
  refine Integrable.of_bound (C := |z.im|⁻¹ + z.im⁻¹) ((hm _ _).sub (measurable_const.sub
    (Finset.measurable_sum _ fun j _ => measurable_const.mul (hm j j))).inv
      ).norm.aestronglyMeasurable
    (Eventually.of_forall fun x => ?_)
  have hW : (Matrix.of fun i j => ((s s(i, j) * x s(i, j) : ℝ) : ℂ)).IsHermitian :=
    isHermitian_of_sym2 (fun e => ((s e * x e : ℝ) : ℂ)) fun _ => conj_ofReal _
  have h := hW.le_norm_neg_sub_sum_mul_inv_apply hz (w := fun j => s s(k, j) ^ 2)
    fun j => sq_nonneg _
  simp only [ofReal_pow] at h
  rw [norm_norm]
  refine (norm_sub_le _ _).trans (add_le_add (hW.norm_inv_apply_self_le hz.ne' _) ?_)
  rw [norm_inv]
  exact inv_anti₀ hz h

variable {ν : Sym2 ι → Measure ℝ} [∀ e, IsProbabilityMeasure (ν e)]

/-- **A diagonal entry of the resolvent and the minor**: `R k k` is close in `L¹` to
`(-z - ∑_j s_{kj}² R'_jj)⁻¹`, where `R = (W - z)⁻¹`, `W = (s_{ij} x_{ij})`, and `R'` is the
resolvent of the minor of `W` without the row and the column `k`. Only the variables and the profile
in row `k` are constrained. -/
theorem integral_norm_resolvent_apply_sub_minor_le (hz : 0 < z.im) (k : ι)
    (h1 : ∀ j, j ≠ k → ∫ y, y ∂ν s(k, j) = 0)
    (h2 : ∀ j, j ≠ k → ∫ y, y ^ 2 ∂ν s(k, j) = 1)
    (h4 : ∀ j, j ≠ k → MemLp (fun y => y) 4 (ν s(k, j)))
    {κ : ℝ} (hκ : 0 ≤ κ) (hmom : ∀ j, j ≠ k → ∫ y, y ^ 4 ∂ν s(k, j) ≤ 3 + κ)
    (hdiag : MemLp (fun y => y) 2 (ν s(k, k)))
    {τ : ℝ} (hτ : ∫ y, y ^ 2 ∂ν s(k, k) ≤ τ)
    (s : Sym2 ι → ℝ) {σ : ℝ} (hs : ∀ j, |s s(k, j)| ≤ σ) :
    Integrable (fun x : Sym2 ι → ℝ =>
      ‖(Matrix.of (fun i j => ((s s(i, j) * x s(i, j) : ℝ) : ℂ)) - z • 1)⁻¹ k k -
        (-z - ∑ j : {j // j ≠ k}, (s s(k, j) : ℂ) ^ 2 * (Matrix.of (fun i j : {j // j ≠ k} =>
          ((s s(i, j) * x s(i, j) : ℝ) : ℂ)) - z • 1)⁻¹ j j)⁻¹‖) (Measure.pi ν) ∧
    ∫ x : Sym2 ι → ℝ, ‖(Matrix.of (fun i j => ((s s(i, j) * x s(i, j) : ℝ) : ℂ)) - z • 1)⁻¹ k k -
        (-z - ∑ j : {j // j ≠ k}, (s s(k, j) : ℂ) ^ 2 * (Matrix.of (fun i j : {j // j ≠ k} =>
          ((s s(i, j) * x s(i, j) : ℝ) : ℂ)) - z • 1)⁻¹ j j)⁻¹‖ ∂(Measure.pi ν) ≤
      (z.im ^ 2)⁻¹ * (σ * √τ + σ ^ 2 * (√((2 + κ) * Fintype.card ι) / z.im)) := by
  classical
  -- the entries of the row `k`, and the minor `B y` as a function `y` of the other entries
  let φ : {j // j ≠ k} → Sym2 ι := fun a => s(k, a)
  have hφ : Function.Injective φ := fun a b h => Subtype.ext (Sym2.congr_right.1 h)
  have hrest : ∀ i j : {j // j ≠ k}, s((i : ι), (j : ι)) ∉ Set.range φ := by
    rintro i j ⟨a, ha⟩
    rcases Sym2.mem_iff.1 (ha ▸ Sym2.mem_mk_left k (a : ι) : k ∈ s((i : ι), (j : ι))) with h | h
    exacts [i.2 h.symm, j.2 h.symm]
  have hkk : s(k, k) ∉ Set.range φ := fun ⟨a, ha⟩ => a.2 (Sym2.congr_right.1 ha)
  let B : ({b // b ∉ Set.range φ} → ℝ) → Matrix {j // j ≠ k} {j // j ≠ k} ℂ := fun y =>
    Matrix.of fun i j => ((s s((i : ι), (j : ι)) * y ⟨s((i : ι), (j : ι)), hrest i j⟩ : ℝ) : ℂ)
  have hB : ∀ y, (B y).IsHermitian := fun y => Matrix.IsHermitian.ext fun i j => by
    simp only [B, Matrix.of_apply, star_def, conj_ofReal, Sym2.eq_swap]
  let d : ({b // b ∉ Set.range φ} → ℝ) → ℝ := fun y => s s(k, k) * y ⟨s(k, k), hkk⟩
  let m : ({b // b ∉ Set.range φ} → ℝ) → ℂ := fun y =>
    -z - ∑ a, (s (φ a) : ℂ) ^ 2 * (B y - z • 1)⁻¹ a a
  let v : ({j // j ≠ k} → ℝ) → {j // j ≠ k} → ℂ := fun x a => ((s (φ a) * x a : ℝ) : ℂ)
  have hv : ∀ x, star (v x) = v x := fun x => funext fun a => conj_ofReal _
  let H : ({j // j ≠ k} → ℝ) × ({b // b ∉ Set.range φ} → ℝ) → ℝ := fun q =>
    ‖((d q.2 : ℂ) - z - v q.1 ⬝ᵥ (B q.2 - z • 1)⁻¹ *ᵥ v q.1)⁻¹ - (m q.2)⁻¹‖
  have hHi : Integrable H ((Measure.pi fun a => ν (φ a)).prod
      (Measure.pi fun b : {b // b ∉ Set.range φ} => ν b.1)) := by
    have hBm : ∀ i j, Measurable fun q : ({j // j ≠ k} → ℝ) × ({b // b ∉ Set.range φ} → ℝ) =>
        (B q.2 - z • 1)⁻¹ i j := fun i j => (measurable_resolvent_coord_apply
      (fun a b : {j // j ≠ k} => (⟨s((a : ι), (b : ι)), hrest a b⟩ : {e // e ∉ Set.range φ}))
      (fun a b : {j // j ≠ k} => s s((a : ι), (b : ι))) z i j).comp measurable_snd
    have hHm : Measurable H := by
      simp only [H, d, m, v, dotProduct, mulVec]
      fun_prop
    refine Integrable.of_bound hHm.aestronglyMeasurable (z.im⁻¹ + z.im⁻¹)
      (Eventually.of_forall fun q => ?_)
    refine (norm_norm _).trans_le ((norm_sub_le _ _).trans (add_le_add ?_ ?_)) <;> rw [norm_inv]
    · exact inv_anti₀ hz ((le_mul_of_one_le_right hz.le (le_add_of_nonneg_right
        (Finset.sum_nonneg fun i _ => sq_nonneg _))).trans
          ((hB q.2).le_norm_bordered_schur hz (hv q.1) _))
    · have h := (hB q.2).le_norm_neg_sub_sum_mul_inv_apply hz (w := fun a => s (φ a) ^ 2)
        fun a => sq_nonneg _
      simp only [ofReal_pow] at h
      exact inv_anti₀ hz h
  -- the diagonal entry
  have hdLp : MemLp (fun y : {b // b ∉ Set.range φ} → ℝ => y ⟨s(k, k), hkk⟩) 2
      (Measure.pi fun b : {b // b ∉ Set.range φ} => ν b.1) := memLp_eval_pi _ hdiag
  obtain ⟨hdi, hd⟩ := integrable_and_integral_abs_le_sqrt hdLp.aestronglyMeasurable
    hdLp.integrable_sq ((integral_comp_eval (μ := fun b : {b // b ∉ Set.range φ} => ν b.1)
      (i := ⟨s(k, k), hkk⟩) (f := fun y => y ^ 2) (by fun_prop)).trans_le hτ)
  -- the cavity estimate for the row `k`, where the minor is fixed
  have hσ0 : 0 ≤ σ := (abs_nonneg _).trans (hs k)
  set K : ℝ := σ ^ 2 * (√((2 + κ) * Fintype.card ι) / z.im) with hK
  have hdi' : Integrable (fun y => |d y|) (Measure.pi fun b : {b // b ∉ Set.range φ} => ν b.1) :=
    (hdi.const_mul _).abs
  have key := integral_pi_comp_prod_compl_le ν hφ hHi (g := fun y => (z.im ^ 2)⁻¹ * (|d y| + K))
    ((hdi'.add (integrable_const K)).const_mul _) fun y => by
      have h := integral_norm_cavity_resolvent_sub_le_of_abs_le (hB y) hz
        (ν := fun a => ν (φ a)) (fun a => h1 _ a.2) (fun a => h2 _ a.2) (fun a => h4 _ a.2) hκ
        (fun a => hmom _ a.2) (σ := fun a => s (φ a)) (fun a => hs _) (d y)
      have hentry := fun x => (hB y).inv_fromBlocks_sub_smul_one_apply_inr hz (hv x) (d y)
      simp only [v] at hentry
      simp only [hentry] at h
      refine h.trans (mul_le_mul_of_nonneg_left (add_le_add_right ?_ _)
        (inv_nonneg.2 (sq_nonneg _)))
      rw [hK]
      gcongr
      exact Fintype.card_subtype_le fun j => j ≠ k
  have hpt : ∀ x : Sym2 ι → ℝ, H (fun a => x (φ a), fun b => x b.1) =
      ‖(Matrix.of (fun i j => ((s s(i, j) * x s(i, j) : ℝ) : ℂ)) - z • 1)⁻¹ k k -
        (-z - ∑ j : {j // j ≠ k}, (s s(k, j) : ℂ) ^ 2 * (Matrix.of (fun i j : {j // j ≠ k} =>
          ((s s(i, j) * x s(i, j) : ℝ) : ℂ)) - z • 1)⁻¹ j j)⁻¹‖ := fun x => by
    rw [(isHermitian_of_sym2 (fun e => ((s e * x e : ℝ) : ℂ))
      fun _ => conj_ofReal _).inv_sub_smul_one_apply_self hz k fun j => conj_ofReal _]
    rfl
  simp only [hpt] at key
  refine ⟨key.1, key.2.trans ?_⟩
  rw [integral_const_mul, integral_add hdi' (integrable_const _), integral_const, probReal_univ,
    one_smul]
  refine mul_le_mul_of_nonneg_left (add_le_add_left ?_ _) (inv_nonneg.2 (sq_nonneg _))
  simp only [d, abs_mul, integral_const_mul]
  exact mul_le_mul (hs k) hd (integral_nonneg fun _ => abs_nonneg _) hσ0

/-- **The diagonal entries of the resolvent**: `R k k` is close in `L¹` to
`(-z - ∑_j s_{kj}² R_jj)⁻¹`, where `R = (W - z)⁻¹` and `W = (s_{ij} x_{ij})`. Only the variables
and the profile in row `k` are constrained. -/
theorem integral_norm_resolvent_apply_sub_le (hz : 0 < z.im) (k : ι)
    (h1 : ∀ j, j ≠ k → ∫ y, y ∂ν s(k, j) = 0)
    (h2 : ∀ j, j ≠ k → ∫ y, y ^ 2 ∂ν s(k, j) = 1)
    (h4 : ∀ j, j ≠ k → MemLp (fun y => y) 4 (ν s(k, j)))
    {κ : ℝ} (hκ : 0 ≤ κ) (hmom : ∀ j, j ≠ k → ∫ y, y ^ 4 ∂ν s(k, j) ≤ 3 + κ)
    (hdiag : MemLp (fun y => y) 2 (ν s(k, k)))
    {τ : ℝ} (hτ : ∫ y, y ^ 2 ∂ν s(k, k) ≤ τ)
    (s : Sym2 ι → ℝ) {σ : ℝ} (hs : ∀ j, |s s(k, j)| ≤ σ) :
    ∫ x : Sym2 ι → ℝ, ‖(Matrix.of (fun i j => ((s s(i, j) * x s(i, j) : ℝ) : ℂ)) - z • 1)⁻¹ k k -
        (-z - ∑ j, (s s(k, j) : ℂ) ^ 2 *
          (Matrix.of (fun i j => ((s s(i, j) * x s(i, j) : ℝ) : ℂ)) - z • 1)⁻¹ j j)⁻¹‖
        ∂(Measure.pi ν) ≤
      (z.im ^ 2)⁻¹ * (σ * √τ +
        σ ^ 2 * (√((2 + κ) * Fintype.card ι) / z.im + z.im⁻¹)) := by
  obtain ⟨hi, hle⟩ :=
    integral_norm_resolvent_apply_sub_minor_le hz k h1 h2 h4 hκ hmom hdiag hτ s hs
  let W : (Sym2 ι → ℝ) → Matrix ι ι ℂ := fun x =>
    Matrix.of fun i j => ((s s(i, j) * x s(i, j) : ℝ) : ℂ)
  have hW : ∀ x, (W x).IsHermitian := fun x =>
    isHermitian_of_sym2 (fun e => ((s e * x e : ℝ) : ℂ)) fun _ => conj_ofReal _
  -- removing the row `k` changes the weighted trace by at most `σ² / η`
  refine (integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
    (hi.add (integrable_const ((z.im ^ 2)⁻¹ * (σ ^ 2 / z.im))))
    (Eventually.of_forall fun x => (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
      (add_le_add_right ((norm_inv_sub_inv_le_of_le hz ?_ ?_).trans
        (mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 (sq_nonneg _)))) _))).trans ?_
  · have h := ((hW x).submatrix ((↑) : {j // j ≠ k} → ι)).le_norm_neg_sub_sum_mul_inv_apply hz
      (w := fun j => s s(k, j) ^ 2) fun j => sq_nonneg _
    simp only [ofReal_pow] at h
    exact h
  · simpa only [ofReal_pow] using (hW x).le_norm_neg_sub_sum_mul_inv_apply hz
      (w := fun j => s s(k, j) ^ 2) fun j => sq_nonneg _
  · rw [sub_sub_sub_cancel_left]
    refine (hW x).norm_sum_mul_inv_apply_sub_le hz k (w := fun j => (s s(k, j) : ℂ) ^ 2)
      fun j => ?_
    rw [norm_pow, norm_real, Real.norm_eq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hs j) 2
  · simp only [Pi.add_apply]
    rw [integral_add hi (integrable_const _), integral_const, probReal_univ, one_smul]
    exact (add_le_add_left hle _).trans_eq (by ring)

end ProbabilityTheory
