/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anh Nguyen
-/
module

public import LeanMachineLearning.ForMathlib.LinearAlgebra.Matrix.GramProjector
public import TauCeti.LinearAlgebra.Matrix.SchurComplement.Basic

/-!
# One row of a least squares projector

Adding a row `f` to a design matrix `B` adds `f fᵀ` to the Gram matrix `N = Bᵀ B`. The
Sherman-Morrison identities below express the entries of the projector `1 - F (Fᵀ F)⁻¹ Fᵀ` in the
row of `F` through the leave-one-out matrix `N⁻¹`, and bound `N⁻¹` when `N` is coercive.

## Main results

* `IsStarProjection.apply_self_mem_and_sum_sq`: diagonal entries of a real orthogonal projection.
* `Matrix.inv_add_vecMulVec_mulVec`: `(N + f fᵀ)⁻¹ f = N⁻¹ f / (1 + fᵀ N⁻¹ f)`.
* `Matrix.trace_inv_sub_trace_inv_add_vecMulVec_mem_Icc`: a row lowers `tr N⁻¹` by at most `1 / c`.
* `Matrix.inv_mulVec_dotProduct_self_le`: the bounds on `N⁻¹` for `c ≤ N`.
-/

public section

open scoped RealInnerProductSpace

namespace Matrix

variable {r : Type*} [Fintype r] [DecidableEq r] {N : Matrix r r ℝ} {c : ℝ}

omit [DecidableEq r] in
/-- A symmetric matrix bounded below by `c > 0` is positive definite. -/
theorem posDef_of_le_dotProduct_mulVec (hN : N.IsHermitian) (hc : 0 < c)
    (h : ∀ v, c * (v ⬝ᵥ v) ≤ v ⬝ᵥ (N *ᵥ v)) : N.PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos hN fun v hv => ?_
  rw [star_trivial]
  refine (mul_pos hc ?_).trans_le (h v)
  have := dotProduct_star_self_pos_iff.2 hv
  rwa [star_trivial] at this

/-- For `c ≤ N`, the vector `w = N⁻¹ x` satisfies `‖w‖² ≤ xᵀ N⁻¹ x / c` and
`xᵀ N⁻¹ x ≤ ‖x‖² / c`. -/
theorem inv_mulVec_dotProduct_self_le (hN : N.PosDef) (hc : 0 < c)
    (h : ∀ v, c * (v ⬝ᵥ v) ≤ v ⬝ᵥ (N *ᵥ v)) (x : r → ℝ) :
    (N⁻¹ *ᵥ x) ⬝ᵥ (N⁻¹ *ᵥ x) ≤ x ⬝ᵥ (N⁻¹ *ᵥ x) / c ∧
      x ⬝ᵥ (N⁻¹ *ᵥ x) ≤ x ⬝ᵥ x / c := by
  set w := N⁻¹ *ᵥ x with hw
  have hNw : N *ᵥ w = x := by
    rw [hw, mulVec_mulVec, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 hN.isUnit), one_mulVec]
  have h1 := h w
  rw [hNw, dotProduct_comm w x] at h1
  have h2 : w ⬝ᵥ w ≤ x ⬝ᵥ w / c := (le_div_iff₀' hc).2 h1
  refine ⟨h2, (le_div_iff₀' hc).2 ?_⟩
  have hcs : (x ⬝ᵥ w) ^ 2 ≤ (x ⬝ᵥ x) * (w ⬝ᵥ w) := by
    simpa only [dotProduct, sq] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ x w
  have hx : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have hww : 0 ≤ w ⬝ᵥ w := Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have hxw : 0 ≤ x ⬝ᵥ w := (mul_nonneg hc.le hww).trans h1
  rcases hxw.eq_or_lt with h0 | h0
  · rw [← h0, mul_zero]; exact hx
  refine le_of_mul_le_mul_right ?_ h0
  calc c * (x ⬝ᵥ w) * (x ⬝ᵥ w) = c * (x ⬝ᵥ w) ^ 2 := by ring
    _ ≤ c * ((x ⬝ᵥ x) * (w ⬝ᵥ w)) := mul_le_mul_of_nonneg_left hcs hc.le
    _ = (x ⬝ᵥ x) * (c * (w ⬝ᵥ w)) := by ring
    _ ≤ (x ⬝ᵥ x) * (x ⬝ᵥ w) := mul_le_mul_of_nonneg_left ((le_div_iff₀' hc).1 h2) hx

/-- For `c ≤ N`, the squared Frobenius norm of `N⁻¹` is at most `dim / c²`. -/
theorem sum_sq_inv_le (hN : N.PosDef) (hc : 0 < c) (h : ∀ v, c * (v ⬝ᵥ v) ≤ v ⬝ᵥ (N *ᵥ v)) :
    ∑ i, ∑ j, N⁻¹ i j ^ 2 ≤ Fintype.card r / c ^ 2 := by
  rw [Finset.sum_comm]
  refine (Finset.sum_le_sum (g := fun _ => (c ^ 2)⁻¹) fun j _ => ?_).trans_eq ?_
  · obtain ⟨h1, h2⟩ := inv_mulVec_dotProduct_self_le hN hc h (Pi.single j 1)
    have h3 : (Pi.single j 1 : r → ℝ) ⬝ᵥ Pi.single j 1 = 1 := by simp
    rw [h3] at h2
    have e : ∑ i, N⁻¹ i j ^ 2 = (N⁻¹ *ᵥ Pi.single j 1) ⬝ᵥ (N⁻¹ *ᵥ Pi.single j 1) := by
      simp [dotProduct, sq]
    rw [e, sq, mul_inv, ← div_eq_mul_inv]
    exact h1.trans (div_le_div_of_nonneg_right (h2.trans_eq (one_div c)) hc.le)
  · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← div_eq_mul_inv]

/-- **Sherman-Morrison** for a positive definite matrix plus `f fᵀ`, from
`Matrix.inv_add_vecMulVec`. -/
private theorem inv_sub_inv_add_vecMulVec (hN : N.PosDef) (f : r → ℝ) :
    N⁻¹ - (N + vecMulVec f f)⁻¹ =
      (1 + f ⬝ᵥ (N⁻¹ *ᵥ f))⁻¹ • vecMulVec (N⁻¹ *ᵥ f) (N⁻¹ *ᵥ f) := by
  have hτ : 0 ≤ f ⬝ᵥ (N⁻¹ *ᵥ f) := by
    simpa using hN.inv.posSemidef.dotProduct_mulVec_nonneg f
  have hsymm : N⁻¹ᵀ = N⁻¹ := by
    have := hN.inv.isHermitian.eq
    rwa [conjTranspose_eq_transpose_of_trivial] at this
  have hd : IsUnit (1 + f ⬝ᵥ (N⁻¹ *ᵥ f)) :=
    isUnit_iff_ne_zero.2 (add_pos_of_pos_of_nonneg one_pos hτ).ne'
  rw [inv_add_vecMulVec N hN.isUnit f f hd, sub_sub_cancel, Ring.inverse_eq_inv', ←
    mulVec_transpose]
  rw [hsymm]

/-- **Sherman-Morrison on the added vector:**
`(N + f fᵀ)⁻¹ f = N⁻¹ f / (1 + fᵀ N⁻¹ f)`. -/
theorem inv_add_vecMulVec_mulVec (hN : N.PosDef) (f : r → ℝ) :
    (N + vecMulVec f f)⁻¹ *ᵥ f = (1 + f ⬝ᵥ (N⁻¹ *ᵥ f))⁻¹ • (N⁻¹ *ᵥ f) := by
  have hτ : 0 ≤ f ⬝ᵥ (N⁻¹ *ᵥ f) := by
    simpa using hN.inv.posSemidef.dotProduct_mulVec_nonneg f
  have h1 : 1 + f ⬝ᵥ (N⁻¹ *ᵥ f) ≠ 0 := (add_pos_of_pos_of_nonneg one_pos hτ).ne'
  have h := congrArg (· *ᵥ f) (inv_sub_inv_add_vecMulVec hN f)
  simp only [sub_mulVec, smul_mulVec, vecMulVec_mulVec, op_smul_eq_smul, smul_smul] at h
  rw [sub_eq_iff_eq_add, ← sub_eq_iff_eq_add', dotProduct_comm (N⁻¹ *ᵥ f)] at h
  rw [← h]
  nth_rw 1 [← one_smul ℝ (N⁻¹ *ᵥ f)]
  rw [← sub_smul]
  congr 1
  field_simp
  ring

/-- Adding `f fᵀ` to `N ≥ c` lowers the trace of the inverse by at most `1 / c`. -/
theorem trace_inv_sub_trace_inv_add_vecMulVec_mem_Icc (hN : N.PosDef) (hc : 0 < c)
    (h : ∀ v, c * (v ⬝ᵥ v) ≤ v ⬝ᵥ (N *ᵥ v)) (f : r → ℝ) :
    N⁻¹.trace - (N + vecMulVec f f)⁻¹.trace ∈ Set.Icc 0 c⁻¹ := by
  set τ := f ⬝ᵥ (N⁻¹ *ᵥ f) with hτdef
  have hτ : 0 ≤ τ := by simpa using hN.inv.posSemidef.dotProduct_mulVec_nonneg f
  have h1τ : 0 < 1 + τ := add_pos_of_pos_of_nonneg one_pos hτ
  rw [← trace_sub, inv_sub_inv_add_vecMulVec hN, trace_smul, trace_vecMulVec]
  rw [← hτdef, smul_eq_mul, inv_mul_eq_div]
  refine ⟨div_nonneg (Finset.sum_nonneg fun i _ => mul_self_nonneg _) h1τ.le,
    (div_le_iff₀ h1τ).2 ?_⟩
  refine (inv_mulVec_dotProduct_self_le hN hc h f).1.trans ?_
  rw [← hτdef, inv_mul_eq_div]
  exact div_le_div_of_nonneg_right (by linarith) hc.le

end Matrix

namespace Matrix

variable {m : Type*} [Fintype m]

/-- A quadratic form is its diagonal part, compared with `t`, plus its off-diagonal part. -/
theorem dotProduct_mulVec_sub_sum_eq (Q : Matrix m m ℝ) (u t : m → ℝ) :
    u ⬝ᵥ (Q *ᵥ u) - ∑ i, u i ^ 2 * t i = (∑ i, u i ^ 2 * (Q i i - t i)) +
      ∑ q ∈ Finset.univ.offDiag, u q.1 * u q.2 * Q q.1 q.2 := by
  classical
  have e : u ⬝ᵥ (Q *ᵥ u) = ∑ q ∈ Finset.univ ×ˢ Finset.univ, u q.1 * u q.2 * Q q.1 q.2 := by
    rw [Finset.sum_product]
    simp only [dotProduct, mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [e, ← Finset.diag_union_offDiag, Finset.sum_union (Finset.disjoint_diag_offDiag _),
    Finset.sum_diag]
  simp only [← sq, mul_sub, Finset.sum_sub_distrib]
  ring

/-- If `|Q i i - t i| ≤ 1` then the squared distance of `uᵀ Q u` to `∑ u i ^ 2 * t i` is controlled
by the mean diagonal error and the square of the off-diagonal part. -/
theorem sq_dotProduct_mulVec_sub_sum_le {Q : Matrix m m ℝ} (u t : m → ℝ)
    (h : ∀ i, |Q i i - t i| ≤ 1) :
    (u ⬝ᵥ (Q *ᵥ u) - ∑ i, u i ^ 2 * t i) ^ 2 ≤
      2 * ((u ⬝ᵥ u) * ∑ i, u i ^ 2 * |Q i i - t i|) +
        2 * (∑ q ∈ Finset.univ.offDiag, u q.1 * u q.2 * Q q.1 q.2) ^ 2 := by
  have hUsq : ∑ i, u i ^ 2 = u ⬝ᵥ u := by simp only [dotProduct, sq]
  have hU0 : 0 ≤ u ⬝ᵥ u := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  rw [dotProduct_mulVec_sub_sum_eq]
  refine add_sq_le.trans ?_
  rw [mul_add]
  refine add_le_add (mul_le_mul_of_nonneg_left ?_ zero_le_two) le_rfl
  have hcs := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul (Finset.univ : Finset m)
    (r := fun i => u i ^ 2 * (Q i i - t i)) (f := fun i => u i ^ 2)
    (g := fun i => u i ^ 2 * (Q i i - t i) ^ 2) (fun _ _ => sq_nonneg _)
    (fun _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)) (fun _ _ => le_of_eq (by ring))
  rw [hUsq] at hcs
  refine hcs.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)) hU0)
  rw [← sq_abs, sq]
  exact mul_le_of_le_one_left (abs_nonneg _) (h i)

/-- **The inverse trace is convex along lines.** If `A` and `A + t B` are positive definite, then
`tr (A + t B)⁻¹` is at least its tangent `tr A⁻¹ - t tr (A⁻¹ B A⁻¹)` at `t = 0`. -/
theorem trace_inv_sub_mul_le_trace_inv_add {m : Type*} [Fintype m] [DecidableEq m]
    {A B : Matrix m m ℝ} {t : ℝ} (hA : A.PosDef) (hC : (A + t • B).PosDef) :
    A⁻¹.trace - t * (A⁻¹ * B * A⁻¹).trace ≤ ((A + t • B)⁻¹).trace := by
  set C := A + t • B with hCdef
  have hAu : IsUnit A.det := (isUnit_iff_isUnit_det A).1 hA.isUnit
  have hCu : IsUnit C.det := (isUnit_iff_isUnit_det C).1 hC.isUnit
  have h := hC.posSemidef.conjTranspose_mul_mul_same (C⁻¹ - A⁻¹)
  rw [conjTranspose_sub, hC.isHermitian.inv.eq, hA.isHermitian.inv.eq] at h
  have e : (C⁻¹ - A⁻¹) * C * (C⁻¹ - A⁻¹) = C⁻¹ - A⁻¹ + t • (A⁻¹ * B * A⁻¹) := by
    have h1 : (C⁻¹ - A⁻¹) * C = 1 - A⁻¹ * C := by rw [Matrix.sub_mul, nonsing_inv_mul C hCu]
    have h2 : A⁻¹ * C * A⁻¹ = A⁻¹ + t • (A⁻¹ * B * A⁻¹) := by
      rw [hCdef, Matrix.mul_add, nonsing_inv_mul A hAu, Matrix.add_mul]
      rw [Matrix.one_mul, Matrix.mul_smul, Matrix.smul_mul]
    have h3 : A⁻¹ * C * C⁻¹ = A⁻¹ := by
      rw [Matrix.mul_assoc, mul_nonsing_inv C hCu, Matrix.mul_one]
    rw [h1, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub]
    rw [h2, h3]
    abel
  have h' := h.trace_nonneg
  rw [e, trace_add, trace_sub, trace_smul] at h'
  rw [smul_eq_mul] at h'
  linarith

/-- If `N⁻¹ ≤ c` for a positive definite `N`, then `‖v‖² ≤ c vᵀ N v`. -/
theorem PosDef.dotProduct_self_le_of_inv_le {r : Type*} [Fintype r] [DecidableEq r]
    {N : Matrix r r ℝ} {c : ℝ} (hN : N.PosDef) (hc : 0 < c)
    (h : ∀ v, v ⬝ᵥ (N⁻¹ *ᵥ v) ≤ c * (v ⬝ᵥ v)) (v : r → ℝ) :
    v ⬝ᵥ v ≤ c * (v ⬝ᵥ (N *ᵥ v)) := by
  have hNN : N * N⁻¹ = 1 := mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 hN.isUnit)
  have hNN' : N⁻¹ * N = 1 := nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).1 hN.isUnit)
  have hsymm : Nᵀ = N := by
    rw [← conjTranspose_eq_transpose_of_trivial]
    exact hN.isHermitian
  have h0 := hN.posSemidef.dotProduct_mulVec_nonneg (v - c⁻¹ • (N⁻¹ *ᵥ v))
  have hcross : (N⁻¹ *ᵥ v) ⬝ᵥ (N *ᵥ v) = v ⬝ᵥ v := by
    rw [dotProduct_comm, ← vecMul_transpose, hsymm, ← dotProduct_mulVec]
    rw [mulVec_mulVec, hNN, one_mulVec]
  simp only [star_trivial, mulVec_sub, mulVec_smul, mulVec_mulVec, hNN, one_mulVec,
    sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul, hcross] at h0
  rw [dotProduct_comm (N⁻¹ *ᵥ v) v] at h0
  have h1 := mul_le_mul_of_nonneg_left (h v) (mul_nonneg (inv_nonneg.2 hc.le) (inv_nonneg.2 hc.le))
  have e : c⁻¹ * c⁻¹ * (c * (v ⬝ᵥ v)) = c⁻¹ * (v ⬝ᵥ v) := by field_simp
  have h2 : c⁻¹ * (v ⬝ᵥ v) ≤ v ⬝ᵥ (N *ᵥ v) := by
    rw [e] at h1
    linarith
  exact (inv_mul_le_iff₀ hc).1 h2

/-- **A bound `‖B x‖² ≤ c ‖x‖²` passes to the transpose.** -/
theorem transpose_mulVec_dotProduct_self_le {m n : Type*} [Fintype m] [Fintype n]
    {B : Matrix m n ℝ} {c : ℝ} (hc : 0 ≤ c) (h : ∀ x, (B *ᵥ x) ⬝ᵥ (B *ᵥ x) ≤ c * (x ⬝ᵥ x))
    (z : m → ℝ) : (Bᵀ *ᵥ z) ⬝ᵥ (Bᵀ *ᵥ z) ≤ c * (z ⬝ᵥ z) := by
  set w := Bᵀ *ᵥ z with hw
  have hww : w ⬝ᵥ w = z ⬝ᵥ (B *ᵥ w) := by
    nth_rewrite 1 [hw]
    rw [mulVec_transpose, ← dotProduct_mulVec]
  have h0 (v : m → ℝ) : 0 ≤ v ⬝ᵥ v := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  have h0w : 0 ≤ w ⬝ᵥ w := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  have hcs : (z ⬝ᵥ (B *ᵥ w)) ^ 2 ≤ (z ⬝ᵥ z) * ((B *ᵥ w) ⬝ᵥ (B *ᵥ w)) := by
    simpa only [dotProduct, sq] using
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ z (B *ᵥ w)
  have h2 : (w ⬝ᵥ w) * (w ⬝ᵥ w) ≤ (c * (z ⬝ᵥ z)) * (w ⬝ᵥ w) := by
    rw [← sq, hww]
    refine hcs.trans ((mul_le_mul_of_nonneg_left (h w) (h0 z)).trans_eq ?_)
    rw [← hww]
    ring
  rcases h0w.eq_or_lt with h3 | h3
  · rw [← h3]
    exact mul_nonneg hc (h0 z)
  · exact le_of_mul_le_mul_right h2 h3

end Matrix

/-- The sum over the off-diagonal pairs of `Fin (n + 1)`, row by row. -/
theorem Finset.sum_offDiag_univ_fin_succ {M : Type*} [AddCommMonoid M] [IsRightCancelAdd M] {n : ℕ}
    (f : Fin (n + 1) × Fin (n + 1) → M) :
    ∑ q ∈ Finset.univ.offDiag, f q = ∑ i, ∑ k : Fin n, f (i, i.succAbove k) := by
  refine add_right_cancel (b := ∑ i, f (i, i)) ?_
  rw [← Finset.sum_diag, ← Finset.sum_union (Finset.disjoint_diag_offDiag _).symm,
    Finset.union_comm, Finset.diag_union_offDiag]
  rw [Finset.sum_product, Finset.sum_diag, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fin.sum_univ_succAbove _ i, add_comm]

/-- A diagonal entry of a real orthogonal projection lies in `[0, 1]` and is the sum of the squares
of its row. -/
theorem IsStarProjection.apply_self_mem_and_sum_sq {m : Type*} [Fintype m]
    {Q : Matrix m m ℝ} (hQ : IsStarProjection Q) (i : m) :
    Q i i ∈ Set.Icc (0 : ℝ) 1 ∧ ∑ j, Q i j ^ 2 = Q i i := by
  classical
  obtain ⟨hsymm, hidem⟩ := (Matrix.isStarProjection_matrix_real_iff _).1 hQ
  have hsq : ∑ j, Q i j ^ 2 = Q i i := by
    conv_rhs => rw [← hidem]
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    have : Q j i = Q i j := congrFun (congrFun hsymm i) j
    rw [sq, this]
  have h0 : 0 ≤ Q i i := hsq ▸ Finset.sum_nonneg fun j _ => sq_nonneg _
  have h1 : Q i i ^ 2 ≤ Q i i :=
    (Finset.single_le_sum (f := fun j => Q i j ^ 2) (fun j _ => sq_nonneg _)
      (Finset.mem_univ i)).trans_eq hsq
  exact ⟨⟨h0, by nlinarith⟩, hsq⟩

end
