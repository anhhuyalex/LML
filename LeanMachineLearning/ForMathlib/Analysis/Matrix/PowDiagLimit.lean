/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Growth of the powers of a positive semidefinite matrix

If `r > 0` is the top eigenvalue of a positive semidefinite matrix `A`, and `x` is not orthogonal to
an eigenvector of `r`, then `(1 / m) log (xᵀ A ^ m x) → log r`.

## Main results

* `Matrix.PosSemidef.posSemidef_pow_smul_one_sub_pow`: `A ^ m ≤ r ^ m` if `A ≤ r`.
* `Matrix.PosSemidef.le_dotProduct_pow_mulVec`: the matching lower bound from one eigenvector.
* `Matrix.PosSemidef.tendsto_log_dotProduct_pow_mulVec_div`: the growth rate, with the diagonal
  case `Matrix.PosSemidef.tendsto_log_pow_apply_div`.
* `Matrix.posSemidef_fin_two`: a criterion for symmetric `2 × 2` matrices.
* `Matrix.tendsto_log_pow_fin_two_apply_div`: the growth rate with the eigenvalue written out.

## References

The statement is the classical power method, here without a spectral gap.
-/

public section

open Filter Matrix
open scoped Topology MatrixOrder

namespace Matrix.PosSemidef

variable {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℝ}

/-- `A ^ m ≤ r ^ m` in the Loewner order when `0 ≤ A ≤ r`. -/
theorem posSemidef_pow_smul_one_sub_pow (hA : A.PosSemidef) {r : ℝ}
    (hle : (r • 1 - A).PosSemidef) (m : ℕ) : (r ^ m • 1 - A ^ m).PosSemidef := by
  have hsa : IsSelfAdjoint A := hA.isHermitian
  have h : A ^ m ≤ algebraMap ℝ (Matrix n n ℝ) (r ^ m) := by
    have hAr : A ≤ algebraMap ℝ (Matrix n n ℝ) r := by
      rw [Algebra.algebraMap_eq_smul_one]
      exact le_iff.2 hle
    have hspec := (le_algebraMap_iff_spectrum_le hsa).1 hAr
    rw [← cfc_pow_id (R := ℝ) A m]
    exact cfc_le_algebraMap (fun x : ℝ ↦ x ^ m) (r ^ m) A fun x hx ↦
      pow_le_pow_left₀ (spectrum_nonneg_of_nonneg hA.nonneg hx) (hspec x hx) m
  simpa only [Algebra.algebraMap_eq_smul_one] using le_iff.1 h

/-- The quadratic form of `A ^ m` is at most `r ^ m` times the squared length when `0 ≤ A ≤ r`. -/
theorem dotProduct_pow_mulVec_le (hA : A.PosSemidef) {r : ℝ} (hle : (r • 1 - A).PosSemidef)
    (x : n → ℝ) (m : ℕ) : x ⬝ᵥ (A ^ m *ᵥ x) ≤ r ^ m * (x ⬝ᵥ x) := by
  have h := (hA.posSemidef_pow_smul_one_sub_pow hle m).dotProduct_mulVec_nonneg x
  rwa [star_trivial, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul,
    smul_eq_mul, sub_nonneg] at h

/-- One eigenvector of `A` gives a lower bound for the quadratic forms of its powers. -/
theorem le_dotProduct_pow_mulVec (hA : A.PosSemidef) {r : ℝ} {v : n → ℝ} (hv : A *ᵥ v = r • v)
    (hv0 : v ≠ 0) (x : n → ℝ) (m : ℕ) :
    (v ⬝ᵥ x) ^ 2 / (v ⬝ᵥ v) * r ^ m ≤ x ⬝ᵥ (A ^ m *ᵥ x) := by
  have hvv : v ⬝ᵥ v ≠ 0 := fun h ↦ hv0 (dotProduct_self_eq_zero.1 h)
  have hpow : A ^ m *ᵥ v = r ^ m • v := by
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ, ← mulVec_mulVec, hv, mulVec_smul, ih, smul_smul, ← pow_succ']
  have hsymm : v ᵥ* A ^ m = r ^ m • v := by
    rw [← mulVec_transpose, show (A ^ m)ᵀ = A ^ m from by
      simpa [conjTranspose_eq_transpose_of_trivial] using (hA.pow m).isHermitian.eq, hpow]
  set c : ℝ := (v ⬝ᵥ x) / (v ⬝ᵥ v) with hc
  set w : n → ℝ := x - c • v with hw
  have hvw : v ⬝ᵥ w = 0 := by
    rw [hw, dotProduct_sub, dotProduct_smul, smul_eq_mul, hc, div_mul_cancel₀ _ hvv, sub_self]
  have hdec : x = c • v + w := by rw [hw, add_sub_cancel]
  have hnn : 0 ≤ w ⬝ᵥ (A ^ m *ᵥ w) := by
    simpa using (hA.pow m).dotProduct_mulVec_nonneg w
  have hkey : x ⬝ᵥ (A ^ m *ᵥ x) = c ^ 2 * r ^ m * (v ⬝ᵥ v) + w ⬝ᵥ (A ^ m *ᵥ w) := by
    have h1 : v ⬝ᵥ (A ^ m *ᵥ w) = 0 := by
      rw [dotProduct_mulVec, hsymm, smul_dotProduct, hvw, smul_zero]
    have h2 : w ⬝ᵥ v = 0 := by rw [dotProduct_comm, hvw]
    conv_lhs => rw [hdec]
    simp only [mulVec_add, mulVec_smul, hpow, add_dotProduct, dotProduct_add, smul_dotProduct,
      dotProduct_smul, h1, h2, smul_eq_mul]
    ring
  have hcv : c ^ 2 * r ^ m * (v ⬝ᵥ v) = (v ⬝ᵥ x) ^ 2 / (v ⬝ᵥ v) * r ^ m := by
    rw [hc]
    field_simp
  rw [hkey, hcv]
  exact le_add_of_nonneg_right hnn

/-- **The quadratic forms of the powers grow at the rate of the top eigenvalue**, for every vector
that is not orthogonal to one of its eigenvectors. No spectral gap is needed. -/
theorem tendsto_log_dotProduct_pow_mulVec_div (hA : A.PosSemidef) {r : ℝ} (hr : 0 < r)
    (hle : (r • 1 - A).PosSemidef) {v x : n → ℝ} (hv : A *ᵥ v = r • v) (hx : v ⬝ᵥ x ≠ 0) :
    Tendsto (fun m : ℕ ↦ Real.log (x ⬝ᵥ (A ^ m *ᵥ x)) / m) atTop (𝓝 (Real.log r)) := by
  have hv0 : v ≠ 0 := fun h ↦ hx (by rw [h, zero_dotProduct])
  have hpos (y : n → ℝ) (hy : y ≠ 0) : 0 < y ⬝ᵥ y :=
    lt_of_le_of_ne (Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (y i))
      fun h ↦ hy (dotProduct_self_eq_zero.1 h.symm)
  have hx0 : x ≠ 0 := fun h ↦ hx (by rw [h, dotProduct_zero])
  set a : ℝ := (v ⬝ᵥ x) ^ 2 / (v ⬝ᵥ v)
  have ha0 : 0 < a := div_pos (by positivity) (hpos v hv0)
  have hlim (C : ℝ) : Tendsto (fun m : ℕ ↦ Real.log C / m + Real.log r) atTop (𝓝 (Real.log r)) := by
    simpa using (tendsto_const_div_atTop_nhds_zero_nat (Real.log C)).add_const (Real.log r)
  have hlog (C : ℝ) (hC : 0 < C) (m : ℕ) (hm : (0 : ℝ) < m) :
      Real.log (C * r ^ m) / m = Real.log C / m + Real.log r := by
    rw [Real.log_mul hC.ne' (pow_pos hr m).ne', Real.log_pow, add_div,
      mul_div_cancel_left₀ _ hm.ne']
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (hlim a) (hlim (x ⬝ᵥ x)) ?_ ?_ <;>
    filter_upwards [eventually_gt_atTop 0] with m hm
  all_goals
    have hm' : (0 : ℝ) < m := Nat.cast_pos.2 hm
    have hlow := hA.le_dotProduct_pow_mulVec hv hv0 x m
    have hxm : 0 < x ⬝ᵥ (A ^ m *ᵥ x) := (mul_pos ha0 (pow_pos hr m)).trans_le hlow
  · rw [← hlog a ha0 m hm']
    exact div_le_div_of_nonneg_right (Real.log_le_log (mul_pos ha0 (pow_pos hr m)) hlow) hm'.le
  · rw [← hlog _ (hpos x hx0) m hm', mul_comm (x ⬝ᵥ x)]
    exact div_le_div_of_nonneg_right
      (Real.log_le_log hxm (hA.dotProduct_pow_mulVec_le hle x m)) hm'.le

/-- **The diagonal entries of the powers grow at the rate of the top eigenvalue**, provided one of
its eigenvectors does not vanish there. -/
theorem tendsto_log_pow_apply_div (hA : A.PosSemidef) {r : ℝ} (hr : 0 < r)
    (hle : (r • 1 - A).PosSemidef) {v : n → ℝ} (hv : A *ᵥ v = r • v) {j : n} (hj : v j ≠ 0) :
    Tendsto (fun m : ℕ ↦ Real.log ((A ^ m) j j) / m) atTop (𝓝 (Real.log r)) := by
  have h := hA.tendsto_log_dotProduct_pow_mulVec_div hr hle hv (x := Pi.single j 1)
    (by rwa [dotProduct_single, mul_one])
  simpa only [mulVec_single_one, single_one_dotProduct, col_apply] using h

end Matrix.PosSemidef

namespace Matrix

/-- A symmetric `2 × 2` matrix with nonnegative diagonal and nonnegative determinant is positive
semidefinite. -/
theorem posSemidef_fin_two {a b c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) (h : b ^ 2 ≤ a * c) :
    (!![a, b; b, c]).PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x ↦ ?_
  · ext i j
    fin_cases i <;> fin_cases j <;> simp
  have hx : star x ⬝ᵥ (!![a, b; b, c] *ᵥ x) =
      a * x 0 ^ 2 + 2 * b * x 0 * x 1 + c * x 1 ^ 2 := by
    simp [dotProduct, mulVec, Fin.sum_univ_two]
    ring
  rw [hx]
  rcases ha.eq_or_lt with rfl | ha'
  · have hb : b = 0 := by
      have : b ^ 2 ≤ 0 := by simpa using h
      exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm this (sq_nonneg b))
    subst hb
    nlinarith [mul_nonneg hc (sq_nonneg (x 1))]
  · refine nonneg_of_mul_nonneg_right ?_ ha'
    nlinarith [sq_nonneg (a * x 0 + b * x 1), mul_nonneg (sub_nonneg.2 h) (sq_nonneg (x 1))]

/-- The top eigenvalue of a symmetric `2 × 2` matrix, with an eigenvector not vanishing in the first
corner. -/
private lemma top_eigenpair_fin_two {a b c : ℝ} (ha : 0 < a) (htop : b = 0 → c < a) :
    let r := (a + c + √((a - c) ^ 2 + 4 * b ^ 2)) / 2
    0 < r ∧ (r • 1 - !![a, b; b, c]).PosSemidef ∧
      !![a, b; b, c] *ᵥ ![r - c, b] = r • ![r - c, b] ∧ ![r - c, b] 0 ≠ 0 := by
  intro r
  set s := √((a - c) ^ 2 + 4 * b ^ 2) with hs
  have hs2 : s ^ 2 = (a - c) ^ 2 + 4 * b ^ 2 := Real.sq_sqrt (by positivity)
  have habs : |a - c| ≤ s := by
    rw [hs, ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (by positivity))
  obtain ⟨h1, h2⟩ := abs_le.1 habs
  have hr : r = (a + c + s) / 2 := rfl
  have hrc : 0 < r - c := by
    rcases eq_or_ne b 0 with hb | hb
    · have := htop hb
      linarith
    · have : |a - c| < s := by
        rw [hs, ← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_lt_sqrt (sq_nonneg _) (lt_add_of_pos_right _ (by positivity))
      have := (abs_lt.1 this).1
      linarith
  have hra : 0 ≤ r - a := by linarith
  have hchar : (r - a) * (r - c) = b ^ 2 := by
    rw [hr]
    linear_combination hs2 / 4
  have hle : (r • 1 - !![a, b; b, c]).PosSemidef := by
    have : r • 1 - !![a, b; b, c] = !![r - a, -b; -b, r - c] := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp
    rw [this]
    exact posSemidef_fin_two hra hrc.le (by rw [neg_sq, hchar])
  have hv : !![a, b; b, c] *ᵥ ![r - c, b] = r • ![r - c, b] := by
    ext i
    fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two]
    · linear_combination -hchar
    · ring
  exact ⟨by linarith, hle, hv, by simpa using hrc.ne'⟩

/-- The corner entry of the powers of such a matrix is positive. -/
theorem pow_fin_two_apply_pos {a b c : ℝ} (ha : 0 < a) (hc : 0 ≤ c) (h : b ^ 2 ≤ a * c)
    (htop : b = 0 → c < a) (m : ℕ) : 0 < (!![a, b; b, c] ^ m) 0 0 := by
  obtain ⟨hr, -, hv, hv0⟩ := top_eigenpair_fin_two ha htop
  have hv0' : ![(a + c + √((a - c) ^ 2 + 4 * b ^ 2)) / 2 - c, b] ≠ 0 :=
    fun h0 ↦ hv0 (congrFun h0 0)
  have h' := (posSemidef_fin_two ha.le hc h).le_dotProduct_pow_mulVec hv hv0' (Pi.single 0 1) m
  rw [dotProduct_single, mul_one, mulVec_single_one, single_one_dotProduct, col_apply] at h'
  refine lt_of_lt_of_le ?_ h'
  refine mul_pos (div_pos (sq_pos_of_ne_zero hv0) ?_) (pow_pos hr m)
  exact lt_of_le_of_ne (Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _)
    fun h0 ↦ hv0' (dotProduct_self_eq_zero.1 h0.symm)

/-- **The growth of the corner entry of the powers of a `2 × 2` positive semidefinite matrix.** The
only excluded case is that of a diagonal matrix whose top eigenvalue sits in the other corner. -/
theorem tendsto_log_pow_fin_two_apply_div {a b c : ℝ} (ha : 0 < a) (hc : 0 ≤ c)
    (h : b ^ 2 ≤ a * c) (htop : b = 0 → c < a) :
    Tendsto (fun m : ℕ ↦ Real.log ((!![a, b; b, c] ^ m) 0 0) / m) atTop
      (𝓝 (Real.log ((a + c + √((a - c) ^ 2 + 4 * b ^ 2)) / 2))) := by
  obtain ⟨hr, hle, hv, hv0⟩ := top_eigenpair_fin_two ha htop
  exact (posSemidef_fin_two ha.le hc h).tendsto_log_pow_apply_div hr hle hv hv0

end Matrix
