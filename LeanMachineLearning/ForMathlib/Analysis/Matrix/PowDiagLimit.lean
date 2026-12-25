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
# Growth of the diagonal entries of powers of a positive semidefinite matrix

If `r > 0` is the top eigenvalue of a positive semidefinite matrix `A`, and an eigenvector of `r`
has a nonzero entry at `j`, then `(1 / m) log (A ^ m) j j → log r`.

## Main results

* `Matrix.PosSemidef.pow_apply_le`: `(A ^ m) j j ≤ r ^ m` if `A ≤ r`.
* `Matrix.PosSemidef.le_pow_apply`: the matching lower bound from one eigenvector.
* `Matrix.PosSemidef.tendsto_log_pow_apply_div`: the growth rate.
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

/-- The diagonal entries of `A ^ m` are at most `r ^ m` when `0 ≤ A ≤ r`. -/
theorem pow_apply_le (hA : A.PosSemidef) {r : ℝ} (hle : (r • 1 - A).PosSemidef) (j : n)
    (m : ℕ) : (A ^ m) j j ≤ r ^ m := by
  have hsa : IsSelfAdjoint A := hA.isHermitian
  have h : A ^ m ≤ algebraMap ℝ (Matrix n n ℝ) (r ^ m) := by
    have hAr : A ≤ algebraMap ℝ (Matrix n n ℝ) r := by
      rw [Algebra.algebraMap_eq_smul_one]
      exact le_iff.2 hle
    have hspec := (le_algebraMap_iff_spectrum_le hsa).1 hAr
    rw [← cfc_pow_id (R := ℝ) A m]
    exact cfc_le_algebraMap (fun x : ℝ ↦ x ^ m) (r ^ m) A fun x hx ↦
      pow_le_pow_left₀ (spectrum_nonneg_of_nonneg hA.nonneg hx) (hspec x hx) m
  have := (le_iff.1 h).diag_nonneg (i := j)
  rwa [Matrix.sub_apply, Algebra.algebraMap_eq_smul_one, Matrix.smul_apply, one_apply_eq,
    smul_eq_mul, mul_one, sub_nonneg] at this

/-- One eigenvector of `A` gives a lower bound for the diagonal entries of its powers. -/
theorem le_pow_apply (hA : A.PosSemidef) {r : ℝ} {v : n → ℝ} (hv : A *ᵥ v = r • v)
    (hv0 : v ≠ 0) (j : n) (m : ℕ) : v j ^ 2 / (v ⬝ᵥ v) * r ^ m ≤ (A ^ m) j j := by
  have hvv : v ⬝ᵥ v ≠ 0 := fun h ↦ hv0 (dotProduct_self_eq_zero.1 h)
  have hpow : A ^ m *ᵥ v = r ^ m • v := by
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ, ← mulVec_mulVec, hv, mulVec_smul, ih, smul_smul, ← pow_succ']
  have hsymm : v ᵥ* A ^ m = r ^ m • v := by
    rw [← mulVec_transpose, show (A ^ m)ᵀ = A ^ m from by
      simpa [conjTranspose_eq_transpose_of_trivial] using (hA.pow m).isHermitian.eq, hpow]
  set c : ℝ := v j / (v ⬝ᵥ v) with hc
  set w : n → ℝ := Pi.single j 1 - c • v with hw
  have hvw : v ⬝ᵥ w = 0 := by
    rw [hw, dotProduct_sub, dotProduct_single, mul_one, dotProduct_smul, smul_eq_mul, hc,
      div_mul_cancel₀ _ hvv, sub_self]
  have hdec : (Pi.single j 1 : n → ℝ) = c • v + w := by rw [hw, add_sub_cancel]
  have hnn : 0 ≤ w ⬝ᵥ (A ^ m *ᵥ w) := by
    simpa using (hA.pow m).dotProduct_mulVec_nonneg w
  have hkey : (A ^ m) j j = c ^ 2 * r ^ m * (v ⬝ᵥ v) + w ⬝ᵥ (A ^ m *ᵥ w) := by
    have hjj : (A ^ m) j j = (Pi.single j 1 : n → ℝ) ⬝ᵥ (A ^ m *ᵥ Pi.single j 1) := by
      rw [single_one_dotProduct, mulVec_single_one, col_apply]
    have h1 : v ⬝ᵥ (A ^ m *ᵥ w) = 0 := by
      rw [dotProduct_mulVec, hsymm, smul_dotProduct, hvw, smul_zero]
    have h2 : w ⬝ᵥ v = 0 := by rw [dotProduct_comm, hvw]
    rw [hjj, hdec]
    simp only [mulVec_add, mulVec_smul, hpow, add_dotProduct, dotProduct_add, smul_dotProduct,
      dotProduct_smul, h1, h2, smul_eq_mul]
    ring
  have hcv : c ^ 2 * r ^ m * (v ⬝ᵥ v) = v j ^ 2 / (v ⬝ᵥ v) * r ^ m := by
    rw [hc]
    field_simp
  rw [hkey, hcv]
  exact le_add_of_nonneg_right hnn

/-- **The diagonal entries of the powers grow at the rate of the top eigenvalue**, provided one of
its eigenvectors does not vanish there. No spectral gap is needed. -/
theorem tendsto_log_pow_apply_div (hA : A.PosSemidef) {r : ℝ} (hr : 0 < r)
    (hle : (r • 1 - A).PosSemidef) {v : n → ℝ} (hv : A *ᵥ v = r • v) {j : n} (hj : v j ≠ 0) :
    Tendsto (fun m : ℕ ↦ Real.log ((A ^ m) j j) / m) atTop (𝓝 (Real.log r)) := by
  have hv0 : v ≠ 0 := fun h ↦ hj (by rw [h, Pi.zero_apply])
  have hvv : 0 < v ⬝ᵥ v := lt_of_le_of_ne (Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (v i))
    fun h ↦ hv0 (dotProduct_self_eq_zero.1 h.symm)
  set a : ℝ := v j ^ 2 / (v ⬝ᵥ v) with ha
  have ha0 : 0 < a := div_pos (by positivity) hvv
  have hlim : Tendsto (fun m : ℕ ↦ Real.log a / m + Real.log r) atTop (𝓝 (Real.log r)) := by
    simpa using (tendsto_const_div_atTop_nhds_zero_nat (Real.log a)).add_const (Real.log r)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim tendsto_const_nhds ?_ ?_ <;>
    filter_upwards [eventually_gt_atTop 0] with m hm
  all_goals
    have hm' : (0 : ℝ) < m := Nat.cast_pos.2 hm
    have hlow := hA.le_pow_apply hv hv0 j m
    have hpos : 0 < (A ^ m) j j := (mul_pos ha0 (pow_pos hr m)).trans_le hlow
  · have := Real.log_le_log (mul_pos ha0 (pow_pos hr m)) hlow
    rw [Real.log_mul ha0.ne' (pow_pos hr m).ne', Real.log_pow] at this
    rw [le_div_iff₀ hm', add_mul, div_mul_cancel₀ _ hm'.ne', mul_comm (Real.log r)]
    exact this
  · have := Real.log_le_log hpos (hA.pow_apply_le hle j m)
    rw [Real.log_pow] at this
    rwa [div_le_iff₀ hm', mul_comm]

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
  refine lt_of_lt_of_le ?_
    ((posSemidef_fin_two ha.le hc h).le_pow_apply hv hv0' 0 m)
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
