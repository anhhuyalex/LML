/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.LinearAlgebra.Matrix.ToeplitzWienerHopf
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import TauCeti.Analysis.Normed.Lp.Shift
public import Mathlib.RingTheory.PowerSeries.Basic
import LeanMachineLearning.ForMathlib.LinearAlgebra.Matrix.DetOneAdd

/-!
# The limit of the Toeplitz determinants is multiplicative in each factor

For power series `φ`, `ψ` with geometrically decaying coefficients and inverses, and constant
coefficient `1`, the Toeplitz determinants of `ψ(1/z) φ(z)` converge
(`PowerSeries.exists_tendsto_det_toeplitz_factorized`). Here the limit `E(φ, ψ)` is shown to be
multiplicative: `E(φ, ψ₁ ψ₂) = E(φ, ψ₁) E(φ, ψ₂)`.

On `ℓ¹(ℕ)` the lower and upper triangular Toeplitz matrices of a series are `∑ ψₙ Rⁿ` and
`∑ φₙ Sⁿ` for the right and left shifts `R`, `S`. The matrix `1 + K` of the finite Wiener–Hopf
identity is the group commutator `L(ψ⁻¹) U(φ) L(ψ) U(φ⁻¹)`.

## Main results

* `PowerSeries.tendsto_det_toeplitz_factorized_mul`: the limit is multiplicative.
* `PowerSeries.tendsto_det_toeplitz_factorized_pow`, `PowerSeries.det_toeplitz_factorized_comm`:
  powers, and the exchange of the factors.

## References

* H. Widom, *Asymptotic behavior of block Toeplitz matrices and determinants II*,
  Adv. Math. 21 (1976), 1–29.
* A. Böttcher, B. Silbermann, *Analysis of Toeplitz Operators*, 2nd ed., Springer (2006),
  Chapter 10.

## Provenance

The multiplicativity of this functional follows
`PhyslibExt/CondensedMatter/IsingModel/Onsager/StrongSzegoFredholm.lean` of the Atlas fork
https://github.com/ChironTheCentaur/atlas-lean at commit
`241a235c5b3ce5a9c3cf6b18248aa24dae28845d`, Copyright (c) Meta Platforms, Inc. and affiliates,
released under the Apache 2.0 license. The proof here represents the matrices as operators on
`ℓ¹(ℕ)`.
-/

public section

open Filter Finset Matrix
open scoped Topology ENNReal

namespace PowerSeries

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]

/-- The series `∑ φₙ xⁿ` of an operator `x`. -/
local notation "ev[" φ ", " x "]" => ∑' n : ℕ, coeff n φ • x ^ n

/-- The matrix entry `(i, j)` of an operator on `ℓ¹(ℕ)`. -/
local notation "M[" A "] " i:max j:max => (A (lp.single 1 j 1) : ℕ → 𝕜) i

section Eval

variable {A : Type*} [NormedRing A] [NormedAlgebra 𝕜 A] [NormOneClass A] {x : A}
  {φ ψ : PowerSeries 𝕜}

omit [CompleteSpace 𝕜] in
private lemma summable_norm_coeff_smul_pow (hx : ‖x‖ ≤ 1)
    (hφ : Summable fun n ↦ ‖coeff n φ‖) : Summable fun n ↦ ‖coeff n φ • x ^ n‖ := by
  refine hφ.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ ?_
  rw [norm_smul]
  exact mul_le_of_le_one_right (norm_nonneg _)
    ((norm_pow_le x n).trans (pow_le_one₀ (norm_nonneg _) hx))

omit [CompleteSpace 𝕜] in
/-- Evaluation of absolutely summable power series at a contraction is multiplicative. -/
private lemma tsum_coeff_smul_pow_mul [CompleteSpace A] (hx : ‖x‖ ≤ 1)
    (hφ : Summable fun n ↦ ‖coeff n φ‖) (hψ : Summable fun n ↦ ‖coeff n ψ‖) :
    ev[φ, x] * ev[ψ, x] = ev[φ * ψ, x] := by
  rw [tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm
    (summable_norm_coeff_smul_pow hx hφ) (summable_norm_coeff_smul_pow hx hψ)]
  refine tsum_congr fun n ↦ ?_
  rw [coeff_mul, sum_smul]
  refine sum_congr rfl fun p hp ↦ ?_
  rw [smul_mul_smul_comm, ← pow_add, mem_antidiagonal.1 hp]

omit [CompleteSpace 𝕜] [NormOneClass A] in
private lemma tsum_coeff_one_smul_pow : ev[(1 : PowerSeries 𝕜), x] = 1 := by
  rw [tsum_eq_single 0 fun n hn ↦ by rw [coeff_one, ite_eq_right hn, zero_smul]]
  simp

end Eval

/-- The lower triangular Toeplitz operator `∑ ψₙ Rⁿ` of a power series. -/
local notation "Lo[" ψ "]" => ev[ψ, lp.rightShift 𝕜 𝕜 1]

/-- The upper triangular Toeplitz operator `∑ φₙ Sⁿ` of a power series. -/
local notation "Up[" φ "]" => ev[φ, lp.leftShift 𝕜 𝕜 1]

variable {φ ψ : PowerSeries 𝕜}

omit [CompleteSpace 𝕜] in
private lemma norm_rightShift_le_one : ‖lp.rightShift 𝕜 𝕜 1‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦ by simp

omit [CompleteSpace 𝕜] in
private lemma norm_leftShift_le_one : ‖lp.leftShift 𝕜 𝕜 1‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦ by
    simpa using lp.norm_leftShift_apply_le 𝕜 𝕜 1 f

omit [CompleteSpace 𝕜] in
/-- The entries of a series of operators are the series of the entries. -/
private lemma hasSum_entry {f : ℕ → lp (fun _ : ℕ ↦ 𝕜) 1 →L[𝕜] lp (fun _ : ℕ ↦ 𝕜) 1}
    (hf : Summable f) (i j : ℕ) : HasSum (fun n ↦ M[f n] i j) (M[∑' n, f n] i j) :=
  (hf.hasSum.map ((lp.evalCLM 𝕜 (fun _ : ℕ ↦ 𝕜) 1 i).comp
    (ContinuousLinearMap.apply 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 1) (lp.single 1 j 1)))
    (ContinuousLinearMap.continuous _) :)

omit [CompleteSpace 𝕜] in
private lemma rightShift_pow_single (n j : ℕ) :
    (lp.rightShift 𝕜 𝕜 1 ^ n) (lp.single 1 j 1) = lp.single 1 (j + n) 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
      ih, lp.rightShift_single, add_assoc]

omit [CompleteSpace 𝕜] in
private lemma leftShift_pow_apply (n : ℕ) (f : lp (fun _ : ℕ ↦ 𝕜) 1) (i : ℕ) :
    (lp.leftShift 𝕜 𝕜 1 ^ n) f i = f (i + n) := by
  induction n generalizing f with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
      ih, lp.leftShift_apply, add_assoc]

private lemma entry_lower (hψ : Summable fun n ↦ ‖coeff n ψ‖) (i j : ℕ) :
    M[Lo[ψ]] i j = if j ≤ i then coeff (i - j) ψ else 0 := by
  have h := hasSum_entry (f := fun n ↦ coeff n ψ • lp.rightShift 𝕜 𝕜 1 ^ n)
    (summable_norm_coeff_smul_pow norm_rightShift_le_one hψ).of_norm i j
  have hn (n : ℕ) : M[coeff n ψ • lp.rightShift 𝕜 𝕜 1 ^ n] i j =
      if i = j + n then coeff n ψ else 0 := by
    rw [_root_.smul_apply, rightShift_pow_single, FunLike.coe_smul, Pi.smul_apply,
      lp.single_apply, Pi.single_apply]
    simp
  refine h.unique ?_
  simp_rw [hn]
  split_ifs with hji
  · refine (hasSum_ite_eq (i - j) (coeff (i - j) ψ)).congr_fun fun n ↦ ?_
    by_cases hn : n = i - j
    · rw [ite_eq_left hn, ite_eq_left (by omega), hn]
    · rw [ite_eq_right hn, ite_eq_right (by omega)]
  · convert hasSum_zero with n
    exact ite_eq_right (by omega)

private lemma entry_upper (hφ : Summable fun n ↦ ‖coeff n φ‖) (i j : ℕ) :
    M[Up[φ]] i j = if i ≤ j then coeff (j - i) φ else 0 := by
  have h := hasSum_entry (f := fun n ↦ coeff n φ • lp.leftShift 𝕜 𝕜 1 ^ n)
    (summable_norm_coeff_smul_pow norm_leftShift_le_one hφ).of_norm i j
  have hn (n : ℕ) : M[coeff n φ • lp.leftShift 𝕜 𝕜 1 ^ n] i j =
      if i + n = j then coeff n φ else 0 := by
    rw [_root_.smul_apply, FunLike.coe_smul, Pi.smul_apply, leftShift_pow_apply,
      lp.single_apply, Pi.single_apply]
    simp
  refine h.unique ?_
  simp_rw [hn]
  split_ifs with hij
  · refine (hasSum_ite_eq (j - i) (coeff (j - i) φ)).congr_fun fun n ↦ ?_
    by_cases hn : n = j - i
    · rw [ite_eq_left hn, ite_eq_left (by omega), hn]
    · rw [ite_eq_right hn, ite_eq_right (by omega)]
  · convert hasSum_zero with n
    exact ite_eq_right (by omega)

omit [CompleteSpace 𝕜] in
/-- The matrix of a product of operators is the product of the matrices. -/
private lemma hasSum_entry_mul (A B : lp (fun _ : ℕ ↦ 𝕜) 1 →L[𝕜] lp (fun _ : ℕ ↦ 𝕜) 1)
    (i j : ℕ) : HasSum (fun k ↦ M[A] i k * M[B] k j) (M[A * B] i j) := by
  have h := (lp.hasSum_single ENNReal.one_ne_top (B (lp.single 1 j 1))).map
    ((lp.evalCLM 𝕜 (fun _ : ℕ ↦ 𝕜) 1 i).comp A) (ContinuousLinearMap.continuous _)
  refine h.congr_fun fun k ↦ ?_
  have hs : lp.single 1 k (M[B] k j) = M[B] k j • lp.single (E := fun _ : ℕ ↦ 𝕜) 1 k 1 := by
    rw [← lp.single_smul, smul_eq_mul, mul_one]
  rw [Function.comp_apply, ContinuousLinearMap.comp_apply, hs, map_smul, map_smul, mul_comm]
  rfl

/-- The entries of `Up[φ] Lo[ψ] - Lo[ψ] Up[φ]` are those of the product of Hankel matrices. -/
private lemma entry_commutator (hφ : Summable fun n ↦ ‖coeff n φ‖)
    (hψ : Summable fun n ↦ ‖coeff n ψ‖) (i j : ℕ) :
    M[Up[φ] * Lo[ψ] - Lo[ψ] * Up[φ]] i j =
      ∑' r : ℕ, coeff (i + 1 + r) ψ * coeff (j + 1 + r) φ := by
  set g : ℕ → 𝕜 := fun t ↦ if j ≤ t + i then coeff t φ * coeff (t + i - j) ψ else 0 with hg
  have hUL : HasSum g (M[Up[φ] * Lo[ψ]] i j) := by
    have h := hasSum_entry_mul (Up[φ]) (Lo[ψ]) i j
    rw [← (add_left_injective i).hasSum_iff fun k hk ↦ ?_] at h
    · refine h.congr_fun fun t ↦ ?_
      rw [Function.comp_apply, entry_upper hφ, entry_lower hψ, ite_eq_left (Nat.le_add_left _ _),
        Nat.add_sub_cancel, mul_ite, mul_zero]
    · rw [entry_upper hφ, ite_eq_right fun h ↦ hk ⟨k - i, Nat.sub_add_cancel h⟩, zero_mul]
  have hLU : M[Lo[ψ] * Up[φ]] i j = ∑ t ∈ range (j + 1), g t := by
    have h : M[Lo[ψ] * Up[φ]] i j = ∑ k ∈ range (j + 1),
        if k ≤ i then coeff (i - k) ψ * coeff (j - k) φ else 0 := by
      rw [← (hasSum_entry_mul (Lo[ψ]) (Up[φ]) i j).tsum_eq,
        tsum_eq_sum (s := range (j + 1)) fun k hk ↦ ?_]
      · refine sum_congr rfl fun k hk ↦ ?_
        rw [entry_lower hψ, entry_upper hφ, ite_eq_left (Nat.lt_succ_iff.1 (mem_range.1 hk)),
          ite_mul, zero_mul]
      · rw [entry_upper hφ, ite_eq_right (by simpa using hk), mul_zero]
    rw [h, ← sum_range_reflect g]
    refine sum_congr rfl fun k hk ↦ ?_
    have hk' : k ≤ j := Nat.lt_succ_iff.1 (mem_range.1 hk)
    simp only [hg, Nat.add_sub_cancel]
    by_cases hki : k ≤ i
    · rw [ite_eq_left hki, ite_eq_left (by omega), mul_comm,
        show j - k + i - j = i - k by omega]
    · rw [ite_eq_right hki, ite_eq_right (by omega)]
  rw [_root_.sub_apply, FunLike.coe_sub, Pi.sub_apply, ← hUL.tsum_eq, hLU,
    ← hUL.summable.sum_add_tsum_nat_add (j + 1), add_sub_cancel_left]
  refine tsum_congr fun r ↦ ?_
  simp only [hg]
  rw [ite_eq_left (by omega), mul_comm, show r + (j + 1) + i - j = i + 1 + r by omega,
    show r + (j + 1) = j + 1 + r by omega]

/-- The kernel of the finite Wiener–Hopf identity is the matrix of
`Lo[ψ'] Up[φ] Lo[ψ] Up[φ'] - 1`. -/
private lemma entry_kernel {φ' ψ' : PowerSeries 𝕜} (hφφ' : φ * φ' = 1) (hψψ' : ψ * ψ' = 1)
    (hφ : Summable fun n ↦ ‖coeff n φ‖) (hφ' : Summable fun n ↦ ‖coeff n φ'‖)
    (hψ : Summable fun n ↦ ‖coeff n ψ‖) (hψ' : Summable fun n ↦ ‖coeff n ψ'‖) (i j : ℕ) :
    M[Lo[ψ'] * Up[φ] * Lo[ψ] * Up[φ'] - 1] i j =
      ∑' r : ℕ, (∑ p ∈ range (i + 1), coeff (i - p) ψ' * coeff (r + 1 + p) ψ) *
        ∑ q ∈ range (j + 1), coeff (j - q) φ' * coeff (r + 1 + q) φ := by
  have hfac : Lo[ψ'] * Up[φ] * Lo[ψ] * Up[φ'] - 1 =
      Lo[ψ'] * (Up[φ] * Lo[ψ] - Lo[ψ] * Up[φ]) * Up[φ'] := by
    have h1 : Lo[ψ'] * Lo[ψ] = 1 := by
      rw [tsum_coeff_smul_pow_mul norm_rightShift_le_one hψ' hψ, mul_comm ψ', hψψ',
        tsum_coeff_one_smul_pow]
    have h2 : Up[φ] * Up[φ'] = 1 := by
      rw [tsum_coeff_smul_pow_mul norm_leftShift_le_one hφ hφ', hφφ', tsum_coeff_one_smul_pow]
    rw [mul_sub, sub_mul, ← mul_assoc (Lo[ψ']) (Lo[ψ]), h1, one_mul, h2, ← mul_assoc]
  set C := Up[φ] * Lo[ψ] - Lo[ψ] * Up[φ] with hC
  have hL (q : ℕ) : M[Lo[ψ'] * C] i q = ∑ p ∈ range (i + 1), coeff (i - p) ψ' * M[C] p q := by
    rw [← (hasSum_entry_mul (Lo[ψ']) C i q).tsum_eq,
      tsum_eq_sum (s := range (i + 1)) fun k hk ↦ ?_]
    · exact sum_congr rfl fun p hp ↦ by
        rw [entry_lower hψ', ite_eq_left (Nat.lt_succ_iff.1 (mem_range.1 hp))]
    · rw [entry_lower hψ', ite_eq_right (by simpa using hk), zero_mul]
  have hR : M[Lo[ψ'] * C * Up[φ']] i j =
      ∑ q ∈ range (j + 1), M[Lo[ψ'] * C] i q * coeff (j - q) φ' := by
    rw [← (hasSum_entry_mul (Lo[ψ'] * C) (Up[φ']) i j).tsum_eq,
      tsum_eq_sum (s := range (j + 1)) fun k hk ↦ ?_]
    · exact sum_congr rfl fun q hq ↦ by
        rw [entry_upper hφ', ite_eq_left (Nat.lt_succ_iff.1 (mem_range.1 hq))]
    · rw [entry_upper hφ', ite_eq_right (by simpa using hk), mul_zero]
  have hH (p q : ℕ) : Summable fun r : ℕ ↦ coeff (p + 1 + r) ψ * coeff (q + 1 + r) φ :=
    .of_norm_bounded (g := fun r ↦ ‖coeff (p + 1 + r) ψ‖ * ∑' n, ‖coeff n φ‖)
      ((hψ.comp_injective (add_right_injective (p + 1))).mul_right _) fun r ↦
      (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left
        (hφ.le_tsum _ fun _ _ ↦ norm_nonneg _) (norm_nonneg _))
  have hs (p q : ℕ) := ((hH p q).mul_left (coeff (i - p) ψ')).mul_right (coeff (j - q) φ')
  rw [hfac, hR]
  simp_rw [hL, hC, entry_commutator hφ hψ, sum_mul, ← (hH _ _).tsum_mul_left,
    ← ((hH _ _).mul_left _).tsum_mul_right]
  simp_rw [← Summable.tsum_finsetSum fun p _ ↦ hs p _]
  rw [← Summable.tsum_finsetSum fun q _ ↦ summable_sum fun p _ ↦ hs p q]
  refine tsum_congr fun r ↦ ?_
  rw [sum_comm]
  refine sum_congr rfl fun p _ ↦ ?_
  rw [mul_sum]
  refine sum_congr rfl fun q _ ↦ ?_
  rw [show p + 1 + r = r + 1 + p by omega, show q + 1 + r = r + 1 + q by omega]
  ring

omit [CompleteSpace 𝕜] in
/-- A product of an `ℓ¹` matrix and a matrix with uniformly summable rows is `ℓ¹`. -/
private lemma summable_norm_entry_mul {A B : ℕ → ℕ → 𝕜} {C : ℕ → ℕ → 𝕜} {c : ℝ}
    (hC : ∀ i j, HasSum (fun k ↦ A i k * B k j) (C i j))
    (hA : Summable fun p : ℕ × ℕ ↦ ‖A p.1 p.2‖) (hB : ∀ k, Summable fun j ↦ ‖B k j‖)
    (hc : ∀ k, ∑' j, ‖B k j‖ ≤ c) : Summable fun p : ℕ × ℕ ↦ ‖C p.1 p.2‖ := by
  set f : (ℕ × ℕ) × ℕ → ℝ := fun q ↦ ‖A q.1.1 q.1.2‖ * ‖B q.1.2 q.2‖ with hf
  have hf0 : 0 ≤ f := fun _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hfs : Summable f := by
    refine (summable_prod_of_nonneg hf0).2 ⟨fun p ↦ by
      simp only [hf]
      exact (hB p.2).mul_left _, ?_⟩
    refine (hA.mul_right c).of_nonneg_of_le (fun p ↦ tsum_nonneg fun j ↦ hf0 (p, j)) fun p ↦ ?_
    simp only [hf, tsum_mul_left]
    exact mul_le_mul_of_nonneg_left (hc _) (norm_nonneg _)
  let e : (ℕ × ℕ) × ℕ ≃ (ℕ × ℕ) × ℕ :=
    { toFun := fun q ↦ ((q.1.1, q.2), q.1.2)
      invFun := fun q ↦ ((q.1.1, q.2), q.1.2)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hfe : Summable (f ∘ e) := e.summable_iff.2 hfs
  have h := (summable_prod_of_nonneg fun q ↦ hf0 (e q)).1 hfe
  refine h.2.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun p ↦ ?_
  rw [← (hC p.1 p.2).tsum_eq]
  exact tsum_of_norm_bounded (h.1 p).hasSum fun k ↦ norm_mul_le _ _

/-- The rows and the columns of a triangular Toeplitz operator are bounded by the `ℓ¹` norm of the
series. -/
private lemma summable_norm_entry_lower (hψ : Summable fun n ↦ ‖coeff n ψ‖) (k : ℕ) :
    (Summable fun j ↦ ‖M[Lo[ψ]] k j‖) ∧ (∑' j, ‖M[Lo[ψ]] k j‖) ≤ ∑' n, ‖coeff n ψ‖ ∧
      (Summable fun i ↦ ‖M[Lo[ψ]] i k‖) ∧ (∑' i, ‖M[Lo[ψ]] i k‖) ≤ ∑' n, ‖coeff n ψ‖ := by
  have hrow : (∑ j ∈ range (k + 1), ‖M[Lo[ψ]] k j‖) ≤ ∑' n, ‖coeff n ψ‖ := by
    rw [← sum_range_reflect]
    refine le_of_eq_of_le (sum_congr rfl fun j hj ↦ ?_)
      (hψ.sum_le_tsum (range (k + 1)) fun _ _ ↦ norm_nonneg _)
    have hj' : j ≤ k := Nat.lt_succ_iff.1 (mem_range.1 hj)
    rw [entry_lower hψ, ite_eq_left (by omega), show k - (k + 1 - 1 - j) = j by omega]
  have h0 (j : ℕ) (hj : j ∉ range (k + 1)) : ‖M[Lo[ψ]] k j‖ = 0 := by
    rw [entry_lower hψ, ite_eq_right (by simpa using hj), norm_zero]
  have hcol : HasSum (fun i ↦ ‖M[Lo[ψ]] i k‖) (∑' n, ‖coeff n ψ‖) := by
    rw [← (add_left_injective k).hasSum_iff fun i hi ↦ ?_]
    · refine hψ.hasSum.congr_fun fun n ↦ ?_
      rw [Function.comp_apply, entry_lower hψ, ite_eq_left (Nat.le_add_left _ _),
        Nat.add_sub_cancel]
    · rw [entry_lower hψ, ite_eq_right fun h ↦ hi ⟨i - k, Nat.sub_add_cancel h⟩, norm_zero]
  exact ⟨summable_of_ne_finset_zero h0, (tsum_eq_sum h0).trans_le hrow, hcol.summable,
    hcol.tsum_eq.le⟩

omit [CompleteSpace 𝕜] in
/-- Products of series with geometrically decaying coefficients decay geometrically. -/
private lemma exists_norm_coeff_mul_le {C ρ σ : ℝ} (hρ : 0 ≤ ρ) (hρσ : ρ < σ) :
    ∃ D, C ≤ D ∧ ∀ χ₁ χ₂ : PowerSeries 𝕜, (∀ n, ‖coeff n χ₁‖ ≤ C * ρ ^ n) →
      (∀ n, ‖coeff n χ₂‖ ≤ C * ρ ^ n) → ∀ n, ‖coeff n (χ₁ * χ₂)‖ ≤ D * σ ^ n := by
  have hσ : 0 < σ := hρ.trans_lt hρσ
  have hq : ‖ρ / σ‖ < 1 := by
    rw [Real.norm_of_nonneg (by positivity), div_lt_one hσ]
    exact hρσ
  have hs : Summable fun n : ℕ ↦ ((n : ℝ) + 1) * (ρ / σ) ^ n := by
    have h1 := summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) 1 hq
    simpa [add_mul] using h1.add (summable_geometric_of_norm_lt_one hq)
  set S := ∑' n : ℕ, ((n : ℝ) + 1) * (ρ / σ) ^ n
  refine ⟨max C (C ^ 2 * S), le_max_left _ _, fun χ₁ χ₂ h₁ h₂ n ↦ ?_⟩
  have hn : ((n : ℝ) + 1) * ρ ^ n ≤ S * σ ^ n := by
    have := hs.le_tsum n fun _ _ ↦ by positivity
    rwa [div_pow, ← mul_div_assoc, div_le_iff₀ (pow_pos hσ n)] at this
  rw [coeff_mul]
  refine (norm_sum_le _ _).trans ?_
  refine (sum_le_card_nsmul _ _ (C ^ 2 * ρ ^ n) fun p hp ↦ ?_).trans ?_
  · refine (norm_mul_le _ _).trans ((mul_le_mul (h₁ _) (h₂ _) (norm_nonneg _)
      ((norm_nonneg _).trans (h₁ _))).trans_eq ?_)
    rw [mul_mul_mul_comm, ← pow_add, mem_antidiagonal.1 hp, sq]
  · rw [Nat.card_antidiagonal, nsmul_eq_mul]
    push_cast
    calc ((n : ℝ) + 1) * (C ^ 2 * ρ ^ n) = C ^ 2 * (((n : ℝ) + 1) * ρ ^ n) := by ring
      _ ≤ C ^ 2 * (S * σ ^ n) := mul_le_mul_of_nonneg_left hn (sq_nonneg C)
      _ ≤ max C (C ^ 2 * S) * σ ^ n := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg hσ.le n)

/-- The Toeplitz matrix of the symbol `ψ(1/z) φ(z)`. -/
local notation "T[" φ ", " ψ ", " n "]" =>
  (Matrix.of fun i j : Fin (n + 1) ↦
    ∑' m : ℕ, coeff m (X ^ (i : ℕ) * ψ) * coeff m (X ^ (j : ℕ) * φ))

omit [CompleteSpace 𝕜] in
/-- If the determinants of `1 + K` on the initial segments tend to `e`, so do those on all finite
sets. -/
private lemma tendsto_det_finset_of_tendsto_det_fin [CompleteSpace 𝕜] {K : ℕ → ℕ → 𝕜} {e : 𝕜}
    (hK : Summable fun p : ℕ × ℕ ↦ ‖K p.1 p.2‖)
    (h : Tendsto (fun n ↦ (1 + Matrix.of fun i j : Fin (n + 1) ↦ K i j).det) atTop (𝓝 e)) :
    Tendsto (fun s : Finset ℕ ↦ (1 + Matrix.of fun i j : s ↦ K i j).det) atTop (𝓝 e) := by
  obtain ⟨L, hL⟩ := exists_tendsto_det_one_add K hK
  refine (tendsto_nhds_unique ?_ h) ▸ hL
  refine (hL.comp (tendsto_finset_range.comp (tendsto_add_atTop_nat 1))).congr fun n ↦ ?_
  rw [Function.comp_apply, Function.comp_apply, det_one_add_range]

/-- The commutator `a⁻¹ U a U⁻¹` for a product `a = a₁ b` is composed of the commutators of the
factors. -/
private lemma mul_commutator_sub_one {A : Type*} [Ring A] {a a' b b' u u' : A} (hbb' : b * b' = 1)
    (hb'b : b' * b = 1) (hu : u' * u = 1) :
    b' * a' * u * (a * b) * u' - 1 =
      b' * (a' * u * a * u' - 1) * b + (b' * u * b * u' - 1) +
        b' * (a' * u * a * u' - 1) * b * (b' * u * b * u' - 1) := by
  have h1 : 1 + b' * (a' * u * a * u' - 1) * b = b' * (a' * u * a * u') * b := by
    rw [mul_sub, sub_mul, mul_one, hb'b, add_sub_cancel]
  have h2 : (1 + b' * (a' * u * a * u' - 1) * b) * (1 + (b' * u * b * u' - 1)) =
      b' * a' * u * (a * b) * u' := by
    rw [h1, add_sub_cancel]
    simp only [mul_assoc]
    rw [← mul_assoc b b', hbb', one_mul, ← mul_assoc u' u, hu, one_mul]
  rw [← h2, mul_add, add_mul, add_mul, one_mul, one_mul, mul_one]
  abel

section Operator

variable {A B b b' : lp (fun _ : ℕ ↦ 𝕜) 1 →L[𝕜] lp (fun _ : ℕ ↦ 𝕜) 1} {a e : 𝕜}

/-- The determinant of `1 + A` is invariant under conjugation by `b`, for operators on `ℓ¹(ℕ)`
whose matrices have uniformly summable rows and columns. -/
private lemma tendsto_det_entry_conj {N : ℝ} (hbb' : b * b' = 1)
    (hr : ∀ k, Summable fun j ↦ ‖M[b] k j‖) (hrN : ∀ k, ∑' j, ‖M[b] k j‖ ≤ N)
    (hr' : ∀ k, Summable fun j ↦ ‖M[b'] k j‖) (hrN' : ∀ k, ∑' j, ‖M[b'] k j‖ ≤ N)
    (hc' : ∀ k, Summable fun i ↦ ‖M[b'] i k‖) (hcN' : ∀ k, ∑' i, ‖M[b'] i k‖ ≤ N) (hN : 0 ≤ N)
    (hA : Summable fun p : ℕ × ℕ ↦ ‖M[A] p.1 p.2‖)
    (ht : Tendsto (fun s : Finset ℕ ↦ (1 + Matrix.of fun i j : s ↦ M[A] i j).det) atTop (𝓝 e)) :
    (Summable fun p : ℕ × ℕ ↦ ‖M[b' * A * b] p.1 p.2‖) ∧
      Tendsto (fun s : Finset ℕ ↦ (1 + Matrix.of fun i j : s ↦ M[b' * A * b] i j).det) atTop
        (𝓝 e) := by
  have hX : Summable fun p : ℕ × ℕ ↦ ‖M[A * b] p.1 p.2‖ :=
    summable_norm_entry_mul (fun i j ↦ hasSum_entry_mul A b i j) hA hr hrN
  have hXY (i j : ℕ) : ∑' k, M[A * b] i k * M[b'] k j = M[A] i j := by
    rw [(hasSum_entry_mul _ _ i j).tsum_eq, mul_assoc, hbb', mul_one]
  have hYX (i j : ℕ) : ∑' k, M[b'] i k * M[A * b] k j = M[b' * A * b] i j := by
    rw [(hasSum_entry_mul _ _ i j).tsum_eq, ← mul_assoc]
  constructor
  · have hT : Summable fun p : ℕ × ℕ ↦ ‖M[A * b] p.2 p.1‖ := hX.prod_symm
    have h := summable_norm_entry_mul (A := fun j k ↦ M[A * b] k j)
      (B := fun k i ↦ M[b'] i k) (C := fun j i ↦ M[b' * A * b] i j) (c := N) (fun j i ↦ by
        have := hasSum_entry_mul b' (A * b) i j
        rw [← mul_assoc] at this
        exact this.congr_fun fun k ↦ mul_comm _ _) hT hc' hcN'
    exact h.prod_symm
  · have := tendsto_det_one_add_tsum_mul_comm (X := fun i k ↦ M[A * b] i k)
      (Y := fun k j ↦ M[b'] k j) (M := N) (L := e) hX hr' hrN' hc' hcN' hN
      (by simpa only [hXY] using ht)
    simpa only [hYX] using this

/-- `det ((1 + B) (1 + A)) = det (1 + B) det (1 + A)` for operators on `ℓ¹(ℕ)` with `ℓ¹`
matrices. -/
private lemma tendsto_det_entry_mul
    (hB : Summable fun p : ℕ × ℕ ↦ ‖M[B] p.1 p.2‖) (hA : Summable fun p : ℕ × ℕ ↦ ‖M[A] p.1 p.2‖)
    (hb : Tendsto (fun s : Finset ℕ ↦ (1 + Matrix.of fun i j : s ↦ M[B] i j).det) atTop (𝓝 a))
    (ha : Tendsto (fun s : Finset ℕ ↦ (1 + Matrix.of fun i j : s ↦ M[A] i j).det) atTop (𝓝 e)) :
    Tendsto (fun s : Finset ℕ ↦ (1 + Matrix.of fun i j : s ↦ M[B + A + B * A] i j).det) atTop
      (𝓝 (a * e)) := by
  refine (tendsto_det_one_add_mul (A := fun i j ↦ M[B] i j) (B := fun i j ↦ M[A] i j)
    hB hA hb ha).congr fun s ↦ ?_
  congr 2
  ext i j
  rw [Matrix.of_apply, Matrix.of_apply, (hasSum_entry_mul B A i j).tsum_eq]
  rfl

end Operator

/-- The finite Wiener–Hopf identity, with the kernel as the matrix of an operator on `ℓ¹(ℕ)`. -/
private lemma exists_kernel_operator {φ' ψ ψ' : PowerSeries 𝕜} {C ρ : ℝ} (hφφ' : φ * φ' = 1)
    (hψψ' : ψ * ψ' = 1) (hφ0 : coeff 0 φ = 1) (hψ0 : coeff 0 ψ = 1)
    (hφ : ∀ n, ‖coeff n φ‖ ≤ C * ρ ^ n) (hφ' : ∀ n, ‖coeff n φ'‖ ≤ C * ρ ^ n)
    (hψ : ∀ n, ‖coeff n ψ‖ ≤ C * ρ ^ n) (hψ' : ∀ n, ‖coeff n ψ'‖ ≤ C * ρ ^ n) (hρ : 0 ≤ ρ)
    (hρ1 : ρ < 1) :
    ∃ X : lp (fun _ : ℕ ↦ 𝕜) 1 →L[𝕜] lp (fun _ : ℕ ↦ 𝕜) 1,
      X = Lo[ψ'] * Up[φ] * Lo[ψ] * Up[φ'] - 1 ∧
      (Summable fun p : ℕ × ℕ ↦ ‖M[X] p.1 p.2‖) ∧
      ∀ n, (T[φ, ψ, n]).det = (1 + Matrix.of fun i j : Fin (n + 1) ↦ M[X] i j).det := by
  have hsum {χ : PowerSeries 𝕜} (h : ∀ n, ‖coeff n χ‖ ≤ C * ρ ^ n) :
      Summable fun n ↦ ‖coeff n χ‖ :=
    ((summable_geometric_of_lt_one hρ hρ1).mul_left C).of_nonneg_of_le (fun _ ↦ norm_nonneg _) h
  have hK (i j : ℕ) := (entry_kernel hφφ' hψψ' (hsum hφ) (hsum hφ') (hsum hψ) (hsum hψ') i j).symm
  refine ⟨_, rfl, (summable_norm_wienerHopf hφ hφ' hψ hψ' hρ hρ1).congr
    fun p ↦ congrArg _ (hK p.1 p.2), fun n ↦ ?_⟩
  rw [det_toeplitz_factorized hφφ' hψψ' hφ0 hψ0 hφ hψ hρ hρ1 n]
  exact congrArg (fun K : Fin (n + 1) → Fin (n + 1) → 𝕜 ↦ (1 + Matrix.of K).det)
    (funext₂ fun i j ↦ hK i j)

/-- The commutator of `ψ₁ ψ₂` is composed of those of `ψ₁`, conjugated by the lower triangular
operator `b` of `ψ₂`, and of `ψ₂`. -/
private lemma exists_cocycle {φ' ψ₁ ψ₁' ψ₂ ψ₂' : PowerSeries 𝕜} (hφφ' : φ * φ' = 1)
    (hψ₂ : ψ₂ * ψ₂' = 1) (hφ : Summable fun n ↦ ‖coeff n φ‖)
    (hφ' : Summable fun n ↦ ‖coeff n φ'‖) (h₁ : Summable fun n ↦ ‖coeff n ψ₁‖)
    (h₁' : Summable fun n ↦ ‖coeff n ψ₁'‖) (h₂ : Summable fun n ↦ ‖coeff n ψ₂‖)
    (h₂' : Summable fun n ↦ ‖coeff n ψ₂'‖)
    {X₁ X₂ X : lp (fun _ : ℕ ↦ 𝕜) 1 →L[𝕜] lp (fun _ : ℕ ↦ 𝕜) 1}
    (hX₁ : X₁ = Lo[ψ₁'] * Up[φ] * Lo[ψ₁] * Up[φ'] - 1)
    (hX₂ : X₂ = Lo[ψ₂'] * Up[φ] * Lo[ψ₂] * Up[φ'] - 1)
    (hX : X = Lo[ψ₁' * ψ₂'] * Up[φ] * Lo[ψ₁ * ψ₂] * Up[φ'] - 1) :
    ∃ (b b' : lp (fun _ : ℕ ↦ 𝕜) 1 →L[𝕜] lp (fun _ : ℕ ↦ 𝕜) 1) (N : ℝ), b * b' = 1 ∧
      (∀ k, (Summable fun j ↦ ‖M[b] k j‖) ∧ (∑' j, ‖M[b] k j‖) ≤ N) ∧
      (∀ k, (Summable fun j ↦ ‖M[b'] k j‖) ∧ (∑' j, ‖M[b'] k j‖) ≤ N ∧
        (Summable fun i ↦ ‖M[b'] i k‖) ∧ (∑' i, ‖M[b'] i k‖) ≤ N) ∧ 0 ≤ N ∧
      X = b' * X₁ * b + X₂ + b' * X₁ * b * X₂ := by
  have hr := norm_rightShift_le_one (𝕜 := 𝕜)
  have hbb' : Lo[ψ₂] * Lo[ψ₂'] = 1 := by
    rw [tsum_coeff_smul_pow_mul hr h₂ h₂', hψ₂, tsum_coeff_one_smul_pow]
  have hb'b : Lo[ψ₂'] * Lo[ψ₂] = 1 := by
    rw [tsum_coeff_smul_pow_mul hr h₂' h₂, mul_comm ψ₂', hψ₂, tsum_coeff_one_smul_pow]
  have hU : Up[φ'] * Up[φ] = 1 := by
    rw [tsum_coeff_smul_pow_mul norm_leftShift_le_one hφ' hφ, mul_comm φ', hφφ',
      tsum_coeff_one_smul_pow]
  have hψ' : Lo[ψ₁' * ψ₂'] = Lo[ψ₂'] * Lo[ψ₁'] := by
    rw [tsum_coeff_smul_pow_mul hr h₂' h₁', mul_comm ψ₂']
  have hψ : Lo[ψ₁ * ψ₂] = Lo[ψ₁] * Lo[ψ₂] := (tsum_coeff_smul_pow_mul hr h₁ h₂).symm
  refine ⟨_, _, max (∑' n, ‖coeff n ψ₂‖) (∑' n, ‖coeff n ψ₂'‖), hbb', fun k ↦ ?_, fun k ↦ ?_,
    le_max_of_le_left (tsum_nonneg fun _ ↦ norm_nonneg _), ?_⟩
  · have h := summable_norm_entry_lower h₂ k
    exact ⟨h.1, h.2.1.trans (le_max_left _ _)⟩
  · have h := summable_norm_entry_lower h₂' k
    exact ⟨h.1, h.2.1.trans (le_max_right _ _), h.2.2.1, h.2.2.2.trans (le_max_right _ _)⟩
  · rw [hX, hX₁, hX₂, hψ, hψ']
    exact mul_commutator_sub_one hbb' hb'b hU

/-- **The limit of the Toeplitz determinants is multiplicative**: if those of `ψ₁(1/z) φ(z)` tend
to `e₁` and those of `ψ₂(1/z) φ(z)` to `e₂`, then those of `(ψ₁ ψ₂)(1/z) φ(z)` tend to `e₁ e₂`.
By transposition the same holds in the other factor. -/
theorem tendsto_det_toeplitz_factorized_mul {φ' ψ₁ ψ₁' ψ₂ ψ₂' : PowerSeries 𝕜} {C ρ : ℝ}
    (hφφ' : φ * φ' = 1) (hψ₁ : ψ₁ * ψ₁' = 1) (hψ₂ : ψ₂ * ψ₂' = 1) (hφ0 : coeff 0 φ = 1)
    (h₁0 : coeff 0 ψ₁ = 1) (h₂0 : coeff 0 ψ₂ = 1) (hφ : ∀ n, ‖coeff n φ‖ ≤ C * ρ ^ n)
    (hφ' : ∀ n, ‖coeff n φ'‖ ≤ C * ρ ^ n) (h₁ : ∀ n, ‖coeff n ψ₁‖ ≤ C * ρ ^ n)
    (h₁' : ∀ n, ‖coeff n ψ₁'‖ ≤ C * ρ ^ n) (h₂ : ∀ n, ‖coeff n ψ₂‖ ≤ C * ρ ^ n)
    (h₂' : ∀ n, ‖coeff n ψ₂'‖ ≤ C * ρ ^ n) (hρ : 0 ≤ ρ) (hρ1 : ρ < 1) {e₁ e₂ : 𝕜}
    (ht₁ : Tendsto (fun n ↦ (T[φ, ψ₁, n]).det) atTop (𝓝 e₁))
    (ht₂ : Tendsto (fun n ↦ (T[φ, ψ₂, n]).det) atTop (𝓝 e₂)) :
    Tendsto (fun n ↦ (T[φ, ψ₁ * ψ₂, n]).det) atTop (𝓝 (e₁ * e₂)) := by
  have hC : 0 ≤ C := by simpa using (norm_nonneg _).trans (hφ 0)
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = (1 + ρ) / 2 := ⟨_, rfl⟩
  have hρσ : ρ < σ := by rw [hσ]; linarith
  have hσ1 : σ < 1 := by rw [hσ]; linarith
  have hσ0 : 0 ≤ σ := hρ.trans hρσ.le
  obtain ⟨D, hCD, hmul⟩ := exists_norm_coeff_mul_le (𝕜 := 𝕜) (C := C) hρ hρσ
  have hmono {χ : PowerSeries 𝕜} (h : ∀ n, ‖coeff n χ‖ ≤ C * ρ ^ n) (n : ℕ) :
      ‖coeff n χ‖ ≤ D * σ ^ n :=
    (h n).trans (mul_le_mul hCD (pow_le_pow_left₀ hρ hρσ.le n) (pow_nonneg hρ n) (hC.trans hCD))
  have hsum {χ : PowerSeries 𝕜} (h : ∀ n, ‖coeff n χ‖ ≤ D * σ ^ n) :
      Summable fun n ↦ ‖coeff n χ‖ :=
    ((summable_geometric_of_lt_one hσ0 hσ1).mul_left D).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) h
  have h12 := hmul ψ₁ ψ₂ h₁ h₂
  have h12' := hmul ψ₁' ψ₂' h₁' h₂'
  have h12inv : ψ₁ * ψ₂ * (ψ₁' * ψ₂') = 1 := by
    rw [mul_mul_mul_comm, hψ₁, hψ₂, one_mul]
  have h120 : coeff 0 (ψ₁ * ψ₂) = 1 := by
    rw [coeff_zero_eq_constantCoeff_apply, map_mul, ← coeff_zero_eq_constantCoeff_apply,
      ← coeff_zero_eq_constantCoeff_apply, h₁0, h₂0, one_mul]
  obtain ⟨X₁, hX₁, hs₁, hd₁⟩ := exists_kernel_operator hφφ' hψ₁ hφ0 h₁0 (hmono hφ) (hmono hφ')
    (hmono h₁) (hmono h₁') hσ0 hσ1
  obtain ⟨X₂, hX₂, hs₂, hd₂⟩ := exists_kernel_operator hφφ' hψ₂ hφ0 h₂0 (hmono hφ) (hmono hφ')
    (hmono h₂) (hmono h₂') hσ0 hσ1
  obtain ⟨X, hX, -, hd⟩ := exists_kernel_operator hφφ' h12inv hφ0 h120 (hmono hφ) (hmono hφ')
    h12 h12' hσ0 hσ1
  obtain ⟨b, b', N, hbb', hrow, hrow', hN, hcocycle⟩ := exists_cocycle hφφ' hψ₂
    (hsum (hmono hφ)) (hsum (hmono hφ')) (hsum (hmono h₁)) (hsum (hmono h₁')) (hsum (hmono h₂))
    (hsum (hmono h₂')) hX₁ hX₂ hX
  have hconj := tendsto_det_entry_conj (N := N) (e := e₁) hbb' (fun k ↦ (hrow k).1)
    (fun k ↦ (hrow k).2) (fun k ↦ (hrow' k).1) (fun k ↦ (hrow' k).2.1)
    (fun k ↦ (hrow' k).2.2.1) (fun k ↦ (hrow' k).2.2.2) hN hs₁
    (tendsto_det_finset_of_tendsto_det_fin (K := fun i j ↦ M[X₁] i j) hs₁
      (ht₁.congr hd₁))
  have hlim := tendsto_det_entry_mul hconj.1 hs₂ hconj.2
    (tendsto_det_finset_of_tendsto_det_fin (K := fun i j ↦ M[X₂] i j) hs₂
      (ht₂.congr hd₂))
  rw [← hcocycle] at hlim
  refine (hlim.comp (tendsto_finset_range.comp (tendsto_add_atTop_nat 1))).congr fun n ↦ ?_
  rw [Function.comp_apply, Function.comp_apply, hd]
  exact det_one_add_range (fun i j ↦ M[X] i j) (n + 1)

omit [CompleteSpace 𝕜] in
/-- Transposing the Toeplitz matrix exchanges the two factors of the symbol. -/
theorem det_toeplitz_factorized_comm (φ ψ : PowerSeries 𝕜) (n : ℕ) :
    (T[φ, ψ, n]).det = (T[ψ, φ, n]).det := by
  rw [← det_transpose]
  congr 1
  ext i j
  exact tsum_congr fun m ↦ mul_comm _ _

/-- **The limit of the Toeplitz determinants of a power**: if those of `ψ(1/z) φ(z)` tend to `e`,
those of `ψ(1/z)^k φ(z)` tend to `e ^ k`. -/
theorem tendsto_det_toeplitz_factorized_pow {φ' ψ ψ' : PowerSeries 𝕜} {C ρ : ℝ} {e : 𝕜} {k : ℕ}
    (hφφ' : φ * φ' = 1) (hψψ' : ψ * ψ' = 1) (hφ0 : coeff 0 φ = 1) (hψ0 : coeff 0 ψ = 1)
    (hφ : ∀ n, ‖coeff n φ‖ ≤ C * ρ ^ n) (hφ' : ∀ n, ‖coeff n φ'‖ ≤ C * ρ ^ n)
    (hψ : ∀ j ≤ k + 1, ∀ n, ‖coeff n (ψ ^ j)‖ ≤ C * ρ ^ n)
    (hψ' : ∀ j ≤ k + 1, ∀ n, ‖coeff n (ψ' ^ j)‖ ≤ C * ρ ^ n) (hρ : 0 ≤ ρ) (hρ1 : ρ < 1)
    (ht : Tendsto (fun n ↦ (T[φ, ψ, n]).det) atTop (𝓝 e)) :
    Tendsto (fun n ↦ (T[φ, ψ ^ (k + 1), n]).det) atTop (𝓝 (e ^ (k + 1))) := by
  have h1 : ∀ n, ‖coeff n ψ‖ ≤ C * ρ ^ n := by simpa using hψ 1 (by omega)
  have h1' : ∀ n, ‖coeff n ψ'‖ ≤ C * ρ ^ n := by simpa using hψ' 1 (by omega)
  have key : ∀ j ≤ k, Tendsto (fun n ↦ (T[φ, ψ ^ (j + 1), n]).det) atTop (𝓝 (e ^ (j + 1))) := by
    intro j hj
    induction j with
    | zero => simpa only [zero_add, pow_one] using ht
    | succ j ih =>
      have h := tendsto_det_toeplitz_factorized_mul (ψ₁ := ψ ^ (j + 1)) (ψ₁' := ψ' ^ (j + 1))
        (ψ₂ := ψ) (ψ₂' := ψ') hφφ' (by rw [← mul_pow, hψψ', one_pow]) hψψ' hφ0
        (by rw [coeff_zero_eq_constantCoeff_apply, map_pow,
          ← coeff_zero_eq_constantCoeff_apply, hψ0, one_pow]) hψ0 hφ hφ' (hψ _ (by omega))
        (hψ' _ (by omega)) h1 h1' hρ hρ1 (ih (by omega)) ht
      simpa only [← pow_succ] using h
  exact key k le_rfl

end PowerSeries
