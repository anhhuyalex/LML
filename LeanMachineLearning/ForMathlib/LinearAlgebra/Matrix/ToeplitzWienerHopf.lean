/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.LinearAlgebra.Matrix.DetOneAdd
public import Mathlib.Analysis.Normed.Ring.Lemmas
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.RingTheory.PowerSeries.Basic
public import TauCeti.RingTheory.PowerSeries.Matrix.Toeplitz

/-!
# Toeplitz determinants of a factorized symbol

For power series `φ`, `ψ` let the symbol be `a(z) = ψ(1/z) φ(z)`, with Fourier coefficients
`a_{i-j} = ∑ₘ ψ_{m-i} φ_{m-j}`. If `φ` and `ψ` have inverses, constant coefficient `1`, and all
four sequences of coefficients decay geometrically, then the Toeplitz determinant of `a` of
order `n + 1` is the determinant of `1 + K` restricted to `{0, …, n}`, for one summable infinite
matrix
`K`. Hence these determinants converge.

## Main results

* `PowerSeries.det_coeffToeplitzRingHom`: the determinant of a triangular Toeplitz matrix.
* `PowerSeries.det_toeplitz_factorized`: the finite Wiener–Hopf identity.
* `PowerSeries.exists_tendsto_det_toeplitz_factorized`: the determinants converge.

The triangular Toeplitz matrices and their multiplication are `TauCeti.coeffToeplitzRingHom`.

## References

* A. Böttcher, B. Silbermann, *Analysis of Toeplitz Operators*, 2nd ed., Springer (2006).
* H. Widom, *Asymptotic behavior of block Toeplitz matrices and determinants II*,
  Adv. Math. 21 (1976), 1–29.

## Provenance

Adapted from `PhyslibExt/CondensedMatter/IsingModel/Onsager/StrongSzegoKreinAlgebra.lean` of the
Atlas fork https://github.com/ChironTheCentaur/atlas-lean at commit
`241a235c5b3ce5a9c3cf6b18248aa24dae28845d`, Copyright (c) Meta Platforms, Inc. and affiliates,
released under the Apache 2.0 license. The sequences are restated as power series and the
coefficients generalized from `ℂ` to normed commutative rings.
-/

public section

open Filter Finset Matrix
open scoped Topology

namespace PowerSeries

variable {R : Type*}

/-- The determinant of the triangular Toeplitz matrix of `φ` of order `n + 1` is `φ₀ ^ (n + 1)`. -/
theorem det_coeffToeplitzRingHom [CommRing R] (n : ℕ) (φ : PowerSeries R) :
    (TauCeti.coeffToeplitzRingHom R n φ).det = coeff 0 φ ^ (n + 1) := by
  rw [TauCeti.coeffToeplitzRingHom_apply, det_of_isLowerTriangular]
  · simp
  · intro i j hij
    rw [TauCeti.coeffToeplitz_apply, ite_eq_right (not_le.2 (show i < j from hij))]

/-- The column of the factorized kernel: `∑_{p ≤ i} ψ'_{i-p} ψ_{r+1+p}`. -/
local notation "α[" ψ ", " ψ' "]" i:max r:max =>
  ∑ p ∈ range (i + 1), coeff (i - p) ψ' * coeff (r + 1 + p) ψ

/-- The kernel `K` of the finite Wiener–Hopf identity. -/
local notation "K[" φ ", " φ' ", " ψ ", " ψ' "]" =>
  fun i j : ℕ ↦ ∑' r : ℕ, α[ψ, ψ'] i r * α[φ, φ'] j r

/-- The Toeplitz matrix of the symbol `ψ(1/z) φ(z)`. -/
local notation "A[" φ ", " ψ ", " n "]" =>
  (Matrix.of fun i j : Fin (n + 1) ↦
    ∑' m : ℕ, coeff m (X ^ (i : ℕ) * ψ) * coeff m (X ^ (j : ℕ) * φ))

variable [NormedCommRing R] {φ φ' ψ ψ' : PowerSeries R} {C ρ : ℝ}

private lemma norm_alpha_le (h : ∀ n, ‖coeff n ψ‖ ≤ C * ρ ^ n)
    (h' : ∀ n, ‖coeff n ψ'‖ ≤ C * ρ ^ n) (i r : ℕ) :
    ‖α[ψ, ψ'] i r‖ ≤ (i + 1) * C ^ 2 * ρ ^ (i + r + 1) := by
  refine (norm_sum_le _ _).trans ?_
  refine (sum_le_card_nsmul _ _ (C ^ 2 * ρ ^ (i + r + 1)) fun p hp ↦ ?_).trans_eq ?_
  · have hp' : p ≤ i := by
      rw [mem_range] at hp
      omega
    refine (norm_mul_le _ _).trans ((mul_le_mul (h' _) (h _) (norm_nonneg _)
      ((norm_nonneg _).trans (h' _))).trans_eq ?_)
    rw [mul_mul_mul_comm, ← pow_add, sq]
    congr 2
    omega
  · rw [card_range, nsmul_eq_mul]
    push_cast
    ring

/-- **The kernel of the finite Wiener–Hopf identity is absolutely summable.** -/
theorem summable_norm_wienerHopf (hφ : ∀ n, ‖coeff n φ‖ ≤ C * ρ ^ n)
    (hφ' : ∀ n, ‖coeff n φ'‖ ≤ C * ρ ^ n) (hψ : ∀ n, ‖coeff n ψ‖ ≤ C * ρ ^ n)
    (hψ' : ∀ n, ‖coeff n ψ'‖ ≤ C * ρ ^ n) (hρ : 0 ≤ ρ) (hρ1 : ρ < 1) :
    Summable fun p : ℕ × ℕ ↦ ‖K[φ, φ', ψ, ψ'] p.1 p.2‖ := by
  have hρ2 : ρ ^ 2 < 1 := pow_lt_one₀ hρ hρ1 two_ne_zero
  have hs : Summable fun n : ℕ ↦ ((n : ℝ) + 1) * ρ ^ n := by
    have h1 := summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) 1 (r := ρ)
      (by rwa [Real.norm_of_nonneg hρ])
    simpa [add_mul] using h1.add (summable_geometric_of_lt_one hρ hρ1)
  have hbound (i j : ℕ) : ‖K[φ, φ', ψ, ψ'] i j‖ ≤
      ((i + 1) * ρ ^ i) * ((j + 1) * ρ ^ j) * (C ^ 4 * ρ ^ 2 * (1 - ρ ^ 2)⁻¹) := by
    have hg := (hasSum_geometric_of_lt_one (sq_nonneg ρ) hρ2).mul_left
      ((i + 1) * C ^ 2 * ρ ^ (i + 1) * ((j + 1) * C ^ 2 * ρ ^ (j + 1)))
    refine (tsum_of_norm_bounded hg fun r ↦ ?_).trans_eq (by ring)
    have h1 := norm_alpha_le hψ hψ' i r
    refine (norm_mul_le _ _).trans ((mul_le_mul h1 (norm_alpha_le hφ hφ' j r)
      (norm_nonneg _) ((norm_nonneg _).trans h1)).trans_eq ?_)
    rw [← pow_mul]
    ring
  exact ((hs.mul_of_nonneg hs (fun _ ↦ by positivity) fun _ ↦ by positivity).mul_right _
    ).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun p ↦ hbound p.1 p.2

variable [CompleteSpace R]

private lemma summable_coeff_mul (hφ : ∀ n, ‖coeff n φ‖ ≤ C * ρ ^ n)
    (hψ : ∀ n, ‖coeff n ψ‖ ≤ C * ρ ^ n) (hρ : 0 ≤ ρ) (hρ1 : ρ < 1) (s t : ℕ) :
    Summable fun r : ℕ ↦ coeff (r + s) ψ * coeff (r + t) φ := by
  refine .of_norm_bounded (g := fun r : ℕ ↦ C ^ 2 * ρ ^ (s + t) * (ρ ^ 2) ^ r)
    ((summable_geometric_of_lt_one (sq_nonneg ρ) (pow_lt_one₀ hρ hρ1 two_ne_zero)).mul_left _)
    fun r ↦ (norm_mul_le _ _).trans ?_
  refine (mul_le_mul (hψ _) (hφ _) (norm_nonneg _) ((norm_nonneg _).trans (hψ _))).trans_eq ?_
  ring

/-- The tail `X_{ij} = ∑ᵣ ψ_{N+r-i} φ_{N+r-j}` of the product of the two factors, conjugated by
their inverses, is the reflected kernel. -/
private lemma toeplitz_conj_tail (hφ : ∀ n, ‖coeff n φ‖ ≤ C * ρ ^ n)
    (hψ : ∀ n, ‖coeff n ψ‖ ≤ C * ρ ^ n) (hρ : 0 ≤ ρ) (hρ1 : ρ < 1) (n : ℕ) (i j : Fin (n + 1)) :
    (((TauCeti.coeffToeplitzRingHom R n ψ')ᵀ *
      (Matrix.of fun p q : Fin (n + 1) ↦
        ∑' r : ℕ, coeff (r + (n + 1 - p)) ψ * coeff (r + (n + 1 - q)) φ) *
      TauCeti.coeffToeplitzRingHom R n φ') : Matrix (Fin (n + 1)) (Fin (n + 1)) R) i j =
      K[φ, φ', ψ, ψ'] (Fin.rev i) (Fin.rev j) := by
  have key (χ χ' : PowerSeries R) (i : Fin (n + 1)) (r : ℕ) :
      ∑ p : Fin (n + 1), (if i ≤ p then coeff ((p : ℕ) - i) χ' else 0) *
        coeff (r + (n + 1 - p)) χ = α[χ, χ'] (Fin.rev i : ℕ) r := by
    have hi := i.isLt
    rw [← Equiv.sum_comp Fin.revPerm]
    simp only [Fin.revPerm_apply, Fin.le_iff_val_le_val, Fin.val_rev, ite_mul, zero_mul]
    rw [Fin.sum_univ_eq_sum_range fun p ↦ if (i : ℕ) ≤ n + 1 - (p + 1) then
      coeff (n + 1 - (p + 1) - i) χ' * coeff (r + ((n + 1) - (n + 1 - (p + 1)))) χ else 0,
      ← sum_filter]
    refine sum_congr ?_ fun p hp ↦ ?_
    · ext p
      simp only [mem_filter, mem_range]
      omega
    · rw [mem_range] at hp
      rw [show n + 1 - (p + 1) - i = (n + 1) - (i + 1) - p by omega,
        show r + ((n + 1) - (n + 1 - (p + 1))) = r + 1 + p by omega]
  have hs (p q : Fin (n + 1)) := summable_coeff_mul hφ hψ hρ hρ1 (n + 1 - q) (n + 1 - p)
  have hs' (p q : Fin (n + 1)) := ((hs q p).mul_left
    (if i ≤ p then coeff ((p : ℕ) - i) ψ' else 0)).mul_right
    (if j ≤ q then coeff ((q : ℕ) - j) φ' else 0)
  rw [Matrix.mul_apply]
  simp_rw [Matrix.mul_apply]
  simp only [Matrix.transpose_apply, Matrix.of_apply, TauCeti.coeffToeplitzRingHom_apply,
    TauCeti.coeffToeplitz_apply, sum_mul]
  rw [sum_comm, ← sum_product']
  simp_rw [← fun p q a ↦ (hs p q).tsum_mul_left a]
  simp_rw [← fun p q a b ↦ ((hs p q).mul_left a).tsum_mul_right b]
  rw [← Summable.tsum_finsetSum fun x _ ↦ hs' x.1 x.2]
  refine tsum_congr fun r ↦ ?_
  rw [← sum_mul, ← key ψ ψ' i r, ← key φ φ' j r, sum_mul_sum, ← sum_product']
  exact sum_congr rfl fun x _ ↦ by ring

/-- The Toeplitz matrix of the symbol is the product of its triangular factors plus a tail. -/
private lemma toeplitz_factorized_eq_add (hφ : ∀ n, ‖coeff n φ‖ ≤ C * ρ ^ n)
    (hψ : ∀ n, ‖coeff n ψ‖ ≤ C * ρ ^ n) (hρ : 0 ≤ ρ) (hρ1 : ρ < 1) (n : ℕ) :
    A[φ, ψ, n] =
      (TauCeti.coeffToeplitzRingHom R n ψ)ᵀ * TauCeti.coeffToeplitzRingHom R n φ +
      Matrix.of fun p q : Fin (n + 1) ↦
        ∑' r : ℕ, coeff (r + (n + 1 - p)) ψ * coeff (r + (n + 1 - q)) φ := by
  ext i j
  have htail (r : ℕ) :
      coeff (r + (n + 1)) (X ^ (i : ℕ) * ψ) * coeff (r + (n + 1)) (X ^ (j : ℕ) * φ) =
        coeff (r + (n + 1 - i)) ψ * coeff (r + (n + 1 - j)) φ := by
    rw [coeff_X_pow_mul', coeff_X_pow_mul', ite_eq_left (by omega), ite_eq_left (by omega),
      Nat.add_sub_assoc i.isLt.le, Nat.add_sub_assoc j.isLt.le]
  have hs : Summable fun m : ℕ ↦
      coeff m (X ^ (i : ℕ) * ψ) * coeff m (X ^ (j : ℕ) * φ) := by
    rw [← summable_nat_add_iff (n + 1)]
    exact (summable_coeff_mul hφ hψ hρ hρ1 _ _).congr fun r ↦ (htail r).symm
  have hT (χ : PowerSeries R) (p i : Fin (n + 1)) :
      TauCeti.coeffToeplitzRingHom R n χ p i = coeff p (X ^ (i : ℕ) * χ) := by
    rw [TauCeti.coeffToeplitzRingHom_apply, TauCeti.coeffToeplitz_apply, coeff_X_pow_mul']
    rfl
  simp only [Matrix.of_apply, Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, hT]
  rw [← hs.sum_add_tsum_nat_add (n + 1), ← Fin.sum_univ_eq_sum_range]
  exact congrArg (_ + ·) (tsum_congr htail)

/-- **The finite Wiener–Hopf identity**: the Toeplitz determinant of `ψ(1/z) φ(z)` of order
`n + 1` is `det (1 + K)` on `{0, …, n}`. -/
theorem det_toeplitz_factorized (hφφ' : φ * φ' = 1) (hψψ' : ψ * ψ' = 1) (hφ0 : coeff 0 φ = 1)
    (hψ0 : coeff 0 ψ = 1) (hφ : ∀ n, ‖coeff n φ‖ ≤ C * ρ ^ n)
    (hψ : ∀ n, ‖coeff n ψ‖ ≤ C * ρ ^ n) (hρ : 0 ≤ ρ) (hρ1 : ρ < 1) (n : ℕ) :
    (A[φ, ψ, n]).det = (1 + Matrix.of fun i j : Fin (n + 1) ↦ K[φ, φ', ψ, ψ'] i j).det := by
  set L := TauCeti.coeffToeplitzRingHom R n φ with hL
  set L' := TauCeti.coeffToeplitzRingHom R n φ' with hL'
  set U := (TauCeti.coeffToeplitzRingHom R n ψ)ᵀ with hU
  set U' := (TauCeti.coeffToeplitzRingHom R n ψ')ᵀ with hU'
  set Z := Matrix.of fun p q : Fin (n + 1) ↦
    ∑' r : ℕ, coeff (r + (n + 1 - p)) ψ * coeff (r + (n + 1 - q)) φ
  have hUU' : U * U' = 1 := by
    rw [hU, hU', ← transpose_mul, ← map_mul, mul_comm ψ', hψψ', map_one, transpose_one]
  have hL'L : L' * L = 1 := by rw [hL, hL', ← map_mul, mul_comm φ', hφφ', map_one]
  have hfac : U * L + Z = U * (1 + U' * Z * L') * L := by
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      hUU', Matrix.one_mul, Matrix.mul_assoc Z, hL'L, Matrix.mul_one]
  have hdL : L.det = 1 := by rw [hL, det_coeffToeplitzRingHom, hφ0, one_pow]
  have hdU : U.det = 1 := by rw [hU, det_transpose, det_coeffToeplitzRingHom, hψ0, one_pow]
  have hrev : 1 + U' * Z * L' = (1 + Matrix.of fun i j : Fin (n + 1) ↦ K[φ, φ', ψ, ψ'] i j
      ).submatrix Fin.revPerm Fin.revPerm := by
    ext i j
    have h1 : (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) R) i j =
        (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) R) i.rev j.rev := by
      simp only [Matrix.one_apply, Fin.rev_inj]
    exact congrArg₂ (· + ·) h1 (toeplitz_conj_tail hφ hψ hρ hρ1 n i j)
  rw [toeplitz_factorized_eq_add hφ hψ hρ hρ1, hfac, det_mul, det_mul, hdU, hdL, one_mul,
    mul_one, hrev, det_submatrix_equiv_self]

/-- **The Toeplitz determinants of a factorized symbol converge.** -/
theorem exists_tendsto_det_toeplitz_factorized [NormOneClass R] (hφφ' : φ * φ' = 1)
    (hψψ' : ψ * ψ' = 1) (hφ0 : coeff 0 φ = 1)
    (hψ0 : coeff 0 ψ = 1) (hφ : ∀ n, ‖coeff n φ‖ ≤ C * ρ ^ n)
    (hφ' : ∀ n, ‖coeff n φ'‖ ≤ C * ρ ^ n) (hψ : ∀ n, ‖coeff n ψ‖ ≤ C * ρ ^ n)
    (hψ' : ∀ n, ‖coeff n ψ'‖ ≤ C * ρ ^ n) (hρ : 0 ≤ ρ) (hρ1 : ρ < 1) :
    ∃ l, Tendsto (fun n : ℕ ↦ (A[φ, ψ, n]).det) atTop (𝓝 l) := by
  obtain ⟨l, hl⟩ := exists_tendsto_det_one_add (K[φ, φ', ψ, ψ'])
    (summable_norm_wienerHopf hφ hφ' hψ hψ' hρ hρ1)
  refine ⟨l, (hl.comp (tendsto_finset_range.comp (tendsto_add_atTop_nat 1))).congr fun n ↦ ?_⟩
  let e : Fin (n + 1) ≃ range (n + 1) :=
    { toFun := fun i ↦ ⟨i, mem_range.2 i.isLt⟩
      invFun := fun i ↦ ⟨i, mem_range.1 i.property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Function.comp_apply, Function.comp_apply, det_toeplitz_factorized
      hφφ' hψψ' hφ0 hψ0 hφ hψ hρ hρ1,
    ← det_submatrix_equiv_self e]
  refine congrArg det ?_
  rw [← submatrix_one_equiv e]
  rfl

end PowerSeries
