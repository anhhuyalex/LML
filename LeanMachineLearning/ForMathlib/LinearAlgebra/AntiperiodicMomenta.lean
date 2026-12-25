/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.LinearAlgebra.BilinearMap
public import Mathlib.LinearAlgebra.Pi
import Mathlib.Algebra.Field.GeomSum

/-!
# Antiperiodic nearest-neighbour sums in momentum space

Let `z` be a primitive `2 n`-th root of unity. The vectors `u_k j = z ^ ((2 k + 1) j)`, `k < n`,
are the plane waves with antiperiodic boundary condition, and `u_{n-1-k}` is dual to `u_k`. Hence
for every bilinear map `B` on `K^n` the antiperiodic nearest-neighbour sum
`∑ j, B (e_j) (e_{j+1})`, with `e_n = -e_0`, is diagonal in momenta.

## Main results

* `LinearMap.sum_apply_single_eq_sum_apply_of_dual`: the sum `∑ j, B (e_j) (s j)` can be computed in
  any pair of dual families.
* `IsPrimitiveRoot.sum_pow_odd_mul_pow_odd_rev`: completeness of the antiperiodic plane waves.
* `IsPrimitiveRoot.sum_pow_odd_mul_pow_odd`: orthogonality for the bilinear pairing.
* `IsPrimitiveRoot.sum_apply_single_antiperiodic`: the momentum-space form of the sum.

## References

* T. D. Schultz, D. C. Mattis, E. H. Lieb, *Two-dimensional Ising model as a soluble problem of
  many fermions*, Rev. Mod. Phys. 36 (1964), 856–871.
-/

public section

open Finset

/-- If `∑ k, u k i * v k j = δ i j`, then `∑ j, B (e_j) (s j) = ∑ k, B (v k) (∑ i, u k i • s i)`. -/
theorem LinearMap.sum_apply_single_eq_sum_apply_of_dual {R ι κ N P : Type*} [CommSemiring R]
    [Fintype ι] [DecidableEq ι] [Fintype κ] [AddCommMonoid N] [Module R N] [AddCommMonoid P]
    [Module R P] (B : (ι → R) →ₗ[R] N →ₗ[R] P) (s : ι → N) {u v : κ → ι → R}
    (h : ∀ i j, ∑ k, u k i * v k j = if i = j then 1 else 0) :
    ∑ j, B (Pi.single j 1) (s j) = ∑ k, B (v k) (∑ i, u k i • s i) := by
  have hv (k : κ) : B (v k) = ∑ j, v k j • B (Pi.single j 1) := by
    conv_lhs => rw [pi_eq_sum_univ' (v k)]
    rw [map_sum]
    exact sum_congr rfl fun j _ ↦ by rw [map_smul]
  have hk (k : κ) : B (v k) (∑ i, u k i • s i) =
      ∑ i, ∑ j, (u k i * v k j) • B (Pi.single j 1) (s i) := by
    rw [map_sum]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, hv, LinearMap.sum_apply, smul_sum]
    exact sum_congr rfl fun j _ ↦ by rw [LinearMap.smul_apply, smul_smul]
  simp only [hk]
  rw [sum_comm]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [sum_comm]
  simp only [← sum_smul, h, ite_smul, one_smul, zero_smul, sum_ite_eq, mem_univ, ↓reduceIte]

namespace IsPrimitiveRoot

variable {K : Type*} [Field K] {n : ℕ} {z : K}

/-- **Completeness of the antiperiodic plane waves**: `∑ k, u_k i * u_{n-1-k} j = n δ i j`. -/
theorem sum_pow_odd_mul_pow_odd_rev (hz : IsPrimitiveRoot z (2 * n)) (i j : Fin n) :
    ∑ k : Fin n, z ^ ((2 * (k : ℕ) + 1) * i) * z ^ ((2 * (k.rev : ℕ) + 1) * j) =
      if i = j then (n : K) else 0 := by
  have h2n : z ^ (2 * n) = 1 := hz.pow_eq_one
  have hz0 : z ≠ 0 := hz.ne_zero (by have := i.pos; omega)
  have hrev (k : Fin n) : z ^ ((2 * (k.rev : ℕ) + 1) * j) * z ^ ((2 * (k : ℕ) + 1) * j) = 1 := by
    have : (2 * (k.rev : ℕ) + 1) * j + (2 * (k : ℕ) + 1) * j = 2 * n * j := by
      rw [← add_mul, Fin.val_rev]
      congr 1
      omega
    rw [← pow_add, this, pow_mul, h2n, one_pow]
  have hterm (k : Fin n) : z ^ ((2 * (k : ℕ) + 1) * i) * z ^ ((2 * (k.rev : ℕ) + 1) * j) =
      z ^ (i : ℕ) / z ^ (j : ℕ) * (z ^ (2 * (i : ℕ)) / z ^ (2 * (j : ℕ))) ^ (k : ℕ) := by
    rw [eq_inv_of_mul_eq_one_left (hrev k), ← div_eq_mul_inv, div_pow, div_mul_div_comm]
    simp only [← pow_mul, ← pow_add]
    ring_nf
  simp only [hterm, ← mul_sum]
  split_ifs with h
  · subst h
    rw [div_self (pow_ne_zero _ hz0), div_self (pow_ne_zero _ hz0)]
    simp
  have hω : z ^ (2 * (i : ℕ)) / z ^ (2 * (j : ℕ)) ≠ 1 := fun hω ↦ h <| by
    rw [div_eq_one_iff_eq (pow_ne_zero _ hz0)] at hω
    have := hz.pow_inj (by omega) (by omega) hω
    exact Fin.ext (by omega)
  have hωn : (z ^ (2 * (i : ℕ)) / z ^ (2 * (j : ℕ))) ^ n = 1 := by
    have (m : ℕ) : (z ^ (2 * m)) ^ n = 1 := by
      rw [← pow_mul, mul_right_comm, pow_mul, h2n, one_pow]
    rw [div_pow, this, this, div_one]
  rw [Fin.sum_univ_eq_sum_range (fun k ↦ (z ^ (2 * (i : ℕ)) / z ^ (2 * (j : ℕ))) ^ k),
    geom_sum_eq hω, hωn, sub_self, zero_div, mul_zero]

/-- **Orthogonality of the antiperiodic plane waves** for the bilinear pairing: `u_k` pairs to zero
with every `u_l` except its dual `u_{n-1-k}`, with which it pairs to `n`. -/
theorem sum_pow_odd_mul_pow_odd (hz : IsPrimitiveRoot z (2 * n)) (k l : Fin n) :
    ∑ j : Fin n, z ^ ((2 * (k : ℕ) + 1) * j) * z ^ ((2 * (l : ℕ) + 1) * j) =
      if l = k.rev then (n : K) else 0 := by
  have hk := k.isLt
  have hl := l.isLt
  set ω := z ^ (2 * ((k : ℕ) + l + 1)) with hω
  have h (j : Fin n) : z ^ ((2 * (k : ℕ) + 1) * j) * z ^ ((2 * (l : ℕ) + 1) * j) = ω ^ (j : ℕ) := by
    rw [hω, ← pow_add, ← pow_mul]
    congr 1
    ring
  have hrev : l = k.rev ↔ (k : ℕ) + l + 1 = n := by
    rw [Fin.ext_iff, Fin.val_rev]
    omega
  simp only [h]
  split_ifs with hlk
  · have h1 : ω = 1 := by rw [hω, hrev.1 hlk, hz.pow_eq_one]
    simp [h1]
  have h1 : ω ≠ 1 := fun h1 ↦ hlk <| hrev.2 <| by
    obtain ⟨c, hc⟩ := (hz.pow_eq_one_iff_dvd _).1 (hω ▸ h1)
    have hc' : (k : ℕ) + l + 1 = n * c := Nat.eq_of_mul_eq_mul_left two_pos (by rw [hc, mul_assoc])
    have : c < 2 := Nat.lt_of_mul_lt_mul_left (a := n) (by omega)
    interval_cases c <;> omega
  have hn : ω ^ n = 1 := by rw [hω, ← pow_mul, mul_right_comm, pow_mul, hz.pow_eq_one, one_pow]
  rw [Fin.sum_univ_eq_sum_range (fun j ↦ ω ^ j), geom_sum_eq h1, hn, sub_self, zero_div]

/-- The antiperiodic shift multiplies the plane wave `u_k` by `z ^ (-(2 k + 1))`. -/
theorem sum_smul_antiperiodic_shift (hz : IsPrimitiveRoot z (2 * n)) (k : Fin n) :
    ∑ i : Fin n, z ^ ((2 * (k : ℕ) + 1) * i) •
        (if h : (i : ℕ) + 1 < n then (Pi.single ⟨i + 1, h⟩ 1 : Fin n → K)
          else -Pi.single ⟨0, i.pos⟩ 1) =
      (z ^ (2 * (k : ℕ) + 1))⁻¹ • fun j : Fin n ↦ z ^ ((2 * (k : ℕ) + 1) * j) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := k.pos; omega⟩
  have hz0 : z ≠ 0 := hz.ne_zero (by omega)
  have hzn : z ^ (m + 1) = -1 := by
    refine (mul_self_eq_one_iff.1 ?_).resolve_left fun h ↦ ?_
    · rw [← pow_add, ← two_mul, hz.pow_eq_one]
    · have := hz.pow_inj (i := m + 1) (j := 0) (by omega) (by omega) (by rw [h, pow_zero])
      omega
  have hlast : z ^ ((2 * (k : ℕ) + 1) * m) = -(z ^ (2 * (k : ℕ) + 1))⁻¹ := by
    refine eq_neg_of_add_eq_zero_left ?_
    apply mul_right_cancel₀ (pow_ne_zero (2 * (k : ℕ) + 1) hz0)
    rw [zero_mul, add_mul, inv_mul_cancel₀ (pow_ne_zero _ hz0), ← pow_add, ← mul_add_one,
      mul_comm, pow_mul, hzn, Odd.neg_one_pow ⟨k, rfl⟩, neg_add_cancel]
  ext j
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.val_castSucc, Fin.val_last, add_lt_add_iff_right, Fin.is_lt, lt_irrefl,
    ↓reduceDIte, hlast, neg_smul_neg, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  cases j using Fin.cases with
  | zero => simp [Fin.ext_iff]
  | succ j =>
    have h0 : (j.succ : Fin (m + 1)) ≠ 0 := Fin.succ_ne_zero j
    have hsucc (i : Fin m) : (⟨i + 1, by omega⟩ : Fin (m + 1)) = i.succ := rfl
    simp only [hsucc, Pi.single_apply, Fin.succ_inj, mul_ite, mul_one, mul_zero, sum_ite_eq,
      mem_univ, ↓reduceIte, show (⟨0, k.pos⟩ : Fin (m + 1)) = 0 from rfl, h0, add_zero,
      Fin.val_succ]
    rw [eq_inv_mul_iff_mul_eq₀ (pow_ne_zero _ hz0), ← pow_add, mul_add_one, add_comm]

/-- **The antiperiodic nearest-neighbour sum in momentum space.** With `e_n = -e_0`, the sum
`∑ j, B (e_j) (e_{j+1})` is `n⁻¹ ∑ k, z ^ (-(2 k + 1)) • B u_{n-1-k} u_k`. -/
theorem sum_apply_single_antiperiodic {P : Type*} [AddCommGroup P] [Module K P]
    (hz : IsPrimitiveRoot z (2 * n))
    (B : (Fin n → K) →ₗ[K] (Fin n → K) →ₗ[K] P) :
    ∑ j : Fin n, B (Pi.single j 1)
        (if h : (j : ℕ) + 1 < n then Pi.single ⟨j + 1, h⟩ 1
          else -Pi.single ⟨0, j.pos⟩ 1) =
      (n : K)⁻¹ • ∑ k : Fin n, (z ^ (2 * (k : ℕ) + 1))⁻¹ •
        B (fun j ↦ z ^ ((2 * (k.rev : ℕ) + 1) * j)) (fun j ↦ z ^ ((2 * (k : ℕ) + 1) * j)) := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  have : NeZero (2 * n) := ⟨by omega⟩
  have hn : (n : K) ≠ 0 := right_ne_zero_of_mul (a := ((2 : ℕ) : K)) <| by
    rw [← Nat.cast_mul]
    exact hz.neZero'.out
  rw [LinearMap.sum_apply_single_eq_sum_apply_of_dual (κ := Fin n) B _
    (u := fun (k j : Fin n) ↦ z ^ ((2 * (k : ℕ) + 1) * (j : ℕ)))
    (v := fun k : Fin n ↦ (n : K)⁻¹ • fun j : Fin n ↦ z ^ ((2 * (k.rev : ℕ) + 1) * (j : ℕ)))
    fun i j ↦ ?_, smul_sum]
  swap
  · simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm _ (n : K)⁻¹, ← mul_sum,
      hz.sum_pow_odd_mul_pow_odd_rev, mul_ite, mul_zero, inv_mul_cancel₀ hn]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [hz.sum_smul_antiperiodic_shift, map_smul, map_smul, LinearMap.smul_apply, smul_comm]

end IsPrimitiveRoot
