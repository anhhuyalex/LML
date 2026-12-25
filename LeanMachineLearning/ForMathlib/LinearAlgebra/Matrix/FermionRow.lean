/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.LinearAlgebra.AntiperiodicMomenta
public import LeanMachineLearning.ForMathlib.LinearAlgebra.Matrix.JordanWigner
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Tactic.Module
import Mathlib.Tactic.NoncommRing

/-!
# The antiperiodic fermion chain in momentum space

On `n = q + q` fermion modes the sum of the nearest-neighbour bilinears
`(c†_j - c_j) (c†_{j+1} + c_{j+1})`, with `c_n = -c_0`, is a sum over `p < q` of pairing
Hamiltonians of two momentum modes, of momenta `± (2 p + 1) π / n`. With `z` a primitive
`2 n`-th root of unity, `u_p j = z ^ ((2 p + 1) j)` and
`ū_p = u_{n-1-p}`, the two modes are
`a = z^q c†(u_p) / n`, `b = c†(ū_p)` with annihilators `a' = -z^q c(ū_p)`, `b' = c(u_p) / n`.

## Main results

* `IsPrimitiveRoot.fermion_momentum_relations`: the canonical anticommutation relations.
* `IsPrimitiveRoot.sum_fermion_antiperiodic_bond`: the chain as a sum of pairing Hamiltonians.

## References

* T. D. Schultz, D. C. Mattis, E. H. Lieb, *Two-dimensional Ising model as a soluble problem of
  many fermions*, Rev. Mod. Phys. 36 (1964), 856–871.
* The statement corresponds to `p2U_ferm_H_eq` of
  <https://github.com/DavetheSlayer/3d-ising-formalization-evidence> at commit
  `3c6e9293e33e4cb5f704ebbdc4cbae9515d0adb4`, file `Ising/PaperII/Planar/Onsager/FermiModes.lean`,
  whose authors agreed to the reuse. The proof here goes through
  `IsPrimitiveRoot.sum_apply_single_antiperiodic`, which holds for every bilinear map.
-/

public section

open Finset Matrix

private lemma Fin.sum_univ_add_rev {M : Type*} [AddCommMonoid M] {q : ℕ} (f : Fin (q + q) → M) :
    ∑ k, f k = ∑ p : Fin q, (f (p.castAdd q) + f (p.castAdd q).rev) := by
  have h (p : Fin q) : (p.castAdd q).rev = p.rev.natAdd q := by
    ext
    simp only [Fin.val_rev, Fin.val_castAdd, Fin.val_natAdd]
    omega
  simp only [sum_add_distrib, h, Fin.sum_univ_add]
  exact congrArg _ (Equiv.sum_comp Fin.revPerm fun p ↦ f (p.natAdd q)).symm

/-- The pairing Hamiltonian as a combination of the two momentum terms of the chain. -/
private lemma smul_add_smul_eq_pair {K A : Type*} [Field K] [Ring A] [Algebra K A] {a a' b b' : A}
    {I μ : K} (hI : I * I = -1) (ha : a' * a + a * a' = 1) (hb : b' * b + b * b' = 1)
    (hab : a * b + b * a = 0) (hab' : a' * b' + b' * a' = 0) :
    μ⁻¹ • ((b - I • a') * (-I • a + b')) + μ • ((-I • a - b') * (b + I • a')) =
      (μ + μ⁻¹) • (a * a' + b * b' - 1) + (-I * (μ - μ⁻¹)) • (a * b + b' * a') := by
  have h1 : (b - I • a') * (-I • a + b') =
      (a * a' + b * b' - 1) + I • (a * b + b' * a') := by
    have : (b - I • a') * (-I • a + b') =
        -I • (b * a) + b * b' + (I * I) • (a' * a) - I • (a' * b') := by
      simp only [sub_mul, mul_add, neg_smul, mul_neg, Algebra.smul_mul_assoc,
        Algebra.mul_smul_comm]
      module
    rw [this, hI, eq_neg_of_add_eq_zero_right hab, eq_neg_of_add_eq_zero_left hab',
      eq_sub_of_add_eq ha]
    module
  have h2 : (-I • a - b') * (b + I • a') =
      (a * a' + b * b' - 1) - I • (a * b + b' * a') := by
    have : (-I • a - b') * (b + I • a') =
        -I • (a * b) - (I * I) • (a * a') - b' * b - I • (b' * a') := by
      simp only [sub_mul, mul_add, neg_smul, neg_mul, Algebra.smul_mul_assoc,
        Algebra.mul_smul_comm]
      module
    rw [this, hI, eq_sub_of_add_eq hb]
    module
  rw [h1, h2]
  module

namespace IsPrimitiveRoot

variable {K : Type*} [Field K] {q : ℕ} {z : K}

/-- `z ^ q` is a square root of `-1`. -/
private lemma pow_mul_self_eq_neg_one (hz : IsPrimitiveRoot z (2 * (q + q))) (hq : q ≠ 0) :
    z ^ q * z ^ q = -1 := by
  refine (mul_self_eq_one_iff.1 ?_).resolve_left fun h ↦ ?_
  · rw [← pow_add, ← pow_add, ← two_mul, hz.pow_eq_one]
  · have := hz.pow_inj (i := q + q) (j := 0) (by omega) (by omega) (by rw [pow_add, h, pow_zero])
    omega

/-- A plane wave is orthogonal to itself in the bilinear pairing, and `u_p` pairs with `ū_p` to
`n`. -/
private lemma dotProduct_planeWaves (hz : IsPrimitiveRoot z (2 * (q + q))) (p : Fin q) :
    let u : Fin (q + q) → K := fun j ↦ z ^ ((2 * (p : ℕ) + 1) * j)
    let v : Fin (q + q) → K := fun j ↦ z ^ ((2 * ((p.castAdd q).rev : ℕ) + 1) * j)
    u ⬝ᵥ u = 0 ∧ v ⬝ᵥ v = 0 ∧ u ⬝ᵥ v = (q + q : ℕ) := by
  intro u v
  have hp := p.isLt
  have h1 : z ^ (2 * (q + q)) = 1 := hz.pow_eq_one
  have huv (j : Fin (q + q)) : u j * v j = 1 := by
    have : (2 * (p : ℕ) + 1) * j + (2 * ((p.castAdd q).rev : ℕ) + 1) * j = 2 * (q + q) * j := by
      rw [← add_mul, Fin.val_rev, Fin.val_castAdd]
      congr 1
      omega
    change z ^ ((2 * (p : ℕ) + 1) * j) * z ^ ((2 * ((p.castAdd q).rev : ℕ) + 1) * j) = 1
    rw [← pow_add, this, pow_mul, h1, one_pow]
  set ω := z ^ (2 * (2 * (p : ℕ) + 1)) with hω
  have hω1 : ω ≠ 1 := fun h ↦ by
    have := hz.pow_inj (i := 2 * (2 * (p : ℕ) + 1)) (j := 0) (by omega) (by omega)
      (by rw [← hω, h, pow_zero])
    omega
  have hωn : ω ^ (q + q) = 1 := by rw [hω, ← pow_mul, mul_right_comm, pow_mul, h1, one_pow]
  have huu : u ⬝ᵥ u = ∑ j : Fin (q + q), ω ^ (j : ℕ) := sum_congr rfl fun j _ ↦ by
    simp only [u, ω, ← pow_add, ← pow_mul]
    congr 1
    ring
  have hvv : v ⬝ᵥ v = ∑ j : Fin (q + q), ω⁻¹ ^ (j : ℕ) := sum_congr rfl fun j _ ↦ by
    have hu : u j * u j = ω ^ (j : ℕ) := by
      simp only [u, ω, ← pow_add, ← pow_mul]
      congr 1
      ring
    rw [inv_pow, ← hu]
    exact eq_inv_of_mul_eq_one_left (by rw [mul_mul_mul_comm, mul_comm (v j), huv, one_mul])
  have hsum (x : K) (hx : x ≠ 1) (hxn : x ^ (q + q) = 1) : ∑ j : Fin (q + q), x ^ (j : ℕ) = 0 := by
    rw [Fin.sum_univ_eq_sum_range (fun j ↦ x ^ j), geom_sum_eq hx, hxn, sub_self, zero_div]
  refine ⟨huu.trans (hsum ω hω1 hωn), hvv.trans (hsum ω⁻¹ (by simpa) (by simp [hωn])), ?_⟩
  simp [dotProduct, huv]

/-- **The momentum modes satisfy the canonical anticommutation relations.** -/
theorem fermion_momentum_relations (hz : IsPrimitiveRoot z (2 * (q + q))) (p : Fin q) :
    let c := Fintype.linearCombination K (fermionCreation K (ι := Fin (q + q)))
    let u : Fin (q + q) → K := fun j ↦ z ^ ((2 * (p : ℕ) + 1) * j)
    let v : Fin (q + q) → K := fun j ↦ z ^ ((2 * ((p.castAdd q).rev : ℕ) + 1) * j)
    let a := (z ^ q / (q + q : ℕ)) • c u
    let a' := -(z ^ q) • (c v)ᵀ
    let b := c v
    let b' := ((q + q : ℕ) : K)⁻¹ • (c u)ᵀ
    a' * a + a * a' = 1 ∧ b' * b + b * b' = 1 ∧ a' * b + b * a' = 0 ∧ b' * a + a * b' = 0 ∧
      a * b + b * a = 0 ∧ a' * b' + b' * a' = 0 ∧ a * a = 0 := by
  intro c u v a a' b b'
  have hq : q ≠ 0 := fun h ↦ by have := p.isLt; omega
  have : NeZero (2 * (q + q)) := ⟨by omega⟩
  have hn : ((q + q : ℕ) : K) ≠ 0 := right_ne_zero_of_mul (a := ((2 : ℕ) : K)) <| by
    rw [← Nat.cast_mul]
    exact hz.neZero'.out
  have hI := hz.pow_mul_self_eq_neg_one hq
  obtain ⟨huu, hvv, huv⟩ := hz.dotProduct_planeWaves p
  have h (x y : Fin (q + q) → K) : (c x)ᵀ * c y + c y * (c x)ᵀ = (x ⬝ᵥ y) • 1 :=
    linearCombination_fermionCreation_transpose_mul_add_mul_swap x y
  have hcc (x y : Fin (q + q) → K) : c x * c y + c y * c x = 0 :=
    linearCombination_fermionCreation_mul_add_mul_swap x y
  have hsmul (s t : K) (x y : Matrix (Finset (Fin (q + q))) (Finset (Fin (q + q))) K) :
      s • x * t • y + t • y * s • x = (s * t) • (x * y + y * x) := by
    rw [smul_mul_smul_comm, smul_mul_smul_comm, mul_comm t, ← smul_add]
  have hb : b = (1 : K) • c v := (one_smul _ _).symm
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hsmul, h, dotProduct_comm, huv, smul_smul]
    convert one_smul K (1 : Matrix (Finset (Fin (q + q))) (Finset (Fin (q + q))) K)
    rw [mul_div_assoc', neg_mul, hI, neg_neg, one_div_mul_cancel hn]
  · rw [hb, hsmul, h, huv, smul_smul, mul_one, inv_mul_cancel₀ hn, one_smul]
  · rw [hb, hsmul, h, hvv, zero_smul, smul_zero]
  · rw [hsmul, h, huu, zero_smul, smul_zero]
  · rw [hb, hsmul, hcc, smul_zero]
  · rw [hsmul, ← transpose_mul, ← transpose_mul, ← transpose_add, add_comm (c u * c v), hcc,
      transpose_zero, smul_zero]
  · rw [smul_mul_smul_comm, linearCombination_fermionCreation_mul_self, smul_zero]

/-- **The antiperiodic fermion chain is a sum of pairing Hamiltonians**, one for each pair of
momenta `± (2 p + 1) π / n`, with coefficients `μ + μ⁻¹` and `-z ^ q (μ - μ⁻¹)` where
`μ = z ^ (2 p + 1)`. -/
theorem sum_fermion_antiperiodic_bond (hz : IsPrimitiveRoot z (2 * (q + q))) :
    let c := Fintype.linearCombination K (fermionCreation K (ι := Fin (q + q)))
    ∑ j : Fin (q + q), (c (Pi.single j 1) - (c (Pi.single j 1))ᵀ) *
        (c (if h : (j : ℕ) + 1 < q + q then Pi.single ⟨j + 1, h⟩ 1
            else -Pi.single ⟨0, j.pos⟩ 1) +
          (c (if h : (j : ℕ) + 1 < q + q then Pi.single ⟨j + 1, h⟩ 1
            else -Pi.single ⟨0, j.pos⟩ 1))ᵀ) =
      ∑ p : Fin q,
        let μ := z ^ (2 * (p : ℕ) + 1)
        let u : Fin (q + q) → K := fun j ↦ z ^ ((2 * (p : ℕ) + 1) * j)
        let v : Fin (q + q) → K := fun j ↦ z ^ ((2 * ((p.castAdd q).rev : ℕ) + 1) * j)
        let a := (z ^ q / (q + q : ℕ)) • c u
        let a' := -(z ^ q) • (c v)ᵀ
        let b := c v
        let b' := ((q + q : ℕ) : K)⁻¹ • (c u)ᵀ
        (μ + μ⁻¹) • (a * a' + b * b' - 1) + (-(z ^ q) * (μ - μ⁻¹)) • (a * b + b' * a') := by
  intro c
  let B := LinearMap.mk₂ K (fun x y : Fin (q + q) → K ↦ (c x - (c x)ᵀ) * (c y + (c y)ᵀ))
    (fun x x' y ↦ by simp only [map_add, transpose_add]; noncomm_ring)
    (fun t x y ↦ by simp only [map_smul, transpose_smul, ← smul_sub, smul_mul_assoc])
    (fun x y y' ↦ by simp only [map_add, transpose_add]; noncomm_ring)
    (fun t x y ↦ by simp only [map_smul, transpose_smul, ← smul_add, mul_smul_comm])
  refine (hz.sum_apply_single_antiperiodic B).trans ?_
  rw [Fin.sum_univ_add_rev, smul_sum]
  refine sum_congr rfl fun p _ ↦ ?_
  let μ : K := z ^ (2 * (p : ℕ) + 1)
  let u : Fin (q + q) → K := fun j ↦ z ^ ((2 * (p : ℕ) + 1) * j)
  let v : Fin (q + q) → K := fun j ↦ z ^ ((2 * ((p.castAdd q).rev : ℕ) + 1) * j)
  let a := (z ^ q / (q + q : ℕ)) • c u
  let a' := -(z ^ q) • (c v)ᵀ
  let b := c v
  let b' := ((q + q : ℕ) : K)⁻¹ • (c u)ᵀ
  have hq : q ≠ 0 := fun h ↦ by have := p.isLt; omega
  have : NeZero (2 * (q + q)) := ⟨by omega⟩
  have hn : ((q + q : ℕ) : K) ≠ 0 := right_ne_zero_of_mul (a := ((2 : ℕ) : K)) <| by
    rw [← Nat.cast_mul]
    exact hz.neZero'.out
  have hI := hz.pow_mul_self_eq_neg_one hq
  have hrel : a' * a + a * a' = 1 ∧ b' * b + b * b' = 1 ∧ a' * b + b * a' = 0 ∧
      b' * a + a * b' = 0 ∧ a * b + b * a = 0 ∧ a' * b' + b' * a' = 0 ∧ a * a = 0 :=
    hz.fermion_momentum_relations p
  obtain ⟨ha, hb, -, -, hab, hab', -⟩ := hrel
  have hcu : c u = (-(((q + q : ℕ) : K) * z ^ q)) • a := by
    rw [smul_smul, neg_mul, mul_div_assoc', mul_assoc, hI, mul_neg_one, neg_div, neg_neg,
      div_self hn, one_smul]
  have hcu' : (c u)ᵀ = ((q + q : ℕ) : K) • b' := by rw [smul_inv_smul₀ hn]
  have hcv' : (c v)ᵀ = z ^ q • a' := by rw [smul_smul, mul_neg, hI, neg_neg, one_smul]
  have hμ : (z ^ (2 * ((p.castAdd q).rev : ℕ) + 1))⁻¹ = μ := by
    refine inv_eq_of_mul_eq_one_left ?_
    have : 2 * (p : ℕ) + 1 + (2 * ((p.castAdd q).rev : ℕ) + 1) = 2 * (q + q) := by
      rw [Fin.val_rev, Fin.val_castAdd]; omega
    rw [← pow_add, this, hz.pow_eq_one]
  have hbv : c v = b := rfl
  simp only [Fin.val_castAdd, Fin.rev_rev]
  rw [hμ]
  change ((q + q : ℕ) : K)⁻¹ • (μ⁻¹ • B v u + μ • B u v) =
    (μ + μ⁻¹) • (a * a' + b * b' - 1) + (-(z ^ q) * (μ - μ⁻¹)) • (a * b + b' * a')
  clear_value a a' b b'
  have h1 : B v u = ((q + q : ℕ) : K) • ((b - z ^ q • a') * (-(z ^ q) • a + b')) := by
    change (c v - (c v)ᵀ) * (c u + (c u)ᵀ) = _
    rw [hcv', hcu', hcu, hbv, ← mul_smul_comm, smul_add, smul_smul, mul_neg]
  have h2 : B u v = ((q + q : ℕ) : K) • ((-(z ^ q) • a - b') * (b + z ^ q • a')) := by
    change (c u - (c u)ᵀ) * (c v + (c v)ᵀ) = _
    rw [hcv', hcu', hcu, hbv, ← smul_mul_assoc, smul_sub, smul_smul, mul_neg]
  rw [h1, h2, smul_comm μ⁻¹, smul_comm μ, ← smul_add, inv_smul_smul₀ hn]
  exact smul_add_smul_eq_pair hI ha hb hab hab'

end IsPrimitiveRoot
