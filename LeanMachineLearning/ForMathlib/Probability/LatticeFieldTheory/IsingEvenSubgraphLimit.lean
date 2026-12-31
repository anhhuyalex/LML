/-
Copyright (c) 2026 Alex Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Nguyen
-/
module

public import LeanMachineLearning.ForMathlib.Combinatorics.CayleyWalks
public import LeanMachineLearning.ForMathlib.Combinatorics.EvenSubgraphDeterminant
public import LeanMachineLearning.ForMathlib.LinearAlgebra.Matrix.DetOneSubXSmul
public import LeanMachineLearning.ForMathlib.RingTheory.PowerSeries.Truncation
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.PowerSeries.Exp
public import Mathlib.RingTheory.PowerSeries.Expand
public import Mathlib.RingTheory.PowerSeries.Substitution
public import TauCeti.RingTheory.PowerSeries.Derivative

/-!
# The even subgraph series of the periodic lattice modulo two

The high temperature series of the zero field Ising model on the torus `(ℤ/L)^d` is the sum `E` of
`z ^ #B` over the even subgraphs `B`. Modulo two it is determined, up to order about `L / 2`, by
the closed walks of the lattice `ℤ^d`.

## Main results

* `Ising.sq_sum_even_cayley`: `E ^ 2` of a finite Cayley multigraph is a determinant.
* `Ising.exists_walk_exponential`: the exponential `Φ` of minus the generating function
  `∑ #(closed walks of length k) t ^ k / k` has integer coefficients.
* `Ising.exists_sq_eq_walk_exponential`: there is `G` with
  `G ^ 2 = (1 + z ^ 2) ^ d Φ (z / (1 + z ^ 2))` in `F₂⟦z⟧`, and `E = G ^ (L ^ d)` up to order `N`
  for every odd `L > 2 N`.

## References

* Jinzheng Li, Yuqi Li, Yidi Qi, Hao-Yu Sun, *Differential transcendence and non-holonomicity of the
  three-dimensional Ising model*, arXiv:2612.02396, Proposition 4.2 and Lemma C.1. The source takes
  `d = 3` and builds the thermodynamic limit first. Here every dimension is covered, and the series
  `G` is obtained from the determinant alone.
-/

public section

open Finset PowerSeries Matrix

namespace Ising

-- the signed steps
local macro "δ[" s:term "]" : term =>
  `(fun p : _ × Bool ↦ if Prod.snd p then -$s (Prod.fst p) else $s (Prod.fst p))

-- the even subgraph series of the Cayley multigraph with edges `(a, i)` from `a` to `a + s i`
local macro "𝔈[" s:term "]" : term =>
  `(∑ B : Finset (_ × _) with ∀ v, Even (#{e ∈ B | e.1 = v} + #{e ∈ B | e.1 + $s e.2 = v}),
    (X : (ZMod 2)⟦X⟧) ^ #B)

section Cayley

variable {Γ ι : Type*} [AddCommGroup Γ] [Fintype Γ] [DecidableEq Γ] [Fintype ι] [DecidableEq ι]
  (s : ι → Γ)

-- the half edges of a set of edges
local macro "ℌ[" s:term ", " B:term "]" : term =>
  `(Finset.image (fun e ↦ (e.1, e.2, false)) $B ∪
    Finset.image (fun e ↦ (e.1 + $s e.2, e.2, true)) $B)

omit [Fintype Γ] [Fintype ι] in
private lemma mem_halfEdges_false (B : Finset (Γ × ι)) (a : Γ) (i : ι) :
    (a, i, false) ∈ ℌ[s, B] ↔ (a, i) ∈ B := by
  simp [Prod.ext_iff]

omit [Fintype Γ] [Fintype ι] in
private lemma mem_halfEdges_true (B : Finset (Γ × ι)) (a : Γ) (i : ι) :
    (a, i, true) ∈ ℌ[s, B] ↔ (a - s i, i) ∈ B := by
  simp only [mem_union, mem_image, Prod.ext_iff, Bool.false_eq_true, and_false, exists_false,
    false_or, and_true, Prod.exists]
  exact ⟨fun ⟨x, y, h, h1, h2⟩ ↦ by subst h2 h1; simpa using h, fun h ↦ ⟨_, _, h, by simp, rfl⟩⟩

omit [Fintype Γ] [Fintype ι] in
/-- The half edges of a set of edges: there are twice as many, and their number at a vertex is the
degree. -/
private lemma card_halfEdges (B : Finset (Γ × ι)) :
    #(ℌ[s, B]) = 2 * #B ∧ ∀ v, #{h ∈ ℌ[s, B] | h.1 = v} =
      #{e ∈ B | e.1 = v} + #{e ∈ B | e.1 + s e.2 = v} := by
  have ht : Function.Injective fun e : Γ × ι ↦ (e.1, e.2, false) := fun a b h ↦ by
    simp_all [Prod.ext_iff]
  have hu : Function.Injective fun e : Γ × ι ↦ (e.1 + s e.2, e.2, true) := fun a b h ↦ by
    simp only [Prod.ext_iff, and_true] at h
    exact Prod.ext (add_right_cancel (h.2 ▸ h.1)) h.2
  have hdisj : Disjoint (B.image fun e ↦ (e.1, e.2, false))
      (B.image fun e ↦ (e.1 + s e.2, e.2, true)) := by
    simp [disjoint_left, Prod.ext_iff]
  refine ⟨?_, fun v ↦ ?_⟩
  · rw [card_union_of_disjoint hdisj, card_image_of_injective _ ht,
      card_image_of_injective _ hu, two_mul]
  · rw [filter_union, card_union_of_disjoint (disjoint_filter_filter hdisj), filter_image,
      filter_image, card_image_of_injective _ ht, card_image_of_injective _ hu]

/-- A set of half edges which is stable under the pairing is the set of half edges of its edges. -/
private lemma halfEdges_filter {A : Finset (Γ × ι × Bool)}
    (hA : ∀ h ∈ A, (h.1 + δ[s] h.2, h.2.1, !h.2.2) ∈ A) :
    ℌ[s, univ.filter fun e : Γ × ι ↦ (e.1, e.2, false) ∈ A] = A := by
  ext ⟨a, i, b⟩
  cases b
  · rw [mem_halfEdges_false, mem_filter]
    simp
  · rw [mem_halfEdges_true, mem_filter]
    simp only [mem_univ, true_and]
    exact ⟨fun h ↦ by simpa using hA _ h, fun h ↦ by simpa [← sub_eq_add_neg] using hA _ h⟩

/-- The even subgraphs of the multigraph, written with half edges. -/
private lemma sum_halfEdge_even :
    ∑ A : Finset (Γ × ι × Bool) with
        (∀ h ∈ A, (h.1 + δ[s] h.2, h.2.1, !h.2.2) ∈ A) ∧ ∀ v, Even #{h ∈ A | h.1 = v},
      (X : (ZMod 2)⟦X⟧) ^ #A = 𝔈[s] ^ 2 := by
  have : CharP (ZMod 2)⟦X⟧ 2 := charP_of_injective_ringHom C_injective 2
  rw [sum_pow_char 2]
  symm
  refine sum_bij' (fun B _ ↦ ℌ[s, B]) (fun A _ ↦ univ.filter fun e ↦ (e.1, e.2, false) ∈ A)
    (fun B hB ↦ ?_) (fun A hA ↦ ?_) (fun B _ ↦ ?_) (fun A hA ↦ ?_) (fun B _ ↦ ?_)
  · simp only [mem_filter, mem_univ, true_and] at hB ⊢
    refine ⟨?_, fun v ↦ (card_halfEdges s B).2 v ▸ hB v⟩
    rintro ⟨a, i, b⟩ h
    cases b
    · rw [mem_halfEdges_false] at h
      simpa [mem_halfEdges_true] using h
    · rw [mem_halfEdges_true] at h
      simpa [mem_halfEdges_false, ← sub_eq_add_neg] using h
  · simp only [mem_filter, mem_univ, true_and] at hA ⊢
    intro v
    rw [← (card_halfEdges s _).2, halfEdges_filter s hA.1]
    exact hA.2 v
  · ext e
    rw [mem_filter, mem_halfEdges_false]
    simp
  · simp only [mem_filter, mem_univ, true_and] at hA
    exact halfEdges_filter s hA.1
  · rw [(card_halfEdges s B).1, pow_mul, pow_right_comm]

omit [AddCommGroup Γ] [DecidableEq ι] in
/-- Every vertex carries two half edges for each step. -/
private lemma card_halfEdges_at (v : Γ) :
    #{h : Γ × ι × Bool | h.1 = v} = 2 * Fintype.card ι := by
  rw [show (univ.filter fun h : Γ × ι × Bool ↦ h.1 = v) = {v} ×ˢ univ by
    ext ⟨a, i, b⟩; simp [eq_comm]]
  simp [mul_comm]

omit [DecidableEq ι] in
/-- **The even subgraph series of a Cayley multigraph modulo two** is a determinant in the variable
`z / (1 + z ^ 2)` (Li, Li, Qi and Sun, equation (4.3)). -/
theorem sq_sum_even_cayley :
    𝔈[s] ^ 2 = (1 + X ^ 2) ^ (Fintype.card Γ * Fintype.card ι) *
      (1 - (X : (ZMod 2)⟦X⟧) • (of fun v w : Γ ↦ (#{p | v + δ[s] p = w} : ZMod 2)).map C).det.subst
        (X * invOfUnit (1 + X ^ 2) 1 : (ZMod 2)⟦X⟧) := by
  classical
  have : CharP (ZMod 2)⟦X⟧ 2 := charP_of_injective_ringHom C_injective 2
  set q : (ZMod 2)⟦X⟧ := 1 + X ^ 2 with hq
  set w : (ZMod 2)⟦X⟧ := X * invOfUnit q 1 with hw
  have hq0 : constantCoeff q = 1 := by simp [hq]
  have hqw : q * w = X := by
    rw [hw, mul_left_comm, mul_invOfUnit q 1 (by simpa using hq0), mul_one]
  have hsub : HasSubst w := HasSubst.of_constantCoeff_zero' (by simp [hw])
  -- the pairing of the half edges
  have hinv : Function.Involutive fun h : Γ × ι × Bool ↦ (h.1 + δ[s] h.2, h.2.1, !h.2.2) :=
    fun ⟨a, i, b⟩ ↦ by cases b <;> simp
  set σ : Equiv.Perm (Γ × ι × Bool) := hinv.toPerm _
  have hσa (h : Γ × ι × Bool) : σ h = (h.1 + δ[s] h.2, h.2.1, !h.2.2) := rfl
  have h := pow_mul_sum_even_eq_det_vertex (R := (ZMod 2)⟦X⟧) σ Prod.fst hinv
    (fun h e ↦ by simpa [hσa] using congrArg (fun x ↦ x.2.2) e)
    (e := Fintype.card Γ * Fintype.card ι)
    (by simp only [Fintype.card_prod, Fintype.card_bool]; ring) X
  have hmat : (of fun v v' : Γ ↦ (if v = v' then q else 0) +
        X * (#{h : Γ × ι × Bool | h.1 = v ∧ (σ h).1 = v'} : (ZMod 2)⟦X⟧) +
        X ^ 2 * if v = v' then (#{h : Γ × ι × Bool | h.1 = v} : (ZMod 2)⟦X⟧) else 0) =
      q • (substAlgHom hsub).mapMatrix (1 - (X : (ZMod 2)⟦X⟧) •
        (of fun v v' : Γ ↦ (#{p | v + δ[s] p = v'} : ZMod 2)).map C) := by
    refine Matrix.ext fun v v' ↦ ?_
    have hadj : #{h : Γ × ι × Bool | h.1 = v ∧ (σ h).1 = v'} = #{p | v + δ[s] p = v'} := by
      refine card_bij' (fun h _ ↦ h.2) (fun p _ ↦ (v, p)) (fun h hh ↦ ?_) (fun p hp ↦ ?_)
        (fun h hh ↦ ?_) (fun _ _ ↦ rfl)
      · simp only [mem_filter, mem_univ, true_and, hσa] at hh ⊢
        rw [← hh.1]
        exact hh.2
      · simpa [hσa] using hp
      · simp only [mem_filter, mem_univ, true_and] at hh
        exact Prod.ext hh.1.symm rfl
    have hdeg : (#{h : Γ × ι × Bool | h.1 = v} : (ZMod 2)⟦X⟧) = 0 := by
      rw [card_halfEdges_at, Nat.cast_mul,
        show ((2 : ℕ) : (ZMod 2)⟦X⟧) = 0 from CharP.cast_eq_zero _ 2, zero_mul]
    have hsubX : substAlgHom hsub (X : (ZMod 2)⟦X⟧) = w := by simp [substAlgHom_X]
    rw [of_apply, hadj, hdeg, Matrix.smul_apply, AlgHom.mapMatrix_apply, Matrix.map_apply,
      Matrix.sub_apply, map_sub, Matrix.smul_apply, smul_eq_mul, smul_eq_mul, map_mul, hsubX,
      Matrix.map_apply, of_apply, map_natCast, map_natCast, CharTwo.sub_eq_add, mul_add,
      ← mul_assoc, hqw, Matrix.one_apply, apply_ite (substAlgHom hsub), map_one, map_zero]
    simp
  have h2 := h.trans (congrArg (fun M : Matrix Γ Γ (ZMod 2)⟦X⟧ ↦
    q ^ (Fintype.card Γ * Fintype.card ι) * M.det) hmat)
  rw [det_smul, ← AlgHom.map_det, coe_substAlgHom hsub, mul_left_comm] at h2
  rw [← sum_halfEdge_even]
  simp only [hσa] at h2
  refine mul_left_cancel₀ (pow_ne_zero (Fintype.card Γ) (a := q) fun h0 ↦ ?_) h2
  simp [h0] at hq0

end Cayley

section Torus

variable (d : ℕ)

-- the closed walks of length `k` of the lattice `ℤ ^ d`
local macro "𝔚[" d:term ", " k:term "]" : term =>
  `(Finset.card (Finset.filter (fun w : Fin $k → Fin $d × Bool ↦
    ∑ j, δ[fun i ↦ (Pi.single i 1 : Fin $d → ℤ)] (w j) = 0) Finset.univ))

-- the adjacency matrix of the torus of side `L`
local macro "𝔸[" d:term ", " L:term ", " R:term "]" : term =>
  `(Matrix.of fun v w : Fin $d → ZMod $L ↦
    (Nat.cast (Finset.card (Finset.filter
      (fun p ↦ v + δ[fun i ↦ (Pi.single i 1 : Fin $d → ZMod $L)] p = w) Finset.univ)) : $R))

/-- Walks shorter than the side of the torus close on the torus if and only if they close on the
lattice. -/
private lemma card_closed_torus {L k : ℕ} (hk : k < L) :
    #{w : Fin k → Fin d × Bool | ∑ j, δ[fun i ↦ (Pi.single i 1 : Fin d → ZMod L)] (w j) = 0} =
      𝔚[d, k] := by
  congr 1
  refine filter_congr fun w _ ↦ ?_
  set v : Fin d → ℤ := ∑ j, δ[fun i ↦ (Pi.single i 1 : Fin d → ℤ)] (w j) with hv
  have hcast : ∑ j, δ[fun i ↦ (Pi.single i 1 : Fin d → ZMod L)] (w j) =
      fun i ↦ (v i : ZMod L) := by
    funext i
    simp only [hv, Finset.sum_apply, Int.cast_sum]
    refine sum_congr rfl fun j _ ↦ ?_
    split_ifs <;> simp [Pi.single_apply, apply_ite (Int.cast (R := ZMod L))]
  have hbound (i : Fin d) : (v i).natAbs < L := by
    refine lt_of_le_of_lt ?_ hk
    rw [hv, Finset.sum_apply]
    refine (Int.natAbs_sum_le _ _).trans ((sum_le_card_nsmul _ _ 1 fun j _ ↦ ?_).trans (by simp))
    dsimp only
    split_ifs <;> simp only [Pi.neg_apply, Int.natAbs_neg, Pi.single_apply] <;> split_ifs <;> simp
  rw [hcast]
  refine ⟨fun h ↦ funext fun i ↦ ?_, fun h ↦ by rw [h]; funext i; simp⟩
  have hi := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 (congrFun h i)
  exact Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hi (by simpa using hbound i)

/-- Up to order `N < L`, the determinant of the torus is the `L ^ d`-th power of the walk
exponential. -/
private lemma X_pow_dvd_det_sub_pow {F : ℚ⟦X⟧} (hF0 : constantCoeff F = 1)
    (hF : derivative (R := ℚ) F = -(F * mk fun k ↦ (𝔚[d, k + 1] : ℚ))) {L N : ℕ} [NeZero L]
    (hN : N ≤ L) :
    X ^ N ∣ (1 - (X : ℚ⟦X⟧) • (𝔸[d, L, ℚ]).map C).det - F ^ (L ^ d) := by
  have hcard : Fintype.card (Fin d → ZMod L) = L ^ d := by simp
  refine X_pow_dvd_sub_of_derivative_eq_mul
    (a := -mk fun k ↦ ((𝔸[d, L, ℚ]) ^ (k + 1)).trace)
    (b := -((L ^ d : ℕ) * mk fun k ↦ (𝔚[d, k + 1] : ℚ))) ?_ ?_ ?_ fun k hk ↦ ?_
  · rw [map_pow, hF0, one_pow, ← coeff_zero_eq_constantCoeff_apply,
      coeff_zero_eq_constantCoeff_apply, RingHom.map_det]
    rw [show (constantCoeff (R := ℚ)).mapMatrix (1 - (X : ℚ⟦X⟧) • (𝔸[d, L, ℚ]).map C) = 1 by
      refine Matrix.ext fun a b ↦ ?_
      simp [Matrix.one_apply, apply_ite (constantCoeff (R := ℚ))]]
    exact det_one
  · rw [derivative_det_one_sub_X_smul, mul_neg]
  · rw [derivative_pow, hF, mul_neg, mul_neg]
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (pow_ne_zero d (NeZero.ne L))
    rw [hm, Nat.succ_sub_one, pow_succ]
    ring
  · rw [map_neg, map_neg, ← map_natCast (C (R := ℚ)), coeff_C_mul, coeff_mk, coeff_mk,
      trace_of_card_step_pow, hcard, card_closed_torus d (by lia : k + 1 < L)]

/-- Two coprime side lengths, so that the coefficients of the walk exponential are integers. -/
private lemma exists_mul_eq_mul_add_one (d k : ℕ) :
    ∃ a b : ℕ, (2 * k + 3) ^ d * a = (2 * k + 3 + 2) ^ d * b + 1 := by
  have hco : Nat.Coprime ((2 * k + 3) ^ d) ((2 * k + 3 + 2) ^ d) := by
    refine Nat.Coprime.pow d d ?_
    rw [Nat.coprime_self_add_right]
    exact Nat.coprime_two_right.2 ⟨k + 1, by lia⟩
  rcases eq_or_ne ((2 * k + 3 + 2) ^ d) 1 with h1 | h1
  · refine ⟨1, (2 * k + 3) ^ d - 1, ?_⟩
    have := Nat.one_le_pow d (2 * k + 3) (by lia)
    rw [h1]
    lia
  · have h2 : 1 < (2 * k + 3 + 2) ^ d := by
      have := Nat.one_le_pow d (2 * k + 3 + 2) (by lia)
      lia
    obtain ⟨a, -, ha⟩ := Nat.exists_mul_mod_eq_one_of_coprime hco h2
    exact ⟨a, (2 * k + 3) ^ d * a / (2 * k + 3 + 2) ^ d, by
      conv_lhs => rw [← Nat.div_add_mod ((2 * k + 3) ^ d * a) ((2 * k + 3 + 2) ^ d), ha]⟩

/-- The coefficients of the walk exponential are integers. -/
private lemma exists_intCast_eq_coeff {F : ℚ⟦X⟧} (hF0 : constantCoeff F = 1)
    (hF : derivative (R := ℚ) F = -(F * mk fun k ↦ (𝔚[d, k + 1] : ℚ))) (k : ℕ) :
    ∃ c : ℤ, (c : ℚ) = coeff k F := by
  have : NeZero (2 * k + 3) := ⟨by lia⟩
  have : NeZero (2 * k + 3 + 2) := ⟨by lia⟩
  set D : (M : ℕ) → [NeZero M] → ℤ⟦X⟧ := fun M _ ↦
    (1 - (X : ℤ⟦X⟧) • (𝔸[d, M, ℤ]).map C).det with hD
  have hmap (M : ℕ) [NeZero M] : PowerSeries.map (Int.castRingHom ℚ) (D M) =
      (1 - (X : ℚ⟦X⟧) • (𝔸[d, M, ℚ]).map C).det := by
    rw [hD, RingHom.map_det]
    congr 1
    refine Matrix.ext fun v w ↦ ?_
    simp [Matrix.one_apply, apply_ite (PowerSeries.map (Int.castRingHom ℚ))]
  have hD1 : constantCoeff (D (2 * k + 3 + 2)) = 1 := by
    rw [hD, RingHom.map_det]
    rw [show (constantCoeff (R := ℤ)).mapMatrix
        (1 - (X : ℤ⟦X⟧) • (𝔸[d, 2 * k + 3 + 2, ℤ]).map C) = 1 by
      refine Matrix.ext fun a b ↦ ?_
      simp [Matrix.one_apply, apply_ite (constantCoeff (R := ℤ))]]
    exact det_one
  obtain ⟨a, b, hab⟩ := exists_mul_eq_mul_add_one d k
  obtain ⟨E, hE⟩ := exists_X_pow_dvd_map_sub_of_pow (Int.castRingHom ℚ) (f := F) (D := D (2 * k +
    3))
    (E := D (2 * k + 3 + 2)) (N := k + 1) hab hD1
    (hmap (2 * k + 3) ▸ X_pow_dvd_det_sub_pow d hF0 hF (L := 2 * k + 3) (by lia))
    (hmap (2 * k + 3 + 2) ▸ X_pow_dvd_det_sub_pow d hF0 hF (L := 2 * k + 3 + 2) (by lia))
  have hc := X_pow_dvd_iff.1 hE k (by lia)
  rw [map_sub, sub_eq_zero, coeff_map] at hc
  exact ⟨coeff k E, hc⟩

/-- **The walk exponential** `exp (-∑ #(closed walks of length k) t ^ k / k)` of the lattice `ℤ ^ d`
has integer coefficients. -/
theorem exists_walk_exponential :
    ∃ Φ : ℤ⟦X⟧, constantCoeff Φ = 1 ∧
      derivative (R := ℤ) Φ = -(Φ * mk fun k ↦ (𝔚[d, k + 1] : ℤ)) := by
  set g : ℚ⟦X⟧ := -mk fun k ↦ (𝔚[d, k] : ℚ) / k with hg
  have hg0 : constantCoeff g = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, hg, map_neg, coeff_mk]
    simp
  have hsub : HasSubst g := HasSubst.of_constantCoeff_zero' hg0
  set F : ℚ⟦X⟧ := (exp ℚ).subst g with hFdef
  have hF0 : constantCoeff F = 1 := by
    rw [hFdef]
    exact (constantCoeff_subst_of_constantCoeff_zero hg0 _).trans (by simp)
  have hF : derivative (R := ℚ) F = -(F * mk fun k ↦ (𝔚[d, k + 1] : ℚ)) := by
    have hdg : derivative (R := ℚ) g = -mk fun k ↦ (𝔚[d, k + 1] : ℚ) := by
      refine PowerSeries.ext fun k ↦ ?_
      rw [hg, map_neg, map_neg, map_neg, coeff_derivative, coeff_mk, coeff_mk, Nat.cast_add_one,
        div_mul_cancel₀ _ (Nat.cast_add_one_ne_zero k)]
    rw [hFdef, derivative_subst hsub, derivative_exp, hdg, mul_neg]
  have hint (k : ℕ) := exists_intCast_eq_coeff d hF0 hF k
  choose c hc using hint
  have hinj : Function.Injective (PowerSeries.map (Int.castRingHom ℚ)) :=
    PowerSeries.map_injective _ Int.cast_injective
  have hΦ : PowerSeries.map (Int.castRingHom ℚ) (mk c) = F := by
    refine PowerSeries.ext fun k ↦ ?_
    simp [hc]
  refine ⟨mk c, Int.cast_injective (α := ℚ) ?_, hinj ?_⟩
  · rw [Int.cast_one, ← hF0, ← hΦ, ← coeff_zero_eq_constantCoeff_apply,
      ← coeff_zero_eq_constantCoeff_apply, coeff_map, eq_intCast]
  · rw [← PowerSeries.derivative_map, map_neg, map_mul, hΦ, hF]
    exact congrArg (fun a ↦ -(F * a)) (PowerSeries.ext fun k ↦ by simp)

/-- The torus of side `L > N` has the even subgraph series `(1 + z ^ 2) ^ (d L ^ d)` times the
`L ^ d`-th power of the walk exponential at `z / (1 + z ^ 2)`, up to order `N`. -/
private lemma X_pow_dvd_sq_sum_even_torus_sub {Φ : ℤ⟦X⟧} (hΦ0 : constantCoeff Φ = 1)
    (hΦ : derivative (R := ℤ) Φ = -(Φ * mk fun k ↦ (𝔚[d, k + 1] : ℤ))) {L N : ℕ} [NeZero L]
    (hN : N ≤ L) :
    X ^ N ∣ 𝔈[fun i ↦ (Pi.single i 1 : Fin d → ZMod L)] ^ 2 -
      ((1 + X ^ 2) ^ d * (PowerSeries.map (Int.castRingHom (ZMod 2)) Φ).subst
        (X * invOfUnit (1 + X ^ 2) 1 : (ZMod 2)⟦X⟧)) ^ (L ^ d) := by
  set w : (ZMod 2)⟦X⟧ := X * invOfUnit (1 + X ^ 2) 1 with hw
  have hsub : HasSubst w := HasSubst.of_constantCoeff_zero' (by simp [hw])
  set ψ : ℤ⟦X⟧ →+* ℚ⟦X⟧ := PowerSeries.map (Int.castRingHom ℚ) with hψ
  set ρ : ℤ⟦X⟧ →+* (ZMod 2)⟦X⟧ := PowerSeries.map (Int.castRingHom (ZMod 2)) with hρ
  set D : ℤ⟦X⟧ := (1 - (X : ℤ⟦X⟧) • (𝔸[d, L, ℤ]).map C).det with hD
  have hmap (R : Type) [CommRing R] :
      PowerSeries.map (Int.castRingHom R) D = (1 - (X : R⟦X⟧) • (𝔸[d, L, R]).map C).det := by
    rw [hD, RingHom.map_det]
    congr 1
    refine Matrix.ext fun v v' ↦ ?_
    simp [Matrix.one_apply, apply_ite (PowerSeries.map (Int.castRingHom R))]
  have hQ : X ^ N ∣ ψ D - ψ Φ ^ (L ^ d) := by
    rw [hψ, hmap ℚ]
    refine X_pow_dvd_det_sub_pow d ?_ ?_ hN
    · rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply, hΦ0,
        map_one]
    · rw [PowerSeries.derivative_map, hΦ, map_neg, map_mul]
      exact congrArg (fun a ↦ -(PowerSeries.map (Int.castRingHom ℚ) Φ * a))
        (PowerSeries.ext fun k ↦ by simp)
  have hZ : X ^ N ∣ D - Φ ^ (L ^ d) := by
    rw [X_pow_dvd_iff] at hQ ⊢
    refine fun k hk ↦ Int.cast_injective (α := ℚ) ?_
    have := hQ k hk
    rw [← map_pow, ← map_sub, hψ, coeff_map] at this
    simpa using this
  have h2 : w ^ N ∣ (ρ D).subst w - ((ρ Φ).subst w) ^ (L ^ d) := by
    have h := map_dvd ρ hZ
    rw [map_pow, map_sub, map_pow, hρ, map_X, ← hρ] at h
    have h' := map_dvd (substAlgHom hsub) h
    rwa [map_pow, map_sub, map_pow, substAlgHom_X, coe_substAlgHom hsub] at h'
  have h3 : X ^ N ∣ (ρ D).subst w - ((ρ Φ).subst w) ^ (L ^ d) :=
    (pow_dvd_pow_of_dvd (Dvd.intro _ hw.symm) N).trans h2
  have hcard : Fintype.card (Fin d → ZMod L) = L ^ d := by simp
  rw [sq_sum_even_cayley (fun i ↦ (Pi.single i 1 : Fin d → ZMod L)), hcard, Fintype.card_fin, ←
    hw, ← hmap (ZMod 2), ← hρ,
    mul_pow,
    ← pow_mul, mul_comm d, ← mul_sub]
  exact h3.mul_left _

/-- A series which agrees with a square over `F₂` up to order `n + 1` has derivative zero up to
order `n`. -/
private lemma X_pow_dvd_derivative_of_sq {f g : (ZMod 2)⟦X⟧} {n : ℕ} (h : X ^ (n + 1) ∣ f ^ 2 - g) :
    X ^ n ∣ derivative (R := ZMod 2) g := by
  have : CharP (ZMod 2)⟦X⟧ 2 := charP_of_injective_ringHom C_injective 2
  have hf : derivative (R := ZMod 2) (f ^ 2) = 0 := by
    rw [derivative_pow, show ((2 : ℕ) : (ZMod 2)⟦X⟧) = 0 from CharP.cast_eq_zero _ 2, zero_mul,
      zero_mul]
  obtain ⟨q, hq⟩ := h
  have h' := congrArg (derivative (R := ZMod 2)) hq
  rw [map_sub, hf, zero_sub, (derivative (R := ZMod 2)).leibniz, derivative_pow, derivative_X,
    mul_one] at h'
  rw [← neg_neg (derivative (R := ZMod 2) g), h']
  have h3 : X ^ n ∣ (X : (ZMod 2)⟦X⟧) ^ (n + 1) := pow_dvd_pow _ (by lia)
  have h4 : X ^ n ∣ (X : (ZMod 2)⟦X⟧) ^ (n + 1 - 1) := pow_dvd_pow _ (by lia)
  exact (dvd_add (h3.mul_right _) ((h4.mul_left _).mul_left _)).neg_right

/-- **The even subgraph series of the periodic lattice modulo two** (Li, Li, Qi and Sun,
Proposition 4.2). There is `G` with `G ^ 2 = (1 + z ^ 2) ^ d Φ (z / (1 + z ^ 2))`, and the series
of the torus of odd side `L > 2 N` is `G ^ (L ^ d)` up to order `N`. -/
theorem exists_sq_eq_walk_exponential {Φ : ℤ⟦X⟧} (hΦ0 : constantCoeff Φ = 1)
    (hΦ : derivative (R := ℤ) Φ = -(Φ * mk fun k ↦ (𝔚[d, k + 1] : ℤ))) :
    ∃ G : (ZMod 2)⟦X⟧, constantCoeff G = 1 ∧
      G ^ 2 = (1 + X ^ 2) ^ d * (PowerSeries.map (Int.castRingHom (ZMod 2)) Φ).subst
        (X * invOfUnit (1 + X ^ 2) 1 : (ZMod 2)⟦X⟧) ∧
      ∀ (N L : ℕ) [NeZero L], Odd L → 2 * N < L →
        X ^ N ∣ 𝔈[fun i ↦ (Pi.single i 1 : Fin d → ZMod L)] - G ^ (L ^ d) := by
  have : CharP (ZMod 2)⟦X⟧ 2 := charP_of_injective_ringHom C_injective 2
  set Z : (ZMod 2)⟦X⟧ := (1 + X ^ 2) ^ d * (PowerSeries.map (Int.castRingHom (ZMod 2)) Φ).subst
    (X * invOfUnit (1 + X ^ 2) 1 : (ZMod 2)⟦X⟧) with hZ
  have hZ0 : constantCoeff Z = 1 := by
    have h : constantCoeff (PowerSeries.map (Int.castRingHom (ZMod 2)) Φ) = 1 := by
      rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply, hΦ0,
        map_one]
    have h' : constantCoeff ((PowerSeries.map (Int.castRingHom (ZMod 2)) Φ).subst
        (X * invOfUnit (1 + X ^ 2) 1 : (ZMod 2)⟦X⟧)) = 1 :=
      (constantCoeff_subst_of_constantCoeff_zero
        (by rw [map_mul]; exact mul_eq_zero_of_left constantCoeff_X _) _).trans (by simp [h])
    rw [hZ, map_mul, h']
    simp
  have hodd {m : ℕ} (hm : Odd m) : (m : (ZMod 2)⟦X⟧) = 1 := by
    obtain ⟨j, rfl⟩ := hm
    simp [CharTwo.two_eq_zero]
  -- `Z` is a series in `X ^ 2`, because its odd powers are squares up to any order
  have hder : derivative (R := ZMod 2) Z = 0 := by
    refine PowerSeries.ext fun n ↦ ?_
    have : NeZero (2 * n + 3) := ⟨by lia⟩
    have hm : Odd ((2 * n + 3) ^ d) := Odd.pow ⟨n + 1, by lia⟩
    have h := X_pow_dvd_sq_sum_even_torus_sub d hΦ0 hΦ (L := 2 * n + 3) (N := n + 2) (by lia)
    rw [← hZ] at h
    have h' := X_pow_dvd_derivative_of_sq h
    rw [derivative_pow, hodd hm, one_mul] at h'
    have hu : IsUnit (Z ^ ((2 * n + 3) ^ d - 1)) :=
      (isUnit_iff_constantCoeff.2 (by simp [hZ0])).pow _
    simpa using X_pow_dvd_iff.1 (hu.dvd_mul_left.1 h') n (by lia)
  obtain ⟨G, hGZ⟩ := exists_sq_eq_of_derivative_eq_zero hder
  have hG0 : constantCoeff G = 1 := by
    have h : constantCoeff G ^ 2 = 1 := by rw [← map_pow, hGZ, hZ0]
    revert h
    generalize constantCoeff G = c
    revert c
    decide
  refine ⟨G, hG0, hGZ, fun N L _ hLodd hN ↦ X_pow_dvd_sub_of_sq ?_⟩
  have h := X_pow_dvd_sq_sum_even_torus_sub d hΦ0 hΦ (L := L) (N := 2 * N) (by lia)
  rwa [← hZ, ← hGZ, pow_right_comm] at h

end Torus
end Ising
