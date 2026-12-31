/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.LinearAlgebra.Matrix.CharTwoMatching
public import Mathlib.Algebra.Polynomial.Eval.Coeff
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.Algebra.Field.ZMod

/-!
# The even subgraph polynomial modulo two is a determinant

A finite multigraph, loops and multiple edges allowed, is a finite set `H` of half-edges with a
fixed point free involution `σ`, pairing the two halves of an edge, and a map `ι : H → V` sending
a half-edge to its vertex. An even subgraph is a `σ`-stable set `A` of half-edges meeting every
vertex an even number of times; it has `#A / 2` edges, so `∑ z ^ #A` is the square, in
characteristic two, of the even subgraph polynomial `∑ z ^ (#edges)`.

## Main results

* `Matrix.det_halfEdge_eq_sum_even`: in characteristic two this square is the determinant of the
  half-edge matrix `[k = σ h] + z * ([ι h = ι k] + [h = k])`.
* `Matrix.det_halfEdge_eq_sum_prod`: the same with weights on the half-edges, so that the edges may
  carry arbitrary weights.
* `Matrix.pow_mul_sum_even_eq_det_vertex`: it is also given by the determinant of
  `(1 + z ^ 2) + z * A + z ^ 2 * Δ`, with `A` the adjacency and `Δ` the degree matrix on the
  vertices: the determinant of the Ihara–Bass formula, modulo two.

## References

* Li, Li, Qi and Sun, *Differential transcendence and non-holonomicity of the three-dimensional
  Ising model*, arXiv:2612.02396, Proposition 4.2 and equation (4.3), for finite simple graphs.
-/

public section

open Finset Equiv Polynomial

namespace Matrix

variable {H V R : Type*} [Fintype H] [DecidableEq H] [Fintype V] [DecidableEq V] [CommRing R]
  (σ : Perm H) (ι : H → V)

-- the perfect matchings of `S`
local macro "𝔐[" S:term "]" : term =>
  `(Finset.filter (fun τ : Equiv.Perm _ ↦ (∀ h, τ (τ h) = h) ∧ ∀ h, τ h = h ↔ h ∉ $S)
    Finset.univ)

-- the half-edge matrix of `σ` with weight `z`
local macro "𝕄[" z:term "]" : term =>
  `(Matrix.of fun h k ↦ (if k = σ h then (1 : _) else 0) +
    $z * ((if ι h = ι k then 1 else 0) + if h = k then 1 else 0))

/-- The weight of the pairs of a matching of `S` is the weight of `S`. -/
private lemma prod_sq_eq_prod_filter_lt [LinearOrder H] (w : H → R) {S : Finset H} {τ : Perm H}
    (hτm : τ ∈ 𝔐[S]) :
    ∏ h ∈ S with h < τ h, (w h * w (τ h)) ^ 2 = ∏ h ∈ S, w h ^ 2 := by
  have hτ := (mem_filter.1 hτm).2
  have hS (h : H) : τ h ∈ S ↔ h ∈ S := by
    rw [← not_iff_not, ← hτ.2, ← hτ.2, hτ.1, eq_comm]
  have hτw : ∏ h ∈ S, w (τ h) = ∏ h ∈ S, w h := prod_equiv τ (fun h ↦ (hS h).symm) fun _ _ ↦ rfl
  calc ∏ h ∈ S with h < τ h, (w h * w (τ h)) ^ 2
      = ∏ h ∈ S, w h * w (τ h) := by
        rw [prod_pow, ← Perm.prod_eq_prod_filter_lt_sq hτm (fun h ↦ w h * w (τ h))
          fun h ↦ by rw [hτ.1, mul_comm]]
    _ = ∏ h ∈ S, w h ^ 2 := by rw [prod_mul_distrib, hτw, ← sq, prod_pow]

/-- The matchings which pair along the edges: one if the set is `σ`-stable and none otherwise. -/
private lemma sum_matchings_edges [LinearOrder H] (hσ : ∀ h, σ (σ h) = h) (hfix : ∀ h, σ h ≠ h)
    (S : Finset H) :
    ∑ τ ∈ 𝔐[S], ∏ h ∈ S with h < τ h, (if τ h = σ h then (1 : R) else 0) =
      if ∀ h ∈ S, σ h ∈ S then 1 else 0 := by
  have hterm (τ : Perm H) (hτ : τ ∈ 𝔐[S]) :
      ∏ h ∈ S with h < τ h, (if τ h = σ h then (1 : R) else 0) =
        if ∀ h ∈ S, τ h = σ h then 1 else 0 := by
    have hm := (mem_filter.1 hτ).2
    have key : (∀ h ∈ {h ∈ S | h < τ h}, τ h = σ h) ↔ ∀ h ∈ S, τ h = σ h := by
      refine ⟨fun h x hx ↦ ?_, fun h x hx ↦ h x (mem_filter.1 hx).1⟩
      have hne : τ x ≠ x := fun e ↦ (hm.2 x).1 e hx
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · have hxS : τ x ∈ S := by
          by_contra hc
          have h1 := (hm.2 (τ x)).2 hc
          rw [hm.1] at h1
          exact hne h1.symm
        have := h (τ x) (mem_filter.2 ⟨hxS, by rwa [hm.1]⟩)
        rw [hm.1] at this
        conv_rhs => rw [this]
        rw [hσ]
      · exact h x (mem_filter.2 ⟨hx, hlt⟩)
    rw [prod_boole]
    simp only [key]
  rw [sum_congr rfl hterm, sum_boole, filter_filter]
  split_ifs with hS
  · have hinv : Function.Involutive fun h ↦ if h ∈ S then σ h else h := fun h ↦ by
      by_cases hh : h ∈ S
      · simp [hh, hS h hh, hσ]
      · simp [hh]
    refine (congrArg Nat.cast (card_eq_one.2 ⟨hinv.toPerm _, ?_⟩)).trans Nat.cast_one
    ext τ
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    refine ⟨fun h ↦ Perm.ext fun x ↦ ?_, ?_⟩
    · change τ x = if x ∈ S then σ x else x
      split_ifs with hx
      · exact h.2 x hx
      · exact (h.1.2 x).2 hx
    · rintro rfl
      refine ⟨⟨hinv, fun x ↦ ?_⟩, fun x hx ↦ ite_eq_left hx⟩
      change (if x ∈ S then σ x else x) = x ↔ x ∉ S
      by_cases hx : x ∈ S <;> simp [hx, hfix]
  · rw [filter_false_of_mem, card_empty, Nat.cast_zero]
    rintro τ - ⟨hτ, hτσ⟩
    refine hS fun x hx ↦ ?_
    rw [← hτσ x hx]
    by_contra hc
    have h1 := (hτ.2 (τ x)).2 hc
    rw [hτ.1] at h1
    exact (hτ.2 x).1 h1.symm hx

/-- The matchings which pair within the vertices: they count the even sets. -/
private lemma sum_matchings_vertices [LinearOrder H] [CharP R 2] (z : R) (S : Finset H) :
    ∑ τ ∈ 𝔐[S], ∏ h ∈ S with h < τ h, (z ^ 2 * if ι h = ι (τ h) then 1 else 0) =
      if ∀ v, Even #{h ∈ S | ι h = v} then z ^ #S else 0 := by
  have hterm (τ : Perm H) (hτ : τ ∈ 𝔐[S]) :
      ∏ h ∈ S with h < τ h, (z ^ 2 * if ι h = ι (τ h) then 1 else 0) =
        if ∀ h, ι (τ h) = ι h then z ^ #S else 0 := by
    have hm := (mem_filter.1 hτ).2
    have hz : (∏ _h ∈ S with _h < τ _h, z ^ 2) = z ^ #S := by
      rw [prod_pow, ← Perm.prod_eq_prod_filter_lt_sq hτ (fun _ ↦ z) fun _ ↦ rfl, prod_const]
    have key : (∀ h ∈ {h ∈ S | h < τ h}, ι h = ι (τ h)) ↔ ∀ h, ι (τ h) = ι h := by
      refine ⟨fun h x ↦ ?_, fun h x _ ↦ (h x).symm⟩
      rcases lt_trichotomy x (τ x) with hlt | heq | hlt
      · have hxS : x ∈ S := by
          by_contra hc
          exact hlt.ne ((hm.2 x).2 hc).symm
        exact (h x (mem_filter.2 ⟨hxS, hlt⟩)).symm
      · rw [← heq]
      · have hxS : τ x ∈ S := by
          by_contra hc
          have h1 := (hm.2 (τ x)).2 hc
          rw [hm.1] at h1
          exact hlt.ne' h1
        have := h (τ x) (mem_filter.2 ⟨hxS, by rwa [hm.1]⟩)
        rwa [hm.1] at this
    rw [prod_mul_distrib, hz, prod_boole]
    simp only [key, mul_ite, mul_one, mul_zero]
  rw [sum_congr rfl hterm, ← sum_filter, sum_const, nsmul_eq_mul]
  refine (congrArg (· * z ^ #S) (Perm.natCast_card_matchings_fibers (R := R) ι S)).trans ?_
  split_ifs <;> simp

/-- The matchings within the vertices on `A` and along the edges on the rest contribute exactly
when `A` is an even subgraph. -/
private lemma sum_matchings_mul_sum_matchings [LinearOrder H] [CharP R 2]
    (hσ : ∀ h, σ (σ h) = h) (hfix : ∀ h, σ h ≠ h) (z : R) (A : Finset H) :
    (∑ τ ∈ 𝔐[A], ∏ h ∈ A with h < τ h, (z ^ 2 * if ι h = ι (τ h) then (1 : R) else 0)) *
        (∑ τ ∈ 𝔐[univ \ A], ∏ h ∈ univ \ A with h < τ h, if τ h = σ h then (1 : R) else 0) =
      if (∀ h ∈ A, σ h ∈ A) ∧ ∀ v, Even #{h ∈ A | ι h = v} then z ^ #A else 0 := by
  have hcompl : (∀ h ∈ univ \ A, σ h ∈ univ \ A) ↔ ∀ h ∈ A, σ h ∈ A := by
    simp only [mem_sdiff, mem_univ, true_and]
    refine ⟨fun h x hx ↦ by_contra fun hc ↦ h _ hc (by rwa [hσ]), fun h x hx hc ↦ hx ?_⟩
    have := h _ hc
    rwa [hσ] at this
  rw [sum_matchings_vertices ι, sum_matchings_edges σ hσ hfix]
  simp only [hcompl, ite_and]
  split_ifs <;> simp

/-- **The even subgraph polynomial squared is a determinant, with weights on the half-edges.** In
characteristic two, with the weight `z * w h * w k` on the pairs of half-edges at a common vertex,
the determinant of the half-edge matrix is the sum of `z ^ #A * ∏ h ∈ A, w h ^ 2` over the even
subgraphs `A`. -/
theorem det_halfEdge_eq_sum_prod [CharP R 2] (hσ : ∀ h, σ (σ h) = h) (hfix : ∀ h, σ h ≠ h)
    (z : R) (w : H → R) :
    (Matrix.of fun h k ↦ (if k = σ h then 1 else 0) +
      z * (w h * w k) * ((if ι h = ι k then 1 else 0) + if h = k then 1 else 0)).det =
      ∑ A : Finset H with (∀ h ∈ A, σ h ∈ A) ∧ ∀ v, Even #{h ∈ A | ι h = v},
        z ^ #A * ∏ h ∈ A, w h ^ 2 := by
  classical
  let : LinearOrder H := LinearOrder.lift' (Fintype.equivFin H) (Fintype.equivFin H).injective
  set M : Matrix H H R := Matrix.of fun h k ↦ (if k = σ h then 1 else 0) +
    z * (w h * w k) * ((if ι h = ι k then 1 else 0) + if h = k then 1 else 0) with hM
  have hsymm : M.IsSymm := by
    refine IsSymm.ext fun h k ↦ ?_
    have h1 : h = σ k ↔ k = σ h := ⟨fun e ↦ by rw [e, hσ], fun e ↦ by rw [e, hσ]⟩
    simp only [hM, of_apply, h1, eq_comm (a := ι k), eq_comm (a := k) (b := h), mul_comm (w k)]
  have hdiag (h : H) : M h h = 0 := by
    simp [hM, (hfix h).symm, CharTwo.add_self_eq_zero]
  rw [det_eq_sum_matchings _ hsymm hdiag]
  have hterm (τ : Perm H) (hτ : τ ∈ 𝔐[(univ : Finset H)]) :
      ∏ h, M (τ h) h = ∏ h with h < τ h,
        ((z ^ 2 * (w h * w (τ h)) ^ 2 * if ι h = ι (τ h) then 1 else 0) +
          if τ h = σ h then 1 else 0) := by
    have hm := (mem_filter.1 hτ).2
    have hne (h : H) : τ h ≠ h := fun e ↦ (hm.2 h).1 e (mem_univ h)
    have h1 (h : H) : M (τ h) h = M h (τ h) := hsymm.apply _ _
    rw [prod_congr rfl fun h _ ↦ h1 h,
      Perm.prod_eq_prod_filter_lt_sq hτ (fun h ↦ M h (τ h)) fun h ↦ by rw [hm.1, h1],
      ← prod_pow]
    refine prod_congr rfl fun h _ ↦ ?_
    rw [hM, of_apply, ite_eq_right (hne h).symm, add_zero, CharTwo.add_sq, mul_pow, mul_pow,
      add_comm]
    congr 1 <;> split_ifs <;> simp
  rw [sum_congr rfl hterm, Perm.sum_matchings_prod_add
    (fun x y ↦ z ^ 2 * (w x * w y) ^ 2 * if ι x = ι y then 1 else 0)
    (fun x y ↦ if y = σ x then 1 else 0), powerset_univ, sum_filter]
  refine sum_congr rfl fun A _ ↦ ?_
  have hA : ∀ τ ∈ 𝔐[A],
      ∏ h ∈ A with h < τ h, (z ^ 2 * (w h * w (τ h)) ^ 2 * if ι h = ι (τ h) then 1 else 0) =
        (∏ h ∈ A, w h ^ 2) *
          ∏ h ∈ A with h < τ h, (z ^ 2 * if ι h = ι (τ h) then 1 else 0) := by
    intro τ hτ
    rw [← prod_sq_eq_prod_filter_lt w hτ, ← prod_mul_distrib]
    exact prod_congr rfl fun h _ ↦ by ring
  rw [sum_congr rfl hA, ← mul_sum, mul_assoc, sum_matchings_mul_sum_matchings σ ι hσ hfix z A,
    mul_ite, mul_zero, mul_comm]

/-- **The even subgraph polynomial squared is a determinant** (Li, Li, Qi and Sun, Proposition 4.2,
here for multigraphs). In characteristic two the determinant of the half-edge matrix is the sum of
`z ^ #A` over the even subgraphs `A`. -/
theorem det_halfEdge_eq_sum_even [CharP R 2] (hσ : ∀ h, σ (σ h) = h) (hfix : ∀ h, σ h ≠ h)
    (z : R) :
    (𝕄[z]).det = ∑ A : Finset H with (∀ h ∈ A, σ h ∈ A) ∧ ∀ v, Even #{h ∈ A | ι h = v},
      z ^ #A := by
  simpa using det_halfEdge_eq_sum_prod σ ι hσ hfix z 1

/-- A square root of `(1 + X ^ 2)` times the identity, of even size `2 * e`, has determinant
`(1 + X ^ 2) ^ e`. -/
private lemma det_of_mul_self_eq_scalar {P : Matrix H H (ZMod 2)[X]}
    (hP : P * P = scalar H (1 + X ^ 2)) {e : ℕ} (he : Fintype.card H = 2 * e) :
    P.det = (1 + X ^ 2) ^ e := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine CharTwo.sq_injective ?_
  change P.det ^ 2 = ((1 + X ^ 2) ^ e) ^ 2
  rw [sq, ← det_mul, hP, scalar_apply, det_diagonal, prod_const, card_univ, he, ← pow_mul,
    mul_comm]

omit [Fintype V] in
/-- Conjugating the half-edge pairing by the incidence matrix gives the adjacency and degree
matrices. -/
private lemma incidence_mul_smul_mul_transpose :
    (Matrix.of fun v h ↦ if ι h = v then 1 else 0 : Matrix V H (ZMod 2)[X]) *
        ((X : (ZMod 2)[X]) •
          (((Matrix.of fun h k ↦ if k = σ h then 1 else 0 : Matrix H H (ZMod 2)[X]) +
            scalar H X) *
          (Matrix.of fun v h ↦ if ι h = v then 1 else 0 : Matrix V H (ZMod 2)[X])ᵀ)) =
      Matrix.of fun v w : V ↦ X * (#{h | ι h = v ∧ ι (σ h) = w} : (ZMod 2)[X]) +
        X ^ 2 * if v = w then (#{h | ι h = v} : (ZMod 2)[X]) else 0 := by
  set B : Matrix H H (ZMod 2)[X] := Matrix.of fun h k ↦ if k = σ h then 1 else 0 with hB
  set U : Matrix V H (ZMod 2)[X] := Matrix.of fun v h ↦ if ι h = v then 1 else 0 with hU
  have hUBU (v w : V) : (U * (B * Uᵀ)) v w = #{h | ι h = v ∧ ι (σ h) = w} := by
    change ∑ h, (if ι h = v then (1 : (ZMod 2)[X]) else 0) * (B * Uᵀ) h w = _
    rw [← sum_boole]
    refine sum_congr rfl fun h _ ↦ ?_
    rw [show (B * Uᵀ) h w = Uᵀ (σ h) w by simp [hB, Matrix.mul_apply], transpose_apply, hU,
      of_apply, ite_zero_mul_ite_zero, mul_one]
  have hUU (v w : V) : (U * Uᵀ) v w = if v = w then (#{h | ι h = v} : (ZMod 2)[X]) else 0 := by
    change ∑ h, (if ι h = v then (1 : (ZMod 2)[X]) else 0) * (if ι h = w then 1 else 0) = _
    simp only [ite_zero_mul_ite_zero, mul_one]
    rw [sum_boole]
    split_ifs with hvw
    · simp [hvw]
    · rw [filter_false_of_mem fun h _ hh ↦ hvw (hh.1.symm.trans hh.2), card_empty, Nat.cast_zero]
  have h1 : (B + scalar H X) * Uᵀ = B * Uᵀ + (X : (ZMod 2)[X]) • Uᵀ := by
    rw [Matrix.add_mul, scalar_apply, ← smul_eq_diagonal_mul]
  refine Matrix.ext fun v w ↦ ?_
  rw [h1, Matrix.mul_smul, Matrix.mul_add, Matrix.mul_smul, Matrix.smul_apply, Matrix.add_apply,
    Matrix.smul_apply, hUBU, hUU, of_apply, smul_eq_mul, smul_eq_mul]
  ring

/-- The half-edge matrix is the pairing plus `X` times the identity and the incidence square. -/
private lemma halfEdge_eq_add_smul :
    (𝕄[(X : (ZMod 2)[X])] : Matrix H H (ZMod 2)[X]) =
      ((Matrix.of fun h k ↦ if k = σ h then 1 else 0) + scalar H X) +
        (X : (ZMod 2)[X]) •
          ((Matrix.of fun v h ↦ if ι h = v then 1 else 0 : Matrix V H (ZMod 2)[X])ᵀ *
            (Matrix.of fun v h ↦ if ι h = v then 1 else 0 : Matrix V H (ZMod 2)[X])) := by
  refine Matrix.ext fun h k ↦ ?_
  set U : Matrix V H (ZMod 2)[X] := Matrix.of fun v h ↦ if ι h = v then 1 else 0 with hU
  have hC : (Uᵀ * U) h k = if ι h = ι k then 1 else 0 := by
    change ∑ v : V, (if ι h = v then (1 : (ZMod 2)[X]) else 0) * (if ι k = v then 1 else 0) = _
    simp [eq_comm]
  rw [of_apply, Matrix.add_apply, Matrix.smul_apply, hC, Matrix.add_apply, scalar_apply,
    diagonal_apply, of_apply, smul_eq_mul]
  split_ifs <;> ring

/-- The half-edge determinant over the vertices, over the polynomial ring of characteristic two. -/
private lemma pow_mul_det_halfEdge_X (hσ : ∀ h, σ (σ h) = h) {e : ℕ}
    (he : Fintype.card H = 2 * e) :
    (1 + X ^ 2 : (ZMod 2)[X]) ^ Fintype.card V * (𝕄[(X : (ZMod 2)[X])]).det =
      (1 + X ^ 2) ^ e * (Matrix.of fun v w : V ↦ (if v = w then 1 + X ^ 2 else 0) +
        X * (#{h | ι h = v ∧ ι (σ h) = w} : (ZMod 2)[X]) +
        X ^ 2 * if v = w then (#{h | ι h = v} : (ZMod 2)[X]) else 0).det := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  set l : (ZMod 2)[X] := 1 + X ^ 2 with hl
  set B : Matrix H H (ZMod 2)[X] := Matrix.of fun h k ↦ if k = σ h then 1 else 0 with hB
  set U : Matrix V H (ZMod 2)[X] := Matrix.of fun v h ↦ if ι h = v then 1 else 0 with hU
  set P : Matrix H H (ZMod 2)[X] := B + scalar H X with hP
  have hBmul (M : Matrix H H (ZMod 2)[X]) (h k : H) : (B * M) h k = M (σ h) k := by
    simp [hB, Matrix.mul_apply]
  have hPP : P * P = scalar H l := by
    have hBB : B * B = 1 := by
      refine Matrix.ext fun h k ↦ ?_
      rw [hBmul, Matrix.one_apply]
      simp [hB, hσ, eq_comm]
    have h2 : B * scalar H X + B * scalar H X = 0 :=
      Matrix.ext fun _ _ ↦ CharTwo.add_self_eq_zero _
    rw [hP, add_mul, mul_add, mul_add, hBB, (scalar_commute X (fun _ ↦ Commute.all _ _) B).eq,
      ← map_mul, hl, ← sq, map_add, map_one, add_assoc, ← add_assoc (B * scalar H X),
      h2, zero_add]
  have hdetP : P.det = l ^ e := det_of_mul_self_eq_scalar hPP he
  have hM : (𝕄[(X : (ZMod 2)[X])] : Matrix H H (ZMod 2)[X]) =
      P + (X : (ZMod 2)[X]) • (Uᵀ * U) :=
    halfEdge_eq_add_smul σ ι
  have hPM : P * (𝕄[(X : (ZMod 2)[X])] : Matrix H H (ZMod 2)[X]) =
      scalar H l + (X : (ZMod 2)[X]) • (P * Uᵀ) * U := by
    rw [hM, mul_add, hPP, Matrix.mul_smul, ← Matrix.mul_assoc, Matrix.smul_mul]
  have hUPU : U * ((X : (ZMod 2)[X]) • (P * Uᵀ)) = Matrix.of fun v w : V ↦
      X * (#{h | ι h = v ∧ ι (σ h) = w} : (ZMod 2)[X]) +
        X ^ 2 * if v = w then (#{h | ι h = v} : (ZMod 2)[X]) else 0 :=
    incidence_mul_smul_mul_transpose σ ι
  have hchar := congrArg (Polynomial.eval l) (charpoly_mul_comm' ((X : (ZMod 2)[X]) • (P * Uᵀ)) U)
  simp only [eval_mul, eval_pow, eval_X, eval_charpoly, sub_eq_add_of_charTwo] at hchar
  rw [← hPM, det_mul, hdetP, hUPU] at hchar
  have hsum : scalar V l + (Matrix.of fun v w : V ↦
        X * (#{h | ι h = v ∧ ι (σ h) = w} : (ZMod 2)[X]) +
          X ^ 2 * if v = w then (#{h | ι h = v} : (ZMod 2)[X]) else 0) =
      Matrix.of fun v w : V ↦ (if v = w then l else 0) +
        X * (#{h | ι h = v ∧ ι (σ h) = w} : (ZMod 2)[X]) +
        X ^ 2 * if v = w then (#{h | ι h = v} : (ZMod 2)[X]) else 0 := by
    refine Matrix.ext fun v w ↦ ?_
    rw [Matrix.add_apply, of_apply, of_apply, scalar_apply, diagonal_apply, add_assoc]
  rw [hsum, he, two_mul, pow_add, mul_assoc] at hchar
  have hne : l ^ e ≠ 0 := pow_ne_zero _ fun h ↦ by
    have := congrArg (Polynomial.eval 0) h
    simp [hl] at this
  exact mul_left_cancel₀ hne (by rw [← hchar]; ring)

/-- **The even subgraph polynomial modulo two over the vertices** (Li, Li, Qi and Sun, equation
(4.3), here for multigraphs). With `e` edges, adjacency matrix `A` and degree matrix `Δ`,
`(1 + z ^ 2) ^ #V * ∑ z ^ #A = (1 + z ^ 2) ^ e * det ((1 + z ^ 2) + z A + z ^ 2 Δ)`. -/
theorem pow_mul_sum_even_eq_det_vertex [CharP R 2] (hσ : ∀ h, σ (σ h) = h)
    (hfix : ∀ h, σ h ≠ h) {e : ℕ} (he : Fintype.card H = 2 * e) (z : R) :
    (1 + z ^ 2) ^ Fintype.card V *
        ∑ A : Finset H with (∀ h ∈ A, σ h ∈ A) ∧ ∀ v, Even #{h ∈ A | ι h = v}, z ^ #A =
      (1 + z ^ 2) ^ e * (Matrix.of fun v w : V ↦ (if v = w then 1 + z ^ 2 else 0) +
        z * (#{h | ι h = v ∧ ι (σ h) = w} : R) +
        z ^ 2 * if v = w then (#{h | ι h = v} : R) else 0).det := by
  let φ : (ZMod 2)[X] →+* R := eval₂RingHom (ZMod.castHom dvd_rfl R) z
  have hφ : φ X = z := eval₂_X _ _
  have h := congrArg φ (pow_mul_det_halfEdge_X σ ι hσ (V := V) he)
  rw [← det_halfEdge_eq_sum_even σ ι hσ hfix z]
  simp only [map_mul, map_pow, map_add, map_one, hφ, φ.map_det] at h
  convert h using 3
  · refine Matrix.ext fun a b ↦ ?_
    simp [hφ, apply_ite φ]
  · refine Matrix.ext fun v w ↦ ?_
    simp [hφ, apply_ite φ, map_natCast]

end Matrix
