/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Sym.Sym2
public import Mathlib.Order.Interval.Finset.Defs
import TauCeti.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.Group.Nat
import Mathlib.Order.Interval.Finset.Fin

/-!
# Shortest-path routing on the hypercube

The vertices of the hypercube are the functions `ι → Bool` on a finite linearly ordered set `ι`. A
packet travels from `u` to `v` by changing the coordinates with `u j ≠ v j` in increasing order.
Each vertex `u` sends one packet to `σ u`. The congestion of an edge is the number of routes that
use it.

If `σ` is injective, then each edge has a congestion of at most `2 ^ ⌈n / 2⌉` in dimension `n`, and
some permutation `σ` attains this value. So a deterministic choice of the routes can lead to an
exponential delay. On the other hand, the average over all targets is small: among all pairs of
vertices, exactly `2 ^ n` have a route through a given edge.

## Main definition

* `HypercubeRouting.Crosses u v i x`: the route from `u` to `v` uses the edge in direction `i` at
  the vertex `x`.

## Main results

* `HypercubeRouting.crosses_iff`: the edge joins two consecutive vertices of the route.
* `HypercubeRouting.card_crosses_le`, `HypercubeRouting.exists_perm_card_crosses_eq`: the largest
  congestion over all permutations and edges is `2 ^ ⌈n / 2⌉`.
* `HypercubeRouting.sum_card_crosses`: the number of pairs whose route uses a given edge.

## References

* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities*, Oxford University Press
  (2013), Example 3.16 and Exercise 3.14.
* L. G. Valiant, *A scheme for fast parallel communication*, SIAM J. Comput. 11 (1982).
-/

open Finset Function

public section

namespace HypercubeRouting

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

/-- The route from `u` to `v` which changes the coordinates with `u j ≠ v j` in increasing order
**uses the edge** between `x` and the vertex that differs from `x` in the coordinate `i`. At the
time of the step `i` the coordinates below `i` have the values of `v`, and those above `i` still
have the values of `u`. The value `x i` plays no role, because the edge has no direction. -/
def Crosses (u v : ι → Bool) (i : ι) (x : ι → Bool) : Prop :=
  u i ≠ v i ∧ (∀ j, j < i → v j = x j) ∧ ∀ j, i < j → u j = x j

omit [Fintype ι] in
/-- The definition of `HypercubeRouting.Crosses`. -/
theorem crosses_def {u v : ι → Bool} {i : ι} {x : ι → Bool} : Crosses u v i x ↔
    u i ≠ v i ∧ (∀ j, j < i → v j = x j) ∧ ∀ j, i < j → u j = x j := Iff.rfl

instance (u v : ι → Bool) (i : ι) (x : ι → Bool) : Decidable (Crosses u v i x) :=
  decidable_of_iff _ crosses_def.symm

omit [Fintype ι] in
/-- **The route uses the edge `{x, xⁱ}`** exactly when this edge joins the two vertices of the route
before and after the step `i`. If `u i = v i`, then these two vertices are equal. -/
theorem crosses_iff {u v : ι → Bool} {i : ι} {x : ι → Bool} :
    Crosses u v i x ↔
      s(fun j ↦ if j < i then v j else u j, fun j ↦ if j ≤ i then v j else u j) =
        s(x, update x i (!x i)) := by
  rw [crosses_def, Sym2.eq_iff]
  constructor
  · rintro ⟨h1, h2, h3⟩
    have hv : v i = !u i := Bool.eq_not_of_ne h1.symm
    rcases Bool.eq_or_eq_not (u i) (x i) with h | h
    · refine Or.inl ⟨funext fun j ↦ ?_, funext fun j ↦ ?_⟩
      all_goals
        rcases lt_trichotomy j i with hj | hj | hj
        · simp [hj, hj.le, hj.ne, h2 j hj]
        · simp [hj, hv, h]
        · simp [hj.not_gt, hj.not_ge, hj.ne', h3 j hj]
    · refine Or.inr ⟨funext fun j ↦ ?_, funext fun j ↦ ?_⟩
      all_goals
        rcases lt_trichotomy j i with hj | hj | hj
        · simp [hj, hj.le, hj.ne, h2 j hj]
        · simp [hj, hv, h]
        · simp [hj.not_gt, hj.not_ge, hj.ne', h3 j hj]
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    all_goals
      have hi1 := congrFun h1 i
      have hi2 := congrFun h2 i
      refine ⟨by simp_all, fun j hj ↦ ?_, fun j hj ↦ ?_⟩
    · simpa [hj] using congrFun h1 j
    · simpa [hj.not_gt] using congrFun h1 j
    · simpa [hj.le] using congrFun h2 j
    · simpa [hj.not_ge] using congrFun h2 j

/-- The route of a packet through an edge in direction `i` fixes the coordinates above `i` of its
start. So at most `2 ^ |{j ≤ i}|` routes use the edge. -/
theorem card_crosses_le_two_pow_card_Iic [LocallyFiniteOrderTop ι] (σ : (ι → Bool) → ι → Bool)
    (i : ι) (x : ι → Bool) :
    #{u | Crosses u (σ u) i x} ≤ 2 ^ #(Ioi i)ᶜ := by
  rw [card_compl, ← Fintype.card_bool, ← card_filter_forall_mem_eq_pow (Ioi i) x]
  exact card_le_card fun u hu ↦ by
    simpa using (mem_filter_univ _).1 hu |>.2.2

/-- If different packets have different targets, then at most `2 ^ |{j ≥ i}|` routes use an edge in
direction `i`, because the route fixes the coordinates below `i` of its target. -/
theorem card_crosses_le_two_pow_card_Ici [LocallyFiniteOrderBot ι] {σ : (ι → Bool) → ι → Bool}
    (hσ : Injective σ) (i : ι) (x : ι → Bool) :
    #{u | Crosses u (σ u) i x} ≤ 2 ^ #(Iio i)ᶜ := by
  rw [card_compl, ← Fintype.card_bool, ← card_filter_forall_mem_eq_pow (Iio i) x]
  exact card_le_card_of_injOn σ (fun u hu ↦ by
    simpa using (mem_filter_univ _).1 hu |>.2.1) hσ.injOn

/-- **The congestion of shortest-path routing is at most `2 ^ ⌈n / 2⌉`** if different packets have
different targets. -/
theorem card_crosses_le {n : ℕ} {σ : (Fin n → Bool) → Fin n → Bool} (hσ : Injective σ)
    (i : Fin n) (x : Fin n → Bool) :
    #{u | Crosses u (σ u) i x} ≤ 2 ^ ((n + 1) / 2) := by
  have h1 := card_crosses_le_two_pow_card_Iic σ i x
  have h2 := card_crosses_le_two_pow_card_Ici hσ i x
  rw [card_compl, Fintype.card_fin, Fin.card_Ioi] at h1
  rw [card_compl, Fintype.card_fin, Fin.card_Iio] at h2
  rcases le_or_gt (i + 1 : ℕ) ((n + 1) / 2) with h | h
  · exact h1.trans (Nat.pow_le_pow_right Nat.two_pos (by omega))
  · exact h2.trans (Nat.pow_le_pow_right Nat.two_pos (by omega))

/-- **Shortest-path routing can have the congestion `2 ^ ⌈n / 2⌉`**: for this permutation `σ` the
routes of exponentially many packets use the same edge. The permutation reverses the order of the
coordinates, except for the coordinate in the middle, which it changes. -/
theorem exists_perm_card_crosses_eq {n : ℕ} (hn : n ≠ 0) :
    ∃ (σ : Equiv.Perm (Fin n → Bool)) (i : Fin n) (x : Fin n → Bool),
      #{u | Crosses u (σ u) i x} = 2 ^ ((n + 1) / 2) := by
  set i : Fin n := ⟨(n - 1) / 2, by omega⟩ with hi
  have hir : i ≤ i.rev := by
    rw [Fin.le_def, Fin.val_rev, hi]
    dsimp only
    omega
  set τ : Fin n → Fin n := fun j ↦ if j = i ∨ j = i.rev then j else j.rev with hτ
  have hτi : τ i = i := by simp [hτ]
  have hτ2 : Involutive τ := fun j ↦ by
    by_cases h : j = i ∨ j = i.rev
    · simp [hτ, h]
    · have h' : ¬(j.rev = i ∨ j.rev = i.rev) := by
        rw [Fin.rev_eq_iff, Fin.rev_inj, or_comm]
        exact h
      simp only [hτ, h, h', ite_false, Fin.rev_rev]
  have hσ : Involutive fun (u : Fin n → Bool) ↦ update (u ∘ τ) i (!u i) := fun u ↦ by
    funext j
    by_cases h : j = i
    · subst h
      simp
    · have h' : τ j ≠ i := fun h' ↦ h (hτ2.injective (h'.trans hτi.symm))
      simp [h, h', hτ2 j]
  refine ⟨hσ.toPerm, i, fun _ ↦ false, (card_crosses_le hσ.injective _ _).antisymm ?_⟩
  have h1 : (n + 1) / 2 = #(Ioi i)ᶜ := by
    rw [card_compl, Fintype.card_fin, Fin.card_Ioi]
    simp only [hi]
    omega
  rw [h1, card_compl, ← Fintype.card_bool, ← card_filter_forall_mem_eq_pow (Ioi i) fun _ ↦ false]
  refine card_le_card fun u hu ↦ ?_
  simp only [mem_filter_univ, mem_Ioi] at hu ⊢
  refine crosses_def.2 ⟨by simp, fun j hj ↦ ?_, hu⟩
  have h2 : ¬(j = i ∨ j = i.rev) := by
    rintro (h | h)
    · exact hj.ne h
    · exact (hj.trans_le hir).ne h
  simp only [update_of_ne hj.ne, comp_apply, hτ, h2, ite_false]
  exact hu _ (hir.trans_lt (Fin.rev_lt_rev.2 hj))

/-- Among all pairs `(u, w)` of vertices there are exactly `2 ^ |ι|` whose route uses a given edge.
-/
theorem sum_card_crosses (i : ι) (x : ι → Bool) :
    ∑ u : ι → Bool, #{w | Crosses u w i x} = 2 ^ Fintype.card ι := by
  have h (u : ι → Bool) : #{w | Crosses u w i x} =
      if ∀ j ∈ ({j | i < j} : Finset ι), u j = x j then 2 ^ #({j | i < j} : Finset ι) else 0 := by
    split_ifs with hu
    · have hc : ({j | i < j} : Finset ι) = ({j | j ≤ i} : Finset ι)ᶜ := by ext j; simp
      rw [hc, card_compl, ← Fintype.card_bool,
        ← card_filter_forall_mem_eq_pow _ (update x i (!u i))]
      congr 1
      ext w
      simp only [mem_filter_univ] at hu ⊢
      refine ⟨fun h j hj ↦ ?_, fun h ↦ crosses_def.2 ⟨?_, fun j hj ↦ ?_, hu⟩⟩
      · rcases hj.eq_or_lt with rfl | hj
        · simpa using Bool.eq_not_of_ne h.1.symm
        · simpa [hj.ne] using h.2.1 j hj
      · simp [h i le_rfl]
      · simpa [hj.ne] using h j hj.le
    · refine card_eq_zero.2 (filter_eq_empty_iff.2 fun w _ h ↦ hu fun j hj ↦ ?_)
      exact h.2.2 j ((mem_filter_univ _).1 hj)
  rw [sum_congr rfl fun u _ ↦ h u, ← sum_filter, sum_const]
  rw [smul_eq_mul, card_filter_forall_mem_eq_pow, Fintype.card_bool]
  rw [← card_compl, ← pow_add, card_compl_add_card]

end HypercubeRouting
