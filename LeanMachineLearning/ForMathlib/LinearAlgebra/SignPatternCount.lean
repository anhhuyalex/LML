/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Algebra.GroupWithZero.Units.Fintype
public import Mathlib.Algebra.Module.LinearMap.DivisionRing
public import Mathlib.Algebra.Order.Archimedean.Basic
public import Mathlib.Algebra.Order.Module.Defs
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# The number of sign patterns of linear functionals in general position

Let `f i`, `i ∈ ι`, be `n` linear functionals on a vector space of dimension `N` over an ordered
field. They are in general position when any `N` of them, or fewer, are linearly independent. A
vector `ε` of signs is realized if `0 < ε i * f i x` for all `i` at some point `x`. For `n ≥ 1` the
number of realized sign vectors is `2 ∑ k < N, (n - 1).choose k` (Schläfli; Cover's function
counting theorem). Hence it does not depend on the functionals.

The proof adds one functional `g` at a time. A sign vector of the old functionals is realized on
both sides of the hyperplane `g = 0` if and only if it is realized on this hyperplane.

## Main results

* `Module.Dual.ncard_signPatterns_cons`: the recursion.
* `Module.Dual.ncard_signPatterns`: the number of sign patterns.
* `Module.Dual.exists_forall_pos_of_forall_nonneg`: in general position, weak inequalities with a
  nonzero solution have a strict solution.

## References

* T. M. Cover, *Geometrical and statistical properties of systems of linear inequalities with
  applications in pattern recognition*, IEEE Trans. Electronic Computers 14 (1965), 326-334.
* J. G. Wendel, *A problem in geometric probability*, Math. Scand. 11 (1962), 109-111.
-/

public section

open Module

namespace Module.Dual

variable {K V ι : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [AddCommGroup V]
  [Module K V]

/-- Strict inequalities between linear functionals survive a small move in both directions. -/
theorem exists_pos_forall_pos_add_smul [Finite ι] {a : ι → Dual K V} {x : V}
    (hx : ∀ i, 0 < a i x) (v : V) :
    ∃ t : K, 0 < t ∧ ∀ i, 0 < a i (x + t • v) ∧ 0 < a i (x - t • v) := by
  let r (i : ι) : Set.Ioi (0 : K) :=
    ⟨a i x / (|a i v| + 1), div_pos (hx i) (by positivity)⟩
  obtain ⟨⟨s, hs⟩, hsr⟩ := (Set.finite_range r).bddBelow
  have hs0 : 0 < s := hs
  refine ⟨s, hs0, fun i => ?_⟩
  have h1 : s ≤ a i x / (|a i v| + 1) := hsr ⟨i, rfl⟩
  rw [le_div_iff₀ (by positivity)] at h1
  have h2 := mul_le_mul_of_nonneg_left (le_abs_self (a i v)) hs0.le
  have h3 := mul_le_mul_of_nonneg_left (neg_abs_le (a i v)) hs0.le
  simp only [map_add, map_sub, map_smul, smul_eq_mul]
  constructor <;> linarith

/-- Strict inequalities can be solved off the hyperplane `g = 0` as soon as they can be solved. -/
theorem exists_forall_pos_and_ne_zero_iff [Finite ι] {a : ι → Dual K V} {g : Dual K V}
    (hg : g ≠ 0) :
    ((∃ x, 0 < g x ∧ ∀ i, 0 < a i x) ∨ ∃ x, g x < 0 ∧ ∀ i, 0 < a i x) ↔
      ∃ x, ∀ i, 0 < a i x := by
  refine ⟨?_, fun ⟨x, hx⟩ => ?_⟩
  · rintro (⟨x, -, hx⟩ | ⟨x, -, hx⟩) <;> exact ⟨x, hx⟩
  rcases lt_trichotomy (g x) 0 with h | h | h
  · exact .inr ⟨x, h, hx⟩
  · obtain ⟨v, hv⟩ := LinearMap.surjective hg 1
    obtain ⟨t, ht, hat⟩ := exists_pos_forall_pos_add_smul hx v
    exact .inl ⟨x + t • v, by simpa [h, hv] using ht, fun i => (hat i).1⟩
  · exact .inl ⟨x, h, hx⟩

/-- Strict inequalities can be solved on both sides of the hyperplane `g = 0` if and only if they
can be solved on it. -/
theorem exists_forall_pos_both_sides_iff [Finite ι] {a : ι → Dual K V} {g : Dual K V}
    (hg : g ≠ 0) :
    ((∃ x, 0 < g x ∧ ∀ i, 0 < a i x) ∧ ∃ x, g x < 0 ∧ ∀ i, 0 < a i x) ↔
      ∃ x : LinearMap.ker g, ∀ i, 0 < a i x := by
  constructor
  · rintro ⟨⟨x, hgx, hx⟩, y, hgy, hy⟩
    refine ⟨⟨(-g y) • x + g x • y, ?_⟩, fun i => ?_⟩
    · simp only [LinearMap.mem_ker, map_add, map_smul, smul_eq_mul]
      ring
    · simp only [map_add, map_smul, smul_eq_mul]
      exact add_pos (mul_pos (neg_pos.2 hgy) (hx i)) (mul_pos hgx (hy i))
  · rintro ⟨x, hx⟩
    obtain ⟨v, hv⟩ := LinearMap.surjective hg 1
    obtain ⟨t, ht, hat⟩ := exists_pos_forall_pos_add_smul hx v
    have h0 : g x = 0 := x.property
    exact ⟨⟨_, by simpa [h0, hv] using ht, fun i => (hat i).1⟩,
      ⟨_, by simpa [h0, hv] using ht, fun i => (hat i).2⟩⟩

/-- **Cover's recursion.** Adding the functional `g ≠ 0` adds to the number of sign patterns the
number of those on the hyperplane `g = 0`. -/
theorem ncard_signPatterns_cons {n : ℕ} {g : Dual K V} (hg : g ≠ 0) (f : Fin n → Dual K V) :
    {ε : Fin (n + 1) → ℤˣ | ∃ x : V, ∀ i, 0 < ε i • (Fin.cons g f : _ → Dual K V) i x}.ncard =
      {ε : Fin n → ℤˣ | ∃ x : V, ∀ i, 0 < ε i • f i x}.ncard +
        {ε : Fin n → ℤˣ | ∃ x : LinearMap.ker g, ∀ i, 0 < ε i • f i x}.ncard := by
  set A := {ε : Fin n → ℤˣ | ∃ x : V, 0 < g x ∧ ∀ i, 0 < ε i • f i x} with hA
  set B := {ε : Fin n → ℤˣ | ∃ x : V, g x < 0 ∧ ∀ i, 0 < ε i • f i x} with hB
  have hU : {ε : Fin n → ℤˣ | ∃ x : V, ∀ i, 0 < ε i • f i x} = A ∪ B :=
    Set.ext fun ε => (exists_forall_pos_and_ne_zero_iff (a := fun i => ε i • f i) hg).symm
  have hI : {ε : Fin n → ℤˣ | ∃ x : LinearMap.ker g, ∀ i, 0 < ε i • f i x} = A ∩ B :=
    Set.ext fun ε => (exists_forall_pos_both_sides_iff (a := fun i => ε i • f i) hg).symm
  let c (s : ℤˣ) (a : Fin n → ℤˣ) : Fin (n + 1) → ℤˣ := Fin.cons s a
  have hinj (s : ℤˣ) : Function.Injective (c s) := fun a b h => by
    have h1 : Fin.tail (c s a) = Fin.tail (c s b) := congrArg Fin.tail h
    simpa [c] using h1
  have hsplit : {ε : Fin (n + 1) → ℤˣ |
      ∃ x : V, ∀ i, 0 < ε i • (Fin.cons g f : _ → Dual K V) i x} =
        c 1 '' A ∪ c (-1) '' B := by
    ext ε
    simp only [Set.mem_ofPred_eq, Fin.forall_fin_succ, Fin.cons_zero, Fin.cons_succ, Set.mem_union,
      Set.mem_image, hA, hB, c]
    constructor
    · rintro ⟨x, h0, hx⟩
      rcases Int.units_eq_one_or (ε 0) with h | h
      · refine .inl ⟨Fin.tail ε, ⟨x, by simpa [h] using h0, hx⟩, ?_⟩
        rw [← h, Fin.cons_self_tail]
      · refine .inr ⟨Fin.tail ε, ⟨x, by simpa [h] using h0, hx⟩, ?_⟩
        rw [← h, Fin.cons_self_tail]
    · rintro (⟨ε, ⟨x, h0, hx⟩, rfl⟩ | ⟨ε, ⟨x, h0, hx⟩, rfl⟩)
      · exact ⟨x, by simpa using h0, by simpa using hx⟩
      · exact ⟨x, by simpa using h0, by simpa using hx⟩
  have hdisj : Disjoint (c 1 '' A) (c (-1) '' B) := by
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨a, -, rfl⟩ ⟨b, -, h⟩
    exact absurd (congrFun h 0) (by simp [c])
  rw [hsplit, Set.ncard_union_eq hdisj, Set.ncard_image_of_injective _ (hinj _),
    Set.ncard_image_of_injective _ (hinj _), hU, hI, Set.ncard_union_add_ncard_inter]

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- General position passes to the hyperplane of the first functional. -/
theorem linearIndepOn_domRestrict_ker_of_cons {n : ℕ} {g : Dual K V} {f : Fin n → Dual K V}
    {s : Finset (Fin n)}
    (h : LinearIndepOn K (Fin.cons g f : Fin (n + 1) → Dual K V)
      (insert 0 (s.map (Fin.succEmb n)) : Finset (Fin (n + 1)))) :
    LinearIndepOn K (fun i => (f i).domRestrict (LinearMap.ker g)) (s : Set (Fin n)) := by
  rw [linearIndepOn_finset_iff] at h ⊢
  intro c hc i hi
  -- a combination that vanishes on the kernel of `g` is a multiple of `g`
  have hker : LinearMap.ker g ≤ LinearMap.ker (∑ i ∈ s, c i • f i) := fun x hx => by
    have := LinearMap.congr_fun hc ⟨x, hx⟩
    simpa using this
  obtain ⟨r, hr⟩ : ∃ r : K, ∑ i ∈ s, c i • f i = r • g := by
    have h1 := (Submodule.mem_span_singleton (R := K) (x := ∑ i ∈ s, c i • f i) (y := g)).1 (by
      have h2 := mem_span_of_iInf_ker_le_ker (ι := Unit) (L := fun _ => g)
        (K := ∑ i ∈ s, c i • f i) (by simpa using hker)
      simpa using h2)
    exact ⟨h1.choose, h1.choose_spec.symm⟩
  have h1 := h (Fin.cons (-r) c) (by
    rw [Finset.sum_insert (by simp), Finset.sum_map]
    simp [hr]) i.succ (by simp [hi])
  simpa using h1

omit [IsStrictOrderedRing K] in
/-- Functionals on a space of dimension zero realize no sign pattern. -/
private theorem ncard_signPatterns_eq_zero [FiniteDimensional K V] {n : ℕ}
    (f : Fin (n + 1) → Dual K V) (h : finrank K V = 0) :
    {ε : Fin (n + 1) → ℤˣ | ∃ x : V, ∀ i, 0 < ε i • f i x}.ncard = 0 := by
  have : Subsingleton V := finrank_zero_iff.1 h
  rw [Set.ncard_eq_zero]
  refine Set.eq_empty_of_forall_notMem ?_
  rintro ε ⟨x, hx⟩
  have := hx 0
  simp [Subsingleton.elim x 0] at this

/-- **Cover's function counting theorem.** Let `n + 1` linear functionals on a space of dimension
`N` over an ordered field be in general position: any `N` of them or fewer are linearly
independent. Then exactly `2 ∑ k < N, n.choose k` sign vectors `ε` have a point `x` with
`0 < ε i * f i x` for all `i`. -/
theorem ncard_signPatterns [FiniteDimensional K V] {n : ℕ} (f : Fin (n + 1) → Dual K V)
    (hf : ∀ s : Finset (Fin (n + 1)), s.card ≤ finrank K V → LinearIndepOn K f s) :
    {ε : Fin (n + 1) → ℤˣ | ∃ x : V, ∀ i, 0 < ε i • f i x}.ncard =
      2 * ∑ k ∈ Finset.range (finrank K V), n.choose k := by
  induction n generalizing V with
  | zero =>
    rcases Nat.eq_zero_or_pos (finrank K V) with h | h
    · rw [ncard_signPatterns_eq_zero f h, h, Finset.sum_range_zero, mul_zero]
    · have hg : f 0 ≠ 0 := (hf {0} (by simpa using Nat.succ_le_iff.2 h)).ne_zero (by simp)
      have hsum : ∑ k ∈ Finset.range (finrank K V), (0 : ℕ).choose k = 1 := by
        obtain ⟨m, hm⟩ : ∃ m, finrank K V = m + 1 := ⟨_, (Nat.succ_pred_eq_of_pos h).symm⟩
        rw [hm, Finset.sum_range_succ']
        simp
      rw [← Fin.cons_self_tail f, ncard_signPatterns_cons hg, hsum]
      have h1 : {ε : Fin 0 → ℤˣ | ∃ x : V, ∀ i, 0 < ε i • Fin.tail f i x} = Set.univ :=
        Set.eq_univ_of_forall fun ε => ⟨0, fun i => i.elim0⟩
      have h2 : {ε : Fin 0 → ℤˣ | ∃ x : LinearMap.ker (f 0),
          ∀ i, 0 < ε i • Fin.tail f i x} = Set.univ :=
        Set.eq_univ_of_forall fun ε => ⟨0, fun i => i.elim0⟩
      rw [h1, h2]
      simp [Set.ncard_univ]
  | succ n ih =>
    rcases Nat.eq_zero_or_pos (finrank K V) with h | h
    · rw [ncard_signPatterns_eq_zero f h, h, Finset.sum_range_zero, mul_zero]
    have hg : f 0 ≠ 0 := (hf {0} (by simpa using Nat.succ_le_iff.2 h)).ne_zero (by simp)
    obtain ⟨m, hm⟩ : ∃ m, finrank K V = m + 1 := ⟨_, (Nat.succ_pred_eq_of_pos h).symm⟩
    have hk : finrank K (LinearMap.ker (f 0)) = m := by
      have := finrank_ker_add_one_of_ne_zero hg
      omega
    have h1 := ih (Fin.tail f) fun s hs => by
      have h3 := hf (s.map (Fin.succEmb _)) (by simpa using hs)
      rw [Finset.coe_map] at h3
      exact h3.comp_of_image (Fin.succ_injective _).injOn
    have h2 := ih (V := LinearMap.ker (f 0)) (fun i => (Fin.tail f i).domRestrict _) fun s hs => by
      refine linearIndepOn_domRestrict_ker_of_cons (g := f 0) (f := Fin.tail f) ?_
      rw [Fin.cons_self_tail]
      refine hf _ ((Finset.card_insert_le _ _).trans ?_)
      rw [Finset.card_map]
      omega
    rw [← Fin.cons_self_tail f, ncard_signPatterns_cons hg, h1, hm]
    refine (congrArg (_ + ·) h2).trans ?_
    rw [hk, Finset.sum_range_succ' _ m, Finset.sum_range_succ' _ m, ← mul_add]
    simp only [Nat.choose_succ_succ, Finset.sum_add_distrib, Nat.choose_zero_right]
    ring

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- In general position, fewer than `N` functionals vanish at a nonzero point. -/
theorem card_lt_finrank_of_forall_eq_zero [FiniteDimensional K V] {f : ι → Dual K V}
    (hf : ∀ s : Finset ι, s.card ≤ finrank K V → LinearIndepOn K f s) {x : V} (hx0 : x ≠ 0)
    {s : Finset ι} (hs : ∀ i ∈ s, f i x = 0) : s.card < finrank K V := by
  by_contra! h
  obtain ⟨t, hts, ht⟩ := Finset.exists_subset_card_eq h
  have h1 : Submodule.span K (Set.range fun i : t => f i) = ⊤ :=
    LinearIndependent.span_eq_top_of_card_eq_finrank' (hf t ht.le) (by simp [ht])
  refine hx0 ((forall_dual_apply_eq_zero_iff K x).1 fun φ => ?_)
  have h2 : φ ∈ Submodule.span K (Set.range fun i : t => f i) := h1 ▸ Submodule.mem_top
  induction h2 using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨i, rfl⟩ := hy
    exact hs i (hts i.property)
  | zero => rfl
  | add y z _ _ hy hz => rw [LinearMap.add_apply, hy, hz, add_zero]
  | smul c y _ hy => rw [LinearMap.smul_apply, hy, smul_zero]

/-- In general position, a nonzero solution of the weak inequalities can be moved to a solution of
the strict inequalities. -/
theorem exists_forall_pos_of_forall_nonneg [FiniteDimensional K V] [Finite ι] {f : ι → Dual K V}
    (hf : ∀ s : Finset ι, s.card ≤ finrank K V → LinearIndepOn K f s) {x : V} (hx0 : x ≠ 0)
    (hx : ∀ i, 0 ≤ f i x) : ∃ y, ∀ i, 0 < f i y := by
  cases nonempty_fintype ι
  set Z : Finset ι := Finset.univ.filter fun i => f i x = 0 with hZ
  have hZ0 (i : ι) (hi : i ∈ Z) : f i x = 0 := (Finset.mem_filter.1 hi).2
  obtain ⟨φ, hφ⟩ := exists_dual_forall_apply_eq_one
    (hf Z (card_lt_finrank_of_forall_eq_zero hf hx0 hZ0).le)
  obtain ⟨v, rfl⟩ := (evalEquiv K V).surjective φ
  obtain ⟨t, ht, hat⟩ := exists_pos_forall_pos_add_smul
    (a := fun i : {i // i ∉ Z} => f i) (x := x)
    (fun i => (hx i).lt_of_ne fun h =>
      i.property (Finset.mem_filter.2 ⟨Finset.mem_univ _, h.symm⟩)) v
  refine ⟨x + t • v, fun i => ?_⟩
  by_cases hi : i ∈ Z
  · have h1 : f i v = 1 := hφ i hi
    simpa [hZ0 i hi, h1] using ht
  · exact (hat ⟨i, hi⟩).1

end Module.Dual
