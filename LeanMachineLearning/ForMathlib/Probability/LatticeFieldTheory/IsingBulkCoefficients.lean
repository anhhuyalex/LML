/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Combinatorics.LatticeBondCluster
public import LeanMachineLearning.ForMathlib.Probability.LatticeFieldTheory.IsingHighTemperatureTransfer
public import Mathlib.InformationTheory.Hamming
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

/-!
# The bulk coefficients of the high temperature series of the Ising model

On the lattice `ℤ^(r+1)` give the bonds of direction `i` the variable `X i`, and let `Z` be the sum
of the weights of the even subgraphs of a box. Direction `0` is the transfer direction.

## Main results

* `Ising.sum_box_even_eq_sum_cylinder`: `Z` of the box of length `n + 1` and transverse sides `m`
  is the sum over the layers of the transfer matrix.
* `Ising.exists_transverse_stabilization`: the coefficients of `log Z` are affine in the length,
  with slope the logarithm of an eigenvalue `μ m`, and the alternating sum of `log (μ m)` over the
  cross sections of sides `m i` and `m i - 1` does not depend on `m`.

## References

* Jinzheng Li, Yuqi Li, Yidi Qi, Hao-Yu Sun, *Differential transcendence and non-holonomicity of the
  three-dimensional Ising model*, arXiv:2612.02396, Lemma A.2. The statement here holds for every
  number `r` of transverse directions.
-/

public section

open Finset MvPowerSeries

namespace Ising

variable {r : ℕ} {K : Type*} [CommRing K]

/-- The bonds of the box of sides `n` in the lattice of the cylinder. -/
local notation "B[" n "]" =>
  (Finset.filter (fun b : (Fin (r + 1) → ℤ) × Fin (r + 1) ↦
      Prod.fst b + Pi.single (Prod.snd b) (1 : ℤ) ∈
        Fintype.piFinset fun i ↦ Finset.Ico (0 : ℤ) (n i))
    (Finset.product (Fintype.piFinset fun i ↦ Finset.Ico (0 : ℤ) (n i)) Finset.univ) :
    Finset ((Fin (r + 1) → ℤ) × Fin (r + 1)))

/-- The sites of the cross section of sides `m`. -/
local notation "V[" m "]" =>
  (Fintype.piFinset fun i ↦ Finset.Ico (0 : ℤ) (Nat.cast (m i)) : Finset (Fin r → ℤ))

/-- The bonds of the cross section of sides `m`. -/
local notation "E[" m "]" =>
  (Finset.filter (fun e : (Fin r → ℤ) × Fin r ↦
      Prod.fst e + Pi.single (Prod.snd e) (1 : ℤ) ∈ V[m])
    (Finset.product V[m] Finset.univ) : Finset ((Fin r → ℤ) × Fin r))

/-- The sides of the box of length `N` over the cross section of sides `m`. -/
local notation "S[" N ", " m "]" =>
  (Fin.cons (Nat.cast N) (fun i ↦ Nat.cast (m i)) : Fin (r + 1) → ℤ)

/-- The two ends of a bond, counted modulo two. -/
local notation "∂[" b "]" =>
  (Pi.single (Prod.fst b) 1 + Pi.single (Prod.fst b + Pi.single (Prod.snd b) (1 : ℤ)) 1 :
    (Fin (r + 1) → ℤ) → ZMod 2)

open scoped Classical in
/-- The sum over the even subgraphs of the box of sides `n`. -/
local notation "Z[" n "]" =>
  ∑ A ∈ Finset.filter (fun A ↦ ∑ b ∈ A, ∂[b] = 0) (Finset.powerset B[n]),
    ∏ b ∈ A, (MvPowerSeries.X (Prod.snd b) : MvPowerSeries (Fin (r + 1)) K)

/-- A sum over the subsets of a set made of `α`-many elements in each of `n` places and `β`-many in
each of `n + 1` places is a sum over subsets of `β` for each of the latter and states of `α` for
each of the former. -/
private lemma sum_powerset_eq_sum_layers {α β γ M : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    [DecidableEq β] [AddCommMonoid M] {n : ℕ}
    (g : Fin n × α ⊕ Fin (n + 1) × β ↪ γ) {B : Finset γ} (hg : univ.map g = B)
    (f : Finset γ → M) :
    ∑ A ∈ B.powerset, f A =
      ∑ p : (Fin (n + 1) → Finset β) × (Fin n → α → ZMod 2),
        f ((({q : Fin n × α | p.2 q.1 q.2 = 1} : Finset _).disjSum
          ({q : Fin (n + 1) × β | q.2 ∈ p.1 q.1} : Finset _)).map g) := by
  have h01 (a : ZMod 2) : (if a = 1 then 1 else 0) = a := by revert a; decide
  classical
  subst hg
  symm
  refine sum_bij' (fun p _ ↦ (({q : Fin n × α | p.2 q.1 q.2 = 1} : Finset _).disjSum
      ({q : Fin (n + 1) × β | q.2 ∈ p.1 q.1} : Finset _)).map g)
    (fun A _ ↦ (fun t ↦ ({e | g (.inr (t, e)) ∈ A} : Finset β),
      fun t x ↦ if g (.inl (t, x)) ∈ A then (1 : ZMod 2) else 0))
    (fun p _ ↦ mem_powerset.2 (map_subset_map.2 (subset_univ _))) (fun _ _ ↦ mem_univ _)
    (fun p _ ↦ ?_) (fun A hA ↦ ?_) fun p _ ↦ rfl
  · refine Prod.ext (funext fun t ↦ ?_) (funext fun t ↦ funext fun x ↦ ?_)
    · ext e
      simp
    · simp [h01]
  · have hA' := mem_powerset.1 hA
    ext b
    constructor
    · intro hb
      obtain ⟨q, hq, rfl⟩ := mem_map.1 hb
      rcases q with q | q <;> simpa using hq
    · intro hb
      obtain ⟨q, -, rfl⟩ := mem_map.1 (hA' hb)
      refine mem_map_of_mem _ ?_
      rcases q with q | q <;> simpa using hb

private lemma cons_add_single_zero (t : ℤ) (x : Fin r → ℤ) :
    (Fin.cons t x : Fin (r + 1) → ℤ) + Pi.single 0 1 = Fin.cons (t + 1) x := by
  funext i
  cases i using Fin.cases <;> simp [Fin.succ_ne_zero]

private lemma cons_add_single_succ (t : ℤ) (x : Fin r → ℤ) (i : Fin r) :
    (Fin.cons t x : Fin (r + 1) → ℤ) + Pi.single i.succ 1 = Fin.cons t (x + Pi.single i 1) := by
  funext j
  cases j using Fin.cases with
  | zero => simp [(Fin.succ_ne_zero i).symm]
  | succ j => simp [Pi.single_apply]

private lemma cons_mem_box (N : ℕ) (m : Fin r → ℕ) (t : ℤ) (x : Fin r → ℤ) :
    (Fin.cons t x : Fin (r + 1) → ℤ) ∈ (Fintype.piFinset fun i ↦ Ico (0 : ℤ) (S[N, m] i)) ↔
      (0 ≤ t ∧ t < N) ∧ x ∈ V[m] := by
  simp only [Fintype.mem_piFinset, Fin.forall_fin_succ, Fin.cons_zero, Fin.cons_succ, mem_Ico]

/-- The bonds of the box of length `n + 1`: the longitudinal bonds, at `n` places over each site of
the cross section, and the bonds of the cross section, in each of the `n + 1` layers. -/
private lemma exists_embedding_box (m : Fin r → ℕ) (n : ℕ) :
    ∃ g : Fin n × V[m] ⊕ Fin (n + 1) × E[m] ↪ (Fin (r + 1) → ℤ) × Fin (r + 1),
      univ.map g = B[S[n + 1, m]] ∧
      (∀ q, g (.inl q) = (Fin.cons (q.1 : ℤ) q.2.val, 0)) ∧
      ∀ q, g (.inr q) = (Fin.cons (q.1 : ℤ) q.2.val.1, (Prod.snd q.2.val).succ) := by
  set g : Fin n × V[m] ⊕ Fin (n + 1) × E[m] → (Fin (r + 1) → ℤ) × Fin (r + 1) :=
    Sum.elim (fun q ↦ (Fin.cons (q.1 : ℤ) q.2.val, 0))
      (fun q ↦ (Fin.cons (q.1 : ℤ) q.2.val.1, (Prod.snd q.2.val).succ)) with hg
  have hinj : Function.Injective g := by
    refine Function.Injective.sumElim (fun p q h ↦ ?_) (fun p q h ↦ ?_) fun p q h ↦ ?_
    · obtain ⟨h1, h2⟩ := Fin.cons_inj.1 (Prod.ext_iff.1 h).1
      exact Prod.ext (Fin.ext (by exact_mod_cast h1)) (Subtype.ext h2)
    · obtain ⟨h1, h2⟩ := Fin.cons_inj.1 (Prod.ext_iff.1 h).1
      have h3 := Fin.succ_injective _ (Prod.ext_iff.1 h).2
      exact Prod.ext (Fin.ext (by exact_mod_cast h1)) (Subtype.ext (Prod.ext h2 h3))
    · exact (Fin.succ_ne_zero _) (Prod.ext_iff.1 h).2.symm
  refine ⟨⟨g, hinj⟩, ?_, fun _ ↦ rfl, fun _ ↦ rfl⟩
  ext b
  obtain ⟨y, i⟩ := b
  obtain ⟨t, x, rfl⟩ : ∃ t x, y = Fin.cons t x := ⟨y 0, Fin.tail y, (Fin.cons_self_tail y).symm⟩
  simp only [mem_map, mem_univ, true_and, Function.Embedding.coeFn_mk, mem_filter,
    Finset.product_eq_sprod, mem_product, and_true]
  constructor
  · rintro ⟨q | q, hq⟩
    · obtain ⟨h1, rfl⟩ := Prod.ext_iff.1 hq
      obtain ⟨rfl, rfl⟩ := Fin.cons_inj.1 h1
      have hx := q.2.property
      have hn := q.1.isLt
      simp only [g, Sum.elim_inl, cons_add_single_zero, cons_mem_box]
      exact ⟨⟨by lia, hx⟩, by lia, hx⟩
    · obtain ⟨h1, rfl⟩ := Prod.ext_iff.1 hq
      obtain ⟨rfl, rfl⟩ := Fin.cons_inj.1 h1
      obtain ⟨he, he'⟩ := mem_filter.1 q.2.property
      have hx := (mem_product.1 he).1
      have hn := q.1.isLt
      simp only [g, Sum.elim_inr, cons_add_single_succ, cons_mem_box]
      exact ⟨⟨by lia, hx⟩, by lia, he'⟩
  · rintro ⟨h1, h2⟩
    obtain ⟨⟨ht0, ht⟩, hx⟩ := (cons_mem_box _ _ _ _).1 h1
    lift t to ℕ using ht0
    cases i using Fin.cases with
    | zero =>
      rw [cons_add_single_zero, cons_mem_box] at h2
      have htn : t < n := by lia
      exact ⟨.inl (⟨t, htn⟩, ⟨x, hx⟩), rfl⟩
    | succ i =>
      rw [cons_add_single_succ, cons_mem_box] at h2
      have htn : t < n + 1 := by lia
      have he : (x, i) ∈ E[m] :=
        mem_filter.2 ⟨mem_product.2 ⟨hx, mem_univ _⟩, h2.2⟩
      exact ⟨.inr (⟨t, htn⟩, ⟨(x, i), he⟩), rfl⟩

/-- The parity of the sites of `V` crossed by the bonds `A` of a layer. -/
local notation "δ[" V ", " A "]" =>
  ∑ e ∈ A, fun x : V ↦
    (Pi.single (Prod.fst (Subtype.val e)) 1 +
      Pi.single (Prod.fst (Subtype.val e) + Pi.single (Prod.snd (Subtype.val e)) (1 : ℤ)) 1 :
      (Fin r → ℤ) → ZMod 2) (Subtype.val x)

/-- The longitudinal bonds at the site `x` of the layer `t` are those to the previous and to the
next layer. -/
private lemma sum_longitudinal_parity {α : Type*} [Fintype α] [DecidableEq α] {n : ℕ}
    (b : Fin n → α → ZMod 2) (t : Fin (n + 1)) (x : α) :
    ∑ q : Fin n × α with b q.1 q.2 = 1,
        (((if t = q.1.castSucc ∧ x = q.2 then 1 else 0) +
          (if t = q.1.succ ∧ x = q.2 then 1 else 0)) : ZMod 2) =
      (Fin.cons 0 (Fin.snoc b 0) : Fin (n + 2) → α → ZMod 2) t.succ x +
        (Fin.cons 0 (Fin.snoc b 0) : Fin (n + 2) → α → ZMod 2) t.castSucc x := by
  have h01 (a c : ZMod 2) : (if a = 1 then c else 0) = a * c := by
    have ha : a = 0 ∨ a = 1 := by revert a; decide
    rcases ha with rfl | rfl <;> simp
  have hsum (s : Fin n) : ∑ y, b s y * (((if t = s.castSucc ∧ x = y then 1 else 0) +
      (if t = s.succ ∧ x = y then 1 else 0)) : ZMod 2) =
      (if t = s.castSucc then b s x else 0) + (if t = s.succ then b s x else 0) := by
    simp only [mul_add, sum_add_distrib, ite_and]
    congr 1 <;> split_ifs <;> simp
  rw [sum_filter, Fintype.sum_prod_type]
  simp only [h01, hsum, sum_add_distrib, Fin.cons_succ]
  congr 1
  · cases t using Fin.lastCases with
    | last => simp [(Fin.castSucc_lt_last _).ne']
    | cast t => simp
  · cases t using Fin.cases with
    | zero => simp [(Fin.succ_ne_zero _).symm]
    | succ t => simp

/-- No bond of the cylinder meets a site outside it. -/
private lemma sum_boundary_apply_eq_zero {V : Finset (Fin r → ℤ)}
    {E : Finset ((Fin r → ℤ) × Fin r)} (hE : ∀ e ∈ E, e.1 ∈ V ∧ e.1 + Pi.single e.2 1 ∈ V)
    (n : ℕ) (g : Fin n × V ⊕ Fin (n + 1) × E ↪ (Fin (r + 1) → ℤ) × Fin (r + 1))
    (hl : ∀ q, g (.inl q) = (Fin.cons (q.1 : ℤ) q.2.val, 0))
    (ht : ∀ q, g (.inr q) = (Fin.cons (q.1 : ℤ) q.2.val.1, (Prod.snd q.2.val).succ))
    (U : Finset (Fin n × V ⊕ Fin (n + 1) × E)) (z : Fin (r + 1) → ℤ)
    (hz : ∀ (t : Fin (n + 1)) (x : V), z ≠ Fin.cons (t : ℤ) x.val) :
    (∑ c ∈ U.map g, ∂[c]) z = 0 := by
  rw [Finset.sum_apply]
  refine sum_eq_zero fun c hc ↦ ?_
  have hsite (t : ℕ) (htn : t < n + 1) (x : Fin r → ℤ) (hx : x ∈ V) : z ≠ Fin.cons (t : ℤ) x :=
    hz ⟨t, htn⟩ ⟨x, hx⟩
  obtain ⟨q, -, rfl⟩ := mem_map.1 hc
  rw [Pi.add_apply]
  rcases q with q | q
  · have hn := q.1.isLt
    have h1 : (q.1 : ℤ) + 1 = (q.1 + 1 : ℕ) := by simp
    rw [hl, cons_add_single_zero, h1,
      Pi.single_eq_of_ne (hsite _ (by lia) _ q.2.property),
      Pi.single_eq_of_ne (hsite _ (by lia) _ q.2.property), add_zero]
  · obtain ⟨hx, hx'⟩ := hE _ q.2.property
    rw [ht, cons_add_single_succ, Pi.single_eq_of_ne (hsite _ q.1.isLt _ hx),
      Pi.single_eq_of_ne (hsite _ q.1.isLt _ hx'), add_zero]

/-- **The cylinder is even exactly when every layer conserves the parity.** -/
private lemma sum_boundary_eq_zero_iff {V : Finset (Fin r → ℤ)} {E : Finset ((Fin r → ℤ) × Fin r)}
    (hE : ∀ e ∈ E, e.1 ∈ V ∧ e.1 + Pi.single e.2 1 ∈ V) (n : ℕ)
    (g : Fin n × V ⊕ Fin (n + 1) × E ↪ (Fin (r + 1) → ℤ) × Fin (r + 1))
    (hl : ∀ q, g (.inl q) = (Fin.cons (q.1 : ℤ) q.2.val, 0))
    (ht : ∀ q, g (.inr q) = (Fin.cons (q.1 : ℤ) q.2.val.1, (Prod.snd q.2.val).succ))
    (A : Fin (n + 1) → Finset E) (b : Fin n → V → ZMod 2) :
    ∑ c ∈ (({q : Fin n × V | b q.1 q.2 = 1} : Finset _).disjSum
          ({q : Fin (n + 1) × E | q.2 ∈ A q.1} : Finset _)).map g, ∂[c] = 0 ↔
      ∀ t, (Fin.cons 0 (Fin.snoc b 0) : Fin (n + 2) → V → ZMod 2) t.succ =
        (Fin.cons 0 (Fin.snoc b 0) : Fin (n + 2) → V → ZMod 2) t.castSucc + δ[V, A t] := by
  set p : Fin (n + 2) → V → ZMod 2 := Fin.cons 0 (Fin.snoc b 0)
  have hcons (s t : ℕ) (x y : Fin r → ℤ) :
      (Fin.cons (t : ℤ) x : Fin (r + 1) → ℤ) = Fin.cons (s : ℤ) y ↔ t = s ∧ x = y := by
    rw [Fin.cons_inj, Nat.cast_inj]
  -- The boundary at the site `x` of the layer `t`.
  have hval (t : Fin (n + 1)) (x : V) :
      (∑ c ∈ (({q : Fin n × V | b q.1 q.2 = 1} : Finset _).disjSum
        ({q : Fin (n + 1) × E | q.2 ∈ A q.1} : Finset _)).map g, ∂[c])
          (Fin.cons (t : ℤ) x.val) = p t.succ x + p t.castSucc x + δ[V, A t] x := by
    rw [sum_map, sum_disjSum, Pi.add_apply, Finset.sum_apply, Finset.sum_apply]
    congr 1
    · rw [← sum_longitudinal_parity b t x]
      refine sum_congr rfl fun q _ ↦ ?_
      have h1 : (q.1 : ℤ) + 1 = (q.1.succ : ℕ) := by simp
      have h2 : (q.1 : ℤ) = (q.1.castSucc : ℕ) := by simp
      rw [hl, Pi.add_apply, cons_add_single_zero, h1, h2]
      simp only [Pi.single_apply, hcons, Fin.val_inj, Subtype.val_inj]
    · rw [sum_filter, Fintype.sum_prod_type, sum_eq_single t]
      · dsimp only
        rw [sum_ite_mem, univ_inter, Finset.sum_apply]
        refine sum_congr rfl fun e _ ↦ ?_
        rw [ht, Pi.add_apply, cons_add_single_succ]
        simp only [Pi.add_apply, Pi.single_apply, hcons, true_and]
      · intro s _ hs
        refine sum_eq_zero fun e _ ↦ ?_
        split_ifs
        · rw [ht, Pi.add_apply, cons_add_single_succ]
          simp only [Pi.single_apply, hcons, Fin.val_inj, hs.symm, false_and, ite_false, add_zero]
        · rfl
      · simp
  have h2 (a c d : ZMod 2) : a + c + d = 0 ↔ a = c + d := by
    rw [add_assoc, add_eq_zero_iff_eq_neg, ZModModule.neg_eq_self]
  refine ⟨fun h t ↦ funext fun x ↦ (h2 _ _ _).1 ?_, fun h ↦ funext fun z ↦ ?_⟩
  · rw [← hval, h, Pi.zero_apply]
  by_cases hz : ∃ (t : Fin (n + 1)) (x : V), z = Fin.cons (t : ℤ) x.val
  · obtain ⟨t, x, rfl⟩ := hz
    rw [hval, Pi.zero_apply]
    exact (h2 _ _ _).2 (congrFun (h t) x)
  -- No bond of the cylinder meets a site outside it.
  exact sum_boundary_apply_eq_zero hE n g hl ht _ z fun t x h ↦ hz ⟨t, x, h⟩

open scoped Classical in
/-- **The even subgraph sum of the box is the sum over the layers** of the transfer matrix, the
longitudinal direction having the variable `X 0`. -/
theorem sum_box_even_eq_sum_cylinder (m : Fin r → ℕ) (n : ℕ) :
    Z[S[n + 1, m]] = ∑ A : Fin (n + 1) → Finset E[m] with ∑ t, δ[V[m], A t] = 0,
      ∏ t, X 0 ^ hammingNorm (∑ u with u < t, δ[V[m], A u]) *
        ∏ e ∈ A t, X (Prod.snd e.val).succ := by
  classical
  obtain ⟨g, hg, hl, ht⟩ := exists_embedding_box m n
  have hE : ∀ e ∈ E[m], e.1 ∈ V[m] ∧ e.1 + Pi.single e.2 1 ∈ V[m] := fun e he ↦
    ⟨(mem_product.1 (mem_filter.1 he).1).1, (mem_filter.1 he).2⟩
  have h := sum_longitudinal_eq_sum_cylinder
    (D := fun s : V[m] → ZMod 2 ↦ (X 0 : MvPowerSeries (Fin (r + 1)) K) ^ hammingNorm s)
    (fun A : Finset E[m] ↦ δ[V[m], A]) (fun A ↦ ∏ e ∈ A, X (Prod.snd e.val).succ) (by simp) n
  rw [← h, sum_filter, sum_powerset_eq_sum_layers g hg, sum_filter]
  refine sum_congr rfl fun p _ ↦ ?_
  simp only [sum_boundary_eq_zero_iff hE n g hl ht]
  congr 1
  rw [prod_map, prod_disjSum, mul_comm]
  congr 1
  · rw [prod_filter, Fintype.prod_prod_type]
    refine prod_congr rfl fun t _ ↦ ?_
    dsimp only
    rw [prod_ite_mem, univ_inter]
    simp only [ht]
  · rw [prod_filter, Fintype.prod_prod_type]
    refine prod_congr rfl fun t _ ↦ ?_
    have h01 (a : ZMod 2) : a = 1 ↔ a ≠ 0 := by revert a; decide
    simp only [hl, ← prod_filter, prod_const, hammingNorm, h01]

/-- An alternating sum over the subsets of the directions, split by whether the transfer direction
`0` is among them. -/
private lemma sum_finset_fin_succ {M : Type*} [AddCommMonoid M] (f : Finset (Fin (r + 1)) → M) :
    ∑ U, f U = (∑ T : Finset (Fin r), f (T.map (Fin.succEmb r))) +
      ∑ T : Finset (Fin r), f (insert 0 (T.map (Fin.succEmb r))) := by
  have h0 : (0 : Fin (r + 1)) ∉ univ.map (Fin.succEmb r) := by simp [Fin.succ_ne_zero]
  have huniv : (univ : Finset (Fin (r + 1))) = insert 0 (univ.map (Fin.succEmb r)) := by
    ext i
    cases i using Fin.cases <;> simp
  have hmap : (univ.map (Fin.succEmb r)).powerset =
      univ.map (mapEmbedding (Fin.succEmb r)).toEmbedding := by
    ext U
    simp [subset_map_iff, eq_comm]
  rw [← powerset_univ, huniv, sum_powerset_insert h0, hmap, sum_map, sum_map]
  rfl

/-- Sets of bonds with no site in common are even together exactly when both are even. -/
private lemma sum_boundary_union_eq_zero_iff {A B : Finset ((Fin (r + 1) → ℤ) × Fin (r + 1))}
    (h : Disjoint (A.biUnion fun b ↦ {b.1, b.1 + Pi.single b.2 1})
      (B.biUnion fun b ↦ {b.1, b.1 + Pi.single b.2 1})) :
    ∑ b ∈ A ∪ B, ∂[b] = 0 ↔ ∑ b ∈ A, ∂[b] = 0 ∧ ∑ b ∈ B, ∂[b] = 0 := by
  have hsupp (C : Finset ((Fin (r + 1) → ℤ) × Fin (r + 1))) (z : Fin (r + 1) → ℤ)
      (hz : z ∉ C.biUnion fun b ↦ {b.1, b.1 + Pi.single b.2 1}) : (∑ b ∈ C, ∂[b]) z = 0 := by
    rw [Finset.sum_apply]
    refine sum_eq_zero fun b hb ↦ ?_
    simp only [mem_biUnion, mem_insert, mem_singleton, not_exists, not_and, not_or] at hz
    rw [Pi.add_apply, Pi.single_eq_of_ne (hz b hb).1, Pi.single_eq_of_ne (hz b hb).2, add_zero]
  have hdisj : Disjoint A B := disjoint_left.2 fun b hA hB ↦
    disjoint_left.1 h (mem_biUnion.2 ⟨b, hA, mem_insert_self _ _⟩)
      (mem_biUnion.2 ⟨b, hB, mem_insert_self _ _⟩)
  rw [sum_union hdisj]
  refine ⟨fun h0 ↦ ?_, fun h0 ↦ by rw [h0.1, h0.2, add_zero]⟩
  have hA : ∑ b ∈ A, ∂[b] = 0 := by
    funext z
    by_cases hz : z ∈ A.biUnion fun b ↦ {b.1, b.1 + Pi.single b.2 1}
    · have := congrFun h0 z
      rwa [Pi.add_apply, hsupp B z (disjoint_left.1 h hz), add_zero] at this
    · exact hsupp A z hz
  exact ⟨hA, by rwa [hA, zero_add] at h0⟩

/-- Evenness is translation invariant. -/
private lemma sum_boundary_map_eq_zero_iff (v : Fin (r + 1) → ℤ)
    (A : Finset ((Fin (r + 1) → ℤ) × Fin (r + 1))) :
    ∑ b ∈ A.map ((Equiv.addLeft v).toEmbedding.prodMap (.refl _)), ∂[b] = 0 ↔
      ∑ b ∈ A, ∂[b] = 0 := by
  have h (z : Fin (r + 1) → ℤ) :
      (∑ b ∈ A.map ((Equiv.addLeft v).toEmbedding.prodMap (.refl _)), ∂[b]) (v + z) =
        (∑ b ∈ A, ∂[b]) z := by
    rw [sum_map, Finset.sum_apply, Finset.sum_apply]
    refine sum_congr rfl fun b _ ↦ ?_
    simp [Pi.single_apply, add_assoc]
  refine ⟨fun h0 ↦ funext fun z ↦ by rw [← h, h0]; rfl, fun h0 ↦ funext fun z ↦ ?_⟩
  rw [← add_neg_cancel_left v z, h, h0]
  rfl

open scoped Classical in
/-- The alternating sum over the boxes of a coefficient of `log Z` does not depend on the box. -/
private lemma exists_box_difference_even [Algebra ℚ K] (d : Fin (r + 1) →₀ ℕ) :
    ∃ c : K, ∀ n : Fin (r + 1) → ℤ, (∀ i, (d i : ℤ) < n i) →
      ∑ U : Finset (Fin (r + 1)), (-1) ^ #U *
        coeff d (logOf Z[fun i ↦ n i - if i ∈ U then 1 else 0]) = c := by
  have hbox := exists_sum_neg_one_pow_card_mul_coeff_logOf_box (ι := Fin (r + 1)) (K := K)
    (fun A ↦ if ∑ b ∈ A, ∂[b] = 0 then 1 else 0) id (by simp) (fun A B hAB ↦ by
      simp only [sum_boundary_union_eq_zero_iff hAB, ite_and]
      split_ifs <;> simp)
    (fun v A ↦ by simp only [sum_boundary_map_eq_zero_iff]) d
  obtain ⟨c, hc⟩ := hbox
  refine ⟨c, fun n hn ↦ ?_⟩
  rw [← hc n hn]
  refine sum_congr rfl fun U _ ↦ ?_
  congr 3
  rw [sum_filter]
  refine sum_congr rfl fun A _ ↦ ?_
  split_ifs <;> simp

-- The transfer matrix of the cross section with sides `m`, in high temperature variables: `X 0`
-- for the longitudinal and `X i.succ` for the transverse bonds.
local notation "𝕋[" m "]" =>
  Matrix.of fun s s' : V[m] → ZMod 2 ↦ (X 0 : MvPowerSeries (Fin (r + 1)) K) ^ hammingNorm s *
    ∑ A : Finset E[m] with ∑ e ∈ A, (fun x : V[m] ↦ (Pi.single (Prod.fst (Subtype.val e)) 1 +
        Pi.single (Prod.fst (Subtype.val e) + Pi.single (Prod.snd (Subtype.val e)) (1 : ℤ)) 1 :
          (Fin r → ℤ) → ZMod 2) (Subtype.val x)) = s' - s,
      ∏ e ∈ A, X (Fin.succ (Prod.snd (Subtype.val e)))

open scoped Classical in
/-- The coefficients of `log Z` are affine in the length of the box. -/
private lemma exists_coeff_logOf_box_affine [Algebra ℚ K] (m : Fin r → ℕ) :
    ∃ μ a : MvPowerSeries (Fin (r + 1)) K, (constantCoeff μ = 1 ∧ constantCoeff a = 1) ∧
      (∃ v : (V[m] → ZMod 2) → MvPowerSeries (Fin (r + 1)) K, v 0 = 1 ∧ 𝕋[m].mulVec v = μ • v) ∧
      ∀ (n : ℕ) (d : Fin (r + 1) →₀ ℕ), d.degree < n + 1 →
        coeff d (logOf Z[S[n + 1, m]]) = coeff d (logOf a) + (n + 1) • coeff d (logOf μ) := by
  have hX (i : Fin (r + 1)) : (X i : MvPowerSeries (Fin (r + 1)) K) ∈
      Ideal.span (Set.range X) := Ideal.subset_span ⟨i, rfl⟩
  have h := exists_coeff_logOf_cylinder
    (fun e : E[m] ↦ fun x : V[m] ↦ (Pi.single e.val.1 1 +
      Pi.single (e.val.1 + Pi.single e.val.2 (1 : ℤ)) 1 : (Fin r → ℤ) → ZMod 2) x.val)
    (w := fun e ↦ (X e.val.2.succ : MvPowerSeries (Fin (r + 1)) K))
    (D := fun s : V[m] → ZMod 2 ↦ X 0 ^ hammingNorm s) (fun e ↦ hX _) (by simp)
    fun s hs ↦ Ideal.pow_mem_of_mem _ (hX 0) _ (hammingNorm_pos_iff.2 hs)
  obtain ⟨μ, a, hμ, ha, heig, h⟩ := h
  refine ⟨μ, a, ⟨hμ, ha⟩, heig, fun n d hd ↦ ?_⟩
  rw [sum_box_even_eq_sum_cylinder]
  exact h (n + 1) d hd

open scoped Classical in
/-- **Transverse stabilization** (Li, Li, Qi and Sun, Lemma A.2), with `r` transverse directions.
For each cross section of sides `m` there are series `μ m`, the vacuum eigenvalue of the transfer
matrix, and `a m` with constant coefficient one such that in each degree less than the length the
coefficient of `log Z` is that of `log (a m)` plus the length times that of `log (μ m)`. In each
degree the alternating sum of `log (μ m)` over the cross sections of sides `m i` and `m i - 1` does
not depend on `m`, once the side `m i` is larger than the exponent of the variable of direction
`i`: it is the bulk coefficient. The condition does not involve the longitudinal degree. -/
theorem exists_transverse_stabilization [Algebra ℚ K] :
    ∃ μ a : (Fin r → ℕ) → MvPowerSeries (Fin (r + 1)) K,
      (∀ m, constantCoeff (μ m) = 1 ∧ constantCoeff (a m) = 1) ∧
      (∀ m : Fin r → ℕ, ∃ v : (V[m] → ZMod 2) → MvPowerSeries (Fin (r + 1)) K,
        v 0 = 1 ∧ 𝕋[m].mulVec v = μ m • v) ∧
      (∀ m (n : ℕ) (d : Fin (r + 1) →₀ ℕ), d.degree < n + 1 →
        coeff d (logOf Z[S[n + 1, m]]) =
          coeff d (logOf (a m)) + (n + 1) • coeff d (logOf (μ m))) ∧
      ∀ d : Fin (r + 1) →₀ ℕ, ∃ c : K, ∀ m : Fin r → ℕ, (∀ i, d i.succ < m i) →
        ∑ T : Finset (Fin r), (-1) ^ #T *
          coeff d (logOf (μ fun i ↦ m i - if i ∈ T then 1 else 0)) = c := by
  classical
  have hcyl := exists_coeff_logOf_box_affine (r := r) (K := K)
  choose μ a h1 h3 h2 using hcyl
  refine ⟨μ, a, h1, h3, h2, fun d ↦ ?_⟩
  obtain ⟨c, hc⟩ := exists_box_difference_even (K := K) d
  refine ⟨c, fun m hm ↦ ?_⟩
  have h0 (T : Finset (Fin r)) : (0 : Fin (r + 1)) ∉ T.map (Fin.succEmb r) := by
    simp [Fin.succ_ne_zero]
  -- The sides of the smaller boxes.
  have hside (e : ℕ) (he : e ≤ 1) (T : Finset (Fin r)) (U : Finset (Fin (r + 1)))
      (hU : ∀ i : Fin r, i.succ ∈ U ↔ i ∈ T) (hU0 : (0 : Fin (r + 1)) ∈ U ↔ e = 1) :
      (fun i ↦ S[d.degree + 2, m] i - if i ∈ U then 1 else 0) =
        S[d.degree + 2 - e, fun i ↦ m i - if i ∈ T then 1 else 0] := by
    funext i
    cases i using Fin.cases with
    | zero =>
      simp only [Fin.cons_zero, hU0]
      split_ifs <;> lia
    | succ i =>
      have := hm i
      simp only [Fin.cons_succ, hU]
      split_ifs <;> lia
  have h := hc (S[d.degree + 2, m]) fun i ↦ by
    cases i using Fin.cases with
    | zero =>
      have := Finsupp.le_degree 0 d
      simp only [Fin.cons_zero]; lia
    | succ i => simp only [Fin.cons_succ]; exact_mod_cast hm i
  rw [sum_finset_fin_succ, ← sum_add_distrib] at h
  rw [← h]
  refine sum_congr rfl fun T _ ↦ ?_
  rw [hside 0 zero_le_one T (T.map (Fin.succEmb r)) (by simp) (by simp [h0]),
    hside 1 le_rfl T (insert 0 (T.map (Fin.succEmb r))) (by simp [Fin.succ_ne_zero]) (by simp),
    card_insert_of_notMem (h0 T), card_map, Nat.sub_zero,
    show d.degree + 2 - 1 = d.degree + 1 from rfl,
    h2 _ (d.degree + 1) d (by lia), h2 _ d.degree d (by lia), succ_nsmul _ (d.degree + 1),
    pow_succ]
  ring

end Ising
