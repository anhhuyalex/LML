/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.LatticeFieldTheory.PressureLimit
public import LeanMachineLearning.ForMathlib.Probability.Gibbs.IsingVolume
public import LeanMachineLearning.ForMathlib.Probability.LatticeFieldTheory.IsingSharpnessLattice
public import LeanMachineLearning.ForMathlib.Probability.Gibbs.IsingSurfaceTension
public import LeanMachineLearning.ForMathlib.Probability.LatticeFieldTheory.IsingCriticalPointPlane
public import LeanMachineLearning.ForMathlib.Probability.LatticeFieldTheory.IsingRandomCluster
public import LeanMachineLearning.ForMathlib.Probability.LatticeFieldTheory.KramersWannier
public import LeanMachineLearning.ForMathlib.Probability.RandomCluster.Ising
public import Mathlib.Data.Nat.Dist
public import TauCeti.Algebra.BigOperators.Finset.SymmDiff
public import TauCeti.Algebra.Group.AddChar.Basic
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.FiniteTilted
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Units

/-!
# The critical point of the Ising model on the square lattice

The `n × m` box with wired boundary and the free `(n+1) × (m+1)` box of its plaquettes are dual to
each other. By Kramers and Wannier the correlation of two sites of the free box at the dual
temperature is the cost of a seam in the wired box, and by Lebowitz and Pfister that cost is
exponential in the length of the seam when the plus state is magnetized. So an ordered phase at `β`
forces a disordered phase at the dual temperature, and `β_c = log (1 + √2) / 2`.

## Main results

* `TauCeti.isingCriticalBeta_two_eq`: `β_c = log (1 + √2) / 2` in dimension two.

## References

* H. A. Kramers, G. H. Wannier, *Statistics of the two-dimensional ferromagnet. Part I*, Phys.
  Rev. 60 (1941), 252-262.
* J. L. Lebowitz, C. E. Pfister, *Surface tension and phase coexistence*, Phys. Rev. Lett. 46
  (1981), 1031-1033.
-/

public section

open Finset Filter MeasureTheory Real SimpleGraph TauCeti TauCeti.LatticeFieldTheory
open scoped Topology ENNReal symmDiff

namespace TauCeti

variable {n m : ℕ}

/-- The bonds of the plaquette box: horizontal, then vertical. -/
local notation "Bond[" n ", " m "]" => (Fin n × Fin (m + 1)) ⊕ (Fin (n + 1) × Fin m)

/-- The sites of the plaquette box. -/
local notation "Plaq[" n ", " m "]" => Fin (n + 1) × Fin (m + 1)

/-- The sites of the wired box: those of the box and the ghost. -/
local notation "Wired[" n ", " m "]" => Option (Fin n × Fin m)

/-- The ends of the bonds of the free box of plaquettes. -/
private def boxDualEnds : Bond[n, m] → Plaq[n, m] × Plaq[n, m]
  | .inl (i, j) => ((i.castSucc, j), (i.succ, j))
  | .inr (i, j) => ((i, j.castSucc), (i, j.succ))

/-- The ends of the bonds of the wired box: the bond of the wired box that crosses the bond of the
plaquette box. -/
private def boxWiredEnds : Bond[n, m] → Wired[n, m] × Wired[n, m]
  | .inl (i, j) => ((finSuccEquiv m j).map (Prod.mk i), (finSuccEquivLast j).map (Prod.mk i))
  | .inr (i, j) =>
    ((finSuccEquiv n i).map fun i ↦ (i, j), (finSuccEquivLast i).map fun i ↦ (i, j))

/-- The sum over the two neighbours in a column, rearranged by sites. -/
private lemma sum_finSuccEquiv_add_mul {R : Type*} [NonUnitalNonAssocSemiring R]
    (y : Option (Fin m) → R) (hy : y none = 0) (c : Fin (m + 1) → R) :
    ∑ j, (y (finSuccEquiv m j) + y (finSuccEquivLast j)) * c j =
      ∑ k, y (some k) * (c k.castSucc + c k.succ) := by
  simp only [add_mul, mul_add, sum_add_distrib]
  rw [add_comm (∑ k, y (some k) * c k.castSucc)]
  congr 1
  · rw [Fin.sum_univ_succ]
    simp [hy]
  · rw [Fin.sum_univ_castSucc]
    simp [hy]

/-- The coboundaries of the wired box and of the plaquette box are orthogonal. -/
private lemma sum_box_coboundary_mul (x : Wired[n, m] → ZMod 2) (w : Plaq[n, m] → ZMod 2) :
    ∑ e : Bond[n, m], (x (boxWiredEnds e).1 + x (boxWiredEnds e).2) *
      (w (boxDualEnds e).1 + w (boxDualEnds e).2) = 0 := by
  set y : Wired[n, m] → ZMod 2 := fun o ↦ x o + x none with hy
  have hxy (a b : Wired[n, m]) : x a + x b = y a + y b := by
    simp only [hy]
    rw [add_add_add_comm, CharTwo.add_self_eq_zero, add_zero]
  have hy0 : y none = 0 := CharTwo.add_self_eq_zero _
  simp only [hxy, Fintype.sum_sum_type, Fintype.sum_prod_type, boxWiredEnds, boxDualEnds]
  have h1 (i : Fin n) := sum_finSuccEquiv_add_mul (fun o ↦ y (o.map (Prod.mk i))) hy0
    fun j ↦ w (i.castSucc, j) + w (i.succ, j)
  have h2 (j : Fin m) := sum_finSuccEquiv_add_mul (fun o ↦ y (o.map fun i ↦ (i, j))) hy0
    fun i ↦ w (i, j.castSucc) + w (i, j.succ)
  rw [sum_comm (s := (univ : Finset (Fin (n + 1))))]
  simp only [h1, h2, Option.map_some]
  rw [sum_comm (s := (univ : Finset (Fin m))), ← sum_add_distrib]
  refine sum_eq_zero fun i _ ↦ ?_
  rw [← sum_add_distrib]
  refine sum_eq_zero fun k _ ↦ ?_
  rw [← mul_add, add_add_add_comm (w (i.castSucc, k.castSucc)), CharTwo.add_self_eq_zero,
    mul_zero]

private lemma eq_of_forall_wired_box (x : Wired[n, m] → ZMod 2)
    (h : ∀ e : Bond[n, m], x (boxWiredEnds e).1 = x (boxWiredEnds e).2) (a b : Wired[n, m]) :
    x a = x b := by
  have key (i : Fin n) (j : Fin (m + 1)) : x ((finSuccEquiv m j).map (Prod.mk i)) = x none := by
    induction j using Fin.induction with
    | zero => simp
    | succ k ih =>
      have he := h (.inl (i, k.castSucc))
      simp only [boxWiredEnds, finSuccEquivLast_castSucc] at he
      rw [finSuccEquiv_succ, ← he, ih]
  have hall (o : Wired[n, m]) : x o = x none := by
    rcases o with _ | ⟨i, k⟩
    · rfl
    simpa using key i k.succ
  rw [hall a, hall b]

private lemma eq_of_forall_plaquette_box (w : Plaq[n, m] → ZMod 2)
    (h : ∀ e : Bond[n, m], w (boxDualEnds e).1 = w (boxDualEnds e).2) (a b : Plaq[n, m]) :
    w a = w b := by
  have hcol (j : Fin (m + 1)) (i : Fin (n + 1)) : w (i, j) = w (0, j) := by
    induction i using Fin.induction with
    | zero => rfl
    | succ k ih => rw [← ih]; exact (h (.inl (k, j))).symm
  have hrow (j : Fin (m + 1)) : w (0, j) = w (0, 0) := by
    induction j using Fin.induction with
    | zero => rfl
    | succ k ih => rw [← ih]; exact (h (.inr (0, k))).symm
  have h0 (v : Plaq[n, m]) : w v = w (0, 0) := by rw [← Prod.mk.eta (p := v), hcol, hrow]
  rw [h0 a, h0 b]

/-- The two-element group and the group of signs. -/
private def zmodTwoEquivUnits : ZMod 2 ≃ ℤˣ where
  toFun z := if z = 0 then 1 else -1
  invFun u := if u = 1 then 0 else 1
  left_inv := by decide
  right_inv := by decide

local notation "χ" => AddChar.zmodChar 2 (neg_one_sq (R := ℝ))

/-- The product of the spins at two vertices. -/
local notation "s[" V "; " a ", " b "]" =>
  (Pi.evalMonoidHom (fun _ : V ↦ ℤˣ) a * Pi.evalMonoidHom (fun _ : V ↦ ℤˣ) b)

private lemma sum_zmod_eq_sum_units {V E : Type*} [Fintype V] [DecidableEq V] (p : E → V × V)
    (F : (E → ℝ) → ℝ) :
    ∑ x : V → ZMod 2, F (fun e ↦ χ (x (p e).1 + x (p e).2)) =
      ∑ σ : V → ℤˣ, F fun e ↦ ((s[V; (p e).1, (p e).2] σ : ℤ) : ℝ) := by
  refine Fintype.sum_equiv (Equiv.arrowCongr (Equiv.refl V) zmodTwoEquivUnits) _ _ fun x ↦
    congrArg F (funext fun e ↦ ?_)
  have h : ∀ a b : ZMod 2,
      χ (a + b) = (((zmodTwoEquivUnits a * zmodTwoEquivUnits b : ℤˣ) : ℤ) : ℝ) := by
    intro a b
    have h2 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
    have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    have h10 : (1 : ZMod 2) ≠ 0 := by decide
    rcases h2 a with rfl | rfl <;> rcases h2 b with rfl | rfl <;>
      simp [zmodTwoEquivUnits, h11, h10, AddChar.zmodChar_apply, ZMod.val_one]
  exact h _ _

/-- The mean of the product of two spins for the couplings `t` on the bonds with ends `p`. -/
local notation "⟨" V "; " p ", " t "; " a ", " b "⟩" =>
  (∫ σ : V → ℤˣ, ((s[V; a, b] σ : ℤ) : ℝ) ∂Measure.tilted Measure.count
    fun σ ↦ ∑ e, t * ((s[V; Prod.fst (p e), Prod.snd (p e)] σ : ℤ) : ℝ))

/-- The bonds of the path from the corner `(0, 0)` to `v`: along the first row, then up. -/
private def boxPath (v : Plaq[n, m]) : Finset Bond[n, m] :=
  Finset.disjSum
    ((univ.filter fun i : Fin n ↦ i.val < v.1.val).map
      ⟨fun i ↦ (i, 0), fun _ _ h ↦ congrArg Prod.fst h⟩)
    ((univ.filter fun j : Fin m ↦ j.val < v.2.val).map
      ⟨fun j ↦ (v.1, j), fun _ _ h ↦ congrArg Prod.snd h⟩)

/-- Telescoping along a path in the two-element group. -/
private lemma sum_filter_val_lt_add {k : ℕ} (f : Fin (k + 1) → ZMod 2) (a : Fin (k + 1)) :
    ∑ i ∈ univ.filter (fun i : Fin k ↦ i.val < a.val), (f i.castSucc + f i.succ) =
      f 0 + f a := by
  induction a using Fin.induction with
  | zero => simp [CharTwo.add_self_eq_zero]
  | succ j ih =>
    have h : univ.filter (fun i : Fin k ↦ i.val < j.succ.val) =
        insert j (univ.filter fun i : Fin k ↦ i.val < j.castSucc.val) := by
      ext i
      simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.val_succ, Fin.val_castSucc,
        Fin.ext_iff]
      omega
    rw [h, sum_insert (by simp), ih]
    have h3 : ∀ x y z : ZMod 2, x + y + (z + x) = z + y := by decide
    exact h3 _ _ _

private lemma sum_boxPath (w : Plaq[n, m] → ZMod 2) (v : Plaq[n, m]) :
    ∑ e ∈ boxPath v, (w (boxDualEnds e).1 + w (boxDualEnds e).2) = w (0, 0) + w v := by
  rw [boxPath, sum_disjSum, sum_map, sum_map]
  change ∑ i ∈ univ.filter (fun i : Fin n ↦ i.val < v.1.val), (w (i.castSucc, 0) + w (i.succ, 0)) +
    ∑ j ∈ univ.filter (fun j : Fin m ↦ j.val < v.2.val), (w (v.1, j.castSucc) + w (v.1, j.succ)) =
      w (0, 0) + w v
  rw [sum_filter_val_lt_add (fun i ↦ w (i, 0)), sum_filter_val_lt_add fun j ↦ w (v.1, j)]
  have h : ∀ x y z : ZMod 2, x + y + (y + z) = x + z := by decide
  exact h _ _ _

/-- The bonds of a seam between the plaquettes `a` and `b`. -/
local notation "Seam[" a ", " b "]" => (boxPath a ∆ boxPath b)

/-- The product of `χ` over the seam is the correlation of its ends. -/
private lemma prod_seam (w : Plaq[n, m] → ZMod 2) (a b : Plaq[n, m]) :
    ∏ e ∈ Seam[a, b], χ (w (boxDualEnds e).1 + w (boxDualEnds e).2) = χ (w a + w b) := by
  have hsq (z : ZMod 2) : χ z ^ 2 = 1 := by
    rw [← AddChar.map_nsmul_eq_pow, show 2 • z = 0 from CharTwo.two_nsmul z,
      AddChar.map_zero_eq_one]
  rw [TauCeti.prod_symmDiff _ fun _ _ ↦ hsq _, ← AddChar.map_sum_eq_prod,
    ← AddChar.map_sum_eq_prod, sum_boxPath, sum_boxPath, ← AddChar.map_add_eq_mul]
  have h : ∀ x y z : ZMod 2, x + y + (x + z) = y + z := by decide
  rw [h]

/-- **The correlation of two plaquettes is the cost of a seam** (Kramers and Wannier). -/
private lemma correlation_plaquette_eq_seam {K K' : ℝ} (hK : tanh K' = exp (-2 * K))
    (a b : Plaq[n, m]) :
    ⟨Plaq[n, m]; boxDualEnds, K'; a, b⟩ =
      (∑ σ : Wired[n, m] → ℤˣ, exp (∑ e, (ite (e ∈ Seam[a, b]) (-1 : ℝ) 1 * K) *
          ((s[Wired[n, m]; (boxWiredEnds e).1, (boxWiredEnds e).2] σ : ℤ) : ℝ))) /
        ∑ σ : Wired[n, m] → ℤˣ, exp (∑ e : Bond[n, m], K *
          ((s[Wired[n, m]; (boxWiredEnds e).1, (boxWiredEnds e).2] σ : ℤ) : ℝ)) := by
  have h := Ising.sum_exp_disorder_mul_sum_exp_eq (boxWiredEnds (n := n) (m := m)) boxDualEnds
    sum_box_coboundary_mul eq_of_forall_wired_box eq_of_forall_plaquette_box
    (by simp only [Fintype.card_option, Fintype.card_prod, Fintype.card_sum, Fintype.card_fin]
        ring)
    (K := fun _ ↦ K) (K' := fun _ ↦ K') (fun _ ↦ hK) (Seam[a, b])
  have hite (e : Bond[n, m]) :
      (if e ∈ Seam[a, b] then -K else K) = ite (e ∈ Seam[a, b]) (-1 : ℝ) 1 * K := by
    split_ifs <;> ring
  simp only [hite, prod_seam] at h
  rw [sum_zmod_eq_sum_units boxWiredEnds fun c ↦
      exp (∑ e, (ite (e ∈ Seam[a, b]) (-1 : ℝ) 1 * K) * c e),
    sum_zmod_eq_sum_units boxWiredEnds fun c ↦ exp (∑ e, K * c e),
    sum_zmod_eq_sum_units boxDualEnds fun c ↦ exp (∑ e, K' * c e)] at h
  have hpos : 0 < ∑ σ : Wired[n, m] → ℤˣ, exp (∑ e : Bond[n, m], K *
      ((s[Wired[n, m]; (boxWiredEnds e).1, (boxWiredEnds e).2] σ : ℤ) : ℝ)) :=
    sum_pos (fun _ _ ↦ exp_pos _) univ_nonempty
  have hnum : (∑ w : Plaq[n, m] → ZMod 2,
      exp (∑ e : Bond[n, m], K' * χ (w (boxDualEnds e).1 + w (boxDualEnds e).2)) *
        χ (w a + w b)) =
      ∑ σ : Plaq[n, m] → ℤˣ, exp (∑ e : Bond[n, m], K' *
        ((s[Plaq[n, m]; (boxDualEnds e).1, (boxDualEnds e).2] σ : ℤ) : ℝ)) *
          ((s[Plaq[n, m]; a, b] σ : ℤ) : ℝ) :=
    sum_zmod_eq_sum_units (Sum.elim boxDualEnds fun _ : Unit ↦ (a, b))
      fun c ↦ exp (∑ e : Bond[n, m], K' * c (.inl e)) * c (.inr ())
  rw [hnum] at h
  rw [integral_count_tilted_smul, eq_div_iff hpos.ne']
  simp only [smul_eq_mul, div_mul_eq_mul_div]
  rw [← sum_div, div_mul_eq_mul_div, div_eq_iff
    (sum_pos (fun _ _ ↦ exp_pos _) univ_nonempty).ne', h, mul_comm]

private lemma inl_mem_boxPath (v : Plaq[n, m]) (i : Fin n) (j : Fin (m + 1)) :
    (.inl (i, j) : Bond[n, m]) ∈ boxPath v ↔ j = 0 ∧ i.val < v.1.val := by
  rw [boxPath, inl_mem_disjSum, Finset.mem_map]
  constructor
  · rintro ⟨k, hk, h⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    exact ⟨rfl, (mem_filter.1 hk).2⟩
  · rintro ⟨rfl, h⟩
    exact ⟨i, mem_filter.2 ⟨mem_univ _, h⟩, rfl⟩

private lemma inr_mem_boxPath (v : Plaq[n, m]) (i : Fin (n + 1)) (j : Fin m) :
    (.inr (i, j) : Bond[n, m]) ∈ boxPath v ↔ i = v.1 ∧ j.val < v.2.val := by
  rw [boxPath, inr_mem_disjSum, Finset.mem_map]
  constructor
  · rintro ⟨k, hk, h⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    exact ⟨rfl, (mem_filter.1 hk).2⟩
  · rintro ⟨rfl, h⟩
    exact ⟨j, mem_filter.2 ⟨mem_univ _, h⟩, rfl⟩

/-- The vertex at height `k` of the closed walk that goes up the column `i` from the ghost. -/
private def columnWalk (i : Fin n) (k : ℕ) : Wired[n, m] :=
  if h : k < m + 1 then (finSuccEquiv m ⟨k, h⟩).map (Prod.mk i) else none

/-- The vertex at position `k` of the closed walk that runs along the row `j` from the ghost. -/
private def rowWalk (j : Fin m) (k : ℕ) : Wired[n, m] :=
  if h : k < n + 1 then (finSuccEquiv n ⟨k, h⟩).map (fun i ↦ (i, j)) else none

private lemma boxWiredEnds_column (i : Fin n) {k : ℕ} (hk : k < m + 1) :
    boxWiredEnds (.inl (i, Fin.clamp k m)) = (columnWalk i k, columnWalk i (k + 1)) := by
  have hkm : Fin.clamp k m = ⟨k, hk⟩ := 
    Fin.ext (by simp only [Fin.val_clamp]; exact Nat.min_eq_left (Nat.lt_succ_iff.1 hk))
  rw [hkm, columnWalk, columnWalk, dite_eq_left hk, boxWiredEnds]
  refine Prod.ext rfl ?_
  by_cases hk' : k < m
  · have h1 : k + 1 < m + 1 := by omega
    rw [dite_eq_left h1, show (⟨k, hk⟩ : Fin (m + 1)) = (⟨k, hk'⟩ : Fin m).castSucc from rfl,
      finSuccEquivLast_castSucc,
      show (⟨k + 1, h1⟩ : Fin (m + 1)) = (⟨k, hk'⟩ : Fin m).succ from rfl, finSuccEquiv_succ]
  · have h1 : ¬k + 1 < m + 1 := by omega
    rw [dite_eq_right h1, show (⟨k, hk⟩ : Fin (m + 1)) = Fin.last m from
      Fin.ext (show k = m by omega), finSuccEquivLast_last, Option.map_none]

private lemma boxWiredEnds_row (j : Fin m) {k : ℕ} (hk : k < n + 1) :
    boxWiredEnds (.inr (Fin.clamp k n, j)) = (rowWalk j k, rowWalk j (k + 1)) := by
  have hkn : (Fin.clamp k n : Fin (n + 1)) = ⟨k, hk⟩ := 
    Fin.ext (by simp only [Fin.val_clamp]; exact Nat.min_eq_left (Nat.lt_succ_iff.1 hk))
  rw [hkn, rowWalk, rowWalk, dite_eq_left hk, boxWiredEnds]
  refine Prod.ext rfl ?_
  by_cases hk' : k < n
  · have h1 : k + 1 < n + 1 := by omega
    rw [dite_eq_left h1, show (⟨k, hk⟩ : Fin (n + 1)) = (⟨k, hk'⟩ : Fin n).castSucc from rfl,
      finSuccEquivLast_castSucc,
      show (⟨k + 1, h1⟩ : Fin (n + 1)) = (⟨k, hk'⟩ : Fin n).succ from rfl, finSuccEquiv_succ]
  · have h1 : ¬k + 1 < n + 1 := by omega
    rw [dite_eq_right h1, show (⟨k, hk⟩ : Fin (n + 1)) = Fin.last n from
      Fin.ext (show k = n by omega), finSuccEquivLast_last, Option.map_none]

/-- A column between the two plaquettes crosses the seam exactly once. -/
private lemma odd_column_seam (a b : Plaq[n, m]) (i : Fin n)
    (h : ¬(i.val < a.1.val ↔ i.val < b.1.val)) :
    Odd #((range (m + 1)).filter
      fun k ↦ (.inl (i, Fin.clamp k m) : Bond[n, m]) ∈ Seam[a, b]) := by
  have h1 : (range (m + 1)).filter
      (fun k ↦ (.inl (i, Fin.clamp k m) : Bond[n, m]) ∈ Seam[a, b]) = {0} := by
    ext k
    simp only [mem_filter, mem_range, mem_singleton, mem_symmDiff, inl_mem_boxPath, Fin.ext_iff,
      Fin.val_clamp, Fin.val_zero]
    omega
  rw [h1, card_singleton]
  exact odd_one

/-- A row between the two plaquettes crosses the seam exactly once. -/
private lemma odd_row_seam (a b : Plaq[n, m]) (j : Fin m)
    (h : ¬(j.val < a.2.val ↔ j.val < b.2.val)) :
    Odd #((range (n + 1)).filter
      fun k ↦ (.inr (Fin.clamp k n, j) : Bond[n, m]) ∈ Seam[a, b]) := by
  set r : Fin (n + 1) := if j.val < a.2.val then a.1 else b.1 with hr
  have h1 : (range (n + 1)).filter
      (fun k ↦ (.inr (Fin.clamp k n, j) : Bond[n, m]) ∈ Seam[a, b]) = {r.val} := by
    ext k
    have := a.1.isLt
    have := b.1.isLt
    simp only [mem_filter, mem_range, mem_singleton, mem_symmDiff, inr_mem_boxPath, Fin.ext_iff,
      Fin.val_clamp, hr]
    split_ifs <;> omega
  rw [h1, card_singleton]
  exact odd_one

/-- The `t`-th coordinate between `x` and `y` separates them. -/
private lemma not_lt_iff_lt_of_lt_dist {x y t : ℕ} (ht : t < Nat.dist x y) :
    ¬(min x y + t < x ↔ min x y + t < y) := by
  unfold Nat.dist at ht
  omega

private lemma min_add_lt {x y t k : ℕ} (hx : x < k + 1) (hy : y < k + 1) (ht : t < Nat.dist x y) :
    min x y + t < k := by
  unfold Nat.dist at ht
  omega

/-- **The columns between two plaquettes cross their seam**, so the correlation decays in the
horizontal distance. -/
private lemma correlation_plaquette_le_exp_fst {β₁ β β' μ : ℝ} (hβ₁ : 0 ≤ β₁) (hββ : β₁ ≤ β)
    (hμ : 0 ≤ μ) (hK : tanh β' = exp (-2 * β))
    (hm : ∀ t ∈ Set.Icc β₁ β, ∀ v, μ ≤ ⟨Wired[n, m]; boxWiredEnds, t; v, none⟩)
    (a b : Plaq[n, m]) :
    ⟨Plaq[n, m]; boxDualEnds, β'; a, b⟩ ≤
      exp (-(2 * Nat.dist a.1.val b.1.val * μ ^ 2 * (β - β₁))) := by
  set c : Fin (Nat.dist a.1.val b.1.val) → Fin n := fun t ↦
    ⟨min a.1.val b.1.val + t.val, min_add_lt a.1.isLt b.1.isLt t.isLt⟩ with hc
  rw [correlation_plaquette_eq_seam hK]
  have h := Ising.sum_exp_seam_div_le_exp (boxWiredEnds (n := n) (m := m)) none (Seam[a, b])
    (fun _ : Fin (Nat.dist a.1.val b.1.val) ↦ m + 1) (fun t ↦ columnWalk (c t))
    (fun t k ↦ .inl (c t, Fin.clamp k m)) hβ₁ hββ hμ (fun _ ↦ by simp [columnWalk])
    (fun _ ↦ by simp [columnWalk]) (fun t k hk ↦ by rw [boxWiredEnds_column _ hk])
    (fun t ↦ odd_column_seam a b _ (not_lt_iff_lt_of_lt_dist t.isLt)) (fun x hx y hy hxy ↦ ?_)
    fun t ht _ k _ ↦ hm t ht _
  · rwa [Fintype.card_fin] at h
  · obtain ⟨t, k⟩ := x
    obtain ⟨t', k'⟩ := y
    simp only [coe_sigma, Set.mem_sigma_iff, coe_univ, Set.mem_univ, true_and, coe_range,
      Set.mem_Iio] at hx hy
    simp only [Sum.inl.injEq, Prod.mk.injEq, Fin.ext_iff, Fin.val_clamp, hc] at hxy
    obtain ⟨h1, h2⟩ := hxy
    obtain rfl : t = t' := Fin.ext (by omega)
    obtain rfl : k = k' := by omega
    rfl

/-- **The rows between two plaquettes cross their seam**, so the correlation decays in the vertical
distance. -/
private lemma correlation_plaquette_le_exp_snd {β₁ β β' μ : ℝ} (hβ₁ : 0 ≤ β₁) (hββ : β₁ ≤ β)
    (hμ : 0 ≤ μ) (hK : tanh β' = exp (-2 * β))
    (hm : ∀ t ∈ Set.Icc β₁ β, ∀ v, μ ≤ ⟨Wired[n, m]; boxWiredEnds, t; v, none⟩)
    (a b : Plaq[n, m]) :
    ⟨Plaq[n, m]; boxDualEnds, β'; a, b⟩ ≤
      exp (-(2 * Nat.dist a.2.val b.2.val * μ ^ 2 * (β - β₁))) := by
  set c : Fin (Nat.dist a.2.val b.2.val) → Fin m := fun t ↦
    ⟨min a.2.val b.2.val + t.val, min_add_lt a.2.isLt b.2.isLt t.isLt⟩ with hc
  rw [correlation_plaquette_eq_seam hK]
  have h := Ising.sum_exp_seam_div_le_exp (boxWiredEnds (n := n) (m := m)) none (Seam[a, b])
    (fun _ : Fin (Nat.dist a.2.val b.2.val) ↦ n + 1) (fun t ↦ rowWalk (c t))
    (fun t k ↦ .inr (Fin.clamp k n, c t)) hβ₁ hββ hμ (fun _ ↦ by simp [rowWalk])
    (fun _ ↦ by simp [rowWalk]) (fun t k hk ↦ by rw [boxWiredEnds_row _ hk])
    (fun t ↦ odd_row_seam a b _ (not_lt_iff_lt_of_lt_dist t.isLt)) (fun x hx y hy hxy ↦ ?_)
    fun t ht _ k _ ↦ hm t ht _
  · rwa [Fintype.card_fin] at h
  · obtain ⟨t, k⟩ := x
    obtain ⟨t', k'⟩ := y
    simp only [coe_sigma, Set.mem_sigma_iff, coe_univ, Set.mem_univ, true_and, coe_range,
      Set.mem_Iio] at hx hy
    simp only [Sum.inr.injEq, Prod.mk.injEq, Fin.ext_iff, Fin.val_clamp, hc] at hxy
    obtain ⟨h1, h2⟩ := hxy
    obtain rfl : t = t' := Fin.ext (by omega)
    obtain rfl : k = k' := by omega
    rfl

/-- The site of `ℤ²` of the site of the wired box. -/
private def primalSite (v : Fin n × Fin m) : Site 2 := ![(v.1.val : ℤ), v.2.val]

/-- The bond of `ℤ²` of the bond of the wired box. -/
private def primalBond : Bond[n, m] → Sym2 (Site 2)
  | .inl (i, j) => s(![(i.val : ℤ), (j.val : ℤ) - 1], ![(i.val : ℤ), j.val])
  | .inr (i, j) => s(![(i.val : ℤ) - 1, j.val], ![(i.val : ℤ), j.val])

/-- The volume of `ℤ²` of the wired box. -/
local notation "Δ[" n ", " m "]" =>
  (Finset.image (primalSite (n := n) (m := m)) Finset.univ)

private lemma mem_primalVolume {x : Site 2} :
    x ∈ Δ[n, m] ↔ (0 ≤ x 0 ∧ x 0 < n) ∧ 0 ≤ x 1 ∧ x 1 < m := by
  simp only [mem_image, mem_univ, true_and, primalSite]
  constructor
  · rintro ⟨v, rfl⟩
    have := v.1.isLt
    have := v.2.isLt
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    omega
  · rintro ⟨⟨h0, h0'⟩, h1, h1'⟩
    refine ⟨(⟨(x 0).toNat, by omega⟩, ⟨(x 1).toNat, by omega⟩), ?_⟩
    ext k
    fin_cases k <;> simp [h0, h1]

private lemma primalBond_injective : Function.Injective (primalBond (n := n) (m := m)) := by
  rintro (⟨i, j⟩ | ⟨i, j⟩) (⟨i', j'⟩ | ⟨i', j'⟩) h <;>
    simp only [primalBond, Sym2.eq_iff, funext_iff, Fin.forall_fin_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one] at h
  · obtain ⟨rfl, rfl⟩ : i = i' ∧ j = j' := by
      simp only [Fin.ext_iff]
      omega
    rfl
  · omega
  · omega
  · obtain ⟨rfl, rfl⟩ : i = i' ∧ j = j' := by
      simp only [Fin.ext_iff]
      omega
    rfl

/-- A vector of `ℤ²` with a unit step added. -/
private lemma eq_add_single_two (x : Site 2) (k : Fin 2) :
    x + Pi.single k 1 = ![x 0 + if k = 0 then 1 else 0, x 1 + if k = 1 then 1 else 0] := by
  ext l
  fin_cases k <;> fin_cases l <;> simp

private lemma adj_iff_step {x y : Site 2} : (latticeGraph 2).Adj x y ↔
    (y 0 = x 0 + 1 ∧ y 1 = x 1) ∨ (y 0 = x 0 ∧ y 1 = x 1 + 1) ∨
      (x 0 = y 0 + 1 ∧ x 1 = y 1) ∨ (x 0 = y 0 ∧ x 1 = y 1 + 1) := by
  simp only [latticeGraph_adj_iff_exists, eq_sub_iff_add_eq, Fin.exists_fin_two, funext_iff,
    Fin.forall_fin_two, Pi.add_apply, Pi.single_eq_same, ne_eq, zero_ne_one, one_ne_zero,
    not_false_eq_true, Pi.single_eq_of_ne, add_zero]
  omega

private lemma primalBond_mem [NeZero n] [NeZero m] (e : Bond[n, m]) :
    primalBond e ∈ wiredBonds Δ[n, m] := by
  have := NeZero.pos n
  have := NeZero.pos m
  rw [mem_wiredBonds]
  rcases e with ⟨i, j⟩ | ⟨i, j⟩ <;> have := i.isLt <;> have := j.isLt <;>
    refine ⟨adj_iff_step.2 (by simp), ?_⟩ <;>
    simp only [primalBond, Sym2.mem_iff, and_or_left, exists_or, exists_eq_right,
      mem_primalVolume, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] <;>
    omega

private lemma exists_primalBond {x y : Site 2} (k : Fin 2) (hy : y = x + Pi.single k 1)
    (h : x ∈ Δ[n, m] ∨ y ∈ Δ[n, m]) : ∃ e : Bond[n, m], primalBond e = s(x, y) := by
  have hx : x = ![x 0, x 1] := by
    ext l
    fin_cases l <;> rfl
  subst hy
  rw [eq_add_single_two] at h ⊢
  simp only [mem_primalVolume, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one] at h
  fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, ↓reduceIte, zero_ne_one, one_ne_zero,
    add_zero] at h ⊢
  · refine ⟨.inr (⟨(x 0 + 1).toNat, by omega⟩, ⟨(x 1).toNat, by omega⟩), ?_⟩
    have h0 : (((x 0 + 1).toNat : ℕ) : ℤ) = x 0 + 1 := Int.toNat_of_nonneg (by omega)
    have h1 : (((x 1).toNat : ℕ) : ℤ) = x 1 := Int.toNat_of_nonneg (by omega)
    simp only [primalBond, h0, h1, add_sub_cancel_right]
    rw [← hx]
  · refine ⟨.inl (⟨(x 0).toNat, by omega⟩, ⟨(x 1 + 1).toNat, by omega⟩), ?_⟩
    have h0 : (((x 0).toNat : ℕ) : ℤ) = x 0 := Int.toNat_of_nonneg (by omega)
    have h1 : (((x 1 + 1).toNat : ℕ) : ℤ) = x 1 + 1 := Int.toNat_of_nonneg (by omega)
    simp only [primalBond, h0, h1, add_sub_cancel_right]
    rw [← hx]

private lemma exists_primalBond_eq {b : Sym2 (Site 2)} (hb : b ∈ wiredBonds Δ[n, m]) :
    ∃ e : Bond[n, m], primalBond e = b := by
  induction b using Sym2.ind with
  | _ x y =>
    obtain ⟨hadj, v, hv, hvb⟩ := mem_wiredBonds.1 hb
    have h : x ∈ Δ[n, m] ∨ y ∈ Δ[n, m] := by
      rcases Sym2.mem_iff.1 hvb with rfl | rfl
      exacts [.inl hv, .inr hv]
    obtain ⟨k, hk | hk⟩ := latticeGraph_adj_iff_exists.1 hadj
    · exact exists_primalBond k hk h
    · rw [Sym2.eq_swap]
      exact exists_primalBond k (by rw [show y = x - Pi.single k 1 from hk, sub_add_cancel]) h.symm

/-- The bonds of the wired box are the bonds of `ℤ²` with an end in its volume. -/
private lemma map_wiredVertex_primalBond (σ : Option Δ[n, m] ≃ Wired[n, m])
    (hσ : ∀ v, σ.symm (some v) = some ⟨primalSite v, mem_image_of_mem _ (mem_univ v)⟩)
    (hσ0 : σ.symm none = none) (e : Bond[n, m]) :
    Sym2.map (wiredVertex Δ[n, m]) (primalBond e) =
      Sym2.map σ.symm s((boxWiredEnds e).1, (boxWiredEnds e).2) := by
  have hin (v : Fin n × Fin m) : wiredVertex Δ[n, m] (primalSite v) = σ.symm (some v) := by
    rw [hσ, wiredVertex_of_mem]
  have hout (x : Site 2) (hx : ¬((0 ≤ x 0 ∧ x 0 < n) ∧ 0 ≤ x 1 ∧ x 1 < m)) :
      wiredVertex Δ[n, m] x = σ.symm none := by
    rw [hσ0, wiredVertex_of_notMem (mt mem_primalVolume.1 hx)]
  have key (x : Site 2) (o : Wired[n, m])
      (h : (∃ v, o = some v ∧ x = primalSite v) ∨
        o = none ∧ ¬((0 ≤ x 0 ∧ x 0 < n) ∧ 0 ≤ x 1 ∧ x 1 < m)) :
      wiredVertex Δ[n, m] x = σ.symm o := by
    rcases h with ⟨v, rfl, rfl⟩ | ⟨rfl, hx⟩
    exacts [hin v, hout x hx]
  rcases e with ⟨i, j⟩ | ⟨i, j⟩ <;> simp only [primalBond, boxWiredEnds, Sym2.map_mk] <;>
    refine congrArg₂ (fun a b ↦ s(a, b)) (key _ _ ?_) (key _ _ ?_)
  · refine Fin.cases (.inr ⟨by simp, by simp⟩) (fun j ↦ .inl ⟨(i, j), by simp, ?_⟩) j
    simp [primalSite]
  · refine Fin.lastCases (.inr ⟨by simp, by simp⟩) (fun j ↦ .inl ⟨(i, j), by simp, ?_⟩) j
    simp [primalSite]
  · refine Fin.cases (.inr ⟨by simp, by simp⟩) (fun i ↦ .inl ⟨(i, j), by simp, ?_⟩) i
    simp [primalSite]
  · refine Fin.lastCases (.inr ⟨by simp, by simp⟩) (fun i ↦ .inl ⟨(i, j), by simp, ?_⟩) i
    simp [primalSite]

/-- **The correlation with the ghost is at least the magnetization of the plus state.** -/
private lemma integral_spin_le_wired_correlation [NeZero n] [NeZero m] {t : ℝ} (ht : 0 ≤ t)
    {μ : Measure (IsingConfig 2)} (hμ : IsPlusState 2 t 0 μ) (v : Fin n × Fin m) :
    ∫ ω, spin ω.val 0 ∂μ ≤ ⟨Wired[n, m]; boxWiredEnds, t; some v, none⟩ := by
  let eV : Fin n × Fin m ≃ Δ[n, m] := Equiv.ofBijective
    (fun v ↦ ⟨primalSite v, mem_image_of_mem _ (mem_univ v)⟩)
    ⟨fun a b h ↦ by
      have h' := Subtype.ext_iff.1 h
      have h0 := congrFun h' 0
      have h1 := congrFun h' 1
      simp only [primalSite, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, Nat.cast_inj] at h0 h1
      exact Prod.ext (Fin.ext h0) (Fin.ext h1),
    fun x ↦ by
      obtain ⟨a, -, ha⟩ := mem_image.1 x.property
      exact ⟨a, Subtype.ext ha⟩⟩
  let eB : Bond[n, m] ≃ wiredBonds Δ[n, m] := Equiv.ofBijective
    (fun e ↦ ⟨primalBond e, primalBond_mem e⟩)
    ⟨fun a b h ↦ primalBond_injective (Subtype.ext_iff.1 h), fun b ↦ by
      obtain ⟨e, he⟩ := exists_primalBond_eq b.property
      exact ⟨e, Subtype.ext he⟩⟩
  have hbond := map_wiredVertex_primalBond (Equiv.optionCongr eV).symm (fun _ ↦ rfl) rfl
  refine (hμ.integral_spin_le_integral_gibbsDistribution ht Δ[n, m] (primalSite v)).trans_eq ?_
  have hgauge := RandomCluster.integral_spin_mul_ghost_tilted_bonds
    (fun e : Bond[n, m] ↦ s((boxWiredEnds e).1, (boxWiredEnds e).2)) (fun _ ↦ t) v
  have hE (σ : Fin n × Fin m → ℤˣ) :
      (∑ e : wiredBonds Δ[n, m], t * (Sym2.map
        (fun o ↦ ((Option.elim o (1 : ℤˣ) (σ ∘ eV.symm) : ℤˣ) : ℝ))
          (Sym2.map (wiredVertex Δ[n, m]) e.val)).mul) =
      ∑ e : Bond[n, m], t * Sym2.mul (Sym2.map (fun o ↦ ((Option.elim o (1 : ℤˣ) σ : ℤˣ) : ℝ))
        s((boxWiredEnds e).1, (boxWiredEnds e).2)) := by
    refine (Equiv.sum_comp eB _).symm.trans (sum_congr rfl fun e _ ↦ ?_)
    change t * (Sym2.map _ (Sym2.map (wiredVertex Δ[n, m]) (primalBond e))).mul = _
    rw [hbond, Sym2.map_map]
    refine congrArg (fun f ↦ t * (Sym2.map f s((boxWiredEnds e).1, (boxWiredEnds e).2)).mul)
      (funext fun o ↦ ?_)
    rcases o with _ | a <;> simp
  have harrow (σ : Fin n × Fin m → ℤˣ) :
      Equiv.arrowCongr eV (Equiv.refl ℤˣ) σ = σ ∘ eV.symm := rfl
  rw [integral_gibbsDistribution_isingPotential_bot]
  simp only [spin_updateFinset_bot_decide _ (mem_image_of_mem (primalSite (n := n) (m := m))
    (mem_univ v)), show ∀ h, (⟨primalSite v, h⟩ : Δ[n, m]) = eV v from fun _ ↦ rfl]
  rw [← funext fun τ : Δ[n, m] → ℤˣ ↦ sum_wiredBonds_eq_isingEnergy (d := 2) t τ,
    integral_count_tilted_equiv (Equiv.arrowCongr eV (Equiv.refl ℤˣ))]
  simp only [harrow, hE, Function.comp_apply, Equiv.symm_apply_apply]
  refine hgauge.symm.trans ?_
  simp only [Sym2.map_mk, Sym2.mul_mk, mul_apply, Pi.evalMonoidHom_apply,
    Units.val_mul, Int.cast_mul]

/-- The site of `ℤ²` of the plaquette `a` of the box of side `2R`. -/
private def dualSite (R : ℕ) (a : Plaq[2 * R, 2 * R]) : Site 2 :=
  ![(a.1.val : ℤ) - R, (a.2.val : ℤ) - R]

/-- The box of side `2R` centred at the origin of `ℤ²`. -/
local notation "B[" R "]" =>
  (Fintype.piFinset fun _ : Fin 2 ↦ Finset.Icc (-(R : ℤ)) (R : ℤ))

private lemma mem_dualBox {R : ℕ} {x : Site 2} :
    x ∈ B[R] ↔ (-(R : ℤ) ≤ x 0 ∧ x 0 ≤ R) ∧ -(R : ℤ) ≤ x 1 ∧ x 1 ≤ R := by
  simp only [Fintype.mem_piFinset, Finset.mem_Icc, Fin.forall_fin_two]

private lemma dualSite_mem (R : ℕ) (a : Plaq[2 * R, 2 * R]) : dualSite R a ∈ B[R] := by
  have := a.1.isLt
  have := a.2.isLt
  simp only [mem_dualBox, dualSite, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  omega

private lemma adj_dualSite (R : ℕ) (e : Bond[2 * R, 2 * R]) :
    (latticeGraph 2).Adj (dualSite R (boxDualEnds e).1) (dualSite R (boxDualEnds e).2) := by
  rw [adj_iff_step]
  rcases e with ⟨i, j⟩ | ⟨i, j⟩ <;>
    simp only [boxDualEnds, dualSite, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one,
      true_and, and_true] <;>
    omega

private lemma boxDualEnds_sym2_injective :
    Function.Injective fun e : Bond[n, m] ↦ s((boxDualEnds e).1, (boxDualEnds e).2) := by
  rintro (⟨i, j⟩ | ⟨i, j⟩) (⟨i', j'⟩ | ⟨i', j'⟩) h <;>
    simp only [boxDualEnds, Sym2.eq_iff, Prod.mk.injEq, Fin.ext_iff, Fin.val_succ,
      Fin.val_castSucc] at h
  · obtain ⟨rfl, rfl⟩ : i = i' ∧ j = j' := by
      simp only [Fin.ext_iff]
      omega
    rfl
  · omega
  · omega
  · obtain ⟨rfl, rfl⟩ : i = i' ∧ j = j' := by
      simp only [Fin.ext_iff]
      omega
    rfl

/-- Two plaquettes one step apart are the ends of a bond of the plaquette box. -/
private lemma exists_boxDualEnds (a b : Plaq[n, m])
    (h : (b.1.val = a.1.val + 1 ∧ b.2.val = a.2.val) ∨
      (b.1.val = a.1.val ∧ b.2.val = a.2.val + 1)) :
    ∃ e : Bond[n, m], boxDualEnds e = (a, b) := by
  have := b.1.isLt
  have := b.2.isLt
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · refine ⟨.inl (⟨a.1.val, by omega⟩, a.2), Prod.ext rfl (Prod.ext (Fin.ext ?_) (Fin.ext ?_))⟩
    exacts [h1.symm, h2.symm]
  · refine ⟨.inr (a.1, ⟨a.2.val, by omega⟩), Prod.ext rfl (Prod.ext (Fin.ext ?_) (Fin.ext ?_))⟩
    exacts [h1.symm, h2.symm]

/-- Adjacent plaquettes are the ends of a bond of the plaquette box. -/
private lemma exists_bond_of_adj_dualSite (R : ℕ) (a b : Plaq[2 * R, 2 * R])
    (h : (latticeGraph 2).Adj (dualSite R a) (dualSite R b)) :
    ∃ e : Bond[2 * R, 2 * R], s((boxDualEnds e).1, (boxDualEnds e).2) = s(a, b) := by
  rw [adj_iff_step] at h
  simp only [dualSite, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h
  have key (a b : Plaq[2 * R, 2 * R])
      (h : (b.1.val = a.1.val + 1 ∧ b.2.val = a.2.val) ∨
        (b.1.val = a.1.val ∧ b.2.val = a.2.val + 1)) :
      ∃ e : Bond[2 * R, 2 * R], s((boxDualEnds e).1, (boxDualEnds e).2) = s(a, b) := by
    obtain ⟨e, he⟩ := exists_boxDualEnds a b h
    exact ⟨e, by rw [he]⟩
  rcases h with h | h | h | h
  · exact key a b (.inl (by omega))
  · exact key a b (.inr (by omega))
  · rw [Sym2.eq_swap]
    exact key b a (.inl (by omega))
  · rw [Sym2.eq_swap]
    exact key b a (.inr (by omega))

/-- The Ising energy of the box of `ℤ²` is the sum over the bonds of the plaquette box. -/
private lemma isingEnergy_dualBox (R : ℕ) (β : ℝ)
    (eV : Plaq[2 * R, 2 * R] ≃ (SetLike.coe B[R] : Set (Site 2)))
    (heV : ∀ a, (eV a).val = dualSite R a) (σ : Plaq[2 * R, 2 * R] → ℤˣ) :
    ((latticeGraph 2).induce (SetLike.coe B[R])).isingEnergy 0 (fun _ ↦ β) (σ ∘ eV.symm) =
      ∑ e : Bond[2 * R, 2 * R], β *
        (((σ (boxDualEnds e).1 : ℤ) : ℝ) * ((σ (boxDualEnds e).2 : ℤ) : ℝ)) := by
  classical
  have hedge : ((latticeGraph 2).induce (SetLike.coe B[R])).edgeFinset =
      univ.image fun e : Bond[2 * R, 2 * R] ↦
        s(eV (boxDualEnds e).1, eV (boxDualEnds e).2) := by
    ext x
    induction x using Sym2.ind with
    | _ u v =>
      obtain ⟨a, rfl⟩ := eV.surjective u
      obtain ⟨b, rfl⟩ := eV.surjective v
      rw [mem_edgeFinset, mem_edgeSet, comap_adj]
      simp only [Function.Embedding.subtype_apply, heV, mem_image, mem_univ, true_and]
      have hmap (e : Bond[2 * R, 2 * R]) :
          s(eV (boxDualEnds e).1, eV (boxDualEnds e).2) = s(eV a, eV b) ↔
            s((boxDualEnds e).1, (boxDualEnds e).2) = s(a, b) := by
        simp only [Sym2.eq_iff, eV.injective.eq_iff]
      simp only [hmap]
      constructor
      · exact exists_bond_of_adj_dualSite R a b
      · rintro ⟨e, he⟩
        rcases Sym2.eq_iff.1 he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        exacts [adj_dualSite R e, (adj_dualSite R e).symm]
  rw [isingEnergy_apply, hedge, sum_image]
  · simp only [Pi.zero_apply, zero_mul, sum_const_zero, zero_add, Sym2.map_mk, Sym2.mul_mk,
      Function.comp_apply, Equiv.symm_apply_apply]
  · intro e _ e' _ h
    refine boxDualEnds_sym2_injective ?_
    simpa only [Sym2.eq_iff, eV.injective.eq_iff] using h

/-- **The free box of plaquettes is the box of `ℤ²`.** -/
private lemma integral_dualBox_eq (R : ℕ) (β : ℝ) (a b : Plaq[2 * R, 2 * R]) :
    ∫ σ : (SetLike.coe B[R] : Set (Site 2)) → ℤˣ,
        ((σ ⟨dualSite R a, dualSite_mem R a⟩ : ℤ) : ℝ) *
          ((σ ⟨dualSite R b, dualSite_mem R b⟩ : ℤ) : ℝ) ∂Measure.count.tilted
        (((latticeGraph 2).induce (SetLike.coe B[R])).isingEnergy 0 fun _ ↦ β) =
      ⟨Plaq[2 * R, 2 * R]; boxDualEnds, β; a, b⟩ := by
  classical
  let eV : Plaq[2 * R, 2 * R] ≃ (SetLike.coe B[R] : Set (Site 2)) := Equiv.ofBijective
    (fun a ↦ ⟨dualSite R a, dualSite_mem R a⟩) ⟨fun a b h ↦ by
      have h' := Subtype.ext_iff.1 h
      have h0 := congrFun h' 0
      have h1 := congrFun h' 1
      simp only [dualSite, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, sub_left_inj, Nat.cast_inj] at h0 h1
      exact Prod.ext (Fin.ext h0) (Fin.ext h1),
    fun x ↦ by
      have hx := mem_dualBox.1 (mem_coe.1 x.property)
      refine ⟨(⟨(x.val 0 + R).toNat, by omega⟩, ⟨(x.val 1 + R).toNat, by omega⟩),
        Subtype.ext (funext fun k ↦ ?_)⟩
      fin_cases k <;> simp [dualSite] <;> omega⟩
  rw [integral_count_tilted_equiv (Equiv.arrowCongr eV (Equiv.refl ℤˣ))]
  have harrow (σ : Plaq[2 * R, 2 * R] → ℤˣ) :
      Equiv.arrowCongr eV (Equiv.refl ℤˣ) σ = σ ∘ eV.symm := rfl
  have heV (a) : eV.symm ⟨dualSite R a, dualSite_mem R a⟩ = a := eV.symm_apply_apply a
  simp only [harrow, Function.comp_apply, heV, mul_apply, Pi.evalMonoidHom_apply,
    Units.val_mul, Int.cast_mul]
  congr 2
  funext σ
  exact isingEnergy_dualBox R β eV (fun _ ↦ rfl) σ

/-- **An ordered phase at `β` forces exponential decay at the dual temperature.** -/
private lemma integral_spin_mul_spin_le_of_magnetization {β₁ β β' μ : ℝ} (hβ₁ : 0 ≤ β₁)
    (hββ : β₁ ≤ β) (hβ' : 0 ≤ β') (hμ : 0 ≤ μ) (hK : tanh β' = exp (-2 * β))
    (hm : ∀ n m : ℕ, ∀ [NeZero n] [NeZero m], ∀ t ∈ Set.Icc β₁ β, ∀ v,
      μ ≤ ⟨Wired[n, m]; boxWiredEnds, t; v, none⟩)
    (Λ : Finset (Site 2)) (ho : 0 ∈ Λ) (z : (SetLike.coe Λ : Set (Site 2))) (i : Fin 2) :
    ∫ σ, ((σ ⟨0, ho⟩ : ℤ) : ℝ) * ((σ z : ℤ) : ℝ) ∂Measure.count.tilted
        (((latticeGraph 2).induce (SetLike.coe Λ)).isingEnergy 0 fun _ ↦ β') ≤
      1 * exp (-(2 * μ ^ 2 * (β - β₁))) ^ (z.val i).natAbs := by
  classical
  set R : ℕ := Λ.sup (fun x ↦ max (x 0).natAbs (x 1).natAbs) + 1 with hR
  have : NeZero (2 * R) := ⟨by omega⟩
  have hsub : Λ ⊆ B[R] := fun x hx ↦ by
    have := Finset.le_sup (f := fun x : Site 2 ↦ max (x 0).natAbs (x 1).natAbs) hx
    rw [mem_dualBox]
    omega
  have hmono := (latticeGraph 2).integral_tilted_isingEnergy_induce_mono hsub (h := 0)
    (J := fun _ ↦ β') (fun _ ↦ le_rfl) (fun _ _ ↦ hβ')
    (Pi.evalMonoidHom (fun _ ↦ ℤˣ) ⟨0, ho⟩ * Pi.evalMonoidHom (fun _ ↦ ℤˣ) z)
  simp only [mul_apply, Pi.evalMonoidHom_apply, Units.val_mul, Int.cast_mul,
    Pi.zero_apply] at hmono
  have hz := mem_dualBox.1 (hsub z.property)
  set a : Plaq[2 * R, 2 * R] := (⟨R, by omega⟩, ⟨R, by omega⟩) with ha
  set b : Plaq[2 * R, 2 * R] :=
    (⟨(z.val 0 + R).toNat, by omega⟩, ⟨(z.val 1 + R).toNat, by omega⟩) with hb
  have h0 : (0 : Site 2) = dualSite R a := by
    ext k
    fin_cases k <;> simp [dualSite, ha]
  have hzb : z.val = dualSite R b := by
    ext k
    fin_cases k <;> simp [dualSite, hb] <;> omega
  have hbox := integral_dualBox_eq R β' a b
  simp only [← h0, ← hzb] at hbox
  refine hmono.trans (hbox.trans_le ?_)
  have hn := hm (2 * R) (2 * R)
  rw [one_mul, ← exp_natCast_mul]
  fin_cases i
  · refine (correlation_plaquette_le_exp_fst hβ₁ hββ hμ hK hn a b).trans_eq (congrArg exp ?_)
    have : Nat.dist a.1.val b.1.val = (z.val 0).natAbs := by
      simp only [ha, hb, Nat.dist]
      omega
    rw [this, Fin.zero_eta]
    ring
  · refine (correlation_plaquette_le_exp_snd hβ₁ hββ hμ hK hn a b).trans_eq (congrArg exp ?_)
    have : Nat.dist a.2.val b.2.val = (z.val 1).natAbs := by
      simp only [ha, hb, Nat.dist]
      omega
    rw [this, Fin.mk_one]
    ring

/-- The self-dual coupling: `tanh β = exp (-2β)` at `β = log (1 + √2) / 2`. -/
private lemma tanh_log_one_add_sqrt_two :
    tanh (log (1 + √2) / 2) = exp (-2 * (log (1 + √2) / 2)) := by
  have h2 : √2 * √2 = 2 := mul_self_sqrt two_pos.le
  have hpos : 0 < 1 + √2 := by positivity
  have he : exp (log (1 + √2) / 2) * exp (log (1 + √2) / 2) = 1 + √2 := by
    rw [← exp_add, add_halves, exp_log hpos]
  rw [show -2 * (log (1 + √2) / 2) = -log (1 + √2) by ring, exp_neg, exp_log hpos,
    tanh_eq_sinh_div_cosh, sinh_eq, cosh_eq, exp_neg]
  have hx := exp_pos (log (1 + √2) / 2)
  field_simp
  linear_combination (1 + √2) * he - he + h2

/-- **The critical inverse temperature of the Ising model on the square lattice** is
`log (1 + √2) / 2` (Kramers and Wannier; Onsager). -/
theorem isingCriticalBeta_two_eq : isingCriticalBeta 2 = ENNReal.ofReal (log (1 + √2) / 2) := by
  refine le_antisymm isingCriticalBeta_two_le (not_lt.1 fun h ↦ ?_)
  obtain ⟨β₁, hβ₁, h1, h2⟩ := ENNReal.lt_iff_exists_real_btwn.1 h
  set βc := log (1 + √2) / 2 with hβc
  have h12 : β₁ < βc := (ENNReal.ofReal_lt_ofReal_iff'.1 h2).1
  set β := (β₁ + βc) / 2 with hβ
  have hβ1 : β₁ < β := by rw [hβ]; linarith
  have hβ2 : β < βc := by rw [hβ]; linarith
  set y := exp (-2 * β) with hy
  have hy1 : y ∈ Set.Ioo (-1 : ℝ) 1 :=
    ⟨by linarith [exp_pos (-2 * β)], exp_lt_one_iff.2 (by linarith)⟩
  set β' := artanh y
  have hK : tanh β' = y := tanh_artanh hy1
  have hdual : βc < β' := by
    have hc : tanh βc = exp (-2 * βc) := tanh_log_one_add_sqrt_two
    have hlt : tanh βc < y := by
      rw [hc, hy, exp_lt_exp]
      linarith
    rw [← artanh_tanh βc]
    exact artanh_lt_artanh (by rw [hc]; linarith [exp_pos (-2 * βc)]) hy1.2 hlt
  obtain ⟨μ, hμ, -⟩ := exists_isPlusState (d := 2) hβ₁ 0
  set M := ∫ ω, spin ω.val 0 ∂μ with hM
  have hMpos : 0 < M := hμ.integral_spin_pos_of_criticalBeta_lt h1
  have hm (n m : ℕ) [NeZero n] [NeZero m] (t : ℝ) (ht : t ∈ Set.Icc β₁ β)
      (v : Wired[n, m]) : min M 1 ≤ ⟨Wired[n, m]; boxWiredEnds, t; v, none⟩ := by
    rcases v with _ | v
    · have : IsProbabilityMeasure (Measure.count.tilted fun σ : Wired[n, m] → ℤˣ ↦
          ∑ e : Bond[n, m], t * ((s[Wired[n, m]; (boxWiredEnds e).1,
            (boxWiredEnds e).2] σ : ℤ) : ℝ)) := isProbabilityMeasure_tilted .of_finite
      refine (min_le_right _ _).trans_eq ?_
      simp only [mul_apply, Pi.evalMonoidHom_apply, Int.units_mul_self, Units.val_one,
        Int.cast_one, integral_const, probReal_univ, smul_eq_mul, mul_one]
    obtain ⟨ν, hν, -⟩ := exists_isPlusState (d := 2) (hβ₁.trans ht.1) 0
    exact (min_le_left _ _).trans ((hμ.integral_spin_mono hβ₁ ht.1 le_rfl le_rfl hν).trans
      (integral_spin_le_wired_correlation (hβ₁.trans ht.1) hν v))
  have huniq : ∃! ν, IsIsingGibbs 2 β' 0 ν := by
    have hmin : 0 < min M 1 := lt_min hMpos one_pos
    have hβ'0 : 0 ≤ β' := (div_nonneg (log_nonneg (by linarith [sqrt_nonneg (2 : ℝ)]))
      two_pos.le).trans hdual.le
    refine existsUnique_isIsingGibbs_of_forall_integral_spin_mul_spin_le hβ'0 (C := 1)
      (exp_pos _).le (exp_lt_one_iff.2 (neg_lt_zero.2 ?_))
      (integral_spin_mul_spin_le_of_magnetization hβ₁ hβ1.le hβ'0 hmin.le hK hm)
    exact mul_pos (mul_pos two_pos (pow_pos hmin 2)) (sub_pos.2 hβ1)
  have hle : ENNReal.ofReal β' ≤ isingCriticalBeta 2 := by
    rw [isingCriticalBeta_def]
    have h0 : 0 ≤ β' := (div_nonneg (log_nonneg (by linarith [sqrt_nonneg (2 : ℝ)]))
      two_pos.le).trans hdual.le
    exact le_iSup_of_le β' (le_iSup₂_of_le h0 huniq le_rfl)
  exact absurd ((hle.trans_lt h1).trans h2)
    (not_lt.2 (ENNReal.ofReal_le_ofReal hdual.le))

end TauCeti
