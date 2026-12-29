/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.LatticeFieldTheory.GaussianDomination
public import Mathlib.Data.ZMod.Basic

/-!
# Gaussian domination on the discrete torus

The torus `(ℤ / 2 n ℤ)^ι` with its nearest-neighbour bonds `(x, x + eᵢ)` has a reflection through
every plane between two layers, and every bond is cut by one of them. Hence shifting the bonds does
not increase the partition function, for every single-site measure.

## Main results

* `TauCeti.exists_bondReflection_torus`: every bond of the torus is cut by a reflection.
* `TauCeti.integral_exp_neg_sum_norm_sq_torus_le`: Gaussian domination on the torus.

## References

* J. Fröhlich, B. Simon, T. Spencer, *Infrared bounds, phase transitions and continuous symmetry
  breaking*, Comm. Math. Phys. 50 (1976), 79-95.
* S. Friedli and Y. Velenik, *Statistical Mechanics of Lattice Systems*, Cambridge University
  Press, 2017, Chapter 10.
-/

public section

open MeasureTheory Real SimpleGraph

namespace TauCeti

variable {n : ℕ}

private lemma val_neg_sub_one [NeZero n] (y : ZMod (2 * n)) : (-y - 1).val = 2 * n - 1 - y.val := by
  have hy := y.val_lt
  have h : (-y - 1 : ZMod (2 * n)) = ((2 * n - 1 - y.val : ℕ) : ZMod (2 * n)) := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega : 1 ≤ 2 * n), ZMod.natCast_self,
      ZMod.natCast_zmod_val]
    push_cast
    ring
  rw [h, ZMod.val_natCast_of_lt (by omega)]

private lemma val_add_one_of_lt [NeZero n] {y : ZMod (2 * n)} (hy : y.val + 1 < 2 * n) :
    (y + 1).val = y.val + 1 := by
  have h : y + 1 = ((y.val + 1 : ℕ) : ZMod (2 * n)) := by
    rw [Nat.cast_add, ZMod.natCast_zmod_val, Nat.cast_one]
  rw [h, ZMod.val_natCast_of_lt hy]

private lemma add_one_eq_zero_of_val [NeZero n] {y : ZMod (2 * n)} (hy : y.val + 1 = 2 * n) :
    y + 1 = 0 := by
  rw [← ZMod.natCast_zmod_val y, ← Nat.cast_one, ← Nat.cast_add, hy, ZMod.natCast_self]

universe u

variable {ι : Type u} [DecidableEq ι]

/-- The reflection of the `i`-th coordinate through the plane below the layer `a`. -/
local notation "θ[" i ", " a "]" x:max => Function.update x i (2 * a - 1 - (x : _ → ZMod _) i)

/-- The nearest-neighbour bond `k = (x, j)` of the torus. -/
local notation "β[" n "]" =>
  (fun k : (ι → ZMod (2 * n)) × ι ↦ (Prod.fst k, Prod.fst k + Pi.single (Prod.snd k) 1))

private lemma refl_refl (i : ι) (a : ZMod (2 * n)) (x : ι → ZMod (2 * n)) :
    θ[i, a] (θ[i, a] x) = x := by
  rw [Function.update_self, Function.update_idem, show 2 * a - 1 - (2 * a - 1 - x i) = x i by ring,
    Function.update_eq_self]

private lemma val_refl [NeZero n] (i : ι) (a : ZMod (2 * n)) (x : ι → ZMod (2 * n)) :
    ((θ[i, a] x) i - a).val = 2 * n - 1 - (x i - a).val := by
  rw [Function.update_self, show 2 * a - 1 - x i - a = -(x i - a) - 1 by ring, val_neg_sub_one]

private lemma refl_add_single_of_ne {i j : ι} (hj : j ≠ i) (a : ZMod (2 * n))
    (x : ι → ZMod (2 * n)) : θ[i, a] (x + Pi.single j 1) = θ[i, a] x + Pi.single j 1 := by
  ext l
  obtain rfl | hl := eq_or_ne l i
  · simp [Pi.single_eq_of_ne hj.symm]
  · simp [Function.update_of_ne hl]

private lemma refl_add_single_self (i : ι) (a : ZMod (2 * n)) (x : ι → ZMod (2 * n)) :
    θ[i, a] (x + Pi.single i 1) + Pi.single i 1 = θ[i, a] x := by
  ext l
  obtain rfl | hl := eq_or_ne l i
  · simp only [Pi.add_apply, Function.update_self, Pi.single_eq_same]
    ring
  · simp [Function.update_of_ne hl, Pi.single_eq_of_ne hl]

omit [DecidableEq ι] in
/-- Two sites which agree off the `i`-th coordinate and lie in the same layer are equal. -/
private lemma eq_of_val_sub [NeZero n] {i : ι} {a : ZMod (2 * n)} {x y : ι → ZMod (2 * n)}
    (h : ∀ l ≠ i, x l = y l) (hv : (x i - a).val = (y i - a).val) : x = y := by
  ext l
  obtain rfl | hl := eq_or_ne l i
  · exact sub_left_injective (ZMod.val_injective _ hv)
  · exact h l hl

private lemma val_add_single [NeZero n] {i : ι} {a : ZMod (2 * n)} {x : ι → ZMod (2 * n)}
    (hx : (x i - a).val + 1 < 2 * n) :
    ((x + Pi.single i 1 : ι → ZMod (2 * n)) i - a).val = (x i - a).val + 1 := by
  rw [Pi.add_apply, Pi.single_eq_same, add_sub_right_comm, val_add_one_of_lt hx]

private lemma val_add_single_of_ne {i j : ι} (hj : j ≠ i) (a : ZMod (2 * n))
    (x : ι → ZMod (2 * n)) :
    ((x + Pi.single j 1 : ι → ZMod (2 * n)) i - a).val = (x i - a).val := by
  rw [Pi.add_apply, Pi.single_eq_of_ne hj.symm, add_zero]

/-- On the layer below the plane the reflection is one step up. -/
private lemma refl_eq_add_single [NeZero n] {i : ι} {a : ZMod (2 * n)} {x : ι → ZMod (2 * n)}
    (hx : (x i - a).val = n - 1) : θ[i, a] x = x + Pi.single i 1 := by
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  refine eq_of_val_sub (i := i) (a := a) (fun l hl ↦ by simp [hl]) ?_
  rw [val_refl, val_add_single (by omega), hx]
  omega

/-- On the first layer the reflection is one step down. -/
private lemma refl_add_single_of_val_eq_zero [NeZero n] {i : ι} {a : ZMod (2 * n)}
    {x : ι → ZMod (2 * n)} (hx : (x i - a).val = 0) : θ[i, a] x + Pi.single i 1 = x := by
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have h1 : ((θ[i, a] x) i - a).val + 1 = 2 * n := by rw [val_refl, hx]; omega
  refine eq_of_val_sub (i := i) (a := a) (fun l hl ↦ by simp [hl]) ?_
  rw [Pi.add_apply, Pi.single_eq_same, add_sub_right_comm, add_one_eq_zero_of_val h1,
    ZMod.val_zero, hx]

/-- The sites of one half: the layers `a, …, a + n - 1`. -/
local notation "W[" i ", " a "]" => {x : ι → ZMod (2 * n) // ZMod.val (x i - a) < n}

/-- The bonds inside one half. -/
local notation "M[" i ", " a "]" =>
  {m : W[i, a] × ι // Prod.snd m = i → ZMod.val (Subtype.val (Prod.fst m) i - a) + 1 < n}

/-- The two faces of cut bonds. -/
local notation "N[" i ", " a "]" =>
  ({w : W[i, a] // ZMod.val (Subtype.val w i - a) = n - 1} ⊕
    {w : W[i, a] // ZMod.val (Subtype.val w i - a) = 0})

/-- The sites of the torus as two copies of a half. -/
local notation "𝒮[" i ", " a "]" =>
  (Sum.elim (fun w : W[i, a] ↦ Subtype.val w) fun w : W[i, a] ↦ θ[i, a] (Subtype.val w))

/-- The bonds of the torus, sorted by the reflection: those of one half, their mirror images, and
the two faces of cut bonds. -/
local notation "ℬ[" i ", " a "]" =>
  (Sum.elim
    (Sum.elim (fun m : M[i, a] ↦ (Subtype.val (Prod.fst (Subtype.val m)), Prod.snd (Subtype.val m)))
      fun m : M[i, a] ↦
        ite (Prod.snd (Subtype.val m) = i)
          (θ[i, a] (Subtype.val (Prod.fst (Subtype.val m)) + Pi.single i 1), Prod.snd
            (Subtype.val m))
          (θ[i, a] (Subtype.val (Prod.fst (Subtype.val m))), Prod.snd (Subtype.val m)))
    (Sum.elim
      (fun w : {w : W[i, a] // ZMod.val (Subtype.val w i - a) = n - 1} ↦
        (Subtype.val (Subtype.val w), i))
      fun w : {w : W[i, a] // ZMod.val (Subtype.val w i - a) = 0} ↦
        (θ[i, a] (Subtype.val (Subtype.val w)), i)))

/-- The bond `k` is read backwards when it starts in the far half and is normal to the plane. -/
local notation "ε[" i ", " a "]" k:max =>
  (ite (Prod.snd k = i ∧ n ≤ ZMod.val (Prod.fst k i - a)) (-1 : ℤˣ) 1)

private lemma bijective_site [NeZero n] (i : ι) (a : ZMod (2 * n)) :
    Function.Bijective 𝒮[i, a] := by
  have hhi (w : {x : ι → ZMod (2 * n) // (x i - a).val < n}) :
      n ≤ ((θ[i, a] (w.val)) i - a).val := by
    have := w.property
    rw [val_refl]
    omega
  refine ⟨?_, fun x ↦ ?_⟩
  · rintro (w | w) (w' | w') h <;> simp only [Sum.elim_inl, Sum.elim_inr] at h
    · rw [Subtype.ext h]
    · exact absurd w.property (h ▸ hhi w').not_gt
    · exact absurd w'.property (h ▸ hhi w).not_gt
    · have := congrArg (fun y ↦ θ[i, a] y) h
      simp only [refl_refl] at this
      rw [Subtype.ext this]
  · by_cases hx : (x i - a).val < n
    · exact ⟨.inl ⟨x, hx⟩, rfl⟩
    have := (x i - a).val_lt
    exact ⟨.inr ⟨θ[i, a] x, by rw [val_refl]; omega⟩, refl_refl i a x⟩

/-- The kind of a bond can be read off from its layer and direction. -/
private lemma kind_bond [NeZero n] (i : ι) (a : ZMod (2 * n)) (z : (M[i, a] ⊕ M[i, a]) ⊕ N[i, a]) :
    (if ((ℬ[i, a] z).1 i - a).val < n then
      (if (ℬ[i, a] z).2 = i ∧ ((ℬ[i, a] z).1 i - a).val + 1 = n then 2 else 0)
    else (if (ℬ[i, a] z).2 = i ∧ ((ℬ[i, a] z).1 i - a).val + 1 = 2 * n then 3 else 1)) =
      Sum.elim (Sum.elim (fun _ ↦ 0) fun _ ↦ 1) (Sum.elim (fun _ ↦ 2) fun _ ↦ (3 : ℕ)) z := by
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have key (k : (ι → ZMod (2 * n)) × ι) (y c : ℕ) (hy : (k.1 i - a).val = y)
      (hc : (if y < n then (if k.2 = i ∧ y + 1 = n then 2 else 0)
        else (if k.2 = i ∧ y + 1 = 2 * n then 3 else 1)) = c) :
      (if (k.1 i - a).val < n then (if k.2 = i ∧ (k.1 i - a).val + 1 = n then 2 else 0)
        else (if k.2 = i ∧ (k.1 i - a).val + 1 = 2 * n then 3 else 1)) = c := by
    subst hy
    exact hc
  rcases z with (m | m) | (w | w)
  · have hw := m.val.1.property
    have hm := m.property
    refine key _ (m.val.1.val i - a).val 0 rfl ?_
    have h1 : ¬(m.val.2 = i ∧ (m.val.1.val i - a).val + 1 = n) := fun h ↦ by
      have := hm h.1
      omega
    exact (ite_eq_left hw).trans (ite_eq_right h1)
  · have hw := m.val.1.property
    by_cases hj : m.val.2 = i
    · have hm := m.property hj
      have hb : ℬ[i, a] (.inl (.inr m)) = (θ[i, a] (m.val.1.val + Pi.single i 1), m.val.2) := by
        simp only [Sum.elim_inl, Sum.elim_inr, ite_eq_left hj]
      refine key _ (2 * n - 1 - ((m.val.1.val i - a).val + 1)) 1
        (by rw [hb, val_refl, val_add_single (by omega)]) ?_
      rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    · have hb : ℬ[i, a] (.inl (.inr m)) = (θ[i, a] (m.val.1.val), m.val.2) := by
        simp only [Sum.elim_inl, Sum.elim_inr, ite_eq_right hj]
      refine key _ (2 * n - 1 - (m.val.1.val i - a).val) 1 (by rw [hb, val_refl]) ?_
      have h1 : ¬((ℬ[i, a] (.inl (.inr m))).2 = i ∧
          2 * n - 1 - (m.val.1.val i - a).val + 1 = 2 * n) := fun h ↦ hj (by rw [hb] at h; exact
          h.1)
      exact (ite_eq_right (by omega)).trans (ite_eq_right h1)
  · have := w.property
    refine key _ (w.val.val i - a).val 2 rfl ?_
    exact (ite_eq_left (by omega)).trans (ite_eq_left ⟨rfl, by omega⟩)
  · refine key _ (2 * n - 1) 3 ?_ ?_
    · change ((θ[i, a] (w.val.val)) i - a).val = 2 * n - 1
      rw [val_refl, w.property, Nat.sub_zero]
    · exact (ite_eq_right (by omega)).trans (ite_eq_left ⟨rfl, by omega⟩)

private lemma injective_bond [NeZero n] (i : ι) (a : ZMod (2 * n)) :
    Function.Injective ℬ[i, a] := by
  intro z z' h
  have hcz : Sum.elim (Sum.elim (fun _ ↦ 0) fun _ ↦ 1) (Sum.elim (fun _ ↦ 2) fun _ ↦ (3 : ℕ)) z =
      Sum.elim (Sum.elim (fun _ ↦ 0) fun _ ↦ 1) (Sum.elim (fun _ ↦ 2) fun _ ↦ (3 : ℕ)) z' := by
    rw [← kind_bond i a z, ← kind_bond i a z', h]
  rcases z with (m | m) | (w | w) <;> rcases z' with (m' | m') | (w' | w') <;>
    simp only [Sum.elim_inl, Sum.elim_inr] at hcz <;> (try omega) <;> clear hcz
  · simp only [Sum.elim_inl, Prod.mk.injEq] at h
    exact congrArg _ (congrArg _ (Subtype.ext (Prod.ext (Subtype.ext h.1) h.2)))
  · have hj : m.val.2 = m'.val.2 := by
      have := congrArg Prod.snd h
      simp only [Sum.elim_inl, Sum.elim_inr] at this
      split_ifs at this <;> exact this
    have hx : m.val.1.val = m'.val.1.val := by
      have := congrArg (fun k ↦ θ[i, a] k.1) h
      simp only [Sum.elim_inl, Sum.elim_inr, ← hj] at this
      split_ifs at this <;> simp only [refl_refl] at this
      · exact add_right_cancel this
      · exact this
    exact congrArg _ (congrArg _ (Subtype.ext (Prod.ext (Subtype.ext hx) hj)))
  · simp only [Sum.elim_inl, Sum.elim_inr, Prod.mk.injEq] at h
    exact congrArg _ (congrArg _ (Subtype.ext (Subtype.ext h.1)))
  · have := congrArg (fun k ↦ θ[i, a] k.1) h
    simp only [Sum.elim_inr, refl_refl] at this
    exact congrArg _ (congrArg _ (Subtype.ext (Subtype.ext this)))

private lemma surjective_bond [NeZero n] (i : ι) (a : ZMod (2 * n)) :
    Function.Surjective ℬ[i, a] := by
  rintro ⟨x, j⟩
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hlt := (x i - a).val_lt
  by_cases hx : (x i - a).val < n
  · by_cases hcut : j = i ∧ (x i - a).val + 1 = n
    · exact ⟨.inr (.inl ⟨⟨x, hx⟩, by change (x i - a).val = n - 1; omega⟩),
        by simp [hcut.1]⟩
    refine ⟨.inl (.inl ⟨(⟨x, hx⟩, j), fun hj ↦ ?_⟩), rfl⟩
    have : (x i - a).val + 1 ≠ n := fun h ↦ hcut ⟨hj, h⟩
    change (x i - a).val + 1 < n
    omega
  by_cases hj : j = i
  · subst hj
    by_cases htop : (x j - a).val + 1 = 2 * n
    · refine ⟨.inr (.inr ⟨⟨θ[j, a] x, by rw [val_refl]; omega⟩, ?_⟩), ?_⟩
      · change ((θ[j, a] x) j - a).val = 0
        rw [val_refl]
        omega
      · simp only [Sum.elim_inr, refl_refl]
    have hv : ((θ[j, a] (x + Pi.single j 1)) j - a).val = 2 * n - 2 - (x j - a).val := by
      rw [val_refl, val_add_single (by omega)]
      omega
    refine ⟨.inl (.inr ⟨(⟨θ[j, a] (x + Pi.single j 1), by omega⟩, j), fun _ ↦ ?_⟩), ?_⟩
    · change ((θ[j, a] (x + Pi.single j 1)) j - a).val + 1 < n
      omega
    · simp only [Sum.elim_inl, Sum.elim_inr, ite_true, refl_add_single_self, refl_refl]
  refine ⟨.inl (.inr ⟨(⟨θ[i, a] x, by rw [val_refl]; omega⟩, j), fun h ↦ absurd h hj⟩), ?_⟩
  simp only [Sum.elim_inl, Sum.elim_inr, ite_eq_right hj, refl_refl]

/-- Reading a bond from a given end. -/
private lemma ends_of_sign (i : ι) (a : ZMod (2 * n)) (k : (ι → ZMod (2 * n)) × ι)
    {u v : ι → ZMod (2 * n)}
    (h : (¬(k.2 = i ∧ n ≤ (k.1 i - a).val) ∧ u = k.1 ∧ v = k.1 + Pi.single k.2 1) ∨
      ((k.2 = i ∧ n ≤ (k.1 i - a).val) ∧ u = k.1 + Pi.single k.2 1 ∧ v = k.1)) :
    (if ε[i, a] k = 1 then β[n] k else (β[n] k).swap) = (u, v) := by
  obtain ⟨h0, rfl, rfl⟩ | ⟨h0, rfl, rfl⟩ := h
  · rw [ite_eq_right h0, ite_eq_left rfl]
  · have h1 : (-1 : ℤˣ) ≠ 1 := by decide
    rw [ite_eq_left h0, ite_eq_right h1, Prod.swap_prod_mk]

/-- A bond inside the first half. -/
private lemma ends_left (i : ι) (a : ZMod (2 * n)) (m : M[i, a]) :
    (if ε[i, a] (ℬ[i, a] (.inl (.inl m))) = 1 then β[n] (ℬ[i, a] (.inl (.inl m)))
      else (β[n] (ℬ[i, a] (.inl (.inl m)))).swap) =
      (m.val.1.val, m.val.1.val + Pi.single m.val.2 1) :=
  ends_of_sign i a _ (.inl ⟨fun h ↦ (h.2.trans_lt m.val.1.property).false, rfl, rfl⟩)

/-- A bond inside the second half. -/
private lemma ends_right [NeZero n] (i : ι) (a : ZMod (2 * n)) (m : M[i, a]) :
    (if ε[i, a] (ℬ[i, a] (.inl (.inr m))) = 1 then β[n] (ℬ[i, a] (.inl (.inr m)))
      else (β[n] (ℬ[i, a] (.inl (.inr m)))).swap) =
      (θ[i, a] (m.val.1.val), θ[i, a] (m.val.1.val + Pi.single m.val.2 1)) := by
  have hw := m.val.1.property
  refine ends_of_sign i a _ ?_
  by_cases hj : m.val.2 = i
  · have hm := m.property hj
    have hb : ℬ[i, a] (.inl (.inr m)) = (θ[i, a] (m.val.1.val + Pi.single i 1), i) := by
      simp only [Sum.elim_inl, Sum.elim_inr, ite_eq_left hj]
      rw [hj]
    have hv : n ≤ ((θ[i, a] (m.val.1.val + Pi.single i 1)) i - a).val := by
      rw [val_refl, val_add_single (by omega)]
      omega
    rw [hb, hj]
    exact .inr ⟨⟨rfl, hv⟩, (refl_add_single_self i a _).symm, rfl⟩
  · have hb : ℬ[i, a] (.inl (.inr m)) = (θ[i, a] (m.val.1.val), m.val.2) := by
      simp only [Sum.elim_inl, Sum.elim_inr, ite_eq_right hj]
    rw [hb]
    exact .inl ⟨fun h ↦ hj h.1, rfl, refl_add_single_of_ne hj a _⟩

/-- A cut bond joins a site of the first half to its mirror image. -/
private lemma ends_cut [NeZero n] (i : ι) (a : ZMod (2 * n)) (w : N[i, a]) :
    (if ε[i, a] (ℬ[i, a] (.inr w)) = 1 then β[n] (ℬ[i, a] (.inr w))
      else (β[n] (ℬ[i, a] (.inr w))).swap) =
      (Sum.elim (fun w ↦ Subtype.val (Subtype.val w)) (fun w ↦ Subtype.val (Subtype.val w)) w,
        θ[i, a] (Sum.elim (fun w ↦ Subtype.val (Subtype.val w))
          (fun w ↦ Subtype.val (Subtype.val w)) w)) := by
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  refine ends_of_sign i a _ ?_
  rcases w with w | w
  · exact .inl ⟨fun h ↦ w.val.property.not_ge h.2, rfl, refl_eq_add_single w.property⟩
  · have hv : n ≤ ((θ[i, a] (w.val.val)) i - a).val := by
      rw [val_refl, w.property]
      omega
    exact .inr ⟨⟨rfl, hv⟩, (refl_add_single_of_val_eq_zero w.property).symm, rfl⟩

/-- **The reflection of the torus** in the `i`-th direction through the planes below the layers `a`
and `a + n`, as a reflection of its nearest-neighbour bonds. -/
private lemma exists_bondReflection [NeZero n] (i : ι) (a : ZMod (2 * n)) :
    ∃ r : BondReflection.{_, _, u, u, u} (β[n]), ∀ x : ι → ZMod (2 * n), (x i - a).val = n - 1 →
      ∃ m, r.bond (x, i) = .inr m := by
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hbb : Function.Bijective ℬ[i, a] := ⟨injective_bond i a, surjective_bond i a⟩
  set e := (Equiv.ofBijective _ (bijective_site i a)).symm with he
  have hs (z : W[i, a] ⊕ W[i, a]) : e (𝒮[i, a] z) = z :=
    Equiv.ofBijective_symm_apply_apply _ (bijective_site i a) z
  have hend (m : M[i, a]) :
      ((m.val.1.val + Pi.single m.val.2 1 : ι → ZMod (2 * n)) i - a).val < n := by
    have hw := m.val.1.property
    by_cases hj : m.val.2 = i
    · have := m.property hj
      rw [hj, val_add_single (by omega)]
      exact this
    · rwa [val_add_single_of_ne hj]
  refine ⟨{ W := W[i, a], M := M[i, a], N := N[i, a], site := e,
            bond := (Equiv.ofBijective _ hbb).symm, sign := fun k ↦ ε[i, a] k,
            ends := fun m ↦ (m.val.1, ⟨m.val.1.val + Pi.single m.val.2 1, hend m⟩),
            cut := Sum.elim (fun w ↦ Subtype.val w) fun w ↦ Subtype.val w,
            site_left := ?_, site_right := ?_, site_cut := ?_ }, fun x hx ↦ ?_⟩
  · rintro m k rfl
    exact (congrArg (Prod.map e e) (ends_left i a m)).trans
      (Prod.ext (hs (.inl m.val.1)) (hs (.inl ⟨_, hend m⟩)))
  · rintro m k rfl
    exact (congrArg (Prod.map e e) (ends_right i a m)).trans
      (Prod.ext (hs (.inr m.val.1)) (hs (.inr ⟨_, hend m⟩)))
  · rintro w k rfl
    refine (congrArg (Prod.map e e) (ends_cut i a w)).trans (Prod.ext ?_ ?_)
    · rcases w with w | w <;> exact hs (.inl w.val)
    · rcases w with w | w <;> exact hs (.inr w.val)
  · have hxn : (x i - a).val < n := by omega
    refine ⟨.inl ⟨⟨x, hxn⟩, hx⟩, ?_⟩
    exact (Equiv.ofBijective _ hbb).symm_apply_eq.2 rfl

/-- **Every bond of the torus is cut by a reflection.** -/
theorem exists_bondReflection_torus [NeZero n] :
    ∃ r : ι × ZMod (2 * n) → BondReflection.{_, _, u, u, u} (β[n]),
      ∀ k : (ι → ZMod (2 * n)) × ι, ∃ j m, (r j).bond k = .inr m := by
  choose r hr using fun j : ι × ZMod (2 * n) ↦ exists_bondReflection (n := n) j.1 j.2
  refine ⟨r, fun k ↦ ?_⟩
  refine ⟨(k.2, k.1 k.2 - ((n - 1 : ℕ) : ZMod (2 * n))), hr _ k.1 ?_⟩
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  dsimp only
  rw [sub_sub_cancel, ZMod.val_natCast_of_lt (by omega)]

/-- **Gaussian domination on the torus** (Fröhlich–Simon–Spencer): for every finite single-site
measure, shifting the nearest-neighbour bonds of `(ℤ / 2 n ℤ)^ι` does not increase the partition
function. -/
theorem integral_exp_neg_sum_norm_sq_torus_le [NeZero n] [Fintype ι] {S E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] [MeasurableSpace S] (ν : Measure S) [IsFiniteMeasure ν] {φ : S → E}
    (hφ : Measurable φ) (h : (ι → ZMod (2 * n)) × ι → E) :
    ∫ σ : (ι → ZMod (2 * n)) → S,
        exp (-(∑ k : (ι → ZMod (2 * n)) × ι,
          ‖φ (σ k.1) - φ (σ (k.1 + Pi.single k.2 1)) - h k‖ ^ 2) / 2)
        ∂Measure.pi (fun _ ↦ ν) ≤
      ∫ σ : (ι → ZMod (2 * n)) → S,
        exp (-(∑ k : (ι → ZMod (2 * n)) × ι,
          ‖φ (σ k.1) - φ (σ (k.1 + Pi.single k.2 1))‖ ^ 2) / 2)
        ∂Measure.pi (fun _ ↦ ν) := by
  obtain ⟨r, hcut⟩ := exists_bondReflection_torus (ι := ι) (n := n)
  have h0 := integral_exp_neg_sum_norm_sq_le_of_bondReflection ν hφ r hcut h
  simpa only [Pi.zero_apply, sub_zero] using h0

end TauCeti
