/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.LatticeFieldTheory.KramersWannier
public import TauCeti.Combinatorics.SimpleGraph.LatticeGraph
public import LeanMachineLearning.ForMathlib.Probability.LatticeFieldTheory.IsingReflection
public import Mathlib.Data.ZMod.Basic
public import Mathlib.NumberTheory.LegendreSymbol.AddCharacter

/-!
# Duality on the Ising cylinder

The cylinder has `m + 1` periodic rows of `n` sites and free ends. Its dual has one site in each of
the `m n` squares and one pole at each end, so it is the cylinder of `m` rows with all sites of each
end row joined to a pole. Reversing the couplings along a seam, the horizontal bonds of one column,
is dual to the correlation of the two poles.

A horizontal bond `(y, j)` joins `(y, j)` to `(y, j + 1)`, and a vertical bond `(y, j)` joins
`(y, j)` to `(y + 1, j)`. The dual sites are read in the `m + 2` entries of `dualCylinderColumn j`,
whose first and last entries are the two poles.

## Main results

* `Ising.sum_exp_seam_cylinder_mul_sum_exp_eq`: the seam is dual to the correlation of the poles.

## References

* H. A. Kramers, G. H. Wannier, *Statistics of the two-dimensional ferromagnet. Part I*,
  Phys. Rev. 60 (1941), 252–262.
* L. P. Kadanoff, H. Ceva, *Determination of an operator algebra for the two-dimensional Ising
  model*, Phys. Rev. B 3 (1971), 3918–3939.
-/

public section

open Finset Real

namespace Ising

variable {m n : ℕ}

/-- The sites of the cylinder. -/
local notation "Site" => Fin (m + 1) × ZMod n

/-- The bonds of the cylinder: horizontal, then vertical. -/
local notation "Bond" => (Fin (m + 1) × ZMod n) ⊕ (Fin m × ZMod n)

/-- The sites of the dual cylinder: the squares, then the two poles. -/
local notation "Dual" => (Fin m × ZMod n) ⊕ Bool

/-- The column `j` of the dual cylinder, from one pole through the squares to the other. -/
def dualCylinderColumn (j : ZMod n) : Fin (m + 2) → Dual :=
  Fin.cases (.inr false) (Fin.lastCases (.inr true) fun y ↦ .inl (y, j))

/-- The ends of the bonds of the cylinder. -/
def cylinderEnds : Bond → Site × Site
  | .inl (y, j) => ((y, j), (y, j + 1))
  | .inr (y, j) => ((y.castSucc, j), (y.succ, j))

/-- The ends of the dual bonds. -/
def dualCylinderEnds : Bond → Dual × Dual
  | .inl (y, j) => (dualCylinderColumn j y.castSucc, dualCylinderColumn j y.succ)
  | .inr (y, j) =>
    (dualCylinderColumn (j - 1) y.castSucc.succ, dualCylinderColumn j y.castSucc.succ)

@[simp]
lemma cylinderEnds_inl (y : Fin (m + 1)) (j : ZMod n) :
    cylinderEnds (.inl (y, j) : Bond) = ((y, j), (y, j + 1)) := (rfl)

@[simp]
lemma cylinderEnds_inr (y : Fin m) (j : ZMod n) :
    cylinderEnds (.inr (y, j) : Bond) = ((y.castSucc, j), (y.succ, j)) := (rfl)

@[simp]
lemma dualCylinderEnds_inl (y : Fin (m + 1)) (j : ZMod n) :
    dualCylinderEnds (.inl (y, j) : Bond) =
      (dualCylinderColumn j y.castSucc, dualCylinderColumn j y.succ) := (rfl)

@[simp]
lemma dualCylinderEnds_inr (y : Fin m) (j : ZMod n) :
    dualCylinderEnds (.inr (y, j) : Bond) =
      (dualCylinderColumn (j - 1) y.castSucc.succ, dualCylinderColumn j y.castSucc.succ) := (rfl)

@[simp]
lemma dualCylinderColumn_zero (j : ZMod n) :
    (dualCylinderColumn j 0 : Dual) = .inr false := (rfl)

@[simp]
lemma dualCylinderColumn_last (j : ZMod n) :
    (dualCylinderColumn j (Fin.last (m + 1)) : Dual) = .inr true := by
  rw [← Fin.succ_last, dualCylinderColumn, Fin.cases_succ, Fin.lastCases_last]

@[simp]
lemma dualCylinderColumn_succ_castSucc (j : ZMod n) (y : Fin m) :
    dualCylinderColumn j y.castSucc.succ = .inl (y, j) := by
  rw [dualCylinderColumn, Fin.cases_succ, Fin.lastCases_castSucc]

/-- The sign `(-1) ^ b` of `b : ZMod 2`. -/
local notation "χ" => AddChar.zmodChar 2 (neg_one_sq (R := ℝ))

/-- The sum of the spins at the ends of a bond of the cylinder. -/
local notation "δ[" x ", " e "]" => (x (Prod.fst (cylinderEnds e)) + x (Prod.snd (cylinderEnds e)))

/-- The sum of the spins at the ends of a dual bond. -/
local notation "δ*[" w ", " e "]" =>
  (w (Prod.fst (dualCylinderEnds e)) + w (Prod.snd (dualCylinderEnds e)))

/-- The coboundaries of the cylinder and of its dual are orthogonal. -/
private lemma sum_cylinder_coboundary_mul [NeZero n] (x : Site → ZMod 2) (w : Dual → ZMod 2) :
    ∑ e : Bond, δ[x, e] * δ*[w, e] = 0 := by
  set D : ZMod n → Fin (m + 2) → ZMod 2 :=
    fun j k ↦ w (dualCylinderColumn j k) + w (dualCylinderColumn (j - 1) k) with hD
  have h0 (j : ZMod n) : D j 0 = 0 := by simp [hD, CharTwo.add_self_eq_zero]
  have hlast (j : ZMod n) : D j (Fin.last (m + 1)) = 0 := by
    simp [hD, CharTwo.add_self_eq_zero]
  have hhor : ∑ b : Site, (x b + x (b.1, b.2 + 1)) *
      (w (dualCylinderColumn b.2 b.1.castSucc) + w (dualCylinderColumn b.2 b.1.succ)) =
      ∑ j, ∑ y : Fin (m + 1), x (y, j) * (D j y.castSucc + D j y.succ) := by
    rw [Fintype.sum_prod_type_right]
    have hshift (y : Fin (m + 1)) : ∑ j, x (y, j + 1) *
        (w (dualCylinderColumn j y.castSucc) + w (dualCylinderColumn j y.succ)) =
        ∑ j, x (y, j) *
          (w (dualCylinderColumn (j - 1) y.castSucc) + w (dualCylinderColumn (j - 1) y.succ)) :=
      Fintype.sum_equiv (Equiv.addRight 1) _ _ fun j ↦ by
        simp only [Equiv.coe_addRight, add_sub_cancel_right]
    rw [sum_comm, sum_comm (f := fun j y ↦ x (y, j) * (D j y.castSucc + D j y.succ))]
    refine sum_congr rfl fun y _ ↦ ?_
    simp only [add_mul, sum_add_distrib, hshift]
    rw [← sum_add_distrib]
    exact sum_congr rfl fun j _ ↦ by simp only [hD]; ring
  have hver : ∑ b : Fin m × ZMod n, (x (b.1.castSucc, b.2) + x (b.1.succ, b.2)) *
      (w (dualCylinderColumn (b.2 - 1) b.1.castSucc.succ) +
        w (dualCylinderColumn b.2 b.1.castSucc.succ)) =
      ∑ j, ∑ y : Fin (m + 1), x (y, j) * (D j y.castSucc + D j y.succ) := by
    rw [Fintype.sum_prod_type_right]
    refine sum_congr rfl fun j _ ↦ ?_
    have hsucc : ∑ y : Fin (m + 1), x (y, j) * D j y.succ =
        ∑ y : Fin m, x (y.castSucc, j) * D j y.castSucc.succ := by
      rw [Fin.sum_univ_castSucc, Fin.succ_last, hlast, mul_zero, add_zero]
    have hcast : ∑ y : Fin (m + 1), x (y, j) * D j y.castSucc =
        ∑ y : Fin m, x (y.succ, j) * D j y.castSucc.succ := by
      rw [Fin.sum_univ_succ, Fin.castSucc_zero, h0, mul_zero, zero_add]
      simp only [Fin.succ_castSucc]
    simp only [mul_add, sum_add_distrib]
    rw [hsucc, hcast, ← sum_add_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun y _ ↦ by simp only [hD]; ring
  rw [Fintype.sum_sum_type]
  simp only [cylinderEnds, dualCylinderEnds]
  rw [hhor, hver, CharTwo.add_self_eq_zero]

/-- The cylinder is connected. -/
private lemma eq_of_forall_cylinder [NeZero n] (x : Site → ZMod 2)
    (h : ∀ e : Bond, x (cylinderEnds e).1 = x (cylinderEnds e).2) (a b : Site) : x a = x b := by
  suffices hx : ∀ c : Site, x c = x (0, 0) by rw [hx a, hx b]
  rintro ⟨y, j⟩
  have hrow : x (y, 0) = x (0, 0) := by
    induction y using Fin.induction with
    | zero => rfl
    | succ y ih => rw [← ih]; exact (h (.inr (y, 0))).symm
  have hcol (k : ℕ) : x (y, (k : ZMod n)) = x (y, 0) := by
    induction k with
    | zero => rw [Nat.cast_zero]
    | succ k ih => rw [Nat.cast_succ, ← ih]; exact (h (.inl (y, (k : ZMod n)))).symm
  rw [← ZMod.natCast_zmod_val j, hcol, hrow]

/-- The dual cylinder is connected. -/
private lemma eq_of_forall_dual_cylinder (w : Dual → ZMod 2)
    (h : ∀ e : Bond, w (dualCylinderEnds e).1 = w (dualCylinderEnds e).2)
    (a b : Dual) : w a = w b := by
  have hcol (j : ZMod n) (k : Fin (m + 2)) : w (dualCylinderColumn j k) = w (.inr false) := by
    induction k using Fin.induction with
    | zero => rw [dualCylinderColumn_zero]
    | succ k ih => rw [← ih]; exact (h (.inl (k, j))).symm
  suffices hw : ∀ c : Dual, w c = w (.inr false) by rw [hw a, hw b]
  rintro (⟨y, j⟩ | (_ | _))
  · rw [← dualCylinderColumn_succ_castSucc j y, hcol]
  · rfl
  · rw [← dualCylinderColumn_last (m := m) (n := n) 0, hcol]

/-- **A seam of the cylinder is dual to the correlation of the two poles.** Let
`tanh (K' e) = exp (-2 K e)`. Reversing the couplings of the horizontal bonds in the column `j₀`
multiplies the partition function by the correlation of the poles of the dual cylinder. -/
theorem sum_exp_seam_cylinder_mul_sum_exp_eq [NeZero n] {K K' : Bond → ℝ}
    (hK : ∀ e, tanh (K' e) = exp (-2 * K e)) (j₀ : ZMod n) :
    (∑ x : Site → ZMod 2, exp (∑ e, (if e ∈ univ.image fun y ↦ Sum.inl (y, j₀) then -K e
        else K e) * χ δ[x, e])) *
      ∑ w : Dual → ZMod 2, exp (∑ e, K' e * χ δ*[w, e]) =
    (∑ x : Site → ZMod 2, exp (∑ e, K e * χ δ[x, e])) *
      ∑ w : Dual → ZMod 2, exp (∑ e, K' e * χ δ*[w, e]) *
        χ (w (.inr false) + w (.inr true)) := by
  have hcard : Fintype.card Site + Fintype.card Dual = Fintype.card Bond + 2 := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, ZMod.card, Fintype.card_bool]
    ring
  have htel (w : Dual → ZMod 2) :
      ∏ e ∈ univ.image (fun y : Fin (m + 1) ↦ (Sum.inl (y, j₀) : Bond)),
        χ δ*[w, e] = χ (w (.inr false) + w (.inr true)) := by
    have hmap (g : Fin (m + 1) → ZMod 2) : χ (∑ y, g y) = ∏ y, χ (g y) :=
      map_prod (χ).toMonoidHom (fun y ↦ Multiplicative.ofAdd (g y)) univ
    have hsum (g : Fin (m + 2) → ZMod 2) :
        ∑ y : Fin (m + 1), (g y.castSucc + g y.succ) = g 0 + g (Fin.last (m + 1)) := by
      have h := Fin.sum_univ_succ g
      rw [Fin.sum_univ_castSucc] at h
      rw [sum_add_distrib]
      linear_combination h + (∑ y : Fin (m + 1), g y.succ - g (Fin.last (m + 1))) *
        CharTwo.two_eq_zero (R := ZMod 2)
    rw [prod_image fun a _ b _ h ↦ by simpa using h]
    simp only [dualCylinderEnds]
    rw [← hmap, hsum fun k ↦ w (dualCylinderColumn j₀ k), dualCylinderColumn_zero,
      dualCylinderColumn_last]
  have h := sum_exp_disorder_mul_sum_exp_eq cylinderEnds dualCylinderEnds
    sum_cylinder_coboundary_mul
    eq_of_forall_cylinder eq_of_forall_dual_cylinder hcard hK
    (univ.image fun y ↦ Sum.inl (y, j₀))
  simpa only [htel] using h

/-- The reflection of the dual cylinder which reverses its rows and exchanges the poles reverses
its columns. -/
private lemma dualCylinderColumn_rev (j : ZMod n) (k : Fin (m + 2)) :
    Equiv.sumCongr (Fin.revPerm.prodCongr (Equiv.refl (ZMod n))) (Function.Involutive.toPerm _
      Bool.not_not)
      (dualCylinderColumn j k) = dualCylinderColumn j k.rev := by
  induction k using Fin.cases with
  | zero => simp; rfl
  | succ k =>
    induction k using Fin.lastCases with
    | last => simp [Fin.succ_last]; rfl
    | cast y =>
      rw [Fin.rev_succ, Fin.rev_castSucc, ← Fin.succ_castSucc, dualCylinderColumn_succ_castSucc,
        dualCylinderColumn_succ_castSucc]
      rfl

/-- The correlation of the spins at `u` and `v` of the dual cylinder with couplings `K`. -/
local notation "⟪" K "; " u ", " v "⟫" =>
  (∑ w : Dual → ZMod 2, χ (w u + w v) * exp (∑ e : Bond, K e * χ δ*[w, e])) /
    ∑ w : Dual → ZMod 2, exp (∑ e : Bond, K e * χ δ*[w, e])

/-- **The bulk correlation of the dual cylinder is controlled by the correlation of its poles.** For
couplings `K ≥ 0` invariant under the reversal of the rows, and a square `(y₀, i)` on the middle
row, `tanh · tanh · ⟨σ_(y₀,i) σ_(0,j)⟩² ≤ ⟨σ_N σ_S⟩`. With
`sum_exp_seam_cylinder_mul_sum_exp_eq` the right hand side is the cost of a seam. -/
theorem tanh_mul_tanh_mul_sq_correlation_dualCylinder_le [NeZero m] [NeZero n] {K : Bond → ℝ}
    (hK0 : ∀ e, 0 ≤ K e) (hKh : ∀ y j, K (.inl (y.rev, j)) = K (.inl (y, j)))
    (hKv : ∀ y j, K (.inr (y.rev, j)) = K (.inr (y, j))) {y₀ : Fin m} (hy₀ : y₀.rev = y₀)
    (i j : ZMod n) :
    tanh (K (.inl (0, j))) * tanh (K (.inl (Fin.last m, j))) *
        ⟪K; .inl (y₀, i), .inl (0, j)⟫ ^ 2 ≤ ⟪K; .inr false, .inr true⟫ := by
  have h0 : dualCylinderColumn j (0 : Fin (m + 1)).succ = .inl (0, j) := by
    have h := dualCylinderColumn_succ_castSucc j (0 : Fin m)
    rwa [Fin.castSucc_zero] at h
  have hlast : dualCylinderColumn j (Fin.last m).castSucc = .inl ((0 : Fin m).rev, j) := by
    have h : (Fin.last m).castSucc = (0 : Fin m).rev.castSucc.succ := by
      ext
      have := NeZero.pos m
      simp only [Fin.val_castSucc, Fin.val_last, Fin.val_succ, Fin.val_rev, Fin.val_zero]
      omega
    rw [h, dualCylinderColumn_succ_castSucc]
  refine tanh_mul_tanh_mul_sq_correlation_le dualCylinderEnds hK0
    (Equiv.sumCongr (Fin.revPerm.prodCongr (Equiv.refl (ZMod n))) (Function.Involutive.toPerm _
      Bool.not_not))
    (Equiv.sumCongr (Fin.revPerm.prodCongr (Equiv.refl (ZMod n)))
      (Fin.revPerm.prodCongr (Equiv.refl (ZMod n))))
    ?_ ?_ (by simp [hy₀]) (e₁ := .inl (0, j)) (e₂ := .inl (Fin.last m, j))
    (by rw [dualCylinderEnds_inl, Fin.castSucc_zero, dualCylinderColumn_zero, h0])
    (by rw [dualCylinderEnds_inl, hlast, Fin.succ_last, dualCylinderColumn_last]; rfl)
    (by simp) (by simp)
  · rintro (⟨y, k⟩ | ⟨y, k⟩)
    · change s((dualCylinderEnds (.inl (y.rev, k) : Bond)).1,
        (dualCylinderEnds (.inl (y.rev, k) : Bond)).2) = _
      simp only [dualCylinderEnds_inl]
      rw [dualCylinderColumn_rev, dualCylinderColumn_rev, Fin.rev_castSucc, Fin.rev_succ]
      exact Sym2.eq_swap
    · change s((dualCylinderEnds (.inr (y.rev, k) : Bond)).1,
        (dualCylinderEnds (.inr (y.rev, k) : Bond)).2) = _
      simp only [dualCylinderEnds_inr]
      rw [dualCylinderColumn_rev, dualCylinderColumn_rev, Fin.rev_succ, Fin.rev_castSucc,
        Fin.succ_castSucc]
  · rintro (⟨y, k⟩ | ⟨y, k⟩)
    · exact hKh y k
    · exact hKv y k

/-- Each bond of the square lattice, inside the box of radius `r`, is a bond of the dual cylinder
with `2 r + 1` rows of squares, when the rows of the box are placed on the rows of squares. -/
private lemma exists_dualCylinderEnds_eq {r : ℕ} (φ : (Fin 2 → ℤ) → (Fin (2 * r + 1) × ZMod n)
    ⊕ Bool)
    (hφ : ∀ v : Fin 2 → ℤ, (∀ i, |v i| ≤ r) → ∀ y : Fin (2 * r + 1), (y : ℤ) = v 1 + r →
      φ v = .inl (y, (v 0 : ZMod n)))
    {u w : Fin 2 → ℤ} (hu : ∀ i, |u i| ≤ r) (hw : ∀ i, |w i| ≤ r)
    (h : (TauCeti.latticeGraph 2).Adj u w) :
    ∃ e : (Fin (2 * r + 1 + 1) × ZMod n) ⊕ (Fin (2 * r + 1) × ZMod n),
      s((dualCylinderEnds e).1, (dualCylinderEnds e).2) = s(φ u, φ w) := by
  obtain ⟨i, hi⟩ := TauCeti.latticeGraph_adj_iff_exists.1 h
  wlog hstep : w = u + Pi.single i 1 generalizing u w
  · have hback : u = w + Pi.single i 1 := by
      rw [hi.resolve_left hstep, sub_add_cancel]
    obtain ⟨e, he⟩ := this hw hu h.symm (.inl hback) hback
    exact ⟨e, he.trans Sym2.eq_swap⟩
  have h0 := abs_le.1 (hu 1)
  have h1 := abs_le.1 (hw 1)
  obtain ⟨y, hy⟩ : ∃ y : Fin (2 * r + 1), (y : ℤ) = u 1 + r :=
    ⟨⟨(u 1 + r).toNat, by omega⟩, by simp only; omega⟩
  obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
  · have hw0 : w 0 = u 0 + 1 := by simp [hstep]
    have hw1 : w 1 = u 1 := by simp [hstep]
    refine ⟨.inr (y, (w 0 : ZMod n)), ?_⟩
    rw [dualCylinderEnds_inr, dualCylinderColumn_succ_castSucc,
      dualCylinderColumn_succ_castSucc, hφ u hu y hy, hφ w hw y (by rw [hw1, hy])]
    simp [hw0]
  · have hw0 : w 0 = u 0 := by simp [hstep]
    have hw1 : w 1 = u 1 + 1 := by simp [hstep]
    obtain ⟨y', hy'⟩ : ∃ y' : Fin (2 * r + 1), (y' : ℤ) = w 1 + r :=
      ⟨⟨(w 1 + r).toNat, by omega⟩, by simp only; omega⟩
    have hcast : y'.castSucc.castSucc = y.castSucc.succ := by
      ext
      simp only [Fin.val_castSucc, Fin.val_succ]
      omega
    refine ⟨.inl (y'.castSucc, (u 0 : ZMod n)), ?_⟩
    rw [dualCylinderEnds_inl, hcast, dualCylinderColumn_succ_castSucc,
      dualCylinderColumn_succ_castSucc, hφ u hu y hy, hφ w hw y' hy', hw0]

/-- **A box of the square lattice inside the dual cylinder.** A correlation of the Ising model on a
finite set of the box of radius `r`, with free boundary, is at most the correlation of the
corresponding squares of the dual cylinder with `2 r + 1` rows of squares and width at least
`2 r + 2`. -/
theorem integral_box_le_correlation_dualCylinder (r : ℕ) [NeZero n] (hn : 2 * r + 2 ≤ n) {β : ℝ}
    (hβ : 0 ≤ β) (Λ : Finset (Fin 2 → ℤ)) (hΛ : ∀ v ∈ Λ, ∀ i, |v i| ≤ r)
    (a z : Set.Elem (SetLike.coe Λ : Set (Fin 2 → ℤ)))
    (ya yz : Fin (2 * r + 1)) (ha : (ya : ℤ) = a.val 1 + r) (hz : (yz : ℤ) = z.val 1 + r) :
    ∫ s, (((s a : ℤˣ) : ℤ) : ℝ) * (((s z : ℤˣ) : ℤ) : ℝ) ∂MeasureTheory.Measure.count.tilted
        (SimpleGraph.isingEnergy
          (SimpleGraph.induce (SetLike.coe Λ) (TauCeti.latticeGraph 2)) 0 fun _ ↦ β) ≤
      (∑ w : (Fin (2 * r + 1) × ZMod n) ⊕ Bool → ZMod 2,
          χ (w (.inl (ya, (a.val 0 : ZMod n))) + w (.inl (yz, (z.val 0 : ZMod n)))) *
            exp (∑ e, β * χ δ*[w, e])) /
        ∑ w : (Fin (2 * r + 1) × ZMod n) ⊕ Bool → ZMod 2, exp (∑ e, β * χ δ*[w, e]) := by
  classical
  let φ (v : Fin 2 → ℤ) : (Fin (2 * r + 1) × ZMod n) ⊕ Bool :=
    .inl (Fin.ofNat (2 * r + 1) (v 1 + r).toNat, (v 0 : ZMod n))
  have hφ (v : Fin 2 → ℤ) (hv : ∀ i, |v i| ≤ r) (y : Fin (2 * r + 1))
      (hy : (y : ℤ) = v 1 + r) : φ v = .inl (y, (v 0 : ZMod n)) := by
    have h : (v 1 + r).toNat = y.val := by omega
    simp only [φ, h, Fin.ofNat_eq_cast, Fin.cast_val_eq_self]
  have hinj : Function.Injective fun v : Set.Elem (SetLike.coe Λ : Set _) ↦ φ v.val := by
    intro v v' h
    have hv := hΛ v.val v.property
    have hv' := hΛ v'.val v'.property
    have b1 := abs_le.1 (hv 1)
    have b1' := abs_le.1 (hv' 1)
    obtain ⟨h1, h0⟩ := Prod.ext_iff.1 (Sum.inl.inj h)
    simp only [Fin.ext_iff, Fin.val_ofNat] at h1
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h1
    have h0' : v.val 0 = v'.val 0 := by
      have hdvd := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 h0
      have b0 := abs_le.1 (hv 0)
      have b0' := abs_le.1 (hv' 0)
      have := Int.eq_zero_of_abs_lt_dvd hdvd (abs_lt.2 ⟨by omega, by omega⟩)
      omega
    exact Subtype.ext (funext fun i ↦ by
      obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
      exacts [h0', by omega])
  rw [integral_isingEnergy_eq_correlation, ← hφ a.val (hΛ _ a.property) ya ha,
    ← hφ z.val (hΛ _ z.property) yz hz]
  set G := SimpleGraph.induce (SetLike.coe Λ) (TauCeti.latticeGraph 2)
  have hex (f : G.edgeFinset) : ∃ e : (Fin (2 * r + 1 + 1) × ZMod n) ⊕ (Fin (2 * r + 1) × ZMod n),
      s((dualCylinderEnds e).1, (dualCylinderEnds e).2) =
        s(φ (Prod.fst (Quot.out f.val)).val, φ (Prod.snd (Quot.out f.val)).val) := by
    have hadj : G.Adj (Prod.fst (Quot.out f.val)) (Prod.snd (Quot.out f.val)) := by
      rw [← SimpleGraph.mem_edgeSet, Sym2.mk, Prod.mk.eta, Quot.out_eq]
      exact SimpleGraph.mem_edgeFinset.1 f.property
    exact exists_dualCylinderEnds_eq φ hφ (hΛ _ (Prod.fst (Quot.out f.val)).property)
      (hΛ _ (Prod.snd (Quot.out f.val)).property) hadj
  choose ι hι using hex
  have hιinj : Function.Injective ι := fun f f' h ↦ by
    have h' := (hι f).symm.trans (h ▸ hι f')
    have hout (g : G.edgeFinset) :
        s(Prod.fst (Quot.out g.val), Prod.snd (Quot.out g.val)) = g.val := Quot.out_eq _
    refine Subtype.ext ((hout f).symm.trans (Eq.trans ?_ (hout f')))
    exact Sym2.map.injective hinj (by simpa only [Sym2.map_mk] using h')
  exact correlation_le_of_embedding _ dualCylinderEnds (KV := fun _ ↦ β) (K := fun _ ↦ β)
    ⟨_, hinj⟩ ⟨ι, hιinj⟩ hι (fun _ ↦ hβ) (fun _ ↦ le_rfl) (fun _ ↦ hβ) a z

end Ising
