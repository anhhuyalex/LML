/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Order.ConditionallyCompleteLattice.RealSupBounds
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Basic.Real.Pointwise
public import Mathlib.Order.ConditionallyCompleteLattice.Indexed

/-!
# The sup-inf value of a potential from a monotone family of sum rules

Let `F` be a number such that for every slope `r` there is a point `x r` with
`F = A (x r) - r * x r + B r`. If `A` is convex and `x` is monotone, then
`F = sup_r inf_x (A x - r * x + B r)`: at the slope where `x r` passes the minimizer of
`x ↦ A x - r * x`, the point `x r` is the minimizer. No property of `B` except continuity is used,
so the potential need not be concave in `r`, and its sup-inf value need not be a saddle value.

The results below are for slopes on a finite grid and values up to an error, and `x` need not be
continuous. In the adaptive interpolation method they give the upper bound without a path with two
adaptive slopes.

## Main results

* `exists_forall_le_add_of_monotone_family`: a slope `r k` of the grid with
  `F ≤ A y - r k * y + b k + η + β` for all `y`.
* `abs_iSup_iInf_sub_iSup_iInf_le`: sup-inf values are `1`-Lipschitz in the uniform distance.
* `iSup_Ici_iInf_eq_iSup_Icc`: large slopes do not contribute to the supremum.
-/

@[expose] public section

open Set

/-- **The upper bound of a monotone family of sum rules.** Let `a` be a slope of supporting lines
of `A` on a set `S` of nonnegative numbers, and let `r 0 ≤ r 1 ≤ … ≤ r m` be slopes which start
below `a` and end above `a`. If `F` equals `A (x k) - r k * x k + b k` up to `η` for nondecreasing
points `x k ∈ S`, and if `b` increases by at most `β` in a step, then for some `k` the number `F`
is at most `A y - r k * y + b k + η + β` for all `y ∈ S`. -/
theorem exists_forall_le_add_of_monotone_family {S : Set ℝ} (hS : ∀ y ∈ S, 0 ≤ y) {A a : ℝ → ℝ}
    (hA : ∀ x ∈ S, ∀ y ∈ S, A x + a x * (y - x) ≤ A y) {m : ℕ} {r x b : ℕ → ℝ} {F η β : ℝ}
    (hβ : 0 ≤ β) (hxS : ∀ k ≤ m, x k ∈ S) (hx : ∀ k < m, x k ≤ x (k + 1))
    (hr : ∀ k < m, r k ≤ r (k + 1)) (hb : ∀ k < m, b (k + 1) ≤ b k + β)
    (h0 : r 0 ≤ a (x 0)) (hm : a (x m) ≤ r m)
    (hF : ∀ k ≤ m, |F - (A (x k) - r k * x k + b k)| ≤ η) :
    ∃ k ≤ m, ∀ y ∈ S, F ≤ A y - r k * y + b k + η + β := by
  have hle (k : ℕ) (hk : k ≤ m) := (abs_le.1 (hF k hk)).2
  -- to the right of `x k` the bound follows from `r k ≤ a (x k)`, to the left from `a (x l) ≤ r l`
  have hright (k : ℕ) (hk : k ≤ m) (h : r k ≤ a (x k)) (y : ℝ) (hy : y ∈ S) (hxy : x k ≤ y) :
      F ≤ A y - r k * y + b k + η := by
    linarith [hA _ (hxS k hk) y hy, mul_le_mul_of_nonneg_right h (sub_nonneg.2 hxy), hle k hk]
  have hleft (k : ℕ) (hk : k ≤ m) (h : a (x k) ≤ r k) (y : ℝ) (hy : y ∈ S) (hxy : y ≤ x k) :
      F ≤ A y - r k * y + b k + η := by
    linarith [hA _ (hxS k hk) y hy, mul_le_mul_of_nonneg_right h (sub_nonneg.2 hxy), hle k hk]
  by_cases h : ∃ k < m, r k ≤ a (x k) ∧ a (x (k + 1)) ≤ r (k + 1)
  · obtain ⟨k, hk, h1, h2⟩ := h
    refine ⟨k, hk.le, fun y hy => ?_⟩
    rcases le_total (x k) y with hxy | hxy
    · linarith [hright k hk.le h1 y hy hxy]
    · linarith [hleft (k + 1) hk h2 y hy (hxy.trans (hx k hk)), hb k hk,
        mul_le_mul_of_nonneg_right (hr k hk) (hS y hy)]
  · push Not at h
    have hall (k : ℕ) (hk : k ≤ m) : r k ≤ a (x k) := by
      induction k with
      | zero => exact h0
      | succ k ih => exact (h k hk (ih (Nat.le_of_succ_le hk))).le
    refine ⟨m, le_rfl, fun y hy => ?_⟩
    rcases le_total (x m) y with hxy | hxy
    · linarith [hright m le_rfl (hall m le_rfl) y hy hxy]
    · linarith [hleft m le_rfl hm y hy hxy]

/-- Two functions that differ by at most `ε` have sup-inf values that differ by at most `ε`. -/
theorem abs_iSup_iInf_sub_iSup_iInf_le {α β : Type*} [Nonempty α] [Nonempty β] {Φ Ψ : α → β → ℝ}
    {ε : ℝ} (h : ∀ a b, |Φ a b - Ψ a b| ≤ ε) :
    |(⨆ a, ⨅ b, Φ a b) - ⨆ a, ⨅ b, Ψ a b| ≤ ε :=
  abs_iSup_sub_iSup_le fun a => abs_iInf_sub_iInf_le (h a)

/-- **A constant can be taken out of a sup-inf value**, if the infima and their supremum are finite.
For real numbers the boundedness is needed, because an unbounded supremum is zero by convention. -/
theorem ciSup_ciInf_add_const {α β : Type*} [Nonempty α] [Nonempty β] {Φ : α → β → ℝ}
    (h : ∀ a, BddBelow (range (Φ a))) (h' : BddAbove (range fun a => ⨅ b, Φ a b)) (c : ℝ) :
    ⨆ a, ⨅ b, (Φ a b + c) = (⨆ a, ⨅ b, Φ a b) + c := by
  have h1 (a : α) : ⨅ b, (Φ a b + c) = (⨅ b, Φ a b) + c :=
    ((OrderIso.addRight c).map_ciInf (h a)).symm
  simp only [h1]
  exact ((OrderIso.addRight c).map_ciSup h').symm

/-- **Large slopes do not contribute to a sup-inf value.** Let `x` range over `[0, X]`. If
`A X - A x ≤ c R (X - x)` for all `x`, then for `r ≥ R` the infimum of `A x + B r - c r x` is
attained at `x = X`. If also `B` increases on `[R, ∞)` with slope at most `c X`, then this infimum
is at most the one for `r = R`, so the supremum over `r ≥ 0` is the one over `[0, R]`. -/
theorem iSup_Ici_iInf_eq_iSup_Icc {A B : ℝ → ℝ} {X R c : ℝ} (hc : 0 ≤ c) (hX : 0 ≤ X)
    (hR : 0 ≤ R) (hA : ∀ x ∈ Icc 0 X, A X - A x ≤ c * R * (X - x))
    (hB : ∀ r ≥ R, B r - B R ≤ c * X * (r - R)) (hb : BddAbove (B '' Icc 0 R)) :
    ⨆ r : Ici (0 : ℝ), ⨅ x : Icc 0 X, (A x + B r - c * r * x) =
      ⨆ r : Icc 0 R, ⨅ x : Icc 0 X, (A x + B r - c * r * x) := by
  have : Nonempty (Icc 0 X) := ⟨⟨X, hX, le_rfl⟩⟩
  have : Nonempty (Icc 0 R) := ⟨⟨R, hR, le_rfl⟩⟩
  have hbelow {r : ℝ} (hr : 0 ≤ r) :
      BddBelow (range fun x : Icc 0 X => A x + B r - c * r * x) := by
    refine ⟨A X - c * R * X + B r - c * r * X, forall_mem_range.2 fun x => ?_⟩
    linarith [hA x x.property, mul_nonneg (mul_nonneg hc hR) x.property.1,
      mul_le_mul_of_nonneg_left x.property.2 (mul_nonneg hc hr)]
  have hend {r : ℝ} (hr : 0 ≤ r) :
      ⨅ x : Icc 0 X, (A x + B r - c * r * x) ≤ A X + B r - c * r * X :=
    ciInf_le (hbelow hr) ⟨X, hX, le_rfl⟩
  have hbdd : BddAbove (range fun r : Icc 0 R => ⨅ x : Icc 0 X, (A x + B r - c * r * x)) := by
    obtain ⟨M, hM⟩ := hb
    refine ⟨A X + M, forall_mem_range.2 fun r => (hend r.property.1).trans ?_⟩
    linarith [hM (mem_image_of_mem B r.property), mul_nonneg (mul_nonneg hc r.property.1) hX]
  have hle {r : ℝ} (hr : 0 ≤ r) : ⨅ x : Icc 0 X, (A x + B r - c * r * x) ≤
      ⨆ r : Icc 0 R, ⨅ x : Icc 0 X, (A x + B r - c * r * x) := by
    rcases le_total r R with h | h
    · exact le_ciSup hbdd ⟨r, hr, h⟩
    · refine le_trans ((hend hr).trans (le_ciInf fun x => ?_)) (le_ciSup hbdd ⟨R, hR, le_rfl⟩)
      linarith [hA x x.property, hB r h]
  exact le_antisymm (ciSup_le fun r => hle r.property) (ciSup_le fun r =>
    le_ciSup (f := fun r : Ici (0 : ℝ) => ⨅ x : Icc 0 X, (A x + B r - c * r * x))
      ⟨_, forall_mem_range.2 fun r => hle r.property⟩ ⟨r, r.property.1⟩)
