/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fintype.BigOperators

/-!
# Comparison of free energies on two sets of configurations

A map `φ` between two finite sets of configurations gives a comparison of free energies: the loss is
the largest change of the energy, plus the logarithm of the size of the largest fiber of `φ`. The
map need not be injective. A second comparison is for an injective map that is only defined on some
of the configurations, if the other ones have much smaller weights.

## Main results

* `log_sum_exp_le_add_of_card_fiber_le`: the comparison for a map with small fibers.
* `log_sum_exp_le_add_of_injective_subtype`: the comparison if some configurations can be neglected.
-/

public section

/-- **Free energies under a map with small fibers.** If every fiber of `φ : α → β` has at most
`exp k` elements, and `E a ≤ H (φ a) + D` for all `a`, then
`log ∑ₐ exp (E a) ≤ log ∑_b exp (H b) + (k + D)`. -/
theorem log_sum_exp_le_add_of_card_fiber_le {α β : Type*} [Fintype α] [Nonempty α] [Fintype β]
    [DecidableEq β] {φ : α → β} {k D : ℝ}
    (hφ : ∀ b, (Fintype.card {a // φ a = b} : ℝ) ≤ Real.exp k)
    {E : α → ℝ} {H : β → ℝ} (h : ∀ a, E a ≤ H (φ a) + D) :
    Real.log (∑ a, Real.exp (E a)) ≤ Real.log (∑ b, Real.exp (H b)) + (k + D) := by
  have hβ : Nonempty β := ‹Nonempty α›.map φ
  have hpos : 0 < ∑ b, Real.exp (H b) :=
    Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty
  rw [← Real.log_exp (k + D), ← Real.log_mul hpos.ne' (Real.exp_ne_zero _), Finset.sum_mul]
  refine Real.log_le_log (Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty) ?_
  rw [← Fintype.sum_fiberwise φ]
  refine Finset.sum_le_sum fun b _ => ?_
  calc _ ≤ ∑ _a : {a // φ a = b}, Real.exp (H b + D) :=
        Finset.sum_le_sum fun a _ => Real.exp_le_exp.2 (by simpa [a.property] using h a.val)
    _ = Fintype.card {a // φ a = b} * Real.exp (H b + D) := by simp
    _ ≤ Real.exp k * Real.exp (H b + D) :=
        mul_le_mul_of_nonneg_right (hφ b) (Real.exp_pos _).le
    _ = Real.exp (H b) * Real.exp (k + D) := by rw [← Real.exp_add, ← Real.exp_add]; ring_nf

/-- **Configurations with small weights can be neglected.** Let `φ` be an injective map from the
configurations with the property `p`, with `E a ≤ H (φ a) + D`. If the weight of every other
configuration is at most the weight of one `b`, divided by the number of configurations, then
`log ∑ₐ exp (E a) ≤ log ∑_b exp (H b) + (log 2 + D)`. -/
theorem log_sum_exp_le_add_of_injective_subtype {α β : Type*} [Fintype α] [Nonempty α] [Fintype β]
    {p : α → Prop} [DecidablePred p] {φ : Subtype p → β} (hφ : Function.Injective φ) {D : ℝ}
    (hD : 0 ≤ D) {E : α → ℝ} {H : β → ℝ} (h : ∀ a : Subtype p, E a ≤ H (φ a) + D)
    {b : β}
    (hb : ∀ a, ¬p a → E a ≤ H b - Real.log (Fintype.card α)) :
    Real.log (∑ a, Real.exp (E a)) ≤ Real.log (∑ b, Real.exp (H b)) + (Real.log 2 + D) := by
  have hbS : Real.exp (H b) ≤ ∑ b, Real.exp (H b) :=
    Finset.single_le_sum (fun _ _ => (Real.exp_pos _).le) (Finset.mem_univ b)
  have hpos := (Real.exp_pos (H b)).trans_le hbS
  have hc : (0 : ℝ) < Fintype.card α := Nat.cast_pos.2 Fintype.card_pos
  have h1 : ∑ a : Subtype p, Real.exp (E a) ≤ (∑ b, Real.exp (H b)) * Real.exp D := by
    rw [Finset.sum_mul]
    refine (Finset.sum_le_sum fun a _ => ?_).trans
      ((Finset.sum_map Finset.univ ⟨φ, hφ⟩ fun b => Real.exp (H b) * Real.exp D).symm.trans_le
        (Finset.sum_le_univ_sum_of_nonneg fun b => by positivity))
    rw [← Real.exp_add]
    exact Real.exp_le_exp.2 (h a)
  have h2 : ∑ a : {a // ¬p a}, Real.exp (E a) ≤ ∑ b, Real.exp (H b) := by
    calc _ ≤ ∑ _a : {a // ¬p a}, Real.exp (H b) / Fintype.card α := by
          refine Finset.sum_le_sum fun a _ => ?_
          refine (Real.exp_le_exp.2 (hb a a.property)).trans_eq ?_
          rw [Real.exp_sub, Real.exp_log hc]
      _ = (Fintype.card {a // ¬p a} : ℝ) * (Real.exp (H b) / Fintype.card α) := by simp
      _ ≤ Fintype.card α * (Real.exp (H b) / Fintype.card α) := by
          gcongr
          exact Fintype.card_subtype_le _
      _ ≤ _ := (mul_div_cancel₀ _ hc.ne').trans_le hbS
  have h3 := le_mul_of_one_le_right hpos.le (Real.one_le_exp hD)
  rw [← Real.log_exp D, ← Real.log_mul two_ne_zero (Real.exp_ne_zero _),
    ← Real.log_mul hpos.ne' (by positivity)]
  refine Real.log_le_log (Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty) ?_
  rw [← Fintype.sum_subtype_add_sum_subtype p]
  linarith
