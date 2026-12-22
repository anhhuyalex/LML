/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Algebra.BigOperators.Pi
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring

/-!
# Matrices orthogonal to all matrices with vanishing margins

## Main results

* `Finset.exists_add_of_forall_sum_mul_eq_zero`: if `∑ x y, d x y * f x y = 0` for every `d` whose
  row sums and column sums vanish, then `f x y = a x + b y`.

## References

* S. Haberman, *The Analysis of Frequency Data*, 1974, the additive (no interaction) model of a
  two-way table.
-/

@[expose] public section

namespace Finset

variable {X Y R : Type*} [Fintype X] [Fintype Y] [CommRing R]

/-- **The orthogonal complement of the zero margin matrices consists of the additive ones.** -/
theorem exists_add_of_forall_sum_mul_eq_zero (f : X → Y → R)
    (h : ∀ d : X → Y → R, (∀ x, ∑ y, d x y = 0) → (∀ y, ∑ x, d x y = 0) →
      ∑ x, ∑ y, d x y * f x y = 0) :
    ∃ (a : X → R) (b : Y → R), ∀ x y, f x y = a x + b y := by
  classical
  rcases isEmpty_or_nonempty X with hX | ⟨⟨x₀⟩⟩
  · exact ⟨0, 0, fun x => (hX.false x).elim⟩
  rcases isEmpty_or_nonempty Y with hY | ⟨⟨y₀⟩⟩
  · exact ⟨0, 0, fun _ y => (hY.false y).elim⟩
  refine ⟨fun x => f x y₀ - f x₀ y₀, fun y => f x₀ y, fun x y => ?_⟩
  set u : X → X → R := fun x x' => (Pi.single x 1 : X → R) x' with hu
  set v : Y → Y → R := fun y y' => (Pi.single y 1 : Y → R) y' with hv
  have hu1 (x : X) : ∑ x', u x x' = 1 := by simp [hu]
  have hv1 (y : Y) : ∑ y', v y y' = 1 := by simp [hv]
  have hum (x : X) (g : X → R) : ∑ x', u x x' * g x' = g x := by simp [hu, Pi.single_apply]
  have hvm (y : Y) (g : Y → R) : ∑ y', v y y' * g y' = g y := by simp [hv, Pi.single_apply]
  have h0 := h (fun x' y' => (u x x' - u x₀ x') * (v y y' - v y₀ y'))
    (fun x' => by rw [← mul_sum, sum_sub_distrib, hv1, hv1, sub_self, mul_zero])
    (fun y' => by rw [← sum_mul, sum_sub_distrib, hu1, hu1, sub_self, zero_mul])
  simp only [mul_assoc, ← mul_sum, sub_mul, sum_sub_distrib, hum, hvm] at h0
  linear_combination h0

end Finset
