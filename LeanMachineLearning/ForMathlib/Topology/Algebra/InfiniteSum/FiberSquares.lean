/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Squared fiber masses in `ℝ≥0∞`

For weights `a : X → ℝ≥0∞` and a map `g : X → Y`, the sum over `y` of the squared mass of the
fiber `g⁻¹ {y}` is the mass of the pairs `(x, x')` with `g x = g x'`
(`ENNReal.tsum_sq_tsum_ite_fiber`); it is at most the squared total mass
(`ENNReal.tsum_sq_tsum_ite_fiber_le`). Normalized, it is the probability that two independent
draws from `a / ∑ a` lie in the same fiber (`ENNReal.tsum_sq_tsum_ite_fiber_div`, and
`ENNReal.toReal_tsum_sq_tsum_ite_fiber_div` for a series of real numbers). For the leaves
of a tree and `g` the ancestor at depth `k`, this is the probability that two leaves share at least
`k` ancestors.
-/

@[expose] public section

open scoped ENNReal

namespace ENNReal

variable {X Y : Type*} [DecidableEq Y] (a : X → ℝ≥0∞) (g : X → Y)

/-- Summing the fibers of a map `g` recovers the total sum. -/
theorem tsum_tsum_ite_fiber : ∑' y, ∑' x, (if g x = y then a x else 0) = ∑' x, a x := by
  rw [tsum_comm]
  refine tsum_congr fun x => ?_
  rw [tsum_eq_single (g x) fun y hy => by simp [Ne.symm hy]]
  simp

/-- **The sum of the squared fiber masses is the mass of the pairs in a common fiber.** -/
theorem tsum_sq_tsum_ite_fiber :
    ∑' y, (∑' x, if g x = y then a x else 0) ^ 2 =
      ∑' p : X × X, a p.1 * a p.2 * if g p.1 = g p.2 then 1 else 0 := by
  calc ∑' y, (∑' x, if g x = y then a x else 0) ^ 2
      = ∑' y, ∑' x, ∑' x', (if g x = y then a x else 0) * (if g x' = y then a x' else 0) := by
        refine tsum_congr fun y => ?_
        rw [sq, ← ENNReal.tsum_mul_right]
        exact tsum_congr fun x => (ENNReal.tsum_mul_left).symm
    _ = ∑' x, ∑' x', ∑' y, (if g x = y then a x else 0) * (if g x' = y then a x' else 0) := by
        rw [tsum_comm]
        exact tsum_congr fun x => tsum_comm
    _ = ∑' p : X × X, a p.1 * a p.2 * if g p.1 = g p.2 then 1 else 0 := by
        rw [tsum_prod (f := fun x x' => a x * a x' * if g x = g x' then 1 else 0)]
        refine tsum_congr fun x => tsum_congr fun x' => ?_
        rw [tsum_eq_single (g x) fun y hy => by simp [Ne.symm hy]]
        by_cases h : g x = g x'
        · simp [h]
        · simp [h, Ne.symm h]

/-- The sum of the squared fiber masses is at most the square of the total mass. -/
theorem tsum_sq_tsum_ite_fiber_le :
    ∑' y, (∑' x, if g x = y then a x else 0) ^ 2 ≤ (∑' x, a x) ^ 2 := by
  rw [← tsum_tsum_ite_fiber a g, sq, ← ENNReal.tsum_mul_right]
  refine tsum_le_tsum fun y => ?_
  rw [sq]
  exact mul_le_mul_right (le_tsum (fun y => ∑' x, if g x = y then a x else 0) y) _

/-- The normalized form of `ENNReal.tsum_sq_tsum_ite_fiber`: the probability, under the
normalized weights `a / ∑ a`, that two independent draws lie in the same fiber of `g`. -/
theorem tsum_sq_tsum_ite_fiber_div :
    (∑' y, (∑' x, if g x = y then a x else 0) ^ 2) / (∑' x, a x) ^ 2 =
      ∑' p : X × X, a p.1 / (∑' x, a x) * (a p.2 / ∑' x, a x) *
        if g p.1 = g p.2 then 1 else 0 := by
  rw [tsum_sq_tsum_ite_fiber, div_eq_mul_inv, ← ENNReal.tsum_mul_right]
  refine tsum_congr fun p => ?_
  rw [ENNReal.inv_pow, sq, div_eq_mul_inv, div_eq_mul_inv]
  ring

/-- The probability that two independent draws from the normalized weights `a / ∑ a` lie in the same
fiber of `g`, as a series of real numbers over the pairs of draws. This is the real form of
`ENNReal.tsum_sq_tsum_ite_fiber_div`; no summability is necessary. -/
theorem toReal_tsum_sq_tsum_ite_fiber_div :
    ((∑' y, (∑' x, if g x = y then a x else 0) ^ 2) / (∑' x, a x) ^ 2).toReal =
      ∑' σ : Fin 2 → X, (∏ j, (a (σ j) / ∑' x, a x).toReal) *
        if g (σ 0) = g (σ 1) then (1 : ℝ) else 0 := by
  have hle : ∀ x, a x / ∑' x, a x ≠ ∞ := fun x => ne_top_of_le_ne_top one_ne_top
    (div_le_of_le_mul (by simpa only [one_mul] using le_tsum a x))
  rw [tsum_sq_tsum_ite_fiber_div, ← (finTwoArrowEquiv X).tsum_eq, ENNReal.tsum_toReal_eq fun σ =>
    mul_ne_top (mul_ne_top (hle _) (hle _)) (by split_ifs <;> simp)]
  refine tsum_congr fun σ => ?_
  rw [Fin.prod_univ_two, toReal_mul, toReal_mul]
  congr 1
  split_ifs <;> simp_all [finTwoArrowEquiv]

end ENNReal
