/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Topology.MetricSpace.Pseudo.Basic
public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
public import Mathlib.Topology.MetricSpace.Pseudo.Pi
public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Basic

/-!
# Coordinatewise Lipschitz estimates on a product

A function on `ι → E` that is Lipschitz in each coordinate separately (with constant `c i`, for
arbitrary values of the other coordinates in a set `s`) satisfies
`dist (f x) (f y) ≤ ∑ i, c i * dist (x i) (y i)`
(`dist_le_sum_of_dist_update_le`; `dist_le_sum_of_dist_update_le_cost` has different spaces and any
cost for each coordinate). This is the step "replacing `Y_j` by `X_j` one at a time" of
Talagrand's proof of Lemma 6.6.2. A bound of this shape at one point `x₀` already gives continuity
at `x₀` (`continuousAt_of_dist_le_sum_mul_dist`), whatever the signs of the constants. Extending
functions from the image of an injective map by a common default is `1`-Lipschitz in each value
(`Function.Injective.dist_extend_le`).
-/

@[expose] public section

open Function Finset

variable {ι E F : Type*} [Fintype ι] [PseudoMetricSpace E] [PseudoMetricSpace F]

/-- **Continuity from a coordinatewise distance bound at one point.** If
`dist (f x) (f x₀) ≤ ∑ i, c i * dist (x i) (x₀ i)` for every `x`, then `f` is continuous at `x₀`.
No sign condition on the constants `c i` is needed. -/
theorem continuousAt_of_dist_le_sum_mul_dist {f : (ι → E) → F} {x₀ : ι → E} {c : ι → ℝ}
    (h : ∀ x, dist (f x) (f x₀) ≤ ∑ i, c i * dist (x i) (x₀ i)) : ContinuousAt f x₀ := by
  have hc : Continuous fun x : ι → E => ∑ i, c i * dist (x i) (x₀ i) :=
    continuous_finsetSum _ fun i _ => continuous_const.mul ((continuous_apply i).dist
      continuous_const)
  exact tendsto_iff_dist_tendsto_zero.2
    (squeeze_zero (fun _ => dist_nonneg) h (by simpa using hc.tendsto x₀))

variable [DecidableEq ι]

/-- **Replacing one coordinate at a time.** Let `f` be a function on a finite product such that
changing one coordinate `x i` of a configuration to any `y ∈ s i` moves `f x` by at most the cost
`c i (x i) y`, for configurations with all coordinates in the sets `s i`. Then for two such
configurations `dist (f x) (f y) ≤ ∑ i, c i (x i) (y i)`: change the coordinates one at a time and
use the triangle inequality. -/
theorem dist_le_sum_of_dist_update_le_cost {π : ι → Type*} {s : ∀ i, Set (π i)}
    {f : (∀ i, π i) → F} {c : ∀ i, π i → π i → ℝ}
    (h : ∀ x : ∀ i, π i, (∀ i, x i ∈ s i) → ∀ i, ∀ y ∈ s i,
      dist (f x) (f (update x i y)) ≤ c i (x i) y)
    {x y : ∀ i, π i} (hx : ∀ i, x i ∈ s i) (hy : ∀ i, y i ∈ s i) :
    dist (f x) (f y) ≤ ∑ i, c i (x i) (y i) := by
  have key : ∀ T : Finset ι, dist (f x) (f fun i => if i ∈ T then y i else x i) ≤
      ∑ i ∈ T, c i (x i) (y i) := by
    intro T
    induction T using Finset.induction_on with
    | empty => simp
    | insert a T ha ih =>
      set z : ∀ i, π i := fun i => if i ∈ T then y i else x i with hz
      have hzs : ∀ i, z i ∈ s i := fun i => by
        by_cases hi : i ∈ T <;> simp [hz, hi, hx, hy]
      have hza : z a = x a := by simp [hz, ha]
      have hupd : (fun i => if i ∈ insert a T then y i else x i) = update z a (y a) := by
        ext i
        by_cases hia : i = a
        · subst hia; simp
        · simp [hz, hia]
      rw [hupd, sum_insert ha]
      calc dist (f x) (f (update z a (y a)))
          ≤ dist (f x) (f z) + dist (f z) (f (update z a (y a))) := dist_triangle _ _ _
        _ ≤ ∑ i ∈ T, c i (x i) (y i) + c a (x a) (y a) := by
          refine add_le_add ih ?_
          have := h z hzs a (y a) (hy a)
          rwa [hza] at this
        _ = _ := add_comm _ _
  simpa using key Finset.univ

/-- **Coordinatewise Lipschitz functions.** If changing one coordinate `x i` of a configuration to
any `y ∈ s` moves `f x` by at most `c i * dist (x i) y`, for configurations with all coordinates in
`s`, then for two such configurations `dist (f x) (f y) ≤ ∑ i, c i * dist (x i) (y i)`. -/
theorem dist_le_sum_of_dist_update_le {s : Set E} {f : (ι → E) → F} {c : ι → ℝ}
    (h : ∀ x : ι → E, (∀ i, x i ∈ s) → ∀ i, ∀ y ∈ s,
      dist (f x) (f (update x i y)) ≤ c i * dist (x i) y)
    {x y : ι → E} (hx : ∀ i, x i ∈ s) (hy : ∀ i, y i ∈ s) :
    dist (f x) (f y) ≤ ∑ i, c i * dist (x i) (y i) :=
  dist_le_sum_of_dist_update_le_cost (c := fun i u v => c i * dist u v) h hx hy

omit [DecidableEq ι] in
/-- Extending functions from the image of an injective map by a common default moves each value
at most by the sup distance of the functions. -/
theorem Function.Injective.dist_extend_le {κ : Type*} {e : ι → κ} (he : Injective e)
    (v₁ v₂ : ι → E) (g : κ → E) (p : κ) :
    dist (extend e v₁ g p) (extend e v₂ g p) ≤ dist v₁ v₂ := by
  by_cases h : ∃ j, e j = p
  · obtain ⟨j, rfl⟩ := h
    rw [he.extend_apply, he.extend_apply]
    exact dist_le_pi_dist v₁ v₂ j
  · rw [extend_apply' _ _ _ h, extend_apply' _ _ _ h, dist_self]
    exact dist_nonneg
