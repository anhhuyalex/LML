/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Iterates of a map that contracts towards a point

Let `f` map a set `s` to itself, and let `dist (f y) x ≤ k * dist y x` for all `y ∈ s`. Then the
`n`-th iterate of `y ∈ s` is at distance at most `k ^ n * dist y x` from `x`, and the iterates
converge to `x` if `k < 1`.

Mathlib's `ContractingWith` compares two arbitrary points and gives the existence of a fixed point
in a complete space. Here only the distances to the given point `x` contract. Neither completeness
nor `x ∈ s` is needed, and `f` may be discontinuous.

## Main results

* `Set.MapsTo.dist_iterate_le_pow_mul`: the geometric rate.
* `Set.MapsTo.tendsto_iterate_of_dist_le_mul`: the convergence.

## References

The statements are elementary and are taken from none of the source texts of this library.
-/

public section

open Filter
open scoped Topology

namespace Set.MapsTo

variable {X : Type*} [PseudoMetricSpace X] {f : X → X} {s : Set X} {x y : X} {k : ℝ}

/-- **Geometric rate.** If `f` maps `s` to itself and contracts the distance to `x` by the factor
`k` on `s`, then `n` steps contract it by `k ^ n`. -/
theorem dist_iterate_le_pow_mul (hs : MapsTo f s s) (hk : 0 ≤ k)
    (h : ∀ y ∈ s, dist (f y) x ≤ k * dist y x) (hy : y ∈ s) (n : ℕ) :
    dist (f^[n] y) x ≤ k ^ n * dist y x :=
  le_geom (u := fun n => dist (f^[n] y) x) hk n fun m _ => by
    simpa only [Function.iterate_succ_apply'] using h _ (hs.iterate m hy)

/-- **Convergence.** If `f` maps `s` to itself and contracts the distance to `x` by a factor
`k < 1` on `s`, then the iterates from every point of `s` converge to `x`. -/
theorem tendsto_iterate_of_dist_le_mul (hs : MapsTo f s s) (hk : 0 ≤ k) (hk1 : k < 1)
    (h : ∀ y ∈ s, dist (f y) x ≤ k * dist y x) (hy : y ∈ s) :
    Tendsto (fun n => f^[n] y) atTop (𝓝 x) :=
  tendsto_iff_dist_tendsto_zero.2 <| squeeze_zero (fun _ => dist_nonneg)
    (hs.dist_iterate_le_pow_mul hk h hy) <| by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hk hk1).mul_const (dist y x)

end Set.MapsTo
