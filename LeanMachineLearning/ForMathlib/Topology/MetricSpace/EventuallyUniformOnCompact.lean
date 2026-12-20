/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Order.Filter.Finite
public import Mathlib.Topology.Algebra.Order.Field
public import Mathlib.Topology.MetricSpace.Pseudo.Basic

/-!
# From pointwise to uniform eventual bounds on a compact set

`IsCompact.eventually_forall_le_add`: let `F i` be real functions on a pseudometric space
which satisfy, eventually in `i`, the one-sided Lipschitz bound `F i x ≤ F i y + M * dist x y` on
a compact set `S`. If `F i x ≤ c` eventually at each point `x` of `S`, then for every `ε > 0`,
eventually `F i x ≤ c + ε` holds at all points of `S` at once.

This is the one-sided form of the Ascoli principle that pointwise convergence of an equicontinuous
family is uniform on compact sets (`EquicontinuousOn.tendsto_uniformOnFun_iff_pi'`). Only an upper
bound is needed, and no limit function, so the proof is a direct finite-net argument.
-/

@[expose] public section

open Filter Metric

/-- **From pointwise to uniform eventual bounds on a compact set**: if eventually every `F i`
satisfies the one-sided Lipschitz bound `F i x ≤ F i y + M * dist x y` on a compact set `S`, and
`F i x ≤ c` eventually at each point of `S`, then eventually `F i x ≤ c + ε` at all points of `S`
at once. -/
theorem IsCompact.eventually_forall_le_add {E ι : Type*} [PseudoMetricSpace E] {S : Set E}
    (hS : IsCompact S) {l : Filter ι} {F : ι → E → ℝ} {M c ε : ℝ} (hε : 0 < ε)
    (hF : ∀ᶠ i in l, ∀ x ∈ S, ∀ y ∈ S, F i x ≤ F i y + M * dist x y)
    (hpt : ∀ x ∈ S, ∀ᶠ i in l, F i x ≤ c) :
    ∀ᶠ i in l, ∀ x ∈ S, F i x ≤ c + ε := by
  have hδ : 0 < ε / (|M| + 1) := by positivity
  obtain ⟨t, htS, htf, hcov⟩ := finite_cover_balls_of_compact hS hδ
  filter_upwards [hF, (eventually_all_finite htf).2 fun x hx => hpt x (htS hx)] with i hFi hti x hx
  obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.1 (hcov hx)
  have hMd : M * dist x y ≤ ε := by
    calc M * dist x y ≤ |M| * (ε / (|M| + 1)) :=
          (mul_le_mul_of_nonneg_right (le_abs_self M) dist_nonneg).trans
            (mul_le_mul_of_nonneg_left (mem_ball.1 hxy).le (abs_nonneg M))
      _ ≤ ε := by
          rw [mul_div_assoc', div_le_iff₀ (by positivity)]
          nlinarith [abs_nonneg M]
  linarith [hFi x hx y (htS hy), hti y hy]
