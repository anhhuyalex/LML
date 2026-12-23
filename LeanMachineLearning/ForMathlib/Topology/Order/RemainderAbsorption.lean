/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Algebra.Order.AbsoluteValue.Basic
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Topology.Order.Basic

/-!
# Absorption of a small remainder

An estimate `u ≤ A + B d` in which `d` is small compared with `u + 1` implies that `u` is bounded
and that `d` tends to `0`. This is the last step of many bootstrap arguments, where `u` is a
rescaled second moment and `d` a rescaled moment of higher order.

## Main result

* `Filter.tendsto_zero_of_le_add_mul_of_forall_le_mul`
-/

@[expose] public section

open Filter Topology

/-- **Absorption of a small remainder.** Suppose that `u ≤ A + B d` with `d ≥ 0`, and that for every
`ε > 0` eventually `d ≤ ε (u + 1)`. Then `d` tends to `0`. -/
theorem Filter.tendsto_zero_of_le_add_mul_of_forall_le_mul {α 𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] [TopologicalSpace 𝕜] [OrderTopology 𝕜] {l : Filter α} {u d : α → 𝕜}
    {A B : 𝕜} (hB : 0 ≤ B) (hd : ∀ᶠ x in l, 0 ≤ d x) (hu : ∀ᶠ x in l, u x ≤ A + B * d x)
    (h : ∀ ε > 0, ∀ᶠ x in l, d x ≤ ε * (u x + 1)) : Tendsto d l (𝓝 0) := by
  have hbound : ∀ᶠ x in l, u x + 1 ≤ 2 * (|A| + 1) := by
    filter_upwards [hd, hu, h (2 * (B + 1))⁻¹ (by positivity)] with x h0 h1 h2
    have h3 : B * d x ≤ 2⁻¹ * (u x + 1) := by
      calc B * d x ≤ (B + 1) * d x := by linarith
        _ ≤ (B + 1) * ((2 * (B + 1))⁻¹ * (u x + 1)) := by gcongr
        _ = 2⁻¹ * (u x + 1) := by field_simp
    linarith [le_abs_self A]
  refine tendsto_order.2 ⟨fun a ha => hd.mono fun x hx => ha.trans_le hx, fun a ha => ?_⟩
  filter_upwards [hbound, h (a / (2 * (2 * (|A| + 1)))) (by positivity)] with x h1 h2
  calc d x ≤ a / (2 * (2 * (|A| + 1))) * (u x + 1) := h2
    _ ≤ a / (2 * (2 * (|A| + 1))) * (2 * (|A| + 1)) := by gcongr
    _ = a / 2 := by field_simp
    _ < a := half_lt_self ha
