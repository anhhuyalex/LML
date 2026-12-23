/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# The load condition of the Hopfield model

The theorems of Sections 4.5 and 4.6 of Talagrand's book hold for `M` patterns and `N` sites with
`M ≤ m⁴ N / (L β)`, where `L ≥ 1` is a constant, `β ≥ 1` is the inverse temperature and `m ∈ [0, 1]`
is the mean magnetization. Here are the elementary consequences of this condition.

* `hopfield_load_mono`: the condition for a constant implies the one for every smaller constant.
* `hopfield_load_of_sq`: the condition for the constant `L₀ L²` implies the condition of the
  localization theorem (4.125).
* `le_of_hopfield_load`: the condition implies `M ≤ N`.
* `le_of_le_mul_div`: `M ≤ N a b / L` with `a, b ≤ 1 ≤ L` implies `M ≤ N`.

## References

* M. Talagrand, *Spin Glasses: A Challenge for Mathematicians*, Sections 4.5 and 4.6.
-/

public section

namespace SpinGlasses

/-- The load condition `M ≤ m⁴ N / (L' β)` implies the load condition for every `L ≤ L'`. -/
theorem hopfield_load_mono {L L' β m N M : ℝ} (hL : 0 < L) (hLL' : L ≤ L') (hβ : 0 < β)
    (hN : 0 ≤ N) (hM : M ≤ m ^ 4 / (L' * β) * N) : M ≤ m ^ 4 / (L * β) * N :=
  hM.trans (by gcongr)

/-- The load condition with the constant `L₀' L'²` implies the one of the localization theorem
(4.125) with the constants `L₀ ≤ L₀'` and `L ≤ L'`, and the load condition for the constant `L`. -/
theorem hopfield_load_of_sq {L₀ L₀' L L' β m N M : ℝ} (hL₀ : 1 ≤ L₀) (hL₀' : L₀ ≤ L₀')
    (hL : 1 ≤ L) (hL' : L ≤ L') (hβ : 0 < β) (hN : 0 ≤ N)
    (hM : M ≤ m ^ 4 / (L₀' * L' ^ 2 * β) * N) :
    M ≤ m ^ 4 / (L * β) * N ∧ M ≤ N * m ^ 4 / (L₀ * L ^ 2 * β) := by
  have h0 : 0 ≤ L₀' := by linarith
  have h1 : M ≤ m ^ 4 / (L₀ * L ^ 2 * β) * N :=
    hopfield_load_mono (by positivity) (by gcongr) hβ hN hM
  exact ⟨hopfield_load_mono (by positivity) ((le_self_pow₀ hL two_ne_zero).trans
    (le_mul_of_one_le_left (by positivity) hL₀)) hβ hN h1, h1.trans_eq (by ring)⟩

/-- For `β ≥ 1` the load condition `M ≤ m⁴ N / (L β)` implies `M ≤ m⁴ N / L`. -/
theorem le_mul_pow_div_of_hopfield_load {L β m N M : ℝ} (hL : 0 < L) (hβ : 1 ≤ β) (hN : 0 ≤ N)
    (hM : M ≤ m ^ 4 / (L * β) * N) : M ≤ N * m ^ 4 / L := by
  refine hM.trans ((mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (by positivity) hL
    (le_mul_of_one_le_right hL.le hβ)) hN).trans_eq (by ring))

/-- The load condition `M ≤ m⁴ N / (L β)` implies `M ≤ N`. -/
theorem le_of_hopfield_load {L β m N M : ℝ} (hL : 1 ≤ L) (hβ : 1 ≤ β) (hm : 0 ≤ m) (hm1 : m ≤ 1)
    (hN : 0 ≤ N) (hM : M ≤ m ^ 4 / (L * β) * N) : M ≤ N :=
  hM.trans (mul_le_of_le_one_left hN (div_le_one_of_le₀
    ((pow_le_one₀ hm hm1).trans (one_le_mul_of_one_le_of_one_le hL hβ)) (by positivity)))

/-- The load `M ≤ N a b / L` with `a, b ≤ 1 ≤ L` gives `M ≤ N`. -/
theorem le_of_le_mul_div {M N a b L : ℝ} (hN : 0 ≤ N) (hL : 1 ≤ L) (ha : a ≤ 1)
    (hb0 : 0 ≤ b) (hb : b ≤ 1) (h : M ≤ N * a * b / L) : M ≤ N := by
  refine h.trans ((div_le_iff₀ (by linarith)).2 ?_)
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left ((mul_le_of_le_one_left hb0 ha).trans (hb.trans hL)) hN

end SpinGlasses
