/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Shift
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Difference quotients along `1/(n+1)`

* `HasDerivAt.tendsto_slope_one_div_add_one`: difference quotients along `x + 1/(n+1)`.
* `HasDerivAt.tendsto_nat_succ_mul_div_add_one` and `HasDerivAt.tendsto_nat_mul_div_add_one`:
  if `f 0 = 0` and `f'(0) = c` then
  `n f(x/(n+1)) → c x`, the scaling limit `n f(x/n) → f'(0) x`.
-/

@[expose] public section

open Filter Topology

/-- The difference quotients of `g` along `x + 1/(n+1)` converge to its derivative at `x`. -/
theorem HasDerivAt.tendsto_slope_one_div_add_one {F 𝕜 : Type*} [NormedAddCommGroup F] [RCLike 𝕜]
    [NormedSpace 𝕜 F] {g : 𝕜 → F} {g' : F} {x : 𝕜} (h : HasDerivAt g g' x) :
    Tendsto (fun n : ℕ => (1 / ((n : 𝕜) + 1))⁻¹ • (g (x + 1 / ((n : 𝕜) + 1)) - g x))
      atTop (𝓝 g') :=
  h.tendsto_slope_zero.comp (tendsto_nhdsWithin_iff.2
    ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      Eventually.of_forall fun n => one_div_ne_zero n.cast_add_one_ne_zero⟩)

/-- **Scaling limit**: if `f 0 = 0` and `f` has derivative `c` at `0`, then
`(n + 1) * f (x / (n + 1)) → c * x` as `n → ∞`. -/
theorem HasDerivAt.tendsto_nat_succ_mul_div_add_one {f : ℝ → ℝ} {c : ℝ} (h : HasDerivAt f c 0)
    (hf0 : f 0 = 0) (x : ℝ) :
    Tendsto (fun n : ℕ => ((n : ℝ) + 1) * f (x / ((n : ℝ) + 1))) atTop (𝓝 (c * x)) := by
  have hg : HasDerivAt (fun t => f (t * x)) (c * x) 0 :=
    HasDerivAt.comp (h₂ := f) (0 : ℝ) (by simpa using h) (hasDerivAt_mul_const x)
  refine hg.tendsto_slope_one_div_add_one.congr fun n => ?_
  have hn : ((n : ℝ) + 1) ≠ 0 := n.cast_add_one_ne_zero
  simp only [hf0, zero_mul, zero_add, sub_zero, one_div, inv_inv, smul_eq_mul]
  rw [show (((n : ℝ) + 1)⁻¹ * x) = x / ((n : ℝ) + 1) by ring]

/-- **Scaling limit**: if `f 0 = 0` and `f` has derivative `c` at `0`, then
`n * f (x / (n + 1)) → c * x` as `n → ∞`. -/
theorem HasDerivAt.tendsto_nat_mul_div_add_one {f : ℝ → ℝ} {c : ℝ} (h : HasDerivAt f c 0)
    (hf0 : f 0 = 0) (x : ℝ) :
    Tendsto (fun n : ℕ => (n : ℝ) * f (x / ((n : ℝ) + 1))) atTop (𝓝 (c * x)) := by
  have hs : Tendsto (fun n : ℕ => x / ((n : ℝ) + 1)) atTop (𝓝 0) := by
    have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul x
    simpa [div_eq_mul_inv] using this
  have h2 : Tendsto (fun n : ℕ => f (x / ((n : ℝ) + 1))) atTop (𝓝 0) := by
    have := h.continuousAt.tendsto.comp hs
    rwa [hf0] at this
  refine (by simpa using (h.tendsto_nat_succ_mul_div_add_one hf0 x).sub h2 :
    Tendsto _ atTop (𝓝 (c * x))).congr fun n => ?_
  ring
