/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Algebra.Group.EvenFunction
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Shift

/-!
# A rectangle inequality for even functions

Let `u` be an even function on `ℝ` whose second derivative decreases on `[0, ∞)`. The sum
`u (p - q) + u (p + q)` depends only on `|p|` and `|q|`, and it has decreasing differences in these
two numbers.

## Main results

* `Function.Even.add_add_le_of_antitoneOn_deriv_deriv`: the inequality.
-/

public section

open Set

/-- **A rectangle inequality for even functions.** Let `u` be even, and let `u''` decrease on
`[0, ∞)`. For `|p₁| ≤ |p₂|` the difference of the sums `u (p₂ - q) + u (p₂ + q)` and
`u (p₁ - q) + u (p₁ + q)` decreases with `|q|`. -/
theorem Function.Even.add_add_le_of_antitoneOn_deriv_deriv {u : ℝ → ℝ} (heven : u.Even)
    (hu : Differentiable ℝ u) (hu' : Differentiable ℝ (deriv u))
    (hanti : AntitoneOn (deriv (deriv u)) (Ici 0)) {p₁ p₂ q₁ q₂ : ℝ} (hp : |p₁| ≤ |p₂|)
    (hq : |q₁| ≤ |q₂|) :
    u (p₂ - q₂) + u (p₂ + q₂) + (u (p₁ - q₁) + u (p₁ + q₁)) ≤
      u (p₂ - q₁) + u (p₂ + q₁) + (u (p₁ - q₂) + u (p₁ + q₂)) := by
  have e (p q : ℝ) : u (|p| - |q|) + u (|p| + |q|) = u (p - q) + u (p + q) := by
    rcases abs_choice p with h | h <;> rcases abs_choice q with h' | h' <;> rw [h, h']
    · rw [sub_neg_eq_add, ← sub_eq_add_neg, add_comm]
    · rw [← heven (p - q), ← heven (p + q), add_comm]
      ring_nf
    · rw [← heven (p - q), ← heven (p + q)]
      ring_nf
  rw [← e p₂ q₂, ← e p₁ q₁, ← e p₂ q₁, ← e p₁ q₂]
  have e2 (x : ℝ) : deriv (deriv u) |x| = deriv (deriv u) x := by
    rcases abs_choice x with h | h <;> rw [h]
    have h1 : deriv u = fun x => -deriv u (-x) := by
      conv_lhs => rw [show u = fun x => u (-x) from funext fun x => (heven x).symm]
      exact funext fun x => deriv_comp_neg u x
    conv_rhs => rw [h1]
    rw [deriv.fun_neg, deriv_comp_neg, neg_neg]
  -- the difference of `u'` at two points with the distance `2 q`
  have h1 {q : ℝ} (hq0 : 0 ≤ q) :
      AntitoneOn (fun p => deriv u (p + q) - deriv u (p - q)) (Ici 0) := by
    have hd (p : ℝ) : HasDerivAt (fun p => deriv u (p + q) - deriv u (p - q))
        (deriv (deriv u) (p + q) - deriv (deriv u) (p - q)) p :=
      ((hu' _).hasDerivAt.comp_add_const p q).sub ((hu' _).hasDerivAt.comp_sub_const p q)
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0)
      (fun p _ => (hd p).continuousAt.continuousWithinAt)
      (fun p _ => (hd p).differentiableAt.differentiableWithinAt) fun p hp0 => ?_
    rw [interior_Ici, mem_Ioi] at hp0
    rw [(hd p).deriv, sub_nonpos, ← e2 (p - q)]
    exact hanti (abs_nonneg _) (add_nonneg hp0.le hq0) (abs_le.2 ⟨by linarith, by linarith⟩)
  have hd (q : ℝ) : HasDerivAt
      (fun q => u (|p₂| - q) + u (|p₂| + q) - (u (|p₁| - q) + u (|p₁| + q)))
      (-deriv u (|p₂| - q) + deriv u (|p₂| + q) - (-deriv u (|p₁| - q) + deriv u (|p₁| + q))) q :=
    (((hu _).hasDerivAt.comp_const_sub _ q).add ((hu _).hasDerivAt.comp_const_add _ q)).sub
      (((hu _).hasDerivAt.comp_const_sub _ q).add ((hu _).hasDerivAt.comp_const_add _ q))
  have h2 := antitoneOn_of_deriv_nonpos (convex_Ici (0 : ℝ))
    (fun q _ => (hd q).continuousAt.continuousWithinAt)
    (fun q _ => (hd q).differentiableAt.differentiableWithinAt) (fun q hq0 => by
      rw [interior_Ici, mem_Ioi] at hq0
      rw [(hd q).deriv]
      have := h1 hq0.le (abs_nonneg p₁) (abs_nonneg p₂) hp
      dsimp only at this
      linarith) (abs_nonneg q₁) (abs_nonneg q₂) hq
  dsimp only at h2
  linarith
