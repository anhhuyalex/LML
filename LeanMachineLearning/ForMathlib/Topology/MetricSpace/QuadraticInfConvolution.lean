/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-!
# The quadratic inf-convolution of a Lipschitz function

For a `K`-Lipschitz function `F` on a pseudometric space, `κ > 0` and `t ≥ 0`, the function
`x ↦ ⨅ y, t F y + d(x, y)² / κ` differs from `t F` by at most `κ K² t² / 4`. At a point `x` near
which `F` decreases with slope at most `G`, the difference is at most `κ G² t² / 4` for small `t`.
These are the estimates which turn exponential inequalities for inf-convolutions into inequalities
for gradients (Poincaré and logarithmic Sobolev inequalities).

## Main results

* `LipschitzWith.mul_sub_le_iInf_add_sq_div`, `LipschitzWith.iInf_add_sq_div_le`: the global bounds.
* `LipschitzWith.eventually_mul_sub_le_iInf_add_sq_div`: the local bound.
* `LipschitzWith.measurable_iInf_add_sq_div`: the inf-convolution is measurable.

## References

* R. van Handel, *Probability in High Dimension*, Problem 4.14.
-/

open Filter Set
open scoped NNReal Topology

public section

variable {X : Type*} [PseudoMetricSpace X] {F : X → ℝ} {K κ : ℝ≥0} {t : ℝ}

/-- Completing the square: a slope `G` costs the inf-convolution at most `κ t² G² / 4`. -/
theorem mul_mul_le_sq_div_add (hκ : κ ≠ 0) (t G d : ℝ) :
    t * (G * d) ≤ d ^ 2 / κ + κ * G ^ 2 / 4 * t ^ 2 := by
  have hκ' : (0 : ℝ) < κ := by positivity
  have h : d ^ 2 / κ + κ * G ^ 2 / 4 * t ^ 2 - t * (G * d) = (d - κ * G * t / 2) ^ 2 / κ := by
    field_simp
    ring
  linarith [show 0 ≤ (d - κ * G * t / 2) ^ 2 / κ by positivity]

namespace LipschitzWith

/-- The values over which the infimum is taken are bounded below by `t F x - κ K² t² / 4`. -/
theorem mul_sub_le_mul_add_sq_div (hF : LipschitzWith K F) (hκ : κ ≠ 0) (ht : 0 ≤ t) (x y : X) :
    t * F x - κ * K ^ 2 / 4 * t ^ 2 ≤ t * F y + dist x y ^ 2 / κ := by
  have h1 : F x - F y ≤ K * dist x y := (le_abs_self _).trans (hF.dist_le_mul x y)
  linarith [mul_le_mul_of_nonneg_left h1 ht, mul_mul_le_sq_div_add hκ t K (dist x y)]

theorem bddBelow_range_mul_add_sq_div (hF : LipschitzWith K F) (hκ : κ ≠ 0) (ht : 0 ≤ t) (x : X) :
    BddBelow (range fun y ↦ t * F y + dist x y ^ 2 / κ) :=
  ⟨_, forall_mem_range.2 (hF.mul_sub_le_mul_add_sq_div hκ ht x)⟩

/-- The inf-convolution of `t F` is at least `t F - κ K² t² / 4`. -/
theorem mul_sub_le_iInf_add_sq_div (hF : LipschitzWith K F) (hκ : κ ≠ 0) (ht : 0 ≤ t) (x : X) :
    t * F x - κ * K ^ 2 / 4 * t ^ 2 ≤ ⨅ y, (t * F y + dist x y ^ 2 / κ) :=
  have : Nonempty X := ⟨x⟩
  le_ciInf (hF.mul_sub_le_mul_add_sq_div hκ ht x)

/-- The inf-convolution of `t F` is at most `t F`. -/
theorem iInf_add_sq_div_le (hF : LipschitzWith K F) (hκ : κ ≠ 0) (ht : 0 ≤ t) (x : X) :
    ⨅ y, (t * F y + dist x y ^ 2 / κ) ≤ t * F x := by
  simpa using ciInf_le (hF.bddBelow_range_mul_add_sq_div hκ ht x) x

/-- For small `t` only the points near `x` matter in the inf-convolution of `t F` at `x`: if `F`
decreases near `x` with slope at most `G`, then the inf-convolution is at least
`t F x - κ G² t² / 4`. -/
theorem eventually_mul_sub_le_iInf_add_sq_div (hF : LipschitzWith K F) (hκ : κ ≠ 0) {x : X} {G : ℝ}
    (hG : ∀ᶠ y in 𝓝 x, F x - F y ≤ G * dist x y) :
    ∀ᶠ t in 𝓝[≥] 0, t * F x - κ * G ^ 2 / 4 * t ^ 2 ≤ ⨅ y, (t * F y + dist x y ^ 2 / κ) := by
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hG
  have hlim : Tendsto (fun t : ℝ ↦ κ * K * t) (𝓝[≥] 0) (𝓝 0) :=
    ((by fun_prop : Continuous fun t : ℝ ↦ κ * K * t).tendsto' 0 0 (mul_zero _)).mono_left
      nhdsWithin_le_nhds
  have : Nonempty X := ⟨x⟩
  filter_upwards [hlim.eventually_lt_const hδ, self_mem_nhdsWithin] with t hn ht0
  refine le_ciInf fun y ↦ ?_
  rcases lt_or_ge (dist y x) δ with hy | hy
  · linarith [mul_le_mul_of_nonneg_left (hball hy) ht0,
      mul_mul_le_sq_div_add hκ t G (dist x y)]
  · have hκ' : (0 : ℝ) < κ := by positivity
    rw [dist_comm] at hy
    have h1 : F x - F y ≤ K * dist x y := (le_abs_self _).trans (hF.dist_le_mul x y)
    have h2 : t * (K * dist x y) ≤ dist x y ^ 2 / κ := by
      rw [le_div_iff₀ hκ']
      nlinarith [mul_le_mul_of_nonneg_right (hn.le.trans hy) (dist_nonneg (x := x) (y := y))]
    linarith [mul_le_mul_of_nonneg_left h1 ht0, show 0 ≤ κ * G ^ 2 / 4 * t ^ 2 by positivity]

/-- The inf-convolution of `t F` is upper semicontinuous, hence measurable. -/
theorem measurable_iInf_add_sq_div [MeasurableSpace X] [OpensMeasurableSpace X]
    (hF : LipschitzWith K F) (hκ : κ ≠ 0) (ht : 0 ≤ t) :
    Measurable fun x ↦ ⨅ y, (t * F y + dist x y ^ 2 / κ) :=
  (upperSemicontinuous_ciInf (hF.bddBelow_range_mul_add_sq_div hκ ht) fun y ↦
    Continuous.upperSemicontinuous (by fun_prop)).measurable

end LipschitzWith

end
