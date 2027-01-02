/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Gibbs.GaussianSmoothedPotential
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Convex.Function
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-!
# Soft constraints for the Shcherbina--Tirozzi model

A soft constraint is a concave function `u ≤ 0` of a linear statistic of the spins. The estimates
for a system with a different function in each constraint need the same bound for all of them. This
file bundles the conditions (3.2), (3.6) and (3.7) of Talagrand, *Spin Glasses*, Vol. I, with four
bounded derivatives instead of two.

## Main definitions

* `SpinGlasses.IsConstraintPotential D u`: `u` is concave, `-D (1 + |x|) ≤ u x ≤ 0`, and the first
  four derivatives of `u` are bounded by `D`.
-/

public section

namespace SpinGlasses

/-- A concave function `u ≤ 0` with at most linear growth and four derivatives, with the bound `D`
for the growth and for the derivatives. -/
structure IsConstraintPotential (D : ℝ) (u : ℝ → ℝ) : Prop where
  /-- The function is concave. -/
  concaveOn : ConcaveOn ℝ Set.univ u
  /-- The function is nonpositive. -/
  nonpos : ∀ x, u x ≤ 0
  /-- The function decreases at most linearly. -/
  growth : ∀ x, -D * (1 + |x|) ≤ u x
  /-- The function is four times continuously differentiable. -/
  contDiff : ContDiff ℝ 4 u
  /-- The first four derivatives are bounded. -/
  abs_iteratedDeriv_le : ∀ j : ℕ, 1 ≤ j → j ≤ 4 → ∀ x, |iteratedDeriv j u x| ≤ D

namespace IsConstraintPotential

variable {D : ℝ} {u : ℝ → ℝ}

theorem bound_nonneg (h : IsConstraintPotential D u) : 0 ≤ D :=
  (abs_nonneg _).trans (h.abs_iteratedDeriv_le 1 le_rfl (by norm_num) 0)

theorem hasDerivAt_iteratedDeriv (h : IsConstraintPotential D u) {j : ℕ} (hj : j < 4) (x : ℝ) :
    HasDerivAt (iteratedDeriv j u) (iteratedDeriv (j + 1) u x) x := by
  rw [iteratedDeriv_succ]
  exact (h.contDiff.differentiable_iteratedDeriv j (by exact_mod_cast hj) x).hasDerivAt

theorem hasDerivAt (h : IsConstraintPotential D u) (x : ℝ) :
    HasDerivAt u (iteratedDeriv 1 u x) x := by
  simpa only [iteratedDeriv_zero] using h.hasDerivAt_iteratedDeriv (j := 0) (by norm_num) x

theorem differentiable (h : IsConstraintPotential D u) : Differentiable ℝ u :=
  fun x => (h.hasDerivAt x).differentiableAt

theorem deriv_eq (h : IsConstraintPotential D u) : deriv u = iteratedDeriv 1 u :=
  funext fun x => (h.hasDerivAt x).deriv

theorem deriv_deriv_eq (h : IsConstraintPotential D u) : deriv (deriv u) = iteratedDeriv 2 u := by
  rw [h.deriv_eq]
  exact funext fun x => (h.hasDerivAt_iteratedDeriv (j := 1) (by norm_num) x).deriv

theorem differentiable_deriv (h : IsConstraintPotential D u) : Differentiable ℝ (deriv u) := by
  rw [h.deriv_eq]
  exact fun x => (h.hasDerivAt_iteratedDeriv (j := 1) (by norm_num) x).differentiableAt

theorem abs_deriv_le (h : IsConstraintPotential D u) (x : ℝ) : |deriv u x| ≤ D := by
  rw [h.deriv_eq]
  exact h.abs_iteratedDeriv_le 1 le_rfl (by norm_num) x

theorem abs_deriv_deriv_le (h : IsConstraintPotential D u) (x : ℝ) : |deriv (deriv u) x| ≤ D := by
  rw [h.deriv_deriv_eq]
  exact h.abs_iteratedDeriv_le 2 (by norm_num) (by norm_num) x

theorem abs_deriv_sub_le (h : IsConstraintPotential D u) (x y : ℝ) :
    |deriv u x - deriv u y| ≤ D * |x - y| := by
  simpa only [Real.norm_eq_abs] using convex_univ.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ)
    (fun z _ => h.differentiable_deriv z) (fun z _ => h.abs_deriv_deriv_le z) (Set.mem_univ y)
      (Set.mem_univ x)

theorem measurable (h : IsConstraintPotential D u) : Measurable u :=
  h.differentiable.continuous.measurable

/-- The function `u'' + u'²`, the second derivative of `exp u` divided by `exp u`, has two bounded
derivatives. -/
theorem deriv_two_add_sq (h : IsConstraintPotential D u) {f : ℝ → ℝ}
    (hf : ∀ x, f x = deriv (deriv u) x + deriv u x ^ 2) :
    Differentiable ℝ f ∧ Differentiable ℝ (deriv f) ∧ (∀ x, |f x| ≤ D + D ^ 2) ∧
      (∀ x, |deriv f x| ≤ D + 2 * D ^ 2) ∧ ∀ x, |deriv (deriv f) x| ≤ D + 4 * D ^ 2 := by
  let d (j : ℕ) := iteratedDeriv j u
  have hd (j : ℕ) (hj : j < 4) (x : ℝ) : HasDerivAt (d j) (d (j + 1) x) x :=
    h.hasDerivAt_iteratedDeriv hj x
  have hb (j : ℕ) (h1 : 1 ≤ j) (h4 : j ≤ 4) (x : ℝ) : |d j x| ≤ D :=
    h.abs_iteratedDeriv_le j h1 h4 x
  have hm (i j : ℕ) (h1 : 1 ≤ i) (h4 : i ≤ 4) (h1' : 1 ≤ j) (h4' : j ≤ 4) (x : ℝ) :
      |d i x * d j x| ≤ D ^ 2 := by
    rw [abs_mul, pow_two]
    exact mul_le_mul (hb i h1 h4 x) (hb j h1' h4' x) (abs_nonneg _) h.bound_nonneg
  have hf : f = fun x => d 2 x + d 1 x ^ 2 := by
    funext x
    simp only [d]
    rw [hf, h.deriv_deriv_eq, h.deriv_eq]
  have h₁ (x : ℝ) : HasDerivAt f (d 3 x + 2 * (d 1 x * d 2 x)) x := by
    rw [hf]
    refine ((hd 2 (by norm_num) x).add ((hd 1 (by norm_num) x).pow 2)).congr_deriv ?_
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, Nat.reduceAdd]
    ring
  have e₁ : deriv f = fun x => d 3 x + 2 * (d 1 x * d 2 x) := funext fun x => (h₁ x).deriv
  have h₂ (x : ℝ) : HasDerivAt (deriv f)
      (d 4 x + 2 * (d 2 x * d 2 x + d 1 x * d 3 x)) x := by
    rw [e₁]
    exact (hd 3 (by norm_num) x).add
      (((hd 1 (by norm_num) x).mul (hd 2 (by norm_num) x)).const_mul 2)
  refine ⟨fun x => (h₁ x).differentiableAt, fun x => (h₂ x).differentiableAt, fun x => ?_,
    fun x => ?_, fun x => ?_⟩
  · have b1 := abs_le.1 (hb 2 (by norm_num) (by norm_num) x)
    have b2 := abs_le.1 (hm 1 1 le_rfl (by norm_num) le_rfl (by norm_num) x)
    rw [hf, abs_le]
    constructor <;> simp only [pow_two] at b2 ⊢ <;> linarith only [b1.1, b1.2, b2.1, b2.2]
  · have b1 := abs_le.1 (hb 3 (by norm_num) (by norm_num) x)
    have b2 := abs_le.1 (hm 1 2 le_rfl (by norm_num) (by norm_num) (by norm_num) x)
    rw [e₁, abs_le]
    constructor <;> linarith only [b1.1, b1.2, b2.1, b2.2]
  · have b1 := abs_le.1 (hb 4 (by norm_num) (by norm_num) x)
    have b2 := abs_le.1 (hm 2 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) x)
    have b3 := abs_le.1 (hm 1 3 le_rfl (by norm_num) (by norm_num) (by norm_num) x)
    rw [(h₂ x).deriv, abs_le]
    constructor <;> linarith only [b1.1, b1.2, b2.1, b2.2, b3.1, b3.2]

/-- The derivative has two bounded derivatives. -/
theorem deriv_bounds (h : IsConstraintPotential D u) :
    Differentiable ℝ (deriv (deriv u)) ∧ ∀ x, |deriv (deriv (deriv u)) x| ≤ D := by
  have h₂ (x : ℝ) : HasDerivAt (deriv (deriv u)) (iteratedDeriv 3 u x) x := by
    rw [h.deriv_deriv_eq]
    exact h.hasDerivAt_iteratedDeriv (by norm_num) x
  refine ⟨fun x => (h₂ x).differentiableAt, fun x => ?_⟩
  rw [(h₂ x).deriv]
  exact h.abs_iteratedDeriv_le 3 (by norm_num) (by norm_num) x

/-- The conditions with two derivatives. -/
theorem isSoftPotential (h : IsConstraintPotential D u) :
    ProbabilityTheory.IsSoftPotential D u :=
  ⟨h.differentiable, h.differentiable_deriv, h.nonpos, h.growth, h.abs_deriv_le,
    h.abs_deriv_deriv_le⟩

/-- A nondecreasing potential is bounded below on `[0, ∞)`. -/
theorem neg_le_of_nonneg (h : IsConstraintPotential D u) (hm : Monotone u) {y : ℝ} (hy : 0 ≤ y) :
    -D ≤ u y := by
  simpa using (h.growth 0).trans (hm hy)

end IsConstraintPotential

end SpinGlasses
