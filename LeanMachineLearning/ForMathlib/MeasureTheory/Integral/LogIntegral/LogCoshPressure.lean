/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.LogIntegral.LogIntegralExp
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.Tanh
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# The `log cosh` pressure as a function of the rows

Talagrand, *Spin Glasses*, Lemma 4.5.1. For rows `row i X ∈ E` depending on a parameter `X` (the
disorder) and a measure `ν` on `E`, the pressure
`X ↦ log ∫ exp (∑ i, log cosh (β ⟪row i X, z⟫ + h i) + V₀ z) dν` is convex when the rows preserve
convex combinations, and Lipschitz with constant `|β| R` in `∑ i, ‖row i X - row i Y‖` when `ν`
lives on `‖z‖ ≤ R`. These are the two properties fed to the convex-distance inequality.

* `MeasureTheory.convexOn_log_integral_exp_sum_log_cosh`.
* `MeasureTheory.abs_log_integral_exp_sum_log_cosh_sub_le`.
* `MeasureTheory.convexOn_log_integral_exp_sum_sum_log_cosh`,
  `MeasureTheory.abs_log_integral_exp_sum_sum_log_cosh_sub_le`: the same for the exponent
  `∑ i, ∑ r, log cosh (β ⟪row i X, π r z⟫ + h i) + V₀ z` of several replicas `π r z`.
-/

@[expose] public section

open MeasureTheory
open scoped RealInnerProductSpace

namespace MeasureTheory

variable {ι V E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] {ν : Measure E}

/-- **Convexity of the `log cosh` pressure in the rows** (Talagrand, Lemma 4.5.1: "convexity of
log ch and Hölder's inequality"). If the rows `row i` preserve convex combinations of the parameter
`X`, then `X ↦ log ∫ exp (∑ i, log cosh (β ⟪row i X, z⟫ + h i) + V₀ z) dν` is convex. -/
theorem convexOn_log_integral_exp_sum_log_cosh [AddCommGroup V] [Module ℝ V] [NeZero ν]
    (row : ι → V → E)
    (hrow : ∀ i X Y (p : ℝ), row i (p • X + (1 - p) • Y) = p • row i X + (1 - p) • row i Y)
    (β : ℝ) (h : ι → ℝ) (V₀ : E → ℝ)
    (hi : ∀ X, Integrable (fun z => Real.exp
      (∑ i, Real.log (Real.cosh (β * ⟪row i X, z⟫ + h i)) + V₀ z)) ν) :
    ConvexOn ℝ Set.univ fun X => Real.log (∫ z, Real.exp
      (∑ i, Real.log (Real.cosh (β * ⟪row i X, z⟫ + h i)) + V₀ z) ∂ν) := by
  refine convexOn_log_integral_exp convex_univ (fun z => ⟨convex_univ, ?_⟩) fun X _ => hi X
  intro X _ Y _ a b ha hb hab
  obtain rfl : b = 1 - a := by linarith
  simp only [smul_eq_mul]
  have hi' : ∀ i, Real.log (Real.cosh (β * ⟪row i (a • X + (1 - a) • Y), z⟫ + h i)) ≤
      a * Real.log (Real.cosh (β * ⟪row i X, z⟫ + h i)) +
        (1 - a) * Real.log (Real.cosh (β * ⟪row i Y, z⟫ + h i)) := fun i => by
    have e : β * ⟪row i (a • X + (1 - a) • Y), z⟫ + h i =
        a * (β * ⟪row i X, z⟫ + h i) + (1 - a) * (β * ⟪row i Y, z⟫ + h i) := by
      rw [hrow, inner_add_left, inner_smul_left, inner_smul_left]
      simp only [RCLike.conj_to_real]; ring
    rw [e]
    simpa [smul_eq_mul] using Real.convexOn_log_cosh.2 (Set.mem_univ (β * ⟪row i X, z⟫ + h i))
      (Set.mem_univ (β * ⟪row i Y, z⟫ + h i)) ha hb (by ring)
  calc ∑ i, Real.log (Real.cosh (β * ⟪row i (a • X + (1 - a) • Y), z⟫ + h i)) + V₀ z
      ≤ ∑ i, (a * Real.log (Real.cosh (β * ⟪row i X, z⟫ + h i)) +
          (1 - a) * Real.log (Real.cosh (β * ⟪row i Y, z⟫ + h i))) + V₀ z := by
        gcongr with i; exact hi' i
    _ = a * (∑ i, Real.log (Real.cosh (β * ⟪row i X, z⟫ + h i)) + V₀ z) +
        (1 - a) * (∑ i, Real.log (Real.cosh (β * ⟪row i Y, z⟫ + h i)) + V₀ z) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; ring

/-- **Lipschitz bound for the `log cosh` pressure** (Talagrand, Lemma 4.5.1). If `ν` lives on
`‖z‖ ≤ R`, changing the rows changes `log ∫ exp (∑ i, log cosh (β ⟪row i X, z⟫ + h i) + V₀ z) dν`
by at most `|β| R ∑ i, ‖row i X - row i Y‖`, since `log cosh` is `1`-Lipschitz. -/
theorem abs_log_integral_exp_sum_log_cosh_sub_le [NeZero ν] (row : ι → V → E) (β : ℝ)
    (h : ι → ℝ) (V₀ : E → ℝ) {R : ℝ} (hR : ∀ᵐ z ∂ν, ‖z‖ ≤ R)
    (hi : ∀ X, Integrable (fun z => Real.exp
      (∑ i, Real.log (Real.cosh (β * ⟪row i X, z⟫ + h i)) + V₀ z)) ν) (X Y : V) :
    |Real.log (∫ z, Real.exp (∑ i, Real.log (Real.cosh (β * ⟪row i X, z⟫ + h i)) + V₀ z) ∂ν) -
      Real.log (∫ z, Real.exp (∑ i, Real.log (Real.cosh (β * ⟪row i Y, z⟫ + h i)) + V₀ z) ∂ν)| ≤
      |β| * R * ∑ i, ‖row i X - row i Y‖ := by
  refine abs_log_integral_exp_sub_le (hi X) (hi Y) (hR.mono fun z hz => ?_)
  rw [add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  refine (Real.abs_log_cosh_sub_log_cosh_le _ _).trans ?_
  rw [add_sub_add_right_eq_sub, ← mul_sub, ← inner_sub_left, abs_mul]
  calc |β| * |⟪row i X - row i Y, z⟫| ≤ |β| * (‖row i X - row i Y‖ * ‖z‖) :=
        mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (abs_nonneg _)
    _ ≤ |β| * (‖row i X - row i Y‖ * R) := by gcongr
    _ = |β| * R * ‖row i X - row i Y‖ := by ring

section Replicas

variable {ρ F : Type*} [Fintype ρ] [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace E]
  [CompleteSpace F]

/-- **Convexity of the pressure of several replicas** (Talagrand, Lemma 4.5.1 and (4.145)). For
continuous linear maps `π r : E → F` and rows `row i X ∈ F` that preserve convex combinations of
`X`, the function `X ↦ log ∫ exp (∑ i, ∑ r, log cosh (β ⟪row i X, π r z⟫ + h i) + V₀ z) dν` is
convex. It is the pressure in the rows `(π r)† (row i X)`. -/
theorem convexOn_log_integral_exp_sum_sum_log_cosh [AddCommGroup V] [Module ℝ V] [NeZero ν]
    (row : ι → V → F)
    (hrow : ∀ i X Y (p : ℝ), row i (p • X + (1 - p) • Y) = p • row i X + (1 - p) • row i Y)
    (π : ρ → E →L[ℝ] F) (β : ℝ) (h : ι → ℝ) (V₀ : E → ℝ)
    (hi : ∀ X, Integrable (fun z => Real.exp
      (∑ i, ∑ r, Real.log (Real.cosh (β * ⟪row i X, π r z⟫ + h i)) + V₀ z)) ν) :
    ConvexOn ℝ Set.univ fun X => Real.log (∫ z, Real.exp
      (∑ i, ∑ r, Real.log (Real.cosh (β * ⟪row i X, π r z⟫ + h i)) + V₀ z) ∂ν) := by
  simpa only [Fintype.sum_prod_type, ContinuousLinearMap.adjoint_inner_left] using
    convexOn_log_integral_exp_sum_log_cosh
      (fun (p : ι × ρ) X => ContinuousLinearMap.adjoint (π p.2) (row p.1 X))
      (fun p X Y a => by simp only [hrow, map_add, map_smul]) β (fun p => h p.1) V₀
      (by simpa only [Fintype.sum_prod_type, ContinuousLinearMap.adjoint_inner_left] using hi)

/-- **Lipschitz bound for the pressure of several replicas** (Talagrand, Lemma 4.5.1 and (4.145)).
If `ν` lives on `‖z‖ ≤ R` and the maps `π r` do not increase the norm, changing the rows changes
the pressure of `|ρ|` replicas by at most `|β| R |ρ| ∑ i, ‖row i X - row i Y‖`. -/
theorem abs_log_integral_exp_sum_sum_log_cosh_sub_le [NeZero ν] (row : ι → V → F)
    (π : ρ → E →L[ℝ] F) (hπ : ∀ r z, ‖π r z‖ ≤ ‖z‖) (β : ℝ) (h : ι → ℝ) (V₀ : E → ℝ) {R : ℝ}
    (hR : ∀ᵐ z ∂ν, ‖z‖ ≤ R) (hi : ∀ X, Integrable (fun z => Real.exp
      (∑ i, ∑ r, Real.log (Real.cosh (β * ⟪row i X, π r z⟫ + h i)) + V₀ z)) ν) (X Y : V) :
    |Real.log (∫ z, Real.exp
        (∑ i, ∑ r, Real.log (Real.cosh (β * ⟪row i X, π r z⟫ + h i)) + V₀ z) ∂ν) -
      Real.log (∫ z, Real.exp
        (∑ i, ∑ r, Real.log (Real.cosh (β * ⟪row i Y, π r z⟫ + h i)) + V₀ z) ∂ν)| ≤
      |β| * R * (Fintype.card ρ * ∑ i, ‖row i X - row i Y‖) := by
  have hR0 : 0 ≤ R := by
    obtain ⟨z, hz⟩ := hR.exists
    exact (norm_nonneg z).trans hz
  have hadj : ∀ r (x : F), ‖ContinuousLinearMap.adjoint (π r) x‖ ≤ ‖x‖ := fun r x => by
    refine ((ContinuousLinearMap.adjoint (π r)).le_opNorm x).trans ?_
    rw [LinearIsometryEquiv.norm_map]
    exact mul_le_of_le_one_left (norm_nonneg _)
      ((π r).opNorm_le_bound zero_le_one fun z => by simpa using hπ r z)
  have h1 := abs_log_integral_exp_sum_log_cosh_sub_le
    (fun (p : ι × ρ) X => ContinuousLinearMap.adjoint (π p.2) (row p.1 X)) β (fun p => h p.1) V₀ hR
    (by simpa only [Fintype.sum_prod_type, ContinuousLinearMap.adjoint_inner_left] using hi) X Y
  simp only [Fintype.sum_prod_type, ContinuousLinearMap.adjoint_inner_left, ← map_sub] at h1
  refine h1.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => (Finset.sum_le_sum fun r _ => hadj r _).trans_eq (by simp)

end Replicas

/-- **Splitting off `log 2`**: for a probability measure and `f` with `log cosh ∘ f` integrable,
`∫ log (2 cosh (f a)) = log 2 + ∫ log cosh (f a)`. -/
theorem integral_log_two_mul_cosh {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {f : α → ℝ}
    (hf : Integrable (fun a => Real.log (Real.cosh (f a))) μ) :
    ∫ a, Real.log (2 * Real.cosh (f a)) ∂μ =
      Real.log 2 + ∫ a, Real.log (Real.cosh (f a)) ∂μ := by
  simp_rw [Real.log_two_mul_cosh]
  rw [integral_add (integrable_const _) hf, integral_const, probReal_univ, one_smul]

end MeasureTheory
