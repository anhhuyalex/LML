/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# The integral of a function with two values

Let `f` be equal to `x` on `A` and to `y` outside `A`. Then `∫ f = μ A • x + μ Aᶜ • y`. For an
indicator, the integral of `g ∘ A.indicator (fun _ => t)` is `μ Aᶜ • g 0 + μ A • g t`. The integral
of `g` against the indicator of one point `i` is `μ {i} • g i`. An indicator
function and its difference from the probability of the set are bounded by `1`.
-/

public section

/-- The indicator function of a set is bounded by `1`. -/
theorem Set.abs_indicator_one_le_one {X R : Type*} [Ring R] [LinearOrder R] [IsStrictOrderedRing R]
    (A : Set X) (x : X) : |A.indicator (1 : X → R) x| ≤ 1 := by
  by_cases hx : x ∈ A <;> simp [hx]

namespace MeasureTheory

/-- An indicator function differs from the probability of the set by at most `1`. -/
theorem abs_indicator_one_sub_measureReal_le_one {X : Type*} {mX : MeasurableSpace X}
    (μ : Measure X) [IsZeroOrProbabilityMeasure μ] (A : Set X) (x : X) :
    |A.indicator (1 : X → ℝ) x - μ.real A| ≤ 1 :=
  abs_sub_le_of_nonneg_of_le (Set.indicator_nonneg (fun _ _ => zero_le_one) x)
    (Set.indicator_le_self' (fun _ _ => zero_le_one) x) measureReal_nonneg measureReal_le_one

variable {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] {μ : Measure X} [IsFiniteMeasure μ] {A : Set X}

/-- The integral of a function with two values. -/
theorem integral_piecewise_const [∀ x, Decidable (x ∈ A)] (hA : MeasurableSet A) (x y : E) :
    ∫ ω, A.piecewise (fun _ => x) (fun _ => y) ω ∂μ = μ.real A • x + μ.real Aᶜ • y := by
  rw [integral_piecewise hA (integrable_const x).integrableOn (integrable_const y).integrableOn,
    setIntegral_const, setIntegral_const]

/-- The integral of a function of an indicator with a constant value. -/
theorem integral_comp_indicator_const {Y : Type*} [Zero Y] (hA : MeasurableSet A) (g : Y → E)
    (t : Y) : ∫ x, g (A.indicator (fun _ => t) x) ∂μ = μ.real Aᶜ • g 0 + μ.real A • g t := by
  classical
  rw [add_comm, ← integral_piecewise_const hA]
  refine integral_congr_ae (.of_forall fun x => ?_)
  by_cases hx : x ∈ A <;> simp [hx]

omit [IsFiniteMeasure μ] in
variable (μ) in
/-- The integral of a function against the indicator of one point. -/
theorem integral_indicator_singleton_smul [MeasurableSingletonClass X] (i : X) (g : X → E) :
    ∫ x, ({i} : Set X).indicator (1 : X → ℝ) x • g x ∂μ = μ.real {i} • g i := by
  simp only [← Set.indicator_smul_left, Pi.one_apply, one_smul]
  rw [integral_indicator (measurableSet_singleton i), integral_singleton]

omit [IsFiniteMeasure μ] in
variable (μ) in
/-- The integral of a real function against the indicator of one point. -/
theorem integral_indicator_singleton_mul [MeasurableSingletonClass X] (i : X) (g : X → ℝ) :
    ∫ x, ({i} : Set X).indicator (1 : X → ℝ) x * g x ∂μ = μ.real {i} * g i :=
  integral_indicator_singleton_smul μ i g

end MeasureTheory
