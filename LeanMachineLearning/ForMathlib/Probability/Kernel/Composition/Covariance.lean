/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Moment.CauchySchwarz
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-!
# The covariance of two functions under the mean of a random measure

Let `κ a` be a random probability measure. The mean of `f g`, first over `κ a` and then over `a`,
differs from the product of the means of `f` and `g` by at most the product of the two standard
deviations. The two standard deviations enter separately. So the bound can be used if only the
product of the two second moments is small.

## Main results

* `ProbabilityTheory.abs_integral_integral_mul_sub_mul_le_sqrt_mul_sqrt`: the bound for a kernel.
* `ProbabilityTheory.abs_integral_integral_mul_sub_mul_le_of_finite`: the case of finite spaces,
  without conditions of measurability.
-/

public section

open MeasureTheory

namespace ProbabilityTheory

variable {A X : Type*} [MeasurableSpace A] [MeasurableSpace X] {Q : Measure A}
  [IsProbabilityMeasure Q]

/-- **Cauchy-Schwarz for a random probability measure.** With the means `p` of `f` and `r` of `g`,
the mean of `f g` differs from `p r` by at most `√(𝔼 ⟨(f - p)²⟩) √(𝔼 ⟨(g - r)²⟩)`. -/
theorem abs_integral_integral_mul_sub_mul_le_sqrt_mul_sqrt {κ : Kernel A X} [IsMarkovKernel κ]
    {f g : A → X → ℝ} (hf : MemLp f.uncurry 2 (Q ⊗ₘ κ)) (hg : MemLp g.uncurry 2 (Q ⊗ₘ κ)) {p r : ℝ}
    (hp : ∫ a, ∫ x, f a x ∂κ a ∂Q = p) (hr : ∫ a, ∫ x, g a x ∂κ a ∂Q = r) :
    |∫ a, ∫ x, f a x * g a x ∂κ a ∂Q - p * r| ≤
      √(∫ a, ∫ x, (f a x - p) ^ 2 ∂κ a ∂Q) * √(∫ a, ∫ x, (g a x - r) ^ 2 ∂κ a ∂Q) := by
  have hp' : ∫ y, f.uncurry y ∂(Q ⊗ₘ κ) = p :=
    (Measure.integral_compProd (hf.integrable one_le_two)).trans hp
  have hr' : ∫ y, g.uncurry y ∂(Q ⊗ₘ κ) = r :=
    (Measure.integral_compProd (hg.integrable one_le_two)).trans hr
  have hvar {u : A → X → ℝ} (hu : MemLp u.uncurry 2 (Q ⊗ₘ κ)) {q : ℝ}
      (hq : ∫ y, u.uncurry y ∂(Q ⊗ₘ κ) = q) :
      Var[u.uncurry; Q ⊗ₘ κ] = ∫ a, ∫ x, (u a x - q) ^ 2 ∂κ a ∂Q := by
    rw [variance_eq_integral hu.aestronglyMeasurable.aemeasurable, hq]
    exact Measure.integral_compProd (f := fun y => (u.uncurry y - q) ^ 2)
      (hu.sub (memLp_const q)).integrable_sq
  have hfg : ∫ y, (f.uncurry * g.uncurry) y ∂(Q ⊗ₘ κ) = ∫ a, ∫ x, f a x * g a x ∂κ a ∂Q :=
    Measure.integral_compProd (hf.integrable_mul hg)
  have h := abs_covariance_le_sqrt_variance_mul_sqrt_variance hf hg
  simpa only [covariance_eq_sub hf hg, hfg, hp', hr', hvar hf hp', hvar hg hr'] using h

/-- **Cauchy-Schwarz for a random probability measure, finite spaces.** This is
`abs_integral_integral_mul_sub_mul_le_sqrt_mul_sqrt` for a family of probability measures on a
finite space which is indexed by a finite space. -/
theorem abs_integral_integral_mul_sub_mul_le_of_finite [Finite A] [MeasurableSingletonClass A]
    [Finite X] [MeasurableSingletonClass X] {ν : A → Measure X} [∀ a, IsProbabilityMeasure (ν a)]
    (f g : A → X → ℝ) {p r : ℝ} (hp : ∫ a, ∫ x, f a x ∂ν a ∂Q = p)
    (hr : ∫ a, ∫ x, g a x ∂ν a ∂Q = r) :
    |∫ a, ∫ x, f a x * g a x ∂ν a ∂Q - p * r| ≤
      √(∫ a, ∫ x, (f a x - p) ^ 2 ∂ν a ∂Q) * √(∫ a, ∫ x, (g a x - r) ^ 2 ∂ν a ∂Q) := by
  let κ : Kernel A X := ⟨ν, .of_discrete⟩
  have : IsMarkovKernel κ := ⟨fun a => inferInstanceAs (IsProbabilityMeasure (ν a))⟩
  exact abs_integral_integral_mul_sub_mul_le_sqrt_mul_sqrt (κ := κ) .of_discrete .of_discrete hp hr

end ProbabilityTheory
