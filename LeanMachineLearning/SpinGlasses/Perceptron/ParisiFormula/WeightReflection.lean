/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.SpinGlasses.Panchenko.ParisiFormula.RecursionWeightComparison
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.HardConstraintThreshold
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Units
import TauCeti.Probability.Distributions.Gaussian.Symmetry
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.FiniteFreeEnergy
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.WeightVariationalValue
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.WeightFreeEnergyLimit
import TauCeti.Probability.Distributions.Uniform.Finite.Basic

/-!
# Reflection of the weight of the Ising perceptron

Let `w` be a weight, and let `w'(y) = w(-y)`. The partition function for `w'` is equal to the one
for `w`, for every choice of the patterns, because the uniform law of the configurations does not
change under `σ ↦ -σ`. The variational value for `w'` is equal to the one for `w`, because the
Gaussian law is symmetric. In particular a constraint set `C` and its reflection `-C` have the same
number of solutions and the same variational value.

So the results for weights with `w = 1` on a half-line `[τ, ∞)` also hold if `w = 1` on a half-line
`(-∞, τ]`.

## Main results

* `SpinGlasses.perceptronWeightParisiValue_comp_neg`: the variational value.
* `SpinGlasses.integral_prod_comp_neg_patternField`: the partition function.
* `SpinGlasses.ncard_patternField_mem_neg`: the number of solutions.
* `SpinGlasses.tendsto_integral_abs_log_max_weight_sub_of_Iic`,
  `SpinGlasses.tendsto_integral_abs_log_ncard_sub_of_Iic`,
  `SpinGlasses.exists_threshold_patternField_mem_of_Iic`: the limits and the threshold if the
  weight or the set contains a half-line `(-∞, τ]`.

## References

* D. Fu, Y. Sohn, *Parisi formula for Ising and spherical perceptrons*, 2026,
  Theorems 1.7 and 1.8.
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped Matrix Pointwise

namespace SpinGlasses

variable {w : ℝ → ℝ} {C : Set ℝ} {N : ℕ} {M : ℕ → ℕ} {α τ κ : ℝ}

/-! ### The variational value -/

/-- **The value of a path does not change under a reflection of the weight.** -/
theorem stepPathWeightRecursion_comp_neg (w : ℝ → ℝ) (T : ℝ) (k : ℕ) (ζ q : ℕ → ℝ) :
    stepPathWeightRecursion (fun y => w (-y)) T k ζ q = stepPathWeightRecursion w T k ζ q := by
  have e (x : ℝ) : ∫ y, w (-(x + √(T - q k) * y)) ∂gaussianReal 0 1 =
      ∫ y, w (-x + √(T - q k) * y) ∂gaussianReal 0 1 := by
    rw [← integral_neg_eq_self _ (gaussianReal 0 1)]
    simp only [mul_neg, neg_add, neg_neg]
  simp only [stepPathWeightRecursion_def, e]
  rw [parisiRecursion_comp_neg fun x => Real.log (∫ y, w (x + √(T - q k) * y) ∂gaussianReal 0 1),
    neg_zero]

/-- **The variational value does not change under a reflection of the weight.** -/
theorem perceptronWeightParisiValue_comp_neg (w : ℝ → ℝ) (α : ℝ) :
    perceptronWeightParisiValue (fun y => w (-y)) α = perceptronWeightParisiValue w α := by
  simp only [perceptronWeightParisiValue_def, stepPathWeightRecursion_comp_neg]

/-- The variational value is the same for a constraint set and for its reflection. -/
theorem perceptronWeightParisiValue_indicator_neg (C : Set ℝ) (α : ℝ) :
    perceptronWeightParisiValue ((-C).indicator 1) α =
      perceptronWeightParisiValue (C.indicator 1) α :=
  perceptronWeightParisiValue_comp_neg (C.indicator 1) α

/-! ### The partition function -/

/-- The field changes its sign with the configuration. -/
theorem patternField_neg (σ : Fin N → ℤˣ) (x : Fin N → ℝ) :
    patternField[N, -σ, x] = -patternField[N, σ, x] := by
  simp [dotProduct, Finset.sum_neg_distrib]

/-- **The partition function does not change under a reflection of the weight,** for every choice of
the patterns. -/
theorem integral_prod_comp_neg_patternField {ι : Type*} [Fintype ι] (w : ℝ → ℝ)
    (x : ι → Fin N → ℝ) :
    ∫ σ, ∏ a, w (-patternField[N, σ, x a]) ∂uniformOn (univ : Set (Fin N → ℤˣ)) =
      ∫ σ, ∏ a, w patternField[N, σ, x a] ∂uniformOn (univ : Set (Fin N → ℤˣ)) := by
  simp only [TauCeti.Probability.integral_uniformOn_univ, ← patternField_neg]
  congr 1
  exact Equiv.sum_comp (Equiv.neg (Fin N → ℤˣ)) fun σ => ∏ a, w patternField[N, σ, x a]

/-- **A constraint set and its reflection have the same number of solutions,** for every choice of
the patterns. -/
theorem ncard_patternField_mem_neg {ι : Type*} (C : Set ℝ) (x : ι → Fin N → ℝ) :
    {σ : Fin N → ℤˣ | ∀ a, patternField[N, σ, x a] ∈ -C}.ncard =
      {σ : Fin N → ℤˣ | ∀ a, patternField[N, σ, x a] ∈ C}.ncard := by
  rw [← ncard_image_of_injective _ neg_injective, image_neg_eq_neg]
  refine congrArg ncard (Set.ext fun σ => ?_)
  simp only [Set.mem_neg, mem_ofPred_eq, patternField_neg, neg_neg]

/-- A solution exists for a constraint set if and only if one exists for its reflection. -/
theorem exists_patternField_mem_neg_iff {ι : Type*} (C : Set ℝ) (x : ι → Fin N → ℝ) :
    (∃ σ : Fin N → ℤˣ, ∀ a, patternField[N, σ, x a] ∈ -C) ↔
      ∃ σ : Fin N → ℤˣ, ∀ a, patternField[N, σ, x a] ∈ C :=
  (Equiv.neg (Fin N → ℤˣ)).exists_congr fun σ => by
    simp only [Equiv.neg_apply, patternField_neg, Set.mem_neg]

/-! ### Weights and sets with a half-line `(-∞, τ]` -/

/-- The reflection of a set that contains `(-∞, τ]` contains `[-τ, ∞)`. -/
private theorem Ici_neg_subset_neg (hCτ : Iic τ ⊆ C) : Ici (-τ) ⊆ -C := fun _ hy =>
  hCτ (neg_le.1 (mem_Ici.1 hy))

/-- **The free energy for a weight with zeros,** if the weight is `1` on a half-line `(-∞, τ]`. -/
theorem tendsto_integral_abs_log_max_weight_sub_of_Iic (hw : Measurable w)
    (hwτ : (Iic τ).indicator 1 ≤ w) (hw1 : w ≤ 1) (hκ0 : 0 ≤ κ) (hκ : κ < Real.log 2) (hα : 0 ≤ α)
    (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α)) :
    Tendsto (fun N : ℕ => ∫ x, |(N : ℝ)⁻¹ * Real.log (max (Real.exp (-(κ * N)))
        (∫ σ, ∏ a, w patternField[N, σ, x a] ∂uniformOn (univ : Set (Fin N → ℤˣ)))) -
      (max ((-κ : ℝ) : EReal) (perceptronWeightParisiValue w α)).toReal| ∂patternLaw[M N, N])
        atTop (𝓝 0) := by
  have h := tendsto_integral_abs_log_max_weight_sub (v := fun y => w (-y)) (τ := -τ)
    (hw.comp measurable_neg) (fun y => ?_) (fun y => hw1 _) hκ0 hκ hα hM
  · simpa only [integral_prod_comp_neg_patternField, perceptronWeightParisiValue_comp_neg] using h
  · refine le_trans (le_of_eq ?_) (hwτ (-y))
    simp only [indicator_apply, mem_Ici, mem_Iic, neg_le, Pi.one_apply]

/-- **The number of solutions,** if the constraint set contains a half-line `(-∞, τ]`. -/
theorem tendsto_integral_abs_log_ncard_sub_of_Iic (hC : MeasurableSet C) (hCτ : Iic τ ⊆ C)
    (hα : 0 ≤ α) (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α)) :
    Tendsto (fun N : ℕ => ∫ x, |(N : ℝ)⁻¹ * Real.log
        ({σ : Fin N → ℤˣ | ∀ a, patternField[N, σ, x a] ∈ C}.ncard : ℝ) -
      (max 0 ((Real.log 2 : ℝ) + perceptronWeightParisiValue (C.indicator 1) α)).toReal|
        ∂patternLaw[M N, N]) atTop (𝓝 0) := by
  simpa only [ncard_patternField_mem_neg, perceptronWeightParisiValue_indicator_neg] using
    tendsto_integral_abs_log_ncard_sub hC.neg (Ici_neg_subset_neg hCτ) hα hM

/-- **The threshold for the existence of solutions,** if the constraint set contains a half-line
`(-∞, τ]` and does not have full Gaussian measure. It is the density where `𝒫_C` crosses
`-log 2`. -/
theorem exists_threshold_patternField_mem_of_Iic (hC : MeasurableSet C) (hCτ : Iic τ ⊆ C)
    (h1 : (gaussianReal 0 1).real C ≠ 1) :
    ∃ αc ∈ Ioc 0 (Real.log 2 / -Real.log ((gaussianReal 0 1).real C)),
      ((∀ α ∈ Ico 0 αc,
          ((-Real.log 2 : ℝ) : EReal) < perceptronWeightParisiValue (C.indicator 1) α) ∧
        ∀ α, αc < α →
          perceptronWeightParisiValue (C.indicator 1) α < ((-Real.log 2 : ℝ) : EReal)) ∧
      (∀ α ∈ Ico 0 αc, ∀ M : ℕ → ℕ, Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α) →
        Tendsto (fun N : ℕ => patternLaw[M N, N].real
          {x | ∃ σ : Fin N → ℤˣ, ∀ a, patternField[N, σ, x a] ∈ C}) atTop (𝓝 1)) ∧
      ∀ α, αc < α → ∃ A > 0, ∀ N M : ℕ, α * N ≤ M → patternLaw[M, N].real
        {x | ∃ σ : Fin N → ℤˣ, ∀ b, patternField[N, σ, x b] ∈ C} ≤ A * Real.exp (-(N / A)) := by
  have e : (gaussianReal 0 1).real (-C) = (gaussianReal 0 1).real C := by
    rw [← integral_indicator_one hC.neg, ← integral_indicator_one hC]
    exact integral_neg_eq_self (C.indicator 1) _
  simpa only [exists_patternField_mem_neg_iff, perceptronWeightParisiValue_indicator_neg, e] using
    exists_threshold_patternField_mem hC.neg (Ici_neg_subset_neg hCτ) (by rwa [e])

end SpinGlasses
