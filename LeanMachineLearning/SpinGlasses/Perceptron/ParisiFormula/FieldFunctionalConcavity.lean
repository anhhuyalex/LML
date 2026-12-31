/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.OrderedVariationConcavity
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.FieldSecondMomentOrder
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.Tanh
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.FieldFunctionalVariation

/-!
# Concavity of the field functional of the Ising perceptron

The field functional `ℓ` is concave on step paths with a common partition, along the linear
interpolation of the values of the paths. Let `ρ p` be the second moments of the derivatives. The
first variation of `ℓ` has the coefficients `ρ p`. They decrease if a later value of the path
increases, and they increase if all the values increase by the same number. So the general result
for functionals with these properties applies.

The paper uses the matrix of the second derivatives of `ℓ` instead. The proof here needs no second
derivatives, and it includes paths with equal values and with the value `0`.

## Main declarations

* `SpinGlasses.isOrderedStepPathVariation_isingFieldFunctional`: the properties of `ℓ`.
* `SpinGlasses.isingFieldFunctional_add_le_add_max_min`: `ℓ` is supermodular.
* `SpinGlasses.isingFieldFunctional_le_sub_sum`: the supporting inequality.
* `SpinGlasses.isingFieldFunctional_concave_segment`: concavity.

## References

* OpenAI, *The free energy of the Ising random perceptron*, 2026, Theorem 3.5.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology

namespace SpinGlasses

variable {k : ℕ} {ζ h h' P Q : ℕ → ℝ}

/-- The field functional as a continuous function of the values of the path. -/
theorem isingFieldFunctional_eq_parisiRecursion_sub (hh : IsStepPath k ζ h) :
    isingFieldFunctional k ζ h = parisiRecursion (fun x => Real.log (Real.cosh x)) k ζ
      (fun p => √(h (p + 1) - h p)) 0 - h k / 2 := by
  have hL := Real.lipschitzWith_log_cosh
  rw [isingFieldFunctional_def, stepPathRecursion_log_cosh_sub hh le_rfl, sub_eq_add_neg,
    ← parisiRecursion_add_const hL.continuous.measurable hL.isBigO_one_add_abs]
  simp only [sub_eq_add_neg]

/-- The field functional depends only on the values `h 0, …, h k`. -/
theorem isingFieldFunctional_congr (hh : IsStepPath k ζ h) (hh' : IsStepPath k ζ h')
    (heq : ∀ p ≤ k, h p = h' p) : isingFieldFunctional k ζ h = isingFieldFunctional k ζ h' := by
  rw [isingFieldFunctional_eq_parisiRecursion_sub hh, isingFieldFunctional_eq_parisiRecursion_sub
    hh', heq k le_rfl, parisiRecursion_congr _ (fun _ _ => rfl) fun p hp => by
      rw [heq p hp.le, heq (p + 1) hp]]

/-- **The second moments of a field path give the first variation of `ℓ`, and they are ordered.**
-/
theorem isOrderedStepPathVariation_isingFieldFunctional (k : ℕ) (ζ : ℕ → ℝ) (K : ℝ) :
    IsOrderedStepPathVariation k ζ K (isingFieldFunctional k ζ) (fieldDerivSecondMoment k ζ) where
  hasDerivWithinAt_segment hh hh' _ _ _ ha :=
    hasDerivWithinAt_isingFieldFunctional_segment hh hh' ha
  exists_bound := ⟨1, fun h _ _ p _ => by
    obtain ⟨h1, h2⟩ := fieldDerivSecondMoment_mem_Icc k ζ h (p + 1)
    rwa [abs_of_nonneg h1]⟩
  le_of_eq_off hh hh' _ _ _ hjk heq hle hp :=
    fieldDerivSecondMoment_le_of_eq_off hh hh' hjk heq hle hp
  le_of_add_const hh hh' _ _ ha heq _ hp := fieldDerivSecondMoment_le_of_add_const hh hh' ha heq hp

/-- The field functional is continuous in the values of the path. -/
theorem continuousOn_isingFieldFunctional (k : ℕ) (ζ : ℕ → ℝ) :
    ContinuousOn (isingFieldFunctional k ζ) {h | IsStepPath k ζ h} :=
  fun h hh => by
    have hk : ∀ᶠ g : ℕ → ℝ in 𝓝 h, g k < h k + 1 :=
      (continuous_apply k).tendsto h |>.eventually_lt_const (lt_add_one _)
    refine ((isOrderedStepPathVariation_isingFieldFunctional k ζ (h k + 1)).continuousOn h
      ⟨hh, (lt_add_one _).le⟩).mono_of_mem_nhdsWithin ?_
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hk] with g hg hgk
    exact ⟨hg, hgk.le⟩

/-- **The field functional is supermodular:** `ℓ P + ℓ Q ≤ ℓ (max P Q) + ℓ (min P Q)`, where the
maximum and the minimum of the two paths are taken at each value. -/
theorem isingFieldFunctional_add_le_add_max_min (hP : IsStepPath k ζ P) (hQ : IsStepPath k ζ Q) :
    isingFieldFunctional k ζ P + isingFieldFunctional k ζ Q ≤
      isingFieldFunctional k ζ (fun p => max (P p) (Q p)) +
        isingFieldFunctional k ζ fun p => min (P p) (Q p) :=
  (isOrderedStepPathVariation_isingFieldFunctional k ζ _).add_le_add_max_min hP hQ
    (le_max_left (P k) (Q k)) (le_max_right _ _)

/-- **The supporting inequality for the field functional** (Theorem 3.5, Eq. (3.12)): for two step
paths `h` and `h'` with the same partition,
`ℓ h' ≤ ℓ h - ½ ∑ p < k, (ζ (p + 1) - ζ p) (h' (p + 1) - h (p + 1)) ρ (p + 1)`, with the second
moments `ρ` of the path `h`. Equal values and the value `0` are allowed. -/
theorem isingFieldFunctional_le_sub_sum (hh : IsStepPath k ζ h) (hh' : IsStepPath k ζ h') :
    isingFieldFunctional k ζ h' ≤ isingFieldFunctional k ζ h -
      (∑ p ∈ Finset.range k, (ζ (p + 1) - ζ p) * (h' (p + 1) - h (p + 1)) *
        fieldDerivSecondMoment k ζ h (p + 1)) / 2 :=
  (isOrderedStepPathVariation_isingFieldFunctional k ζ (2 * max (h k) (h' k))).le_sub_sum hh hh'
    (by gcongr; exact le_max_left _ _) (by gcongr; exact le_max_right _ _)

/-- **The field functional is concave along the segment between two step paths** with the same
partition (Theorem 3.5). -/
theorem isingFieldFunctional_concave_segment (hh : IsStepPath k ζ h) (hh' : IsStepPath k ζ h')
    {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) :
    (1 - a) * isingFieldFunctional k ζ h + a * isingFieldFunctional k ζ h' ≤
      isingFieldFunctional k ζ fun p => h p + a * (h' p - h p) :=
  (isOrderedStepPathVariation_isingFieldFunctional k ζ (2 * max (h k) (h' k))).concave_segment
    hh hh' (by gcongr; exact le_max_left _ _) (by gcongr; exact le_max_right _ _) ha

end SpinGlasses
