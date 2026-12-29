/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.MagnetizationEntropy
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.MonotonePathWeights
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.TwoValuePath
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.FieldFunctionalVariation
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.MagnetizationFieldFunctional
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.MonotonePath
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.PartitionInvariantVariation
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.StepPathRefinement

/-!
# The conjugate and a lower bound of the first variation

The conjugate `S(q) = sup_h (L h + ½ ∫₀¹ h q)` of a concave functional `L` of step paths is a
supremum over nondecreasing paths `h`. Suppose that every coefficient of the first variation of `L`
is at least `c`. At the points with `q < c` it is then best to take `h = 0`. So `S` has the same
value at `q` and at `max q c`.

For Ising spins with the magnetization `m` the coefficients are second moments of a variable with
the mean `m`, so they are at least `m²`. This agrees with the meaning of `q`: two configurations
with the overlap `m` with a third one, which are independent otherwise, have the overlap `m²`.

## Main results

* `SpinGlasses.IsStepPathVariation.stepPathConjugate_max_eq`: the general statement.
* `SpinGlasses.stepPathConjugate_magnetizationFieldFunctional_max_sq`: the case of Ising spins with
  a given magnetization.
-/

@[expose] public section

open MeasureTheory Set

namespace SpinGlasses

variable {L : ℕ → (ℕ → ℝ) → (ℕ → ℝ) → ℝ} {ρ : ℕ → (ℕ → ℝ) → (ℕ → ℝ) → ℕ → ℝ} {k : ℕ}
  {ζ h : ℕ → ℝ} {m c T : ℝ} {q : ℝ → ℝ}

/-- **A step path that is replaced by zero to the left of a point** `x` is a step path. -/
theorem IsStepPath.exists_eq_ite_le (hh : IsStepPath k ζ h) (x : ℝ) :
    ∃ (K : ℕ) (ξ g : ℕ → ℝ), IsStepPath K ξ g ∧
      ∀ u ∈ Ico (0 : ℝ) 1, stepPath K ξ g u = if x ≤ u then stepPath k ζ h u else 0 := by
  rcases le_or_gt x 0 with h0 | h0
  · exact ⟨k, ζ, h, hh, fun u hu => by rw [ite_eq_left (h0.trans hu.1)]⟩
  rcases le_or_gt 1 x with h1 | h1
  · exact ⟨1, _, _, isStepPath_zero, fun u hu => by
      rw [ite_eq_right (not_le.2 (hu.2.trans_le h1)), stepPath_const_zero]⟩
  obtain ⟨K, ξ, a, b, ha, hb, -, -, he, he'⟩ := exists_common_refinement hh
    (isStepPath_twoValues_weight ⟨h0, h1⟩ le_rfl zero_le_one)
  refine ⟨K, ξ, _, ha.mul hb, fun u hu => ?_⟩
  obtain ⟨i, hi, hui⟩ := ha.exists_mem_Ico hu
  have h1 := (ha.stepPath_of_mem_Ico hi hui).symm.trans (he u hu)
  have h2 := (hb.stepPath_of_mem_Ico hi hui).symm.trans
    ((he' u hu).trans (stepPath_twoValues_weight _ _ _ hu.1))
  simp only [(ha.mul hb).stepPath_of_mem_Ico hi hui, h1, h2, mul_ite, mul_one, mul_zero]

/-- **The conjugate does not see the values of a path below a lower bound of the first variation.**
If all coefficients of the first variation of `L` are at least `c`, then the conjugate has the same
value at `q` and at `max q c`. -/
theorem IsStepPathVariation.stepPathConjugate_max_eq (H : IsStepPathVariation L ρ)
    (hc : ∀ {k : ℕ} {ζ h : ℕ → ℝ}, IsStepPath k ζ h → ∀ p < k, c ≤ ρ k ζ h (p + 1))
    (hq : IsMonotonePath T q) :
    stepPathConjugate L (fun u => max (q u) c) = stepPathConjugate L q := by
  have hqi := hq.intervalIntegrable
  have hqc : IntervalIntegrable (fun u => max (q u) c) volume 0 1 :=
    ⟨hqi.1.sup (integrable_const c), hqi.2.sup (integrable_const c)⟩
  refine le_antisymm (iSup₂_le fun k ζ => iSup₂_le fun h hh => ?_)
    (stepPathConjugate_mono L hqi hqc fun u _ => le_max_left _ _)
  obtain ⟨K, ξ, g, hg, hgu⟩ := hh.exists_eq_ite_le
    ((volume.restrict (Ioo 0 1)).map q |>.real (Iic c))
  refine le_trans (EReal.coe_le_coe_iff.2 ?_) (le_stepPathConjugate L q hg)
  have h1 := H.le_sub_integral hg hh
  have h2 : ∫ u in (0 : ℝ)..1, (stepPath k ζ h u * max (q u) c - stepPath K ξ g u * q u) ≤
      ∫ u in (0 : ℝ)..1, (stepPath k ζ h u - stepPath K ξ g u) * stepPathVariation ρ K ξ g u := by
    have hi := (H.intervalIntegrable_mul hg hh).sub (H.intervalIntegrable_mul hg hg)
    simp only [← sub_mul] at hi
    refine intervalIntegral.integral_mono_ae_restrict zero_le_one
      ((hh.intervalIntegrable_mul hqc).sub (hg.intervalIntegrable_mul hqi)) hi ?_
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
    filter_upwards [hq.ae_measureReal_Iic_le_iff c, ae_restrict_mem measurableSet_Ioo] with u hxu hu
    have hu' : u ∈ Ico (0 : ℝ) 1 := ⟨hu.1.le, hu.2⟩
    by_cases hcu : c < q u
    · simp [hgu u hu', hxu.2 hcu, max_eq_left hcu.le]
    · obtain ⟨i, hi, hui⟩ := hg.exists_mem_Ico hu'
      simp only [hgu u hu', hxu.not.2 hcu, ite_false, max_eq_right (not_lt.1 hcu), zero_mul,
        sub_zero, H.stepPathVariation_of_mem_Ico hg hi hui]
      exact mul_le_mul_of_nonneg_left (hc hg i hi) (hh.stepPath_nonneg u)
  rw [intervalIntegral.integral_sub (hh.intervalIntegrable_mul hqc)
    (hg.intervalIntegrable_mul hqi)] at h2
  linarith

/-- **The second moments of the first variation at the magnetization `m` are at least `m²`,** the
square of the first moment. -/
theorem sq_le_fieldDerivSecondMomentWithField_magnetizationField (hm : m ∈ Ioo (-1) 1) {p : ℕ}
    (hp : p ≤ k) :
    m ^ 2 ≤ fieldDerivSecondMomentWithField (magnetizationField k ζ h m) k ζ h p := by
  induction p with
  | zero =>
    rw [fieldDerivSecondMomentWithField_def, parisiDerivSecondMoment_def, parisiRecursionMean_zero]
    simp only [Nat.sub_zero, zero_add, deriv_parisiRecursion_magnetizationField k ζ h hm, le_refl]
  | succ p ih =>
    obtain ⟨h1, h2, -⟩ := log_cosh_sub_const_derivative_bounds 0
    simp only [sub_zero] at h1 h2
    exact (ih (by omega)).trans (parisiDerivSecondMoment_le_succ h1 h2 (by omega) _ _ _)

/-- **Only the paths above `m²` matter at the magnetization `m`:** the conjugate has the same value
at `q` and at `max q m²`. -/
theorem stepPathConjugate_magnetizationFieldFunctional_max_sq (hm : m ∈ Ioo (-1) 1)
    (hq : IsMonotonePath T q) :
    stepPathConjugate (fun k ζ h => magnetizationFieldFunctional k ζ h m)
        (fun u => max (q u) (m ^ 2)) =
      stepPathConjugate (fun k ζ h => magnetizationFieldFunctional k ζ h m) q :=
  (isStepPathVariation_magnetizationFieldFunctional hm).stepPathConjugate_max_eq
    (fun _ _ hp => sq_le_fieldDerivSecondMomentWithField_magnetizationField hm hp) hq

end SpinGlasses
