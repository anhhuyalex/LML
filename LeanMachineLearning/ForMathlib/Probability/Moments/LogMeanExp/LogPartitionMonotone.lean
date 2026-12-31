/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.LogIntegral.LogIntegralExp
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Pi.ConvexPartialMean
import LeanMachineLearning.ForMathlib.Probability.Moments.LogMeanExp.LogPartitionUniversality
import TauCeti.MeasureTheory.Constructions.Pi
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Centred interactions increase the mean log-partition function

Let `x k` be independent random vectors with the mean zero, and let `a k` be bounded functions on a
finite measure space. The mean of `log ∫ exp (∑ₖ ⟪x k, a k⟫) dη` does not decrease if more terms are
added to the sum. The law of the `x k` is arbitrary: the logarithm is a convex function of `x`, so
this is Jensen's inequality in the new coordinates.

For spin glasses this gives the superadditivity of the pressure in the volume.

## Main results

* `ProbabilityTheory.convexOn_log_integral_exp_sum_inner`: the log-partition function is convex.
* `ProbabilityTheory.integral_log_integral_exp_sum_inner_comp_embedding_le`: the monotonicity.

## References

* [P. Contucci, S. Graffi, *Monotonicity and thermodynamic limit for short range disordered models*,
  J. Stat. Phys. 115, 2004], Theorem 2, for Gaussian variables with values in `ℝ`. The proof there
  uses an interpolation and Gaussian integration by parts.
-/

public section

open MeasureTheory
open scoped RealInnerProductSpace

namespace ProbabilityTheory

variable {ι κ α : Type*} [Fintype ι] [Fintype κ] [MeasurableSpace α] {η : Measure α}
  [IsFiniteMeasure η] {F : κ → Type*} [∀ k, NormedAddCommGroup (F k)]
  [∀ k, InnerProductSpace ℝ (F k)] {a : ∀ k, α → F k} {A : κ → ℝ}

/-- The log-partition function `x ↦ log ∫ exp (∑ₖ ⟪x k, a k⟫) dη` is convex. -/
theorem convexOn_log_integral_exp_sum_inner [NeZero η] (ha : ∀ k, AEStronglyMeasurable (a k) η)
    (hA : ∀ k, ∀ᵐ σ ∂η, ‖a k σ‖ ≤ A k) : ConvexOn ℝ Set.univ fun x : ∀ k, F k =>
      Real.log (∫ σ, Real.exp (∑ k, ⟪x k, a k σ⟫) ∂η) := by
  refine convexOn_log_integral_exp convex_univ (fun σ => ⟨convex_univ, fun x _ y _ s t _ _ _ => ?_⟩)
    fun x _ => integrable_exp_sum_inner_of_ae_norm_le ha hA x
  simp [inner_add_left, real_inner_smul_left, Finset.sum_add_distrib, Finset.mul_sum]

/-- **More centred interactions increase the mean log-partition function.** Let the vectors `x k`
be independent and integrable with the mean zero, and let `‖a k‖ ≤ A k` almost everywhere. If only
the terms with the indices `φ i` are kept, for an embedding `φ`, then the mean of
`log ∫ exp (∑ₖ ⟪x k, a k⟫) dη` does not increase. -/
theorem integral_log_integral_exp_sum_inner_comp_embedding_le [∀ k, MeasurableSpace (F k)]
    [∀ k, BorelSpace (F k)] [∀ k, SecondCountableTopology (F k)] [∀ k, CompleteSpace (F k)]
    (ha : ∀ k, AEStronglyMeasurable (a k) η) (hA : ∀ k, ∀ᵐ σ ∂η, ‖a k σ‖ ≤ A k)
    {μ : ∀ k, Measure (F k)} [∀ k, IsProbabilityMeasure (μ k)]
    (hμ : ∀ k, Integrable (fun x => x) (μ k)) (h0 : ∀ k, ∫ x, x ∂μ k = 0) (φ : ι ↪ κ) :
    ∫ x, Real.log (∫ σ, Real.exp (∑ i, ⟪x i, a (φ i) σ⟫) ∂η) ∂Measure.pi (fun i => μ (φ i)) ≤
      ∫ x, Real.log (∫ σ, Real.exp (∑ k, ⟪x k, a k σ⟫) ∂η) ∂Measure.pi μ := by
  classical
  rcases eq_or_ne η 0 with rfl | hη
  · simp
  have : NeZero η := ⟨hη⟩
  have hmp := TauCeti.measurePreserving_pi_comp_embedding μ φ
  have hi := integrable_log_integral_exp_sum_inner (η := η) (fun i => ha (φ i)) (fun i => hA (φ i))
    (μ := fun i => μ (φ i)) fun i => (hμ (φ i)).norm
  have hsum (x : ∀ k, F k) (σ : α) :
      ∑ k, ⟪(Set.range φ).piecewise x (fun _ => 0) k, a k σ⟫ = ∑ i, ⟪x (φ i), a (φ i) σ⟫ := by
    refine (Finset.sum_of_injOn φ φ.injective.injOn (fun _ _ => Finset.mem_univ _)
      (fun k _ hk => ?_) fun i _ => ?_).symm
    · rw [Set.piecewise_eq_of_notMem _ _ _ (by simpa using hk), inner_zero_left]
    · rw [Set.piecewise_eq_of_mem _ _ _ (Set.mem_range_self i)]
  have key := (convexOn_log_integral_exp_sum_inner ha hA).integral_pi_piecewise_le
    (continuous_log_integral_exp_sum_inner ha hA) hμ
    (integrable_log_integral_exp_sum_inner ha hA fun k => (hμ k).norm) (Set.range φ)
  simp only [h0, hsum] at key
  refine le_trans (le_of_eq ?_) (key (hmp.integrable_comp_of_integrable hi))
  rw [← hmp.map_eq]
  exact integral_map hmp.aemeasurable (by rw [hmp.map_eq]; exact hi.aestronglyMeasurable)

end ProbabilityTheory
