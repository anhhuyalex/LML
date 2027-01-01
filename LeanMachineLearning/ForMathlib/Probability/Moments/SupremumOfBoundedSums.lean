/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Moments.Basic
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.IntegrableISup
import LeanMachineLearning.ForMathlib.Order.ConditionallyCompleteLattice.RealSupBounds
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Moments.IntegrableExpMul
import Mathlib.Probability.Moments.SubGaussian
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Integrability of a supremum of sums of independent terms

Let `Z` be the supremum over a countable set of parameters `t` of the sums `∑ i, f t i (x i)`, where
the `x i` are independent and the functions `f t i` are at most `b i`. Then the exponential moments
of `Z` are finite for nonnegative exponents, and for all exponents if the functions are bounded in
absolute value. If one of the functions is integrable, then so is `Z`.

## Main results

* `ProbabilityTheory.integrable_exp_mul_iSup_sum`,
  `ProbabilityTheory.integrable_exp_mul_iSup_sum_of_abs_le`: exponential moments.
* `ProbabilityTheory.integrable_iSup_sum_mul_exp`: integrability of `Z exp (s Z)` for `s > 0`.
* `ProbabilityTheory.integrable_and_integral_iSup_sum_nonneg`: integrability and the sign of the
  mean.
-/

public section

open MeasureTheory Set Real

namespace ProbabilityTheory

variable {ι T : Type*} [Fintype ι] [Countable T] [Nonempty T] {β : ι → Type*}
  [∀ i, MeasurableSpace (β i)] {P : ∀ i, Measure (β i)} [∀ i, IsProbabilityMeasure (P i)]
  {f : T → ∀ i, β i → ℝ} {b : ι → ℝ}

/-- If the functions are bounded above, then `exp (r Z)` is integrable for `r ≥ 0`, for the supremum
`Z` of the sums over a set `u` of coordinates. -/
theorem integrable_exp_mul_iSup_sum (hfm : ∀ t i, Measurable (f t i))
    (hle : ∀ i, ∀ᵐ x ∂P i, ∀ t, f t i x ≤ b i) (u : Finset ι) {r : ℝ} (hr : 0 ≤ r) :
    Integrable (fun x : ∀ i, β i ↦ exp (r * ⨆ t, ∑ j ∈ u, f t j (x j))) (Measure.pi P) := by
  have hm : Measurable fun x : ∀ i, β i ↦ ⨆ t, ∑ j ∈ u, f t j (x j) :=
    .iSup fun t ↦ by have := hfm t; fun_prop
  exact integrable_exp_mul_of_le r (∑ j ∈ u, b j) hr hm.aemeasurable
    ((Measure.ae_pi_of_ae hle).mono fun x hx ↦
      ciSup_le fun t ↦ Finset.sum_le_sum fun j _ ↦ hx j t)

/-- If the absolute values of the functions are bounded, then `exp (r Z)` is integrable for every
`r`, for the supremum `Z` of the sums over a set `u` of coordinates. -/
theorem integrable_exp_mul_iSup_sum_of_abs_le (hfm : ∀ t i, Measurable (f t i))
    (hle : ∀ i, ∀ᵐ x ∂P i, ∀ t, |f t i x| ≤ b i) (u : Finset ι) (r : ℝ) :
    Integrable (fun x : ∀ i, β i ↦ exp (r * ⨆ t, ∑ j ∈ u, f t j (x j))) (Measure.pi P) := by
  have hm : Measurable fun x : ∀ i, β i ↦ ⨆ t, ∑ j ∈ u, f t j (x j) :=
    .iSup fun t ↦ by have := hfm t; fun_prop
  refine integrable_exp_mul_of_mem_Icc (a := -∑ j ∈ u, b j) (b := ∑ j ∈ u, b j) hm.aemeasurable
    ((Measure.ae_pi_of_ae hle).mono fun x hx ↦ abs_le.1 (abs_iSup_le fun t ↦ ?_))
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ hx j t)

/-- If the functions are bounded above, then `Z exp (s Z)` is integrable for `s > 0`, for the
supremum `Z` of the sums. The functions need not be integrable. -/
theorem integrable_iSup_sum_mul_exp (hfm : ∀ t i, Measurable (f t i))
    (hle : ∀ i, ∀ᵐ x ∂P i, ∀ t, f t i x ≤ b i) {s : ℝ} (hs : 0 < s) :
    Integrable (fun x : ∀ i, β i ↦ (⨆ t, ∑ j, f t j (x j)) *
      exp (s * ⨆ t, ∑ j, f t j (x j))) (Measure.pi P) := by
  have hI : Ioi (0 : ℝ) ⊆ integrableExpSet (fun x : ∀ i, β i ↦ ⨆ t, ∑ j, f t j (x j))
      (Measure.pi P) := fun r hr ↦ integrable_exp_mul_iSup_sum hfm hle _ (le_of_lt hr)
  simpa using integrable_pow_mul_exp_of_mem_interior_integrableExpSet
    (interior_maximal hI isOpen_Ioi hs) 1

/-- If the functions are bounded above and have nonnegative means, then the supremum of the sums is
integrable and has a nonnegative mean. -/
theorem integrable_and_integral_iSup_sum_nonneg (hfm : ∀ t i, Measurable (f t i))
    (hle : ∀ i, ∀ᵐ x ∂P i, ∀ t, f t i x ≤ b i) (hmean : ∀ t i, 0 ≤ ∫ x, f t i x ∂P i)
    (hI : ∀ t i, Integrable (f t i) (P i)) :
    Integrable (fun x : ∀ i, β i ↦ ⨆ t, ∑ j, f t j (x j)) (Measure.pi P) ∧
      0 ≤ ∫ x, ⨆ t, ∑ j, f t j (x j) ∂Measure.pi P := by
  obtain ⟨t⟩ := ‹Nonempty T›
  have h1 (i : ι) : Integrable (fun x : ∀ i, β i ↦ f t i (x i)) (Measure.pi P) :=
    integrable_comp_eval (hI t i)
  have h0 := integrable_finsetSum Finset.univ fun i _ ↦ h1 i
  have hC : ∀ᵐ x ∂Measure.pi P, ∀ t, ∑ j, f t j (x j) ≤ ∑ j, b j :=
    (Measure.ae_pi_of_ae hle).mono fun x hx t ↦ Finset.sum_le_sum fun j _ ↦ hx j t
  have hZ := integrable_iSup_of_le (μ := Measure.pi P) (f := fun t x ↦ ∑ j, f t j (x j))
    (fun t ↦ Measurable.aemeasurable (by have := hfm t; fun_prop)) h0 (integrable_const _) hC
  refine ⟨hZ, le_trans ?_ (integral_mono_ae h0 hZ (hC.mono fun x hx ↦
    le_ciSup (f := fun t ↦ ∑ j, f t j (x j)) ⟨_, forall_mem_range.2 hx⟩ t))⟩
  rw [integral_finsetSum _ fun i _ ↦ h1 i]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  rw [integral_comp_eval (hfm t i).aestronglyMeasurable]
  exact hmean t i

end ProbabilityTheory
