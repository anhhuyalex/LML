/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Probability.Moments.Variance
import LeanMachineLearning.ForMathlib.Algebra.Order.Clamp
import LeanMachineLearning.ForMathlib.MeasureTheory.ConditionalExpectation.EfronStein
import LeanMachineLearning.ForMathlib.Probability.Moments.EVarianceLowerSemicontinuity
import TauCeti.Probability.Concentration.EfronStein

/-!
# Comparison of the variance of a function with that of a sum

Let `f` be a function of independent variables whose change in the coordinate `i` is at most the
change of a function `h i` of this coordinate alone. By the Efron–Stein inequality, `f` has at most
the variance of `∑ i, h i (x i)`. For independent signs this gives the bound
`∑ i, (c i)² pᵢ (1 - pᵢ)`, if the change of the coordinate `i` changes `f` by at most `c i`.

## Main results

* `ProbabilityTheory.evariance_pi_le_sum_evariance_of_abs_update_sub_le` and
  `ProbabilityTheory.variance_pi_le_sum_variance_of_abs_update_sub_le`: the bound by the sum of the
  variances.
* `ProbabilityTheory.evariance_pi_le_evariance_sum`: the comparison with a sum.
* `ProbabilityTheory.variance_pi_bool_le`: independent signs.

## References

* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities*, Oxford University Press
  (2013), Exercises 3.2 and 3.5.
-/

public section

open Function MeasureTheory
open scoped NNReal

namespace ProbabilityTheory

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

section General

variable {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)] (μ : ∀ i, Measure (Ω i))
  [∀ i, IsProbabilityMeasure (μ i)]

/-- **The variance is at most that of a dominating sum.** If the change of `f` in the coordinate `i`
is at most the change of `h i`, then `Var f ≤ ∑ i, Var (h i)`. Both sides may be infinite. -/
theorem evariance_pi_le_sum_evariance_of_abs_update_sub_le {f : (∀ i, Ω i) → ℝ}
    (hf : Measurable f) {h : ∀ i, Ω i → ℝ} (hh : ∀ i, AEMeasurable (h i) (μ i))
    (hfh : ∀ i x a b, |f (update x i a) - f (update x i b)| ≤ |h i a - h i b|) :
    evariance f (Measure.pi μ) ≤ ∑ i, evariance (h i) (μ i) := by
  refine evariance_le_of_forall_truncation_le hf.aemeasurable fun n ↦ ?_
  have hg : Measurable fun x ↦ max (-(n : ℝ)) (min n (f x)) := by fun_prop
  refine (TauCeti.Probability.efronStein μ hg (MemLp.of_bound hg.aestronglyMeasurable n
    (ae_of_all _ fun x ↦ abs_max_neg_min_left_le n.cast_nonneg _))).trans
    (Finset.sum_le_sum fun i _ ↦ ?_)
  refine (lintegral_mono fun x ↦ ?_).trans_eq
    (by simp : ∫⁻ _, evariance (h i) (μ i) ∂Measure.pi μ = _)
  have h1 := evariance_le_mul_evariance_of_abs_sub_le (μ := μ i) (K := 1)
    (f := fun y ↦ max (-(n : ℝ)) (min n (f (update x i y))))
    (hg.comp (measurable_update x)).aemeasurable (hh i) fun a b ↦ by
      have := hfh i x a b
      rw [NNReal.coe_one, one_mul]
      grind
  simpa using h1

/-- The bound `ProbabilityTheory.evariance_pi_le_sum_evariance_of_abs_update_sub_le` as a comparison
of `f` with the function `∑ i, h i (x i)` of the same independent variables (Boucheron, Lugosi and
Massart, Exercise 3.5). -/
theorem evariance_pi_le_evariance_sum {f : (∀ i, Ω i) → ℝ}
    (hf : Measurable f) {h : ∀ i, Ω i → ℝ} (hh : ∀ i, MemLp (h i) 2 (μ i))
    (hfh : ∀ i x a b, |f (update x i a) - f (update x i b)| ≤ |h i a - h i b|) :
    evariance f (Measure.pi μ) ≤ evariance (fun x ↦ ∑ i, h i (x i)) (Measure.pi μ) := by
  refine (evariance_pi_le_sum_evariance_of_abs_update_sub_le μ hf
    (fun i ↦ (hh i).aestronglyMeasurable.aemeasurable) hfh).trans_eq ?_
  have h1 : MemLp (fun x ↦ ∑ i, h i (x i)) 2 (Measure.pi μ) :=
    memLp_finsetSum _ fun i _ ↦ (hh i).comp_measurePreserving (measurePreserving_eval μ i)
  have h2 := variance_sum_pi hh
  rw [← h1.ofReal_variance_eq]
  have h3 : (∑ i, fun ω : ∀ i, Ω i ↦ h i (ω i)) = fun x ↦ ∑ i, h i (x i) := by
    ext
    simp
  rw [h3] at h2
  rw [h2, ENNReal.ofReal_sum_of_nonneg fun i _ ↦ variance_nonneg _ _]
  exact Finset.sum_congr rfl fun i _ ↦ (hh i).ofReal_variance_eq.symm

/-- The bound `ProbabilityTheory.evariance_pi_le_sum_evariance_of_abs_update_sub_le` for square
integrable `h i`, in real form. -/
theorem variance_pi_le_sum_variance_of_abs_update_sub_le {f : (∀ i, Ω i) → ℝ} (hf : Measurable f)
    {h : ∀ i, Ω i → ℝ} (hh : ∀ i, MemLp (h i) 2 (μ i))
    (hfh : ∀ i x a b, |f (update x i a) - f (update x i b)| ≤ |h i a - h i b|) :
    Var[f; Measure.pi μ] ≤ ∑ i, Var[h i; μ i] := by
  have hfin (i : ι) := (hh i).evariance_lt_top.ne
  refine (ENNReal.toReal_mono (ENNReal.sum_ne_top.2 fun i _ ↦ hfin i)
    (evariance_pi_le_sum_evariance_of_abs_update_sub_le μ hf
      (fun i ↦ (hh i).aestronglyMeasurable.aemeasurable) hfh)).trans_eq ?_
  exact ENNReal.toReal_sum fun i _ ↦ hfin i

end General

/-- **The variance of a function of independent signs** (Boucheron, Lugosi and Massart,
Exercise 3.2): if the change of the coordinate `i` changes `f` by at most `c i`, then
`Var f ≤ ∑ i, (c i)² pᵢ (1 - pᵢ)`, where `pᵢ` is the probability of `true`. -/
theorem variance_pi_bool_le (ν : ι → Measure Bool) [∀ i, IsProbabilityMeasure (ν i)]
    {f : (ι → Bool) → ℝ} {c : ι → ℝ}
    (hc : ∀ i x, |f (update x i true) - f (update x i false)| ≤ c i) :
    Var[f; Measure.pi ν] ≤ ∑ i, c i ^ 2 * ((ν i).real {true} * (1 - (ν i).real {true})) := by
  have hfin (i : ι) (g : Bool → ℝ) : MemLp g 2 (ν i) :=
    .of_bound (measurable_of_finite g).aestronglyMeasurable (|g true| + |g false|)
      (ae_of_all _ fun b ↦ by cases b <;> simp)
  refine (variance_pi_le_sum_variance_of_abs_update_sub_le ν (measurable_of_finite f)
    (h := fun i b ↦ if b then c i else 0) (fun i ↦ hfin i _) fun i x a b ↦ ?_).trans_eq
    (Finset.sum_congr rfl fun i _ ↦ ?_)
  · have h0 := (hc i x).trans (le_abs_self _)
    cases a <;> cases b
    · simp
    · simpa [abs_sub_comm (f (update x i false))] using h0
    · simpa using h0
    · simp
  · rw [variance_eq_sub (hfin i _), integral_fintype .of_finite, integral_fintype .of_finite]
    simp
    ring

end ProbabilityTheory
