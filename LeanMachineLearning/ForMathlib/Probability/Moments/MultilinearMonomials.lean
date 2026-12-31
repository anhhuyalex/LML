/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Probability.Moments.Variance
import LeanMachineLearning.ForMathlib.Probability.Independence.IntegralIndepFun
import TauCeti.Probability.Independence.Integration

/-!
# Products of independent variables over finite sets

Let `Y e` be independent random variables. A product `∏ e ∈ s, Y e` over a finite set is in `L^p` as
soon as its factors are (`ProbabilityTheory.iIndepFun.memLp_finsetProd` in Tau Ceti). If the `Y e`
are centred with unit variance, the products over different sets are orthonormal. The variance of a
linear combination of such products is therefore the sum of the squares of the coefficients,
although the products are not independent.

## Main results

* `ProbabilityTheory.iIndepFun.integral_finsetProd_mul_finsetProd`: the orthonormality.
* `ProbabilityTheory.iIndepFun.variance_sum_mul_finsetProd`: the variance of a linear combination.

## References

* R. van Handel, *Probability in High Dimension*, Problem 9.11.
-/

open MeasureTheory Finset

public section

namespace ProbabilityTheory

variable {Ω ι κ : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

section Orthonormal

variable {Y : ι → Ω → ℝ} (hY : iIndepFun Y P) (hm : ∀ e, AEMeasurable (Y e) P)
  (h1 : ∀ e, ∫ ω, Y e ω ∂P = 0) (h2 : ∀ e, ∫ ω, Y e ω ^ 2 ∂P = 1)

include hY hm h1 h2

/-- **Products of independent variables over finite sets are orthonormal** if the variables are
centred with unit variance. -/
theorem iIndepFun.integral_finsetProd_mul_finsetProd [DecidableEq ι] (s t : Finset ι) :
    ∫ ω, (∏ e ∈ s, Y e ω) * ∏ e ∈ t, Y e ω ∂P = if s = t then 1 else 0 := by
  have key : ∫ ω, (∏ e ∈ s, Y e ω) * ∏ e ∈ t, Y e ω ∂P =
      ∏ e ∈ s ∪ t, ∫ ω, (if e ∈ s then Y e ω else 1) * (if e ∈ t then Y e ω else 1) ∂P := by
    have hφ (e : ι) : Measurable fun x : ℝ ↦ (if e ∈ s then x else 1) * if e ∈ t then x else 1 := by
      split_ifs <;> fun_prop
    refine Eq.trans ?_ ((hY.comp _ hφ).integral_finsetProd (s ∪ t) fun e _ ↦
      (hφ e).comp_aemeasurable (hm e))
    refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
    simp only [Function.comp_apply, prod_mul_distrib, prod_ite_mem, union_inter_cancel_left,
      union_inter_cancel_right]
  rw [key]
  split_ifs with h
  · subst h
    exact prod_eq_one fun e he ↦ by simpa [union_self s ▸ he, ← sq] using h2 e
  · obtain ⟨e, he⟩ := symmDiff_nonempty.2 h
    rcases mem_symmDiff.1 he with ⟨hs, ht⟩ | ⟨ht, hs⟩
    · exact prod_eq_zero (mem_union_left _ hs) (by simp [hs, ht, h1])
    · exact prod_eq_zero (mem_union_right _ ht) (by simp [hs, ht, h1])

/-- **The variance of a linear combination of products** of independent centred variables with unit
variance over distinct finite sets is the sum of the squares of the coefficients. -/
theorem iIndepFun.variance_sum_mul_finsetProd [Fintype κ] {E : κ → Finset ι}
    (hE : Function.Injective E) (hE0 : ∀ k, (E k).Nonempty) (c : κ → ℝ) :
    Var[fun ω ↦ ∑ k, c k * ∏ e ∈ E k, Y e ω; P] = ∑ k, c k ^ 2 := by
  classical
  have := hY.isProbabilityMeasure
  have hL (e : ι) : MemLp (Y e) 2 P := (memLp_two_iff_integrable_sq
    (hm e).aestronglyMeasurable).2 (.of_integral_ne_zero (by simp [h2 e]))
  have h0 (k : κ) : ∫ ω, ∏ e ∈ E k, Y e ω ∂P = 0 := by
    simpa [(hE0 k).ne_empty] using hY.integral_finsetProd_mul_finsetProd hm h1 h2 (E k) ∅
  have hp (k : κ) : MemLp (fun ω ↦ ∏ e ∈ E k, Y e ω) 2 P :=
    hY.memLp_finsetProd (E k) fun e _ ↦ hL e
  rw [variance_fun_sum fun k ↦ (hp k).const_mul (c k)]
  refine sum_congr rfl fun k _ ↦ ?_
  simp only [covariance_const_mul_left, covariance_const_mul_right,
    covariance_eq_sub (hp _) (hp _), h0, Pi.mul_apply,
    hY.integral_finsetProd_mul_finsetProd hm h1 h2, hE.eq_iff]
  simp [sq]

end Orthonormal

end ProbabilityTheory
