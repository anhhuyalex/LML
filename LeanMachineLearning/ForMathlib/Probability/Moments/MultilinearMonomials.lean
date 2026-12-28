/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Probability.Moments.Variance
import LeanMachineLearning.ForMathlib.Probability.Independence.IntegralIndepFun

/-!
# Products of independent variables over finite sets

Let `Y e` be independent random variables. A product `∏ e ∈ s, Y e` over a finite set is in `L^p` as
soon as its factors are. If the `Y e` are centred with unit variance, the products over different
sets are orthonormal. The variance of a linear combination of such products is therefore the sum of
the squares of the coefficients, although the products are not independent.

## Main results

* `ProbabilityTheory.IndepFun.memLp_mul`, `ProbabilityTheory.iIndepFun.memLp_finsetProd`: products
  of independent variables in `L^p` are in `L^p`, with no loss in the exponent.
* `ProbabilityTheory.iIndepFun.integral_finsetProd_mul_finsetProd`: the orthonormality.
* `ProbabilityTheory.iIndepFun.variance_sum_mul_finsetProd`: the variance of a linear combination.

## References

* R. van Handel, *Probability in High Dimension*, Problem 9.11.
-/

open MeasureTheory Finset
open scoped ENNReal

public section

namespace ProbabilityTheory

variable {Ω ι κ 𝕜 : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- **The product of two independent variables in `L^p` is in `L^p`.** Without independence,
Hölder's inequality only gives the exponent `p / 2`. -/
theorem IndepFun.memLp_mul [RCLike 𝕜] {f g : Ω → 𝕜} {p : ℝ≥0∞} (hfg : IndepFun f g P)
    (hf : MemLp f p P) (hg : MemLp g p P) : MemLp (fun ω ↦ f ω * g ω) p P := by
  have hm := hf.aestronglyMeasurable.fun_mul hg.aestronglyMeasurable
  rcases eq_or_ne p 0 with rfl | h0
  · exact memLp_zero_iff.2 ⟨hm, (measure_mono fun ω h ↦ by simp_all).trans_lt
      (memLp_zero_iff.1 hf).2⟩
  rcases eq_or_ne p ∞ with rfl | hp
  · exact hf.fun_mul hg
  rw [← integrable_norm_rpow_iff hm h0 hp]
  have h := (hfg.comp (φ := fun x ↦ ‖x‖ ^ p.toReal) (ψ := fun x ↦ ‖x‖ ^ p.toReal) (by fun_prop)
    (by fun_prop)).integrable_mul (hf.integrable_norm_rpow h0 hp) (hg.integrable_norm_rpow h0 hp)
  refine h.congr (ae_of_all _ fun ω ↦ ?_)
  simp [Real.mul_rpow]

/-- **A finite product of independent variables in `L^p` is in `L^p`.** -/
theorem iIndepFun.memLp_finsetProd [RCLike 𝕜] {Y : ι → Ω → 𝕜} {p : ℝ≥0∞} (hY : iIndepFun Y P)
    (hp : ∀ e, MemLp (Y e) p P) (s : Finset ι) : MemLp (fun ω ↦ ∏ e ∈ s, Y e ω) p P := by
  have := hY.isProbabilityMeasure
  induction s using Finset.cons_induction with
  | empty => simpa using memLp_const (1 : 𝕜)
  | cons a s ha ih =>
    simp only [prod_cons]
    refine IndepFun.memLp_mul ?_ (hp a) ih
    have h := (hY.indepFun_finsetProd_of_notMem₀ (fun e ↦ (hp e).aestronglyMeasurable.aemeasurable)
      ha).symm
    simpa only [Finset.prod_fn] using h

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
  rw [variance_fun_sum fun k ↦ (hY.memLp_finsetProd hL (E k)).const_mul (c k)]
  refine sum_congr rfl fun k _ ↦ ?_
  simp only [covariance_const_mul_left, covariance_const_mul_right,
    covariance_eq_sub (hY.memLp_finsetProd hL _) (hY.memLp_finsetProd hL _), h0, Pi.mul_apply,
    hY.integral_finsetProd_mul_finsetProd hm h1 h2, hE.eq_iff]
  simp [sq]

end Orthonormal

end ProbabilityTheory
