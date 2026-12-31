/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Probability.Moments.Variance
import LeanMachineLearning.ForMathlib.MeasureTheory.Constructions.Pi
import LeanMachineLearning.ForMathlib.Probability.Moments.EVarianceLowerSemicontinuity
import LeanMachineLearning.ForMathlib.Probability.OneSidedEfronStein
import TauCeti.Probability.Concentration.EfronStein

/-!
# The variance of a Lipschitz function of independent variables

Let `x i` be independent, and let `f` change by at most `|ψ i (x i) - ψ i y|` if `x i` is replaced
by `y`. By the inequality of Efron and Stein, the variance of `f` is at most the sum of the
variances of `ψ i (x i)`. So a function that is Lipschitz in every coordinate has at most the
variance of a sum of independent variables. Only second moments of `ψ i (x i)` are needed.

## Main results

* `ProbabilityTheory.memLp_and_variance_pi_le_of_abs_sub_le`: this bound.
* `ProbabilityTheory.memLp_and_variance_comp_sum_mul_le`: the case of a Lipschitz function of a
  linear combination of vectors with independent entries.

## References

* S. Boucheron, G. Lugosi, P. Massart, *Concentration inequalities*, 2013, Theorem 3.1: the
  inequality of Efron and Stein. No source was found for the two statements in this form.
-/

public section

open MeasureTheory Function Finset
open scoped ENNReal NNReal

namespace ProbabilityTheory

/-- **The variance of a Lipschitz function of independent variables.** Let the change of `f`, if the
coordinate `x i` is replaced by `y`, be at most `|ψ i (x i) - ψ i y|` with square integrable
functions `ψ i`. Then `f` is square integrable, and its variance is at most the sum of the variances
of the `ψ i`. -/
theorem memLp_and_variance_pi_le_of_abs_sub_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ i, MeasurableSpace (α i)] {P : ∀ i, Measure (α i)}
    [∀ i, IsProbabilityMeasure (P i)] {f : (∀ i, α i) → ℝ} (hf : Measurable f)
    {ψ : ∀ i, α i → ℝ} (hψ : ∀ i, Measurable (ψ i)) (hψ2 : ∀ i, MemLp (ψ i) 2 (P i))
    (h : ∀ i x y, |f x - f (update x i y)| ≤ |ψ i (x i) - ψ i y|) :
    MemLp f 2 (Measure.pi P) ∧ Var[f; Measure.pi P] ≤ ∑ i, Var[ψ i; P i] := by
  have hψe (i : ι) : evariance (ψ i) (P i) < ∞ :=
    (evariance_lt_top_iff_memLp (hψ i).aestronglyMeasurable).2 (hψ2 i)
  have hm (i : ι) : Measurable fun z : α i × α i => ENNReal.ofReal ((ψ i z.1 - ψ i z.2) ^ 2) :=
    ((((hψ i).comp measurable_fst).sub ((hψ i).comp measurable_snd)).pow_const 2).ennreal_ofReal
  have hterm (i : ι) : ∫⁻ x, ∫⁻ y, ENNReal.ofReal (max (f x - f (update x i y)) 0 ^ 2) ∂(P i)
      ∂(Measure.pi P) ≤ 2 * evariance (ψ i) (P i) := by
    rw [← lintegral_prod_sq_sub_eq_two_mul_evariance (hψ i).aemeasurable,
      lintegral_prod _ (hm i).aemeasurable,
      ← (measurePreserving_eval P i).lintegral_comp (hm i).lintegral_prod_right']
    refine lintegral_mono fun x => lintegral_mono fun y => ENNReal.ofReal_le_ofReal ?_
    rw [← sq_abs (ψ i _ - _)]
    exact pow_le_pow_left₀ (le_max_right _ _)
      (max_le ((le_abs_self _).trans (h i x y)) (abs_nonneg _)) 2
  have hL : MemLp f 2 (Measure.pi P) :=
    (evariance_lt_top_iff_memLp hf.aestronglyMeasurable).1
      ((evariance_pi_le_sum_lintegral_sq_max hf).trans_lt (ENNReal.sum_lt_top.2 fun i _ =>
        (hterm i).trans_lt (ENNReal.mul_lt_top ENNReal.ofNat_lt_top (hψe i))))
  refine ⟨hL, ?_⟩
  have hv : evariance f (Measure.pi P) ≤ ∑ i, evariance (ψ i) (P i) := by
    refine (TauCeti.Probability.efronStein P hf hL).trans (sum_le_sum fun i _ => ?_)
    refine (lintegral_mono fun x => evariance_le_mul_evariance_of_abs_sub_le (K := 1)
      (hf.comp (measurable_update x)).aemeasurable (hψ i).aemeasurable fun y z => ?_).trans_eq
        (by simp)
    simpa using h i (update x i y) z
  exact (ENNReal.toReal_mono (ENNReal.sum_ne_top.2 fun i _ => (hψe i).ne) hv).trans_eq
    (ENNReal.toReal_sum fun i _ => (hψe i).ne)

/-- **A Lipschitz function of a linear combination of independent vectors.** Let the entries `x a i`
be independent and square integrable. If `F` is Lipschitz with constant `1` for the sum of the
absolute values of the coordinates, then the variance of `F (∑ a, c a x a)` is at most
`∑ a, c a² ∑ i, Var (x a i)`. -/
theorem memLp_and_variance_comp_sum_mul_le {ι κ : Type*} [Fintype ι] [Fintype κ]
    {F : (κ → ℝ) → ℝ}
    (hF : Measurable F) (hL : ∀ v w, |F v - F w| ≤ ∑ i, |v i - w i|)
    {ρ : ι → κ → Measure ℝ} [∀ a i, IsProbabilityMeasure (ρ a i)]
    (h2 : ∀ a i, MemLp (fun t : ℝ => t) 2 (ρ a i)) (c : ι → ℝ) :
    MemLp (fun x : ι → κ → ℝ => F fun i => ∑ a, c a * x a i) 2
        (Measure.pi fun a => Measure.pi (ρ a)) ∧
      Var[fun x : ι → κ → ℝ => F fun i => ∑ a, c a * x a i;
        Measure.pi fun a => Measure.pi (ρ a)] ≤ ∑ a, c a ^ 2 * ∑ i, Var[fun t => t; ρ a i] := by
  classical
  have hmp := measurePreserving_curry_symm ρ
  obtain ⟨h3, h4⟩ := memLp_and_variance_pi_le_of_abs_sub_le (P := fun p : ι × κ => ρ p.1 p.2)
    (f := fun x : ι × κ → ℝ => F fun i => ∑ a, c a * x (a, i)) (hF.comp (by fun_prop))
    (ψ := fun p t => c p.1 * t) (fun p => by fun_prop) (fun p => (h2 p.1 p.2).const_mul _)
    fun p x t => by
      refine (hL _ _).trans_eq ?_
      rw [sum_eq_single p.2 (fun i _ hi => ?_) (by simp)]
      · rw [← sum_sub_distrib, sum_eq_single p.1 (fun a _ ha => ?_) (by simp)]
        · simp [← mul_sub]
        · rw [Function.update_of_ne fun h : (a, p.2) = p => ha (congrArg Prod.fst h), sub_self]
      · have h5 (a : ι) : Function.update x p t (a, i) = x (a, i) :=
          Function.update_of_ne (fun h : (a, i) = p => hi (congrArg Prod.snd h)) _ _
        simp [h5]
  refine ⟨h3.comp_measurePreserving hmp, ?_⟩
  refine ((hmp.variance_fun_comp h3.aestronglyMeasurable.aemeasurable).trans_le h4).trans_eq ?_
  simp only [Fintype.sum_prod_type, mul_sum]
  exact sum_congr rfl fun a _ => sum_congr rfl fun i _ => variance_const_mul _ _ _

end ProbabilityTheory
