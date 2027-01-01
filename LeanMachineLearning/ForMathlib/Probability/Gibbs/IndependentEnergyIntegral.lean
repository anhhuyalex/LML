/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Moments.Variance
import LeanMachineLearning.ForMathlib.MeasureTheory.ConditionalExpectation.EfronStein
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.LogIntegral.LogIntegralExp

/-!
# The variance of the free energy of independent energy terms

Let `x a` be independent random points and let `g a s (x a)` be the energy that the point `x a`
gives to the configuration `s` of a measure space. If `|g a s t| ≤ b a t` with a square integrable
function `b a`, then the free energy `log ∫ s, exp (h s + ∑ a, g a s (x a))` is square integrable,
and its variance is at most `∑ a, 𝔼 (b a (x a)) ^ 2`. So the variance grows at most linearly in the
number of points. The configurations may form any space with a nonzero s-finite measure, and the
energies may be unbounded.

## Main results

* `MeasureTheory.memLp_two_log_integral_exp_add_sum`: the free energy is square integrable.
* `MeasureTheory.variance_log_integral_exp_add_sum_le`: the bound of the variance.

## References

* [S. Boucheron, G. Lugosi, P. Massart, *Concentration inequalities*], Section 3.1.
-/

public section

open ProbabilityTheory Finset

namespace MeasureTheory

variable {S ι : Type*} [MeasurableSpace S] {η : Measure S} [SFinite η] [NeZero η] [Fintype ι]
  {X : ι → Type*} [∀ a, MeasurableSpace (X a)] {μ : ∀ a, Measure (X a)}
  [∀ a, IsProbabilityMeasure (μ a)] {g : ∀ a, S → X a → ℝ} {h : S → ℝ} {b : ∀ a, X a → ℝ}

omit [NeZero η] [Fintype ι] in
private theorem measurable_log_integral_exp_add_sum (hg : ∀ a, Measurable (Function.uncurry (g a)))
    (hh : Measurable h) (T : Finset ι) : Measurable fun x : ∀ a, X a =>
      Real.log (∫ s, Real.exp (h s + ∑ a ∈ T, g a s (x a)) ∂η) := by
  have h1 (a : ι) : Measurable fun p : (∀ a, X a) × S => g a p.2 (p.1 a) :=
    (hg a).comp (measurable_snd.prodMk ((measurable_pi_apply a).comp measurable_fst))
  have h2 : Measurable fun p : (∀ a, X a) × S => Real.exp (h p.2 + ∑ a ∈ T, g a p.2 (p.1 a)) :=
    ((hh.comp measurable_snd).add (Finset.measurable_sum _ fun a _ => h1 a)).exp
  exact h2.stronglyMeasurable.integral_prod_right'.measurable.log

omit [NeZero η] [SFinite η] [Fintype ι] in
private theorem integrable_exp_add_sum (hg : ∀ a, Measurable (Function.uncurry (g a)))
    (hb : ∀ a s t, |g a s t| ≤ b a t) (hh : Measurable h)
    (hi : Integrable (fun s => Real.exp (h s)) η) (T : Finset ι) (x : ∀ a, X a) :
    Integrable (fun s => Real.exp (h s + ∑ a ∈ T, g a s (x a))) η := by
  have hm : Measurable fun s => h s + ∑ a ∈ T, g a s (x a) :=
    hh.add (Finset.measurable_sum _ fun a _ => (hg a).of_uncurry_right)
  refine (hi.mul_const (Real.exp (∑ a ∈ T, b a (x a)))).mono' hm.exp.aestronglyMeasurable
    (.of_forall fun s => ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_add, Real.exp_le_exp]
  exact add_le_add_right (sum_le_sum fun a _ => (le_abs_self _).trans (hb a s _)) _

/-- **The free energy of independent energy terms is square integrable** if `exp h` is integrable
and the terms have square integrable bounds `b a` that do not depend on the configuration. -/
theorem memLp_two_log_integral_exp_add_sum (hg : ∀ a, Measurable (Function.uncurry (g a)))
    (hb : ∀ a s t, |g a s t| ≤ b a t) (hb2 : ∀ a, MemLp (b a) 2 (μ a)) (hh : Measurable h)
    (hi : Integrable (fun s => Real.exp (h s)) η) :
    MemLp (fun x : ∀ a, X a => Real.log (∫ s, Real.exp (h s + ∑ a, g a s (x a)) ∂η)) 2
      (Measure.pi μ) := by
  have hB : MemLp (fun x : ∀ a, X a => |Real.log (∫ s, Real.exp (h s) ∂η)| + ∑ a, b a (x a)) 2
      (Measure.pi μ) :=
    (memLp_const _).add (memLp_finsetSum _ fun a _ =>
      (hb2 a).comp_measurePreserving (measurePreserving_eval μ a))
  refine hB.mono' (measurable_log_integral_exp_add_sum hg hh _).aestronglyMeasurable
    (.of_forall fun x => ?_)
  have h1 := abs_log_integral_exp_sub_le (integrable_exp_add_sum hg hb hh hi univ x) hi
    (M := ∑ a, b a (x a)) (.of_forall fun s => by
      rw [add_sub_cancel_left]
      exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun a _ => hb a s _))
  rw [Real.norm_eq_abs]
  linarith [abs_sub_abs_le_abs_sub (Real.log (∫ s, Real.exp (h s + ∑ a, g a s (x a)) ∂η))
    (Real.log (∫ s, Real.exp (h s) ∂η))]

/-- **The variance of the free energy of independent energy terms.** If `|g a s t| ≤ b a t` for all
configurations `s`, then the variance of `log ∫ s, exp (h s + ∑ a, g a s (x a))` is at most
`∑ a, ∫ (b a) ^ 2`. The comparison for the point `x a` is the free energy without the term `a`. -/
theorem variance_log_integral_exp_add_sum_le (hg : ∀ a, Measurable (Function.uncurry (g a)))
    (hb : ∀ a s t, |g a s t| ≤ b a t) (hb2 : ∀ a, MemLp (b a) 2 (μ a)) (hh : Measurable h)
    (hi : Integrable (fun s => Real.exp (h s)) η) :
    Var[fun x : ∀ a, X a => Real.log (∫ s, Real.exp (h s + ∑ a, g a s (x a)) ∂η);
      Measure.pi μ] ≤ ∑ a, ∫ t, b a t ^ 2 ∂μ a := by
  classical
  refine (variance_pi_le_sum_integral_sq_of_abs_sub_le μ
    (measurable_log_integral_exp_add_sum hg hh univ)
    (ψ := fun a x => Real.log (∫ s, Real.exp (h s + ∑ c ∈ univ.erase a, g c s (x c)) ∂η))
    (fun a => measurable_log_integral_exp_add_sum hg hh _) (fun a x t => ?_)
    (b := fun a x => b a (x a))
    (fun a => (hb2 a).comp_measurePreserving (measurePreserving_eval μ a))
    fun a => .of_forall fun x => ?_).trans_eq (sum_congr rfl fun a _ => ?_)
  · congr! 4 with s
    refine congrArg (h s + ·) (sum_congr rfl fun c hc => ?_)
    rw [Function.update_of_ne (ne_of_mem_erase hc)]
  · refine abs_log_integral_exp_sub_le (integrable_exp_add_sum hg hb hh hi _ x)
      (integrable_exp_add_sum hg hb hh hi _ x) (.of_forall fun s => ?_)
    rw [← add_sum_erase _ _ (mem_univ a), add_sub_add_left_eq_sub, add_sub_cancel_right]
    exact hb a s _
  · exact integral_comp_eval (μ := μ) (i := a) (f := fun t => b a t ^ 2)
      ((hb2 a).aestronglyMeasurable.pow 2)

end MeasureTheory
