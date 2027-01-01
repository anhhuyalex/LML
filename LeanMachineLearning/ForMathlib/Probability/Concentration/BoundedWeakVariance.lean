/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.Normed.Module.Dual
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.Probability.Moments.Variance
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.CStarCauchySchwarz
import LeanMachineLearning.ForMathlib.Probability.Concentration.ResamplingVarianceProxy
import LeanMachineLearning.ForMathlib.Probability.OneSidedEfronStein
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Sums of independent vectors with a bounded weak variance

Let `x i` be independent centered random vectors of a normed space, and let `∑ i, g (x i) ^ 2 ≤ s`
almost surely, for all linear functionals `g` of norm at most `1` at the same time. Then the norm of
`∑ i, x i` has variance at most `2 s`, and it exceeds its mean by `t` with probability at most
`exp (-t² / (4 s))`. No dimension enters, and the vectors do not need a symmetric law.

The proof resamples one vector at a time. Let `g` be a functional of norm `1` with
`g (∑ i, x i) = ‖∑ i, x i‖`. If `x i` is replaced by an independent copy `y`, then the norm drops by
at most `g (x i) - g y`. The mean of the square of this difference is `g (x i) ^ 2 + 𝔼 g (y) ^ 2`,
and the sum over `i` is at most `2 s`. The two bounds follow from the Efron–Stein inequality and
from the entropy method.

In a unital C⋆-algebra, for example for matrices with the operator norm, the assumption holds if
`‖∑ i, x i⋆ x i‖ ≤ s`.

## Main results

* `ProbabilityTheory.memLp_and_variance_norm_sum_pi_le`: the variance.
* `ProbabilityTheory.measureReal_integral_add_le_norm_sum_pi_le`: the upper tail.
* `ProbabilityTheory.variance_norm_sum_pi_le_of_norm_sum_star_mul_self_le`,
  `ProbabilityTheory.measureReal_integral_add_le_norm_sum_pi_le_of_norm_sum_star_mul_self_le`:
  the same bounds in a C⋆-algebra.

## References

* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities*, Oxford University Press
  (2013), Exercise 13.31.
-/

open Function MeasureTheory
open scoped ENNReal

public section

namespace ProbabilityTheory

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] {μ : ι → Measure E}
  [∀ i, IsProbabilityMeasure (μ i)] {s : ℝ}

omit [SecondCountableTopology E] in
/-- The mean of the weak variance, and the integrability of the functionals. -/
private lemma integrable_sq_and_sum_integral_sq_le {g : StrongDual ℝ E}
    (h : ∀ᵐ x ∂Measure.pi μ, ∑ i, g (x i) ^ 2 ≤ s) :
    (∀ i, MemLp g 2 (μ i)) ∧ ∑ i, ∫ y, g y ^ 2 ∂μ i ≤ s := by
  have hgm (i : ι) : AEStronglyMeasurable (fun y => g y ^ 2) (μ i) :=
    (g.continuous.measurable.pow_const 2).aestronglyMeasurable
  have hi (i : ι) : Integrable (fun x : ι → E => g (x i) ^ 2) (Measure.pi μ) := by
    refine (integrable_const s).mono' ((g.continuous.measurable.comp
      (measurable_pi_apply i)).pow_const 2).aestronglyMeasurable (h.mono fun x hx => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact (Finset.single_le_sum (fun j _ => sq_nonneg (g (x j))) (Finset.mem_univ i)).trans hx
  refine ⟨fun i => (memLp_two_iff_integrable_sq (by fun_prop)).2
    ((measurePreserving_eval μ i).integrable_comp (hgm i) |>.1 (hi i)), ?_⟩
  calc ∑ i, ∫ y, g y ^ 2 ∂μ i = ∫ x, ∑ i, g (x i) ^ 2 ∂Measure.pi μ := by
        rw [integral_finsetSum _ fun i _ => hi i]
        exact Finset.sum_congr rfl fun i _ => (integral_comp_eval (hgm i)).symm
    _ ≤ s := (integral_mono_ae (integrable_finsetSum _ fun i _ => hi i) (integrable_const s)
      h).trans_eq (by simp)

variable [DecidableEq ι]

omit [SecondCountableTopology E] in
/-- The mean squared drops of the norm of the sum, when one vector is resampled. -/
private lemma sum_lintegral_sq_max_norm_sub_le
    (h0 : ∀ i, ∀ g : StrongDual ℝ E, ∫ y, g y ∂μ i = 0)
    (hs : ∀ g : StrongDual ℝ E, ‖g‖ ≤ 1 → ∀ᵐ x ∂Measure.pi μ, ∑ i, g (x i) ^ 2 ≤ s) {x : ι → E}
    (hx : ∀ g : StrongDual ℝ E, ‖g‖ ≤ 1 → ∑ i, g (x i) ^ 2 ≤ s) :
    ∑ i, ∫⁻ y, ENNReal.ofReal (max (‖∑ j, x j‖ - ‖∑ j, update x i y j‖) 0 ^ 2) ∂μ i ≤
      ENNReal.ofReal (2 * s) := by
  obtain ⟨g, hg, hgx⟩ := exists_dual_vector'' ℝ (∑ j, x j)
  simp only [RCLike.ofReal_real_eq_id, id_eq] at hgx
  obtain ⟨hL, hsum⟩ := integrable_sq_and_sum_integral_sq_le (hs g hg)
  have hdrop (i : ι) (y : E) : max (‖∑ j, x j‖ - ‖∑ j, update x i y j‖) 0 ^ 2 ≤
      (g (x i) - g y) ^ 2 := by
    have h1 := (Real.le_norm_self _).trans (g.le_of_opNorm_le hg (∑ j, update x i y j))
    have h2 : g (∑ j, update x i y j) = ‖∑ j, x j‖ - (g (x i) - g y) := by
      simp only [← hgx, map_sum]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
        ← Finset.add_sum_erase _ (fun j => g (x j)) (Finset.mem_univ i), update_self,
        Finset.sum_congr rfl fun j hj => by rw [update_of_ne (Finset.ne_of_mem_erase hj)]]
      ring
    rw [← sq_abs (g (x i) - g y)]
    refine pow_le_pow_left₀ (le_max_right _ _) (max_le ?_ (abs_nonneg _)) 2
    exact le_trans (by linarith only [h1, h2]) (le_abs_self _)
  have hint (i : ι) : ∫⁻ y, ENNReal.ofReal ((g (x i) - g y) ^ 2) ∂μ i =
      ENNReal.ofReal (g (x i) ^ 2 + ∫ y, g y ^ 2 ∂μ i) := by
    have hd : MemLp (fun y => g (x i) - g y) 2 (μ i) := (memLp_const _).sub (hL i)
    rw [← ofReal_integral_eq_lintegral_ofReal hd.integrable_sq (.of_forall fun _ => sq_nonneg _)]
    have hi := (hL i).integrable one_le_two
    have hsq (y : E) : (g (x i) - g y) ^ 2 = g (x i) ^ 2 + g y ^ 2 - 2 * g (x i) * g y := by ring
    simp only [hsq]
    rw [integral_sub (f := fun y => g (x i) ^ 2 + g y ^ 2)
      ((integrable_const _).add (hL i).integrable_sq) (hi.const_mul _),
      integral_add (integrable_const _) (hL i).integrable_sq, integral_const_mul, h0]
    simp
  calc _ ≤ ∑ i, ENNReal.ofReal (g (x i) ^ 2 + ∫ y, g y ^ 2 ∂μ i) :=
        Finset.sum_le_sum fun i _ => (lintegral_mono fun y =>
          ENNReal.ofReal_le_ofReal (hdrop i y)).trans_eq (hint i)
    _ = ENNReal.ofReal (∑ i, (g (x i) ^ 2 + ∫ y, g y ^ 2 ∂μ i)) :=
        (ENNReal.ofReal_sum_of_nonneg fun i _ =>
          add_nonneg (sq_nonneg _) (integral_nonneg fun _ => sq_nonneg _)).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal (by
        rw [Finset.sum_add_distrib]
        linarith only [hx g hg, hsum])

omit [DecidableEq ι] in
/-- **The variance of the norm of a sum of independent vectors** (Boucheron, Lugosi and Massart,
Exercise 13.31, there for symmetric matrices and with the constant `1`, which is too small). For
independent centered vectors with `∑ i, g (x i) ^ 2 ≤ s` almost surely for all functionals `g` of
norm at most `1`, `Var ‖∑ i, x i‖ ≤ 2 s`. -/
theorem memLp_and_variance_norm_sum_pi_le
    (h0 : ∀ i, ∀ g : StrongDual ℝ E, ∫ y, g y ∂μ i = 0)
    (hs : ∀ᵐ x ∂Measure.pi μ, ∀ g : StrongDual ℝ E, ‖g‖ ≤ 1 → ∑ i, g (x i) ^ 2 ≤ s) :
    MemLp (fun x => ‖∑ i, x i‖) 2 (Measure.pi μ) ∧
      Var[fun x => ‖∑ i, x i‖; Measure.pi μ] ≤ 2 * s := by
  classical
  obtain ⟨x, hx⟩ := hs.exists
  have hs0 : 0 ≤ s := by simpa using hx 0 (by simp)
  have h := memLp_and_variance_pi_le_integral_of_sum_lintegral_le (P := μ)
    (f := fun x => ‖∑ i, x i‖) (V := fun _ => 2 * s) (by fun_prop) (integrable_const _)
    (.of_forall fun _ => by positivity) (hs.mono fun x hx =>
      sum_lintegral_sq_max_norm_sub_le h0 (fun g hg => hs.mono fun x hx => hx g hg) hx)
  rwa [integral_const, probReal_univ, one_smul] at h

omit [DecidableEq ι] in
/-- **The upper tail of the norm of a sum of independent vectors** (Boucheron, Lugosi and Massart,
Exercise 13.31, there for symmetric matrices). For independent centered vectors with
`∑ i, g (x i) ^ 2 ≤ s` almost surely for all functionals `g` of norm at most `1`,
`P (‖∑ i, x i‖ ≥ 𝔼 ‖∑ i, x i‖ + t) ≤ exp (-t² / (4 s))`. -/
theorem measureReal_integral_add_le_norm_sum_pi_le
    (h0 : ∀ i, ∀ g : StrongDual ℝ E, ∫ y, g y ∂μ i = 0)
    (hs : ∀ᵐ x ∂Measure.pi μ, ∀ g : StrongDual ℝ E, ‖g‖ ≤ 1 → ∑ i, g (x i) ^ 2 ≤ s) {t : ℝ}
    (ht : 0 ≤ t) :
    (Measure.pi μ).real {x | ∫ y, ‖∑ i, y i‖ ∂Measure.pi μ + t ≤ ‖∑ i, x i‖} ≤
      Real.exp (-(t ^ 2 / (4 * s))) := by
  classical
  obtain ⟨x, hx⟩ := hs.exists
  have hs0 : 0 ≤ s := by simpa using hx 0 (by simp)
  have h := measureReal_le_integral_sub_le_of_rise_le_monotone (P := μ)
    (f := fun x => -‖∑ i, x i‖) (g := fun _ => 2 * s) (by fun_prop) monotone_const
    (integrable_const _) (.of_forall fun _ => by positivity) (hs.mono fun x hx => by
      simpa only [neg_sub_neg] using
        sum_lintegral_sq_max_norm_sub_le h0 (fun g hg => hs.mono fun x hx => hx g hg) hx) ht
  have h8 : 2 * (2 * s) = 4 * s := by ring
  simp only [integral_neg, integral_const, probReal_univ, one_smul, h8] at h
  refine (measureReal_mono fun x hx => ?_).trans h
  rw [Set.mem_ofPred_eq] at hx ⊢
  linarith only [hx]

section CStarAlgebra

variable {A : Type*} [CStarAlgebra A] [MeasurableSpace A] [BorelSpace A] [SecondCountableTopology A]
  {ν : ι → Measure A} [∀ i, IsProbabilityMeasure (ν i)]

omit [DecidableEq ι] in
/-- The functionals of centered elements with a bounded sum of squares have mean `0`. -/
private lemma integral_strongDual_eq_zero (h0 : ∀ i, ∫ y, y ∂ν i = 0)
    (hs : ∀ᵐ x ∂Measure.pi ν, ‖∑ i, star (x i) * x i‖ ≤ s) (i : ι) (g : StrongDual ℝ A) :
    ∫ y, g y ∂ν i = 0 := by
  have hb : ∀ᵐ x ∂Measure.pi ν, ‖x i‖ ≤ √s := by
    refine hs.mono fun x hx => ?_
    obtain ⟨f, hf, hfx⟩ := exists_dual_vector'' ℝ (x i)
    have h1 := (Finset.single_le_sum (fun j _ => sq_nonneg (f (x j))) (Finset.mem_univ i)).trans
      ((CStarAlgebra.sum_sq_apply_le hf x).trans hx)
    rw [hfx] at h1
    exact Real.le_sqrt_of_sq_le h1
  have hi : Integrable (fun y : A => y) (ν i) :=
    (measurePreserving_eval ν i).integrable_comp aestronglyMeasurable_id |>.1
      ((integrable_const √s).mono' (measurable_pi_apply i).aestronglyMeasurable hb)
  rw [g.integral_comp_comm hi, h0, map_zero]

omit [DecidableEq ι] in
/-- **The variance of the norm of a sum of independent elements of a C⋆-algebra** (Boucheron, Lugosi
and Massart, Exercise 13.31, with the constant `2` in place of `1`). If the `x i` are independent
and centered and `‖∑ i, x i⋆ x i‖ ≤ s` almost surely, then `Var ‖∑ i, x i‖ ≤ 2 s`. -/
theorem variance_norm_sum_pi_le_of_norm_sum_star_mul_self_le (h0 : ∀ i, ∫ y, y ∂ν i = 0)
    (hs : ∀ᵐ x ∂Measure.pi ν, ‖∑ i, star (x i) * x i‖ ≤ s) :
    Var[fun x => ‖∑ i, x i‖; Measure.pi ν] ≤ 2 * s :=
  (memLp_and_variance_norm_sum_pi_le (integral_strongDual_eq_zero h0 hs) (hs.mono fun x hx _ hg =>
    (CStarAlgebra.sum_sq_apply_le hg x).trans hx)).2

omit [DecidableEq ι] in
/-- **The upper tail of the norm of a sum of independent elements of a C⋆-algebra** (Boucheron,
Lugosi and Massart, Exercise 13.31). If the `x i` are independent and centered and
`‖∑ i, x i⋆ x i‖ ≤ s` almost surely, then
`P (‖∑ i, x i‖ ≥ 𝔼 ‖∑ i, x i‖ + t) ≤ exp (-t² / (4 s))`. -/
theorem measureReal_integral_add_le_norm_sum_pi_le_of_norm_sum_star_mul_self_le
    (h0 : ∀ i, ∫ y, y ∂ν i = 0) (hs : ∀ᵐ x ∂Measure.pi ν, ‖∑ i, star (x i) * x i‖ ≤ s) {t : ℝ}
    (ht : 0 ≤ t) :
    (Measure.pi ν).real {x | ∫ y, ‖∑ i, y i‖ ∂Measure.pi ν + t ≤ ‖∑ i, x i‖} ≤
      Real.exp (-(t ^ 2 / (4 * s))) :=
  measureReal_integral_add_le_norm_sum_pi_le (integral_strongDual_eq_zero h0 hs)
    (hs.mono fun x hx _ hg => (CStarAlgebra.sum_sq_apply_le hg x).trans hx) ht

end CStarAlgebra

end ProbabilityTheory
