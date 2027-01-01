/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.Function.L2CountableSupremum
public import Mathlib.Probability.Moments.Variance
public import TauCeti.Analysis.Convex.FiniteMean
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Moment.SqrtCauchySchwarz
import TauCeti.Probability.Moments.Sample.Mean

/-!
# Quadratic functionals of an empirical process

Let `g t` be square-integrable functions for a probability measure `P`, and let `x i` be `n`
independent points with law `P`. The statistic `Z² = n ∫ (n⁻¹ ∑ i, g t (x i) - P (g t))² dν(t)` has
the mean `∫ Var (g t) dν(t)`, for every sample size. So `Z` has at most the square root of this
number as its mean, and at most this number as its variance. Moreover `Z` is the supremum of the
empirical process over a countable class of functions, namely the functions
`y ↦ ∫ s t (g t y - P (g t)) dν(t)` with `∫ s² dν ≤ 1`.

## Main results

* `ProbabilityTheory.integrable_and_integral_card_mul_integral_sq_finiteMean_sub`: the mean of `Z²`.
* `ProbabilityTheory.memLp_sqrt_card_mul_integral_sq_finiteMean_sub`: bounds for the mean and the
  variance of `Z`.
* `ProbabilityTheory.exists_countable_isLUB_finiteMean_integral_mul`: `Z` as a supremum.

## References

* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities*, Oxford University Press
  (2013), Exercises 13.38 and 13.39.
-/

public section

open Function MeasureTheory Set TauCeti

namespace ProbabilityTheory

variable {κ T X : Type*} [Fintype κ] [Nonempty κ] [MeasurableSpace T] [MeasurableSpace X]
  {P : Measure X} [IsProbabilityMeasure P] {ν : Measure T} [SFinite ν] {g : T → X → ℝ}

omit [Nonempty κ] in
private lemma measurable_finiteMean_sub (hg : Measurable (uncurry g)) :
    Measurable fun p : (κ → X) × T ↦
      finiteMean ℝ (fun i ↦ g p.2 (p.1 i)) - ∫ y, g p.2 y ∂P := by
  refine Measurable.sub ?_ ((hg.stronglyMeasurable.integral_prod_right (ν := P)).measurable.comp
    measurable_snd)
  simp only [finiteMean_eq_inv_smul_sum, smul_eq_mul]
  refine (Finset.measurable_sum _ fun i _ ↦ ?_).const_mul _
  exact hg.comp (measurable_snd.prodMk ((measurable_pi_apply i).comp measurable_fst))

/-- The squared deviations of the sample means are integrable on the product space, and their mean
at `t` is the variance divided by the sample size. -/
private lemma integrable_prod_sq_finiteMean_sub (hg : Measurable (uncurry g))
    (h2 : ∀ᵐ t ∂ν, MemLp (g t) 2 P) (hi : Integrable (fun t ↦ Var[g t; P]) ν) :
    (∀ᵐ t ∂ν, ∫ x, (finiteMean ℝ (fun i ↦ g t (x i)) - ∫ y, g t y ∂P) ^ 2
        ∂Measure.pi (fun _ : κ ↦ P) = (Fintype.card κ : ℝ)⁻¹ * Var[g t; P]) ∧
      Integrable (fun p : (κ → X) × T ↦ (finiteMean ℝ (fun i ↦ g p.2 (p.1 i)) -
        ∫ y, g p.2 y ∂P) ^ 2) ((Measure.pi fun _ : κ ↦ P).prod ν) := by
  have hL (t : T) (ht : MemLp (g t) 2 P) : MemLp (fun x : κ → X ↦ finiteMean ℝ fun i ↦ g t (x i)) 2
      (Measure.pi fun _ : κ ↦ P) := by
    simp only [finiteMean_eq_inv_smul_sum, smul_eq_mul]
    exact (memLp_finsetSum _ fun i _ ↦
      ht.comp_measurePreserving (measurePreserving_eval (fun _ : κ ↦ P) i)).const_mul _
  have hv : ∀ᵐ t ∂ν, ∫ x, (finiteMean ℝ (fun i ↦ g t (x i)) - ∫ y, g t y ∂P) ^ 2
      ∂Measure.pi (fun _ : κ ↦ P) = (Fintype.card κ : ℝ)⁻¹ * Var[g t; P] := by
    filter_upwards [h2] with t ht
    rw [← variance_finiteMean_pi ht, variance_eq_integral (hL t ht).aemeasurable,
      integral_finiteMean_pi (ht.integrable one_le_two)]
  refine ⟨hv, (integrable_prod_iff'
    ((measurable_finiteMean_sub hg).pow_const 2).aestronglyMeasurable).2 ⟨?_, ?_⟩⟩
  · filter_upwards [h2] with t ht using ((hL t ht).sub (memLp_const _)).integrable_sq
  · refine (hi.const_mul (Fintype.card κ : ℝ)⁻¹).congr (hv.mono fun t ht ↦ ?_)
    simp only [Real.norm_of_nonneg (sq_nonneg _), ht]

/-- **The mean of a quadratic functional of the empirical process** is the integral of the
variances, for every sample size. -/
theorem integrable_and_integral_card_mul_integral_sq_finiteMean_sub (hg : Measurable (uncurry g))
    (h2 : ∀ᵐ t ∂ν, MemLp (g t) 2 P) (hi : Integrable (fun t ↦ Var[g t; P]) ν) :
    Integrable (fun x : κ → X ↦ Fintype.card κ *
        ∫ t, (finiteMean ℝ (fun i ↦ g t (x i)) - ∫ y, g t y ∂P) ^ 2 ∂ν)
        (Measure.pi fun _ : κ ↦ P) ∧
      ∫ x, Fintype.card κ * ∫ t, (finiteMean ℝ (fun i ↦ g t (x i)) - ∫ y, g t y ∂P) ^ 2 ∂ν
        ∂Measure.pi (fun _ : κ ↦ P) = ∫ t, Var[g t; P] ∂ν := by
  obtain ⟨hv, hI⟩ := integrable_prod_sq_finiteMean_sub (κ := κ) hg h2 hi
  refine ⟨hI.integral_prod_left.const_mul _, ?_⟩
  rw [integral_const_mul, integral_integral_swap hI, integral_congr_ae hv, integral_const_mul]
  exact mul_inv_cancel_left₀ (Nat.cast_ne_zero.2 Fintype.card_ne_zero) _

/-- **The square root of a quadratic functional of the empirical process** has the second moment
`∫ Var (g t) dν(t)`. So its mean is at most the square root of this number, and its variance is at
most this number. -/
theorem memLp_sqrt_card_mul_integral_sq_finiteMean_sub (hg : Measurable (uncurry g))
    (h2 : ∀ᵐ t ∂ν, MemLp (g t) 2 P) (hi : Integrable (fun t ↦ Var[g t; P]) ν) :
    let Z (x : κ → X) := √(Fintype.card κ *
      ∫ t, (finiteMean ℝ (fun i ↦ g t (x i)) - ∫ y, g t y ∂P) ^ 2 ∂ν)
    MemLp Z 2 (Measure.pi fun _ : κ ↦ P) ∧
      ∫ x, Z x ^ 2 ∂Measure.pi (fun _ : κ ↦ P) = ∫ t, Var[g t; P] ∂ν ∧
      ∫ x, Z x ∂Measure.pi (fun _ : κ ↦ P) ≤ √(∫ t, Var[g t; P] ∂ν) ∧
      Var[Z; Measure.pi fun _ : κ ↦ P] ≤ ∫ t, Var[g t; P] ∂ν := by
  intro Z
  obtain ⟨hI, hE⟩ := integrable_and_integral_card_mul_integral_sq_finiteMean_sub (κ := κ) hg h2 hi
  have h0 (x : κ → X) : 0 ≤ Fintype.card κ *
      ∫ t, (finiteMean ℝ (fun i ↦ g t (x i)) - ∫ y, g t y ∂P) ^ 2 ∂ν :=
    mul_nonneg (Nat.cast_nonneg _) (integral_nonneg fun _ ↦ sq_nonneg _)
  have hL : MemLp Z 2 (Measure.pi fun _ : κ ↦ P) := memLp_two_sqrt_of_integrable hI (.of_forall h0)
  have hsq : ∫ x, Z x ^ 2 ∂Measure.pi (fun _ : κ ↦ P) = ∫ t, Var[g t; P] ∂ν := by
    simp only [Z, Real.sq_sqrt (h0 _), hE]
  exact ⟨hL, hsq, hE ▸ integral_sqrt_le_sqrt_integral_of_integrable hI (.of_forall h0),
    (variance_le_expectation_sq hL.aestronglyMeasurable).trans_eq hsq⟩

/-- **A quadratic functional of the empirical process is a supremum of linear functionals.** There
are countably many functions `s` with `∫ s² dν ≤ 1` such that, for almost every sample, the square
root of the quadratic functional is the supremum over `s` of `√n` times the sample mean of the
function `y ↦ ∫ s t (g t y - P (g t)) dν(t)`. -/
theorem exists_countable_isLUB_finiteMean_integral_mul [IsSeparable ν] (hg : Measurable (uncurry g))
    (h2 : ∀ᵐ t ∂ν, MemLp (g t) 2 P) (hi : Integrable (fun t ↦ Var[g t; P]) ν) :
    ∃ D : Set (Lp ℝ 2 ν), D.Countable ∧ D.Nonempty ∧ (∀ s ∈ D, ∫ t, s t ^ 2 ∂ν ≤ 1) ∧
      ∀ᵐ x ∂Measure.pi (fun _ : κ ↦ P),
        IsLUB (range fun s : D ↦ √(Fintype.card κ) *
            finiteMean ℝ fun i ↦ ∫ t, s.val t * (g t (x i) - ∫ y, g t y ∂P) ∂ν)
          √(Fintype.card κ * ∫ t, (finiteMean ℝ (fun i ↦ g t (x i)) - ∫ y, g t y ∂P) ^ 2 ∂ν) := by
  obtain ⟨D, hDc, hDn, hD, hlub⟩ := exists_countable_isLUB_integral_mul_eq_sqrt ν
  refine ⟨D, hDc, hDn, hD, ?_⟩
  have hm : Measurable fun p : X × T ↦ g p.2 p.1 - ∫ y, g p.2 y ∂P :=
    (hg.comp measurable_swap).sub
      ((hg.stronglyMeasurable.integral_prod_right (ν := P)).measurable.comp measurable_snd)
  have hone : Integrable (fun p : X × T ↦ (g p.2 p.1 - ∫ y, g p.2 y ∂P) ^ 2) (P.prod ν) := by
    refine (integrable_prod_iff' (hm.pow_const 2).aestronglyMeasurable).2 ⟨?_, ?_⟩
    · filter_upwards [h2] with t ht using (ht.sub (memLp_const _)).integrable_sq
    · refine hi.congr (h2.mono fun t ht ↦ ?_)
      simp only [Real.norm_of_nonneg (sq_nonneg _), variance_eq_integral ht.aemeasurable]
  have hy : ∀ᵐ y ∂P, MemLp (fun t ↦ g t y - ∫ y, g t y ∂P) 2 ν :=
    hone.prod_right_ae.mono fun y hy ↦ (memLp_two_iff_integrable_sq
      (hm.comp measurable_prodMk_left).aestronglyMeasurable).2 hy
  filter_upwards [ae_all_iff.2 fun i ↦
    (measurePreserving_eval (fun _ : κ ↦ P) i).quasiMeasurePreserving.ae hy] with x hx
  have hmean (t : T) : finiteMean ℝ (fun i ↦ g t (x i)) - ∫ y, g t y ∂P =
      (Fintype.card κ : ℝ)⁻¹ * ∑ i, (g t (x i) - ∫ y, g t y ∂P) := by
    rw [← finiteMean_sub_const, finiteMean_eq_inv_smul_sum, smul_eq_mul]
  have hf : MemLp (fun t ↦ finiteMean ℝ (fun i ↦ g t (x i)) - ∫ y, g t y ∂P) 2 ν := by
    simp only [hmean]
    exact (memLp_finsetSum _ fun i _ ↦ hx i).const_mul _
  have hint (s : D) : ∫ t, s.val t * (finiteMean ℝ (fun i ↦ g t (x i)) - ∫ y, g t y ∂P) ∂ν =
      finiteMean ℝ fun i ↦ ∫ t, s.val t * (g t (x i) - ∫ y, g t y ∂P) ∂ν := by
    have h1 (i : κ) : Integrable (fun t ↦ s.val t * (g t (x i) - ∫ y, g t y ∂P)) ν :=
      (Lp.memLp s.val).integrable_mul (hx i)
    simp only [hmean, mul_left_comm _ (Fintype.card κ : ℝ)⁻¹]
    rw [integral_const_mul, finiteMean_eq_inv_smul_sum, smul_eq_mul]
    refine congrArg _ ?_
    simp only [Finset.mul_sum]
    rw [integral_finsetSum _ fun i _ ↦ h1 i]
  have h := (hlub _ hf).mul_left (Real.sqrt_nonneg (Fintype.card κ))
  simp only [hint] at h
  rw [Real.sqrt_mul (Nat.cast_nonneg _)]
  convert h using 1
  ext r
  simp

end ProbabilityTheory
