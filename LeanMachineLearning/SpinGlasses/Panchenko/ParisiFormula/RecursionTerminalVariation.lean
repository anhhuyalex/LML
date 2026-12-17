/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Panchenko.ParisiFormula.RecursionTiltedMean

/-!
# The Parisi recursion as a function of its terminal function

The tilted mean `𝔼 A(Z r)` along the Parisi recursion is the derivative of the recursion if `ε A` is
added to the terminal function `f`. So every property of the recursion that holds for all terminal
functions gives a property of the tilted means. Here this is used for one property: the recursion
depends only on the measure `∑ p < r, δ p ^ 2 • dirac (ζ p)`, so the same is true for the tilted
means.

## Main declarations

* `SpinGlasses.hasDerivAt_parisiRecursion_add_mul`: the derivative in `ε`.
* `SpinGlasses.parisiRecursionMean_eq_of_forall_sum_eq`: the tilted means depend only on the
  measure.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Asymptotics Filter Topology

namespace SpinGlasses

variable {f A : ℝ → ℝ} {C : ℝ}

/-- A multiple of a bounded function can be added to a function of at most linear growth. -/
private theorem isBigO_add_mul (hO : f =O[⊤] fun x => 1 + |x|) (hC : ∀ x, |A x| ≤ C) (ε : ℝ) :
    (fun x => f x + ε * A x) =O[⊤] fun x => 1 + |x| :=
  hO.add (isBigO_one_add_abs_of_forall_abs_le (C := |ε| * C) fun x => by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hC x) (abs_nonneg ε))

/-- **The first variation in the terminal function:** for a bounded measurable function `A`, the
derivative of the recursion with the terminal function `f + ε A` in `ε` is the mean of `A` along the
tilted chain. The weights `ζ` and the standard deviations `δ` are arbitrary. -/
theorem hasDerivAt_parisiRecursion_add_mul (hf : Measurable f) (hO : f =O[⊤] fun x => 1 + |x|)
    (hA : Measurable A) (hC : ∀ x, |A x| ≤ C) : ∀ (r : ℕ) (ζ δ : ℕ → ℝ) (ε x : ℝ),
      HasDerivAt (fun ε => parisiRecursion (fun x => f x + ε * A x) r ζ δ x)
        (parisiRecursionMean (fun x => f x + ε * A x) A r ζ δ x) ε
  | 0, _, _, ε, x => (hasDerivAt_mul_const (A x)).const_add (f x)
  | r + 1, ζ, δ, ε, x => by
    have hm : ∀ ε, Measurable fun x => f x + ε * A x := fun ε => by fun_prop
    have hO' := isBigO_add_mul hO hC
    have hU := fun ε => measurable_parisiRecursion (hm ε) r (fun p => ζ (p + 1)) fun p => δ (p + 1)
    have hUO := fun ε => isBigO_parisiRecursion (hm ε) (hO' ε) r (fun p => ζ (p + 1))
      fun p => δ (p + 1)
    have hi := integrable_exp_mul_comp_gaussianReal_of_isBigO (hU ε) (hUO ε) (ζ 0) x (δ 0)
    simp only [parisiRecursion_succ, parisiRecursionMean_succ]
    have hp : Measurable fun y => x + δ 0 * y := by fun_prop
    refine hasDerivAt_logMeanExp_of_dominated
      (X := fun ε y => parisiRecursion (fun x => f x + ε * A x) r (fun p => ζ (p + 1))
        (fun p => δ (p + 1)) (x + δ 0 * y))
      (X' := fun ε y => parisiRecursionMean (fun x => f x + ε * A x) A r (fun p => ζ (p + 1))
        (fun p => δ (p + 1)) (x + δ 0 * y)) (Metric.ball_mem_nhds ε one_pos)
      (.of_forall fun ε => ((hU ε).comp hp).aestronglyMeasurable)
      (fun _ => integrable_comp_gaussianReal_of_isBigO (hU ε) (hUO ε) x (δ 0)) hi
      ((measurable_parisiRecursionMean (hm ε) hA r _ _).comp hp).aestronglyMeasurable
      (hi.const_mul (C * Real.exp (|ζ 0| * C))) (.of_forall fun y ε' hε' => ?_)
      (.of_forall fun y ε' _ => hasDerivAt_parisiRecursion_add_mul hf hO hA hC r _ _ ε' _)
    have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
    have hd := abs_parisiRecursion_sub_le (C := C) (hm ε') (hO' ε') (hm ε) (hO' ε) (fun z => by
      rw [add_sub_add_left_eq_sub, ← sub_mul, abs_mul]
      exact (mul_le_mul (Metric.mem_ball.1 hε').le (hC z) (abs_nonneg _) zero_le_one).trans_eq
        (one_mul C)) r (fun p => ζ (p + 1)) (fun p => δ (p + 1)) (x + δ 0 * y)
    rw [mul_assoc, ← Real.exp_add]
    refine mul_le_mul (abs_parisiRecursionMean_le _ hC r _ _ _) (Real.exp_le_exp.2 ?_)
      (Real.exp_pos _).le hC0
    have := (le_abs_self _).trans ((abs_mul (ζ 0) _).trans_le
      (mul_le_mul_of_nonneg_left hd (abs_nonneg (ζ 0))))
    linarith

/-- **The tilted means depend only on the measure `∑ p < r, δ p ^ 2 • dirac (ζ p)`,** for strictly
increasing weights. Levels with the variance `0` have no effect. -/
theorem parisiRecursionMean_eq_of_forall_sum_eq (hf : Measurable f)
    (hO : f =O[⊤] fun x => 1 + |x|) (hA : Measurable A) (hC : ∀ x, |A x| ≤ C) {r r' : ℕ}
    {ζ ζ' δ δ' : ℕ → ℝ} (hζ : StrictMonoOn ζ (Set.Iio r)) (hζ' : StrictMonoOn ζ' (Set.Iio r'))
    (h : ∀ u, ∑ p ∈ Finset.range r, (if ζ p = u then δ p ^ 2 else 0) =
      ∑ p ∈ Finset.range r', (if ζ' p = u then δ' p ^ 2 else 0)) :
    parisiRecursionMean f A r ζ δ = parisiRecursionMean f A r' ζ' δ' := by
  funext x
  have h1 := hasDerivAt_parisiRecursion_add_mul hf hO hA hC r ζ δ 0 x
  have h2 := hasDerivAt_parisiRecursion_add_mul hf hO hA hC r' ζ' δ' 0 x
  have e : ∀ ε, parisiRecursion (fun x => f x + ε * A x) r ζ δ =
      parisiRecursion (fun x => f x + ε * A x) r' ζ' δ' := fun ε =>
    parisiRecursion_eq_of_forall_sum_eq (by fun_prop) (isBigO_add_mul hO hC ε) hζ hζ' h
  simp only [e] at h1
  simpa only [zero_mul, add_zero] using h1.unique h2

end SpinGlasses
