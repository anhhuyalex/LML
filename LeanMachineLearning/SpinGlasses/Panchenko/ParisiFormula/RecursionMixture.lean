/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Moments.LogMeanExp.LogMeanExpComm
public import LeanMachineLearning.SpinGlasses.Panchenko.ParisiFormula.WeightedGaussianRecursion
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.ChangeOfVariables

/-!
# The Parisi recursion of a mixture

Let `f i` be functions with a finite set of indices `i`, and let `ν` be a probability measure on the
indices. If the weights of the recursion are nondecreasing and at most `t`, then the mixture
`F = t⁻¹ log ∫ exp (t f i) dν(i)` of the functions has a larger value of the recursion than the same
mixture of the values, and also a larger one than the mean of the values:

`∫ (recursion of f i) dν(i) ≤ recursion of F`.

For `t = 1` this says that the recursion of `log φ` is a concave function of `φ > 0`. Together with
the convexity of the recursion in `f` it controls the second differences in every direction.

The proof goes up through the levels. Two log-mean-exponentials with the same weight commute, and
the weight for the mixture may be lowered at every step, because the log-mean-exponential is
nondecreasing in the weight.

## Main results

* `SpinGlasses.logMeanExp_parisiRecursion_le`: the bound with any weight below those of the
  recursion.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Asymptotics Set

namespace SpinGlasses

variable {Λ : Type*} [Finite Λ] [MeasurableSpace Λ] [MeasurableSingletonClass Λ] {ν : Measure Λ}
  [IsProbabilityMeasure ν] {f : Λ → ℝ → ℝ} {F : ℝ → ℝ}

/-- **The recursion of a mixture is at least the mixture of the recursions.** Let the weights
`s ≤ ζ 0 ≤ … ≤ ζ (r - 1) ≤ t` be nondecreasing. If the log-mean-exponential of `i ↦ f i x` over `ν`
with the weight `t` is at most `F x` for every `x`, then the log-mean-exponential of the values of
the recursion with the weight `s` is at most the value for `F`. -/
theorem logMeanExp_parisiRecursion_le (hf : ∀ i, f i ∈ measurableLinearGrowth)
    (hF : F ∈ measurableLinearGrowth) {t : ℝ} (h : ∀ x, logMeanExp (f · x) ν t ≤ F x) :
    ∀ {r : ℕ} {ζ : ℕ → ℝ} {s : ℝ} (δ : ℕ → ℝ), MonotoneOn ζ (Iio r) → (∀ p < r, s ≤ ζ p) →
      (∀ p < r, ζ p ≤ t) → s ≤ t → ∀ x,
        logMeanExp (fun i => parisiRecursion (f i) r ζ δ x) ν s ≤ parisiRecursion F r ζ δ x
  | 0, ζ, s, δ, _, _, _, hst, x =>
    (monotoneOn_logMeanExp .of_finite Integrable.of_finite Integrable.of_finite hst).trans (h x)
  | r + 1, ζ, s, δ, hζ, hs, ht, _, x => by
    have hm := fun {g : ℝ → ℝ} (hg : g ∈ measurableLinearGrowth) =>
      measurable_parisiRecursion hg.1 r (fun p => ζ (p + 1)) fun p => δ (p + 1)
    have hO := fun {g : ℝ → ℝ} (hg : g ∈ measurableLinearGrowth) =>
      isBigO_parisiRecursion hg.1 hg.2 r (fun p => ζ (p + 1)) fun p => δ (p + 1)
    have h0 := fun {g : ℝ → ℝ} (hg : g ∈ measurableLinearGrowth) =>
      integrable_comp_gaussianReal_of_isBigO (hm hg) (hO hg) x (δ 0)
    have h1 := fun {g : ℝ → ℝ} (hg : g ∈ measurableLinearGrowth) =>
      integrable_exp_mul_comp_gaussianReal_of_isBigO (hm hg) (hO hg) (ζ 0) x (δ 0)
    have ih := fun y => logMeanExp_parisiRecursion_le hf hF h (r := r) (s := ζ 0)
      (fun p => δ (p + 1)) (fun p hp q hq hpq => hζ (mem_Iio.2 (Nat.succ_lt_succ hp))
        (mem_Iio.2 (Nat.succ_lt_succ hq)) (Nat.succ_le_succ hpq))
      (fun p hp => hζ (mem_Iio.2 r.succ_pos) (mem_Iio.2 (Nat.succ_lt_succ hp)) (Nat.zero_le _))
      (fun p hp => ht _ (Nat.succ_lt_succ hp)) (ht 0 r.succ_pos) (x + δ 0 * y)
    simp only [parisiRecursion_succ]
    refine (monotoneOn_logMeanExp .of_finite Integrable.of_finite Integrable.of_finite
      (hs 0 r.succ_pos)).trans ?_
    rw [logMeanExp_comm_of_finite (fun _ i => h0 (hf i)) fun i => h1 (hf i)]
    have h2 := (integrable_uncurry_of_finite (ρ := ν) fun i => h1 (hf i)).integral_prod_right
    refine logMeanExp_le_logMeanExp (fun h => ?_) ?_ (fun _ => h0 hF) (h1 hF) (ae_of_all _ ih)
    · simp only [h, logMeanExp_zero]
      exact (integrable_uncurry_of_finite (ρ := ν) fun i => h0 (hf i)).integral_prod_right
    · simpa only [exp_mul_logMeanExp Integrable.of_finite, Function.uncurry_apply_pair] using h2

end SpinGlasses
