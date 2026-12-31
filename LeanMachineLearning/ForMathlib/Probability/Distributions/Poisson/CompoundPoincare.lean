/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Probability.ProductMeasure
public import TauCeti.Probability.Distributions.CompoundPoisson.Basic
import LeanMachineLearning.ForMathlib.Algebra.Order.Clamp
import LeanMachineLearning.ForMathlib.Analysis.Convex.JointlyConvexBregman
import LeanMachineLearning.ForMathlib.Probability.Distributions.Poisson.CompoundPhiEntropy
import LeanMachineLearning.ForMathlib.Probability.Moments.EVarianceLowerSemicontinuity
import TauCeti.Probability.Distributions.CompoundPoisson.RandomSum

/-!
# The Poincaré inequality for compound Poisson laws

Let `X = Y₁ + ⋯ + Y_N`, where `N ~ Po(r)` and the jumps `Yᵢ` with law `μ` are independent, in any
commutative monoid. For every measurable `f`,
`Var f(X) ≤ r 𝔼 ∫ (f (X + y) - f X)² μ(dy)`.

For a bounded `f` this is the `Φ`-Sobolev inequality of compound Poisson laws for `Φ x = x ^ 2`. A
general `f` is truncated. The Poisson law is the case of jumps of size one.

## Main results

* `ProbabilityTheory.evariance_compoundPoissonMeasure_le`,
  `ProbabilityTheory.evariance_compoundPoissonMeasure_cond_le`: the Poincaré inequality.
* `ProbabilityTheory.evariance_poissonMeasure_le`: the case of the Poisson law.
* `ProbabilityTheory.variance_compoundPoissonMeasure_le_of_abs_sub_le`,
  `ProbabilityTheory.variance_prod_poissonMeasure_comp_sum_range_le`: the variance is at most
  `C² r` when one more jump changes the function by at most `C`; under the compound Poisson law, and
  for a Poisson number of independent terms.

## References

* R. van Handel, *Probability in High Dimension*, version of December 2016, Problem 2.12 (d), for
  the Poisson law and for a finite Lévy measure.
-/

open MeasureTheory Set TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology MeasureTheory

public section

namespace ProbabilityTheory

variable {E : Type*} [MeasurableSpace E] [AddCommMonoid E] [MeasurableAdd₂ E] {μ : Measure E}
  [IsProbabilityMeasure μ] {f : E → ℝ}

omit [AddCommMonoid E] [MeasurableAdd₂ E] in
/-- The variance under a point mass vanishes. -/
private theorem evariance_dirac (hf : Measurable f) (a : E) : evariance f (.dirac a) = 0 := by
  have h : Measurable fun x ↦ ‖f x - f a‖ₑ ^ 2 := by fun_prop
  simp [evariance, integral_dirac' f a hf.stronglyMeasurable, lintegral_dirac' a h]

/-- **The Poincaré inequality for compound Poisson laws.** Let `X` have the compound Poisson law
with the rate `r` and the jump law `μ`, in any commutative monoid. Then for every measurable `f`,
`Var f(X) ≤ r 𝔼 ∫ (f (X + y) - f X)² μ(dy)`. Both sides may be infinite. -/
theorem evariance_compoundPoissonMeasure_le (r : ℝ≥0) (hf : Measurable f) :
    evariance f (compoundPoissonMeasure r μ) ≤
      r * ∫⁻ x, ∫⁻ y, ENNReal.ofReal ((f (x + y) - f x) ^ 2) ∂μ ∂compoundPoissonMeasure r μ := by
  refine evariance_le_of_forall_truncation_le hf.aemeasurable fun k ↦ ?_
  have hm : Measurable fun x ↦ max (-k : ℝ) (min k (f x)) := by fun_prop
  have hb (x : E) : max (-k : ℝ) (min k (f x)) ∈ Icc (-k : ℝ) k :=
    abs_le.1 (abs_max_neg_min_left_le k.cast_nonneg _)
  have h := (hasJointlyConvexBregman_norm_sq (E := ℝ)).ofReal_phiEntropy_compoundPoissonMeasure_le
    (μ := μ) hm.stronglyMeasurable isCompact_Icc (by simp) hb r
  have hL := memLp_of_bounded (ae_of_all (compoundPoissonMeasure r μ) hb) hm.aestronglyMeasurable 2
  simp only [bregmanDiv_norm_sq] at h
  simp only [Real.norm_eq_abs, sq_abs, phiEntropy_sq hL, ofReal_variance hL] at h
  refine h.trans (mul_le_mul_right (lintegral_mono fun x ↦ lintegral_mono fun y ↦
    ENNReal.ofReal_le_ofReal (sq_le_sq.2 ?_)) _)
  grind

/-- **The Poincaré inequality for the Poisson law.** For `π ~ Po(r)` and every function `h` on `ℕ`,
`Var h(π) ≤ r 𝔼 (h (π + 1) - h π)²`. Both sides may be infinite. -/
theorem evariance_poissonMeasure_le (r : ℝ≥0) (h : ℕ → ℝ) :
    evariance h (poissonMeasure r) ≤
      r * ∫⁻ n, ENNReal.ofReal ((h (n + 1) - h n) ^ 2) ∂poissonMeasure r := by
  simpa [compoundPoissonMeasure_dirac_one] using
    evariance_compoundPoissonMeasure_le (μ := .dirac 1) (f := h) r .of_discrete

/-- **Variance under a compound Poisson law for bounded increments**: if one more jump changes `f`
by at most `C`, then the variance of `f` under the compound Poisson law with the rate `r` is at
most `C² r`. -/
theorem variance_compoundPoissonMeasure_le_of_abs_sub_le (r : ℝ≥0) (hf : Measurable f) {C : ℝ}
    (hC : ∀ x, ∀ᵐ y ∂μ, |f (x + y) - f x| ≤ C) :
    Var[f; compoundPoissonMeasure r μ] ≤ C ^ 2 * r := by
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
  refine (evariance_compoundPoissonMeasure_le r hf).trans ?_
  have h : ∫⁻ x, ∫⁻ y, ENNReal.ofReal ((f (x + y) - f x) ^ 2) ∂μ
      ∂compoundPoissonMeasure r μ ≤ ENNReal.ofReal (C ^ 2) := by
    refine lintegral_le_const (ae_of_all _ fun x ↦ lintegral_le_const ?_)
    filter_upwards [hC x] with y hy
    exact ENNReal.ofReal_le_ofReal (sq_le_sq' (abs_le.1 hy).1 (abs_le.1 hy).2)
  refine (mul_le_mul_right h _).trans_eq ?_
  rw [mul_comm, ENNReal.ofReal_mul (sq_nonneg C), ENNReal.ofReal_coe_nnreal]

/-- The sum of a Poisson number of terms `g (x j)`, with independent points `x j` of law `ν`, has
the compound Poisson law whose jumps have the law of `g`. -/
theorem hasLaw_sum_range_comp_compoundPoissonMeasure {X : Type*} [MeasurableSpace X]
    (ν : Measure X) [IsProbabilityMeasure ν] {g : X → E} (hg : Measurable g) (r : ℝ≥0) :
    HasLaw (fun p : ℕ × (ℕ → X) ↦ ∑ j ∈ Finset.range p.1, g (p.2 j))
      (compoundPoissonMeasure r (ν.map g))
      ((poissonMeasure r).prod (Measure.infinitePi fun _ : ℕ ↦ ν)) := by
  have hS : Measurable fun p : ℕ × (ℕ → E) ↦ ∑ j ∈ Finset.range p.1, p.2 j :=
    measurable_from_prod_countable_right fun n ↦
      show Measurable fun x : ℕ → E ↦ ∑ j ∈ Finset.range n, x j by fun_prop
  have hP : MeasurePreserving (Prod.map id fun (x : ℕ → X) j ↦ g (x j))
      ((poissonMeasure r).prod (Measure.infinitePi fun _ : ℕ ↦ ν))
      ((poissonMeasure r).prod (Measure.infinitePi fun _ : ℕ ↦ ν.map g)) :=
    (MeasurePreserving.id _).prod
      ⟨by fun_prop, Measure.infinitePi_map_pi (fun _ ↦ ν) fun _ ↦ hg⟩
  refine ⟨(hS.comp hP.measurable).aemeasurable, ?_⟩
  rw [← map_sum_range_prod_poissonMeasure, ← hP.map_eq, Measure.map_map hS hP.measurable]
  rfl

/-- **Variance of a function of a Poisson sum with bounded increments**: let `x j` be independent
points of law `ν` and `K ~ Po(r)` independent of them. If one more term `g t` changes `f` by at
most `C`, then `Var f(∑_{j < K} g (x j)) ≤ C² r`. This uses that all terms have the same law. -/
theorem variance_prod_poissonMeasure_comp_sum_range_le {X : Type*} [MeasurableSpace X]
    (ν : Measure X) [IsProbabilityMeasure ν] {g : X → E} (hg : Measurable g) (r : ℝ≥0)
    (hf : Measurable f) {C : ℝ} (hC : ∀ x, ∀ᵐ t ∂ν, |f (x + g t) - f x| ≤ C) :
    Var[fun p : ℕ × (ℕ → X) ↦ f (∑ j ∈ Finset.range p.1, g (p.2 j));
      (poissonMeasure r).prod (Measure.infinitePi fun _ : ℕ ↦ ν)] ≤ C ^ 2 * r := by
  have hX := hasLaw_sum_range_comp_compoundPoissonMeasure ν hg r
  refine (variance_map hf.aemeasurable hX.aemeasurable).symm.trans_le ?_
  rw [hX.map_eq]
  exact variance_compoundPoissonMeasure_le_of_abs_sub_le r hf fun x ↦
    (ae_map_iff hg.aemeasurable (measurableSet_le (by fun_prop) measurable_const)).2 (hC x)

/-- **The Poincaré inequality for the compound Poisson law with a finite jump measure `ν`**, which
gives the rate `ν univ` and the normalized jump law. The jump measure may be zero. -/
theorem evariance_compoundPoissonMeasure_cond_le (ν : Measure E) [IsFiniteMeasure ν]
    (hf : Measurable f) :
    evariance f (compoundPoissonMeasure (ν .univ).toNNReal (cond ν .univ)) ≤
      ∫⁻ x, ∫⁻ y, ENNReal.ofReal ((f (x + y) - f x) ^ 2) ∂ν
        ∂compoundPoissonMeasure (ν .univ).toNNReal (cond ν .univ) := by
  by_cases h0 : ν .univ = 0
  · simp [h0, evariance_dirac hf]
  have := cond_isProbabilityMeasure h0
  refine (evariance_compoundPoissonMeasure_le _ hf).trans_eq ?_
  rw [ENNReal.coe_toNNReal (measure_ne_top _ _),
    ← lintegral_const_mul' _ _ (measure_ne_top _ _)]
  refine lintegral_congr fun x ↦ ?_
  rw [cond, Measure.restrict_univ, lintegral_smul_measure, smul_eq_mul]
  rw [← mul_assoc, ENNReal.mul_inv_cancel h0 (measure_ne_top _ _), one_mul]

end ProbabilityTheory
