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
import LeanMachineLearning.ForMathlib.Analysis.Convex.Integral
import LeanMachineLearning.ForMathlib.Probability.Distributions.Poisson.Moments
import LeanMachineLearning.ForMathlib.Probability.Distributions.Poisson.Poincare
import LeanMachineLearning.ForMathlib.Probability.Moments.EVarianceLowerSemicontinuity
import TauCeti.Probability.Distributions.CompoundPoisson.RandomSum
import TauCeti.Probability.Moments.Variance

/-!
# The Poincaré inequality for compound Poisson laws

Let `X = Y₁ + ⋯ + Y_N`, where `N ~ Po(r)` and the jumps `Yᵢ` with law `μ` are independent, in any
commutative monoid. For every measurable `f`,
`Var f(X) ≤ r 𝔼 ∫ (f (X + y) - f X)² μ(dy)`.

The proof conditions on `N`. Given `N = n`, the Efron-Stein inequality bounds the variance by `n`
times the mean variance of `f` in one of the jumps, and the factor `N` turns into `r` and one more
jump by the Chen-Stein identity. The variance of the conditional mean is bounded by the Poincaré
inequality of the Poisson law of `N`. The two bounds add up exactly to the right-hand side.

## Main results

* `ProbabilityTheory.evariance_convolutionPower_le`: the Efron-Stein inequality for a function of a
  sum of `n` independent variables with the same law.
* `ProbabilityTheory.evariance_compoundPoissonMeasure_eq`: the law of total variance.
* `ProbabilityTheory.evariance_compoundPoissonMeasure_le`,
  `ProbabilityTheory.evariance_compoundPoissonMeasure_cond_le`: the Poincaré inequality.
* `ProbabilityTheory.variance_compoundPoissonMeasure_le_of_abs_sub_le`,
  `ProbabilityTheory.variance_prod_poissonMeasure_comp_sum_range_le`: the variance is at most
  `C² r` when one more jump changes the function by at most `C`; under the compound Poisson law, and
  for a Poisson number of independent terms.

## References

* R. van Handel, *Probability in High Dimension*, version of December 2016, Problem 2.12 (d), for a
  finite Lévy measure.
-/

open MeasureTheory Filter TauCeti.Probability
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

/-- **The Efron-Stein inequality for a function of a sum** of `n` independent variables with the law
`μ`: the variance is at most `n` times the mean variance in the last variable. -/
theorem evariance_convolutionPower_le (hf : Measurable f) (n : ℕ) :
    evariance f (μ.convolutionPower n) ≤
      n * ∫⁻ x, evariance (fun y ↦ f (x + y)) μ ∂μ.convolutionPower (n - 1) := by
  induction n generalizing f with
  | zero => simp [evariance_dirac hf]
  | succ n ih =>
    have hW : Measurable fun x ↦ evariance (fun y ↦ f (x + y)) μ :=
      measurable_evariance_prod_right (F := fun p : E × E ↦ f (p.1 + p.2)) (by fun_prop)
    rw [Measure.convolutionPower_succ, Measure.conv, evariance_map (by fun_prop) (by fun_prop)]
    refine (evariance_prod_le (hf.comp measurable_add).aestronglyMeasurable).trans ?_
    rw [Nat.cast_add_one, add_comm (n : ℝ≥0∞), add_mul]
    rw [one_mul, Nat.add_sub_cancel]
    refine add_le_add le_rfl ?_
    rcases n with _ | n
    · simp [fun y ↦ evariance_dirac (f := fun x ↦ f (x + y)) (by fun_prop) 0]
    refine (lintegral_mono fun y ↦ ih (f := fun x ↦ f (x + y)) (by fun_prop)).trans_eq ?_
    rw [lintegral_const_mul' _ _ (ENNReal.natCast_ne_top _), Nat.add_sub_cancel,
      Measure.convolutionPower_succ]
    rw [Measure.conv_comm, Measure.lintegral_conv hW]
    congr with y
    refine lintegral_congr fun x ↦ ?_
    congr with z
    rw [add_comm y x, add_right_comm]

/-- **The law of total variance for a compound Poisson law**, conditioned on the number of jumps. -/
theorem evariance_compoundPoissonMeasure_eq (r : ℝ≥0) (hf : Measurable f) :
    evariance f (compoundPoissonMeasure r μ) =
      ∫⁻ n, evariance f (μ.convolutionPower n) ∂poissonMeasure r +
        evariance (fun n ↦ ∫ x, f x ∂μ.convolutionPower n) (poissonMeasure r) := by
  have hS : Measurable fun z : ℕ × (ℕ → E) ↦ ∑ i ∈ Finset.range z.1, z.2 i :=
    measurable_from_prod_countable_right fun n ↦
      show Measurable fun x : ℕ → E ↦ ∑ i ∈ Finset.range n, x i by fun_prop
  have hlaw (n : ℕ) : μ.convolutionPower n = (Measure.infinitePi fun _ : ℕ ↦ μ).map
      (fun x ↦ ∑ i ∈ Finset.range n, x i) := by
    simpa using (μ.hasLaw_finset_sum_infinitePi_convolutionPower (Finset.range n)).map_eq.symm
  rw [← map_sum_range_prod_poissonMeasure, evariance_map hf.aemeasurable hS.aemeasurable,
    evariance_prod_eq (F := fun z : ℕ × (ℕ → E) ↦ f (∑ i ∈ Finset.range z.1, z.2 i))
      (hf.comp hS).aestronglyMeasurable]
  congr 2 with n
  · rw [hlaw, evariance_map hf.aemeasurable (by fun_prop)]
  · rw [hlaw, integral_map (by fun_prop) hf.aestronglyMeasurable]

/-- The variance plus the squared bias is the mean square distance to a constant. -/
private theorem evariance_add_ofReal_sq {α : Type*} [MeasurableSpace α] {ν : Measure α}
    [IsProbabilityMeasure ν] {u : α → ℝ} (hu : MemLp u 2 ν) (c : ℝ) :
    evariance u ν + ENNReal.ofReal ((∫ a, u a ∂ν - c) ^ 2) =
      ∫⁻ a, ENNReal.ofReal ((u a - c) ^ 2) ∂ν := by
  have h : Integrable (fun a ↦ (u a - c) ^ 2) ν := (hu.sub (memLp_const c)).integrable_sq
  rw [← ofReal_variance hu, ← ENNReal.ofReal_add (variance_nonneg _ _) (sq_nonneg _),
    ← integral_sub_sq_eq_variance_add hu,
    ofReal_integral_eq_lintegral_ofReal h (ae_of_all _ fun a ↦ sq_nonneg _)]

/-- The effect of one more jump on the mean of a bounded function. -/
private theorem ofReal_sq_integral_convolutionPower_succ_sub_le (hf : Measurable f) {C : ℝ}
    (hC : ∀ x, ‖f x‖ ≤ C) (n : ℕ) :
    ENNReal.ofReal ((∫ x, f x ∂μ.convolutionPower (n + 1) - ∫ x, f x ∂μ.convolutionPower n) ^ 2) ≤
      ∫⁻ x, ENNReal.ofReal ((∫ y, f (x + y) ∂μ - f x) ^ 2) ∂μ.convolutionPower n := by
  have h2 : Measurable fun p : E × E ↦ f (p.1 + p.2) := by fun_prop
  have hi : Integrable (fun p : E × E ↦ f (p.1 + p.2)) ((μ.convolutionPower n).prod μ) :=
    .of_bound h2.aestronglyMeasurable C (ae_of_all _ fun p ↦ hC _)
  have hi1 : Integrable f (μ.convolutionPower n) :=
    .of_bound hf.aestronglyMeasurable C (ae_of_all _ hC)
  have hL : MemLp (fun x ↦ ∫ y, f (x + y) ∂μ - f x) 2 (μ.convolutionPower n) := by
    refine .of_bound (h2.stronglyMeasurable.integral_prod_right'.sub
      hf.stronglyMeasurable).aestronglyMeasurable (C + C)
      (ae_of_all _ fun x ↦ (norm_sub_le _ _).trans (add_le_add ?_ (hC x)))
    simpa using norm_integral_le_of_norm_le_const (μ := μ) (f := fun y ↦ f (x + y))
      (ae_of_all _ fun y ↦ hC (x + y))
  rw [Measure.convolutionPower_succ, Measure.conv,
    integral_map (by fun_prop) hf.aestronglyMeasurable]
  rw [integral_prod _ hi, ← integral_sub hi.integral_prod_left hi1,
    ← ofReal_integral_eq_lintegral_ofReal hL.integrable_sq (ae_of_all _ fun x ↦ sq_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (sq_integral_le_integral_sq hL.integrable_sq)

/-- The Poincaré inequality for a bounded function. -/
private theorem evariance_compoundPoissonMeasure_le_of_norm_le (r : ℝ≥0) (hf : Measurable f)
    {C : ℝ} (hC : ∀ x, ‖f x‖ ≤ C) : evariance f (compoundPoissonMeasure r μ) ≤
      r * ∫⁻ x, ∫⁻ y, ENNReal.ofReal ((f (x + y) - f x) ^ 2) ∂μ ∂compoundPoissonMeasure r μ := by
  let V (x : E) : ℝ≥0∞ := evariance (fun y ↦ f (x + y)) μ
  have hV : Measurable V :=
    measurable_evariance_prod_right (F := fun p : E × E ↦ f (p.1 + p.2)) (by fun_prop)
  let D (n : ℕ) : ℝ≥0∞ := ENNReal.ofReal
    ((∫ x, f x ∂μ.convolutionPower (n + 1) - ∫ x, f x ∂μ.convolutionPower n) ^ 2)
  rw [evariance_compoundPoissonMeasure_eq r hf, lintegral_compoundPoissonMeasure]
  calc _ ≤ ∫⁻ n, n * ∫⁻ x, V x ∂μ.convolutionPower (n - 1) ∂poissonMeasure r +
        r * ∫⁻ n, D n ∂poissonMeasure r :=
        add_le_add (lintegral_mono fun n ↦ evariance_convolutionPower_le hf n)
          (evariance_poissonMeasure_le r _)
    _ = r * ∫⁻ n, (∫⁻ x, V x ∂μ.convolutionPower n + D n) ∂poissonMeasure r := by
        rw [lintegral_mul_poissonMeasure r fun n ↦ ∫⁻ x, V x ∂μ.convolutionPower (n - 1),
          lintegral_add_left .of_discrete, mul_add]
        rfl
    _ ≤ _ := by
        refine mul_le_mul_right (lintegral_mono fun n ↦ ?_) _
        have key (x : E) := evariance_add_ofReal_sq (ν := μ) (u := fun y ↦ f (x + y))
          (.of_bound (hf.comp (measurable_const_add x)).aestronglyMeasurable C
            (ae_of_all _ fun y ↦ hC _)) (f x)
        simp only [← key]
        rw [lintegral_add_left hV]
        exact add_le_add le_rfl (ofReal_sq_integral_convolutionPower_succ_sub_le hf hC n)

/-- **The Poincaré inequality for compound Poisson laws.** Let `X` have the compound Poisson law
with the rate `r` and the jump law `μ`, in any commutative monoid. Then for every measurable `f`,
`Var f(X) ≤ r 𝔼 ∫ (f (X + y) - f X)² μ(dy)`. Both sides may be infinite. -/
theorem evariance_compoundPoissonMeasure_le (r : ℝ≥0) (hf : Measurable f) :
    evariance f (compoundPoissonMeasure r μ) ≤
      r * ∫⁻ x, ∫⁻ y, ENNReal.ofReal ((f (x + y) - f x) ^ 2) ∂μ ∂compoundPoissonMeasure r μ := by
  refine evariance_le_of_forall_truncation_le hf.aemeasurable fun k ↦ ?_
  refine (evariance_compoundPoissonMeasure_le_of_norm_le r (by fun_prop) fun x ↦
    abs_max_neg_min_left_le k.cast_nonneg _).trans ?_
  refine mul_le_mul_right (lintegral_mono fun x ↦ lintegral_mono fun y ↦
    ENNReal.ofReal_le_ofReal (sq_le_sq.2 ?_)) _
  grind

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
