/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.SpinGlasses.Panchenko.SpinDistributions.GaussianCascadePairMoment
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.CascadeStepPath
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.FieldOverlapPath
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.MagnetizationFieldFunctional
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.Tanh
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.FieldFunctionalVariation
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.PartitionInvariantVariation
import LeanMachineLearning.ForMathlib.Analysis.Normed.LipschitzGrowth
import LeanMachineLearning.SpinGlasses.Panchenko.RuelleCascade.GhirlandaGuerra
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.StepPathRefinement

/-!
# The second moments of a cascade field as a spin average

Tilt a Ruelle cascade by independent spins `±1` in Gaussian fields on the leaves with the
covariance `h (α ∧ β)`, plus an external field `e`. After the average over the spins the density is
a product of `cosh`, and the mean of a spin is `tanh` of its field. The density may also contain
the exponential of a multiple `b` of each field. This only changes the external field, from `e` to
`e + b (h r - ∫₀¹ h)`; the next lines are for `b = 0`. This file proves that the
average of the product of the means of one spin at two replicas, with a weight `D` of the overlap,
is `∫₀¹ D(q) ρ_h`. Here `q` is the overlap path of the cascade, and `ρ_h` is the path of the second
moments of `h` with the external field `e`. The mean of a spin is the slope at `e` of the recursion
of `log cosh` along `h`.

## Main results

* `SpinGlasses.fieldDerivSecondMomentWithField_cascade`: the second moments of the field path of a
  cascade.
* `SpinGlasses.integral_stepPath_mul_stepPathVariation_cascade`: the integral as a sum over levels.
* `SpinGlasses.integral_cascade_overlap_eq_integral_stepPath`: the mean of a function of the
  overlap.
* `SpinGlasses.sum_mul_sq_sqrt_sub_eq_sub_integral_stepPath`: the shift `h r - ∫₀¹ h` that belongs
  to `b`.
* `SpinGlasses.integral_cascade_tilt_cosh_pair_eq`: the average for two spins.
* `SpinGlasses.integral_cascade_tilt_cosh_mean_eq`: the average for one spin.

## References

* OpenAI, *The free energy of the Ising random perceptron*, 2026, proof of Proposition 7.2.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace SpinGlasses

variable {r : ℕ} {ζ h q : ℕ → ℝ}

/-- The first level of the step path of a cascade has the variance `0`, so the second moment of the
field path at level `p + 1` is the one at level `p` of the recursion with `r` levels. -/
theorem fieldDerivSecondMomentWithField_cascade {p : ℕ} (hp : p ≤ r) (e : ℝ) :
    fieldDerivSecondMomentWithField e (r + 1) cascadePartition[r, ζ] (fun i => h (i - 1)) (p + 1) =
      parisiDerivSecondMoment (fun x => Real.log (Real.cosh x)) r ζ
        (fun p => √(h (p + 1) - h p)) p e := by
  rw [fieldDerivSecondMomentWithField_def, parisiDerivSecondMoment_succ_of_eq_zero _ _ _ (by simp)]
  exact congrFun (parisiDerivSecondMoment_congr _ hp (fun i hi => by simp [Nat.succ_le_of_lt hi])
    fun i hi => by simp) e

/-- The integral of `D(q) ρ_h` over `[0, 1]` is a sum over the levels of the cascade, where `ρ_h` is
the path of the second moments of `h` with the external field `e`. -/
theorem integral_stepPath_mul_stepPathVariation_cascade (hζ0 : ∀ p < r, 0 < ζ p)
    (hζ1 : ∀ p < r, ζ p < 1) (hmono : StrictMonoOn ζ (Set.Iio r))
    (hh : MonotoneOn h (Set.Iic r)) (hh0 : h 0 = 0) (hq : MonotoneOn q (Set.Iic r)) (hq0 : q 0 = 0)
    (D : ℝ → ℝ) (e : ℝ) :
    ∫ u in (0 : ℝ)..1, D (stepPath (r + 1) cascadePartition[r, ζ] (fun i => q (i - 1)) u) *
        stepPathVariation (fieldDerivSecondMomentWithField e) (r + 1) cascadePartition[r, ζ]
          (fun i => h (i - 1)) u =
      ∑ p : Fin (r + 1), ((if p.val < r then ζ p.val else 1) -
        (if p.val = 0 then 0 else ζ (p.val - 1))) * (D (q p) *
          parisiDerivSecondMoment (fun x => Real.log (Real.cosh x)) r ζ
            (fun p => √(h (p + 1) - h p)) p e) := by
  obtain ⟨h1, h2, -⟩ := log_cosh_sub_const_derivative_bounds 0
  simp only [sub_zero] at h1 h2
  have hH := isStepPath_cascade hζ0 hζ1 hmono hh hh0
  have hQ := isStepPath_cascade hζ0 hζ1 hmono hq hq0
  have hR := hH.of_le_succ (ρ := fieldDerivSecondMomentWithField e (r + 1) cascadePartition[r, ζ]
    fun i => h (i - 1)) (fun p => parisiDerivSecondMoment_nonneg _ _ _ _ _ _) fun p hp =>
      parisiDerivSecondMoment_le_succ h1 h2 hp _ _ _
  have key := hH.integral_eq_sum (j := 0)
    (g := fun u => D (stepPath (r + 1) cascadePartition[r, ζ] (fun i => q (i - 1)) u) *
      stepPathVariation (fieldDerivSecondMomentWithField e) (r + 1) cascadePartition[r, ζ]
          (fun i => h (i - 1)) u)
    (c := fun i => D (q i) * parisiDerivSecondMoment (fun x => Real.log (Real.cosh x)) r ζ
      (fun p => √(h (p + 1) - h p)) i e)
    (fun i hi u hu => by
      rw [hQ.stepPath_of_mem_Ico hi hu, stepPathVariation_def, hR.stepPath_of_mem_Ico hi hu]
      simp [fieldDerivSecondMomentWithField_cascade (Nat.lt_succ_iff.1 hi)]) (Nat.zero_le _)
  rw [← Finset.range_eq_Ico, Finset.sum_range] at key
  refine key.trans (Finset.sum_congr rfl fun p _ => ?_)
  congr 1
  have hp := Nat.lt_succ_iff.1 p.isLt
  simp [hp]

/-- **The overlap path of a cascade computes the means of functions of the overlap.** The average of
`D(q(k ∧ l))` over two different replicas of the cascade is `∫₀¹ D(q u) du`. -/
theorem integral_cascade_overlap_eq_integral_stepPath (hζ0 : ∀ p < r, 0 < ζ p)
    (hζ1 : ∀ p < r, ζ p < 1) (hmono : StrictMonoOn ζ (Set.Iio r))
    (hq : MonotoneOn q (Set.Iic r)) (hq0 : q 0 = 0)
    {G : ((Σ p : ℕ, Fin p → ℕ) → ℕ → ℝ≥0∞) → Measure (Fin r → ℕ)} [∀ u, IsProbabilityMeasure (G u)]
    (hGm : Measurable G)
    (hG : ∀ᵐ u ∂cascadeLaw(ζ), ∀ α, G u {α} = (∏ i, leafLabel u α i) / ∑' β : Fin r → ℕ,
      ∏ i, leafLabel u β i)
    {K : Type*} [Fintype K] (D : ℝ → ℝ) {k l : K} (hkl : k ≠ l) :
    ∫ u, ∫ σ : K → Fin r → ℕ, D (q (Fin.prefixOverlap (σ k) (σ l)))
        ∂Measure.pi (fun _ => G u) ∂cascadeLaw(ζ) =
      ∫ u in (0 : ℝ)..1, D (stepPath (r + 1) cascadePartition[r, ζ] (fun i => q (i - 1)) u) := by
  have hQ := isStepPath_cascade hζ0 hζ1 hmono hq hq0
  have e := hQ.integral_eq_sum (j := 0)
    (g := fun u => D (stepPath (r + 1) cascadePartition[r, ζ] (fun i => q (i - 1)) u))
    (c := fun i => D (q i)) (fun i hi u hu => by rw [hQ.stepPath_of_mem_Ico hi hu]; simp)
    (Nat.zero_le _)
  rw [← Finset.range_eq_Ico, Finset.sum_range] at e
  rw [integral_integral_cascade_pair_eq_sum hζ0 hζ1 hmono HasLaw.id hGm hG hkl fun p => D (q p)]
  refine Eq.trans (Finset.sum_congr rfl fun p _ => ?_) e.symm
  have hp := Nat.lt_succ_iff.1 p.isLt
  simp [hp]

/-- **The weighted sum of the variances of a cascade** is the total variance minus the mean of the
overlap, `h r - ∫₀¹ h`. An affine term in the terminal function shifts the starting point of the
recursion by a multiple of this number. -/
theorem sum_mul_sq_sqrt_sub_eq_sub_integral_stepPath (hζ0 : ∀ p < r, 0 < ζ p)
    (hζ1 : ∀ p < r, ζ p < 1) (hmono : StrictMonoOn ζ (Set.Iio r)) (hh : MonotoneOn h (Set.Iic r))
    (hh0 : h 0 = 0) :
    ∑ p ∈ Finset.range r, ζ p * √(h (p + 1) - h p) ^ 2 =
      h r - ∫ u in (0 : ℝ)..1, stepPath (r + 1) cascadePartition[r, ζ] (fun i => h (i - 1)) u := by
  have key := (isStepPath_cascade hζ0 hζ1 hmono hh hh0).sum_weight_mul_sub
  rw [Finset.sum_range_succ'] at key
  simp only [ite_true, zero_mul, add_zero, Nat.add_sub_cancel] at key
  rw [← key]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hp := Finset.mem_range.1 hp
  rw [Real.sq_sqrt (sub_nonneg.2 (hh hp.le hp p.le_succ))]
  simp [Nat.succ_le_of_lt hp]

/-- The field functional of the path of a cascade as a recursion with `r` levels. -/
theorem isingFieldFunctionalWithField_cascade (ζ h : ℕ → ℝ) (e : ℝ) :
    isingFieldFunctionalWithField (r + 1) cascadePartition[r, ζ] (fun i => h (i - 1)) e =
      parisiRecursion (fun x => Real.log (Real.cosh x)) r ζ (fun p => √(h (p + 1) - h p)) e -
        h r / 2 := by
  rw [isingFieldFunctionalWithField_def, parisiRecursion_succ_of_eq_zero _ _ _ (by simp),
    Nat.add_sub_cancel]
  exact congrArg (· - h r / 2) (congrFun (parisiRecursion_congr _
    (fun i hi => by simp [Nat.succ_le_of_lt hi]) fun i hi => by simp) e)

/-- The density of one field, with the normalization that is `1` at the field `0`. -/
private theorem exp_log_cosh_add_affine (b e x : ℝ) :
    Real.exp (Real.log (Real.cosh (e + x)) + (b * (e + x) + -(b * e))) =
      Real.cosh (e + x) * Real.exp (b * x) := by
  rw [Real.exp_add, Real.exp_log (Real.cosh_pos _)]
  ring_nf

/-- **The second moments of the field are a spin average** (OpenAI, proof of Proposition 7.2, for
`e = 0` and `b = 0`). For independent fields `i` with the covariance `h (α ∧ β)`, tilt the cascade
by the product of `cosh (e + field i) * exp (b * field i)`. The average of
`D(q(k ∧ l)) tanh(e + field i at k) tanh(e + field i at l)` over two different replicas is
`∫₀¹ D(q u) ρ_h(u) du`, where `ρ_h` is the path of the second moments of `h` with the external
field `e + b (h r - ∫₀¹ h)`. -/
theorem integral_cascade_tilt_cosh_pair_eq (hζ0 : ∀ p < r, 0 < ζ p)
    (hζ1 : ∀ p < r, ζ p < 1) (hmono : StrictMonoOn ζ (Set.Iio r))
    (hh : MonotoneOn h (Set.Iic r)) (hh0 : h 0 = 0) (hq : MonotoneOn q (Set.Iic r)) (hq0 : q 0 = 0)
    {G : ((Σ p : ℕ, Fin p → ℕ) → ℕ → ℝ≥0∞) → Measure (Fin r → ℕ)} [∀ u, IsProbabilityMeasure (G u)]
    (hGm : Measurable G)
    (hG : ∀ᵐ u ∂cascadeLaw(ζ), ∀ α, G u {α} = (∏ i, leafLabel u α i) / ∑' β : Fin r → ℕ,
      ∏ i, leafLabel u β i)
    {K ι : Type*} [Fintype K] [Fintype ι] (D : ℝ → ℝ) (e b : ℝ) {k l : K} (hkl : k ≠ l) (i : ι) :
    ∫ u, ∫ ℓ, (∫ α, ∏ i, (Real.cosh (e + ∑ p : Fin r, √(h (p + 1) - h p) * leafLabel ℓ α p i) *
          Real.exp (b * ∑ p : Fin r, √(h (p + 1) - h p) * leafLabel ℓ α p i))
          ∂G u)⁻¹ ^ Fintype.card K *
        ∫ σ : K → Fin r → ℕ, D (q (Fin.prefixOverlap (σ k) (σ l))) *
            (Real.tanh (e + ∑ p : Fin r, √(h (p + 1) - h p) * leafLabel ℓ (σ k) p i) *
              Real.tanh (e + ∑ p : Fin r, √(h (p + 1) - h p) * leafLabel ℓ (σ l) p i)) *
          ∏ k, ∏ i, (Real.cosh (e + ∑ p : Fin r, √(h (p + 1) - h p) * leafLabel ℓ (σ k) p i) *
            Real.exp (b * ∑ p : Fin r, √(h (p + 1) - h p) * leafLabel ℓ (σ k) p i))
            ∂Measure.pi (fun _ => G u)
      ∂labelLaw(fun _ => Measure.pi fun _ : ι => gaussianReal 0 1) ∂cascadeLaw(ζ) =
    ∫ u in (0 : ℝ)..1, D (stepPath (r + 1) cascadePartition[r, ζ] (fun i => q (i - 1)) u) *
        stepPathVariation (fieldDerivSecondMomentWithField
          (e + b * (h r - ∫ u in (0 : ℝ)..1,
            stepPath (r + 1) cascadePartition[r, ζ] (fun i => h (i - 1)) u)))
          (r + 1) cascadePartition[r, ζ] (fun i => h (i - 1)) u := by
  obtain ⟨h1, h2, -⟩ := log_cosh_sub_const_derivative_bounds 0
  simp only [sub_zero] at h1 h2
  have hL := Real.lipschitzWith_log_cosh
  have key := integral_cascade_tilt_gaussian_pair_eq hζ0 hζ1 hmono hGm hG
    (hL.add_affine b (-(b * e))) (fun p => √(h (p + 1) - h p)) (K := K) (fun _ : ι => e)
    (measurable_deriv _) h2 (fun p => D (q p)) k l i
  have hmom := parisiRecursionMean_sq_deriv_eq_parisiDerivSecondMoment h1 h2 r ζ
    (fun p => √(h (p + 1) - h p))
  simp only [Real.deriv_log_cosh] at hmom
  have hshift (p : Fin (r + 1)) := (parisiRecursionMean_sq_parisiRecursionMean_add_affine
    hL.continuous.measurable hL.isBigO_one_add_abs Real.tanh b (-(b * e))
    (Nat.lt_succ_iff.1 p.is_lt) ζ (fun p => √(h (p + 1) - h p)) e).trans (hmom p _)
  simp only [sum_mul_sq_sqrt_sub_eq_sub_integral_stepPath hζ0 hζ1 hmono hh hh0] at hshift
  simp only [Real.exp_sum, exp_log_cosh_add_affine, Real.deriv_log_cosh, hshift] at key
  rw [key, integral_stepPath_mul_stepPathVariation_cascade hζ0 hζ1 hmono hh hh0 hq hq0,
    integral_integral_cascade_pair_eq_sum hζ0 hζ1 hmono HasLaw.id hGm hG hkl (fun p => D (q p) *
      parisiDerivSecondMoment (fun x => Real.log (Real.cosh x)) r ζ
        (fun p => √(h (p + 1) - h p)) p
        (e + b * (h r - ∫ u in (0 : ℝ)..1,
          stepPath (r + 1) cascadePartition[r, ζ] (fun i => h (i - 1)) u)))]
  simp only [smul_eq_mul]

/-- **The slope of the recursion is the mean of a spin.** Tilt the cascade by the product of
`cosh (e + field i) * exp (b * field i)`. The average of `tanh(e + field i)` is the derivative of
the recursion of `log cosh` along the path `h` at the starting point
`e + b (h r - ∫₀¹ h)`. -/
theorem integral_cascade_tilt_cosh_mean_eq (hζ0 : ∀ p < r, 0 < ζ p)
    (hζ1 : ∀ p < r, ζ p < 1) (hmono : StrictMonoOn ζ (Set.Iio r))
    (hh : MonotoneOn h (Set.Iic r)) (hh0 : h 0 = 0)
    {G : ((Σ p : ℕ, Fin p → ℕ) → ℕ → ℝ≥0∞) → Measure (Fin r → ℕ)} [∀ u, IsProbabilityMeasure (G u)]
    (hGm : Measurable G)
    (hG : ∀ᵐ u ∂cascadeLaw(ζ), ∀ α, G u {α} = (∏ i, leafLabel u α i) / ∑' β : Fin r → ℕ,
      ∏ i, leafLabel u β i)
    {K ι : Type*} [Fintype K] [Fintype ι] (e b : ℝ) (k : K) (i : ι) :
    ∫ u, ∫ ℓ, (∫ α, ∏ i, (Real.cosh (e + ∑ p : Fin r, √(h (p + 1) - h p) * leafLabel ℓ α p i) *
          Real.exp (b * ∑ p : Fin r, √(h (p + 1) - h p) * leafLabel ℓ α p i))
          ∂G u)⁻¹ ^ Fintype.card K *
        ∫ σ : K → Fin r → ℕ,
          Real.tanh (e + ∑ p : Fin r, √(h (p + 1) - h p) * leafLabel ℓ (σ k) p i) *
          ∏ k, ∏ i, (Real.cosh (e + ∑ p : Fin r, √(h (p + 1) - h p) * leafLabel ℓ (σ k) p i) *
            Real.exp (b * ∑ p : Fin r, √(h (p + 1) - h p) * leafLabel ℓ (σ k) p i))
            ∂Measure.pi (fun _ => G u)
      ∂labelLaw(fun _ => Measure.pi fun _ : ι => gaussianReal 0 1) ∂cascadeLaw(ζ) =
    deriv (parisiRecursion (fun x => Real.log (Real.cosh x)) (r + 1) cascadePartition[r, ζ]
      fun i => √(h (i + 1 - 1) - h (i - 1)))
        (e + b * (h r - ∫ u in (0 : ℝ)..1,
            stepPath (r + 1) cascadePartition[r, ζ] (fun i => h (i - 1)) u)) := by
  obtain ⟨h1, h2, -⟩ := log_cosh_sub_const_derivative_bounds 0
  simp only [sub_zero] at h1 h2
  have hL := Real.lipschitzWith_log_cosh
  have key := integral_cascade_tilt_gaussian_mean_eq hζ0 hζ1 hmono hGm hG
    (hL.add_affine b (-(b * e))) (fun p => √(h (p + 1) - h p)) (K := K) (fun _ : ι => e)
    (measurable_deriv _) h2 k i
  simp only [Real.exp_sum, exp_log_cosh_add_affine, Real.deriv_log_cosh,
    parisiRecursionMean_terminal_add_affine hL.continuous.measurable hL.isBigO_one_add_abs,
    sum_mul_sq_sqrt_sub_eq_sub_integral_stepPath hζ0 hζ1 hmono hh hh0] at key
  rw [key, (deriv_parisiRecursion h1 h2 _ _ _).2.2,
    parisiRecursionMean_succ_of_eq_zero _ _ _ _ (by simp), Real.deriv_log_cosh]
  exact congrFun (parisiRecursionMean_congr _ _ (fun i hi => by simp [Nat.succ_le_of_lt hi])
    fun i hi => by simp) _

end SpinGlasses
