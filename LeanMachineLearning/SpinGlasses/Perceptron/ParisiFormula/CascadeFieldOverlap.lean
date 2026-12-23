/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Panchenko.SpinDistributions.GaussianCascadePairMoment
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.CascadeStepPath
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.FieldOverlapPath

/-!
# The overlap path of a cascade field as a spin average

Tilt a Ruelle cascade by independent spins `±1` in Gaussian fields on the leaves with the
covariance `h (α ∧ β)`. After the average over the spins the density is a product of `cosh`, and
the mean of a spin is `tanh` of its field. This file proves that the average of the product of the
means of one spin at two replicas, with a weight `D` of the overlap, is `∫₀¹ D(q) ρ_h`. Here `q` is
the overlap path of the cascade, and `ρ_h` is the overlap path of the field `h`.

## Main results

* `SpinGlasses.fieldDerivSecondMoment_cascade`: the second moments of the field path of a cascade.
* `SpinGlasses.integral_stepPath_mul_fieldOverlapPath_cascade`: the integral as a sum over levels.
* `SpinGlasses.integral_cascade_overlap_eq_integral_stepPath`: the mean of a function of the overlap.
* `SpinGlasses.integral_cascade_tilt_cosh_pair_eq_integral_fieldOverlapPath`: the spin average.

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
theorem fieldDerivSecondMoment_cascade {p : ℕ} (hp : p ≤ r) :
    fieldDerivSecondMoment (r + 1) cascadePartition[r, ζ] (fun i => h (i - 1)) (p + 1) =
      parisiDerivSecondMoment (fun x => Real.log (Real.cosh x)) r ζ
        (fun p => √(h (p + 1) - h p)) p 0 := by
  rw [fieldDerivSecondMoment_def, parisiDerivSecondMoment_succ_of_eq_zero _ _ _ (by simp)]
  exact congrFun (parisiDerivSecondMoment_congr _ hp (fun i hi => by simp [Nat.succ_le_of_lt hi])
    fun i hi => by simp) 0

/-- The integral of `D(q) ρ_h` over `[0, 1]` is a sum over the levels of the cascade. -/
theorem integral_stepPath_mul_fieldOverlapPath_cascade (hζ0 : ∀ p < r, 0 < ζ p)
    (hζ1 : ∀ p < r, ζ p < 1) (hmono : StrictMonoOn ζ (Set.Iio r))
    (hh : MonotoneOn h (Set.Iic r)) (hh0 : h 0 = 0) (hq : MonotoneOn q (Set.Iic r)) (hq0 : q 0 = 0)
    (D : ℝ → ℝ) :
    ∫ u in (0 : ℝ)..1, D (stepPath (r + 1) cascadePartition[r, ζ] (fun i => q (i - 1)) u) *
        fieldOverlapPath (r + 1) cascadePartition[r, ζ] (fun i => h (i - 1)) u =
      ∑ p : Fin (r + 1), ((if p.val < r then ζ p.val else 1) -
        (if p.val = 0 then 0 else ζ (p.val - 1))) * (D (q p) *
          parisiDerivSecondMoment (fun x => Real.log (Real.cosh x)) r ζ
            (fun p => √(h (p + 1) - h p)) p 0) := by
  have hH := isStepPath_cascade hζ0 hζ1 hmono hh hh0
  have hQ := isStepPath_cascade hζ0 hζ1 hmono hq hq0
  have e := hH.integral_eq_sum (j := 0)
    (g := fun u => D (stepPath (r + 1) cascadePartition[r, ζ] (fun i => q (i - 1)) u) *
      fieldOverlapPath (r + 1) cascadePartition[r, ζ] (fun i => h (i - 1)) u)
    (c := fun i => D (q i) * parisiDerivSecondMoment (fun x => Real.log (Real.cosh x)) r ζ
      (fun p => √(h (p + 1) - h p)) i 0)
    (fun i hi u hu => by
      rw [hQ.stepPath_of_mem_Ico hi hu, fieldOverlapPath_of_mem_Ico hH hi hu,
        fieldDerivSecondMoment_cascade (Nat.lt_succ_iff.1 hi)]
      simp) (Nat.zero_le _)
  rw [← Finset.range_eq_Ico, Finset.sum_range] at e
  refine e.trans (Finset.sum_congr rfl fun p _ => ?_)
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

/-- **The overlap path of the field is a spin average** (OpenAI, proof of Proposition 7.2). For
independent fields `i` with the covariance `h (α ∧ β)`, tilt the cascade by the product of
`cosh (field i)`. The average of `D(q(k ∧ l)) tanh(field i at k) tanh(field i at l)` over two
different replicas is `∫₀¹ D(q u) ρ_h(u) du`. -/
theorem integral_cascade_tilt_cosh_pair_eq_integral_fieldOverlapPath (hζ0 : ∀ p < r, 0 < ζ p)
    (hζ1 : ∀ p < r, ζ p < 1) (hmono : StrictMonoOn ζ (Set.Iio r))
    (hh : MonotoneOn h (Set.Iic r)) (hh0 : h 0 = 0) (hq : MonotoneOn q (Set.Iic r)) (hq0 : q 0 = 0)
    {G : ((Σ p : ℕ, Fin p → ℕ) → ℕ → ℝ≥0∞) → Measure (Fin r → ℕ)} [∀ u, IsProbabilityMeasure (G u)]
    (hGm : Measurable G)
    (hG : ∀ᵐ u ∂cascadeLaw(ζ), ∀ α, G u {α} = (∏ i, leafLabel u α i) / ∑' β : Fin r → ℕ,
      ∏ i, leafLabel u β i)
    {K ι : Type*} [Fintype K] [Fintype ι] (D : ℝ → ℝ) {k l : K} (hkl : k ≠ l) (i : ι) :
    ∫ u, ∫ ℓ, (∫ α, ∏ i, Real.cosh (∑ p : Fin r, √(h (p + 1) - h p) * leafLabel ℓ α p i)
          ∂G u)⁻¹ ^ Fintype.card K *
        ∫ σ : K → Fin r → ℕ, D (q (Fin.prefixOverlap (σ k) (σ l))) *
            (Real.tanh (∑ p : Fin r, √(h (p + 1) - h p) * leafLabel ℓ (σ k) p i) *
              Real.tanh (∑ p : Fin r, √(h (p + 1) - h p) * leafLabel ℓ (σ l) p i)) *
          ∏ k, ∏ i, Real.cosh (∑ p : Fin r, √(h (p + 1) - h p) * leafLabel ℓ (σ k) p i)
            ∂Measure.pi (fun _ => G u)
      ∂labelLaw(fun _ => Measure.pi fun _ : ι => gaussianReal 0 1) ∂cascadeLaw(ζ) =
    ∫ u in (0 : ℝ)..1, D (stepPath (r + 1) cascadePartition[r, ζ] (fun i => q (i - 1)) u) *
        fieldOverlapPath (r + 1) cascadePartition[r, ζ] (fun i => h (i - 1)) u := by
  obtain ⟨h1, h2, -⟩ := log_cosh_sub_const_derivative_bounds 0
  simp only [sub_zero] at h1 h2
  have hd : deriv (fun x => Real.log (Real.cosh x)) = Real.tanh :=
    funext fun x => (Real.hasDerivAt_log_cosh x).deriv
  have key := integral_cascade_tilt_gaussian_pair_eq hζ0 hζ1 hmono hGm hG
    Real.lipschitzWith_log_cosh (fun p => √(h (p + 1) - h p)) (K := K) (fun _ : ι => 0)
    (measurable_deriv _) h2 (fun p => D (q p)) k l i
  have hmom := parisiRecursionMean_sq_deriv_eq_parisiDerivSecondMoment h1 h2 r ζ
    (fun p => √(h (p + 1) - h p))
  simp only [hd] at hmom
  simp only [zero_add, Real.exp_sum, Real.exp_log (Real.cosh_pos _), hd, hmom] at key
  rw [key, integral_stepPath_mul_fieldOverlapPath_cascade hζ0 hζ1 hmono hh hh0 hq hq0,
    integral_integral_cascade_pair_eq_sum hζ0 hζ1 hmono HasLaw.id hGm hG hkl (fun p => D (q p) *
      parisiDerivSecondMoment (fun x => Real.log (Real.cosh x)) r ζ
        (fun p => √(h (p + 1) - h p)) p 0)]
  simp only [smul_eq_mul]

end SpinGlasses
