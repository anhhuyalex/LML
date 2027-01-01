/-
Copyright (c) 2027 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.Pi
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Pi.FiniteProduct

/-!
# The entropy of a product of probability densities

If `p` and `q` are probability densities with respect to `μ` and `ν`, then the integral of
`p q log (p q)` with respect to `μ ⊗ ν` is the sum of the integrals of `p log p` and `q log q`. The
same holds for a finite product of densities on different spaces. The reference measures need not
be finite, and the densities may vanish.

## Main results

* `MeasureTheory.integral_pi_prod_eq_one`: a product of probability densities is one.
* `MeasureTheory.integrable_and_integral_prod_mul_log`: two densities.
* `MeasureTheory.integrable_and_integral_pi_mul_log`: a finite family of densities.

## References

* T. Cover and J. Thomas, *Elements of Information Theory*, Wiley (2006), Theorem 2.5.3, the chain
  rule for the relative entropy; here for independent components.
-/

public section

open Real

namespace MeasureTheory

/-- **The entropy of a product of two densities is additive.** The densities need not be positive:
at a zero of one factor both sides vanish. -/
theorem integrable_and_integral_prod_mul_log {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    {μ : Measure A} {ν : Measure B} [SFinite μ] [SFinite ν] {p : A → ℝ} {q : B → ℝ}
    (hp : ∫ a, p a ∂μ = 1) (hq : ∫ b, q b ∂ν = 1)
    (hpl : Integrable (fun a => p a * log (p a)) μ)
    (hql : Integrable (fun b => q b * log (q b)) ν) :
    Integrable (fun z : A × B => p z.1 * q z.2 * log (p z.1 * q z.2)) (μ.prod ν) ∧
      ∫ z : A × B, p z.1 * q z.2 * log (p z.1 * q z.2) ∂μ.prod ν =
        ∫ a, p a * log (p a) ∂μ + ∫ b, q b * log (q b) ∂ν := by
  have hp' : Integrable p μ := .of_integral_ne_zero (by simp [hp])
  have hq' : Integrable q ν := .of_integral_ne_zero (by simp [hq])
  have h (z : A × B) : p z.1 * q z.2 * log (p z.1 * q z.2) =
      p z.1 * log (p z.1) * q z.2 + p z.1 * (q z.2 * log (q z.2)) := by
    rcases eq_or_ne (p z.1) 0 with h0 | h0
    · simp [h0]
    rcases eq_or_ne (q z.2) 0 with h1 | h1
    · simp [h1]
    rw [log_mul h0 h1]
    ring
  simp only [h]
  refine ⟨(hpl.mul_prod hq').fun_add (hp'.mul_prod hql), ?_⟩
  rw [integral_add (hpl.mul_prod hq') (hp'.mul_prod hql),
    integral_prod_mul (fun a => p a * log (p a)), integral_prod_mul p fun b => q b * log (q b)]
  rw [hp, hq, mul_one, one_mul]

/-- A product of probability densities is a probability density. -/
theorem integral_pi_prod_eq_one {ι : Type*} [Fintype ι] {E : ι → Type*}
    [∀ i, MeasurableSpace (E i)] {μ : ∀ i, Measure (E i)} [∀ i, SigmaFinite (μ i)]
    {p : ∀ i, E i → ℝ} (hp : ∀ i, ∫ x, p i x ∂μ i = 1) :
    ∫ x, ∏ i, p i (x i) ∂Measure.pi μ = 1 := by
  rw [integral_fintype_prod_eq_prod]
  simp [hp]

/-- **The entropy of a product density is the sum of the entropies of the factors.** -/
theorem integrable_and_integral_pi_mul_log {ι : Type*} [Fintype ι] {E : ι → Type*}
    [∀ i, MeasurableSpace (E i)] {μ : ∀ i, Measure (E i)} [∀ i, SigmaFinite (μ i)]
    {p : ∀ i, E i → ℝ} (hp : ∀ i, ∫ x, p i x ∂μ i = 1)
    (hpl : ∀ i, Integrable (fun x => p i x * log (p i x)) (μ i)) :
    Integrable (fun x => (∏ i, p i (x i)) * log (∏ i, p i (x i))) (Measure.pi μ) ∧
      ∫ x, (∏ i, p i (x i)) * log (∏ i, p i (x i)) ∂Measure.pi μ =
        ∑ i, ∫ x, p i x * log (p i x) ∂μ i := by
  classical
  have hp' (i : ι) : Integrable (p i) (μ i) := .of_integral_ne_zero (by simp [hp])
  have h (x : ∀ i, E i) : (∏ i, p i (x i)) * log (∏ i, p i (x i)) =
      ∑ i, p i (x i) * log (p i (x i)) * ∏ j ∈ Finset.univ.erase i, p j (x j) := by
    by_cases h0 : ∀ i, p i (x i) ≠ 0
    · rw [log_prod fun i _ => h0 i, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [← Finset.mul_prod_erase _ _ hi]
      ring
    · obtain ⟨i, hi⟩ := not_forall_not.1 h0
      rw [Finset.prod_eq_zero (Finset.mem_univ i) hi, zero_mul, eq_comm]
      refine Finset.sum_eq_zero fun j _ => ?_
      rcases eq_or_ne j i with rfl | hj
      · simp [hi]
      · rw [Finset.prod_eq_zero (Finset.mem_erase.2 ⟨hj.symm, Finset.mem_univ i⟩) hi, mul_zero]
  have h2 (i : ι) := integrable_and_integral_mul_prod_erase i (hpl i) fun j _ => hp' j
  simp only [h]
  refine ⟨integrable_finsetSum _ fun i _ => (h2 i).1, ?_⟩
  rw [integral_finsetSum _ fun i _ => (h2 i).1]
  simp [h2, hp]

end MeasureTheory
