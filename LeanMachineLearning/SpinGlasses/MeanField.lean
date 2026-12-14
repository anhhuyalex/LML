/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.InformationTheory.KullbackLeibler.GibbsVariational
public import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Units

/-!
# The naive mean field bound for spin systems

Independent spins `σ i ∈ {-1, 1}` with `ℙ(σ i = 1) = p i` have magnetizations `2 p i - 1`.
Using this product law as a trial law in the Gibbs variational inequality bounds the log
partition function of *any* Hamiltonian on the hypercube from below.

* `SpinGlasses.integral_pi_bernoulliMeasure_add_sum_binEntropy_le_log_sum_exp`: the bound for an
  arbitrary energy `f`;
* `SpinGlasses.integral_pi_bernoulliMeasure_prod_spin`: the mean of a product of distinct spins,
  so that for `f` written as a multilinear polynomial the mean is that polynomial evaluated at the
  magnetizations;
* `SpinGlasses.integral_pi_bernoulliMeasure_pairwise`,
  `SpinGlasses.pairwise_add_sum_binEntropy_le_log_sum_exp`: pairwise interactions `J` and external
  fields `h` (Ising, Curie--Weiss, Hopfield and Sherrington--Kirkpatrick type energies).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real InformationTheory
namespace SpinGlasses

variable {ι : Type*} [Fintype ι] (p : ι → unitInterval)

/-- **Naive mean field bound** for an arbitrary energy on the hypercube: the mean energy under
independent spins plus the sum of their binary entropies is at most `log ∑ exp f`. -/
theorem integral_pi_bernoulliMeasure_add_sum_binEntropy_le_log_sum_exp [DecidableEq ι]
    (f : (ι → ℤˣ) → ℝ) :
    ∫ σ, f σ ∂Measure.pi (fun i => Ber((1 : ℤˣ), -1, p i)) + ∑ i, binEntropy (p i) ≤
      log (∑ σ, exp (f σ)) := by
  simpa only [sum_negMulLog_real_bernoulliMeasure (show (1 : ℤˣ) ≠ -1 by decide)] using
    integral_add_sum_sum_negMulLog_le_log_sum_exp (fun i => Ber((1 : ℤˣ), -1, p i)) f

/-- Under independent spins, the mean of a product of distinct spins is the product of their
magnetizations. -/
theorem integral_pi_bernoulliMeasure_prod_spin (A : Finset ι) :
    ∫ σ, ∏ i ∈ A, ((σ i : ℤ) : ℝ) ∂Measure.pi (fun i => Ber((1 : ℤˣ), -1, p i)) =
      ∏ i ∈ A, (2 * (p i : ℝ) - 1) := by
  classical
  have h (g : ι → ℝ) : ∏ i ∈ A, g i = ∏ i, if i ∈ A then g i else 1 := by
    rw [Finset.prod_ite_mem, Finset.univ_inter]
  simp_rw [h]
  rw [integral_fintype_prod_eq_prod (f := fun i (s : ℤˣ) => if i ∈ A then ((s : ℤ) : ℝ) else 1)]
  refine Finset.prod_congr rfl fun i _ => ?_
  split_ifs
  · rw [integral_bernoulliMeasure]
    simp
    ring
  · simp

/-- The mean energy of a pairwise Hamiltonian under independent spins.  The diagonal terms keep
`σ i ^ 2 = 1`, not the squared magnetization. -/
theorem integral_pi_bernoulliMeasure_pairwise [DecidableEq ι] (J : ι → ι → ℝ) (h : ι → ℝ) :
    ∫ σ, (∑ i, ∑ j, J i j * (((σ i : ℤ) : ℝ) * ((σ j : ℤ) : ℝ)) + ∑ i, h i * ((σ i : ℤ) : ℝ))
        ∂Measure.pi (fun i => Ber((1 : ℤˣ), -1, p i)) =
      ∑ i, ∑ j, J i j * (if i = j then 1 else (2 * (p i : ℝ) - 1) * (2 * (p j : ℝ) - 1)) +
        ∑ i, h i * (2 * (p i : ℝ) - 1) := by
  have h1 (i) : ∫ σ, ((σ i : ℤ) : ℝ) ∂Measure.pi (fun i => Ber((1 : ℤˣ), -1, p i)) =
      2 * (p i : ℝ) - 1 := by
    simpa only [Finset.prod_singleton] using integral_pi_bernoulliMeasure_prod_spin p {i}
  have h2 (i j) : ∫ σ, ((σ i : ℤ) : ℝ) * ((σ j : ℤ) : ℝ)
        ∂Measure.pi (fun i => Ber((1 : ℤˣ), -1, p i)) =
      if i = j then 1 else (2 * (p i : ℝ) - 1) * (2 * (p j : ℝ) - 1) := by
    split_ifs with hij
    · subst hij
      have hsq (σ : ι → ℤˣ) : ((σ i : ℤ) : ℝ) * ((σ i : ℤ) : ℝ) = 1 := by
        rcases Int.units_eq_one_or (σ i) with hi | hi <;> simp [hi]
      simp [hsq]
    · simpa only [Finset.prod_pair hij] using integral_pi_bernoulliMeasure_prod_spin p {i, j}
  rw [integral_add .of_finite .of_finite, integral_finsetSum _ fun _ _ => .of_finite,
    integral_finsetSum _ fun _ _ => .of_finite]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ fun _ _ => .of_finite]
    exact Finset.sum_congr rfl fun j _ => by rw [integral_const_mul, h2]
  · exact Finset.sum_congr rfl fun i _ => by rw [integral_const_mul, h1]

/-- **Naive mean field bound for pairwise spin systems.** -/
theorem pairwise_add_sum_binEntropy_le_log_sum_exp [DecidableEq ι] (J : ι → ι → ℝ)
    (h : ι → ℝ) :
    ∑ i, ∑ j, J i j * (if i = j then 1 else (2 * (p i : ℝ) - 1) * (2 * (p j : ℝ) - 1)) +
        ∑ i, h i * (2 * (p i : ℝ) - 1) + ∑ i, binEntropy (p i) ≤
      log (∑ σ : ι → ℤˣ, exp (∑ i, ∑ j, J i j * (((σ i : ℤ) : ℝ) * ((σ j : ℤ) : ℝ)) +
        ∑ i, h i * ((σ i : ℤ) : ℝ))) := by
  rw [← integral_pi_bernoulliMeasure_pairwise]
  exact integral_pi_bernoulliMeasure_add_sum_binEntropy_le_log_sum_exp p _

end SpinGlasses
