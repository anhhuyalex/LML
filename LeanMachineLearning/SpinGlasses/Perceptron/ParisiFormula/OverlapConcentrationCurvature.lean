/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.LimitingOverlapMinimizer
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.ReplicaSymmetryCurvature
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.FiniteFreeEnergy
import LeanMachineLearning.SpinGlasses.Panchenko.ParisiFormula.RecursionCurvature

/-!
# Concentration of the overlap for even activations with a small curvature

Let `f` be even, with `-K ≤ f''` and `f'' + (f')² ≤ K`, and let `α K² < 1`. The constant path `0` is
the only minimizer of the variational formula of the Ising perceptron. So the overlap of two
replicas of the perturbed model tends to `0` in mean square, for most sizes and most parameters of
the perturbation.

## Main results

* `SpinGlasses.exists_sizes_forall_tendsto_integral_sq_overlap_of_even_of_curvature`
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped Matrix NNReal

namespace SpinGlasses

open scoped IsingPerturbation

variable {f : ℝ → ℝ} {α K : ℝ} {M : ℕ → ℕ} {s : ℕ → ℝ}

/-- **The overlap concentrates at `0` for even activations with a small curvature.** Let `f` be even
and three times continuously differentiable with compact support, let `-K ≤ f''` and
`f'' + (f')² ≤ K`, and let `α K² < 1`. Consider the perturbed Ising perceptron as in
`exists_sizes_forall_limiting_overlap_isMinimizer`. For a set `J` of sizes whose complement has
density zero, and for parameters `y n` in sets whose probability tends to `1`, the second moment of
the overlap of two replicas tends to `0` along `J`. -/
theorem exists_sizes_forall_tendsto_integral_sq_overlap_of_even_of_curvature
    {x : ℕ → ℝ} (hx : Monotone x) (hxα : Tendsto (fun n => x (n + 1) - x n) atTop (𝓝 α)) {R : ℝ}
    (hMx : ∀ n, |(M n : ℝ) - x n| ≤ R) (hf : ContDiff ℝ 3 f) (hfc : HasCompactSupport f)
    (hs : ∀ n, 0 ≤ s n) (hst : Tendsto s atTop atTop)
    (hs4 : Tendsto (fun n : ℕ => (n : ℝ) / s n ^ 4) atTop (𝓝 0))
    (hs2 : Tendsto (fun n => s (n + 1) ^ 2 - s n ^ 2) atTop (𝓝 0)) (heven : ∀ x, f (-x) = f x)
    (hK : ∀ x, -K ≤ deriv (deriv f) x) (hK' : ∀ x, deriv (deriv f) x + deriv f x ^ 2 ≤ K)
    (hαK : α * K ^ 2 < 1) :
    ∃ J : Set ℕ, Tendsto (fun N : ℕ => ((Jᶜ ∩ Iio N).ncard : ℝ) / N) atTop (𝓝 0) ∧
      ∃ S : ℕ → Set (ℕ → ℝ), (∀ n, MeasurableSet (S n)) ∧
        Tendsto (fun n => uniformParameters[ℕ].real (S n)) atTop (𝓝 1) ∧
        ∀ y : ℕ → ℕ → ℝ, (∀ᶠ n in atTop ⊓ 𝓟 J, y n ∈ S n) →
          Tendsto (fun n => ∫ R, R 0 1 ^ 2
            ∂perturbedPerceptronOverlapLaw[n, M n, f, s n, y n]) (atTop ⊓ 𝓟 J) (𝓝 0) := by
  have hα := ge_of_tendsto' hxα fun n => sub_nonneg.2 (hx n.le_succ)
  obtain ⟨h1, -, h2⟩ := (contDiff_succ_iff_deriv (n := 2)).1 hf
  obtain ⟨h3, -, h4⟩ := (contDiff_succ_iff_deriv (n := 1)).1 h2
  obtain ⟨D, hD⟩ := hfc.deriv.exists_bound_of_continuous h2.continuous
  obtain ⟨D₂, hD₂⟩ := hfc.deriv.deriv.exists_bound_of_continuous h4.continuous
  have h := exists_sizes_forall_tendsto_integral_sq_overlap_sub hx hxα hMx hf hfc hs hst hs4 hs2
    (q := 0) ⟨le_rfl, zero_le_one⟩ fun p hp hpP =>
      have hc := HasCurvatureBound.of_abs_deriv_le h1 hD h3 fun r ζ δ hζ _ x =>
        abs_deriv_deriv_parisiRecursion_le h1 hD h3 hD₂ hK hK' δ hζ x
      hc.ae_eq_zero heven hα hαK hp hpP
  simpa only [sub_zero] using h

end SpinGlasses
