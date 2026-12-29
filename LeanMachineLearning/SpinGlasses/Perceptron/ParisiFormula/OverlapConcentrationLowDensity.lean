/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.LimitingOverlapMinimizer
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.ReplicaSymmetricMinimizer
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.FiniteFreeEnergy
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.MonotonePath

/-!
# Concentration of the overlap in the perceptron at a small density of patterns

At a small density `α` of the patterns, the minimizer in the variational formula of the perceptron
is unique, and it is a constant path `c`. The limits of the overlap laws of the perturbed model
attain the infimum. So the overlap of two replicas of the perturbed model concentrates at `c`, for
most numbers of spins. The statement makes no claim about the model without the perturbation.

## Main results

* `SpinGlasses.exists_const_sizes_forall_tendsto_integral_sq_overlap_sub_of_abs_le`: concentration
  of the overlap if `|f| ≤ B` and `500 exp (10 B) α ≤ 1`.
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology Set

namespace SpinGlasses

open scoped IsingPerturbation

/-- **The overlap concentrates at a small density.** Let `f` be three times continuously
differentiable with compact support, let `|f| ≤ B`, and let `500 exp (10 B) α ≤ 1`. There is a
constant `c ∈ [0, 1 / 4]` such that every minimizer in the variational formula is almost everywhere
equal to `c`. The mean of `(R₁₂ - c)²` for two replicas of the perturbed perceptron tends to `0`
along a set `J` of numbers of spins with density one, at parameters of the perturbation in sets
whose probability tends to `1`. -/
theorem exists_const_sizes_forall_tendsto_integral_sq_overlap_sub_of_abs_le {f : ℝ → ℝ} {α B : ℝ}
    {M : ℕ → ℕ} {s x : ℕ → ℝ} (hB : ∀ y, |f y| ≤ B)
    (hαB : 500 * Real.exp (10 * B) * α ≤ 1) (hx : Monotone x)
    (hxα : Tendsto (fun n => x (n + 1) - x n) atTop (𝓝 α)) {R : ℝ}
    (hMx : ∀ n, |(M n : ℝ) - x n| ≤ R) (hf : ContDiff ℝ 3 f) (hfc : HasCompactSupport f)
    (hs : ∀ n, 0 ≤ s n) (hst : Tendsto s atTop atTop)
    (hs4 : Tendsto (fun n : ℕ => (n : ℝ) / s n ^ 4) atTop (𝓝 0))
    (hs2 : Tendsto (fun n => s (n + 1) ^ 2 - s n ^ 2) atTop (𝓝 0)) :
    ∃ c ∈ Icc (0 : ℝ) (1 / 4),
      (∀ p, IsMonotonePath 1 p → ((α * monotonePathRecursion f 1 p : ℝ) : EReal) +
        isingEntropy p = perceptronParisiValue f α → ∀ᵐ u ∂volume.restrict (Ioo 0 1), p u = c) ∧
      ∃ J : Set ℕ, Tendsto (fun N : ℕ => ((Jᶜ ∩ Iio N).ncard : ℝ) / N) atTop (𝓝 0) ∧
        ∃ S : ℕ → Set (ℕ → ℝ), (∀ n, MeasurableSet (S n)) ∧
          Tendsto (fun n => uniformParameters[ℕ].real (S n)) atTop (𝓝 1) ∧
          ∀ y : ℕ → ℕ → ℝ, (∀ᶠ n in atTop ⊓ 𝓟 J, y n ∈ S n) →
            Tendsto (fun n => ∫ R, (R 0 1 - c) ^ 2
              ∂perturbedPerceptronOverlapLaw[n, M n, f, s n, y n]) (atTop ⊓ 𝓟 J) (𝓝 0) := by
  have hα := ge_of_tendsto' hxα fun n => sub_nonneg.2 (hx n.le_succ)
  obtain ⟨c, hc, -, h⟩ := exists_const_forall_add_integral_sq_sub_le_of_abs_le
    hf.continuous.measurable hB hα hαB
  have huniq (p : ℝ → ℝ) (hp : IsMonotonePath 1 p)
      (hpP : ((α * monotonePathRecursion f 1 p : ℝ) : EReal) + isingEntropy p =
        perceptronParisiValue f α) : ∀ᵐ u ∂volume.restrict (Ioo 0 1), p u = c :=
    hp.ae_eq_const_of_add_mul_integral_sq_sub_le (κ := 1000⁻¹) (by norm_num)
      (by simpa only [div_eq_inv_mul] using h p hp) hpP
  exact ⟨c, hc, huniq, exists_sizes_forall_tendsto_integral_sq_overlap_sub hx hxα hMx hf hfc hs
    hst hs4 hs2 ⟨hc.1, hc.2.trans (by norm_num)⟩ huniq⟩

end SpinGlasses
