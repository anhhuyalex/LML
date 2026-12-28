/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Probability.Moments.SubGaussian

/-!
# Exponentially small means from a gap of two sub-Gaussian variables

Let `0 ≤ p ≤ 1` be a random number that is at most `exp (F - G)`, where `F` and `G` are sub-Gaussian
around their means. If the mean of `F` is much smaller than the mean of `G`, then the mean of `p` is
exponentially small. The example is the Gibbs mass `p` of a set of configurations: `F` is the free
energy of the set, and `G` is the free energy of all configurations.

## Main results

* `ProbabilityTheory.integral_le_exp_of_le_exp_sub_of_hasSubgaussianMGF`: the bound for the mean.

## References

* No source found for this form. It is Markov's inequality with a small exponent.
-/

public section

open MeasureTheory
open scoped NNReal

namespace ProbabilityTheory

/-- **Exponentially small probabilities from two sub-Gaussian variables.** Let `F` and `G` be
sub-Gaussian around their means with the parameter `c`, and let `0 ≤ p ≤ 1` be a random number with
`p ≤ exp (F - G - x)`. If `𝔼 F - 𝔼 G ≤ Δ`, then `𝔼 p ≤ exp (- l (x - Δ) + 2 c l²)` for every
`l ∈ [0, 1]`. The variables may be dependent.

In applications `p` is a Gibbs probability, and `F` and `G` are two free energies. A number in
`[0, 1]` is at most every power `l ≤ 1` of its upper bound, and a small `l` makes the fluctuations
of `F - G` harmless. -/
theorem integral_le_exp_of_le_exp_sub_of_hasSubgaussianMGF {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {F G p : Ω → ℝ} {c : ℝ≥0}
    (hF : HasSubgaussianMGF (fun ω => F ω - ∫ ω, F ω ∂P) c P)
    (hG : HasSubgaussianMGF (fun ω => G ω - ∫ ω, G ω ∂P) c P) {x Δ : ℝ} (hp0 : 0 ≤ᵐ[P] p)
    (hp1 : ∀ᵐ ω ∂P, p ω ≤ 1) (hp : ∀ᵐ ω ∂P, p ω ≤ Real.exp (F ω - G ω - x))
    (hΔ : ∫ ω, F ω ∂P - ∫ ω, G ω ∂P ≤ Δ) {l : ℝ} (hl : 0 ≤ l) (hl1 : l ≤ 1) :
    ∫ ω, p ω ∂P ≤ Real.exp (-(l * (x - Δ)) + 2 * c * l ^ 2) := by
  have hsub := hF.add hG.neg
  have hc : (((NNReal.sqrt c + NNReal.sqrt c) ^ 2 : ℝ≥0) : ℝ) = 4 * c := by
    rw [← two_mul, mul_pow, NNReal.sq_sqrt]
    push_cast
    ring
  have hmgf := hsub.mgf_le l
  rw [hc, mgf] at hmgf
  set m := ∫ ω, F ω ∂P - ∫ ω, G ω ∂P with hm
  have hpt : ∀ᵐ ω ∂P, p ω ≤ Real.exp (-(l * (x - m))) *
      Real.exp (l * ((F ω - ∫ ω, F ω ∂P) + -(G ω - ∫ ω, G ω ∂P))) := by
    filter_upwards [hp1, hp] with ω h1 h2
    have e : -(l * (x - m)) + l * ((F ω - ∫ ω, F ω ∂P) + -(G ω - ∫ ω, G ω ∂P)) =
        l * (F ω - G ω - x) := by rw [hm]; ring
    rw [← Real.exp_add, e]
    rcases le_total 0 (F ω - G ω - x) with h | h
    · exact h1.trans (Real.one_le_exp (mul_nonneg hl h))
    · refine h2.trans (Real.exp_le_exp.2 ?_)
      linarith [mul_le_mul_of_nonpos_right hl1 h]
  refine (integral_mono_of_nonneg hp0 ((hsub.integrable_exp_mul l).const_mul _) hpt).trans ?_
  rw [integral_const_mul]
  refine (mul_le_mul_of_nonneg_left hmgf (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have := mul_le_mul_of_nonneg_left hΔ hl
  linarith

end ProbabilityTheory
