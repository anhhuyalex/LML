/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Data.Finset.Lattice.Fold
public import TauCeti.Probability.Moments.SubGamma
import TauCeti.MeasureTheory.Function.L1Space.Integrable

/-!
# The maximum of the absolute values of sub-gamma variables

Let `Y j`, `j ∈ s`, be variables such that `Y j` and `-Y j` are sub-gamma with the variance factor
`v` and the scale `c`. Then `𝔼 max_j |Y j| ≤ √(2 v log (2 |s|)) + c log (2 |s|)`. No independence is
assumed. The one-sided bound is `TauCeti.HasSubgammaMGF.integral_sup'_le`. The case `c = 0` is the
bound for sub-Gaussian variables, `TauCeti.integral_sup'_abs_le_of_hasSubgaussianMGF`.

## Main results

* `TauCeti.HasSubgammaMGF.integrable`: a variable that is sub-gamma on both sides is integrable.
* `TauCeti.HasSubgammaMGF.integral_sup'_abs_le`: the maximal inequality.

## References

* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities*, Oxford University Press
  (2013), Corollary 2.6.
-/

public section

open MeasureTheory ProbabilityTheory Real
open scoped NNReal

namespace TauCeti

variable {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {v w c : ℝ≥0}

/-- **A variable that is sub-gamma on both sides is integrable.** -/
theorem HasSubgammaMGF.integrable {X : Ω → ℝ} (h : HasSubgammaMGF X v c μ)
    (h' : HasSubgammaMGF (fun ω ↦ -X ω) w c μ) : Integrable X μ := by
  have ht0 : (0 : ℝ) < 1 / (c + 1) := by positivity
  have ht : (c : ℝ) * (1 / (c + 1)) < 1 := by
    rw [mul_one_div, div_lt_one (by positivity)]
    exact lt_add_one _
  simpa using integrable_pow_of_integrable_exp_mul ht0.ne' (h.integrable_exp_mul ht0.le ht)
    (by simpa using h'.integrable_exp_mul ht0.le ht) 1

/-- **Maximal inequality** for the absolute values of finitely many variables `Y j`, `j ∈ s`, that
are sub-gamma on both sides: `𝔼 max_j |Y j| ≤ √(2 v log (2 |s|)) + c log (2 |s|)`. No independence
is assumed. -/
theorem HasSubgammaMGF.integral_sup'_abs_le [IsZeroOrProbabilityMeasure μ] {s : Finset ι}
    (hs : s.Nonempty) {Y : ι → Ω → ℝ} (h : ∀ j ∈ s, HasSubgammaMGF (Y j) v c μ)
    (h' : ∀ j ∈ s, HasSubgammaMGF (fun ω ↦ -Y j ω) v c μ) :
    ∫ ω, (s.sup' hs fun j ↦ |Y j ω|) ∂μ ≤ √(2 * v * log (2 * s.card)) + c * log (2 * s.card) := by
  -- Apply the one-sided inequality to the variables `Y j` and `-Y j`.
  have hs₂ : (s.disjSum s).Nonempty := ⟨.inl hs.choose, Finset.inl_mem_disjSum.2 hs.choose_spec⟩
  have hY₂ : ∀ k ∈ s.disjSum s, HasSubgammaMGF (Sum.elim Y (fun j ω ↦ -Y j ω) k) v c μ := by
    rintro (j | j) hj <;> simp only [Finset.inl_mem_disjSum, Finset.inr_mem_disjSum] at hj
    · exact h j hj
    · exact h' j hj
  have hcard : ((s.disjSum s).card : ℝ) = 2 * s.card := by
    rw [Finset.card_disjSum, Nat.cast_add, two_mul]
  rw [← hcard]
  refine (integral_congr_ae (.of_forall fun ω ↦ ?_)).trans_le (integral_sup'_le hs₂ hY₂)
  refine le_antisymm (Finset.sup'_le _ _ fun j hj ↦ abs_le'.2 ⟨?_, ?_⟩)
    (Finset.sup'_le _ _ fun k hk ↦ ?_)
  · exact Finset.le_sup' (fun k ↦ Sum.elim Y (fun j ω ↦ -Y j ω) k ω)
      (Finset.inl_mem_disjSum.2 hj)
  · exact Finset.le_sup' (fun k ↦ Sum.elim Y (fun j ω ↦ -Y j ω) k ω)
      (Finset.inr_mem_disjSum.2 hj)
  · rcases k with j | j <;> simp only [Finset.inl_mem_disjSum, Finset.inr_mem_disjSum] at hk
    · exact (le_abs_self _).trans (Finset.le_sup' (fun j ↦ |Y j ω|) hk)
    · exact (neg_le_abs _).trans (Finset.le_sup' (fun j ↦ |Y j ω|) hk)

end TauCeti
