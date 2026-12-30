/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Probability.Moments.SubGaussian
import LeanMachineLearning.ForMathlib.Probability.Moments.ConvexDomination

/-!
# The second moment of the maximum of sub-Gaussian variables

`ProbabilityTheory.lintegral_iSup_sq_le_of_hasSubgaussianMGF`: for `d` sub-Gaussian variables `X j`
with variance proxy `c`, `𝔼 max_j X j ^ 2 ≤ 2 c (1 + log (2 d))`. The variables need not be
independent. The first moment is `TauCeti.integral_sup'_abs_le_of_hasSubgaussianMGF`.
-/

public section

open MeasureTheory Real
open scoped ENNReal NNReal

namespace ProbabilityTheory

variable {Ω κ : Type*} [MeasurableSpace Ω] [Fintype κ]

/-- **The second moment of the maximum of sub-Gaussian variables**: for `d` variables with variance
proxy `c`, which need not be independent, `𝔼 max_j X j ^ 2 ≤ 2 c (1 + log (2 d))`. -/
theorem lintegral_iSup_sq_le_of_hasSubgaussianMGF {P : Measure Ω} [IsProbabilityMeasure P]
    {X : κ → Ω → ℝ} {c : ℝ≥0} (hX : ∀ j, HasSubgaussianMGF (X j) c P) :
    ∫⁻ ω, ⨆ j, ENNReal.ofReal (X j ω ^ 2) ∂P ≤
      ENNReal.ofReal (2 * c * (1 + log (2 * Fintype.card κ))) := by
  rcases isEmpty_or_nonempty κ with hκ | hκ
  · simp
  rcases eq_or_ne c 0 with rfl | hc
  · have h0 : ∀ᵐ ω ∂P, ∀ j, X j ω = 0 := ae_all_iff.2 fun j ↦
      (hX j).ae_eq_zero_of_hasSubgaussianMGF_zero
    rw [lintegral_congr_ae (g := 0) (h0.mono fun ω hω ↦ by simp [hω]), lintegral_zero_fun]
    exact zero_le
  have hc0 : (0 : ℝ) < 2 * c := by positivity
  have hd : (1 : ℝ) ≤ Fintype.card κ := by exact_mod_cast Fintype.card_pos
  have hsup (ω : Ω) : ⨆ j, ENNReal.ofReal (X j ω ^ 2) = ENNReal.ofReal (⨆ j, X j ω ^ 2) := by
    refine le_antisymm (iSup_le fun j ↦ ENNReal.ofReal_le_ofReal
      (le_ciSup (f := fun j ↦ X j ω ^ 2) (Set.finite_range _).bddAbove j)) ?_
    obtain ⟨j, hj⟩ := exists_eq_ciSup_of_finite (f := fun j ↦ X j ω ^ 2)
    rw [← hj]
    exact le_iSup (fun j ↦ ENNReal.ofReal (X j ω ^ 2)) j
  simp only [hsup]
  refine lintegral_ofReal_le_mul_one_add_log (by linarith) hc0 fun s hs ↦ ?_
  have hj (j : κ) : P {ω | s < X j ω ^ 2} ≤ ENNReal.ofReal (2 * exp (-s / (2 * c))) := by
    have h1 (Y : Ω → ℝ) (hY : HasSubgaussianMGF Y c P) :
        P {ω | √s ≤ Y ω} ≤ ENNReal.ofReal (exp (-s / (2 * c))) := by
      rw [← ofReal_measureReal]
      refine ENNReal.ofReal_le_ofReal ((hY.measure_ge_le (sqrt_nonneg s)).trans_eq ?_)
      rw [sq_sqrt hs]
    refine (measure_mono (t := {ω | √s ≤ X j ω} ∪ {ω | √s ≤ (-X j) ω}) fun ω hω ↦ ?_).trans
      ((measure_union_le _ _).trans ((add_le_add (h1 _ (hX j)) (h1 _ (hX j).neg)).trans_eq ?_))
    · exact le_abs.1 (Real.sqrt_le_iff.2 ⟨abs_nonneg _, (sq_abs (X j ω)).symm ▸ le_of_lt hω⟩)
    · rw [← two_mul, ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]
  calc P {ω | s < ⨆ j, X j ω ^ 2} ≤ P (⋃ j, {ω | s < X j ω ^ 2}) :=
        measure_mono fun ω hω ↦ by
          simpa using exists_lt_of_lt_ciSup (show s < ⨆ j, X j ω ^ 2 from hω)
    _ ≤ ∑ j, P {ω | s < X j ω ^ 2} := measure_iUnion_fintype_le _ _
    _ ≤ ∑ _j : κ, ENNReal.ofReal (2 * exp (-s / (2 * c))) := Finset.sum_le_sum fun j _ ↦ hj j
    _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
          ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
        ring_nf

end ProbabilityTheory
