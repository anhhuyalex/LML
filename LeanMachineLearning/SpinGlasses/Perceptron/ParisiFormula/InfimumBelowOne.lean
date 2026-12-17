/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.StepPathFirstVariation
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.VariationalFormula

/-!
# The variational value of the Ising perceptron as an infimum over paths below one

In the variational value of the Ising perceptron the largest value of the step path `q` may be `1`.
The infimum does not change if only paths with the largest value less than `1` are used: for `c < 1`
the path `c q` has at most the entropy of `q`, and the pattern term is continuous in `c`.

## Main declarations

* `SpinGlasses.perceptronParisiValue_eq_iInf_lt_one`: the infimum over paths with `q k < 1`.

## References

* OpenAI, *The free energy of the Ising random perceptron*, 2026, Corollary 3.3.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal

namespace SpinGlasses

variable {f : ℝ → ℝ} {k : ℕ} {ζ q : ℕ → ℝ}

/-- A multiple `c q` of a step path with `0 ≤ c` is a step path. -/
theorem IsStepPath.const_mul (h : IsStepPath k ζ q) {c : ℝ} (hc : 0 ≤ c) :
    IsStepPath k ζ fun p => c * q p where
  weight_zero := h.weight_zero
  weight_last := h.weight_last
  strictMonoOn_weight := h.strictMonoOn_weight
  value_zero := by rw [h.value_zero, mul_zero]
  monotoneOn_value := fun _ ha _ hb hab =>
    mul_le_mul_of_nonneg_left (h.monotoneOn_value ha hb hab) hc

theorem stepPath_const_mul (k : ℕ) (ζ q : ℕ → ℝ) (c u : ℝ) :
    stepPath k ζ (fun p => c * q p) u = c * stepPath k ζ q u := by
  simp only [stepPath_def, Finset.mul_sum, mul_ite, mul_zero, mul_sub]

/-- **The infimum over step paths with the largest value less than `1`** (Corollary 3.3,
Eq. (3.11)). The function `f` is only assumed to be Lipschitz, and `α` is arbitrary. -/
theorem iInf_isStepPath_lt_one_eq {K : ℝ≥0} (hf : LipschitzWith K f) (α : ℝ) :
    (⨅ (k : ℕ) (ζ : ℕ → ℝ) (q : ℕ → ℝ) (_ : IsStepPath k ζ q) (_ : q k < 1),
      ((α * stepPathRecursion f 1 k ζ q : ℝ) : EReal) + isingEntropy (stepPath k ζ q)) =
    ⨅ (k : ℕ) (ζ : ℕ → ℝ) (q : ℕ → ℝ) (_ : IsStepPath k ζ q) (_ : q k ≤ 1),
      ((α * stepPathRecursion f 1 k ζ q : ℝ) : EReal) + isingEntropy (stepPath k ζ q) := by
  refine le_antisymm (le_iInf₂ fun k ζ => le_iInf₂ fun q h => le_iInf fun hq => ?_)
    (iInf₂_mono fun k ζ => iInf₂_mono fun q h => iInf_mono' fun hq => ⟨hq.le, le_rfl⟩)
  rcases eq_top_or_lt_top (isingEntropy (stepPath k ζ q)) with ht | ht
  · rw [ht, EReal.coe_add_top]
    exact le_top
  lift isingEntropy (stepPath k ζ q) to ℝ using
    ⟨ht.ne, (EReal.bot_lt_zero.trans_le (isingEntropy_nonneg _)).ne'⟩ with s hs
  have hc : Continuous fun c : ℝ => stepPathRecursion f 1 k ζ fun p => c * q p := by
    simpa using continuous_stepPathRecursion_segment hf 1 k ζ (fun _ => 0) q
  have hlim : Tendsto (fun c : ℝ => ((α * stepPathRecursion f 1 k ζ (fun p => c * q p) + s : ℝ) :
      EReal)) (𝓝[<] 1) (𝓝 ((α * stepPathRecursion f 1 k ζ q + s : ℝ) : EReal)) := by
    have := (continuous_coe_real_ereal.comp ((hc.const_mul α).add_const s)).tendsto 1
    simp only [Function.comp_def, one_mul] at this
    exact this.mono_left nhdsWithin_le_nhds
  rw [← EReal.coe_add]
  refine ge_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsLT (zero_lt_one (α := ℝ))] with c hc
  have h0 := h.value_nonneg le_rfl
  have hk : c * q k < 1 := (mul_le_of_le_one_right hc.1.le hq).trans_lt hc.2
  refine (iInf₂_le_of_le k ζ (iInf₂_le_of_le _ (h.const_mul hc.1.le)
    (iInf_le_of_le hk le_rfl))).trans ?_
  rw [EReal.coe_add, hs]
  refine add_le_add_right (isingEntropy_mono ?_ ?_ fun u hu => ?_) _
  · exact (h.const_mul hc.1.le).monotone_stepPath.intervalIntegrable
  · exact h.monotone_stepPath.intervalIntegrable
  · rw [stepPath_const_mul]
    exact mul_le_of_le_one_left (h.stepPath_nonneg u) hc.2.le

/-- **The variational value is the infimum over step paths with the largest value less than `1`**
(Corollary 3.3). -/
theorem perceptronParisiValue_eq_iInf_lt_one {K : ℝ≥0} (hf : LipschitzWith K f) (α : ℝ) :
    perceptronParisiValue f α =
      (⨅ (k : ℕ) (ζ : ℕ → ℝ) (q : ℕ → ℝ) (_ : IsStepPath k ζ q) (_ : q k < 1),
        ((α * stepPathRecursion f 1 k ζ q : ℝ) : EReal) + isingEntropy (stepPath k ζ q)).toReal :=
  congrArg EReal.toReal (iInf_isStepPath_lt_one_eq hf α).symm

end SpinGlasses
