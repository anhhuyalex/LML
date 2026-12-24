/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Probability.ProductMeasure
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

/-!
# Sums over the first `n I` entries of the rows of an i.i.d. array

For an i.i.d. array `τ : M × ℕ → T` of law `ν` (`infinitePi`), the expectation of a sum, over rows
`I` satisfying a predicate `s` and the first `n I` entries of the row, of a function `g` of one
entry is the number of such entries times `∫ g dν`. This is the "independence of the marks from
the counts" step used for the weights of Talagrand's Proposition 6.4.4.
-/

@[expose] public section

open MeasureTheory Finset
open scoped ENNReal

namespace MeasureTheory.Measure

variable {M T : Type*} [Fintype M] [MeasurableSpace T]

/-- **A sum over the first `n I` entries of the rows is measurable** in the counts `n` and the array
`τ` jointly. -/
theorem measurable_sum_sum_range {E : Type*} [AddCommMonoid E] [MeasurableSpace E]
    [MeasurableAdd₂ E] {g : M → T → E} (hg : ∀ I, Measurable (g I)) :
    Measurable fun z : (M → ℕ) × (M × ℕ → T) => ∑ I, ∑ a ∈ range (z.1 I), g I (z.2 (I, a)) :=
  measurable_from_prod_countable_right fun _ => by dsimp only; fun_prop

/-- **Expected sum over the entries `(I, a)`, `s I`, `a < n I`, of an i.i.d. array.** -/
theorem lintegral_sum_sum_range_ite_infinitePi (ν : Measure T) [IsProbabilityMeasure ν]
    {g : T → ℝ≥0∞} (hg : Measurable g) (n : M → ℕ) (s : M → Prop) [DecidablePred s] :
    ∫⁻ τ, ∑ I, ∑ a ∈ range (n I), (if s I then g (τ (I, a)) else 0)
        ∂infinitePi (fun _ : M × ℕ => ν) =
      ((∑ I, if s I then n I else 0 : ℕ) : ℝ≥0∞) * ∫⁻ t, g t ∂ν := by
  have hm : ∀ (I : M) (a : ℕ), Measurable fun τ : M × ℕ → T => if s I then g (τ (I, a)) else 0 :=
    fun I a => by
    by_cases h : s I
    · simp only [h, ↓reduceIte]
      exact hg.comp (measurable_pi_apply (I, a))
    · simp [h]
  rw [lintegral_finsetSum _ fun I _ => Finset.measurable_sum _ fun a _ => hm I a]
  simp only [Nat.cast_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [lintegral_finsetSum _ fun a _ => hm I a]
  by_cases h : s I
  · simp only [h, ↓reduceIte]
    rw [Finset.sum_congr rfl fun a _ => (measurePreserving_eval_infinitePi
      (fun _ : M × ℕ => ν) (I, a)).lintegral_comp hg]
    simp
  · simp [h]

/-- **The mean of a sum over the first `n I` entries of the rows of an i.i.d. array** is the number
of entries times the mean of one entry. -/
theorem integrable_and_integral_sum_sum_range_infinitePi {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (ν : Measure T) [IsProbabilityMeasure ν] {g : T → E} (hg : Integrable g ν)
    (n : M → ℕ) :
    Integrable (fun τ : M × ℕ → T => ∑ I, ∑ a ∈ range (n I), g (τ (I, a)))
        (infinitePi fun _ => ν) ∧
      ∫ τ, ∑ I, ∑ a ∈ range (n I), g (τ (I, a)) ∂infinitePi (fun _ : M × ℕ => ν) =
        (∑ I, n I) • ∫ t, g t ∂ν := by
  have hmp (i : M × ℕ) := measurePreserving_eval_infinitePi (fun _ : M × ℕ => ν) i
  have hi (i : M × ℕ) : Integrable (fun τ : M × ℕ → T => g (τ i)) (infinitePi fun _ => ν) :=
    (hmp i).integrable_comp_of_integrable hg
  have he (i : M × ℕ) : ∫ τ : M × ℕ → T, g (τ i) ∂infinitePi (fun _ => ν) = ∫ t, g t ∂ν := by
    have h := integral_map (f := g) (hmp i).measurable.aemeasurable
      ((hmp i).map_eq.symm ▸ hg.aestronglyMeasurable)
    rwa [(hmp i).map_eq, eq_comm] at h
  have hr (I : M) := integrable_finsetSum (range (n I)) fun a _ => hi (I, a)
  refine ⟨integrable_finsetSum _ fun I _ => hr I, ?_⟩
  rw [integral_finsetSum _ fun I _ => hr I, sum_smul]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [integral_finsetSum _ fun a _ => hi (I, a), Finset.sum_congr rfl fun a _ => he (I, a),
    sum_const, card_range]

end MeasureTheory.Measure
