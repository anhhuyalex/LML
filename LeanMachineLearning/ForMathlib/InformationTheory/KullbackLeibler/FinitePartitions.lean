/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.MeasureTheory.Function.SimpleFunc
import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.InformationTheory.KullbackLeibler.Variational

/-!
# Relative entropy as a supremum over finite partitions

The relative entropy of two finite measures is determined by their values on finite measurable
partitions. No assumption on the measurable space is needed. The proof uses the variational formula
of Tau Ceti and approximates bounded measurable functions by simple functions. For an increasing
sequence of maps see `InformationTheory.klDiv_eq_iSup_map`.

## Main results

* `InformationTheory.klDiv_eq_iSup_simpleFunc`: the formula.

## References

* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities*, Oxford University Press
  (2013), Exercise 4.10.
-/

public section

open Filter MeasureTheory Set

open scoped ENNReal Topology

namespace InformationTheory

variable {α : Type*} [MeasurableSpace α] {μ ν : Measure α}

/-- The variational lower bound for a simple function, with the relative entropy of the images of
the measures under a labelling of its values. -/
private theorem ofReal_simpleFunc_le [IsFiniteMeasure μ] [IsFiniteMeasure ν] (f : SimpleFunc α ℝ) :
    ENNReal.ofReal (∫ x, f x ∂μ - ∫ x, (Real.exp (f x) - 1) ∂ν) ≤
      ⨆ g : SimpleFunc α ℕ, klDiv (μ.map g) (ν.map g) := by
  obtain ⟨e, he⟩ := (Set.countable_iff_exists_injOn.1 (f.range.countable_toSet))
  set h : ℕ → ℝ := Function.invFunOn e f.range
  have hf (x : α) : h (f.map e x) = f x := by
    rw [SimpleFunc.map_apply]
    exact he.leftInvOn_invFunOn (Finset.mem_coe.2 (f.mem_range_self x))
  have hh : Measurable h := .of_discrete
  have hi (ρ : Measure α) [IsFiniteMeasure ρ] (k : ℝ → ℝ) :
      Integrable (fun n ↦ k (h n)) (ρ.map (f.map e)) := by
    refine (integrable_map_measure Measurable.of_discrete.aestronglyMeasurable
      (f.map e).measurable.aemeasurable).2 ?_
    simpa only [Function.comp_def, hf] using! ((f.map k).integrable_of_isFiniteMeasure (μ := ρ))
  refine le_trans (le_of_eq ?_) ((TauCeti.ofReal_integral_sub_integral_exp_sub_one_le_klDiv
    (hi μ id) (hi ν Real.exp)).trans (le_iSup (fun g : SimpleFunc α ℕ ↦
      klDiv (μ.map g) (ν.map g)) (f.map e)))
  rw [integral_map (f.map e).measurable.aemeasurable Measurable.of_discrete.aestronglyMeasurable,
    integral_map (f.map e).measurable.aemeasurable Measurable.of_discrete.aestronglyMeasurable]
  simp only [hf, id]

/-- **Relative entropy is the supremum over finite partitions.** The relative entropy of two finite
measures on any measurable space is the supremum of the relative entropies of their images under
simple functions with values in `ℕ`. Such a function is a finite measurable partition with labels.
-/
theorem klDiv_eq_iSup_simpleFunc [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    klDiv μ ν = ⨆ g : SimpleFunc α ℕ, klDiv (μ.map g) (ν.map g) := by
  refine le_antisymm ?_ (iSup_le fun g ↦ klDiv_map_le _ _ g.measurable)
  rw [TauCeti.klDiv_eq_iSup_integral_sub_integral_exp_sub_one]
  refine iSup₂_le fun f hf ↦ iSup_le fun ⟨C, hC⟩ ↦ ?_
  rcases isEmpty_or_nonempty α with hα | ⟨⟨x₀⟩⟩
  · simp [integral_of_isEmpty]
  have h0 : f x₀ ∈ Icc (-C) C := abs_le.1 (hC x₀)
  set g := SimpleFunc.approxOn f hf (Icc (-C) C) (f x₀) h0
  have hg (x : α) : Tendsto (fun n ↦ g n x) atTop (𝓝 (f x)) :=
    SimpleFunc.tendsto_approxOn hf h0 (subset_closure (abs_le.1 (hC x)))
  have hgC (n : ℕ) (x : α) : g n x ∈ Icc (-C) C := SimpleFunc.approxOn_mem hf h0 n x
  have h1 : Tendsto (fun n ↦ ∫ x, g n x ∂μ) atTop (𝓝 (∫ x, f x ∂μ)) :=
    tendsto_integral_of_dominated_convergence (fun _ ↦ C)
      (fun n ↦ (g n).measurable.aestronglyMeasurable) (integrable_const C)
      (fun n ↦ ae_of_all _ fun x ↦ abs_le.2 (hgC n x)) (ae_of_all _ hg)
  have h2 : Tendsto (fun n ↦ ∫ x, (Real.exp (g n x) - 1) ∂ν) atTop
      (𝓝 (∫ x, (Real.exp (f x) - 1) ∂ν)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ Real.exp C + 1)
      (fun n ↦ ((g n).measurable.exp.sub_const 1).aestronglyMeasurable) (integrable_const _)
      (fun n ↦ ae_of_all _ fun x ↦ ?_)
      (ae_of_all _ fun x ↦ ((Real.continuous_exp.tendsto _).comp (hg x)).sub_const 1)
    refine (norm_sub_le _ _).trans ?_
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, norm_one]
    exact add_le_add_left (Real.exp_le_exp.2 (hgC n x).2) 1
  exact le_of_tendsto' ((ENNReal.continuous_ofReal.tendsto _).comp (h1.sub h2))
    fun n ↦ ofReal_simpleFunc_le (g n)

end InformationTheory
