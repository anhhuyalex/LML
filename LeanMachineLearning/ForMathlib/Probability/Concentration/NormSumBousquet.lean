/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Dual
public import Mathlib.MeasureTheory.Constructions.Pi
public import TauCeti.Probability.Moments.SubGamma
import LeanMachineLearning.ForMathlib.Probability.Concentration.Bousquet
import TauCeti.Analysis.Normed.Module.Dual.Norming
import TauCeti.Statistics.Learning.Risk.Basic

/-!
# Bousquet's inequality for the norm of a sum of random vectors

The norm of a vector in a separable normed space is the supremum of countably many continuous linear
functionals of norm at most `1`. So Bousquet's inequality applies to the norm of a sum of
independent bounded centered vectors, which need not have the same law. The variance
factor has the largest variance of a functional of the sum, and not the second moment of its norm.

## Main results

* `ProbabilityTheory.hasSubgammaMGF_norm_sum_sub_integral`: the exponential inequality.

## References

* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities*, Oxford University Press
  (2013), Theorem 12.5 and Section 12.6.
-/

public section

open MeasureTheory Set TauCeti TopologicalSpace
open scoped NNReal

namespace ProbabilityTheory

variable {ι E : Type*} [Fintype ι] {β : ι → Type*} [∀ i, MeasurableSpace (β i)]
  {P : ∀ i, Measure (β i)} [∀ i, IsProbabilityMeasure (P i)] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]

/-- **Bousquet's inequality for the norm of a sum of independent vectors**, which need not have the
same law. For `n` centered vectors `X i` let `‖X i‖ ≤ b`, and let `v` be a bound for the numbers
`n 𝔼 (φ (X i)) ^ 2`, for all `i` and all functionals `φ` of norm at most `1`. Then
`‖∑ i, X i (x i)‖` minus its mean `m` is sub-gamma on the right with the variance factor
`v + 2 b m` and the scale parameter `b / 3`. -/
theorem hasSubgammaMGF_norm_sum_sub_integral {X : ∀ i, β i → E} (hX : ∀ i, Measurable (X i))
    (h0 : ∀ i, ∀ φ : StrongDual ℝ E, ∫ x, φ (X i x) ∂P i = 0) {b : ℝ≥0} (hb : 0 < b)
    (hle : ∀ i, ∀ᵐ x ∂P i, ‖X i x‖ ≤ b) {v : ℝ≥0}
    (hv : ∀ i, ∀ φ : StrongDual ℝ E, ‖φ‖ ≤ 1 →
      Fintype.card ι * ∫ x, φ (X i x) ^ 2 ∂P i ≤ v) :
    HasSubgammaMGF (fun x ↦ ‖∑ i, X i (x i)‖ - ∫ y, ‖∑ i, X i (y i)‖ ∂Measure.pi P)
      (v + 2 * b * (∫ y, ‖∑ i, X i (y i)‖ ∂Measure.pi P).toNNReal) (b / 3) (Measure.pi P) := by
  obtain ⟨D, hDc, hD, hlub⟩ :=
    (IsSeparable.of_separableSpace (univ : Set E)).exists_countable_dual_norming (𝕜 := ℝ)
  have hne : D.Nonempty := (hlub 0 (mem_univ _)).nonempty.of_image
  have := hDc.to_subtype
  have := hne.to_subtype
  have hφ (φ : D) (y : E) : |φ.val y| ≤ ‖y‖ := by
    simpa using φ.val.le_of_opNorm_le (hD φ φ.property) y
  have habs (t : D × Bool) (y : E) : |labelSign t.2 * t.1.val y| ≤ ‖y‖ := by
    rw [abs_mul, abs_labelSign, one_mul]
    exact hφ t.1 y
  -- The norm is the supremum of the functionals `± φ`.
  have hsup (y : E) : ⨆ t : D × Bool, labelSign t.2 * t.1.val y = ‖y‖ := by
    refine le_antisymm (ciSup_le fun t ↦ (le_abs_self _).trans (habs t y))
      ((hlub y (mem_univ _)).2 ?_)
    rintro _ ⟨φ, hφD, rfl⟩
    have hbdd : BddAbove (range fun t : D × Bool ↦ labelSign t.2 * t.1.val y) :=
      ⟨_, forall_mem_range.2 fun t ↦ (le_abs_self _).trans (habs t y)⟩
    refine abs_le'.2 ⟨?_, ?_⟩
    · simpa using le_ciSup hbdd (⟨φ, hφD⟩, true)
    · simpa using le_ciSup hbdd (⟨φ, hφD⟩, false)
  have hm (t : D × Bool) (i : ι) : Measurable fun x ↦ labelSign t.2 * t.1.val (X i x) :=
    (t.1.val.continuous.measurable.comp (hX i)).const_mul _
  have h := hasSubgammaMGF_iSup_sum_sub_integral (P := P)
    (f := fun (t : D × Bool) i x ↦ labelSign t.2 * t.1.val (X i x)) hm
    (fun t i ↦ by rw [integral_const_mul, h0, mul_zero]) hb
    (fun i ↦ (hle i).mono fun x hx t ↦ (le_abs_self _).trans ((habs t _).trans hx))
    (fun t i ↦ .of_bound (hm t i).aestronglyMeasurable b
      ((hle i).mono fun x hx ↦ (habs t _).trans hx))
    (v := v) fun t i ↦ ?_
  · simpa only [← Finset.mul_sum, ← map_sum, hsup] using h
  · have hsq (x : β i) : (labelSign t.2 * t.1.val (X i x)) ^ 2 = t.1.val (X i x) ^ 2 := by
      rcases t with ⟨φ, σ⟩
      cases σ <;> simp
    simp only [hsq]
    exact hv i _ (hD _ t.1.property)

end ProbabilityTheory
