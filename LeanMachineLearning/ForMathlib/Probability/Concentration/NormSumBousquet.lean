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
independent bounded centered vectors with the same law. The variance factor has the largest variance
of a functional of the sum, and not the second moment of its norm.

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

variable {ι β E : Type*} [Fintype ι] [MeasurableSpace β] {P : Measure β} [IsProbabilityMeasure P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [SecondCountableTopology E] [MeasurableSpace E]
  [BorelSpace E]

/-- **Bousquet's inequality for the norm of a sum of independent vectors** with the same law. Let
`‖X‖ ≤ b`, let `X` be centered, and let `v` be a bound for the variances `n 𝔼 (φ X) ^ 2` of the
functionals `φ` of norm at most `1`. Then `‖∑ i, X (x i)‖` minus its mean `m` is sub-gamma on the
right with the variance factor `v + 2 b m` and the scale parameter `b / 3`. -/
theorem hasSubgammaMGF_norm_sum_sub_integral {X : β → E} (hX : Measurable X)
    (h0 : ∀ φ : StrongDual ℝ E, ∫ x, φ (X x) ∂P = 0) {b : ℝ≥0} (hb : 0 < b)
    (hle : ∀ᵐ x ∂P, ‖X x‖ ≤ b) {v : ℝ≥0}
    (hv : ∀ φ : StrongDual ℝ E, ‖φ‖ ≤ 1 → Fintype.card ι * ∫ x, φ (X x) ^ 2 ∂P ≤ v) :
    HasSubgammaMGF (fun x : ι → β ↦ ‖∑ i, X (x i)‖ -
        ∫ y : ι → β, ‖∑ i, X (y i)‖ ∂Measure.pi fun _ ↦ P)
      (v + 2 * b * (∫ y : ι → β, ‖∑ i, X (y i)‖ ∂Measure.pi fun _ ↦ P).toNNReal) (b / 3)
      (Measure.pi fun _ ↦ P) := by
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
  have hm (t : D × Bool) : Measurable fun x ↦ labelSign t.2 * t.1.val (X x) :=
    (t.1.val.continuous.measurable.comp hX).const_mul _
  have h := hasSubgammaMGF_iSup_sum_sub_integral (ι := ι) (P := P)
    (f := fun (t : D × Bool) x ↦ labelSign t.2 * t.1.val (X x)) hm
    (fun t ↦ by rw [integral_const_mul, h0, mul_zero]) hb
    (hle.mono fun x hx t ↦ (le_abs_self _).trans ((habs t _).trans hx))
    (fun t ↦ .of_bound (hm t).aestronglyMeasurable b (hle.mono fun x hx ↦ (habs t _).trans hx))
    (v := v) fun t ↦ ?_
  · simpa only [← Finset.mul_sum, ← map_sum, hsup] using h
  · have hsq (x : β) : (labelSign t.2 * t.1.val (X x)) ^ 2 = t.1.val (X x) ^ 2 := by
      rw [← sq_abs, abs_mul, abs_labelSign, one_mul, sq_abs]
    simp only [hsq]
    exact hv _ (hD _ t.1.property)

end ProbabilityTheory
