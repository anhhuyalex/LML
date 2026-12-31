/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.KantorovichRubinstein

/-!
# Bounding the `1`-Wasserstein distance without a moment hypothesis

By the Kantorovich–Rubinstein duality, `W₁(μ, ν)` is the supremum of `∫ f dμ - ∫ f dν` over the
`1`-Lipschitz functions `f`, when both measures have a finite first moment. In applications such as
Stein's method the measure `μ` is arbitrary, and one can only bound the difference for the
`1`-Lipschitz functions that are `μ`-integrable. This is enough: the bound on the truncated
distances `min (dist x₀ y) n` already forces the first moment of `μ` to be finite.

## Main results

* `TauCeti.wassersteinEDist_one_le_of_forall_integrable_lipschitzWith`: a bound on
  `∫ f dμ - ∫ f dν` for every `μ`-integrable `1`-Lipschitz `f` bounds `W₁(μ, ν)`.

## References

* C. Villani, *Topics in Optimal Transportation*, Theorem 1.14.
-/

public section

open MeasureTheory
open scoped ENNReal NNReal

namespace TauCeti

variable {X : Type*} [MeasurableSpace X] {μ ν : Measure X} [PseudoMetricSpace X]
  [OpensMeasurableSpace X] [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

/-- If the differences `∫ f dμ - ∫ f dν` of the `μ`-integrable `1`-Lipschitz functions are at most
`S < ∞`, and `ν` has a finite first moment, then so has `μ`. -/
theorem hasFiniteMoment_one_of_forall_integrable_lipschitzWith (hν : HasFiniteMoment 1 ν)
    {S : ℝ≥0∞} (hS : S ≠ ∞) (h : ∀ f : X → ℝ, LipschitzWith 1 f → Integrable f μ →
      ENNReal.ofReal (∫ x, f x ∂μ - ∫ x, f x ∂ν) ≤ S) : HasFiniteMoment 1 μ := by
  obtain ⟨x₀, -⟩ := hasFiniteMoment_def.1 hν
  have hd : LipschitzWith 1 fun y ↦ dist y x₀ := LipschitzWith.dist_left x₀
  -- the truncated distances are `1`-Lipschitz and bounded
  have htrunc (n : ℕ) : ∫⁻ y, edist y x₀ ⊓ n ∂μ ≤ S + ENNReal.ofReal (∫ y, dist y x₀ ∂ν) := by
    have hg : LipschitzWith 1 fun y ↦ min (dist y x₀) (n : ℝ) := hd.min_const n
    have hg0 (y : X) : 0 ≤ min (dist y x₀) (n : ℝ) := le_min dist_nonneg n.cast_nonneg
    have hgμ : Integrable (fun y ↦ min (dist y x₀) (n : ℝ)) μ :=
      .of_bound hg.continuous.aestronglyMeasurable n
        (.of_forall fun y ↦ by rw [Real.norm_of_nonneg (hg0 y)]; exact min_le_right _ _)
    calc ∫⁻ y, edist y x₀ ⊓ n ∂μ = ENNReal.ofReal (∫ y, min (dist y x₀) (n : ℝ) ∂μ) := by
          rw [ofReal_integral_eq_lintegral_ofReal hgμ (.of_forall hg0)]
          simp [ENNReal.ofReal_min, edist_dist]
      _ = ENNReal.ofReal ((∫ y, min (dist y x₀) (n : ℝ) ∂μ - ∫ y, min (dist y x₀) (n : ℝ) ∂ν) +
            ∫ y, min (dist y x₀) (n : ℝ) ∂ν) := by rw [sub_add_cancel]
      _ ≤ _ := by
          refine ENNReal.ofReal_add_le.trans (add_le_add (h _ hg hgμ) ?_)
          refine ENNReal.ofReal_le_ofReal (integral_mono (hν.integrable_of_lipschitzWith hg)
            (hν.integrable_of_lipschitzWith hd) fun y ↦ min_le_left _ _)
  -- they increase to the distance
  have hsup : ∫⁻ y, edist y x₀ ∂μ = ⨆ n : ℕ, ∫⁻ y, edist y x₀ ⊓ n ∂μ := by
    rw [← lintegral_iSup (fun n ↦ measurable_edist_left.min measurable_const)
      fun m n hmn y ↦ inf_le_inf_left _ (Nat.cast_le.2 hmn)]
    refine lintegral_congr fun y ↦ ?_
    rw [← inf_iSup_eq, ENNReal.iSup_natCast, inf_top_eq]
  refine hasFiniteMoment_def.2 ⟨x₀, memLp_dist_iff_memLp_edist.1 (memLp_one_iff_integrable.2
    ⟨hd.continuous.aestronglyMeasurable, ?_⟩)⟩
  rw [hasFiniteIntegral_def]
  calc ∫⁻ y, ‖dist y x₀‖ₑ ∂μ = ∫⁻ y, edist y x₀ ∂μ :=
        lintegral_congr fun y ↦ by rw [Real.eNorm_of_nonneg dist_nonneg, edist_dist]
    _ ≤ S + ENNReal.ofReal (∫ y, dist y x₀ ∂ν) := hsup.trans_le (iSup_le htrunc)
    _ < ∞ := ENNReal.add_lt_top.2 ⟨hS.lt_top, ENNReal.ofReal_lt_top⟩

/-- **A dual bound on `W₁` for an arbitrary source.** Let `ν` have a finite first moment. If
`∫ f dμ - ∫ f dν ≤ S` for every `μ`-integrable `1`-Lipschitz function `f`, then `W₁(μ, ν) ≤ S`. No
moment of `μ` is assumed. -/
theorem wassersteinEDist_one_le_of_forall_integrable_lipschitzWith [SecondCountableTopology X]
    [StandardBorelSpace X] (hν : HasFiniteMoment 1 ν) {S : ℝ≥0∞}
    (h : ∀ f : X → ℝ, LipschitzWith 1 f → Integrable f μ →
      ENNReal.ofReal (∫ x, f x ∂μ - ∫ x, f x ∂ν) ≤ S) : wassersteinEDist 1 μ ν ≤ S := by
  rcases eq_or_ne S ∞ with rfl | hS
  · exact le_top
  have hμ := hasFiniteMoment_one_of_forall_integrable_lipschitzWith hν hS h
  rw [wassersteinEDist_one_eq_iSup hμ hν]
  exact iSup₂_le fun f hf ↦ h f hf (hμ.integrable_of_lipschitzWith hf)

end TauCeti
