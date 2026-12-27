/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Moments.ExpectedSup
public import Mathlib.Analysis.Normed.Module.HahnBanach
import TauCeti.MeasureTheory.Function.L1Space.Integrable

/-!
# The expected norm as an expected supremum

The norm of a vector is the largest value of the functionals of norm at most `1`. For an integrable
random vector `Y` of any real normed space this passes to expectations: `𝔼 ‖Y‖` is the expected
supremum of the process `φ ↦ φ Y` over the unit ball of the dual space. No separability is needed,
because `Y` is a limit in `L¹` of random vectors with finitely many values.

## Main results

* `ProbabilityTheory.expectedSup_strongDual_closedBall`: the identity.

## References

* R. van Handel, *Probability in High Dimension*, version of December 2016, Problem 7.14(a).
-/

public section

open MeasureTheory
open scoped ENNReal

namespace ProbabilityTheory

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [NormedAddCommGroup E]
  [NormedSpace ℝ E] {Y : Ω → E}

/-- For a random vector near one with finitely many values, finitely many functionals of norm at
most `1` recover the expected norm up to an error. -/
private lemma exists_finset_integral_norm_le (hY : Integrable Y μ) {η : ℝ} (hη : 0 < η) :
    ∃ (G : Finset (StrongDual ℝ E)) (hG : G.Nonempty), (∀ φ ∈ G, ‖φ‖ ≤ 1) ∧
      ∫ ω, ‖Y ω‖ ∂μ ≤ ∫ ω, G.sup' hG (fun φ ↦ φ (Y ω)) ∂μ + η := by
  classical
  obtain ⟨s, hs, hsL⟩ := (memLp_one_iff_integrable.2 hY).exists_simpleFunc_eLpNorm_sub_lt
    ENNReal.one_ne_top (ENNReal.ofReal_pos.2 (half_pos hη)).ne'
  have hsi : Integrable s μ := memLp_one_iff_integrable.1 hsL
  have hd : Integrable (fun ω ↦ ‖Y ω - s ω‖) μ := (hY.sub hsi).norm
  have hsmall : ∫ ω, ‖Y ω - s ω‖ ∂μ ≤ η / 2 := by
    refine (integral_norm_eq_lintegral_eNorm (hY.sub hsi).aestronglyMeasurable).trans_le ?_
    refine ENNReal.toReal_le_of_le_ofReal (half_pos hη).le (le_trans (le_of_eq ?_) hs.le)
    exact (eLpNorm_one_eq_lintegral_eNorm (hY.sub hsi).aestronglyMeasurable).symm
  choose ψ hψ hψv using fun v : E ↦ exists_dual_vector'' ℝ v
  set G : Finset (StrongDual ℝ E) := insert 0 (s.range.image ψ) with hG
  have hne : G.Nonempty := Finset.insert_nonempty _ _
  have hball : ∀ φ ∈ G, ‖φ‖ ≤ 1 := by
    intro φ hφ
    rcases Finset.mem_insert.1 hφ with rfl | hφ
    · simp
    · obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hφ
      exact hψ v
  refine ⟨G, hne, hball, ?_⟩
  have hint : Integrable (fun ω ↦ G.sup' hne fun φ ↦ φ (Y ω)) μ :=
    integrable_finset_sup' hne fun φ _ ↦ φ.integrable_comp hY
  have hpt (ω : Ω) : ‖Y ω‖ ≤ G.sup' hne (fun φ ↦ φ (Y ω)) + 2 * ‖Y ω - s ω‖ := by
    have h1 : ψ (s ω) (Y ω) ≤ G.sup' hne fun φ ↦ φ (Y ω) :=
      G.le_sup' (fun φ ↦ φ (Y ω)) (Finset.mem_insert_of_mem
        (Finset.mem_image_of_mem ψ (SimpleFunc.mem_range_self s ω)))
    have h2 : ψ (s ω) (s ω) = ‖s ω‖ := hψv (s ω)
    have h3 := (abs_le.1 ((ψ (s ω)).le_of_opNorm_le (hψ _) (Y ω - s ω))).1
    rw [map_sub, h2, one_mul] at h3
    have h4 := norm_sub_norm_le (Y ω) (s ω)
    linarith only [h1, h3, h4]
  have h := integral_mono hY.norm (hint.add (hd.const_mul 2)) hpt
  have h2 := integral_add hint (hd.const_mul 2)
  rw [integral_const_mul] at h2
  exact (h.trans_eq h2).trans (by linarith only [hsmall])

/-- **The expected norm is an expected supremum** over the unit ball of the dual space, for every
integrable random vector of a real normed space. -/
theorem expectedSup_strongDual_closedBall (hY : Integrable Y μ) :
    expectedSup (fun (φ : StrongDual ℝ E) ω ↦ φ (Y ω)) μ (Metric.closedBall 0 1) =
      ENNReal.ofReal (∫ ω, ‖Y ω‖ ∂μ) := by
  refine le_antisymm (iSup₂_le fun G hG ↦ iSup_le fun hGB ↦ ENNReal.ofReal_le_ofReal ?_) ?_
  · refine integral_mono (integrable_finset_sup' hG fun φ _ ↦ φ.integrable_comp hY) hY.norm
      fun ω ↦ Finset.sup'_le _ _ fun φ hφ ↦ ?_
    have h := φ.le_of_opNorm_le (mem_closedBall_zero_iff.1 (hGB hφ)) (Y ω)
    rw [one_mul] at h
    exact (le_abs_self _).trans h
  refine ENNReal.le_of_forall_pos_le_add fun η hη _ ↦ ?_
  obtain ⟨G, hG, hball, hle⟩ := exists_finset_integral_norm_le hY (NNReal.coe_pos.2 hη)
  refine (ENNReal.ofReal_le_ofReal hle).trans (ENNReal.ofReal_add_le.trans ?_)
  rw [ENNReal.ofReal_coe_nnreal]
  have hGB : (G : Set (StrongDual ℝ E)) ⊆ Metric.closedBall 0 1 := fun φ hφ ↦
    mem_closedBall_zero_iff.2 (hball φ (Finset.mem_coe.1 hφ))
  refine add_le_add_left ?_ _
  rw [expectedSup_def]
  exact le_iSup₂_of_le G hG (le_iSup_of_le hGB le_rfl)

end ProbabilityTheory
