/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Analysis.Normed.UnitBallNet
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.UnionBound
import LeanMachineLearning.ForMathlib.Probability.Moments.SubGaussian.Square
import LeanMachineLearning.ForMathlib.Analysis.InnerProductSpace.RankOne
public import Mathlib.Probability.Moments.SubGaussian

/-!
# Concentration of sums of row outer products over all directions

Talagrand, Appendix A.9, (A.55)--(A.56) and (A.60). Let `X i` be independent random vectors in a
finite-dimensional real inner product space `E` such that every projection `⟪X i, x⟫` with
`‖x‖ ≤ 1` is sub-Gaussian with parameter `c`. For a symmetric operator `C i` whose quadratic form
is the second moment `x ↦ 𝔼 ⟪X i, x⟫ ^ 2`, the operator
`T_J = ∑ i ∈ J, (rankOne (X i) - C i)` has small norm with high probability.

* `ProbabilityTheory.measureReal_opNorm_sum_rankOne_sub_gt_le`: for a fixed finite set `J`,
  `ℙ(8 s < ‖T_J‖) ≤ 4 * 25 ^ dim E * exp (-min (s ^ 2 / (1600 c ^ 2 |J|)) (s / (16 c)))`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Module
open scoped RealInnerProductSpace NNReal

namespace ProbabilityTheory

variable {Ω ι E : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Norm of a sum of centered row outer products, fixed index set.** Let `X i` be independent
random vectors with every projection to the unit ball sub-Gaussian with parameter `c`, and `C i`
symmetric operators with `⟪x, C i x⟫ = 𝔼 ⟪X i, x⟫ ^ 2`. For a finite set `J` and any real `s`,
`ℙ(8 s < ‖∑ i ∈ J, (X i ⊗ X i - C i)‖) ≤ 4 * 25 ^ dim E * exp (-min (s ^ 2 / (1600 c ^ 2 |J|))
(s / (16 c)))`. -/
theorem measureReal_opNorm_sum_rankOne_sub_gt_le [IsProbabilityMeasure μ] {X : ι → Ω → E}
    {c : ℝ≥0} (h_indep : iIndepFun X μ) (hX : ∀ i x, ‖x‖ ≤ 1 →
      HasSubgaussianMGF (fun ω => ⟪X i ω, x⟫) c μ)
    (C : ι → E →L[ℝ] E) (hCsymm : ∀ i x y, ⟪x, C i y⟫ = ⟪C i x, y⟫)
    (hC : ∀ i x, ⟪x, C i x⟫ = ∫ ω, ⟪X i ω, x⟫ ^ 2 ∂μ) (J : Finset ι) (s : ℝ) :
    μ.real {ω | 8 * s < ‖∑ i ∈ J, ((innerSL ℝ (X i ω)).smulRight (X i ω) - C i)‖} ≤
      4 * 25 ^ finrank ℝ E *
        Real.exp (-min (s ^ 2 / (2 * (J.card * (800 * (c : ℝ) ^ 2))))
          (s / (2 * (8 * (c : ℝ))))) := by
  obtain ⟨S, hSc, hS1, hS⟩ :=
    ContinuousLinearMap.exists_finset_opNorm_le_eight_mul_abs_inner_of_symmetric E
  set T : Ω → E →L[ℝ] E := fun ω =>
    ∑ i ∈ J, ((innerSL ℝ (X i ω)).smulRight (X i ω) - C i) with hT
  have hQ : ∀ ω x, ⟪x, T ω x⟫ = ∑ i ∈ J, (⟪X i ω, x⟫ ^ 2 - ⟪x, C i x⟫) := fun ω x =>
    inner_apply_sum_rankOne_sub (fun i => X i ω) C J x
  have hsymm : ∀ ω x y, ⟪x, T ω y⟫ = ⟪T ω x, y⟫ := fun ω x y =>
    inner_sum_rankOne_sub_symm (fun i => X i ω) C hCsymm J x y
  -- the tail bound at a fixed point of the unit ball
  have hfix : ∀ x : E, ‖x‖ ≤ 1 → μ.real {ω | s ≤ |∑ i ∈ J, (⟪X i ω, x⟫ ^ 2 - ⟪x, C i x⟫)|} ≤
      2 * Real.exp (-min (s ^ 2 / (2 * (J.card * (800 * (c : ℝ) ^ 2))))
        (s / (2 * (8 * (c : ℝ))))) := fun x hx => by
    have hind : iIndepFun (fun i ω => ⟪X i ω, x⟫) μ :=
      h_indep.comp (fun i v => ⟪v, x⟫) fun i => (continuous_id.inner continuous_const).measurable
    have := HasSubgaussianMGF.measureReal_abs_sum_sq_sub_integral_ge_le (Z := fun i ω => ⟪X i ω, x⟫)
      hind (fun i => hX i x hx) J s
    simpa only [hC] using this
  refine (measureReal_le_card_mul_of_forall_exists S
    (fun ω (hω : 8 * s < ‖T ω‖) => ?_) fun x hx => hfix x (hS1 x hx)).trans ?_
  · obtain ⟨x, hx, h⟩ := hS (T ω) (hsymm ω)
    rw [hQ] at h
    exact ⟨x, hx, show s ≤ _ by linarith only [h, hω]⟩
  · rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    have : (S.card : ℝ) ≤ 2 * 25 ^ finrank ℝ E := by exact_mod_cast hSc
    linarith only [this]

/-- **Union over all `j`-subsets** (A.60). Under the hypotheses of
`measureReal_opNorm_sum_rankOne_sub_gt_le`, for a finite set `I` of rows, the probability that some
`j`-subset `J ⊆ I` has `8 s < ‖∑ i ∈ J, (X i ⊗ X i - C i)‖` is at most
`(|I| choose j) * 4 * 25 ^ dim E * exp (-min (s ^ 2 / (1600 c ^ 2 j)) (s / (16 c)))`. -/
theorem measureReal_exists_card_opNorm_sum_rankOne_sub_gt_le [IsProbabilityMeasure μ]
    {X : ι → Ω → E} {c : ℝ≥0} (h_indep : iIndepFun X μ) (hX : ∀ i x, ‖x‖ ≤ 1 →
      HasSubgaussianMGF (fun ω => ⟪X i ω, x⟫) c μ)
    (C : ι → E →L[ℝ] E) (hCsymm : ∀ i x y, ⟪x, C i y⟫ = ⟪C i x, y⟫)
    (hC : ∀ i x, ⟪x, C i x⟫ = ∫ ω, ⟪X i ω, x⟫ ^ 2 ∂μ) (I : Finset ι) (j : ℕ) (s : ℝ) :
    μ.real {ω | ∃ J ⊆ I, J.card = j ∧
        8 * s < ‖∑ i ∈ J, ((innerSL ℝ (X i ω)).smulRight (X i ω) - C i)‖} ≤
      I.card.choose j * (4 * 25 ^ finrank ℝ E *
        Real.exp (-min (s ^ 2 / (2 * (j * (800 * (c : ℝ) ^ 2)))) (s / (2 * (8 * (c : ℝ)))))) := by
  rw [← Finset.card_powersetCard]
  refine measureReal_le_card_mul_of_forall_exists (Finset.powersetCard j I)
    (t := fun J => {ω | 8 * s < ‖∑ i ∈ J, ((innerSL ℝ (X i ω)).smulRight (X i ω) - C i)‖})
    (fun ω ⟨J, hJI, hJ, hω⟩ => ⟨J, Finset.mem_powersetCard.2 ⟨hJI, hJ⟩, hω⟩) fun J hJ => ?_
  have := measureReal_opNorm_sum_rankOne_sub_gt_le h_indep hX C hCsymm hC J s
  rwa [(Finset.mem_powersetCard.1 hJ).2] at this

end ProbabilityTheory
