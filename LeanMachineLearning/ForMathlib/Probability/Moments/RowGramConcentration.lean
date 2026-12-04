/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Analysis.Normed.UnitBallNet
public import LeanMachineLearning.ForMathlib.Probability.Moments.SubGaussianSquare
public import Mathlib.Analysis.InnerProductSpace.Dual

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

/-- **Quadratic form of a sum of centered rank-one operators.** For rows `X i`, operators `C i`
and a finite set `J`,
`⟪x, (∑ i ∈ J, (rankOne (X i) - C i)) x⟫ = ∑ i ∈ J, (⟪X i, x⟫ ^ 2 - ⟪x, C i x⟫)`. -/
theorem inner_apply_sum_rankOne_sub {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (X : ι → E) (C : ι → E →L[ℝ] E) (J : Finset ι) (x : E) :
    ⟪x, (∑ i ∈ J, ((innerSL ℝ (X i)).smulRight (X i) - C i)) x⟫ =
      ∑ i ∈ J, (⟪X i, x⟫ ^ 2 - ⟪x, C i x⟫) := by
  simp only [sum_apply, sub_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
    inner_sum, inner_sub_right, inner_smul_right]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [real_inner_comm x (X i), sq]

/-- **Symmetry of a sum of centered rank-one operators.** If every `C i` is symmetric, so is
`∑ i ∈ J, (rankOne (X i) - C i)`. -/
theorem inner_sum_rankOne_sub_symm {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (X : ι → E) (C : ι → E →L[ℝ] E) (hC : ∀ i x y, ⟪x, C i y⟫ = ⟪C i x, y⟫) (J : Finset ι)
    (x y : E) :
    ⟪x, (∑ i ∈ J, ((innerSL ℝ (X i)).smulRight (X i) - C i)) y⟫ =
      ⟪(∑ i ∈ J, ((innerSL ℝ (X i)).smulRight (X i) - C i)) x, y⟫ := by
  simp only [sum_apply, sub_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
    inner_sum, sum_inner, inner_sub_right, inner_sub_left, inner_smul_right, inner_smul_left]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hC i x y]
  simp only [RCLike.conj_to_real]
  rw [real_inner_comm x (X i)]
  ring

/-- **Quadratic form bound from an operator-norm bound.** If
`‖∑ i ∈ J, (rankOne (X i) - id)‖ ≤ t`, then `∑ i ∈ J, ⟪X i, x⟫ ^ 2 ≤ (|J| + t) ‖x‖ ^ 2`. -/
theorem sum_sq_inner_le_of_norm_sum_rankOne_sub_id_le {ι E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (X : ι → E) (J : Finset ι) {t : ℝ}
    (h : ‖∑ i ∈ J, ((innerSL ℝ (X i)).smulRight (X i) - ContinuousLinearMap.id ℝ E)‖ ≤ t)
    (x : E) : ∑ i ∈ J, ⟪X i, x⟫ ^ 2 ≤ (J.card + t) * ‖x‖ ^ 2 := by
  set T : E →L[ℝ] E := ∑ i ∈ J, ((innerSL ℝ (X i)).smulRight (X i) - ContinuousLinearMap.id ℝ E)
    with hT
  have hq : ⟪x, T x⟫ = ∑ i ∈ J, ⟪X i, x⟫ ^ 2 - J.card * ‖x‖ ^ 2 := by
    rw [hT, inner_apply_sum_rankOne_sub]
    simp [Finset.sum_sub_distrib]
  have h1 : ⟪x, T x⟫ ≤ t * ‖x‖ ^ 2 :=
    calc ⟪x, T x⟫ ≤ ‖x‖ * ‖T x‖ := real_inner_le_norm _ _
      _ ≤ ‖x‖ * (‖T‖ * ‖x‖) := by gcongr; exact T.le_opNorm x
      _ ≤ ‖x‖ * (t * ‖x‖) := by gcongr
      _ = t * ‖x‖ ^ 2 := by ring
  nlinarith

/-- **The Gram form is at most `2 N ‖x‖²` once the operator norm is at most `N`.** Over all of a
finite index type `ι` with `N = |ι|`, `‖∑ i, (rankOne (X i) - id)‖ ≤ N` gives
`∑ i, ⟪X i, x⟫ ^ 2 ≤ 2 N ‖x‖ ^ 2`. -/
theorem sum_sq_inner_le_two_mul_card_of_norm_sum_rankOne_sub_id_le {ι E : Type*} [Fintype ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (X : ι → E)
    (h : ‖∑ i, ((innerSL ℝ (X i)).smulRight (X i) - ContinuousLinearMap.id ℝ E)‖ ≤
      Fintype.card ι) (x : E) :
    ∑ i, ⟪X i, x⟫ ^ 2 ≤ 2 * Fintype.card ι * ‖x‖ ^ 2 := by
  have := sum_sq_inner_le_of_norm_sum_rankOne_sub_id_le X Finset.univ h x
  rw [Finset.card_univ] at this
  linarith

/-- **Norm bound for a linear combination of rows.** If `∑ i, c i ^ 2 ≤ B` and
`∑ i, ⟪X i, x⟫ ^ 2 ≤ A * ‖x‖ ^ 2` for all `x`, with `0 ≤ A`, then `‖∑ i, c i • X i‖ ^ 2 ≤ B * A`. -/
theorem norm_sum_smul_sq_le_of_sum_sq_inner_le {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (X : ι → E) (c : ι → ℝ) {A B : ℝ} (hA : 0 ≤ A)
    (hc : ∑ i, c i ^ 2 ≤ B) (hX : ∀ x : E, ∑ i, ⟪X i, x⟫ ^ 2 ≤ A * ‖x‖ ^ 2) :
    ‖∑ i, c i • X i‖ ^ 2 ≤ B * A := by
  set w : E := ∑ i, c i • X i with hw
  rcases (sq_nonneg ‖w‖).eq_or_lt with hw0 | hwpos
  · rw [← hw0]
    exact mul_nonneg ((Finset.sum_nonneg fun _ _ => sq_nonneg _).trans hc) hA
  · have hinner : ‖w‖ ^ 2 = ∑ i, c i * ⟪X i, w⟫ := by
      calc ‖w‖ ^ 2 = ⟪w, w⟫ := (real_inner_self_eq_norm_sq w).symm
        _ = ∑ i, c i * ⟪X i, w⟫ := by
            rw [hw, sum_inner]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [real_inner_smul_left]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ι) c fun i => ⟪X i, w⟫
    have hsq : (‖w‖ ^ 2) ^ 2 ≤ B * (A * ‖w‖ ^ 2) := by
      rw [← hinner] at hcs
      exact hcs.trans (mul_le_mul hc (hX w) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        ((Finset.sum_nonneg fun _ _ => sq_nonneg _).trans hc))
    have hsq' : ‖w‖ ^ 2 * ‖w‖ ^ 2 ≤ B * A * ‖w‖ ^ 2 := by nlinarith
    exact le_of_mul_le_mul_right hsq' hwpos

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
  obtain ⟨A, hA1, hAc, hAn⟩ := exists_finset_unitBall_net E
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
  have hmid : ∀ a ∈ A, ∀ b ∈ A, ‖(1 / 2 : ℝ) • (a + b)‖ ≤ 1 ∧ ‖(1 / 2 : ℝ) • (a - b)‖ ≤ 1 :=
    fun a ha b hb => by
      have h1 := hA1 a ha
      have h2 := hA1 b hb
      constructor
      · rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
        linarith [norm_add_le a b]
      · rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
        linarith [norm_sub_le a b]
  have hsub : {ω | 8 * s < ‖T ω‖} ⊆ ⋃ p ∈ A ×ˢ A,
      ({ω | s ≤ |∑ i ∈ J, (⟪X i ω, (1 / 2 : ℝ) • (p.1 + p.2)⟫ ^ 2 -
          ⟪(1 / 2 : ℝ) • (p.1 + p.2), C i ((1 / 2 : ℝ) • (p.1 + p.2))⟫)|} ∪
       {ω | s ≤ |∑ i ∈ J, (⟪X i ω, (1 / 2 : ℝ) • (p.1 - p.2)⟫ ^ 2 -
          ⟪(1 / 2 : ℝ) • (p.1 - p.2), C i ((1 / 2 : ℝ) • (p.1 - p.2))⟫)|}) := fun ω hω => by
    by_contra hcon
    simp only [Set.mem_iUnion, Set.mem_union, Set.mem_ofPred_eq, exists_prop, not_exists, not_and,
      not_or, not_le, Finset.mem_product, and_imp, Prod.forall] at hcon
    refine (show 8 * s < ‖T ω‖ from hω).not_ge ?_
    refine ContinuousLinearMap.opNorm_le_eight_mul_of_symmetric_of_net (T ω) (hsymm ω)
      (A := A) hAn fun a ha b hb => ?_
    obtain ⟨h1, h2⟩ := hcon a b ha hb
    rw [hQ, hQ]
    exact ⟨h1.le, h2.le⟩
  calc μ.real {ω | 8 * s < ‖T ω‖}
      ≤ μ.real (⋃ p ∈ A ×ˢ A, _) := measureReal_mono hsub (measure_ne_top μ _)
    _ ≤ ∑ p ∈ A ×ˢ A, μ.real (_ ∪ _) := measureReal_biUnion_finset_le _ _
    _ ≤ ∑ p ∈ A ×ˢ A, (2 * (2 * Real.exp (-min (s ^ 2 / (2 * (J.card * (800 * (c : ℝ) ^ 2))))
          (s / (2 * (8 * (c : ℝ))))))) := by
        refine Finset.sum_le_sum fun p hp => ?_
        obtain ⟨ha, hb⟩ := Finset.mem_product.1 hp
        obtain ⟨h1, h2⟩ := hmid p.1 ha p.2 hb
        exact (measureReal_union_le _ _).trans (by
          have := hfix _ h1
          have := hfix _ h2
          linarith)
    _ = (A.card * A.card : ℕ) * (2 * (2 * Real.exp (-min
          (s ^ 2 / (2 * (J.card * (800 * (c : ℝ) ^ 2)))) (s / (2 * (8 * (c : ℝ))))))) := by
        rw [Finset.sum_const, Finset.card_product, nsmul_eq_mul]
    _ ≤ (25 ^ finrank ℝ E : ℕ) * (2 * (2 * Real.exp (-min
          (s ^ 2 / (2 * (J.card * (800 * (c : ℝ) ^ 2)))) (s / (2 * (8 * (c : ℝ))))))) := by
        refine mul_le_mul_of_nonneg_right (Nat.cast_le.2 ?_) (by positivity)
        calc A.card * A.card ≤ 5 ^ finrank ℝ E * 5 ^ finrank ℝ E := Nat.mul_le_mul hAc hAc
          _ = 25 ^ finrank ℝ E := by rw [← mul_pow]; norm_num
    _ = 4 * 25 ^ finrank ℝ E * Real.exp (-min
          (s ^ 2 / (2 * (J.card * (800 * (c : ℝ) ^ 2)))) (s / (2 * (8 * (c : ℝ))))) := by
        push_cast; ring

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
  have hsub : {ω | ∃ J ⊆ I, J.card = j ∧
        8 * s < ‖∑ i ∈ J, ((innerSL ℝ (X i ω)).smulRight (X i ω) - C i)‖} ⊆
      ⋃ J ∈ Finset.powersetCard j I,
        {ω | 8 * s < ‖∑ i ∈ J, ((innerSL ℝ (X i ω)).smulRight (X i ω) - C i)‖} :=
    fun ω ⟨J, hJI, hJ, hω⟩ => Set.mem_biUnion (Finset.mem_powersetCard.2 ⟨hJI, hJ⟩) hω
  calc _ ≤ μ.real (⋃ J ∈ Finset.powersetCard j I, _) :=
        measureReal_mono hsub (measure_ne_top μ _)
    _ ≤ ∑ J ∈ Finset.powersetCard j I, μ.real _ :=
        measureReal_biUnion_finset_le _ _
    _ ≤ ∑ J ∈ Finset.powersetCard j I, (4 * 25 ^ finrank ℝ E *
        Real.exp (-min (s ^ 2 / (2 * (j * (800 * (c : ℝ) ^ 2)))) (s / (2 * (8 * (c : ℝ)))))) := by
        refine Finset.sum_le_sum fun J hJ => ?_
        have := measureReal_opNorm_sum_rankOne_sub_gt_le h_indep hX C hCsymm hC J s
        rwa [(Finset.mem_powersetCard.1 hJ).2] at this
    _ = _ := by
        rw [Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul]

end ProbabilityTheory
