/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.PhiEntropy.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The `Φ`-entropy and the drops to an independent copy

Let `Φ` be convex with a concave derivative `ψ`, as for `Φ x = x²`, for `Φ x = x log x` and for
`Φ x = x ^ p` with `1 < p ≤ 2`. Let `D x y = Φ x - Φ y - ψ y (x - y)` be the Bregman divergence, and
let `Z'` be an independent copy of `Z`. Then
`E Φ(Z) - Φ(E Z) ≤ E[D Z Z'; Z' < Z]`.

For `Φ x = x²` this is the identity `Var Z = E[(Z - Z')₊²]`. The bound by
`MeasureTheory.ofReal_phiEntropy_le_lintegral_subgradient_sub` is the same with
`D Z Z' + D Z' Z = (ψ Z - ψ Z') (Z - Z')` in place of `D Z Z'`, hence weaker by a factor of about
two if `Z` is close to `Z'`.

The proof replaces `Z` by `min Z b` and differentiates in `b`. The right derivative of the left side
is `P(Z > b) (ψ b - ψ (E min Z b))`, that of the right side is `P(Z > b) (ψ b - E ψ(min Z b))`, and
Jensen's inequality for `ψ` compares them.

## Main results

* `MeasureTheory.hasDerivWithinAt_Ici_integral_of_lipschitz`: the right derivative of an integral of
  Lipschitz functions.
* `MeasureTheory.phiEntropy_le_integral_sub_max`: the bound for a bounded random variable.

The bound sharpens Lemma 14.4 of S. Boucheron, G. Lugosi and P. Massart, *Concentration
Inequalities*, Oxford University Press (2013).
-/

public section

open Set Filter
open scoped Topology NNReal

namespace MeasureTheory

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- An integral of `L`-Lipschitz functions is Lipschitz. -/
private theorem integrable_and_abs_integral_sub_le [IsFiniteMeasure μ] {H : Ω → ℝ → ℝ} {b₀ : ℝ}
    {L : ℝ≥0} (hm : ∀ b, AEStronglyMeasurable (fun ω ↦ H ω b) μ)
    (hi : Integrable (fun ω ↦ H ω b₀) μ) (hL : ∀ᵐ ω ∂μ, LipschitzWith L (H ω)) :
    (∀ b, Integrable (fun ω ↦ H ω b) μ) ∧
      LipschitzWith (L * μ.real univ).toNNReal fun b ↦ ∫ ω, H ω b ∂μ := by
  have hint (b : ℝ) : Integrable (fun ω ↦ H ω b) μ := by
    have h : Integrable (fun ω ↦ H ω b - H ω b₀) μ :=
      .of_bound (C := L * |b - b₀|) ((hm b).sub (hm b₀)) (hL.mono fun ω hω ↦ hω.norm_sub_le b b₀)
    exact (h.add hi).congr (.of_forall fun ω ↦ sub_add_cancel _ _)
  refine ⟨hint, LipschitzWith.of_dist_le_mul fun b c ↦ ?_⟩
  rw [Real.dist_eq, Real.dist_eq, ← integral_sub (hint b) (hint c)]
  rw [Real.coe_toNNReal _ (by positivity), mul_right_comm]
  exact norm_integral_le_of_norm_le_const (hL.mono fun ω hω ↦ hω.norm_sub_le b c)

/-- **The right derivative of an integral.** If the functions `H ω` are Lipschitz with a common
constant and have the right derivatives `H' ω` at `b₀`, then `b ↦ ∫ H ω b` has the right derivative
`∫ H' ω`. -/
theorem hasDerivWithinAt_Ici_integral_of_lipschitz [IsFiniteMeasure μ] {H : Ω → ℝ → ℝ} {H' : Ω → ℝ}
    {b₀ : ℝ} {L : ℝ≥0} (hm : ∀ b, AEStronglyMeasurable (fun ω ↦ H ω b) μ)
    (hi : Integrable (fun ω ↦ H ω b₀) μ) (hL : ∀ᵐ ω ∂μ, LipschitzWith L (H ω))
    (hd : ∀ᵐ ω ∂μ, HasDerivWithinAt (H ω) (H' ω) (Ici b₀) b₀) :
    HasDerivWithinAt (fun b ↦ ∫ ω, H ω b ∂μ) (∫ ω, H' ω ∂μ) (Ici b₀) b₀ := by
  have hint := (integrable_and_abs_integral_sub_le hm hi hL).1
  rw [← hasDerivWithinAt_Ioi_iff_Ici, hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi]
  have h : slope (fun b ↦ ∫ ω, H ω b ∂μ) b₀ = fun b ↦ ∫ ω, slope (H ω) b₀ b ∂μ := by
    ext b
    simp only [slope_def_field, integral_div, integral_sub (hint b) (hint b₀)]
  rw [h]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ (L : ℝ))
    (.of_forall fun b ↦ ?_) (.of_forall fun b ↦ hL.mono fun ω hω ↦ ?_) (integrable_const _)
    (hd.mono fun ω hω ↦ ?_)
  · simp only [slope_def_field]
    exact ((hm b).sub (hm b₀)).div₀ aestronglyMeasurable_const
  · rw [slope_def_field, norm_div]
    exact div_le_of_le_mul₀ (norm_nonneg _) L.coe_nonneg (hω.norm_sub_le b b₀)
  · rwa [← hasDerivWithinAt_Ioi_iff_Ici, hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi]
      at hω

/-- The right derivative of `b ↦ g (max y (min x b))`. -/
private theorem hasDerivWithinAt_comp_max_min {g g' : ℝ → ℝ} (hg : ∀ x, HasDerivAt g (g' x) x)
    (x y b : ℝ) :
    HasDerivWithinAt (fun b ↦ g (max y (min x b))) ({z | b < z}.indicator 1 x *
      ({z | z ≤ b}.indicator 1 y * g' b)) (Ici b) b := by
  rcases le_or_gt x b with hx | hx
  · have h : (fun b ↦ g (max y (min x b))) =ᶠ[𝓝[Ici b] b] fun _ ↦ g (max y x) := by
      filter_upwards [self_mem_nhdsWithin] with c hc
      rw [min_eq_left (hx.trans hc)]
    rw [indicator_of_notMem (by simpa using hx), zero_mul]
    exact (hasDerivWithinAt_const _ _ _).congr_of_eventuallyEq h (by rw [min_eq_left hx])
  rcases le_or_gt y b with hy | hy
  · have h : (fun b ↦ g (max y (min x b))) =ᶠ[𝓝[Ici b] b] g := by
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hx)] with c hc hcx
      rw [min_eq_right (le_of_lt hcx), max_eq_right (hy.trans hc)]
    rw [indicator_of_mem (by simpa using hx), indicator_of_mem (by simpa using hy)]
    simp only [Pi.one_apply, one_mul]
    exact (hg b).hasDerivWithinAt.congr_of_eventuallyEq h
      (by rw [min_eq_right hx.le, max_eq_right hy])
  · have h : (fun b ↦ g (max y (min x b))) =ᶠ[𝓝[Ici b] b] fun _ ↦ g y := by
      filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hy)] with c hc
      rw [max_eq_left ((min_le_right _ _).trans (le_of_lt hc))]
    rw [indicator_of_notMem (s := {z | z ≤ b}) (by simpa using hy), zero_mul, mul_zero]
    exact (hasDerivWithinAt_const _ _ _).congr_of_eventuallyEq h
      (by rw [max_eq_left ((min_le_right _ _).trans hy.le)])

private theorem lipschitzWith_comp_max_min {g : ℝ → ℝ} {K : ℝ≥0} (hg : LipschitzWith K g)
    (x y : ℝ) : LipschitzWith K fun b ↦ g (max y (min x b)) := by
  have h : LipschitzWith 1 fun b : ℝ ↦ max y (min x b) :=
    (LipschitzWith.id.const_min x).const_max y
  exact (hg.comp h).weaken (mul_one K).le

variable [IsProbabilityMeasure μ] {f : Ω → ℝ} {a T : ℝ} {Φ ψ : ℝ → ℝ}

/-- The function `b ↦ E g (min Z b)` is continuous with the right derivative `P(Z > b) g' b`. -/
private theorem continuous_and_hasDerivWithinAt_integral_comp_max_min (hf : AEMeasurable f μ)
    {g g' : ℝ → ℝ} (hg : ∀ x, HasDerivAt g (g' x) x) {K : ℝ≥0} (hK : LipschitzWith K g) (a : ℝ) :
    (Continuous fun b ↦ ∫ ω, g (max a (min (f ω) b)) ∂μ) ∧ ∀ b, a ≤ b →
      HasDerivWithinAt (fun b ↦ ∫ ω, g (max a (min (f ω) b)) ∂μ) (μ.real {ω | b < f ω} * g' b)
        (Ici b) b := by
  have hm (c : ℝ) : AEStronglyMeasurable (fun ω ↦ g (max a (min (f ω) c))) μ :=
    (hK.continuous.measurable.comp_aemeasurable
      (aemeasurable_const.max (hf.min aemeasurable_const))).aestronglyMeasurable
  have hi : Integrable (fun ω ↦ g (max a (min (f ω) a))) μ := by
    simp only [max_eq_left (min_le_right _ _), integrable_const]
  have hL : ∀ᵐ ω ∂μ, LipschitzWith K fun b ↦ g (max a (min (f ω) b)) :=
    .of_forall fun ω ↦ lipschitzWith_comp_max_min hK (f ω) a
  obtain ⟨hint, hlip⟩ := integrable_and_abs_integral_sub_le hm hi hL
  refine ⟨hlip.continuous, fun b hb ↦ ?_⟩
  refine (hasDerivWithinAt_Ici_integral_of_lipschitz hm (hint b) hL
    (.of_forall fun ω ↦ hasDerivWithinAt_comp_max_min hg (f ω) a b)).congr_deriv ?_
  have h1 : {z | z ≤ b}.indicator (1 : ℝ → ℝ) a = 1 := indicator_of_mem (by exact hb) _
  have h2 (ω : Ω) : {z | b < z}.indicator (1 : ℝ → ℝ) (f ω) = {ω | b < f ω}.indicator 1 ω := rfl
  have h3 : NullMeasurableSet {ω | b < f ω} μ := nullMeasurableSet_lt aemeasurable_const hf
  simp only [h1, h2, one_mul, integral_mul_const]
  rw [integral_indicator₀ h3]
  simp

/-- The mean divergence between the truncated variable and its copy is continuous in the level, and
this is its right derivative. -/
private theorem continuous_and_hasDerivWithinAt_integral_prod_sub_max (hf : AEMeasurable f μ)
    (hfa : ∀ᵐ ω ∂μ, f ω ∈ Icc a T) (hΦ : ∀ x, HasDerivAt Φ (ψ x) x) (hψ : Continuous ψ) {L : ℝ≥0}
    (hL : ∀ x, ‖ψ x‖₊ ≤ L) (hΦL : LipschitzWith L Φ) :
    (Continuous fun b ↦ ∫ p : Ω × Ω, (Φ (max (f p.2) (min (f p.1) b)) - Φ (f p.2) -
      ψ (f p.2) * (max (f p.2) (min (f p.1) b) - f p.2)) ∂μ.prod μ) ∧ ∀ b, a ≤ b →
    HasDerivWithinAt (fun b ↦ ∫ p : Ω × Ω, (Φ (max (f p.2) (min (f p.1) b)) - Φ (f p.2) -
      ψ (f p.2) * (max (f p.2) (min (f p.1) b) - f p.2)) ∂μ.prod μ)
      (μ.real {ω | b < f ω} * (ψ b - ∫ ω, ψ (max a (min (f ω) b)) ∂μ)) (Ici b) b := by
  have h1 : AEMeasurable (fun p : Ω × Ω ↦ f p.1) (μ.prod μ) := hf.comp_fst
  have h2 : AEMeasurable (fun p : Ω × Ω ↦ f p.2) (μ.prod μ) := hf.comp_snd
  have hΦm := hΦL.continuous.measurable
  have hψm := hψ.measurable
  have hm (c : ℝ) : AEStronglyMeasurable (fun p : Ω × Ω ↦ Φ (max (f p.2) (min (f p.1) c)) -
      Φ (f p.2) - ψ (f p.2) * (max (f p.2) (min (f p.1) c) - f p.2)) (μ.prod μ) := by
    have h3 : AEMeasurable (fun p : Ω × Ω ↦ max (f p.2) (min (f p.1) c)) (μ.prod μ) :=
      h2.max (h1.min aemeasurable_const)
    exact (((hΦm.comp_aemeasurable h3).sub (hΦm.comp_aemeasurable h2)).sub
      ((hψm.comp_aemeasurable h2).mul (h3.sub h2))).aestronglyMeasurable
  have hg (y x : ℝ) : HasDerivAt (fun c ↦ Φ c - Φ y - ψ y * (c - y)) (ψ x - ψ y) x := by
    exact (((hΦ x).sub_const (Φ y)).sub (((hasDerivAt_id' x).sub_const y).const_mul (ψ y)))
      |>.congr_deriv (by rw [mul_one])
  have hK (y : ℝ) : LipschitzWith (L + L) fun c ↦ Φ c - Φ y - ψ y * (c - y) := by
    refine lipschitzWith_of_nnNorm_deriv_le (fun x ↦ (hg y x).differentiableAt) fun x ↦ ?_
    rw [(hg y x).deriv]
    exact (nnNorm_sub_le _ _).trans (add_le_add (hL x) (hL y))
  have hi : Integrable (fun p : Ω × Ω ↦ Φ (max (f p.2) (min (f p.1) a)) -
      Φ (f p.2) - ψ (f p.2) * (max (f p.2) (min (f p.1) a) - f p.2)) (μ.prod μ) := by
    refine (integrable_zero _ _ _).congr ?_
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae hfa] with p hp
    simp [max_eq_left ((min_le_right (f p.1) a).trans hp.1)]
  have hlip : ∀ᵐ p ∂μ.prod μ, LipschitzWith (L + L) fun b ↦ Φ (max (f p.2) (min (f p.1) b)) -
      Φ (f p.2) - ψ (f p.2) * (max (f p.2) (min (f p.1) b) - f p.2) :=
    .of_forall fun p ↦ lipschitzWith_comp_max_min (hK (f p.2)) (f p.1) (f p.2)
  obtain ⟨hint, hc⟩ := integrable_and_abs_integral_sub_le hm hi hlip
  refine ⟨hc.continuous, fun b hb ↦ ?_⟩
  refine (hasDerivWithinAt_Ici_integral_of_lipschitz hm (hint b) hlip (.of_forall fun p ↦
    hasDerivWithinAt_comp_max_min (hg (f p.2)) (f p.1) (f p.2) b)).congr_deriv ?_
  have h4 (ω : Ω) : {z | b < z}.indicator (1 : ℝ → ℝ) (f ω) = {ω | b < f ω}.indicator 1 ω := rfl
  have h5 : NullMeasurableSet {ω | b < f ω} μ := nullMeasurableSet_lt aemeasurable_const hf
  rw [integral_prod_mul (fun ω ↦ {z | b < z}.indicator (1 : ℝ → ℝ) (f ω))
    fun ω ↦ {z | z ≤ b}.indicator (1 : ℝ → ℝ) (f ω) * (ψ b - ψ (f ω))]
  simp only [h4]
  rw [integral_indicator₀ h5]
  simp only [Pi.one_apply, integral_const, measureReal_restrict_apply_univ, smul_eq_mul, mul_one]
  congr 1
  have h6 : Integrable (fun ω ↦ ψ (max a (min (f ω) b))) μ :=
    .of_bound (C := L) (hψm.comp_aemeasurable
      (aemeasurable_const.max (hf.min aemeasurable_const))).aestronglyMeasurable
      (.of_forall fun ω ↦ hL _)
  have h7 : ∫ ω, (ψ b - ψ (max a (min (f ω) b))) ∂μ = ψ b - ∫ ω, ψ (max a (min (f ω) b)) ∂μ := by
    rw [integral_sub (integrable_const _) h6]
    simp
  rw [← h7]
  refine integral_congr_ae (hfa.mono fun ω hω ↦ ?_)
  rcases le_or_gt (f ω) b with h | h
  · simp [h, hω.1]
  · simp [h.not_ge, h.le, hb]

/-- The bound for a function `Φ` that is differentiable on the whole line with a bounded continuous
derivative. Only the concavity on the interval is needed. -/
private theorem phiEntropy_le_integral_sub_max_of_bounded (hf : AEMeasurable f μ)
    (hfa : ∀ᵐ ω ∂μ, f ω ∈ Icc a T) (haT : a ≤ T) (hΦ : ∀ x, HasDerivAt Φ (ψ x) x)
    (hψ : Continuous ψ) {L : ℝ≥0} (hL : ∀ x, ‖ψ x‖₊ ≤ L) (hψc : ConcaveOn ℝ (Icc a T) ψ) :
    phiEntropy Φ μ f ≤ ∫ p : Ω × Ω, (Φ (max (f p.1) (f p.2)) - Φ (f p.2) -
      ψ (f p.2) * (max (f p.1) (f p.2) - f p.2)) ∂μ.prod μ := by
  have hΦL : LipschitzWith L Φ := lipschitzWith_of_nnNorm_deriv_le
    (fun x ↦ (hΦ x).differentiableAt) fun x ↦ by rw [(hΦ x).deriv]; exact hL x
  have hm (b : ℝ) : AEMeasurable (fun ω ↦ max a (min (f ω) b)) μ :=
    aemeasurable_const.max (hf.min aemeasurable_const)
  have hmem {b : ℝ} (hb : b ∈ Icc a T) (ω : Ω) : max a (min (f ω) b) ∈ Icc a T :=
    ⟨le_max_left _ _, max_le haT ((min_le_right _ _).trans hb.2)⟩
  have hfst := Measure.quasiMeasurePreserving_fst (μ := μ) (ν := μ) |>.ae hfa
  have hsnd := Measure.quasiMeasurePreserving_snd (μ := μ) (ν := μ) |>.ae hfa
  -- Jensen's inequality for the concave function `ψ` and the truncated variable.
  have hJ (b : ℝ) (hb : b ∈ Ico a T) :
      ∫ ω, ψ (max a (min (f ω) b)) ∂μ ≤ ψ (∫ ω, max a (min (f ω) b) ∂μ) := by
    have hb' := Ico_subset_Icc_self hb
    refine hψc.le_map_integral hψ.continuousOn isClosed_Icc (.of_forall (hmem hb')) ?_
      (.of_bound (C := L) (hψ.measurable.comp_aemeasurable (hm b)).aestronglyMeasurable
        (.of_forall fun ω ↦ hL _))
    exact .of_mem_Icc a T (hm b) (.of_forall (hmem hb'))
  obtain ⟨hidc, hid⟩ := continuous_and_hasDerivWithinAt_integral_comp_max_min
    (g := fun x ↦ x) (g' := fun _ ↦ 1) hf hasDerivAt_id' LipschitzWith.id a
  obtain ⟨hΦc, hΦd⟩ := continuous_and_hasDerivWithinAt_integral_comp_max_min hf hΦ hΦL a
  obtain ⟨hcopyc, hcopy⟩ :=
    continuous_and_hasDerivWithinAt_integral_prod_sub_max hf hfa hΦ hψ hL hΦL
  have key := image_le_of_deriv_right_le_deriv_boundary
    (f := fun b ↦ ∫ ω, Φ (max a (min (f ω) b)) ∂μ - Φ (∫ ω, max a (min (f ω) b) ∂μ))
    (hΦc.sub (hΦL.continuous.comp hidc)).continuousOn
    (fun b hb ↦ (hΦd b hb.1).sub ((hΦ _).comp_hasDerivWithinAt b (hid b hb.1)))
    ?_ hcopyc.continuousOn (fun b hb ↦ hcopy b hb.1) (fun b hb ↦ ?_) (right_mem_Icc.2 haT)
  · refine (le_of_eq ?_).trans (key.trans_eq ?_)
    · rw [phiEntropy_def]
      have h : ∀ᵐ ω ∂μ, max a (min (f ω) T) = f ω :=
        hfa.mono fun ω hω ↦ by rw [min_eq_left hω.2, max_eq_right hω.1]
      have h' : ∀ᵐ ω ∂μ, Φ (max a (min (f ω) T)) = Φ (f ω) := h.mono fun ω hω ↦ by rw [hω]
      rw [integral_congr_ae h', integral_congr_ae h]
    · refine integral_congr_ae (hfst.mono fun p hp ↦ ?_)
      simp only [min_eq_left hp.2, max_comm (f p.2)]
  · have h (ω : Ω) : max a (min (f ω) a) = a := max_eq_left (min_le_right _ _)
    simp only [h, integral_const, probReal_univ, one_smul, sub_self]
    refine (integral_eq_zero_of_ae (hsnd.mono fun p hp ↦ ?_)).ge
    simp [max_eq_left ((min_le_right (f p.1) a).trans hp.1)]
  · simp only [mul_one]
    have h2 := mul_le_mul_of_nonneg_left (hJ b hb)
      (measureReal_nonneg (μ := μ) (s := {ω | b < f ω}))
    linarith

/-- **The `Φ`-entropy and the drops to an independent copy.** Let `Φ` have a concave continuous
derivative `ψ` on `[a, T]`, and let `f` have values in `[a, T]`. Then the `Φ`-entropy of `f` is at
most the mean of the Bregman divergence `Φ x - Φ y - ψ y (x - y)` between `x = f ω` and `y = f ω'`
over the pairs with `f ω' < f ω`. (For the other pairs the integrand below is zero.) For `Φ x = x²`
there is equality. The function `Φ` need not be convex. -/
theorem phiEntropy_le_integral_sub_max (hf : AEMeasurable f μ) (hfa : ∀ᵐ ω ∂μ, f ω ∈ Icc a T)
    (hΦ : ∀ x ∈ Icc a T, HasDerivWithinAt Φ (ψ x) (Icc a T) x) (hψ : ContinuousOn ψ (Icc a T))
    (hψc : ConcaveOn ℝ (Icc a T) ψ) :
    phiEntropy Φ μ f ≤ ∫ p : Ω × Ω, (Φ (max (f p.1) (f p.2)) - Φ (f p.2) -
      ψ (f p.2) * (max (f p.1) (f p.2) - f p.2)) ∂μ.prod μ := by
  obtain ⟨ω₀, hω₀⟩ := hfa.exists
  have haT : a ≤ T := hω₀.1.trans hω₀.2
  -- Extend `ψ` by constants, and `Φ` by integration.
  set ψ' : ℝ → ℝ := IccExtend haT ((Icc a T).domRestrict ψ)
  have hψ' : Continuous ψ' := hψ.domRestrict.Icc_extend'
  have hψe (x : ℝ) (hx : x ∈ Icc a T) : ψ' x = ψ x := IccExtend_of_mem haT _ hx
  set Φ' : ℝ → ℝ := fun x ↦ Φ a + ∫ t in a..x, ψ' t
  have hΦ' (x : ℝ) : HasDerivAt Φ' (ψ' x) x :=
    (hψ'.integral_hasStrictDerivAt a x).hasDerivAt.const_add _
  have hΦe (x : ℝ) (hx : x ∈ Icc a T) : Φ' x = Φ x := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (f := Φ) (f' := ψ') hx.1
      (fun y hy ↦ (hΦ y ⟨hy.1, hy.2.trans hx.2⟩).continuousWithinAt.mono
        (Icc_subset_Icc_right hx.2))
      (fun y hy ↦ by
        have hy' : y ∈ Ioo a T := ⟨hy.1, hy.2.trans_le hx.2⟩
        rw [hψe y (Ioo_subset_Icc_self hy')]
        exact (hΦ y (Ioo_subset_Icc_self hy')).hasDerivAt (Icc_mem_nhds hy'.1 hy'.2))
      (hψ'.intervalIntegrable _ _)
    simp only [Φ', h, add_sub_cancel]
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hψ
  have hL (x : ℝ) : ‖ψ' x‖₊ ≤ C.toNNReal := by
    rw [← NNReal.coe_le_coe, coe_nnNorm]
    exact (hC _ (projIcc a T haT x).property).trans (Real.le_coe_toNNReal C)
  have h := phiEntropy_le_integral_sub_max_of_bounded hf hfa haT hΦ' hψ' hL (hψc.congr fun x hx ↦
    (hψe x hx).symm)
  have hint : ∫ ω, f ω ∂μ ∈ Icc a T := (convex_Icc a T).integral_mem isClosed_Icc hfa
    (.of_mem_Icc a T hf hfa)
  rw [phiEntropy_def, integral_congr_ae (hfa.mono fun ω hω ↦ hΦe _ hω), hΦe _ hint,
    ← phiEntropy_def] at h
  refine h.trans_eq (integral_congr_ae ?_)
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hfa,
    Measure.quasiMeasurePreserving_snd.ae hfa] with p h1 h2
  rw [hΦe _ h2, hψe _ h2, hΦe _ ⟨h1.1.trans (le_max_left _ _), max_le h1.2 h2.2⟩]

end MeasureTheory
