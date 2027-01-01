/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.MeasureTheory.Group.IntegralConvolution
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.LogIntegral.JensenLog
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Moment.SquareDiv
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.IntegrableOfBound
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Moment.BoundedMoments
import LeanMachineLearning.ForMathlib.Probability.ModifiedLogSobolev
import LeanMachineLearning.ForMathlib.Probability.Moments.Variance
public import LeanMachineLearning.ForMathlib.Analysis.Convex.JointlyConvexBregman
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.PhiEntropy.Product
public import TauCeti.Analysis.Convex.Midpoint.Basic

/-!
# Splitting a random variable into a known and a hidden part

Let `V` and `W` be independent with laws `κ` and `ρ`, and suppose that `V` is known and `W` is
hidden. The mean of `F (V + W)` given `V` is `∫ F (V + w) dρ(w)`, and `splitIntegral J F κ ρ` is the
mean of a function `J` of it. This file compares the splittings of the same sum `V + W`, that is, of
the same convolution `κ ∗ ρ`. If a part `δ` moves from the hidden to the known variable, then the
split integral of a convex function increases. If `J` has a jointly convex Bregman divergence, as
`J x = x * log x` and `J x = ‖x‖ ^ 2`, the increase itself is larger if more is known already: this
is the subadditivity of the `Φ`-entropy for a product measure.

In inference these are statements about a channel with input `V + W`: an overlap (`J (u, z) =
u ^ 2 / z`) and a mutual information (`J x = x * log x`) increase if more of the input is known, and
the mutual information is convex in the variance of the known part if the input is Gaussian. They
hold without any regularity of the channel, and for all laws and not only Gaussian ones.

## Main results

* `MeasureTheory.splitIntegral_conv_le`: `J` convex, the split integral increases.
* `MeasureTheory.splitIntegral_add_le`: the increase is larger if more is known, for functions with
  a jointly convex Bregman divergence.
* `MeasureTheory.splitIntegral_mul_log_conv_sub_le`: a bound of the increase by the second moment
  of `δ`, if `F` is Lipschitz.
* `MeasureTheory.monotoneOn_splitIntegral` and `MeasureTheory.convexOn_splitIntegral`:
  monotonicity and convexity in the size of the known part, for a convolution semigroup.
* `MeasureTheory.integral_norm_sq_div_conv_le`, `MeasureTheory.monotoneOn_integral_norm_sq_div`: the
  monotonicity of a posterior overlap, for unbounded functions.
-/

@[expose] public section

open Set
open scoped MeasureTheory NNReal

namespace MeasureTheory

/-! ### Entropy inequalities -/

section Entropy

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {m M : ℝ}

/-- `f log g` is integrable if `f` and `g` have values in `[m, M]` with `m > 0`. -/
theorem integrable_mul_log_of_mem_Icc {μ : Measure α} [IsFiniteMeasure μ] {f g : α → ℝ}
    (hf : Measurable f) (hg : Measurable g) (hm : 0 < m) (hfb : ∀ x, f x ∈ Icc m M)
    (hgb : ∀ x, g x ∈ Icc m M) : Integrable (fun x => f x * Real.log (g x)) μ := by
  refine (Integrable.of_mem_Icc m M hf.aemeasurable (.of_forall hfb)).mul_bdd
    (c := max |Real.log m| |Real.log M|) (Real.measurable_log.comp hg).aestronglyMeasurable
    (.of_forall fun x => ?_)
  exact abs_le_max_abs_abs (Real.log_le_log hm (hgb x).1)
    (Real.log_le_log (hm.trans_le (hgb x).1) (hgb x).2)

end Entropy

/-! ### Splittings of a convolution -/

section Split

variable {E G : Type*} [AddCommMonoid E] [MeasurableSpace E]

/-- The mean of `J (E[F (V + W) | V])`, where `V` and `W` are independent with laws `κ` and `ρ`:
`V` is the known and `W` the hidden part of `V + W`. -/
noncomputable def splitIntegral [NormedAddCommGroup G] [NormedSpace ℝ G] (J : G → ℝ) (F : E → G)
    (κ ρ : Measure E) : ℝ :=
  ∫ v, J (∫ w, F (v + w) ∂ρ) ∂κ

theorem splitIntegral_def [NormedAddCommGroup G] [NormedSpace ℝ G] (J : G → ℝ) (F : E → G)
    (κ ρ : Measure E) : splitIntegral J F κ ρ = ∫ v, J (∫ w, F (v + w) ∂ρ) ∂κ := (rfl)

variable [MeasurableAdd₂ E] [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
  [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G] {F : E → G} {K : Set G}
  {κ δ δ' ρ : Measure E} [IsProbabilityMeasure κ] [IsProbabilityMeasure δ]
  [IsProbabilityMeasure δ'] [IsProbabilityMeasure ρ]

omit [NormedSpace ℝ G] [CompleteSpace G] in
/-- A function with values in a compact set is integrable. -/
private theorem integrable_of_mem_isCompact {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {f : α → G} (hf : Measurable f) (hK : IsCompact K) (hfK : ∀ x, f x ∈ K) :
    Integrable f μ :=
  integrable_comp_of_ae_mem_isCompact hK hf.aestronglyMeasurable (.of_forall hfK) continuous_id

omit [NormedSpace ℝ G] [CompleteSpace G] in
/-- `J ∘ f` is integrable if `J` is continuous on a compact set and `f` has values in it. -/
private theorem integrable_comp_of_continuousOn_of_isCompact {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ] {f : α → G} {J : G → ℝ} (hf : Measurable f)
    (hK : IsCompact K) (hfK : ∀ x, f x ∈ K) (hJ : ContinuousOn J K) :
    Integrable (fun x => J (f x)) μ :=
  hJ.integrable_comp_of_isCompact hK hf.aestronglyMeasurable (.of_forall hfK)

omit [CompleteSpace G] in
theorem measurable_integral_comp_add (hF : Measurable F) :
    Measurable fun v => ∫ w, F (v + w) ∂ρ :=
  (StronglyMeasurable.integral_prod_right' (f := fun p : E × E => F (p.1 + p.2))
    (hF.comp measurable_add).stronglyMeasurable).measurable

theorem integral_comp_add_mem (hF : Measurable F) (hK : IsCompact K) (hKc : Convex ℝ K)
    (hFK : ∀ x, F x ∈ K) (v : E) : ∫ w, F (v + w) ∂ρ ∈ K :=
  hKc.integral_mem hK.isClosed (.of_forall fun _ => hFK _)
    (integrable_of_mem_isCompact (hF.comp (measurable_const_add v)) hK fun _ => hFK _)

omit [CompleteSpace G] in
/-- The conditional mean if the hidden part is a sum. -/
theorem integral_comp_add_conv (hF : Measurable F) (hK : IsCompact K) (hFK : ∀ x, F x ∈ K)
    (v : E) : ∫ x, F (v + x) ∂(δ ∗ ρ) = ∫ u, ∫ w, F (v + u + w) ∂ρ ∂δ := by
  rw [integral_conv (f := fun x => F (v + x)) (integrable_of_mem_isCompact
    (hF.comp (measurable_const_add v)) hK fun _ => hFK _)]
  simp only [add_assoc]

/-- The split integral if the known part is a sum. -/
theorem splitIntegral_conv_left {J : G → ℝ} (hF : Measurable F) (hK : IsCompact K)
    (hKc : Convex ℝ K) (hFK : ∀ x, F x ∈ K) (hJ : ContinuousOn J K) :
    splitIntegral J F (κ ∗ δ) ρ = ∫ v, ∫ u, J (∫ w, F (v + u + w) ∂ρ) ∂δ ∂κ := by
  rw [splitIntegral_def, integral_conv]
  exact integrable_comp_of_continuousOn_of_isCompact (measurable_integral_comp_add hF) hK
    (integral_comp_add_mem hF hK hKc hFK) hJ

/-- The inner integral in `splitIntegral_conv_left` is integrable. -/
theorem integrable_integral_comp_add_add {J : G → ℝ} (hF : Measurable F) (hK : IsCompact K)
    (hKc : Convex ℝ K) (hFK : ∀ x, F x ∈ K) (hJ : ContinuousOn J K) :
    Integrable (fun v => ∫ u, J (∫ w, F (v + u + w) ∂ρ) ∂δ) κ :=
  Integrable.integral_prod_left (f := fun p : E × E => J (∫ w, F (p.1 + p.2 + w) ∂ρ))
    (integrable_comp_of_continuousOn_of_isCompact
      ((measurable_integral_comp_add hF).comp measurable_add) hK
      (fun _ => integral_comp_add_mem hF hK hKc hFK _) hJ)

/-- **A convex function of the conditional mean increases if more is known.** The part `δ` of the
sum moves from the hidden to the known variable. -/
theorem splitIntegral_conv_le {J : G → ℝ} (hF : Measurable F) (hK : IsCompact K)
    (hFK : ∀ x, F x ∈ K) (hJ : ConvexOn ℝ K J) (hJc : ContinuousOn J K) :
    splitIntegral J F κ (δ ∗ ρ) ≤ splitIntegral J F (κ ∗ δ) ρ := by
  have hU := measurable_integral_comp_add (ρ := ρ) hF
  have hUK := integral_comp_add_mem (ρ := ρ) hF hK hJ.1 hFK
  rw [splitIntegral_conv_left hF hK hJ.1 hFK hJc, splitIntegral_def]
  refine integral_mono (integrable_comp_of_continuousOn_of_isCompact
    (measurable_integral_comp_add hF) hK (integral_comp_add_mem hF hK hJ.1 hFK) hJc)
    (integrable_integral_comp_add_add hF hK hJ.1 hFK hJc) fun v => ?_
  dsimp only
  rw [integral_comp_add_conv hF hK hFK]
  have hv : Measurable fun u => ∫ w, F (v + u + w) ∂ρ := hU.comp (measurable_const_add v)
  exact hJ.map_integral_le hJc hK.isClosed (.of_forall fun u => hUK _)
    (integrable_of_mem_isCompact hv hK fun u => hUK (v + u))
    (integrable_comp_of_continuousOn_of_isCompact (f := fun u => ∫ w, F (v + u + w) ∂ρ) hv hK
      (fun u => hUK (v + u)) hJc)

end Split

section SplitBregman

variable {E G : Type*} [AddCommMonoid E] [MeasurableSpace E] [MeasurableAdd₂ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G] [MeasurableSpace G] [BorelSpace G]
  [SecondCountableTopology G] {F : E → G} {J : G → ℝ} {K s : Set G} {κ δ δ' ρ : Measure E}
  [IsProbabilityMeasure κ] [IsProbabilityMeasure δ] [IsProbabilityMeasure δ']
  [IsProbabilityMeasure ρ]

/-- The inequality `splitIntegral_add_le` for a fixed value `v` of the known part. -/
private theorem integral_add_le_of_known (hJ : HasJointlyConvexBregman J s) (hF : Measurable F)
    (hK : IsCompact K) (hKc : Convex ℝ K) (hKs : K ⊆ s) (hFK : ∀ x, F x ∈ K) (v : E) :
    ∫ u, J (∫ w, F (v + u + w) ∂(δ' ∗ ρ)) ∂δ + ∫ u, J (∫ w, F (v + u + w) ∂(δ ∗ ρ)) ∂δ' ≤
      ∫ u, J (∫ w, F (v + u + w) ∂ρ) ∂(δ ∗ δ') + J (∫ w, F (v + w) ∂((δ ∗ δ') ∗ ρ)) := by
  have hc := hJ.continuousOn.mono hKs
  have hUK (y : E) : ∫ w, F (y + w) ∂ρ ∈ K := integral_comp_add_mem hF hK hKc hFK y
  have hUv : Measurable fun u => ∫ w, F (v + u + w) ∂ρ :=
    (measurable_integral_comp_add hF).comp (measurable_const_add v)
  have hUp : Measurable fun p : E × E => ∫ w, F (v + (p.1 + p.2) + w) ∂ρ :=
    hUv.comp measurable_add
  have h := hJ.integral_comp_integral_add_le (μ := δ) (ν := δ')
    (integrable_of_mem_isCompact hUp hK fun p => hUK _) (.of_forall fun p => hKs (hUK _))
    (integrable_comp_of_continuousOn_of_isCompact hUp hK (fun p => hUK _) hc)
  rw [integral_comp_add_conv (δ := δ ∗ δ') hF hK hFK,
    integral_conv (integrable_comp_of_continuousOn_of_isCompact hUv hK (fun u => hUK _) hc),
    integral_conv (integrable_of_mem_isCompact hUv hK fun u => hUK _)]
  rw [← integral_prod _ (integrable_comp_of_continuousOn_of_isCompact hUp hK (fun p => hUK _) hc),
    ← integral_prod _ (integrable_of_mem_isCompact hUp hK fun p => hUK _)]
  simp only [integral_comp_add_conv hF hK hFK]
  simp only [← add_assoc] at h ⊢
  simpa only [add_right_comm v] using h

/-- **The gain of information is larger if more is known.** Let the hidden part contain
independent parts with the laws `δ` and `δ'`, and let `J` have a jointly convex Bregman divergence,
for example `J x = x * log x` or `J x = ‖x‖ ^ 2`. The increase of the split integral of `J` when
`δ'` becomes known is at least as large after `δ` became known as before. -/
theorem splitIntegral_add_le (hJ : HasJointlyConvexBregman J s) (hF : Measurable F)
    (hK : IsCompact K) (hKc : Convex ℝ K) (hKs : K ⊆ s) (hFK : ∀ x, F x ∈ K) :
    splitIntegral J F (κ ∗ δ) (δ' ∗ ρ) + splitIntegral J F (κ ∗ δ') (δ ∗ ρ) ≤
      splitIntegral J F (κ ∗ (δ ∗ δ')) ρ + splitIntegral J F κ ((δ ∗ δ') ∗ ρ) := by
  have hc := hJ.continuousOn.mono hKs
  have hi {α β : Measure E} [IsProbabilityMeasure α] [IsProbabilityMeasure β] :=
    integrable_integral_comp_add_add (κ := κ) (δ := α) (ρ := β) hF hK hKc hFK hc
  have hd := integrable_comp_of_continuousOn_of_isCompact (μ := κ)
    (measurable_integral_comp_add (ρ := (δ ∗ δ') ∗ ρ) hF) hK (integral_comp_add_mem hF hK hKc hFK)
    hc
  simp only [splitIntegral_conv_left hF hK hKc hFK hc]
  rw [splitIntegral_def, ← integral_add hi hi, ← integral_add hi hd]
  exact integral_mono (hi.add hi) (hi.add hd) (integral_add_le_of_known hJ hF hK hKc hKs hFK)

end SplitBregman

/-- **A bound of the gain of information.** If `F ≥ m > 0` is Lipschitz with constant `L`, then the
split integral of `x log x` increases by at most `L ^ 2 / m * E ‖U‖ ^ 2` when a part `U` with the
law `δ` moves from the hidden to the known variable. -/
theorem splitIntegral_mul_log_conv_sub_le {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E] {F : E → ℝ} {m M : ℝ} {L : ℝ≥0}
    {κ δ ρ : Measure E} [IsProbabilityMeasure κ] [IsProbabilityMeasure δ] [IsProbabilityMeasure ρ]
    (hF : LipschitzWith L F) (hm : 0 < m) (hb : ∀ x, F x ∈ Icc m M)
    (hδ : Integrable (fun u => ‖u‖ ^ 2) δ) :
    splitIntegral (fun x => x * Real.log x) F (κ ∗ δ) ρ -
        splitIntegral (fun x => x * Real.log x) F κ (δ ∗ ρ) ≤
      L ^ 2 / m * ∫ u, ‖u‖ ^ 2 ∂δ := by
  have hFm := hF.continuous.measurable
  have hK : IsCompact (Icc m M) := isCompact_Icc
  have hKc : Convex ℝ (Icc m M) := convex_Icc m M
  have hJ : ContinuousOn (fun x : ℝ => x * Real.log x) (Icc m M) :=
    Real.continuous_mul_log.continuousOn
  have hU := measurable_integral_comp_add (ρ := ρ) hFm
  have hUK (y : E) : ∫ w, F (y + w) ∂ρ ∈ Icc m M := integral_comp_add_mem hFm hK hKc hb y
  have hFi (y : E) : Integrable (fun w => F (y + w)) ρ :=
    .of_mem_Icc m M (hFm.comp (measurable_const_add y)).aemeasurable (.of_forall fun _ => hb _)
  have hlip (v u : E) : (∫ w, F (v + u + w) ∂ρ - ∫ w, F (v + w) ∂ρ) ^ 2 ≤ L ^ 2 * ‖u‖ ^ 2 := by
    rw [← mul_pow, ← sq_abs, ← integral_sub (hFi _) (hFi _), ← Real.norm_eq_abs]
    refine pow_le_pow_left₀ (norm_nonneg _) ((norm_integral_le_of_norm_le_const
      (C := L * ‖u‖) (.of_forall fun w => ?_)).trans_eq (by simp)) 2
    rw [← dist_eq_norm]
    exact (hF.dist_le_mul _ _).trans_eq (by rw [dist_eq_norm]; congr 2; abel)
  have hc := integrable_integral_comp_add_add (κ := κ) (δ := δ) (ρ := ρ) hFm hK hKc hb hJ
  have hd := integrable_comp_of_continuousOn_of_isCompact (μ := κ)
    (measurable_integral_comp_add (ρ := δ ∗ ρ) hFm) hK (integral_comp_add_mem hFm hK hKc hb) hJ
  rw [splitIntegral_conv_left hFm hK hKc hb hJ, splitIntegral_def, ← integral_sub hc hd]
  refine (integral_mono (hc.sub hd) (integrable_const (L ^ 2 / m * ∫ u, ‖u‖ ^ 2 ∂δ))
    fun v => ?_).trans_eq (by simp)
  simp only [Pi.sub_apply]
  rw [integral_comp_add_conv hFm hK hb]
  have hv : Measurable fun u => ∫ w, F (v + u + w) ∂ρ := hU.comp (measurable_const_add v)
  have hmean : ∫ u, (∫ w, F (v + u + w) ∂ρ) ∂δ ∈ Icc m M :=
    integral_mem_Icc_of_ae_mem_Icc hv.aestronglyMeasurable (.of_forall fun u => hUK _)
  rw [← Measure.entropy_def]
  refine (entropy_le_variance_div_integral (.of_forall fun u => hm.le.trans (hUK _).1)
    (memLp_of_bounded (.of_forall fun u => hUK (v + u)) hv.aestronglyMeasurable 2)).trans ?_
  refine (div_le_div₀ (integral_nonneg fun _ => sq_nonneg _)
    ((ProbabilityTheory.variance_eq_integral hv.aemeasurable).trans_le
      (ProbabilityTheory.integral_sub_integral_sq_le_integral_sub_const_sq hv.aestronglyMeasurable
        (∫ w, F (v + w) ∂ρ))) hm hmean.1).trans ?_
  rw [div_mul_eq_mul_div, ← integral_const_mul]
  refine div_le_div_of_nonneg_right (integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _)
    (hδ.const_mul _) (.of_forall (hlip v))) hm.le

/-- **The squared norm of a posterior mean increases if more is known.** Let `z > 0` be a likelihood
and `u` its product with an observable. The part `δ` of the input moves from the hidden to the known
variable. Only integrability is assumed. -/
theorem integral_norm_sq_div_conv_le {E G : Type*} [AddCommMonoid E] [MeasurableSpace E]
    [MeasurableAdd₂ E] [NormedAddCommGroup G] [NormedSpace ℝ G] {κ δ ρ : Measure E}
    [IsProbabilityMeasure κ] [IsProbabilityMeasure δ] [IsProbabilityMeasure ρ] {u : E → G}
    {z : E → ℝ} (hu : StronglyMeasurable u) (hz : ∀ x, 0 < z x)
    (hzi : Integrable z ((κ ∗ δ) ∗ ρ)) (hi : Integrable (fun x => ‖u x‖ ^ 2 / z x) ((κ ∗ δ) ∗ ρ)) :
    ∫ v, ‖∫ w, u (v + w) ∂(δ ∗ ρ)‖ ^ 2 / ∫ w, z (v + w) ∂(δ ∗ ρ) ∂κ ≤
      ∫ v, ‖∫ w, u (v + w) ∂ρ‖ ^ 2 / ∫ w, z (v + w) ∂ρ ∂(κ ∗ δ) := by
  have hc {α β : Measure E} {f : E → ℝ} (hf : Integrable f (α ∗ β)) :
      Integrable (fun p : E × E => f (p.1 + p.2)) (α.prod β) := hf.comp_measurable measurable_add
  have hc' {α β : Measure E} (hf : Integrable u (α ∗ β)) :
      Integrable (fun p : E × E => u (p.1 + p.2)) (α.prod β) := hf.comp_measurable measurable_add
  have hui := integrable_of_norm_sq_div (.of_forall hz) hzi hu.aestronglyMeasurable hi
  have hum : StronglyMeasurable fun v => ∫ w, u (v + w) ∂ρ :=
    (hu.comp_measurable measurable_add).integral_prod_right'
  have hq := integrable_norm_sq_integral_div_integral (u := fun p : E × E => u (p.1 + p.2))
    (z := fun p => z (p.1 + p.2)) (.of_forall fun p => hz _) (hc hzi)
    (hc' hui).aestronglyMeasurable (hc hi)
  have hZ := (hc hzi).integral_prod_left
  have hZ0 : ∀ᵐ v ∂(κ ∗ δ), 0 < ∫ w, z (v + w) ∂ρ :=
    (hc hzi).prod_right_ae.mono fun v h => integral_pos_of_ae_pos (.of_forall fun w => hz _) h
  have hZ1 : ∀ᵐ p ∂κ.prod δ, 0 < ∫ w, z (p.1 + p.2 + w) ∂ρ :=
    ae_of_ae_map (f := fun p : E × E => p.1 + p.2) measurable_add.aemeasurable hZ0
  have h1 := integral_norm_sq_integral_div_integral_le hZ1 (hc hZ)
    (hum.comp_measurable measurable_add).aestronglyMeasurable (hc hq)
  rw [integral_conv hq, ← integral_prod _ (hc hq)]
  refine (integral_congr_ae ?_).trans_le h1
  rw [Measure.conv_assoc] at hzi hui
  filter_upwards [(hc hzi).prod_right_ae, (hc' hui).prod_right_ae] with v h2 h3
  rw [integral_conv h2, integral_conv h3]
  simp only [Function.comp_apply, add_assoc]

/-! ### Convolution semigroups -/

section Semigroup

variable {E : Type*} [AddCommMonoid E] [MeasurableSpace E] [MeasurableAdd₂ E]
  {γ : ℝ≥0 → Measure E} [∀ t, IsProbabilityMeasure (γ t)] {c : ℝ}

/-- For a convolution semigroup `γ`, a convex function of the conditional mean is nondecreasing in
the size `q` of the known part, if the total size `c` is fixed. -/
theorem monotoneOn_splitIntegral {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [CompleteSpace G] [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G] {F : E → G}
    {K : Set G} {J : G → ℝ} (hγ : ∀ s t, γ s ∗ γ t = γ (s + t)) (hF : Measurable F)
    (hK : IsCompact K) (hFK : ∀ x, F x ∈ K) (hJ : ConvexOn ℝ K J) (hJc : ContinuousOn J K) :
    MonotoneOn (fun q : ℝ => splitIntegral J F (γ q.toNNReal) (γ (c - q).toNNReal))
      (Icc 0 c) := by
  intro x hx y hy hxy
  have h := splitIntegral_conv_le (κ := γ x.toNNReal) (δ := γ (y - x).toNNReal)
    (ρ := γ (c - y).toNNReal) hF hK hFK hJ hJc
  rw [hγ, hγ, ← Real.toNNReal_add (sub_nonneg.2 hxy) (sub_nonneg.2 hy.2),
    ← Real.toNNReal_add hx.1 (sub_nonneg.2 hxy)] at h
  simpa using h

/-- **A posterior overlap increases if more of the input is known.** Let `z s > 0` be the likelihood
of an input `s` and `u s` the product of the likelihood with an observable, which may have values in
a normed space. If the known and the hidden part of the input have the laws `γ q` and `γ (c - q)`,
then the posterior mean of the observable is the quotient of the means of `u` and `z` over the
hidden part, and the mean of its squared norm is nondecreasing in `q ∈ [0, c]`. -/
theorem monotoneOn_integral_norm_sq_div {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {u : E → G} {z : E → ℝ} (hγ : ∀ s t, γ s ∗ γ t = γ (s + t)) (hu : StronglyMeasurable u)
    (hz : ∀ x, 0 < z x) (hzi : Integrable z (γ c.toNNReal))
    (hi : Integrable (fun x => ‖u x‖ ^ 2 / z x) (γ c.toNNReal)) :
    MonotoneOn (fun q : ℝ => ∫ v, ‖∫ w, u (v + w) ∂γ (c - q).toNNReal‖ ^ 2 /
      ∫ w, z (v + w) ∂γ (c - q).toNNReal ∂γ q.toNNReal) (Icc 0 c) := by
  intro x hx y hy hxy
  have e : (γ x.toNNReal ∗ γ (y - x).toNNReal) ∗ γ (c - y).toNNReal = γ c.toNNReal := by
    simp only [hγ, ← Real.toNNReal_add hx.1 (sub_nonneg.2 hxy), add_sub_cancel,
      ← Real.toNNReal_add hy.1 (sub_nonneg.2 hy.2)]
  have h := integral_norm_sq_div_conv_le (κ := γ x.toNNReal) (δ := γ (y - x).toNNReal)
    (ρ := γ (c - y).toNNReal) hu hz (e ▸ hzi) (e ▸ hi)
  rw [hγ, hγ, ← Real.toNNReal_add (sub_nonneg.2 hxy) (sub_nonneg.2 hy.2),
    ← Real.toNNReal_add hx.1 (sub_nonneg.2 hxy)] at h
  simpa using h

/-- **Convexity in the size of the known part.** For a convolution semigroup `γ`, for example the
Gaussian laws with variance `t`, and a function `J` with a jointly convex Bregman divergence, for
example `J x = x * log x` or `J x = ‖x‖ ^ 2`, the split integral of `J` is convex in the size `q` of
the known part. -/
theorem convexOn_splitIntegral {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [CompleteSpace G] [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G] {F : E → G}
    {J : G → ℝ} {K s : Set G} (hγ : ∀ s t, γ s ∗ γ t = γ (s + t))
    (hJ : HasJointlyConvexBregman J s) (hF : Measurable F) (hK : IsCompact K) (hKc : Convex ℝ K)
    (hKs : K ⊆ s) (hFK : ∀ x, F x ∈ K) :
    ConvexOn ℝ (Icc 0 c) fun q : ℝ =>
      splitIntegral J F (γ q.toNNReal) (γ (c - q).toNNReal) := by
  have hmono := monotoneOn_splitIntegral (c := c) hγ hF hK hFK (hJ.convexOn.subset hKs hKc)
    (hJ.continuousOn.mono hKs)
  refine (convex_Icc 0 c).convexOn_of_bddAbove_of_midpoint (fun x hx y hy => ?_)
    fun x hx y hy => ?_
  · refine ⟨_, forall_mem_image.2 fun z hz => hmono ((convex_Icc 0 c).segment_subset hx hy hz)
      (right_mem_Icc.2 (hx.1.trans hx.2)) ((convex_Icc 0 c).segment_subset hx hy hz).2⟩
  wlog hxy : x ≤ y generalizing x y
  · rw [midpoint_comm, add_comm]
    exact this y hy x hx (le_of_not_ge hxy)
  have hd : 0 ≤ (y - x) / 2 := by linarith
  have h := splitIntegral_add_le (κ := γ x.toNNReal) (δ := γ ((y - x) / 2).toNNReal)
    (δ' := γ ((y - x) / 2).toNNReal) (ρ := γ (c - y).toNNReal) hJ hF hK hKc hKs hFK
  simp only [hγ, ← Real.toNNReal_add hd hd, ← Real.toNNReal_add hx.1 hd,
    ← Real.toNNReal_add hd (sub_nonneg.2 hy.2), add_halves,
    ← Real.toNNReal_add hx.1 (sub_nonneg.2 hxy),
    ← Real.toNNReal_add (sub_nonneg.2 hxy) (sub_nonneg.2 hy.2)] at h
  have e : midpoint ℝ x y = x + (y - x) / 2 := by
    rw [midpoint_eq_smul_add, smul_eq_mul, invOf_eq_inv]; ring
  have e1 : c - (x + (y - x) / 2) = (y - x) / 2 + (c - y) := by ring
  have e2 : c - x = y - x + (c - y) := by ring
  rw [e, e1, e2]
  rw [add_sub_cancel] at h
  linarith

end Semigroup

end MeasureTheory
