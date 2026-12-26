/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.MeasureTheory.Group.IntegralConvolution
public import LeanMachineLearning.ForMathlib.Analysis.Convex.SquareDiv
public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Moment.BoundedMoments
public import LeanMachineLearning.ForMathlib.Probability.Moments.Variance
public import TauCeti.Analysis.Convex.Midpoint.Basic
public import TauCeti.Analysis.SpecialFunctions.Log.MulLog

/-!
# Splitting a random variable into a known and a hidden part

Let `V` and `W` be independent with laws `κ` and `ρ`, and suppose that `V` is known and `W` is
hidden. The mean of `F (V + W)` given `V` is `∫ F (V + w) dρ(w)`, and `splitIntegral J F κ ρ` is the
mean of a function `J` of it. This file compares the splittings of the same sum `V + W`, that is, of
the same convolution `κ ∗ ρ`. If a part `δ` moves from the hidden to the known variable, then the
split integral of a convex function increases. For `J x = x * log x` the increase itself is larger
if more is known already: this is the subadditivity of the entropy for a product measure.

In inference these are statements about a channel with input `V + W`: an overlap (`J (u, z) =
u ^ 2 / z`) and a mutual information (`J x = x * log x`) increase if more of the input is known, and
the mutual information is convex in the variance of the known part if the input is Gaussian. They
hold without any regularity of the channel, and for all laws and not only Gaussian ones.

## Main results

* `MeasureTheory.splitIntegral_conv_le`: `J` convex, the split integral increases.
* `MeasureTheory.integral_mul_log_add_integral_mul_log_le`: subadditivity of the entropy for a
  product of two probability measures.
* `MeasureTheory.splitIntegral_mul_log_add_le`: the increase is larger if more is known.
* `MeasureTheory.splitIntegral_mul_log_conv_sub_le`: a bound of the increase by the second moment
  of `δ`, if `F` is Lipschitz.
* `MeasureTheory.monotoneOn_splitIntegral` and `MeasureTheory.convexOn_splitIntegral_mul_log`:
  monotonicity and convexity in the size of the known part, for a convolution semigroup.
* `MeasureTheory.monotoneOn_integral_sq_div`: the monotonicity of a posterior overlap.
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

/-- **Subadditivity of the entropy for a product measure.** With `η x = x log x` and a function `F`
of two independent variables, `E η(E[F | x]) + E η(E[F | y]) ≤ E η(F) + η(E F)`. -/
theorem integral_mul_log_add_integral_mul_log_le (μ : Measure α) (ν : Measure β)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {F : α × β → ℝ} (hF : Measurable F)
    (hm : 0 < m) (hb : ∀ p, F p ∈ Icc m M) :
    (∫ x, (∫ y, F (x, y) ∂ν) * Real.log (∫ y, F (x, y) ∂ν) ∂μ) +
        ∫ y, (∫ x, F (x, y) ∂μ) * Real.log (∫ x, F (x, y) ∂μ) ∂ν ≤
      (∫ p, F p * Real.log (F p) ∂μ.prod ν) +
        (∫ p, F p ∂μ.prod ν) * Real.log (∫ p, F p ∂μ.prod ν) := by
  set U := fun x => ∫ y, F (x, y) ∂ν with hU
  set V := fun y => ∫ x, F (x, y) ∂μ with hV
  set c := ∫ p, F p ∂μ.prod ν with hc
  have hUm : Measurable U := hF.stronglyMeasurable.integral_prod_right'.measurable
  have hVm : Measurable V := hF.stronglyMeasurable.integral_prod_left'.measurable
  have hUb x : U x ∈ Icc m M := integral_mem_Icc_of_ae_mem_Icc
    (hF.comp measurable_prodMk_left).aestronglyMeasurable (.of_forall fun y => hb (x, y))
  have hVb y : V y ∈ Icc m M := integral_mem_Icc_of_ae_mem_Icc
    (hF.comp measurable_prodMk_right).aestronglyMeasurable (.of_forall fun x => hb (x, y))
  have hcb : c ∈ Icc m M := integral_mem_Icc_of_ae_mem_Icc (by fun_prop) (.of_forall hb)
  have hFi : Integrable F (μ.prod ν) := .of_mem_Icc m M hF.aemeasurable (.of_forall hb)
  have h1 := integrable_mul_log_of_mem_Icc (μ := μ.prod ν) hF hF hm hb hb
  have h2 := integrable_mul_log_of_mem_Icc (μ := μ.prod ν) hF (hUm.comp measurable_fst) hm hb
    fun p => hUb p.1
  have h3 := integrable_mul_log_of_mem_Icc (μ := μ.prod ν) hF (hVm.comp measurable_snd) hm hb
    fun p => hVb p.2
  have h4 : Integrable (fun p : α × β => U p.1 * V p.2) (μ.prod ν) :=
    (Integrable.of_mem_Icc m M hUm.aemeasurable (.of_forall hUb)).mul_prod
      (Integrable.of_mem_Icc m M hVm.aemeasurable (.of_forall hVb))
  have hcU : ∫ x, U x ∂μ = c := (integral_prod _ hFi).symm
  have hcV : ∫ y, V y ∂ν = c := (integral_prod_symm _ hFi).symm
  have hc0 := hm.trans_le hcb.1
  simp only [Function.comp_apply] at h2 h3
  have h5 : Integrable (fun p => F p * Real.log (F p) - F p * Real.log (U p.1) -
      F p * Real.log (V p.2)) (μ.prod ν) := (h1.sub h2).sub h3
  have h6 : Integrable (fun p => F p * Real.log (F p) - F p * Real.log (U p.1)) (μ.prod ν) :=
    h1.sub h2
  have key : ∫ p, (F p - U p.1 * V p.2 / c) ∂μ.prod ν ≤ ∫ p, (F p * Real.log (F p) -
      F p * Real.log (U p.1) - F p * Real.log (V p.2) + F p * Real.log c) ∂μ.prod ν := by
    refine integral_mono (hFi.sub (h4.div_const c))
      (h5.add (hFi.mul_const _)) fun p => ?_
    have hU0 := hm.trans_le (hUb p.1).1
    have hV0 := hm.trans_le (hVb p.2).1
    have h := Real.sub_le_mul_log_sub_mul_log (hm.le.trans (hb p).1)
      (div_pos (mul_pos hU0 hV0) hc0).le fun h => absurd h (div_pos (mul_pos hU0 hV0) hc0).ne'
    rw [Real.log_div (mul_pos hU0 hV0).ne' hc0.ne', Real.log_mul hU0.ne' hV0.ne'] at h
    dsimp only
    linarith
  have h7 : ∫ p, U p.1 * V p.2 / c ∂μ.prod ν = c := by
    rw [integral_div, integral_prod_mul U V, hcU, hcV, mul_self_div_self]
  have h8 : ∫ p, F p * Real.log (U p.1) ∂μ.prod ν =
      ∫ x, ∫ y, F (x, y) * Real.log (U x) ∂ν ∂μ := integral_prod _ h2
  have h9 : ∫ p, F p * Real.log (V p.2) ∂μ.prod ν =
      ∫ y, ∫ x, F (x, y) * Real.log (V y) ∂μ ∂ν := integral_prod_symm _ h3
  simp only [integral_sub hFi (h4.div_const c), h7, integral_add h5 (hFi.mul_const _),
    integral_sub h6 h3, integral_sub h1 h2, h8, h9, integral_mul_const, ← hc, sub_self] at key
  linarith

/-- The entropy `E η(f) - η(E f)`, `η x = x log x`, is at most `E (f - a) ^ 2 / m` for a function
`f ≥ m > 0` and every number `a`. -/
theorem integral_mul_log_sub_le_integral_sq_div {μ : Measure α} [IsProbabilityMeasure μ]
    {f : α → ℝ} (hf : Measurable f) (hm : 0 < m) (hb : ∀ x, f x ∈ Icc m M) (a : ℝ) :
    (∫ x, f x * Real.log (f x) ∂μ) - (∫ x, f x ∂μ) * Real.log (∫ x, f x ∂μ) ≤
      (∫ x, (f x - a) ^ 2 ∂μ) / m := by
  set c := ∫ x, f x ∂μ with hc
  have hcb : c ∈ Icc m M := integral_mem_Icc_of_ae_mem_Icc (by fun_prop) (.of_forall hb)
  have hc0 := hm.trans_le hcb.1
  have hfi : Integrable f μ := .of_mem_Icc m M hf.aemeasurable (.of_forall hb)
  have hf2 : MemLp f 2 μ := .of_bound hf.aestronglyMeasurable (max |m| |M|)
    (.of_forall fun x => abs_le_max_abs_abs (hb x).1 (hb x).2)
  have hlog := integrable_mul_log_of_mem_Icc (μ := μ) hf hf hm hb hb
  have hsq (b : ℝ) : Integrable (fun x => (f x - b) ^ 2) μ :=
    MemLp.integrable_sq (hf2.sub (memLp_const b))
  have hvar : ∫ x, (f x - c) ^ 2 ∂μ ≤ ∫ x, (f x - a) ^ 2 ∂μ :=
    ProbabilityTheory.integral_sub_integral_sq_le_integral_sub_const_sq hf.aestronglyMeasurable a
  have hpt (x : α) : f x * Real.log (f x) ≤
      f x * Real.log c + ((f x - c) + (f x - c) ^ 2 / c) := by
    linarith [TauCeti.mul_log_sub_mul_log_sub_le_sq_div hc0 (hm.le.trans (hb x).1)]
  have hi : Integrable (fun x => f x - c) μ := hfi.sub (integrable_const c)
  have hi' : Integrable (fun x => (f x - c) + (f x - c) ^ 2 / c) μ := hi.add ((hsq c).div_const c)
  have h : _ ≤ ∫ x, (f x * Real.log c + ((f x - c) + (f x - c) ^ 2 / c)) ∂μ :=
    integral_mono hlog ((hfi.mul_const (Real.log c)).add hi') hpt
  have h0 : ∫ x, (f x - c) ∂μ = 0 := by
    rw [integral_sub hfi (integrable_const c), ← hc]
    simp
  simp only [integral_add (hfi.mul_const _) hi', integral_add hi ((hsq c).div_const c), h0,
    integral_mul_const, integral_div, zero_add, ← hc] at h
  have h1 : (∫ x, (f x - c) ^ 2 ∂μ) / c ≤ (∫ x, (f x - a) ^ 2 ∂μ) / m :=
    div_le_div₀ (integral_nonneg fun _ => sq_nonneg _) hvar hm hcb.1
  linarith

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
    Integrable f μ := by
  obtain ⟨C, hC⟩ := hK.isBounded.exists_norm_le
  exact .of_bound hf.aestronglyMeasurable C (.of_forall fun x => hC _ (hfK x))

omit [NormedSpace ℝ G] [CompleteSpace G] [SecondCountableTopology G] in
/-- `J ∘ f` is integrable if `J` is continuous on a compact set and `f` has values in it. -/
theorem integrable_comp_of_continuousOn_of_isCompact {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ] {f : α → G} {J : G → ℝ} (hf : Measurable f)
    (hK : IsCompact K) (hfK : ∀ x, f x ∈ K) (hJ : ContinuousOn J K) :
    Integrable (fun x => J (f x)) μ := by
  classical
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hJ
  have hm : Measurable (K.piecewise J 0) :=
    hJ.measurable_piecewise continuousOn_const hK.measurableSet
  have e : (fun x => J (f x)) = K.piecewise J 0 ∘ f :=
    funext fun x => (piecewise_eq_of_mem _ _ _ (hfK x)).symm
  exact .of_bound (e ▸ hm.comp hf).aestronglyMeasurable C (.of_forall fun x => hC _ (hfK x))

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

section SplitEntropy

variable {E : Type*} [AddCommMonoid E] [MeasurableSpace E] [MeasurableAdd₂ E] {F : E → ℝ}
  {m M : ℝ} {κ δ δ' ρ : Measure E} [IsProbabilityMeasure κ] [IsProbabilityMeasure δ]
  [IsProbabilityMeasure δ'] [IsProbabilityMeasure ρ]

/-- The inequality `splitIntegral_mul_log_add_le` for a fixed value `v` of the known part. -/
private theorem integral_mul_log_add_le_of_known (hF : Measurable F) (hm : 0 < m)
    (hb : ∀ x, F x ∈ Icc m M) (v : E) :
    (∫ u, (∫ w, F (v + u + w) ∂(δ' ∗ ρ)) * Real.log (∫ w, F (v + u + w) ∂(δ' ∗ ρ)) ∂δ) +
        ∫ u, (∫ w, F (v + u + w) ∂(δ ∗ ρ)) * Real.log (∫ w, F (v + u + w) ∂(δ ∗ ρ)) ∂δ' ≤
      (∫ u, (∫ w, F (v + u + w) ∂ρ) * Real.log (∫ w, F (v + u + w) ∂ρ) ∂(δ ∗ δ')) +
        (∫ w, F (v + w) ∂((δ ∗ δ') ∗ ρ)) * Real.log (∫ w, F (v + w) ∂((δ ∗ δ') ∗ ρ)) := by
  have hK : IsCompact (Icc m M) := isCompact_Icc
  have hU := measurable_integral_comp_add (ρ := ρ) hF
  have hUK (y : E) : ∫ w, F (y + w) ∂ρ ∈ Icc m M :=
    integral_comp_add_mem hF hK (convex_Icc m M) hb y
  have hUv : Measurable fun u => ∫ w, F (v + u + w) ∂ρ := hU.comp (measurable_const_add v)
  have hprod {f : E → ℝ} (hf : Measurable f) :
      ∫ u, f u ∂(δ ∗ δ') = ∫ p, f (p.1 + p.2) ∂δ.prod δ' :=
    integral_map measurable_add.aemeasurable hf.aestronglyMeasurable
  have h := integral_mul_log_add_integral_mul_log_le δ δ'
    (F := fun p => ∫ w, F (v + (p.1 + p.2) + w) ∂ρ) (hUv.comp measurable_add) hm fun p => hUK _
  rw [integral_comp_add_conv (δ := δ ∗ δ') hF hK hb,
    hprod (f := fun u => (∫ w, F (v + u + w) ∂ρ) * Real.log (∫ w, F (v + u + w) ∂ρ))
      (hUv.mul (Real.measurable_log.comp hUv)), hprod hUv]
  simp only [integral_comp_add_conv hF hK hb]
  simp only [← add_assoc] at h ⊢
  simpa only [add_right_comm v] using h

/-- **The gain of information is larger if more is known.** Let the hidden part contain
independent parts with the laws `δ` and `δ'`. The increase of the split integral of `x log x` when
`δ'` becomes known is at least as large after `δ` became known as before. -/
theorem splitIntegral_mul_log_add_le (hF : Measurable F) (hm : 0 < m)
    (hb : ∀ x, F x ∈ Icc m M) :
    splitIntegral (fun x => x * Real.log x) F (κ ∗ δ) (δ' ∗ ρ) +
        splitIntegral (fun x => x * Real.log x) F (κ ∗ δ') (δ ∗ ρ) ≤
      splitIntegral (fun x => x * Real.log x) F (κ ∗ (δ ∗ δ')) ρ +
        splitIntegral (fun x => x * Real.log x) F κ ((δ ∗ δ') ∗ ρ) := by
  have hK : IsCompact (Icc m M) := isCompact_Icc
  have hKc : Convex ℝ (Icc m M) := convex_Icc m M
  have hJ : ContinuousOn (fun x : ℝ => x * Real.log x) (Icc m M) :=
    Real.continuous_mul_log.continuousOn
  have hi {α β : Measure E} [IsProbabilityMeasure α] [IsProbabilityMeasure β] :=
    integrable_integral_comp_add_add (κ := κ) (δ := α) (ρ := β) hF hK hKc hb hJ
  have hd := integrable_comp_of_continuousOn_of_isCompact (μ := κ)
    (measurable_integral_comp_add (ρ := (δ ∗ δ') ∗ ρ) hF) hK (integral_comp_add_mem hF hK hKc hb) hJ
  simp only [splitIntegral_conv_left hF hK hKc hb hJ]
  rw [splitIntegral_def, ← integral_add hi hi, ← integral_add hi hd]
  exact integral_mono (hi.add hi) (hi.add hd) (integral_mul_log_add_le_of_known hF hm hb)

end SplitEntropy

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
  refine (integral_mul_log_sub_le_integral_sq_div hv hm (fun u => hUK _)
    (∫ w, F (v + w) ∂ρ)).trans ?_
  rw [div_mul_eq_mul_div, ← integral_const_mul]
  refine div_le_div_of_nonneg_right (integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _)
    (hδ.const_mul _) (.of_forall (hlip v))) hm.le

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
of an input `s` and `u s` the product of the likelihood with an observable. If the known and the
hidden part of the input have the laws `γ q` and `γ (c - q)`, then the posterior mean of the
observable is the quotient of the means of `u` and `z` over the hidden part, and the mean of its
square is nondecreasing in `q ∈ [0, c]`. -/
theorem monotoneOn_integral_sq_div {u z : E → ℝ} {B m M : ℝ} (hγ : ∀ s t, γ s ∗ γ t = γ (s + t))
    (hu : Measurable u) (hz : Measurable z) (hm : 0 < m) (hub : ∀ x, |u x| ≤ B)
    (hzb : ∀ x, z x ∈ Icc m M) :
    MonotoneOn (fun q : ℝ => ∫ v, (∫ w, u (v + w) ∂γ (c - q).toNNReal) ^ 2 /
      ∫ w, z (v + w) ∂γ (c - q).toNNReal ∂γ q.toNNReal) (Icc 0 c) := by
  have hK : Icc (-B) B ×ˢ Icc m M ⊆ univ ×ˢ Ioi (0 : ℝ) := fun p hp =>
    ⟨mem_univ _, hm.trans_le hp.2.1⟩
  have hui (v : E) (t : ℝ≥0) : Integrable (fun w => u (v + w)) (γ t) :=
    .of_bound (hu.comp (measurable_const_add v)).aestronglyMeasurable B (.of_forall fun w => hub _)
  have hzi (v : E) (t : ℝ≥0) : Integrable (fun w => z (v + w)) (γ t) :=
    .of_mem_Icc m M (hz.comp (measurable_const_add v)).aemeasurable (.of_forall fun w => hzb _)
  have h := monotoneOn_splitIntegral (c := c) (J := fun p : ℝ × ℝ => p.1 ^ 2 / p.2)
    (F := fun x => (u x, z x)) (K := Icc (-B) B ×ˢ Icc m M) hγ (hu.prodMk hz)
    (isCompact_Icc.prod isCompact_Icc) (fun x => ⟨abs_le.1 (hub x), hzb x⟩)
    (convexOn_sq_div.subset hK ((convex_Icc _ _).prod (convex_Icc _ _)))
    ((continuousOn_fst.pow 2).div continuousOn_snd fun p hp => (hK hp).2.ne')
  simpa only [splitIntegral_def, integral_pair (hui _ _) (hzi _ _)] using h

/-- **Convexity in the size of the known part.** For a convolution semigroup `γ`, for example the
Gaussian laws with variance `t`, the split integral of `x log x` is convex in the size `q` of the
known part. -/
theorem convexOn_splitIntegral_mul_log {F : E → ℝ} {m M : ℝ}
    (hγ : ∀ s t, γ s ∗ γ t = γ (s + t)) (hF : Measurable F) (hm : 0 < m)
    (hb : ∀ x, F x ∈ Icc m M) :
    ConvexOn ℝ (Icc 0 c) fun q : ℝ =>
      splitIntegral (fun x => x * Real.log x) F (γ q.toNNReal) (γ (c - q).toNNReal) := by
  have hmono := monotoneOn_splitIntegral (c := c) hγ hF isCompact_Icc hb
    (Real.convexOn_mul_log.subset (fun x hx => hm.le.trans hx.1) (convex_Icc m M))
    Real.continuous_mul_log.continuousOn
  refine (convex_Icc 0 c).convexOn_of_bddAbove_of_midpoint (fun x hx y hy => ?_)
    fun x hx y hy => ?_
  · refine ⟨_, forall_mem_image.2 fun z hz => hmono ((convex_Icc 0 c).segment_subset hx hy hz)
      (right_mem_Icc.2 (hx.1.trans hx.2)) ((convex_Icc 0 c).segment_subset hx hy hz).2⟩
  wlog hxy : x ≤ y generalizing x y
  · rw [midpoint_comm, add_comm]
    exact this y hy x hx (le_of_not_ge hxy)
  have hd : 0 ≤ (y - x) / 2 := by linarith
  have h := splitIntegral_mul_log_add_le (κ := γ x.toNNReal) (δ := γ ((y - x) / 2).toNNReal)
    (δ' := γ ((y - x) / 2).toNNReal) (ρ := γ (c - y).toNNReal) hF hm hb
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
