/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Probability.Kernel.Composition.MeasureComp
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.IntegrableOfBound
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Parametric.ParametrizedL2
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.DisjointUnion
import LeanMachineLearning.ForMathlib.Probability.Bayes.ConditionalMeanComparison

/-!
# The information of one additional observation

Let the parameter `x` have the law `μ`, and let the data `r` have the density `A r x` given `x`,
with respect to `τ`. The evidence is `Z r = ∫ A r x dμ(x)`, and `∫ Z log Z dτ` is the free entropy.
One more observation `w` has the density `q w x` given `x`. Its predictive density is
`m w = E[q w x | r]`, and the mean of `∫ m log m dρ` is the information that `w` contains.

Suppose that one more observation is a true one with probability `1 - ε`, and with probability `ε`
it is the variable `w` or, in a reference model, pure noise. Then the free entropies of the two
models differ by `ε` times the information of `w`. This information decreases if the data `r` are
replaced by a random function of them.

## Main definitions

* `ProbabilityTheory.evidenceEntropy`: the free entropy `∫ Z log Z dτ`.
* `ProbabilityTheory.observationInformation`: the information of one more observation.

## Main results

* `ProbabilityTheory.integral_mul_log_mul_integral_eq`: the exchange for fixed data.
* `ProbabilityTheory.evidenceEntropy_sumElim_sub_eq`: the difference of the free entropies.
* `ProbabilityTheory.observationInformation_le_of_comp`: a loss of information in the data.
* `ProbabilityTheory.integrable_evidenceEntropy`,
  `ProbabilityTheory.integrable_observationInformation`: both quantities are integrable if the
  densities depend on a random design.
-/

public section

open MeasureTheory Real Set

namespace ProbabilityTheory

variable {X Y W R : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace W]
  [MeasurableSpace R] {μ : Measure X} {ν : Measure Y} {ρ : Measure W} {τ : Measure R}
  {q : W → X → ℝ} {b ε : ℝ}

/-- The free entropy `∫ Z log Z dτ` of data with the density `A r x` given the parameter `x`. Here
`Z r = ∫ A r x dμ(x)` is the evidence, the density of the data. -/
noncomputable def evidenceEntropy (τ : Measure R) (μ : Measure X) (A : R → X → ℝ) : ℝ :=
  ∫ r, (∫ x, A r x ∂μ) * log (∫ x, A r x ∂μ) ∂τ

theorem evidenceEntropy_def (τ : Measure R) (μ : Measure X) (A : R → X → ℝ) :
    evidenceEntropy τ μ A = ∫ r, (∫ x, A r x ∂μ) * log (∫ x, A r x ∂μ) ∂τ := by
  rfl

/-- The information of an observation `w` with the density `q w x` given the parameter `x`, for
known data with the density `A r x`. It is the mean of `∫ m w log (m w) dρ(w)`, where
`m w = E[q w x | r]` is the predictive density of `w`. -/
noncomputable def observationInformation (τ : Measure R) (μ : Measure X) (ρ : Measure W)
    (A : R → X → ℝ) (q : W → X → ℝ) : ℝ :=
  ∫ r, (∫ x, A r x ∂μ) * ∫ w, (∫ x, q w x * A r x ∂μ) / (∫ x, A r x ∂μ) *
    log ((∫ x, q w x * A r x ∂μ) / ∫ x, A r x ∂μ) ∂ρ ∂τ

theorem observationInformation_def (τ : Measure R) (μ : Measure X) (ρ : Measure W)
    (A : R → X → ℝ) (q : W → X → ℝ) :
    observationInformation τ μ ρ A q =
      ∫ r, (∫ x, A r x ∂μ) * ∫ w, (∫ x, q w x * A r x ∂μ) / (∫ x, A r x ∂μ) *
        log ((∫ x, q w x * A r x ∂μ) / ∫ x, A r x ∂μ) ∂ρ ∂τ := by
  rfl

/-- For the density `q w x` of an additional observation `w` and a weight `a` with the total mass
`Z`, the mean of `ψ (c ∫ q w x a x dμ(x))`, `ψ t = t log t`, is `ψ (c Z)` plus `c Z` times the mean
of `ψ (m w)`. Here `m w` is the mean of `q w` for the weight `a`. -/
theorem integral_mul_log_mul_integral_eq [SFinite μ] [IsProbabilityMeasure ρ]
    (hq : Measurable (Function.uncurry q)) (hq0 : ∀ w x, 0 ≤ q w x) (hqb : ∀ w x, q w x ≤ b)
    (hq1 : ∀ x, ∫ w, q w x ∂ρ = 1) {a : X → ℝ} (ha0 : ∀ x, 0 ≤ a x) (ha : Integrable a μ) (c : ℝ) :
    Integrable (fun w => c * (∫ x, q w x * a x ∂μ) * log (c * ∫ x, q w x * a x ∂μ)) ρ ∧
    ∫ w, c * (∫ x, q w x * a x ∂μ) * log (c * ∫ x, q w x * a x ∂μ) ∂ρ =
      c * (∫ x, a x ∂μ) * log (c * ∫ x, a x ∂μ) + c * (∫ x, a x ∂μ) *
        ∫ w, (∫ x, q w x * a x ∂μ) / (∫ x, a x ∂μ) *
          log ((∫ x, q w x * a x ∂μ) / ∫ x, a x ∂μ) ∂ρ := by
  have hqa (w : W) : Integrable (fun x => q w x * a x) μ :=
    ha.bdd_mul (c := b) (hq.comp measurable_prodMk_left).aestronglyMeasurable
      (.of_forall fun x => (norm_of_nonneg (hq0 w x)).trans_le (hqb w x))
  have hprod : Integrable (fun p : W × X => q p.1 p.2 * a p.2) (ρ.prod μ) :=
    (ha.comp_snd ρ).bdd_mul (c := b) hq.aestronglyMeasurable
      (.of_forall fun p => (norm_of_nonneg (hq0 _ _)).trans_le (hqb _ _))
  set Z := ∫ x, a x ∂μ with hZ
  have hZ0 : 0 ≤ Z := integral_nonneg ha0
  obtain ⟨m, hm⟩ : ∃ m : W → ℝ, m = fun w => (∫ x, q w x * a x ∂μ) / Z := ⟨_, rfl⟩
  have hmm : AEStronglyMeasurable m ρ := by
    simp only [hm, div_eq_mul_inv]
    exact hprod.integral_prod_left.aestronglyMeasurable.mul_const _
  have hmZ (w : W) : ∫ x, q w x * a x ∂μ = Z * m w := by
    have h0 : Z = 0 → ∫ x, q w x * a x ∂μ = 0 := fun h => by
      have ha' := (integral_eq_zero_iff_of_nonneg ha0 ha).1 h
      refine integral_eq_zero_of_ae (ha'.mono fun x hx => ?_)
      simp [hx]
    rw [hm]
    exact (mul_div_cancel_of_imp' h0).symm
  have hmb (w : W) : m w ∈ Icc 0 (max b 0) := by
    have h := abs_integral_mul_div_integral_le (μ := μ) (k := q w) (K := max b 0) (fun x =>
      (abs_of_nonneg (hq0 w x)).trans_le ((hqb w x).trans (le_max_left b 0))) (le_max_right b 0) ha0
    rw [hm]
    exact ⟨div_nonneg (integral_nonneg fun x => mul_nonneg (hq0 w x) (ha0 x)) hZ0,
      (le_abs_self _).trans h⟩
  have hψ : Integrable (fun w => m w * log (m w)) ρ :=
    continuous_mul_log.continuousOn.integrable_comp_of_isCompact isCompact_Icc hmm (.of_forall hmb)
  have hmi : Integrable m ρ := .of_bound hmm (max b 0) (.of_forall fun w =>
    (norm_of_nonneg (hmb w).1).trans_le (hmb w).2)
  have hm1 : Z * ∫ w, m w ∂ρ = Z := by
    rw [← integral_const_mul]
    simp only [← hmZ]
    rw [integral_integral_swap hprod]
    simp only [integral_mul_const, hq1, one_mul, hZ]
  have hid (w : W) : c * (Z * m w) * log (c * (Z * m w)) =
      c * Z * log (c * Z) * m w + c * Z * (m w * log (m w)) := by
    have h := negMulLog_mul (c * Z) (m w)
    simp only [negMulLog, mul_assoc] at h ⊢
    linarith
  have hm' : ∫ w, (∫ x, q w x * a x ∂μ) / Z * log ((∫ x, q w x * a x ∂μ) / Z) ∂ρ =
      ∫ w, m w * log (m w) ∂ρ := by rw [hm]
  rw [hm']
  simp only [hmZ, hid]
  refine ⟨(hmi.const_mul _).add (hψ.const_mul _), ?_⟩
  rw [integral_add (hmi.const_mul _) (hψ.const_mul _), integral_const_mul, integral_const_mul]
  linear_combination c * log (c * Z) * hm1

/-- **The exchange of one observation.** The data `r` have the density `A r x` given the parameter
`x`, which has the law `μ`. One more observation has the density `(1 - ε) p y x` on `Y`. On `W` it
has the density `ε q w x` in the first model, and `ε` in the second model, where it is independent
of `x`. The free entropies of the two models differ by `ε` times the information of `w`. -/
theorem evidenceEntropy_sumElim_sub_eq [SFinite μ] [SFinite ν] [IsProbabilityMeasure ρ]
    [SFinite τ] (hq : Measurable (Function.uncurry q)) (hq0 : ∀ w x, 0 ≤ q w x)
    (hqb : ∀ w x, q w x ≤ b) (hq1 : ∀ x, ∫ w, q w x ∂ρ = 1) {p : Y → X → ℝ} {A : R → X → ℝ}
    (hA0 : ∀ r x, 0 ≤ A r x) (hA : ∀ᵐ r ∂τ, Integrable (A r) μ)
    (h1 : Integrable (fun z : (Y ⊕ W) × R =>
      (∫ x, Sum.elim (fun y => (1 - ε) * p y x) (fun w => ε * q w x) z.1 * A z.2 x ∂μ) *
        log (∫ x, Sum.elim (fun y => (1 - ε) * p y x) (fun w => ε * q w x) z.1 * A z.2 x ∂μ))
      ((ν.map Sum.inl + ρ.map Sum.inr).prod τ))
    (h2 : Integrable (fun z : (Y ⊕ W) × R =>
      (∫ x, Sum.elim (fun y => (1 - ε) * p y x) (fun _ => ε) z.1 * A z.2 x ∂μ) *
        log (∫ x, Sum.elim (fun y => (1 - ε) * p y x) (fun _ => ε) z.1 * A z.2 x ∂μ))
      ((ν.map Sum.inl + ρ.map Sum.inr).prod τ)) :
    evidenceEntropy ((ν.map Sum.inl + ρ.map Sum.inr).prod τ) μ (fun z x =>
        Sum.elim (fun y => (1 - ε) * p y x) (fun w => ε * q w x) z.1 * A z.2 x) -
      evidenceEntropy ((ν.map Sum.inl + ρ.map Sum.inr).prod τ) μ (fun z x =>
        Sum.elim (fun y => (1 - ε) * p y x) (fun _ => ε) z.1 * A z.2 x) =
      ε * observationInformation τ μ ρ A q := by
  simp only [evidenceEntropy_def, observationInformation_def]
  have h12 := h1.sub h2
  simp only [Pi.sub_def] at h12
  rw [← integral_sub h1 h2, integral_prod_symm _ h12, ← integral_const_mul]
  refine integral_congr_ae (hA.mono fun r hAr => ?_)
  obtain ⟨hi, he⟩ := integral_mul_log_mul_integral_eq hq hq0 hqb hq1 (hA0 r) hAr ε
  have hc := integrable_const (μ := ρ) (ε * (∫ x, A r x ∂μ) * log (ε * ∫ x, A r x ∂μ))
  have hw (w : W) : ∫ x, ε * q w x * A r x ∂μ = ε * ∫ x, q w x * A r x ∂μ := by
    simp only [mul_assoc, integral_const_mul]
  have h0 : ∫ x, ε * A r x ∂μ = ε * ∫ x, A r x ∂μ := integral_const_mul _ _
  dsimp only
  rw [integral_map_inl_add_map_inr (by simp)
    (by simpa only [Sum.elim_inr, hw, h0] using! hi.sub hc)]
  simp only [Sum.elim_inl, Sum.elim_inr, sub_self, integral_zero, zero_add, hw, h0]
  rw [integral_sub hi hc, he]
  simp [mul_assoc]

/-- The function `t ↦ t log t` on `[a, ∞)`, extended by its tangent line at `a`, has the supporting
line with the slope `log (max s a) + 1` at `s`. -/
private theorem tangent_mul_log_le {a : ℝ} (ha : 0 < a) (s t : ℝ) :
    s * (log (max s a) + 1) - max s a + (log (max s a) + 1) * (t - s) ≤
      t * (log (max t a) + 1) - max t a := by
  have hu : 0 < max s a := ha.trans_le (le_max_right s a)
  have hv : 0 < max t a := ha.trans_le (le_max_right t a)
  have hlog : log (max s a) - log (max t a) ≤ max s a / max t a - 1 := by
    rw [← log_div hu.ne' hv.ne']
    exact log_le_sub_one_of_pos (div_pos hu hv)
  have h1 : max t a * (log (max s a) - log (max t a)) ≤ max s a - max t a := by
    have h := mul_le_mul_of_nonneg_left hlog hv.le
    rwa [mul_sub, mul_sub, mul_div_cancel₀ _ hv.ne', mul_one, ← mul_sub] at h
  have h2 : t * (log (max s a) - log (max t a)) ≤ max t a * (log (max s a) - log (max t a)) := by
    rcases le_total a t with hat | hta
    · rw [max_eq_left hat]
    · refine mul_le_mul_of_nonneg_right (le_max_left t a) (sub_nonneg.2 ?_)
      rw [max_eq_right hta]
      exact log_le_log ha (le_max_right s a)
  linarith

/-- The mean information of one more observation, as an iterated integral in the other order. In the
function of the predictive density, `t log t` can be replaced by its extension by a tangent line. -/
private theorem integral_mul_integral_mul_log_eq [SFinite μ] [SFinite τ] [IsFiniteMeasure ρ]
    (hq : Measurable (Function.uncurry q)) {a : ℝ} (ha : 0 < a) (hb : 0 ≤ b)
    (hqa : ∀ w x, q w x ∈ Icc a b) {A : R → X → ℝ} (hA : Measurable (Function.uncurry A))
    (hA0 : ∀ r x, 0 ≤ A r x)
    (hAi : Integrable (fun p : R × X => A p.1 p.2) (τ.prod μ)) {φ : ℝ → ℝ} (hφ : Measurable φ)
    {B : ℝ} (hφB : ∀ t, |t| ≤ b → |φ t| ≤ B) (hφl : ∀ t, a ≤ t → φ t = t * log t) :
    Integrable (fun w => ∫ r, (∫ x, A r x ∂μ) *
      φ ((∫ x, q w x * A r x ∂μ) / ∫ x, A r x ∂μ) ∂τ) ρ ∧
    ∫ r, (∫ x, A r x ∂μ) * ∫ w, (∫ x, q w x * A r x ∂μ) / (∫ x, A r x ∂μ) *
      log ((∫ x, q w x * A r x ∂μ) / ∫ x, A r x ∂μ) ∂ρ ∂τ =
    ∫ w, ∫ r, (∫ x, A r x ∂μ) * φ ((∫ x, q w x * A r x ∂μ) / ∫ x, A r x ∂μ) ∂τ ∂ρ := by
  have hqb (w : W) (x : X) : |q w x| ≤ b :=
    (abs_of_nonneg (ha.le.trans (hqa w x).1)).trans_le (hqa w x).2
  have hZ : Measurable fun r => ∫ x, A r x ∂μ :=
    hA.integral_prod_right'
  have hN : Measurable fun p : R × W => ∫ x, q p.2 x * A p.1 x ∂μ := by
    have h : Measurable fun z : (R × W) × X => q z.1.2 z.2 * A z.1.1 z.2 :=
      (hq.comp (measurable_fst.snd.prodMk measurable_snd)).mul
        (hA.comp (measurable_fst.fst.prodMk measurable_snd))
    exact h.integral_prod_right'
  have hi : Integrable (fun p : R × W => (∫ x, A p.1 x ∂μ) *
      φ ((∫ x, q p.2 x * A p.1 x ∂μ) / ∫ x, A p.1 x ∂μ)) (τ.prod ρ) := by
    refine (hAi.integral_prod_left.comp_fst ρ).mul_bdd (c := B)
      (hφ.comp (hN.div (hZ.comp measurable_fst))).aestronglyMeasurable (.of_forall fun p => ?_)
    exact hφB _ (abs_integral_mul_div_integral_le (hqb p.2) hb (hA0 p.1))
  refine ⟨hi.integral_prod_right, (integral_congr_ae (.of_forall fun r => ?_)).trans
    (integral_integral_swap hi)⟩
  rw [← integral_const_mul]
  refine integral_congr_ae (.of_forall fun w => ?_)
  beta_reduce
  by_cases h0 : ∫ x, A r x ∂μ = 0
  · simp [h0]
  · have hAr : Integrable (A r) μ := .of_integral_ne_zero h0
    have hZ0 : 0 < ∫ x, A r x ∂μ := (integral_nonneg (hA0 r)).lt_of_ne' h0
    rw [hφl _ ((le_div_iff₀ hZ0).2 ?_)]
    rw [← integral_const_mul]
    exact integral_mono (hAr.const_mul a) (hAr.bdd_mul (c := b)
      (hq.comp measurable_prodMk_left).aestronglyMeasurable (.of_forall (hqb w)))
      fun x => mul_le_mul_of_nonneg_right (hqa w x).1 (hA0 r x)

/-- **A loss of information in the data makes one more observation less informative.** The
information of the observation `w`, with the density `q w x ∈ [a, b]` given the parameter `x`, is
the mean of `∫ m w log (m w) dρ(w)`, where `m w = E[q w x | data]`. Let the data have the density
`L d x`, and let a Markov kernel map them to data with the density `L' z x`. Then the information
of `w` given the new data is at most its information given the old data. -/
theorem observationInformation_le_of_comp {D Z : Type*} [MeasurableSpace D]
    [MeasurableSpace Z] {ν : Measure D} {σ : Measure Z} [SFinite μ] [SFinite ν] [SFinite σ]
    [IsFiniteMeasure ρ] (hq : Measurable (Function.uncurry q)) {a : ℝ} (ha : 0 < a)
    (hqa : ∀ w x, q w x ∈ Icc a b) {κ : Kernel D Z} [IsMarkovKernel κ]
    {L : D → X → ℝ} {L' : Z → X → ℝ} (hL : Measurable (Function.uncurry L))
    (hL0 : ∀ d x, 0 ≤ L d x) (hLi : Integrable (fun p : D × X => L p.1 p.2) (ν.prod μ))
    (hL' : Measurable (Function.uncurry L')) (hL0' : ∀ z x, 0 ≤ L' z x)
    (hκ : ∀ᵐ x ∂μ, κ ∘ₘ ν.withDensity (fun d => ENNReal.ofReal (L d x)) =
      σ.withDensity fun z => ENNReal.ofReal (L' z x)) :
    observationInformation σ μ ρ L' q ≤ observationInformation ν μ ρ L q := by
  simp only [observationInformation_def]
  rcases isEmpty_or_nonempty (W × X) with hX | ⟨⟨w₀, x₀⟩⟩
  · rcases isEmpty_prod.1 hX with hW | hX
    · simp [integral_of_isEmpty]
    · simp [integral_of_isEmpty]
  have hb : 0 < b := ha.trans_le ((hqa w₀ x₀).1.trans (hqa w₀ x₀).2)
  have hlogc : Continuous fun t => log (max t a) :=
    (continuous_id.max continuous_const).log fun t => (ha.trans_le (le_max_right t a)).ne'
  have hc : Continuous fun t => log (max t a) + 1 := hlogc.add_const 1
  have hφ : Continuous fun t => t * (log (max t a) + 1) - max t a :=
    (continuous_id.mul hc).sub (continuous_id.max continuous_const)
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := -b) (b := b)).exists_bound_of_continuousOn hc.continuousOn
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := -b) (b := b)).exists_bound_of_continuousOn hφ.continuousOn
  have hφl (t : ℝ) (ht : a ≤ t) : t * (log (max t a) + 1) - max t a = t * log t := by
    rw [max_eq_left ht]
    ring
  have hLi' := integrable_of_comp_withDensity_eq hL hLi hL' hL0' hκ
  obtain ⟨i1, e1⟩ := integral_mul_integral_mul_log_eq (ρ := ρ) hq ha hb.le hqa hL hL0 hLi
    hφ.measurable (fun t ht => hB t (abs_le.1 ht)) hφl
  obtain ⟨i2, e2⟩ := integral_mul_integral_mul_log_eq (ρ := ρ) hq ha hb.le hqa hL' hL0' hLi'
    hφ.measurable (fun t ht => hB t (abs_le.1 ht)) hφl
  rw [e1, e2]
  exact integral_mono i2 i1 fun w => integral_mul_comp_posteriorMean_le hL hL0 hLi hL' hL0' hκ
    (hq.comp measurable_prodMk_left) (fun x => (abs_of_nonneg (ha.le.trans (hqa w x).1)).trans_le
      (hqa w x).2) hb.le hφ.measurable (fun t ht => hB t (abs_le.1 ht)) hc.measurable
    (fun t ht => hC t (abs_le.1 ht)) fun s t _ _ => tangent_mul_log_le ha s t

section RandomDesign

/-- Probability densities `A · x` that depend on a parameter `x` with a finite law are jointly
integrable. -/
theorem integrable_uncurry_of_integral_eq_one [IsFiniteMeasure μ] [SFinite τ] {A : R → X → ℝ}
    (hA : Measurable (Function.uncurry A)) (hA0 : ∀ r x, 0 ≤ A r x)
    (hA1 : ∀ x, ∫ r, A r x ∂τ = 1) : Integrable (Function.uncurry A) (τ.prod μ) := by
  refine (integrable_prod_iff' hA.aestronglyMeasurable).2
    ⟨.of_forall fun x => .of_integral_ne_zero ((hA1 x).trans_ne one_ne_zero), ?_⟩
  simp only [Function.uncurry_apply_pair, norm_of_nonneg (hA0 _ _), hA1]
  exact integrable_const _

/-- The evidence of data has the total mass of the law of the parameter. -/
theorem integral_integral_eq_measureReal_univ [IsFiniteMeasure μ] [SFinite τ] {A : R → X → ℝ}
    (hA : Measurable (Function.uncurry A)) (hA0 : ∀ r x, 0 ≤ A r x)
    (hA1 : ∀ x, ∫ r, A r x ∂τ = 1) : ∫ r, ∫ x, A r x ∂μ ∂τ = μ.real univ := by
  rw [integral_integral_swap (integrable_uncurry_of_integral_eq_one hA hA0 hA1)]
  simp [hA1]

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- The free entropy for a random model is integrable if `|Z log Z|` has an integrable bound that
does not depend on the model. -/
theorem integrable_evidenceEntropy [IsFiniteMeasure P] [SFinite μ] [SFinite τ] {A : Ω → R → X → ℝ}
    (hA : Measurable fun z : (Ω × R) × X => A z.1.1 z.1.2 z.2) {B : R → ℝ} (hB : Integrable B τ)
    (hAB : ∀ ω r, |(∫ x, A ω r x ∂μ) * log (∫ x, A ω r x ∂μ)| ≤ B r) :
    Integrable (fun ω => evidenceEntropy τ μ (A ω)) P := by
  have hZ : Measurable fun s : Ω × R => ∫ x, A s.1 s.2 x ∂μ :=
    hA.integral_prod_right'
  have hm : Measurable fun ω => ∫ r, (∫ x, A ω r x ∂μ) * log (∫ x, A ω r x ∂μ) ∂τ :=
    (hZ.mul hZ.log).integral_prod_right'
  simp only [evidenceEntropy_def]
  exact .of_bound hm.aestronglyMeasurable (∫ r, B r ∂τ)
    (.of_forall fun ω => norm_integral_le_of_norm_le hB (.of_forall (hAB ω)))

/-- The information of one more observation is integrable for a random model, if the densities of
the observation are between two positive constants. -/
theorem integrable_observationInformation [IsFiniteMeasure P] [IsFiniteMeasure μ] [SFinite τ]
    [IsFiniteMeasure ρ] {A : Ω → R → X → ℝ}
    (hA : Measurable fun z : (Ω × R) × X => A z.1.1 z.1.2 z.2) (hA0 : ∀ ω r x, 0 ≤ A ω r x)
    (hA1 : ∀ ω x, ∫ r, A ω r x ∂τ = 1) {q : Ω → W → X → ℝ}
    (hq : Measurable fun z : (Ω × W) × X => q z.1.1 z.1.2 z.2) {b : ℝ}
    (hqb : ∀ ω w x, |q ω w x| ≤ b) :
    Integrable (fun ω => observationInformation τ μ ρ (A ω) (q ω)) P := by
  have hZ : Measurable fun s : Ω × R => ∫ x, A s.1 s.2 x ∂μ :=
    hA.integral_prod_right'
  have hN : Measurable fun s : (Ω × R) × W => ∫ x, q s.1.1 s.2 x * A s.1.1 s.1.2 x ∂μ :=
    ((hq.comp ((measurable_fst.fst.fst.prodMk measurable_fst.snd).prodMk measurable_snd)).mul
      (hA.comp (measurable_fst.fst.prodMk measurable_snd))).integral_prod_right'
  have hψ : Measurable fun s : (Ω × R) × W =>
      (∫ x, q s.1.1 s.2 x * A s.1.1 s.1.2 x ∂μ) / (∫ x, A s.1.1 s.1.2 x ∂μ) *
        log ((∫ x, q s.1.1 s.2 x * A s.1.1 s.1.2 x ∂μ) / ∫ x, A s.1.1 s.1.2 x ∂μ) :=
    (hN.div (hZ.comp measurable_fst)).mul (hN.div (hZ.comp measurable_fst)).log
  have hI : Measurable fun s : Ω × R => (∫ x, A s.1 s.2 x ∂μ) *
      ∫ w, (∫ x, q s.1 w x * A s.1 s.2 x ∂μ) / (∫ x, A s.1 s.2 x ∂μ) *
        log ((∫ x, q s.1 w x * A s.1 s.2 x ∂μ) / ∫ x, A s.1 s.2 x ∂μ) ∂ρ :=
    hZ.mul hψ.integral_prod_right'
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := -(max b 0)) (b := max b 0)).exists_bound_of_continuousOn
    continuous_mul_log.continuousOn
  have hAω (ω : Ω) : Measurable (Function.uncurry (A ω)) :=
    hA.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
  have hAi (ω : Ω) := integrable_uncurry_of_integral_eq_one (μ := μ) (hAω ω) (hA0 ω) (hA1 ω)
  simp only [observationInformation_def]
  refine .of_bound hI.integral_prod_right'.aestronglyMeasurable
    (μ.real univ * (C * ρ.real univ)) (.of_forall fun ω => ?_)
  rw [← integral_integral_eq_measureReal_univ (μ := μ) (hAω ω) (hA0 ω) (hA1 ω),
    ← integral_mul_const]
  refine norm_integral_le_of_norm_le ((hAi ω).integral_prod_left.mul_const _)
    (.of_forall fun r => ?_)
  have hZ0 : 0 ≤ ∫ x, A ω r x ∂μ := integral_nonneg (hA0 ω r)
  rw [norm_mul, norm_of_nonneg hZ0]
  refine mul_le_mul_of_nonneg_left (norm_integral_le_of_norm_le_const (.of_forall fun w => ?_)) hZ0
  exact hC _ (abs_le.1 (abs_integral_mul_div_integral_le
    (fun x => (hqb ω w x).trans (le_max_left b 0)) (le_max_right b 0) (hA0 ω r)))

end RandomDesign

end ProbabilityTheory
