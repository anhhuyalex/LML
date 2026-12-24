/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.LogIntegral.JensenLog
public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.LogIntegral.LogIntegralExp
public import LeanMachineLearning.ForMathlib.Probability.Moments.ConvexDerivative.ConvexFunctionalApproximation
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# The mean free energy of one random field

Let `ν` be a probability measure on a space `S`, let `g s` be a random field on `S`, and let the law
`κ` of `g s` be the same for all `s`. The mean free energy of a function `f` of the field is
`𝔼 log ∫ exp f(g s) dν(s)`. In a model with independent constraints this is the change of the free
energy when one constraint is added, where `ν` is the Gibbs measure without the constraint.

## Main results

* `MeasureTheory.measurePreserving_uncurry_of_forall`: the law of the field at a random point.
* `MeasureTheory.integral_log_integral_exp_comp_mem_Icc`: the mean free energy lies between
  `∫ f dκ` and `log ∫ exp f dκ`.
* `MeasureTheory.eventually_forall_abs_integral_log_integral_exp_comp_sub_lt`: the mean free energy
  depends continuously on `f`, uniformly in the space `S`, the measure `ν` and the field `g`.
-/

@[expose] public section

open Filter Topology ProbabilityTheory

universe v w

namespace MeasureTheory

variable {S Ω E : Type*} [MeasurableSpace S] [MeasurableSpace Ω] [MeasurableSpace E]
  {ν : Measure S} [IsProbabilityMeasure ν] {P : Measure Ω} [IsProbabilityMeasure P] {κ : Measure E}
  {g : S → Ω → E}

/-- A random field `g` with the same law `κ` at every point has the law `κ` also at an independent
random point. -/
theorem measurePreserving_uncurry_of_forall (hg : Measurable (Function.uncurry g))
    (hκ : ∀ s, MeasurePreserving (g s) P κ) :
    MeasurePreserving (Function.uncurry g) (ν.prod P) κ := by
  refine ⟨hg, Measure.ext fun A hA => ?_⟩
  have h : ∀ s, P (Prod.mk s ⁻¹' (Function.uncurry g ⁻¹' A)) = κ A := fun s =>
    (hκ s).measure_preimage hA.nullMeasurableSet
  rw [Measure.map_apply hg hA, Measure.prod_apply (hg hA)]
  simp [h]

/-- **The mean free energy of one random field lies between the mean and the exponential moment of
the energy:** `∫ f dκ ≤ 𝔼 log ∫ exp f(g s) dν(s) ≤ log ∫ exp f dκ`. -/
theorem integral_log_integral_exp_comp_mem_Icc (hg : Measurable (Function.uncurry g))
    (hκ : ∀ s, MeasurePreserving (g s) P κ) {f : E → ℝ} (hf : Integrable f κ)
    (hfe : Integrable (fun x => Real.exp (f x)) κ) :
    Integrable (fun ω => Real.log (∫ s, Real.exp (f (g s ω)) ∂ν)) P ∧
    ∫ ω, Real.log (∫ s, Real.exp (f (g s ω)) ∂ν) ∂P ∈
      Set.Icc (∫ x, f x ∂κ) (Real.log (∫ x, Real.exp (f x) ∂κ)) := by
  have h := measurePreserving_uncurry_of_forall (ν := ν) hg hκ
  have h1 : Integrable (fun z : S × Ω => f (g z.1 z.2)) (ν.prod P) :=
    h.integrable_comp_of_integrable hf
  have h2 : Integrable (fun z : S × Ω => Real.exp (f (g z.1 z.2))) (ν.prod P) :=
    h.integrable_comp_of_integrable hfe
  have e : ∀ {F : E → ℝ}, Integrable F κ → Integrable (fun z : S × Ω => F (g z.1 z.2)) (ν.prod P) →
      ∫ ω, ∫ s, F (g s ω) ∂ν ∂P = ∫ x, F x ∂κ := fun {F} hF hi => by
    rw [← integral_prod_symm (fun z : S × Ω => F (g z.1 z.2)) hi, ← h.map_eq]
    exact (integral_map hg.aemeasurable (by rw [h.map_eq]; exact hF.aestronglyMeasurable)).symm
  have hpos : ∀ᵐ ω ∂P, 0 < ∫ s, Real.exp (f (g s ω)) ∂ν := h2.prod_left_ae.mono fun ω hω =>
    integral_exp_pos hω
  have hJ : ∀ᵐ ω ∂P, ∫ s, f (g s ω) ∂ν ≤ Real.log (∫ s, Real.exp (f (g s ω)) ∂ν) := by
    filter_upwards [h1.prod_left_ae, h2.prod_left_ae, hpos] with ω h3 h4 h5
    rw [Real.le_log_iff_exp_le h5]
    exact convexOn_exp.map_integral_le Real.continuous_exp.continuousOn isClosed_univ (by simp) h3
      h4
  have hlog : Integrable (fun ω => Real.log (∫ s, Real.exp (f (g s ω)) ∂ν)) P := by
    refine (h1.integral_prod_right.abs.add h2.integral_prod_right).mono'
      h2.integral_prod_right.aestronglyMeasurable.aemeasurable.log.aestronglyMeasurable ?_
    filter_upwards [hJ, hpos] with ω h3 h5
    rw [Real.norm_eq_abs, abs_le, Pi.add_apply]
    constructor
    · linarith [neg_abs_le (∫ s, f (g s ω) ∂ν)]
    · linarith [Real.log_le_sub_one_of_pos h5, abs_nonneg (∫ s, f (g s ω) ∂ν)]
  refine ⟨hlog, ?_, ?_⟩
  · rw [← e hf h1]
    exact integral_mono_ae h1.integral_prod_right hlog hJ
  · rw [← e hfe h2]
    exact integral_log_le_log_integral_of_ae_pos hpos h2.integral_prod_right hlog

/-- The logarithm of the exponential moment is convex on the set of all functions with a finite
exponential moment. -/
theorem convexOn_log_integral_exp_setOf_integrable {μ : Measure S} [NeZero μ] :
    ConvexOn ℝ {h : S → ℝ | Integrable (fun s => Real.exp (h s)) μ}
      fun h => Real.log (∫ s, Real.exp (h s) ∂μ) := by
  have hc : Convex ℝ {h : S → ℝ | Integrable (fun s => Real.exp (h s)) μ} :=
    fun _ hh _ hh' _ _ ha hb hab => integrable_exp_add_of_integrable_exp ha hb hab hh hh'
  exact convexOn_log_integral_exp hc (fun s => (LinearMap.proj s : (S → ℝ) →ₗ[ℝ] ℝ).convexOn hc)
    fun _ hh => hh

/-- **The mean free energy of one random field depends continuously on the energy function,
uniformly in the field.** Let `f n → f` almost everywhere for `κ`, with `|f n| ≤ B`, where
`exp (t * B)` is integrable for every `t`. Then `𝔼 log ∫ exp f n(g s) dν(s)` converges to the value
for `f`, uniformly over all probability measures `ν` and all random fields `g` with the law `κ` at
every point. -/
theorem eventually_forall_abs_integral_log_integral_exp_comp_sub_lt [IsFiniteMeasure κ] {f : E → ℝ}
    {u : ℕ → E → ℝ} (hf : Measurable f) (hu : ∀ n, Measurable (u n)) {B : E → ℝ}
    (huB : ∀ n, ∀ᵐ x ∂κ, |u n x| ≤ B x) (hB : ∀ t, Integrable (fun x => Real.exp (t * B x)) κ)
    (hlim : ∀ᵐ x ∂κ, Tendsto (fun n => u n x) atTop (𝓝 (f x))) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ (S : Type v) [MeasurableSpace S] (ν : Measure S) [IsProbabilityMeasure ν]
      (Ω : Type w) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (g : S → Ω → E),
      Measurable (Function.uncurry g) → (∀ s, MeasurePreserving (g s) P κ) →
      |∫ ω, Real.log (∫ s, Real.exp (u n (g s ω)) ∂ν) ∂P -
        ∫ ω, Real.log (∫ s, Real.exp (f (g s ω)) ∂ν) ∂P| < ε := by
  -- the index set consists of all convex functionals with the two bounds
  have h := eventually_forall_abs_sub_lt_of_convexOn_measurableExpMoments (μ := κ)
    (ι := {Φ : (E → ℝ) → ℝ // ConvexOn ℝ (measurableExpMoments κ : Set (E → ℝ)) Φ ∧
      ∀ v ∈ measurableExpMoments κ,
        Φ v ∈ Set.Icc (∫ x, v x ∂κ) (Real.log (∫ x, Real.exp (v x) ∂κ))})
    (Φ := Subtype.val) (fun j => j.property.1) (fun j v hv => (j.property.2 v hv).1)
    (fun j v hv => (j.property.2 v hv).2) hf hu huB hB hlim hε
  filter_upwards [h] with n hn S _ ν _ Ω _ P _ g hg hκ
  have hb := fun (v : E → ℝ) (hv : v ∈ measurableExpMoments κ) =>
    integral_log_integral_exp_comp_mem_Icc (ν := ν) hg hκ
      (integrable_of_mem_measurableExpMoments hv) (integrable_exp_of_mem_measurableExpMoments hv)
  refine hn ⟨fun v => ∫ ω, Real.log (∫ s, Real.exp (v (g s ω)) ∂ν) ∂P,
    ⟨Submodule.convex _, fun v hv w hw a b ha hb' hab => ?_⟩, fun v hv => (hb v hv).2⟩
  have hvw := Submodule.convex (measurableExpMoments κ) hv hw ha hb' hab
  have hae := fun (v : E → ℝ) (hv : v ∈ measurableExpMoments κ) =>
    ((measurePreserving_uncurry_of_forall (ν := ν) hg hκ).integrable_comp_of_integrable
      (integrable_exp_of_mem_measurableExpMoments hv)).prod_left_ae
  simp only [smul_eq_mul]
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_add ((hb v hv).1.const_mul a) ((hb w hw).1.const_mul b)]
  refine integral_mono_ae (hb _ hvw).1 (((hb v hv).1.const_mul a).add
    ((hb w hw).1.const_mul b)) ?_
  filter_upwards [hae v hv, hae w hw] with ω h1 h2
  exact convexOn_log_integral_exp_setOf_integrable.2 h1 h2 ha hb' hab

end MeasureTheory
