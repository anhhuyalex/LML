/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Probability.Gibbs.QuenchedConfinedContinuity
import LeanMachineLearning.ForMathlib.Probability.Gibbs.QuenchedLinearParameter
import LeanMachineLearning.ForMathlib.Topology.Order.ParametricRoot
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Measure.Tilted
import LeanMachineLearning.ForMathlib.Probability.Gibbs.LogPartitionConfined
import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaConfined

/-!
# A confinement which prescribes the second moment, continuously in a parameter

Let `e₀ t ω x` be a random energy with a parameter `t`, and take the Gibbs measure of
`e₀ t ω x - κ ‖x‖²`. The disorder average of `⟨‖x‖²⟩` is strictly decreasing and continuous in the
confinement `κ`. If it is at least `c` at `κ₀` and at most `c` at `κ₁`, for all `t`, then there is a
unique `κ(t) ∈ [κ₀, κ₁]` where it is `c`. The function `κ` is continuous, and `κ(t)` minimizes
`F(t, κ) + κ c`, where `F` is the mean free energy.

## Main results

* `ProbabilityTheory.strictAntiOn_integral_second_moment_and_sub_mul_le`: the mean second moment is
  strictly decreasing in `κ`, and it is the slope of the mean free energy.
* `ProbabilityTheory.exists_continuousOn_confinement_second_moment_eq`: the function `κ`.
-/

@[expose] public section

open MeasureTheory Function Set

namespace ProbabilityTheory

variable {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
  [μ.IsAddHaarMeasure] {P : Measure Ω} [IsFiniteMeasure P] {κ₀ C : ℝ} {S : Ω → ℝ}

/-- The squared norm is not almost everywhere constant for a Haar measure. -/
theorem not_ae_eq_const_norm_sq [Nontrivial E] (c : ℝ) :
    ¬ (fun x : E => ‖x‖ ^ 2) =ᵐ[μ] fun _ => c := by
  intro h
  have h1 : μ (Metric.sphere (0 : E) √c)ᶜ = 0 := by
    refine measure_mono_null (t := {x : E | ¬ ‖x‖ ^ 2 = c}) (fun x hx hx' => hx ?_) (ae_iff.1 h)
    rw [mem_sphere_zero_iff_norm, ← hx', Real.sqrt_sq (norm_nonneg _)]
  have h2 := measure_union_null (Measure.addHaar_sphere μ (0 : E) √c) h1
  rw [union_compl_self] at h2
  exact NeZero.ne μ (Measure.measure_univ_eq_zero.1 h2)

/-- **The mean second moment as a function of the confinement.** The energies `e₀ ω x - κ ‖x‖²`,
`κ ∈ s`, are confined up to a random linear term, uniformly in `κ`. Then the disorder average of
`⟨‖x‖²⟩` is strictly decreasing on `s`, and it satisfies the integrated derivative formula of the
mean free energy. -/
theorem strictAntiOn_integral_second_moment_and_sub_mul_le [NeZero P] [Nontrivial E]
    (hκ₀ : 0 < κ₀) (hC : 0 ≤ C) (hS1 : ∀ ω, 1 ≤ S ω) (hS : Integrable S P)
    (hS2 : Integrable (fun ω => S ω ^ 2) P) {s : Set ℝ} {e₀ : Ω → E → ℝ}
    (he : Measurable (uncurry e₀))
    (hconf : ∀ κ ∈ s, ∀ ω x, e₀ ω x - κ * ‖x‖ ^ 2 ≤ C * S ω * ‖x‖ - κ₀ * ‖x‖ ^ 2)
    (hlow : ∀ κ ∈ s, ∀ ω x, ‖x‖ ≤ 1 → -(C * S ω) ≤ e₀ ω x - κ * ‖x‖ ^ 2) :
    StrictAntiOn (fun κ => ∫ ω, ∫ x, ‖x‖ ^ 2 ∂μ.tilted (fun x => e₀ ω x - κ * ‖x‖ ^ 2) ∂P) s ∧
      ∀ κ ∈ s, ∀ κ' ∈ s, (κ - κ') * ∫ ω, ∫ x, ‖x‖ ^ 2 ∂μ.tilted (fun x => e₀ ω x - κ * ‖x‖ ^ 2) ∂P ≤
        (∫ ω, Real.log (∫ x, Real.exp (e₀ ω x - κ' * ‖x‖ ^ 2) ∂μ) ∂P) -
          ∫ ω, Real.log (∫ x, Real.exp (e₀ ω x - κ * ‖x‖ ^ 2) ∂μ) ∂P := by
  have hm (κ : ℝ) : Measurable (uncurry fun ω x => e₀ ω x - κ * ‖x‖ ^ 2) :=
    he.sub ((measurable_snd.norm.pow_const 2).const_mul κ)
  have h1 (κ) (hκ : κ ∈ s) (ω) : Integrable (fun x => Real.exp (e₀ ω x - κ * ‖x‖ ^ 2)) μ :=
    integrable_exp_of_confining hκ₀ (hm κ).of_uncurry_left.aestronglyMeasurable (A := 0)
      (by simpa only [zero_add] using hconf κ hκ ω)
  have hsq (x : E) : ‖‖x‖ ^ 2‖ ≤ 1 * (1 + ‖x‖) ^ 2 := by
    rw [Real.norm_of_nonneg (sq_nonneg _), one_mul]
    exact pow_le_pow_left₀ (norm_nonneg _) (by linarith only) 2
  have h2 (κ) (hκ : κ ∈ s) (ω) : Integrable (fun x => ‖x‖ ^ 2)
      (μ.tilted fun x => e₀ ω x - κ * ‖x‖ ^ 2) :=
    integrable_tilted_of_confining hκ₀ (hm κ).of_uncurry_left (hconf κ hκ ω) (by fun_prop) hsq
  have h3 (κ) (hκ : κ ∈ s) := integrable_log_integral_exp_of_confining μ hκ₀ (P := P)
    (by simpa only [mul_pow] using hS2.const_mul (C ^ 2)) (hS.const_mul C) (hm κ) (hconf κ hκ)
    (hlow κ hκ)
  have h4 (κ) (hκ : κ ∈ s) := integrable_integral_tilted_of_confining (μ := μ) (P := P) hκ₀ hC hS1
    hS2 (hm κ) (hconf κ hκ) (hlow κ hκ) (Y := fun _ x => ‖x‖ ^ 2)
    (by exact (measurable_snd.norm.pow_const 2).stronglyMeasurable) fun _ => hsq
  exact ⟨strictAntiOn_integral_integral_tilted (fun κ hκ => ae_of_all _ (h1 κ hκ))
    (fun κ hκ => ae_of_all _ (h2 κ hκ)) h3 h4 not_ae_eq_const_norm_sq, fun κ hκ κ' hκ' =>
      sub_mul_integral_integral_tilted_le (ae_of_all _ (h1 κ hκ)) (ae_of_all _ (h1 κ' hκ'))
        (ae_of_all _ (h2 κ hκ)) (h3 κ hκ) (h3 κ' hκ') (h4 κ hκ)⟩

/-- **The confinement with a prescribed second moment depends continuously on the parameter.** The
energies `e₀ t ω x - κ ‖x‖²` are confined up to a random linear term, uniformly in `t ∈ s` and
`κ ∈ [κ₀, κ₁]`, and continuous in `t`. If the disorder average of `⟨‖x‖²⟩` is at least `c` at `κ₀`
and at most `c` at `κ₁`, for every `t ∈ s`, then it is equal to `c` at some `κ t ∈ [κ₀, κ₁]`, where
`κ` is continuous on `s`. The value `κ t` minimizes the mean free energy plus `κ c`. -/
theorem exists_continuousOn_confinement_second_moment_eq [NeZero P] [Nontrivial E] {T : Type*}
    [TopologicalSpace T] [FirstCountableTopology T] {s : Set T} {κ₁ c : ℝ} (hκ₀ : 0 < κ₀)
    (hκ : κ₀ ≤ κ₁) (hC : 0 ≤ C) (hS1 : ∀ ω, 1 ≤ S ω) (hS : Integrable S P)
    (hS2 : Integrable (fun ω => S ω ^ 2) P) {e₀ : T → Ω → E → ℝ}
    (he : ∀ t ∈ s, Measurable (uncurry (e₀ t)))
    (hconf : ∀ t ∈ s, ∀ κ ∈ Icc κ₀ κ₁, ∀ ω x,
      e₀ t ω x - κ * ‖x‖ ^ 2 ≤ C * S ω * ‖x‖ - κ₀ * ‖x‖ ^ 2)
    (hlow : ∀ t ∈ s, ∀ κ ∈ Icc κ₀ κ₁, ∀ ω x, ‖x‖ ≤ 1 → -(C * S ω) ≤ e₀ t ω x - κ * ‖x‖ ^ 2)
    (hec : ∀ ω x, ContinuousOn (fun t => e₀ t ω x) s)
    (h₀ : ∀ t ∈ s, c ≤ ∫ ω, ∫ x, ‖x‖ ^ 2 ∂μ.tilted (fun x => e₀ t ω x - κ₀ * ‖x‖ ^ 2) ∂P)
    (h₁ : ∀ t ∈ s, ∫ ω, ∫ x, ‖x‖ ^ 2 ∂μ.tilted (fun x => e₀ t ω x - κ₁ * ‖x‖ ^ 2) ∂P ≤ c) :
    ∃ κ : T → ℝ, ContinuousOn κ s ∧ ∀ t ∈ s, κ t ∈ Icc κ₀ κ₁ ∧
      ∫ ω, ∫ x, ‖x‖ ^ 2 ∂μ.tilted (fun x => e₀ t ω x - κ t * ‖x‖ ^ 2) ∂P = c ∧
      ∀ κ' ∈ Icc κ₀ κ₁, (∫ ω, Real.log (∫ x, Real.exp (e₀ t ω x - κ t * ‖x‖ ^ 2) ∂μ) ∂P) + κ t * c ≤
        (∫ ω, Real.log (∫ x, Real.exp (e₀ t ω x - κ' * ‖x‖ ^ 2) ∂μ) ∂P) + κ' * c := by
  have hsq (x : E) : ‖‖x‖ ^ 2‖ ≤ 1 * (1 + ‖x‖) ^ 2 := by
    rw [Real.norm_of_nonneg (sq_nonneg _), one_mul]
    exact pow_le_pow_left₀ (norm_nonneg _) (by linarith only) 2
  have hY : StronglyMeasurable (uncurry fun (_ : Ω) (x : E) => ‖x‖ ^ 2) :=
    (measurable_snd.norm.pow_const 2).stronglyMeasurable
  have hm (t) (ht : t ∈ s) (κ : ℝ) : Measurable (uncurry fun ω x => e₀ t ω x - κ * ‖x‖ ^ 2) :=
    (he t ht).sub ((measurable_snd.norm.pow_const 2).const_mul κ)
  have hf (t) (ht : t ∈ s) := strictAntiOn_integral_second_moment_and_sub_mul_le (μ := μ) hκ₀ hC
    hS1 hS hS2 (he t ht)
    (hconf t ht) (hlow t ht)
  obtain ⟨κ, hκc, hκm⟩ := exists_continuousOn_apply_eq_of_strictAntiOn hκ
    (f := fun t κ => ∫ ω, ∫ x, ‖x‖ ^ 2 ∂μ.tilted (fun x => e₀ t ω x - κ * ‖x‖ ^ 2) ∂P)
    (fun t ht => continuousOn_integral_integral_tilted_of_confining hκ₀ hC hS1 hS2
      (e := fun κ ω x => e₀ t ω x - κ * ‖x‖ ^ 2) (fun κ _ => hm t ht κ) (hconf t ht) (hlow t ht)
      (fun ω x => by fun_prop) (Y := fun _ _ x => ‖x‖ ^ 2) (fun _ _ => hY) (fun _ _ _ => hsq)
      fun _ _ => continuousOn_const)
    (fun t ht => (hf t ht).1)
    (fun κ hκ => continuousOn_integral_integral_tilted_of_confining hκ₀ hC hS1 hS2
      (e := fun t ω x => e₀ t ω x - κ * ‖x‖ ^ 2) (fun t ht => hm t ht κ)
      (fun t ht => hconf t ht κ hκ) (fun t ht => hlow t ht κ hκ)
      (fun ω x => (hec ω x).sub continuousOn_const) (Y := fun _ _ x => ‖x‖ ^ 2) (fun _ _ => hY)
      (fun _ _ _ => hsq) fun _ _ => continuousOn_const) h₀ h₁
  refine ⟨κ, hκc, fun t ht => ⟨(hκm t ht).1, (hκm t ht).2, fun κ' hκ' => ?_⟩⟩
  have h := (hf t ht).2 (κ t) (hκm t ht).1 κ' hκ'
  rw [(hκm t ht).2] at h
  linarith only [h]

end ProbabilityTheory
