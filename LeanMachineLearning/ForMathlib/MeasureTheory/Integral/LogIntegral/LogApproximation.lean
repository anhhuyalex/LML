/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith

/-! # Uniform approximation of log integrals -/

@[expose] public section

open Set Filter
open scoped Topology

namespace MeasureTheory

/-- A weight in `[0, 1]` a.e. which is at least `1` on `s` and at most `δ` outside `t` has
integral between `μ.real s` and `μ.real t + δ * μ.real univ`. -/
theorem measureReal_le_integral_le_measureReal_add {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ] {f : α → ℝ} (hf : Integrable f μ) (h0 : 0 ≤ᵐ[μ] f)
    (h1 : ∀ᵐ x ∂μ, f x ≤ 1) {s t : Set α} (ht : MeasurableSet t) (hs : ∀ x ∈ s, 1 ≤ f x)
    {δ : ℝ} (hδ : 0 ≤ δ) (hlow : ∀ x ∉ t, f x ≤ δ) :
    μ.real s ≤ ∫ x, f x ∂μ ∧ ∫ x, f x ∂μ ≤ μ.real univ ∧
      ∫ x, f x ∂μ ≤ μ.real t + δ * μ.real univ := by
  have hI : Integrable (t.indicator (1 : α → ℝ)) μ := (integrable_const (1 : ℝ)).indicator ht
  refine ⟨?_, ?_, ?_⟩
  · have h := mul_meas_ge_le_integral_of_nonneg h0 hf 1
    rw [one_mul] at h
    exact (measureReal_mono (show s ⊆ {x | 1 ≤ f x} from hs)).trans h
  · refine (integral_mono_ae hf (integrable_const 1) h1).trans_eq ?_
    simp
  · refine (integral_mono_ae hf (hI.add (integrable_const δ)) ?_).trans_eq ?_
    · filter_upwards [h1] with x h
      by_cases hx : x ∈ t
      · rw [Pi.add_apply, Set.indicator_of_mem hx, Pi.one_apply]
        linarith
      · rw [Pi.add_apply, Set.indicator_of_notMem hx, zero_add]
        exact hlow x hx
    · rw [integral_add' hI (integrable_const δ), integral_indicator_one ht]
      simp [mul_comm]

/-- The logarithm of a function between two positive functions with integrable logarithms is
integrable. -/
theorem integrable_log_of_ae_le_of_ae_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {p P f : Ω → ℝ} (hp0 : ∀ᵐ x ∂μ, 0 < p x) (hpi : Integrable (fun x => Real.log (p x)) μ)
    (hPi : Integrable (fun x => Real.log (P x)) μ) (hf : AEMeasurable f μ)
    (hpf : ∀ᵐ x ∂μ, p x ≤ f x) (hfP : ∀ᵐ x ∂μ, f x ≤ P x) :
    Integrable (fun x => Real.log (f x)) μ :=
  integrable_of_le_of_le hf.log.aestronglyMeasurable
    (by filter_upwards [hp0, hpf] with x hx h using Real.log_le_log hx h)
    (by filter_upwards [hp0, hpf, hfP] with x hx h h' using Real.log_le_log (hx.trans_le h) h')
    hpi hPi

/-- Weights between two envelopes with integrable logarithms: uniformly close weights have
close integrals of logarithms. Measurability of the lower envelope follows from integrability
of its logarithm. -/
theorem exists_integral_log_sub_le_of_envelopes {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {p P : Ω → ℝ} (hp0 : ∀ᵐ x ∂μ, 0 < p x) (hpP : ∀ᵐ x ∂μ, p x ≤ P x)
    (hpi : Integrable (fun x => Real.log (p x)) μ)
    (hPi : Integrable (fun x => Real.log (P x)) μ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ {a b : Ω → ℝ}, AEMeasurable a μ → AEMeasurable b μ →
      (∀ᵐ x ∂μ, p x ≤ a x ∧ a x ≤ b x ∧ b x ≤ P x ∧ b x - a x ≤ δ) →
      Integrable (fun x => Real.log (a x)) μ ∧ Integrable (fun x => Real.log (b x)) μ ∧
        0 ≤ (∫ x, Real.log (b x) ∂μ) - ∫ x, Real.log (a x) ∂μ ∧
        (∫ x, Real.log (b x) ∂μ) - ∫ x, Real.log (a x) ∂μ ≤ ε := by
  have hp : AEMeasurable p μ :=
    (Real.measurable_exp.comp_aemeasurable hpi.1.aemeasurable).congr
      (hp0.mono fun x hx => Real.exp_log hx)
  let g (x : Ω) := Real.log (P x) - Real.log (p x)
  have hg : Integrable g μ := hPi.sub hpi
  have hg0 : ∀ᵐ x ∂μ, 0 ≤ g x := by
    filter_upwards [hp0, hpP] with x hx h
    exact sub_nonneg.2 (Real.log_le_log hx h)
  let F (t : ℝ) (x : Ω) := min (g x) (t / p x)
  have hm (t : ℝ) : AEStronglyMeasurable (F t) μ :=
    (hg.1.aemeasurable.min (aemeasurable_const.div hp)).aestronglyMeasurable
  have hbound (t : ℝ) (ht : 0 ≤ t) : ∀ᵐ x ∂μ, ‖F t x‖ ≤ g x := by
    filter_upwards [hp0, hg0] with x hx h
    rw [Real.norm_of_nonneg (le_min h (div_nonneg ht hx.le))]
    exact min_le_left _ _
  have hcont : ContinuousWithinAt (fun t => ∫ x, F t x ∂μ) (Ici 0) 0 := by
    refine continuousWithinAt_of_dominated (bound := g)
      (Eventually.of_forall hm) ?_ hg (ae_of_all _ fun x => ?_)
    · filter_upwards [self_mem_nhdsWithin (s := Ici (0 : ℝ))] with t ht
      exact hbound t ht
    · exact (continuous_const.min (continuous_id.div_const (p x))).continuousWithinAt
  have hzero : (∫ x, F 0 x ∂μ) = 0 :=
    integral_eq_zero_of_ae (hg0.mono fun x h => by simp [F, h])
  obtain ⟨r, hr, hsmall⟩ := Metric.continuousWithinAt_iff.1 hcont ε hε
  refine ⟨r / 2, half_pos hr, fun {a b} ha hb hab => ?_⟩
  have hai := integrable_log_of_ae_le_of_ae_le hp0 hpi hPi ha (hab.mono fun _ h => h.1)
    (hab.mono fun _ h => h.2.1.trans h.2.2.1)
  have hbi := integrable_log_of_ae_le_of_ae_le hp0 hpi hPi hb
    (hab.mono fun _ h => h.1.trans h.2.1) (hab.mono fun _ h => h.2.2.1)
  refine ⟨hai, hbi, sub_nonneg.2 (integral_mono_ae hai hbi ?_), ?_⟩
  · filter_upwards [hp0, hab] with x hx h
    exact Real.log_le_log (hx.trans_le h.1) h.2.1
  have hF : Integrable (F (r / 2)) μ := hg.mono' (hm _) (hbound _ (half_pos hr).le)
  rw [← integral_sub hbi hai]
  refine (integral_mono_ae (hbi.sub hai) hF ?_).trans ?_
  · filter_upwards [hp0, hab] with x hx h
    have ha0 := hx.trans_le h.1
    have hb0 := ha0.trans_le h.2.1
    refine le_min (sub_le_sub (Real.log_le_log hb0 h.2.2.1) (Real.log_le_log hx h.1)) ?_
    rw [Pi.sub_apply, ← Real.log_div hb0.ne' ha0.ne']
    refine (Real.log_le_sub_one_of_pos (div_pos hb0 ha0)).trans ?_
    rw [div_sub_one ha0.ne']
    exact div_le_div₀ (half_pos hr).le h.2.2.2 hx h.1
  have ht := hsmall (show r / 2 ∈ Ici (0 : ℝ) from (half_pos hr).le)
    (by rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hr)]; linarith)
  rw [Real.dist_eq, hzero, sub_zero] at ht
  exact (le_abs_self _).trans ht.le

end MeasureTheory
