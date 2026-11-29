/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.Tactic.Linarith

/-! # Uniform approximation of log integrals -/

@[expose] public section

open Set Filter
open scoped Topology

namespace MeasureTheory

/-- A common positive lower bound with integrable logarithm makes the integrals of
logarithms uniformly close for uniformly close weights in the unit interval. -/
theorem exists_integral_log_sub_le_of_ae_le_of_ae_sub_le {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} {p : Ω → ℝ} (hp : AEMeasurable p μ)
    (hp0 : ∀ᵐ x ∂μ, 0 < p x) (hpi : Integrable (fun x => Real.log (p x)) μ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ {a b : Ω → ℝ}, AEMeasurable a μ → AEMeasurable b μ →
      (∀ᵐ x ∂μ, p x ≤ a x ∧ a x ≤ b x ∧ b x ≤ 1 ∧ b x - a x ≤ δ) →
      Integrable (fun x => Real.log (a x)) μ ∧ Integrable (fun x => Real.log (b x)) μ ∧
        0 ≤ (∫ x, Real.log (b x) ∂μ) - ∫ x, Real.log (a x) ∂μ ∧
        (∫ x, Real.log (b x) ∂μ) - ∫ x, Real.log (a x) ∂μ ≤ ε := by
  let F (t : ℝ) (x : Ω) := min |Real.log (p x)| (t / p x)
  have hm (t : ℝ) : AEMeasurable (F t) μ :=
    (continuous_abs.measurable.comp_aemeasurable hp.log).min
      (aemeasurable_const.div hp)
  have hbound (t : ℝ) (ht : 0 ≤ t) : ∀ᵐ x ∂μ, ‖F t x‖ ≤ |Real.log (p x)| := by
    filter_upwards [hp0] with x hx
    rw [Real.norm_eq_abs]
    dsimp only [F]
    rw [abs_of_nonneg (le_min (abs_nonneg _) (div_nonneg ht hx.le))]
    exact min_le_left _ _
  have hcont : ContinuousWithinAt (fun t => ∫ x, F t x ∂μ) (Ici 0) 0 := by
    refine continuousWithinAt_of_dominated (bound := fun x => |Real.log (p x)|)
      (Eventually.of_forall fun t => (hm t).aestronglyMeasurable) ?_ hpi.abs ?_
    · filter_upwards [self_mem_nhdsWithin (s := Ici (0 : ℝ))] with t ht
      exact hbound t ht
    · exact ae_of_all _ fun x => (continuous_const.min
        (continuous_id.div_const (p x))).continuousAt.continuousWithinAt
  have hzero : (∫ x, F 0 x ∂μ) = 0 := by
    simp only [F, zero_div, min_eq_right (abs_nonneg (Real.log (p _))), integral_zero]
  obtain ⟨r, hr, hsmall⟩ := Metric.continuousWithinAt_iff.1 hcont ε hε
  refine ⟨r / 2, half_pos hr, ?_⟩
  intro a b ha hb hab
  have hlog (f : Ω → ℝ) (hf : AEMeasurable f μ)
      (hbound : ∀ᵐ x ∂μ, p x ≤ f x ∧ f x ≤ 1) :
      Integrable (fun x => Real.log (f x)) μ := by
    apply hpi.abs.mono' hf.log.aestronglyMeasurable
    filter_upwards [hp0, hbound] with x hx hy
    rw [Real.norm_eq_abs, abs_of_nonpos (Real.log_nonpos (hx.le.trans hy.1) hy.2)]
    exact (neg_le_neg (Real.log_le_log hx hy.1)).trans (neg_le_abs _)
  have hai := hlog a ha (hab.mono fun _ h => ⟨h.1, h.2.1.trans h.2.2.1⟩)
  have hbi := hlog b hb (hab.mono fun _ h => ⟨h.1.trans h.2.1, h.2.2.1⟩)
  refine ⟨hai, hbi, sub_nonneg.2 (integral_mono_ae hai hbi ?_), ?_⟩
  · filter_upwards [hp0, hab] with x hx h
    exact Real.log_le_log (hx.trans_le h.1) h.2.1
  have hF : Integrable (F (r / 2)) μ :=
    hpi.abs.mono' (hm _).aestronglyMeasurable (hbound _ (half_pos hr).le)
  rw [← integral_sub hbi hai]
  refine (integral_mono_ae (hbi.sub hai) hF ?_).trans ?_
  · filter_upwards [hp0, hab] with x hx h
    have ha0 := hx.trans_le h.1
    have hb0 := ha0.trans_le h.2.1
    change Real.log (b x) - Real.log (a x) ≤ F (r / 2) x
    refine le_min ?_ ?_
    · linarith [Real.log_nonpos hb0.le h.2.2.1, Real.log_le_log hx h.1,
        neg_le_abs (Real.log (p x))]
    · rw [← Real.log_div hb0.ne' ha0.ne']
      refine (Real.log_le_sub_one_of_pos (div_pos hb0 ha0)).trans ?_
      rw [div_sub_one ha0.ne']
      exact div_le_div₀ (half_pos hr).le h.2.2.2 hx h.1
  have ht := hsmall (show r / 2 ∈ Ici (0 : ℝ) from (half_pos hr).le)
    (by rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hr)]; linarith)
  rw [Real.dist_eq, hzero, sub_zero] at ht
  linarith [(abs_lt.1 ht).2]

end MeasureTheory
