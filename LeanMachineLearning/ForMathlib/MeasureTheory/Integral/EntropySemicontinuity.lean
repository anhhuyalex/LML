/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import TauCeti.MeasureTheory.Integral.Entropy.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Topology.MetricSpace.Sequences
import LeanMachineLearning.ForMathlib.Probability.Moments.SubGaussian.AlmostSureLimit
import TauCeti.Analysis.SpecialFunctions.Log.MulLog
import TauCeti.MeasureTheory.Integral.Entropy.Duality

/-!
# Lower semicontinuity of the entropy

Let `F n ≥ 0` converge to `f` almost everywhere, and let the entropies `Ent (F n)` be bounded by `B`
under a probability measure. Then `f` and `f log f` are integrable and `Ent f ≤ B`. The means of
`F n` need not converge.

The entropy is the mean of the divergence `D(x, m) = x (log x - log m) - (x - m) ≥ 0` of `F n` from
its mean `m n`. The means are bounded along a subsequence, because `D(x, m) → ∞` for `m → ∞`. So
Fatou's lemma applies along a subsequence with `m n → m`. The mean of `D(f, m)` is at least the
entropy of `f`, whatever `m` is.

## Main results

* `MeasureTheory.Measure.integrable_and_entropy_le_of_tendsto`
-/

public section

open Filter Topology Real
open scoped ENNReal

namespace MeasureTheory.Measure

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {F : ℕ → Ω → ℝ} {f : Ω → ℝ} {B : ℝ}

/-- The divergence from a mean `m` tends to infinity with `m`. -/
private theorem tendsto_mul_log_sub_atTop {u m : ℕ → ℝ} {x : ℝ} (hu : Tendsto u atTop (𝓝 x))
    (hm : Tendsto m atTop atTop) :
    Tendsto (fun n ↦ u n * (log (u n) - log (m n)) - (u n - m n)) atTop atTop := by
  have h1 : Tendsto (fun n ↦ log (m n) / m n) atTop (𝓝 0) :=
    isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hm
  have h2 : Tendsto (fun n ↦ m n * (1 - u n * (log (m n) / m n))) atTop atTop :=
    hm.atTop_mul_pos one_pos (by simpa using (hu.mul h1).const_sub 1)
  refine ((((continuous_mul_log.tendsto x).comp hu).sub hu).add_atTop h2).congr' ?_
  filter_upwards [hm.eventually_gt_atTop 0] with n hn
  simp only [Function.comp_apply]
  field_simp
  ring

/-- The divergence of a nonnegative number from a positive mean is nonnegative. -/
private theorem mul_log_sub_nonneg {x m : ℝ} (hx : 0 ≤ x) (hm : 0 < m) :
    0 ≤ x * (log x - log m) - (x - m) := by
  linarith [mul_log_sub_mul_log_ge hm hx]

/-- The entropy is the mean of the divergence from the mean. -/
private theorem lintegral_mul_log_sub_eq {g : Ω → ℝ} (h0 : 0 ≤ᵐ[μ] g) (hi : Integrable g μ)
    (hil : Integrable (fun x ↦ g x * log (g x)) μ) (hm : 0 < ∫ x, g x ∂μ) :
    ∫⁻ x, ENNReal.ofReal (g x * (log (g x) - log (∫ y, g y ∂μ)) - (g x - ∫ y, g y ∂μ)) ∂μ =
      ENNReal.ofReal (μ.entropy g) := by
  set m := ∫ x, g x ∂μ
  have hint : Integrable (fun x ↦ g x * (log (g x) - log m) - (g x - m)) μ :=
    ((hil.sub (hi.mul_const (log m))).sub (hi.sub (integrable_const m))).congr
      (ae_of_all _ fun x ↦ by simp only [Pi.sub_apply]; ring)
  rw [← ofReal_integral_eq_lintegral_ofReal hint (h0.mono fun x hx ↦ mul_log_sub_nonneg hx hm),
    integral_mul_log_sub_eq_entropy_add μ hi hil]
  simp [m]

/-- If the entropies are bounded, then the means do not tend to infinity. -/
private theorem not_tendsto_integral_atTop (h0 : ∀ n, 0 ≤ᵐ[μ] F n)
    (hi : ∀ n, Integrable (F n) μ) (hil : ∀ n, Integrable (fun x ↦ F n x * log (F n x)) μ)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun n ↦ F n x) atTop (𝓝 (f x)))
    (hB : ∀ n, μ.entropy (F n) ≤ B) : ¬ Tendsto (fun n ↦ ∫ x, F n x ∂μ) atTop atTop := fun h ↦ by
  obtain ⟨N, hN⟩ := eventually_atTop.1 (h.eventually_gt_atTop 0)
  have key := ProbabilityTheory.lintegral_le_of_tendsto_of_lintegral_le (μ := μ) (l := atTop)
    (F := fun n x ↦ ENNReal.ofReal (F (n + N) x * (log (F (n + N) x) -
      log (∫ y, F (n + N) y ∂μ)) - (F (n + N) x - ∫ y, F (n + N) y ∂μ)))
    (f := fun _ ↦ ∞) (B := ENNReal.ofReal B)
    (fun n ↦ by have := (hi (n + N)).1.aemeasurable; fun_prop)
    (hlim.mono fun x hx ↦ ENNReal.tendsto_ofReal_atTop.comp
      ((tendsto_mul_log_sub_atTop hx h).comp (tendsto_add_atTop_nat N)))
    fun n ↦ (lintegral_mul_log_sub_eq (h0 _) (hi _) (hil _) (hN _ (Nat.le_add_left _ _))).trans_le
      (ENNReal.ofReal_le_ofReal (hB _))
  simp at key

/-- The theorem under the assumption that the means converge to a positive number. -/
private theorem integrable_and_entropy_le_of_tendsto_integral (h0 : ∀ n, 0 ≤ᵐ[μ] F n)
    (hi : ∀ n, Integrable (F n) μ) (hil : ∀ n, Integrable (fun x ↦ F n x * log (F n x)) μ)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun n ↦ F n x) atTop (𝓝 (f x))) (hB : ∀ n, μ.entropy (F n) ≤ B)
    (hf0 : 0 ≤ᵐ[μ] f) (hfi : Integrable f μ) {c : ℝ} (hc0 : 0 < c)
    (hc : Tendsto (fun n ↦ ∫ x, F n x ∂μ) atTop (𝓝 c)) :
    Integrable (fun x ↦ f x * log (f x)) μ ∧ μ.entropy f ≤ B := by
  have hB0 : 0 ≤ B := (μ.entropy_nonneg (h0 0) (hi 0) (hil 0)).trans (hB 0)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hc.eventually_const_lt hc0)
  have hDf : ∫⁻ x, ENNReal.ofReal (f x * (log (f x) - log c) - (f x - c)) ∂μ ≤
      ENNReal.ofReal B := by
    refine ProbabilityTheory.lintegral_le_of_tendsto_of_lintegral_le (l := atTop)
      (F := fun n x ↦ ENNReal.ofReal (F (n + N) x * (log (F (n + N) x) -
        log (∫ y, F (n + N) y ∂μ)) - (F (n + N) x - ∫ y, F (n + N) y ∂μ)))
      (fun n ↦ by have := (hi (n + N)).1.aemeasurable; fun_prop)
      (hlim.mono fun x hx ↦ ENNReal.tendsto_ofReal ?_)
      fun n ↦ (lintegral_mul_log_sub_eq (h0 _) (hi _) (hil _)
        (hN _ (Nat.le_add_left _ _))).trans_le (ENNReal.ofReal_le_ofReal (hB _))
    have h1 := (((continuous_mul_log.tendsto _).comp hx).sub (hx.mul (hc.log hc0.ne'))).sub
      (hx.sub hc)
    simp only [mul_sub]
    exact h1.comp (tendsto_add_atTop_nat N)
  have hDm : AEStronglyMeasurable (fun x ↦ f x * (log (f x) - log c) - (f x - c)) μ := by
    have := hfi.1.aemeasurable
    exact AEMeasurable.aestronglyMeasurable (by fun_prop)
  have hD0 : 0 ≤ᵐ[μ] fun x ↦ f x * (log (f x) - log c) - (f x - c) :=
    hf0.mono fun x hx ↦ mul_log_sub_nonneg hx hc0
  have hDi := (lintegral_ofReal_ne_top_iff_integrable hDm hD0).1
    (hDf.trans_lt ENNReal.ofReal_lt_top).ne
  have hfl : Integrable (fun x ↦ f x * log (f x)) μ :=
    ((hDi.add (hfi.mul_const (log c + 1))).sub (integrable_const c)).congr
      (ae_of_all _ fun x ↦ by simp only [Pi.sub_apply, Pi.add_apply]; ring)
  refine ⟨hfl, (μ.entropy_le_integral_mul_log_sub (integral_nonneg_of_ae hf0) hfi hfl
    hc0).trans ?_⟩
  rwa [← ofReal_integral_eq_lintegral_ofReal hDi hD0, ENNReal.ofReal_le_ofReal_iff hB0] at hDf

/-- **The entropy is lower semicontinuous** for the convergence almost everywhere, and a bound for
the entropies implies the integrability of the limit. -/
theorem integrable_and_entropy_le_of_tendsto (h0 : ∀ n, 0 ≤ᵐ[μ] F n)
    (hi : ∀ n, Integrable (F n) μ) (hil : ∀ n, Integrable (fun x ↦ F n x * log (F n x)) μ)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun n ↦ F n x) atTop (𝓝 (f x)))
    (hB : ∀ n, μ.entropy (F n) ≤ B) :
    Integrable f μ ∧ Integrable (fun x ↦ f x * log (f x)) μ ∧ μ.entropy f ≤ B := by
  have hfm : AEStronglyMeasurable f μ :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun n ↦ (hi n).1) hlim
  have hf0 : 0 ≤ᵐ[μ] f := by
    filter_upwards [hlim, ae_all_iff.2 h0] with x hx h using ge_of_tendsto' hx h
  obtain ⟨R, hR⟩ : ∃ R, ∃ᶠ n in atTop, ∫ x, F n x ∂μ < R := by
    simpa only [tendsto_atTop, not_forall, not_eventually, not_le] using
      not_tendsto_integral_atTop h0 hi hil hlim hB
  obtain ⟨c, -, φ, hφ, hc⟩ := tendsto_subseq_of_frequently_bounded (Metric.isBounded_Icc 0 R)
    (hR.mono fun n hn ↦ ⟨integral_nonneg_of_ae (h0 n), hn.le⟩)
  replace hc : Tendsto (fun n ↦ ∫ x, F (φ n) x ∂μ) atTop (𝓝 c) := hc
  have hlim' : ∀ᵐ x ∂μ, Tendsto (fun n ↦ F (φ n) x) atTop (𝓝 (f x)) :=
    hlim.mono fun x hx ↦ hx.comp hφ.tendsto_atTop
  -- The mean of `f` is at most the limit of the means.
  have hfc : ∫⁻ x, ENNReal.ofReal (f x) ∂μ ≤ ENNReal.ofReal c := by
    have h1 (n : ℕ) : ∫⁻ x, ENNReal.ofReal (F (φ n) x) ∂μ =
        ENNReal.ofReal (∫ x, F (φ n) x ∂μ) :=
      (ofReal_integral_eq_lintegral_ofReal (hi _) (h0 _)).symm
    calc ∫⁻ x, ENNReal.ofReal (f x) ∂μ
        = ∫⁻ x, liminf (fun n ↦ ENNReal.ofReal (F (φ n) x)) atTop ∂μ :=
          lintegral_congr_ae (hlim'.mono fun x hx ↦ (ENNReal.tendsto_ofReal hx).liminf_eq.symm)
      _ ≤ liminf (fun n ↦ ∫⁻ x, ENNReal.ofReal (F (φ n) x) ∂μ) atTop :=
          lintegral_liminf_le' fun n ↦ (hi _).1.aemeasurable.ennreal_ofReal
      _ = ENNReal.ofReal c := by simpa only [h1] using (ENNReal.tendsto_ofReal hc).liminf_eq
  have hfi : Integrable f μ := (lintegral_ofReal_ne_top_iff_integrable hfm hf0).1
    (hfc.trans_lt ENNReal.ofReal_lt_top).ne
  refine ⟨hfi, ?_⟩
  rcases (ge_of_tendsto' hc fun n ↦ integral_nonneg_of_ae (h0 _) : 0 ≤ c).eq_or_lt with rfl | hc0
  · -- If the limit of the means is `0`, then `f = 0`.
    have hz : f =ᵐ[μ] fun _ ↦ 0 := by
      rw [ENNReal.ofReal_zero, nonpos_iff_eq_zero,
        lintegral_eq_zero_iff' hfm.aemeasurable.ennreal_ofReal] at hfc
      filter_upwards [hfc, hf0] with x hx hx0 using (ENNReal.ofReal_eq_zero.1 hx).antisymm hx0
    refine ⟨(integrable_zero _ _ _).congr (hz.mono fun x hx ↦ by simp [hx]), ?_⟩
    rw [μ.entropy_congr_ae hz, entropy_zero]
    exact (μ.entropy_nonneg (h0 0) (hi 0) (hil 0)).trans (hB 0)
  · exact integrable_and_entropy_le_of_tendsto_integral (fun n ↦ h0 _) (fun n ↦ hi _)
      (fun n ↦ hil _) hlim' (fun n ↦ hB _) hf0 hfi hc0 hc

end MeasureTheory.Measure
