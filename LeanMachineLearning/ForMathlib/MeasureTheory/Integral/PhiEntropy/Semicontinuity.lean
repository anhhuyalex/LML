/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.PhiEntropy.Basic
import LeanMachineLearning.ForMathlib.Analysis.Convex.DerivConvergence
import LeanMachineLearning.ForMathlib.Analysis.Convex.JointlyConvexBregman
import LeanMachineLearning.ForMathlib.Probability.Moments.SubGaussian.AlmostSureLimit
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Topology.MetricSpace.Sequences

/-!
# Lower semicontinuity of the `Φ`-entropy

Let `Φ` be convex on `[0, ∞)` with `Φ' → ∞`. Let `F n ≥ 0` converge to `f` almost everywhere, and
let the `Φ`-entropies of `F n` be bounded by `B` under a probability measure. Then `f` and `Φ(f)`
are integrable, and the `Φ`-entropy of `f` is at most `B`. The means of `F n` need not converge.

The `Φ`-entropy is the mean of the Bregman divergence `D(F n, m n) ≥ 0` of `F n` from its mean
`m n`. The means are bounded along a subsequence, because `D(x, m) → ∞` for `m → ∞`. So Fatou's
lemma applies along a subsequence with `m n → m`. The mean of `D(f, m)` is at least the `Φ`-entropy
of `f`, whatever `m` is.

For a linear `Φ` the `Φ`-entropy vanishes and says nothing about the integrability of `f`, so a
condition on the growth of `Φ` is needed.

## Main results

* `MeasureTheory.integrable_and_phiEntropy_le_of_tendsto`: the semicontinuity.
* `MeasureTheory.Measure.integrable_and_entropy_le_of_tendsto`: the case of the entropy, where
  `Φ x = x log x`.
-/

public section

open Filter Topology Set TauCeti MeasureTheory
open scoped ENNReal

variable {Φ : ℝ → ℝ}

namespace MeasureTheory

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {F : ℕ → Ω → ℝ} {f : Ω → ℝ} {B : ℝ}

/-- The divergence from a mean `m` tends to infinity with `m`. -/
private theorem tendsto_bregmanDiv_atTop (hΦ : ConvexOn ℝ (Ici 0) Φ)
    (hd : ∀ x, 0 < x → DifferentiableAt ℝ Φ x) (hsup : Tendsto (deriv Φ) atTop atTop)
    {u m : ℕ → ℝ} {x : ℝ} (hu0 : ∀ n, 0 ≤ u n) (hu : Tendsto u atTop (𝓝 x))
    (hm : Tendsto m atTop atTop) : Tendsto (fun n ↦ bregmanDiv Φ (u n) (m n)) atTop atTop := by
  have hx : 0 ≤ x := ge_of_tendsto' hu hu0
  have hy : 0 < x + 1 := by linarith
  have h1 : Tendsto (fun n ↦ (deriv Φ (m n) - deriv Φ (x + 1)) * (x + 1 - u n)) atTop atTop :=
    (tendsto_atTop_add_const_right _ (-deriv Φ (x + 1)) (hsup.comp hm)).atTop_mul_pos one_pos
      (by simpa using hu.const_sub (x + 1))
  refine tendsto_atTop_mono' _ ?_ h1
  filter_upwards [hm.eventually_gt_atTop 0] with n hn
  exact hΦ.deriv_sub_mul_sub_le_bregmanDiv (hu0 n) hy.le hn.le (hd _ hy) (hd _ hn)

/-- The `Φ`-entropy as an integral with values in `[0, ∞]`. -/
private theorem lintegral_bregmanDiv_eq (hΦ : ConvexOn ℝ (Ici 0) Φ)
    (hd : ∀ x, 0 < x → DifferentiableAt ℝ Φ x) {g : Ω → ℝ} (h0 : 0 ≤ᵐ[μ] g)
    (hi : Integrable g μ) (hil : Integrable (fun x ↦ Φ (g x)) μ) (hm : 0 < ∫ x, g x ∂μ) :
    ∫⁻ x, ENNReal.ofReal (bregmanDiv Φ (g x) (∫ y, g y ∂μ)) ∂μ =
      ENNReal.ofReal (phiEntropy Φ μ g) := by
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_bregmanDiv hi hil _)
    (h0.mono fun x hx ↦ hΦ.bregmanDiv_nonneg hx hm.le (hd _ hm)),
    integral_bregmanDiv_integral hi hil]

/-- If the `Φ`-entropies are bounded, then the means do not tend to infinity. -/
private theorem not_tendsto_integral_atTop (hΦ : ConvexOn ℝ (Ici 0) Φ)
    (hd : ∀ x, 0 < x → DifferentiableAt ℝ Φ x) (hsup : Tendsto (deriv Φ) atTop atTop)
    (h0 : ∀ n, 0 ≤ᵐ[μ] F n) (hi : ∀ n, Integrable (F n) μ)
    (hil : ∀ n, Integrable (fun x ↦ Φ (F n x)) μ)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun n ↦ F n x) atTop (𝓝 (f x)))
    (hB : ∀ n, phiEntropy Φ μ (F n) ≤ B) :
    ¬ Tendsto (fun n ↦ ∫ x, F n x ∂μ) atTop atTop := fun h ↦ by
  obtain ⟨N, hN⟩ := eventually_atTop.1 (h.eventually_gt_atTop 0)
  have key := ProbabilityTheory.lintegral_le_of_tendsto_of_lintegral_le (μ := μ) (l := atTop)
    (F := fun n x ↦ ENNReal.ofReal (bregmanDiv Φ (F (n + N) x) (∫ y, F (n + N) y ∂μ)))
    (f := fun _ ↦ ∞) (B := ENNReal.ofReal B)
    (fun n ↦ (integrable_bregmanDiv (hi _) (hil _) _).1.aemeasurable.ennreal_ofReal)
    ((hlim.and (ae_all_iff.2 h0)).mono fun x hx ↦ ENNReal.tendsto_ofReal_atTop.comp
      ((tendsto_bregmanDiv_atTop hΦ hd hsup hx.2 hx.1 h).comp (tendsto_add_atTop_nat N)))
    fun n ↦ (lintegral_bregmanDiv_eq hΦ hd (h0 _) (hi _) (hil _)
      (hN _ (Nat.le_add_left _ _))).trans_le (ENNReal.ofReal_le_ofReal (hB _))
  simp at key

/-- The theorem under the assumption that the means converge to a positive number. -/
private theorem integrable_and_phiEntropy_le_of_tendsto_integral (hΦ : ConvexOn ℝ (Ici 0) Φ)
    (hc' : ContinuousOn Φ (Ici 0)) (hd : ∀ x, 0 < x → DifferentiableAt ℝ Φ x)
    (h0 : ∀ n, 0 ≤ᵐ[μ] F n) (hi : ∀ n, Integrable (F n) μ)
    (hil : ∀ n, Integrable (fun x ↦ Φ (F n x)) μ)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun n ↦ F n x) atTop (𝓝 (f x)))
    (hB : ∀ n, phiEntropy Φ μ (F n) ≤ B) (hf0 : 0 ≤ᵐ[μ] f) (hfi : Integrable f μ) {c : ℝ}
    (hc0 : 0 < c) (hc : Tendsto (fun n ↦ ∫ x, F n x ∂μ) atTop (𝓝 c)) :
    Integrable (fun x ↦ Φ (f x)) μ ∧ phiEntropy Φ μ f ≤ B := by
  have hB0 : 0 ≤ B :=
    (phiEntropy_nonneg hΦ hc' isClosed_Ici (h0 0) (hi 0) (hil 0)).trans (hB 0)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hc.eventually_const_lt hc0)
  have hlimΦ : ∀ᵐ x ∂μ, Tendsto (fun n ↦ Φ (F n x)) atTop (𝓝 (Φ (f x))) := by
    filter_upwards [hlim, hf0, ae_all_iff.2 h0] with x hx hfx hx0
    exact (hc' _ hfx).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hx, .of_forall hx0⟩)
  have hder : ContinuousAt (deriv Φ) c := hΦ.continuousAt_deriv (Ici_mem_nhds hc0) (by
    filter_upwards [Ioi_mem_nhds hc0] with x hx using hd x hx)
  have hDf : ∫⁻ x, ENNReal.ofReal (bregmanDiv Φ (f x) c) ∂μ ≤ ENNReal.ofReal B := by
    refine ProbabilityTheory.lintegral_le_of_tendsto_of_lintegral_le (l := atTop)
      (F := fun n x ↦ ENNReal.ofReal (bregmanDiv Φ (F (n + N) x) (∫ y, F (n + N) y ∂μ)))
      (fun n ↦ (integrable_bregmanDiv (hi _) (hil _) _).1.aemeasurable.ennreal_ofReal)
      ((hlim.and hlimΦ).mono fun x hx ↦ ENNReal.tendsto_ofReal ?_)
      fun n ↦ (lintegral_bregmanDiv_eq hΦ hd (h0 _) (hi _) (hil _)
        (hN _ (Nat.le_add_left _ _))).trans_le (ENNReal.ofReal_le_ofReal (hB _))
    have hΦc := ((hd c hc0).continuousAt.tendsto.comp hc)
    have h1 := ((hx.2.sub hΦc).sub ((hder.tendsto.comp hc).mul (hx.1.sub hc))).comp
      (tendsto_add_atTop_nat N)
    rw [(hd c hc0).hasDerivAt.bregmanDiv_eq]
    exact h1.congr fun n ↦ ((hd _ (hN _ (Nat.le_add_left _ _))).hasDerivAt.bregmanDiv_eq _).symm
  have hΦm : AEStronglyMeasurable (fun x ↦ Φ (f x)) μ :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun n ↦ (hil n).1) hlimΦ
  have he (x : ℝ) := (hd c hc0).hasDerivAt.bregmanDiv_eq x
  have hDi : Integrable (fun x ↦ bregmanDiv Φ (f x) c) μ := by
    refine (lintegral_ofReal_ne_top_iff_integrable ?_ (hf0.mono fun x hx ↦
      hΦ.bregmanDiv_nonneg hx hc0.le (hd c hc0))).1 (hDf.trans_lt ENNReal.ofReal_lt_top).ne
    simp only [he]
    exact (hΦm.sub aestronglyMeasurable_const).sub
      ((hfi.1.sub aestronglyMeasurable_const).const_mul _)
  have hfl : Integrable (fun x ↦ Φ (f x)) μ :=
    ((hDi.add (integrable_const (Φ c))).add
      ((hfi.sub (integrable_const c)).const_mul (deriv Φ c))).congr
      (ae_of_all _ fun x ↦ by simp only [Pi.sub_apply, Pi.add_apply, he]; ring)
  refine ⟨hfl, (phiEntropy_le_integral_bregmanDiv hΦ hfi hfl (integral_nonneg_of_ae hf0) hc0.le
    (hd c hc0)).trans ?_⟩
  rwa [← ofReal_integral_eq_lintegral_ofReal hDi (hf0.mono fun x hx ↦
    hΦ.bregmanDiv_nonneg hx hc0.le (hd c hc0)), ENNReal.ofReal_le_ofReal_iff hB0] at hDf

/-- **The `Φ`-entropy is lower semicontinuous** for the convergence almost everywhere of nonnegative
functions, if `Φ` is convex on `[0, ∞)` and `Φ'` tends to infinity. A bound for the `Φ`-entropies
implies that the limit `f` and `Φ(f)` are integrable. -/
theorem integrable_and_phiEntropy_le_of_tendsto (hΦ : ConvexOn ℝ (Ici 0) Φ)
    (hc' : ContinuousOn Φ (Ici 0)) (hd : ∀ x, 0 < x → DifferentiableAt ℝ Φ x)
    (hsup : Tendsto (deriv Φ) atTop atTop) (h0 : ∀ n, 0 ≤ᵐ[μ] F n)
    (hi : ∀ n, Integrable (F n) μ) (hil : ∀ n, Integrable (fun x ↦ Φ (F n x)) μ)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun n ↦ F n x) atTop (𝓝 (f x)))
    (hB : ∀ n, phiEntropy Φ μ (F n) ≤ B) :
    Integrable f μ ∧ Integrable (fun x ↦ Φ (f x)) μ ∧ phiEntropy Φ μ f ≤ B := by
  have hfm : AEStronglyMeasurable f μ :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun n ↦ (hi n).1) hlim
  have hf0 : 0 ≤ᵐ[μ] f := by
    filter_upwards [hlim, ae_all_iff.2 h0] with x hx h using ge_of_tendsto' hx h
  obtain ⟨R, hR⟩ : ∃ R, ∃ᶠ n in atTop, ∫ x, F n x ∂μ < R := by
    simpa only [tendsto_atTop, not_forall, not_eventually, not_le] using
      not_tendsto_integral_atTop hΦ hd hsup h0 hi hil hlim hB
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
    refine ⟨(integrable_const (Φ 0)).congr (hz.mono fun x hx ↦ by simp [hx]), ?_⟩
    rw [phiEntropy_congr_ae Φ hz, phiEntropy_const]
    exact (phiEntropy_nonneg hΦ hc' isClosed_Ici (h0 0) (hi 0) (hil 0)).trans (hB 0)
  · exact integrable_and_phiEntropy_le_of_tendsto_integral hΦ hc' hd (fun n ↦ h0 _) (fun n ↦ hi _)
      (fun n ↦ hil _) hlim' (fun n ↦ hB _) hf0 hfi hc0 hc

/-- **The entropy is lower semicontinuous** for the convergence almost everywhere, and a bound for
the entropies implies the integrability of the limit. -/
theorem Measure.integrable_and_entropy_le_of_tendsto (h0 : ∀ n, 0 ≤ᵐ[μ] F n)
    (hi : ∀ n, Integrable (F n) μ) (hil : ∀ n, Integrable (fun x ↦ F n x * Real.log (F n x)) μ)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun n ↦ F n x) atTop (𝓝 (f x)))
    (hB : ∀ n, μ.entropy (F n) ≤ B) :
    Integrable f μ ∧ Integrable (fun x ↦ f x * Real.log (f x)) μ ∧ μ.entropy f ≤ B := by
  simp only [← phiEntropy_mul_log] at hB ⊢
  refine integrable_and_phiEntropy_le_of_tendsto Real.convexOn_mul_log
    Real.continuous_mul_log.continuousOn
    (fun x hx ↦ (Real.hasDerivAt_mul_log hx.ne').differentiableAt)
    Real.tendsto_deriv_mul_log_atTop h0 hi hil hlim hB

end MeasureTheory
