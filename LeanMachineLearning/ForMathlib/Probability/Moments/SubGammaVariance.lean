/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Probability.Moments.Variance
public import TauCeti.Probability.Moments.SubGamma
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Analysis.SpecialFunctions.Exp.Taylor

/-!
# The variance of a centered sub-gamma variable

If `E X = 0` and `E exp (t X) ≤ exp (v t² / (2 (1 - c t)))` for `0 ≤ t < 1 / c`, then the variance
of `X` is at most `v`. The hypothesis controls only the right tail of `X`, and square integrability
is part of the conclusion. For the proof, `exp (t X)` is bounded below by a quadratic function of
`X` on the set `|X| ≤ C` and by a linear one elsewhere. First `t` tends to `0`, and then `C` to
infinity.

## Main results

* `TauCeti.HasSubgammaMGF.memLp_two_and_variance_le`: the bound for the variance.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set Topology
open scoped ENNReal NNReal

namespace TauCeti

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ}
  {v c : ℝ≥0}

/-- The second moment of a centered sub-gamma variable on a set where it is bounded. -/
private lemma HasSubgammaMGF.integral_indicator_sq_le (h : HasSubgammaMGF X v c μ)
    (hi : Integrable X μ) (h0 : ∫ ω, X ω ∂μ = 0) {C : ℝ}
    (hi2 : Integrable ({ω | |X ω| ≤ C}.indicator fun ω ↦ X ω ^ 2) μ) :
    ∫ ω, {ω | |X ω| ≤ C}.indicator (fun ω ↦ X ω ^ 2) ω ∂μ ≤ v := by
  set I := ∫ ω, {ω | |X ω| ≤ C}.indicator (fun ω ↦ X ω ^ 2) ω ∂μ with hI
  have hkey (t : ℝ) (ht : 0 < t) (hct : c * t < 1) : I * (1 - t * C / 3) ≤
      v / (1 - c * t) * exp (v * t ^ 2 / (2 * (1 - c * t))) := by
    have h1 : 1 + t ^ 2 / 2 * (1 - t * C / 3) * I ≤ mgf X μ t := by
      have h2 : Integrable (fun ω ↦ 1 + t * X ω + t ^ 2 / 2 * (1 - t * C / 3) *
          {ω | |X ω| ≤ C}.indicator (fun ω ↦ X ω ^ 2) ω) μ :=
        ((integrable_const 1).add (hi.const_mul t)).add (hi2.const_mul _)
      refine le_trans (le_of_eq ?_) (integral_mono h2 (h.integrable_exp_mul ht.le hct) fun ω ↦ ?_)
      · have h3 := integral_add ((integrable_const 1).add (hi.const_mul t))
          (hi2.const_mul (t ^ 2 / 2 * (1 - t * C / 3)))
        simp only [Pi.add_apply] at h3
        rw [h3,
          integral_add (integrable_const 1) (hi.const_mul t), integral_const_mul,
          integral_const_mul, h0]
        simp [hI]
      · by_cases hω : ω ∈ {ω | |X ω| ≤ C}
        · have hω' : -C ≤ X ω := (abs_le.1 hω).1
          have h3 := one_add_add_sq_div_two_mul_le_exp_of_neg_le (x := t * X ω) (c := t * C)
            (by nlinarith)
          simp only [indicator_of_mem hω]
          linarith
        · simp only [indicator_of_notMem hω, mul_zero, add_zero]
          linarith [add_one_le_exp (t * X ω)]
    have hpos : 0 < 1 - c * t := by linarith
    set y := v * t ^ 2 / (2 * (1 - c * t)) with hy
    have h4 : exp y - 1 ≤ y * exp y := by
      have h5 := mul_le_mul_of_nonneg_right (add_one_le_exp (-y)) (exp_nonneg y)
      rw [← exp_add, neg_add_cancel, exp_zero] at h5
      linarith
    have h6 := h1.trans (h.mgf_le ht.le hct)
    have h7 : t ^ 2 / 2 * (I * (1 - t * C / 3)) ≤
        t ^ 2 / 2 * (v / (1 - c * t) * exp y) := by
      have h8 : y = t ^ 2 / 2 * (v / (1 - c * t)) := by rw [hy]; field_simp
      calc _ ≤ exp y - 1 := by linarith
        _ ≤ y * exp y := h4
        _ = _ := by rw [← mul_assoc, ← h8]
    exact le_of_mul_le_mul_left h7 (by positivity)
  have hl : Tendsto (fun t : ℝ ↦ I * (1 - t * C / 3)) (𝓝[>] 0) (𝓝 I) := by
    have : Continuous fun t : ℝ ↦ I * (1 - t * C / 3) := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  have hr : Tendsto (fun t : ℝ ↦ v / (1 - c * t) * exp (v * t ^ 2 / (2 * (1 - c * t)))) (𝓝[>] 0)
      (𝓝 v) := by
    have : ContinuousAt (fun t : ℝ ↦ v / (1 - c * t) * exp (v * t ^ 2 / (2 * (1 - c * t)))) 0 := by
      fun_prop (disch := simp)
    simpa using this.tendsto.mono_left nhdsWithin_le_nhds
  refine le_of_tendsto_of_tendsto hl hr ?_
  have hct : ∀ᶠ t : ℝ in 𝓝[>] 0, c * t < 1 := by
    have : Continuous fun t : ℝ ↦ c * t := by fun_prop
    exact nhdsWithin_le_nhds (this.continuousAt.eventually_lt continuousAt_const (by simp))
  filter_upwards [hct, self_mem_nhdsWithin] with t ht ht0 using hkey t ht0 ht

/-- **The variance of a centered sub-gamma variable is at most its variance factor.** Only the right
tail of the variable is controlled by the hypothesis, and the square is integrable. -/
theorem HasSubgammaMGF.memLp_two_and_variance_le (h : HasSubgammaMGF X v c μ)
    (hi : Integrable X μ) (h0 : ∫ ω, X ω ∂μ = 0) : MemLp X 2 μ ∧ Var[X; μ] ≤ v := by
  wlog hXm : Measurable X generalizing X
  · have hX := h.aemeasurable
    obtain ⟨h1, h2⟩ := this (h.congr hX.ae_eq_mk) (hi.congr hX.ae_eq_mk)
      ((integral_congr_ae hX.ae_eq_mk).symm.trans h0) hX.measurable_mk
    exact ⟨h1.ae_eq hX.ae_eq_mk.symm, (variance_congr hX.ae_eq_mk).trans_le h2⟩
  have hcover : AECover μ atTop fun n : ℕ ↦ {ω | |X ω| ≤ n} := by
    refine ⟨.of_forall fun ω ↦ ?_, fun n ↦
      measurableSet_le (continuous_abs.measurable.comp hXm) measurable_const⟩
    filter_upwards [eventually_ge_atTop ⌈|X ω|⌉₊] with n hn
    exact (Nat.le_ceil _).trans (Nat.cast_le.2 hn)
  have hon (n : ℕ) : IntegrableOn (fun ω ↦ X ω ^ 2) {ω | |X ω| ≤ n} μ := by
    refine Measure.integrableOn_of_bounded (M := (n : ℝ) ^ 2) (measure_ne_top _ _)
      (hXm.pow_const 2).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (hcover.measurableSet n)] with ω hω
    rw [norm_eq_abs, abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) hω 2
  have hle (n : ℕ) : ∫ ω in {ω | |X ω| ≤ n}, X ω ^ 2 ∂μ ≤ v := by
    rw [← integral_indicator (hcover.measurableSet n)]
    exact h.integral_indicator_sq_le hi h0
      ((hon n).integrable_indicator (hcover.measurableSet n))
  have hsq := hcover.integrable_of_integral_bounded_of_nonneg_ae _ hon
    (.of_forall fun ω ↦ sq_nonneg _) (.of_forall hle)
  refine ⟨(memLp_two_iff_integrable_sq hXm.aestronglyMeasurable).2 hsq, ?_⟩
  rw [variance_of_integral_eq_zero hXm.aemeasurable h0]
  exact le_of_tendsto' (hcover.integral_tendsto_of_countably_generated hsq) hle
end TauCeti
