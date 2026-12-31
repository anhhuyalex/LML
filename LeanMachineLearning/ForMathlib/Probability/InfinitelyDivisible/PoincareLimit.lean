/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.MeasureTheory.Group.Convolution
public import Mathlib.Probability.Moments.Variance
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import LeanMachineLearning.ForMathlib.Algebra.Order.Clamp
import LeanMachineLearning.ForMathlib.Analysis.Convex.Integral
import LeanMachineLearning.ForMathlib.Probability.Moments.EVarianceLowerSemicontinuity
import TauCeti.MeasureTheory.Function.Lp.LIntegralRpow
import TauCeti.Probability.Moments.Variance

/-!
# Poincaré inequalities for jumps pass to limits of convolution factors

Let `μ = κᵢ ∗ ρᵢ`, where the factors `ρᵢ` concentrate at the origin. If every `κᵢ` satisfies the
Poincaré inequality `Var g ≤ ∫∫ (g (x + y) - g x)² θ(dy) κᵢ(dx)` for the jump measure `θ`, then `μ`
satisfies it as well, for every measurable function.

No regularity of the function is needed, although the laws `κᵢ` converge only weakly: the law of
the sum `S + R` with `S ~ κᵢ` and `R ~ ρᵢ` is `μ` for every `i`, so that a square-integrable
function can be replaced by a uniformly continuous one with an error which does not depend on `i`.

## Main results

* `ProbabilityTheory.tendsto_lintegral_evariance_add_of_conv_eq`: the mean variance of `f (S + R)`
  in the small part `R` tends to zero.
* `ProbabilityTheory.evariance_le_of_conv_eq`: the Poincaré inequality of the limit.

## References

* R. van Handel, *Probability in High Dimension*, version of December 2016, Problem 2.12 (d).
-/

open MeasureTheory Filter TauCeti.Probability
open scoped ENNReal Topology

public section

namespace ProbabilityTheory

section Conv

variable {E : Type*} [MeasurableSpace E] [AddCommMonoid E] [MeasurableAdd₂ E] {κ ρ θ : Measure E}
  [IsProbabilityMeasure κ] [IsProbabilityMeasure ρ] {f : E → ℝ}

/-- **Law of total variance for a convolution.** -/
theorem evariance_conv_eq (hf : Measurable f) : evariance f (κ ∗ ρ) =
    ∫⁻ x, evariance (fun r ↦ f (x + r)) ρ ∂κ + evariance (fun x ↦ ∫ r, f (x + r) ∂ρ) κ := by
  rw [Measure.conv, evariance_map (by fun_prop) (by fun_prop)]
  exact evariance_prod_eq (hf.comp measurable_add).aestronglyMeasurable

omit [IsProbabilityMeasure κ] in
/-- The mean square effect of the jumps does not increase when a bounded function is averaged over
an independent summand. -/
theorem lintegral_sq_integral_add_sub_le [SFinite θ] (hf : Measurable f) {C : ℝ}
    (hC : ∀ x, ‖f x‖ ≤ C) :
    ∫⁻ x, ∫⁻ y, ENNReal.ofReal ((∫ r, f (x + y + r) ∂ρ - ∫ r, f (x + r) ∂ρ) ^ 2) ∂θ ∂κ ≤
      ∫⁻ z, ∫⁻ y, ENNReal.ofReal ((f (z + y) - f z) ^ 2) ∂θ ∂(κ ∗ ρ) := by
  have hi (x : E) : Integrable (fun r ↦ f (x + r)) ρ :=
    .of_bound (hf.comp (measurable_const_add x)).aestronglyMeasurable C (ae_of_all _ fun r ↦ hC _)
  have hD : Measurable fun z ↦ ∫⁻ y, ENNReal.ofReal ((f (z + y) - f z) ^ 2) ∂θ :=
    Measurable.lintegral_prod_right'
      (f := fun p : E × E ↦ ENNReal.ofReal ((f (p.1 + p.2) - f p.1) ^ 2)) (by fun_prop)
  rw [Measure.lintegral_conv hD]
  refine lintegral_mono fun x ↦ ?_
  rw [lintegral_lintegral_swap (by fun_prop)]
  refine lintegral_mono fun y ↦ ?_
  have hL : MemLp (fun r ↦ f (x + y + r) - f (x + r)) 2 ρ :=
    .of_bound (by fun_prop) (C + C)
      (ae_of_all _ fun r ↦ (norm_sub_le _ _).trans (add_le_add (hC _) (hC _)))
  rw [← integral_sub (hi _) (hi _)]
  refine (ENNReal.ofReal_le_ofReal (sq_integral_le_integral_sq hL.integrable_sq)).trans_eq ?_
  rw [ofReal_integral_eq_lintegral_ofReal hL.integrable_sq (ae_of_all _ fun r ↦ sq_nonneg _)]
  exact lintegral_congr fun r ↦ by rw [add_right_comm]

end Conv

variable {E ι : Type*} [NormedAddCommGroup E] [ProperSpace E] [MeasurableSpace E]
  [BorelSpace E] {μ θ : Measure E} [IsProbabilityMeasure μ] {κ ρ : ι → Measure E}
  [∀ i, IsProbabilityMeasure (κ i)] [∀ i, IsProbabilityMeasure (ρ i)] {l : Filter ι} {f : E → ℝ}

/-- The mean variance in the small summand, compared with a uniformly continuous function. -/
private theorem lintegral_evariance_add_le {κ ρ : Measure E} [IsProbabilityMeasure κ]
    [IsProbabilityMeasure ρ] (hf : Measurable f) {g : E → ℝ} (hg : Measurable g) {C ε δ : ℝ}
    (hC : ∀ x, ‖g x‖ ≤ C) (hδ : ∀ x r, ‖r‖ < δ → |g (x + r) - g x| ≤ ε) :
    ∫⁻ x, evariance (fun r ↦ f (x + r)) ρ ∂κ ≤
      2 * ∫⁻ z, ENNReal.ofReal ((f z - g z) ^ 2) ∂(κ ∗ ρ) +
        2 * (ENNReal.ofReal (ε ^ 2) + ENNReal.ofReal ((C + C) ^ 2) * ρ {r | δ ≤ ‖r‖}) := by
  have hs : MeasurableSet {r : E | δ ≤ ‖r‖} := measurableSet_le measurable_const measurable_norm
  have hpt (x r : E) : ENNReal.ofReal ((g (x + r) - g x) ^ 2) ≤ ENNReal.ofReal (ε ^ 2) +
      {r | δ ≤ ‖r‖}.indicator (fun _ ↦ ENNReal.ofReal ((C + C) ^ 2)) r := by
    by_cases hr : δ ≤ ‖r‖
    · rw [Set.indicator_of_mem (by exact hr)]
      refine le_add_left (ENNReal.ofReal_le_ofReal ?_)
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _)
        ((abs_sub _ _).trans (add_le_add (hC _) (hC _))) 2
    · refine le_add_right (ENNReal.ofReal_le_ofReal ?_)
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hδ x r (not_le.1 hr)) 2
  have hx (x : E) : evariance (fun r ↦ f (x + r)) ρ ≤
      2 * ∫⁻ r, ENNReal.ofReal ((f (x + r) - g (x + r)) ^ 2) ∂ρ +
        2 * (ENNReal.ofReal (ε ^ 2) + ENNReal.ofReal ((C + C) ^ 2) * ρ {r | δ ≤ ‖r‖}) := by
    refine (evariance_le_lintegral_eNorm_sub_sq
      (hf.comp (measurable_const_add x)).aestronglyMeasurable (g x)).trans ?_
    calc _ ≤ ∫⁻ r, (2 * ENNReal.ofReal ((f (x + r) - g (x + r)) ^ 2) +
          2 * (ENNReal.ofReal (ε ^ 2) +
            {r | δ ≤ ‖r‖}.indicator (fun _ ↦ ENNReal.ofReal ((C + C) ^ 2)) r)) ∂ρ := by
          refine lintegral_mono fun r ↦ ?_
          refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_right (hpt x r) 2))
          rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), Real.norm_eq_abs, sq_abs]
          rw [← mul_add, ← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _), ← ENNReal.ofReal_ofNat 2,
            ← ENNReal.ofReal_mul zero_le_two]
          refine ENNReal.ofReal_le_ofReal ?_
          simp only [Function.comp_apply]
          linarith [sq_nonneg (f (x + r) - g (x + r) - (g (x + r) - g x)),
            sq_nonneg (f (x + r) - g (x + r) + (g (x + r) - g x))]
      _ = _ := by
          rw [lintegral_add_left (by fun_prop), lintegral_const_mul _ (by fun_prop),
            lintegral_const_mul' _ _ ENNReal.ofNat_ne_top]
          rw [lintegral_add_left measurable_const, lintegral_indicator_const hs]
          simp
  refine (lintegral_mono hx).trans_eq ?_
  rw [lintegral_add_right _ measurable_const, lintegral_const_mul' _ _ ENNReal.ofNat_ne_top,
    Measure.lintegral_conv (by fun_prop)]
  simp

/-- **The small summand contributes no variance in the limit.** Let `κᵢ ∗ ρᵢ = μ` for all `i`, and
let the laws `ρᵢ` concentrate at the origin. For `f ∈ L²(μ)`, the mean over `κᵢ` of the variance of
`f (x + ·)` under `ρᵢ` tends to zero. -/
theorem tendsto_lintegral_evariance_add_of_conv_eq (hμ : ∀ i, κ i ∗ ρ i = μ)
    (hρ : ∀ ε : ℝ, 0 < ε → Tendsto (fun i ↦ ρ i {x | ε ≤ ‖x‖}) l (𝓝 0)) (hf : Measurable f)
    (hf2 : MemLp f 2 μ) :
    Tendsto (fun i ↦ ∫⁻ x, evariance (fun r ↦ f (x + r)) (ρ i) ∂κ i) l (𝓝 0) := by
  refine ENNReal.tendsto_nhds_zero.2 fun ε hε ↦ ?_
  obtain ⟨η, hη, hηε⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1
    (ENNReal.div_pos hε.ne' (ENNReal.ofNat_ne_top (n := 6)))
  have hη0 : 0 < (η : ℝ) := by exact_mod_cast hη
  obtain ⟨g, hgc, hfg, hg, -⟩ := hf2.exists_hasCompactSupport_eLpNorm_sub_le ENNReal.ofNat_ne_top
    (ENNReal.ofReal_pos.2 (Real.sqrt_pos.2 hη0)).ne'
  have hfg' : ∫⁻ z, ENNReal.ofReal ((f z - g z) ^ 2) ∂μ ≤ η := by
    have h := pow_le_pow_left₀ zero_le hfg 2
    rw [← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt hη0.le,
      ENNReal.ofReal_coe_nnreal] at h
    rw [TauCeti.eLpNorm_two_sq_eq_lintegral (hf.sub hg.measurable).aestronglyMeasurable] at h
    refine le_trans (le_of_eq (lintegral_congr fun z ↦ ?_)) h
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), Real.norm_eq_abs]
    rw [sq_abs, Pi.sub_apply]
  obtain ⟨C, hC⟩ := hgc.exists_bound_of_continuous hg
  obtain ⟨δ, hδ0, hδ⟩ := Metric.uniformContinuous_iff.1
    (hgc.uniformContinuous_of_continuous hg) _ (Real.sqrt_pos.2 hη0)
  have hsmall := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal ((C + C) ^ 2)) (hρ δ hδ0)
    (.inr ENNReal.ofReal_ne_top)
  rw [mul_zero] at hsmall
  filter_upwards [ENNReal.tendsto_nhds_zero.1 hsmall η hη] with i hi
  refine (lintegral_evariance_add_le hf hg.measurable hC fun x r hr ↦
    (hδ (by simpa using hr)).le).trans ?_
  rw [hμ i, Real.sq_sqrt hη0.le, ENNReal.ofReal_coe_nnreal]
  calc _ ≤ 2 * (η : ℝ≥0∞) + 2 * (η + η) := by gcongr
    _ = η * 6 := by ring
    _ ≤ ε := (ENNReal.le_div_iff_mul_le (by simp) (by simp)).1 hηε.le

/-- **Poincaré inequalities for jumps pass to limits of convolution factors.** Let `κᵢ ∗ ρᵢ = μ` for
all `i`, where the laws `ρᵢ` concentrate at the origin. If every `κᵢ` satisfies
`Var g ≤ ∫∫ (g (x + y) - g x)² θ(dy) κᵢ(dx)` for all bounded measurable `g`, then `μ` satisfies this
inequality for all measurable functions. Both sides may be infinite. -/
theorem evariance_le_of_conv_eq [l.NeBot] [SFinite θ] (hμ : ∀ i, κ i ∗ ρ i = μ)
    (hρ : ∀ ε : ℝ, 0 < ε → Tendsto (fun i ↦ ρ i {x | ε ≤ ‖x‖}) l (𝓝 0))
    (hκ : ∀ i (g : E → ℝ), Measurable g → (∃ C, ∀ x, ‖g x‖ ≤ C) →
      evariance g (κ i) ≤ ∫⁻ x, ∫⁻ y, ENNReal.ofReal ((g (x + y) - g x) ^ 2) ∂θ ∂κ i)
    (hf : Measurable f) :
    evariance f μ ≤ ∫⁻ x, ∫⁻ y, ENNReal.ofReal ((f (x + y) - f x) ^ 2) ∂θ ∂μ := by
  refine evariance_le_of_forall_truncation_le hf.aemeasurable fun k ↦ ?_
  let g (x : E) : ℝ := max (-k) (min k (f x))
  have hg : Measurable g := by fun_prop
  have hgk (x : E) : ‖g x‖ ≤ k := abs_max_neg_min_left_le k.cast_nonneg _
  have hle : ∫⁻ x, ∫⁻ y, ENNReal.ofReal ((g (x + y) - g x) ^ 2) ∂θ ∂μ ≤
      ∫⁻ x, ∫⁻ y, ENNReal.ofReal ((f (x + y) - f x) ^ 2) ∂θ ∂μ :=
    lintegral_mono fun x ↦ lintegral_mono fun y ↦ ENNReal.ofReal_le_ofReal (sq_le_sq.2 (by
      simp only [g]
      grind))
  refine le_trans ?_ hle
  have h0 := (tendsto_lintegral_evariance_add_of_conv_eq hμ hρ hg
    (.of_bound hg.aestronglyMeasurable k (ae_of_all _ hgk))).add_const
      (∫⁻ x, ∫⁻ y, ENNReal.ofReal ((g (x + y) - g x) ^ 2) ∂θ ∂μ)
  rw [zero_add] at h0
  refine ge_of_tendsto h0 (.of_forall fun i ↦ ?_)
  change evariance g μ ≤ _
  conv_lhs => rw [← hμ i, evariance_conv_eq hg]
  refine add_le_add le_rfl ((hκ i _ ?_ ⟨k, fun x ↦ ?_⟩).trans ?_)
  · exact (StronglyMeasurable.integral_prod_right'
      (f := fun p : E × E ↦ g (p.1 + p.2)) (by fun_prop)).measurable
  · simpa using norm_integral_le_of_norm_le_const (μ := ρ i) (f := fun r ↦ g (x + r))
      (ae_of_all _ fun r ↦ hgk (x + r))
  · exact (lintegral_sq_integral_add_sub_le hg hgk).trans_eq (by rw [hμ i])

end ProbabilityTheory
