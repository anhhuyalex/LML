/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Layercake

/-!
# The mean of a variable with an exponential tail

If `μ {f > a + b z} ≤ S exp (-z)` for all `z ≥ 0`, then the mean of the positive part of `f` is at
most `a + b S`. The function `f` need not be measurable.

## Main results

* `MeasureTheory.lintegral_le_of_measure_lt_le_exp`: for functions with values in `[0, ∞]`.
* `MeasureTheory.lintegral_ofReal_le_of_measure_lt_le_exp`: for real functions.
* `MeasureTheory.integral_le_of_measure_lt_le_exp`: the form with the Bochner integral.
-/

public section

open Filter Real Set Topology
open scoped ENNReal NNReal

namespace MeasureTheory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

/-- The case `0 < b` of `MeasureTheory.lintegral_le_of_measure_lt_le_exp`. -/
private theorem lintegral_le_of_measure_lt_le_exp_of_pos
    (hμ : μ univ ≤ 1) {f : Ω → ℝ≥0∞} {a b S : ℝ≥0} (hb : 0 < b)
    (h : ∀ z : ℝ≥0, μ {ω | a + b * z < f ω} ≤ S * ENNReal.ofReal (exp (-z))) :
    ∫⁻ ω, f ω ∂μ ≤ a + b * S := by
  obtain ⟨g, hgm, hgf, hfg⟩ := exists_measurable_le_lintegral_eq μ f
  have hb0 : (0 : ℝ) < b := by exact_mod_cast hb
  -- the tail bound at all `z` below `(t - a) / b` gives the bound at `(t - a) / b` in the limit
  have htail (t : ℝ) (ht : t ∈ Ioi (a : ℝ)) :
      μ {ω | ENNReal.ofReal t ≤ g ω} ≤ S * ENNReal.ofReal (exp (-(t - a) / b)) := by
    have hta : (a : ℝ) < t := ht
    have hmono (z : ℝ≥0) (hz : a + b * z < t) :
        μ {ω | ENNReal.ofReal t ≤ g ω} ≤ S * ENNReal.ofReal (exp (-z)) := by
      refine (measure_mono fun ω hω ↦ lt_of_lt_of_le ?_ (le_trans hω (hgf ω))).trans (h z)
      have h1 : ((a + b * z : ℝ≥0) : ℝ≥0∞) < ENNReal.ofReal t := by
        rw [← ENNReal.ofReal_coe_nnreal]
        exact (ENNReal.ofReal_lt_ofReal_iff (a.coe_nonneg.trans_lt hta)).2 (by exact_mod_cast hz)
      exact_mod_cast h1
    have hlim : Tendsto (fun z : ℝ ↦ S * ENNReal.ofReal (exp (-z))) (𝓝[<] ((t - a) / b))
        (𝓝 (S * ENNReal.ofReal (exp (-((t - a) / b))))) :=
      ENNReal.Tendsto.const_mul ((ENNReal.continuous_ofReal.comp (by fun_prop :
        Continuous fun z : ℝ ↦ exp (-z))).continuousAt.mono_left nhdsWithin_le_nhds)
        (Or.inr ENNReal.coe_ne_top)
    rw [neg_div]
    refine ge_of_tendsto hlim ?_
    filter_upwards [Ioo_mem_nhdsLT (div_pos (sub_pos.2 hta) hb0)] with z hz
    have h2 := (lt_div_iff₀ hb0).1 hz.2
    simpa [Real.coe_toNNReal _ hz.1.le] using hmono z.toNNReal (by
      rw [Real.coe_toNNReal _ hz.1.le]
      linarith)
  rw [hfg, lintegral_eq_lintegral_measure_ofReal_le μ hgm.aemeasurable,
    ← Ioc_union_Ioi_eq_Ioi a.coe_nonneg, lintegral_union measurableSet_Ioi Ioc_disjoint_Ioi_same]
  refine add_le_add ?_ ((setLIntegral_mono' measurableSet_Ioi htail).trans ?_)
  · calc _ ≤ ∫⁻ _ in Ioc (0 : ℝ) a, 1 :=
          lintegral_mono fun t ↦ (measure_mono (subset_univ _)).trans hμ
      _ = a := by simp
  have hb' : -(b : ℝ)⁻¹ < 0 := neg_neg_of_pos (inv_pos.2 hb0)
  have hexp (t : ℝ) : exp (-(t - a) / b) = exp (a / b) * exp (-(b : ℝ)⁻¹ * t) := by
    rw [← exp_add]
    ring_nf
  simp only [hexp]
  rw [lintegral_const_mul' _ _ ENNReal.coe_ne_top, ← ofReal_integral_eq_lintegral_ofReal
    ((integrableOn_exp_mul_Ioi hb' _).const_mul _) (.of_forall fun t ↦ by positivity),
    integral_const_mul, integral_exp_mul_Ioi hb']
  refine le_of_eq ?_
  have h1 : exp (a / b) * (-exp (-(b : ℝ)⁻¹ * a) / -(b : ℝ)⁻¹) = b := by
    rw [neg_div_neg_eq, div_inv_eq_mul, ← mul_assoc, ← exp_add]
    have h2 : (a : ℝ) / b + -(b : ℝ)⁻¹ * a = 0 := by ring
    rw [h2, exp_zero, one_mul]
  rw [h1, ENNReal.ofReal_coe_nnreal, mul_comm]

/-- **The mean from an exponential tail**, for the lower integral of a function with values in
`[0, ∞]`. No measurability is needed. -/
theorem lintegral_le_of_measure_lt_le_exp
    (hμ : μ univ ≤ 1) {f : Ω → ℝ≥0∞} {a b S : ℝ≥0}
    (h : ∀ z : ℝ≥0, μ {ω | a + b * z < f ω} ≤ S * ENNReal.ofReal (exp (-z))) :
    ∫⁻ ω, f ω ∂μ ≤ a + b * S := by
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  have hS : 0 < S + 1 := by positivity
  refine (lintegral_le_of_measure_lt_le_exp_of_pos hμ (a := a) (S := S)
    (b := b + ε / (S + 1)) (by positivity)
    fun z ↦ (measure_mono fun ω hω ↦ ?_).trans (h z)).trans ?_
  · rw [mem_ofPred_eq] at hω ⊢
    refine lt_of_le_of_lt ?_ hω
    gcongr
    exact le_self_add
  · have h1 : ε / (S + 1) * S ≤ ε := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hS]
      gcongr
      exact le_self_add
    have h2 : a + (b + ε / (S + 1)) * S ≤ a + b * S + ε := by
      rw [add_mul, ← add_assoc]
      gcongr
    exact_mod_cast h2

/-- **The mean from an exponential tail**, for the lower integral of the positive part. No
measurability is needed. -/
theorem lintegral_ofReal_le_of_measure_lt_le_exp [IsZeroOrProbabilityMeasure μ] {f : Ω → ℝ}
    {a b S : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hS : 0 ≤ S)
    (h : ∀ z, 0 ≤ z → μ {ω | a + b * z < f ω} ≤ ENNReal.ofReal (S * exp (-z))) :
    ∫⁻ ω, ENNReal.ofReal (f ω) ∂μ ≤ ENNReal.ofReal (a + b * S) := by
  lift a to ℝ≥0 using ha
  lift b to ℝ≥0 using hb
  lift S to ℝ≥0 using hS
  refine (lintegral_le_of_measure_lt_le_exp prob_le_one (a := a) (b := b) (S := S)
    fun z ↦ ?_).trans_eq ?_
  · have h1 := h z z.coe_nonneg
    rw [ENNReal.ofReal_mul S.coe_nonneg, ENNReal.ofReal_coe_nnreal] at h1
    refine (measure_mono fun ω hω ↦ ?_).trans h1
    have h2 : ((a + b * z : ℝ≥0) : ℝ≥0∞) < ENNReal.ofReal (f ω) := by exact_mod_cast hω
    rw [← ENNReal.ofReal_coe_nnreal] at h2
    exact_mod_cast (ENNReal.ofReal_lt_ofReal_iff'.1 h2).1
  · rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_coe_nnreal]
    rw [← ENNReal.ofReal_mul b.coe_nonneg, ← ENNReal.ofReal_add a.coe_nonneg (by positivity)]

/-- **The mean from an exponential tail**, for the Bochner integral of a nonnegative function. No
measurability is needed, because the integral of a nonmeasurable function is zero. -/
theorem integral_le_of_measure_lt_le_exp [IsZeroOrProbabilityMeasure μ] {f : Ω → ℝ} {a b S : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hS : 0 ≤ S) (hf : ∀ ω, 0 ≤ f ω)
    (h : ∀ z, 0 ≤ z → μ {ω | a + b * z < f ω} ≤ ENNReal.ofReal (S * exp (-z))) :
    ∫ ω, f ω ∂μ ≤ a + b * S := by
  have h0 : 0 ≤ a + b * S := by positivity
  by_cases hm : AEStronglyMeasurable f μ
  · rw [integral_eq_lintegral_of_nonneg_ae (.of_forall hf) hm]
    exact ENNReal.toReal_le_of_le_ofReal h0
      (lintegral_ofReal_le_of_measure_lt_le_exp ha hb hS h)
  · rwa [integral_non_aestronglyMeasurable hm]

end MeasureTheory
