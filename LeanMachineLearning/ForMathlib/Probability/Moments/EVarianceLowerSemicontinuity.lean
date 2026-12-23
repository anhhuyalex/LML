/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Probability.Moments.Variance
public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.SqSub
public import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.WithDensity

/-!
# Extended variance under almost everywhere convergence

The extended variance is half the integral of the squared difference of two independent copies.
Fatou's lemma for that integral gives lower semicontinuity without assuming convergence of means.
The same identity shows that a function `f` with `|f x - f y| ≤ K |h x - h y|` has variance at
most `K² Var h` (`evariance_le_mul_evariance_of_abs_sub_le`).
-/

@[expose] public section

open MeasureTheory Filter
open scoped Topology ENNReal NNReal

namespace ProbabilityTheory

/-- Twice the variance of a square-integrable random variable equals the integral of the
squared difference of two independent copies. -/
theorem integral_prod_sq_sub_eq_two_mul_variance
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {g : Ω → ℝ} (hg : MemLp g 2 μ) :
    (∫ z : Ω × Ω, (g z.1 - g z.2) ^ 2 ∂μ.prod μ) = 2 * Var[g; μ] := by
  have hd : MemLp (fun z : Ω × Ω => g z.1 - g z.2) 2 (μ.prod μ) :=
    (hg.comp_fst μ).sub (hg.comp_snd μ)
  have hmean : (∫ z : Ω × Ω, g z.1 - g z.2 ∂μ.prod μ) = 0 := by
    have hi := hg.integrable one_le_two
    rw [integral_sub (hi.comp_fst μ) (hi.comp_snd μ), integral_fun_fst g, integral_fun_snd g,
      sub_self]
  have hv := variance_add_prod hg hg.neg
  simp only [Pi.neg_apply, ← sub_eq_add_neg, variance_neg, ← two_mul] at hv
  rw [variance_eq_sub hd, hmean, zero_pow (by decide : (2 : ℕ) ≠ 0), sub_zero] at hv
  simpa only [Pi.pow_apply] using hv


/-- Twice the extended variance equals the integral of the squared difference of independent
copies. This includes the case of a random variable with infinite second moment. -/
theorem lintegral_prod_sq_sub_eq_two_mul_evariance
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {g : Ω → ℝ} (hg : AEMeasurable g μ) :
    (∫⁻ z : Ω × Ω, ENNReal.ofReal ((g z.1 - g z.2) ^ 2) ∂μ.prod μ) = 2 * evariance g μ := by
  have hm : AEMeasurable (fun z : Ω × Ω => (g z.1 - g z.2) ^ 2) (μ.prod μ) :=
    (hg.comp_fst.sub hg.comp_snd).pow_const 2
  by_cases h : MemLp g 2 μ
  · have hd : MemLp (fun z : Ω × Ω => g z.1 - g z.2) 2 (μ.prod μ) :=
      (h.comp_fst μ).sub (h.comp_snd μ)
    rw [← ofReal_integral_eq_lintegral_ofReal hd.integrable_sq (ae_of_all _ fun _ => sq_nonneg _),
      integral_prod_sq_sub_eq_two_mul_variance h,
      ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), h.ofReal_variance_eq]
    norm_num
  · rw [evariance_eq_top hg.aestronglyMeasurable h, ENNReal.mul_top (by norm_num : (2 : ℝ≥0∞) ≠ 0)]
    by_contra! hfin
    have hi := (lintegral_ofReal_ne_top_iff_integrable hm.aestronglyMeasurable
      (ae_of_all _ fun _ => sq_nonneg _)).mp hfin
    obtain ⟨y, hy⟩ := hi.prod_left_ae.exists
    have hj := integrable_norm_sub_pow_of_integrable_norm_sub_pow hg.aestronglyMeasurable
      (m := 2) (c := g y) (by simpa only [Real.norm_eq_abs, sq_abs] using hy) 0
    exact h ((memLp_two_iff_integrable_sq hg.aestronglyMeasurable).mpr (by
      simpa only [sub_zero, Real.norm_eq_abs, sq_abs] using hj))

/-- **A Lipschitz function of a random variable has a smaller variance:** if
`|f x - f y| ≤ K |h x - h y|` for all `x, y`, then `Var f ≤ K² Var h`. The variances may be
infinite. -/
theorem evariance_le_mul_evariance_of_abs_sub_le
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {f h : Ω → ℝ}
    (hf : AEMeasurable f μ) (hh : AEMeasurable h μ) {K : ℝ≥0}
    (hK : ∀ x y, |f x - f y| ≤ K * |h x - h y|) :
    evariance f μ ≤ (K : ℝ≥0∞) ^ 2 * evariance h μ := by
  have h2 : (2 : ℝ≥0∞) * evariance f μ ≤ 2 * ((K : ℝ≥0∞) ^ 2 * evariance h μ) := by
    rw [← lintegral_prod_sq_sub_eq_two_mul_evariance hf, mul_left_comm,
      ← lintegral_prod_sq_sub_eq_two_mul_evariance hh, ← lintegral_const_mul' _ _ (by simp)]
    refine lintegral_mono fun z => ?_
    calc ENNReal.ofReal ((f z.1 - f z.2) ^ 2)
        ≤ ENNReal.ofReal ((K : ℝ) ^ 2 * (h z.1 - h z.2) ^ 2) := by
          refine ENNReal.ofReal_le_ofReal ?_
          rw [← sq_abs, ← sq_abs (h z.1 - h z.2), ← mul_pow]
          exact pow_le_pow_left₀ (abs_nonneg _) (hK z.1 z.2) 2
      _ = (K : ℝ≥0∞) ^ 2 * ENNReal.ofReal ((h z.1 - h z.2) ^ 2) := by
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow K.coe_nonneg,
            ENNReal.ofReal_coe_nnreal]
  exact (ENNReal.mul_le_mul_iff_right two_ne_zero ENNReal.ofNat_ne_top).1 h2

/-- Extended variance is lower semicontinuous under almost everywhere convergence. -/
theorem evariance_le_liminf_of_ae_tendsto
    {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {l : Filter ι} [l.NeBot] [l.IsCountablyGenerated] {X : Ω → ℝ} {Y : ι → Ω → ℝ}
    (hm : ∀ i, AEMeasurable (Y i) μ)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun i => Y i x) l (𝓝 (X x))) :
    evariance X μ ≤ liminf (fun i => evariance (Y i) μ) l := by
  have hX := aemeasurable_of_tendsto_metrizable_ae l hm hlim
  let F (i : ι) (z : Ω × Ω) := ENNReal.ofReal ((Y i z.1 - Y i z.2) ^ 2)
  let f (z : Ω × Ω) := ENNReal.ofReal ((X z.1 - X z.2) ^ 2)
  have hF (i : ι) : AEMeasurable (F i) (μ.prod μ) :=
    ((hm i).comp_fst.sub (hm i).comp_snd).pow_const 2 |>.ennreal_ofReal
  have hf : ∀ᵐ z ∂μ.prod μ, Tendsto (fun i => F i z) l (𝓝 (f z)) := by
    have h₁ := (Measure.quasiMeasurePreserving_fst (μ := μ) (ν := μ)).ae hlim
    have h₂ := (Measure.quasiMeasurePreserving_snd (μ := μ) (ν := μ)).ae hlim
    filter_upwards [h₁, h₂] with z hz₁ hz₂
    exact ENNReal.tendsto_ofReal ((hz₁.sub hz₂).pow 2)
  have h := calc
    (∫⁻ z, f z ∂μ.prod μ) = ∫⁻ z, liminf (fun i => F i z) l ∂μ.prod μ :=
      lintegral_congr_ae (hf.mono fun _ hz => hz.liminf_eq.symm)
    _ ≤ liminf (fun i => ∫⁻ z, F i z ∂μ.prod μ) l := lintegral_liminf_le' hF
  dsimp only [F, f] at h
  simp_rw [lintegral_prod_sq_sub_eq_two_mul_evariance hX,
    fun i => lintegral_prod_sq_sub_eq_two_mul_evariance (hm i)] at h
  -- Multiplication by a positive finite scalar commutes with the lower limit.
  exact (ENNReal.mul_le_mul_iff_right (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num)).mp
    (h.trans_eq (by rw [ENNReal.liminf_const_mul_of_ne_top (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)]))

/-- **A variance bound passes to an almost everywhere limit.** If `X i → Y` almost everywhere along
a countably generated filter and eventually `X i ∈ L²` with `Var (X i) ≤ V`, then `Y ∈ L²` and
`Var Y ≤ V`. -/
theorem memLp_two_and_variance_le_of_ae_tendsto {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {l : Filter ι} [l.NeBot] [l.IsCountablyGenerated] {X : ι → Ω → ℝ}
    {Y : Ω → ℝ} {V : ℝ} (hX : ∀ᶠ i in l, MemLp (X i) 2 μ ∧ Var[X i; μ] ≤ V)
    (hlim : ∀ᵐ ω ∂μ, Tendsto (fun i => X i ω) l (𝓝 (Y ω))) : MemLp Y 2 μ ∧ Var[Y; μ] ≤ V := by
  obtain ⟨x, hx, hx'⟩ := exists_seq_forall_of_frequently hX.frequently
  have hV : 0 ≤ V := (variance_nonneg _ _).trans (hx' 0).2
  have hlim' : ∀ᵐ ω ∂μ, Tendsto (fun n => X (x n) ω) atTop (𝓝 (Y ω)) :=
    hlim.mono fun ω hω => hω.comp hx
  have hev : evariance Y μ ≤ ENNReal.ofReal V := by
    refine (evariance_le_liminf_of_ae_tendsto (fun n => (hx' n).1.aemeasurable) hlim').trans
      (liminf_le_of_frequently_le' (Frequently.of_forall fun n => ?_))
    rw [← (hx' n).1.ofReal_variance_eq]
    exact ENNReal.ofReal_le_ofReal (hx' n).2
  exact ⟨(evariance_lt_top_iff_memLp (aestronglyMeasurable_of_tendsto_ae atTop
    (fun n => (hx' n).1.aestronglyMeasurable) hlim')).1 (hev.trans_lt ENNReal.ofReal_lt_top),
    ENNReal.toReal_le_of_le_ofReal hV hev⟩
/-- A double-integral bound gives a bound on the extended variance of a density. Let
`μ = ν.withDensity (c⁻¹ Q)` be a probability measure. If
`∫∫ (f x - f y)² Q x Q y dν dν ≤ 2 c ∫ G Q dν`, then `eVar[f; μ] ≤ ∫ G dμ`. -/
theorem evariance_withDensity_le_lintegral_of_lintegral_lintegral_le
    {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [SFinite ν] {Q : Ω → ℝ≥0∞} {c : ℝ≥0∞}
    (hQ : AEMeasurable Q ν)
    (hc0 : c ≠ 0) (hc : c ≠ ⊤) {f : Ω → ℝ} {G : Ω → ℝ≥0∞}
    [IsProbabilityMeasure (ν.withDensity fun x => c⁻¹ * Q x)]
    (hf : AEMeasurable f ν) (hG : AEMeasurable G ν)
    (h : ∫⁻ x, ∫⁻ y, ENNReal.ofReal ((f x - f y) ^ 2) * (Q x * Q y) ∂ν ∂ν ≤
      2 * c * ∫⁻ t, G t * Q t ∂ν) :
    evariance f (ν.withDensity fun x => c⁻¹ * Q x) ≤
      ∫⁻ t, G t ∂ν.withDensity fun x => c⁻¹ * Q x := by
  set ρ : Ω → ℝ≥0∞ := fun x => c⁻¹ * Q x with hρ
  have hρm : AEMeasurable ρ ν := hQ.const_mul _
  set μ := ν.withDensity ρ with hμdef
  have hac : μ ≪ ν := withDensity_absolutelyContinuous ν ρ
  have hfμ : AEMeasurable f μ := hf.mono_ac hac
  have h2 := lintegral_prod_sq_sub_eq_two_mul_evariance hfμ
  have hmeas : AEMeasurable (fun z : Ω × Ω => ENNReal.ofReal ((f z.1 - f z.2) ^ 2)) (μ.prod μ) :=
    ((hfμ.comp_fst.sub hfμ.comp_snd).pow_const 2).ennreal_ofReal
  rw [lintegral_prod _ hmeas] at h2
  have hD : ∀ x, AEMeasurable (fun y => ENNReal.ofReal ((f x - f y) ^ 2)) ν := fun x =>
    ((aemeasurable_const.sub hf).pow_const 2).ennreal_ofReal
  have hin : ∀ x, ∫⁻ y, ENNReal.ofReal ((f x - f y) ^ 2) ∂μ =
      c⁻¹ * ∫⁻ y, ENNReal.ofReal ((f x - f y) ^ 2) * Q y ∂ν := fun x => by
    rw [hμdef, lintegral_withDensity_eq_lintegral_mul₀ hρm (hD x),
      show ∫⁻ a, (ρ * fun y => ENNReal.ofReal ((f x - f y) ^ 2)) a ∂ν =
        ∫⁻ a, c⁻¹ * (ENNReal.ofReal ((f x - f a) ^ 2) * Q a) ∂ν from
        lintegral_congr fun y => by simp only [Pi.mul_apply, hρ]; ring]
    exact lintegral_const_mul'' _
      (show AEMeasurable (fun y => ENNReal.ofReal ((f x - f y) ^ 2) * Q y) ν from (hD x).mul hQ)
  dsimp only at h2
  simp_rw [hin] at h2
  have hjoint : AEMeasurable (fun z : Ω × Ω => ENNReal.ofReal ((f z.1 - f z.2) ^ 2) *
      (Q z.1 * Q z.2)) (ν.prod ν) :=
    (((hf.comp_fst.sub hf.comp_snd).pow_const 2).ennreal_ofReal).mul (hQ.comp_fst.mul hQ.comp_snd)
  have hJm : AEMeasurable (fun x => ∫⁻ y, ENNReal.ofReal ((f x - f y) ^ 2) * Q y ∂ν) ν := by
    have : AEMeasurable (fun z : Ω × Ω => ENNReal.ofReal ((f z.1 - f z.2) ^ 2) * Q z.2)
        (ν.prod ν) := (((hf.comp_fst.sub hf.comp_snd).pow_const 2).ennreal_ofReal).mul hQ.comp_snd
    exact this.lintegral_prod_right'
  have hout : ∫⁻ x, c⁻¹ * ∫⁻ y, ENNReal.ofReal ((f x - f y) ^ 2) * Q y ∂ν ∂μ =
      c⁻¹ * c⁻¹ * ∫⁻ x, ∫⁻ y, ENNReal.ofReal ((f x - f y) ^ 2) * (Q x * Q y) ∂ν ∂ν := by
    rw [hμdef, lintegral_withDensity_eq_lintegral_mul₀ hρm (hJm.const_mul _),
      ← lintegral_const_mul'' _ hjoint.lintegral_prod_right']
    refine lintegral_congr fun x => ?_
    simp only [Pi.mul_apply, hρ]
    have e2 : ∫⁻ y, ENNReal.ofReal ((f x - f y) ^ 2) * (Q x * Q y) ∂ν =
        Q x * ∫⁻ y, ENNReal.ofReal ((f x - f y) ^ 2) * Q y ∂ν := by
      rw [← lintegral_const_mul'' _ (show AEMeasurable
        (fun y => ENNReal.ofReal ((f x - f y) ^ 2) * Q y) ν from (hD x).mul hQ)]
      exact lintegral_congr fun y => by ring
    rw [e2]
    ring
  have hG' : ∫⁻ t, G t ∂μ = c⁻¹ * ∫⁻ t, G t * Q t ∂ν :=
    lintegral_withDensity_const_mul hQ hG
  rw [hout] at h2
  have hcc : c⁻¹ * c = 1 := ENNReal.inv_mul_cancel hc0 hc
  rw [hG']
  have h3 : 2 * eVar[f; μ] ≤ 2 * (c⁻¹ * ∫⁻ t, G t * Q t ∂ν) := by
    rw [← h2]
    calc c⁻¹ * c⁻¹ * ∫⁻ x, ∫⁻ y, ENNReal.ofReal ((f x - f y) ^ 2) * (Q x * Q y) ∂ν ∂ν
        ≤ c⁻¹ * c⁻¹ * (2 * c * ∫⁻ t, G t * Q t ∂ν) := by gcongr
      _ = 2 * (c⁻¹ * ∫⁻ t, G t * Q t ∂ν) * (c⁻¹ * c) := by ring
      _ = _ := by rw [hcc, mul_one]
  exact (ENNReal.mul_le_mul_iff_right (by norm_num) (by norm_num)).1 h3

end ProbabilityTheory
