/-
Copyright (c) 2026 Anh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anh Nguyen
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.LocallyConvex.SeparatingDual
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Probability.Distributions.Gaussian.Basic
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.IntegrationByParts.GaussianStein

/-!
# Gaussian integration by parts for primitives, and a Hardy inequality

Let `f x = f 0 + ∫ t in 0..x, g t` with `g` locally integrable, that is, `f` is locally absolutely
continuous with derivative `g`.

## Main results

* `MeasureTheory.integral_eq_zero_of_integrable_primitive`: if `f` and `g` are integrable then
  `∫ g = 0`.
* `MeasureTheory.mul_eq_add_intervalIntegral_of_primitive`: the product of a primitive and a `C¹`
  function is a primitive.
* `ProbabilityTheory.integral_id_smul_gaussianReal_of_primitive`,
  `ProbabilityTheory.integral_id_mul_gaussianReal_of_primitive`: Stein's identity `E [X f X] = v
  E [g X]` for `X ∼ N(0, v)` (Stein, 1981, Lemma 1), vector-valued and real.
* `ProbabilityTheory.lintegral_enorm_intervalIntegral_sq_gaussianReal_le`: the Hardy inequality
  `E ‖∫₀^X g‖² ≤ v E ‖g X‖²`.

## References

* C. M. Stein, *Estimation of the mean of a multivariate normal distribution*, Annals of Statistics
  9 (1981).
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace MeasureTheory

/-- The derivative of an integrable primitive with integrable derivative integrates to zero: the
primitive has limits at `± ∞`, which integrability forces to vanish. -/
theorem integral_eq_zero_of_integrable_primitive {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f g : ℝ → E} (hf : Integrable f) (hg : Integrable g)
    (h : ∀ x, f x = f 0 + ∫ t in 0..x, g t) : ∫ x, g x = 0 := by
  have htop : Tendsto f atTop (𝓝 (f 0 + ∫ x in Ioi 0, g x)) :=
    ((intervalIntegral_tendsto_integral_Ioi 0 hg.integrableOn tendsto_id).const_add
      (f 0)).congr fun b => (h b).symm
  have hbot : Tendsto f atBot (𝓝 (f 0 - ∫ x in Iic 0, g x)) := by
    refine ((intervalIntegral_tendsto_integral_Iic 0 hg.integrableOn tendsto_id).const_sub
      (f 0)).congr fun a => ?_
    rw [h a, id, intervalIntegral.integral_symm, sub_neg_eq_add]
  have h1 := (hf.integrableAtFilter atTop).eq_zero_of_tendsto
    (fun s hs => by
      obtain ⟨a, ha⟩ := mem_atTop_sets.1 hs
      exact measure_mono_top (show Ici a ⊆ s from ha) Real.volume_Ici) htop
  have h2 := (hf.integrableAtFilter atBot).eq_zero_of_tendsto
    (fun s hs => by
      obtain ⟨a, ha⟩ := mem_atBot_sets.1 hs
      exact measure_mono_top (show Iic a ⊆ s from ha) Real.volume_Iic) hbot
  rw [← intervalIntegral.integral_Iic_add_Ioi (b := 0) hg.integrableOn hg.integrableOn,
    ← sub_eq_zero.1 h2, eq_neg_of_add_eq_zero_right h1, add_neg_cancel]

/-- **Integration by parts for a primitive**: the product of a primitive of `g` and a `C¹` function
`u` is a primitive of `g u + f u'`. -/
theorem mul_eq_add_intervalIntegral_of_primitive {f g u u' : ℝ → ℝ} (hg : LocallyIntegrable g)
    (hf : ∀ x, f x = f 0 + ∫ t in 0..x, g t) (hu : ∀ x, HasDerivAt u (u' x) x)
    (hu' : Continuous u') (x : ℝ) :
    f x * u x = f 0 * u 0 + ∫ t in 0..x, (g t * u t + f t * u' t) := by
  have hgi : IntervalIntegrable g volume 0 x :=
    (hg.integrableOn_isCompact isCompact_uIcc).intervalIntegrable
  have hud : deriv u = u' := funext fun t => (hu t).deriv
  have huc : ContDiff ℝ 1 u :=
    contDiff_one_iff_deriv.2 ⟨fun t => (hu t).differentiableAt, hud ▸ hu'⟩
  obtain ⟨K, hK⟩ := huc.locallyLipschitz.locallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (isCompact_uIcc (a := (0 : ℝ)) (b := x))
  have hfac : AbsolutelyContinuousOnInterval f 0 x := by
    rw [funext hf]
    exact (LipschitzWith.const (f 0)).lipschitzOnWith.absolutelyContinuousOnInterval.fun_add
      (hgi.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc)
  have hfd : ∀ᵐ t, HasDerivAt f (g t) t := by
    filter_upwards [_root_.LocallyIntegrable.ae_hasDerivAt_integral hg] with t ht
    rw [funext hf]
    exact (ht 0).const_add _
  have h := hfac.integral_deriv_mul_eq_sub hK.absolutelyContinuousOnInterval
  rw [intervalIntegral.integral_congr_ae (g := fun t => g t * u t + f t * u' t)] at h
  · rw [h]
    ring
  filter_upwards [hfd] with t ht _
  rw [ht.deriv, hud]

end MeasureTheory

namespace ProbabilityTheory

/-- A function integrable against a nondegenerate Gaussian is locally integrable. -/
theorem locallyIntegrable_of_integrable_gaussianReal {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {g : ℝ → E} {m : ℝ} {v : ℝ≥0} (hv : v ≠ 0)
    (hg : Integrable g (gaussianReal m v)) : LocallyIntegrable g := by
  rw [TauCeti.Probability.integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul hv] at hg
  have hp : Continuous (gaussianPDFReal m v) := by
    rw [gaussianPDFReal_def]
    fun_prop
  have h := (hg.locallyIntegrable.locallyIntegrableOn univ).continuousOn_smul
    isOpen_univ.isLocallyClosed
    (hp.inv₀ fun x => (gaussianPDFReal_pos m v x hv).ne').continuousOn
  rw [locallyIntegrableOn_univ] at h
  refine h.congr (.of_forall fun x => ?_)
  exact inv_smul_smul₀ (gaussianPDFReal_pos m v x hv).ne' _

private lemma integral_id_mul_gaussianReal_of_primitive_real {f g : ℝ → ℝ} (hg :
LocallyIntegrable g)
    (hf : ∀ x, f x = f 0 + ∫ t in 0..x, g t) {v : ℝ≥0}
    (hxf : Integrable (fun x => x * f x) (gaussianReal 0 v))
    (hfi : Integrable f (gaussianReal 0 v)) (hgi : Integrable g (gaussianReal 0 v)) :
    ∫ x, x * f x ∂gaussianReal 0 v = v * ∫ x, g x ∂gaussianReal 0 v := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp [gaussianReal_zero_var, integral_dirac]
  set p := gaussianPDFReal 0 v with hp
  have hdens {h : ℝ → ℝ} : Integrable h (gaussianReal 0 v) ↔ Integrable (fun x => p x * h x) :=
    TauCeti.Probability.integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul hv
  have hpd (x : ℝ) : HasDerivAt p (-(x / v) * p x) x := by
    simpa only [sub_zero, neg_div] using TauCeti.Probability.hasDerivAt_gaussianPDFReal 0 v x
  have hpc : Continuous p := by
    rw [hp, gaussianPDFReal_def]
    fun_prop
  have hi1 := hdens.1 hgi
  have hi2 := (hdens.1 hxf).div_const (v : ℝ)
  have hF (x : ℝ) : f x * p x = f 0 * p 0 + ∫ t in 0..x, (g t * p t + f t * (-(t / v) * p t)) :=
    mul_eq_add_intervalIntegral_of_primitive hg hf hpd (by fun_prop) x
  have he : (fun t => g t * p t + f t * (-(t / v) * p t)) =
      fun t => p t * g t - p t * (t * f t) / v := by
    funext t
    ring
  rw [he] at hF
  have h := integral_eq_zero_of_integrable_primitive
    ((hdens.1 hfi).congr (.of_forall fun x => mul_comm _ _)) (hi1.sub hi2) hF
  simp only [Pi.sub_apply] at h
  rw [integral_sub hi1 hi2, integral_div, sub_eq_zero] at h
  simp only [integral_gaussianReal_eq_integral_smul hv, smul_eq_mul, ← hp]
  rw [h, mul_div_cancel₀ _ (NNReal.coe_ne_zero.2 hv)]

/-- **Stein's identity for locally absolutely continuous functions**, vector-valued. -/
theorem integral_id_smul_gaussianReal_of_primitive {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {f g : ℝ → E} (hg : LocallyIntegrable g)
    (hf : ∀ x, f x = f 0 + ∫ t in 0..x, g t) {v : ℝ≥0}
    (hxf : Integrable (fun x => x • f x) (gaussianReal 0 v))
    (hfi : Integrable f (gaussianReal 0 v)) (hgi : Integrable g (gaussianReal 0 v)) :
    ∫ x, x • f x ∂gaussianReal 0 v = (v : ℝ) • ∫ x, g x ∂gaussianReal 0 v := by
  refine SeparatingDual.eq_iff_forall_dual_eq (R := ℝ) |>.2 fun L => ?_
  have hLg : LocallyIntegrable fun x => L (g x) :=
    locallyIntegrable_iff.2 fun k hk => L.integrable_comp (hg.integrableOn_isCompact hk)
  have hLf (x : ℝ) : L (f x) = L (f 0) + ∫ t in 0..x, L (g t) := by
    rw [L.intervalIntegral_comp_comm
      (hg.integrableOn_isCompact isCompact_uIcc).intervalIntegrable, ← map_add, ← hf]
  have hxL : (fun x => x * L (f x)) = fun x => L (x • f x) := by
    funext x
    rw [map_smul, smul_eq_mul]
  have h := integral_id_mul_gaussianReal_of_primitive_real (v := v) (f := fun x => L (f x)) hLg hLf
    (hxL ▸ L.integrable_comp hxf) (L.integrable_comp hfi) (L.integrable_comp hgi)
  rw [hxL, L.integral_comp_comm hxf, L.integral_comp_comm hgi] at h
  rw [h, map_smul, smul_eq_mul]

/-- **Stein's identity for locally absolutely continuous functions** (Stein, 1981, Lemma 1). -/
theorem integral_id_mul_gaussianReal_of_primitive {f g : ℝ → ℝ} (hg : LocallyIntegrable g)
    (hf : ∀ x, f x = f 0 + ∫ t in 0..x, g t) {v : ℝ≥0}
    (hxf : Integrable (fun x => x * f x) (gaussianReal 0 v))
    (hfi : Integrable f (gaussianReal 0 v)) (hgi : Integrable g (gaussianReal 0 v)) :
    ∫ x, x * f x ∂gaussianReal 0 v = v * ∫ x, g x ∂gaussianReal 0 v :=
  integral_id_mul_gaussianReal_of_primitive_real hg hf hxf hfi hgi

/-- The first moment of a centred Gaussian over a tail is the variance times the density. -/
private lemma integral_Ioi_id_mul_gaussianPDFReal {v : ℝ≥0} (hv : v ≠ 0) (t : ℝ) :
    IntegrableOn (fun x => x * gaussianPDFReal 0 v x) (Ioi t) ∧
      ∫ x in Ioi t, x * gaussianPDFReal 0 v x = v * gaussianPDFReal 0 v t := by
  have hi : Integrable (fun x => x * gaussianPDFReal 0 v x) := by
    have h : Integrable (fun x : ℝ => x) (gaussianReal 0 v) :=
      (memLp_id_gaussianReal 1).integrable le_rfl
    rw [TauCeti.Probability.integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul hv] at h
    simpa only [smul_eq_mul, mul_comm] using h
  have hd (x : ℝ) : HasDerivAt (fun y => -(v * gaussianPDFReal 0 v y))
      (x * gaussianPDFReal 0 v x) x := by
    refine ((TauCeti.Probability.hasDerivAt_gaussianPDFReal 0 v x).const_mul
      (v : ℝ)).neg.congr_deriv ?_
    have : (v : ℝ) ≠ 0 := NNReal.coe_ne_zero.2 hv
    rw [sub_zero]
    field_simp
  have h0 : Tendsto (fun y => -(v * gaussianPDFReal 0 v y)) atTop (𝓝 0) :=
    tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi (a := t) (fun x _ => hd x) hi.integrableOn
      ((integrable_gaussianPDFReal 0 v).const_mul _).neg.integrableOn
  refine ⟨hi.integrableOn, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' (fun x _ => hd x) hi.integrableOn h0, zero_sub,
    neg_neg]

private lemma lintegral_enorm_gaussianReal_of_mem_uIoc {v : ℝ≥0} (hv : v ≠ 0) {t : ℝ}
    (ht : t ≠ 0) : ∫⁻ x in {x | t ∈ uIoc 0 x}, ‖x‖ₑ ∂gaussianReal 0 v =
      ENNReal.ofReal (v * gaussianPDFReal 0 v t) := by
  have key {s : ℝ} (hs : 0 < s) : ∫⁻ x in Ioi s, ‖x‖ₑ ∂gaussianReal 0 v =
      ENNReal.ofReal (v * gaussianPDFReal 0 v s) := by
    obtain ⟨hi, he⟩ := integral_Ioi_id_mul_gaussianPDFReal hv s
    have h0 : 0 ≤ᵐ[volume.restrict (Ioi s)] fun x => x * gaussianPDFReal 0 v x :=
      (ae_restrict_mem measurableSet_Ioi).mono fun x hx =>
        mul_nonneg (hs.trans hx).le (gaussianPDFReal_nonneg _ _ _)
    rw [← he, ofReal_integral_eq_lintegral_ofReal hi h0, gaussianReal_of_var_ne_zero _ hv,
      setLIntegral_withDensity_eq_setLIntegral_mul _ (measurable_gaussianPDF _ _) (by fun_prop)
        measurableSet_Ioi]
    refine setLIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
    simp only [Pi.mul_apply, gaussianPDF, Real.eNorm_eq_ofReal (hs.trans hx).le]
    rw [mul_comm x, ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)]
  have : NullSingletonClass (gaussianReal 0 v) := nullSingletonClass_gaussianReal hv
  rcases ht.lt_or_gt with ht | ht
  · have hs : {x | t ∈ uIoc 0 x} = Iio t := by
      ext x
      simp only [mem_ofPred_eq, mem_uIoc, mem_Iio]
      constructor
      · rintro (⟨h1, -⟩ | ⟨h1, -⟩) <;> linarith
      · exact fun h => .inr ⟨h, ht.le⟩
    have hsym : gaussianPDFReal 0 v (-t) = gaussianPDFReal 0 v t := by simp [gaussianPDFReal]
    have hmap : (gaussianReal 0 v).map Neg.neg = gaussianReal 0 v := by
      rw [gaussianReal_map_neg, neg_zero]
    rw [hs, ← hsym, ← key (neg_pos.2 ht)]
    conv_lhs => rw [← hmap]
    rw [setLIntegral_map measurableSet_Iio (by fun_prop) measurable_neg]
    simp [neg_preimage, neg_Iio]
  · have hs : {x | t ∈ uIoc 0 x} = Ici t := by
      ext x
      simp only [mem_ofPred_eq, mem_uIoc, mem_Ici]
      constructor
      · rintro (⟨-, h2⟩ | ⟨-, h2⟩) <;> linarith
      · exact fun h => .inl ⟨ht, h⟩
    rw [hs, ← key ht, setLIntegral_congr Ioi_ae_eq_Ici]

private lemma sq_setLIntegral_le_measure_mul {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {h : α → ℝ≥0∞} (hh : AEMeasurable h μ) (s : Set α) :
    (∫⁻ x in s, h x ∂μ) ^ 2 ≤ μ s * ∫⁻ x in s, h x ^ 2 ∂μ := by
  have H := ENNReal.lintegral_mul_le_Lp_mul_Lq (μ.restrict s) Real.HolderConjugate.two_two
    (f := fun _ => 1) (g := h) aemeasurable_const hh.restrict
  simp only [Pi.mul_apply, one_mul, ENNReal.rpow_two, one_pow, lintegral_one,
    Measure.restrict_apply_univ] at H
  have e (x : ℝ≥0∞) : (x ^ (1 / 2 : ℝ)) ^ 2 = x := by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  refine (pow_le_pow_left H 2).trans_eq ?_
  rw [mul_pow, e, e]

/-- Tonelli over the region between `0` and `x`. -/
private lemma lintegral_mul_setLIntegral_uIoc_zero (μ : Measure ℝ) [SFinite μ] {w k : ℝ → ℝ≥0∞}
    (hw : Measurable w) (hk : Measurable k) :
    ∫⁻ x, w x * (∫⁻ t in uIoc 0 x, k t) ∂μ =
      ∫⁻ t, k t * ∫⁻ x in {x | t ∈ uIoc 0 x}, w x ∂μ := by
  have hS : MeasurableSet {p : ℝ × ℝ | p.2 ∈ uIoc 0 p.1} := by
    simp only [uIoc, mem_Ioc]
    exact (measurableSet_lt (by fun_prop) measurable_snd).inter
      (measurableSet_le measurable_snd (by fun_prop))
  set F := {p : ℝ × ℝ | p.2 ∈ uIoc 0 p.1}.indicator (fun p => w p.1 * k p.2) with hFdef
  have hF : Measurable F := ((hw.comp measurable_fst).mul (hk.comp measurable_snd)).indicator hS
  have hx (x : ℝ) : w x * (∫⁻ t in uIoc 0 x, k t) = ∫⁻ t, F (x, t) := by
    rw [← lintegral_const_mul _ hk, ← lintegral_indicator measurableSet_uIoc]
    rfl
  have ht (t : ℝ) : k t * ∫⁻ x in {x | t ∈ uIoc 0 x}, w x ∂μ = ∫⁻ x, F (x, t) ∂μ := by
    have hs : MeasurableSet {x : ℝ | t ∈ uIoc 0 x} := measurable_prodMk_right hS
    rw [← lintegral_const_mul _ hw, ← lintegral_indicator hs]
    refine lintegral_congr fun x => ?_
    by_cases hxt : t ∈ uIoc 0 x <;> simp [hFdef, hxt, mul_comm]
  simp_rw [hx, ht]
  exact lintegral_lintegral_swap hF.aemeasurable

/-- **A Hardy inequality for the Gaussian measure**: `E ‖∫₀^X g‖² ≤ v E ‖g X‖²` for
`X ∼ N(0, v)`. -/
theorem lintegral_enorm_intervalIntegral_sq_gaussianReal_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {g : ℝ → E} (hg : AEStronglyMeasurable g) (v : ℝ≥0) :
    ∫⁻ x, ‖∫ t in 0..x, g t‖ₑ ^ 2 ∂gaussianReal 0 v ≤
      v * ∫⁻ t, ‖g t‖ₑ ^ 2 ∂gaussianReal 0 v := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp [gaussianReal_zero_var]
  obtain ⟨h, hm, he⟩ : ∃ h : ℝ → ℝ≥0∞, Measurable h ∧ (fun t => ‖g t‖ₑ) =ᵐ[volume] h :=
    ⟨_, hg.eNorm.measurable_mk, hg.eNorm.ae_eq_mk⟩
  have hpt (x : ℝ) : ‖∫ t in 0..x, g t‖ₑ ^ 2 ≤ ‖x‖ₑ * ∫⁻ t in uIoc 0 x, h t ^ 2 := by
    have h1 : ‖∫ t in 0..x, g t‖ₑ ≤ ∫⁻ t in uIoc 0 x, h t := by
      rw [← ofReal_norm, intervalIntegral.norm_intervalIntegral_eq, ofReal_norm,
        ← lintegral_congr_ae (ae_restrict_of_ae he)]
      exact eNorm_integral_le_lintegral_eNorm _
    refine (pow_le_pow_left h1 2).trans ?_
    refine (sq_setLIntegral_le_measure_mul hm.aemeasurable _).trans_eq ?_
    rw [Real.volume_uIoc, sub_zero, Real.eNorm_eq_ofReal_abs]
  have hswap := lintegral_mul_setLIntegral_uIoc_zero (gaussianReal 0 v)
    (w := fun x => ‖x‖ₑ) (k := fun t => h t ^ 2) measurable_eNorm (hm.pow_const 2)
  refine (lintegral_mono hpt).trans_eq (hswap.trans ?_)
  have hae : ∀ᵐ t : ℝ, t ≠ 0 := Measure.ae_ne volume 0
  have hd : ∫⁻ t, ‖g t‖ₑ ^ 2 ∂gaussianReal 0 v =
      ∫⁻ t, gaussianPDF 0 v t * h t ^ 2 := by
    have hh : (fun t => ‖g t‖ₑ ^ 2) =ᵐ[gaussianReal 0 v] fun t => h t ^ 2 := by
      filter_upwards [(gaussianReal_absolutelyContinuous 0 hv).ae_le he] with t ht
      rw [ht]
    rw [lintegral_congr_ae hh, gaussianReal_of_var_ne_zero _ hv,
      lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF _ _) (hm.pow_const 2)]
    rfl
  rw [hd, ← lintegral_const_mul _
    (by fun_prop : Measurable fun t => gaussianPDF 0 v t * h t ^ 2)]
  refine lintegral_congr_ae (hae.mono fun t ht => ?_)
  simp only [lintegral_enorm_gaussianReal_of_mem_uIoc hv ht]
  rw [ENNReal.ofReal_mul v.coe_nonneg, ENNReal.ofReal_coe_nnreal, gaussianPDF]
  ring

/-- The primitive of a square integrable function is square integrable for a centred Gaussian. -/
theorem memLp_two_add_intervalIntegral_gaussianReal {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {g : ℝ → E} {v : ℝ≥0} (hv : v ≠ 0)
    (hg : MemLp g 2 (gaussianReal 0 v)) (c : E) :
    MemLp (fun x => c + ∫ t in 0..x, g t) 2 (gaussianReal 0 v) := by
  have hl := locallyIntegrable_of_integrable_gaussianReal hv (hg.integrable one_le_two)
  have hc : Continuous fun x => ∫ t in 0..x, g t :=
    intervalIntegral.continuous_primitive
      (fun a b => (hl.integrableOn_isCompact isCompact_uIcc).intervalIntegrable) 0
  refine (memLp_const c).add ((memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable).2
    ⟨(hc.norm.pow 2).aestronglyMeasurable, ?_⟩)
  have h := lintegral_enorm_intervalIntegral_sq_gaussianReal_le hl.aestronglyMeasurable v
  have hg2 := ((memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).1 hg).hasFiniteIntegral
  simp only [hasFiniteIntegral_iff_eNorm, eNorm_pow, eNorm_norm] at hg2 ⊢
  exact h.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hg2)

end ProbabilityTheory
