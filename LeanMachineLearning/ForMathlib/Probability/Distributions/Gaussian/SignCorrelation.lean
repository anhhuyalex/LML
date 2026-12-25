/-
Copyright (c) 2026 Anh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anh Nguyen
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.StandardPair
public import Mathlib.Basic.Real.Sign
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
public import TauCeti.Probability.Distributions.Gaussian.Bivariate.Basic
public import TauCeti.Probability.Distributions.Gaussian.Cdf
public import TauCeti.Probability.Distributions.Gaussian.IsGaussianProcess
public import TauCeti.MeasureTheory.Function.Sign

/-!
# Correlations of signs and error functions of jointly Gaussian variables

For a centred jointly Gaussian pair `(X, Y)`:

* `E [sign X sign Y] = (2 / π) arcsin (cov (X, Y) / √(Var X Var Y))` (the Grothendieck or
  Van Vleck arcsine law, from Sheppard's quadrant formula);
* `E [erf X erf Y] = (2 / π) arcsin (2 cov (X, Y) / √((1 + 2 Var X) (1 + 2 Var Y)))`, the kernel of
  an infinitely wide network with error function activation (C. K. I. Williams, *Computation with
  infinite neural networks*, Neural Computation 10, 1998).

The second follows from the first: `erf x` is the average of `sign (√2 x - Z)` over a standard
Gaussian `Z`.

## Main results

* `ProbabilityTheory.integral_sign_mul_sign_of_hasGaussianLaw`
* `ProbabilityTheory.integral_erf_mul_erf_of_hasGaussianLaw`
* `ProbabilityTheory.tendsto_ofReal_gaussianKernel_leftDerivative_sign`: the left derivative at `1`
  of the kernel of `sign` is infinite.
* `ProbabilityTheory.integral_sq_deriv_erf_gaussianReal`: `E [erf' Z ^ 2] = 4 / (√5 π)`.
-/

public section

open MeasureTheory Real Set
open scoped NNReal Topology

namespace ProbabilityTheory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {X Y : Ω → ℝ}

private lemma abs_realSign_le (x : ℝ) : |Real.sign x| ≤ 1 := by
  obtain h | h | h := Real.sign_apply_eq x <;> simp [h]

/-- Sheppard's mixed quadrant formula for a jointly Gaussian pair with unit variances. -/
private lemma measureReal_neg_pos_of_hasGaussianLaw {ρ : ℝ} (hρ : |ρ| ≤ 1) {Z : Fin 2 → Ω → ℝ}
    (hZ : IsGaussianProcess Z P) (h0 : ∀ i, P[Z i] = 0) (h1 : ∀ i, Var[Z i; P] = 1)
    (h01 : cov[Z 0, Z 1; P] = ρ) :
    P.real {ω | Z 0 ω < 0 ∧ 0 < Z 1 ω} = 1 / 4 - arcsin ρ / (2 * π) := by
  have hlaw := hZ.map_toLp_eq_multivariateGaussian (id : Fin 2 → Fin 2)
  have hcov : (Matrix.of fun i j : Fin 2 => cov[Z (id i), Z (id j); P])
      = TauCeti.Probability.corrMatrix2 ρ := by
    have hv : ∀ i, cov[Z i, Z i; P] = 1 := fun i => by
      rw [covariance_self (hZ.aemeasurable i), h1]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [hv, h01, covariance_comm (Z 1)]
  have hmean : (WithLp.toLp 2 fun i : Fin 2 => P[Z (id i)]) = 0 := by
    ext i; simp [h0]
  rw [hcov, hmean] at hlaw
  rw [← TauCeti.Probability.measureReal_neg_pos_quadrant_multivariateGaussian hρ, ← hlaw,
    map_measureReal_apply_of_aemeasurable]
  · rfl
  · exact (WithLp.measurable_toLp 2 _).comp_aemeasurable
      (AEMeasurable.of_eval fun i => hZ.aemeasurable _)
  · have hm : ∀ i : Fin 2, Measurable fun x : EuclideanSpace ℝ (Fin 2) => x i := fun i =>
      (measurable_pi_apply i).comp (WithLp.measurable_ofLp 2 _)
    exact (measurableSet_lt (hm 0) measurable_const).inter
      (measurableSet_lt measurable_const (hm 1))

/-- The arcsine law for a standardised pair. -/
private lemma integral_sign_mul_sign_of_unit {ρ : ℝ} (hρ : |ρ| ≤ 1)
    (h : HasGaussianLaw (fun ω => (X ω, Y ω)) P) (hX0 : P[X] = 0) (hY0 : P[Y] = 0)
    (hX : Var[X; P] = 1) (hY : Var[Y; P] = 1) (hc : cov[X, Y; P] = ρ) :
    ∫ ω, Real.sign (X ω) * Real.sign (Y ω) ∂P = 2 / π * arcsin ρ := by
  have := h.isProbabilityMeasure
  have hXm : AEMeasurable X P := h.fst.aemeasurable
  have hYm : AEMeasurable Y P := h.snd.aemeasurable
  have hgp : ∀ (L : Fin 2 → ℝ × ℝ →L[ℝ] ℝ), IsGaussianProcess (fun i ω => L i (X ω, Y ω)) P :=
    fun L => ⟨fun I => h.map_fun (ContinuousLinearMap.pi fun i : I => L i)⟩
  have hq1 := measureReal_neg_pos_of_hasGaussianLaw hρ
    (hgp ![ContinuousLinearMap.fst ℝ ℝ ℝ, ContinuousLinearMap.snd ℝ ℝ ℝ])
    (by simp [Fin.forall_fin_two, hX0, hY0]) (by simp [Fin.forall_fin_two, hX, hY])
    (by simpa using hc)
  have hq2 := measureReal_neg_pos_of_hasGaussianLaw hρ
    (hgp ![ContinuousLinearMap.snd ℝ ℝ ℝ, ContinuousLinearMap.fst ℝ ℝ ℝ])
    (by simp [Fin.forall_fin_two, hX0, hY0]) (by simp [Fin.forall_fin_two, hX, hY])
    (by simpa [covariance_comm Y] using hc)
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd'] at hq1 hq2
  have hne : ∀ {W : Ω → ℝ}, HasGaussianLaw W P → P[W] = 0 → Var[W; P] = 1 → ∀ᵐ ω ∂P, W ω ≠ 0 := by
    intro W hW h0 h1
    have := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
    refine ae_of_ae_map hW.aemeasurable (p := fun x => x ≠ 0) ?_
    rw [hW.map_eq_gaussianReal, h0, h1, Real.toNNReal_one]
    exact Measure.ae_ne _ 0
  have hm : ∀ {U V : Ω → ℝ}, AEMeasurable U P → AEMeasurable V P →
      NullMeasurableSet {ω | U ω < 0 ∧ 0 < V ω} P := fun hU hV =>
    (nullMeasurableSet_lt hU aemeasurable_const).inter (nullMeasurableSet_lt aemeasurable_const hV)
  have hae : (fun ω => Real.sign (X ω) * Real.sign (Y ω)) =ᵐ[P] fun ω =>
      1 - 2 * {ω | X ω < 0 ∧ 0 < Y ω}.indicator 1 ω
        - 2 * {ω | Y ω < 0 ∧ 0 < X ω}.indicator 1 ω := by
    filter_upwards [hne h.fst hX0 hX, hne h.snd hY0 hY] with ω h1 h2
    rcases h1.lt_or_gt with h1 | h1 <;> rcases h2.lt_or_gt with h2 | h2 <;>
      simp [Real.sign_of_neg, Real.sign_of_pos, h1, h2, h1.not_gt, h2.not_gt] <;> norm_num
  have hi : ∀ {s : Set Ω}, NullMeasurableSet s P → Integrable (s.indicator (1 : Ω → ℝ)) P :=
    fun hs => (integrable_const (1 : ℝ)).indicator₀ hs
  have h1 := (hi (hm hXm hYm)).const_mul 2
  have h2 := (hi (hm hYm hXm)).const_mul 2
  rw [integral_congr_ae hae,
    integral_sub (by exact (integrable_const _).sub h1) h2, integral_sub (integrable_const _) h1,
    integral_const_mul, integral_const_mul, integral_indicator₀ (hm hXm hYm),
    integral_indicator₀ (hm hYm hXm)]
  simp only [Pi.one_apply, smul_eq_mul, mul_one, integral_const,
    measureReal_restrict_apply_univ, probReal_univ, hq1, hq2]
  ring

/-- **The arcsine law** for the signs of a centred jointly Gaussian pair. -/
theorem integral_sign_mul_sign_of_hasGaussianLaw (h : HasGaussianLaw (fun ω => (X ω, Y ω)) P)
    (hX0 : P[X] = 0) (hY0 : P[Y] = 0) (hX : 0 < Var[X; P]) (hY : 0 < Var[Y; P]) :
    ∫ ω, Real.sign (X ω) * Real.sign (Y ω) ∂P
      = 2 / π * arcsin (cov[X, Y; P] / (√(Var[X; P]) * √(Var[Y; P]))) := by
  have := h.isProbabilityMeasure
  obtain ⟨a, ha⟩ : ∃ a, a = (√(Var[X; P]))⁻¹ := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = (√(Var[Y; P]))⁻¹ := ⟨_, rfl⟩
  have ha0 : 0 < a := ha ▸ inv_pos.2 (Real.sqrt_pos.2 hX)
  have hb0 : 0 < b := hb ▸ inv_pos.2 (Real.sqrt_pos.2 hY)
  have h' : HasGaussianLaw (fun ω => (a * X ω, b * Y ω)) P :=
    h.map_fun ((a • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (b • ContinuousLinearMap.snd ℝ ℝ ℝ))
  have hva : Var[fun ω => a * X ω; P] = 1 := by
    rw [variance_const_mul, ha, inv_pow, Real.sq_sqrt hX.le, inv_mul_cancel₀ hX.ne']
  have hvb : Var[fun ω => b * Y ω; P] = 1 := by
    rw [variance_const_mul, hb, inv_pow, Real.sq_sqrt hY.le, inv_mul_cancel₀ hY.ne']
  have hc : cov[fun ω => a * X ω, fun ω => b * Y ω; P]
      = cov[X, Y; P] / (√(Var[X; P]) * √(Var[Y; P])) := by
    rw [covariance_const_mul_left, covariance_const_mul_right, ha, hb]
    field_simp
  have hρ : |cov[X, Y; P] / (√(Var[X; P]) * √(Var[Y; P]))| ≤ 1 := by
    have h2a := h'.fst.memLp_two
    have h2b := h'.snd.memLp_two
    have hp := variance_nonneg (fun ω => a * X ω + b * Y ω) P
    have hm := variance_nonneg (fun ω => a * X ω - b * Y ω) P
    rw [variance_fun_add h2a h2b, hva, hvb, hc] at hp
    rw [variance_fun_sub h2a h2b, hva, hvb, hc] at hm
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have hsign : ∀ {c : ℝ}, 0 < c → ∀ x, Real.sign (c * x) = Real.sign x := by
    intro c hc x
    rcases lt_trichotomy x 0 with hx | rfl | hx
    · rw [Real.sign_of_neg hx, Real.sign_of_neg (mul_neg_of_pos_of_neg hc hx)]
    · rw [mul_zero]
    · rw [Real.sign_of_pos hx, Real.sign_of_pos (mul_pos hc hx)]
  simp_rw [← hsign ha0 (X _), ← hsign hb0 (Y _)]
  refine integral_sign_mul_sign_of_unit hρ h' ?_ ?_ hva hvb hc <;>
    simp [integral_const_mul, hX0, hY0]

/-- The average of `sign (c - Z)` over a standard Gaussian `Z`. -/
private lemma integral_sign_sub_gaussianReal (c : ℝ) :
    ∫ z, Real.sign (c - z) ∂gaussianReal 0 1 = TauCeti.Real.erf (c / √2) := by
  have := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
  have hae : (fun z => Real.sign (c - z)) =ᵐ[gaussianReal 0 1]
      fun z => (Iic c).indicator 1 z - (Iic c)ᶜ.indicator 1 z := by
    filter_upwards [Measure.ae_ne (gaussianReal 0 1) c] with z hz
    rcases hz.lt_or_gt with h | h
    · simp [Real.sign_of_pos (sub_pos.2 h), h.le]
    · simp [Real.sign_of_neg (sub_neg.2 h), h.not_ge, h]
  have hi : ∀ {s : Set ℝ}, MeasurableSet s → Integrable (s.indicator (1 : ℝ → ℝ))
      (gaussianReal 0 1) := fun hs => (integrable_const (1 : ℝ)).indicator hs
  rw [integral_congr_ae hae, integral_sub (hi measurableSet_Iic) (hi measurableSet_Iic.compl),
    integral_indicator_one measurableSet_Iic, integral_indicator_one measurableSet_Iic.compl,
    probReal_compl_eq_one_sub measurableSet_Iic, ← cdf_eq_real,
    TauCeti.Probability.cdf_gaussianReal_zero_one]
  ring

/-- Two independent standard Gaussians, the noise variables of the error function identity. -/
local notation "γ₂" => Measure.prod (gaussianReal 0 1) (gaussianReal 0 1)

/-- Subtracting independent standard Gaussian noises from a jointly Gaussian pair. -/
private lemma hasGaussianLaw_sqrt_two_mul_sub_noise
    (h : HasGaussianLaw (fun ω => (X ω, Y ω)) P) :
    HasGaussianLaw (fun p : Ω × ℝ × ℝ => (√2 * X p.1 - p.2.1, √2 * Y p.1 - p.2.2))
      (P.prod γ₂) := by
  have := h.isProbabilityMeasure
  have hXY : AEMeasurable (fun ω => (X ω, Y ω)) P := h.aemeasurable
  have hfst : MeasurePreserving Prod.fst (P.prod γ₂) P := measurePreserving_fst
  have hsnd : MeasurePreserving Prod.snd (P.prod γ₂) γ₂ := measurePreserving_snd
  have hA : HasGaussianLaw (fun p : Ω × ℝ × ℝ => (X p.1, Y p.1)) (P.prod γ₂) := by
    have hm : AEMeasurable (fun ω => (X ω, Y ω)) ((P.prod γ₂).map Prod.fst) :=
      hfst.map_eq.symm ▸ hXY
    refine ⟨hm.comp_measurable measurable_fst, ?_⟩
    have hmap := AEMeasurable.map_map_of_aemeasurable hm measurable_fst.aemeasurable
    rw [hfst.map_eq] at hmap
    rw [show (fun p : Ω × ℝ × ℝ => (X p.1, Y p.1)) = (fun ω => (X ω, Y ω)) ∘ Prod.fst from rfl,
      ← hmap]
    exact h.isGaussian_map
  have hB : HasGaussianLaw (Prod.snd : Ω × ℝ × ℝ → ℝ × ℝ) (P.prod γ₂) :=
    ⟨measurable_snd.aemeasurable, hsnd.map_eq.symm ▸ inferInstance⟩
  have hjoint : HasGaussianLaw (fun p : Ω × ℝ × ℝ => ((X p.1, Y p.1), p.2)) (P.prod γ₂) :=
    IndepFun.hasGaussianLaw hA hB
      (indepFun_prod₀ (X := fun ω => (X ω, Y ω)) (Y := id) hXY aemeasurable_id)
  let F := ContinuousLinearMap.fst ℝ (ℝ × ℝ) (ℝ × ℝ)
  let S := ContinuousLinearMap.snd ℝ (ℝ × ℝ) (ℝ × ℝ)
  let A := ContinuousLinearMap.fst ℝ ℝ ℝ
  let B := ContinuousLinearMap.snd ℝ ℝ ℝ
  exact hjoint.map_fun ((√2 • A.comp F - A.comp S).prod (√2 • B.comp F - B.comp S))

/-- Mean and variance of `√2 W - z` for a centred `W` and an independent standard Gaussian `z`. -/
private lemma integral_variance_sqrt_two_mul_sub [IsProbabilityMeasure P] {W : Ω → ℝ}
    {z : ℝ × ℝ → ℝ} (hW : MemLp W 2 P) (hW0 : P[W] = 0) (hz : Measurable z)
    (hzp : MeasurePreserving z γ₂ (gaussianReal 0 1)) :
    ∫ p, (√2 * W p.1 - z p.2) ∂(P.prod γ₂) = 0 ∧
      Var[fun p => √2 * W p.1 - z p.2; P.prod γ₂] = 1 + 2 * Var[W; P] := by
  have hid : MemLp (id : ℝ → ℝ) 2 (gaussianReal 0 1) := memLp_id_gaussianReal 2
  have hzs : MeasurePreserving (fun p : Ω × ℝ × ℝ => z p.2) (P.prod γ₂) (gaussianReal 0 1) :=
    hzp.comp measurePreserving_snd
  have hsW : MemLp (fun p : Ω × ℝ × ℝ => √2 * W p.1) 2 (P.prod γ₂) :=
    (hW.comp_measurePreserving measurePreserving_fst).const_mul _
  have h1 : MemLp (fun p : Ω × ℝ × ℝ => z p.2) 2 (P.prod γ₂) := hid.comp_measurePreserving hzs
  have hz0 : ∫ p : Ω × ℝ × ℝ, z p.2 ∂(P.prod γ₂) = 0 := by
    have h := integral_map (μ := P.prod γ₂) (f := fun x : ℝ => x) hzs.measurable.aemeasurable
      aestronglyMeasurable_id
    rw [hzs.map_eq, integral_id_gaussianReal] at h
    exact h.symm
  have hind : IndepFun (fun p : Ω × ℝ × ℝ => √2 * W p.1) (fun p => z p.2) (P.prod γ₂) :=
    indepFun_prod₀ (X := fun ω => √2 * W ω) (hW.aemeasurable.const_mul _) hz.aemeasurable
  refine ⟨?_, ?_⟩
  · rw [integral_sub (hsW.integrable one_le_two) (h1.integrable one_le_two), integral_const_mul,
      integral_fun_fst, hW0, hz0]
    simp
  have hzv : Var[fun p : Ω × ℝ × ℝ => z p.2; P.prod γ₂] = 1 := by
    rw [← variance_id_map hzs.measurable.aemeasurable, hzs.map_eq, variance_id_gaussianReal]
    simp
  have hWv : Var[fun p : Ω × ℝ × ℝ => W p.1; P.prod γ₂] = Var[W; P] := by
    have hfst : MeasurePreserving Prod.fst (P.prod γ₂) P := measurePreserving_fst
    rw [← hfst.map_eq] at hW
    conv_rhs => rw [← hfst.map_eq]
    exact (variance_map hW.aemeasurable hfst.measurable.aemeasurable).symm
  rw [variance_fun_sub hsW h1, hind.covariance_eq_zero hsW h1, variance_const_mul, hWv, hzv,
    Real.sq_sqrt zero_le_two]
  ring

/-- The covariance of the two noisy variables is twice that of `(X, Y)`. -/
private lemma covariance_sqrt_two_mul_sub [IsProbabilityMeasure P] (hX : MemLp X 2 P)
    (hY : MemLp Y 2 P) :
    cov[fun p => √2 * X p.1 - p.2.1, fun p => √2 * Y p.1 - p.2.2; P.prod γ₂]
      = 2 * cov[X, Y; P] := by
  have hid : MemLp (id : ℝ → ℝ) 2 (gaussianReal 0 1) := memLp_id_gaussianReal 2
  have hfst : MeasurePreserving Prod.fst (P.prod γ₂) P := measurePreserving_fst
  have hsnd : MeasurePreserving Prod.snd (P.prod γ₂) γ₂ := measurePreserving_snd
  have hz1 : MemLp (Prod.fst : ℝ × ℝ → ℝ) 2 γ₂ := hid.comp_measurePreserving measurePreserving_fst
  have hz2 : MemLp (Prod.snd : ℝ × ℝ → ℝ) 2 γ₂ := hid.comp_measurePreserving measurePreserving_snd
  have hsX : MemLp (fun p : Ω × ℝ × ℝ => √2 * X p.1) 2 (P.prod γ₂) :=
    (hX.comp_measurePreserving hfst).const_mul _
  have hsY : MemLp (fun p : Ω × ℝ × ℝ => √2 * Y p.1) 2 (P.prod γ₂) :=
    (hY.comp_measurePreserving hfst).const_mul _
  have h1 : MemLp (fun p : Ω × ℝ × ℝ => p.2.1) 2 (P.prod γ₂) := hz1.comp_measurePreserving hsnd
  have h2 : MemLp (fun p : Ω × ℝ × ℝ => p.2.2) 2 (P.prod γ₂) := hz2.comp_measurePreserving hsnd
  have hXY : cov[fun p : Ω × ℝ × ℝ => X p.1, fun p => Y p.1; P.prod γ₂] = cov[X, Y; P] := by
    conv_rhs => rw [← hfst.map_eq]
    exact (covariance_map_fun (by rw [hfst.map_eq]; exact hX.aestronglyMeasurable)
      (by rw [hfst.map_eq]; exact hY.aestronglyMeasurable) hfst.measurable.aemeasurable).symm
  have h12 : cov[fun p : Ω × ℝ × ℝ => p.2.1, fun p => p.2.2; P.prod γ₂] = 0 := by
    have hQQ : cov[Prod.fst, Prod.snd; γ₂] = 0 :=
      (indepFun_prod (X := id) (Y := id) measurable_id measurable_id).covariance_eq_zero hz1 hz2
    rw [← hsnd.map_eq] at hQQ
    rwa [covariance_map_fun (by fun_prop) (by fun_prop) hsnd.measurable.aemeasurable] at hQQ
  have hX1 : cov[fun p : Ω × ℝ × ℝ => √2 * X p.1, fun p => p.2.2; P.prod γ₂] = 0 :=
    (indepFun_prod₀ (X := fun ω => √2 * X ω) (Y := Prod.snd) (hX.aemeasurable.const_mul _)
      measurable_snd.aemeasurable).covariance_eq_zero hsX h2
  have hY1 : cov[fun p : Ω × ℝ × ℝ => p.2.1, fun p => √2 * Y p.1; P.prod γ₂] = 0 :=
    (indepFun_prod₀ (X := fun ω => √2 * Y ω) (Y := Prod.fst) (hY.aemeasurable.const_mul _)
      measurable_fst.aemeasurable).symm.covariance_eq_zero h1 hsY
  change cov[(fun p : Ω × ℝ × ℝ => √2 * X p.1) - (fun p => p.2.1),
    (fun p : Ω × ℝ × ℝ => √2 * Y p.1) - (fun p => p.2.2); P.prod γ₂] = _
  rw [covariance_sub_left hsX h1 (hsY.sub h2), covariance_sub_right hsX hsY h2,
    covariance_sub_right h1 hsY h2, hX1, hY1, h12, covariance_const_mul_left,
    covariance_const_mul_right, hXY, ← mul_assoc, Real.mul_self_sqrt zero_le_two]
  ring

/-- **The error function kernel** (Williams 1998): for a centred jointly Gaussian pair,
`E [erf X erf Y] = (2 / π) arcsin (2 cov (X, Y) / √((1 + 2 Var X) (1 + 2 Var Y)))`. -/
theorem integral_erf_mul_erf_of_hasGaussianLaw (h : HasGaussianLaw (fun ω => (X ω, Y ω)) P)
    (hX0 : P[X] = 0) (hY0 : P[Y] = 0) :
    ∫ ω, TauCeti.Real.erf (X ω) * TauCeti.Real.erf (Y ω) ∂P
      = 2 / π * arcsin (2 * cov[X, Y; P]
          / (√(1 + 2 * Var[X; P]) * √(1 + 2 * Var[Y; P]))) := by
  have := h.isProbabilityMeasure
  have hUV := hasGaussianLaw_sqrt_two_mul_sub_noise h
  obtain ⟨hmU, hvU⟩ := integral_variance_sqrt_two_mul_sub h.fst.memLp_two hX0 measurable_fst
    measurePreserving_fst
  obtain ⟨hmV, hvV⟩ := integral_variance_sqrt_two_mul_sub h.snd.memLp_two hY0 measurable_snd
    measurePreserving_snd
  have hkey := integral_sign_mul_sign_of_hasGaussianLaw hUV hmU hmV
    (by rw [hvU]; positivity [variance_nonneg X P])
    (by rw [hvV]; positivity [variance_nonneg Y P])
  rw [covariance_sqrt_two_mul_sub h.fst.memLp_two h.snd.memLp_two, hvU, hvV] at hkey
  rw [← hkey]
  have hint : Integrable (fun p : Ω × ℝ × ℝ =>
      Real.sign (√2 * X p.1 - p.2.1) * Real.sign (√2 * Y p.1 - p.2.2)) (P.prod γ₂) := by
    refine Integrable.of_bound ((TauCeti.measurable_real_sign.comp_aemeasurable
      hUV.fst.aemeasurable).mul (TauCeti.measurable_real_sign.comp_aemeasurable
      hUV.snd.aemeasurable)).aestronglyMeasurable 1 (ae_of_all _ fun p => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact (mul_le_mul (abs_realSign_le _) (abs_realSign_le _) (abs_nonneg _) zero_le_one).trans
      (one_mul 1).le
  rw [integral_prod _ hint]
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  have hs : ∀ x : ℝ, √2 * x / √2 = x := fun x => by
    rw [mul_div_cancel_left₀ _ (by positivity)]
  dsimp only
  rw [integral_prod_mul (fun z => Real.sign (√2 * X ω - z)) (fun z => Real.sign (√2 * Y ω - z)),
    integral_sign_sub_gaussianReal, integral_sign_sub_gaussianReal, hs, hs]

/-- The mean square of the derivative of the error function against a standard Gaussian. -/
theorem integral_sq_deriv_erf_gaussianReal :
    ∫ x, (2 / √π * rexp (-x ^ 2)) ^ 2 ∂gaussianReal 0 1 = 4 / (√5 * π) := by
  have h : ∀ x : ℝ, gaussianPDFReal 0 1 x • (2 / √π * rexp (-x ^ 2)) ^ 2
      = 4 / π * (√(2 * π))⁻¹ * rexp (-(5 / 2) * x ^ 2) := by
    intro x
    have he : rexp (-x ^ 2 / (2 * 1)) * rexp (-x ^ 2) ^ 2 = rexp (-(5 / 2) * x ^ 2) := by
      rw [sq (rexp _), ← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    rw [gaussianPDFReal, smul_eq_mul, mul_pow, div_pow, Real.sq_sqrt Real.pi_pos.le,
      NNReal.coe_one, sub_zero, mul_one, ← he, mul_one]
    ring
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  simp_rw [h]
  rw [integral_const_mul, integral_gaussian]
  have h5 : √(π / (5 / 2)) = √(2 * π) / √5 := by
    rw [← Real.sqrt_div (by positivity)]
    congr 1
    ring
  have h2 : √(2 * π) ≠ 0 := by positivity
  rw [h5]
  field_simp

/-- The kernel of `sign` at correlation `q` is `(2 / π) arcsin q`. -/
private lemma integral_sign_mul_sign_correlated {q : ℝ} (hq : q ^ 2 ≤ 1) :
    ∫ p : ℝ × ℝ, Real.sign p.1 * Real.sign (q * p.1 + √(1 - q ^ 2) * p.2)
      ∂(gaussianReal 0 1).prod (gaussianReal 0 1) = 2 / π * arcsin q := by
  obtain ⟨hg, hmean, hvar, hcov⟩ := hasGaussianLaw_prodMk_mul_add_sqrt_mul
    (r := q) (abs_le.1 (abs_le_one_iff_mul_self_le_one.2 (by rwa [← pow_two])))
  have hv : Var[fun p : ℝ × ℝ => p.1; (gaussianReal 0 1).prod (gaussianReal 0 1)] = 1 :=
    ((measurePreserving_fst (μ := gaussianReal 0 1)
      (ν := gaussianReal 0 1)).hasLaw.variance_eq).trans (by simp)
  rw [integral_sign_mul_sign_of_hasGaussianLaw hg (by simp [integral_fun_fst (fun x : ℝ => x)])
    hmean (by rw [hv]; exact one_pos) (by rw [hvar]; exact one_pos), hcov, hv, hvar]
  simp

/-- **The left derivative of the kernel of `sign` at `1` is infinite** (thesis Section 6.2): the
difference quotient of `q ↦ E [sign Z sign (q Z + √(1 - q²) Z')]` diverges as `q ↑ 1`. -/
theorem tendsto_ofReal_gaussianKernel_leftDerivative_sign :
    Filter.Tendsto (fun q => ENNReal.ofReal ((∫ z, Real.sign z ^ 2 ∂gaussianReal 0 1 -
        ∫ p, Real.sign p.1 * Real.sign (q * p.1 + √(1 - q ^ 2) * p.2)
          ∂(gaussianReal 0 1).prod (gaussianReal 0 1)) / (1 - q)))
      (𝓝[<] 1) (𝓝 ⊤) := by
  have h1 : ∫ z, Real.sign z ^ 2 ∂gaussianReal 0 1 = 1 := by
    have := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
    rw [integral_congr_ae (g := fun _ => (1 : ℝ))]
    · simp
    filter_upwards [MeasureTheory.Measure.ae_ne (gaussianReal 0 1) 0] with z hz
    rcases lt_or_gt_of_ne hz with h | h
    · simp [Real.sign_of_neg h]
    · simp [Real.sign_of_pos h]
  refine ENNReal.tendsto_ofReal_atTop.comp ?_
  have hlim : Filter.Tendsto (fun q : ℝ => 2 / π * (√(1 - q))⁻¹) (𝓝[<] 1) Filter.atTop := by
    refine Filter.Tendsto.const_mul_atTop (by positivity) (tendsto_inv_nhdsGT_zero.comp ?_)
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have h : Continuous fun q : ℝ => √(1 - q) := by fun_prop
      simpa using (h.tendsto 1).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with q (hq : q < 1)
      exact Real.sqrt_pos.2 (sub_pos.2 hq)
  refine Filter.tendsto_atTop_mono' _ ?_ hlim
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Ioi_mem_nhds (zero_lt_one' ℝ))] with q (hq : q < 1) (hq0 : 0 < q)
  have hq2 : q ^ 2 ≤ 1 := by nlinarith
  rw [h1, integral_sign_mul_sign_correlated hq2]
  have harc : √(1 - q ^ 2) ≤ arccos q := by
    rw [← Real.sin_arccos]
    exact Real.sin_le (arccos_nonneg q)
  have hsq : √(1 - q) ≤ √(1 - q ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
  have hs : 0 < √(1 - q) := Real.sqrt_pos.2 (sub_pos.2 hq)
  have heq : 1 - 2 / π * arcsin q = 2 / π * arccos q := by
    rw [arccos_eq_pi_div_two_sub_arcsin]
    field_simp
  rw [heq, mul_div_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [le_div_iff₀ (sub_pos.2 hq), inv_mul_eq_div, div_le_iff₀ hs]
  calc 1 - q = √(1 - q) * √(1 - q) := (Real.mul_self_sqrt (sub_pos.2 hq).le).symm
    _ ≤ arccos q * √(1 - q) := mul_le_mul_of_nonneg_right (hsq.trans harc) hs.le

end ProbabilityTheory
