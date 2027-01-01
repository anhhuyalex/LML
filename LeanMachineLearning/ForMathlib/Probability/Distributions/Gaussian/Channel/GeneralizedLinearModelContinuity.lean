/-
Copyright (c) 2027 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.GeneralizedLinearModelBound
import LeanMachineLearning.ForMathlib.MeasureTheory.Function.AEStronglyMeasurableDeriv
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.GeneralizedLinearModelObservations

/-!
# Continuity of the free entropy of an interpolating generalized linear model

The free entropy of an interpolating generalized linear model is a function of the standard
deviations of the design, of the known and the hidden parts of the noise, and of the side channel.
This file proves that it is continuous, and that its derivative along a path is a continuous
function of the standard deviations and of the derivatives of the variances. The standard deviations
may vanish, so this holds at the end points of the interpolation.

## Main results

* `ProbabilityTheory.continuous_glmEntropyDeriv`, `ProbabilityTheory.measurable_glmEntropyDeriv`:
  the derivative for fixed observations.
* `ProbabilityTheory.integrable_glmEntropyDeriv_glmParam`: its integrability.
* `ProbabilityTheory.continuous_integral_integral_glmEntropyDeriv`: the derivative.
* `ProbabilityTheory.continuous_integral_integral_mul_log_glm`: the free entropy.

## References

* J. Barbier, F. Krzakala, N. Macris, L. Miolane and L. Zdeborová, *Optimal errors and phase
  transitions in high-dimensional generalized linear models*, PNAS (2019), arXiv:1708.03395,
  Section 4.
-/

public section

open MeasureTheory Real Set Filter Topology

namespace ProbabilityTheory

variable {κ ι : Type*} [Fintype κ] [Fintype ι] {μ : Measure ℝ} [IsProbabilityMeasure μ] {B : ℝ}

/-- The law of the hidden variables: the signal and the hidden noise. -/
local notation "𝒫" => Measure.prod (Measure.pi fun _ : ι => μ)
  (Measure.pi fun _ : κ => gaussianReal 0 1)

omit [Fintype κ] in
theorem continuous_glmSideBound (B : ℝ) : Continuous (glmSideBound (κ := κ) (ι := ι) B) := by
  simp only [funext (glmSideBound_def (κ := κ) (ι := ι) B)]
  fun_prop

/-- **Averages over the hidden variables are continuous in the parameters of the model.** The
function `w` of the statistics is continuous and at most a multiple of the exponential of the side
channel, and the weight `v` is bounded. -/
theorem continuous_integral_mul_comp_glmStatistic (hB : ∀ᵐ x ∂μ, |x| ≤ B)
    {v : (ι → ℝ) × (κ → ℝ) → ℝ} {w : (κ → ℝ) × ℝ → ℝ} {b K : ℝ} (hv : AEStronglyMeasurable v 𝒫)
    (hvb : ∀ᵐ ξ ∂𝒫, |v ξ| ≤ b) (hw : Continuous w) (hK : 0 ≤ K)
    (hwK : ∀ u, |w u| ≤ K * exp u.2) :
    Continuous fun p => ∫ ξ, v ξ * w (glmStatistic ξ.1 ξ.2 p) ∂𝒫 := by
  refine continuous_iff_continuousAt.2 fun p₀ => ?_
  refine continuousAt_of_dominated
    (bound := fun _ => b * (K * exp (glmSideBound B p₀ + 1))) (.of_forall fun p => ?_) ?_
    (integrable_const _) (.of_forall fun ξ => ?_)
  · exact hv.mul (hw.comp (continuous_clm_apply.1 continuous_glmStatistic p)).aestronglyMeasurable
  · filter_upwards [(continuous_glmSideBound B).continuousAt.eventually_le_const
      (lt_add_one (glmSideBound B p₀))] with p hp
    filter_upwards [hvb, ae_forall_abs_eval_fst_le hB] with ξ h1 h2
    rw [norm_mul]
    refine mul_le_mul h1 ((hwK _).trans (mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) hK))
      (norm_nonneg _) ((abs_nonneg _).trans h1)
    exact ((le_abs_self _).trans (abs_glmStatistic_snd_le h2 ξ.2 p)).trans hp
  · exact (continuous_const.mul (hw.comp (glmStatistic ξ.1 ξ.2).continuous)).continuousAt

section Likelihood

variable {C m M : ℝ} {h : (κ → ℝ) × ℝ → ℝ}

/-- The partition function is continuous in the parameters of the model. -/
theorem continuous_glmPartition (hB : ∀ᵐ x ∂μ, |x| ≤ B) (hhc : Continuous h) (hm : 0 < m)
    (hh : ∀ u, h u ∈ Icc (m * exp u.2) (M * exp u.2)) :
    Continuous (glmPartition (κ := κ) (ι := ι) μ h) := by
  have h1 := continuous_integral_mul_comp_glmStatistic (ι := ι) hB (v := fun _ => 1) (b := 1)
    aestronglyMeasurable_const (by simp) hhc (nonneg_of_mem_Icc_mul_exp hm hh) fun u => by
      rw [abs_of_nonneg ((mul_pos hm (exp_pos _)).le.trans (hh u).1)]
      exact (hh u).2
  simpa only [one_mul, ← glmPartition_def] using h1

/-- The term of the derivative with the second derivatives of the likelihood is a continuous
function of the parameters. -/
private theorem continuous_integral_mul_sum_fderiv_fderiv [DecidableEq κ] (hB : ∀ᵐ x ∂μ, |x| ≤ B)
    (H : HasLogBoundedDerivs h C) (hm : 0 < m)
    (hh : ∀ u, h u ∈ Icc (m * exp u.2) (M * exp u.2)) :
    Continuous fun z : (ℝ × ℝ) × ((ℝ × ℝ) × ((κ × ι) ⊕ κ ⊕ ι → ℝ)) =>
      ∫ ξ, (z.1.1 * ∑ i, ξ.1 i ^ 2 + z.1.2) * ∑ k, fderiv ℝ (fderiv ℝ h)
        (glmStatistic ξ.1 ξ.2 z.2) (Pi.single k 1, 0) (Pi.single k 1, 0) ∂𝒫 := by
  have hM := nonneg_of_mem_Icc_mul_exp hm hh
  have hD2 : Continuous fun u => ∑ k, fderiv ℝ (fderiv ℝ h) u (Pi.single k 1, 0)
      (Pi.single k 1, 0) := continuous_finsetSum _ fun k _ =>
    (((H.contDiff.fderiv_right (m := 1) le_rfl).continuous_fderiv one_ne_zero).clm_apply
      continuous_const).clm_apply continuous_const
  have hb0 (u : (κ → ℝ) × ℝ) := H.abs_sum_fderiv_fderiv_apply_le u (e := fun k : κ =>
    ((Pi.single k 1 : κ → ℝ), (0 : ℝ))) fun k => (norm_single_prod_zero k).le
  have hK : 0 ≤ Fintype.card κ * C := mul_nonneg (Nat.cast_nonneg _) H.nonneg
  have hb2 (u : (κ → ℝ) × ℝ) := (hb0 u).trans ((mul_le_mul_of_nonneg_left (hh u).2 hK).trans_eq
    (mul_assoc _ _ _).symm)
  have hsq : ∀ᵐ ξ ∂𝒫, ‖∑ i, ξ.1 i ^ 2‖ ≤ Fintype.card ι * B ^ 2 :=
    (ae_forall_abs_eval_fst_le hB).mono fun ξ h => by
      rw [norm_of_nonneg (Finset.sum_nonneg fun i _ => sq_nonneg _)]
      exact sum_sq_le_card_mul_sq h
  have hsqm : AEStronglyMeasurable (fun ξ : (ι → ℝ) × (κ → ℝ) => ∑ i, ξ.1 i ^ 2) 𝒫 := by fun_prop
  have c4 := continuous_integral_mul_comp_glmStatistic hB hsqm hsq hD2 (mul_nonneg hK hM) hb2
  have c5 := continuous_integral_mul_comp_glmStatistic (μ := μ) (ι := ι) hB (v := fun _ => 1)
    (b := 1) aestronglyMeasurable_const (by simp) hD2 (mul_nonneg hK hM) hb2
  simp only [one_mul] at c5
  have hi (p : (ℝ × ℝ) × ((κ × ι) ⊕ κ ⊕ ι → ℝ)) : Integrable (fun ξ => ∑ k,
      fderiv ℝ (fderiv ℝ h) (glmStatistic ξ.1 ξ.2 p) (Pi.single k 1, 0) (Pi.single k 1, 0)) 𝒫 :=
    ((integrable_comp_glmStatistic hB H.contDiff.continuous hm.le hM hh p).const_mul _).mono'
      (hD2.comp (continuous_clm_apply.1 continuous_glmStatistic p)).aestronglyMeasurable
      (.of_forall fun ξ => hb0 _)
  refine (((continuous_fst.fst).mul (c4.comp continuous_snd)).add
    ((continuous_fst.snd).mul (c5.comp continuous_snd))).congr fun z => ?_
  simp only [Pi.add_apply, Pi.mul_apply, Function.comp_apply]
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_add (((hi z.2).bdd_mul hsqm hsq).const_mul _) ((hi z.2).const_mul _)]
  exact integral_congr_ae (.of_forall fun ξ => by ring)

/-- **The derivative of the free entropy for fixed observations is continuous** in the derivatives
of the variances and in the parameters of the model. -/
theorem continuous_glmEntropyDeriv [DecidableEq κ] (hB : ∀ᵐ x ∂μ, |x| ≤ B)
    (H : HasLogBoundedDerivs h C) (hm : 0 < m)
    (hh : ∀ u, h u ∈ Icc (m * exp u.2) (M * exp u.2)) :
    Continuous fun z : (ℝ × ℝ × ℝ × ℝ) × ((ℝ × ℝ) × ((κ × ι) ⊕ κ ⊕ ι → ℝ)) =>
      glmEntropyDeriv μ h z.1.1 z.1.2.1 z.1.2.2.1 z.1.2.2.2 z.2 := by
  have hM := nonneg_of_mem_Icc_mul_exp hm hh
  have hhc := H.contDiff.continuous
  have hx (i : ι) : ∀ᵐ ξ ∂𝒫, |ξ.1 i| ≤ B := (ae_forall_abs_eval_fst_le hB).mono fun ξ h => h i
  have hxm (i : ι) : AEStronglyMeasurable (fun ξ : (ι → ℝ) × (κ → ℝ) => ξ.1 i) 𝒫 := by fun_prop
  have hD1 (k : κ) : Continuous fun u => fderiv ℝ h u (Pi.single k 1, 0) :=
    (H.contDiff.continuous_fderiv two_ne_zero).clm_apply continuous_const
  have hb1 (k : κ) (u : (κ → ℝ) × ℝ) : |fderiv ℝ h u (Pi.single k 1, 0)| ≤ C * M * exp u.2 :=
    (H.abs_fderiv_apply_le u (norm_single_prod_zero k).le).trans
      ((mul_le_mul_of_nonneg_left (hh u).2 H.nonneg).trans_eq (mul_assoc _ _ _).symm)
  have c1 (i : ι) (k : κ) := (continuous_integral_mul_comp_glmStatistic hB (hxm i) (hx i) (hD1 k)
    (mul_nonneg H.nonneg hM) (hb1 k)).comp (continuous_snd (X := ℝ × ℝ × ℝ × ℝ))
  have c2 (k : κ) := (continuous_integral_mul_comp_glmStatistic (μ := μ) (ι := ι) hB
    (v := fun _ => 1) (b := 1) aestronglyMeasurable_const (by simp) (hD1 k)
    (mul_nonneg H.nonneg hM) (hb1 k)).comp (continuous_snd (X := ℝ × ℝ × ℝ × ℝ))
  have c3 (i : ι) := (continuous_integral_mul_comp_glmStatistic hB (hxm i) (hx i) hhc hM fun u => by
    rw [abs_of_pos (H.pos u)]
    exact (hh u).2).comp (continuous_snd (X := ℝ × ℝ × ℝ × ℝ))
  have c4 := (continuous_integral_mul_sum_fderiv_fderiv (ι := ι) hB H hm hh).comp
    (f := fun z : (ℝ × ℝ × ℝ × ℝ) × ((ℝ × ℝ) × ((κ × ι) ⊕ κ ⊕ ι → ℝ)) =>
      ((z.1.1, z.1.2.1 + z.1.2.2.2), z.2)) (by fun_prop)
  have hZ := (continuous_glmPartition (κ := κ) (ι := ι) hB hhc hm hh).comp
    (continuous_snd (X := ℝ × ℝ × ℝ × ℝ))
  have hZ0 (p : (ℝ × ℝ) × ((κ × ι) ⊕ κ ⊕ ι → ℝ)) : glmPartition μ h p ≠ 0 :=
    ((mul_pos hm (exp_pos _)).trans_le (glmPartition_mem_Icc hB hhc hm.le hM hh p).1).ne'
  simp only [one_mul, Function.comp_def, ← add_assoc] at c2 c4
  simp only [glmEntropyDeriv_def]
  refine ((((continuous_fst.fst.mul (continuous_finsetSum _ fun k _ => continuous_finsetSum _
      fun i _ => (c1 i k).pow 2)).add (continuous_fst.snd.fst.mul (continuous_finsetSum _
        fun k _ => (c2 k).pow 2))).add (continuous_fst.snd.snd.fst.mul (continuous_finsetSum _
          fun i _ => (c3 i).pow 2))).div₀ hZ fun z => hZ0 _).add
    (((hZ.log fun z => hZ0 _).add continuous_const).mul c4)

end Likelihood

section Observations

variable {Y : Type*} [MeasurableSpace Y] {C m M : Y → ℝ} {h : Y → (κ → ℝ) × ℝ → ℝ}

/-- The derivative of the free entropy for fixed observations is measurable in the observations and
the parameters of the model. -/
theorem measurable_glmEntropyDeriv [DecidableEq κ] (hhm : Measurable (Function.uncurry h))
    (H : ∀ y, HasLogBoundedDerivs (h y) (C y)) (α γ δ θ : ℝ) :
    Measurable fun z : Y × ((ℝ × ℝ) × ((κ × ι) ⊕ κ ⊕ ι → ℝ)) =>
      glmEntropyDeriv μ (h z.1) α γ δ θ z.2 := by
  have hs : Measurable fun r : (Y × ((ℝ × ℝ) × ((κ × ι) ⊕ κ ⊕ ι → ℝ))) × ((ι → ℝ) × (κ → ℝ)) =>
      (r.1.1, glmStatistic r.2.1 r.2.2 r.1.2) := by
    simp only [glmStatistic_apply]
    fun_prop
  have hint {F : (Y × ((ℝ × ℝ) × ((κ × ι) ⊕ κ ⊕ ι → ℝ))) × ((ι → ℝ) × (κ → ℝ)) → ℝ}
      (hF : Measurable F) : Measurable fun z => ∫ ξ, F (z, ξ) ∂𝒫 :=
    hF.stronglyMeasurable.integral_prod_right'.measurable
  have h1 (k : κ) := (stronglyMeasurable_uncurry_fderiv_apply hhm.stronglyMeasurable
    (fun y => (H y).differentiable) ((Pi.single k 1 : κ → ℝ), (0 : ℝ))).measurable
  have h2 (k : κ) : Measurable fun z : Y × ((κ → ℝ) × ℝ) =>
      fderiv ℝ (fderiv ℝ (h z.1)) z.2 (Pi.single k 1, 0) (Pi.single k 1, 0) := by
    have h3 := (stronglyMeasurable_uncurry_fderiv_apply (f := fun y u =>
      fderiv ℝ (h y) u (Pi.single k 1, 0)) (h1 k).stronglyMeasurable (fun y =>
        (H y).differentiable_fderiv.clm_apply (differentiable_const _))
          (Pi.single k 1, 0)).measurable
    convert! h3 using 2 with z
    simp [fderiv_clm_apply ((H z.1).differentiable_fderiv z.2) (differentiableAt_const _)]
  have hx (i : ι) : Measurable fun r : (Y × ((ℝ × ℝ) × ((κ × ι) ⊕ κ ⊕ ι → ℝ))) ×
      ((ι → ℝ) × (κ → ℝ)) => r.2.1 i := by fun_prop
  have g0 : Measurable fun r : (Y × ((ℝ × ℝ) × ((κ × ι) ⊕ κ ⊕ ι → ℝ))) ×
      ((ι → ℝ) × (κ → ℝ)) => h r.1.1 (glmStatistic r.2.1 r.2.2 r.1.2) := hhm.comp hs
  have g1 (k : κ) : Measurable fun r : (Y × ((ℝ × ℝ) × ((κ × ι) ⊕ κ ⊕ ι → ℝ))) ×
      ((ι → ℝ) × (κ → ℝ)) => fderiv ℝ (h r.1.1) (glmStatistic r.2.1 r.2.2 r.1.2)
        (Pi.single k 1, 0) := (h1 k).comp hs
  have g2 (k : κ) : Measurable fun r : (Y × ((ℝ × ℝ) × ((κ × ι) ⊕ κ ⊕ ι → ℝ))) ×
      ((ι → ℝ) × (κ → ℝ)) => fderiv ℝ (fderiv ℝ (h r.1.1)) (glmStatistic r.2.1 r.2.2 r.1.2)
        (Pi.single k 1, 0) (Pi.single k 1, 0) := (h2 k).comp hs
  have m1 (k : κ) (i : ι) := hint ((hx i).fun_mul (g1 k))
  have m2 (k : κ) := hint (g1 k)
  have m3 (i : ι) := hint ((hx i).fun_mul g0)
  have m4 := hint ((((Finset.measurable_fun_sum Finset.univ fun i _ =>
    (hx i).pow_const 2).const_mul α).add_const γ |>.add_const θ).fun_mul
      (Finset.measurable_fun_sum Finset.univ fun k _ => g2 k))
  have mZ := hint g0
  clear hint
  simp only [glmEntropyDeriv_def, glmPartition_def]
  exact (((((Finset.measurable_fun_sum _ fun k _ => Finset.measurable_fun_sum _ fun i _ =>
    (m1 k i).pow_const 2).const_mul α).fun_add ((Finset.measurable_fun_sum _ fun k _ =>
      (m2 k).pow_const 2).const_mul γ)).fun_add ((Finset.measurable_fun_sum _ fun i _ =>
        (m3 i).pow_const 2).const_mul δ)).fun_div mZ).fun_add ((mZ.log.add_const 1).fun_mul m4)

omit [Fintype κ] [Fintype ι] in
theorem continuous_glmParam : Continuous fun v : (ℝ × ℝ × ℝ × ℝ) × ((κ × ι) ⊕ κ ⊕ ι → ℝ) =>
    glmParam v.1.1 v.1.2.1 v.1.2.2.1 v.1.2.2.2 v.2 := by
  simp only [glmParam_def]
  refine .prodMk (by fun_prop) (continuous_pi fun j => ?_)
  rcases j with j | j | j <;> simp only [Sum.elim_inl, Sum.elim_inr] <;> fun_prop

variable {ν : Measure Y} [SFinite ν]

omit [SFinite ν] in
/-- A measurable function of the observation and the parameters of the model which is at most an
integrable function of the observation times the exponential of twice the bound of the side channel
is integrable over the observations and the Gaussian parameters. -/
theorem integrable_comp_glmParam_prod (hB : 0 ≤ B)
    {G : Y → (ℝ × ℝ) × ((κ × ι) ⊕ κ ⊕ ι → ℝ) → ℝ} {b : Y → ℝ} (hb0 : ∀ y, 0 ≤ b y)
    (hi : Integrable b ν) (hm : Measurable (Function.uncurry G))
    (hG : ∀ y p, |G y p| ≤ b y * exp (2 * glmSideBound B p)) (φ c d σ : ℝ) :
    Integrable (fun z : Y × ((κ × ι) ⊕ κ ⊕ ι → ℝ) => G z.1 (glmParam φ c d σ z.2))
      (ν.prod (Measure.pi fun _ => gaussianReal 0 1)) := by
  obtain ⟨E, hE, hle⟩ := exists_integrable_exp_glmSideBound_le (κ := κ) (ι := ι) hB |d|
  refine (hi.mul_prod hE).mono' (hm.comp (measurable_fst.prodMk ((continuous_glmParam.comp
    (.prodMk_right (φ, c, d, σ))).measurable.comp measurable_snd))).aestronglyMeasurable
      (.of_forall fun z => (hG _ _).trans (mul_le_mul_of_nonneg_left ?_ (hb0 _)))
  have h := abs_glmParam_side_le (le_refl |d|) φ c σ z.2
  exact hle z.2 _ h.1 h.2

/-- **Continuity of averages over the Gaussian parameters and the observations.** The function `G`
is continuous in some coefficients `a` and in the parameters of the model, and it is at most a
continuous function of `a` times an integrable function of the observation times the exponential of
twice the bound of the side channel. Then its average is continuous in `a` and in the standard
deviations. -/
theorem continuous_integral_integral_glmParam {T : Type*} [TopologicalSpace T]
    [FirstCountableTopology T] (hB : 0 ≤ B)
    {G : Y → T → (ℝ × ℝ) × ((κ × ι) ⊕ κ ⊕ ι → ℝ) → ℝ} {A : T → ℝ} {b : Y → ℝ} (hA : Continuous A)
    (hA0 : ∀ a, 0 ≤ A a) (hb0 : ∀ y, 0 ≤ b y) (hi : Integrable b ν)
    (hm : ∀ a, Measurable fun z : Y × ((ℝ × ℝ) × ((κ × ι) ⊕ κ ⊕ ι → ℝ)) => G z.1 a z.2)
    (hc : ∀ y, Continuous fun z : T × ((ℝ × ℝ) × ((κ × ι) ⊕ κ ⊕ ι → ℝ)) => G y z.1 z.2)
    (hG : ∀ y a p, |G y a p| ≤ A a * b y * exp (2 * glmSideBound B p)) :
    Continuous fun v : T × (ℝ × ℝ × ℝ × ℝ) => ∫ y, ∫ g : (κ × ι) ⊕ κ ⊕ ι → ℝ,
      G y v.1 (glmParam v.2.1 v.2.2.1 v.2.2.2.1 v.2.2.2.2 g)
        ∂(Measure.pi fun _ => gaussianReal 0 1) ∂ν := by
  set γ : Measure ((κ × ι) ⊕ κ ⊕ ι → ℝ) := Measure.pi fun _ => gaussianReal 0 1
  have hFm (v : T × (ℝ × ℝ × ℝ × ℝ)) : AEStronglyMeasurable (fun z : Y × ((κ × ι) ⊕ κ ⊕ ι → ℝ) =>
      G z.1 v.1 (glmParam v.2.1 v.2.2.1 v.2.2.2.1 v.2.2.2.2 z.2)) (ν.prod γ) :=
    ((hm v.1).comp (measurable_fst.prodMk ((continuous_glmParam.comp
      (.prodMk_right v.2)).measurable.comp measurable_snd))).aestronglyMeasurable
  have hloc (v₀ : T × (ℝ × ℝ × ℝ × ℝ)) : ∃ E : ((κ × ι) ⊕ κ ⊕ ι → ℝ) → ℝ, Integrable E γ ∧
      ∀ᶠ v in 𝓝 v₀, ∀ z : Y × ((κ × ι) ⊕ κ ⊕ ι → ℝ),
        ‖G z.1 v.1 (glmParam v.2.1 v.2.2.1 v.2.2.2.1 v.2.2.2.2 z.2)‖ ≤
          (A v₀.1 + 1) * (b z.1 * E z.2) := by
    obtain ⟨E, hE, hle⟩ := exists_integrable_exp_glmSideBound_le (κ := κ) (ι := ι) hB
      (|v₀.2.2.2.1| + 1)
    refine ⟨E, hE, ?_⟩
    have h1 : ∀ᶠ v in 𝓝 v₀, A v.1 ≤ A v₀.1 + 1 :=
      (hA.comp continuous_fst).continuousAt.eventually_le_const (lt_add_one _)
    have h2 : ∀ᶠ v : T × (ℝ × ℝ × ℝ × ℝ) in 𝓝 v₀, |v.2.2.2.1| ≤ |v₀.2.2.2.1| + 1 :=
      (by fun_prop : Continuous fun v : T × (ℝ × ℝ × ℝ × ℝ) =>
        |v.2.2.2.1|).continuousAt.eventually_le_const (lt_add_one _)
    filter_upwards [h1, h2] with v h1 h2 z
    have h3 := abs_glmParam_side_le h2 v.2.1 v.2.2.1 v.2.2.2.2 z.2
    refine (hG _ _ _).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul (mul_le_mul_of_nonneg_right h1 (hb0 _)) (hle z.2 _ h3.1 h3.2)
      (exp_pos _).le (mul_nonneg ((hA0 _).trans h1) (hb0 _))
  have hint (v : T × (ℝ × ℝ × ℝ × ℝ)) : Integrable (fun z : Y × ((κ × ι) ⊕ κ ⊕ ι → ℝ) =>
      G z.1 v.1 (glmParam v.2.1 v.2.2.1 v.2.2.2.1 v.2.2.2.2 z.2)) (ν.prod γ) := by
    exact integrable_comp_glmParam_prod (b := fun y => A v.1 * b y) hB
      (fun y => mul_nonneg (hA0 _) (hb0 y)) (hi.const_mul _) (hm v.1) (fun y p => hG y v.1 p) ..
  simp only [fun v => (integral_prod _ (hint v)).symm]
  refine continuous_iff_continuousAt.2 fun v₀ => ?_
  obtain ⟨E, hE, h⟩ := hloc v₀
  refine continuousAt_of_dominated (.of_forall hFm) (h.mono fun v hv => .of_forall hv)
    ((hi.mul_prod hE).const_mul _) (.of_forall fun z => Continuous.continuousAt ?_)
  exact (hc z.1).comp (continuous_fst.prodMk (continuous_glmParam.comp
    (continuous_snd.prodMk continuous_const)))

variable {b : Y → ℝ}

omit [SFinite ν] in
/-- **The formula for the derivative of the free entropy is integrable** over the observations and
the Gaussian parameters. -/
theorem integrable_glmEntropyDeriv_glmParam [DecidableEq κ] (hB : ∀ᵐ x ∂μ, |x| ≤ B)
    (hhm : Measurable (Function.uncurry h)) (H : ∀ y, HasLogBoundedDerivs (h y) (C y))
    (hm : ∀ y, 0 < m y) (hh : ∀ y u, h y u ∈ Icc (m y * exp u.2) (M y * exp u.2))
    (hb : ∀ y, (1 + C y) ^ 2 * (M y * (1 + |log (m y)| + |log (M y)|)) ≤ b y)
    (hi : Integrable b ν) (α a δ θ φ c d σ : ℝ) :
    Integrable (fun z : Y × ((κ × ι) ⊕ κ ⊕ ι → ℝ) =>
      glmEntropyDeriv μ (h z.1) α a δ θ (glmParam φ c d σ z.2))
        (ν.prod (Measure.pi fun _ => gaussianReal 0 1)) := by
  have hB0 : 0 ≤ B := hB.exists.elim fun x hx => (abs_nonneg x).trans hx
  have hb0 (y : Y) : 0 ≤ b y := (mul_nonneg (sq_nonneg _)
    (mul_nonneg (nonneg_of_mem_Icc_mul_exp (hm y) (hh y)) (by positivity))).trans (hb y)
  set A := 2 * (Fintype.card κ * (|α| * (Fintype.card ι * B ^ 2) + |a| + |θ|) +
    |δ| * (Fintype.card ι * B ^ 2))
  have hA : 0 ≤ A := by positivity
  refine integrable_comp_glmParam_prod (b := fun y => A * b y)
    (G := fun y p => glmEntropyDeriv μ (h y) α a δ θ p) hB0 (fun y => mul_nonneg hA (hb0 y))
    (hi.const_mul A) (measurable_glmEntropyDeriv hhm H _ _ _ _) (fun y p => ?_) φ c d σ
  refine (abs_glmEntropyDeriv_le hB (H y) (hm y) (hh y) p _ _ _ _).trans ?_
  gcongr
  exact hb y

/-- **The derivative of the free entropy is continuous** in the derivatives `α`, `γ`, `δ`, `θ` of
the variances and in the standard deviations `φ`, `c`, `d`, `σ`, which may vanish. -/
theorem continuous_integral_integral_glmEntropyDeriv [DecidableEq κ] (hB : ∀ᵐ x ∂μ, |x| ≤ B)
    (hhm : Measurable (Function.uncurry h)) (H : ∀ y, HasLogBoundedDerivs (h y) (C y))
    (hm : ∀ y, 0 < m y) (hh : ∀ y u, h y u ∈ Icc (m y * exp u.2) (M y * exp u.2))
    (hb : ∀ y, (1 + C y) ^ 2 * (M y * (1 + |log (m y)| + |log (M y)|)) ≤ b y)
    (hi : Integrable b ν) :
    Continuous fun v : (ℝ × ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ × ℝ) =>
      ∫ y, ∫ g : (κ × ι) ⊕ κ ⊕ ι → ℝ, glmEntropyDeriv μ (h y) v.1.1 v.1.2.1 v.1.2.2.1 v.1.2.2.2
        (glmParam v.2.1 v.2.2.1 v.2.2.2.1 v.2.2.2.2 g) ∂(Measure.pi fun _ => gaussianReal 0 1)
          ∂ν := by
  have hB0 : 0 ≤ B := hB.exists.elim fun x hx => (abs_nonneg x).trans hx
  have hb0 (y : Y) : 0 ≤ b y := (mul_nonneg (sq_nonneg _)
    (mul_nonneg (nonneg_of_mem_Icc_mul_exp (hm y) (hh y)) (by positivity))).trans (hb y)
  refine continuous_integral_integral_glmParam (T := ℝ × ℝ × ℝ × ℝ) (b := b) hB0
    (G := fun y a p => glmEntropyDeriv μ (h y) a.1 a.2.1 a.2.2.1 a.2.2.2 p)
    (A := fun a => 2 * (Fintype.card κ * (|a.1| * (Fintype.card ι * B ^ 2) + |a.2.1| +
      |a.2.2.2|) + |a.2.2.1| * (Fintype.card ι * B ^ 2))) (by fun_prop) (fun a => by positivity)
    hb0 hi (fun a => measurable_glmEntropyDeriv hhm H _ _ _ _)
    (fun y => continuous_glmEntropyDeriv hB (H y) (hm y) (hh y)) fun y a p => ?_
  refine (abs_glmEntropyDeriv_le hB (H y) (hm y) (hh y) p _ _ _ _).trans ?_
  gcongr
  exact hb y

/-- **The free entropy is continuous** in the standard deviations `φ`, `c`, `d`, `σ`, which may
vanish. -/
theorem continuous_integral_integral_mul_log_glm (hB : ∀ᵐ x ∂μ, |x| ≤ B)
    (hhm : Measurable (Function.uncurry h)) (hhc : ∀ y, Continuous (h y)) (hm : ∀ y, 0 < m y)
    (hh : ∀ y u, h y u ∈ Icc (m y * exp u.2) (M y * exp u.2))
    (hb : ∀ y, M y * (1 + |log (m y)| + |log (M y)|) ≤ b y) (hi : Integrable b ν) :
    Continuous fun v : ℝ × ℝ × ℝ × ℝ => ∫ y, ∫ g : (κ × ι) ⊕ κ ⊕ ι → ℝ,
      glmPartition μ (h y) (glmParam v.1 v.2.1 v.2.2.1 v.2.2.2 g) *
        log (glmPartition μ (h y) (glmParam v.1 v.2.1 v.2.2.1 v.2.2.2 g))
          ∂(Measure.pi fun _ => gaussianReal 0 1) ∂ν := by
  have hB0 : 0 ≤ B := hB.exists.elim fun x hx => (abs_nonneg x).trans hx
  have hM (y : Y) := nonneg_of_mem_Icc_mul_exp (hm y) (hh y)
  have hp (y : Y) (p) := glmPartition_mem_Icc (κ := κ) (ι := ι) hB (hhc y) (hm y).le (hM y) (hh y) p
  have hZm := measurable_uncurry_glmPartition (κ := κ) (ι := ι) (μ := μ) hhm
  have hZ0 (y : Y) (p) := (mul_pos (hm y) (exp_pos _)).trans_le (hp y p).1
  refine (continuous_integral_integral_glmParam (T := Unit) (b := b) hB0
    (G := fun y _ p => glmPartition μ (h y) p * log (glmPartition μ (h y) p)) (A := fun _ => 2)
    continuous_const (fun _ => zero_le_two)
    (fun y => (mul_nonneg (hM y) (by positivity)).trans (hb y)) hi (fun _ => hZm.mul hZm.log)
    (fun y => ?_) fun y _ p => ?_).comp (.prodMk_right ())
  · have hZ := (continuous_glmPartition (κ := κ) (ι := ι) hB (hhc y) (hm y) (hh y)).comp
      (continuous_snd (X := Unit))
    exact hZ.mul (hZ.log fun z => (hZ0 y _).ne')
  · rw [abs_mul, abs_of_pos (hZ0 y p)]
    refine ((mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_two) (hZ0 y p).le).trans
      (mul_two_add_abs_log_le (hm y) (glmSideBound_nonneg hB0 _) (hp y p))).trans ?_
    gcongr
    exact hb y

end Observations

end ProbabilityTheory
