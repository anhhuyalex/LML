/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.IntegrationByParts.GaussianVector
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Probability.Distributions.Gaussian.Pi
public import LeanMachineLearning.ForMathlib.Analysis.Calculus.LogBoundedDeriv
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# The linear statistics of an interpolating generalized linear model

In the adaptive interpolation for a generalized linear model the hidden variables are the signal `x`
and a standard Gaussian vector `w`. The observation `k` has the density `f (y k)` at
`∑ i, Φ k i * x i + V k + σ * w k`, and the side channel has the density `exp` of
`∑ i, Y i * x i - b * ∑ i, x i ^ 2 / 2`. Here `Φ`, `V` and `Y` are Gaussian, `σ` is a standard
deviation and `b` is the strength of the side channel. All these statistics are linear in
`((σ, b), (Φ, V, Y))`. This file defines the linear map for given hidden variables and shows that
its norm has all exponential moments if the signal is bounded. So the derivative of the mean free
entropy along the interpolation is given by
`ProbabilityTheory.hasDerivAt_integral_mul_log_mixture_mul`.

## Main declarations

* `ProbabilityTheory.glmStatistic`
* `ProbabilityTheory.glmParam`, `ProbabilityTheory.glmPartition`: the Gaussian parameters and the
  partition function of the interpolating model.
* `Continuous.glmStatistic_apply`, `Measurable.glmStatistic_apply`, `Continuous.glmParam`,
  `Measurable.glmParam`: joint continuity and measurability, for `fun_prop`.
* `ProbabilityTheory.glmEntropyDeriv`: the integrand of the derivative of the free entropy.
* `ProbabilityTheory.norm_glmStatistic_le`
* `ProbabilityTheory.integrable_exp_mul_norm_glmStatistic`
* `ProbabilityTheory.hasLogBoundedDerivs_prod_mul_exp`

## References

* J. Barbier, F. Krzakala, N. Macris, L. Miolane and L. Zdeborová, *Optimal errors and phase
  transitions in high-dimensional generalized linear models*, PNAS (2019), arXiv:1708.03395,
  Section 4.
-/

@[expose] public section

open MeasureTheory Real

namespace ProbabilityTheory

variable {κ ι : Type*} [Fintype κ] [Fintype ι]

/-- The directions in which the likelihood is differentiated are unit vectors. -/
theorem norm_single_prod_zero {κ : Type*} [Fintype κ] [DecidableEq κ] (k : κ) :
    ‖((Pi.single k 1 : κ → ℝ), (0 : ℝ))‖ = 1 := by
  simp [Prod.norm_def, Pi.norm_single]

/-- The linear statistics of an interpolating generalized linear model for the hidden variables `x`
and `w`, as a linear map of the parameters `((σ, b), y)`. The Gaussian vector `y` consists of the
design `Φ`, the known part `V` of the noise and the observation `Y` of the side channel. The first
component is `Φ x + V + σ w`, and the second one is `Y ⬝ x - b |x|² / 2`. -/
noncomputable def glmStatistic (x : ι → ℝ) (w : κ → ℝ) :
    (ℝ × ℝ) × ((κ × ι) ⊕ κ ⊕ ι → ℝ) →L[ℝ] (κ → ℝ) × ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun p => (fun k => ∑ i, p.2 (.inl (k, i)) * x i + p.2 (.inr (.inl k)) + p.1.1 * w k,
        ∑ i, p.2 (.inr (.inr i)) * x i - p.1.2 * (∑ i, x i ^ 2) / 2)
      map_add' := fun p q => by
        ext <;> simp [add_mul, Finset.sum_add_distrib] <;> ring
      map_smul' := fun c p => by
        ext <;> simp [← Finset.mul_sum, mul_assoc] <;> ring }

theorem glmStatistic_apply (x : ι → ℝ) (w : κ → ℝ) (p : (ℝ × ℝ) × ((κ × ι) ⊕ κ ⊕ ι → ℝ)) :
    glmStatistic x w p =
      (fun k => ∑ i, p.2 (.inl (k, i)) * x i + p.2 (.inr (.inl k)) + p.1.1 * w k,
        ∑ i, p.2 (.inr (.inr i)) * x i - p.1.2 * (∑ i, x i ^ 2) / 2) := by
  simp [glmStatistic]

/-- The statistics depend continuously on the hidden variables. -/
theorem continuous_glmStatistic :
    Continuous fun ξ : (ι → ℝ) × (κ → ℝ) => glmStatistic ξ.1 ξ.2 := by
  refine continuous_clm_apply.2 fun p => ?_
  simp only [glmStatistic_apply]
  fun_prop

/-- The statistics depend continuously on the hidden variables and the parameters jointly. -/
@[fun_prop]
theorem _root_.Continuous.glmStatistic_apply {X : Type*} [TopologicalSpace X] {x : X → ι → ℝ}
    {w : X → κ → ℝ} {p : X → (ℝ × ℝ) × ((κ × ι) ⊕ κ ⊕ ι → ℝ)} (hx : Continuous x)
    (hw : Continuous w) (hp : Continuous p) :
    Continuous fun z => glmStatistic (x z) (w z) (p z) := by
  simp only [ProbabilityTheory.glmStatistic_apply]
  fun_prop

/-- The statistics are measurable in the hidden variables and the parameters jointly. -/
@[fun_prop]
theorem _root_.Measurable.glmStatistic_apply {X : Type*} [MeasurableSpace X] {x : X → ι → ℝ}
    {w : X → κ → ℝ} {p : X → (ℝ × ℝ) × ((κ × ι) ⊕ κ ⊕ ι → ℝ)} (hx : Measurable x)
    (hw : Measurable w) (hp : Measurable p) :
    Measurable fun z => glmStatistic (x z) (w z) (p z) := by
  simp only [ProbabilityTheory.glmStatistic_apply]
  fun_prop

/-- A linear combination of coordinates of a vector is at most its norm times the sum of the
absolute values of the coefficients. -/
private theorem abs_sum_mul_le {J : Type*} [Fintype J] (y : J → ℝ) (e : ι → J) (x : ι → ℝ) :
    |∑ i, y (e i) * x i| ≤ ‖y‖ * ∑ i, |x i| := by
  rw [Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (norm_le_pi_norm y (e i)) (abs_nonneg _)

/-- On the Gaussian parameters the norm of the statistics is at most `1 + ∑ i, |x i|`. -/
theorem norm_glmStatistic_zero_le (x : ι → ℝ) (w : κ → ℝ) (y : (κ × ι) ⊕ κ ⊕ ι → ℝ) :
    ‖glmStatistic x w (0, y)‖ ≤ (1 + ∑ i, |x i|) * ‖y‖ := by
  have hx : 0 ≤ ∑ i, |x i| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  rw [glmStatistic_apply]
  refine max_le ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun k => ?_) ?_
  · have h1 := abs_sum_mul_le y (fun i => .inl (k, i)) x
    have h2 := norm_le_pi_norm y (.inr (.inl k))
    simp only [Prod.fst_zero, zero_mul, add_zero, Real.norm_eq_abs] at h2 ⊢
    linarith [abs_add_le (∑ i, y (.inl (k, i)) * x i) (y (.inr (.inl k)))]
  · have h1 := abs_sum_mul_le y (fun i => .inr (.inr i)) x
    simp only [Prod.snd_zero, zero_mul, zero_div, sub_zero, Real.norm_eq_abs]
    linarith [norm_nonneg y]

/-- The norm of the statistics grows at most linearly in the Gaussian hidden variable. -/
theorem norm_glmStatistic_le (x : ι → ℝ) (w : κ → ℝ) :
    ‖glmStatistic x w‖ ≤ 1 + ∑ i, |x i| + (∑ i, x i ^ 2) / 2 + ∑ k, |w k| := by
  have hx : 0 ≤ ∑ i, |x i| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hw : 0 ≤ ∑ k, |w k| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hx2 : 0 ≤ ∑ i, x i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun p => ?_
  have hp1 : ‖p.1‖ ≤ ‖p‖ := norm_fst_le p
  have h0 : ‖glmStatistic x w (p.1, 0)‖ ≤ ((∑ i, x i ^ 2) / 2 + ∑ k, |w k|) * ‖p.1‖ := by
    rw [glmStatistic_apply]
    refine max_le ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun k => ?_) ?_
    · have h1 : |w k| ≤ ∑ k, |w k| :=
        Finset.single_le_sum (f := fun k => |w k|) (fun _ _ => abs_nonneg _) (Finset.mem_univ k)
      have h2 : |p.1.1| ≤ ‖p.1‖ := norm_fst_le p.1
      simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, zero_add, norm_mul,
        Real.norm_eq_abs]
      nlinarith [mul_le_mul h2 h1 (abs_nonneg _) (norm_nonneg _), mul_nonneg hx2 (norm_nonneg p.1)]
    · have h2 : |p.1.2| ≤ ‖p.1‖ := norm_snd_le p.1
      simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, zero_sub, norm_neg, norm_div,
        norm_mul, Real.norm_eq_abs, abs_of_nonneg hx2, abs_two]
      nlinarith [mul_le_mul_of_nonneg_right h2 hx2, mul_nonneg hw (norm_nonneg p.1)]
  have h1 := norm_glmStatistic_zero_le x w p.2
  have hsplit : glmStatistic x w p = glmStatistic x w (p.1, 0) + glmStatistic x w (0, p.2) := by
    rw [← map_add]
    simp
  calc ‖glmStatistic x w p‖
      ≤ ((∑ i, x i ^ 2) / 2 + ∑ k, |w k|) * ‖p.1‖ + (1 + ∑ i, |x i|) * ‖p.2‖ := by
        rw [hsplit]
        exact (norm_add_le _ _).trans (add_le_add h0 h1)
    _ ≤ ((∑ i, x i ^ 2) / 2 + ∑ k, |w k|) * ‖p‖ + (1 + ∑ i, |x i|) * ‖p‖ := by
        gcongr
        exact norm_snd_le p
    _ = _ := by ring

/-- The likelihood of the interpolating model as a function of the statistics. If the density of
every observation has logarithmically bounded derivatives, then so does their product with the
density of the side channel. -/
theorem hasLogBoundedDerivs_prod_mul_exp {f : κ → ℝ → ℝ} {C : κ → ℝ}
    (hf : ∀ k, HasLogBoundedDerivs (f k) (C k)) :
    HasLogBoundedDerivs (fun u : (κ → ℝ) × ℝ => (∏ k, f k (u.1 k)) * exp u.2)
      ((5 * ∏ k, (1 + 4 * C k) - 1) / 2) := by
  have h1 {L : (κ → ℝ) × ℝ →L[ℝ] ℝ} (hL : ‖L‖ ≤ 1) : ‖L‖ + ‖L‖ ^ 2 ≤ 2 := by
    nlinarith [norm_nonneg L]
  have h2 (k : κ) : HasLogBoundedDerivs (fun u : (κ → ℝ) × ℝ => f k (u.1 k)) (2 * C k) := by
    have hL : ‖(ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : κ => ℝ) k).comp
        (ContinuousLinearMap.fst ℝ (κ → ℝ) ℝ)‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u => by
        simpa using (norm_le_pi_norm u.1 k).trans (norm_fst_le u)
    exact ((hf k).comp_clm _).mono ((mul_le_mul_of_nonneg_left (h1 hL) (hf k).nonneg).trans_eq
      (mul_comm _ _))
  have h3 : HasLogBoundedDerivs (fun u : (κ → ℝ) × ℝ => exp u.2) 2 :=
    (hasLogBoundedDerivs_exp_clm (ContinuousLinearMap.snd ℝ (κ → ℝ) ℝ)).mono
      (h1 (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u => by
        simpa using norm_snd_le u))
  convert (HasLogBoundedDerivs.prod Finset.univ fun k _ => h2 k).mul h3 using 1
  simp only [← mul_assoc]
  norm_num
  ring

variable {μ : Measure ℝ} {B : ℝ}

/-- The sum of the squares of numbers with absolute value at most `B`. -/
theorem sum_sq_le_card_mul_sq {ι : Type*} [Fintype ι] {x : ι → ℝ} {B : ℝ} (hx : ∀ i, |x i| ≤ B) :
    ∑ i, x i ^ 2 ≤ Fintype.card ι * B ^ 2 :=
  (Finset.sum_le_card_nsmul _ _ (B ^ 2) fun i _ => sq_le_sq' (abs_le.1 (hx i)).1
    (abs_le.1 (hx i)).2).trans_eq (by simp)

omit [Fintype κ] in
/-- The coordinates of a signal with a bounded law are bounded almost surely. -/
theorem ae_forall_abs_eval_fst_le [SigmaFinite μ] (hB : ∀ᵐ x ∂μ, |x| ≤ B) {ν : Measure (κ → ℝ)} :
    ∀ᵐ ξ ∂(Measure.pi fun _ : ι => μ).prod ν, ∀ i, |ξ.1 i| ≤ B :=
  Measure.quasiMeasurePreserving_fst.ae (ae_all_iff.2 fun i =>
    (Measure.quasiMeasurePreserving_eval (fun _ : ι => μ) i).ae hB)

/-- If the coordinates of the signal are bounded by `B`, then almost surely the statistics are
bounded by `1 + n * B` on the Gaussian parameters. -/
theorem ae_norm_glmStatistic_zero_le [SigmaFinite μ] (hB : ∀ᵐ x ∂μ, |x| ≤ B)
    {ν : Measure (κ → ℝ)} :
    ∀ᵐ ξ ∂(Measure.pi fun _ : ι => μ).prod ν, ∀ y,
      ‖glmStatistic ξ.1 ξ.2 (0, y)‖ ≤ (1 + Fintype.card ι * B) * ‖y‖ := by
  filter_upwards [ae_forall_abs_eval_fst_le hB] with ξ hξ y
  refine (norm_glmStatistic_zero_le _ _ y).trans
    (mul_le_mul_of_nonneg_right (add_le_add_right ?_ 1) (norm_nonneg y))
  exact (Finset.sum_le_card_nsmul _ _ B fun i _ => hξ i).trans_eq (by simp)

/-- **Exponential moments of the statistics.** If the signal has a bounded law and the other hidden
variable is standard Gaussian, then the norm of the statistics has all exponential moments. -/
theorem integrable_exp_mul_norm_glmStatistic [IsProbabilityMeasure μ] (hB : ∀ᵐ x ∂μ, |x| ≤ B)
    (c : ℝ) : Integrable (fun ξ : (ι → ℝ) × (κ → ℝ) => exp (c * ‖glmStatistic ξ.1 ξ.2‖))
      ((Measure.pi fun _ => μ).prod (Measure.pi fun _ => gaussianReal 0 1)) := by
  have hG : HasGaussianLaw (fun w : κ → ℝ => fun k => w k)
      (Measure.pi fun _ : κ => gaussianReal 0 1) := IsGaussian.hasGaussianLaw_id
  have hw : Integrable (fun w : κ → ℝ => exp (|c| * ∑ k, |w k|))
      (Measure.pi fun _ => gaussianReal 0 1) :=
    integrable_comp_of_exp_growth hG (F := fun w => exp (|c| * ∑ k, |w k|))
      (by fun_prop) (C := 1) (c := |c|) fun w => by rw [abs_of_pos (exp_pos _), one_mul]
  have hc := continuous_glmStatistic (κ := κ) (ι := ι)
  refine ((hw.comp_snd (Measure.pi fun _ : ι => μ)).const_mul
    (exp (|c| * (1 + Fintype.card ι * B + Fintype.card ι * B ^ 2 / 2)))).mono'
    (by fun_prop : Continuous _).aestronglyMeasurable ?_
  filter_upwards [ae_forall_abs_eval_fst_le hB] with ξ hξ
  have h1 : ∑ i, |ξ.1 i| ≤ Fintype.card ι * B :=
    (Finset.sum_le_card_nsmul _ _ B fun i _ => hξ i).trans_eq (by simp)
  have h2 : ∑ i, ξ.1 i ^ 2 ≤ Fintype.card ι * B ^ 2 :=
    (Finset.sum_le_card_nsmul _ _ (B ^ 2) fun i _ => sq_le_sq' (abs_le.1 (hξ i)).1
      (abs_le.1 (hξ i)).2).trans_eq (by simp)
  rw [Real.norm_of_nonneg (exp_pos _).le, ← exp_add, ← mul_add]
  refine exp_le_exp.2 ((mul_le_mul_of_nonneg_right (le_abs_self c) (norm_nonneg _)).trans
    (mul_le_mul_of_nonneg_left ?_ (abs_nonneg c)))
  linarith [norm_glmStatistic_le ξ.1 ξ.2]

/-- The parameters of the interpolating model in terms of standard Gaussian variables `g`. The
entries of the design, of the known part of the noise and of the side channel have the standard
deviations `φ`, `c` and `d`, the hidden part of the noise has the standard deviation `σ`, and the
strength of the side channel is `d ^ 2`. -/
def glmParam (φ c d σ : ℝ) (g : (κ × ι) ⊕ κ ⊕ ι → ℝ) : (ℝ × ℝ) × ((κ × ι) ⊕ κ ⊕ ι → ℝ) :=
  ((σ, d ^ 2), fun j => Sum.elim (fun _ => φ) (Sum.elim (fun _ => c) fun _ => d) j * g j)

omit [Fintype κ] [Fintype ι] in
theorem glmParam_def (φ c d σ : ℝ) (g : (κ × ι) ⊕ κ ⊕ ι → ℝ) : glmParam φ c d σ g =
    ((σ, d ^ 2), fun j => Sum.elim (fun _ => φ) (Sum.elim (fun _ => c) fun _ => d) j * g j) := rfl

omit [Fintype κ] [Fintype ι] in
/-- The parameters are continuous in the standard deviations and the Gaussian variables. -/
@[fun_prop]
theorem _root_.Continuous.glmParam {X : Type*} [TopologicalSpace X] {φ c d σ : X → ℝ}
    {g : X → (κ × ι) ⊕ κ ⊕ ι → ℝ} (hφ : Continuous φ) (hc : Continuous c) (hd : Continuous d)
    (hσ : Continuous σ) (hg : Continuous g) :
    Continuous fun z => glmParam (φ z) (c z) (d z) (σ z) (g z) := by
  simp only [glmParam_def]
  refine .prodMk (by fun_prop) (continuous_pi fun j => ?_)
  rcases j with j | j | j <;> simp only [Sum.elim_inl, Sum.elim_inr] <;> fun_prop

omit [Fintype κ] [Fintype ι] in
/-- The parameters are measurable in the standard deviations and the Gaussian variables. -/
@[fun_prop]
theorem _root_.Measurable.glmParam {X : Type*} [MeasurableSpace X] {φ c d σ : X → ℝ}
    {g : X → (κ × ι) ⊕ κ ⊕ ι → ℝ} (hφ : Measurable φ) (hc : Measurable c) (hd : Measurable d)
    (hσ : Measurable σ) (hg : Measurable g) :
    Measurable fun z => glmParam (φ z) (c z) (d z) (σ z) (g z) := by
  simp only [glmParam_def]
  refine .prodMk (by fun_prop) (.of_eval fun j => ?_)
  rcases j with j | j | j <;> simp only [Sum.elim_inl, Sum.elim_inr] <;> fun_prop

/-- The partition function of the interpolating model with the parameters `p`: the mean of the
likelihood `h` of the statistics over the hidden variables. The coordinates of the signal are
independent with the law `μ`, and the hidden part of the noise is standard Gaussian. -/
noncomputable def glmPartition (μ : Measure ℝ) (h : (κ → ℝ) × ℝ → ℝ)
    (p : (ℝ × ℝ) × ((κ × ι) ⊕ κ ⊕ ι → ℝ)) : ℝ :=
  ∫ ξ : (ι → ℝ) × (κ → ℝ), h (glmStatistic ξ.1 ξ.2 p)
    ∂(Measure.pi fun _ => μ).prod (Measure.pi fun _ => gaussianReal 0 1)

theorem glmPartition_def (μ : Measure ℝ) (h : (κ → ℝ) × ℝ → ℝ)
    (p : (ℝ × ℝ) × ((κ × ι) ⊕ κ ⊕ ι → ℝ)) :
    glmPartition μ h p = ∫ ξ : (ι → ℝ) × (κ → ℝ), h (glmStatistic ξ.1 ξ.2 p)
      ∂(Measure.pi fun _ => μ).prod (Measure.pi fun _ => gaussianReal 0 1) := rfl

local notation "𝒫[" μ "]" => Measure.prod (Measure.pi fun _ : ι => μ)
  (Measure.pi fun _ : κ => gaussianReal 0 1)

/-- The integrand of the derivative of the mean of `Z * log Z`, where `Z` is the partition function
of the interpolating model. The numbers `α`, `γ`, `δ` and `θ` are half the derivatives of the
variances of the design, of the known part of the noise, of the side channel and of the hidden part
of the noise. The first term is a mean over two replicas, and the second one contains the
derivative of the variance of the input of an observation. -/
noncomputable def glmEntropyDeriv [DecidableEq κ] (μ : Measure ℝ) (h : (κ → ℝ) × ℝ → ℝ)
    (α γ δ θ : ℝ) (p : (ℝ × ℝ) × ((κ × ι) ⊕ κ ⊕ ι → ℝ)) : ℝ :=
  (α * ∑ k, ∑ i, (∫ ξ, ξ.1 i *
        fderiv ℝ h (glmStatistic ξ.1 ξ.2 p) (Pi.single k 1, 0) ∂𝒫[μ]) ^ 2 +
      γ * ∑ k, (∫ ξ, fderiv ℝ h (glmStatistic ξ.1 ξ.2 p) (Pi.single k 1, 0) ∂𝒫[μ]) ^ 2 +
      δ * ∑ i, (∫ ξ, ξ.1 i * h (glmStatistic ξ.1 ξ.2 p) ∂𝒫[μ]) ^ 2) / glmPartition μ h p +
    (log (glmPartition μ h p) + 1) * ∫ ξ, (α * ∑ i, ξ.1 i ^ 2 + γ + θ) *
      ∑ k, fderiv ℝ (fderiv ℝ h) (glmStatistic ξ.1 ξ.2 p) (Pi.single k 1, 0)
        (Pi.single k 1, 0) ∂𝒫[μ]

theorem glmEntropyDeriv_def [DecidableEq κ] (μ : Measure ℝ) (h : (κ → ℝ) × ℝ → ℝ)
    (α γ δ θ : ℝ) (p : (ℝ × ℝ) × ((κ × ι) ⊕ κ ⊕ ι → ℝ)) :
    glmEntropyDeriv μ h α γ δ θ p =
      (α * ∑ k, ∑ i, (∫ ξ, ξ.1 i *
          fderiv ℝ h (glmStatistic ξ.1 ξ.2 p) (Pi.single k 1, 0) ∂𝒫[μ]) ^ 2 +
        γ * ∑ k, (∫ ξ, fderiv ℝ h (glmStatistic ξ.1 ξ.2 p) (Pi.single k 1, 0) ∂𝒫[μ]) ^ 2 +
        δ * ∑ i, (∫ ξ, ξ.1 i * h (glmStatistic ξ.1 ξ.2 p) ∂𝒫[μ]) ^ 2) / glmPartition μ h p +
      (log (glmPartition μ h p) + 1) * ∫ ξ, (α * ∑ i, ξ.1 i ^ 2 + γ + θ) *
        ∑ k, fderiv ℝ (fderiv ℝ h) (glmStatistic ξ.1 ξ.2 p) (Pi.single k 1, 0)
          (Pi.single k 1, 0) ∂𝒫[μ] := rfl

end ProbabilityTheory
