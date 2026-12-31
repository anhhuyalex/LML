/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Parametric.LogBoundedMixture
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.IntegrationByParts.GaussianPriceMixture
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.IntegrationByParts.GaussianStein
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.GeneralizedLinearModelPath

/-!
# The derivative of the free entropy of an interpolating generalized linear model

For fixed observations the partition function of the interpolating model is
`Z = E h(Φ x + V + σ w, Y ⬝ x - d ^ 2 * |x| ^ 2 / 2)`, where the mean is over the hidden variables
`x` and `w`. The entries of `Φ`, `V` and `Y` are independent centred Gaussian variables with the
standard deviations `φ`, `c` and `d`. We compute the derivative of the mean of `Z log Z` when these
standard deviations and `σ` move. After an integration by parts in `w` the terms of the side channel
that contain `log Z` cancel, and the others combine: they contain the derivative of the variance
`φ ^ 2 * |x| ^ 2 + c ^ 2 + σ ^ 2` of the input of one observation.

## Main results

* `ProbabilityTheory.integral_mul_fderiv_glmStatistic`: integration by parts in `w`.
* `ProbabilityTheory.hasDerivAt_integral_mul_log_glm`: the derivative.

## References

* J. Barbier, F. Krzakala, N. Macris, L. Miolane and L. Zdeborová, *Optimal errors and phase
  transitions in high-dimensional generalized linear models*, PNAS (2019), arXiv:1708.03395,
  Section 4 and Appendix A.5.
-/

public section

open MeasureTheory Filter Real
open scoped Topology

namespace ProbabilityTheory

variable {κ ι : Type*} [Fintype κ] [Fintype ι]

section Statistic

variable [DecidableEq κ] [DecidableEq ι]

/-- The image of a coordinate vector of the design. -/
theorem glmStatistic_single_design (x : ι → ℝ) (w : κ → ℝ) (k : κ) (i : ι) :
    glmStatistic x w (0, Pi.single (.inl (k, i)) 1) = x i • (Pi.single k 1, 0) := by
  rw [glmStatistic_apply]
  ext l
  · rcases eq_or_ne l k with rfl | h
    · simp [Pi.single_apply]
    · simp [h]
  · simp

/-- The image of a coordinate vector of the known part of the noise. -/
theorem glmStatistic_single_noise (x : ι → ℝ) (w : κ → ℝ) (k : κ) :
    glmStatistic x w (0, Pi.single (.inr (.inl k)) 1) = (Pi.single k 1, 0) := by
  rw [glmStatistic_apply]
  ext l <;> simp [Pi.single_apply]

/-- The image of a coordinate vector of the side channel. -/
theorem glmStatistic_single_side (x : ι → ℝ) (w : κ → ℝ) (i : ι) :
    glmStatistic x w (0, Pi.single (.inr (.inr i)) 1) = x i • (0, 1) := by
  rw [glmStatistic_apply]
  ext l <;> simp [Pi.single_apply]

omit [DecidableEq ι] in
/-- The image of the parameters `σ` and `b`. -/
theorem glmStatistic_zero_right (x : ι → ℝ) (w : κ → ℝ) (σ b : ℝ) :
    glmStatistic x w ((σ, b), 0) =
      ∑ k, (σ * w k) • (Pi.single k 1, 0) - (b * (∑ i, x i ^ 2) / 2) • (0, 1) := by
  rw [glmStatistic_apply]
  ext l <;> simp [Prod.fst_sum, Prod.snd_sum, Pi.single_apply]

omit [DecidableEq ι] in
/-- The statistics are affine in each coordinate of the Gaussian hidden variable. -/
theorem glmStatistic_update (x : ι → ℝ) (w : κ → ℝ) (k : κ) (r : ℝ)
    (p : (ℝ × ℝ) × ((κ × ι) ⊕ κ ⊕ ι → ℝ)) :
    glmStatistic x (Function.update w k r) p =
      glmStatistic x w p + (p.1.1 * (r - w k)) • (Pi.single k 1, 0) := by
  simp only [glmStatistic_apply]
  ext l
  · rcases eq_or_ne l k with rfl | h
    · simp
      ring
    · simp [h]
  · simp

omit [DecidableEq κ] [DecidableEq ι] in
/-- The Gaussian hidden variable is bounded by the norm of the statistics. -/
theorem abs_le_norm_glmStatistic (x : ι → ℝ) (w : κ → ℝ) (k : κ) : |w k| ≤ ‖glmStatistic x w‖ := by
  have h := (glmStatistic x w).le_opNorm ((1, 0), 0)
  have h1 : ‖(((1 : ℝ), (0 : ℝ)), (0 : (κ × ι) ⊕ κ ⊕ ι → ℝ))‖ = 1 := by simp [Prod.norm_def]
  rw [h1, mul_one, glmStatistic_apply] at h
  refine le_trans ?_ ((norm_fst_le _).trans h)
  simpa using norm_le_pi_norm (fun k => (1 : ℝ) * w k) k

end Statistic

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {B C : ℝ} {h : (κ → ℝ) × ℝ → ℝ}

local notation "𝒫" => Measure.prod (Measure.pi fun _ : ι => μ)
  (Measure.pi fun _ : κ => gaussianReal 0 1)

/-- A bounded function of the signal times a function that is at most `C * h`, up to a factor that
grows at most like the exponential of the statistics, is integrable. -/
private theorem integrable_mul_of_abs_le (hB : ∀ᵐ x ∂μ, |x| ≤ B) (H : HasLogBoundedDerivs h C)
    (p : (ℝ × ℝ) × ((κ × ι) ⊕ κ ⊕ ι → ℝ)) {q : (ι → ℝ) → ℝ} (hq : Continuous q) {M : ℝ}
    (hqM : ∀ᵐ ξ ∂𝒫, |q ξ.1| ≤ M) {v : (ι → ℝ) × (κ → ℝ) → ℝ} (hv : Continuous v) {K : ℝ}
    (hvK : ∀ ξ, |v ξ| ≤ K * (h (glmStatistic ξ.1 ξ.2 p) * exp (1 * ‖glmStatistic ξ.1 ξ.2‖))) :
    Integrable (fun ξ => q ξ.1 * v ξ) 𝒫 := by
  have hi := integrable_comp_clm_mul_exp H.differentiable H.pos H.norm_fderiv_le
    (continuous_glmStatistic (κ := κ) (ι := ι)).aestronglyMeasurable
    (integrable_exp_mul_norm_glmStatistic hB) p 1
  refine (hi.const_mul (M * K)).mono'
    ((hq.comp continuous_fst).mul hv).aestronglyMeasurable (hqM.mono fun ξ hξ => ?_)
  rw [norm_mul, mul_assoc]
  exact mul_le_mul hξ (hvK ξ) (abs_nonneg _) ((abs_nonneg _).trans hξ)

/-- The functions of the hidden variables in the derivative are continuous. -/
private theorem continuous_fderiv_glmStatistic (H : HasLogBoundedDerivs h C)
    (p : (ℝ × ℝ) × ((κ × ι) ⊕ κ ⊕ ι → ℝ)) (e : (κ → ℝ) × ℝ) :
    Continuous (fun ξ : (ι → ℝ) × (κ → ℝ) => h (glmStatistic ξ.1 ξ.2 p)) ∧
      Continuous (fun ξ : (ι → ℝ) × (κ → ℝ) => fderiv ℝ h (glmStatistic ξ.1 ξ.2 p) e) ∧
      Continuous (fun ξ : (ι → ℝ) × (κ → ℝ) =>
        fderiv ℝ (fderiv ℝ h) (glmStatistic ξ.1 ξ.2 p) e e) := by
  have hs : Continuous fun ξ : (ι → ℝ) × (κ → ℝ) => glmStatistic ξ.1 ξ.2 p :=
    continuous_clm_apply.1 continuous_glmStatistic p
  have h1 : ContDiff ℝ 1 (fderiv ℝ h) := H.contDiff.fderiv_right le_rfl
  exact ⟨H.contDiff.continuous.comp hs, (h1.continuous.comp hs).clm_apply continuous_const,
    (((h1.continuous_fderiv one_ne_zero).comp hs).clm_apply continuous_const).clm_apply
      continuous_const⟩

/-- The first two derivatives in the direction of a unit vector are bounded by the function. -/
private theorem abs_fderiv_apply_le (H : HasLogBoundedDerivs h C) (u : (κ → ℝ) × ℝ)
    {e : (κ → ℝ) × ℝ} (he : ‖e‖ ≤ 1) :
    |fderiv ℝ h u e| ≤ C * h u ∧ |fderiv ℝ (fderiv ℝ h) u e e| ≤ C * h u := by
  have h0 : 0 ≤ C * h u := mul_nonneg H.nonneg (H.pos u).le
  refine ⟨((fderiv ℝ h u).le_opNorm e).trans ?_,
    ((fderiv ℝ (fderiv ℝ h) u).le_opNorm₂ e e).trans ?_⟩
  · exact (mul_le_mul (H.norm_fderiv_le u) he (norm_nonneg _) h0).trans_eq (mul_one _)
  · refine (mul_le_mul (mul_le_mul (H.norm_fderiv_fderiv_le u) he (norm_nonneg _) h0) he
      (norm_nonneg _) (by positivity)).trans_eq (by ring)

omit [Fintype ι] in
private theorem norm_single_prod_zero [DecidableEq κ] (k : κ) :
    ‖((Pi.single k 1 : κ → ℝ), (0 : ℝ))‖ = 1 := by
  simp [Prod.norm_def, Pi.norm_single]

/-- The derivative of a partial derivative along the same direction. -/
private theorem hasDerivAt_fderiv_apply_add_smul {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {h : F → ℝ} (hd : Differentiable ℝ (fderiv ℝ h)) (u e : F) (s r₀ : ℝ) :
    HasDerivAt (fun r => fderiv ℝ h (u + (s * (r - r₀)) • e) e)
      (s * fderiv ℝ (fderiv ℝ h) u e e) r₀ := by
  have h1 : HasDerivAt (fun r => u + (s * (r - r₀)) • e) (s • e) r₀ := by
    simpa using ((((hasDerivAt_id r₀).sub_const r₀).const_mul s).smul_const e).const_add u
  have h2 := (hd (u + (s * (r₀ - r₀)) • e)).hasFDerivAt.comp_hasDerivAt r₀ h1
  simpa using h2.clm_apply (hasDerivAt_const r₀ e)

/-- Integrability of the terms of the derivative, for a fixed value of the other variables. -/
private theorem integrable_glm_terms [DecidableEq κ] (hB : ∀ᵐ x ∂μ, |x| ≤ B)
    (H : HasLogBoundedDerivs h C) (p : (ℝ × ℝ) × ((κ × ι) ⊕ κ ⊕ ι → ℝ)) (k : κ) :
    Integrable (fun ξ => ξ.2 k * fderiv ℝ h (glmStatistic ξ.1 ξ.2 p) (Pi.single k 1, 0)) 𝒫 ∧
      ∀ {q : (ι → ℝ) → ℝ}, Continuous q → ∀ {M : ℝ}, (∀ᵐ ξ ∂𝒫, |q ξ.1| ≤ M) →
        Integrable (fun ξ => q ξ.1 * fderiv ℝ (fderiv ℝ h) (glmStatistic ξ.1 ξ.2 p)
          (Pi.single k 1, 0) (Pi.single k 1, 0)) 𝒫 := by
  have he := (norm_single_prod_zero k).le
  have hc := continuous_fderiv_glmStatistic (ι := ι) H p (Pi.single k 1, 0)
  refine ⟨?_, fun hq M hM => integrable_mul_of_abs_le hB H p hq hM hc.2.2 (K := C) fun ξ =>
    (abs_fderiv_apply_le H _ he).2.trans (mul_le_mul_of_nonneg_left (le_mul_of_one_le_right
      (H.pos _).le (one_le_exp (by positivity))) H.nonneg)⟩
  have h1 := integrable_mul_of_abs_le (μ := μ) hB H p (q := fun _ => 1) continuous_const
    (M := 1) (by simp) (v := fun ξ => ξ.2 k *
      fderiv ℝ h (glmStatistic ξ.1 ξ.2 p) (Pi.single k 1, 0))
    (((continuous_apply k).comp continuous_snd).mul hc.2.1) (K := C) fun ξ => by
      rw [abs_mul, mul_comm (h _), mul_left_comm]
      refine mul_le_mul ((abs_le_norm_glmStatistic ξ.1 ξ.2 k).trans ?_)
        (abs_fderiv_apply_le H _ he).1 (abs_nonneg _) (exp_pos _).le
      linarith [add_one_le_exp (1 * ‖glmStatistic ξ.1 ξ.2‖)]
  simpa using h1

/-- If the partial derivative of `h` in the direction `e` is `h`, then the mixed second derivatives
with `e` are the first derivatives. -/
private theorem fderiv_fderiv_apply_of_fderiv_apply_eq {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {h : F → ℝ} {e : F} (hd : Differentiable ℝ (fderiv ℝ h))
    (he : ∀ u, fderiv ℝ h u e = h u) (u v : F) :
    fderiv ℝ (fderiv ℝ h) u v e = fderiv ℝ h u v := by
  have h1 := ((hd u).hasFDerivAt.clm_apply (hasFDerivAt_const e u)).fderiv
  rw [funext he] at h1
  simpa using (congrArg (fun L => L v) h1).symm

/-- **Integration by parts in the hidden noise.** -/
theorem integral_mul_fderiv_glmStatistic [DecidableEq κ] (hB : ∀ᵐ x ∂μ, |x| ≤ B)
    (H : HasLogBoundedDerivs h C) (p : (ℝ × ℝ) × ((κ × ι) ⊕ κ ⊕ ι → ℝ)) (k : κ) :
    ∫ ξ, ξ.2 k * fderiv ℝ h (glmStatistic ξ.1 ξ.2 p) (Pi.single k 1, 0) ∂𝒫 =
      p.1.1 * ∫ ξ, fderiv ℝ (fderiv ℝ h) (glmStatistic ξ.1 ξ.2 p) (Pi.single k 1, 0)
        (Pi.single k 1, 0) ∂𝒫 := by
  have hi := integrable_glm_terms (μ := μ) (ι := ι) hB H p k
  rw [← integral_const_mul]
  refine integral_snd_apply_mul_prod_pi_stdGaussian_eq _ k (fun x w => ?_) hi.1 ?_
  · simp only [glmStatistic_update]
    exact hasDerivAt_fderiv_apply_add_smul H.differentiable_fderiv _ _ _ _
  · simpa using (hi.2 (q := fun _ => 1) continuous_const (M := 1) (by simp)).const_mul p.1.1

/-- The square of the norm of a bounded signal is bounded. -/
private theorem ae_abs_sum_sq_le (hB : ∀ᵐ x ∂μ, |x| ≤ B) :
    (∀ᵐ ξ ∂𝒫, |∑ i, ξ.1 i ^ 2| ≤ Fintype.card ι * B ^ 2) ∧
      ∀ i, ∀ᵐ ξ ∂𝒫, |ξ.1 i ^ 2| ≤ B ^ 2 := by
  have h1 : ∀ i, ∀ᵐ ξ ∂𝒫, |ξ.1 i ^ 2| ≤ B ^ 2 := fun i =>
    (ae_forall_abs_eval_fst_le hB).mono fun ξ hξ => by
      rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (hξ i) 2
  refine ⟨(ae_all_iff.2 h1).mono fun ξ hξ => (Finset.abs_sum_le_sum_abs _ _).trans ?_, h1⟩
  exact (Finset.sum_le_card_nsmul _ _ (B ^ 2) fun i _ => hξ i).trans_eq (by simp)

/-- Linearity of the integral for the terms with `log Z` in the derivative. Here `W k` is the term
that is integrated by parts, and `L` is the derivative in the parameters `σ` and `b`. -/
private theorem integral_combine_second_order {X : Type*} [MeasurableSpace X] {Q : Measure X}
    {S H₀ L : X → ℝ} {D W : κ → X → ℝ} (hD : ∀ k, Integrable (D k) Q)
    (hSD : ∀ k, Integrable (fun ξ => S ξ * D k ξ) Q) (hW : ∀ k, Integrable (W k) Q)
    (hSH : Integrable (fun ξ => S ξ * H₀ ξ) Q) {α γ δ σ σ' : ℝ}
    (hWD : ∀ k, ∫ ξ, W k ξ ∂Q = σ * ∫ ξ, D k ξ ∂Q)
    (hL : ∀ ξ, L ξ = σ' * ∑ k, W k ξ - δ * (S ξ * H₀ ξ)) :
    α * ∑ k, ∫ ξ, S ξ * D k ξ ∂Q + γ * ∑ k, ∫ ξ, D k ξ ∂Q + δ * ∫ ξ, S ξ * H₀ ξ ∂Q +
      ∫ ξ, L ξ ∂Q = ∫ ξ, (α * S ξ + γ + σ' * σ) * ∑ k, D k ξ ∂Q := by
  have h1 : ∫ ξ, L ξ ∂Q = σ' * ∑ k, ∫ ξ, W k ξ ∂Q - δ * ∫ ξ, S ξ * H₀ ξ ∂Q := by
    simp only [hL]
    rw [integral_sub ((integrable_finsetSum _ fun k _ => hW k).const_mul _) (hSH.const_mul _),
      integral_const_mul, integral_const_mul, integral_finsetSum _ fun k _ => hW k]
  have h2 (ξ : X) : (α * S ξ + γ + σ' * σ) * ∑ k, D k ξ =
      α * ∑ k, S ξ * D k ξ + (γ + σ' * σ) * ∑ k, D k ξ := by
    rw [← Finset.mul_sum]
    ring
  simp only [h1, h2, hWD]
  rw [integral_add ((integrable_finsetSum _ fun k _ => hSD k).const_mul _)
    ((integrable_finsetSum _ fun k _ => hD k).const_mul _)]
  simp only [integral_const_mul]
  rw [integral_finsetSum _ fun k _ => hSD k, integral_finsetSum _ fun k _ => hD k,
    ← Finset.mul_sum]
  ring

/-- The terms with `log Z` in the derivative. The terms of the side channel cancel, and the other
ones contain the derivative of the variance of the input of an observation. -/
private theorem glm_second_order_terms_eq [DecidableEq κ] (hB : ∀ᵐ x ∂μ, |x| ≤ B)
    (H : HasLogBoundedDerivs h C) (hexp : ∀ u, fderiv ℝ h u (0, 1) = h u)
    (p : (ℝ × ℝ) × ((κ × ι) ⊕ κ ⊕ ι → ℝ)) (α γ δ σ' : ℝ) :
    α * ∑ k, ∑ i, ∫ ξ, ξ.1 i ^ 2 * fderiv ℝ (fderiv ℝ h) (glmStatistic ξ.1 ξ.2 p)
        (Pi.single k 1, 0) (Pi.single k 1, 0) ∂𝒫 +
      γ * ∑ k, ∫ ξ, fderiv ℝ (fderiv ℝ h) (glmStatistic ξ.1 ξ.2 p)
        (Pi.single k 1, 0) (Pi.single k 1, 0) ∂𝒫 +
      δ * ∑ i, ∫ ξ, ξ.1 i ^ 2 * h (glmStatistic ξ.1 ξ.2 p) ∂𝒫 +
      ∫ ξ, fderiv ℝ h (glmStatistic ξ.1 ξ.2 p) (glmStatistic ξ.1 ξ.2 ((σ', 2 * δ), 0)) ∂𝒫 =
    ∫ ξ, (α * ∑ i, ξ.1 i ^ 2 + γ + σ' * p.1.1) * ∑ k, fderiv ℝ (fderiv ℝ h)
      (glmStatistic ξ.1 ξ.2 p) (Pi.single k 1, 0) (Pi.single k 1, 0) ∂𝒫 := by
  obtain ⟨hq, hq'⟩ := ae_abs_sum_sq_le (κ := κ) (ι := ι) hB
  have hi (k : κ) := integrable_glm_terms (μ := μ) (ι := ι) hB H p k
  have hD (k : κ) : Integrable (fun ξ => fderiv ℝ (fderiv ℝ h) (glmStatistic ξ.1 ξ.2 p)
      (Pi.single k 1, 0) (Pi.single k 1, 0)) 𝒫 := by
    simpa using (hi k).2 (q := fun _ => 1) continuous_const (M := 1) (by simp)
  have hqD (k : κ) := (hi k).2 (q := fun x => ∑ i, x i ^ 2) (by fun_prop) hq
  have hh {q : (ι → ℝ) → ℝ} (hqc : Continuous q) {M : ℝ} (hM : ∀ᵐ ξ ∂𝒫, |q ξ.1| ≤ M) :
      Integrable (fun ξ => q ξ.1 * h (glmStatistic ξ.1 ξ.2 p)) 𝒫 :=
    integrable_mul_of_abs_le hB H p hqc hM (continuous_fderiv_glmStatistic H p 0).1 (K := 1)
      fun ξ => by
        rw [abs_of_pos (H.pos _), one_mul]
        exact le_mul_of_one_le_right (H.pos _).le (one_le_exp (by positivity))
  have h1 (k : κ) : ∑ i, ∫ ξ, ξ.1 i ^ 2 * fderiv ℝ (fderiv ℝ h) (glmStatistic ξ.1 ξ.2 p)
      (Pi.single k 1, 0) (Pi.single k 1, 0) ∂𝒫 = ∫ ξ, (∑ i, ξ.1 i ^ 2) *
        fderiv ℝ (fderiv ℝ h) (glmStatistic ξ.1 ξ.2 p) (Pi.single k 1, 0)
          (Pi.single k 1, 0) ∂𝒫 := by
    simp only [Finset.sum_mul]
    exact (integral_finsetSum _ fun i _ =>
      (hi k).2 (q := fun x => x i ^ 2) (by fun_prop) (hq' i)).symm
  have h2 : ∑ i, ∫ ξ, ξ.1 i ^ 2 * h (glmStatistic ξ.1 ξ.2 p) ∂𝒫 =
      ∫ ξ, (∑ i, ξ.1 i ^ 2) * h (glmStatistic ξ.1 ξ.2 p) ∂𝒫 := by
    simp only [Finset.sum_mul]
    exact (integral_finsetSum _ fun i _ =>
      hh (q := fun x => x i ^ 2) (by fun_prop) (hq' i)).symm
  simp only [h1, h2]
  refine integral_combine_second_order hD hqD (fun k => (hi k).1)
    (hh (q := fun x => ∑ i, x i ^ 2) (by fun_prop) hq)
    (fun k => integral_mul_fderiv_glmStatistic hB H p k) fun ξ => ?_
  simp only [glmStatistic_zero_right, map_sub, map_sum, map_smul, hexp, smul_eq_mul, mul_assoc,
    ← Finset.mul_sum]
  ring

/-- **The derivative of the free entropy of the interpolating model**, for fixed observations. The
likelihood `h` of the statistics has logarithmically bounded derivatives, and it is exponential in
the statistic of the side channel (`hexp`). The law of the coordinates of the signal is bounded.
The entries of the design, of the known part of the noise and of the side channel have the standard
deviations `φ`, `c` and `d`, the hidden part of the noise has the standard deviation `σ`, and the
side channel has the strength `d ^ 2`. The first term is a mean of two replicas. The second one
contains `(φ ^ 2 * |x| ^ 2 + c ^ 2 + σ ^ 2)' / 2`. -/
theorem hasDerivAt_integral_mul_log_glm [DecidableEq κ] (hB : ∀ᵐ x ∂μ, |x| ≤ B)
    (H : HasLogBoundedDerivs h C) (hexp : ∀ u, fderiv ℝ h u (0, 1) = h u)
    {Z : (ℝ × ℝ) × ((κ × ι) ⊕ κ ⊕ ι → ℝ) → ℝ}
    (hZ : ∀ p, Z p = ∫ ξ, h (glmStatistic ξ.1 ξ.2 p) ∂𝒫) {φ φ' c c' d d' σ σ' : ℝ → ℝ} {t : ℝ}
    (hφ : ∀ᶠ s in 𝓝 t, HasDerivAt φ (φ' s) s) (hφ' : ContinuousAt φ' t)
    (hc : ∀ᶠ s in 𝓝 t, HasDerivAt c (c' s) s) (hc' : ContinuousAt c' t)
    (hd : ∀ᶠ s in 𝓝 t, HasDerivAt d (d' s) s) (hd' : ContinuousAt d' t)
    (hσ : ∀ᶠ s in 𝓝 t, HasDerivAt σ (σ' s) s) (hσ' : ContinuousAt σ' t)
    {p : ℝ → ((κ × ι) ⊕ κ ⊕ ι → ℝ) → (ℝ × ℝ) × ((κ × ι) ⊕ κ ⊕ ι → ℝ)}
    (hp : ∀ s g, p s g = ((σ s, d s ^ 2),
      fun j => Sum.elim (fun _ => φ s) (Sum.elim (fun _ => c s) fun _ => d s) j * g j)) :
    HasDerivAt (fun s => ∫ g, Z (p s g) * log (Z (p s g)) ∂Measure.pi fun _ => gaussianReal 0 1)
      (∫ g, ((φ' t * φ t * ∑ k, ∑ i,
            (∫ ξ, ξ.1 i * fderiv ℝ h (glmStatistic ξ.1 ξ.2 (p t g)) (Pi.single k 1, 0) ∂𝒫) ^ 2 +
          c' t * c t * ∑ k,
            (∫ ξ, fderiv ℝ h (glmStatistic ξ.1 ξ.2 (p t g)) (Pi.single k 1, 0) ∂𝒫) ^ 2 +
          d' t * d t * ∑ i, (∫ ξ, ξ.1 i * h (glmStatistic ξ.1 ξ.2 (p t g)) ∂𝒫) ^ 2) / Z (p t g) +
        (log (Z (p t g)) + 1) *
          ∫ ξ, (φ' t * φ t * ∑ i, ξ.1 i ^ 2 + c' t * c t + σ' t * σ t) *
            ∑ k, fderiv ℝ (fderiv ℝ h) (glmStatistic ξ.1 ξ.2 (p t g)) (Pi.single k 1, 0)
              (Pi.single k 1, 0) ∂𝒫) ∂Measure.pi fun _ => gaussianReal 0 1) t := by
  classical
  have hB0 : 0 ≤ B := (hB.exists.elim fun x hx => (abs_nonneg x).trans hx)
  have hd2 : ∀ᶠ s in 𝓝 t, HasDerivAt (fun s => (σ s, d s ^ 2)) (σ' s, 2 * (d' s * d s)) s := by
    filter_upwards [hσ, hd] with s h1 h2
    exact h1.prodMk ((h2.pow 2).congr_deriv (by simp; ring))
  have key := hasDerivAt_integral_mul_log_mixture_mul (P := 𝒫) hZ H
    continuous_glmStatistic.aestronglyMeasurable (integrable_exp_mul_norm_glmStatistic hB)
    (b := 1 + Fintype.card ι * B) (by positivity) (ae_norm_glmStatistic_zero_le hB) hd2
    (hσ'.prodMk (continuousAt_const.mul (hd'.mul hd.self_of_nhds.continuousAt)))
    (a := fun j s => Sum.elim (fun _ => φ s) (Sum.elim (fun _ => c s) fun _ => d s) j)
    (a' := fun j s => Sum.elim (fun _ => φ' s) (Sum.elim (fun _ => c' s) fun _ => d' s) j)
    (by rintro (_ | _ | _) <;> assumption) (by rintro (_ | _ | _) <;> assumption)
  simp only [← hp] at key
  refine key.congr_deriv (integral_congr_ae (.of_forall fun g => ?_))
  have h1 := glm_second_order_terms_eq hB H hexp (p t g) (φ' t * φ t) (c' t * c t) (d' t * d t)
    (σ' t)
  rw [show (p t g).1.1 = σ t by rw [hp]] at h1
  beta_reduce
  rw [← h1]
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, Sum.elim_inl, Sum.elim_inr,
    glmStatistic_single_design, glmStatistic_single_noise, glmStatistic_single_side, map_smul,
    smul_apply, smul_eq_mul, fderiv_fderiv_apply_of_fderiv_apply_eq H.differentiable_fderiv hexp,
    hexp, ← Finset.mul_sum, sq, mul_assoc, add_assoc]

end ProbabilityTheory
