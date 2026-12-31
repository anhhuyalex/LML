/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.GeneralizedLinearModelPath
import Mathlib.Analysis.Convex.Integral

/-!
# Bounds for the partition function of an interpolating generalized linear model

Let the likelihood `h` of the statistics lie between `m * exp u₀` and `M * exp u₀`, where `u₀` is
the statistic of the side channel, and let the signal be bounded. Then the partition function lies
between `m * exp (-S)` and `M * exp S`, where `S` depends only on the side channel. If moreover the
first two derivatives of `h` are at most `C * h`, then the integrand of the derivative of the free
entropy along the interpolation is bounded by the product of a constant, of the number
`(1 + C) ^ 2 * (M * (1 + |log m| + |log M|))`, which depends only on the observations, and of
`exp (2 * S)`. This is the bound for the integration over the observations.

## Main declarations

* `ProbabilityTheory.glmSideBound`: the number `S`.
* `ProbabilityTheory.glmPartition_mem_Icc`: the bounds of the partition function.
* `ProbabilityTheory.abs_glmEntropyDeriv_le`: the bound of the derivative.

## References

* J. Barbier, F. Krzakala, N. Macris, L. Miolane and L. Zdeborová, *Optimal errors and phase
  transitions in high-dimensional generalized linear models*, PNAS (2019), arXiv:1708.03395,
  Appendix A.
-/

@[expose] public section

open MeasureTheory Real Set

namespace ProbabilityTheory

variable {κ ι : Type*} [Fintype ι]

/-- A bound for the exponent of the side channel of an interpolating generalized linear model with
the parameters `p`, if the coordinates of the signal are at most `B`. -/
noncomputable def glmSideBound (B : ℝ) (p : (ℝ × ℝ) × ((κ × ι) ⊕ κ ⊕ ι → ℝ)) : ℝ :=
  B * ∑ i, |p.2 (.inr (.inr i))| + |p.1.2| * (Fintype.card ι * B ^ 2) / 2

theorem glmSideBound_def (B : ℝ) (p : (ℝ × ℝ) × ((κ × ι) ⊕ κ ⊕ ι → ℝ)) :
    glmSideBound B p =
      B * ∑ i, |p.2 (.inr (.inr i))| + |p.1.2| * (Fintype.card ι * B ^ 2) / 2 := rfl

theorem glmSideBound_nonneg {B : ℝ} (hB : 0 ≤ B) (p : (ℝ × ℝ) × ((κ × ι) ⊕ κ ⊕ ι → ℝ)) :
    0 ≤ glmSideBound B p := by
  rw [glmSideBound_def]
  positivity

variable [Fintype κ]

/-- The statistic of the side channel is at most `glmSideBound`. -/
theorem abs_glmStatistic_snd_le {B : ℝ} {x : ι → ℝ} (hx : ∀ i, |x i| ≤ B) (w : κ → ℝ)
    (p : (ℝ × ℝ) × ((κ × ι) ⊕ κ ⊕ ι → ℝ)) : |(glmStatistic x w p).2| ≤ glmSideBound B p := by
  have h1 : |∑ i, p.2 (.inr (.inr i)) * x i| ≤ B * ∑ i, |p.2 (.inr (.inr i))| := by
    rw [Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (hx i) (abs_nonneg _)
  have h2 := sum_sq_le_card_mul_sq hx
  have h3 : |p.1.2 * (∑ i, x i ^ 2) / 2| ≤ |p.1.2| * (Fintype.card ι * B ^ 2) / 2 := by
    rw [abs_div, abs_mul, abs_two,
      abs_of_nonneg (Finset.sum_nonneg fun i _ => sq_nonneg (x i) : 0 ≤ ∑ i, x i ^ 2)]
    gcongr
  rw [glmStatistic_apply, glmSideBound_def]
  exact (abs_sub _ _).trans (add_le_add h1 h3)

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {B C m M : ℝ} {h : (κ → ℝ) × ℝ → ℝ}

local notation "𝒫" => Measure.prod (Measure.pi fun _ : ι => μ)
  (Measure.pi fun _ : κ => gaussianReal 0 1)

/-- The likelihood of the statistics is almost surely between two constants. -/
private theorem ae_mem_Icc (hB : ∀ᵐ x ∂μ, |x| ≤ B) (hm : 0 ≤ m) (hM : 0 ≤ M)
    (hh : ∀ u, h u ∈ Icc (m * exp u.2) (M * exp u.2)) (p : (ℝ × ℝ) × ((κ × ι) ⊕ κ ⊕ ι → ℝ)) :
    ∀ᵐ ξ ∂𝒫, h (glmStatistic ξ.1 ξ.2 p) ∈
      Icc (m * exp (-glmSideBound B p)) (M * exp (glmSideBound B p)) := by
  filter_upwards [ae_forall_abs_eval_fst_le hB] with ξ hξ
  have h1 := abs_le.1 (abs_glmStatistic_snd_le hξ ξ.2 p)
  exact ⟨(mul_le_mul_of_nonneg_left (exp_le_exp.2 h1.1) hm).trans (hh _).1,
    (hh _).2.trans (mul_le_mul_of_nonneg_left (exp_le_exp.2 h1.2) hM)⟩

/-- The likelihood of the statistics is integrable over the hidden variables. -/
theorem integrable_comp_glmStatistic (hB : ∀ᵐ x ∂μ, |x| ≤ B) (hhc : Continuous h) (hm : 0 ≤ m)
    (hM : 0 ≤ M) (hh : ∀ u, h u ∈ Icc (m * exp u.2) (M * exp u.2))
    (p : (ℝ × ℝ) × ((κ × ι) ⊕ κ ⊕ ι → ℝ)) :
    Integrable (fun ξ => h (glmStatistic ξ.1 ξ.2 p)) 𝒫 :=
  .of_mem_Icc _ _ (hhc.comp (continuous_clm_apply.1 continuous_glmStatistic p)).aemeasurable
    (ae_mem_Icc hB hm hM hh p)

/-- **Bounds of the partition function.** If the likelihood is between `m * exp u₀` and
`M * exp u₀`, then the partition function is between `m * exp (-S)` and `M * exp S`, where `S`
depends only on the side channel. -/
theorem glmPartition_mem_Icc (hB : ∀ᵐ x ∂μ, |x| ≤ B) (hhc : Continuous h) (hm : 0 ≤ m)
    (hM : 0 ≤ M) (hh : ∀ u, h u ∈ Icc (m * exp u.2) (M * exp u.2))
    (p : (ℝ × ℝ) × ((κ × ι) ⊕ κ ⊕ ι → ℝ)) :
    glmPartition μ h p ∈
      Icc (m * exp (-glmSideBound B p)) (M * exp (glmSideBound B p)) :=
  (convex_Icc _ _).integral_mem isClosed_Icc (ae_mem_Icc hB hm hM hh p)
    (integrable_comp_glmStatistic hB hhc hm hM hh p)

/-- A number `z` between `m * exp (-S)` and `M * exp S` satisfies
`z * (2 + |log z|) ≤ 2 * M * (1 + |log m| + |log M|) * exp (2 * S)`. -/
theorem mul_two_add_abs_log_le {z S : ℝ} (hm : 0 < m) (hS : 0 ≤ S)
    (hz : z ∈ Icc (m * exp (-S)) (M * exp S)) :
    z * (2 + |log z|) ≤ 2 * (M * (1 + |log m| + |log M|)) * exp (2 * S) := by
  have hz0 : 0 < z := (mul_pos hm (exp_pos _)).trans_le hz.1
  have hM : 0 < M := pos_of_mul_pos_left (hz0.trans_le hz.2) (exp_pos _).le
  have h1 := log_le_log (mul_pos hm (exp_pos _)) hz.1
  have h2 := log_le_log hz0 hz.2
  rw [log_mul hm.ne' (exp_pos _).ne', log_exp] at h1
  rw [log_mul hM.ne' (exp_pos _).ne', log_exp] at h2
  have h3 : |log z| ≤ |log m| + |log M| + S := abs_le.2
    ⟨by linarith [neg_abs_le (log m), abs_nonneg (log M)],
      by linarith [le_abs_self (log M), abs_nonneg (log m)]⟩
  have h4 : 2 + |log z| ≤ 2 * (1 + |log m| + |log M|) * exp S := by
    have h5 := mul_le_mul_of_nonneg_left (add_one_le_exp S)
      (by positivity : 0 ≤ 2 * (1 + |log m| + |log M|))
    linarith [mul_nonneg (abs_nonneg (log m)) hS, mul_nonneg (abs_nonneg (log M)) hS,
      abs_nonneg (log m), abs_nonneg (log M)]
  calc z * (2 + |log z|) ≤ M * exp S * (2 * (1 + |log m| + |log M|) * exp S) :=
        mul_le_mul hz.2 h4 (by positivity) (by positivity)
    _ = _ := by
        rw [two_mul S, exp_add]
        ring

/-- An average of `q * v` over the hidden variables, where `|q| ≤ K` and `|v| ≤ C * h`. -/
private theorem abs_integral_mul_le {X : Type*} [MeasurableSpace X] {P : Measure X} {H q v : X → ℝ}
    (hH : Integrable H P) {K : ℝ} (hq : ∀ᵐ ξ ∂P, |q ξ| ≤ K) (hv : ∀ ξ, |v ξ| ≤ C * H ξ) :
    |∫ ξ, q ξ * v ξ ∂P| ≤ K * C * ∫ ξ, H ξ ∂P := by
  rw [← integral_const_mul]
  refine norm_integral_le_of_norm_le (f := fun ξ => q ξ * v ξ) (hH.const_mul _)
    (hq.mono fun ξ hξ => ?_)
  rw [norm_mul, mul_assoc]
  exact mul_le_mul hξ (hv ξ) (abs_nonneg _) ((abs_nonneg _).trans hξ)

/-- A sum of squares of averages, divided by the partition function `z`. -/
private theorem abs_sum_sq_div_le {l : Type*} [Fintype l] {u : l → ℝ} {K z : ℝ} (hz : 0 < z)
    (hu : ∀ j, |u j| ≤ K * z) : |(∑ j, u j ^ 2) / z| ≤ Fintype.card l * K ^ 2 * z := by
  rw [abs_of_nonneg (div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) hz.le),
    div_le_iff₀ hz]
  exact (sum_sq_le_card_mul_sq hu).trans_eq (by ring)

/-- The bound of the derivative, after the bounds `S₁`, `S₂`, `S₃` and `T` of its terms. -/
private theorem abs_derivative_terms_le {S₁ S₂ S₃ T z k n α γ δ θ : ℝ} (hC : 0 ≤ C) (hz : 0 < z)
    (hk : 0 ≤ k) (hn : 0 ≤ n) (h₁ : |S₁ / z| ≤ k * n * (B * C) ^ 2 * z)
    (h₂ : |S₂ / z| ≤ k * C ^ 2 * z) (h₃ : |S₃ / z| ≤ n * B ^ 2 * z)
    (hT : |T| ≤ (|α| * (n * B ^ 2) + |γ| + |θ|) * (k * C) * z) :
    |(α * S₁ + γ * S₂ + δ * S₃) / z + (log z + 1) * T| ≤
      (k * (|α| * (n * B ^ 2) + |γ| + |θ|) + |δ| * (n * B ^ 2)) * (1 + C) ^ 2 *
        (z * (2 + |log z|)) := by
  set A := k * (|α| * (n * B ^ 2) + |γ| + |θ|) + |δ| * (n * B ^ 2) with hA
  have hA0 : 0 ≤ A := by positivity
  have h4 : |(α * S₁ + γ * S₂ + δ * S₃) / z| ≤ A * (1 + C) ^ 2 * z := by
    calc |(α * S₁ + γ * S₂ + δ * S₃) / z| = |α * (S₁ / z) + γ * (S₂ / z) + δ * (S₃ / z)| := by
          congr 1; ring
      _ ≤ |α| * |S₁ / z| + |γ| * |S₂ / z| + |δ| * |S₃ / z| := by
          simpa only [abs_mul] using abs_add_three (α * (S₁ / z)) (γ * (S₂ / z)) (δ * (S₃ / z))
      _ ≤ |α| * (k * n * (B * C) ^ 2 * z) + |γ| * (k * C ^ 2 * z) + |δ| * (n * B ^ 2 * z) := by
          gcongr
      _ = ((k * (|α| * (n * B ^ 2) + |γ|)) * C ^ 2 + |δ| * (n * B ^ 2) * 1) * z := by ring
      _ ≤ (k * (|α| * (n * B ^ 2) + |γ| + |θ|) * (1 + C) ^ 2 +
            |δ| * (n * B ^ 2) * (1 + C) ^ 2) * z := by
          have h6 : k * (|α| * (n * B ^ 2) + |γ|) ≤ k * (|α| * (n * B ^ 2) + |γ| + |θ|) :=
            mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (abs_nonneg θ)) hk
          have h7 : C ^ 2 ≤ (1 + C) ^ 2 := pow_le_pow_left₀ hC (by linarith) 2
          have h8 : 1 ≤ (1 + C) ^ 2 := one_le_pow₀ (by linarith)
          gcongr
      _ = A * (1 + C) ^ 2 * z := by rw [hA]; ring
  have h5 : |T| ≤ A * (1 + C) ^ 2 * z := by
    calc |T| ≤ k * (|α| * (n * B ^ 2) + |γ| + |θ|) * C * z := hT.trans_eq (by ring)
      _ ≤ A * (1 + C) ^ 2 * z := by
          gcongr
          · exact le_add_of_nonneg_right (by positivity)
          · nlinarith
  calc |(α * S₁ + γ * S₂ + δ * S₃) / z + (log z + 1) * T|
      ≤ |(α * S₁ + γ * S₂ + δ * S₃) / z| + |log z + 1| * |T| := by
        simpa only [abs_mul] using abs_add_le _ ((log z + 1) * T)
    _ ≤ A * (1 + C) ^ 2 * z + (|log z| + 1) * (A * (1 + C) ^ 2 * z) := by
        gcongr
        exact (abs_add_le _ _).trans_eq (by simp)
    _ = _ := by ring

/-- **The bound of the derivative of the free entropy**, for fixed observations and a fixed value
`p` of the design, the known noise and the side channel. The numbers `α`, `γ`, `δ` and `θ` are the
derivatives of the variances. The right-hand side is the product of a constant, of a number that
depends only on the likelihood `h`, and of `exp (2 * glmSideBound B p)`. -/
theorem abs_glmEntropyDeriv_le [DecidableEq κ] (hB : ∀ᵐ x ∂μ, |x| ≤ B)
    (H : HasLogBoundedDerivs h C) (hm : 0 < m)
    (hh : ∀ u, h u ∈ Icc (m * exp u.2) (M * exp u.2)) (p : (ℝ × ℝ) × ((κ × ι) ⊕ κ ⊕ ι → ℝ))
    (α γ δ θ : ℝ) : |glmEntropyDeriv μ h α γ δ θ p| ≤
      2 * (Fintype.card κ * (|α| * (Fintype.card ι * B ^ 2) + |γ| + |θ|) +
        |δ| * (Fintype.card ι * B ^ 2)) *
        ((1 + C) ^ 2 * (M * (1 + |log m| + |log M|))) * exp (2 * glmSideBound B p) := by
  have hB0 : 0 ≤ B := hB.exists.elim fun x hx => (abs_nonneg x).trans hx
  have hM : 0 ≤ M := nonneg_of_mul_nonneg_left
    ((mul_nonneg hm.le (exp_pos _).le).trans ((hh 0).1.trans (hh 0).2)) (exp_pos _)
  have hi := integrable_comp_glmStatistic hB H.contDiff.continuous hm.le hM hh p
  have hzb := glmPartition_mem_Icc hB H.contDiff.continuous hm.le hM hh p
  have hz := glmPartition_def μ h p
  rw [glmEntropyDeriv_def]
  set z := glmPartition μ h p
  have hz0 : 0 < z := (mul_pos hm (exp_pos _)).trans_le hzb.1
  have he (k : κ) : ‖((Pi.single k 1 : κ → ℝ), (0 : ℝ))‖ ≤ 1 := by
    simp [Prod.norm_def, Pi.norm_single]
  have hx (i : ι) : ∀ᵐ ξ ∂𝒫, |ξ.1 i| ≤ B := (ae_forall_abs_eval_fst_le hB).mono fun ξ h => h i
  have h1 (k : κ) (i : ι) : |∫ ξ, ξ.1 i * fderiv ℝ h (glmStatistic ξ.1 ξ.2 p)
      (Pi.single k 1, 0) ∂𝒫| ≤ B * C * z :=
    hz ▸ abs_integral_mul_le hi (hx i) fun ξ => H.abs_fderiv_apply_le _ (he k)
  have h2 (k : κ) : |∫ ξ, fderiv ℝ h (glmStatistic ξ.1 ξ.2 p) (Pi.single k 1, 0) ∂𝒫| ≤ C * z := by
    simpa [← hz] using abs_integral_mul_le hi (q := fun _ => 1) (K := 1) (by simp)
      fun ξ => H.abs_fderiv_apply_le _ (he k)
  have h3 (i : ι) : |∫ ξ, ξ.1 i * h (glmStatistic ξ.1 ξ.2 p) ∂𝒫| ≤ B * z := by
    simpa [← hz] using abs_integral_mul_le hi (hx i) (C := 1)
      fun ξ => by rw [one_mul, abs_of_pos (H.pos _)]
  have hq : ∀ᵐ ξ ∂𝒫, |α * ∑ i, ξ.1 i ^ 2 + γ + θ| ≤
      |α| * (Fintype.card ι * B ^ 2) + |γ| + |θ| := by
    filter_upwards [ae_forall_abs_eval_fst_le hB] with ξ hξ
    refine (abs_add_three _ _ _).trans ?_
    rw [abs_mul, abs_of_nonneg (Finset.sum_nonneg fun i _ => sq_nonneg (ξ.1 i))]
    gcongr
    exact sum_sq_le_card_mul_sq hξ
  have hD (u : (κ → ℝ) × ℝ) : |∑ k, fderiv ℝ (fderiv ℝ h) u (Pi.single k 1, 0)
      (Pi.single k 1, 0)| ≤ Fintype.card κ * C * h u :=
    ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_card_nsmul _ _ _ fun k _ =>
      H.abs_fderiv_fderiv_apply_le u (he k) (he k))).trans_eq (by simp [mul_assoc])
  have h4 := abs_integral_mul_le hi hq fun ξ => hD (glmStatistic ξ.1 ξ.2 p)
  rw [← hz] at h4
  have h5 := abs_sum_sq_div_le hz0 fun j : κ × ι => h1 j.1 j.2
  rw [Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul] at h5
  refine (abs_derivative_terms_le H.nonneg hz0 (Nat.cast_nonneg _) (Nat.cast_nonneg _) h5
    (abs_sum_sq_div_le hz0 h2) (abs_sum_sq_div_le hz0 h3) h4).trans ?_
  exact (mul_le_mul_of_nonneg_left (mul_two_add_abs_log_le hm (glmSideBound_nonneg hB0 p) hzb)
    (by positivity)).trans_eq (by ring)

end ProbabilityTheory
