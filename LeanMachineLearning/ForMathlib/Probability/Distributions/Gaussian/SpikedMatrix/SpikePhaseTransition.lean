/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import TauCeti.MeasureTheory.Function.L1Space.Integrable
import TauCeti.Analysis.SpecialFunctions.Hyperbolic
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.IMMSEFiniteMoment
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.SpikedMatrix.SpikeReplicaPotential
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.SpikedMatrix.SpikeUpperBoundLimit
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.StandardVector.InnerPowMoments
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.IntegrableOfBound
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.ChangeOfVariables
import Statlib.ForMathlib.MeasureTheory.Measure.Prod
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.SpikedMatrix.SpikeModel
public import TauCeti.Probability.Distributions.Rademacher.Basic
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.SpikedMatrix.SpikeEndpoints
import LeanMachineLearning.ForMathlib.Probability.Distributions.RademacherProduct

/-!
# The spike-Wigner free entropy limit and phase transitions

This file combines the finite-`N` lower bound (`SpikeEndpoints.lean`) and the `limsup` upper bound
(`SpikeUpperBoundLimit.lean`) to prove the replica-symmetric formula for the spike-Wigner model
(Krzakala--Zdeborová, Section 8.4), and proves the exact phase transition thresholds at `λ = 1` for
the Gaussian prior (Exercise 8.1 a--b) and the Rademacher prior (Exercise 8.2, model 1). The
self-consistent equation (8.2) at every maximizer is in `SpikeReplicaPotential.lean`.

The Gaussian prior `N(0, 1)` is unbounded. The consequence of Exercise 8.1 for the matrix model is
in `SpikeOverlapLimit.lean`, which uses the limit theorem for priors with a finite fourth moment.
Numerical simulations
(Exercise 8.1 c) and the numerical first-order transition for the sparse Rademacher model
(Exercise 8.2, model 2) are not formalized.

## Main results

* `ProbabilityTheory.tendsto_integral_log_spikeWignerZ_of_ae_abs_le`:
  `(1 / (N + 1)) 𝔼 log Z_B(Fin (N + 1)) → sup_{m ∈ [0, R²]} [Φ_den(λ m) - λ m² / 4]`.
  The version for a prior with a finite fourth moment is in `SpikeWignerFourthMoment.lean`.
* `ProbabilityTheory.gaussianPrior_scalarChannelOverlap`,
  `ProbabilityTheory.exists_pos_gaussianPrior_selfConsistent_iff`: Exercise 8.1 (a--b).
* `ProbabilityTheory.exists_pos_rademacherPrior_selfConsistent_iff`: Exercise 8.2, model 1.

## References

* F. Krzakala and L. Zdeborová, *Statistical physics of inference*, Chapter 8, Sections 8.4--8.5.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Filter Topology Set Finset
open TauCeti.Probability
open scoped ENNReal NNReal

namespace ProbabilityTheory

/-! ### The spike-Wigner limit theorem -/

section Limit

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {R : ℝ} (hμ : ∀ᵐ x ∂μ, |x| ≤ R)
include hμ

/-- **Limit theorem for the spike-Wigner free entropy (Krzakala--Zdeborová, Section 8.4).**
For any probability prior `μ` supported in `[-R, R]` and any `lam ≥ 0`,
`(1 / (N + 1)) 𝔼 log Z_B(Fin (N + 1)) → sup_{m ∈ [0, R²]} [Φ_den(λ m) - λ m² / 4]`. -/
theorem tendsto_integral_log_spikeWignerZ_of_ae_abs_le {lam : ℝ} (hlam : 0 ≤ lam) :
    Tendsto (fun N : ℕ =>
      (∫ x₀, ∫ ξ, log (spikeWignerZ μ lam x₀ ξ)
        ∂Measure.pi (fun _ : SymPairs (Fin (N + 1)) => gaussianReal 0 1)
        ∂Measure.pi (fun _ : Fin (N + 1) => μ)) / ((N + 1 : ℕ) : ℝ))
      atTop (𝓝 (sSup (spikeRSFreeEntropy μ lam '' Icc 0 (R ^ 2)))) := by
  obtain ⟨m₀, hm₀, hmax⟩ := exists_isMaxOn_spikeRSFreeEntropy
    (TauCeti.integrable_pow_of_ae_abs_le hμ 2) (sq_nonneg R) hlam
  set S : ℝ := spikeRSFreeEntropy μ lam m₀
  have hS_eq : sSup (spikeRSFreeEntropy μ lam '' Icc 0 (R ^ 2)) = S :=
    IsGreatest.csSup_eq ⟨⟨m₀, hm₀, rfl⟩, fun _ ⟨m, hm, he⟩ => he ▸ hmax hm⟩
  rw [hS_eq]
  set f : ℕ → ℝ := fun N =>
    (∫ x₀, ∫ ξ, log (spikeWignerZ μ lam x₀ ξ)
      ∂Measure.pi (fun _ : SymPairs (Fin (N + 1)) => gaussianReal 0 1)
      ∂Measure.pi (fun _ : Fin (N + 1) => μ)) / ((N + 1 : ℕ) : ℝ)
  have hlow (N : ℕ) : S ≤ f N := by
    have h := scalarChannelFreeEntropy_sub_le_integral_log_spikeWignerZ (ι := Fin (N + 1))
      μ hμ hlam hm₀.1
    simpa [f, S, spikeRSFreeEntropy_def, Fintype.card_fin, Nat.cast_add, Nat.cast_one] using h
  have hup : limsup f atTop ≤ S :=
    limsup_integral_log_spikeWignerZ_le μ hμ hlam fun m hm => hmax hm
  have hbdd : IsBoundedUnder (· ≤ ·) atTop f := by
    obtain ⟨K, _, hbd⟩ := exists_card_integral_log_spikeWignerZ_le μ hμ hlam one_pos
      (fun m hm => hmax hm)
    refine isBoundedUnder_of_eventually_le (a := S + lam / 2 + lam * R ^ 4 / 2 +
        2 * Real.log K + (2 * lam * (R * R + R) ^ 2 +
          (3 * lam * R ^ 2 * R ^ 2 / 2 + √(lam * R ^ 2) * R) ^ 2 / 2))
      (Eventually.of_forall fun N => ?_)
    have hpos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := Nat.cast_pos.2 (Nat.succ_pos N)
    have h1 : (1 : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos N
    have hN := hbd (ι := Fin (N + 1)) (t := 1) one_pos le_rfl
    have hlogK : 0 ≤ Real.log K := Real.log_nonneg (by exact_mod_cast ‹_›)
    simp only [Fintype.card_fin, mul_one, one_pow] at hN
    have h2 : lam * R ^ 4 / (2 * ((N + 1 : ℕ) : ℝ)) ≤ lam * R ^ 4 / 2 :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
    have h3 : 2 * Real.log K / ((N + 1 : ℕ) : ℝ) ≤ 2 * Real.log K :=
      div_le_self (by positivity) h1
    change f N ≤ _ at hN
    linarith
  exact tendsto_of_le_liminf_of_limsup_le
    (le_liminf_of_le hbdd.isCoboundedUnder_ge (Eventually.of_forall hlow)) hup
    hbdd (isBoundedUnder_of_eventually_ge (Eventually.of_forall hlow))

end Limit

/-! ### Exercise 8.1 (a--b): exact Gaussian scalar-channel overlap and BBP threshold -/

section GaussianBBP

/-- For the standard Gaussian prior `N(0, 1)` at SNR `s ≥ 0`, the scalar channel posterior mean is
`√s * y / (1 + s)`. -/
theorem gaussianPrior_scalarChannelPosteriorMean {s : ℝ} (hs : 0 ≤ s) (y : ℝ) :
    postMean[(gaussianReal 0 1), s, y] = √s * y / (1 + s) := by
  have hv : 0 < 1 + s := by linarith
  have hpdf (x : ℝ) : gaussianPDFReal 0 1 x * exp (√s * x * y - s * x ^ 2 / 2) =
      (√(1 + s))⁻¹ * exp (s * y ^ 2 / (2 * (1 + s))) *
        gaussianPDFReal (√s * y / (1 + s)) (Real.toNNReal (1 + s)⁻¹) x := by
    simp only [gaussianPDFReal, NNReal.coe_one, mul_one,
      Real.coe_toNNReal _ (inv_nonneg.2 hv.le)]
    have hsq : (√(2 * π))⁻¹ = (√(1 + s))⁻¹ * (√(2 * π * (1 + s)⁻¹))⁻¹ := by
      rw [← Real.sqrt_inv, ← Real.sqrt_inv, ← Real.sqrt_inv,
        ← Real.sqrt_mul (by positivity)]
      congr 1; field_simp
    calc (√(2 * π))⁻¹ * exp (-(x - 0) ^ 2 / 2) * exp (√s * x * y - s * x ^ 2 / 2)
        = (√(1 + s))⁻¹ * (√(2 * π * (1 + s)⁻¹))⁻¹ *
            exp (-(x - 0) ^ 2 / 2 + (√s * x * y - s * x ^ 2 / 2)) := by
          rw [hsq, exp_add]; ring
      _ = (√(1 + s))⁻¹ * exp (s * y ^ 2 / (2 * (1 + s))) *
            ((√(2 * π * (1 + s)⁻¹))⁻¹ *
              exp (-(x - √s * y / (1 + s)) ^ 2 / (2 * (1 + s)⁻¹))) := by
          have hE : -(x - 0) ^ 2 / 2 + (√s * x * y - s * x ^ 2 / 2) =
              s * y ^ 2 / (2 * (1 + s)) + -(x - √s * y / (1 + s)) ^ 2 / (2 * (1 + s)⁻¹) := by
            field_simp
            linear_combination y ^ 2 * sq_sqrt hs
          rw [hE, exp_add]; ring
  have hv0 : Real.toNNReal (1 + s)⁻¹ ≠ 0 := by
    simp only [ne_eq, Real.toNNReal_eq_zero, inv_nonpos, not_le]; positivity
  set c : ℝ := (√(1 + s))⁻¹ * exp (s * y ^ 2 / (2 * (1 + s)))
  set γ' : Measure ℝ := gaussianReal (√s * y / (1 + s)) (Real.toNNReal (1 + s)⁻¹)
  have hmoment (f : ℝ → ℝ) :
      ∫ x, f x * exp (√s * x * y - s * x ^ 2 / 2) ∂gaussianReal 0 1 = c * ∫ x, f x ∂γ' := by
    rw [integral_gaussianReal_eq_integral_smul one_ne_zero,
      integral_gaussianReal_eq_integral_smul hv0, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only [smul_eq_mul]
    calc gaussianPDFReal 0 1 x * (f x * exp (√s * x * y - s * x ^ 2 / 2))
        = f x * (gaussianPDFReal 0 1 x * exp (√s * x * y - s * x ^ 2 / 2)) := by ring
      _ = f x * (c * gaussianPDFReal (√s * y / (1 + s)) (Real.toNNReal (1 + s)⁻¹) x) := by
          rw [hpdf x]
      _ = _ := by ring
  have hZ : Z[(gaussianReal 0 1), s, y] = c := by
    simpa [] using hmoment fun _ => 1
  have hc : c ≠ 0 := by positivity
  rw [scalarChannelPosteriorMean_eq, hmoment, hZ,
    mul_div_cancel_left₀ _ hc]
  simp [γ', integral_id_gaussianReal]

/-- **Exercise 8.1 (a), Gaussian overlap:** for `X ∼ N(0, 1)` at SNR `s ≥ 0`,
`q(s) = s / (1 + s)`. -/
theorem gaussianPrior_scalarChannelOverlap {s : ℝ} (hs : 0 ≤ s) :
    scalarChannelOverlap (gaussianReal 0 1) s = s / (1 + s) := by
  have hv : 0 < 1 + s := by linarith
  rw [scalarChannelOverlap_def]
  simp_rw [gaussianPrior_scalarChannelPosteriorMean hs]
  have hsq : ∀ p : ℝ × ℝ, (√s * (√s * p.1 + p.2) / (1 + s)) ^ 2 =
      s / (1 + s) ^ 2 * (s * p.1 ^ 2 + 2 * √s * (p.1 * p.2) + p.2 ^ 2) := fun p => by
    rw [div_pow, mul_pow, sq_sqrt hs]
    linear_combination (s / (1 + s) ^ 2 * p.1 ^ 2) * sq_sqrt hs
  simp_rw [hsq, integral_const_mul]
  have h1 : Integrable (fun p : ℝ × ℝ => p.1 ^ 2)
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) :=
    ((memLp_id_gaussianReal 2).integrable_sq).comp_fst _
  have h2 : Integrable (fun p : ℝ × ℝ => p.2 ^ 2)
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) :=
    ((memLp_id_gaussianReal 2).integrable_sq).comp_snd _
  have h3 : Integrable (fun p : ℝ × ℝ => p.1 * p.2)
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) :=
    ((memLp_id_gaussianReal 2).integrable (by norm_num)).mul_prod
      ((memLp_id_gaussianReal 2).integrable (by norm_num))
  have i1 : Integrable (fun p : ℝ × ℝ => s * p.1 ^ 2)
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) := h1.const_mul s
  have i3 : Integrable (fun p : ℝ × ℝ => 2 * √s * (p.1 * p.2))
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) := h3.const_mul _
  have i13 : Integrable (fun p : ℝ × ℝ => s * p.1 ^ 2 + 2 * √s * (p.1 * p.2))
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) := i1.add i3
  rw [integral_add i13 h2, integral_add i1 i3, integral_const_mul, integral_const_mul]
  have hm1 : ∫ p : ℝ × ℝ, p.1 ^ 2 ∂(gaussianReal 0 1).prod (gaussianReal 0 1) = 1 := by
    rw [integral_fun_fst (fun x : ℝ => x ^ 2), probReal_univ, one_smul,
      integral_sq_gaussianReal_zero_one]
  have hm2 : ∫ p : ℝ × ℝ, p.2 ^ 2 ∂(gaussianReal 0 1).prod (gaussianReal 0 1) = 1 := by
    rw [integral_fun_snd (fun x : ℝ => x ^ 2), probReal_univ, one_smul,
      integral_sq_gaussianReal_zero_one]
  have hm3 : ∫ p : ℝ × ℝ, p.1 * p.2 ∂(gaussianReal 0 1).prod (gaussianReal 0 1) = 0 := by
    rw [integral_prod_mul (fun x : ℝ => x) (fun y : ℝ => y), integral_id_gaussianReal, mul_zero]
  rw [hm1, hm2, hm3]; field_simp; ring

/-- **Exercise 8.1 (b), Gaussian self-consistent equation:** for `lam ≥ 0` and `m ≥ 0`,
`m = lam * m / (1 + lam * m)` iff `m = 0` or (`lam > 1` and `m = 1 - 1 / lam`). -/
theorem gaussianPrior_selfConsistent_iff {lam m : ℝ} (hlam : 0 ≤ lam) (hm : 0 ≤ m) :
    m = lam * m / (1 + lam * m) ↔ m = 0 ∨ (1 < lam ∧ m = 1 - 1 / lam) := by
  have hd : 0 < 1 + lam * m := by positivity
  constructor
  · intro h
    by_cases hm0 : m = 0
    · exact Or.inl hm0
    · right
      have hmpos : 0 < m := lt_of_le_of_ne hm (Ne.symm hm0)
      have heq : 1 + lam * m = lam := by
        have h1 : m * (1 + lam * m) = lam * m := by rwa [eq_div_iff hd.ne'] at h
        have h2 : m * (1 + lam * m) = m * lam := by linarith
        exact mul_left_cancel₀ hm0 h2
      have hlam1 : 1 < lam := by
        have hl0 : lam ≠ 0 := by rintro rfl; simp at heq
        have := mul_pos (lt_of_le_of_ne hlam (Ne.symm hl0)) hmpos
        linarith
      refine ⟨hlam1, ?_⟩
      field_simp; linarith
  · rintro (rfl | ⟨hlam1, rfl⟩)
    · simp
    · field_simp; ring

/-- **Exercise 8.1 (b), BBP threshold:** the Gaussian self-consistent equation has a positive
solution iff `lam > 1`. -/
theorem exists_pos_gaussianPrior_selfConsistent_iff {lam : ℝ} (hlam : 0 ≤ lam) :
    (∃ m > 0, m = scalarChannelOverlap (gaussianReal 0 1) (lam * m)) ↔ 1 < lam := by
  constructor
  · rintro ⟨m, hm, heq⟩
    rw [gaussianPrior_scalarChannelOverlap (mul_nonneg hlam hm.le),
      gaussianPrior_selfConsistent_iff hlam hm.le] at heq
    rcases heq with rfl | ⟨h1, _⟩
    · exact (lt_irrefl 0 hm).elim
    · exact h1
  · intro h1
    have hlam0 : 0 < lam := by linarith
    refine ⟨1 - 1 / lam, by change 0 < 1 - 1 / lam; rw [sub_pos, div_lt_one hlam0]; exact h1, ?_⟩
    rw [gaussianPrior_scalarChannelOverlap (mul_nonneg hlam (by
      rw [sub_nonneg, div_le_one hlam0]; linarith)),
      gaussianPrior_selfConsistent_iff hlam (by rw [sub_nonneg, div_le_one hlam0]; linarith)]
    exact Or.inr ⟨h1, rfl⟩

/-- **The maximizer of the replica-symmetric free entropy for the standard Gaussian prior** is
`max 0 (1 - 1 / lam)`, for every `lam > 0`. -/
theorem eq_max_of_isMaxOn_spikeRSFreeEntropy_gaussianReal {lam m : ℝ} (hlam : 0 < lam)
    (hm : m ∈ Icc (0 : ℝ) 1)
    (hmax : IsMaxOn (spikeRSFreeEntropy (gaussianReal 0 1) lam) (Icc 0 1) m) :
    m = max 0 (1 - 1 / lam) := by
  have h2 : Integrable (fun x : ℝ => x ^ 2) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal 2).integrable_sq
  have hfix := scalarChannelOverlap_eq_self_of_isMaxOn h2 hlam hm.1
    (scalarChannelOverlap_mem_Icc h2 integral_sq_gaussianReal_zero_one.le
      (mul_nonneg hlam.le hm.1)) hmax
  rw [gaussianPrior_scalarChannelOverlap (mul_nonneg hlam.le hm.1)] at hfix
  rcases (gaussianPrior_selfConsistent_iff hlam.le hm.1).1 hfix.symm with h0 | ⟨h1, h⟩
  · refine h0.trans (max_eq_left (not_lt.1 fun hpos => ?_)).symm
    refine (pos_of_isMaxOn_spikeRSFreeEntropy (S := Icc 0 1) h2 hlam hpos (fun c hc => ?_)
      ⟨hpos.le, sub_le_self _ (by positivity)⟩ hm.1 hmax).ne' h0
    have hc1 : lam * c < lam - 1 := by
      have h := mul_lt_mul_of_pos_left hc.2 hlam
      rwa [mul_sub, mul_one, mul_one_div_cancel hlam.ne'] at h
    have hd : 0 < 1 + lam * c := by linarith only [mul_pos hlam hc.1]
    rw [gaussianPrior_scalarChannelOverlap (mul_nonneg hlam.le hc.1.le), lt_div_iff₀ hd]
    linarith only [mul_lt_mul_of_pos_left hc1 hc.1]
  · rw [h, max_eq_right]
    exact h ▸ hm.1

end GaussianBBP

/-! ### Exercise 8.2, model 1: exact Rademacher threshold at `lam = 1` -/

section RademacherTransition

/-- The Rademacher law on `ℝ` (`±1` with probability `1 / 2`). -/
local notation "ℛ" => rademacherMeasure

/-- Explicit posterior mean for `ℛ`: `⟨x⟩ = tanh (√s * y)`. -/
theorem scalarChannelPosteriorMean_rademacher (s y : ℝ) :
    postMean[ℛ, s, y] = tanh (√s * y) := by
  have e1 : exp (√s * 1 * y - s * 1 ^ 2 / 2) = exp (-(s / 2)) * exp (√s * y) := by
    rw [← exp_add]; congr 1; ring
  have e2 : exp (√s * (-1) * y - s * (-1) ^ 2 / 2) = exp (-(s / 2)) * exp (-(√s * y)) := by
    rw [← exp_add]; congr 1; ring
  have hZ : Z[ℛ, s, y] = exp (-(s / 2)) * cosh (√s * y) := by
    rw [integral_rademacherMeasure]
    simp only [e1, e2, cosh_eq]; ring
  have hM : Mom[1, ℛ, s, y] = exp (-(s / 2)) * sinh (√s * y) := by
    rw [integral_rademacherMeasure]
    simp only [e1, e2, sinh_eq]; norm_num; ring
  rw [scalarChannelPosteriorMean_eq y, hM, hZ, tanh_eq_sinh_div_cosh]
  field_simp

/-- For `ℛ`, `q(0) = 0`. -/
theorem scalarChannelOverlap_rademacher_zero : scalarChannelOverlap ℛ 0 = 0 := by
  simp [scalarChannelOverlap_def, integral_id_rademacherMeasure]

/-- Explicit posterior variance for `ℛ`: `Var(x | y) = 1 - tanh (√s * y)²`. -/
theorem scalarChannelPosteriorVar_rademacher {s : ℝ} (hs : 0 ≤ s) (y : ℝ) :
    postVar[ℛ, s, y] = 1 - tanh (√s * y) ^ 2 := by
  have hZ_ne := (scalarChannelZ_pos (R := 1) ae_abs_le_one_rademacherMeasure hs y).ne'
  have h2 : Mom[2, ℛ, s, y] = Z[ℛ, s, y] := by
    rw [integral_rademacherMeasure, integral_rademacherMeasure]
    norm_num
  rw [scalarChannelPosteriorVar_eq (R := 1) ae_abs_le_one_rademacherMeasure hs y, h2,
    div_self hZ_ne]
  rw [← scalarChannelPosteriorMean_eq y, scalarChannelPosteriorMean_rademacher]

/-- Explicit overlap for `ℛ`: `q(s) = 𝔼_{x₀, ω} [tanh (√s (√s x₀ + ω))²]`. -/
theorem scalarChannelOverlap_rademacher_eq {s : ℝ} :
    scalarChannelOverlap ℛ s =
      ∫ p : ℝ × ℝ, tanh (√s * (√s * p.1 + p.2)) ^ 2
        ∂(ℛ).prod (gaussianReal 0 1) := by
  rw [scalarChannelOverlap_def]
  simp_rw [scalarChannelPosteriorMean_rademacher]

/-- Continuity of `s ↦ scalarChannelOverlap ℛ s` on `[0, ∞)`. -/
theorem continuousOn_scalarChannelOverlap_rademacher :
    ContinuousOn (scalarChannelOverlap ℛ) (Ici 0) :=
  continuousOn_scalarChannelOverlap
    (TauCeti.integrable_pow_of_ae_abs_le ae_abs_le_one_rademacherMeasure 2)

/-- For `c > 0` the mean of `(1 - tanh² (√c (√c x + ω)))²` is below one. -/
theorem integral_one_sub_tanh_sq_sq_lt_one (q : Measure ℝ) [IsProbabilityMeasure q] {c : ℝ}
    (hc : 0 < c) : ∫ p : ℝ × ℝ, (1 - tanh (√c * (√c * p.1 + p.2)) ^ 2) ^ 2
      ∂q.prod (gaussianReal 0 1) < 1 := by
  have hb (y : ℝ) : 0 < 1 - tanh y ^ 2 := sub_pos.2 (tanh_sq_lt_one y)
  refine (integral_lt_integral_of_ae_lt (integrable_of_measurable_bound (M := 1) (by fun_prop)
    fun p => ?_) (integrable_const 1) ?_).trans_eq (by simp)
  · rw [abs_of_nonneg (sq_nonneg _)]
    exact pow_le_one₀ (hb _).le (sub_le_self _ (sq_nonneg _))
  have := nullSingletonClass_gaussianReal (μ := 0) one_ne_zero
  have hne : ∀ᵐ p ∂q.prod (gaussianReal 0 1), √c * p.1 + p.2 ≠ 0 := by
    refine (Measure.ae_prod_iff_ae_ae (by measurability)).2 (ae_of_all _ fun x => ?_)
    filter_upwards [Measure.ae_ne (gaussianReal 0 1) (-(√c * x))] with y hy h
    exact hy (by linarith)
  filter_upwards [hne] with p hp
  have ht : tanh (√c * (√c * p.1 + p.2)) ≠ 0 := fun h0 =>
    mul_ne_zero (sqrt_pos.2 hc).ne' hp (tanh_injective (h0.trans tanh_zero.symm))
  exact pow_lt_one₀ (hb _).le (sub_lt_self _ (sq_pos_of_ne_zero ht)) two_ne_zero

/-- **Exercise 8.2 (model 1), subcritical uniqueness:** for `0 ≤ lam ≤ 1` and `m ≥ 0`, the only
solution of `m = q(lam * m)` for the Rademacher prior is `m = 0`. -/
theorem rademacher_selfConsistent_eq_zero_of_le_one {lam m : ℝ} (hlam0 : 0 ≤ lam)
    (hlam1 : lam ≤ 1) (hm : 0 ≤ m) (heq : m = scalarChannelOverlap ℛ (lam * m)) :
    m = 0 := by
  by_contra hm0
  have hmpos : 0 < m := lt_of_le_of_ne hm (Ne.symm hm0)
  by_cases hl0 : lam = 0
  · subst hl0
    rw [zero_mul, scalarChannelOverlap_rademacher_zero] at heq
    exact hm0 heq
  · have hlpos : 0 < lam := lt_of_le_of_ne hlam0 (Ne.symm hl0)
    set s := lam * m
    have hs : 0 < s := mul_pos hlpos hmpos
    obtain ⟨c, hc, hmv⟩ := exists_hasDerivAt_eq_slope (scalarChannelOverlap ℛ)
      (fun t => ∫ p : ℝ × ℝ, postVar[ℛ, t, √t * p.1 + p.2] ^ 2
        ∂(ℛ).prod (gaussianReal 0 1))
      hs (continuousOn_scalarChannelOverlap_rademacher.mono Icc_subset_Ici_self)
      fun t ht => (hasDerivAt_scalarChannelOverlap_posteriorVar (R := 1)
        ae_abs_le_one_rademacherMeasure ht.1)
    rw [scalarChannelOverlap_rademacher_zero, sub_zero, sub_zero, eq_div_iff hs.ne'] at hmv
    have hlt1 : ∫ p : ℝ × ℝ, postVar[ℛ, c, √c * p.1 + p.2] ^ 2
        ∂(ℛ).prod (gaussianReal 0 1) < 1 := by
      have hvar (p : ℝ × ℝ) : postVar[ℛ, c, √c * p.1 + p.2] ^ 2 =
          (1 - tanh (√c * (√c * p.1 + p.2)) ^ 2) ^ 2 := by
        rw [scalarChannelPosteriorVar_rademacher hc.1.le]
      simp_rw [hvar]
      exact integral_one_sub_tanh_sq_sq_lt_one ℛ hc.1
    have : scalarChannelOverlap ℛ s < s := by
      rw [← hmv]; exact mul_lt_of_lt_one_left hs hlt1
    linarith [mul_le_of_le_one_left hmpos.le hlam1]

/-- The Rademacher overlap is strictly below its maximal value `1`. -/
private theorem scalarChannelOverlap_rademacher_lt_one (s : ℝ) : scalarChannelOverlap ℛ s < 1 := by
  rw [scalarChannelOverlap_rademacher_eq]
  have hdiff_pos (p : ℝ × ℝ) :
      0 < 1 - tanh (√(s) * (√(s) * p.1 + p.2)) ^ 2 :=
    sub_pos.2 (tanh_sq_lt_one _)
  have hdiff_nn (p : ℝ × ℝ) : 0 ≤ 1 - tanh (√(s) * (√(s) * p.1 + p.2)) ^ 2 :=
    (hdiff_pos p).le
  have hint : Integrable (fun p : ℝ × ℝ =>
      1 - tanh (√(s) * (√(s) * p.1 + p.2)) ^ 2)
      ((ℛ).prod (gaussianReal 0 1)) :=
    integrable_of_measurable_bound (M := 1) (by fun_prop) (fun p => by
      rw [abs_of_nonneg (hdiff_nn p)]; exact sub_le_self _ (sq_nonneg _))
  have hp : 0 < ∫ p : ℝ × ℝ, (1 - tanh (√(s) * (√(s) * p.1 + p.2)) ^ 2)
      ∂(ℛ).prod (gaussianReal 0 1) := by
    rw [integral_pos_iff_support_of_nonneg hdiff_nn hint]
    have : Function.support (fun p : ℝ × ℝ =>
        1 - tanh (√(s) * (√(s) * p.1 + p.2)) ^ 2) = Set.univ := by
      ext p
      simp only [Function.mem_support, Set.mem_univ, iff_true]
      exact (hdiff_pos p).ne'
    rw [this, measure_univ]; exact zero_lt_one
  have htanh : Integrable (fun p : ℝ × ℝ =>
      tanh (√(s) * (√(s) * p.1 + p.2)) ^ 2) ((ℛ).prod (gaussianReal 0 1)) :=
    ((integrable_const (1 : ℝ)).sub hint).congr (.of_forall fun p => by simp)
  have hsub := integral_sub (integrable_const (1 : ℝ)) htanh
  simp only [integral_const, probReal_univ, one_smul] at hsub
  linarith

/-- The mean of the squared Rademacher posterior variance is continuous in the SNR on `[0, ∞)`. -/
private theorem continuousOn_integral_one_sub_tanh_sq_sq :
    ContinuousOn (fun t : ℝ => ∫ p : ℝ × ℝ, (1 - tanh (√t * (√t * p.1 + p.2)) ^ 2) ^ 2
      ∂(ℛ).prod (gaussianReal 0 1)) (Ici 0) :=
  continuousOn_of_dominated (s := Ici 0)
    (fun t _ => (by fun_prop : Continuous fun p : ℝ × ℝ =>
      (1 - tanh (√t * (√t * p.1 + p.2)) ^ 2) ^ 2).aestronglyMeasurable)
    (fun t _ => .of_forall fun p => by
      have h1 := sub_nonneg.2 (tanh_sq_lt_one (√t * (√t * p.1 + p.2))).le
      have h2 := sub_le_self (1 : ℝ) (sq_nonneg (tanh (√t * (√t * p.1 + p.2))))
      rw [Real.norm_of_nonneg (sq_nonneg _)]; exact pow_le_one₀ h1 h2)
    (integrable_const (1 : ℝ))
    (.of_forall fun p => (by fun_prop : Continuous fun t =>
      (1 - tanh (√t * (√t * p.1 + p.2)) ^ 2) ^ 2).continuousOn)

/-- Above the threshold `lam = 1`, the Rademacher overlap map lies strictly above the diagonal
near zero. -/
private theorem exists_forall_lt_scalarChannelOverlap_rademacher {lam : ℝ} (hlam : 1 < lam) :
    ∃ m₀ : ℝ, 0 < m₀ ∧ m₀ < 1 ∧ ∀ m ∈ Set.Ioc 0 m₀, m < scalarChannelOverlap ℛ (lam * m) := by
  have hlam0 : 0 < lam := by linarith
  -- q'(t) → 1 as t → 0⁺ by dominated convergence.
  set q' : ℝ → ℝ := fun t =>
    ∫ p : ℝ × ℝ, (1 - tanh (√t * (√t * p.1 + p.2)) ^ 2) ^ 2
      ∂(ℛ).prod (gaussianReal 0 1)
  have hq'_cont : ContinuousOn q' (Ici 0) := continuousOn_integral_one_sub_tanh_sq_sq
  have hq'0 : q' 0 = 1 := by
    change ∫ p : ℝ × ℝ, (1 - tanh (√0 * (√0 * p.1 + p.2)) ^ 2) ^ 2
      ∂(ℛ).prod (gaussianReal 0 1) = 1
    simp
  have hinv_lt : lam⁻¹ < 1 := inv_lt_one_of_one_lt₀ hlam
  obtain ⟨δ, hδ_pos, hδ_gt⟩ := Metric.continuousWithinAt_iff.1
    (hq'_cont 0 (mem_Ici.2 le_rfl)) (1 - lam⁻¹) (by linarith)
  refine ⟨min (1 / 2) (δ / (2 * lam)), lt_min (by norm_num) (by positivity),
    (min_le_left _ _).trans_lt (by norm_num), fun m₁ ⟨hm₁_pos, hm₁_le⟩ => ?_⟩
  obtain ⟨c, hc, hmv⟩ := exists_hasDerivAt_eq_slope (scalarChannelOverlap ℛ) q'
    (mul_pos hlam0 hm₁_pos)
    (continuousOn_scalarChannelOverlap_rademacher.mono Icc_subset_Ici_self)
    fun t ht => ((hasDerivAt_scalarChannelOverlap_posteriorVar (R := 1)
      ae_abs_le_one_rademacherMeasure ht.1).congr_deriv (integral_congr_ae (.of_forall fun p => by
        dsimp only; rw [scalarChannelPosteriorVar_rademacher ht.1.le])))
  have hc_dist : dist c 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hc.1]
    calc c < lam * m₁ := hc.2
      _ ≤ lam * (δ / (2 * lam)) :=
          mul_le_mul_of_nonneg_left (hm₁_le.trans (min_le_right _ _)) hlam0.le
      _ = δ / 2 := by field_simp
      _ < δ := by linarith
  have hqc_gt : lam⁻¹ < q' c := by
    have hd := hδ_gt hc.1.le hc_dist
    rw [Real.dist_eq, hq'0] at hd
    linarith [(abs_lt.1 hd).1]
  rw [scalarChannelOverlap_rademacher_zero, sub_zero, sub_zero,
    eq_div_iff (mul_pos hlam0 hm₁_pos).ne'] at hmv
  have hg1_pos : 0 < scalarChannelOverlap ℛ (lam * m₁) - m₁ := by
    rw [← hmv]
    have : 1 < q' c * lam := by
      have := mul_lt_mul_of_pos_right hqc_gt hlam0
      rwa [inv_mul_cancel₀ hlam0.ne'] at this
    have := mul_lt_mul_of_pos_left this hm₁_pos
    linarith
  exact sub_pos.1 hg1_pos

/-- **Above the threshold every maximizer is positive**: for signs `±1` with equal probability and
`1 < lam`, a maximizer of the replica-symmetric free entropy on `[0, 1]` is not zero. -/
theorem pos_of_isMaxOn_spikeRSFreeEntropy_rademacher {lam m : ℝ} (hlam : 1 < lam)
    (hm : m ∈ Icc (0 : ℝ) 1) (hmax : IsMaxOn (spikeRSFreeEntropy ℛ lam) (Icc 0 1) m) : 0 < m := by
  have hlam0 : 0 < lam := by linarith
  obtain ⟨m₀, hpos, hlt, h⟩ := exists_forall_lt_scalarChannelOverlap_rademacher hlam
  exact pos_of_isMaxOn_spikeRSFreeEntropy (S := Icc 0 1)
    (TauCeti.integrable_pow_of_ae_abs_le ae_abs_le_one_rademacherMeasure 2) hlam0 hpos
    (fun c hc => h c ⟨hc.1, hc.2.le⟩) ⟨hpos.le, hlt.le⟩ hm.1 hmax

/-- **Exercise 8.2 (model 1), supercritical existence:** for `1 < lam`, there exists
`m ∈ Ioo 0 1` solving `m = q(lam * m)` for the Rademacher prior. -/
theorem exists_pos_rademacher_selfConsistent_of_one_lt {lam : ℝ} (hlam : 1 < lam) :
    ∃ m ∈ Set.Ioo 0 1, m = scalarChannelOverlap ℛ (lam * m) := by
  have hlam0 : 0 < lam := by linarith
  obtain ⟨m₁, hm₁_pos, hm₁_lt, hgt⟩ := exists_forall_lt_scalarChannelOverlap_rademacher hlam
  replace hgt := hgt m₁ ⟨hm₁_pos, le_rfl⟩
  have hg1_pos : 0 < scalarChannelOverlap ℛ (lam * m₁) - m₁ := sub_pos.2 hgt
  have hg2_nonpos : scalarChannelOverlap ℛ (lam * 1) - 1 ≤ 0 := by
    linarith [scalarChannelOverlap_rademacher_lt_one (lam * 1)]
  set g : ℝ → ℝ := fun m => scalarChannelOverlap ℛ (lam * m) - m
  have hg_cont : ContinuousOn g (Icc m₁ 1) :=
    ((continuousOn_scalarChannelOverlap_rademacher.comp (by fun_prop)
      fun m (hm : m ∈ Icc m₁ 1) => mul_nonneg hlam0.le (hm₁_pos.le.trans hm.1))).sub
      continuousOn_id
  obtain ⟨m, hm, hmz⟩ :=
    intermediate_value_Icc' hm₁_lt.le hg_cont ⟨hg2_nonpos, hg1_pos.le⟩
  refine ⟨m, ⟨lt_of_lt_of_le hm₁_pos hm.1, ?_⟩, by dsimp only [g] at hmz; linarith⟩
  by_contra h1; push Not at h1
  have hm_eq : m = 1 := le_antisymm hm.2 h1
  subst hm_eq
  have := scalarChannelOverlap_rademacher_lt_one (lam * 1)
  dsimp only [g] at hmz; linarith

/-- **Exercise 8.2 (model 1), exact Rademacher phase transition:** the self-consistent equation
`m = q(lam * m)` has a positive solution iff `lam > 1`. -/
theorem exists_pos_rademacher_selfConsistent_iff {lam : ℝ} (hlam : 0 ≤ lam) :
    (∃ m > 0, m = scalarChannelOverlap ℛ (lam * m)) ↔ 1 < lam := by
  constructor
  · rintro ⟨m, hm, heq⟩
    by_contra hle; push Not at hle
    exact hm.ne' (rademacher_selfConsistent_eq_zero_of_le_one hlam hle hm.le heq)
  · intro h1
    obtain ⟨m, hm, heq⟩ := exists_pos_rademacher_selfConsistent_of_one_lt h1
    exact ⟨m, hm.1, heq⟩

end RademacherTransition

end ProbabilityTheory
