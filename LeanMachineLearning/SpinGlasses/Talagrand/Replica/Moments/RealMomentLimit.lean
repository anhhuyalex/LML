/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Probability.Gibbs.Gaussian.PartitionMomentComparison
import LeanMachineLearning.SpinGlasses.Talagrand.GuerraReplicaSymmetric.SKRandomField
import LeanMachineLearning.SpinGlasses.Talagrand.Replica.Moments.Concentration
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.ChangeOfVariables
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.IntegrationByParts.GaussianVector
public import LeanMachineLearning.SpinGlasses.Talagrand.SKModel.Energy
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Def
import LeanMachineLearning.ForMathlib.Analysis.Subadditive
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.StandardVector.GaussianPiExp
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.StandardVector.InnerPowMoments
import LeanMachineLearning.SpinGlasses.Basic
import LeanMachineLearning.SpinGlasses.Panchenko.Foundations.GuerraToninelli
import LeanMachineLearning.SpinGlasses.Talagrand.DecoupledSystems.SKFirstMoment
import LeanMachineLearning.SpinGlasses.Talagrand.Replica.Moments.RealPowers
import Statlib.ForMathlib.MeasureTheory.Constructions.Pi

/-!
# Existence of the limits of the real moments of the SK partition function

Talagrand, *Mean Field Models for Spin Glasses*, Vol. I, end of Section 1.13.  The book says that
for small `β` the limit `ψ(t)` of `ψ_N(t) = N⁻¹ log 𝔼 Z_N^t` exists and is differentiable at `0`,
which justifies the exchange of the limits `N → ∞` and `t → 0` in Eq. (1.410).  It gives no proof.
Here both statements are proved for all real `β`, `h` and `t`, with the argument of Guerra and
Toninelli.

## Mathematical overview

For real `t`, the moments `𝔼 (∑ₐ exp (xₐ + hₐ))^t` of two Gaussian fields with equal variances and
ordered covariances are ordered, with a direction given by the sign of `t (t - 1)`
(`ProbabilityTheory.integral_exp_mul_log_sum_exp_prod_comparison`).  This is applied to
the energies of two independent systems of sizes `N` and `M` and of one system of size `N + M`.
Adding to each energy an independent Gaussian constant of variance `β²/2` makes the covariance equal
to `(β²/2) N R²`, so that the variances agree; the constant multiplies `𝔼 Z_N^t` by
`exp (t² β² / 4)`.  Thus `log 𝔼 Z_N^t + t² β² / 4` is superadditive in `N` for `0 ≤ t ≤ 1` and
subadditive for the other `t`, and Fekete's lemma applies.

## Main results

* `SpinGlasses.integral_rpow_skPartition_mul_comparison`: the moments for `N + M` spins against the
  product of the moments for `N` and for `M` spins.
* `SpinGlasses.exists_tendsto_inv_mul_log_integral_rpow_skPartition`: the limit `ψ(t)` exists.
* `SpinGlasses.exists_tendsto_skPartition_pressure_hasDerivAt`: the limits `p` of `N⁻¹ 𝔼 log Z_N`
  and `ψ(t)` exist, and `ψ'(0) = p`.
-/

public section

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Matrix Topology Real

namespace SpinGlasses

/-- **The energy with an added Gaussian constant.**  On `(couplings) × ℝ` with the standard Gaussian
law, the field `(β/√N) ∑_{i<j} g_{ij} σ_i σ_j + (β/√2) x` is Gaussian and centered, with covariance
`(β²/2) N R²`. -/
theorem sk_pair_field_add_const_law {N : ℕ} (hN : 0 < N) (β : ℝ) :
    HasGaussianLaw (fun (z : (FinPairs N → ℝ) × ℝ) (σ : Fin N → ℤˣ) => (√N)⁻¹ * β *
        ∑ p : FinPairs N, z.1 p * ((σ p.val.1 : ℤ) : ℝ) * ((σ p.val.2 : ℤ) : ℝ) + (√2)⁻¹ * β * z.2)
      ((Measure.pi fun _ : FinPairs N => gaussianReal 0 1).prod (gaussianReal 0 1)) ∧
    (∀ σ : Fin N → ℤˣ, ∫ z : (FinPairs N → ℝ) × ℝ, ((√N)⁻¹ * β *
        ∑ p : FinPairs N, z.1 p * ((σ p.val.1 : ℤ) : ℝ) * ((σ p.val.2 : ℤ) : ℝ) + (√2)⁻¹ * β * z.2)
      ∂((Measure.pi fun _ : FinPairs N => gaussianReal 0 1).prod (gaussianReal 0 1)) = 0) ∧
    ∀ σ τ : Fin N → ℤˣ, ∫ z : (FinPairs N → ℝ) × ℝ, ((√N)⁻¹ * β *
        ∑ p : FinPairs N, z.1 p * ((σ p.val.1 : ℤ) : ℝ) * ((σ p.val.2 : ℤ) : ℝ) +
          (√2)⁻¹ * β * z.2) * ((√N)⁻¹ * β *
        ∑ p : FinPairs N, z.1 p * ((τ p.val.1 : ℤ) : ℝ) * ((τ p.val.2 : ℤ) : ℝ) +
          (√2)⁻¹ * β * z.2)
      ∂((Measure.pi fun _ : FinPairs N => gaussianReal 0 1).prod (gaussianReal 0 1)) =
        β ^ 2 / 2 * (N * ((N : ℝ)⁻¹ *
          ((fun i => ((σ i : ℤ) : ℝ)) ⬝ᵥ fun i => ((τ i : ℤ) : ℝ))) ^ 2) := by
  have hid : HasGaussianLaw (fun x (_ : Unit) => (√2)⁻¹ * β * x) (gaussianReal 0 1) :=
    (IsGaussian.hasGaussianLaw_id (μ := gaussianReal 0 1)).map_fun
      (ContinuousLinearMap.pi fun _ : Unit => ((√2)⁻¹ * β) • ContinuousLinearMap.id ℝ ℝ)
  have hid0 : ∀ _ : Unit, ∫ x, (√2)⁻¹ * β * x ∂(gaussianReal 0 1) = 0 := fun _ => by
    rw [integral_const_mul, integral_id_gaussianReal, mul_zero]
  obtain ⟨h1, h2, h3⟩ := (hasGaussianLaw_sk_pair_field N ((√N)⁻¹ * β)).add_prod_of_centered hid
    (integral_sk_pair_field_eq_zero N _) hid0 (κ := Fin N → ℤˣ) (fun σ => σ) fun _ => ()
  refine ⟨h1, h2, fun σ τ => (h3 σ τ).trans ?_⟩
  have hNr : (N : ℝ) ≠ 0 := (Nat.cast_pos.2 hN).ne'
  have hv : ∫ x, (√2)⁻¹ * β * x * ((√2)⁻¹ * β * x) ∂(gaussianReal 0 1) = β ^ 2 / 2 := by
    have : ∀ x : ℝ, (√2)⁻¹ * β * x * ((√2)⁻¹ * β * x) = β ^ 2 / 2 * x ^ 2 := fun x => by
      rw [show (√2)⁻¹ * β * x * ((√2)⁻¹ * β * x) = (√2 ^ 2)⁻¹ * β ^ 2 * x ^ 2 by ring,
        Real.sq_sqrt zero_le_two]
      ring
    simp_rw [this]
    rw [integral_const_mul, integral_sq_gaussianReal_zero_one, mul_one]
  rw [integral_sk_pair_field_mul_eq_overlap hN, hv]
  field_simp
  ring

/-- **The real moment with an added Gaussian constant.**  The constant `(β/√2) x` multiplies the
moment `𝔼 Z_N^t` by `exp (t² β² / 4)`. -/
theorem integral_exp_mul_log_sk_partition_add_const (N : ℕ) (β h t : ℝ) :
    ∫ z : (FinPairs N → ℝ) × ℝ, Real.exp (t * Real.log (∑ σ : Fin N → ℤˣ, Real.exp ((√N)⁻¹ * β *
        ∑ p : FinPairs N, z.1 p * ((σ p.val.1 : ℤ) : ℝ) * ((σ p.val.2 : ℤ) : ℝ) +
          (√2)⁻¹ * β * z.2 + h * ∑ i, ((σ i : ℤ) : ℝ))))
      ∂((Measure.pi fun _ : FinPairs N => gaussianReal 0 1).prod (gaussianReal 0 1)) =
    Real.exp (t ^ 2 * β ^ 2 / 4) * ∫ g : FinPairs N → ℝ,
      (∑ σ : Fin N → ℤˣ, Real.exp (skGibbsEnergy N β h g σ)) ^ t
      ∂(Measure.pi fun _ : FinPairs N => gaussianReal 0 1) := by
  have hpt : ∀ z : (FinPairs N → ℝ) × ℝ, Real.exp (t * Real.log (∑ σ : Fin N → ℤˣ,
      Real.exp ((√N)⁻¹ * β *
        ∑ p : FinPairs N, z.1 p * ((σ p.val.1 : ℤ) : ℝ) * ((σ p.val.2 : ℤ) : ℝ) +
          (√2)⁻¹ * β * z.2 + h * ∑ i, ((σ i : ℤ) : ℝ)))) =
      (∑ σ : Fin N → ℤˣ, Real.exp (skGibbsEnergy N β h z.1 σ)) ^ t *
        Real.exp (t * ((√2)⁻¹ * β) * z.2) := fun z => by
    have : ∀ σ : Fin N → ℤˣ, Real.exp ((√N)⁻¹ * β *
        ∑ p : FinPairs N, z.1 p * ((σ p.val.1 : ℤ) : ℝ) * ((σ p.val.2 : ℤ) : ℝ) +
          (√2)⁻¹ * β * z.2 + h * ∑ i, ((σ i : ℤ) : ℝ)) =
        Real.exp (skGibbsEnergy N β h z.1 σ) * Real.exp ((√2)⁻¹ * β * z.2) := fun σ => by
      rw [← Real.exp_add, skGibbsEnergy_def]
      congr 1
      ring
    simp_rw [this]
    rw [← Finset.sum_mul, Real.log_mul (skPartition_pos N β h z.1).ne' (Real.exp_ne_zero _),
      Real.log_exp]
    rw [skPartition_rpow_eq_exp_mul_log, ← Real.exp_add]
    congr 1
    ring
  simp_rw [hpt]
  rw [integral_prod_mul (fun g : FinPairs N → ℝ =>
      (∑ σ : Fin N → ℤˣ, Real.exp (skGibbsEnergy N β h g σ)) ^ t)
    (fun x : ℝ => Real.exp (t * ((√2)⁻¹ * β) * x)), integral_exp_mul_gaussianReal_zero_one,
    mul_comm]
  rw [show (t * ((√2)⁻¹ * β)) ^ 2 / 2 = t ^ 2 * β ^ 2 * (√2 ^ 2)⁻¹ / 2 by ring,
    Real.sq_sqrt zero_le_two]
  congr 2
  ring

/-- **The limit of the free energy for a constant field** (Talagrand, Theorem 1.3.9), in terms of
`skGibbsEnergy`. -/
theorem exists_tendsto_inv_mul_integral_log_skPartition (β h : ℝ) :
    ∃ p : ℝ, Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * ∫ g : FinPairs N → ℝ,
        Real.log (∑ σ : Fin N → ℤˣ, Real.exp (skGibbsEnergy N β h g σ))
        ∂(Measure.pi fun _ : FinPairs N => gaussianReal 0 1)) atTop (𝓝 p) := by
  simp only [skGibbsEnergy_def, Finset.mul_sum (s := Finset.univ) (a := h)]
  refine ⟨_, (tendsto_div_atTop_sSup_of_superadditive (C := Real.log 2 +
    ∫ x, Real.log (Real.cosh (β * √0 * x + h)) ∂(gaussianReal 0 1) + β ^ 2 / 4 * (1 - 0) ^ 2)
    (fun N M hN hM => integral_log_sk_partition_site_field_add_le hN hM β fun _ => h)
    fun N hN => (integral_log_sk_partition_site_field_le hN β le_rfl fun _ => h).trans_eq ?_).congr
      fun N => div_eq_inv_mul _ _⟩
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- **Comparison of the real moments of one system and of two independent systems.**  Let
`E_N = exp (t² β² / 4) 𝔼 Z_N^t`.  For `0 ≤ t ≤ 1`, `E_N E_M ≤ E_{N+M}`, and for `t ≤ 0` or `t ≥ 1`,
`E_{N+M} ≤ E_N E_M`. -/
theorem integral_rpow_skPartition_mul_comparison {N M : ℕ} (hN : 0 < N) (hM : 0 < M)
    (β h t : ℝ) {E : ℕ → ℝ} (hE : ∀ n, E n = Real.exp (t ^ 2 * β ^ 2 / 4) * ∫ g : FinPairs n → ℝ,
      (∑ σ : Fin n → ℤˣ, Real.exp (skGibbsEnergy n β h g σ)) ^ t
      ∂(Measure.pi fun _ : FinPairs n => gaussianReal 0 1)) :
    (t * (t - 1) ≤ 0 → E N * E M ≤ E (N + M)) ∧ (0 ≤ t * (t - 1) → E (N + M) ≤ E N * E M) := by
  have hNM : 0 < N + M := add_pos hN hM
  obtain ⟨hlN, h0N, hcN⟩ := sk_pair_field_add_const_law hN β
  obtain ⟨hlM, h0M, hcM⟩ := sk_pair_field_add_const_law hM β
  obtain ⟨hlF, h0F, hcF⟩ := sk_pair_field_add_const_law hNM β
  have hself : ∀ {n : ℕ}, 0 < n → ∀ σ : Fin n → ℤˣ,
      (n : ℝ)⁻¹ * ((fun i => ((σ i : ℤ) : ℝ)) ⬝ᵥ fun i => ((σ i : ℤ) : ℝ)) = 1 := fun hn σ => by
    rw [dotProduct_units_cast_self, Fintype.card_fin, inv_mul_cancel₀ (Nat.cast_pos.2 hn).ne']
  have key := integral_exp_mul_log_sum_exp_prod_comparison (hlF.reindex (Fin.appendEquiv N M)) hlN
    hlM (fun p => h0F _) h0N h0M
    (fun p => by
      simp only [hcN, hcM, hcF, hself hN, hself hM, hself hNM]
      push_cast
      ring)
    (fun p q => by
      rw [hcN, hcM, hcF, ← mul_add]
      exact mul_le_mul_of_nonneg_left (add_mul_apply_overlap_append_le (ξ := fun x => x ^ 2)
        (Even.convexOn_pow even_two |>.subset (Set.subset_univ _) (convex_Icc _ _)) hN hM p.1 q.1
        p.2 q.2) (by positivity)) t
    (fun σ => h * ∑ i, ((σ i : ℤ) : ℝ)) fun σ => h * ∑ i, ((σ i : ℤ) : ℝ)
  have hF : ∀ z : (FinPairs (N + M) → ℝ) × ℝ, ∑ p : (Fin N → ℤˣ) × (Fin M → ℤˣ),
      Real.exp ((√((N + M : ℕ) : ℝ))⁻¹ * β * ∑ r : FinPairs (N + M), z.1 r *
        (((Fin.appendEquiv N M p r.val.1 : ℤˣ) : ℤ) : ℝ) *
          (((Fin.appendEquiv N M p r.val.2 : ℤˣ) : ℤ) : ℝ) +
          (√2)⁻¹ * β * z.2 + (h * ∑ i, ((p.1 i : ℤ) : ℝ) + h * ∑ i, ((p.2 i : ℤ) : ℝ))) =
      ∑ σ : Fin (N + M) → ℤˣ, Real.exp ((√((N + M : ℕ) : ℝ))⁻¹ * β *
        ∑ r : FinPairs (N + M), z.1 r * ((σ r.val.1 : ℤ) : ℝ) * ((σ r.val.2 : ℤ) : ℝ) +
          (√2)⁻¹ * β * z.2 + h * ∑ i, ((σ i : ℤ) : ℝ)) := fun z => by
    rw [← Equiv.sum_comp (Fin.appendEquiv N M)]
    refine Finset.sum_congr rfl fun p _ => congrArg Real.exp (congrArg _ ?_)
    simp [Fin.sum_univ_add, mul_add]
  simp only [hF, integral_exp_mul_log_sk_partition_add_const, ← hE] at key
  exact key

/-- **The limit of the real moments of the partition function** (Talagrand, end of Section 1.13).
For all real `β`, `h` and `t`, `N⁻¹ log 𝔼 Z_N^t` converges as `N → ∞`. -/
theorem exists_tendsto_inv_mul_log_integral_rpow_skPartition (β h t : ℝ) :
    ∃ L : ℝ, Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * Real.log (∫ g : FinPairs N → ℝ,
        (∑ σ : Fin N → ℤˣ, Real.exp (skGibbsEnergy N β h g σ)) ^ t
        ∂(Measure.pi fun _ : FinPairs N => gaussianReal 0 1))) atTop (𝓝 L) := by
  obtain ⟨p, hp⟩ := exists_tendsto_inv_mul_integral_log_skPartition β h
  set ψ : ℕ → ℝ := fun N => Real.log (∫ g : FinPairs N → ℝ,
    (∑ σ : Fin N → ℤˣ, Real.exp (skGibbsEnergy N β h g σ)) ^ t
    ∂(Measure.pi fun _ : FinPairs N => gaussianReal 0 1))
  set c : ℝ := t ^ 2 * β ^ 2 / 4
  have hpos : ∀ N, 0 < ∫ g : FinPairs N → ℝ,
      (∑ σ : Fin N → ℤˣ, Real.exp (skGibbsEnergy N β h g σ)) ^ t
      ∂(Measure.pi fun _ : FinPairs N => gaussianReal 0 1) := fun N => by
    simp_rw [skPartition_rpow_eq_exp_mul_log]
    exact integral_exp_pos (integrable_exp_mul_log_skPartition N β h t)
  have hlog : ∀ N, Real.log (Real.exp c * ∫ g : FinPairs N → ℝ,
      (∑ σ : Fin N → ℤˣ, Real.exp (skGibbsEnergy N β h g σ)) ^ t
      ∂(Measure.pi fun _ : FinPairs N => gaussianReal 0 1)) = c + ψ N := fun N => by
    rw [Real.log_mul (Real.exp_ne_zero _) (hpos N).ne', Real.log_exp]
  -- the quotients `ψ N / N` are bounded, by the quadratic bounds around `t p_N`
  obtain ⟨B, hB⟩ : ∃ B, ∀ N : ℕ, 0 < N → |(N : ℝ)⁻¹ * ψ N| ≤ B := by
    obtain ⟨A, hA⟩ := (hp.const_mul t).abs.bddAbove_range
    refine ⟨A + β ^ 2 * t ^ 2 / 2, fun N hN => ?_⟩
    have h1 := inv_mul_log_integral_rpow_skPartition_sandwich (N := N) β h hN t
    have h2 := abs_le.1 (hA ⟨N, rfl⟩)
    have h3 : 0 ≤ β ^ 2 * t ^ 2 / 2 := by positivity
    exact abs_le.2 ⟨by linarith [h1.1, h2.1], by linarith [h1.2, h2.2]⟩
  -- superadditivity or subadditivity of `c + ψ N`
  have hcmp := fun {N M : ℕ} (hN : 0 < N) (hM : 0 < M) =>
    integral_rpow_skPartition_mul_comparison hN hM β h t (E := fun n => Real.exp c *
      ∫ g : FinPairs n → ℝ, (∑ σ : Fin n → ℤˣ, Real.exp (skGibbsEnergy n β h g σ)) ^ t
      ∂(Measure.pi fun _ : FinPairs n => gaussianReal 0 1)) fun _ => rfl
  have hEpos := fun N => mul_pos (Real.exp_pos c) (hpos N)
  have hlim : ∃ L, Tendsto (fun N : ℕ => (c + ψ N) / N) atTop (𝓝 L) := by
    have hbd : ∀ N : ℕ, 0 < N → |c + ψ N| ≤ N * (|c| + B) := fun N hN => by
      have hNr : (1 : ℝ) ≤ N := Nat.one_le_cast.2 hN
      have h1 := hB N hN
      rw [abs_mul, abs_of_nonneg (inv_nonneg.2 (Nat.cast_nonneg N)),
        inv_mul_le_iff₀ (zero_lt_one.trans_le hNr)] at h1
      have h2 := mul_le_mul_of_nonneg_right hNr (abs_nonneg c)
      linarith [abs_add_le c (ψ N)]
    refine exists_tendsto_div_atTop_of_superadditive_or_subadditive
      ((le_total (t * (t - 1)) 0).imp (fun ht N M hN hM => ?_) fun ht N M hN hM => ?_) hbd
    · rw [← hlog, ← hlog, ← hlog, ← Real.log_mul (hEpos N).ne' (hEpos M).ne']
      exact Real.log_le_log (mul_pos (hEpos N) (hEpos M)) ((hcmp hN hM).1 ht)
    · rw [← hlog, ← hlog, ← hlog, ← Real.log_mul (hEpos N).ne' (hEpos M).ne']
      exact Real.log_le_log (hEpos _) ((hcmp hN hM).2 ht)
  obtain ⟨L, hL⟩ := hlim
  refine ⟨L, ?_⟩
  have := hL.sub (tendsto_const_div_atTop_nhds_zero_nat c)
  rw [sub_zero] at this
  exact this.congr fun N => by rw [← sub_div, add_sub_cancel_left, div_eq_inv_mul]

/-- **The exchange of the limits `N → ∞` and `t → 0`** in Eq. (1.410) (Talagrand, end of
Section 1.13), for all real `β` and `h`: the limits `p` of `N⁻¹ 𝔼 log Z_N` and `ψ(t)` of
`N⁻¹ log 𝔼 Z_N^t` exist, and `ψ` is differentiable at `0` with `ψ'(0) = p`. -/
theorem exists_tendsto_skPartition_pressure_hasDerivAt (β h : ℝ) :
    ∃ (p : ℝ) (ψ : ℝ → ℝ),
      Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * ∫ g : FinPairs N → ℝ,
        Real.log (∑ σ : Fin N → ℤˣ, Real.exp (skGibbsEnergy N β h g σ))
        ∂(Measure.pi fun _ : FinPairs N => gaussianReal 0 1)) atTop (𝓝 p) ∧
      (∀ t, Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * Real.log (∫ g : FinPairs N → ℝ,
        (∑ σ : Fin N → ℤˣ, Real.exp (skGibbsEnergy N β h g σ)) ^ t
        ∂(Measure.pi fun _ : FinPairs N => gaussianReal 0 1))) atTop (𝓝 (ψ t))) ∧
      HasDerivAt ψ p 0 := by
  obtain ⟨p, hp⟩ := exists_tendsto_inv_mul_integral_log_skPartition β h
  choose ψ hψ using exists_tendsto_inv_mul_log_integral_rpow_skPartition β h
  exact ⟨p, ψ, hp, hψ, hasDerivAt_zero_of_tendsto_inv_mul_log_integral_rpow_skPartition β h hp
    (Eventually.of_forall hψ)⟩

end SpinGlasses
