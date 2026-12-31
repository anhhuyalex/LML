/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Analysis.RatioBound
import LeanMachineLearning.SpinGlasses.Talagrand.SKModel.Notation
import LeanMachineLearning.SpinGlasses.Talagrand.OverlapCLT.Global.SKOverlapCLTGlobalRecurrence
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Moments.GaussianClassRecurrence
public import Mathlib.Analysis.SpecificLimits.Basic
public import LeanMachineLearning.SpinGlasses.Talagrand.OverlapCLT.ReplicaSymmetricParameters
import LeanMachineLearning.SpinGlasses.Talagrand.OverlapCLT.Single.SKOverlapCLTSingleFinal
import LeanMachineLearning.SpinGlasses.Talagrand.SKModel.FixedPoint

/-!
# The Gaussian law of `T` (Talagrand, Theorem 1.10.1, the factors `T`)

The recurrence of `SKOverlapCLTGlobalRecurrence.lean` is the two-factor recurrence of the generic
Gaussian class engine with a single class, so `𝔼 T^k` is the `k`-th moment of a centered Gaussian
of variance `C²/(N+1)` up to `O(k+1)`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset
open scoped BigOperators Real

namespace SpinGlasses

/-- The variance `C² = skGlobalLimitVariance β q q̂` of Theorem 1.10.1 and its denominator are
bounded: if `1 - β² α ≥ A⁻¹` for `α = 1 - 2q + q̂`, then the denominator is at least `A⁻¹` and
`|C²| ≤ 14 A⁴`. -/
theorem sk_global_variance_coefficient_bounds {β h q qhat A : ℝ} (hA : 1 ≤ A)
    (hβ : β ^ 2 ≤ A)
    (hfix : ∫ t : ℝ, Real.tanh (β * Real.sqrt q * t + h) ^ 2 ∂gaussianReal 0 1 = q)
    (hqhat : qhat = ∫ t : ℝ, Real.tanh (β * t * Real.sqrt q + h) ^ 4 ∂gaussianReal 0 1)
    (hAT : A⁻¹ ≤ 1 - β ^ 2 * (qhat - 2 * q + 1)) :
    A⁻¹ ≤ 1 - β ^ 2 * (1 - 4 * q + 3 * qhat) ∧ |skGlobalLimitVariance β q qhat| ≤ 14 * A ^ 4 := by
  have hA0 : 0 < A := one_pos.trans_le hA
  obtain ⟨hdq, hD', hB0, hB2'⟩ := sk_single_variance_coefficient_bounds hA0 hfix hqhat hAT
  have hq : q ∈ Set.Icc (0 : ℝ) 1 := fixedPoint_mem_Icc hfix
  have hqh0 : 0 ≤ qhat := hqhat ▸ integral_nonneg fun t => by positivity
  have hA2 : skPairLimitVariance β q qhat ∈ Set.Icc 0 A := div_mem_Icc_of_inv_le hA0 hAT
    (hqhat ▸ tanh_fourth_sub_two_mul_add_one_mem_Icc_of_fixedPoint hfix)
  have hqq : |qhat - q ^ 2| ≤ 1 := by
    rw [abs_le]
    constructor <;> nlinarith only [hq.1, hq.2, hqh0, hdq]
  have h3q : |2 * q + q ^ 2 - 3 * qhat| ≤ 3 := by
    rw [abs_le]
    constructor <;> nlinarith only [hq.1, hq.2, hqh0, hdq]
  have t1 : |β ^ 2 * (qhat - q ^ 2) * skPairLimitVariance β q qhat| ≤ A * 1 * A := by
    rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg β), abs_of_nonneg hA2.1]
    exact mul_le_mul (mul_le_mul hβ hqq (abs_nonneg _) hA0.le) hA2.2 hA2.1 (by positivity)
  have t2 : |2 * β ^ 2 * (2 * q + q ^ 2 - 3 * qhat) * skSingleLimitVariance β q qhat| ≤
      2 * A * 3 * A ^ 2 := by
    simp only [abs_mul, abs_of_nonneg hB0, abs_of_nonneg (sq_nonneg β), abs_two]
    gcongr
  have hE0 : |(qhat - q ^ 2) + β ^ 2 * (qhat - q ^ 2) * skPairLimitVariance β q qhat +
      2 * β ^ 2 * (2 * q + q ^ 2 - 3 * qhat) * skSingleLimitVariance β q qhat| ≤ 14 * A ^ 3 := by
    have p1 : 1 ≤ A ^ 3 := one_le_pow₀ hA
    have p2 : A ^ 2 ≤ A ^ 3 := pow_le_pow_right₀ hA (by norm_num)
    calc _ ≤ |qhat - q ^ 2| + |β ^ 2 * (qhat - q ^ 2) * skPairLimitVariance β q qhat| +
          |2 * β ^ 2 * (2 * q + q ^ 2 - 3 * qhat) * skSingleLimitVariance β q qhat| :=
        abs_add_three _ _ _
      _ ≤ 1 + A * 1 * A + 2 * A * 3 * A ^ 2 := add_le_add (add_le_add hqq t1) t2
      _ ≤ 14 * A ^ 3 := by linarith only [p1, p2]
  exact ⟨hD', (abs_div_le_mul_of_inv_le hA0 hD' hE0).trans_eq (by ring)⟩

/-- The global Gaussian variance is nonnegative, including degenerate parameter choices.
The proof uses the degree-two recurrence and positivity of actual second moments. -/
theorem sk_T_global_variance_nonneg {Θ : Set (ℝ × ℝ × ℝ)}
    (hΘ : IsUniformlyReplicaSymmetric Θ) {β h q qhat : ℝ} (hx : (β, h, q) ∈ Θ)
    (hqhat : qhat = ∫ t : ℝ, Real.tanh (β * t * Real.sqrt q + h) ^ 4 ∂gaussianReal 0 1) :
    0 ≤ skGlobalLimitVariance β q qhat := by
  obtain ⟨C, -, hC⟩ := sk_T_global_recurrence_uniform hΘ (V := Fin 2) (0 : Fin 2)
  have hbound : ∀ N : ℕ, -(C / Real.sqrt ((N : ℝ) + 1)) ≤ skGlobalLimitVariance β q qhat := by
    intro N
    let b : (FinPairs (N + 1) → ℝ) → Fin (N + 1) → ℝ := fun g i =>
      ∫ σ : Fin (N + 1) → ℤˣ, (σ i : ℝ) ∂(Measure.count.tilted ((skEnergy% N β h) g))
    let ν : ℕ → ℝ := fun j => ∫ g, ((N + 1 : ℝ)⁻¹ * ∑ i, b g i * b g i - q) ^ j
      ∂(Measure.pi fun _ : FinPairs (N + 1) => gaussianReal 0 1)
    have ht := hC β h q qhat hx hqhat.symm N b (fun _ _ => rfl) ν fun _ => rfl
    have h0 : ν 0 = 1 := by simp [ν]
    have hpos : 0 ≤ ν 2 := integral_nonneg fun _ => sq_nonneg _
    norm_num only [Fintype.card_fin, h0, one_mul, mul_one] at ht
    have hN : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    have hrpow : ((N : ℝ) + 1) ^ (3 / 2 : ℝ) =
        ((N : ℝ) + 1) * Real.sqrt ((N : ℝ) + 1) := by
      rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hN,
        Real.rpow_one, Real.sqrt_eq_rpow]
    rw [hrpow] at ht
    have he : -(C / (((N : ℝ) + 1) * Real.sqrt ((N : ℝ) + 1))) ≤
        skGlobalLimitVariance β q qhat / (N + 1 : ℝ) := by linarith [(abs_le.mp ht).2]
    have hh := mul_le_mul_of_nonneg_left he hN.le
    convert hh using 1 <;> field_simp
  have hn : Filter.Tendsto (fun N : ℕ => (N : ℝ) + 1) Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have hz : Filter.Tendsto (fun N : ℕ => C / Real.sqrt ((N : ℝ) + 1)) Filter.atTop (nhds 0) :=
    (Real.tendsto_sqrt_atTop.comp hn).const_div_atTop C
  simpa only [neg_zero] using le_of_tendsto hz.neg (Filter.Eventually.of_forall hbound)

/-- **`𝔼 T^k` is a Gaussian moment** (Theorem 1.10.1 for the factors `T` alone). -/
theorem sk_T_global_gaussian_moment_uniform
    {Θ : Set (ℝ × ℝ × ℝ)} (hΘ : IsUniformlyReplicaSymmetric Θ) (k : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ (β h q qhat : ℝ), (β, h, q) ∈ Θ →
      ∫ t : ℝ, Real.tanh (β * t * Real.sqrt q + h) ^ 4 ∂gaussianReal 0 1 = qhat → ∀ N : ℕ,
      ∀ bmean : (FinPairs (N + 1) → ℝ) → Fin (N + 1) → ℝ,
      (∀ g i, bmean g i = ∫ σ : Fin (N + 1) → ℤˣ, (σ i : ℝ)
        ∂(Measure.count.tilted ((skEnergy% N β h) g))) →
    |(∫ g, ((N + 1 : ℝ)⁻¹ * ∑ i, bmean g i * bmean g i - q) ^ k
        ∂(Measure.pi fun _ : FinPairs (N + 1) => gaussianReal 0 1)) -
      ∫ x : ℝ, (Real.sqrt (skGlobalLimitVariance β q qhat / (N + 1 : ℝ)) * x) ^ k
        ∂gaussianReal 0 1| ≤
      K / ((N : ℝ) + 1) ^ (((k + 1 : ℕ) : ℝ) / 2) := by
  obtain ⟨A₀, hA₀, hbd⟩ := hΘ.exists_bound
  let qhat : ℝ × ℝ × ℝ → ℝ := fun θ =>
    ∫ t : ℝ, Real.tanh (θ.1 * t * Real.sqrt θ.2.2 + θ.2.1) ^ 4 ∂gaussianReal 0 1
  let c : ℝ × ℝ × ℝ → ℝ := fun θ => skGlobalLimitVariance θ.1 θ.2.2 (qhat θ)
  let b : ℝ × ℝ × ℝ → (N : ℕ) → (FinPairs (N + 1) → ℝ) → Fin (N + 1) → ℝ := fun θ N g i =>
    ∫ σ : Fin (N + 1) → ℤˣ, (σ i : ℝ) ∂(Measure.count.tilted ((skEnergy% N θ.1 θ.2.1) g))
  let ν : ℝ × ℝ × ℝ → ℕ → ℕ → ℝ := fun θ N k =>
    ∫ g, ((N + 1 : ℝ)⁻¹ * ∑ i, b θ N g i * b θ N g i - θ.2.2) ^ k
      ∂(Measure.pi fun _ : FinPairs (N + 1) => gaussianReal 0 1)
  obtain ⟨K, hK0, hK⟩ := exists_gaussian_moment_error_smul_of_recurrence (· ∈ Θ) ν c (14 * A₀ ^ 4)
    (fun θ hθ => sk_T_global_variance_nonneg hΘ hθ rfl)
    (fun θ hθ => (sk_global_variance_coefficient_bounds hA₀ (hbd hθ).1 (hΘ.fixedPoint hθ) rfl
      (hbd hθ).2).2) (fun k hk => by
      obtain ⟨C, hC0, hC⟩ := sk_T_global_recurrence_uniform hΘ (V := Fin k) ⟨0, hk⟩
      refine ⟨C, hC0.le, fun θ hθ N => ?_⟩
      have h := hC θ.1 θ.2.1 θ.2.2 (qhat θ) hθ rfl N (b θ N) (fun _ _ => rfl) (ν θ N) fun _ => rfl
      rw [Fintype.card_fin] at h
      refine Eq.trans_le ?_ h
      rw [Real.norm_eq_abs, smul_eq_mul]
      exact congrArg abs (by ring)) k
  refine ⟨K, hK0, fun β h q qhat hx hqhat N bmean hb => ?_⟩
  subst hqhat
  obtain rfl : bmean = _ := funext₂ hb
  have h0 : ν (β, h, q) N 0 = 1 := by simp [ν]
  have h1 := hK (β, h, q) hx N
  rw [h0, smul_eq_mul, mul_one] at h1
  exact h1

end SpinGlasses
