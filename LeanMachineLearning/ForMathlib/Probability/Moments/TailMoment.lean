/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Moment.QuantileTail
import LeanMachineLearning.ForMathlib.Probability.Moments.SubGaussian.Symmetrization
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Even moments from a Gaussian tail

Talagrand, *Spin Glasses*, (A.35) and (3.22). If `P (|Z| ≥ u) ≤ A exp (-u² / s)` for every `u > 0`,
that is `P (Z^(2k) > (s t)^k) ≤ A exp (-t)` for all `t > 0`, then `E Z^(2k) ≤ A k! s^k` by the
comparison with the exponential law and `∫₀^∞ t^k e^{-t} dt = k!`. Recentering at the mean costs
`2^(2k)` (3.22).

* `ProbabilityTheory.integral_pow_le_of_measureReal_abs_ge_le`: (A.35), for any finite measure.
* `ProbabilityTheory.integral_sub_integral_pow_le_of_measureReal_abs_sub_ge_le`: a tail around any
  number `a` (for instance a median) bounds the centered moments by `4^k A k! s^k`.
-/

@[expose] public section

open Filter MeasureTheory Set Real
open scoped Nat Topology

namespace ProbabilityTheory

/-- **Even moments from a Gaussian tail** (Talagrand (A.35)). For a finite measure `P`, if
`P (|Z| ≥ u) ≤ A exp (-u² / s)` for all `u > 0`, then `Z^(2k)` is integrable and
`E Z^(2k) ≤ A k! s^k` for every `k ≥ 1`. -/
theorem integral_pow_le_of_measureReal_abs_ge_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {Z : Ω → ℝ} (hZ : AEMeasurable Z P) {A s : ℝ} (hs : 0 < s)
    (htail : ∀ u, 0 < u → P.real {ω | u ≤ |Z ω|} ≤ A * Real.exp (-(u ^ 2 / s))) {k : ℕ}
    (hk : 1 ≤ k) :
    Integrable (fun ω => Z ω ^ (2 * k)) P ∧ ∫ ω, Z ω ^ (2 * k) ∂P ≤ A * k ! * s ^ k := by
  have hpow (t : ℝ) : (s * t) ^ k * exp (-t) = s ^ k * (t ^ k * exp (-(1 * t))) := by
    rw [mul_pow, one_mul, mul_assoc]
  obtain ⟨hi, hle⟩ := integrable_and_integral_le_mul_integral_mul_exp_neg (h := fun t ↦ (s * t) ^ k)
    (hZ.pow_const (2 * k)) (ae_of_all _ fun ω ↦ (even_two_mul k).pow_nonneg _)
    (fun t ht ↦ by positivity) (fun ε hε ↦ by
      have hc : Continuous fun t : ℝ ↦ (s * t) ^ k := by fun_prop
      have h0 : Tendsto (fun t : ℝ ↦ (s * t) ^ k) (𝓝[>] 0) (𝓝 0) :=
        (hc.tendsto' 0 0 (by simp [(Nat.one_le_iff_ne_zero.1 hk)])).mono_left nhdsWithin_le_nhds
      obtain ⟨t, ht, ht0⟩ := ((h0.eventually_lt_const hε).and self_mem_nhdsWithin).exists
      exact ⟨t, ht0, ht.le⟩)
    (by
      simp only [hpow]
      exact (TauCeti.integrableOn_pow_mul_exp_neg_mul_Ioi k one_pos).const_mul (s ^ k))
    (A := A) fun t ht ↦ by
      have h1 := htail √(s * t) (sqrt_pos.2 (by positivity))
      rw [sq_sqrt (by positivity), mul_div_cancel_left₀ _ hs.ne'] at h1
      refine (measureReal_mono (ofPred_subset_ofPred.2 fun ω hω ↦ ?_)).trans h1
      rw [sqrt_le_left (abs_nonneg _), sq_abs]
      rw [pow_mul] at hω
      exact (lt_of_pow_lt_pow_left₀ k (sq_nonneg _) hω).le
  refine ⟨hi, hle.trans_eq ?_⟩
  simp only [hpow]
  rw [integral_const_mul, TauCeti.integral_pow_mul_exp_neg_mul_Ioi k one_pos]
  simp only [one_pow, div_one]
  ring

/-- **Centered moments from a tail around any number** (Talagrand (A.35) and (3.22)). On a
probability space, if `P (|X - a| ≥ u) ≤ A exp (-u² / s)` for all `u > 0` (for instance `a` a
median of `X`), then `E (X - E X)^(2k) ≤ 4^k A k! s^k` for every `k ≥ 1`. -/
theorem integral_sub_integral_pow_le_of_measureReal_abs_sub_ge_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : AEMeasurable X P) (a : ℝ)
    {A s : ℝ} (hs : 0 < s)
    (htail : ∀ u, 0 < u → P.real {ω | u ≤ |X ω - a|} ≤ A * Real.exp (-(u ^ 2 / s))) {k : ℕ}
    (hk : 1 ≤ k) :
    Integrable (fun ω => (X ω - ∫ ω', X ω' ∂P) ^ (2 * k)) P ∧
      ∫ ω, (X ω - ∫ ω', X ω' ∂P) ^ (2 * k) ∂P ≤ 4 ^ k * (A * k ! * s ^ k) := by
  obtain ⟨hi, hle⟩ := integral_pow_le_of_measureReal_abs_ge_le (hX.sub_const a) hs htail hk
  obtain ⟨hi', hle'⟩ := integral_sub_integral_pow_two_mul_le hX.aestronglyMeasurable hi
  refine ⟨hi', hle'.trans ?_⟩
  rw [pow_mul, show (2 : ℝ) ^ 2 = 4 by norm_num]
  exact mul_le_mul_of_nonneg_left hle (by positivity)

end ProbabilityTheory
