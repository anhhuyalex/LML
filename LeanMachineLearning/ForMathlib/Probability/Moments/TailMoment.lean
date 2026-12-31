/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Moment.QuantileTail
import LeanMachineLearning.ForMathlib.Probability.Moments.SubGaussian.Symmetrization
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Probability.Moments.Variance

/-!
# Moments from a tail bound

If `P (‖Z‖ ≥ u) ≤ A exp (-u ^ q / s)` for every `u > 0`, then
`E ‖Z‖ ^ p ≤ A Γ(p / q + 1) s ^ (p / q)` for every real `p > 0`. The proof compares
`‖Z‖ ^ p` with a power of an exponential variable.

Talagrand, *Spin Glasses*, (A.35) and (3.22). If `P (|Z| ≥ u) ≤ A exp (-u² / s)` for every `u > 0`,
that is `P (Z^(2k) > (s t)^k) ≤ A exp (-t)` for all `t > 0`, then `E Z^(2k) ≤ A k! s^k` by the
general bound with `q = 2` and `p = 2 k`. Recentering at the mean costs `2^(2k)` (3.22).

* `ProbabilityTheory.integral_norm_rpow_le_of_measureReal_norm_ge_le`: the general bound.
* `ProbabilityTheory.integral_pow_le_of_measureReal_abs_ge_le`: (A.35), for any finite measure.
* `ProbabilityTheory.integral_sub_integral_pow_le_of_measureReal_abs_sub_ge_le`: a tail around any
  number `a` (for instance a median) bounds the centered moments by `4^k A k! s^k`.
* `ProbabilityTheory.abs_sub_integral_le_of_measureReal_abs_sub_ge_le`: such a number `a` is close
  to the mean.
-/

@[expose] public section

open Filter MeasureTheory Set Real
open scoped Nat Topology

namespace ProbabilityTheory

/-- **Moments from a tail that decays like the exponential of a power.** Let `Z` take values in a
normed group, and let `P` be a finite measure. If `P (‖Z‖ ≥ u) ≤ A exp (-u ^ q / s)` for all
`u > 0`, then `‖Z‖ ^ p` is integrable and `E ‖Z‖ ^ p ≤ A Γ(p / q + 1) s ^ (p / q)` for every real
`p > 0`. -/
theorem integral_norm_rpow_le_of_measureReal_norm_ge_le {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] {P : Measure Ω} [IsFiniteMeasure P] {Z : Ω → E}
    (hZ : AEStronglyMeasurable Z P) {A s p q : ℝ} (hs : 0 < s) (hp : 0 < p) (hq : 0 < q)
    (htail : ∀ u, 0 < u → P.real {ω | u ≤ ‖Z ω‖} ≤ A * exp (-(u ^ q / s))) :
    Integrable (fun ω ↦ ‖Z ω‖ ^ p) P ∧
      ∫ ω, ‖Z ω‖ ^ p ∂P ≤ A * Gamma (p / q + 1) * s ^ (p / q) := by
  have hpq : 0 < p / q := div_pos hp hq
  have hpow : EqOn (fun t : ℝ ↦ (s * t) ^ (p / q) * exp (-t))
      (fun t ↦ s ^ (p / q) * (exp (-t) * t ^ (p / q + 1 - 1))) (Ioi 0) := fun t ht ↦ by
    simp only [mul_rpow hs.le (mem_Ioi.1 ht).le, add_sub_cancel_right]
    ring
  obtain ⟨hi, hle⟩ := integrable_and_integral_le_mul_integral_mul_exp_neg
    (h := fun t ↦ (s * t) ^ (p / q)) (hZ.norm.aemeasurable.pow_const p)
    (ae_of_all _ fun ω ↦ by positivity) (fun t ht ↦ by positivity) (fun ε hε ↦ by
      have hc : ContinuousAt (fun t : ℝ ↦ (s * t) ^ (p / q)) 0 :=
        (continuousAt_const.mul continuousAt_id).rpow_const (.inr hpq.le)
      have h0 : Tendsto (fun t : ℝ ↦ (s * t) ^ (p / q)) (𝓝[>] 0) (𝓝 0) := by
        simpa [zero_rpow hpq.ne'] using hc.tendsto.mono_left nhdsWithin_le_nhds
      obtain ⟨t, ht, ht0⟩ := ((h0.eventually_lt_const hε).and self_mem_nhdsWithin).exists
      exact ⟨t, ht0, ht.le⟩)
    ((IntegrableOn.congr_fun ((GammaIntegral_convergent (by positivity)).const_mul _) hpow.symm)
      measurableSet_Ioi)
    (A := A) fun t ht ↦ by
      have h1 := htail ((s * t) ^ q⁻¹) (by positivity)
      rw [← rpow_mul (by positivity), inv_mul_cancel₀ hq.ne', rpow_one,
        mul_div_cancel_left₀ _ hs.ne'] at h1
      refine (measureReal_mono fun ω hω ↦ ?_).trans h1
      refine ((rpow_lt_rpow_iff (by positivity) (norm_nonneg _) hp).1 ?_).le
      rwa [← rpow_mul (by positivity), inv_mul_eq_div]
  refine ⟨hi, hle.trans_eq ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioi hpow, integral_const_mul,
    ← Gamma_eq_integral (by positivity)]
  ring

/-- **Even moments from a Gaussian tail** (Talagrand (A.35)). For a finite measure `P`, if
`P (|Z| ≥ u) ≤ A exp (-u² / s)` for all `u > 0`, then `Z^(2k)` is integrable and
`E Z^(2k) ≤ A k! s^k` for every `k ≥ 1`. -/
theorem integral_pow_le_of_measureReal_abs_ge_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {Z : Ω → ℝ} (hZ : AEMeasurable Z P) {A s : ℝ} (hs : 0 < s)
    (htail : ∀ u, 0 < u → P.real {ω | u ≤ |Z ω|} ≤ A * Real.exp (-(u ^ 2 / s))) {k : ℕ}
    (hk : 1 ≤ k) :
    Integrable (fun ω => Z ω ^ (2 * k)) P ∧ ∫ ω, Z ω ^ (2 * k) ∂P ≤ A * k ! * s ^ k := by
  have h := integral_norm_rpow_le_of_measureReal_norm_ge_le hZ.aestronglyMeasurable hs
    (p := (2 * k : ℕ)) (q := (2 : ℕ)) (by positivity) two_pos
    (by simpa only [rpow_natCast, norm_eq_abs] using htail)
  have h2 : ((2 * k : ℕ) : ℝ) / (2 : ℕ) = k := by
    push_cast
    ring
  simpa only [rpow_natCast, norm_eq_abs, (even_two_mul k).pow_abs, h2, Gamma_nat_eq_factorial]
    using h

/-- **The mean is close to a point of concentration.** On a probability space, if
`P (|X - a| ≥ u) ≤ A exp (-u² / s)` for all `u > 0`, then `|a - E X|` is at most `√(A s)` and at
most `A √(s π) / 2`. For a median `a` this is Exercise 2.2 of Boucheron, Lugosi and Massart. -/
theorem abs_sub_integral_le_of_measureReal_abs_sub_ge_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : AEMeasurable X P) {a A s : ℝ}
    (hs : 0 < s)
    (htail : ∀ u, 0 < u → P.real {ω | u ≤ |X ω - a|} ≤ A * Real.exp (-(u ^ 2 / s))) :
    |a - ∫ ω, X ω ∂P| ≤ min √(A * s) (A * √(s * π) / 2) := by
  have hZ := hX.sub_const a
  obtain ⟨hi1, h1⟩ := integral_norm_rpow_le_of_measureReal_norm_ge_le hZ.aestronglyMeasurable hs
    one_pos (q := (2 : ℕ)) two_pos (by simpa only [rpow_natCast, norm_eq_abs] using htail)
  obtain ⟨hi2, h2⟩ := integral_pow_le_of_measureReal_abs_ge_le hZ hs htail le_rfl
  simp only [rpow_one] at hi1 h1
  have hXi : Integrable X P :=
    (((integrable_norm_iff hZ.aestronglyMeasurable).1 hi1).add (integrable_const a)).congr
      (ae_of_all _ fun ω ↦ sub_add_cancel (X ω) a)
  have h0 : ∫ ω, (X ω - a) ∂P = ∫ ω, X ω ∂P - a := by
    rw [integral_sub hXi (integrable_const a)]
    simp
  have hG : Gamma (1 / (2 : ℕ) + 1) = √π / 2 := by
    rw [Nat.cast_ofNat, Gamma_add_one one_half_pos.ne', Gamma_one_half_eq]
    ring
  refine le_min (abs_le_sqrt ?_) ?_
  · have hv := variance_nonneg (fun ω ↦ X ω - a) P
    rw [variance_eq_sub ((memLp_two_iff_integrable_sq hZ.aestronglyMeasurable).2
      (by simpa using hi2)), h0] at hv
    simp only [Pi.pow_apply, mul_one, Nat.factorial_one, Nat.cast_one, pow_one] at hv h2
    linarith
  · rw [abs_sub_comm, ← h0]
    refine ((norm_integral_le_integral_norm _).trans h1).trans_eq ?_
    rw [hG, sqrt_mul hs.le, sqrt_eq_rpow s, Nat.cast_ofNat]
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
