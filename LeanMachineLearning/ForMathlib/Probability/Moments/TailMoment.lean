/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import Mathlib.MeasureTheory.Integral.Gamma
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import LeanMachineLearning.ForMathlib.Probability.Moments.SubGaussian.Symmetrization

/-!
# Even moments from a Gaussian tail

Talagrand, *Spin Glasses*, (A.35) and (3.22). If `P (|Z| ≥ u) ≤ A exp (-u² / s)` for every `u > 0`,
the layer cake formula and the Gamma integral `∫₀^∞ t^(2k-1) e^{-t²/s} dt = s^k (k-1)! / 2` give
`E Z^(2k) ≤ A k! s^k`. Recentering at the mean costs `2^(2k)` (3.22).

* `ProbabilityTheory.integral_pow_le_of_measureReal_abs_ge_le`: (A.35), for any finite measure.
* `ProbabilityTheory.integral_sub_integral_pow_le_of_measureReal_abs_sub_ge_le`: a tail around any
  number `a` (for instance a median) bounds the centered moments by `4^k A k! s^k`.
-/

@[expose] public section

open MeasureTheory Set Real
open scoped ENNReal Nat

namespace ProbabilityTheory

/-- **Even moments from a Gaussian tail** (Talagrand (A.35)). For a finite measure `P`, if
`P (|Z| ≥ u) ≤ A exp (-u² / s)` for all `u > 0`, then `Z^(2k)` is integrable and
`E Z^(2k) ≤ A k! s^k` for every `k ≥ 1`. -/
theorem integral_pow_le_of_measureReal_abs_ge_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {Z : Ω → ℝ} (hZ : AEMeasurable Z P) {A s : ℝ} (hA : 0 ≤ A) (hs : 0 < s)
    (htail : ∀ u, 0 < u → P.real {ω | u ≤ |Z ω|} ≤ A * Real.exp (-(u ^ 2 / s))) {k : ℕ}
    (hk : 1 ≤ k) :
    Integrable (fun ω => Z ω ^ (2 * k)) P ∧ ∫ ω, Z ω ^ (2 * k) ∂P ≤ A * k ! * s ^ k := by
  set p : ℝ := 2 * k with hp
  have hp0 : 0 < p := by positivity
  have hpow : ∀ ω, |Z ω| ^ p = Z ω ^ (2 * k) := fun ω => by
    rw [hp, show (2 * k : ℝ) = ((2 * k : ℕ) : ℝ) by push_cast; ring, rpow_natCast,
      pow_abs, abs_of_nonneg ((even_two_mul k).pow_nonneg _)]
  have key := lintegral_rpow_eq_lintegral_meas_le_mul (μ := P) (f := fun ω => |Z ω|)
    (ae_of_all _ fun ω => abs_nonneg _) (continuous_abs.measurable.comp_aemeasurable hZ) hp0
  set g : ℝ → ℝ := fun t => A * (t ^ (p - 1) * Real.exp (-(1 / s) * t ^ (2 : ℝ))) with hg
  have hgint : IntegrableOn g (Ioi 0) :=
    (integrableOn_rpow_mul_exp_neg_mul_rpow (by linarith) (by norm_num) (by positivity)).const_mul A
  have hgval : ∫ t in Ioi (0 : ℝ), g t = A * (s ^ k * (1 / 2) * ((k - 1)! : ℝ)) := by
    rw [hg, integral_const_mul, integral_rpow_mul_exp_neg_mul_rpow (by norm_num) (by linarith)
      (by positivity)]
    have h1 : (p - 1 + 1) / 2 = ((k - 1 : ℕ) : ℝ) + 1 := by
      rw [hp, Nat.cast_sub hk]; push_cast; ring
    have h2 : (1 / s) ^ (-(p - 1 + 1) / 2) = s ^ k := by
      rw [show -(p - 1 + 1) / 2 = -(k : ℝ) by rw [hp]; ring, rpow_neg (by positivity),
        one_div, inv_rpow hs.le, inv_inv, rpow_natCast]
    rw [h1, h2, Gamma_nat_eq_factorial]
  have hbound : ∫⁻ t in Ioi 0, P {a | t ≤ |Z a|} * ENNReal.ofReal (t ^ (p - 1)) ≤
      ∫⁻ t in Ioi 0, ENNReal.ofReal (g t) := by
    refine setLIntegral_mono' measurableSet_Ioi fun t (ht : 0 < t) => ?_
    rw [← ofReal_measureReal (measure_ne_top _ _), ← ENNReal.ofReal_mul measureReal_nonneg]
    refine ENNReal.ofReal_le_ofReal ?_
    have hexp : Real.exp (-(t ^ 2 / s)) = Real.exp (-(1 / s) * t ^ (2 : ℝ)) := by
      rw [rpow_two]; ring_nf
    calc P.real {a | t ≤ |Z a|} * t ^ (p - 1) ≤ A * Real.exp (-(t ^ 2 / s)) * t ^ (p - 1) :=
          mul_le_mul_of_nonneg_right (htail t ht) (rpow_nonneg ht.le _)
      _ = g t := by rw [hg, hexp]; ring
  have hlin : ∫⁻ ω, ENNReal.ofReal (Z ω ^ (2 * k)) ∂P ≤ ENNReal.ofReal (A * k ! * s ^ k) := by
    have e : ∀ ω, ENNReal.ofReal (|Z ω| ^ p) = ENNReal.ofReal (Z ω ^ (2 * k)) := fun ω => by
      rw [hpow]
    simp_rw [e] at key
    rw [← ofReal_integral_eq_lintegral_ofReal hgint ((ae_restrict_iff' measurableSet_Ioi).2
      (ae_of_all _ fun t (ht : 0 < t) => mul_nonneg hA
        (mul_nonneg (rpow_nonneg ht.le _) (Real.exp_pos _).le)))] at hbound
    rw [key]
    refine (mul_le_mul' le_rfl hbound).trans ?_
    rw [← ENNReal.ofReal_mul hp0.le, hgval]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    rw [hp, Nat.add_sub_cancel, Nat.factorial_succ]; push_cast; ring
  have hm : AEStronglyMeasurable (fun ω => Z ω ^ (2 * k)) P := (hZ.pow_const _).aestronglyMeasurable
  have h0 : ∀ ω, 0 ≤ Z ω ^ (2 * k) := fun ω => (even_two_mul k).pow_nonneg _
  have hfin : HasFiniteIntegral (fun ω => Z ω ^ (2 * k)) P := by
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ h0)]
    exact hlin.trans_lt ENNReal.ofReal_lt_top
  refine ⟨⟨hm, hfin⟩, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ h0) hm]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) hlin

/-- **Centered moments from a tail around any number** (Talagrand (A.35) and (3.22)). On a
probability space, if `P (|X - a| ≥ u) ≤ A exp (-u² / s)` for all `u > 0` (for instance `a` a
median of `X`), then `E (X - E X)^(2k) ≤ 4^k A k! s^k` for every `k ≥ 1`. -/
theorem integral_sub_integral_pow_le_of_measureReal_abs_sub_ge_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : AEMeasurable X P) (a : ℝ)
    {A s : ℝ} (hA : 0 ≤ A) (hs : 0 < s)
    (htail : ∀ u, 0 < u → P.real {ω | u ≤ |X ω - a|} ≤ A * Real.exp (-(u ^ 2 / s))) {k : ℕ}
    (hk : 1 ≤ k) :
    Integrable (fun ω => (X ω - ∫ ω', X ω' ∂P) ^ (2 * k)) P ∧
      ∫ ω, (X ω - ∫ ω', X ω' ∂P) ^ (2 * k) ∂P ≤ 4 ^ k * (A * k ! * s ^ k) := by
  obtain ⟨hi, hle⟩ := integral_pow_le_of_measureReal_abs_ge_le (hX.sub_const a) hA hs htail hk
  obtain ⟨hi', hle'⟩ := integral_sub_integral_pow_two_mul_le hX.aestronglyMeasurable hi
  refine ⟨hi', hle'.trans ?_⟩
  rw [pow_mul, show (2 : ℝ) ^ 2 = 4 by norm_num]
  exact mul_le_mul_of_nonneg_left hle (by positivity)

end ProbabilityTheory
