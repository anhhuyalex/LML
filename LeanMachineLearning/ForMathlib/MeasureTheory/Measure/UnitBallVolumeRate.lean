/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.LogGammaAsymptotics

/-!
# The exponential rate of the volume of a ball of radius `√n`

The unit ball of a Euclidean space of dimension `d` has the volume `π ^ (d / 2) / Γ(d / 2 + 1)`. By
Stirling's formula the volume of the ball of radius `√n` is `exp (n (log (2 π e) / 2 + o(1)))`, if
`d - n` is constant.

## Main results

* `MeasureTheory.tendsto_log_volume_closedBall`.
-/

public section

open Filter Metric Module
open scoped ENNReal Topology

namespace MeasureTheory

/-- The rate of the volume of the ball, in terms of the Gamma function. -/
private theorem tendsto_log_sqrt_pow_mul_div_Gamma (k : ℕ) :
    Tendsto (fun n : ℕ => Real.log (√n ^ n *
      (√Real.pi ^ (n + k) / Real.Gamma (((n + k : ℕ) : ℝ) / 2 + 1))) / n) atTop
        (𝓝 (Real.log (2 * Real.pi * Real.exp 1) / 2)) := by
  have hd : Tendsto (fun n : ℕ => ((n + k : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat k)
  have hq : Tendsto (fun n : ℕ => ((n + k : ℕ) : ℝ) / n) atTop (𝓝 1) := by
    refine (((tendsto_const_div_atTop_nhds_zero_nat (k : ℝ)).const_add 1).congr' ?_).trans_eq
      (by rw [add_zero])
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [Nat.cast_add, add_div, div_self (Nat.cast_pos.2 hn).ne']
  have hG := Real.tendsto_log_Gamma_add_one_div_sub_log.comp (hd.atTop_div_const two_pos)
  have hl := (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hd).const_mul (k : ℝ)
  have h := (((hq.mul ((hG.const_sub (Real.log Real.pi)).add_const (Real.log 2))).sub
    (hq.log one_ne_zero)).sub (hq.mul hl)).div_const 2
  have e : (1 * (Real.log Real.pi - -1 + Real.log 2) - Real.log 1 - 1 * (k * 0)) / 2 =
      Real.log (2 * Real.pi * Real.exp 1) / 2 := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul two_ne_zero Real.pi_ne_zero,
      Real.log_exp, Real.log_one]
    ring
  rw [e] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hd' : (0 : ℝ) < ((n + k : ℕ) : ℝ) := Nat.cast_pos.2 (Nat.add_pos_left hn k)
  have hΓ : 0 < Real.Gamma (((n + k : ℕ) : ℝ) / 2 + 1) := Real.Gamma_pos_of_pos (by positivity)
  have hk : ((n + k : ℕ) : ℝ) = n + k := Nat.cast_add n k
  simp only [Function.comp_apply, id_eq]
  rw [Real.log_mul (by positivity) (by positivity), Real.log_div (by positivity) hΓ.ne',
    Real.log_pow, Real.log_pow, Real.log_sqrt hn'.le, Real.log_sqrt Real.pi_pos.le,
    Real.log_div hd'.ne' hn'.ne', Real.log_div hd'.ne' two_ne_zero]
  generalize Real.log (Real.Gamma (((n + k : ℕ) : ℝ) / 2 + 1)) = g
  generalize Real.log ((n + k : ℕ) : ℝ) = b
  rw [hk] at hd' ⊢
  field_simp
  ring

variable {ι : Type*} {l : Filter ι} {n : ι → ℕ} {k : ℕ} {E : ι → Type*}
  [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]
  [∀ i, FiniteDimensional ℝ (E i)] [∀ i, MeasurableSpace (E i)] [∀ i, BorelSpace (E i)]

/-- **The exponential rate of the volume of a ball of radius `√n`** in Euclidean spaces of dimension
`n + k`, where `k` is fixed and `n` tends to infinity along a filter, is `log (2 π e) / 2`. The
volume is written as `√n ^ n` times the volume of the unit ball. -/
theorem tendsto_log_volume_closedBall (hE : ∀ i, finrank ℝ (E i) = n i + k)
    (hn : Tendsto n l atTop) :
    Tendsto (fun i => ENNReal.log (ENNReal.ofReal (√(n i : ℝ) ^ n i) *
      volume (closedBall (0 : E i) 1)) / (n i : EReal)) l
        (𝓝 ((Real.log (2 * Real.pi * Real.exp 1) / 2 : ℝ) : EReal)) := by
  refine ((continuous_coe_real_ereal.tendsto _).comp
    ((tendsto_log_sqrt_pow_mul_div_Gamma k).comp hn)).congr' ?_
  filter_upwards [hn.eventually (eventually_gt_atTop 0)] with i hi
  have : Nontrivial (E i) := nontrivial_of_finrank_pos (R := ℝ) (hE i ▸ Nat.add_pos_left hi k)
  have hi' : (0 : ℝ) < n i := Nat.cast_pos.2 hi
  have hΓ : 0 < Real.Gamma (((n i + k : ℕ) : ℝ) / 2 + 1) := Real.Gamma_pos_of_pos (by positivity)
  rw [InnerProductSpace.volume_closedBall, ENNReal.ofReal_one, one_pow, one_mul, hE i,
    ← ENNReal.ofReal_mul (by positivity), ENNReal.log_ofReal_of_pos (by positivity)]
  simp only [Function.comp_apply, EReal.coe_div, EReal.coe_natCast]

end MeasureTheory
