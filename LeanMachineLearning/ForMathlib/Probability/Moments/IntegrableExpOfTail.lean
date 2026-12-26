/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Measure.Real

/-!
# An exponential tail bound gives exponential moments

If the measure of `{t ≤ Y}` is at most `C exp (-η t)` for all large `t`, then `exp (c Y)` is
integrable for `0 ≤ c < η`. The contrapositive gives lower bounds for the tail at arbitrarily large
`t` if `Y` has no exponential moment.

## Main results

* `MeasureTheory.integrable_exp_mul_of_eventually_measureReal_le`: the exponential moment.
-/

public section

open Filter Set
open scoped ENNReal Topology

namespace MeasureTheory

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ] {Y : Ω → ℝ}

/-- **An exponential tail bound gives exponential moments.** The tail bound is needed for large `t`
only. -/
theorem integrable_exp_mul_of_eventually_measureReal_le (hY : AEMeasurable Y μ) {c η C : ℝ}
    (hc : 0 ≤ c) (hcη : c < η)
    (h : ∀ᶠ t in atTop, μ.real {ω | t ≤ Y ω} ≤ C * Real.exp (-(η * t))) :
    Integrable (fun ω => Real.exp (c * Y ω)) μ := by
  have hm : AEMeasurable (fun ω => ⌊Y ω⌋₊) μ := Nat.measurable_floor.comp_aemeasurable hY
  have hS : Summable fun k : ℕ => Real.exp (c * (k + 1)) * μ.real {ω | ⌊Y ω⌋₊ = k} := by
    refine Summable.of_norm_bounded_eventually_nat
      (g := fun k : ℕ => C * Real.exp c * Real.exp (c - η) ^ k)
      ((summable_geometric_of_lt_one (Real.exp_pos _).le
        (Real.exp_lt_one_iff.2 (sub_neg.2 hcη))).mul_left _) ?_
    filter_upwards [tendsto_natCast_atTop_atTop.eventually h, eventually_gt_atTop 0] with k hk hk0
    rw [Real.norm_of_nonneg (by positivity)]
    have h1 : μ.real {ω | ⌊Y ω⌋₊ = k} ≤ C * Real.exp (-(η * k)) :=
      (measureReal_mono (show {ω | ⌊Y ω⌋₊ = k} ⊆ {ω | (k : ℝ) ≤ Y ω} from fun ω hω =>
        (Nat.le_floor_iff' hk0.ne').1 (Eq.ge hω))).trans hk
    refine (mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le).trans_eq ?_
    rw [← Real.exp_natCast_mul, mul_left_comm, mul_assoc]
    rw [← Real.exp_add, ← Real.exp_add]
    ring_nf
  refine ⟨by fun_prop, (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ => (Real.exp_pos _).le)).2
    ?_⟩
  have hle (ω : Ω) : ENNReal.ofReal (Real.exp (c * Y ω)) ≤
      ENNReal.ofReal (Real.exp (c * (⌊Y ω⌋₊ + 1))) :=
    ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left
      (Nat.lt_floor_add_one _).le hc))
  refine (lintegral_mono hle).trans_lt ?_
  rw [← lintegral_map' (f := fun k : ℕ => ENNReal.ofReal (Real.exp (c * (k + 1))))
    (by fun_prop) hm, lintegral_countable']
  refine lt_of_eq_of_lt (tsum_congr fun k => ?_) hS.tsum_ofReal_lt_top
  rw [Measure.map_apply_of_aemeasurable hm (measurableSet_singleton k),
    ENNReal.ofReal_mul (Real.exp_pos _).le, ofReal_measureReal]
  rfl

end MeasureTheory
