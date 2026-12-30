/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

/-!
# The norm in `L ^ q` of a function from its positive and its negative part

For a real function `f`, the power `q` of the norm in `L ^ q` is the sum of the same powers for the
positive and the negative part. A common bound `b` for the norms of both parts therefore gives the
bound `2 ^ (1 / q) * b` for the norm of `f`, which is better than `2 * b` from the triangle
inequality.

## Main results

* `MeasureTheory.eLpNorm_rpow_eq_posPart_add_negPart`: the equality of the powers.
* `MeasureTheory.eLpNorm_le_two_rpow_mul_of_posPart_le`: the bound for the norm.
-/

public section

open scoped ENNReal

namespace MeasureTheory

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f : Ω → ℝ} {q : ℝ}

/-- The power `q` of the norm of `f` in `L ^ q` is the sum of these powers for the positive and the
negative part of `f`. -/
theorem eLpNorm_rpow_eq_posPart_add_negPart (hf : AEMeasurable f μ) (hq : 0 < q) :
    eLpNorm f (ENNReal.ofReal q) μ ^ q =
      eLpNorm (fun x => max (f x) 0) (ENNReal.ofReal q) μ ^ q +
        eLpNorm (fun x => max (-f x) 0) (ENNReal.ofReal q) μ ^ q := by
  have h {g : Ω → ℝ} (hg : AEMeasurable g μ) :
      eLpNorm g (ENNReal.ofReal q) μ ^ q = ∫⁻ x, ‖g x‖ₑ ^ q ∂μ := by
    rw [eLpNorm_eq_eLpNorm' (ENNReal.ofReal_pos.2 hq).ne' ENNReal.ofReal_ne_top
      hg.aestronglyMeasurable, ENNReal.toReal_ofReal hq.le,
      lintegral_rpow_eNorm_eq_rpow_eLpNorm' hq]
  have hp : AEMeasurable (fun x => max (f x) 0) μ := hf.max aemeasurable_const
  have hn : AEMeasurable (fun x => max (-f x) 0) μ := hf.neg.max aemeasurable_const
  rw [h hf, h hp, h hn, ← lintegral_add_left' (hp.eNorm.pow_const q)]
  refine lintegral_congr fun x => ?_
  rcases le_total 0 (f x) with hx | hx
  · simp [hx, hq]
  · simp [hx, hq]

/-- If the norms in `L ^ q` of the positive and of the negative part of `f` are at most `b`, then
the norm of `f` is at most `2 ^ (1 / q) * b`. -/
theorem eLpNorm_le_two_rpow_mul_of_posPart_le (hf : AEMeasurable f μ) (hq : 0 < q) {b : ℝ≥0∞}
    (h1 : eLpNorm (fun x => max (f x) 0) (ENNReal.ofReal q) μ ≤ b)
    (h2 : eLpNorm (fun x => max (-f x) 0) (ENNReal.ofReal q) μ ≤ b) :
    eLpNorm f (ENNReal.ofReal q) μ ≤ 2 ^ q⁻¹ * b := by
  have h : (2 ^ q⁻¹ * b) ^ q = b ^ q + b ^ q := by
    rw [ENNReal.mul_rpow_of_nonneg _ _ hq.le, ENNReal.rpow_inv_rpow hq.ne', two_mul]
  rw [← ENNReal.rpow_le_rpow_iff hq, eLpNorm_rpow_eq_posPart_add_negPart hf hq, h]
  gcongr

end MeasureTheory
