/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import TauCeti.MeasureTheory.Measure.Interval

/-!
# A measure on the real line is determined by the integrals of `max x t`

For a finite measure `μ` on `ℝ` the function `t ↦ ∫ max x t dμ(x)` is convex, and its right
derivative at `t` is `μ (-∞, t]`. So the function determines `μ`. It is finite if the positive part
of `x` is integrable. The function `t ↦ ∫ (x - t)⁺ dμ(x)`, which differs from it by `t μ(ℝ)`, is
called the stop-loss transform in actuarial mathematics.

## Main results

* `MeasureTheory.Measure.ext_of_forall_integral_max`: two finite measures with the same integrals of
  `max x t` for all `t` are equal.

## References

* M. Shaked, J. G. Shanthikumar, *Stochastic Orders*, Springer, 2007, Section 3.A.
-/

public section

open Filter Set Topology

namespace MeasureTheory

variable {μ ν : Measure ℝ}

/-- If the positive part of `x` is integrable for a finite measure, then `max x t` is integrable for
every `t`. -/
theorem integrable_max_const [IsFiniteMeasure μ] (h : Integrable (fun x => max x 0) μ) (t : ℝ) :
    Integrable (fun x => max x t) μ := by
  refine (h.add (integrable_const |t|)).mono' (by fun_prop) (.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_le, Pi.add_apply]
  rcases max_cases x t with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
  rcases max_cases x 0 with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;>
  constructor <;> rw [h1, h3] <;> linarith [neg_abs_le t, le_abs_self t]

/-- The slope of `t ↦ ∫ max x t dμ(x)` between `t` and `s` is between `μ (-∞, t]` and
`μ (-∞, s]`. -/
private theorem mul_measureReal_le_and_le [IsFiniteMeasure μ]
    (h : Integrable (fun x => max x 0) μ) {s t : ℝ} (hst : t ≤ s) :
    (s - t) * μ.real (Iic t) ≤ ∫ x, max x s ∂μ - ∫ x, max x t ∂μ ∧
      ∫ x, max x s ∂μ - ∫ x, max x t ∂μ ≤ (s - t) * μ.real (Iic s) := by
  have hi := (integrable_max_const h s).sub (integrable_max_const h t)
  have hind (r : ℝ) : Integrable ((Iic r).indicator fun _ => s - t) μ :=
    (integrable_const _).indicator measurableSet_Iic
  have e (r : ℝ) : (s - t) * μ.real (Iic r) = ∫ x, (Iic r).indicator (fun _ => s - t) x ∂μ := by
    rw [integral_indicator_const _ measurableSet_Iic, smul_eq_mul, mul_comm]
  rw [e, e, ← integral_sub (integrable_max_const h s) (integrable_max_const h t)]
  constructor <;> refine integral_mono (by first | exact hind _ | exact hi)
    (by first | exact hind _ | exact hi) fun x => ?_ <;>
  · simp only [indicator_apply, mem_Iic]
    split_ifs with hx
    all_goals
      rcases max_cases x t with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      rcases max_cases x s with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> rw [h1, h3] <;> linarith

/-- **A finite measure on the real line is determined by the integrals of** `max x t`. The
integrability of the positive part is needed for both measures: if it fails for `ν`, then all
integrals for `ν` are `0` by convention, as for `μ = 0`. -/
theorem Measure.ext_of_forall_integral_max [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : Integrable (fun x => max x 0) μ) (hν : Integrable (fun x => max x 0) ν)
    (h : ∀ t, ∫ x, max x t ∂μ = ∫ x, max x t ∂ν) : μ = ν := by
  have key {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
      (hμ : Integrable (fun x => max x 0) μ) (hν : Integrable (fun x => max x 0) ν)
      (h : ∀ t, ∫ x, max x t ∂μ = ∫ x, max x t ∂ν) (t : ℝ) : μ (Iic t) ≤ ν (Iic t) := by
    refine ge_of_tendsto (tendsto_measure_Iic_nhdsGT (μ := ν) ⟨t + 1, lt_add_one t,
      measure_ne_top _ _⟩) (eventually_mem_nhdsWithin.mono fun s hs => ?_)
    have h1 := (mul_measureReal_le_and_le hμ (le_of_lt hs)).1
    rw [h, h] at h1
    refine (ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).1 ?_
    exact le_of_mul_le_mul_left (h1.trans (mul_measureReal_le_and_le hν (le_of_lt hs)).2)
      (sub_pos.2 hs)
  exact Measure.ext_of_Iic _ _ fun t =>
    le_antisymm (key hμ hν h t) (key hν hμ (fun t => (h t).symm) t)

end MeasureTheory
