/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Reparameterizing trigonometric interpolation by a square

The substitution `s = arccos √t` turns the ubiquitous factor
`sin s * cos s` into the constant `-1 / 2` after the chain rule.
-/

@[expose] public section

/-- On `[0, π/2]` the substitution `t = cos² s` is inverted by `s = arccos √t`. -/
theorem Real.arccos_sqrt_cos_sq {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ Real.pi / 2) :
    Real.arccos (Real.sqrt (Real.cos s ^ 2)) = s := by
  rw [Real.sqrt_sq (Real.cos_nonneg_of_mem_Icc ⟨by linarith [hs0, Real.pi_pos], hs1⟩),
    Real.arccos_cos hs0 (hs1.trans (by linarith [Real.pi_pos]))]

/-- Compose an angle derivative carrying `sin s * cos s` with
`t ↦ arccos √t`. On the open unit interval, the two square-root factors in
the chain rule cancel, leaving `-D / 2`. -/
theorem HasDerivAt.comp_arccos_sqrt_of_sin_cos {φ : ℝ → ℝ} {D t : ℝ}
    (ht0 : 0 < t) (ht1 : t < 1)
    (hφ : HasDerivAt φ
      (Real.sin (Real.arccos (Real.sqrt t)) *
        Real.cos (Real.arccos (Real.sqrt t)) * D)
      (Real.arccos (Real.sqrt t))) :
    HasDerivAt (fun u => φ (Real.arccos (Real.sqrt u))) (-D / 2) t := by
  have hsqrt_lt_one : Real.sqrt t < 1 := (Real.sqrt_lt' one_pos).2 (by simpa using ht1)
  have hsqrt_sq : (Real.sqrt t) ^ 2 = t := Real.sq_sqrt ht0.le
  have hsqrt_ne_neg_one : Real.sqrt t ≠ -1 := (neg_one_lt_zero.trans_le (Real.sqrt_nonneg t)).ne'
  have hinner : HasDerivAt (fun u => Real.arccos (Real.sqrt u))
      (-(1 / Real.sqrt (1 - (Real.sqrt t) ^ 2)) * (1 / (2 * Real.sqrt t))) t :=
    (Real.hasDerivAt_arccos hsqrt_ne_neg_one hsqrt_lt_one.ne).comp t
      (Real.hasDerivAt_sqrt ht0.ne')
  refine hφ.comp t hinner |>.congr_deriv ?_
  rw [Real.cos_arccos (by linarith [Real.sqrt_nonneg t]) hsqrt_lt_one.le, Real.sin_arccos, hsqrt_sq]
  have hpos : 0 < 1 - t := sub_pos.mpr ht1
  field_simp

/-- **From the angle to the square of the cosine.** Let `Φ (cos s) (sin s)` have the derivative `D`
at the angle `s = arccos √v`, where `0 < v < 1`. Then `Φ √v √(1 - v)` has the derivative
`-D / (2 √v √(1 - v))` at `v`. -/
theorem HasDerivAt.sqrt_sqrt_one_sub_of_cos_sin {Φ : ℝ → ℝ → ℝ} {D v : ℝ}
    (hv : v ∈ Set.Ioo (0 : ℝ) 1)
    (h : HasDerivAt (fun s => Φ (Real.cos s) (Real.sin s)) D (Real.arccos √v)) :
    HasDerivAt (fun v => Φ √v √(1 - v)) (-(D / (√(1 - v) * √v)) / 2) v := by
  have hcos (v : ℝ) (hv : v ∈ Set.Ioo (0 : ℝ) 1) : Real.cos (Real.arccos √v) = √v :=
    Real.cos_arccos (by linarith [Real.sqrt_nonneg v]) (Real.sqrt_le_one.2 hv.2.le)
  have hsin (v : ℝ) (hv : v ∈ Set.Ioo (0 : ℝ) 1) : Real.sin (Real.arccos √v) = √(1 - v) := by
    rw [Real.sin_arccos, Real.sq_sqrt hv.1.le]
  refine (HasDerivAt.comp_arccos_sqrt_of_sin_cos hv.1 hv.2 (h.congr_deriv ?_)).congr_of_eventuallyEq
    (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hv) fun v' hv' => by
      simp only [hcos v' hv', hsin v' hv'])
  rw [hcos v hv, hsin v hv, mul_div_cancel₀]
  exact (mul_pos (Real.sqrt_pos.2 (sub_pos.2 hv.2)) (Real.sqrt_pos.2 hv.1)).ne'
