/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
public import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# Convexity of the `L^p` norm of a convex function of a random field

## Main results

* `MeasureTheory.convexOn_const_mul_lpNorm_comp_sub`: let `U x` be a random field that is convex in
  the parameter `x`, let `t` be concave, let `φ` be a nonnegative nondecreasing convex function with
  Lipschitz constant one, and let `a ‖Z‖_p ≤ 1`. Then `x ↦ a ‖φ (U x - t x Z)‖_p - t x` is convex.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace MeasureTheory

/-- **Convexity of `a ‖φ (U x - t x Z)‖_p - t x`.** The `L^p` norm is convex and monotone on
nonnegative functions. It changes by at most `‖Z‖_p |s|` if `t` changes by `s`, so for `a ‖Z‖_p ≤ 1`
the difference `a ‖φ (U - t Z)‖_p - t` is nonincreasing in `t`, and a concave function can be
inserted for `t`. No independence and no law of `U` and `Z` are used. -/
theorem convexOn_const_mul_lpNorm_comp_sub {V Ω : Type*} [AddCommGroup V] [Module ℝ V]
    [MeasurableSpace Ω] {μ : Measure Ω} {p : ℝ≥0∞} (hp : 1 ≤ p) {s : Set V} {U : V → Ω → ℝ}
    {t : V → ℝ} {Z : Ω → ℝ} {φ : ℝ → ℝ} {a : ℝ} (hU : ∀ ω, ConvexOn ℝ s fun x => U x ω)
    (ht : ConcaveOn ℝ s t) (hφ : ConvexOn ℝ univ φ) (hφm : Monotone φ) (hφ0 : 0 ≤ φ)
    (hφ1 : LipschitzWith 1 φ) (hZ : MemLp Z p μ)
    (hmem : ∀ x ∈ s, MemLp (fun ω => φ (U x ω - t x * Z ω)) p μ) (ha : 0 ≤ a)
    (haZ : a * lpNorm Z p μ ≤ 1) :
    ConvexOn ℝ s fun x => a * lpNorm (fun ω => φ (U x ω - t x * Z ω)) p μ - t x := by
  refine ⟨ht.1, fun x hx y hy l m hl hm hlm => ?_⟩
  set T := l * t x + m * t y
  have hT : 0 ≤ t (l • x + m • y) - T := sub_nonneg.2 (ht.2 hx hy hl hm hlm)
  have hmx := (hmem x hx).const_smul l
  have hmy := (hmem y hy).const_smul m
  have hmZ := hZ.abs.const_smul (t (l • x + m • y) - T)
  have hpt (ω : Ω) : ‖φ (U (l • x + m • y) ω - t (l • x + m • y) * Z ω)‖ ≤
      ((l • fun ω => φ (U x ω - t x * Z ω)) + (m • fun ω => φ (U y ω - t y * Z ω)) +
        (t (l • x + m • y) - T) • fun ω => |Z ω|) ω := by
    rw [Real.norm_of_nonneg (hφ0 _)]
    have h1 := (le_abs_self _).trans (hφ1.dist_le_mul (U (l • x + m • y) ω -
      t (l • x + m • y) * Z ω) (U (l • x + m • y) ω - T * Z ω))
    have h2 := hφm (sub_le_sub_right ((hU ω).2 hx hy hl hm hlm) (T * Z ω))
    have h3 := hφ.2 (mem_univ (U x ω - t x * Z ω)) (mem_univ (U y ω - t y * Z ω)) hl hm hlm
    have h4 : dist (U (l • x + m • y) ω - t (l • x + m • y) * Z ω)
        (U (l • x + m • y) ω - T * Z ω) = (t (l • x + m • y) - T) * |Z ω| := by
      rw [Real.dist_eq, abs_sub_comm, ← abs_of_nonneg hT, ← abs_mul]
      congr 1
      ring
    have h5 : l * U x ω + m * U y ω - T * Z ω =
        l * (U x ω - t x * Z ω) + m * (U y ω - t y * Z ω) := by ring
    simp only [smul_eq_mul, h4, h5, NNReal.coe_one, one_mul] at h1 h2 h3
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linarith only [h1, h2, h3]
  have h1 := (lpNorm_mono_real ((hmx.add hmy).add hmZ) hpt).trans
    ((lpNorm_add_le (hmx.add hmy) hp).trans (add_le_add_left (lpNorm_add_le hmx hp) _))
  rw [lpNorm_const_smul, lpNorm_const_smul, lpNorm_const_smul, coe_nnNorm, coe_nnNorm, coe_nnNorm,
    Real.norm_of_nonneg hl, Real.norm_of_nonneg hm, Real.norm_of_nonneg hT,
    lpNorm_abs hZ.aestronglyMeasurable] at h1
  have h2 := mul_le_mul_of_nonneg_left h1 ha
  have h3 := mul_le_mul_of_nonneg_right haZ hT
  simp only [smul_eq_mul]
  linarith only [h2, h3]

end MeasureTheory
