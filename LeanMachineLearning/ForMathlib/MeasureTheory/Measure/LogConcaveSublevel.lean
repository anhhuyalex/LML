/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import TauCeti.MeasureTheory.Integral.PrekopaLeindler.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Log-concavity of the measure of convex sets in the level and in a parameter

Let `ν` be a measure with the Prékopa-Leindler property, such as Lebesgue measure or a Gaussian
measure. Let `C ⊆ E × F` be convex and let `f` be a convex function on `C`. Then
`(x, r) ↦ ν {y | (x, y) ∈ C ∧ f (x, y) ≤ r}` is log-concave in the parameter `x` and the level `r`
together. The case without `x` is the log-concavity in `r` of the measure of `C ∩ {f ≤ r}`, for
example of a convex set intersected with the ball of squared radius `r`.

## Main results

* `TauCeti.LogConcave.concaveOn_log_toReal`: the logarithm of a log-concave function is concave on
  a convex set where the function is neither `0` nor `∞`.
* `ConvexOn.logConcave_measure_sublevel_prodMk`: the joint statement.
* `ConvexOn.concaveOn_log_measureReal_sublevel`: the logarithm of the measure of the sublevel
  sets of a convex function is concave in the level.
-/

public section

open MeasureTheory Set
open scoped ENNReal

/-- The logarithm of a log-concave function is concave on every convex set where the function is
neither `0` nor `∞`. -/
theorem TauCeti.LogConcave.concaveOn_log_toReal {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {f : E → ℝ≥0∞} (hf : TauCeti.LogConcave f) {s : Set E} (hs : Convex ℝ s)
    (h0 : ∀ x ∈ s, f x ≠ 0) (htop : ∀ x ∈ s, f x ≠ ∞) :
    ConcaveOn ℝ s fun x => Real.log (f x).toReal := by
  refine ⟨hs, fun x hx y hy a b ha hb hab => ?_⟩
  have hx0 := ENNReal.toReal_pos (h0 x hx) (htop x hx)
  have hy0 := ENNReal.toReal_pos (h0 y hy) (htop y hy)
  have h := ENNReal.toReal_mono (htop _ (hs hx hy ha hb hab)) (hf.rpow_mul_rpow_le ha hb hab)
  rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow] at h
  have h1 := Real.log_le_log (by positivity) h
  rwa [Real.log_mul (by positivity) (by positivity), Real.log_rpow hx0, Real.log_rpow hy0] at h1

variable {E F : Type*} [MeasurableSpace E] [AddCommGroup E] [Module ℝ E] [MeasurableSpace F]
  [AddCommGroup F] [Module ℝ F] {ν : Measure F}

/-- **The measure of the sublevel sets of a convex function is log-concave in the level and in a
parameter together.** Here `ν` has the Prékopa-Leindler property, `C ⊆ E × F` is convex and `f` is
convex on `C`. -/
theorem ConvexOn.logConcave_measure_sublevel_prodMk
    (hν : ∀ ⦃θ : ℝ⦄, 0 ≤ θ → θ ≤ 1 → ν.HasPrekopaLeindler θ) {C : Set (E × F)} {f : E × F → ℝ}
    (hf : ConvexOn ℝ C f) (hC : MeasurableSet C) (hfm : Measurable f) :
    TauCeti.LogConcave fun p : E × ℝ => ν {y | (p.1, y) ∈ C ∧ f (p.1, y) ≤ p.2} := by
  -- the epigraph of `f`, with the coordinates in the order parameter, level, point
  let L : (E × ℝ) × F →ₗ[ℝ] (E × F) × ℝ :=
    { toFun := fun z => ((z.1.1, z.2), z.1.2)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hL : Measurable L := by
    change Measurable fun z : (E × ℝ) × F => ((z.1.1, z.2), z.1.2)
    fun_prop
  have hm : MeasurableSet {q : (E × F) × ℝ | q.1 ∈ C ∧ f q.1 ≤ q.2} :=
    (measurable_fst hC).inter (measurableSet_le (hfm.comp measurable_fst) measurable_snd)
  exact (hf.convex_epigraph.linear_preimage L).logConcave_measure_preimage_prodMk hν (hL hm)

/-- **The logarithm of the measure of the sublevel sets of a convex function is concave in the
level**, on the set of the levels with positive measure, which is an interval. -/
theorem ConvexOn.concaveOn_log_measureReal_sublevel
    (hν : ∀ ⦃θ : ℝ⦄, 0 ≤ θ → θ ≤ 1 → ν.HasPrekopaLeindler θ) {C : Set F} {f : F → ℝ}
    (hf : ConvexOn ℝ C f) (hC : MeasurableSet C) (hfm : Measurable f)
    (hfin : ∀ r, ν {y | y ∈ C ∧ f y ≤ r} ≠ ∞) :
    ConcaveOn ℝ {r | 0 < ν.real {y | y ∈ C ∧ f y ≤ r}}
      fun r => Real.log (ν.real {y | y ∈ C ∧ f y ≤ r}) := by
  have h1 := (hf.comp_linearMap (LinearMap.snd ℝ ℝ F)).logConcave_measure_sublevel_prodMk hν
    (measurable_snd hC) (hfm.comp measurable_snd)
  have h2 := h1.comp_affineMap (LinearMap.inr ℝ ℝ ℝ).toAffineMap
  have hset : {r | 0 < ν.real {y | y ∈ C ∧ f y ≤ r}} =
      Function.support fun r => ν {y | y ∈ C ∧ f y ≤ r} := by
    ext r
    rw [mem_ofPred_eq, measureReal_def, ENNReal.toReal_pos_iff, Function.mem_support,
      pos_iff_ne_zero, lt_top_iff_ne_top]
    exact and_iff_left (hfin r)
  rw [hset]
  exact h2.concaveOn_log_toReal h2.convex_support (fun _ h => h) fun r _ => hfin r
