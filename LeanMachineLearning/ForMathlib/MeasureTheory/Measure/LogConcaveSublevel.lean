/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import TauCeti.Analysis.Convex.LogConcave
public import TauCeti.MeasureTheory.Integral.PrekopaLeindler.Basic
public import Mathlib.Analysis.Convex.Slope
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Log-concavity of the measure of convex sets in the level and in a parameter

Let `ν` be a measure with the Prékopa-Leindler property, such as Lebesgue measure or a Gaussian
measure. Let `C ⊆ E × F` be convex and let `f` be a convex function on `C`. Then
`(x, r) ↦ ν {y | (x, y) ∈ C ∧ f (x, y) ≤ r}` is log-concave in the parameter `x` and the level `r`
together. The case without `x` is the log-concavity in `r` of the measure of `C ∩ {f ≤ r}`, for
example of a convex set intersected with the ball of squared radius `r`.

## Main results

* `ConvexOn.logConcave_measure_sublevel_prodMk`: the joint statement.
* `ConvexOn.concaveOn_log_measureReal_sublevel`: the logarithm of the measure of the sublevel
  sets of a convex function is concave in the level.
* `concaveOn_log_measureReal_Ici`: the logarithm of the tail `ν [t, ∞)` is concave in `t`.
* `ConvexOn.measureReal_sublevel_le_exp_mul`: if the measure still grows by a factor `exp m` above
  the level `r`, then lower levels have exponentially smaller measure.
* `ConvexOn.one_sub_exp_mul_measureReal_sublevel_le`: then most of `{f ≤ r}` is close to `{f = r}`.
-/

public section

open MeasureTheory Set
open scoped ENNReal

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
    have : Measurable fun z : (E × ℝ) × F => ((z.1.1, z.2), z.1.2) := by fun_prop
    exact this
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
    simp [measureReal_def, ENNReal.toReal_pos_iff, pos_iff_ne_zero, lt_top_iff_ne_top, hfin r]
  rw [hset]
  exact h2.concaveOn_log_toReal h2.convex_support (fun _ h => h) fun r _ => hfin r

/-- **The logarithm of the tail `ν [t, ∞)` is concave in `t`**, where the tail is positive. -/
theorem concaveOn_log_measureReal_Ici {ν : Measure ℝ} [IsFiniteMeasure ν]
    (hν : ∀ ⦃θ : ℝ⦄, 0 ≤ θ → θ ≤ 1 → ν.HasPrekopaLeindler θ) :
    ConcaveOn ℝ {t | 0 < ν.real (Ici t)} fun t => Real.log (ν.real (Ici t)) := by
  have h := ((-LinearMap.id : ℝ →ₗ[ℝ] ℝ).convexOn convex_univ).concaveOn_log_measureReal_sublevel hν
    MeasurableSet.univ measurable_neg (fun r => measure_ne_top ν _)
  have e (t : ℝ) : {y : ℝ | y ∈ univ ∧ (-LinearMap.id : ℝ →ₗ[ℝ] ℝ) y ≤ -t} = Ici t := by
    ext y
    simp
  have h1 := h.comp_linearMap (-LinearMap.id)
  have hs : {t | 0 < ν.real (Ici t)} = (-LinearMap.id : ℝ →ₗ[ℝ] ℝ) ⁻¹'
      {r | 0 < ν.real {y : ℝ | y ∈ univ ∧ (-LinearMap.id : ℝ →ₗ[ℝ] ℝ) y ≤ r}} := by
    ext t
    exact (congrArg (fun s => 0 < ν.real s) (e t)).symm.to_iff
  rw [hs]
  exact h1.congr fun t _ => congrArg (fun s => Real.log (ν.real s)) (e t)

/-- **Lower levels have exponentially smaller measure.** Let `r' < r < r₁`. If the measure of the
sublevel sets of a convex function grows at least by the factor `exp m` between `r` and `r₁`, then
it grows at least by the factor `exp (m (r - r') / (r₁ - r))` between `r'` and `r`. -/
theorem ConvexOn.measureReal_sublevel_le_exp_mul
    (hν : ∀ ⦃θ : ℝ⦄, 0 ≤ θ → θ ≤ 1 → ν.HasPrekopaLeindler θ) {C : Set F} {f : F → ℝ}
    (hf : ConvexOn ℝ C f) (hC : MeasurableSet C) (hfm : Measurable f)
    (hfin : ∀ r, ν {y | y ∈ C ∧ f y ≤ r} ≠ ∞) {r' r r₁ m : ℝ} (hr : r' < r) (hr₁ : r < r₁)
    (h0 : 0 < ν.real {y | y ∈ C ∧ f y ≤ r})
    (hm : Real.exp m * ν.real {y | y ∈ C ∧ f y ≤ r} ≤ ν.real {y | y ∈ C ∧ f y ≤ r₁}) :
    ν.real {y | y ∈ C ∧ f y ≤ r'} ≤
      Real.exp (-(m * (r - r') / (r₁ - r))) * ν.real {y | y ∈ C ∧ f y ≤ r} := by
  rcases measureReal_nonneg.eq_or_lt (a := (0 : ℝ))
    (b := ν.real {y | y ∈ C ∧ f y ≤ r'}) with h' | h'
  · rw [← h']
    positivity
  have h₁ := (mul_pos (Real.exp_pos m) h0).trans_le hm
  have h1 := (hf.concaveOn_log_measureReal_sublevel hν hC hfm hfin).slope_anti_adjacent
    h' h₁ hr hr₁
  have h2 := Real.log_le_log (mul_pos (Real.exp_pos m) h0) hm
  rw [Real.log_mul (Real.exp_pos m).ne' h0.ne', Real.log_exp] at h2
  have h3 := (div_le_div_of_nonneg_right (le_sub_iff_add_le.2 h2) (sub_pos.2 hr₁).le).trans h1
  rw [le_div_iff₀ (sub_pos.2 hr), div_mul_eq_mul_div] at h3
  rw [← Real.log_le_log_iff h' (by positivity), Real.log_mul (Real.exp_pos _).ne' h0.ne',
    Real.log_exp]
  linarith only [h3]

/-- **Most of a sublevel set is close to its boundary.** Under the assumptions of
`ConvexOn.measureReal_sublevel_le_exp_mul`, the part of `{f ≤ r}` with `r' ≤ f` has at least the
proportion `1 - exp (-m (r - r') / (r₁ - r))`. -/
theorem ConvexOn.one_sub_exp_mul_measureReal_sublevel_le
    (hν : ∀ ⦃θ : ℝ⦄, 0 ≤ θ → θ ≤ 1 → ν.HasPrekopaLeindler θ) {C : Set F} {f : F → ℝ}
    (hf : ConvexOn ℝ C f) (hC : MeasurableSet C) (hfm : Measurable f)
    (hfin : ∀ r, ν {y | y ∈ C ∧ f y ≤ r} ≠ ∞) {r' r r₁ m : ℝ} (hr : r' < r) (hr₁ : r < r₁)
    (h0 : 0 < ν.real {y | y ∈ C ∧ f y ≤ r})
    (hm : Real.exp m * ν.real {y | y ∈ C ∧ f y ≤ r} ≤ ν.real {y | y ∈ C ∧ f y ≤ r₁}) :
    (1 - Real.exp (-(m * (r - r') / (r₁ - r)))) * ν.real {y | y ∈ C ∧ f y ≤ r} ≤
      ν.real {y | y ∈ C ∧ r' ≤ f y ∧ f y ≤ r} := by
  have h1 := hf.measureReal_sublevel_le_exp_mul hν hC hfm hfin hr hr₁ h0 hm
  have hsub : {y | y ∈ C ∧ f y ≤ r} ⊆
      {y | y ∈ C ∧ f y ≤ r'} ∪ {y | y ∈ C ∧ r' ≤ f y ∧ f y ≤ r} := fun y hy =>
    (le_total (f y) r').imp (fun h => ⟨hy.1, h⟩) fun h => ⟨hy.1, h, hy.2⟩
  have hsub' : {y | y ∈ C ∧ r' ≤ f y ∧ f y ≤ r} ⊆ {y | y ∈ C ∧ f y ≤ r} := fun y hy =>
    ⟨hy.1, hy.2.2⟩
  have h2 := (measureReal_mono hsub (measure_union_ne_top (hfin r')
    (measure_ne_top_of_subset hsub' (hfin r)))).trans
    (measureReal_union_le _ _)
  linarith only [h1, h2]
