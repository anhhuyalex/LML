/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.PiUpdateWithDensity
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.BoundedTilted
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Measure.Tilted

/-!
# The density of one coordinate of a Gibbs measure

Let `η` be a product of probability measures and `U` a measurable energy bounded above. The law of
the coordinate `σ j` under the Gibbs measure `η.tilted U` has the density
`Y x = Z⁻¹ ∫ exp (U (σ with σ j := x)) dη(σ)` with respect to `η j`
(`exists_pi_tilted_siteDensity`). If changing the coordinate `j` from `x` to `y` raises `U` by at
most `L ρ x y`, then `Y y ≤ Y x exp (L ρ x y)`: the density is log-Lipschitz. This is purely
deterministic (Talagrand's Lemma 6.7.4).
-/

@[expose] public section

open MeasureTheory Function Real
open scoped ENNReal

namespace MeasureTheory

variable {J : Type*} [Fintype J] [DecidableEq J] {X : J → Type*} [∀ j, MeasurableSpace (X j)]

variable (η : ∀ j, Measure (X j)) [∀ j, IsProbabilityMeasure (η j)] (j : J) {U : (∀ j, X j) → ℝ}

/-- For a measurable energy bounded above, the Boltzmann weight of the configuration with the
coordinate `j` replaced by `x` is integrable. -/
theorem integrable_exp_update_pi (hU : Measurable U) {C : ℝ} (hUC : ∀ σ, U σ ≤ C) (x : X j) :
    Integrable (fun σ => exp (U (update σ j x))) (Measure.pi η) :=
  Integrable.of_bound
    ((measurable_exp.comp (hU.comp measurable_update')).comp
      (measurable_id.prodMk measurable_const)).aestronglyMeasurable (exp C)
    (ae_of_all _ fun σ => by
      rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]
      exact exp_le_exp.2 (hUC _))

/-- **The density of one coordinate of a Gibbs measure, explicitly.** For probability measures
`η j` and a measurable `U` bounded above, the law of `σ j` under `(Measure.pi η).tilted U` is
`(η j).withDensity Y` with `Y x = (∫ exp (U (σ with σ j := x)) dη(σ)) / ∫ exp (U σ) dη(σ)`. -/
theorem map_eval_pi_tilted_eq_withDensity (hU : Measurable U) {C : ℝ} (hUC : ∀ σ, U σ ≤ C) :
    ((Measure.pi η).tilted U).map (fun σ => σ j) =
      (η j).withDensity (fun x => ENNReal.ofReal
        ((∫ σ, exp (U (update σ j x)) ∂Measure.pi η) / ∫ σ, exp (U σ) ∂Measure.pi η)) := by
  set P : Measure (∀ j, X j) := Measure.pi η with hP
  set Z : ℝ := ∫ σ, exp (U σ) ∂P with hZ
  have hZpos : 0 < Z := integral_exp_pos_of_ae_le hU.aemeasurable (ae_of_all _ hUC)
  have hΦ : Measurable fun σ : ∀ j, X j => ENNReal.ofReal (exp (U σ) / Z) :=
    ENNReal.measurable_ofReal.comp ((measurable_exp.comp hU).div_const Z)
  have h1 := map_eval_withDensity_pi η j hΦ
  have e : P.tilted U = P.withDensity (fun σ => ENNReal.ofReal (exp (U σ) / Z)) := rfl
  rw [e, h1]
  congr 1
  funext x
  rw [← ofReal_integral_eq_lintegral_ofReal ((integrable_exp_update_pi η j hU hUC x).div_const Z)
    (ae_of_all _ fun σ => div_nonneg (exp_pos _).le hZpos.le), integral_div]

/-- **Law of one coordinate of a Gibbs measure, log-Lipschitz density.** For probability
measures `η j`, a measurable `U` with `U ≤ C` and `U (update σ j y) ≤ U (update σ j x) + L ρ x y`
for all `σ`, `x`, `y`, the law of `σ j` under `(Measure.pi η).tilted U` is `(η j).withDensity Y`
for a measurable `Y ≥ 0` with `Y y ≤ Y x exp (L ρ x y)`. -/
theorem exists_pi_tilted_siteDensity (hU : Measurable U) {C : ℝ} (hUC : ∀ σ, U σ ≤ C) {L : ℝ}
    {ρ : X j → X j → ℝ}
    (hL : ∀ σ x y, U (update σ j y) ≤ U (update σ j x) + L * ρ x y) :
    ∃ Y : X j → ℝ, Measurable Y ∧ (∀ x, 0 ≤ Y x) ∧
      ((Measure.pi η).tilted U).map (fun σ => σ j) =
        (η j).withDensity (fun x => ENNReal.ofReal (Y x)) ∧
      ∀ x y, Y y ≤ Y x * exp (L * ρ x y) := by
  set P : Measure (∀ j, X j) := Measure.pi η with hP
  set Z : ℝ := ∫ σ, exp (U σ) ∂P with hZ
  have hZpos : 0 < Z := integral_exp_pos_of_ae_le hU.aemeasurable (ae_of_all _ hUC)
  have hint := integrable_exp_update_pi η j hU hUC
  have hGm : Measurable fun q : (∀ j, X j) × X j => exp (U (update q.1 j q.2)) :=
    measurable_exp.comp (hU.comp measurable_update')
  refine ⟨fun x => (∫ σ, exp (U (update σ j x)) ∂P) / Z,
    ?_, fun x => div_nonneg (integral_nonneg fun _ => (exp_pos _).le) hZpos.le,
    map_eval_pi_tilted_eq_withDensity η j hU hUC, ?_⟩
  · exact (hGm.stronglyMeasurable.integral_prod_left').measurable.div_const Z
  · intro x y
    rw [div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_right ?_ hZpos.le
    have hpt : ∀ σ : ∀ j, X j,
        exp (U (update σ j y)) ≤ exp (U (update σ j x)) * exp (L * ρ x y) := fun σ => by
      rw [← exp_add]
      exact exp_le_exp.2 (hL σ x y)
    calc ∫ σ, exp (U (update σ j y)) ∂P
        ≤ ∫ σ, exp (U (update σ j x)) * exp (L * ρ x y) ∂P :=
          integral_mono (hint y) ((hint x).mul_const _) hpt
      _ = _ := by rw [integral_mul_const]

end MeasureTheory
