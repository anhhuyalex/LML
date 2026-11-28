/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.BoundedTilted

/-!
# Continuity of exponentially weighted integrals on a finite measure space

For a log weight bounded above and a bounded observable, the weighted integral, the tilted
average and an outer average of a function of the tilted average depend continuously on a
parameter.

## Main declarations

* `MeasureTheory.continuous_integral_exp_smul_of_isFiniteMeasure`
* `MeasureTheory.continuous_integral_tilted_of_isFiniteMeasure`
* `MeasureTheory.continuous_integral_comp_integral_tilted_of_isFiniteMeasure`
-/

@[expose] public section

open Filter
open scoped Topology

namespace MeasureTheory

variable {P α V : Type*} [TopologicalSpace P] [FirstCountableTopology P] [MeasurableSpace α]
  [NormedAddCommGroup V] [NormedSpace ℝ V] {μ : Measure α} [IsFiniteMeasure μ]
  {g : P → α → V} {w : P → α → ℝ} {B C : ℝ}

/-- Continuity of `p ↦ ∫ x, exp (w p x) • g p x ∂μ` for `w` bounded above and `g` bounded. -/
theorem continuous_integral_exp_smul_of_isFiniteMeasure
    (hgc : ∀ x, Continuous fun p => g p x) (hwc : ∀ x, Continuous fun p => w p x)
    (hgm : ∀ p, AEStronglyMeasurable (g p) μ) (hwm : ∀ p, AEMeasurable (w p) μ)
    (hg : ∀ p x, ‖g p x‖ ≤ B) (hw : ∀ p x, w p x ≤ C) :
    Continuous fun p => ∫ x, Real.exp (w p x) • g p x ∂μ := by
  refine continuous_of_dominated (bound := fun _ => Real.exp C * B)
    (fun p => (hwm p).exp.aestronglyMeasurable.smul (hgm p)) (fun p => ae_of_all _ fun x => ?_)
    (integrable_const _) (ae_of_all _ fun x => (Real.continuous_exp.comp (hwc x)).smul (hgc x))
  rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
  exact mul_le_mul (Real.exp_le_exp.2 (hw p x)) (hg p x) (norm_nonneg _) (Real.exp_pos _).le

/-- Continuity of the tilted average `p ↦ ∫ x, g p x ∂(μ.tilted (w p))`. -/
theorem continuous_integral_tilted_of_isFiniteMeasure [NeZero μ]
    (hgc : ∀ x, Continuous fun p => g p x) (hwc : ∀ x, Continuous fun p => w p x)
    (hgm : ∀ p, AEStronglyMeasurable (g p) μ) (hwm : ∀ p, AEMeasurable (w p) μ)
    (hg : ∀ p x, ‖g p x‖ ≤ B) (hw : ∀ p x, w p x ≤ C) :
    Continuous fun p => ∫ x, g p x ∂(μ.tilted (w p)) := by
  have hZ : Continuous fun p => ∫ x, Real.exp (w p x) ∂μ := by
    simpa only [smul_eq_mul, mul_one] using continuous_integral_exp_smul_of_isFiniteMeasure
      (μ := μ) (g := fun _ _ => (1 : ℝ)) (B := 1) (fun _ => continuous_const) hwc
      (fun _ => aestronglyMeasurable_const) hwm (fun _ _ => by simp) hw
  simp_rw [integral_tilted_eq_inv_smul]
  exact (hZ.inv₀ fun p =>
    (integral_exp_pos_of_ae_le (hwm p) (ae_of_all _ (hw p))).ne').smul
    (continuous_integral_exp_smul_of_isFiniteMeasure hgc hwc hgm hwm hg hw)

/-- Continuity of an outer average `p ↦ ∫ ω, φ (∫ x, f (arg p ω x) ∂tilted) ∂ν`, where the
tilt has log weight `u (arg p ω x)`. -/
theorem continuous_integral_comp_integral_tilted_of_isFiniteMeasure {Ω : Type*}
    [MeasurableSpace Ω] {ν : Measure Ω} [IsFiniteMeasure ν] [NeZero μ] {arg : P → Ω → α → ℝ}
    {f u φ : ℝ → ℝ} {Bφ : ℝ} (harg_c : ∀ ω x, Continuous fun p => arg p ω x)
    (harg_m : ∀ p, Measurable fun q : Ω × α => arg p q.1 q.2)
    (hf : Continuous f) (hu : Continuous u) (hφ : Continuous φ)
    (hB : ∀ x, |f x| ≤ B) (hu0 : ∀ x, u x ≤ C) (hBφ : ∀ t, |t| ≤ B → |φ t| ≤ Bφ) :
    Continuous fun p =>
      ∫ ω, φ (∫ x, f (arg p ω x) ∂(μ.tilted fun x => u (arg p ω x))) ∂ν := by
  have hma : ∀ p ω, Measurable (arg p ω) := fun p ω => (harg_m p).comp measurable_prodMk_left
  refine continuous_of_dominated (bound := fun _ => Bφ) (fun p => ?_)
    (fun p => ae_of_all _ fun ω => ?_) (integrable_const Bφ) (ae_of_all _ fun ω => ?_)
  · exact (hφ.measurable.comp (measurable_integral_tilted_dep
      (e := fun ω x => u (arg p ω x)) (Y := fun ω x => f (arg p ω x))
      (hu.measurable.comp (harg_m p)) (hf.measurable.comp (harg_m p)))).aestronglyMeasurable
  · rw [Real.norm_eq_abs]
    exact hBφ _ (abs_integral_tilted_le (integrable_exp_of_ae_le
      (hu.measurable.comp (hma p ω)).aemeasurable (ae_of_all _ fun _ => hu0 _)) fun _ => hB _)
  · exact hφ.comp (continuous_integral_tilted_of_isFiniteMeasure
      (g := fun p x => f (arg p ω x)) (w := fun p x => u (arg p ω x))
      (fun x => hf.comp (harg_c ω x)) (fun x => hu.comp (harg_c ω x))
      (fun p => (hf.measurable.comp (hma p ω)).aestronglyMeasurable)
      (fun p => (hu.measurable.comp (hma p ω)).aemeasurable)
      (fun p x => (Real.norm_eq_abs _).trans_le (hB _)) fun _ _ => hu0 _)

end MeasureTheory
