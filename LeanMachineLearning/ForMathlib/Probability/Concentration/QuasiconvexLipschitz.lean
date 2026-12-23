/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.Convex.Quasiconvex
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TauCeti.Probability.Concentration.Talagrand

/-!
# Talagrand's inequality for quasiconvex Lipschitz functions of bounded variables

Tau Ceti proves Talagrand's concentration inequality for quasiconvex Lipschitz functions of
independent variables with supports in intervals of length at most `1`. This file has the form for
intervals of length at most `w`, by scaling. For a function which is `L`-Lipschitz for the Euclidean
norm the fluctuations are of order `w L`, for every number of variables.

## Main results

* `ProbabilityTheory.measureReal_le_abs_sub_integral_le_of_quasiconvexOn`: the deviation from the
  mean.

## References

* M. Talagrand, *Concentration of measure and isoperimetric inequalities in product spaces*,
  Publications mathématiques de l'IHÉS 81 (1995)
-/

public section

open MeasureTheory Set
open scoped NNReal

namespace ProbabilityTheory

/-- **Talagrand's inequality for a quasiconvex Lipschitz function** of independent variables with
supports in intervals of length at most `w`. -/
theorem measureReal_le_abs_sub_integral_le_of_quasiconvexOn {ι : Type*} [Fintype ι]
    {μ : ι → Measure ℝ} [∀ i, IsProbabilityMeasure (μ i)] {a b : ι → ℝ} {w : ℝ} (hw : 0 < w)
    (hwidth : ∀ i, b i - a i ≤ w) (hμ : ∀ i, ∀ᵐ x ∂μ i, x ∈ Icc (a i) (b i)) {L : ℝ≥0}
    {f : EuclideanSpace ℝ ι → ℝ} (hconv : QuasiconvexOn ℝ univ f) (hL : LipschitzWith L f) {t : ℝ}
    (ht : 0 ≤ t) :
    (Measure.pi μ).real {x | t ≤ |f (WithLp.toLp 2 x) -
      ∫ y, f (WithLp.toLp 2 y) ∂Measure.pi μ|} ≤ 4 * Real.exp (-(t / (w * L)) ^ 2 / 256) := by
  have hm : Measurable fun x : ℝ => w⁻¹ * x := measurable_const_mul _
  have hP (i : ι) : IsProbabilityMeasure ((μ i).map fun x => w⁻¹ * x) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance
  have hpi : MeasurePreserving (fun (x : ι → ℝ) i => w⁻¹ * x i) (Measure.pi μ)
      (Measure.pi fun i => (μ i).map fun x => w⁻¹ * x) :=
    measurePreserving_pi _ _ fun i => ⟨hm, rfl⟩
  have hf : Measurable fun x : ι → ℝ => f (WithLp.toLp 2 x) :=
    hL.continuous.measurable.comp (WithLp.measurable_toLp 2 _)
  have hscale (x : ι → ℝ) : w • WithLp.toLp 2 (fun i => w⁻¹ * x i) = WithLp.toLp 2 x := by
    ext i
    simp [hw.ne']
  have hconv' : QuasiconvexOn ℝ univ fun x => f (w • x) := fun c => by
    have h := (hconv c).linear_preimage (w • LinearMap.id (R := ℝ) (M := EuclideanSpace ℝ ι))
    simpa using h
  have hL' : LipschitzWith (‖w‖₊ * L) fun x => f (w • x) := by
    have h := hL.comp (lipschitzWith_smul (β := EuclideanSpace ℝ ι) w)
    rwa [mul_comm] at h
  have key := TauCeti.Probability.measureReal_abs_sub_integral_ge_le_of_quasiconvexOn_lipschitzWith
    (μ := fun i => (μ i).map fun x => w⁻¹ * x) (a := fun i => w⁻¹ * a i) (b := fun i => w⁻¹ * b i)
    (fun i => ?_) (fun i => ?_) hconv' hL' ht
  · have hg : Measurable fun x : ι → ℝ => f (w • WithLp.toLp 2 x) :=
      hf.comp (measurable_const_smul w)
    have h1 : ∫ y, f (w • WithLp.toLp 2 y) ∂Measure.pi (fun i => (μ i).map fun x => w⁻¹ * x) =
        ∫ y, f (WithLp.toLp 2 y) ∂Measure.pi μ := by
      rw [← hpi.map_eq, integral_map hpi.aemeasurable hg.aestronglyMeasurable]
      simp only [hscale]
    have hm' : MeasurableSet {x : ι → ℝ | t ≤ |f (w • WithLp.toLp 2 x) -
        ∫ y, f (WithLp.toLp 2 y) ∂Measure.pi μ|} :=
      measurableSet_le measurable_const (continuous_abs.measurable.comp (hg.sub_const _))
    have h2 := hpi.measureReal_preimage hm'.nullMeasurableSet
    rw [h1, ← h2] at key
    simpa only [preimage_ofPred_eq, hscale, NNReal.coe_mul, coe_nnNorm,
      Real.norm_of_nonneg hw.le] using key
  · rw [← mul_sub, inv_mul_le_iff₀ hw, mul_one]
    exact hwidth i
  · refine (ae_map_iff hm.aemeasurable (measurableSet_Icc (a := w⁻¹ * a i) (b := w⁻¹ * b i))).2 ?_
    filter_upwards [hμ i] with x hx
    exact ⟨mul_le_mul_of_nonneg_left hx.1 (by positivity),
      mul_le_mul_of_nonneg_left hx.2 (by positivity)⟩

end ProbabilityTheory
