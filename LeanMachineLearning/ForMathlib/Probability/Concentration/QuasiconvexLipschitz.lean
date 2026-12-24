/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.Convex.Quasiconvex
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Independence.Basic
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

/-- **Talagrand's inequality for a quasiconvex Lipschitz function** of independent variables, each
almost surely in an interval of length at most `w`. -/
theorem measureReal_le_abs_sub_integral_le_of_quasiconvexOn {ι Ω : Type*} [Fintype ι]
    [MeasurableSpace Ω] {P : Measure Ω} {X : ι → Ω → ℝ} (hi : iIndepFun X P)
    (hX : ∀ i, AEMeasurable (X i) P) {a b : ι → ℝ} {w : ℝ} (hw : 0 < w)
    (hwidth : ∀ i, b i - a i ≤ w) (hbox : ∀ i, ∀ᵐ ω ∂P, X i ω ∈ Icc (a i) (b i)) {L : ℝ≥0}
    {f : EuclideanSpace ℝ ι → ℝ} (hconv : QuasiconvexOn ℝ univ f) (hL : LipschitzWith L f) {t : ℝ}
    (ht : 0 ≤ t) :
    P.real {ω | t ≤ |f (WithLp.toLp 2 fun i => X i ω) - ∫ ω', f (WithLp.toLp 2 fun i => X i ω') ∂P|}
      ≤ 4 * Real.exp (-(t / (w * L)) ^ 2 / 256) := by
  have hscale (ω : Ω) : w • WithLp.toLp 2 (fun i => w⁻¹ * X i ω) =
      (WithLp.toLp 2 fun i => X i ω : EuclideanSpace ℝ ι) := by
    ext i
    simp [hw.ne']
  have hconv' : QuasiconvexOn ℝ univ fun x => f (w • x) := fun c => by
    have h := (hconv c).linear_preimage (w • LinearMap.id (R := ℝ) (M := EuclideanSpace ℝ ι))
    simpa using h
  have hL' : LipschitzWith (L * ‖w‖₊) fun x => f (w • x) :=
    hL.comp (lipschitzWith_smul (β := EuclideanSpace ℝ ι) w)
  have key := (hi.comp (fun _ x => w⁻¹ * x) fun _ =>
      measurable_const_mul _).measureReal_abs_sub_integral_ge_le_of_quasiconvexOn_lipschitzWith
    (a := fun i => w⁻¹ * a i) (b := fun i => w⁻¹ * b i) (fun i => (hX i).const_mul _)
    (fun i => by rw [← mul_sub, inv_mul_le_iff₀ hw, mul_one]; exact hwidth i)
    (fun i => (hbox i).mono fun ω hω => ⟨mul_le_mul_of_nonneg_left hω.1 (by positivity),
      mul_le_mul_of_nonneg_left hω.2 (by positivity)⟩) hconv' hL' ht
  simpa only [Function.comp_apply, hscale, NNReal.coe_mul, coe_nnNorm,
    Real.norm_of_nonneg hw.le, mul_comm (L : ℝ)] using key

end ProbabilityTheory
