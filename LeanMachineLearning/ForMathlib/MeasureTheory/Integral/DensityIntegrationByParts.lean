/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Integration by parts against a density on a half-line

Let `p` be a density on `(a, ∞)` which is integrable together with its derivative `p'` and tends to
`0` at infinity. For bounded functions `f, h` with bounded derivatives,
`∫ f (h' p + h p') = - L - ∫ f' h p`,
where `L` is the limit of `f h p` at `a`. With `h = g'` the left-hand side is the integral of
`f` times the generator of a one-dimensional diffusion applied to `g`, and the right-hand side is
minus the Dirichlet form together with the boundary term.

## Main results

* `MeasureTheory.integral_Ioi_mul_deriv_mul_add_of_abs_le`: the formula.
-/

public section

open Set Filter
open scoped Topology

namespace MeasureTheory

/-- **Integration by parts against a density on a half-line**, for bounded functions with bounded
derivatives. -/
theorem integral_Ioi_mul_deriv_mul_add_of_abs_le {a L C : ℝ} {p p' f h : ℝ → ℝ}
    (hp : ∀ x ∈ Ioi a, HasDerivAt p (p' x) x) (hpi : IntegrableOn p (Ioi a))
    (hpi' : IntegrableOn p' (Ioi a)) (hp0 : Tendsto p atTop (𝓝 0))
    (hf : ∀ x ∈ Ioi a, DifferentiableAt ℝ f x) (hh : ∀ x ∈ Ioi a, DifferentiableAt ℝ h x)
    (hfC : ∀ x ∈ Ioi a, |f x| ≤ C) (hhC : ∀ x ∈ Ioi a, |h x| ≤ C)
    (hfC' : ∀ x ∈ Ioi a, |deriv f x| ≤ C) (hhC' : ∀ x ∈ Ioi a, |deriv h x| ≤ C)
    (hL : Tendsto (fun x => f x * (h x * p x)) (𝓝[>] a) (𝓝 L)) :
    ∫ x in Ioi a, f x * (deriv h x * p x + h x * p' x) =
      -L - ∫ x in Ioi a, deriv f x * (h x * p x) := by
  have hC : 0 ≤ C := (abs_nonneg _).trans (hfC (a + 1) (lt_add_one a))
  have hmeas {u : ℝ → ℝ} (hu : ∀ x ∈ Ioi a, DifferentiableAt ℝ u x) :
      AEStronglyMeasurable u (volume.restrict (Ioi a)) :=
    ContinuousOn.aestronglyMeasurable
      (fun x hx => (hu x hx).continuousAt.continuousWithinAt) measurableSet_Ioi
  have hmul {u q : ℝ → ℝ} (hu : AEStronglyMeasurable u (volume.restrict (Ioi a)))
      (huC : ∀ x ∈ Ioi a, |u x| ≤ C) (hq : IntegrableOn q (Ioi a) volume) :
      IntegrableOn (fun x => u x * q x) (Ioi a) volume :=
    Integrable.bdd_mul (μ := volume.restrict (Ioi a)) hq hu
      (ae_restrict_of_forall_mem measurableSet_Ioi huC)
  have hlim : Tendsto (f * fun x => h x * p x) atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun x => C * (C * |p x|)) ?_ (by simpa using
      ((hp0.abs.const_mul C).const_mul C))
    filter_upwards [eventually_gt_atTop a] with x hx
    rw [Pi.mul_apply, Real.norm_eq_abs, abs_mul, abs_mul]
    gcongr
    exacts [hfC x hx, hhC x hx]
  have h1 : IntegrableOn (f * fun x => deriv h x * p x + h x * p' x) (Ioi a) :=
    hmul (hmeas hf) hfC ((hmul (measurable_deriv h).aestronglyMeasurable hhC' hpi).add
      (hmul (hmeas hh) hhC hpi'))
  have h2 : IntegrableOn (deriv f * fun x => h x * p x) (Ioi a) :=
    hmul (measurable_deriv f).aestronglyMeasurable hfC' (hmul (hmeas hh) hhC hpi)
  rw [integral_Ioi_mul_deriv_eq_deriv_mul (v := fun x => h x * p x)
    (fun x hx => (hf x hx).hasDerivAt) (fun x hx => (hh x hx).hasDerivAt.mul (hp x hx)) h1 h2 hL
    hlim, zero_sub]

end MeasureTheory
