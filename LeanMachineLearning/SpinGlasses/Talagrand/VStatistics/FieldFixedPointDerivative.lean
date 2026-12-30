/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.NormIntegralLe
import LeanMachineLearning.ForMathlib.Analysis.Calculus.ParametricIntegral
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.TiltedBound
public import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.FieldFixedPoint
public import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.SmartPathDerivative
public import Mathlib.Probability.Distributions.Gaussian.Real
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.BoundedTilted
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# The derivative of the fixed point of Lemma 5.4.2 (5.67)-(5.68)

Talagrand, *Spin Glasses* Vol. I, Section 5.5.  Let `γ` be a fixed point of the
operator `U` of Lemma 5.4.2, `γ = U(γ)`.  Differentiating under the integral sign in the variable
`x`, `γ` is differentiable and
`γ'(x) = α E[∂_x u(θ, x) exp γ(θ) / E_ξ exp γ(θ)]` (5.68).  The measures `μ`, `ν` and the map `θ`
are arbitrary (the book's case is `θ = √q z + √(1-q) ξ` with standard Gaussian `z, ξ`); only the
variable `x ∈ ℝ` and the scalar derivative are specific.  Consequently `|γ'| ≤ |α| D` and
the number `r* = E[(⟨γ'(θ)⟩_z)²]` of (5.67) lies in `[0, (|α| D)²]`.

## Main declarations

* `SpinGlasses.hasDerivAt_tiltedFieldOperator`: derivative of `x ↦ U(ψ)(x)` for any measurable
  `ψ`, given a bounded `x`-derivative `W` of the kernel `u`;
* `SpinGlasses.hasDerivAt_of_tiltedFieldOperator_fixedPoint`: (5.68) for a fixed point `γ`, and
  `SpinGlasses.hasDerivAt_of_tiltedFieldOperator_fixedPoint_div` in the ratio form (5.46);
* `SpinGlasses.abs_deriv_le_of_tiltedFieldOperator_fixedPoint`: `|γ'(x)| ≤ |α| D'`;
* `SpinGlasses.integral_sq_integral_tilted_le`: `0 ≤ r*` and `r* ≤ M²` for observables bounded
  by `M`, specialised to `γ'` in
  `SpinGlasses.integral_sq_integral_tilted_deriv_le_of_tiltedFieldOperator_fixedPoint`;
* `SpinGlasses.PairPotential.hasDerivAt_snd` and the `PairPotential` forms
  `SpinGlasses.hasDerivAt_of_tiltedFieldOperator_fixedPoint_pairPotential`,
  `SpinGlasses.abs_deriv_le_of_tiltedFieldOperator_fixedPoint_pairPotential`;
* `SpinGlasses.PairPotential.exists_fixedPoint_abs_sub_le`: the fixed point at a nearby density.

The `x`-derivative of the two-body potential `u(t, x)` is `w(x, t)` (the second slot of the
partial `w = ∂u/∂x`, see `PairPotential`).
-/

@[expose] public section

open MeasureTheory Function ProbabilityTheory

namespace SpinGlasses

namespace FieldEnergyNotation

/-- The number `r*` of (5.67) for the fixed point `γ` at the overlap `q`:
`E_z (E_ξ γ'(θ) e^{γ(θ)} / E_ξ e^{γ(θ)})²`, `θ = √q z + √(1-q) ξ`. -/
scoped notation "rStar[" q ", " γ "]" =>
  ∫ z, (∫ ξ, deriv γ (√q * z + √(1 - q) * ξ)
    ∂(Measure.tilted (gaussianReal 0 1) fun ξ => γ (√q * z + √(1 - q) * ξ))) ^ 2
    ∂(gaussianReal 0 1)

end FieldEnergyNotation

variable {Z Ξ : Type*} [MeasurableSpace Z] [MeasurableSpace Ξ] {μ : Measure Z} {ν : Measure Ξ}
  {θ : Z × Ξ → ℝ} {α D D' : ℝ} {u W : ℝ → ℝ → ℝ}

/-- **Differentiation of the operator `U` in `x`.**  If `u(t, ·)` has the derivative `W(t, x)`
with `|u| ≤ D` and `|W| ≤ D'` (`u` measurable in `t`), then for every measurable `ψ`
`x ↦ U(ψ)(x)` has derivative `α ∫∫ W(θ(z, ξ), x) d(ν tilted by ψ(θ(z, ·))) dμ`.  The outer law `μ`
need only be finite, and no hypothesis on `ν` is needed since a tilted measure is zero or a
probability measure. -/
theorem hasDerivAt_tiltedFieldOperator [IsFiniteMeasure μ] (hθ : Measurable θ)
    (hu : ∀ t x, |u t x| ≤ D) (hum : ∀ x, Measurable (u · x))
    (hd : ∀ t x, HasDerivAt (u t) (W t x) x) (hW : ∀ t x, |W t x| ≤ D')
    {ψ : ℝ → ℝ} (hψ : Measurable ψ) (x : ℝ) :
    HasDerivAt (tiltedFieldOperator μ ν θ α u ψ)
      (α * ∫ z, ∫ ξ, W (θ (z, ξ)) x ∂(ν.tilted fun ξ => ψ (θ (z, ξ))) ∂μ) x := by
  have hD : 0 ≤ D := (abs_nonneg _).trans (hu x x)
  have hD' : 0 ≤ D' := (abs_nonneg _).trans (hW x x)
  have hθz : ∀ z, Measurable fun ξ => θ (z, ξ) := fun z => hθ.comp measurable_prodMk_left
  have hmeas : ∀ Y : ℝ → ℝ, Measurable Y →
      Measurable fun z => ∫ ξ, Y (θ (z, ξ)) ∂(ν.tilted fun ξ => ψ (θ (z, ξ))) := fun Y hY =>
    measurable_integral_tilted_dep (e := fun z ξ => ψ (θ (z, ξ)))
      (Y := fun z ξ => Y (θ (z, ξ))) (hψ.comp hθ) (hY.comp hθ)
  have h := hasDerivAt_integral_of_norm_deriv_le_const (μ := μ) (x₀ := x)
    (F := fun x z => ∫ ξ, u (θ (z, ξ)) x ∂(ν.tilted fun ξ => ψ (θ (z, ξ))))
    (F' := fun x z => ∫ ξ, W (θ (z, ξ)) x ∂(ν.tilted fun ξ => ψ (θ (z, ξ)))) D'
    (fun x => (hmeas (u · x) (hum x)).aestronglyMeasurable)
    (Integrable.of_bound (hmeas (u · x) (hum x)).aestronglyMeasurable D
      (ae_of_all _ fun z => norm_integral_le_of_forall_norm_le hD fun ξ => hu _ x))
    (ae_of_all _ fun z y =>
      norm_integral_le_of_forall_norm_le hD' fun ξ => hW _ y)
    (ae_of_all _ fun z y =>
      hasDerivAt_integral_of_norm_deriv_le_const (μ := ν.tilted fun ξ => ψ (θ (z, ξ))) (x₀ := y)
        (F := fun x ξ => u (θ (z, ξ)) x) (F' := fun x ξ => W (θ (z, ξ)) x) D'
        (fun x => ((hum x).comp (hθz z)).aestronglyMeasurable)
        (Integrable.of_bound ((hum y).comp (hθz z)).aestronglyMeasurable D
          (ae_of_all _ fun ξ => hu _ y))
        (ae_of_all _ fun ξ x => hW _ x) (ae_of_all _ fun ξ x => hd _ x))
  exact h.const_mul α

/-- **Equation (5.68).**  If `γ` is a fixed point of `U`, then `γ` has the derivative
`γ'(x) = α ∫∫ W(θ(z, ξ), x) d(ν tilted by γ(θ(z, ·))) dμ` at every `x`. -/
theorem hasDerivAt_of_tiltedFieldOperator_fixedPoint [IsFiniteMeasure μ] (hθ : Measurable θ)
    (hu : ∀ t x, |u t x| ≤ D) (hum : ∀ x, Measurable (u · x))
    (hd : ∀ t x, HasDerivAt (u t) (W t x) x) (hW : ∀ t x, |W t x| ≤ D')
    {γ : ℝ → ℝ}
    (hγ : ∀ x, γ x = tiltedFieldOperator μ ν θ α u γ x) (x : ℝ) :
    HasDerivAt γ (α * ∫ z, ∫ ξ, W (θ (z, ξ)) x ∂(ν.tilted fun ξ => γ (θ (z, ξ))) ∂μ) x := by
  have hγm : Measurable γ := measurable_of_eq_tiltedFieldOperator hθ hu hum
    (fun t => continuous_iff_continuousAt.2 fun y => (hd t y).continuousAt) hγ
  have h := hasDerivAt_tiltedFieldOperator (μ := μ) (ν := ν) (α := α) hθ hu hum hd hW hγm x
  rwa [show tiltedFieldOperator μ ν θ α u γ = γ from (funext hγ).symm] at h

/-- Equation (5.68) in the ratio form of (5.46):
`γ'(x) = α E[∂_x u(θ, x) exp γ(θ) / E_ξ exp γ(θ)]`. -/
theorem hasDerivAt_of_tiltedFieldOperator_fixedPoint_div [IsFiniteMeasure μ]
    (hθ : Measurable θ) (hu : ∀ t x, |u t x| ≤ D) (hum : ∀ x, Measurable (u · x))
    (hd : ∀ t x, HasDerivAt (u t) (W t x) x) (hW : ∀ t x, |W t x| ≤ D')
    {γ : ℝ → ℝ}
    (hγ : ∀ x, γ x = tiltedFieldOperator μ ν θ α u γ x) (x : ℝ) :
    HasDerivAt γ (α * ∫ z, (∫ ξ, W (θ (z, ξ)) x * Real.exp (γ (θ (z, ξ))) ∂ν) /
      ∫ ξ, Real.exp (γ (θ (z, ξ))) ∂ν ∂μ) x := by
  have h := hasDerivAt_of_tiltedFieldOperator_fixedPoint hθ hu hum hd hW hγ x
  simpa only [integral_tilted_eq_div] using h

/-- **The bound `|γ'(x)| ≤ |α| D'`** on the derivative (5.68) of a fixed point. -/
theorem abs_deriv_le_of_tiltedFieldOperator_fixedPoint [IsProbabilityMeasure μ]
    (hθ : Measurable θ) (hu : ∀ t x, |u t x| ≤ D) (hum : ∀ x, Measurable (u · x))
    (hd : ∀ t x, HasDerivAt (u t) (W t x) x) (hW : ∀ t x, |W t x| ≤ D')
    {γ : ℝ → ℝ}
    (hγ : ∀ x, γ x = tiltedFieldOperator μ ν θ α u γ x) (x : ℝ) :
    |deriv γ x| ≤ |α| * D' := by
  have hD' : 0 ≤ D' := (abs_nonneg _).trans (hW x x)
  rw [(hasDerivAt_of_tiltedFieldOperator_fixedPoint hθ hu hum hd hW hγ x).deriv, abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg α)
  exact norm_integral_le_of_ae_norm_le (μ := μ) (ae_of_all _ fun z =>
    norm_integral_le_of_forall_norm_le (ρ := ν.tilted fun ξ => γ (θ (z, ξ)))
      (Y := fun ξ => W (θ (z, ξ)) x) hD' fun ξ => hW _ x)

section Rstar

variable {g : ℝ → ℝ} {M : ℝ}

/-- **The number `r*` of (5.67) is nonnegative and at most `M²`** when the observable `g`
(the book's `γ'`) is bounded by `M`:
`0 ≤ ∫ z, (∫ ξ, g(θ(z, ξ)) d(ν tilted by ψ(θ(z, ·))))² dμ ≤ M²`. -/
theorem integral_sq_integral_tilted_le [IsProbabilityMeasure μ] (hg : ∀ t, |g t| ≤ M)
    (ψ : ℝ → ℝ) :
    0 ≤ ∫ z, (∫ ξ, g (θ (z, ξ)) ∂(ν.tilted fun ξ => ψ (θ (z, ξ)))) ^ 2 ∂μ ∧
      ∫ z, (∫ ξ, g (θ (z, ξ)) ∂(ν.tilted fun ξ => ψ (θ (z, ξ)))) ^ 2 ∂μ ≤ M ^ 2 := by
  refine ⟨integral_nonneg fun z => sq_nonneg _, ?_⟩
  have hb : ∀ z, |∫ ξ, g (θ (z, ξ)) ∂(ν.tilted fun ξ => ψ (θ (z, ξ)))| ≤ M := fun z =>
    (Real.norm_eq_abs _).symm.trans_le (norm_integral_le_of_forall_norm_le
      ((abs_nonneg _).trans (hg 0)) fun ξ => (Real.norm_eq_abs _).trans_le (hg _))
  have hz : ∀ z, (∫ ξ, g (θ (z, ξ)) ∂(ν.tilted fun ξ => ψ (θ (z, ξ)))) ^ 2 ≤ M ^ 2 := fun z =>
    sq_le_sq' (neg_le_of_abs_le (hb z)) (le_of_abs_le (hb z))
  simpa using integral_mono_of_nonneg (μ := μ) (ae_of_all _ fun z => sq_nonneg _)
    (integrable_const (M ^ 2)) (ae_of_all _ hz)

/-- **`r* ≤ (|α| D')²` for the fixed point** (5.67): with `γ'` bounded by `|α| D'`,
`0 ≤ ∫ z, (∫ ξ, γ'(θ(z, ξ)) d(ν tilted by γ(θ(z, ·))))² dμ ≤ (|α| D')²`. -/
theorem integral_sq_integral_tilted_deriv_le_of_tiltedFieldOperator_fixedPoint
    [IsProbabilityMeasure μ] (hθ : Measurable θ) (hu : ∀ t x, |u t x| ≤ D)
    (hum : ∀ x, Measurable (u · x)) (hd : ∀ t x, HasDerivAt (u t) (W t x) x)
    (hW : ∀ t x, |W t x| ≤ D') {γ : ℝ → ℝ}
    (hγ : ∀ x, γ x = tiltedFieldOperator μ ν θ α u γ x) :
    0 ≤ ∫ z, (∫ ξ, deriv γ (θ (z, ξ)) ∂(ν.tilted fun ξ => γ (θ (z, ξ)))) ^ 2 ∂μ ∧
      ∫ z, (∫ ξ, deriv γ (θ (z, ξ)) ∂(ν.tilted fun ξ => γ (θ (z, ξ)))) ^ 2 ∂μ ≤
        (|α| * D') ^ 2 :=
  integral_sq_integral_tilted_le
    (fun t => abs_deriv_le_of_tiltedFieldOperator_fixedPoint hθ hu hum hd hW hγ t) γ

end Rstar

namespace PairPotential

variable {w w₁ : ℝ → ℝ → ℝ}

/-- The derivative of `x ↦ u(t, x)` of a two-body potential is `w(x, t)`: the `x`-partial
`w = ∂u/∂x` evaluated with the arguments swapped. -/
theorem hasDerivAt_snd (hu : PairPotential u w w₁ D) (t x : ℝ) :
    HasDerivAt (u t) (w x t) x := by
  have h := (hu.hasFDerivAt t x).comp_hasDerivAt x
    ((hasDerivAt_const x t).prodMk (hasDerivAt_id x))
  have h' : HasDerivAt (uncurry u ∘ Prod.mk t) (w x t) x := by simpa using h
  exact h'

/-- For fixed `x`, `t ↦ w(x, t)` is measurable. -/
theorem measurable_partial_snd (hu : PairPotential u w w₁ D) (x : ℝ) :
    Measurable fun t => w x t :=
  hu.measurable_partial.comp (measurable_const.prodMk measurable_id)

end PairPotential

/-- For a two-body potential, every solution of `γ = U(γ)` is measurable. -/
theorem measurable_of_tiltedFieldOperator_fixedPoint_pairPotential {w w₁ : ℝ → ℝ → ℝ}
    [IsFiniteMeasure μ] (hu : PairPotential u w w₁ D) (hθ : Measurable θ) {γ : ℝ → ℝ}
    (hγ : ∀ x, γ x = tiltedFieldOperator μ ν θ α u γ x) : Measurable γ :=
  measurable_of_eq_tiltedFieldOperator hθ hu.abs_le hu.measurable_fst
    (fun t => continuous_iff_continuousAt.2 fun y => (hu.hasDerivAt_snd t y).continuousAt) hγ

/-- **The fixed point at a nearby density.** For a two-body potential, a fixed point `γ` of `U` at
the density `α` and a density `β`, both in the contraction range `4 e⁴ α D ≤ 1`, `4 e⁴ β D ≤ 1`,
there is a measurable fixed point `g` at `β` with `|g| ≤ 1` and `|γ - g| ≤ 2 |α - β| D`
(from (5.47)). -/
theorem PairPotential.exists_fixedPoint_abs_sub_le [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {w w₁ : ℝ → ℝ → ℝ} (hu : PairPotential u w w₁ D) (hθ : Measurable θ)
    {β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hαD : 4 * Real.exp 4 * α * D ≤ 1)
    (hβD : 4 * Real.exp 4 * β * D ≤ 1) {γ : ℝ → ℝ}
    (hγ : ∀ x, γ x = tiltedFieldOperator μ ν θ α u γ x) :
    ∃ g : ℝ → ℝ, Measurable g ∧ (∀ y, |g y| ≤ 1) ∧
      (∀ y, g y = tiltedFieldOperator μ ν θ β u g y) ∧ ∀ y, |γ y - g y| ≤ 2 * (|α - β| * D) := by
  obtain ⟨g, hg1, hg, -⟩ := exists_tiltedFieldOperator_fixedPoint (μ := μ) (ν := ν) (θ := θ)
    hθ hu.abs_le hu.measurable_fst
    (fun t => continuous_iff_continuousAt.2 fun x => (hu.hasDerivAt_snd t x).continuousAt) hβ hβD
  have hg1' (y : ℝ) : |g y| ≤ 1 := (g.norm_coe_le_norm y).trans hg1
  have hγ1 (y : ℝ) : |γ y| ≤ 1 := by
    rw [hγ y]
    refine (abs_tiltedFieldOperator_le hα hu.abs_le γ y).trans ?_
    nlinarith [Real.add_one_le_exp 4, mul_nonneg hα ((abs_nonneg _).trans (hu.abs_le 0 0))]
  refine ⟨g, g.continuous.measurable, hg1', hg, fun y => ?_⟩
  rw [abs_sub_comm α β]
  exact abs_sub_le_two_mul_of_tiltedFieldOperator_fixedPoint_density hθ hu.abs_le hu.measurable_fst
    hα hαD (measurable_of_tiltedFieldOperator_fixedPoint_pairPotential hu hθ hγ)
    g.continuous.measurable hγ1 hg1' hγ hg y

/-- **Equation (5.68) for a two-body potential.**  For `u` satisfying `PairPotential u w w₁ D`,
a fixed point `γ` of `U` has the derivative
`γ'(x) = α ∫∫ w(x, θ(z, ξ)) d(ν tilted by γ(θ(z, ·))) dμ`. -/
theorem hasDerivAt_of_tiltedFieldOperator_fixedPoint_pairPotential {w w₁ : ℝ → ℝ → ℝ}
    [IsFiniteMeasure μ] (hu : PairPotential u w w₁ D) (hθ : Measurable θ) {γ : ℝ → ℝ}
    (hγ : ∀ x, γ x = tiltedFieldOperator μ ν θ α u γ x) (x : ℝ) :
    HasDerivAt γ (α * ∫ z, ∫ ξ, w x (θ (z, ξ)) ∂(ν.tilted fun ξ => γ (θ (z, ξ))) ∂μ) x :=
  hasDerivAt_of_tiltedFieldOperator_fixedPoint (W := fun t x => w x t) hθ hu.abs_le
    hu.measurable_fst hu.hasDerivAt_snd (fun t x => hu.abs_partial_le x t) hγ x

/-- **The bound `|γ'(x)| ≤ |α| D`** for a two-body potential. -/
theorem abs_deriv_le_of_tiltedFieldOperator_fixedPoint_pairPotential {w w₁ : ℝ → ℝ → ℝ}
    [IsProbabilityMeasure μ] (hu : PairPotential u w w₁ D) (hθ : Measurable θ) {γ : ℝ → ℝ}
    (hγ : ∀ x, γ x = tiltedFieldOperator μ ν θ α u γ x) (x : ℝ) :
    |deriv γ x| ≤ |α| * D :=
  abs_deriv_le_of_tiltedFieldOperator_fixedPoint (W := fun t x => w x t) hθ hu.abs_le
    hu.measurable_fst hu.hasDerivAt_snd (fun t x => hu.abs_partial_le x t) hγ x

end SpinGlasses
