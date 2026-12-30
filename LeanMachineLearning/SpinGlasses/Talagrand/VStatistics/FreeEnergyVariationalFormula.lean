/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.FieldFreeEnergyFunctional
import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.FieldFixedPointRS
import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.FreeEnergyDensity
import LeanMachineLearning.SpinGlasses.Talagrand.Perceptron.ReplicaSymmetricVariational
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Moments.GaussianMomentBound
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.IntegrationByParts.GaussianStein
public import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.CavityModel
public import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.FieldFixedPointDerivative
public import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.FreeEnergyBase
import LeanMachineLearning.ForMathlib.Analysis.Calculus.QuadraticBounds
import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.FieldFixedPointContinuity
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# A direct proof of (5.93): the variational formula for `W` (Exercise 5.5.7)

Talagrand, *Spin Glasses* Vol. I, Section 5.5, Exercise 5.5.7.  The book proves
`∂W/∂q (α, q) = -r(α, q)/2` (5.93) through the spin system `p*_{N,M}` and the limit `N → ∞`
(`exists_hasDerivAt_Wfun_q`), and asks for a direct proof.  Here:

* **Theorem A** (`Wfun_eq_fieldFreeEnergyFunctional`): `W(α, q)` of (5.90) is the value of the
  mean-field functional `G_α` (`fieldFreeEnergyFunctional`) at the fixed point `γ_{α,q}`, for every
  `q` and every `α` of the contraction range `4 e⁴ α D ≤ 1`; no derivative of `u` is needed.
* **Theorem B** (`hasDerivAt_Wfun_q`): (5.93) on `(0, 1)`.  `W(α, q')` agrees to second order in
  `q' - q` with `G_q(γ_q) - α A(q) + α A(q')`, `A(q') = E log E_ξ exp γ_q(θ_{q'})`
  (`abs_fieldFreeEnergyFunctional_sub_sub_le` with the coupling bound
  `integrable_dist_sqrt_path_and_integral_le`), and `A'(q) = -(1/2) r*` is the one-replica
  Gaussian derivative of the perceptron chapter (`hasDerivAt_integral_log_integral_exp_q`).  The
  fixed point is never differentiated in `q`; only its regularity in `x`
  (`smartPathPotential₂_of_tiltedFieldOperator_fixedPoint`) is used.

The hypotheses are weaker than those of the book's route: the explicit constant `4 e⁴` of
Lemma 5.4.2 in place of an unspecified `c₀`, no `D ≥ 1`, and for Theorem B only `u`, `∂₁u`,
`∂₁²u` bounded with `∂₁u(t, ·)` Lipschitz (`PairPotentialTwo.hasDerivAt_Wfun_q` is the book's
regularity class).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Topology SpinGlasses.FreeEnergyNotation SpinGlasses.StdGaussianNotation
  SpinGlasses.FieldEnergyNotation

namespace SpinGlasses

/-- A `SmartPathPotential` is Lipschitz with its derivative bound. -/
theorem SmartPathPotential.lipschitzWith {f : ℝ → ℝ} {B K : ℝ} (hf : SmartPathPotential f B K) :
    LipschitzWith K.toNNReal f :=
  lipschitzWith_of_nnNorm_deriv_le hf.differentiable fun x => by
    rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs]
    exact (hf.abs_deriv_le x).trans (Real.le_coe_toNNReal K)

/-- **Regularity of the fixed point (5.68).**  For a two-body potential `PairPotential u w w₁ D`
and `α ≥ 0`, a fixed point `h` of the operator `U` of Lemma 5.4.2 with `|h| ≤ 1` is
`C²` with `|h'|, |h''| ≤ α D`: `h' = α ⟪w(x, ·)⟫_h` and `h'' = α ⟪w₁(x, ·)⟫_h`. -/
theorem smartPathPotential₂_of_tiltedFieldOperator_fixedPoint {Z Ξ : Type*} [MeasurableSpace Z]
    [MeasurableSpace Ξ] {μ : Measure Z} {ν : Measure Ξ} [IsProbabilityMeasure μ]
    {θ : Z × Ξ → ℝ} {u w w₁ : ℝ → ℝ → ℝ} {D α : ℝ} (hu : PairPotential u w w₁ D)
    (hθ : Measurable θ) (hα : 0 ≤ α) {h : ℝ → ℝ} (hh1 : ∀ x, |h x| ≤ 1)
    (hfix : ∀ x, h x = tiltedFieldOperator μ ν θ α u h x) :
    SmartPathPotential₂ h 1 (α * D) (α * D) := by
  have hhm := measurable_of_tiltedFieldOperator_fixedPoint_pairPotential hu hθ hfix
  have hd (x : ℝ) : HasDerivAt h (tiltedFieldOperator μ ν θ α (fun t x => w x t) h x) x := by
    simpa only [tiltedFieldOperator_def] using
      hasDerivAt_of_tiltedFieldOperator_fixedPoint_pairPotential hu hθ hfix x
  have hderiv : deriv h = tiltedFieldOperator μ ν θ α (fun t x => w x t) h :=
    funext fun x => (hd x).deriv
  have hd2 (x : ℝ) : HasDerivAt (tiltedFieldOperator μ ν θ α (fun t x => w x t) h)
      (tiltedFieldOperator μ ν θ α (fun t x => w₁ x t) h x) x := by
    simpa only [tiltedFieldOperator_def] using
      hasDerivAt_tiltedFieldOperator (μ := μ) (ν := ν) (α := α) (u := fun t x => w x t)
        (W := fun t x => w₁ x t) hθ (fun t x => hu.abs_partial_le x t) hu.measurable_partial_snd
        (fun t x => hu.hasDerivAt_partial x t) (fun t x => hu.abs_partial₂_le x t)
        hhm x
  exact
    { differentiable := fun x => (hd x).differentiableAt
      abs_le := hh1
      abs_deriv_le := fun x => by
        rw [hderiv]
        exact abs_tiltedFieldOperator_le hα (fun t x => hu.abs_partial_le x t) h x
      differentiable_deriv := by
        rw [hderiv]
        exact fun x => (hd2 x).differentiableAt
      abs_deriv₂_le := fun x => by
        rw [hderiv, (hd2 x).deriv]
        exact abs_tiltedFieldOperator_le hα (fun t x => hu.abs_partial₂_le x t) h x }

variable {u : ℝ → ℝ → ℝ} {D : ℝ}

/-- **Theorem A of Exercise 5.5.7: a closed formula for `W`.**  For a bounded symmetric kernel,
measurable in the first and continuous in the second variable, `α ≥ 0` with `4 e⁴ α D ≤ 1` and
every `q`, `W(α, q) = G_α(γ_{α,q})`, the value of the mean-field functional at the fixed point:
`W(α, q) = α E log E_ξ exp γ(θ) - (α/2) E ⟨γ(θ)⟩`. -/
theorem Wfun_eq_fieldFreeEnergyFunctional (hu : ∀ t x, |u t x| ≤ D)
    (hum : ∀ x, Measurable (u · x)) (huc : ∀ t, Continuous (u t))
    (hsymm : ∀ t x, u t x = u x t) {α : ℝ} (hα : 0 ≤ α) (hαD : 4 * Real.exp 4 * α * D ≤ 1)
    (q : ℝ) :
    Wfun[u, α, q] = fieldFreeEnergyFunctional γ γ
      (fun p : ℝ × ℝ => √q * p.1 + √(1 - q) * p.2) α u (fieldFixedPoint u α q) := by
  have hθ : Measurable fun p : ℝ × ℝ => √q * p.1 + √(1 - q) * p.2 := by fun_prop
  have hjoint : Measurable (Function.uncurry u) :=
    (measurable_uncurry_of_continuous_of_measurable (u := fun x t => u t x) huc hum).comp
      measurable_swap
  have hβD {β : ℝ} (hβ : β ∈ Icc 0 α) : 4 * Real.exp 4 * β * D ≤ 1 :=
    (show 4 * Real.exp 4 * β * D ≤ 4 * Real.exp 4 * α * D by
      gcongr
      · exact (abs_nonneg _).trans (hu 0 0)
      · exact hβ.2).trans hαD
  exact integral_integral_log_fixedPoint_eq hθ hu hjoint hsymm hα hαD
    (fun β (hβ : β ∈ Icc 0 α) => (fieldFixedPoint_spec hu hum huc hβ.1 (hβD hβ) q).1)
    (fun β hβ => (fieldFixedPoint_spec hu hum huc hβ.1 (hβD hβ) q).2.2)

/-- **Talagrand (5.93), direct proof (Exercise 5.5.7).**  For a symmetric two-body potential
`PairPotential u w w₁ D` whose partial `w(t, ·)` is `K`-Lipschitz (a bounded mixed derivative),
`α ≥ 0` with `4 e⁴ α D ≤ 1` and `q ∈ (0, 1)`, `∂W/∂q (α, q) = -r(α, q) / 2`.  The proof does not
use the spin system: `W(α, q') = G_{q'}(γ_{q'})` (`Wfun_eq_fieldFreeEnergyFunctional`), which
agrees to second order in `q' - q` with `G_q(h) - α A(q) + α A(q')`, `h = γ_q`,
`A(q') = E log E_ξ exp h(θ_{q'})` (`abs_fieldFreeEnergyFunctional_sub_sub_le` and
`E |θ_{q'} - θ_q| = O(|q' - q|)`), and `A'(q) = -(1/2) r*(q)` is the one-replica Gaussian
derivative of the perceptron chapter. -/
theorem hasDerivAt_Wfun_q {w w₁ : ℝ → ℝ → ℝ} (hu : PairPotential u w w₁ D)
    (hsymm : ∀ t x, u t x = u x t) {K : ℝ≥0} (hw : ∀ t, LipschitzWith K (w t)) {α : ℝ}
    (hα : 0 ≤ α) (hαD : 4 * Real.exp 4 * α * D ≤ 1) {q : ℝ} (hq : q ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun q' => Wfun[u, α, q']) (-(rAQ[u, α, q] / 2)) q := by
  have hθm (s : ℝ) : Measurable fun p : ℝ × ℝ => √s * p.1 + √(1 - s) * p.2 := by fun_prop
  have hum' := hu.measurable_fst
  have huc := hu.continuous_snd
  obtain ⟨hhm, hh1, hhfix⟩ := fieldFixedPoint_spec hu.abs_le hum' huc hα hαD q
  have hP₂ := smartPathPotential₂_of_tiltedFieldOperator_fixedPoint hu (hθm q) hα hh1 hhfix
  have hΛ (x y : ℝ) : LipschitzWith (K * nnDist x y) fun t => u t x - u t y := by
    have hd (t : ℝ) : HasDerivAt (fun t => u t x - u t y) (w t x - w t y) t :=
      (hu.hasDerivAt_fst t x).sub (hu.hasDerivAt_fst t y)
    refine lipschitzWith_of_nnNorm_deriv_le (fun t => (hd t).differentiableAt) fun t => ?_
    rw [(hd t).deriv, ← nnDist_eq_nnNorm_sub]
    exact (hw t).nnDist_le x y
  -- the comparison function `G_q(h) - α A(q) + α A(q')`
  set h := fieldFixedPoint u α q with hh
  set c := fieldFreeEnergyFunctional γ γ (fun p : ℝ × ℝ => √q * p.1 + √(1 - q) * p.2) α u h -
    α * ∫ z, Real.log (∫ ξ, Real.exp (h (√q * z + √(1 - q) * ξ)) ∂γ) ∂γ with hc
  have hf₀ : HasDerivAt (fun s => c + α * ∫ z, Real.log (∫ ξ,
      Real.exp (h (√s * z + √(1 - s) * ξ)) ∂γ) ∂γ) (-(rAQ[u, α, q] / 2)) q := by
    have hA := ((hasDerivAt_integral_log_integral_exp_q hP₂ hq).const_mul α).const_add c
    convert hA using 1
    rw [perceptronRhat_eq_integral_sq_integral_tilted]
    ring
  set c₀ := 1 / √q + 1 / √(1 - q)
  set a := α * (Real.exp (2 * (α * D)) * D.toNNReal +
    2 * D * Real.exp (4 * (α * D)) * (α * D).toNNReal)
  set b := α * (Real.exp (2 * (α * D)) * K +
    2 * D.toNNReal * Real.exp (4 * (α * D)) * (α * D).toNNReal)
  refine hf₀.congr_of_norm_sub_le_mul_sq
    (C := (8 * (α + α ^ 2 * D) * Real.exp 2 * a ^ 2 + α / 2 * (Real.exp (2 * (α * D)) * b +
      2 * a * Real.exp (4 * (α * D)) * (α * D).toNNReal)) * c₀ ^ 2) ?_
  filter_upwards with s
  obtain ⟨hint, hΔ⟩ := integrable_dist_sqrt_path_and_integral_le
    (TauCeti.Probability.integrable_abs_gaussianReal _ _)
    (TauCeti.Probability.integrable_abs_gaussianReal _ _) integral_abs_gaussianReal_le_one
    integral_abs_gaussianReal_le_one s hq
  obtain ⟨-, -, hγfix⟩ := fieldFixedPoint_spec hu.abs_le hum' huc hα hαD s
  have key := abs_fieldFreeEnergyFunctional_sub_sub_le (hθm s) (hθm q) hu.abs_le
    hu.measurable_uncurry hsymm hu.lipschitzWith_fst hΛ hα hαD hP₂.lipschitzWith hhfix hγfix
    hint hΔ le_rfl le_rfl
  rw [Real.norm_eq_abs, Real.norm_eq_abs,
    Wfun_eq_fieldFreeEnergyFunctional hu.abs_le hum' huc hsymm hα hαD s]
  refine le_of_eq_of_le (by rw [hc]; congr 1; ring) (key.trans_eq (by ring))

/-- **(5.93) for `PairPotentialTwo`**, the regularity class of the book's route
(`exists_hasDerivAt_Wfun_q`): the mixed partial `w₂ = ∂_y w` is bounded by `D`, so `w(t, ·)` is
`D`-Lipschitz.  The contraction constant is the explicit `4 e⁴` of Lemma 5.4.2 and `D ≥ 1` is not
needed. -/
theorem PairPotentialTwo.hasDerivAt_Wfun_q {w w₁ w₂ w₁₁ w₁₂ w₂₂ : ℝ → ℝ → ℝ}
    (hu : PairPotentialTwo u w w₁ w₂ w₁₁ w₁₂ w₂₂ D) (hsymm : ∀ t x, u t x = u x t) {α : ℝ}
    (hα : 0 ≤ α) (hαD : 4 * Real.exp 4 * α * D ≤ 1) {q : ℝ} (hq : q ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun q' => Wfun[u, α, q']) (-(rAQ[u, α, q] / 2)) q := by
  exact SpinGlasses.hasDerivAt_Wfun_q hu.toPairPotential hsymm hu.lipschitzWith_snd_w hα hαD hq

end SpinGlasses
