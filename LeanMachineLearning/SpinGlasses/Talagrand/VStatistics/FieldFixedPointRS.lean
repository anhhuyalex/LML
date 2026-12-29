/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.TanhSqSqrt
public import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.CavityModel
import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.FieldFixedPointContinuity
import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.FieldFixedPointDerivative
public import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.FieldFixedPoint
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Existence part of Theorem 5.5.4

Talagrand, *Spin Glasses* Vol. I, Section 5.5, proof of Theorem 5.5.4 (existence).  For
`θ_q = √q z + √(1-q) ξ` with independent standard Gaussians `z, ξ` and `4 e⁴ α D ≤ 1`, the fixed
point `γ_q` of the operator `U_q` of Lemma 5.4.2 (5.46) depends continuously on `q` in the sup
norm, and so does `γ_q' = U_q^W(γ_q)` (5.68), where `W(t, x) = w(x, t)` is the `x`-derivative of
`u(t, x)`.  The mixed derivative bound `|∂₂ w| ≤ D` makes `W(·, x)` Lipschitz.  Hence
`r(q) = α r*(q)` (5.67), (5.79) is continuous on `[0, 1]` and the map `q ↦ E th²(z √(r(q)))` has a
fixed point (5.81), (5.82).

## Main declarations

* `SpinGlasses.PairPotentialTwo.lipschitzWith_snd_w`: `t ↦ w(x, t)` is `D`-Lipschitz;
* `SpinGlasses.PairPotentialTwo.exists_fixedPoint_overlap_equation`: **the existence part of
  Theorem 5.5.4**: there are `q ∈ [0, 1]`, a bounded continuous `γ` with `‖γ‖ ≤ 1` solving
  `γ = U_q(γ)` and `r = α r*` with `q = E th²(z √r)`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Function
open scoped NNReal BoundedContinuousFunction

namespace SpinGlasses

namespace PairPotentialTwo

variable {u w w₁ w₂ w₁₁ w₁₂ w₂₂ : ℝ → ℝ → ℝ} {D : ℝ}

/-- **The derivative `w` is `D`-Lipschitz in its second argument**: `t ↦ w(x, t)` has the
derivative `w₂(x, t)`, bounded by `D`.  This is the bound on the mixed derivative used in
Theorem 5.5.4 for the continuity of `q ↦ γ_q'`. -/
theorem lipschitzWith_snd_w (hu : PairPotentialTwo u w w₁ w₂ w₁₁ w₁₂ w₂₂ D) (x : ℝ) :
    LipschitzWith D.toNNReal (fun t => w x t) := by
  have hd : ∀ t, HasDerivAt (fun t => w x t) (w₂ x t) t := fun t => by
    have h := (hu.hasFDerivAt_w x t).comp_hasDerivAt t
      ((hasDerivAt_const t x).prodMk (hasDerivAt_id t))
    have h' : HasDerivAt (uncurry w ∘ fun t => (x, t)) (w₂ x t) t := by simpa using h
    exact h'
  refine lipschitzWith_of_nnNorm_deriv_le (fun t => (hd t).differentiableAt) fun t => ?_
  rw [(hd t).deriv, ← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs]
  exact (hu.abs_w₂_le x t).trans (Real.le_coe_toNNReal D)

/-- **Existence in Theorem 5.5.4 (5.81), (5.82).**  For a two-body potential with bounded second
derivatives, `0 ≤ α` and `4 e⁴ α D ≤ 1` there are `q ∈ [0, 1]` and a bounded continuous
`γ` with `‖γ‖ ≤ 1` such that `γ` is the fixed point (5.46) of the operator `U_q` for
`θ_q = √q z + √(1-q) ξ` (standard Gaussians), `r = α r*` with `r* = E (⟨γ'(θ)⟩_z)²` (5.67), and
`q = E th²(z √r)`.  The family `q ↦ γ_q` of Lemma 5.4.2 is continuous in the sup norm, so are
`γ_q'` (5.68) and `r(q)`, and `q ↦ E th²(z √(r(q)))` is a continuous self-map of `[0, 1]`. -/
theorem exists_fixedPoint_overlap_equation {α : ℝ} (hu : PairPotentialTwo u w w₁ w₂ w₁₁ w₁₂ w₂₂ D)
    (hα : 0 ≤ α) (hαD : 4 * Real.exp 4 * α * D ≤ 1) :
    ∃ q ∈ Icc (0 : ℝ) 1, ∃ γ : ℝ →ᵇ ℝ, ∃ r : ℝ, ‖γ‖ ≤ 1 ∧
      (∀ x, γ x = tiltedFieldOperator (gaussianReal 0 1) (gaussianReal 0 1)
        (fun p : ℝ × ℝ => √q * p.1 + √(1 - q) * p.2) α u γ x) ∧
      r = α * ∫ z, (∫ ξ, deriv γ (√q * z + √(1 - q) * ξ)
        ∂(gaussianReal 0 1).tilted fun ξ => γ (√q * z + √(1 - q) * ξ)) ^ 2 ∂gaussianReal 0 1 ∧
      q = ∫ z, Real.tanh (z * √r) ^ 2 ∂gaussianReal 0 1 := by
  have hm : ∀ q : ℝ, Measurable fun p : ℝ × ℝ => √q * p.1 + √(1 - q) * p.2 := fun q => by
    fun_prop
  have hP := hu.toPairPotential
  obtain ⟨γ, hγ1, hγ, hγc⟩ := hP.exists_continuousOn_gaussian_fixedPoint hα hαD
  -- the derivative `γ_q'` as a bounded continuous function
  have hWc : ∀ t, Continuous fun x => w x t := fun t =>
    continuous_iff_continuousAt.2 fun x => (hu.hasDerivAt_partial x t).continuousAt
  have hcont : ∀ q, Continuous (tiltedFieldOperator (gaussianReal 0 1) (gaussianReal 0 1)
      (fun p : ℝ × ℝ => √q * p.1 + √(1 - q) * p.2) α (fun t x => w x t) (γ q)) := fun q =>
    continuous_tiltedFieldOperator (hm q) (fun t x => hu.abs_partial_le x t)
      hu.measurable_partial_snd hWc (γ q).continuous.measurable
  let γ' : ℝ → ℝ →ᵇ ℝ := fun q => BoundedContinuousFunction.ofNormedAddCommGroup _ (hcont q)
    (α * D) fun x => by
      rw [Real.norm_eq_abs]
      exact abs_tiltedFieldOperator_le hα (fun t x => hu.abs_partial_le x t) _ x
  have hγ'q : ∀ q x, γ' q x = tiltedFieldOperator (gaussianReal 0 1) (gaussianReal 0 1)
      (fun p : ℝ × ℝ => √q * p.1 + √(1 - q) * p.2) α (fun t x => w x t) (γ q) x :=
    fun q x => rfl
  -- `γ_q' = deriv γ_q`
  have hderiv : ∀ q x, deriv (γ q) x = γ' q x := fun q x =>
    (hasDerivAt_of_tiltedFieldOperator_fixedPoint_pairPotential
      (μ := gaussianReal 0 1) (ν := gaussianReal 0 1) hP (hm q)
      (hγ q) x).deriv
  have hrc : ContinuousOn (fun q => α * ∫ z, (∫ ξ, deriv (γ q) (√q * z + √(1 - q) * ξ)
      ∂(gaussianReal 0 1).tilted fun ξ => γ q (√q * z + √(1 - q) * ξ)) ^ 2 ∂gaussianReal 0 1)
      (Icc 0 1) := by
    simp_rw [hderiv]
    exact continuousOn_mul_integral_sq_integral_tilted_gaussian (L := D.toNNReal)
      (L' := D.toNNReal) (D' := D) (W := fun t x => w x t) hu.abs_le hP.lipschitzWith_fst hα hαD
      (fun t x => hu.abs_partial_le x t) hu.lipschitzWith_snd_w (fun q _ => hγ1 q)
      (fun q _ => hγ q) (fun q _ => hγ'q q)
  obtain ⟨q, hq, hqfix⟩ := exists_q_eq_integral_tanh_sq_sqrt_of_continuousOn (gaussianReal 0 1) hrc
  exact ⟨q, hq, γ q, _, hγ1 q, hγ q, rfl, hqfix⟩

end PairPotentialTwo

end SpinGlasses
