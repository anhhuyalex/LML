/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Analysis.Convex.QuasiconvexDeriv
import LeanMachineLearning.ForMathlib.Analysis.Convex.TangentGap
import LeanMachineLearning.ForMathlib.Order.StrictSaddle
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Tail.LogTailOverlapDerivative
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Smoothing.GaussianAffineDerivative
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Tail.MillsRatio
public import Mathlib.Analysis.Convex.Quasiconvex

/-!
# The Shcherbina--Tirozzi model: uniqueness of the replica-symmetric solution

For the hard constraint `exp u = 1_{[τ, ∞)}` with `τ ≥ 0`, the replica-symmetric functional
`F (q, ρ)` (Talagrand, *Spin Glasses*, Vol. I, Eq. (3.121)) has at most one critical point with
`0 < q < ρ` (the uniqueness part of Theorem 3.3.1).

In the variables `x = q / (ρ - q)` and `ρ` the functional becomes `G (x, ρ) = F (x ρ / (1 + x), ρ)`
(Eq. (3.149)). The proof shows that `x ↦ G (x, ρ)` has at most one critical point, which is a
strict minimum, and that `ρ ↦ G (x, ρ)` has at most one, which is a strict maximum.

Throughout, `mills v = p v / ℙ (ξ ≥ v)` is the inverse Mills ratio.

## Main declarations

* `SpinGlasses.shcherbinaTirozziHardFunctional`: the functional `F`.
* `SpinGlasses.hasDerivAt_shcherbinaTirozziHardFunctional_overlap` and
  `SpinGlasses.hasDerivAt_shcherbinaTirozziHardFunctional_self_fixed`: the two partial derivatives.
* `SpinGlasses.hasDerivAt_shcherbinaTirozziHardFunctional_ratio` and
  `SpinGlasses.hasDerivAt_shcherbinaTirozziHardFunctional_self`: Lemma 3.3.13.
* `SpinGlasses.strictMonoOn_shcherbinaTirozziHardFunctional_ratio_deriv` and
  `SpinGlasses.strictAntiOn_shcherbinaTirozziHardFunctional_self_deriv`: Proposition 3.3.11.
* `SpinGlasses.deriv_deriv_shcherbinaTirozziHardFunctional_self_neg` and
  `SpinGlasses.deriv_mul_deriv_shcherbinaTirozziHardFunctional_ratio_pos`: the signs in (3.150).
* `SpinGlasses.shcherbinaTirozziHardFunctional_ratio_lt_of_hasDerivAt_zero` and
  `SpinGlasses.shcherbinaTirozziHardFunctional_self_lt_of_hasDerivAt_zero`: Corollary 3.3.12(a)
  and the radius maximum.
* `SpinGlasses.shcherbinaTirozziHardFunctional_lt_of_hasDerivAt_q_zero` and
  `SpinGlasses.eq_of_hasDerivAt_shcherbinaTirozziHardFunctional_q_zero`: Corollary 3.3.12(b).
* `SpinGlasses.eq_of_hasDerivAt_shcherbinaTirozziHardFunctional_zero`: Theorem 3.3.1, uniqueness.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology

namespace SpinGlasses

/-- **The replica-symmetric functional of the hard constraint** (Talagrand, Eq. (3.121)):
`α 𝔼 log ℙ_ξ (z √q + ξ √(ρ - q) ≥ τ) + q / (2 (ρ - q)) + log (ρ - q) / 2 - κ ρ
  + h² (ρ - q) / 2`. -/
noncomputable def shcherbinaTirozziHardFunctional (α κ h τ q ρ : ℝ) : ℝ :=
  α * ∫ z, Real.log ((gaussianReal 0 1).real
      (Ici ((τ - Real.sqrt q * z) / Real.sqrt (ρ - q)))) ∂(gaussianReal 0 1) +
    q / (2 * (ρ - q)) + Real.log (ρ - q) / 2 - κ * ρ + h ^ 2 * (ρ - q) / 2

/-- The defining formula of `shcherbinaTirozziHardFunctional`, for rewriting. -/
theorem shcherbinaTirozziHardFunctional_def (α κ h τ q ρ : ℝ) :
    shcherbinaTirozziHardFunctional α κ h τ q ρ =
      α * ∫ z, Real.log ((gaussianReal 0 1).real
        (Ici ((τ - Real.sqrt q * z) / Real.sqrt (ρ - q)))) ∂(gaussianReal 0 1) +
      q / (2 * (ρ - q)) + Real.log (ρ - q) / 2 - κ * ρ + h ^ 2 * (ρ - q) / 2 := rfl

/-- The hard functional is jointly continuous in all six arguments where `q < ρ`. -/
theorem _root_.ContinuousOn.shcherbinaTirozziHardFunctional {X : Type*} [TopologicalSpace X]
    {s : Set X} {α κ h τ q ρ : X → ℝ} (hα : ContinuousOn α s) (hκ : ContinuousOn κ s)
    (hh : ContinuousOn h s) (hτ : ContinuousOn τ s) (hq : ContinuousOn q s)
    (hρ : ContinuousOn ρ s) (hqρ : ∀ x ∈ s, q x < ρ x) :
    ContinuousOn (fun x => SpinGlasses.shcherbinaTirozziHardFunctional (α x) (κ x) (h x) (τ x)
      (q x) (ρ x)) s := by
  have hΔ : ContinuousOn (fun x => ρ x - q x) s := hρ.sub hq
  have h0 (x : X) (hx : x ∈ s) : ρ x - q x ≠ 0 := (sub_pos.2 (hqρ x hx)).ne'
  simp only [SpinGlasses.shcherbinaTirozziHardFunctional]
  exact ((((hα.mul (hτ.integral_log_gaussianTail_overlap hq hρ hqρ)).add
    (hq.div (continuousOn_const.mul hΔ) fun x hx => mul_ne_zero two_ne_zero (h0 x hx))).add
      ((hΔ.log h0).div_const 2)).sub (hκ.mul hρ)).add (((hh.pow 2).mul hΔ).div_const 2)

private theorem sub_ratio_eq {x ρ : ℝ} (hx : 1 + x ≠ 0) :
    ρ - x * ρ / (1 + x) = ρ / (1 + x) := by
  field_simp
  ring

/-- The argument of the Gaussian tail in the variables `x = q / (ρ - q)` and `ρ`. -/
private theorem tail_arg_ratio_eq (τ : ℝ) {x ρ : ℝ} (hx : 0 ≤ x) (hρ : 0 < ρ) (z : ℝ) :
    (τ - Real.sqrt (x * ρ / (1 + x)) * z) / Real.sqrt (ρ / (1 + x)) =
      τ * Real.sqrt (1 + x) / Real.sqrt ρ + -Real.sqrt x * z := by
  have h1x : 0 < 1 + x := by linarith
  rw [Real.sqrt_div' _ h1x.le, Real.sqrt_div' _ h1x.le, Real.sqrt_mul hx]
  have := (Real.sqrt_pos.2 h1x).ne'
  have := (Real.sqrt_pos.2 hρ).ne'
  field_simp
  ring

/-- Eq. (3.149): the functional in the variables `x = q / (ρ - q)` and `ρ`. -/
theorem shcherbinaTirozziHardFunctional_ratio_eq (α κ h τ : ℝ) {x ρ : ℝ} (hx : 0 ≤ x)
    (hρ : 0 < ρ) :
    shcherbinaTirozziHardFunctional α κ h τ (x * ρ / (1 + x)) ρ =
      α * ∫ z, Real.log ((gaussianReal 0 1).real
          (Ici (τ * Real.sqrt (1 + x) / Real.sqrt ρ + -Real.sqrt x * z))) ∂(gaussianReal 0 1) +
        x / 2 + (Real.log ρ - Real.log (1 + x)) / 2 - κ * ρ + h ^ 2 * ρ / (2 * (1 + x)) := by
  have h1x : 0 < 1 + x := by linarith
  simp only [shcherbinaTirozziHardFunctional_def, tail_arg_ratio_eq τ hx hρ, sub_ratio_eq h1x.ne']
  rw [Real.log_div hρ.ne' h1x.ne']
  field_simp

private theorem eventually_hasDerivAt_const_div_sqrt (a : ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    (∀ᶠ r in 𝓝 ρ, HasDerivAt (fun s => a / Real.sqrt s)
      (-(a / (2 * r * Real.sqrt r))) r) ∧
      ContinuousAt (fun r => -(a / (2 * r * Real.sqrt r))) ρ := by
  constructor
  · filter_upwards [eventually_gt_nhds hρ] with r hr
    have hsr := (Real.sqrt_pos.2 hr).ne'
    refine ((hasDerivAt_const r a).div (Real.hasDerivAt_sqrt hr.ne') hsr).congr_deriv ?_
    rw [Real.sq_sqrt hr.le]
    field_simp
    ring
  · refine (continuousAt_const.div (by fun_prop) ?_).neg
    exact mul_ne_zero (mul_ne_zero two_ne_zero hρ.ne') (Real.sqrt_pos.2 hρ).ne'

/-- **Lemma 3.3.13, Eq. (3.151):** the derivative in `ρ` of
`G (x, ρ) = F (x ρ / (1 + x), ρ)`. -/
theorem hasDerivAt_shcherbinaTirozziHardFunctional_self (α κ h τ : ℝ) {x ρ : ℝ} (hx : 0 ≤ x)
    (hρ : 0 < ρ) :
    HasDerivAt (fun r => shcherbinaTirozziHardFunctional α κ h τ (x * r / (1 + x)) r)
      ((α * τ * Real.sqrt (1 + x) / (ρ * Real.sqrt ρ) *
          (∫ z, mills (τ * Real.sqrt (1 + x) / Real.sqrt ρ + -Real.sqrt x * z)
            ∂(gaussianReal 0 1)) + ρ⁻¹ - 2 * κ + h ^ 2 / (1 + x)) / 2) ρ := by
  set a : ℝ := τ * Real.sqrt (1 + x) with ha
  set m : ℝ → ℝ := fun r => a / Real.sqrt r with hm
  set m' : ℝ → ℝ := fun r => -(a / (2 * r * Real.sqrt r)) with hm'
  obtain ⟨hmd, hmc⟩ := eventually_hasDerivAt_const_div_sqrt a hρ
  have hE := hasDerivAt_integral_log_gaussianTail (m := m) (σ := fun _ => -Real.sqrt x)
    (m' := m') (σ' := fun _ => 0) (t := ρ)
    hmd
    (Eventually.of_forall fun r => hasDerivAt_const r _) hmc continuousAt_const
  have hrest : HasDerivAt (fun r => x / 2 + (Real.log r - Real.log (1 + x)) / 2 - κ * r +
      h ^ 2 * r / (2 * (1 + x))) (ρ⁻¹ / 2 - κ + h ^ 2 / (2 * (1 + x))) ρ := by
    have h1 := ((((Real.hasDerivAt_log hρ.ne').sub_const (Real.log (1 + x))).div_const 2
      ).const_add (x / 2)).sub ((hasDerivAt_id ρ).const_mul κ)
    have h2 := ((hasDerivAt_id ρ).const_mul (h ^ 2)).div_const (2 * (1 + x))
    refine (h1.add h2).congr_deriv ?_
    ring
  have hsum := (hE.const_mul α).add hrest
  have heq : (fun r => shcherbinaTirozziHardFunctional α κ h τ (x * r / (1 + x)) r) =ᶠ[𝓝 ρ]
      fun r => α * (∫ z, Real.log ((gaussianReal 0 1).real (Ici (m r + -Real.sqrt x * z)))
          ∂(gaussianReal 0 1)) +
        (x / 2 + (Real.log r - Real.log (1 + x)) / 2 - κ * r + h ^ 2 * r / (2 * (1 + x))) := by
    filter_upwards [eventually_gt_nhds hρ] with r hr
    rw [shcherbinaTirozziHardFunctional_ratio_eq α κ h τ hx hr]
    simp only [hm, ha]
    ring
  refine (hsum.congr_of_eventuallyEq heq).congr_deriv ?_
  have hint : ∫ z, -(mills (m ρ + -Real.sqrt x * z)) * (m' ρ + 0 * z) ∂(gaussianReal 0 1) =
      a / (2 * ρ * Real.sqrt ρ) *
        ∫ z, mills (m ρ + -Real.sqrt x * z) ∂(gaussianReal 0 1) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    simp only [hm']
    ring
  rw [hint, show h ^ 2 / (1 + x) = 2 * (h ^ 2 / (2 * (1 + x))) by field_simp]
  simp only [hm, ha]
  ring

/-- The mean `τ √(1 + y) / √ρ` and slope `-√y` of the Gaussian-tail argument in the variable `y`
are differentiable near `x > 0`, with derivatives continuous at `x`. -/
private theorem hasDerivAt_ratio_tail_args (τ : ℝ) {x ρ : ℝ} (hx : 0 < x) (hρ : 0 < ρ) :
    (∀ᶠ y in 𝓝 x, HasDerivAt (fun y => τ * Real.sqrt (1 + y) / Real.sqrt ρ)
        (τ / (2 * Real.sqrt (1 + y) * Real.sqrt ρ)) y) ∧
      (∀ᶠ y in 𝓝 x, HasDerivAt (fun y => -Real.sqrt y) (-(1 / (2 * Real.sqrt y))) y) ∧
      ContinuousAt (fun y => τ / (2 * Real.sqrt (1 + y) * Real.sqrt ρ)) x ∧
      ContinuousAt (fun y => -(1 / (2 * Real.sqrt y))) x := by
  have h1x : 0 < 1 + x := by linarith
  have hsx := (Real.sqrt_pos.2 hx).ne'
  refine ⟨(eventually_gt_nhds hx).mono fun y hy => ?_,
    (eventually_gt_nhds hx).mono fun y hy => (Real.hasDerivAt_sqrt hy.ne').neg,
    continuousAt_const.div (by fun_prop)
      (mul_ne_zero (mul_ne_zero two_ne_zero (Real.sqrt_pos.2 h1x).ne') (Real.sqrt_pos.2 hρ).ne'),
    (continuousAt_const.div (by fun_prop : ContinuousAt (fun y : ℝ => 2 * Real.sqrt y) x)
      (mul_ne_zero two_ne_zero hsx)).neg⟩
  have h1y : (1 : ℝ) + y ≠ 0 := by linarith
  have h1 : HasDerivAt (fun y => Real.sqrt (1 + y)) (1 / (2 * Real.sqrt (1 + y))) y := by
    simpa using ((hasDerivAt_id y).const_add 1).sqrt h1y
  exact ((h1.const_mul τ).div_const (Real.sqrt ρ)).congr_deriv (by ring)

/-- **The partial derivative in `q` of the hard replica-symmetric functional** for `0 < q < ρ`:
it is the left side minus the right side of the fixed-point equation for the overlap. -/
theorem hasDerivAt_shcherbinaTirozziHardFunctional_overlap (α κ h τ : ℝ) {q ρ : ℝ} (hq : 0 < q)
    (hqρ : q < ρ) :
    HasDerivAt (fun r => shcherbinaTirozziHardFunctional α κ h τ r ρ)
      ((q / (ρ - q) ^ 2 - α * (∫ z, mills (τ / Real.sqrt (ρ - q) +
          -Real.sqrt q / Real.sqrt (ρ - q) * z) ^ 2 ∂(gaussianReal 0 1)) / (ρ - q) -
        h ^ 2) / 2) q := by
  have hs := sub_pos.2 hqρ
  have h0 : HasDerivAt (fun r => ρ - r) (-1) q := (hasDerivAt_id q).const_sub ρ
  have h1 := (hasDerivAt_id q).div (h0.const_mul 2) (by positivity)
  have h2 := (h0.log hs.ne').div_const 2
  have h3 := (h0.const_mul (h ^ 2)).div_const 2
  refine ((((((hasDerivAt_integral_log_gaussianTail_overlap τ hq hqρ).const_mul α).add h1).add
    h2).sub_const (κ * ρ)).add h3).congr_deriv ?_
  have e (z : ℝ) : τ / Real.sqrt (ρ - q) + -Real.sqrt q / Real.sqrt (ρ - q) * z =
      (τ - Real.sqrt q * z) / Real.sqrt (ρ - q) := by ring
  simp only [e, id_eq]
  field_simp
  ring

/-- **The partial derivative in `ρ` of `F (q, ρ)` at fixed `q < ρ`:**
`2 ∂F/∂ρ = α 𝔼[v mills(v)] / (ρ - q) - q / (ρ - q)² + (ρ - q)⁻¹ - 2 κ + h²`,
where `v(z) = (τ - √q z) / √(ρ - q)`. -/
theorem hasDerivAt_shcherbinaTirozziHardFunctional_self_fixed (α κ h τ : ℝ) {q ρ : ℝ}
    (hqρ : q < ρ) :
    HasDerivAt (fun ρ' => shcherbinaTirozziHardFunctional α κ h τ q ρ')
      ((α * (∫ z, ((τ - Real.sqrt q * z) / Real.sqrt (ρ - q)) *
            mills ((τ - Real.sqrt q * z) / Real.sqrt (ρ - q)) ∂(gaussianReal 0 1)) / (ρ - q) -
          q / (ρ - q) ^ 2 + (ρ - q)⁻¹ - 2 * κ + h ^ 2) / 2) ρ := by
  have hs := sub_pos.2 hqρ
  have h0 : HasDerivAt (fun r => r - q) 1 ρ := (hasDerivAt_id ρ).sub_const q
  have h1 := (hasDerivAt_const ρ q).div (h0.const_mul 2) (by positivity)
  have h2 := (h0.log hs.ne').div_const 2
  have h3 := (h0.const_mul (h ^ 2)).div_const 2
  refine ((((((hasDerivAt_integral_log_gaussianTail_radius τ hqρ).const_mul α).add h1).add
    h2).sub ((hasDerivAt_id ρ).const_mul κ)).add h3).congr_deriv ?_
  field_simp
  ring

/-- **Lemma 3.3.13, Eq. (3.152):** the derivative in `x` of `G (x, ρ) = F (x ρ / (1 + x), ρ)`
satisfies `2 (1 + x) / x · ∂G/∂x = 1 - α 𝔼 A² / x - h² ρ / (x (1 + x))`. -/
theorem hasDerivAt_shcherbinaTirozziHardFunctional_ratio (α κ h τ : ℝ) {x ρ : ℝ} (hx : 0 < x)
    (hρ : 0 < ρ) :
    HasDerivAt (fun y => shcherbinaTirozziHardFunctional α κ h τ (y * ρ / (1 + y)) ρ)
      (x / (2 * (1 + x)) *
        (1 - α * (∫ z, mills (τ * Real.sqrt (1 + x) / Real.sqrt ρ + -Real.sqrt x * z) ^ 2
          ∂(gaussianReal 0 1)) / x - h ^ 2 * ρ / (x * (1 + x)))) x := by
  have h1x : 0 < 1 + x := by linarith
  have hs := sub_ratio_eq (ρ := ρ) h1x.ne'
  have hq : HasDerivAt (fun y => y * ρ / (1 + y)) (ρ / (1 + x) ^ 2) x := by
    refine (((hasDerivAt_id x).mul_const ρ).div ((hasDerivAt_id x).const_add 1)
      h1x.ne').congr_deriv ?_
    simp only [id_eq]
    ring
  have hqρ : x * ρ / (1 + x) < ρ := sub_pos.1 (hs ▸ div_pos hρ h1x)
  refine ((hasDerivAt_shcherbinaTirozziHardFunctional_overlap α κ h τ (by positivity) hqρ).comp x
    hq).congr_deriv ?_
  have e (z : ℝ) : τ / Real.sqrt (ρ / (1 + x)) +
      -Real.sqrt (x * ρ / (1 + x)) / Real.sqrt (ρ / (1 + x)) * z =
        τ * Real.sqrt (1 + x) / Real.sqrt ρ + -Real.sqrt x * z :=
    Eq.trans (by ring) (tail_arg_ratio_eq τ hx.le hρ z)
  simp only [e, hs]
  field_simp

/-- A function whose derivative is negative before `a` and positive after `a` increases strictly
away from `a` on `(0, ∞)`: `f y < f x` when `y` lies between `a` and `x ≠ y`. -/
private theorem lt_of_hasDerivAt_neg_of_pos {f f' : ℝ → ℝ} {a x y : ℝ} (ha : 0 < a) (hx : 0 < x)
    (hy : a ≤ y ∧ y < x ∨ x < y ∧ y ≤ a) (hf : ∀ y, 0 < y → HasDerivAt f (f' y) y)
    (hneg : ∀ y, 0 < y → y < a → f' y < 0) (hpos : ∀ y, a < y → 0 < f' y) : f y < f x := by
  rcases hy with ⟨hay, hyx⟩ | ⟨hxy, hya⟩
  · have hy0 : 0 < y := ha.trans_le hay
    refine strictMonoOn_of_hasDerivWithinAt_pos (f' := f') (convex_Icc y x)
      (fun w hw => (hf w (hy0.trans_le hw.1)).continuousAt.continuousWithinAt)
      (fun w hw => ?_) (fun w hw => ?_) (left_mem_Icc.2 hyx.le) (right_mem_Icc.2 hyx.le) hyx
    · rw [interior_Icc] at hw
      exact (hf w (hy0.trans hw.1)).hasDerivWithinAt
    · rw [interior_Icc] at hw
      exact hpos w (hay.trans_lt hw.1)
  · refine strictAntiOn_of_hasDerivWithinAt_neg (f' := f') (convex_Icc x y)
      (fun w hw => (hf w (hx.trans_le hw.1)).continuousAt.continuousWithinAt)
      (fun w hw => ?_) (fun w hw => ?_) (left_mem_Icc.2 hxy.le) (right_mem_Icc.2 hxy.le) hxy
    · rw [interior_Icc] at hw
      exact (hf w (hx.trans hw.1)).hasDerivWithinAt
    · rw [interior_Icc] at hw
      exact hneg w (hx.trans hw.1) (hw.2.trans_le hya)

private theorem ratio_deriv_pos {α h ρ x M M' : ℝ} (hα : 0 ≤ α) (hρ : 0 < ρ)
    (hαh : α ≠ 0 ∨ h ≠ 0) (hx : 0 < x) (hM : x * M' < M) :
    0 < -((α * M' * x - α * M * 1) / x ^ 2) -
      (0 * (x * (1 + x)) - h ^ 2 * ρ * (1 * (1 + x) + x * 1)) / (x * (1 + x)) ^ 2 := by
  have e : -((α * M' * x - α * M * 1) / x ^ 2) -
      (0 * (x * (1 + x)) - h ^ 2 * ρ * (1 * (1 + x) + x * 1)) / (x * (1 + x)) ^ 2 =
      α * ((M - x * M') / x ^ 2) + h ^ 2 * (ρ * (1 + 2 * x) / (x * (1 + x)) ^ 2) := by ring
  have h1 : 0 < (M - x * M') / x ^ 2 := div_pos (sub_pos.2 hM) (by positivity)
  have h2 : 0 < ρ * (1 + 2 * x) / (x * (1 + x)) ^ 2 := by positivity
  rw [e]
  rcases hαh with h0 | h0
  · exact add_pos_of_pos_of_nonneg (mul_pos (hα.lt_of_ne' h0) h1) (by positivity)
  · exact add_pos_of_nonneg_of_pos (mul_nonneg hα h1.le) (by positivity)

/-- For a shift `e ≥ 0` the average of `A v A' v (v - e)` at `v = m + σ z` is less than the average
of `A v²`, where `A` is the inverse Mills ratio and `A' = A² - v A`. -/
private theorem integral_mills_mul_deriv_mul_sub_lt {m σ e : ℝ} (he : 0 ≤ e)
    (hi : Integrable (fun z => mills (m + σ * z) * (mills (m + σ * z) ^ 2 -
      (m + σ * z) * mills (m + σ * z)) * (m + σ * z - e)) (gaussianReal 0 1)) :
    ∫ z, mills (m + σ * z) * (mills (m + σ * z) ^ 2 - (m + σ * z) * mills (m + σ * z)) *
      (m + σ * z - e) ∂(gaussianReal 0 1) < ∫ z, mills (m + σ * z) ^ 2 ∂(gaussianReal 0 1) := by
  have hpos (v : ℝ) :
      0 < mills v ^ 2 - mills v * (mills v ^ 2 - v * mills v) * (v - e) := by
    have h0 : 0 < mills v := div_pos (gaussianPDFReal_pos _ _ _ one_ne_zero)
      (measureReal_gaussianReal_Ici_pos v)
    have h1 : v * mills v < 1 + v ^ 2 := by
      rw [← mul_div_assoc, div_lt_iff₀ (measureReal_gaussianReal_Ici_pos v)]
      exact mul_gaussianPDFReal_lt_one_add_sq_mul v
    have h2 := (hasDerivAt_gaussianPDFReal_div_measureReal_Ici v _ fun _ => rfl).2
    linarith only [mul_pos (pow_pos h0 2) (sub_pos.2 h1), mul_nonneg he (mul_nonneg h0.le h2)]
  have hM := (integrable_gaussianPDFReal_div_measureReal_Ici_comp m σ).2.2
  rw [← sub_pos, ← integral_sub hM hi, integral_pos_iff_support_of_nonneg
    (fun z => (hpos (m + σ * z)).le) (hM.sub hi)]
  exact measure_pos_of_superset (s := univ) (fun z _ => (hpos (m + σ * z)).ne') (by simp)

private theorem exists_pos_hasDerivAt_shcherbinaTirozziHardFunctional_ratio_deriv
    {α h τ ρ x : ℝ} (hα : 0 ≤ α) (hτ : 0 ≤ τ) (hρ : 0 < ρ)
    (hαh : α ≠ 0 ∨ h ≠ 0) (hx : 0 < x) :
    ∃ D, 0 < D ∧ HasDerivAt (fun x => 1 - α *
      (∫ z, mills (τ * Real.sqrt (1 + x) / Real.sqrt ρ + -Real.sqrt x * z) ^ 2
        ∂(gaussianReal 0 1)) / x - h ^ 2 * ρ / (x * (1 + x))) D x := by
  have h1x : 0 < 1 + x := by linarith
  obtain ⟨hmd, hσd, hmc, hσc⟩ := hasDerivAt_ratio_tail_args τ hx hρ
  obtain ⟨hi, hM⟩ := hasDerivAt_integral_sq_gaussianPDFReal_div_measureReal_Ici_comp hmd hσd hmc hσc
  set m := τ * Real.sqrt (1 + x) / Real.sqrt ρ
  set e := τ / (Real.sqrt (1 + x) * Real.sqrt ρ)
  -- the key positivity: `x M' < M`
  have hlin (z : ℝ) : x * (2 * mills (m + -Real.sqrt x * z) * (mills (m + -Real.sqrt x * z) ^ 2 -
      (m + -Real.sqrt x * z) * mills (m + -Real.sqrt x * z)) *
        (τ / (2 * Real.sqrt (1 + x) * Real.sqrt ρ) + -(1 / (2 * Real.sqrt x)) * z)) =
      mills (m + -Real.sqrt x * z) * (mills (m + -Real.sqrt x * z) ^ 2 -
        (m + -Real.sqrt x * z) * mills (m + -Real.sqrt x * z)) * (m + -Real.sqrt x * z - e) := by
    have hv : x * (2 * (τ / (2 * Real.sqrt (1 + x) * Real.sqrt ρ) +
        -(1 / (2 * Real.sqrt x)) * z)) = m + -Real.sqrt x * z - e := by
      have h1 := Real.sq_sqrt h1x.le
      have h2 := Real.sq_sqrt hx.le
      have := (Real.sqrt_pos.2 hx).ne'
      have := (Real.sqrt_pos.2 h1x).ne'
      have := (Real.sqrt_pos.2 hρ).ne'
      simp only [m, e]
      field_simp
      linear_combination (-τ * Real.sqrt x) * h1 + (z * Real.sqrt ρ * Real.sqrt (1 + x)) * h2
    rw [← hv]
    ring
  have hi' := hi.const_mul x
  simp only [hlin] at hi'
  have hkey := integral_mills_mul_deriv_mul_sub_lt (div_nonneg hτ (by positivity)) hi'
  rw [← integral_congr_ae (ae_of_all _ hlin), integral_const_mul] at hkey
  have h0 : HasDerivAt (fun y : ℝ => 1 + y) 1 x := (hasDerivAt_id x).const_add 1
  refine ⟨_, ?_, (((hM.const_mul α).div (hasDerivAt_id x) hx.ne').const_sub 1).sub
    ((hasDerivAt_const x (h ^ 2 * ρ)).div ((hasDerivAt_id x).mul h0) (mul_pos hx h1x).ne')⟩
  exact ratio_deriv_pos hα hρ hαh hx hkey

/-- **Proposition 3.3.11, second part:** `x ↦ 1 - α 𝔼 A² / x - h² ρ / (x (1 + x))` is strictly
increasing on `(0, ∞)` unless `α = h = 0`. -/
theorem strictMonoOn_shcherbinaTirozziHardFunctional_ratio_deriv {α h τ ρ : ℝ} (hα : 0 ≤ α)
    (hτ : 0 ≤ τ) (hρ : 0 < ρ) (hαh : α ≠ 0 ∨ h ≠ 0) :
    StrictMonoOn (fun x => 1 - α * (∫ z, mills (τ * Real.sqrt (1 + x) / Real.sqrt ρ +
        -Real.sqrt x * z) ^ 2 ∂(gaussianReal 0 1)) / x - h ^ 2 * ρ / (x * (1 + x))) (Ioi 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioi 0) (fun x hx => ?_) fun x hx => ?_
  · obtain ⟨D, -, hD⟩ :=
      exists_pos_hasDerivAt_shcherbinaTirozziHardFunctional_ratio_deriv hα hτ hρ hαh hx
    exact hD.continuousAt.continuousWithinAt
  · rw [interior_Ioi] at hx
    obtain ⟨D, hD0, hD⟩ :=
      exists_pos_hasDerivAt_shcherbinaTirozziHardFunctional_ratio_deriv hα hτ hρ hαh hx
    rwa [hD.deriv]

/-- **Proposition 3.3.11, overlap inequality (3.150).** The scaled overlap derivative is strictly
increasing at each positive `x` when the load or the field is nonzero. -/
theorem deriv_mul_deriv_shcherbinaTirozziHardFunctional_ratio_pos {α κ h τ x ρ : ℝ}
    (hα : 0 ≤ α) (hτ : 0 ≤ τ) (hρ : 0 < ρ) (hαh : α ≠ 0 ∨ h ≠ 0) (hx : 0 < x) :
    0 < deriv (fun y => (1 + y) / y * deriv
      (fun z => shcherbinaTirozziHardFunctional α κ h τ (z * ρ / (1 + z)) ρ) y) x := by
  let K (y : ℝ) := 1 - α * (∫ z, mills (τ * Real.sqrt (1 + y) / Real.sqrt ρ +
    -Real.sqrt y * z) ^ 2 ∂gaussianReal 0 1) / y - h ^ 2 * ρ / (y * (1 + y))
  obtain ⟨D, hD, hd⟩ := exists_pos_hasDerivAt_shcherbinaTirozziHardFunctional_ratio_deriv
    hα hτ hρ hαh hx
  have hk : HasDerivAt K D x := hd
  have he : (fun y => (1 + y) / y * deriv
      (fun z => shcherbinaTirozziHardFunctional α κ h τ (z * ρ / (1 + z)) ρ) y) =ᶠ[𝓝 x]
      fun y => K y / 2 := by
    filter_upwards [eventually_gt_nhds hx] with y hy
    rw [(hasDerivAt_shcherbinaTirozziHardFunctional_ratio α κ h τ hy hρ).deriv]
    have h1 : 1 + y ≠ 0 := by positivity
    have h2 : (1 + y) / y * (y / (2 * (1 + y))) = 1 / 2 := by field_simp
    rw [← mul_assoc, h2, one_div, inv_mul_eq_div]
  rw [((hk.div_const 2).congr_of_eventuallyEq he).deriv]
  positivity

private theorem antitoneOn_mul_integral_mills_div_mul_sqrt {α a b : ℝ}
    (hα : 0 ≤ α) (ha : 0 ≤ a) :
    AntitoneOn (fun r => α * a / (r * Real.sqrt r) *
      (∫ z, mills (a / Real.sqrt r + b * z) ∂gaussianReal 0 1)) (Ioi 0) := by
  intro r (hr : 0 < r) s (hs : 0 < s) hrs
  have hrs' : Real.sqrt r ≤ Real.sqrt s := Real.sqrt_le_sqrt hrs
  have hsr := Real.sqrt_pos.mpr hr
  have hI : ∫ z, mills (a / Real.sqrt s + b * z) ∂gaussianReal 0 1 ≤
      ∫ z, mills (a / Real.sqrt r + b * z) ∂gaussianReal 0 1 := by
    refine integral_mono (integrable_gaussianPDFReal_div_measureReal_Ici_comp _ _).1
      (integrable_gaussianPDFReal_div_measureReal_Ici_comp _ _).1 fun z =>
      monotone_gaussianPDFReal_div_measureReal_Ici (add_le_add ?_ le_rfl)
    exact div_le_div_of_nonneg_left ha hsr hrs'
  have hc : α * a / (s * Real.sqrt s) ≤ α * a / (r * Real.sqrt r) :=
    div_le_div_of_nonneg_left (mul_nonneg hα ha) (mul_pos hr hsr)
      (mul_le_mul hrs hrs' hsr.le hs.le)
  exact mul_le_mul hc hI (integral_nonneg fun _ => gaussianPDFReal_div_measureReal_Ici_nonneg _)
    (div_nonneg (mul_nonneg hα ha) (by positivity))

/-- **Proposition 3.3.11, radius inequality (3.150).** The second radius derivative of
`G (x, ρ) = F (x * ρ / (1 + x), ρ)` is strictly negative. -/
theorem deriv_deriv_shcherbinaTirozziHardFunctional_self_neg {α κ h τ x ρ : ℝ}
    (hα : 0 ≤ α) (hτ : 0 ≤ τ) (hx : 0 ≤ x) (hρ : 0 < ρ) :
    deriv (deriv (fun r => shcherbinaTirozziHardFunctional α κ h τ (x * r / (1 + x)) r)) ρ < 0 := by
  let a := τ * Real.sqrt (1 + x)
  let b := -Real.sqrt x
  let m (r : ℝ) := a / Real.sqrt r
  let m' (r : ℝ) := -(a / (2 * r * Real.sqrt r))
  let P (r : ℝ) := α * a / (r * Real.sqrt r) * ∫ z, mills (m r + b * z) ∂gaussianReal 0 1
  have ha : 0 ≤ a := mul_nonneg hτ (Real.sqrt_nonneg _)
  have hPanti : AntitoneOn P (Ioi 0) := antitoneOn_mul_integral_mills_div_mul_sqrt hα ha
  have hPnonpos : deriv P ρ ≤ 0 := by
    rw [← derivWithin_of_isOpen isOpen_Ioi hρ]
    exact hPanti.derivWithin_nonpos
  obtain ⟨hmd, hmc⟩ := eventually_hasDerivAt_const_div_sqrt a hρ
  obtain ⟨C, hC⟩ := exists_abs_deriv_gaussianPDFReal_div_measureReal_Ici_le
  have hi := hasDerivAt_integral_comp_add_mul_gaussianReal (m₀ := 0) (v₀ := 1)
    (f := fun v => mills v) (m := m) (m' := m') (σ := fun _ => b) (σ' := fun _ => 0)
    (C := C) (k := 2) (t := ρ)
    (fun v => (hasDerivAt_gaussianPDFReal_div_measureReal_Ici v _ fun _ => rfl).1) hC
    hmd
    (Eventually.of_forall fun r => hasDerivAt_const r b) hmc continuousAt_const
  have hlead := (hasDerivAt_const ρ (α * a)).div
    ((hasDerivAt_id ρ).mul (Real.hasDerivAt_sqrt hρ.ne'))
    (mul_ne_zero hρ.ne' (Real.sqrt_pos.2 hρ).ne')
  have hP : DifferentiableAt ℝ P ρ := (hlead.mul hi).differentiableAt
  have hd := ((((hP.hasDerivAt.add ((hasDerivAt_id ρ).inv hρ.ne')).sub_const (2 * κ)).add_const
    (h ^ 2 / (1 + x))).div_const 2)
  have heq : (deriv (fun r => shcherbinaTirozziHardFunctional α κ h τ (x * r / (1 + x)) r))
      =ᶠ[𝓝 ρ] fun r => (P r + r⁻¹ - 2 * κ + h ^ 2 / (1 + x)) / 2 :=
    (eventually_gt_nhds hρ).mono fun r hr => by
      rw [(hasDerivAt_shcherbinaTirozziHardFunctional_self α κ h τ hx hr).deriv]
      simp only [P, a, m, b, mul_assoc]
  have he := (hd.congr_of_eventuallyEq heq).deriv
  rw [he]
  have hp : (0 : ℝ) < ρ ^ 2 := by positivity
  have hneg : -(1 : ℝ) / ρ ^ 2 < 0 := div_neg_of_neg_of_pos (by norm_num) hp
  simpa only [id_eq, neg_div] using (show (deriv P ρ + -(1 : ℝ) / ρ ^ 2) / 2 < 0 by linarith)

/-- **Proposition 3.3.11, first part:** `ρ ↦ 2 ∂G/∂ρ` is strictly decreasing on `(0, ∞)`. -/
theorem strictAntiOn_shcherbinaTirozziHardFunctional_self_deriv {α τ x : ℝ} (κ h : ℝ)
    (hα : 0 ≤ α) (hτ : 0 ≤ τ) :
    StrictAntiOn (fun ρ => α * τ * Real.sqrt (1 + x) / (ρ * Real.sqrt ρ) *
        (∫ z, mills (τ * Real.sqrt (1 + x) / Real.sqrt ρ + -Real.sqrt x * z)
          ∂(gaussianReal 0 1)) + ρ⁻¹ - 2 * κ + h ^ 2 / (1 + x)) (Ioi 0) := by
  intro ρ hρ ρ' hρ' hlt
  have hmono := antitoneOn_mul_integral_mills_div_mul_sqrt hα
    (mul_nonneg hτ (Real.sqrt_nonneg (1 + x))) (b := -Real.sqrt x)
  have hp := hmono hρ hρ' hlt.le
  have hinv := inv_strictAnti₀ hρ hlt
  simp only [mul_assoc] at hp ⊢
  linarith

/-- **Proposition 3.3.11 (3.150), overlap part, for every load and field:** `x ↦ G (x, ρ)` is
quasiconvex on `(0, ∞)`. -/
theorem quasiconvexOn_shcherbinaTirozziHardFunctional_ratio {α τ ρ : ℝ} (κ h : ℝ) (hα : 0 ≤ α)
    (hτ : 0 ≤ τ) (hρ : 0 < ρ) :
    QuasiconvexOn ℝ (Ioi 0) fun x =>
      shcherbinaTirozziHardFunctional α κ h τ (x * ρ / (1 + x)) ρ := by
  refine MonotoneOn.quasiconvexOn_of_hasDerivAt_mul ?_ (convex_Ioi 0)
    (fun x (hx : 0 < x) => by positivity)
    fun x hx => hasDerivAt_shcherbinaTirozziHardFunctional_ratio α κ h τ hx hρ
  by_cases hαh : α ≠ 0 ∨ h ≠ 0
  · exact (strictMonoOn_shcherbinaTirozziHardFunctional_ratio_deriv hα hτ hρ hαh).monotoneOn
  · push Not at hαh
    simp only [hαh.1, hαh.2, zero_mul, zero_div, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, sub_zero]
    exact monotoneOn_const

/-- **Proposition 3.3.11 (3.150), radius part:** `ρ ↦ G (x, ρ)` is concave on `(0, ∞)`. -/
theorem concaveOn_shcherbinaTirozziHardFunctional_self {α τ x : ℝ} (κ h : ℝ) (hα : 0 ≤ α)
    (hτ : 0 ≤ τ) (hx : 0 ≤ x) :
    ConcaveOn ℝ (Ioi 0) fun ρ =>
      shcherbinaTirozziHardFunctional α κ h τ (x * ρ / (1 + x)) ρ := by
  refine AntitoneOn.concaveOn_of_hasDerivAt (convex_Ioi 0) isOpen_Ioi (fun ρ hρ =>
    hasDerivAt_shcherbinaTirozziHardFunctional_self α κ h τ hx hρ) fun ρ hρ ρ' hρ' hle => ?_
  exact div_le_div_of_nonneg_right ((strictAntiOn_shcherbinaTirozziHardFunctional_self_deriv κ h
    hα hτ).antitoneOn hρ hρ' hle) zero_le_two

/-- The derivative of `F (q, ·)` at `ρ`, expressed in `x = q / (ρ - q)`. -/
theorem hasDerivAt_shcherbinaTirozziHardFunctional_radius (α κ h τ : ℝ) {x ρ : ℝ} (hx : 0 ≤ x)
    (hρ : 0 < ρ) :
    HasDerivAt (fun r => shcherbinaTirozziHardFunctional α κ h τ (x * ρ / (1 + x)) r)
      ((α * (τ * Real.sqrt (1 + x) / Real.sqrt ρ *
            (∫ z, mills (τ * Real.sqrt (1 + x) / Real.sqrt ρ + -Real.sqrt x * z)
              ∂(gaussianReal 0 1)) +
          x * ∫ z, mills (τ * Real.sqrt (1 + x) / Real.sqrt ρ + -Real.sqrt x * z) ^ 2
              ∂(gaussianReal 0 1)) + (1 - x) * (1 + x)) / (2 * ρ) - κ + h ^ 2 / 2) ρ := by
  have h1x : 0 < 1 + x := by linarith
  have hs := sub_ratio_eq (ρ := ρ) h1x.ne'
  refine (hasDerivAt_shcherbinaTirozziHardFunctional_self_fixed α κ h τ
    (sub_pos.1 (hs ▸ div_pos hρ h1x))).congr_deriv ?_
  have hI := one_add_sq_mul_integral_mul_gaussianPDFReal_div_measureReal_Ici
    (τ * Real.sqrt (1 + x) / Real.sqrt ρ) (-Real.sqrt x)
  rw [neg_sq, Real.sq_sqrt hx] at hI
  simp only [hs, tail_arg_ratio_eq τ hx hρ]
  rw [← hI]
  field_simp
  ring

/-- **Corollary 3.3.12:** if `∂G/∂x (x, ρ) = 0`, then `x ↦ G (x, ρ)` increases strictly away from
`x` on `(0, ∞)`: `G (y, ρ) < G (z, ρ)` when `y` lies between `x` and `z ≠ y`. -/
theorem shcherbinaTirozziHardFunctional_ratio_lt_of_between {α τ x ρ y z : ℝ} (κ h : ℝ)
    (hα : 0 ≤ α) (hτ : 0 ≤ τ) (hx : 0 < x) (hρ : 0 < ρ) (hz : 0 < z)
    (hyz : x ≤ y ∧ y < z ∨ z < y ∧ y ≤ x)
    (hc : HasDerivAt (fun y => shcherbinaTirozziHardFunctional α κ h τ (y * ρ / (1 + y)) ρ)
      0 x) :
    shcherbinaTirozziHardFunctional α κ h τ (y * ρ / (1 + y)) ρ <
      shcherbinaTirozziHardFunctional α κ h τ (z * ρ / (1 + z)) ρ := by
  obtain ⟨K, hK⟩ : ∃ K : ℝ → ℝ, K = fun x => 1 - α * (∫ z, mills (τ * Real.sqrt (1 + x) /
      Real.sqrt ρ + -Real.sqrt x * z) ^ 2 ∂(gaussianReal 0 1)) / x -
      h ^ 2 * ρ / (x * (1 + x)) := ⟨_, rfl⟩
  have hd : ∀ y, 0 < y →
      HasDerivAt (fun y => shcherbinaTirozziHardFunctional α κ h τ (y * ρ / (1 + y)) ρ)
        (y / (2 * (1 + y)) * K y) y := fun y hy => by
    rw [hK]
    exact hasDerivAt_shcherbinaTirozziHardFunctional_ratio α κ h τ hy hρ
  have hKx : K x = 0 := by
    have h1 := (hd x hx).unique hc
    exact (mul_eq_zero.1 h1).resolve_left (div_pos hx (by linarith)).ne'
  have hαh : α ≠ 0 ∨ h ≠ 0 := by
    by_contra hcon
    push Not at hcon
    simp [hK, hcon.1, hcon.2] at hKx
  have hmono : StrictMonoOn K (Ioi 0) := by
    rw [hK]
    exact strictMonoOn_shcherbinaTirozziHardFunctional_ratio_deriv hα hτ hρ hαh
  refine lt_of_hasDerivAt_neg_of_pos
    (f := fun y => shcherbinaTirozziHardFunctional α κ h τ (y * ρ / (1 + y)) ρ)
    (f' := fun y => y / (2 * (1 + y)) * K y) hx hz hyz hd (fun w hw hwx => ?_) fun w hxw => ?_
  · exact mul_neg_of_pos_of_neg (div_pos hw (by linarith))
      ((hmono hw hx hwx).trans_eq hKx)
  · have hw : 0 < w := hx.trans hxw
    exact mul_pos (div_pos hw (by linarith)) (hKx.symm.trans_lt (hmono hx hw hxw))

/-- **Corollary 3.3.12:** a zero of `x ↦ ∂G/∂x (x, ρ)` is a strict minimum of
`x ↦ G (x, ρ)` on `(0, ∞)`. -/
theorem shcherbinaTirozziHardFunctional_ratio_lt_of_hasDerivAt_zero {α τ x ρ y : ℝ} (κ h : ℝ)
    (hα : 0 ≤ α) (hτ : 0 ≤ τ) (hx : 0 < x) (hρ : 0 < ρ) (hy : 0 < y) (hyx : y ≠ x)
    (hc : HasDerivAt (fun y => shcherbinaTirozziHardFunctional α κ h τ (y * ρ / (1 + y)) ρ)
      0 x) :
    shcherbinaTirozziHardFunctional α κ h τ (x * ρ / (1 + x)) ρ <
      shcherbinaTirozziHardFunctional α κ h τ (y * ρ / (1 + y)) ρ :=
  shcherbinaTirozziHardFunctional_ratio_lt_of_between κ h hα hτ hx hρ hy
    (hyx.lt_or_gt.symm.imp (fun h => ⟨le_rfl, h⟩) fun h => ⟨h, le_rfl⟩) hc

/-- A critical point in the ratio is a global minimum. -/
theorem shcherbinaTirozziHardFunctional_ratio_le_of_hasDerivAt_zero {α τ x ρ y : ℝ} (κ h : ℝ)
    (hα : 0 ≤ α) (hτ : 0 ≤ τ) (hx : 0 < x) (hρ : 0 < ρ) (hy : 0 < y)
    (hc : HasDerivAt (fun y => shcherbinaTirozziHardFunctional α κ h τ (y * ρ / (1 + y)) ρ)
      0 x) :
    shcherbinaTirozziHardFunctional α κ h τ (x * ρ / (1 + x)) ρ ≤
      shcherbinaTirozziHardFunctional α κ h τ (y * ρ / (1 + y)) ρ := by
  rcases eq_or_ne y x with rfl | hyx
  · exact le_rfl
  · exact (shcherbinaTirozziHardFunctional_ratio_lt_of_hasDerivAt_zero κ h hα hτ hx hρ hy hyx hc).le

private theorem div_sub_mul_div_one_add_eq_self {q ρ : ℝ} (hρ : ρ ≠ 0) (h : ρ - q ≠ 0) :
    (q / (ρ - q)) * ρ / (1 + q / (ρ - q)) = q := by
  field_simp
  rw [sub_add_cancel, mul_div_cancel_right₀ _ hρ]

private theorem hasDerivAt_comp_mul_div_one_add_of_hasDerivAt_zero {F : ℝ → ℝ}
    {q ρ x : ℝ} (hq : 0 < q) (hqρ : q < ρ) (hF : HasDerivAt F 0 q) (hxq : x = q / (ρ - q)) :
    0 < x ∧ x * ρ / (1 + x) = q ∧
      HasDerivAt (fun y => F (y * ρ / (1 + y))) 0 x := by
  have hx : 0 < x := hxq ▸ div_pos hq (sub_pos.mpr hqρ)
  have hqx : x * ρ / (1 + x) = q := hxq ▸
    div_sub_mul_div_one_add_eq_self (hq.trans hqρ).ne' (sub_pos.mpr hqρ).ne'
  have hinner := ((hasDerivAt_id x).mul_const ρ).div ((hasDerivAt_id x).const_add 1)
    (show 1 + x ≠ 0 by positivity)
  have hF' : HasDerivAt F 0 (x * ρ / (1 + x)) := by rwa [hqx]
  refine ⟨hx, hqx, ?_⟩
  simpa only [zero_mul, Function.comp_def, Pi.div_apply, id_eq] using hF'.comp x hinner

/-- **Corollary 3.3.12(b):** an interior critical overlap is a strict minimum of the hard
functional at fixed radius. -/
theorem shcherbinaTirozziHardFunctional_lt_of_hasDerivAt_q_zero {α κ h τ q ρ p : ℝ}
    (hα : 0 ≤ α) (hτ : 0 ≤ τ) (hq : 0 < q) (hqρ : q < ρ) (hp : 0 < p) (hpρ : p < ρ)
    (hpq : p ≠ q) (hc : HasDerivAt (fun z => shcherbinaTirozziHardFunctional α κ h τ z ρ) 0 q) :
    shcherbinaTirozziHardFunctional α κ h τ q ρ <
      shcherbinaTirozziHardFunctional α κ h τ p ρ := by
  let x := q / (ρ - q)
  let y := p / (ρ - p)
  obtain ⟨hx, hqx, hdx⟩ :=
    hasDerivAt_comp_mul_div_one_add_of_hasDerivAt_zero (x := x) hq hqρ hc rfl
  have hρ := hq.trans hqρ
  have hy : 0 < y := div_pos hp (sub_pos.mpr hpρ)
  have hpy : y * ρ / (1 + y) = p :=
    div_sub_mul_div_one_add_eq_self hρ.ne' (sub_pos.mpr hpρ).ne'
  have hyx : y ≠ x := by
    intro hxy
    exact hpq (by rw [← hpy, ← hqx, hxy])
  simpa only [hqx, hpy] using
    shcherbinaTirozziHardFunctional_ratio_lt_of_hasDerivAt_zero
      (x := x) (y := y) κ h hα hτ hx hρ hy hyx hdx

/-- **Corollary 3.3.12(b):** there is at most one interior critical overlap at fixed radius. -/
theorem eq_of_hasDerivAt_shcherbinaTirozziHardFunctional_q_zero {α κ h τ q ρ p : ℝ}
    (hα : 0 ≤ α) (hτ : 0 ≤ τ) (hq : 0 < q) (hqρ : q < ρ) (hp : 0 < p) (hpρ : p < ρ)
    (hc : HasDerivAt (fun z => shcherbinaTirozziHardFunctional α κ h τ z ρ) 0 q)
    (hd : HasDerivAt (fun z => shcherbinaTirozziHardFunctional α κ h τ z ρ) 0 p) : q = p := by
  by_contra! hne
  exact (shcherbinaTirozziHardFunctional_lt_of_hasDerivAt_q_zero hα hτ hq hqρ hp hpρ
    hne.symm hc).not_gt
      (shcherbinaTirozziHardFunctional_lt_of_hasDerivAt_q_zero hα hτ hp hpρ hq hqρ hne hd)

/-- A zero of `ρ ↦ ∂G/∂ρ (x, ρ)` is a strict maximum of `ρ ↦ G (x, ρ)` on `(0, ∞)`. -/
theorem shcherbinaTirozziHardFunctional_self_lt_of_hasDerivAt_zero {α τ x ρ r : ℝ} (κ h : ℝ)
    (hα : 0 ≤ α) (hτ : 0 ≤ τ) (hx : 0 ≤ x) (hρ : 0 < ρ) (hr : 0 < r) (hrρ : r ≠ ρ)
    (hc : HasDerivAt (fun r => shcherbinaTirozziHardFunctional α κ h τ (x * r / (1 + x)) r)
      0 ρ) :
    shcherbinaTirozziHardFunctional α κ h τ (x * r / (1 + x)) r <
      shcherbinaTirozziHardFunctional α κ h τ (x * ρ / (1 + x)) ρ := by
  obtain ⟨L, hL⟩ : ∃ L : ℝ → ℝ, L = fun ρ => α * τ * Real.sqrt (1 + x) / (ρ * Real.sqrt ρ) *
      (∫ z, mills (τ * Real.sqrt (1 + x) / Real.sqrt ρ + -Real.sqrt x * z)
        ∂(gaussianReal 0 1)) + ρ⁻¹ - 2 * κ + h ^ 2 / (1 + x) := ⟨_, rfl⟩
  have hd : ∀ r, 0 < r →
      HasDerivAt (fun r => shcherbinaTirozziHardFunctional α κ h τ (x * r / (1 + x)) r)
        (L r / 2) r := fun r hr => by
    rw [hL]
    exact hasDerivAt_shcherbinaTirozziHardFunctional_self α κ h τ hx hr
  have hLρ : L ρ = 0 :=
    (div_eq_zero_iff.1 ((hd ρ hρ).unique hc)).resolve_right two_ne_zero
  have hanti : StrictAntiOn L (Ioi 0) := by
    rw [hL]
    exact strictAntiOn_shcherbinaTirozziHardFunctional_self_deriv (x := x) κ h hα hτ
  refine neg_lt_neg_iff.1 (lt_of_hasDerivAt_neg_of_pos
    (f := fun r => -shcherbinaTirozziHardFunctional α κ h τ (x * r / (1 + x)) r)
    (f' := fun r => -(L r / 2)) hρ hr
    (hrρ.lt_or_gt.symm.imp (fun h => ⟨le_rfl, h⟩) fun h => ⟨h, le_rfl⟩)
    (fun r hr => (hd r hr).neg)
    (fun w hw hwρ => ?_) fun w hρw => ?_)
  · have h1 : L ρ < L w := hanti hw hρ hwρ
    linarith
  · have h1 : L w < L ρ := hanti hρ (hρ.trans hρw) hρw
    linarith

/-- A critical point in the self-overlap at fixed ratio is a global maximum. -/
theorem shcherbinaTirozziHardFunctional_self_le_of_hasDerivAt_zero {α τ x ρ r : ℝ} (κ h : ℝ)
    (hα : 0 ≤ α) (hτ : 0 ≤ τ) (hx : 0 ≤ x) (hρ : 0 < ρ) (hr : 0 < r)
    (hc : HasDerivAt (fun r => shcherbinaTirozziHardFunctional α κ h τ (x * r / (1 + x)) r)
      0 ρ) :
    shcherbinaTirozziHardFunctional α κ h τ (x * r / (1 + x)) r ≤
      shcherbinaTirozziHardFunctional α κ h τ (x * ρ / (1 + x)) ρ := by
  rcases eq_or_ne r ρ with rfl | hrρ
  · exact le_rfl
  · exact (shcherbinaTirozziHardFunctional_self_lt_of_hasDerivAt_zero κ h hα hτ hx hρ hr hrρ hc).le

/-- A critical point `(q, ρ)` of `F` with `0 < q < ρ` gives the critical point
`(x, ρ) = (q / (ρ - q), ρ)` of `G (x, ρ) = F (x ρ / (1 + x), ρ)`. -/
theorem shcherbinaTirozziHardFunctional_ratio_critical (α κ h τ : ℝ) {q ρ x : ℝ}
    (hq : 0 < q) (hqρ : q < ρ)
    (hdq : HasDerivAt (fun q => shcherbinaTirozziHardFunctional α κ h τ q ρ) 0 q)
    (hdρ : HasDerivAt (fun ρ => shcherbinaTirozziHardFunctional α κ h τ q ρ) 0 ρ)
    (hxq : x = q / (ρ - q)) :
    0 < x ∧ q = x * ρ / (1 + x) ∧
      HasDerivAt (fun y => shcherbinaTirozziHardFunctional α κ h τ (y * ρ / (1 + y)) ρ) 0 x ∧
      HasDerivAt (fun r => shcherbinaTirozziHardFunctional α κ h τ (x * r / (1 + x)) r)
        0 ρ := by
  have hρ : 0 < ρ := hq.trans hqρ
  obtain ⟨hx, hqx, hGx⟩ := hasDerivAt_comp_mul_div_one_add_of_hasDerivAt_zero hq hqρ hdq hxq
  have h1x : 0 < 1 + x := by linarith
  -- the `ρ`-derivatives of `F (q, ·)` and `G (x, ·)` agree where `∂G/∂x` vanishes
  refine ⟨hx, hqx.symm, hGx, ?_⟩
  have hK := (hasDerivAt_shcherbinaTirozziHardFunctional_ratio α κ h τ hx hρ).unique hGx
  replace hK := (mul_eq_zero.1 hK).resolve_left (div_pos hx (by linarith)).ne'
  have hF := (hasDerivAt_shcherbinaTirozziHardFunctional_radius α κ h τ hx.le hρ).unique
    (by rwa [hqx])
  refine (hasDerivAt_shcherbinaTirozziHardFunctional_self α κ h τ hx.le hρ).congr_deriv ?_
  obtain ⟨I1, hI1⟩ : ∃ I1, I1 = ∫ z, mills (τ * Real.sqrt (1 + x) / Real.sqrt ρ +
      -Real.sqrt x * z) ∂(gaussianReal 0 1) := ⟨_, rfl⟩
  obtain ⟨I2, hI2⟩ : ∃ I2, I2 = ∫ z, mills (τ * Real.sqrt (1 + x) / Real.sqrt ρ +
      -Real.sqrt x * z) ^ 2 ∂(gaussianReal 0 1) := ⟨_, rfl⟩
  rw [← hI2] at hK
  rw [← hI1, ← hI2] at hF
  rw [← hI1]
  have key : (α * τ * Real.sqrt (1 + x) / (ρ * Real.sqrt ρ) * I1 + ρ⁻¹ - 2 * κ +
        h ^ 2 / (1 + x)) / 2 =
      ((α * (τ * Real.sqrt (1 + x) / Real.sqrt ρ * I1 + x * I2) + (1 - x) * (1 + x)) /
          (2 * ρ) - κ + h ^ 2 / 2) +
        x ^ 2 / (2 * ρ) * (1 - α * I2 / x - h ^ 2 * ρ / (x * (1 + x))) := by
    have := hx.ne'
    have := hρ.ne'
    have := h1x.ne'
    have := (Real.sqrt_pos.2 hρ).ne'
    field_simp
    ring
  rw [key, hF, hK]
  ring

/-- **Talagrand, Theorem 3.3.1, uniqueness:** for `α ≥ 0` and `τ ≥ 0`, the functional
`F (q, ρ)` has at most one point with `0 < q < ρ` at which both partial derivatives vanish. -/
theorem eq_of_hasDerivAt_shcherbinaTirozziHardFunctional_zero {α τ : ℝ} (κ h : ℝ) (hα : 0 ≤ α)
    (hτ : 0 ≤ τ) {q₁ ρ₁ q₂ ρ₂ : ℝ} (hq₁ : 0 < q₁) (hρ₁ : q₁ < ρ₁) (hq₂ : 0 < q₂)
    (hρ₂ : q₂ < ρ₂)
    (h1q : HasDerivAt (fun q => shcherbinaTirozziHardFunctional α κ h τ q ρ₁) 0 q₁)
    (h1ρ : HasDerivAt (fun ρ => shcherbinaTirozziHardFunctional α κ h τ q₁ ρ) 0 ρ₁)
    (h2q : HasDerivAt (fun q => shcherbinaTirozziHardFunctional α κ h τ q ρ₂) 0 q₂)
    (h2ρ : HasDerivAt (fun ρ => shcherbinaTirozziHardFunctional α κ h τ q₂ ρ) 0 ρ₂) :
    q₁ = q₂ ∧ ρ₁ = ρ₂ := by
  have hρ₁0 : 0 < ρ₁ := hq₁.trans hρ₁
  have hρ₂0 : 0 < ρ₂ := hq₂.trans hρ₂
  obtain ⟨hx₁, hq₁x, hG1x, hG1ρ⟩ :=
    shcherbinaTirozziHardFunctional_ratio_critical α κ h τ hq₁ hρ₁ h1q h1ρ rfl
  obtain ⟨hx₂, hq₂x, hG2x, hG2ρ⟩ :=
    shcherbinaTirozziHardFunctional_ratio_critical α κ h τ hq₂ hρ₂ h2q h2ρ rfl
  set x₁ : ℝ := q₁ / (ρ₁ - q₁)
  set x₂ : ℝ := q₂ / (ρ₂ - q₂)
  have hx : x₁ = x₂ ∧ ρ₁ = ρ₂ := by
    -- in the variables `(x, ρ)` both critical points are strict saddle points
    obtain ⟨G, hG⟩ : ∃ G : ℝ → ℝ → ℝ, ∀ x r,
        G x r = shcherbinaTirozziHardFunctional α κ h τ (x * r / (1 + x)) r :=
      ⟨_, fun _ _ => rfl⟩
    have hmin : ∀ a b : ℝ, 0 < a → 0 < b →
        HasDerivAt (fun y => shcherbinaTirozziHardFunctional α κ h τ (y * b / (1 + y)) b) 0 a →
        ∀ c ∈ Set.Ioi (0 : ℝ), c ≠ a → G a b < G c b := fun a b ha hb hd c hc hne => by
      rw [hG, hG]
      exact shcherbinaTirozziHardFunctional_ratio_lt_of_hasDerivAt_zero κ h hα hτ ha hb hc
        hne hd
    have hmax : ∀ a b : ℝ, 0 < a → 0 < b →
        HasDerivAt (fun r => shcherbinaTirozziHardFunctional α κ h τ (a * r / (1 + a)) r) 0 b →
        ∀ c ∈ Set.Ioi (0 : ℝ), c ≠ b → G a c < G a b := fun a b ha hb hd c hc hne => by
      rw [hG, hG]
      exact shcherbinaTirozziHardFunctional_self_lt_of_hasDerivAt_zero κ h hα hτ ha.le hb hc
        hne hd
    exact eq_of_strict_saddle (G := G) (S := Set.Ioi 0) (T := Set.Ioi 0) hx₁ hρ₁0 hx₂ hρ₂0
      (hmin x₁ ρ₁ hx₁ hρ₁0 hG1x) (hmax x₁ ρ₁ hx₁ hρ₁0 hG1ρ) (hmin x₂ ρ₂ hx₂ hρ₂0 hG2x)
      (hmax x₂ ρ₂ hx₂ hρ₂0 hG2ρ)
  refine ⟨?_, hx.2⟩
  rw [hq₁x, hq₂x, hx.1, hx.2]

end SpinGlasses
