/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Smoothing.GaussianAffineDerivative
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.StandardVector.GaussianPiExp
import LeanMachineLearning.ForMathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Analysis.Calculus.Deriv.Prod
import LeanMachineLearning.ForMathlib.MeasureTheory.Function.AEStronglyMeasurableDeriv
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.IntegrationByParts.GaussianStein
import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Derivative of a Gaussian smoothing along a parameter path

For independent standard Gaussians `η k` and a smooth `f`, the average
`𝔼 f (y + ∑ k, a k s * η k)` along a differentiable path `s ↦ (a k s)` has derivative
`(∑ k, a k a k') 𝔼 f'' (y + ∑ k, a k η k)` (the heat equation). Differentiating under the product
Gaussian integral and applying Stein's lemma in each variable avoids any square root of
`∑ k, a k²`, so the formula holds also where all `a k = 0`.

* `integral_eval_smul_comp_add_sum_mul_eq`: Stein's lemma in one variable of a linear form.
* `hasDerivAt_integral_gaussian_sum_path`: finitely many Gaussians, vector-valued `f` with `f''`
  of polynomial growth.
* `hasDerivAt_integral_gaussian_pair_path`: two Gaussians and bounded `f''`.

The two-variable case is the explicit term created by the `s`-dependent variance of `ξ*` in
Talagrand's cavity computation (Section 2.3, Eq. (2.49)).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal NNReal

namespace ProbabilityTheory

section LinearForm

variable {κ E : Type*} [Fintype κ] [NormedAddCommGroup E]

omit [Fintype κ] in
/-- Finitely many differentiable functions with derivatives continuous at `s₀` are bounded near
`s₀`, together with their derivatives, by one constant. -/
private theorem exists_eventually_hasDerivAt_and_abs_le [Finite κ] {a a' : κ → ℝ → ℝ}
    {s₀ : ℝ}
    (ha : ∀ k, ∀ᶠ s in 𝓝 s₀, HasDerivAt (a k) (a' k s) s) (ha' : ∀ k, ContinuousAt (a' k) s₀) :
    ∃ B, 0 ≤ B ∧ ∀ᶠ s in 𝓝 s₀, ∀ k,
      HasDerivAt (a k) (a' k s) s ∧ |a k s| ≤ B ∧ |a' k s| ≤ B := by
  have := Fintype.ofFinite κ
  refine ⟨1 + ∑ k, (|a k s₀| + |a' k s₀|), by positivity, eventually_all.2 fun k => ?_⟩
  have hle : |a k s₀| + |a' k s₀| ≤ ∑ k, (|a k s₀| + |a' k s₀|) :=
    Finset.single_le_sum (f := fun k => |a k s₀| + |a' k s₀|)
      (fun _ _ => by positivity) (Finset.mem_univ k)
  have key : ∀ g : ℝ → ℝ, ContinuousAt g s₀ → |g s₀| ≤ ∑ k, (|a k s₀| + |a' k s₀|) →
      ∀ᶠ s in 𝓝 s₀, |g s| ≤ 1 + ∑ k, (|a k s₀| + |a' k s₀|) := fun g hg h =>
    (hg.abs.eventually_lt_const (lt_one_add _)).mono fun s hs =>
      hs.le.trans (add_le_add le_rfl h)
  filter_upwards [ha k, key (a k) (ha k).self_of_nhds.continuousAt
    ((le_add_of_nonneg_right (abs_nonneg _)).trans hle),
    key (a' k) (ha' k) ((le_add_of_nonneg_left (abs_nonneg _)).trans hle)] with s b c d
    using ⟨b, c, d⟩

/-- A linear form with coefficients at most `B` is at most `B (1 + ‖η‖₁)`. -/
private theorem abs_sum_mul_le_mul_one_add_sum_abs {B : ℝ} (hB : 0 ≤ B) {c : κ → ℝ}
    (hc : ∀ k, |c k| ≤ B) (η : κ → ℝ) : |∑ k, c k * η k| ≤ B * (1 + ∑ k, |η k|) := by
  rw [mul_add, mul_one, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_add_of_nonneg_of_le hB
    (Finset.sum_le_sum fun k _ => ?_))
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (hc k) (abs_nonneg _)

/-- **Polynomial growth along a linear form:** if `‖g x‖ ≤ D (1 + |x|) ^ m`, then
`η ↦ g (y + ∑ k, c k * η k)` has polynomial growth in `‖η‖₁`, uniformly over coefficients `c` which
are at most `B`. -/
private theorem norm_comp_add_sum_mul_le {g : ℝ → E} {D : ℝ} {m : ℕ}
    (hg : ∀ x, ‖g x‖ ≤ D * (1 + |x|) ^ m) {B : ℝ} (hB : 0 ≤ B) {c : κ → ℝ}
    (hc : ∀ k, |c k| ≤ B) (y : ℝ) (η : κ → ℝ) :
    ‖g (y + ∑ k, c k * η k)‖ ≤ D * (1 + |y| + B) ^ m * (1 + ∑ k, |η k|) ^ m := by
  have hD : 0 ≤ D := by simpa using (norm_nonneg _).trans (hg 0)
  refine (hg _).trans ?_
  rw [mul_assoc, ← mul_pow]
  refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ m) hD
  have h1 := (abs_add_le y (∑ k, c k * η k)).trans
    (add_le_add le_rfl (abs_sum_mul_le_mul_one_add_sum_abs hB hc η))
  have h2 : (0 : ℝ) ≤ ∑ k, |η k| := by positivity
  nlinarith [mul_nonneg (abs_nonneg y) h2]

/-- The bound for a product of a scalar of linear growth and a vector of polynomial growth. -/
private theorem norm_smul_le_mul_pow_succ {b K S x : ℝ} {m : ℕ} {z : E} [NormedSpace ℝ E]
    (hx : |x| ≤ b * S) (hz : ‖z‖ ≤ K * S ^ m) : ‖x • z‖ ≤ b * K * S ^ (m + 1) := by
  rw [norm_smul, Real.norm_eq_abs, pow_succ]
  exact (mul_le_mul hx hz (norm_nonneg _) ((abs_nonneg _).trans hx)).trans_eq (by ring)

/-- A function of polynomial growth in `‖η‖₁` is integrable for i.i.d. standard Gaussians. -/
private theorem integrable_pi_gaussianReal_of_norm_le_mul_pow {g : (κ → ℝ) → E}
    (hg : AEStronglyMeasurable g (Measure.pi fun _ : κ => gaussianReal 0 1)) {D : ℝ} {m : ℕ}
    (h : ∀ η, ‖g η‖ ≤ D * (1 + ∑ k, |η k|) ^ m) :
    Integrable g (Measure.pi fun _ : κ => gaussianReal 0 1) :=
  (((integrable_const_add_mul_sum_abs_pow_pi_gaussianReal 1 1 m).const_mul D).mono' hg
    (ae_of_all _ fun η => by simpa only [one_mul] using h η))

/-- **Stein's lemma in one variable of a linear form:**
`𝔼 η j • g (y + ∑ k, c k * η k) = c j • 𝔼 g' (y + ∑ k, c k * η k)` for i.i.d. standard Gaussians
`η k`. -/
theorem integral_eval_smul_comp_add_sum_mul_eq [NormedSpace ℝ E] {g g' : ℝ → E}
    (hg : ∀ x, HasDerivAt g (g' x) x) (c : κ → ℝ) (y : ℝ) (j : κ)
    (hi : Integrable (fun η : κ → ℝ => η j • g (y + ∑ k, c k * η k))
      (Measure.pi fun _ : κ => gaussianReal 0 1))
    (hi' : Integrable (fun η : κ → ℝ => g' (y + ∑ k, c k * η k))
      (Measure.pi fun _ : κ => gaussianReal 0 1)) :
    ∫ η, η j • g (y + ∑ k, c k * η k) ∂(Measure.pi fun _ : κ => gaussianReal 0 1) =
      c j • ∫ η, g' (y + ∑ k, c k * η k) ∂(Measure.pi fun _ : κ => gaussianReal 0 1) := by
  classical
  have hd (η : κ → ℝ) : HasDerivAt (fun t => g (y + ∑ k, c k * Function.update η j t k))
      (c j • g' (y + ∑ k, c k * η k)) (η j) := by
    have hl : HasDerivAt (fun t => y + ∑ k, c k * Function.update η j t k) (c j) (η j) := by
      refine ((HasDerivAt.fun_sum fun k _ => ((hasDerivAt_pi.1
        (hasDerivAt_update η j (η j))) k).const_mul (c k)).const_add y).congr_deriv ?_
      simp [Pi.single_apply]
    have h := hg (y + ∑ k, c k * Function.update η j (η j) k)
    rw [Function.update_eq_self] at h
    refine HasDerivAt.scomp (η j) ?_ hl
    simpa only [Function.update_eq_self] using h
  have h := integral_eval_smul_pi_gaussianReal_eq_of_coord (fun _ : κ => (1 : ℝ≥0)) j hd hi
    (hi'.smul (c j))
  rw [NNReal.coe_one, one_smul] at h
  exact h.trans (integral_smul _ _)

end LinearForm

/-- **Heat equation along a path for a finite Gaussian smoothing:** if `f' ` is a derivative of
`f`, `f''` a derivative of `f'` of polynomial growth, and the coefficients `a k` are
differentiable near `s₀` with derivatives continuous at `s₀`, then
`(d/ds) 𝔼 f (y + ∑ k, a k s * η k) = (∑ k, a k s₀ * a' k s₀) • 𝔼 f'' (y + ∑ k, a k s₀ * η k)`. -/
theorem hasDerivAt_integral_gaussian_sum_path {κ E : Type*} [Fintype κ] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f f' f'' : ℝ → E} {C : ℝ} {n : ℕ} (hf : ∀ y, HasDerivAt f (f' y) y)
    (hf' : ∀ y, HasDerivAt f' (f'' y) y) (hC : ∀ y, ‖f'' y‖ ≤ C * (1 + |y|) ^ n)
    {a a' : κ → ℝ → ℝ} {s₀ : ℝ} (ha : ∀ k, ∀ᶠ s in 𝓝 s₀, HasDerivAt (a k) (a' k s) s)
    (ha' : ∀ k, ContinuousAt (a' k) s₀) (y : ℝ) :
    HasDerivAt (fun s => ∫ η, f (y + ∑ k, a k s * η k)
        ∂(Measure.pi fun _ : κ => gaussianReal 0 1))
      ((∑ k, a k s₀ * a' k s₀) • ∫ η, f'' (y + ∑ k, a k s₀ * η k)
        ∂(Measure.pi fun _ : κ => gaussianReal 0 1)) s₀ := by
  have hfc : Continuous f := continuous_iff_continuousAt.2 fun y => (hf y).continuousAt
  have hf'c : Continuous f' := continuous_iff_continuousAt.2 fun y => (hf' y).continuousAt
  have hf''m : StronglyMeasurable f'' := stronglyMeasurable_of_forall_hasDerivAt hf'
  have hC1 := norm_le_mul_one_add_abs_pow_of_hasDerivAt hf' hC
  have hC2 := norm_le_mul_one_add_abs_pow_of_hasDerivAt hf hC1
  obtain ⟨B, hB, hnear⟩ := exists_eventually_hasDerivAt_and_abs_le ha ha'
  have h0 (k : κ) : |a k s₀| ≤ B := (hnear.self_of_nhds k).2.1
  have hpm : ∀ s, Continuous fun η : κ → ℝ => y + ∑ k, a k s * η k := fun s => by fun_prop
  -- differentiation under the integral sign
  have hder := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := Measure.pi fun _ : κ => gaussianReal 0 1) (F := fun s η => f (y + ∑ k, a k s * η k))
    (F' := fun s η => (∑ k, a' k s * η k) • f' (y + ∑ k, a k s * η k))
    (bound := fun η => B * ((‖f' 0‖ + C) * (1 + |y| + B) ^ (n + 1)) *
      (1 + 1 * ∑ k, |η k|) ^ (n + 2))
    hnear (Eventually.of_forall fun s => (hfc.comp (hpm s)).aestronglyMeasurable)
    (integrable_pi_gaussianReal_of_norm_le_mul_pow (hfc.comp (hpm s₀)).aestronglyMeasurable
      fun η => norm_comp_add_sum_mul_le hC2 hB h0 y η)
    (((by fun_prop : Continuous fun η : κ → ℝ => ∑ k, a' k s₀ * η k).smul
      (hf'c.comp (hpm s₀))).aestronglyMeasurable)
    (ae_of_all _ fun η s hs => by
      rw [one_mul]
      exact norm_smul_le_mul_pow_succ
        (abs_sum_mul_le_mul_one_add_sum_abs hB (fun k => (hs k).2.2) η)
        (norm_comp_add_sum_mul_le hC1 hB (fun k => (hs k).2.1) y η))
    ((integrable_const_add_mul_sum_abs_pow_pi_gaussianReal 1 1 (n + 2)).const_mul _)
    (ae_of_all _ fun η s hs => (hf _).scomp s
      ((HasDerivAt.fun_sum fun k _ => (hs k).1.mul_const (η k)).const_add y))).2
  refine hder.congr_deriv ?_
  -- Stein's lemma in each Gaussian variable
  have hj (j : κ) : Integrable (fun η : κ → ℝ => η j • f' (y + ∑ k, a k s₀ * η k))
      (Measure.pi fun _ : κ => gaussianReal 0 1) := by
    refine integrable_pi_gaussianReal_of_norm_le_mul_pow
      ((continuous_apply j).smul (hf'c.comp (hpm s₀))).aestronglyMeasurable fun η =>
        norm_smul_le_mul_pow_succ (b := 1) ?_ (norm_comp_add_sum_mul_le hC1 hB h0 y η)
    rw [one_mul]
    exact (Finset.single_le_sum (f := fun k => |η k|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ j)).trans (le_add_of_nonneg_left zero_le_one)
  have h2 := integrable_pi_gaussianReal_of_norm_le_mul_pow
    (hf''m.comp_measurable (hpm s₀).measurable).aestronglyMeasurable
      fun η => norm_comp_add_sum_mul_le hC hB h0 y η
  simp only [Finset.sum_smul, mul_smul]
  rw [integral_finsetSum _ fun j _ => (hj j).fun_smul (a' j s₀)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_smul, integral_eval_smul_comp_add_sum_mul_eq hf' _ y j (hj j) h2, smul_comm]

/-- **Heat equation along a path for a two-Gaussian smoothing** with a bounded second
derivative: the case of two Gaussians of `hasDerivAt_integral_gaussian_sum_path`. -/
theorem hasDerivAt_integral_gaussian_pair_path {f f' f'' : ℝ → ℝ} {C₂ : ℝ}
    (hf : ∀ y, HasDerivAt f (f' y) y) (hf' : ∀ y, HasDerivAt f' (f'' y) y)
    (hC₂ : ∀ y, |f'' y| ≤ C₂) {a b a' b' : ℝ → ℝ} {s₀ : ℝ}
    (ha : ∀ᶠ s in 𝓝 s₀, HasDerivAt a (a' s) s) (hb : ∀ᶠ s in 𝓝 s₀, HasDerivAt b (b' s) s)
    (ha' : ContinuousAt a' s₀) (hb' : ContinuousAt b' s₀) (y : ℝ) :
    HasDerivAt (fun s => ∫ η, f (y + a s * η.1 + b s * η.2)
        ∂((gaussianReal 0 1).prod (gaussianReal 0 1)))
      ((a s₀ * a' s₀ + b s₀ * b' s₀) *
        ∫ η, f'' (y + a s₀ * η.1 + b s₀ * η.2) ∂((gaussianReal 0 1).prod (gaussianReal 0 1)))
      s₀ := by
  have e : ∀ g : ℝ × ℝ → ℝ, ∫ p, g p ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) =
      ∫ η : Fin 2 → ℝ, g (η 0, η 1) ∂(Measure.pi fun _ : Fin 2 => gaussianReal 0 1) := fun g =>
    (integral_pi_fin_two_eq_integral_prod (gaussianReal 0 1) g).symm
  have h := hasDerivAt_integral_gaussian_sum_path (κ := Fin 2) hf hf' (C := C₂) (n := 0)
    (by simpa using hC₂) (a := ![a, b]) (a' := ![a', b']) (s₀ := s₀)
    (Fin.forall_fin_two.2 ⟨ha, hb⟩) (Fin.forall_fin_two.2 ⟨ha', hb'⟩) y
  simpa only [e, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, add_assoc, smul_eq_mul] using h

end ProbabilityTheory
