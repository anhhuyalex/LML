/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Analysis.Calculus.FDerivProdMeasurable
public import LeanMachineLearning.ForMathlib.Analysis.Calculus.IteratedDerivDiv
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.BoundedTilted
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.ChangeOfVariables
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.IntegrationByParts.GaussianStein
public import Mathlib.Probability.Moments.MGFAnalytic
public import Mathlib.MeasureTheory.Measure.Tilted
public import Mathlib.Probability.Distributions.Gaussian.Real
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.RatioExpTilt

/-!
# Gaussian smoothing of an exponential weight with bounded oscillation

Let `f` be a measurable function with `|f x - f y| ≤ C (1 + |x - y|)`. This holds for bounded
functions and for Lipschitz functions, and `f` may be discontinuous. Then the function
`v x = log 𝔼 exp f(x + s ξ)`, with a standard Gaussian `ξ` and `s ≠ 0`, is smooth, and all its
derivatives of positive order are bounded.

## Main declarations

* `LipschitzWith.dist_le_mul_one_add_dist`: Lipschitz maps have bounded oscillation.
* `abs_sub_le_mul_one_add_abs_sub_of_forall_abs_le`: bounded functions have bounded oscillation.
* `ProbabilityTheory.log_integral_exp_comp_add_gaussianReal_eq_cgf`: the function `v` is the sum of
  a cumulant generating function and a quadratic polynomial.
* `ProbabilityTheory.contDiff_log_integral_exp_comp_add_gaussianReal`: `v` is smooth.
* `ProbabilityTheory.exists_abs_iteratedDeriv_log_integral_exp_comp_add_gaussianReal_le`: its
  derivatives of every order `n ≠ 0` are bounded, uniformly in `f`.
* `ProbabilityTheory.exists_bounds_deriv_log_integral_exp_comp_add_gaussianReal`: the first two.
* `ProbabilityTheory.exists_measurable_bounds_deriv_log_integral_exp_comp_add_gaussianReal`: for a
  weight depending measurably on a parameter, `v'` is jointly measurable, bounded, with a bounded
  Lipschitz derivative, uniformly in the parameter.
* `ProbabilityTheory.deriv_log_integral_exp_comp_add_gaussianReal`: `s v'(x)` is the mean of the
  noise under the weighted Gaussian law.
* `ProbabilityTheory.exists_lipschitzWith_label_deriv_log_integral_exp_comp_add_gaussianReal`: `v'`
  is Lipschitz in the parameter when the weight is.
* `ProbabilityTheory.differentiable_and_bounds_log_integral_exp_comp_add_gaussianReal`: the same
  statement in terms of `deriv`.
-/

@[expose] public section

open MeasureTheory Set
open scoped NNReal ContDiff

/-- A Lipschitz map has bounded oscillation, in the sense of this file. -/
theorem LipschitzWith.dist_le_mul_one_add_dist {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] {K : ℝ≥0} {f : X → Y} (hf : LipschitzWith K f) (x y : X) :
    dist (f x) (f y) ≤ K * (1 + dist x y) :=
  (hf.dist_le_mul x y).trans (mul_le_mul_of_nonneg_left (by linarith) K.coe_nonneg)

/-- A Lipschitz function on the real line has bounded oscillation. -/
theorem LipschitzWith.abs_sub_le_mul_one_add_abs_sub {K : ℝ≥0} {f : ℝ → ℝ} (hf : LipschitzWith K f)
    (x y : ℝ) : |f x - f y| ≤ K * (1 + |x - y|) := by
  simpa only [Real.dist_eq] using hf.dist_le_mul_one_add_dist x y

/-- A bounded function has bounded oscillation. -/
theorem abs_sub_le_mul_one_add_abs_sub_of_forall_abs_le {f : ℝ → ℝ} {B : ℝ} (hB : ∀ x, |f x| ≤ B)
    (x y : ℝ) : |f x - f y| ≤ 2 * B * (1 + |x - y|) := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  linarith [abs_sub (f x) (f y), hB x, hB y, mul_nonneg hB0 (abs_nonneg (x - y))]

namespace ProbabilityTheory

variable {f : ℝ → ℝ} {C s : ℝ}

/-- The exponential moments of the Gaussian law with a weight of bounded oscillation. -/
private theorem integrable_exp_mul_tilted_of_oscillation (hf : Measurable f)
    (hC : ∀ x y, |f x - f y| ≤ C * (1 + |x - y|)) (s t : ℝ) :
    Integrable (fun u => Real.exp (t * u) * Real.exp (f (s * u))) (gaussianReal 0 1) := by
  refine ((integrable_exp_mul_abs_gaussianReal (|t| + C * |s|)).const_mul
    (Real.exp (f 0 + C))).mono' (by fun_prop) (ae_of_all _ fun u => ?_)
  have h := le_of_abs_le (hC (s * u) 0)
  have h' := (le_abs_self (t * u)).trans_eq (abs_mul t u)
  rw [sub_zero, abs_mul] at h
  rw [← Real.exp_add, Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_add]
  exact Real.exp_le_exp.2 (by linarith)

/-- **The logarithm of a smoothed exponential weight is a cumulant generating function** of the
Gaussian law with this weight, up to a quadratic polynomial. -/
theorem log_integral_exp_comp_add_gaussianReal_eq_cgf (hf : Measurable f)
    (hC : ∀ x y, |f x - f y| ≤ C * (1 + |x - y|)) (hs : s ≠ 0) (x : ℝ) :
    Real.log (∫ ξ, Real.exp (f (x + s * ξ)) ∂gaussianReal 0 1) =
      cgf id ((gaussianReal 0 1).tilted fun u => f (s * u)) (x / s) - (x / s) ^ 2 / 2 +
        Real.log (∫ u, Real.exp (f (s * u)) ∂gaussianReal 0 1) := by
  have h0 := integrable_exp_mul_tilted_of_oscillation hf hC s 0
  simp only [zero_mul, Real.exp_zero, one_mul] at h0
  have hZ := integral_exp_pos h0
  have hx := integral_exp_pos (μ := gaussianReal 0 1) (f := fun u => x / s * u + f (s * u))
    (by simpa only [Real.exp_add] using integrable_exp_mul_tilted_of_oscillation hf hC s (x / s))
  have h := integral_gaussianReal_add_const_eq (fun ξ => Real.exp (f (s * ξ))) (x / s)
  have e : ∀ z, s * (z + x / s) = x + s * z := fun z => by field_simp; ring
  have e' : ∀ u, Real.exp (f (s * u)) * Real.exp (x / s * u - (x / s) ^ 2 / 2) =
      Real.exp (x / s * u + f (s * u)) * Real.exp (-((x / s) ^ 2 / 2)) := fun u => by
    rw [← Real.exp_add, ← Real.exp_add]; ring_nf
  simp only [e, e'] at h
  rw [h, integral_mul_const, Real.log_mul hx.ne' (Real.exp_pos _).ne', Real.log_exp, cgf, mgf,
    integral_tilted_eq_div]
  simp only [id, ← Real.exp_add]
  rw [Real.log_div hx.ne' hZ.ne']
  ring

/-- The moments of the Gaussian law with a weight of bounded oscillation have a bound that depends
only on the oscillation. -/
private theorem abs_integral_tilted_le_of_oscillation (hf : Measurable f)
    (hC : ∀ x y, |f x - f y| ≤ C * (1 + |x - y|)) (s : ℝ) {W : ℝ → ℝ} (hW : Measurable W)
    (hWb : ∀ u, |W u| ≤ 2 * Real.exp |u|) :
    |∫ u, W u ∂(gaussianReal 0 1).tilted fun u => f (s * u)| ≤
      (∫ u, 2 * Real.exp C * Real.exp ((1 + C * |s|) * |u|) ∂gaussianReal 0 1) /
        ∫ u, Real.exp (-(C * (1 + |s| * |u|))) ∂gaussianReal 0 1 := by
  have hB : ∀ u, ‖W u‖ * Real.exp (C * (1 + |s| * |u|)) ≤
      2 * Real.exp C * Real.exp ((1 + C * |s|) * |u|) := fun u =>
    (mul_le_mul_of_nonneg_right (hWb u) (Real.exp_pos _).le).trans_eq (by
      rw [mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]; ring_nf)
  have hi := (integrable_exp_mul_abs_gaussianReal (m := 0) (v := 1) (1 + C * |s|)).const_mul
    (2 * Real.exp C)
  have hgb : Integrable (fun u => ‖W u‖ * Real.exp (C * (1 + |s| * |u|))) (gaussianReal 0 1) :=
    hi.mono' (by fun_prop) (ae_of_all _ fun u => by
      rw [Real.norm_of_nonneg (by positivity)]; exact hB u)
  have hBi : Integrable (fun u => Real.exp (C * (1 + |s| * |u|))) (gaussianReal 0 1) :=
    ((integrable_exp_mul_abs_gaussianReal (C * |s|)).const_mul (Real.exp C)).congr
      (ae_of_all _ fun u => by dsimp only; rw [← Real.exp_add]; ring_nf)
  have h := norm_integral_exp_smul_div_le_of_abs_sub_le (μ := gaussianReal 0 1)
    hW.aestronglyMeasurable (u := fun u => f (s * u)) (by fun_prop) (f 0)
    (ae_of_all _ fun u => (hC (s * u) 0).trans_eq (by rw [sub_zero, abs_mul])) hBi hgb
  have h0 := integrable_exp_mul_tilted_of_oscillation hf hC s 0
  simp only [zero_mul, Real.exp_zero, one_mul] at h0
  rw [integral_tilted_eq_div, abs_div, abs_of_pos (integral_exp_pos h0)]
  simp only [smul_eq_mul, mul_comm (Real.exp (f _)), Real.norm_eq_abs] at h
  exact h.trans (div_le_div_of_nonneg_right (integral_mono hgb hi hB)
    (integral_nonneg fun _ => (Real.exp_pos _).le))

/-- The bound of the moments of the weighted Gaussian law increases with the scale. -/
private theorem oscillation_moment_ratio_le {C t b : ℝ} (hC : 0 ≤ C) (ht : 0 ≤ t) (htb : t ≤ b) :
    (∫ u, 2 * Real.exp C * Real.exp ((1 + C * t) * |u|) ∂gaussianReal 0 1) /
        ∫ u, Real.exp (-(C * (1 + t * |u|))) ∂gaussianReal 0 1 ≤
      (∫ u, 2 * Real.exp C * Real.exp ((1 + C * b) * |u|) ∂gaussianReal 0 1) /
        ∫ u, Real.exp (-(C * (1 + b * |u|))) ∂gaussianReal 0 1 := by
  have hn (r : ℝ) : Integrable (fun u => 2 * Real.exp C * Real.exp ((1 + C * r) * |u|))
      (gaussianReal 0 1) := (integrable_exp_mul_abs_gaussianReal _).const_mul _
  have hd (r : ℝ) (hr : 0 ≤ r) : Integrable (fun u => Real.exp (-(C * (1 + r * |u|))))
      (gaussianReal 0 1) :=
    (integrable_const (1 : ℝ)).mono' (by fun_prop) (ae_of_all _ fun u => by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff, neg_nonpos]
      positivity)
  refine div_le_div₀ (integral_nonneg fun _ => by positivity)
    (integral_mono (hn t) (hn b) fun u => ?_) (integral_exp_pos (hd b (ht.trans htb)))
    (integral_mono (hd b (ht.trans htb)) (hd t ht) fun u => ?_)
  · dsimp only
    gcongr
  · dsimp only
    gcongr

/-- The derivative of order `n ≠ 0` at `0` of the cumulant generating function of the Gaussian law
with a weight of bounded oscillation has a bound that depends only on the oscillation. -/
private theorem exists_bounds_iteratedDeriv_cgf_of_oscillation (C b : ℝ) {n : ℕ} (hn : n ≠ 0) :
    ∃ A : ℝ, ∀ s : ℝ, |s| ≤ b → ∀ f : ℝ → ℝ, Measurable f →
      (∀ x y, |f x - f y| ≤ C * (1 + |x - y|)) →
      ContDiff ℝ ∞ (cgf id ((gaussianReal 0 1).tilted fun u => f (s * u))) ∧
      |iteratedDeriv n (cgf id ((gaussianReal 0 1).tilted fun u => f (s * u))) 0| ≤ A := by
  set A₀ := (∫ u, 2 * Real.exp C * Real.exp ((1 + C * b) * |u|) ∂gaussianReal 0 1) /
    ∫ u, Real.exp (-(C * (1 + b * |u|))) ∂gaussianReal 0 1
  obtain ⟨B, hB⟩ := exists_abs_iteratedDeriv_log_le hn fun j => j.factorial * A₀
  refine ⟨B, fun s hs f hf hC => ?_⟩
  set ν := (gaussianReal 0 1).tilted fun u => f (s * u) with hν
  have h0 := integrable_exp_mul_tilted_of_oscillation hf hC s 0
  simp only [zero_mul, Real.exp_zero, one_mul] at h0
  have : IsProbabilityMeasure ν := isProbabilityMeasure_tilted h0
  have hint (t : ℝ) : Integrable (fun u => Real.exp (t * id u)) ν := by
    refine (integrable_tilted_iff h0 _).2 ?_
    simpa only [smul_eq_mul, mul_comm (Real.exp (f _)), id] using
      integrable_exp_mul_tilted_of_oscillation hf hC s t
  have hset : integrableExpSet id ν = univ := eq_univ_of_forall hint
  have hmgf : ContDiff ℝ ∞ (mgf id ν) := by
    have := analyticOnNhd_mgf (X := id) (μ := ν)
    rw [hset, interior_univ] at this
    exact this.contDiff
  have hcgf : ContDiff ℝ ∞ (cgf id ν) := by
    have := analyticOnNhd_cgf (X := id) (μ := ν)
    rw [hset, interior_univ] at this
    exact this.contDiff
  refine ⟨hcgf, hB (mgf id ν) hmgf (fun t => (mgf_pos (hint t)).ne') 0 fun j => ?_⟩
  have hj : (0 : ℝ) < j.factorial := by positivity
  have h1 := (abs_integral_tilted_le_of_oscillation hf hC s
    (W := fun u => u ^ j / j.factorial) (by fun_prop) fun u => by
      rw [abs_div, abs_pow, Nat.abs_cast]
      exact (Real.pow_div_factorial_le_exp _ (abs_nonneg u) j).trans
        (le_mul_of_one_le_left (Real.exp_pos _).le one_le_two)).trans
    (oscillation_moment_ratio_le ((abs_nonneg _).trans (hC 0 0) |> fun h => by simpa using h)
      (abs_nonneg s) hs)
  rw [← hν, integral_div, abs_div, Nat.abs_cast, div_le_iff₀' hj] at h1
  rw [mgf_zero, div_one, iteratedDeriv_mgf_zero (by simp [hset])]
  exact h1

/-- A smoothed exponential weight of bounded oscillation is smooth, with derivatives at `0` bounded
in terms of the oscillation only. -/
private theorem contDiff_and_bounds_at_zero_of_oscillation (C : ℝ) {a : ℝ} (b : ℝ) (ha : 0 < a)
    {n : ℕ} (hn : n ≠ 0) :
    ∃ D : ℝ, ∀ s : ℝ, a ≤ |s| → |s| ≤ b → ∀ f : ℝ → ℝ, Measurable f →
      (∀ x y, |f x - f y| ≤ C * (1 + |x - y|)) →
      ContDiff ℝ ∞ (fun x => Real.log (∫ ξ, Real.exp (f (x + s * ξ)) ∂gaussianReal 0 1)) ∧
      |iteratedDeriv n (fun x => Real.log (∫ ξ, Real.exp (f (x + s * ξ)) ∂gaussianReal 0 1)) 0| ≤
        D := by
  obtain ⟨A, hA⟩ := exists_bounds_iteratedDeriv_cgf_of_oscillation C b hn
  refine ⟨a⁻¹ ^ n * (A + 1), fun s hsa hsb f hf hC => ?_⟩
  obtain ⟨hK, h1⟩ := hA s hsb f hf hC
  have hs : s ≠ 0 := abs_pos.1 (ha.trans_le hsa)
  set k := cgf id ((gaussianReal 0 1).tilted fun u => f (s * u))
  set c := Real.log (∫ u, Real.exp (f (s * u)) ∂gaussianReal 0 1)
  set g := fun t : ℝ => k t - t ^ 2 / 2 + c with hg
  have hgc : ContDiff ℝ ∞ g :=
    (hK.sub ((contDiff_id.pow 2).div_const 2)).add contDiff_const
  have e : (fun x => Real.log (∫ ξ, Real.exp (f (x + s * ξ)) ∂gaussianReal 0 1)) =
      fun x => g (s⁻¹ * x) := funext fun x => by
    rw [log_integral_exp_comp_add_gaussianReal_eq_cgf hf hC hs x, inv_mul_eq_div]
  rw [e]
  refine ⟨hgc.comp (contDiff_const.mul contDiff_id), ?_⟩
  have hq : |iteratedDeriv n (fun t : ℝ => t ^ 2 / 2) 0| ≤ 1 := by
    rw [iteratedDeriv_div_const, iteratedDeriv_fun_pow_zero]
    split_ifs <;> simp
  have h2 : iteratedDeriv n g 0 =
      iteratedDeriv n k 0 - iteratedDeriv n (fun t : ℝ => t ^ 2 / 2) 0 := by
    have hn' : (n : ℕ∞ω) ≤ ∞ := by exact_mod_cast le_top
    have hk : ContDiffAt ℝ n k 0 := (hK.of_le hn').contDiffAt
    have hp : ContDiffAt ℝ n (fun t : ℝ => t ^ 2 / 2) 0 :=
      (((contDiff_id.pow 2).div_const 2).of_le hn').contDiffAt
    rw [hg, iteratedDeriv_fun_add (ContDiffAt.sub hk hp) contDiffAt_const, iteratedDeriv_const,
      ite_eq_right hn, add_zero, iteratedDeriv_fun_sub hk hp]
  rw [congrFun (iteratedDeriv_comp_const_mul (hgc.of_le (by exact_mod_cast le_top)) s⁻¹) 0,
    mul_zero, abs_mul, abs_pow, h2]
  refine mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) ?_ n) ((abs_sub _ _).trans (add_le_add h1 hq))
    (abs_nonneg _) (by positivity)
  rw [abs_inv]
  exact inv_anti₀ ha hsa

/-- A smoothed exponential weight of bounded oscillation is infinitely differentiable. -/
theorem contDiff_log_integral_exp_comp_add_gaussianReal (hf : Measurable f)
    (hC : ∀ x y, |f x - f y| ≤ C * (1 + |x - y|)) (hs : s ≠ 0) :
    ContDiff ℝ ∞ fun x => Real.log (∫ ξ, Real.exp (f (x + s * ξ)) ∂gaussianReal 0 1) :=
  let ⟨_, h⟩ := contDiff_and_bounds_at_zero_of_oscillation C |s| (abs_pos.2 hs) one_ne_zero
  (h s le_rfl le_rfl f hf hC).1

/-- **All derivatives of a smoothed exponential weight of bounded oscillation are bounded**, by a
constant which depends only on the oscillation constant, the range of the scale and the order. -/
theorem exists_abs_iteratedDeriv_log_integral_exp_comp_add_gaussianReal_le (C : ℝ) {a : ℝ} (b : ℝ)
    (ha : 0 < a) {n : ℕ} (hn : n ≠ 0) :
    ∃ D : ℝ, ∀ s : ℝ, a ≤ |s| → |s| ≤ b → ∀ f : ℝ → ℝ, Measurable f →
      (∀ x y, |f x - f y| ≤ C * (1 + |x - y|)) → ∀ x,
      |iteratedDeriv n (fun x => Real.log (∫ ξ, Real.exp (f (x + s * ξ)) ∂gaussianReal 0 1)) x| ≤
        D := by
  obtain ⟨D, h⟩ := contDiff_and_bounds_at_zero_of_oscillation C b ha hn
  refine ⟨D, fun s hsa hsb f hf hC x => ?_⟩
  have h1 := (h s hsa hsb (fun y => f (y + x)) (by fun_prop) fun y z => by
    simpa only [add_sub_add_right_eq_sub] using hC (y + x) (z + x)).2
  set v := fun x => Real.log (∫ ξ, Real.exp (f (x + s * ξ)) ∂gaussianReal 0 1) with hv
  have e : (fun y => Real.log (∫ ξ, Real.exp (f (y + s * ξ + x)) ∂gaussianReal 0 1)) =
      fun y => v (y + x) := funext fun y => by simp only [hv, add_right_comm y _ x]
  rw [e, congrFun (iteratedDeriv_comp_add_const n v x) 0, zero_add] at h1
  exact h1

/-- **Regularity of a smoothed exponential weight with bounded oscillation.** Let `f` be measurable
with `|f x - f y| ≤ C (1 + |x - y|)`, and let `s ≠ 0`. Then `x ↦ log 𝔼 exp f(x + s ξ)` is twice
continuously differentiable, with bounded first and second derivatives. The function `f` may be
discontinuous. -/
theorem exists_bounds_deriv_log_integral_exp_comp_add_gaussianReal (hf : Measurable f)
    (hC : ∀ x y, |f x - f y| ≤ C * (1 + |x - y|)) (hs : s ≠ 0) :
    ContDiff ℝ 2 (fun x => Real.log (∫ ξ, Real.exp (f (x + s * ξ)) ∂gaussianReal 0 1)) ∧
      ∃ D D₂ : ℝ, ∀ x,
        |deriv (fun x => Real.log (∫ ξ, Real.exp (f (x + s * ξ)) ∂gaussianReal 0 1)) x| ≤ D ∧
        |deriv (deriv fun x => Real.log (∫ ξ, Real.exp (f (x + s * ξ)) ∂gaussianReal 0 1)) x| ≤
          D₂ := by
  obtain ⟨D, h1⟩ := exists_abs_iteratedDeriv_log_integral_exp_comp_add_gaussianReal_le C |s|
    (abs_pos.2 hs) one_ne_zero
  obtain ⟨D₂, h2⟩ := exists_abs_iteratedDeriv_log_integral_exp_comp_add_gaussianReal_le C |s|
    (abs_pos.2 hs) two_ne_zero
  refine ⟨(contDiff_log_integral_exp_comp_add_gaussianReal hf hC hs).of_le
    (WithTop.coe_le_coe.2 le_top), D, D₂, fun x => ⟨?_, ?_⟩⟩
  · simpa only [iteratedDeriv_one] using h1 s le_rfl le_rfl f hf hC x
  · simpa only [iteratedDeriv_succ, iteratedDeriv_zero] using h2 s le_rfl le_rfl f hf hC x

/-- **The smoothing of a function of bounded oscillation,** in terms of `deriv`: both derivatives
exist and are bounded, and the second derivative is continuous. -/
theorem differentiable_and_bounds_log_integral_exp_comp_add_gaussianReal (hf : Measurable f)
    (hC : ∀ x y, |f x - f y| ≤ C * (1 + |x - y|)) (hs : s ≠ 0) :
    Differentiable ℝ (fun x => Real.log (∫ y, Real.exp (f (x + s * y)) ∂gaussianReal 0 1)) ∧
      Differentiable ℝ (deriv fun x =>
        Real.log (∫ y, Real.exp (f (x + s * y)) ∂gaussianReal 0 1)) ∧
      Continuous (deriv (deriv fun x =>
        Real.log (∫ y, Real.exp (f (x + s * y)) ∂gaussianReal 0 1))) ∧
      ∃ D D₂ : ℝ,
        (∀ x, |deriv (fun x => Real.log (∫ y, Real.exp (f (x + s * y)) ∂gaussianReal 0 1)) x|
          ≤ D) ∧
        ∀ x, |deriv (deriv fun x =>
          Real.log (∫ y, Real.exp (f (x + s * y)) ∂gaussianReal 0 1)) x| ≤ D₂ := by
  obtain ⟨h1, D, D₂, h2⟩ := exists_bounds_deriv_log_integral_exp_comp_add_gaussianReal hf hC hs
  obtain ⟨h3, -, h4⟩ := (contDiff_succ_iff_deriv (n := 1)).1 h1
  obtain ⟨h5, -, h6⟩ := (contDiff_succ_iff_deriv (n := 0)).1 h4
  exact ⟨h3, h5, h6.continuous, D, D₂, fun x => (h2 x).1, fun x => (h2 x).2⟩

/-- **The output denoiser of a channel**: let the log-likelihood `ψ y` depend measurably on the
label `y`, with bounded oscillation. Then the derivative of the smoothed log-likelihood is jointly
measurable in the point and the label, bounded, and has a bounded Lipschitz derivative, with
constants which depend only on the oscillation constant and the scale. -/
theorem exists_measurable_bounds_deriv_log_integral_exp_comp_add_gaussianReal {Y : Type*}
    [MeasurableSpace Y] (C : ℝ) (hs : s ≠ 0) :
    ∃ D₁ D₂ : ℝ, ∃ D₃ : ℝ≥0, ∀ ψ : Y → ℝ → ℝ, Measurable (Function.uncurry ψ) →
      (∀ y x z, |ψ y x - ψ y z| ≤ C * (1 + |x - z|)) →
      let g := fun y => deriv fun x => Real.log (∫ ξ, Real.exp (ψ y (x + s * ξ)) ∂gaussianReal 0 1)
      Measurable (fun p : ℝ × Y => g p.2 p.1) ∧ ∀ y, (∀ x, |g y x| ≤ D₁) ∧
        (∀ x, HasDerivAt (g y) (deriv (g y) x) x) ∧ (∀ x, |deriv (g y) x| ≤ D₂) ∧
        LipschitzWith D₃ (deriv (g y)) := by
  have hs' : 0 < |s| := abs_pos.2 hs
  obtain ⟨D₁, h1⟩ := exists_abs_iteratedDeriv_log_integral_exp_comp_add_gaussianReal_le C |s| hs'
    one_ne_zero
  obtain ⟨D₂, h2⟩ := exists_abs_iteratedDeriv_log_integral_exp_comp_add_gaussianReal_le C |s| hs'
    two_ne_zero
  obtain ⟨D₃, h3⟩ := exists_abs_iteratedDeriv_log_integral_exp_comp_add_gaussianReal_le C |s| hs'
    three_ne_zero
  refine ⟨D₁, D₂, D₃.toNNReal, fun ψ hψ hC => ?_⟩
  intro g
  set v := fun (y : Y) (x : ℝ) =>
    Real.log (∫ ξ, Real.exp (ψ y (x + s * ξ)) ∂gaussianReal 0 1) with hv
  have hsm (y : Y) : ContDiff ℝ ∞ (v y) :=
    contDiff_log_integral_exp_comp_add_gaussianReal (by fun_prop) (hC y) hs
  have hψy (y : Y) : Measurable (ψ y) := by fun_prop
  have hvm : Measurable fun p : ℝ × Y => v p.2 p.1 := by
    refine Real.measurable_log.comp (StronglyMeasurable.integral_prod_right
      (f := fun (p : ℝ × Y) ξ => Real.exp (ψ p.2 (p.1 + s * ξ))) ?_).measurable
    exact (Real.measurable_exp.comp (hψ.comp ((measurable_snd.comp measurable_fst).prodMk
      ((measurable_fst.comp measurable_fst).add
        (measurable_snd.const_mul s))))).stronglyMeasurable
  have hgm : Measurable fun p : ℝ × Y => g p.2 p.1 :=
    (measurable_uncurry_of_hasDerivAt (G := v) (G' := g) (hvm.comp measurable_swap) fun y x =>
      ((hsm y).differentiable (by simp) x).hasDerivAt).comp measurable_swap
  refine ⟨hgm, fun y => ?_⟩
  have e1 : g y = iteratedDeriv 1 (v y) := by rw [iteratedDeriv_one]
  have e2 : deriv (g y) = iteratedDeriv 2 (v y) := by rw [iteratedDeriv_succ, e1]
  have hd (n : ℕ) (x : ℝ) :
      HasDerivAt (iteratedDeriv n (v y)) (iteratedDeriv (n + 1) (v y) x) x := by
    rw [iteratedDeriv_succ]
    exact ((hsm y).differentiable_iteratedDeriv n
      (WithTop.coe_lt_coe.2 (ENat.natCast_lt_top n)) x).hasDerivAt
  have b1 := h1 s le_rfl le_rfl (ψ y) (hψy y) (hC y)
  have b2 := h2 s le_rfl le_rfl (ψ y) (hψy y) (hC y)
  have b3 := h3 s le_rfl le_rfl (ψ y) (hψy y) (hC y)
  refine ⟨fun x => e1 ▸ b1 x, fun x => ?_, fun x => e2 ▸ b2 x, ?_⟩
  · rw [e2, e1]
    exact hd 1 x
  · rw [e2]
    refine lipschitzWith_of_nnNorm_deriv_le (fun x => (hd 2 x).differentiableAt) fun x => ?_
    rw [(hd 2 x).deriv, ← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs]
    exact (b3 x).trans (Real.le_coe_toNNReal _)

/-- The first moment of a weight of bounded oscillation is finite. -/
private theorem integrable_mul_exp_of_oscillation (hf : Measurable f)
    (hC : ∀ x y, |f x - f y| ≤ C * (1 + |x - y|)) (s : ℝ) :
    Integrable (fun u => Real.exp (f (s * u)) * u) (gaussianReal 0 1) := by
  refine ((integrable_exp_mul_tilted_of_oscillation hf hC s 1).add
    (integrable_exp_mul_tilted_of_oscillation hf hC s (-1))).mono' (by fun_prop)
    (ae_of_all _ fun u => ?_)
  have h : |u| ≤ Real.exp (1 * u) + Real.exp (-1 * u) := by
    rw [one_mul, neg_one_mul]
    exact abs_le.2 ⟨by linarith [Real.add_one_le_exp (-u), Real.exp_pos u],
      by linarith [Real.add_one_le_exp u, Real.exp_pos (-u)]⟩
  rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_eq_abs, Pi.add_apply,
    ← add_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right h (Real.exp_pos _).le

/-- The mass and the first moment of the weight `exp f(x + s ξ)`, written with the weight
`exp f(s u)` by the Cameron–Martin shift `u = ξ + x / s`. -/
private theorem integral_exp_comp_add_gaussianReal_shift (hf : Measurable f)
    (hC : ∀ x y, |f x - f y| ≤ C * (1 + |x - y|)) (hs : s ≠ 0) (x : ℝ) :
    ∫ z, Real.exp (f (x + s * z)) ∂gaussianReal 0 1 =
        (∫ u, Real.exp (x / s * u + f (s * u)) ∂gaussianReal 0 1) *
          Real.exp (-((x / s) ^ 2 / 2)) ∧
      ∫ z, z * Real.exp (f (x + s * z)) ∂gaussianReal 0 1 =
        (∫ u, u * Real.exp (x / s * u + f (s * u)) ∂gaussianReal 0 1) *
            Real.exp (-((x / s) ^ 2 / 2)) -
          x / s * ((∫ u, Real.exp (x / s * u + f (s * u)) ∂gaussianReal 0 1) *
            Real.exp (-((x / s) ^ 2 / 2))) := by
  set a := x / s with ha
  have he (z : ℝ) : s * (z + a) = x + s * z := by rw [ha]; field_simp; ring
  have h1 := integral_gaussianReal_add_const_eq (fun ξ => Real.exp (f (s * ξ))) a
  have h2 := integral_gaussianReal_add_const_eq (fun ξ => ξ * Real.exp (f (s * ξ))) a
  have hexp (u : ℝ) : Real.exp (f (s * u)) * Real.exp (a * u - a ^ 2 / 2) =
      Real.exp (a * u + f (s * u)) * Real.exp (-(a ^ 2 / 2)) := by
    rw [← Real.exp_add, ← Real.exp_add]; ring_nf
  simp only [he, mul_assoc, hexp] at h1 h2
  simp only [← mul_assoc, integral_mul_const] at h1 h2
  have hg : Measurable fun u => f (x + u) := by fun_prop
  have hCg (y z : ℝ) : |f (x + y) - f (x + z)| ≤ C * (1 + |y - z|) := by
    simpa only [add_sub_add_left_eq_sub] using hC (x + y) (x + z)
  have hi0 := integrable_exp_mul_tilted_of_oscillation hg hCg s 0
  simp only [zero_mul, Real.exp_zero, one_mul] at hi0
  have hi1 : Integrable (fun z => z * Real.exp (f (x + s * z))) (gaussianReal 0 1) := by
    simpa only [mul_comm] using integrable_mul_exp_of_oscillation hg hCg s
  have hsplit : ∫ z, (z + a) * Real.exp (f (x + s * z)) ∂gaussianReal 0 1 =
      (∫ z, z * Real.exp (f (x + s * z)) ∂gaussianReal 0 1) +
        a * ∫ z, Real.exp (f (x + s * z)) ∂gaussianReal 0 1 := by
    rw [← integral_const_mul, ← integral_add hi1 (hi0.const_mul a)]
    exact integral_congr_ae (ae_of_all _ fun z => by ring)
  rw [hsplit, h1] at h2
  exact ⟨h1, by linarith⟩

/-- **The derivative of a smoothed log-weight is a posterior mean**: `s v'(x)` is the average of the
noise `ξ` under the Gaussian law weighted by `exp f(x + s ξ)`. -/
theorem deriv_log_integral_exp_comp_add_gaussianReal (hf : Measurable f)
    (hC : ∀ x y, |f x - f y| ≤ C * (1 + |x - y|)) (hs : s ≠ 0) (x : ℝ) :
    deriv (fun x => Real.log (∫ ξ, Real.exp (f (x + s * ξ)) ∂gaussianReal 0 1)) x =
      s⁻¹ * ∫ ξ, ξ ∂(gaussianReal 0 1).tilted fun ξ => f (x + s * ξ) := by
  set a := x / s with ha
  set ν := (gaussianReal 0 1).tilted fun u => f (s * u) with hν
  have h0 := integrable_exp_mul_tilted_of_oscillation hf hC s 0
  simp only [zero_mul, Real.exp_zero, one_mul] at h0
  have hmem : a ∈ interior (integrableExpSet id ν) := by
    have : integrableExpSet id ν = univ := eq_univ_of_forall fun t =>
      (integrable_tilted_iff h0 _).2 (by
        simpa only [smul_eq_mul, mul_comm (Real.exp (f _)), id] using
          integrable_exp_mul_tilted_of_oscillation hf hC s t)
    simp [this]
  have hd : HasDerivAt (fun x => cgf id ν (x / s) - (x / s) ^ 2 / 2 +
      Real.log (∫ u, Real.exp (f (s * u)) ∂gaussianReal 0 1))
      (deriv (cgf id ν) a * s⁻¹ - a * s⁻¹) x := by
    have hdiv : HasDerivAt (fun x => x / s) s⁻¹ x := by
      rw [inv_eq_one_div]; exact (hasDerivAt_id' x).div_const s
    refine (((analyticAt_cgf hmem).differentiableAt.hasDerivAt.comp x hdiv).sub
      (((hdiv.fun_pow 2).div_const 2).congr_deriv ?_)).add_const _
    rw [← ha]; push_cast; ring
  obtain ⟨h1, hI⟩ := integral_exp_comp_add_gaussianReal_shift hf hC hs x
  rw [← ha] at h1 hI
  set D := ∫ u, Real.exp (a * u + f (s * u)) ∂gaussianReal 0 1 with hD
  have hDpos : 0 < D := integral_exp_pos
    (by simpa only [Real.exp_add] using integrable_exp_mul_tilted_of_oscillation hf hC s a)
  have hcgf : deriv (cgf id ν) a =
      (∫ u, u * Real.exp (a * u + f (s * u)) ∂gaussianReal 0 1) / D := by
    rw [deriv_cgf hmem, mgf, hν, integral_tilted_eq_div, integral_tilted_eq_div]
    simp only [id]
    rw [div_div_div_cancel_right₀ (integral_exp_pos h0).ne', hD]
    congr 1 <;> exact integral_congr_ae (ae_of_all _ fun u => by
      simp only [Real.exp_add, mul_assoc])
  have hfun := funext (log_integral_exp_comp_add_gaussianReal_eq_cgf hf hC hs)
  rw [hfun, hd.deriv, hcgf, integral_tilted_eq_div, h1, hI]
  have hex := (Real.exp_pos (-(a ^ 2 / 2))).ne'
  field_simp
  simp only [mul_comm a, mul_comm s]

/-- **The output denoiser is Lipschitz in the label**: if the log-likelihood `ψ y x` has bounded
oscillation in `x` and is Lipschitz in the label `y`, then the derivative of the smoothed
log-likelihood is Lipschitz in the label, uniformly in the point. -/
theorem exists_lipschitzWith_label_deriv_log_integral_exp_comp_add_gaussianReal {Y : Type*}
    [PseudoMetricSpace Y] (C : ℝ) (K : ℝ≥0) (hs : s ≠ 0) :
    ∃ L : ℝ≥0, ∀ ψ : Y → ℝ → ℝ, (∀ y, Measurable (ψ y)) →
      (∀ y x z, |ψ y x - ψ y z| ≤ C * (1 + |x - z|)) → (∀ x, LipschitzWith K fun y => ψ y x) →
      ∀ x, LipschitzWith L fun y =>
        deriv (fun x => Real.log (∫ ξ, Real.exp (ψ y (x + s * ξ)) ∂gaussianReal 0 1)) x := by
  set M := (∫ u, 2 * Real.exp C * Real.exp ((1 + C * |s|) * |u|) ∂gaussianReal 0 1) /
    ∫ u, Real.exp (-(C * (1 + |s| * |u|))) ∂gaussianReal 0 1 with hM
  have hM0 : 0 ≤ M := div_nonneg (integral_nonneg fun _ => by positivity)
    (integral_nonneg fun _ => (Real.exp_pos _).le)
  refine ⟨(4 * |s|⁻¹ * M * K).toNNReal, fun ψ hψ hC hK x => .of_dist_le_mul fun y y' => ?_⟩
  have hg (w : Y) : Measurable fun u => ψ w (x + u) := (hψ w).comp (measurable_const_add x)
  have hCg (w : Y) (u z : ℝ) : |ψ w (x + u) - ψ w (x + z)| ≤ C * (1 + |u - z|) := by
    simpa only [add_sub_add_left_eq_sub] using hC w (x + u) (x + z)
  set ρ := fun w => (gaussianReal 0 1).tilted fun ξ => ψ w (x + s * ξ) with hρ
  have hmom (w : Y) : ∫ ξ, |ξ| ∂ρ w ≤ M := by
    refine (le_abs_self _).trans (abs_integral_tilted_le_of_oscillation (hg w) (hCg w) s
      (W := fun u => |u|) (by fun_prop) fun u => ?_)
    rw [abs_abs]
    linarith [Real.add_one_le_exp |u|, Real.exp_pos |u|]
  have hi (w : Y) : Integrable (fun ξ => Real.exp (ψ w (x + s * ξ))) (gaussianReal 0 1) := by
    simpa using integrable_exp_mul_tilted_of_oscillation (hg w) (hCg w) s 0
  have hid (w : Y) : Integrable (fun ξ : ℝ => ξ) (ρ w) :=
    (integrable_tilted_iff (hi w) _).2 (integrable_mul_exp_of_oscillation (hg w) (hCg w) s)
  have habs (w : Y) : |∫ ξ, ξ ∂ρ w| ≤ M := abs_integral_le_integral_abs.trans (hmom w)
  have hdiff : |∫ ξ, ξ ∂ρ y - ∫ ξ, ξ ∂ρ y'| ≤ 4 * M * (K * dist y y') := by
    have ht : 0 ≤ (K : ℝ) * dist y y' := by positivity
    rcases le_or_gt ((K : ℝ) * dist y y') (1 / 2) with h | h
    · have hm (w : Y) : Measurable fun ξ => ψ w (x + s * ξ) := (hg w).comp (measurable_const_mul s)
      have key := abs_integral_tilted_sub_integral_tilted_le_mul_integral_abs
        (δ := K * dist y y') (hm y) (hm y') (hi y') (hid y') fun ξ => by
          simpa only [Real.dist_eq] using (hK (x + s * ξ)).dist_le_mul y y'
      have he := Real.abs_exp_sub_one_le (x := 2 * (K * dist y y'))
        (by rw [abs_of_nonneg (by positivity)]; linarith)
      rw [abs_of_nonneg (show (0 : ℝ) ≤ 2 * (K * dist y y') by positivity)] at he
      refine key.trans ((mul_le_mul ((le_abs_self _).trans he) (hmom y')
        (integral_nonneg fun _ => abs_nonneg _) (by positivity)).trans_eq (by ring))
    · refine (abs_sub _ _).trans ((add_le_add (habs y) (habs y')).trans ?_)
      nlinarith
  rw [Real.dist_eq, deriv_log_integral_exp_comp_add_gaussianReal (hψ y) (hC y) hs,
    deriv_log_integral_exp_comp_add_gaussianReal (hψ y') (hC y') hs, ← mul_sub, abs_mul, abs_inv,
    Real.coe_toNNReal _ (by positivity)]
  exact (mul_le_mul_of_nonneg_left hdiff (by positivity)).trans_eq (by ring)

end ProbabilityTheory
