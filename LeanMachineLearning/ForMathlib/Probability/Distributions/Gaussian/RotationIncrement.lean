/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Analysis.Calculus.RotationExpansion
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.StandardVector.DiagonalQuadraticForm
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.StandardVector.GaussianPiLinearForm
import LeanMachineLearning.ForMathlib.Analysis.Calculus.ExpIteratedDeriv
import LeanMachineLearning.ForMathlib.Analysis.Calculus.IteratedDerivBounds
import LeanMachineLearning.ForMathlib.Data.Finset.SumBound
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.NormSubLe
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.StandardVector.InnerPowMoments
import Mathlib.Algebra.Order.Chebyshev

/-!
# The increment of a function of Gaussian fields under a small rotation

Rotate every coordinate of a vector `b : ι → ℝ` by a small angle `θ` towards an independent
standard Gaussian coordinate, up to a common sign `z`: the new field is
`cos θ * b a + sin θ * (z * t a)`. This is how the field of a perceptron changes when one spin `z`
is added, with `θ = arctan (1 / √N)`. Every coordinate has a function `f (τ a)` of a family of
functions of class `C ^ 3` that vanish outside a common ball and have a common bound for their third
derivatives. A finite family of functions with compact support has these bounds. This file controls
the increment
`A t = ∑ a, (f (τ a) (cos θ * b a + sin θ * (z * t a)) - f (τ a) (b a))`, with constants that do not
depend on `τ`, on `b`, on the sign or on the number of coordinates. One function is the case of a
family with one member.

* `exists_forall_abs_le_of_norm_iteratedDeriv_le`: common bounds of `f`, `f'` and `f'' - x f'`.
* `abs_integral_sub_le_of_abs_sub_quadratic_le`: the mean of a function that is close to a
  quadratic polynomial.
* `exists_forall_abs_integral_comp_rotation_sub_le`: the mean of one summand is `O(θ ^ 2)`.
* `exists_forall_abs_integral_sum_rotation_sub_le`: the mean of `A` is `O(card ι * θ ^ 2)`.
* `exists_forall_integral_exp_sum_rotation_sub_le`: the exponential moments of `A` are at most
  `exp (C * card ι * θ ^ 2)`. They stay bounded when `card ι` is of order `θ⁻²`.
* `sq_sum_rotation_sub_le`: the pointwise bound for the error of the second-order expansion.
* `integral_sq_sum_rotation_sub_le`: the mean of this bound, for any functions with the expansion.
* `exists_forall_integral_sq_sum_rotation_sub_le`: `A` is close in mean square to the linear form
  `z * w * ∑ a, f' (b a) * t a` plus the constant `c / 2`, when `w` is close to `θ` and `c` is close
  to `θ ^ 2 * ∑ a, (f'' (b a) - b a * f' (b a))`.
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal Matrix

namespace ProbabilityTheory

/-- Common bounds for the functions of a family, for their derivatives, and for the functions
`f'' - x f'`. The functions are of class `C ^ n` for some `n ≥ 2`, they vanish outside a common
ball, and their `n`-th derivatives have a common bound. The function `f'' - x f'` is the generator
of the Ornstein–Uhlenbeck semigroup applied to `f`. -/
theorem exists_forall_abs_le_of_norm_iteratedDeriv_le {Θ : Type*} {f : Θ → ℝ → ℝ} {R D : ℝ} {n : ℕ}
    (hn : 2 ≤ n) (hf : ∀ θ, ContDiff ℝ n (f θ)) (hR : ∀ θ x, R < ‖x‖ → f θ x = 0)
    (hD : ∀ θ x, ‖iteratedDeriv n (f θ) x‖ ≤ D) :
    ∃ B D₁ D₂ : ℝ, (∀ θ x, |f θ x| ≤ B) ∧
      (∀ θ x, |deriv (f θ) x| ≤ D₁) ∧ 0 ≤ D₂ ∧
        ∀ θ x, |deriv (deriv (f θ)) x - x * deriv (f θ) x| ≤ D₂ := by
  have h0 := fun θ => norm_iteratedDeriv_le_of_forall_lt_norm (hf θ) (hR θ) (hD θ) n.zero_le
  have h1 := fun θ => norm_iteratedDeriv_le_of_forall_lt_norm (hf θ) (hR θ) (hD θ)
    (one_le_two.trans hn)
  have h2 := fun θ => norm_iteratedDeriv_le_of_forall_lt_norm (hf θ) (hR θ) (hD θ) hn
  have hz := fun θ x => iteratedDeriv_eq_zero_of_forall_lt_norm (hR θ) 1 (x := x)
  simp only [iteratedDeriv_succ, iteratedDeriv_zero, iteratedDeriv_one, Real.norm_eq_abs]
    at h0 h1 h2 hz
  refine ⟨_, _, |D * (2 * |R| + 1) ^ (n - 2) + |R| * (D * (2 * |R| + 1) ^ (n - 1))|, h0, h1,
    abs_nonneg _, fun θ x => ((abs_sub _ _).trans (add_le_add (h2 θ x) ?_)).trans (le_abs_self _)⟩
  have h3 := (abs_nonneg _).trans (h1 θ x)
  rw [abs_mul]
  by_cases hx : R < |x|
  · rw [hz θ x hx, abs_zero, mul_zero]; positivity
  · exact mul_le_mul ((not_lt.1 hx).trans (le_abs_self R)) (h1 θ x) (abs_nonneg _) (abs_nonneg _)

/-- If a function is close to a quadratic polynomial, then its mean is close to the mean of the
polynomial. -/
theorem abs_integral_sub_le_of_abs_sub_quadratic_le {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : MemLp (fun w : ℝ => w) 2 μ) {g ε : ℝ → ℝ} (hg : Integrable g μ) (hε : Integrable ε μ)
    (a b c : ℝ) (h : ∀ w, |g w - (a * w + b * w ^ 2 + c)| ≤ ε w) :
    |∫ w, g w ∂μ - (a * ∫ w, w ∂μ + b * ∫ w, w ^ 2 ∂μ + c)| ≤ ∫ w, ε w ∂μ := by
  have h1 : Integrable (fun w : ℝ => a * w) μ := (hμ.integrable one_le_two).const_mul a
  have h2 : Integrable (fun w : ℝ => b * w ^ 2) μ := hμ.integrable_sq.const_mul b
  have h12 : Integrable (fun w : ℝ => a * w + b * w ^ 2) μ := h1.add h2
  have h3 : ∫ w, (a * w + b * w ^ 2 + c) ∂μ = a * ∫ w, w ∂μ + b * ∫ w, w ^ 2 ∂μ + c := by
    rw [integral_add h12 (integrable_const c), integral_add h1 h2, integral_const_mul]
    rw [integral_const_mul, integral_const, probReal_univ, one_smul]
  rw [← h3]
  exact norm_integral_sub_integral_le_of_norm_sub_le hg (h12.add (integrable_const c)) hε
    (ae_of_all _ h)

variable {Θ : Type*} {f : Θ → ℝ → ℝ} {R D : ℝ}

/-- **The mean increment under a small rotation** is of second order, uniformly in the function of
the family, in the point and in the sign: the first-order term is a centred Gaussian. -/
theorem exists_forall_abs_integral_comp_rotation_sub_le (hf : ∀ ϑ, ContDiff ℝ 3 (f ϑ))
    (hR : ∀ ϑ x, R < ‖x‖ → f ϑ x = 0) (hD : ∀ ϑ x, ‖iteratedDeriv 3 (f ϑ) x‖ ≤ D) :
    ∃ C, 0 ≤ C ∧ ∀ ϑ, ∀ θ ∈ Icc (0 : ℝ) 1, ∀ s z : ℝ, z ^ 2 = 1 →
      |∫ w, (f ϑ (Real.cos θ * s + Real.sin θ * (z * w)) - f ϑ s) ∂gaussianReal 0 1| ≤
        C * θ ^ 2 := by
  obtain ⟨C, hC, h⟩ := exists_forall_abs_comp_rotation_sub_le hf hR hD
  obtain ⟨B, -, D, hB, -, hD0, hD⟩ :=
    exists_forall_abs_le_of_norm_iteratedDeriv_le (by norm_num) hf hR hD
  have hM : Integrable (fun w : ℝ => 1 + |w| ^ 3) (gaussianReal 0 1) :=
    (integrable_const 1).add integrable_abs_pow_three_gaussianReal_and_le.1
  have hE : 0 ≤ ∫ w, (1 + |w| ^ 3) ∂gaussianReal 0 1 := integral_nonneg fun w => by positivity
  refine ⟨D / 2 + C * ∫ w, (1 + |w| ^ 3) ∂gaussianReal 0 1, by positivity,
    fun ϑ θ hθ s z hz => ?_⟩
  have hi : Integrable (fun w => f ϑ (Real.cos θ * s + Real.sin θ * (z * w)) - f ϑ s)
      (gaussianReal 0 1) :=
    .of_bound (by have := (hf ϑ).continuous; fun_prop) (B + B) (ae_of_all _ fun w =>
      (norm_sub_le _ _).trans (add_le_add (hB _ _) (hB _ _)))
  have h1 := abs_integral_sub_le_of_abs_sub_quadratic_le (memLp_id_gaussianReal 2) hi
    (hM.const_mul (C * θ ^ 3)) (θ * (z * deriv (f ϑ) s)) (θ ^ 2 / 2 * deriv (deriv (f ϑ)) s)
    (-(θ ^ 2 / 2 * (s * deriv (f ϑ) s))) fun w => by
      have := h ϑ θ hθ s (z * w)
      rw [abs_mul, (sq_eq_sq₀ (abs_nonneg z) zero_le_one).1 (by rw [sq_abs, hz, one_pow]),
        one_mul] at this
      convert this using 2
      linear_combination θ ^ 2 / 2 * deriv (deriv (f ϑ)) s * w ^ 2 * hz
  rw [integral_const_mul, integral_id_gaussianReal, integral_sq_gaussianReal_zero_one] at h1
  have h2 := mul_le_mul_of_nonneg_left (hD ϑ s) (show 0 ≤ θ ^ 2 / 2 by positivity)
  rw [← abs_of_nonneg (show 0 ≤ θ ^ 2 / 2 by positivity), ← abs_mul,
    abs_of_nonneg (show 0 ≤ θ ^ 2 / 2 by positivity)] at h2
  have h3 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one hθ.1 hθ.2 (show 2 ≤ 3 by norm_num)) hC) hE
  have h4 := abs_le.1 h1
  have h5 := abs_le.1 h2
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- For a family of functions `f ϑ` of class `C ^ 3` that vanish outside a common ball, with a
common bound for the third derivatives, the functions `exp (c * f ϑ) - 1` have the same property. -/
private theorem exists_forall_norm_iteratedDeriv_exp_mul_sub_one_le
    (hf : ∀ ϑ, ContDiff ℝ 3 (f ϑ)) (hR : ∀ ϑ x, R < ‖x‖ → f ϑ x = 0)
    (hD : ∀ ϑ x, ‖iteratedDeriv 3 (f ϑ) x‖ ≤ D) (c : ℝ) :
    ∃ C, ∀ ϑ x, ‖iteratedDeriv 3 (fun x => Real.exp (c * f ϑ x) - 1) x‖ ≤ C := by
  have hj (j : ℕ) (hj : j ≤ 3) (ϑ : Θ) (x : ℝ) : ‖iteratedDeriv j (fun x => c * f ϑ x) x‖ ≤
      |c| * (|D| * (2 * |R| + 1) ^ 3) := by
    rw [iteratedDeriv_const_mul_field, norm_mul]
    refine mul_le_mul_of_nonneg_left ((norm_iteratedDeriv_le_of_forall_lt_norm (hf ϑ) (hR ϑ)
      (fun x => (hD ϑ x).trans (le_abs_self D)) hj x).trans ?_) (norm_nonneg c)
    gcongr
    · linarith [abs_nonneg R]
    · exact Nat.sub_le _ _
  obtain ⟨C, -, hC⟩ := exists_norm_iteratedDeriv_exp_comp_le_of_forall_le 3
    (|c| * (|D| * (2 * |R| + 1) ^ 3))
  refine ⟨C * Real.exp (|c| * (|D| * (2 * |R| + 1) ^ 3)), fun ϑ x => ?_⟩
  have h := (hC (fun x => c * f ϑ x) _
    (fun x => (le_abs_self _).trans (by simpa using hj 0 (by norm_num) ϑ x))
    (fun j h3 => (contDiff_const.mul (hf ϑ)).differentiable_iteratedDeriv j (mod_cast h3))
    fun j _ h3 x => hj j h3 ϑ x).2 3 le_rfl x
  rw [iteratedDeriv_eq_iterate] at h ⊢
  rwa [iterate_deriv_sub_const (by norm_num)]

/-- **The mean of a sum of rotation increments** is at most `C |ι| θ²`. The first-order terms
vanish, because the new variables are centered. -/
theorem exists_forall_abs_integral_sum_rotation_sub_le (hf : ∀ θ, ContDiff ℝ 3 (f θ))
    (hR : ∀ θ x, R < ‖x‖ → f θ x = 0) (hD : ∀ θ x, ‖iteratedDeriv 3 (f θ) x‖ ≤ D) :
    ∃ C, 0 ≤ C ∧ ∀ θ ∈ Icc (0 : ℝ) 1, ∀ (ι : Type*) [Fintype ι] (τ : ι → Θ) (b : ι → ℝ) (z : ℝ),
      z ^ 2 = 1 →
      |∫ t : ι → ℝ, ∑ a, (f (τ a) (Real.cos θ * b a + Real.sin θ * (z * t a)) - f (τ a) (b a))
        ∂(Measure.pi fun _ => gaussianReal 0 1)| ≤ C * Fintype.card ι * θ ^ 2 := by
  obtain ⟨C, hC, h⟩ := exists_forall_abs_integral_comp_rotation_sub_le hf hR hD
  obtain ⟨B, -, -, hB, -⟩ :=
    exists_forall_abs_le_of_norm_iteratedDeriv_le (by norm_num) hf hR hD
  refine ⟨C, hC, fun θ hθ ι _ τ b z hz => ?_⟩
  have hc (a : ι) : Continuous fun v =>
      f (τ a) (Real.cos θ * b a + Real.sin θ * (z * v)) - f (τ a) (b a) := by
    have := (hf (τ a)).continuous
    fun_prop
  have hi (a : ι) : Integrable (fun t : ι → ℝ =>
      f (τ a) (Real.cos θ * b a + Real.sin θ * (z * t a)) - f (τ a) (b a))
      (Measure.pi fun _ => gaussianReal 0 1) :=
    .of_bound ((hc a).comp (continuous_apply a)).aestronglyMeasurable (B + B) (ae_of_all _ fun t =>
      (norm_sub_le _ _).trans (add_le_add (hB _ _) (hB _ _)))
  rw [integral_finsetSum _ fun a _ => hi a]
  refine (Finset.abs_sum_le_card_mul_of_abs_le _ fun a => (congrArg abs (integral_comp_eval
    (μ := fun _ : ι => gaussianReal 0 1) (hc a).aestronglyMeasurable)).trans_le
      (h (τ a) θ hθ (b a) z hz)).trans_eq (by ring)

/-- **The exponential moments of the total increment** under a small rotation of independent
coordinates, where the coordinate `a` has the function `f (τ a)` of the family, are at most
`exp (C * card ι * θ ^ 2)`. -/
theorem exists_forall_integral_exp_sum_rotation_sub_le (hf : ∀ θ, ContDiff ℝ 3 (f θ))
    (hR : ∀ θ x, R < ‖x‖ → f θ x = 0) (hD : ∀ θ x, ‖iteratedDeriv 3 (f θ) x‖ ≤ D) (c : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ θ ∈ Icc (0 : ℝ) 1, ∀ (ι : Type*) [Fintype ι] (τ : ι → Θ) (b : ι → ℝ) (z : ℝ),
      z ^ 2 = 1 →
      ∫ t : ι → ℝ, Real.exp (c * ∑ a, (f (τ a) (Real.cos θ * b a + Real.sin θ * (z * t a)) - f (τ a)
        (b a)))
        ∂(Measure.pi fun _ => gaussianReal 0 1) ≤ Real.exp (C * Fintype.card ι * θ ^ 2) := by
  obtain ⟨B, -, -, hB, -⟩ :=
    exists_forall_abs_le_of_norm_iteratedDeriv_le (by norm_num) hf hR hD
  obtain ⟨D', hD'⟩ := exists_forall_norm_iteratedDeriv_exp_mul_sub_one_le hf hR hD c
  obtain ⟨C, hC, h⟩ := exists_forall_abs_integral_comp_rotation_sub_le (R := R)
    (f := fun ϑ x => Real.exp (c * f ϑ x) - 1) (fun ϑ => by have := hf ϑ; fun_prop)
    (fun ϑ x hx => by simp [hR ϑ x hx]) hD'
  refine ⟨Real.exp (|c| * B) * C, by positivity, fun θ hθ ι _ τ b z hz => ?_⟩
  simp only [Finset.mul_sum, Real.exp_sum]
  rw [integral_fintype_prod_eq_prod (fun a x => Real.exp (c *
    (f (τ a) (Real.cos θ * b a + Real.sin θ * (z * x)) - f (τ a) (b a))))]
  have h1 (a : ι) : ∫ x, Real.exp (c * (f (τ a) (Real.cos θ * b a + Real.sin θ * (z * x)) - f (τ a)
      (b a))) ∂gaussianReal 0 1 ≤ Real.exp (Real.exp (|c| * B) * C * θ ^ 2) := by
    have h2 := (abs_le.1 (h (τ a) θ hθ (b a) z hz)).2
    have hcB (x : ℝ) : |c * f (τ a) x| ≤ |c| * B := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hB _ _) (abs_nonneg _)
    have hi : Integrable (fun x => Real.exp (c * f (τ a) (Real.cos θ * b a + Real.sin θ * (z * x))))
        (gaussianReal 0 1) :=
      .of_bound (by have := (hf (τ a)).continuous; fun_prop) (Real.exp (|c| * B))
        (ae_of_all _ fun x => by
          rw [Real.norm_eq_abs, Real.abs_exp]
          exact Real.exp_le_exp.2 ((le_abs_self _).trans (hcB _)))
    simp only [sub_sub_sub_cancel_right] at h2
    rw [integral_sub hi (integrable_const _), integral_const, probReal_univ, one_smul] at h2
    have h3 : ∫ x, Real.exp (c * (f (τ a) (Real.cos θ * b a + Real.sin θ * (z * x)) - f (τ a)
        (b a))) ∂gaussianReal 0 1 = Real.exp (-(c * f (τ a) (b a))) * ∫ x,
          Real.exp (c * f (τ a) (Real.cos θ * b a + Real.sin θ * (z * x))) ∂gaussianReal 0 1 := by
      rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      simp only [← Real.exp_add]
      congr 1; ring
    have h4 : Real.exp (-(c * f (τ a) (b a))) ≤ Real.exp (|c| * B) :=
      Real.exp_le_exp.2 ((neg_le_abs _).trans (hcB _))
    rw [h3]
    calc _ ≤ Real.exp (-(c * f (τ a) (b a))) * (Real.exp (c * f (τ a) (b a)) + C * θ ^ 2) :=
          mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
      _ = 1 + Real.exp (-(c * f (τ a) (b a))) * (C * θ ^ 2) := by
          rw [mul_add, ← Real.exp_add, neg_add_cancel, Real.exp_zero]
      _ ≤ Real.exp (|c| * B) * C * θ ^ 2 + 1 := by
          have : 0 ≤ C * θ ^ 2 := by positivity
          nlinarith [mul_le_mul_of_nonneg_right h4 this]
      _ ≤ _ := Real.add_one_le_exp _
  refine (Finset.prod_le_prod₀ (fun a _ => integral_nonneg fun _ => (Real.exp_pos _).le)
    fun a _ => h1 a).trans_eq ?_
  rw [Finset.prod_const, Finset.card_univ, ← Real.exp_natCast_mul]
  congr 1; ring

/-- **The square of the error of the second-order expansion of the total increment** is at most four
squares: the cubic remainder, the change of `θ` into `w`, the fluctuation of the quadratic term, and
the difference between its mean and `c / 2`. Each coordinate has its own function
`f a`. The functions `f₁ a` and `f₂ a` replace the derivatives of `f a`; only the expansion `h` is
used. -/
theorem sq_sum_rotation_sub_le {ι : Type*} [Fintype ι] {f f₁ f₂ : ι → ℝ → ℝ} {C θ : ℝ}
    (h : ∀ a s x, |f a (Real.cos θ * s + Real.sin θ * x) - f a s - θ * (x * f₁ a s) -
      θ ^ 2 / 2 * (x ^ 2 * f₂ a s - s * f₁ a s)| ≤ C * θ ^ 3 * (1 + |x| ^ 3))
    (b t : ι → ℝ) {z : ℝ} (w c : ℝ) (hz : z ^ 2 = 1) :
    (∑ a, (f a (Real.cos θ * b a + Real.sin θ * (z * t a)) - f a (b a)) -
      (z * (w * ((fun a => f₁ a (b a)) ⬝ᵥ t)) + c / 2)) ^ 2 ≤
      4 * (Fintype.card ι * ∑ a, C ^ 2 * θ ^ 6 * (1 + |t a| ^ 3) ^ 2) +
        4 * ((θ - w) ^ 2 * (((fun a => f₁ a (b a)) ⬝ᵥ t) * ((fun a => f₁ a (b a)) ⬝ᵥ t))) +
        4 * (∑ a, θ ^ 2 / 2 * f₂ a (b a) * (t a ^ 2 - 1)) ^ 2 +
          (θ ^ 2 * ∑ a, (f₂ a (b a) - b a * f₁ a (b a)) - c) ^ 2 := by
  have habs (x : ℝ) : |z * x| = |x| := by
    rw [abs_mul, show |z| = 1 by
      rw [← sq_eq_sq₀ (abs_nonneg z) zero_le_one, sq_abs, hz, one_pow], one_mul]
  let r : ι → ℝ := fun a => f a (Real.cos θ * b a + Real.sin θ * (z * t a)) - f a (b a) -
    θ * (z * t a * f₁ a (b a)) -
      θ ^ 2 / 2 * ((z * t a) ^ 2 * f₂ a (b a) - b a * f₁ a (b a))
  have hr (a : ι) : r a ^ 2 ≤ C ^ 2 * θ ^ 6 * (1 + |t a| ^ 3) ^ 2 := by
    have := h a (b a) (z * t a)
    rw [habs] at this
    calc r a ^ 2 ≤ (C * θ ^ 3 * (1 + |t a| ^ 3)) ^ 2 :=
          sq_le_sq' (abs_le.1 this).1 (abs_le.1 this).2
      _ = _ := by ring
  have h1 : (∑ a, r a) ^ 2 ≤ Fintype.card ι * ∑ a, C ^ 2 * θ ^ 6 * (1 + |t a| ^ 3) ^ 2 := by
    refine sq_sum_le_card_mul_sum_sq.trans ?_
    rw [Finset.card_univ]
    gcongr with a
    exact hr a
  have h2 : ∑ a, (f a (Real.cos θ * b a + Real.sin θ * (z * t a)) - f a (b a)) -
      (z * (w * ((fun a => f₁ a (b a)) ⬝ᵥ t)) + c / 2) =
      ∑ a, r a + (θ - w) * (z * ((fun a => f₁ a (b a)) ⬝ᵥ t)) +
        ∑ a, θ ^ 2 / 2 * f₂ a (b a) * (t a ^ 2 - 1) +
          (θ ^ 2 * ∑ a, (f₂ a (b a) - b a * f₁ a (b a)) - c) / 2 := by
    have h3 : ∑ a, r a = ∑ a, (f a (Real.cos θ * b a + Real.sin θ * (z * t a)) - f a (b a)) -
        θ * (z * ((fun a => f₁ a (b a)) ⬝ᵥ t)) - ∑ a, θ ^ 2 / 2 * f₂ a (b a) * (t a ^ 2 - 1) -
          θ ^ 2 / 2 * ∑ a, (f₂ a (b a) - b a * f₁ a (b a)) := by
      simp only [r, dotProduct, Finset.mul_sum, ← Finset.sum_sub_distrib, mul_pow, hz]
      exact Finset.sum_congr rfl fun a _ => by ring
    rw [h3]; ring
  have h4 : (z * ((fun a => f₁ a (b a)) ⬝ᵥ t)) ^ 2 =
      ((fun a => f₁ a (b a)) ⬝ᵥ t) * ((fun a => f₁ a (b a)) ⬝ᵥ t) := by rw [mul_pow, hz]; ring
  rw [h2]
  set K := θ ^ 2 * ∑ a, (f₂ a (b a) - b a * f₁ a (b a)) - c
  set x₁ := ∑ a, r a
  set x₂ := (θ - w) * (z * ((fun a => f₁ a (b a)) ⬝ᵥ t)) with hx₂
  set x₃ := ∑ a, θ ^ 2 / 2 * f₂ a (b a) * (t a ^ 2 - 1)
  have h5 : x₂ ^ 2 =
      (θ - w) ^ 2 * (((fun a => f₁ a (b a)) ⬝ᵥ t) * ((fun a => f₁ a (b a)) ⬝ᵥ t)) := by
    rw [hx₂, mul_pow, h4]
  rw [← h5]
  linarith [sq_nonneg (x₁ - x₂), sq_nonneg (x₁ - x₃), sq_nonneg (x₁ - K / 2),
    sq_nonneg (x₂ - x₃), sq_nonneg (x₂ - K / 2), sq_nonneg (x₃ - K / 2)]

/-- The total increment under a rotation has moments of all orders if the functions are continuous
and have a common bound. -/
theorem memLp_sum_rotation_sub {ι : Type*} [Fintype ι] {μ : Measure (ι → ℝ)} [IsFiniteMeasure μ]
    {f : ι → ℝ → ℝ} (hf : ∀ a, Continuous (f a)) {B : ℝ} (hB : ∀ a x, |f a x| ≤ B) (θ z : ℝ)
    (b : ι → ℝ) (p : ℝ≥0∞) :
    MemLp (fun t : ι → ℝ => ∑ a, (f a (Real.cos θ * b a + Real.sin θ * (z * t a)) - f a (b a)))
      p μ := by
  have hc : Continuous fun t : ι → ℝ =>
      ∑ a, (f a (Real.cos θ * b a + Real.sin θ * (z * t a)) - f a (b a)) := by fun_prop
  exact .of_bound hc.aestronglyMeasurable (∑ _ : ι, (B + B)) (ae_of_all _ fun t =>
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ =>
      (norm_sub_le _ _).trans (add_le_add (hB _ _) (hB _ _))))

/-- **The mean square of the error of the second-order expansion** for standard Gaussian
coordinates. This is the mean of `sq_sum_rotation_sub_le`. -/
theorem integral_sq_sum_rotation_sub_le {ι : Type*} [Fintype ι] {f f₁ f₂ : ι → ℝ → ℝ} {C θ : ℝ}
    (h : ∀ a s x, |f a (Real.cos θ * s + Real.sin θ * x) - f a s - θ * (x * f₁ a s) -
      θ ^ 2 / 2 * (x ^ 2 * f₂ a s - s * f₁ a s)| ≤ C * θ ^ 3 * (1 + |x| ^ 3))
    (b : ι → ℝ) {z : ℝ} (w c : ℝ) (hz : z ^ 2 = 1)
    (hmem : MemLp (fun t : ι → ℝ => ∑ a, (f a (Real.cos θ * b a + Real.sin θ * (z * t a)) -
      f a (b a)) - (z * (w * ((fun a => f₁ a (b a)) ⬝ᵥ t)) + c / 2)) 2
        (Measure.pi fun _ => gaussianReal 0 1)) :
    ∫ t : ι → ℝ, (∑ a, (f a (Real.cos θ * b a + Real.sin θ * (z * t a)) - f a (b a)) -
      (z * (w * ((fun a => f₁ a (b a)) ⬝ᵥ t)) + c / 2)) ^ 2
        ∂(Measure.pi fun _ => gaussianReal 0 1) ≤
      4 * (Fintype.card ι * (Fintype.card ι *
        (C ^ 2 * θ ^ 6 * ∫ x : ℝ, (1 + |x| ^ 3) ^ 2 ∂gaussianReal 0 1))) +
        4 * ((θ - w) ^ 2 * ∑ a, f₁ a (b a) ^ 2) +
        4 * (2 * ∑ a, (θ ^ 2 / 2 * f₂ a (b a)) ^ 2) +
          (θ ^ 2 * ∑ a, (f₂ a (b a) - b a * f₁ a (b a)) - c) ^ 2 := by
  have hpow (n : ℕ) : MemLp (fun x : ℝ => |x| ^ n) 2 (gaussianReal 0 1) := by
    refine (memLp_two_iff_integrable_sq (by fun_prop)).2 ?_
    simpa [← pow_mul] using
      (memLp_id_gaussianReal (μ := 0) (v := 1) (n * 2 : ℕ)).integrable_norm_pow'
  have heval (a : ι) := measurePreserving_eval (fun _ : ι => gaussianReal 0 1) a
  have hi1 (a : ι) : Integrable (fun t : ι → ℝ => C ^ 2 * θ ^ 6 * (1 + |t a| ^ 3) ^ 2)
      (Measure.pi fun _ => gaussianReal 0 1) :=
    ((heval a).integrable_comp_of_integrable
      ((memLp_const 1).add (hpow 3)).integrable_sq).const_mul _
  have hi3 : Integrable (fun t : ι → ℝ => (∑ a, θ ^ 2 / 2 * f₂ a (b a) * (t a ^ 2 - 1)) ^ 2)
      (Measure.pi fun _ => gaussianReal 0 1) := by
    refine MemLp.integrable_sq (memLp_finsetSum _ fun a _ => ?_)
    have h1 := hpow 2
    simp only [sq_abs] at h1
    exact ((h1.sub (memLp_const 1)).comp_measurePreserving (heval a)).const_mul _
  have hS1 := ((integrable_finsetSum Finset.univ fun a _ => hi1 a).const_mul
    (Fintype.card ι : ℝ)).const_mul 4
  have hS2 := ((integrable_dotProduct_mul_dotProduct_pi_gaussianReal (fun a => f₁ a (b a))
    fun a => f₁ a (b a)).const_mul ((θ - w) ^ 2)).const_mul 4
  have hS3 := hi3.const_mul 4
  refine (integral_mono hmem.integrable_sq (((hS1.add hS2).add hS3).add (integrable_const _))
    fun t => sq_sum_rotation_sub_le h b t w c hz).trans_eq ?_
  rw [integral_add' ((hS1.add hS2).add hS3) (integrable_const _), integral_add' (hS1.add hS2) hS3,
    integral_add' hS1 hS2]
  simp only [integral_const_mul, integral_const, probReal_univ, one_smul]
  rw [integral_finsetSum _ fun a _ => hi1 a, integral_dotProduct_mul_dotProduct_pi_gaussianReal,
    integral_sq_sum_mul_sq_sub_one_pi_gaussianReal]
  have h7 (a : ι) := integral_comp_eval (μ := fun _ : ι => gaussianReal 0 1) (i := a)
    (f := fun x : ℝ => (1 + |x| ^ 3) ^ 2) (by fun_prop)
  simp only [integral_const_mul, h7, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, dotProduct,
    sq (f₁ _ _)]

/-- **The second-order expansion of the total increment, in mean square.** The
coordinate `a` has the function `f (τ a)` of the family. The increment is the linear form
`z * w * ∑ a, f (τ a)' (b a) * t a` plus the constant `c / 2`, up to three errors that vanish
when `card ι` is of order `θ⁻²` and `w` is close to `θ`, and a last one that compares `c` with the
empirical second-order coefficient. The last square is the only error that depends on `b`. -/
theorem exists_forall_integral_sq_sum_rotation_sub_le (hf : ∀ θ, ContDiff ℝ 3 (f θ))
    (hR : ∀ θ x, R < ‖x‖ → f θ x = 0) (hD : ∀ θ x, ‖iteratedDeriv 3 (f θ) x‖ ≤ D) :
    ∃ C, 0 ≤ C ∧ ∀ θ ∈ Icc (0 : ℝ) 1, ∀ (ι : Type*)
      [Fintype ι] (τ : ι → Θ) (b : ι → ℝ) (z w c : ℝ), z ^ 2 = 1 →
      MemLp (fun t : ι → ℝ => ∑ a, (f (τ a) (Real.cos θ * b a + Real.sin θ * (z * t a)) - f (τ a)
        (b a)) - (z * (w * ((fun a => deriv (f (τ a)) (b a)) ⬝ᵥ t)) + c / 2)) 2
          (Measure.pi fun _ => gaussianReal 0 1) ∧
      ∫ t : ι → ℝ, (∑ a, (f (τ a) (Real.cos θ * b a + Real.sin θ * (z * t a)) - f (τ a) (b a)) -
        (z * (w * ((fun a => deriv (f (τ a)) (b a)) ⬝ᵥ t)) + c / 2)) ^ 2
          ∂(Measure.pi fun _ => gaussianReal 0 1) ≤
        C * (Fintype.card ι * θ ^ 4 + Fintype.card ι ^ 2 * θ ^ 6 + Fintype.card ι * (θ - w) ^ 2) +
          (θ ^ 2 * ∑ a, (deriv (deriv (f (τ a))) (b a) - b a * deriv (f (τ a)) (b a)) - c) ^ 2 := by
  obtain ⟨C, hC, h⟩ := exists_forall_abs_comp_rotation_sub_le hf hR hD
  have hB := fun ϑ => norm_iteratedDeriv_le_of_forall_lt_norm (hf ϑ) (hR ϑ) (hD ϑ) (Nat.zero_le 3)
  have hD₁ := fun ϑ => norm_iteratedDeriv_le_of_forall_lt_norm (hf ϑ) (hR ϑ) (hD ϑ) (j := 1)
    (by norm_num)
  have hD₂ := fun ϑ => norm_iteratedDeriv_le_of_forall_lt_norm (hf ϑ) (hR ϑ) (hD ϑ) (j := 2)
    (by norm_num)
  simp only [iteratedDeriv_succ, iteratedDeriv_zero, Real.norm_eq_abs] at hB hD₁ hD₂
  set D₁ := D * (2 * |R| + 1) ^ (3 - 1)
  set D₂ := D * (2 * |R| + 1) ^ (3 - 2)
  set E := ∫ w : ℝ, (1 + |w| ^ 3) ^ 2 ∂gaussianReal 0 1
  have hE0 : 0 ≤ E := integral_nonneg fun w => sq_nonneg _
  refine ⟨4 * (C ^ 2 * E + D₁ ^ 2 + D₂ ^ 2), by positivity, fun θ hθ ι _ τ b z w c hz => ?_⟩
  have hmem := (memLp_sum_rotation_sub (μ := Measure.pi fun _ : ι => gaussianReal 0 1)
    (fun a => (hf (τ a)).continuous) (fun a => hB (τ a)) θ z b 2).sub
      ((((memLp_dotProduct_pi_gaussianReal fun a => deriv (f (τ a)) (b a)).const_mul w).const_mul
        z).add (memLp_const (c / 2)))
  refine ⟨hmem, (integral_sq_sum_rotation_sub_le (f := fun a => f (τ a))
    (f₁ := fun a => deriv (f (τ a))) (f₂ := fun a => deriv (deriv (f (τ a))))
    (fun a => h (τ a) θ hθ) b w c hz hmem).trans ?_⟩
  have h8 : ∑ a, deriv (f (τ a)) (b a) ^ 2 ≤ Fintype.card ι * D₁ ^ 2 :=
    (Finset.sum_le_card_nsmul _ _ (D₁ ^ 2) fun a _ =>
      sq_le_sq' (abs_le.1 (hD₁ _ _)).1 (abs_le.1 (hD₁ _ _)).2).trans_eq (by simp)
  have h9 : ∑ a, (θ ^ 2 / 2 * deriv (deriv (f (τ a))) (b a)) ^ 2 ≤
      Fintype.card ι * (θ ^ 4 / 4 * D₂ ^ 2) := by
    refine (Finset.sum_le_card_nsmul _ _ (θ ^ 4 / 4 * D₂ ^ 2) fun a _ => ?_).trans_eq (by simp)
    have := sq_le_sq' (abs_le.1 (hD₂ (τ a) (b a))).1 (abs_le.1 (hD₂ (τ a) (b a))).2
    calc _ = θ ^ 4 / 4 * deriv (deriv (f (τ a))) (b a) ^ 2 := by ring
      _ ≤ _ := by gcongr
  have h10 := mul_le_mul_of_nonneg_left h8 (sq_nonneg (θ - w))
  have hm : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  have e1 : 0 ≤ (Fintype.card ι : ℝ) * θ ^ 4 * (C ^ 2 * E + D₁ ^ 2) := by positivity
  have e2 : 0 ≤ (Fintype.card ι : ℝ) ^ 2 * θ ^ 6 * (D₂ ^ 2 + D₁ ^ 2) := by positivity
  have e3 : 0 ≤ (Fintype.card ι : ℝ) * (θ - w) ^ 2 * (C ^ 2 * E + D₂ ^ 2) := by positivity
  have e4 : 0 ≤ (Fintype.card ι : ℝ) * θ ^ 4 * D₂ ^ 2 := by positivity
  nlinarith

end ProbabilityTheory
