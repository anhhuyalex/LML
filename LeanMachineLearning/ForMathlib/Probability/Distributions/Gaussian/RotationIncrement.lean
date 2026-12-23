/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Order.FiniteCommonBound
public import LeanMachineLearning.ForMathlib.Analysis.Calculus.RotationExpansion
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.DiagonalQuadraticForm
public import LeanMachineLearning.ForMathlib.Probability.Moments.GaussianPiLinearForm
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.InnerPowMoments
import Mathlib.Algebra.Order.Chebyshev

/-!
# The increment of a function of Gaussian fields under a small rotation

Rotate every coordinate of a vector `b : ι → ℝ` by a small angle `θ` towards an independent
standard Gaussian coordinate, up to a common sign `z`: the new field is
`cos θ * b a + sin θ * (z * t a)`. This is how the field of a perceptron changes when one spin `z`
is added, with `θ = arctan (1 / √N)`. Every coordinate has a function `f (τ a)` of a finite family
of compactly supported functions of class `C ^ 3`. This file controls the increment
`A t = ∑ a, (f (τ a) (cos θ * b a + sin θ * (z * t a)) - f (τ a) (b a))`, with constants that do not
depend on `τ`, on `b`, on the sign or on the number of coordinates. One function is the case of a
family with one member.

* `HasCompactSupport.exists_forall_abs_deriv_deriv_sub_mul_deriv_le`: `f'' - x f'` is bounded.
* `exists_forall_abs_le_of_contDiff_two`: common bounds of `f`, `f'` and `f'' - x f'` for a finite
  family.
* `exists_forall_abs_integral_comp_rotation_sub_le`: the mean of one summand is `O(θ ^ 2)`.
* `exists_forall_integral_exp_sum_rotation_sub_le`: the exponential moments of `A` are at most
  `exp (C * card ι * θ ^ 2)`. They stay bounded when `card ι` is of order `θ⁻²`.
* `sq_sum_rotation_sub_le`: the pointwise bound for the error of the second-order expansion.
* `exists_forall_integral_sq_sum_rotation_sub_le`: `A` is close in mean square to the linear form
  `z * w * ∑ a, f' (b a) * t a` plus the constant `c / 2`, when `w` is close to `θ` and `c` is close
  to `θ ^ 2 * ∑ a, (f'' (b a) - b a * f' (b a))`.
-/

@[expose] public section

open MeasureTheory Set
open scoped Matrix

/-- For a function of class `C ^ 2` with compact support, `f'' - x f'` is bounded. This is the
generator of the Ornstein–Uhlenbeck semigroup applied to `f`. -/
theorem HasCompactSupport.exists_forall_abs_deriv_deriv_sub_mul_deriv_le {f : ℝ → ℝ}
    (hfc : HasCompactSupport f) (hf : ContDiff ℝ 2 f) :
    ∃ D, ∀ x, |deriv (deriv f) x - x * deriv f x| ≤ D := by
  have h1 : ContDiff ℝ 1 (deriv f) := (contDiff_succ_iff_deriv (n := 1).1 hf).2.2
  exact (hfc.deriv.deriv.sub (hfc.deriv.mul_left (f := fun x : ℝ => x))).exists_bound_of_continuous
    ((h1.continuous_deriv le_rfl).sub (continuous_id.mul h1.continuous))

namespace ProbabilityTheory

/-- Common bounds for a finite family of twice continuously differentiable functions with compact
support, for their derivatives, and for the functions `f'' - x f'`. -/
theorem exists_forall_abs_le_of_contDiff_two {Θ : Type*} [Finite Θ] {f : Θ → ℝ → ℝ}
    (hf : ∀ θ, ContDiff ℝ 2 (f θ)) (hfc : ∀ θ, HasCompactSupport (f θ)) :
    ∃ B D₁ D₂ : ℝ, (∀ θ x, |f θ x| ≤ B) ∧
      (∀ θ x, |deriv (f θ) x| ≤ D₁) ∧ 0 ≤ D₂ ∧
        ∀ θ x, |deriv (deriv (f θ)) x - x * deriv (f θ) x| ≤ D₂ := by
  obtain ⟨B, hB⟩ := Finite.exists_forall_forall_le (g := fun θ x => |f θ x|) fun θ =>
    (hfc θ).exists_bound_of_continuous (hf θ).continuous
  obtain ⟨D₁, hD₁⟩ := Finite.exists_forall_forall_le (g := fun θ x => |deriv (f θ) x|) fun θ =>
    (hfc θ).deriv.exists_bound_of_continuous ((hf θ).continuous_deriv (by norm_num))
  obtain ⟨D₂, hD₂0, hD₂⟩ := Finite.exists_ge_forall_forall_le (c := (0 : ℝ))
    (g := fun θ x => |deriv (deriv (f θ)) x - x * deriv (f θ) x|) fun θ =>
      (hfc θ).exists_forall_abs_deriv_deriv_sub_mul_deriv_le (hf θ)
  exact ⟨B, D₁, D₂, hB, hD₁, hD₂0, hD₂⟩

variable {f : ℝ → ℝ}

/-- **The mean increment under a small rotation** is of second order, uniformly in the point and in
the sign: the first-order term is a centred Gaussian. -/
theorem exists_forall_abs_integral_comp_rotation_sub_le (hf : ContDiff ℝ 3 f)
    (hfc : HasCompactSupport f) : ∃ C, 0 ≤ C ∧ ∀ θ ∈ Icc (0 : ℝ) 1, ∀ s z : ℝ, z ^ 2 = 1 →
      |∫ w, (f (Real.cos θ * s + Real.sin θ * (z * w)) - f s) ∂gaussianReal 0 1| ≤ C * θ ^ 2 := by
  obtain ⟨C, hC, h⟩ := exists_forall_abs_comp_rotation_sub_le hf hfc
  obtain ⟨B, hB⟩ := hfc.exists_bound_of_continuous hf.continuous
  obtain ⟨D, hD⟩ := hfc.exists_forall_abs_deriv_deriv_sub_mul_deriv_le (hf.of_le (by norm_num))
  simp only [Real.norm_eq_abs] at hB
  have h1 : Integrable (fun w : ℝ => w) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal 1).integrable (by norm_num)
  have h2 : Integrable (fun w : ℝ => w ^ 2) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal 2).integrable_sq
  have h3 := integrable_abs_pow_three_gaussianReal_and_le.1
  refine ⟨D / 2 + C * ∫ w, (1 + |w| ^ 3) ∂gaussianReal 0 1, ?_, fun θ hθ s z hz => ?_⟩
  · have := (abs_nonneg _).trans (hD 0)
    have : 0 ≤ ∫ w, (1 + |w| ^ 3) ∂gaussianReal 0 1 := integral_nonneg fun w => by positivity
    positivity
  have habs (w : ℝ) : |z * w| = |w| := by
    rw [abs_mul, show |z| = 1 by
      rw [← sq_eq_sq₀ (abs_nonneg z) zero_le_one, sq_abs, hz, one_pow], one_mul]
  have hi1 : Integrable (fun w => f (Real.cos θ * s + Real.sin θ * (z * w)) - f s)
      (gaussianReal 0 1) :=
    .of_bound (by have := hf.continuous; fun_prop) (B + B) (ae_of_all _ fun w =>
      (norm_sub_le _ _).trans (add_le_add (hB _) (hB _)))
  have hA : Integrable (fun w => θ * (z * w * deriv f s)) (gaussianReal 0 1) :=
    ((h1.const_mul z).mul_const _).const_mul θ
  have hB' : Integrable (fun w => (z * w) ^ 2 * deriv (deriv f) s - s * deriv f s)
      (gaussianReal 0 1) := by
    simp only [mul_pow]
    exact ((h2.const_mul _).mul_const _).sub (integrable_const _)
  have hi2 : Integrable (fun w => θ * (z * w * deriv f s) +
      θ ^ 2 / 2 * ((z * w) ^ 2 * deriv (deriv f) s - s * deriv f s)) (gaussianReal 0 1) :=
    hA.add (hB'.const_mul (θ ^ 2 / 2))
  have hval : ∫ w, (θ * (z * w * deriv f s) +
      θ ^ 2 / 2 * ((z * w) ^ 2 * deriv (deriv f) s - s * deriv f s)) ∂gaussianReal 0 1 =
      θ ^ 2 / 2 * (deriv (deriv f) s - s * deriv f s) := by
    rw [integral_add hA (hB'.const_mul _), integral_const_mul, integral_mul_const,
      integral_const_mul, integral_id_gaussianReal, integral_const_mul]
    simp only [mul_pow, hz, one_mul]
    rw [integral_sub (h2.mul_const _) (integrable_const _), integral_mul_const,
      integral_sq_gaussianReal_zero_one]
    simp
  have hr : |∫ w, (f (Real.cos θ * s + Real.sin θ * (z * w)) - f s) ∂gaussianReal 0 1 -
      θ ^ 2 / 2 * (deriv (deriv f) s - s * deriv f s)| ≤
      C * θ ^ 3 * ∫ w, (1 + |w| ^ 3) ∂gaussianReal 0 1 := by
    rw [← hval, ← integral_sub hi1 hi2, ← integral_const_mul]
    refine (abs_integral_le_integral_abs).trans (integral_mono (hi1.sub hi2).abs (by fun_prop)
      fun w => ?_)
    have := h θ hθ s (z * w)
    rw [habs] at this
    convert this using 2
    ring
  have h4 : |θ ^ 2 / 2 * (deriv (deriv f) s - s * deriv f s)| ≤ θ ^ 2 * (D / 2) := by
    rw [abs_mul, abs_of_nonneg (by positivity)]
    have := hD s
    nlinarith [sq_nonneg θ]
  have h5 : C * θ ^ 3 * ∫ w, (1 + |w| ^ 3) ∂gaussianReal 0 1 ≤
      C * θ ^ 2 * ∫ w, (1 + |w| ^ 3) ∂gaussianReal 0 1 := by
    have : 0 ≤ ∫ w, (1 + |w| ^ 3) ∂gaussianReal 0 1 := integral_nonneg fun w => by positivity
    gcongr ?_ * _
    gcongr C * ?_
    exact pow_le_pow_of_le_one hθ.1 hθ.2 (by norm_num)
  have h6 := abs_le.1 hr
  have h7 := abs_le.1 h4
  exact abs_le.2 ⟨by linarith, by linarith⟩

variable {Θ : Type*} [Finite Θ] {f : Θ → ℝ → ℝ}

/-- **The exponential moments of the total increment** under a small rotation of independent
coordinates, where the coordinate `a` has the function `f (τ a)` of a finite family, are at most
`exp (C * card ι * θ ^ 2)`. -/
theorem exists_forall_integral_exp_sum_rotation_sub_le (hf : ∀ θ, ContDiff ℝ 3 (f θ))
    (hfc : ∀ θ, HasCompactSupport (f θ)) (c : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ θ ∈ Icc (0 : ℝ) 1, ∀ (ι : Type*) [Fintype ι] (τ : ι → Θ) (b : ι → ℝ) (z : ℝ),
      z ^ 2 = 1 →
      ∫ t : ι → ℝ, Real.exp (c * ∑ a, (f (τ a) (Real.cos θ * b a + Real.sin θ * (z * t a)) - f (τ a)
        (b a)))
        ∂(Measure.pi fun _ => gaussianReal 0 1) ≤ Real.exp (C * Fintype.card ι * θ ^ 2) := by
  obtain ⟨B, hB⟩ := Finite.exists_forall_forall_le (g := fun θ x => |f θ x|) fun θ =>
    (hfc θ).exists_bound_of_continuous (hf θ).continuous
  obtain ⟨C, hC, h⟩ := Finite.exists_ge_forall_of_monotone (c := (0 : ℝ)) (Q := fun ϑ C =>
      ∀ θ ∈ Icc (0 : ℝ) 1, ∀ s z : ℝ, z ^ 2 = 1 → |∫ w, (Real.exp (c * f ϑ (Real.cos θ * s +
        Real.sin θ * (z * w))) - 1 - (Real.exp (c * f ϑ s) - 1)) ∂gaussianReal 0 1| ≤ C * θ ^ 2)
    (fun ϑ C C' hCC h θ hθ s z hz => (h θ hθ s z hz).trans (by gcongr)) fun ϑ => by
      have := hf ϑ
      obtain ⟨C, -, h⟩ := exists_forall_abs_integral_comp_rotation_sub_le
        (f := fun x => Real.exp (c * f ϑ x) - 1) (by fun_prop)
        ((hfc ϑ).comp_left (g := fun y => Real.exp (c * y) - 1) (by simp))
      exact ⟨C, h⟩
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
  nlinarith [sq_nonneg (x₁ - x₂), sq_nonneg (x₁ - x₃), sq_nonneg (x₁ - K / 2),
    sq_nonneg (x₂ - x₃), sq_nonneg (x₂ - K / 2), sq_nonneg (x₃ - K / 2)]

/-- **The second-order expansion of the total increment, in mean square.** The
coordinate `a` has the function `f (τ a)` of a finite family. The increment is the linear form
`z * w * ∑ a, f (τ a)' (b a) * t a` plus the constant `c / 2`, up to three errors that vanish
when `card ι` is of order `θ⁻²` and `w` is close to `θ`, and a last one that compares `c` with the
empirical second-order coefficient. The last square is the only error that depends on `b`. -/
theorem exists_forall_integral_sq_sum_rotation_sub_le (hf : ∀ θ, ContDiff ℝ 3 (f θ))
    (hfc : ∀ θ, HasCompactSupport (f θ)) : ∃ C, 0 ≤ C ∧ ∀ θ ∈ Icc (0 : ℝ) 1, ∀ (ι : Type*)
      [Fintype ι] (τ : ι → Θ) (b : ι → ℝ) (z w c : ℝ), z ^ 2 = 1 →
      MemLp (fun t : ι → ℝ => ∑ a, (f (τ a) (Real.cos θ * b a + Real.sin θ * (z * t a)) - f (τ a)
        (b a)) - (z * (w * ((fun a => deriv (f (τ a)) (b a)) ⬝ᵥ t)) + c / 2)) 2
          (Measure.pi fun _ => gaussianReal 0 1) ∧
      ∫ t : ι → ℝ, (∑ a, (f (τ a) (Real.cos θ * b a + Real.sin θ * (z * t a)) - f (τ a) (b a)) -
        (z * (w * ((fun a => deriv (f (τ a)) (b a)) ⬝ᵥ t)) + c / 2)) ^ 2
          ∂(Measure.pi fun _ => gaussianReal 0 1) ≤
        C * (Fintype.card ι * θ ^ 4 + Fintype.card ι ^ 2 * θ ^ 6 + Fintype.card ι * (θ - w) ^ 2) +
          (θ ^ 2 * ∑ a, (deriv (deriv (f (τ a))) (b a) - b a * deriv (f (τ a)) (b a)) - c) ^ 2 := by
  have hf1 (ϑ : Θ) : ContDiff ℝ 2 (deriv (f ϑ)) := (contDiff_succ_iff_deriv (n := 2).1 (hf ϑ)).2.2
  have hf2 (ϑ : Θ) : ContDiff ℝ 1 (deriv (deriv (f ϑ))) :=
    (contDiff_succ_iff_deriv (n := 1).1 (hf1 ϑ)).2.2
  obtain ⟨C, hC, h⟩ := Finite.exists_ge_forall_of_monotone (c := (0 : ℝ)) (Q := fun ϑ C =>
      ∀ θ ∈ Icc (0 : ℝ) 1, ∀ s w : ℝ, |f ϑ (Real.cos θ * s + Real.sin θ * w) - f ϑ s -
        θ * (w * deriv (f ϑ) s) - θ ^ 2 / 2 * (w ^ 2 * deriv (deriv (f ϑ)) s -
          s * deriv (f ϑ) s)| ≤ C * θ ^ 3 * (1 + |w| ^ 3))
    (fun ϑ C C' hCC h θ hθ s w => (h θ hθ s w).trans (by have := hθ.1; gcongr)) fun ϑ =>
      (exists_forall_abs_comp_rotation_sub_le (hf ϑ) (hfc ϑ)).imp fun _ h => h.2
  obtain ⟨B, hB⟩ := Finite.exists_forall_forall_le (g := fun θ x => |f θ x|) fun θ =>
    (hfc θ).exists_bound_of_continuous (hf θ).continuous
  obtain ⟨D₁, hD₁⟩ := Finite.exists_forall_forall_le (g := fun θ x => |deriv (f θ) x|) fun θ =>
    (hfc θ).deriv.exists_bound_of_continuous (hf1 θ).continuous
  obtain ⟨D₂, hD₂⟩ := Finite.exists_forall_forall_le (g := fun θ x => |deriv (deriv (f θ)) x|)
    fun θ => (hfc θ).deriv.deriv.exists_bound_of_continuous (hf2 θ).continuous
  have h6 : Integrable (fun w : ℝ => (1 + |w| ^ 3) ^ 2) (gaussianReal 0 1) := by
    have h1 : MemLp (fun w : ℝ => |w| ^ 3) 2 (gaussianReal 0 1) := by
      refine (memLp_two_iff_integrable_sq (by fun_prop)).2 ?_
      simpa [← pow_mul] using (memLp_id_gaussianReal (μ := 0) (v := 1) 6).integrable_norm_pow'
    exact ((memLp_const 1).add h1).integrable_sq
  set E := ∫ w : ℝ, (1 + |w| ^ 3) ^ 2 ∂gaussianReal 0 1 with hE
  have hE0 : 0 ≤ E := integral_nonneg fun w => sq_nonneg _
  refine ⟨4 * (C ^ 2 * E + D₁ ^ 2 + D₂ ^ 2), by positivity, fun θ hθ ι _ τ b z w c hz => ?_⟩
  set γ := Measure.pi fun _ : ι => gaussianReal 0 1 with hγ
  set v : ι → ℝ := fun a => deriv (f (τ a)) (b a) with hv
  have hvm := memLp_dotProduct_pi_gaussianReal v
  have hmem : MemLp (fun t : ι → ℝ =>
      ∑ a, (f (τ a) (Real.cos θ * b a + Real.sin θ * (z * t a)) - f (τ a) (b a)) -
        (z * (w * (v ⬝ᵥ t)) + c / 2)) 2 γ := by
    have hcont : Continuous fun t : ι → ℝ =>
        ∑ a, (f (τ a) (Real.cos θ * b a + Real.sin θ * (z * t a)) - f (τ a) (b a)) := by
      refine continuous_finsetSum _ fun a _ => ?_
      have := (hf (τ a)).continuous
      fun_prop
    refine MemLp.sub (.of_bound hcont.aestronglyMeasurable (∑ _ : ι, (B + B))
      (ae_of_all _ fun t => (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ =>
        (norm_sub_le _ _).trans (add_le_add (hB _ _) (hB _ _))))) ?_
    exact ((hvm.const_mul w).const_mul z).add (memLp_const _)
  refine ⟨hmem, ?_⟩
  set K := θ ^ 2 * ∑ a, (deriv (deriv (f (τ a))) (b a) - b a * deriv (f (τ a)) (b a)) - c with hK
  have hpt (t : ι → ℝ) := sq_sum_rotation_sub_le (f := fun a => f (τ a))
    (f₁ := fun a => deriv (f (τ a)))
    (f₂ := fun a => deriv (deriv (f (τ a)))) (fun a => h (τ a) θ hθ)
    b t w c hz
  have hi1 (a : ι) : Integrable (fun t : ι → ℝ => C ^ 2 * θ ^ 6 * (1 + |t a| ^ 3) ^ 2) γ :=
    ((measurePreserving_eval (fun _ : ι => gaussianReal 0 1) a).integrable_comp_of_integrable
      h6).const_mul _
  have hi2 := integrable_dotProduct_mul_dotProduct_pi_gaussianReal v v
  have hi3 : Integrable (fun t : ι → ℝ =>
      (∑ a, θ ^ 2 / 2 * deriv (deriv (f (τ a))) (b a) * (t a ^ 2 - 1)) ^ 2) γ := by
    refine MemLp.integrable_sq (memLp_finsetSum _ fun a _ => ?_)
    have h1 : MemLp (fun x : ℝ => x ^ 2) 2 (gaussianReal 0 1) := by
      refine (memLp_two_iff_integrable_sq (by fun_prop)).2 ?_
      simpa [← pow_mul, Even.pow_abs (show Even 4 by decide)] using
        (memLp_id_gaussianReal (μ := 0) (v := 1) 4).integrable_norm_pow'
    exact ((h1.sub (memLp_const 1)).comp_measurePreserving
      (measurePreserving_eval (fun _ : ι => gaussianReal 0 1) a)).const_mul _
  have hS1 := ((integrable_finsetSum Finset.univ fun a _ => hi1 a).const_mul
    (Fintype.card ι : ℝ)).const_mul 4
  have hS2 := (hi2.const_mul ((θ - w) ^ 2)).const_mul 4
  have hS3 := hi3.const_mul 4
  refine (integral_mono hmem.integrable_sq (((hS1.add hS2).add hS3).add (integrable_const (K ^ 2)))
    hpt).trans ?_
  rw [integral_add' ((hS1.add hS2).add hS3) (integrable_const _), integral_add' (hS1.add hS2) hS3,
    integral_add' hS1 hS2]
  simp only [integral_const_mul, integral_const, probReal_univ, one_smul]
  rw [integral_finsetSum _ fun a _ => hi1 a, integral_dotProduct_mul_dotProduct_pi_gaussianReal,
    integral_sq_sum_mul_sq_sub_one_pi_gaussianReal]
  have h7 (a : ι) : ∫ t : ι → ℝ, C ^ 2 * θ ^ 6 * (1 + |t a| ^ 3) ^ 2 ∂γ = C ^ 2 * θ ^ 6 * E := by
    rw [integral_const_mul, integral_comp_eval (μ := fun _ : ι => gaussianReal 0 1) (i := a)
      (f := fun x => (1 + |x| ^ 3) ^ 2) (by fun_prop)]
  have h8 : v ⬝ᵥ v ≤ Fintype.card ι * D₁ ^ 2 := by
    refine (Finset.sum_le_card_nsmul _ _ (D₁ ^ 2) fun a _ => ?_).trans_eq (by simp)
    rw [← sq]; exact sq_le_sq' (abs_le.1 (hD₁ _ _)).1 (abs_le.1 (hD₁ _ _)).2
  have h9 : ∑ a, (θ ^ 2 / 2 * deriv (deriv (f (τ a))) (b a)) ^ 2 ≤
      Fintype.card ι * (θ ^ 4 / 4 * D₂ ^ 2) := by
    refine (Finset.sum_le_card_nsmul _ _ (θ ^ 4 / 4 * D₂ ^ 2) fun a _ => ?_).trans_eq (by simp)
    have := sq_le_sq' (abs_le.1 (hD₂ (τ a) (b a))).1 (abs_le.1 (hD₂ (τ a) (b a))).2
    calc _ = θ ^ 4 / 4 * deriv (deriv (f (τ a))) (b a) ^ 2 := by ring
      _ ≤ _ := by gcongr
  simp only [h7, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have h10 := mul_le_mul_of_nonneg_left h8 (sq_nonneg (θ - w))
  have hm : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  have e1 : 0 ≤ (Fintype.card ι : ℝ) * θ ^ 4 * (C ^ 2 * E + D₁ ^ 2) := by positivity
  have e2 : 0 ≤ (Fintype.card ι : ℝ) ^ 2 * θ ^ 6 * (D₂ ^ 2 + D₁ ^ 2) := by positivity
  have e3 : 0 ≤ (Fintype.card ι : ℝ) * (θ - w) ^ 2 * (C ^ 2 * E + D₂ ^ 2) := by positivity
  have e4 : 0 ≤ (Fintype.card ι : ℝ) * θ ^ 4 * D₂ ^ 2 := by positivity
  nlinarith

end ProbabilityTheory
