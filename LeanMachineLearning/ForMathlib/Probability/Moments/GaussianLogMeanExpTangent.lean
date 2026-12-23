/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.ChangeOfVariables
public import LeanMachineLearning.ForMathlib.Probability.Moments.GaussianTiltedCramerRao

/-!
# A tangent inequality for a Gaussian step with a changed weight

Let `T_{m,s} A (x) = m⁻¹ log 𝔼 exp (m A(x + s z))` for a standard Gaussian variable `z`. Let `B` be
a function whose tangents, moved down by `R`, are below `A`:
`B y + B' y (x - y) + R y ≤ A x` for all `x` and `y`. This file proves that the step
preserves this relation, also if the weight changes from `m₀` to `m`: the tangent of `T_{m₀,s} B` at
`y`, moved down by the tilted mean of `R`, and with the additional term `(m - m₀) s² u² / 2` for the
derivative `u` of `T_{m₀,s} B` at `y`, is below `T_{m,s} A`. The error is `m₀² / (2 m) s²` times the
variance of `B'` for the tilted Gaussian measure. It has the order `s⁴` for a small `s`.

In the proof, the tilted Gaussian measure of the step for `B` at `y`, shifted by `(m - m₀) s u`, is
a test measure in the Gibbs variational principle for the step for `A` at `x`. The remaining term is
the entropy of the tilted measure, and it has bounds from both sides.

The inequality is a special case of a more general one. In it the slope of the affine functions can
be any function `S` instead of the derivative `B'`, and the inequality between `A` and `B` is needed
only at the points that occur in the step.

## Main results

* `ProbabilityTheory.affine_le_logMeanExp_gaussianReal`
* `ProbabilityTheory.tangent_le_logMeanExp_gaussianReal`
-/

@[expose] public section

open MeasureTheory Asymptotics

/-- Linear growth is preserved by an affine change of the variable. -/
theorem Asymptotics.IsBigO.comp_const_add_mul {U : ℝ → ℝ} (hU : U =O[⊤] fun x => 1 + |x|)
    (a s : ℝ) : (fun z => U (a + s * z)) =O[⊤] fun x => 1 + |x| := by
  obtain ⟨C, hC, h⟩ := hU.exists_abs_le_one_add_abs
  refine isBigO_top.2 ⟨C * (1 + |a| + |s|), fun z => (h _).trans ?_⟩
  rw [Real.norm_of_nonneg (by positivity), mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hC
  have h1 := abs_add_le a (s * z)
  rw [abs_mul] at h1
  nlinarith [abs_nonneg a, abs_nonneg s, abs_nonneg z, mul_nonneg (abs_nonneg a) (abs_nonneg z)]

namespace ProbabilityTheory

variable {A B R : ℝ → ℝ} {C D m m₀ s x y : ℝ}

/-- The function `z ↦ m₀ B(y + s z)` in the exponent of the tilted measure and its derivative. -/
private theorem contDiff_and_deriv_const_mul_comp_affine (hB : ContDiff ℝ 1 B) (m₀ s y : ℝ) :
    ContDiff ℝ 1 (fun z => m₀ * B (y + s * z)) ∧
      deriv (fun z => m₀ * B (y + s * z)) = fun z => m₀ * s * deriv B (y + s * z) :=
  ⟨contDiff_const.mul (hB.comp (contDiff_const.add (contDiff_const.mul contDiff_id))),
    (differentiable_and_deriv_const_mul_comp_affine (hB.differentiable one_ne_zero) m₀ y s).2⟩

/-- **The entropy of one step.** The difference of the tilted mean of `B` and of the
log-mean-exponential, times the weight, is between the square of the tilted mean of `B'` and the
tilted mean of `B'²`, times `m₀² s² / 2`. -/
theorem mul_integral_tilted_sub_logMeanExp_mem_Icc (hB : ContDiff ℝ 1 B)
    (hD : ∀ x, |deriv B x| ≤ D) (m₀ s y : ℝ) :
    m₀ * (∫ z, B (y + s * z) ∂(gaussianReal 0 1).tilted (fun z => m₀ * B (y + s * z)) -
        logMeanExp (fun z => B (y + s * z)) (gaussianReal 0 1) m₀) ∈
      Set.Icc (m₀ ^ 2 * s ^ 2 / 2 *
          (∫ z, deriv B (y + s * z) ∂(gaussianReal 0 1).tilted fun z => m₀ * B (y + s * z)) ^ 2)
        (m₀ ^ 2 * s ^ 2 / 2 *
          ∫ z, deriv B (y + s * z) ^ 2 ∂(gaussianReal 0 1).tilted fun z => m₀ * B (y + s * z)) := by
  obtain ⟨h1, h2⟩ := contDiff_and_deriv_const_mul_comp_affine hB m₀ s y
  have h3 (z : ℝ) : |deriv (fun z => m₀ * B (y + s * z)) z| ≤ |m₀ * s| * D := by
    rw [h2, abs_mul]
    exact mul_le_mul_of_nonneg_left (hD _) (abs_nonneg _)
  have h4 := sq_integral_deriv_tilted_le (h1.differentiable one_ne_zero) h3
  have h5 := integral_tilted_sub_log_integral_exp_le h1 h3
  simp only [h2, mul_pow, integral_const_mul] at h4 h5
  rw [mul_sub, mul_logMeanExp, cgf, mgf]
  constructor <;> linarith

/-- The step for `A` at `x`, with a shift `a` of the Gaussian variable: the Gibbs variational
principle for the tilted measure of the step for `B` at `y`. -/
private theorem shifted_tilted_le_mul_logMeanExp (hB : ContDiff ℝ 1 B)
    (hD : ∀ x, |deriv B x| ≤ D) (hA : Measurable A) (hAO : A =O[⊤] fun x => 1 + |x|)
    (m m₀ s x y a : ℝ) :
    m * ∫ z, A (x + s * a + s * z) ∂(gaussianReal 0 1).tilted (fun z => m₀ * B (y + s * z)) -
        a * (m₀ * s * ∫ z, deriv B (y + s * z)
          ∂(gaussianReal 0 1).tilted fun z => m₀ * B (y + s * z)) - a ^ 2 / 2 -
        m₀ * (∫ z, B (y + s * z) ∂(gaussianReal 0 1).tilted (fun z => m₀ * B (y + s * z)) -
          logMeanExp (fun z => B (y + s * z)) (gaussianReal 0 1) m₀) ≤
      m * logMeanExp (fun z => A (x + s * z)) (gaussianReal 0 1) m := by
  obtain ⟨h1, h2⟩ := contDiff_and_deriv_const_mul_comp_affine hB m₀ s y
  have h1' := h1.differentiable one_ne_zero
  have h3 (z : ℝ) : |deriv (fun z => m₀ * B (y + s * z)) z| ≤ |m₀ * s| * D := by
    rw [h2, abs_mul]
    exact mul_le_mul_of_nonneg_left (hD _) (abs_nonneg _)
  have he := integrable_exp_gaussianReal_of_abs_deriv_le h1' h3
  have := isProbabilityMeasure_tilted he
  have hid := integrable_tilted_gaussianReal_of_isBigO h1' h3 measurable_id
    LipschitzWith.id.isBigO_one_add_abs
  have hAi := integrable_tilted_gaussianReal_of_isBigO h1' h3
    (G := fun z => A (x + s * a + s * z)) (by fun_prop) (hAO.comp_const_add_mul (x + s * a) s)
  have e (z : ℝ) : m * A (x + s * a + s * z) - a * z - a ^ 2 / 2 =
      m * A (x + s * (z + a)) - (a * (z + a) - a ^ 2 / 2) := by ring_nf
  have hshift := integral_gaussianReal_add_const_eq
    (fun z => Real.exp (m * A (x + s * z) - (a * z - a ^ 2 / 2))) a
  simp only [← Real.exp_add, sub_add_cancel, ← e] at hshift
  have hG : Integrable (fun z => Real.exp (m * A (x + s * a + s * z) - a * z - a ^ 2 / 2))
      (gaussianReal 0 1) := .of_integral_ne_zero (by
    rw [hshift]
    exact (integral_exp_pos (integrable_exp_mul_comp_gaussianReal_of_isBigO hA hAO m x s)).ne')
  have hFi := integrable_tilted_gaussianReal_of_isBigO h1' h3 h1'.continuous.measurable
    (h1'.lipschitzWith_of_abs_deriv_le h3).isBigO_one_add_abs
  have hGi : Integrable (fun z => m * A (x + s * a + s * z) - a * z - a ^ 2 / 2)
      ((gaussianReal 0 1).tilted fun z => m₀ * B (y + s * z)) :=
    ((hAi.const_mul m).sub (hid.const_mul a)).sub (integrable_const (a ^ 2 / 2))
  have h := integral_tilted_le_log_integral_exp_add_sub_log_integral_exp he
    (a := fun z => m * A (x + s * a + s * z) - a * z - a ^ 2 / 2 - m₀ * B (y + s * z))
    (by simpa only [add_sub_cancel] using hG) (hGi.sub hFi)
  simp only [add_sub_cancel] at h
  rw [integral_sub hGi hFi] at h
  have hmean := integral_id_tilted_gaussianReal h1' h3
  have e2 := (integral_sub ((hAi.const_mul m).sub (hid.const_mul a))
    (integrable_const (a ^ 2 / 2))).trans
      (congrArg (· - _) (integral_sub (hAi.const_mul m) (hid.const_mul a)))
  simp only [Pi.sub_apply, id, integral_const, probReal_univ, one_smul] at e2
  rw [hshift, e2, integral_const_mul, integral_const_mul, integral_const_mul, hmean, h2,
    integral_const_mul] at h
  rw [mul_sub, mul_logMeanExp, mul_logMeanExp]
  simp only [cgf, mgf]
  linarith

/-- The algebra at the end of the proof: `d` is the difference between the tilted mean and the
log-mean-exponential, and the entropy `m₀ d` is between `m₀² p` and `m₀² q`. -/
private theorem mul_mul_le_of_mul_mem_Icc {d p q : ℝ} (hm₀ : 0 ≤ m₀) (hm : 0 < m)
    (h : m₀ * d ∈ Set.Icc (m₀ ^ 2 * p) (m₀ ^ 2 * q)) (h0 : m₀ = 0 → d = 0) :
    (m - m₀) * m * p ≤ (m - m₀) * d + (m - m₀) ^ 2 * p + m₀ ^ 2 * (q - p) := by
  rcases hm₀.eq_or_lt with rfl | hm₀
  · rw [h0 rfl]
    linarith
  have h1 : m₀ * p ≤ d := le_of_mul_le_mul_left (by linarith [h.1]) hm₀
  have h2 : d ≤ m₀ * q := le_of_mul_le_mul_left (by linarith [h.2]) hm₀
  have h3 : 0 ≤ m₀ * (q - p) := by linarith
  rcases le_total m₀ m with hle | hle
  · linarith [mul_le_mul_of_nonneg_left h1 (sub_nonneg.2 hle), mul_nonneg hm₀.le h3]
  · linarith [mul_le_mul_of_nonneg_left h2 (sub_nonneg.2 hle), mul_nonneg hm.le h3]

/-- **The lower bound of a Gaussian step with a changed weight by affine functions.** Let `m₀ ≥ 0`
and `m > 0` be two weights, let `ν` be the tilted Gaussian measure of the step for `B` at `y`, and
let `u` and `w` be the means of `B'` and `B'²` for `ν`. Suppose that `A` is at least
`B + S * (x - y) + R`, where the values of `B`, of the slope `S` and of `R` are taken at the points
`y + s z`, and `A` is taken at the points that are shifted by `x - y + (m - m₀) s² u`. Then the step
for `A` with the weight `m` satisfies an inequality of the same form, with the means of `S` and `R`,
the gain `(m - m₀) s² u (∫ S dν - u / 2)` and the error `m₀² s² (w - u²) / (2 m)`. -/
theorem affine_le_logMeanExp_gaussianReal {S R : ℝ → ℝ} {u : ℝ} (hB : ContDiff ℝ 1 B)
    (hD : ∀ x, |deriv B x| ≤ D) (hA : Measurable A) (hAO : A =O[⊤] fun x => 1 + |x|) (hm₀ : 0 ≤ m₀)
    (hm : 0 < m)
    (hu : ∫ z, deriv B (y + s * z) ∂(gaussianReal 0 1).tilted (fun z => m₀ * B (y + s * z)) = u)
    (hS : Integrable (fun z => S (y + s * z))
      ((gaussianReal 0 1).tilted fun z => m₀ * B (y + s * z)))
    (hR : Integrable (fun z => R (y + s * z))
      ((gaussianReal 0 1).tilted fun z => m₀ * B (y + s * z)))
    (h : ∀ z, B (y + s * z) + S (y + s * z) * (x - y + (m - m₀) * s ^ 2 * u) + R (y + s * z) ≤
      A (x + (m - m₀) * s ^ 2 * u + s * z)) :
    logMeanExp (fun z => B (y + s * z)) (gaussianReal 0 1) m₀ +
        (∫ z, S (y + s * z) ∂(gaussianReal 0 1).tilted fun z => m₀ * B (y + s * z)) * (x - y) +
        ∫ z, R (y + s * z) ∂(gaussianReal 0 1).tilted (fun z => m₀ * B (y + s * z)) +
        (m - m₀) * (s ^ 2 * (u * ((∫ z, S (y + s * z)
          ∂(gaussianReal 0 1).tilted fun z => m₀ * B (y + s * z)) - u / 2))) ≤
      logMeanExp (fun z => A (x + s * z)) (gaussianReal 0 1) m +
        m₀ ^ 2 / (2 * m) * (s ^ 2 * ((∫ z, deriv B (y + s * z) ^ 2
          ∂(gaussianReal 0 1).tilted fun z => m₀ * B (y + s * z)) - u ^ 2)) := by
  obtain ⟨h1, h2⟩ := contDiff_and_deriv_const_mul_comp_affine hB m₀ s y
  have h1' := h1.differentiable one_ne_zero
  have h3 (z : ℝ) : |deriv (fun z => m₀ * B (y + s * z)) z| ≤ |m₀ * s| * D := by
    rw [h2, abs_mul]
    exact mul_le_mul_of_nonneg_left (hD _) (abs_nonneg _)
  have := isProbabilityMeasure_tilted (integrable_exp_gaussianReal_of_abs_deriv_le h1' h3)
  have hBd := hB.differentiable one_ne_zero
  have hBi := integrable_tilted_gaussianReal_of_isBigO h1' h3 (G := fun z => B (y + s * z))
    (by have := hBd.continuous.measurable; fun_prop)
    ((hBd.lipschitzWith_of_abs_deriv_le hD).isBigO_one_add_abs.comp_const_add_mul y s)
  have hent := mul_integral_tilted_sub_logMeanExp_mem_Icc hB hD m₀ s y
  rw [hu] at hent
  set ν := (gaussianReal 0 1).tilted fun z => m₀ * B (y + s * z) with hν
  have hgibbs := shifted_tilted_le_mul_logMeanExp hB hD hA hAO m m₀ s x y ((m - m₀) * s * u)
  rw [← hν, hu, show s * ((m - m₀) * s * u) = (m - m₀) * s ^ 2 * u by ring] at hgibbs
  have hAi := integrable_tilted_gaussianReal_of_isBigO h1' h3
    (G := fun z => A (x + (m - m₀) * s ^ 2 * u + s * z)) (by fun_prop) (hAO.comp_const_add_mul _ s)
  have hlow := integral_mono ((hBi.add (hS.mul_const (x - y + (m - m₀) * s ^ 2 * u))).add hR) hAi h
  rw [integral_add' (hBi.add (hS.mul_const _)) hR, integral_add' hBi (hS.mul_const _),
    integral_mul_const] at hlow
  have halg := mul_mul_le_of_mul_mem_Icc
    (d := ∫ z, B (y + s * z) ∂ν - logMeanExp (fun z => B (y + s * z)) (gaussianReal 0 1) m₀)
    (p := s ^ 2 * u ^ 2 / 2) (q := s ^ 2 * (∫ z, deriv B (y + s * z) ^ 2 ∂ν) / 2) hm₀ hm
    ⟨by linarith [hent.1], by linarith [hent.2]⟩ fun h0 => by
      rw [hν, h0]
      simp
  refine le_of_mul_le_mul_left ?_ hm
  rw [mul_add m (logMeanExp _ _ _), ← mul_assoc m (m₀ ^ 2 / (2 * m)),
    show m * (m₀ ^ 2 / (2 * m)) = m₀ ^ 2 / 2 by field_simp]
  linarith [mul_le_mul_of_nonneg_left hlow hm.le]

/-- **The tangent inequality for a Gaussian step with a changed weight.** Let the tangents of `B`,
moved down by `R`, be below `A`. Let `m₀ ≥ 0` and `m > 0` be two weights, let `u` be the mean of
`B'` for the tilted Gaussian measure of the step for `B` at `y`, and let `w` be the mean of `B'²`.
Then the tangent of the step for `B` at `y`, moved down by the tilted mean of `R`, and moved up by
`(m - m₀) s² u² / 2`, is below the step for `A`, up to the error `m₀² s² (w - u²) / (2 m)`. -/
theorem tangent_le_logMeanExp_gaussianReal (hB : ContDiff ℝ 1 B) (hD : ∀ x, |deriv B x| ≤ D)
    (hA : Measurable A) (hAO : A =O[⊤] fun x => 1 + |x|) (hR : Measurable R)
    (hC : ∀ x, |R x| ≤ C) (h : ∀ x y, B y + deriv B y * (x - y) + R y ≤ A x) (hm₀ : 0 ≤ m₀)
    (hm : 0 < m) (s x y : ℝ) :
    logMeanExp (fun z => B (y + s * z)) (gaussianReal 0 1) m₀ +
        (∫ z, deriv B (y + s * z) ∂(gaussianReal 0 1).tilted fun z => m₀ * B (y + s * z)) *
          (x - y) +
        ∫ z, R (y + s * z) ∂(gaussianReal 0 1).tilted (fun z => m₀ * B (y + s * z)) +
        (m - m₀) / 2 * (s ^ 2 * (∫ z, deriv B (y + s * z)
          ∂(gaussianReal 0 1).tilted fun z => m₀ * B (y + s * z)) ^ 2) ≤
      logMeanExp (fun z => A (x + s * z)) (gaussianReal 0 1) m +
        m₀ ^ 2 / (2 * m) * (s ^ 2 *
          ((∫ z, deriv B (y + s * z) ^ 2
            ∂(gaussianReal 0 1).tilted fun z => m₀ * B (y + s * z)) -
          (∫ z, deriv B (y + s * z)
            ∂(gaussianReal 0 1).tilted fun z => m₀ * B (y + s * z)) ^ 2)) := by
  obtain ⟨h1, h2⟩ := contDiff_and_deriv_const_mul_comp_affine hB m₀ s y
  have h1' := h1.differentiable one_ne_zero
  have h3 (z : ℝ) : |deriv (fun z => m₀ * B (y + s * z)) z| ≤ |m₀ * s| * D := by
    rw [h2, abs_mul]
    exact mul_le_mul_of_nonneg_left (hD _) (abs_nonneg _)
  refine le_trans (le_of_eq ?_) (affine_le_logMeanExp_gaussianReal (x := x) hB hD hA hAO hm₀
    hm rfl (integrable_tilted_gaussianReal_of_isBigO h1' h3
      (by have := measurable_deriv B; fun_prop) (isBigO_one_add_abs_of_forall_abs_le fun z => hD _))
    (integrable_tilted_gaussianReal_of_isBigO h1' h3 (by fun_prop)
      (isBigO_one_add_abs_of_forall_abs_le fun z => hC _)) fun z => ?_)
  · ring
  · refine le_trans (le_of_eq ?_) (h _ (y + s * z))
    ring

end ProbabilityTheory
