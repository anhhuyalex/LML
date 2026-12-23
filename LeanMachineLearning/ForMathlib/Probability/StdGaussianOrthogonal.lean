/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# The component of a standard Gaussian vector in one direction

Let `e` be a unit vector of a Euclidean space `E`. A standard Gaussian vector of `E` has the law of
`Z e + G`, where `Z` is a standard Gaussian variable and `G` is an independent standard Gaussian
vector in the orthogonal complement of `e`.

## Main results

* `ProbabilityTheory.stdGaussian_eq_map_prod_orthogonal`: the decomposition.
* `ProbabilityTheory.stdGaussian_map_neg`: the symmetry of the standard Gaussian measure.
-/

public section

open MeasureTheory
open scoped RealInnerProductSpace

namespace ProbabilityTheory

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The standard Gaussian measure is symmetric. -/
theorem stdGaussian_map_neg : (stdGaussian E).map (fun x => -x) = stdGaussian E :=
  stdGaussian_map (LinearIsometryEquiv.neg ℝ)

/-- **The decomposition of a standard Gaussian vector** in the direction of a unit vector `e` and in
the orthogonal complement of `e`. -/
theorem stdGaussian_eq_map_prod_orthogonal {e : E} (he : ‖e‖ = 1) :
    stdGaussian E = ((gaussianReal 0 1).prod (stdGaussian (ℝ ∙ e)ᗮ)).map
      fun p => p.1 • e + (p.2 : E) := by
  have hm : Measurable fun p : ℝ × (ℝ ∙ e)ᗮ => p.1 • e + (p.2 : E) := by fun_prop
  have hp := (Measure.isProbabilityMeasure_map_iff
    (μ := (gaussianReal 0 1).prod (stdGaussian (ℝ ∙ e)ᗮ)) hm.aemeasurable).2 inferInstance
  refine Measure.ext_of_charFun (funext fun t => ?_)
  obtain ⟨g, hg⟩ : ∃ g : (ℝ ∙ e)ᗮ, t = ⟪e, t⟫ • e + (g : E) :=
    ⟨⟨t - ⟪e, t⟫ • e, Submodule.mem_orthogonal_singleton_iff_inner_right.2 (by
      rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, he]
      ring)⟩, by simp⟩
  have hge : ⟪e, (g : E)⟫ = 0 := Submodule.mem_orthogonal_singleton_iff_inner_right.1 g.property
  have hin (p : ℝ × (ℝ ∙ e)ᗮ) : ⟪p.1 • e + (p.2 : E), t⟫ = p.1 * ⟪e, t⟫ + ⟪p.2, g⟫ := by
    have h1 : ⟪(p.2 : E), e⟫ = 0 :=
      Submodule.mem_orthogonal_singleton_iff_inner_left.1 p.2.property
    rw [inner_add_left, real_inner_smul_left]
    congr 1
    conv_lhs => rw [hg]
    rw [inner_add_right, real_inner_smul_right, h1, mul_zero, zero_add]
    rfl
  have hno : ‖t‖ ^ 2 = ⟪e, t⟫ ^ 2 + ‖g‖ ^ 2 := by
    conv_lhs => rw [hg]
    rw [norm_add_sq_real, real_inner_smul_left, hge, norm_smul, he, mul_one, Real.norm_eq_abs,
      sq_abs, mul_zero, mul_zero, add_zero]
    rfl
  have h2 := charFun_gaussianReal (μ := 0) (v := 1) ⟪e, t⟫
  have h3 := charFun_stdGaussian g
  rw [charFun_apply] at h2 h3
  rw [charFun_stdGaussian, charFun_apply, integral_map hm.aemeasurable (by fun_prop)]
  simp only [hin, Complex.ofReal_add, add_mul, Complex.exp_add]
  rw [integral_prod_mul (fun x : ℝ => Complex.exp (((x * ⟪e, t⟫ : ℝ) : ℂ) * Complex.I))
    (fun y : (ℝ ∙ e)ᗮ => Complex.exp ((⟪y, g⟫ : ℂ) * Complex.I)), h3]
  have h4 : ∫ x : ℝ, Complex.exp (((x * ⟪e, t⟫ : ℝ) : ℂ) * Complex.I) ∂gaussianReal 0 1 =
      Complex.exp (-(⟪e, t⟫ : ℂ) ^ 2 / 2) := by
    refine Eq.trans (integral_congr_ae (ae_of_all _ fun x => ?_)) (h2.trans ?_)
    · simp [mul_comm]
    · congr 1
      simp [neg_div]
  rw [h4, ← Complex.exp_add, ← Complex.ofReal_pow, hno]
  congr 1
  push_cast
  ring

end ProbabilityTheory
