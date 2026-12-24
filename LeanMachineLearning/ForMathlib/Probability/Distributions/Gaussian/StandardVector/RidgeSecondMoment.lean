/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.StandardVector.GaussianPiLinearForm
public import Mathlib.Probability.Independence.Integration

/-!
# Second moments of a standard Gaussian vector weighted by a ridge function

For a standard Gaussian vector `g` and `Z = ⟪x, g⟫`, the second moment `𝔼 [⟪a, g⟫ ⟪c, g⟫ f Z]` is
`⟪a, c⟫ 𝔼 f Z + ⟪a, x⟫ ⟪c, x⟫ / ‖x‖⁴ · 𝔼 [(Z² - ‖x‖²) f Z]`. No differentiability of `f` is used:
the part of `a` orthogonal to `x` gives a linear form independent of `Z`.

With `f = φ'²` this is the metric induced on input space by an infinitely wide shallow network
with activation `φ` (Zavatone-Veth thesis, (16.13)).

## Main results

* `ProbabilityTheory.integral_inner_mul_inner_mul_comp_inner_stdGaussian`
-/

public section

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

namespace ProbabilityTheory

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {f : ℝ → ℝ} {x : E}

/-- The diagonal case of `integral_inner_mul_inner_mul_comp_inner_stdGaussian`, for a direction
`a = β x + u` with `u` orthogonal to `x`. -/
private lemma integral_sq_inner_smul_add {β : ℝ} {u : E} (hu : ⟪x, u⟫ = 0) (hf : Measurable f)
    (h0 : Integrable (fun g => f ⟪x, g⟫) (stdGaussian E))
    (h2 : Integrable (fun g => ⟪x, g⟫ ^ 2 * f ⟪x, g⟫) (stdGaussian E)) :
    Integrable (fun g => ⟪β • x + u, g⟫ ^ 2 * f ⟪x, g⟫) (stdGaussian E) ∧
    ∫ g, ⟪β • x + u, g⟫ ^ 2 * f ⟪x, g⟫ ∂stdGaussian E =
      β ^ 2 * ∫ g, ⟪x, g⟫ ^ 2 * f ⟪x, g⟫ ∂stdGaussian E +
        ‖u‖ ^ 2 * ∫ g, f ⟪x, g⟫ ∂stdGaussian E := by
  have h1 : Integrable (fun g => ⟪x, g⟫ * f ⟪x, g⟫) (stdGaussian E) := by
    have hm : Measurable fun g : E => ⟪x, g⟫ := by fun_prop
    refine (h0.norm.add h2.norm).mono' (hm.mul (hf.comp hm)).aestronglyMeasurable
      (.of_forall fun g => ?_)
    have h : |⟪x, g⟫| ≤ 1 + ⟪x, g⟫ ^ 2 := by
      nlinarith [sq_abs ⟪x, g⟫, sq_nonneg (|⟪x, g⟫| - 1)]
    simp only [Pi.add_apply, norm_mul, norm_pow, Real.norm_eq_abs, sq_abs]
    exact (mul_le_mul_of_nonneg_right h (abs_nonneg _)).trans_eq (by ring)
  have hind : IndepFun (fun g => ⟪u, g⟫) (fun g => ⟪x, g⟫) (stdGaussian E) := by
    have hG : HasGaussianLaw (fun g => (⟪u, g⟫, ⟪x, g⟫)) (stdGaussian E) :=
      (IsGaussian.hasGaussianLaw_id (μ := stdGaussian E)).map_fun
        ((innerSL ℝ u).prod (innerSL ℝ x))
    refine hG.indepFun_of_covariance_eq_zero ?_
    have hu2 := IsGaussian.memLp_two_fun_id (μ := stdGaussian E)
    rw [covariance_eq_sub (hu2.const_inner u) (hu2.const_inner x)]
    simp only [Pi.mul_apply, integral_inner_mul_inner_stdGaussian, real_inner_comm x u, hu,
      zero_sub, neg_eq_zero, mul_eq_zero]
    exact Or.inl (integral_strongDual_stdGaussian (innerSL ℝ u))
  have hU0 : ∫ g, ⟪u, g⟫ ∂stdGaussian E = 0 := integral_strongDual_stdGaussian (innerSL ℝ u)
  have hU2 : ∫ g, ⟪u, g⟫ ^ 2 ∂stdGaussian E = ‖u‖ ^ 2 := by
    simp only [sq ⟪u, _⟫, integral_inner_mul_inner_stdGaussian, real_inner_self_eq_norm_sq]
  have hUi : Integrable (fun g => ⟪u, g⟫) (stdGaussian E) :=
    (IsGaussian.integrable_fun_id (μ := stdGaussian E)).const_inner u
  have hU2i : Integrable (fun g => ⟪u, g⟫ ^ 2) (stdGaussian E) :=
    ((IsGaussian.memLp_two_fun_id (μ := stdGaussian E)).const_inner u).integrable_sq
  have hi1 : IndepFun (fun g => ⟪u, g⟫) (fun g => ⟪x, g⟫ * f ⟪x, g⟫) (stdGaussian E) :=
    hind.comp (φ := id) (ψ := fun z => z * f z) measurable_id (by fun_prop)
  have hi2 : IndepFun (fun g => ⟪u, g⟫ ^ 2) (fun g => f ⟪x, g⟫) (stdGaussian E) :=
    hind.comp (φ := fun z => z ^ 2) (by fun_prop) hf
  have hsplit (g : E) : ⟪β • x + u, g⟫ ^ 2 * f ⟪x, g⟫ =
      β ^ 2 * (⟪x, g⟫ ^ 2 * f ⟪x, g⟫) + 2 * β * (⟪u, g⟫ * (⟪x, g⟫ * f ⟪x, g⟫)) +
        ⟪u, g⟫ ^ 2 * f ⟪x, g⟫ := by
    rw [inner_add_left, real_inner_smul_left]
    ring
  have hA : Integrable (fun g => ⟪u, g⟫ * (⟪x, g⟫ * f ⟪x, g⟫)) (stdGaussian E) :=
    IndepFun.integrable_mul hi1 hUi h1
  have hB : Integrable (fun g => ⟪u, g⟫ ^ 2 * f ⟪x, g⟫) (stdGaussian E) :=
    IndepFun.integrable_mul hi2 hU2i h0
  simp only [hsplit]
  refine ⟨((h2.const_mul _).add (hA.const_mul _)).add hB, ?_⟩
  rw [integral_add ?_ hB, integral_add (h2.const_mul _) (hA.const_mul _), integral_const_mul,
    integral_const_mul,
    IndepFun.integral_fun_mul_eq_mul_integral hi1 hUi.aestronglyMeasurable h1.aestronglyMeasurable,
    IndepFun.integral_fun_mul_eq_mul_integral hi2 hU2i.aestronglyMeasurable h0.aestronglyMeasurable,
    hU0, hU2]
  · ring
  · exact (h2.const_mul _).add (hA.const_mul _)

private lemma integral_sq_inner_mul_comp_inner (a : E) (hx : x ≠ 0) (hf : Measurable f)
    (h0 : Integrable (fun g => f ⟪x, g⟫) (stdGaussian E))
    (h2 : Integrable (fun g => ⟪x, g⟫ ^ 2 * f ⟪x, g⟫) (stdGaussian E)) :
    Integrable (fun g => ⟪a, g⟫ ^ 2 * f ⟪x, g⟫) (stdGaussian E) ∧
    ∫ g, ⟪a, g⟫ ^ 2 * f ⟪x, g⟫ ∂stdGaussian E =
      ‖a‖ ^ 2 * ∫ g, f ⟪x, g⟫ ∂stdGaussian E +
        ⟪a, x⟫ ^ 2 / ‖x‖ ^ 4 * ∫ g, (⟪x, g⟫ ^ 2 - ‖x‖ ^ 2) * f ⟪x, g⟫ ∂stdGaussian E := by
  have hx0 : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx
  set β := ⟪a, x⟫ / ‖x‖ ^ 2 with hβ
  set u := a - β • x with hu
  have hxu : ⟪x, u⟫ = 0 := by
    rw [hu, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hβ,
      real_inner_comm x a]
    field_simp
    ring
  have ha : β • x + u = a := by rw [hu]; abel
  have hnorm : ‖u‖ ^ 2 = ‖a‖ ^ 2 - β ^ 2 * ‖x‖ ^ 2 := by
    rw [hu, norm_sub_sq_real, real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs,
      sq_abs, hβ]
    field_simp
    ring
  have h := integral_sq_inner_smul_add (β := β) hxu hf h0 h2
  rw [ha] at h
  refine ⟨h.1, h.2.trans ?_⟩
  simp only [sub_mul]
  rw [integral_sub h2 (h0.const_mul _), integral_const_mul, hnorm, hβ]
  field_simp
  ring

/-- **Second moments of a standard Gaussian vector weighted by a function of one linear form.**
The formula also holds for `x = 0`, where the second term vanishes. -/
theorem integral_inner_mul_inner_mul_comp_inner_stdGaussian (a c : E) (hf : Measurable f)
    (h0 : Integrable (fun g => f ⟪x, g⟫) (stdGaussian E))
    (h2 : Integrable (fun g => ⟪x, g⟫ ^ 2 * f ⟪x, g⟫) (stdGaussian E)) :
    ∫ g, ⟪a, g⟫ * ⟪c, g⟫ * f ⟪x, g⟫ ∂stdGaussian E =
      ⟪a, c⟫ * ∫ g, f ⟪x, g⟫ ∂stdGaussian E +
        ⟪a, x⟫ * ⟪c, x⟫ / ‖x‖ ^ 4 *
          ∫ g, (⟪x, g⟫ ^ 2 - ‖x‖ ^ 2) * f ⟪x, g⟫ ∂stdGaussian E := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp only [inner_zero_left, inner_zero_right, mul_zero, zero_div, zero_mul, add_zero]
    rw [integral_mul_const, integral_inner_mul_inner_stdGaussian, integral_const, probReal_univ,
      one_smul]
  have hp := integral_sq_inner_mul_comp_inner (a + c) hx hf h0 h2
  have hm := integral_sq_inner_mul_comp_inner (a - c) hx hf h0 h2
  have hpol (g : E) : ⟪a, g⟫ * ⟪c, g⟫ * f ⟪x, g⟫ =
      4⁻¹ * (⟪a + c, g⟫ ^ 2 * f ⟪x, g⟫ - ⟪a - c, g⟫ ^ 2 * f ⟪x, g⟫) := by
    rw [inner_add_left, inner_sub_left]
    ring
  simp only [hpol]
  rw [integral_const_mul, integral_sub hp.1 hm.1, hp.2, hm.2, norm_add_sq_real,
    norm_sub_sq_real, inner_add_left, inner_sub_left]
  ring

end ProbabilityTheory
