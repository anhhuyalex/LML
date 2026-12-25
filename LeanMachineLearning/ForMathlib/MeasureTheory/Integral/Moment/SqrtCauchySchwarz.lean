/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Analysis.Convex.Integral
public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Moment.CauchySchwarz

/-!
# Cauchy-Schwarz for square roots of nonnegative integrable functions

When a pointwise bound `|D x| ≤ A √(a x) √(b x) + B √(a x)` holds in a parameter `x`, with
`a, b ≥ 0` integrable, averaging over a probability measure gives the same bound with
`√(∫ a)` and `√(∫ b)`. Only integrability (not measurability or a uniform bound) and almost
everywhere nonnegativity are used: `√a ∈ L²` exactly when `a ∈ L¹`, and `∫ √a ≤ √(∫ a)` is the
concave Jensen inequality for `x ↦ x ^ (1 / 2)`.

## Main declarations

* `MeasureTheory.integral_sqrt_mul_sqrt_le_of_integrable`: `∫ √a √b ≤ √(∫ a) √(∫ b)`.
* `MeasureTheory.integral_sqrt_le_sqrt_integral_of_integrable`: `∫ √a ≤ √(∫ a)`.
* `MeasureTheory.integrable_sqrt_add_const_and_integral_le`: `∫ √(a + c) ≤ √(∫ a + c)`.
* `MeasureTheory.abs_integral_le_of_ae_abs_le_sqrt_mul_sqrt`: the averaged bound.
* `MeasureTheory.abs_integral_integral_mul_sub_integral_mul_integral_le`: the mean over an
  environment of the covariance under a random law.
* `MeasureTheory.integral_sqrt_mul_sqrt_le`, `integral_sqrt_le_sqrt_integral`,
  `abs_integral_le_of_abs_le_sqrt_mul_sqrt`: the same for bounded measurable functions.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace MeasureTheory

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- The square root of a nonnegative integrable function is square integrable. -/
theorem memLp_two_sqrt_of_integrable {a : α → ℝ} (ha : Integrable a μ) (ha0 : 0 ≤ᵐ[μ] a) :
    MemLp (fun x => √(a x)) 2 μ := by
  refine (memLp_two_iff_integrable_sq
    (ha.aestronglyMeasurable.aemeasurable.sqrt.aestronglyMeasurable)).2 ?_
  refine ha.congr (ha0.mono fun x hx => ?_)
  simp only [Real.sq_sqrt hx]

variable [IsProbabilityMeasure μ]

/-- **First absolute moment by Jensen**: for a nonnegative integrable function on a probability
space, `√a` is integrable and `∫ √a ≤ √(∫ a)`. -/
theorem integral_sqrt_le_sqrt_integral_of_integrable {a : α → ℝ} (ha : Integrable a μ)
    (ha0 : 0 ≤ᵐ[μ] a) : ∫ x, √(a x) ∂μ ≤ √(∫ x, a x ∂μ) := by
  have h := (integral_rpow_le_rpow_integral (p := 1 / 2) (by norm_num) (by norm_num) ha0 ha).2
  simpa only [Real.sqrt_eq_rpow] using h

/-- For a nonnegative integrable function `a` on a probability space and a constant `c ≥ 0`, the
function `√(a + c)` is integrable and `∫ √(a + c) ≤ √(∫ a + c)`. -/
theorem integrable_sqrt_add_const_and_integral_le {a : α → ℝ} (ha : Integrable a μ)
    (ha0 : 0 ≤ᵐ[μ] a) {c : ℝ} (hc : 0 ≤ c) :
    Integrable (fun x => √(a x + c)) μ ∧ ∫ x, √(a x + c) ∂μ ≤ √(∫ x, a x ∂μ + c) := by
  have hi : Integrable (fun x => a x + c) μ := ha.add (integrable_const c)
  have h0 : 0 ≤ᵐ[μ] fun x => a x + c := ha0.mono fun x hx => add_nonneg hx hc
  refine ⟨(memLp_two_sqrt_of_integrable hi h0).integrable one_le_two,
    (integral_sqrt_le_sqrt_integral_of_integrable hi h0).trans_eq ?_⟩
  rw [integral_add ha (integrable_const c), integral_const, probReal_univ, one_smul]

omit [IsProbabilityMeasure μ] in
/-- **Cauchy-Schwarz for square roots of nonnegative integrable functions** (for every measure). -/
theorem integral_sqrt_mul_sqrt_le_of_integrable {a b : α → ℝ} (ha : Integrable a μ)
    (hb : Integrable b μ) (ha0 : 0 ≤ᵐ[μ] a) (hb0 : 0 ≤ᵐ[μ] b) :
    ∫ x, √(a x) * √(b x) ∂μ ≤ √(∫ x, a x ∂μ) * √(∫ x, b x ∂μ) := by
  have hsq {c : α → ℝ} (hc0 : 0 ≤ᵐ[μ] c) :
      ∫ x, √(c x) ^ 2 ∂μ ≤ √(∫ x, c x ∂μ) ^ 2 := by
    rw [Real.sq_sqrt (integral_nonneg_of_ae hc0)]
    exact (integral_congr_ae (hc0.mono fun x hx => Real.sq_sqrt hx)).le
  exact (le_abs_self _).trans (abs_integral_mul_le_of_integral_sq_le
    (memLp_two_sqrt_of_integrable ha ha0) (memLp_two_sqrt_of_integrable hb hb0)
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) (hsq ha0) (hsq hb0))

omit [IsProbabilityMeasure μ] in
/-- **Averaged covariance bound.** If `|Φ| ≤ φ`, the integral over `ω` of the covariance of `Φ ω`
and `G ω` under a random probability law `ρ ω` is at most `√(∫∫ φ²) √(∫∫ G²)`. -/
theorem abs_integral_integral_mul_sub_integral_mul_integral_le {β : Type*} [MeasurableSpace β]
    {ρ : α → Measure β} [∀ ω, IsProbabilityMeasure (ρ ω)] {Φ φ G : α → β → ℝ}
    (hΦ : ∀ᵐ ω ∂μ, AEStronglyMeasurable (Φ ω) (ρ ω)) (hφ : ∀ᵐ ω ∂μ, MemLp (φ ω) 2 (ρ ω))
    (hG : ∀ᵐ ω ∂μ, MemLp (G ω) 2 (ρ ω)) (hΦφ : ∀ᵐ ω ∂μ, ∀ᵐ x ∂ρ ω, |Φ ω x| ≤ φ ω x)
    (hφi : Integrable (fun ω => ∫ x, φ ω x ^ 2 ∂ρ ω) μ)
    (hGi : Integrable (fun ω => ∫ x, G ω x ^ 2 ∂ρ ω) μ) :
    |∫ ω, (∫ x, Φ ω x * G ω x ∂ρ ω) - (∫ x, Φ ω x ∂ρ ω) * ∫ x, G ω x ∂ρ ω ∂μ| ≤
      √(∫ ω, ∫ x, φ ω x ^ 2 ∂ρ ω ∂μ) * √(∫ ω, ∫ x, G ω x ^ 2 ∂ρ ω ∂μ) := by
  have h0 (ψ : α → β → ℝ) : 0 ≤ᵐ[μ] fun ω => ∫ x, ψ ω x ^ 2 ∂ρ ω :=
    ae_of_all _ fun ω => integral_nonneg fun x => sq_nonneg _
  refine (abs_integral_le_integral_abs.trans (integral_mono_of_nonneg
    (ae_of_all _ fun ω => abs_nonneg _) ((memLp_two_sqrt_of_integrable hφi (h0 φ)).integrable_mul
      (memLp_two_sqrt_of_integrable hGi (h0 G))) ?_)).trans
    (integral_sqrt_mul_sqrt_le_of_integrable hφi hGi (h0 φ) (h0 G))
  filter_upwards [hΦ, hφ, hG, hΦφ] with ω h1 h2 h3 h4
  exact abs_integral_mul_sub_integral_mul_integral_le h1 h2 h3 h4

/-- **Averaging a pointwise bound of the form `A √a √b + B √a`.** If
`|D x| ≤ A √(a x) √(b x) + B √(a x)` almost everywhere, with `a, b` nonnegative and integrable,
then `|∫ D| ≤ A √(∫ a) √(∫ b) + B √(∫ a)`. -/
theorem abs_integral_le_of_ae_abs_le_sqrt_mul_sqrt {D a b : α → ℝ} {A B : ℝ} (hA : 0 ≤ A)
    (hB : 0 ≤ B) (ha : Integrable a μ) (hb : Integrable b μ) (ha0 : 0 ≤ᵐ[μ] a)
    (hb0 : 0 ≤ᵐ[μ] b) (h : ∀ᵐ x ∂μ, |D x| ≤ A * √(a x) * √(b x) + B * √(a x)) :
    |∫ x, D x ∂μ| ≤ A * √(∫ x, a x ∂μ) * √(∫ x, b x ∂μ) + B * √(∫ x, a x ∂μ) := by
  by_cases hD : Integrable D μ
  swap
  · rw [integral_undef hD, abs_zero]
    positivity
  have hsa := memLp_two_sqrt_of_integrable ha ha0
  have hsb := memLp_two_sqrt_of_integrable hb hb0
  have hi1 : Integrable (fun x => √(a x) * √(b x)) μ := hsa.integrable_mul hsb
  have hi2 : Integrable (fun x => √(a x)) μ :=
    (integral_rpow_le_rpow_integral (p := 1 / 2) (by norm_num) (by norm_num) ha0 ha).1.congr
      (ae_of_all _ fun x => (Real.sqrt_eq_rpow _).symm)
  have hle : ∫ x, |D x| ∂μ ≤ ∫ x, (A * (√(a x) * √(b x)) + B * √(a x)) ∂μ :=
    integral_mono_ae hD.abs ((hi1.const_mul A).add (hi2.const_mul B)) (h.mono fun x hx => by
      linarith)
  rw [integral_add (hi1.const_mul A) (hi2.const_mul B), integral_const_mul,
    integral_const_mul] at hle
  have c1 := integral_sqrt_mul_sqrt_le_of_integrable ha hb ha0 hb0
  have c2 := integral_sqrt_le_sqrt_integral_of_integrable ha ha0
  calc |∫ x, D x ∂μ| ≤ ∫ x, |D x| ∂μ := abs_integral_le_integral_abs
    _ ≤ _ := hle
    _ ≤ _ := by
      have := mul_le_mul_of_nonneg_left c1 hA
      have := mul_le_mul_of_nonneg_left c2 hB
      linarith

/-- **Cauchy-Schwarz for square roots of bounded nonnegative functions.** -/
theorem integral_sqrt_mul_sqrt_le {a b : α → ℝ} {C : ℝ} (ha : Measurable a) (hb : Measurable b)
    (ha0 : ∀ x, 0 ≤ a x) (hb0 : ∀ x, 0 ≤ b x) (haC : ∀ x, a x ≤ C) (hbC : ∀ x, b x ≤ C) :
    ∫ x, √(a x) * √(b x) ∂μ ≤ √(∫ x, a x ∂μ) * √(∫ x, b x ∂μ) :=
  integral_sqrt_mul_sqrt_le_of_integrable
    (Integrable.of_bound ha.aestronglyMeasurable C (ae_of_all _ fun x => by
      rw [Real.norm_of_nonneg (ha0 x)]; exact haC x))
    (Integrable.of_bound hb.aestronglyMeasurable C (ae_of_all _ fun x => by
      rw [Real.norm_of_nonneg (hb0 x)]; exact hbC x))
    (ae_of_all _ ha0) (ae_of_all _ hb0)

/-- **First absolute moment by Cauchy-Schwarz** for a bounded nonnegative function on a
probability space: `∫ √a ≤ √(∫ a)`. -/
theorem integral_sqrt_le_sqrt_integral {a : α → ℝ} {C : ℝ} (ha : Measurable a)
    (ha0 : ∀ x, 0 ≤ a x) (haC : ∀ x, a x ≤ C) :
    ∫ x, √(a x) ∂μ ≤ √(∫ x, a x ∂μ) :=
  integral_sqrt_le_sqrt_integral_of_integrable
    (Integrable.of_bound ha.aestronglyMeasurable C (ae_of_all _ fun x => by
      rw [Real.norm_of_nonneg (ha0 x)]; exact haC x))
    (ae_of_all _ ha0)

/-- **Averaging a pointwise bound of the form `A √a √b + B √a`.** If `|D x| ≤ A √(a x) √(b x) +
B √(a x)` pointwise, with `a, b` bounded nonnegative measurable, then
`|∫ D| ≤ A √(∫ a) √(∫ b) + B √(∫ a)`. -/
theorem abs_integral_le_of_abs_le_sqrt_mul_sqrt {D a b : α → ℝ} {A B C : ℝ} (hA : 0 ≤ A)
    (hB : 0 ≤ B) (ha : Measurable a) (hb : Measurable b) (ha0 : ∀ x, 0 ≤ a x)
    (hb0 : ∀ x, 0 ≤ b x) (haC : ∀ x, a x ≤ C) (hbC : ∀ x, b x ≤ C)
    (h : ∀ x, |D x| ≤ A * √(a x) * √(b x) + B * √(a x)) :
    |∫ x, D x ∂μ| ≤ A * √(∫ x, a x ∂μ) * √(∫ x, b x ∂μ) + B * √(∫ x, a x ∂μ) :=
  abs_integral_le_of_ae_abs_le_sqrt_mul_sqrt hA hB
    (Integrable.of_bound ha.aestronglyMeasurable C (ae_of_all _ fun x => by
      rw [Real.norm_of_nonneg (ha0 x)]; exact haC x))
    (Integrable.of_bound hb.aestronglyMeasurable C (ae_of_all _ fun x => by
      rw [Real.norm_of_nonneg (hb0 x)]; exact hbC x))
    (ae_of_all _ ha0) (ae_of_all _ hb0) (ae_of_all _ h)

end MeasureTheory
