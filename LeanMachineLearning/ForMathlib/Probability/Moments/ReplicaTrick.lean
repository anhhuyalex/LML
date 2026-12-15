/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Moments.CGFQuotient
public import Mathlib.MeasureTheory.Integral.Pi

/-!
# The replica trick for finite partition functions in an i.i.d. random environment

Krzakala--Zdeborová, Section 2.2: for a positive random variable `Z`,
`log Z = lim_{n → 0} (Z ^ n - 1) / n`, hence `𝔼 log Z = lim_{n → 0} (𝔼 Z ^ n - 1) / n` *if* the
limit and the expectation can be exchanged. For a finite partition function
`Z h = ∑ a, exp (f a h)` whose exponents grow at most linearly in `∑ i, |h i|`, with an i.i.d.
environment `h` having all exponential moments, the exchange is justified: the moment
`t ↦ 𝔼 Z ^ t` is analytic at `0` (Mathlib's `mgf` of `log Z`), with derivative `𝔼 log Z`.

* `ProbabilityTheory.zero_mem_interior_integrableExpSet_log_sum_exp`: `Z ^ t` is integrable for
  all real `t`.
* `ProbabilityTheory.tendsto_integral_sum_exp_rpow_sub_one_div`: `(𝔼 Z ^ t - 1) / t → 𝔼 log Z`.
* `ProbabilityTheory.tendsto_inv_mul_log_integral_sum_exp_rpow`: `t⁻¹ log 𝔼 Z ^ t → 𝔼 log Z`.
-/

@[expose] public section

open MeasureTheory Filter Topology

namespace ProbabilityTheory

variable {α ι : Type*} [Fintype α] [Nonempty α] [Fintype ι] {μ : Measure ℝ}
  [IsProbabilityMeasure μ] {f : α → (ι → ℝ) → ℝ} {C R : ℝ}

private theorem abs_log_sum_exp_le (hb : ∀ a h, |f a h| ≤ C + R * ∑ i, |h i|) (h : ι → ℝ) :
    |Real.log (∑ a, Real.exp (f a h))| ≤ C + R * ∑ i, |h i| + Real.log (Fintype.card α) := by
  set B := C + R * ∑ i, |h i|
  obtain ⟨a₀⟩ := ‹Nonempty α›
  have hcard : (1 : ℝ) ≤ Fintype.card α := by exact_mod_cast Fintype.card_pos
  have hL : 0 ≤ Real.log (Fintype.card α) := Real.log_nonneg hcard
  have hB : 0 ≤ B := (abs_nonneg _).trans (hb a₀ h)
  have hpos : 0 < ∑ a, Real.exp (f a h) := Finset.sum_pos (fun a _ => Real.exp_pos _) ⟨a₀, by simp⟩
  have hup : ∑ a, Real.exp (f a h) ≤ Fintype.card α * Real.exp B := by
    have := Finset.sum_le_card_nsmul Finset.univ (fun a => Real.exp (f a h)) (Real.exp B)
      fun a _ => Real.exp_le_exp.2 (le_of_abs_le (hb a h))
    simpa using this
  have hlo : Real.exp (-B) ≤ ∑ a, Real.exp (f a h) :=
    (Real.exp_le_exp.2 (neg_le_of_abs_le (hb a₀ h))).trans
      (Finset.single_le_sum (f := fun a => Real.exp (f a h)) (fun a _ => (Real.exp_pos _).le)
        (Finset.mem_univ a₀))
  rw [abs_le]
  constructor
  · have := Real.log_le_log (Real.exp_pos _) hlo
    rw [Real.log_exp] at this
    linarith
  · have := Real.log_le_log hpos hup
    rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp] at this
    linarith

/-- If the exponents `f a` are measurable and grow at most linearly in `∑ i, |h i|`, and the
environment has all exponential moments, then `Z ^ t` is integrable for every real `t`, where
`Z h = ∑ a, exp (f a h)`. -/
theorem zero_mem_interior_integrableExpSet_log_sum_exp (hf : ∀ a, Measurable (f a)) (hR : 0 ≤ R)
    (hb : ∀ a h, |f a h| ≤ C + R * ∑ i, |h i|)
    (hμ : ∀ c : ℝ, Integrable (fun x => Real.exp (c * |x|)) μ) :
    0 ∈ interior (integrableExpSet
      (fun h : ι → ℝ => Real.log (∑ a, Real.exp (f a h))) (Measure.pi fun _ : ι => μ)) := by
  refine mem_interior_integrableExpSet_of_forall fun t => ?_
  have hprod : Integrable (fun h : ι → ℝ => ∏ i, Real.exp (|t| * R * |h i|))
      (Measure.pi fun _ : ι => μ) := Integrable.fintype_prod fun _ => hμ _
  refine ((hprod.const_mul (Real.exp (|t| * (C + Real.log (Fintype.card α))))).mono'
    ?_ (Eventually.of_forall fun h => ?_))
  · exact (Real.measurable_exp.comp (measurable_const.mul (Real.measurable_log.comp
      (Finset.measurable_sum _ fun a _ => Real.measurable_exp.comp (hf a))))).aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_sum, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have h1 := abs_log_sum_exp_le hb h
    calc t * Real.log (∑ a, Real.exp (f a h)) ≤ |t * Real.log (∑ a, Real.exp (f a h))| :=
          le_abs_self _
      _ = |t| * |Real.log (∑ a, Real.exp (f a h))| := abs_mul _ _
      _ ≤ |t| * (C + R * ∑ i, |h i| + Real.log (Fintype.card α)) :=
          mul_le_mul_of_nonneg_left h1 (abs_nonneg t)
      _ = |t| * (C + Real.log (Fintype.card α)) + ∑ i, |t| * R * |h i| := by
          simp only [mul_assoc, ← Finset.mul_sum]
          ring

private theorem sum_exp_pos (f : α → (ι → ℝ) → ℝ) (h : ι → ℝ) :
    0 < ∑ a, Real.exp (f a h) := by
  obtain ⟨a₀⟩ := ‹Nonempty α›
  exact Finset.sum_pos (fun a _ => Real.exp_pos _) ⟨a₀, by simp⟩

/-- **The replica trick**, exact form: `(𝔼 Z ^ t - 1) / t → 𝔼 log Z` as `t → 0`, for
`Z h = ∑ a, exp (f a h)` with an i.i.d. environment having all exponential moments. -/
theorem tendsto_integral_sum_exp_rpow_sub_one_div (hf : ∀ a, Measurable (f a)) (hR : 0 ≤ R)
    (hb : ∀ a h, |f a h| ≤ C + R * ∑ i, |h i|)
    (hμ : ∀ c : ℝ, Integrable (fun x => Real.exp (c * |x|)) μ) :
    Tendsto (fun t : ℝ => ((∫ h, (∑ a, Real.exp (f a h)) ^ t ∂(Measure.pi fun _ : ι => μ)) - 1)
        / t) (𝓝[≠] 0)
      (𝓝 (∫ h, Real.log (∑ a, Real.exp (f a h)) ∂(Measure.pi fun _ : ι => μ))) :=
  tendsto_integral_rpow_sub_one_div_zero (Eventually.of_forall (sum_exp_pos f))
    (zero_mem_interior_integrableExpSet_log_sum_exp hf hR hb hμ)

/-- **The replica trick**, logarithmic form: `t⁻¹ log 𝔼 Z ^ t → 𝔼 log Z` as `t → 0+`. This is
the step "`log 𝔼 X ^ n ≈ n 𝔼 log X`" of Krzakala--Zdeborová, Section 2.2.2 (d). -/
theorem tendsto_log_integral_sum_exp_rpow_div (hf : ∀ a, Measurable (f a)) (hR : 0 ≤ R)
    (hb : ∀ a h, |f a h| ≤ C + R * ∑ i, |h i|)
    (hμ : ∀ c : ℝ, Integrable (fun x => Real.exp (c * |x|)) μ) :
    Tendsto (fun t : ℝ => Real.log (∫ h, (∑ a, Real.exp (f a h)) ^ t
        ∂(Measure.pi fun _ : ι => μ)) / t) (𝓝[>] 0)
      (𝓝 (∫ h, Real.log (∑ a, Real.exp (f a h)) ∂(Measure.pi fun _ : ι => μ))) :=
  tendsto_log_integral_rpow_div_zero_pos (Eventually.of_forall (sum_exp_pos f))
    (zero_mem_interior_integrableExpSet_log_sum_exp hf hR hb hμ)

end ProbabilityTheory
