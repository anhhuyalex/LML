/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Moments.MemLpExp
public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Log-partition functions `log ∫ exp f`

* `MeasureTheory.integral_exp_add_le_rpow_mul_rpow`: Hölder's inequality
  `∫ exp (a f + b g) ≤ (∫ exp f) ^ a (∫ exp g) ^ b` for `a + b = 1`.
* `MeasureTheory.convexOn_log_integral_exp`: `X ↦ log ∫ exp (Φ X x) dμ` is convex when every
  `Φ · x` is. This gives the convex sublevel sets in Talagrand's Lemma 4.5.1, and convexity of the
  cumulant-generating function (`ProbabilityTheory.convexOn_cgf`).
* `MeasureTheory.abs_log_integral_exp_sub_le`: `log ∫ exp` is `1`-Lipschitz for the uniform norm,
  the Lipschitz step of Lemma 4.5.1.

No measurability hypothesis is needed: integrability of `exp f` gives a.e. measurability of
`f = log ∘ exp ∘ f` (`Real.aemeasurable_of_aemeasurable_exp`).
-/

@[expose] public section

open MeasureTheory

namespace MeasureTheory

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- If `exp f` and `exp g` are integrable, so is `exp (a f + b g)` for `a, b ≥ 0`, `a + b = 1`
(convexity of `exp`). -/
theorem integrable_exp_add_of_integrable_exp {f g : α → ℝ} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) (hfi : Integrable (fun x => Real.exp (f x)) μ)
    (hgi : Integrable (fun x => Real.exp (g x)) μ) :
    Integrable (fun x => Real.exp (a * f x + b * g x)) μ := by
  have hf := Real.aemeasurable_of_aemeasurable_exp hfi.1.aemeasurable
  have hg := Real.aemeasurable_of_aemeasurable_exp hgi.1.aemeasurable
  have hm := Real.measurable_exp.comp_aemeasurable ((hf.const_mul a).add (hg.const_mul b))
  refine ((hfi.const_mul a).add (hgi.const_mul b)).mono' hm.aestronglyMeasurable
    (ae_of_all _ fun x => ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  have := convexOn_exp.2 (Set.mem_univ (f x)) (Set.mem_univ (g x)) ha hb hab
  simpa [smul_eq_mul] using this

/-- **Hölder's inequality for exponentials.** For `a, b > 0` with `a + b = 1`,
`∫ exp (a f + b g) ≤ (∫ exp f) ^ a * (∫ exp g) ^ b`. -/
theorem integral_exp_add_le_rpow_mul_rpow {f g : α → ℝ} {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hab : a + b = 1) (hfi : Integrable (fun x => Real.exp (f x)) μ)
    (hgi : Integrable (fun x => Real.exp (g x)) μ) :
    ∫ x, Real.exp (a * f x + b * g x) ∂μ ≤
      (∫ x, Real.exp (f x) ∂μ) ^ a * (∫ x, Real.exp (g x) ∂μ) ^ b := by
  have hf := Real.aemeasurable_of_aemeasurable_exp hfi.1.aemeasurable
  have hg := Real.aemeasurable_of_aemeasurable_exp hgi.1.aemeasurable
  have hpq := Real.HolderConjugate.inv_inv ha hb hab
  have hfL : MemLp (fun x => Real.exp (a * f x)) (ENNReal.ofReal a⁻¹) μ :=
    ProbabilityTheory.memLp_exp_mul_of_integrable_exp_mul (c := a) hf.aestronglyMeasurable
      (inv_pos.2 ha) (by simpa only [inv_mul_cancel₀ ha.ne', one_mul] using hfi)
  have hgL : MemLp (fun x => Real.exp (b * g x)) (ENNReal.ofReal b⁻¹) μ :=
    ProbabilityTheory.memLp_exp_mul_of_integrable_exp_mul (c := b) hg.aestronglyMeasurable
      (inv_pos.2 hb) (by simpa only [inv_mul_cancel₀ hb.ne', one_mul] using hgi)
  have key := integral_mul_le_Lp_mul_Lq_of_nonneg hpq
    (ae_of_all _ fun x => (Real.exp_pos _).le) (ae_of_all _ fun x => (Real.exp_pos _).le) hfL hgL
  have e1 : ∫ x, Real.exp (a * f x) * Real.exp (b * g x) ∂μ =
      ∫ x, Real.exp (a * f x + b * g x) ∂μ :=
    integral_congr_ae (ae_of_all _ fun x => (Real.exp_add _ _).symm)
  have e2 : ∫ x, Real.exp (a * f x) ^ a⁻¹ ∂μ = ∫ x, Real.exp (f x) ∂μ :=
    integral_congr_ae (ae_of_all _ fun x => by
      dsimp only; rw [← Real.exp_mul, mul_comm a, mul_assoc, mul_inv_cancel₀ ha.ne', mul_one])
  have e3 : ∫ x, Real.exp (b * g x) ^ b⁻¹ ∂μ = ∫ x, Real.exp (g x) ∂μ :=
    integral_congr_ae (ae_of_all _ fun x => by
      dsimp only; rw [← Real.exp_mul, mul_comm b, mul_assoc, mul_inv_cancel₀ hb.ne', mul_one])
  rw [e1, e2, e3, one_div, one_div, inv_inv, inv_inv] at key
  exact key

/-- **Convexity of a log-partition function in a parameter.** If `X ↦ Φ X x` is convex on a convex
set `s` for every `x`, then `X ↦ log ∫ exp (Φ X x) dμ` is convex on `s` (Hölder's inequality). -/
theorem convexOn_log_integral_exp [NeZero μ] {V : Type*} [AddCommGroup V] [Module ℝ V]
    {s : Set V} (hs : Convex ℝ s) {Φ : V → α → ℝ} (hΦ : ∀ x, ConvexOn ℝ s fun X => Φ X x)
    (hi : ∀ X ∈ s, Integrable (fun x => Real.exp (Φ X x)) μ) :
    ConvexOn ℝ s fun X => Real.log (∫ x, Real.exp (Φ X x) ∂μ) := by
  refine ⟨hs, fun X hX Y hY a b ha hb hab => ?_⟩
  rcases ha.eq_or_lt with rfl | ha'
  · obtain rfl : b = 1 := by linarith
    simp
  rcases hb.eq_or_lt with rfl | hb'
  · obtain rfl : a = 1 := by linarith
    simp
  have hpos : ∀ Z ∈ s, 0 < ∫ x, Real.exp (Φ Z x) ∂μ := fun Z hZ =>
    integral_exp_pos (hi Z hZ)
  have hcomb := integrable_exp_add_of_integrable_exp ha hb hab (hi X hX) (hi Y hY)
  have hle : ∫ x, Real.exp (Φ (a • X + b • Y) x) ∂μ ≤
      ∫ x, Real.exp (a * Φ X x + b * Φ Y x) ∂μ :=
    integral_mono (hi _ (hs hX hY ha hb hab)) hcomb fun x =>
      Real.exp_le_exp.2 (by simpa [smul_eq_mul] using (hΦ x).2 hX hY ha hb hab)
  have hH := integral_exp_add_le_rpow_mul_rpow ha' hb' hab (hi X hX) (hi Y hY)
  simp only [smul_eq_mul]
  calc Real.log (∫ x, Real.exp (Φ (a • X + b • Y) x) ∂μ)
      ≤ Real.log ((∫ x, Real.exp (Φ X x) ∂μ) ^ a * (∫ x, Real.exp (Φ Y x) ∂μ) ^ b) :=
        Real.log_le_log (hpos _ (hs hX hY ha hb hab)) (hle.trans hH)
    _ = a * Real.log (∫ x, Real.exp (Φ X x) ∂μ) + b * Real.log (∫ x, Real.exp (Φ Y x) ∂μ) := by
        rw [Real.log_mul (Real.rpow_pos_of_pos (hpos X hX) a).ne'
          (Real.rpow_pos_of_pos (hpos Y hY) b).ne', Real.log_rpow (hpos X hX),
          Real.log_rpow (hpos Y hY)]

/-- If `f ≤ g + M` a.e., then `log ∫ exp f ≤ log ∫ exp g + M`. -/
theorem log_integral_exp_le_log_integral_exp_add [NeZero μ] {f g : α → ℝ}
    (hfi : Integrable (fun x => Real.exp (f x)) μ) (hgi : Integrable (fun x => Real.exp (g x)) μ)
    {M : ℝ} (h : ∀ᵐ x ∂μ, f x ≤ g x + M) :
    Real.log (∫ x, Real.exp (f x) ∂μ) ≤ Real.log (∫ x, Real.exp (g x) ∂μ) + M := by
  rw [← Real.log_exp M, ← Real.log_mul (integral_exp_pos hgi).ne' (Real.exp_pos _).ne',
    ← integral_mul_const]
  refine Real.log_le_log (integral_exp_pos hfi) (integral_mono_ae hfi (hgi.mul_const _) ?_)
  filter_upwards [h] with x hx
  rw [← Real.exp_add]; exact Real.exp_le_exp.2 hx

/-- **`log ∫ exp` is `1`-Lipschitz for the uniform norm:** if `|f - g| ≤ M` a.e., then
`|log ∫ exp f - log ∫ exp g| ≤ M`. -/
theorem abs_log_integral_exp_sub_le [NeZero μ] {f g : α → ℝ}
    (hfi : Integrable (fun x => Real.exp (f x)) μ) (hgi : Integrable (fun x => Real.exp (g x)) μ)
    {M : ℝ} (h : ∀ᵐ x ∂μ, |f x - g x| ≤ M) :
    |Real.log (∫ x, Real.exp (f x) ∂μ) - Real.log (∫ x, Real.exp (g x) ∂μ)| ≤ M := by
  rw [abs_sub_le_iff]
  constructor
  · have := log_integral_exp_le_log_integral_exp_add hfi hgi
      (h.mono fun x hx => by linarith [(abs_le.1 hx).2])
    linarith
  · have := log_integral_exp_le_log_integral_exp_add hgi hfi
      (h.mono fun x hx => by linarith [(abs_le.1 hx).1])
    linarith

end MeasureTheory
