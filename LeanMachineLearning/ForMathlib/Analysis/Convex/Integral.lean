/-
Copyright (c) 2026 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/
module

public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.Convex.SpecificFunctions.Pow

/-!
# Jensen's inequality for the norm to a power

## Main statements

* `norm_integral_rpow_le_integral_norm_rpow`: for a probability measure `μ` and `1 ≤ p < ∞`,
  `‖∫ x, f x ∂μ‖ ^ p ≤ ∫ x, ‖f x‖ ^ p ∂μ`.
* `sq_norm_integral_le_integral_sq_norm`: the case `p = 2`.
* `MeasureTheory.pow_integral_le_integral_pow_of_even`: `(∫ f)ⁿ ≤ ∫ fⁿ` for an even `n`;
  `MeasureTheory.sq_integral_le_integral_sq` is the case `n = 2`. No measurability is needed.
* `integral_exp_mul_le_exp_mul_of_integral_exp_le`: `∫ exp (s f) ≤ exp (s B)` for `0 ≤ s ≤ 1`
  if `∫ exp f ≤ exp B`.
* `integral_rpow_le_integral_rpow_rpow`: Lyapunov, `∫ f ^ p ≤ (∫ f ^ q) ^ (p / q)` for
  `0 ≤ p ≤ q`.
* `MeasureTheory.one_le_integral_abs_pow_of_integral_sq_eq_one`: a variable with second moment one
  has absolute moments of all orders `p ≥ 2` at least one.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

/-- **Jensen's inequality** for the convex function `x ↦ ‖x‖ ^ p`, `1 ≤ p`. -/
lemma norm_integral_rpow_le_integral_norm_rpow
    {α E : Type*} {mα : MeasurableSpace α} {μ : Measure α} [IsProbabilityMeasure μ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : α → E} {p : ℝ≥0∞}
    (hp1 : 1 ≤ p) (hp_top : p ≠ ∞) (hf : MemLp f p μ) :
    ‖∫ x, f x ∂μ‖ ^ p.toReal ≤ ∫ x, ‖f x‖ ^ p.toReal ∂μ := by
  have hp0 : p ≠ 0 := by positivity
  have hp1' : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp_top hp1
  calc ‖∫ x, f x ∂μ‖ ^ p.toReal
  _ ≤ (∫ x, ‖f x‖ ∂μ) ^ p.toReal := by
    gcongr
    exact norm_integral_le_integral_norm _
  _ ≤ ∫ x, ‖f x‖ ^ p.toReal ∂μ :=
    ConvexOn.map_integral_le (convexOn_rpow hp1')
      (Real.continuous_rpow_const (by positivity)).continuousOn isClosed_Ici
      (ae_of_all _ fun x ↦ norm_nonneg _) (hf.integrable hp1).norm
      ((integrable_norm_rpow_iff hf.aestronglyMeasurable hp0 hp_top).mpr hf)

/-- The squared norm of a mean is at most the mean of the squared norm. -/
lemma sq_norm_integral_le_integral_sq_norm
    {α E : Type*} {mα : MeasurableSpace α} {μ : Measure α} [IsProbabilityMeasure μ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : α → E} (hf : MemLp f 2 μ) :
    ‖∫ x, f x ∂μ‖ ^ 2 ≤ ∫ x, ‖f x‖ ^ 2 ∂μ := by
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
    norm_integral_rpow_le_integral_norm_rpow one_le_two ENNReal.ofNat_ne_top hf

/-- **Concave Jensen's inequality for `x ↦ x ^ p` with `0 ≤ p ≤ 1`:** for an a.e. nonnegative
integrable `f` under a probability measure `μ`, `f ^ p` is integrable and
`∫ x, f x ^ p ∂μ ≤ (∫ x, f x ∂μ) ^ p`. -/
lemma integral_rpow_le_rpow_integral
    {α : Type*} {mα : MeasurableSpace α} {μ : Measure α} [IsProbabilityMeasure μ]
    {f : α → ℝ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hf0 : 0 ≤ᵐ[μ] f)
    (hf : Integrable f μ) :
    Integrable (fun x => f x ^ p) μ ∧ ∫ x, f x ^ p ∂μ ≤ (∫ x, f x ∂μ) ^ p := by
  have hnorm_p : Integrable (fun x => ‖f x‖ ^ p) μ :=
    integrable_norm_rpow_of_le hf.aestronglyMeasurable hp0 zero_le_one hp1
      (by simpa only [Real.rpow_one] using hf.norm)
  have hfp : Integrable (fun x => f x ^ p) μ :=
    hnorm_p.congr (hf0.mono fun x hx => by simp only [Real.norm_of_nonneg hx])
  refine ⟨hfp, ?_⟩
  exact ConcaveOn.le_map_integral (Real.concaveOn_rpow hp0 hp1)
    (Real.continuous_rpow_const hp0).continuousOn isClosed_Ici hf0 hf hfp

/-- **Jensen's inequality for exponential moments:** if `∫ exp f ≤ exp B` and `0 ≤ s ≤ 1`, then
`exp (s f)` is integrable and `∫ exp (s f) ≤ exp (s B)`. -/
lemma integral_exp_mul_le_exp_mul_of_integral_exp_le
    {α : Type*} {mα : MeasurableSpace α} {μ : Measure α} [IsProbabilityMeasure μ]
    {f : α → ℝ} {s B : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hf : Integrable (fun x => Real.exp (f x)) μ) (hB : ∫ x, Real.exp (f x) ∂μ ≤ Real.exp B) :
    Integrable (fun x => Real.exp (s * f x)) μ ∧
      ∫ x, Real.exp (s * f x) ∂μ ≤ Real.exp (s * B) := by
  have h := integral_rpow_le_rpow_integral hs0 hs1
    (ae_of_all _ fun x => (Real.exp_pos (f x)).le) hf
  simp only [← Real.exp_mul, mul_comm _ s] at h
  refine ⟨h.1, h.2.trans ((Real.rpow_le_rpow (integral_nonneg fun _ => (Real.exp_pos _).le) hB
    hs0).trans_eq ?_)⟩
  rw [← Real.exp_mul, mul_comm]

/-- **Monotonicity of `L^p` norms under a probability measure (Lyapunov's inequality):** for an
a.e. nonnegative `f` with `f ^ q` integrable and `0 ≤ p ≤ q`, `f ^ p` is integrable and
`∫ x, f x ^ p ∂μ ≤ (∫ x, f x ^ q ∂μ) ^ (p / q)`. This is `integral_rpow_le_rpow_integral` applied
to `f ^ q` with exponent `p / q`. -/
lemma integral_rpow_le_integral_rpow_rpow
    {α : Type*} {mα : MeasurableSpace α} {μ : Measure α} [IsProbabilityMeasure μ]
    {f : α → ℝ} {p q : ℝ} (hp0 : 0 ≤ p) (hpq : p ≤ q) (hf0 : 0 ≤ᵐ[μ] f)
    (hf : Integrable (fun x => f x ^ q) μ) :
    Integrable (fun x => f x ^ p) μ ∧ ∫ x, f x ^ p ∂μ ≤ (∫ x, f x ^ q ∂μ) ^ (p / q) := by
  rcases (hp0.trans hpq).eq_or_lt with hq | hq
  · have hp : p = 0 := le_antisymm (hq ▸ hpq) hp0
    subst hp
    simp [← hq]
  have h := integral_rpow_le_rpow_integral (div_nonneg hp0 hq.le) ((div_le_one hq).2 hpq)
    (hf0.mono fun x hx => Real.rpow_nonneg hx q) hf
  have heq : (fun x => (f x ^ q) ^ (p / q)) =ᵐ[μ] fun x => f x ^ p :=
    hf0.mono fun x (hx : 0 ≤ f x) => by
      simp only [← Real.rpow_mul hx, mul_div_cancel₀ _ hq.ne']
  exact ⟨h.1.congr heq, (integral_congr_ae heq).symm.trans_le h.2⟩

namespace MeasureTheory

/-- If the second moment of a real variable is one, then its absolute moments of the orders `p ≥ 2`
are at least one, by Lyapunov's inequality. -/
theorem one_le_integral_abs_pow_of_integral_sq_eq_one {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ} {p : ℕ} (hp : 2 ≤ p)
    (hX : Integrable (fun ω => |X ω| ^ p) P) (h2 : ∫ ω, X ω ^ 2 ∂P = 1) :
    1 ≤ ∫ ω, |X ω| ^ p ∂P := by
  have h := (integral_rpow_le_integral_rpow_rpow (f := fun ω => |X ω|) (p := 2) (q := p)
    zero_le_two (by exact_mod_cast hp) (ae_of_all P fun _ => abs_nonneg _)
    (by simpa only [Real.rpow_natCast] using hX)).2
  simp only [Real.rpow_natCast, Real.rpow_ofNat, sq_abs, h2] at h
  by_contra! hlt
  exact h.not_gt (Real.rpow_lt_one (integral_nonneg fun _ => by positivity) hlt (by positivity))

/-- **Jensen's inequality for an even power:** `(∫ f)ⁿ ≤ ∫ fⁿ` for a probability measure and an
even exponent `n`, given that `fⁿ` is integrable. No integrability of `f` is needed: otherwise
`∫ f = 0` and `fⁿ ≥ 0`. -/
theorem pow_integral_le_integral_pow_of_even {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {f : Ω → ℝ} {n : ℕ} (hn : Even n)
    (hfn : Integrable (fun w => f w ^ n) P) : (∫ w, f w ∂P) ^ n ≤ ∫ w, f w ^ n ∂P := by
  by_cases hf : Integrable f P
  · simpa [average_eq_integral] using (hn.convexOn_pow (𝕜 := ℝ)).map_integral_le
      (continuous_pow n).continuousOn isClosed_univ (ae_of_all _ fun _ => Set.mem_univ _) hf hfn
  rw [integral_undef hf]
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  rw [zero_pow hn0]
  exact integral_nonneg fun w => hn.pow_nonneg _

/-- The square of a mean is at most the mean of the square: the case `n = 2` of
`pow_integral_le_integral_pow_of_even`. -/
theorem sq_integral_le_integral_sq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {f : Ω → ℝ} (hf : Integrable (fun w => f w ^ 2) P) :
    (∫ w, f w ∂P) ^ 2 ≤ ∫ w, f w ^ 2 ∂P :=
  pow_integral_le_integral_pow_of_even even_two hf

/-- The square of a mean absolute value is at most the mean of the square. -/
theorem sq_integral_abs_le_integral_sq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {f : Ω → ℝ} (hf : Integrable (fun w => f w ^ 2) P) :
    (∫ w, |f w| ∂P) ^ 2 ≤ ∫ w, f w ^ 2 ∂P := by
  simpa only [sq_abs] using sq_integral_le_integral_sq (f := fun w => |f w|)
    (by simpa only [sq_abs] using hf)

/-- Jensen's inequality for the reciprocal of an almost everywhere positive function. -/
theorem inv_integral_le_integral_inv {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {f : Ω → ℝ} (hpos : ∀ᵐ w ∂P, 0 < f w)
    (hfi : Integrable (fun w => (f w)⁻¹) P) :
    (∫ w, f w ∂P)⁻¹ ≤ ∫ w, (f w)⁻¹ ∂P := by
  by_cases hf : Integrable f P
  swap
  · rw [integral_undef hf, inv_zero]
    exact integral_nonneg_of_ae (hpos.mono fun _ h => (inv_pos.2 h).le)
  set t := ∫ w, f w ∂P with ht
  have ht0 : 0 < t := by
    refine lt_of_le_of_ne (integral_nonneg_of_ae (hpos.mono fun _ h => h.le)) fun h => ?_
    have h0 := (integral_eq_zero_iff_of_nonneg_ae (hpos.mono fun _ h => h.le) hf).1 h.symm
    obtain ⟨w, hw, hw'⟩ := (hpos.and h0).exists
    exact hw.ne' hw'
  -- the tangent line of `x⁻¹` at `t`
  have hle : ∀ᵐ w ∂P, 2 * t⁻¹ - (t⁻¹) ^ 2 * f w ≤ (f w)⁻¹ := hpos.mono fun w hw => by
    have h : (f w)⁻¹ - (2 * t⁻¹ - (t⁻¹) ^ 2 * f w) = (f w - t) ^ 2 / (f w * t ^ 2) := by
      field_simp
      ring
    have : 0 ≤ (f w - t) ^ 2 / (f w * t ^ 2) := by positivity
    linarith
  have h := integral_mono_ae ((integrable_const (2 * t⁻¹)).sub (hf.const_mul ((t⁻¹) ^ 2))) hfi hle
  rw [integral_sub' (integrable_const _) (hf.const_mul _), integral_const, probReal_univ,
    one_smul, integral_const_mul, ← ht] at h
  refine le_of_eq_of_le ?_ h
  field_simp
  ring

end MeasureTheory
