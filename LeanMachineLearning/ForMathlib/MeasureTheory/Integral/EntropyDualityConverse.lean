/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import TauCeti.MeasureTheory.Integral.Entropy.Basic
import Mathlib.MeasureTheory.Integral.IntegrableOn

/-!
# The functions that satisfy the duality bound for the entropy

The duality formula says that `∫ U g dμ ≤ Ent g` for every density `g` if `∫ exp U dμ = 1`. Here we
prove the converse: if the bound holds for all bounded densities `g`, then `∫ exp U dμ ≤ 1`.

## Main results

* `MeasureTheory.Measure.lintegral_exp_le_one_of_integral_mul_le_entropy`

## References

* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities*, Oxford University Press
  (2013), Theorem 4.13, second part.
-/

public section

open Real Set

namespace MeasureTheory.Measure

variable {α : Type*} {mα : MeasurableSpace α} {μ : Measure α}

/-- The bound for the integral of `exp U` over a set on which `U` is bounded. The bound for the
entropy is applied to the density proportional to `exp U` on this set. -/
private theorem setIntegral_exp_le_one [IsFiniteMeasure μ] {U : α → ℝ} (hU : Measurable U)
    (h : ∀ g : α → ℝ, Measurable g → (∀ x, 0 ≤ g x) → (∃ C, ∀ x, g x ≤ C ∧ |U x * g x| ≤ C) →
      ∫ x, g x ∂μ = 1 → ∫ x, U x * g x ∂μ ≤ entropy μ g)
    {s : Set α} (hs : MeasurableSet s) {C : ℝ} (hC : 0 ≤ C) (hsC : ∀ x ∈ s, |U x| ≤ C) :
    Integrable (s.indicator fun x => exp (U x)) μ ∧
      ∫ x, s.indicator (fun x => exp (U x)) x ∂μ ≤ 1 := by
  set f := s.indicator fun x => exp (U x) with hf
  have h0 (x : α) : 0 ≤ f x := indicator_nonneg (fun x _ => (exp_pos _).le) x
  have hbound (x : α) : f x ≤ exp C :=
    indicator_apply_le' (fun hx => exp_le_exp.2 ((le_abs_self _).trans (hsC x hx)))
      fun _ => (exp_pos _).le
  have hint : Integrable f μ :=
    .of_bound (hU.exp.indicator hs).aestronglyMeasurable (exp C) (.of_forall fun x =>
      (Real.norm_of_nonneg (h0 x)).trans_le (hbound x))
  refine ⟨hint, ?_⟩
  set Z := ∫ x, f x ∂μ with hZ
  rcases (integral_nonneg h0 : 0 ≤ Z).eq_or_lt with hZ0 | hZ0
  · exact hZ0.symm.trans_le zero_le_one
  have hg1 : ∫ x, f x / Z ∂μ = 1 := by rw [integral_div, div_self hZ0.ne']
  have hgC (x : α) : f x / Z ≤ exp C / Z := div_le_div_of_nonneg_right (hbound x) hZ0.le
  have hg0 (x : α) : 0 ≤ f x / Z := div_nonneg (h0 x) hZ0.le
  have hUg (x : α) : |U x * (f x / Z)| ≤ C * (exp C / Z) := by
    by_cases hx : x ∈ s
    · rw [abs_mul, abs_of_nonneg (hg0 x)]
      exact mul_le_mul (hsC x hx) (hgC x) (hg0 x) hC
    · simp only [hf, indicator_of_notMem hx, zero_div, mul_zero, abs_zero]
      positivity
  have hlog (x : α) : f x / Z * log (f x / Z) = U x * (f x / Z) - log Z * (f x / Z) := by
    by_cases hx : x ∈ s
    · simp only [hf, indicator_of_mem hx]
      rw [log_div (exp_pos _).ne' hZ0.ne', log_exp]
      ring
    · simp [hf, indicator_of_notMem hx]
  have hgm : Measurable fun x => f x / Z := (hU.exp.indicator hs).div_const Z
  have hUgi : Integrable (fun x => U x * (f x / Z)) μ :=
    .of_bound (hU.mul hgm).aestronglyMeasurable _ (.of_forall hUg)
  have h1 := h _ hgm hg0 ⟨max (exp C / Z) (C * (exp C / Z)), fun x =>
    ⟨(hgC x).trans (le_max_left _ _), (hUg x).trans (le_max_right _ _)⟩⟩ hg1
  simp only [entropy_def, hlog, hg1, log_one, mul_zero, sub_zero] at h1
  rw [integral_sub hUgi ((hint.div_const Z).const_mul _), integral_const_mul, hg1] at h1
  exact (log_nonpos_iff hZ0.le).1 (by linarith)

/-- **The converse of the duality formula for the entropy.** Let `U` be a measurable function with
`∫ U g dμ ≤ Ent g` for every bounded measurable `g ≥ 0` with `∫ g dμ = 1` for which `U g` is
bounded. Then `∫ exp U dμ ≤ 1`. -/
theorem lintegral_exp_le_one_of_integral_mul_le_entropy [IsFiniteMeasure μ] {U : α → ℝ}
    (hU : Measurable U)
    (h : ∀ g : α → ℝ, Measurable g → (∀ x, 0 ≤ g x) → (∃ C, ∀ x, g x ≤ C ∧ |U x * g x| ≤ C) →
      ∫ x, g x ∂μ = 1 → ∫ x, U x * g x ∂μ ≤ entropy μ g) :
    ∫⁻ x, ENNReal.ofReal (exp (U x)) ∂μ ≤ 1 := by
  -- the sets on which `U` is bounded
  set A : ℕ → Set α := fun n => {x | |U x| ≤ n} with hA
  have hAm (n : ℕ) : MeasurableSet (A n) :=
    measurableSet_le (continuous_abs.measurable.comp hU) measurable_const
  have key (n : ℕ) := setIntegral_exp_le_one hU h (hAm n) (Nat.cast_nonneg n) fun _ hx => hx
  -- monotone convergence
  have hsup (x : α) : ENNReal.ofReal (exp (U x)) =
      ⨆ n, ENNReal.ofReal ((A n).indicator (fun x => exp (U x)) x) := by
    refine le_antisymm ?_ (iSup_le fun n => ENNReal.ofReal_le_ofReal
      (indicator_le_self' (fun _ _ => (exp_pos _).le) x))
    obtain ⟨n, hn⟩ := exists_nat_ge |U x|
    refine le_iSup_of_le n (le_of_eq ?_)
    rw [indicator_of_mem (show x ∈ A n from hn)]
  have hAmono : Monotone A := fun a b hab x (hx : |U x| ≤ a) => hx.trans (Nat.cast_le.2 hab)
  simp only [hsup]
  rw [lintegral_iSup (fun n => (hU.exp.indicator (hAm n)).ennreal_ofReal) fun a b hab x =>
    ENNReal.ofReal_le_ofReal
      (indicator_le_indicator_of_subset (hAmono hab) (fun _ => (exp_pos _).le) x)]
  refine iSup_le fun n => ?_
  rw [← ofReal_integral_eq_lintegral_ofReal (key n).1 (.of_forall
    (indicator_nonneg fun _ _ => (exp_pos _).le))]
  exact ENNReal.ofReal_le_one.2 (key n).2

end MeasureTheory.Measure
