/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.InformationTheory.KullbackLeibler.Basic
import TauCeti.InformationTheory.KullbackLeibler.Variational

/-!
# Exponential moments and the relative entropy

Let `μ` be a probability measure and `Y` a measurable function. The logarithm of the exponential
moment of `Y` is at most `c` if and only if `∫ Y ∂ν ≤ D(ν ‖ μ) + c` for all probability measures `ν`
of finite relative entropy for which `Y` is integrable. No integrability under `μ` is assumed: the
finiteness of the exponential moment is part of the conclusion.

One direction is the inequality of Donsker and Varadhan. For the other direction, let `ν` have a
density proportional to `exp Y` on the set `{Y ≤ n}` and zero elsewhere. Then `Y` is integrable
under `ν`, and there is equality with the integral of `exp Y` over `{Y ≤ n}` in place of the full
one. Now let `n` tend to infinity.

For `Y = l (Z - ∫ Z ∂μ)` and all `l` in a set this is the transportation lemma: a bound `φ` for the
logarithmic moment generating function is equivalent to a bound for the change of the mean of `Z`
in terms of the relative entropy. Neither convexity nor smoothness of `φ` is needed.

## Main results

* `InformationTheory.integrable_exp_and_log_integral_exp_le_iff`: the equivalence for one function.
* `InformationTheory.forall_log_integral_exp_mul_sub_le_iff`: the transportation lemma.

## References

* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities*, Oxford University Press
  (2013), Corollary 4.14 and Lemma 4.18.
-/

public section

open MeasureTheory Real Set
open scoped ENNReal

namespace InformationTheory

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {Y : Ω → ℝ}
  {c : ℝ}

/-- The function `y exp y` is bounded on every half-line `(-∞, a]`. -/
private theorem abs_mul_exp_le {y a : ℝ} (ha : 0 ≤ a) (hy : y ≤ a) :
    |y| * exp y ≤ 1 + a * exp a := by
  rcases le_total 0 y with h | h
  · rw [abs_of_nonneg h]
    have : y * exp y ≤ a * exp a := by gcongr
    linarith
  · have h1 : -y * exp y ≤ 1 := by
      calc -y * exp y ≤ exp (-y) * exp y := by
            gcongr
            linarith [add_one_le_exp (-y)]
        _ = 1 := by rw [← exp_add, neg_add_cancel, exp_zero]
    rw [abs_of_nonpos h]
    linarith [mul_nonneg ha (exp_pos a).le]

/-- **The extremal measures.** For a set `S` of positive measure on which `Y` is bounded above, the
probability measure with a density proportional to `exp Y` on `S` satisfies
`D(ν ‖ μ) = ∫ Y ∂ν - log ∫ x in S, exp (Y x) ∂μ`. -/
private theorem exists_toReal_klDiv_eq (hY : Measurable Y) {S : Set Ω} (hS : MeasurableSet S)
    (hS0 : μ S ≠ 0) {a : ℝ} (ha : 0 ≤ a) (hSa : ∀ x ∈ S, Y x ≤ a) :
    ∃ ν : Measure Ω, IsProbabilityMeasure ν ∧ klDiv ν μ ≠ ∞ ∧ Integrable Y ν ∧
      (klDiv ν μ).toReal = ∫ x, Y x ∂ν - log (∫ x in S, exp (Y x) ∂μ) := by
  have hint : IntegrableOn (fun x ↦ exp (Y x)) S μ :=
    Measure.integrableOn_of_bounded (measure_ne_top _ _) hY.exp.aestronglyMeasurable (M := exp a)
      ((ae_restrict_iff' hS).2 (ae_of_all _ fun x hx ↦ by
        rw [norm_of_nonneg (exp_pos _).le]
        exact exp_le_exp.2 (hSa x hx)))
  set Z := ∫ x in S, exp (Y x) ∂μ
  have : NeZero (μ.restrict S) := ⟨Measure.restrict_eq_zero.not.2 hS0⟩
  have hZ : 0 < Z := integral_exp_pos hint
  let D : Ω → ℝ≥0∞ := S.indicator fun x ↦ ENNReal.ofReal (exp (Y x) / Z)
  have hD : Measurable D := (hY.exp.div_const Z).ennreal_ofReal.indicator hS
  set ν := μ.withDensity D
  have hν : IsProbabilityMeasure ν := ⟨by
    have h1 := ofReal_integral_eq_lintegral_ofReal (hint.div_const Z)
      (ae_of_all _ fun x ↦ by positivity)
    rw [integral_div, div_self hZ.ne', ENNReal.ofReal_one] at h1
    rw [withDensity_apply _ .univ, Measure.restrict_univ, lintegral_indicator hS, ← h1]⟩
  have hac : ν ≪ μ := withDensity_absolutelyContinuous μ D
  have hYν : Integrable Y ν := by
    rw [integrable_withDensity_iff_integrable_smul' hD (ae_of_all _ fun x ↦ by
      by_cases hx : x ∈ S <;> simp [D, hx])]
    refine .of_bound (hD.ennreal_toReal.smul hY).aestronglyMeasurable ((1 + a * exp a) / Z)
      (ae_of_all _ fun x ↦ ?_)
    by_cases hx : x ∈ S
    · simp only [D, indicator_of_mem hx, ENNReal.toReal_ofReal (div_pos (exp_pos _) hZ).le]
      rw [norm_smul, norm_of_nonneg (div_pos (exp_pos _) hZ).le, norm_eq_abs, div_mul_eq_mul_div]
      gcongr
      exact (mul_comm _ _).trans_le (abs_mul_exp_le ha (hSa x hx))
    · simp only [D, indicator_of_notMem hx, ENNReal.toReal_zero, zero_smul, norm_zero]
      positivity
  have hllr : llr ν μ =ᵐ[ν] fun x ↦ Y x - log Z := by
    have h1 : ∀ᵐ x ∂ν, x ∈ S := (ae_withDensity_iff hD).2 (ae_of_all _ fun x hx ↦ by
      by_contra h
      exact hx (indicator_of_notMem h _))
    filter_upwards [h1, hac (Measure.rnDeriv_withDensity μ hD)] with x hx hr
    rw [llr_def]
    beta_reduce
    rw [hr]
    simp only [D, indicator_of_mem hx, ENNReal.toReal_ofReal (div_pos (exp_pos _) hZ).le]
    rw [log_div (exp_pos _).ne' hZ.ne', log_exp]
  have hli : Integrable (llr ν μ) ν := (hYν.sub (integrable_const _)).congr hllr.symm
  refine ⟨ν, hν, klDiv_ne_top hac hli, hYν, ?_⟩
  rw [toReal_klDiv hac hli, integral_congr_ae hllr, integral_sub hYν (integrable_const _)]
  simp

/-- **Exponential moments and relative entropy.** For a probability measure `μ`, the function
`exp Y` is integrable with `log ∫ exp Y ∂μ ≤ c` if and only if `∫ Y ∂ν ≤ D(ν ‖ μ) + c` for all
probability measures `ν` of finite relative entropy for which `Y` is integrable. -/
theorem integrable_exp_and_log_integral_exp_le_iff (hY : AEMeasurable Y μ) :
    (Integrable (fun x ↦ exp (Y x)) μ ∧ log (∫ x, exp (Y x) ∂μ) ≤ c) ↔
      ∀ (ν : Measure Ω), IsProbabilityMeasure ν → klDiv ν μ ≠ ∞ → Integrable Y ν →
        ∫ x, Y x ∂ν ≤ (klDiv ν μ).toReal + c := by
  refine ⟨fun ⟨hi, hc⟩ ν _ hν hYν ↦ ?_, fun h ↦ ?_⟩
  · have := (ENNReal.ofReal_le_iff_le_toReal hν).1
      (TauCeti.ofReal_integral_sub_log_integral_exp_le_klDiv hYν hi)
    linarith
  -- It suffices to treat a measurable version of `Y`.
  wlog hYm : Measurable Y generalizing Y
  · have hmk := hY.ae_eq_mk
    have := this hY.measurable_mk.aemeasurable (fun ν hν hfin hint ↦ by
      have hνmk : Y =ᵐ[ν] hY.mk Y := (klDiv_ne_top_iff.1 hfin).1 hmk
      rw [← integral_congr_ae hνmk]
      exact h ν hν hfin (hint.congr hνmk.symm)) hY.measurable_mk
    have hexp : (fun x ↦ exp (Y x)) =ᵐ[μ] fun x ↦ exp (hY.mk Y x) := hmk.fun_comp exp
    rw [integral_congr_ae hexp]
    exact ⟨this.1.congr hexp.symm, this.2⟩
  let S (n : ℕ) : Set Ω := {x | Y x ≤ n}
  have hS (n : ℕ) : MeasurableSet (S n) := measurableSet_le hYm measurable_const
  have hbound (n : ℕ) : ∫⁻ x in S n, ENNReal.ofReal (exp (Y x)) ∂μ ≤ ENNReal.ofReal (exp c) := by
    by_cases h0 : μ (S n) = 0
    · simp [Measure.restrict_eq_zero.2 h0]
    obtain ⟨ν, hν, hfin, hYν, hkl⟩ :=
      exists_toReal_klDiv_eq hYm (hS n) h0 (Nat.cast_nonneg n) fun x hx ↦ hx
    have h1 := h ν hν hfin hYν
    have hint : IntegrableOn (fun x ↦ exp (Y x)) (S n) μ :=
      Measure.integrableOn_of_bounded (measure_ne_top _ _) hYm.exp.aestronglyMeasurable
        (M := exp n) ((ae_restrict_iff' (hS n)).2 (ae_of_all _ fun x hx ↦ by
          rw [norm_of_nonneg (exp_pos _).le]
          exact exp_le_exp.2 hx))
    have : NeZero (μ.restrict (S n)) := ⟨Measure.restrict_eq_zero.not.2 h0⟩
    rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun x ↦ (exp_pos _).le)]
    exact ENNReal.ofReal_le_ofReal ((log_le_iff_le_exp (integral_exp_pos hint)).1 (by linarith))
  have hU : ⋃ n, S n = univ := iUnion_eq_univ_iff.2 fun x ↦ exists_nat_ge (Y x)
  have hlin : ∫⁻ x, ENNReal.ofReal (exp (Y x)) ∂μ ≤ ENNReal.ofReal (exp c) := by
    have hmono : Monotone S := fun m n hmn x (hx : Y x ≤ m) ↦ hx.trans (Nat.cast_le.2 hmn)
    rw [← setLIntegral_univ, ← hU, setLIntegral_iUnion_of_directed _ hmono.directed_le]
    exact iSup_le hbound
  have hi : Integrable (fun x ↦ exp (Y x)) μ := ⟨hYm.exp.aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun x ↦ (exp_pos _).le)).2
      (hlin.trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨hi, (log_le_iff_le_exp (integral_exp_pos hi)).2 ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun x ↦ (exp_pos _).le)] at hlin
  exact (ENNReal.ofReal_le_ofReal_iff (exp_pos _).le).1 hlin

/-- **The transportation lemma.** Let `Λ` be a set of positive numbers and `φ` any function. The
logarithmic moment generating function of `Z - ∫ Z ∂μ` is at most `φ` on `Λ` if and only if every
probability measure `ν` of finite relative entropy for which `Z` is integrable changes the mean of
`Z` at most by `(D(ν ‖ μ) + φ l) / l`, for all `l ∈ Λ`. -/
theorem forall_log_integral_exp_mul_sub_le_iff {Z : Ω → ℝ} (hZ : AEMeasurable Z μ) {Λ : Set ℝ}
    (hΛ : ∀ l ∈ Λ, 0 < l) {φ : ℝ → ℝ} :
    (∀ l ∈ Λ, Integrable (fun x ↦ exp (l * (Z x - ∫ y, Z y ∂μ))) μ ∧
        log (∫ x, exp (l * (Z x - ∫ y, Z y ∂μ)) ∂μ) ≤ φ l) ↔
      ∀ (ν : Measure Ω), IsProbabilityMeasure ν → klDiv ν μ ≠ ∞ → Integrable Z ν →
        ∀ l ∈ Λ, ∫ x, Z x ∂ν - ∫ x, Z x ∂μ ≤ ((klDiv ν μ).toReal + φ l) / l := by
  have hmean (ν : Measure Ω) [IsProbabilityMeasure ν] (hν : Integrable Z ν) (l : ℝ) :
      ∫ x, l * (Z x - ∫ y, Z y ∂μ) ∂ν = l * (∫ x, Z x ∂ν - ∫ x, Z x ∂μ) := by
    rw [integral_const_mul, integral_sub hν (integrable_const _)]
    simp
  have hiff (l : ℝ) := integrable_exp_and_log_integral_exp_le_iff (c := φ l)
    ((hZ.sub_const (∫ y, Z y ∂μ)).const_mul l)
  refine ⟨fun h ν _ hν hZν l hl ↦ ?_, fun h l hl ↦ (hiff l).2 fun ν _ hν hZν ↦ ?_⟩
  · have := (hiff l).1 (h l hl) ν inferInstance hν ((hZν.sub (integrable_const _)).const_mul l)
    rw [hmean ν hZν] at this
    rwa [le_div_iff₀' (hΛ l hl)]
  · have hZ' : Integrable Z ν := by
      refine (((integrable_const_mul_iff (hΛ l hl).ne'.isUnit _).1 hZν).add
        (integrable_const (∫ y, Z y ∂μ))).congr (ae_of_all _ fun x ↦ ?_)
      exact sub_add_cancel _ _
    rw [hmean ν hZ', ← le_div_iff₀' (hΛ l hl)]
    exact h ν inferInstance hν hZ' l hl

end InformationTheory
