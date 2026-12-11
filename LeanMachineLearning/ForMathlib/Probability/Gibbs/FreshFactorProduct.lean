/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# A fresh factor `a (1 + b R)` seen through a Gibbs average

If a term of the energy is `log (a (1 + b R(v, σ)))` (so that its exponential has the product form
(6.117) of Talagrand, `exp θ = a (1 + b f_1(σ_1) ⋯ f_p(σ_p))`) and `(a, b, v)` are independent, the
expected log of a Gibbs average of its exponential is `E log a + E log (1 + b ⟨R⟩)`: the factor `a`
comes out, and `b` multiplies the Gibbs average of `R`.

## Main declarations

* `MeasureTheory.log_sum_exp_add_sub`: `log ∑ exp (E + ψ) - log ∑ exp E = log ∑ μ exp ψ` for the
  Gibbs weights `μ = exp E / ∑ exp E`.
* `MeasureTheory.integral_log_sum_mul_exp_log_mul_product`: the integral identity.
-/

@[expose] public section

open MeasureTheory Finset Real

namespace MeasureTheory

variable {A V : Type*} [Fintype A] [MeasurableSpace V]

/-- The Gibbs weights `exp E / ∑ exp E` are nonnegative and sum to one. -/
theorem gibbsWeight_nonneg_sum_eq_one [Nonempty A] (E : A → ℝ) :
    (∀ σ, 0 ≤ exp (E σ) / ∑ τ, exp (E τ)) ∧ ∑ σ, exp (E σ) / ∑ τ, exp (E τ) = 1 := by
  have hZ : 0 < ∑ σ, exp (E σ) := sum_pos (fun σ _ => exp_pos _) univ_nonempty
  exact ⟨fun σ => div_nonneg (exp_pos _).le hZ.le, by rw [← Finset.sum_div, div_self hZ.ne']⟩

/-- `log ∑ exp (E + ψ) - log ∑ exp E` is the log of the Gibbs average of `exp ψ`. -/
theorem log_sum_exp_add_sub [Nonempty A] (E ψ : A → ℝ) :
    log (∑ σ, exp (E σ + ψ σ)) - log (∑ σ, exp (E σ)) =
      log (∑ σ, (exp (E σ) / ∑ τ, exp (E τ)) * exp (ψ σ)) := by
  have hZ : 0 < ∑ σ, exp (E σ) := sum_pos (fun σ _ => exp_pos _) univ_nonempty
  have hN : 0 < ∑ σ, exp (E σ + ψ σ) := sum_pos (fun σ _ => exp_pos _) univ_nonempty
  have : (∑ σ, exp (E σ + ψ σ)) / ∑ σ, exp (E σ) =
      ∑ σ, (exp (E σ) / ∑ τ, exp (E τ)) * exp (ψ σ) := by
    rw [Finset.sum_div]
    refine sum_congr rfl fun σ _ => ?_
    rw [exp_add]; ring
  rw [← this, Real.log_div hN.ne' hZ.ne']

/-- **The fresh factor `a (1 + b R)`.** For independent `a ~ Qa`, `b ~ Qb`, `v ~ Pv`, a probability
weight `μ`, `a > 0` almost surely and `1 + b R(v, σ) > 0` almost surely,
`E log ∑_σ μ σ exp (log (a (1 + b R(v, σ)))) = E log a + E log (1 + b ∑_σ μ σ R(v, σ))`. -/
theorem integral_log_sum_mul_exp_log_mul_product (Qa : Measure ℝ) [IsProbabilityMeasure Qa]
    (Qb : Measure ℝ) [IsProbabilityMeasure Qb] (Pv : Measure V) [IsProbabilityMeasure Pv]
    (μ : A → ℝ) (hμ0 : ∀ σ, 0 ≤ μ σ) (hμ1 : ∑ σ, μ σ = 1) (R : V → A → ℝ)
    (ha : ∀ᵐ a ∂Qa, 0 < a) (hpos : ∀ᵐ z ∂Qb.prod Pv, ∀ σ, 0 < 1 + z.1 * R z.2 σ)
    (hla : Integrable (fun a => log a) Qa)
    (hl2 : Integrable (fun z : ℝ × V => log (1 + z.1 * ∑ σ, μ σ * R z.2 σ)) (Qb.prod Pv)) :
    ∫ x : ℝ × (ℝ × V), log (∑ σ, μ σ * exp (log (x.1 * (1 + x.2.1 * R x.2.2 σ))))
        ∂Qa.prod (Qb.prod Pv) =
      ∫ a, log a ∂Qa + ∫ z : ℝ × V, log (1 + z.1 * ∑ σ, μ σ * R z.2 σ) ∂Qb.prod Pv := by
  have hae1 : ∀ᵐ x ∂Qa.prod (Qb.prod Pv), 0 < x.1 :=
    Measure.quasiMeasurePreserving_fst.ae ha
  have hae2 : ∀ᵐ x ∂Qa.prod (Qb.prod Pv), ∀ σ, 0 < 1 + x.2.1 * R x.2.2 σ :=
    Measure.quasiMeasurePreserving_snd.ae hpos
  have hpt : ∀ᵐ x ∂Qa.prod (Qb.prod Pv),
      log (∑ σ, μ σ * exp (log (x.1 * (1 + x.2.1 * R x.2.2 σ)))) =
        log x.1 + log (1 + x.2.1 * ∑ σ, μ σ * R x.2.2 σ) := by
    filter_upwards [hae1, hae2] with x h1 h2
    have hexp : ∀ σ, exp (log (x.1 * (1 + x.2.1 * R x.2.2 σ))) = x.1 * (1 + x.2.1 * R x.2.2 σ) :=
      fun σ => Real.exp_log (mul_pos h1 (h2 σ))
    simp_rw [hexp]
    have hsum : ∑ σ, μ σ * (x.1 * (1 + x.2.1 * R x.2.2 σ)) =
        x.1 * (1 + x.2.1 * ∑ σ, μ σ * R x.2.2 σ) := by
      have : ∀ σ, μ σ * (x.1 * (1 + x.2.1 * R x.2.2 σ)) =
          x.1 * μ σ + x.1 * x.2.1 * (μ σ * R x.2.2 σ) := fun σ => by ring
      simp_rw [this, sum_add_distrib, ← mul_sum, hμ1]; ring
    have hy : 0 < 1 + x.2.1 * ∑ σ, μ σ * R x.2.2 σ := by
      have : 1 + x.2.1 * ∑ σ, μ σ * R x.2.2 σ = ∑ σ, μ σ * (1 + x.2.1 * R x.2.2 σ) := by
        have : ∀ σ, μ σ * (1 + x.2.1 * R x.2.2 σ) = μ σ + x.2.1 * (μ σ * R x.2.2 σ) :=
          fun σ => by ring
        simp_rw [this, sum_add_distrib, ← mul_sum, hμ1]
      rw [this]
      obtain ⟨σ₀, hσ₀⟩ : ∃ σ, 0 < μ σ := by
        by_contra hneg
        push Not at hneg
        have : ∑ σ, μ σ ≤ 0 := sum_nonpos fun σ _ => hneg σ
        linarith
      exact sum_pos' (fun σ _ => mul_nonneg (hμ0 σ) (h2 σ).le)
        ⟨σ₀, mem_univ _, mul_pos hσ₀ (h2 σ₀)⟩
    rw [hsum, Real.log_mul h1.ne' hy.ne']
  have hf1 : Integrable (fun x : ℝ × (ℝ × V) => log x.1) (Qa.prod (Qb.prod Pv)) :=
    (measurePreserving_fst (μ := Qa) (ν := Qb.prod Pv)).integrable_comp_of_integrable hla
  have hf2 : Integrable (fun x : ℝ × (ℝ × V) => log (1 + x.2.1 *
      ∑ σ, μ σ * R x.2.2 σ)) (Qa.prod (Qb.prod Pv)) :=
    (measurePreserving_snd (μ := Qa) (ν := Qb.prod Pv)).integrable_comp_of_integrable hl2
  rw [integral_congr_ae hpt, integral_add hf1 hf2]
  congr 1
  · have := integral_prod_mul (μ := Qa) (ν := Qb.prod Pv) (fun a => log a) (fun _ => (1 : ℝ))
    simpa using this
  · have := integral_prod_mul (μ := Qa) (ν := Qb.prod Pv) (fun _ => (1 : ℝ))
      (fun z : ℝ × V => log (1 + z.1 * ∑ σ, μ σ * R z.2 σ))
    simpa using this


omit [MeasurableSpace V] in
/-- A probability average of positive numbers is positive. -/
theorem sum_mul_pos_of_pos (μ : A → ℝ) (hμ0 : ∀ σ, 0 ≤ μ σ) (hμ1 : ∑ σ, μ σ = 1) (y : A → ℝ)
    (hy : ∀ σ, 0 < y σ) : 0 < ∑ σ, μ σ * y σ := by
  obtain ⟨σ₀, hσ₀⟩ : ∃ σ, 0 < μ σ := by
    by_contra hneg
    push Not at hneg
    have : ∑ σ, μ σ ≤ 0 := sum_nonpos fun σ _ => hneg σ
    linarith
  exact sum_pos' (fun σ _ => mul_nonneg (hμ0 σ) (hy σ).le)
    ⟨σ₀, mem_univ _, mul_pos hσ₀ (hy σ₀)⟩

omit [MeasurableSpace V] in
/-- The logarithm of a probability average of positive numbers is bounded by the sum of their
absolute logarithms. -/
theorem abs_log_sum_mul_le (μ : A → ℝ) (hμ0 : ∀ σ, 0 ≤ μ σ) (hμ1 : ∑ σ, μ σ = 1) (y : A → ℝ)
    (hy : ∀ σ, 0 < y σ) : |log (∑ σ, μ σ * y σ)| ≤ ∑ σ, |log (y σ)| := by
  set M : ℝ := ∑ σ, |log (y σ)| with hM
  have hlog : ∀ σ, |log (y σ)| ≤ M := fun σ =>
    single_le_sum (f := fun σ => |log (y σ)|) (fun _ _ => abs_nonneg _) (mem_univ σ)
  have hup : ∀ σ, y σ ≤ exp M := fun σ => by
    rw [← Real.exp_log (hy σ)]
    exact Real.exp_le_exp.2 ((le_abs_self _).trans (hlog σ))
  have hlow : ∀ σ, exp (-M) ≤ y σ := fun σ => by
    rw [← Real.exp_log (hy σ)]
    exact Real.exp_le_exp.2 (by linarith [neg_abs_le (log (y σ)), hlog σ])
  have hpos := sum_mul_pos_of_pos μ hμ0 hμ1 y hy
  have h1 : ∑ σ, μ σ * y σ ≤ exp M := by
    calc ∑ σ, μ σ * y σ ≤ ∑ σ, μ σ * exp M := sum_le_sum fun σ _ =>
          mul_le_mul_of_nonneg_left (hup σ) (hμ0 σ)
      _ = exp M := by rw [← sum_mul, hμ1, one_mul]
  have h2 : exp (-M) ≤ ∑ σ, μ σ * y σ := by
    calc exp (-M) = ∑ σ, μ σ * exp (-M) := by rw [← sum_mul, hμ1, one_mul]
      _ ≤ ∑ σ, μ σ * y σ := sum_le_sum fun σ _ => mul_le_mul_of_nonneg_left (hlow σ) (hμ0 σ)
  rw [abs_le]
  constructor
  · have := Real.log_le_log (exp_pos _) h2
    rw [Real.log_exp] at this; linarith
  · have := Real.log_le_log hpos h1
    rw [Real.log_exp] at this; linarith


omit [Fintype A] [MeasurableSpace V] in
/-- `1 + b ∑ μ R = ∑ μ (1 + b R)` for a probability weight. -/
theorem one_add_mul_sum_eq [Fintype A] (μ : A → ℝ) (hμ1 : ∑ σ, μ σ = 1) (b : ℝ) (R : A → ℝ) :
    1 + b * ∑ σ, μ σ * R σ = ∑ σ, μ σ * (1 + b * R σ) := by
  have : ∀ σ, μ σ * (1 + b * R σ) = μ σ + b * (μ σ * R σ) := fun σ => by ring
  simp_rw [this, sum_add_distrib, ← mul_sum, hμ1]

/-- **A Gibbs average of the factors `1 + b R_σ` stays in the class of the factors.** If
`1 + b R_σ > 0` and `log (1 + b R_σ)` is integrable for every `σ` and `|b ∑ μ R| ≤ 1`, then the
average `X = ∑ μ R` satisfies `1 + b X > 0` and `log (1 + b X)` is integrable. -/
theorem integrable_log_one_add_mul_sum (Pz : Measure (ℝ × V)) (μ : A → ℝ)
    (hμ0 : ∀ σ, 0 ≤ μ σ) (hμ1 : ∑ σ, μ σ = 1) (R : A → V → ℝ) (hRm : ∀ σ, Measurable (R σ))
    (hpos : ∀ᵐ z ∂Pz, ∀ σ, 0 < 1 + z.1 * R σ z.2)
    (hint : ∀ σ, Integrable (fun z : ℝ × V => log (1 + z.1 * R σ z.2)) Pz) :
    (∀ᵐ z ∂Pz, 0 < 1 + z.1 * ∑ σ, μ σ * R σ z.2) ∧
      Integrable (fun z : ℝ × V => log (1 + z.1 * ∑ σ, μ σ * R σ z.2)) Pz := by
  refine ⟨hpos.mono fun z hz => ?_, ?_⟩
  · rw [one_add_mul_sum_eq μ hμ1]
    exact sum_mul_pos_of_pos μ hμ0 hμ1 _ hz
  · refine Integrable.mono' (integrable_finsetSum (univ : Finset A) fun σ _ => (hint σ).abs)
      (Real.measurable_log.comp (measurable_const.add (measurable_fst.mul
        (Finset.measurable_sum _ fun σ _ =>
          ((hRm σ).comp measurable_snd).const_mul _)))).aestronglyMeasurable ?_
    filter_upwards [hpos] with z hz
    rw [Real.norm_eq_abs, one_add_mul_sum_eq μ hμ1]
    simpa using abs_log_sum_mul_le μ hμ0 hμ1 (fun σ => 1 + z.1 * R σ z.2) hz

end MeasureTheory
