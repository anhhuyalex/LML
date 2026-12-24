/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.LogRatio
public import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.LogSumExp
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import LeanMachineLearning.ForMathlib.Algebra.BigOperators.ProductOfWeightedSums
public import LeanMachineLearning.ForMathlib.Algebra.BigOperators.Weights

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

omit [MeasurableSpace V] in
/-- The log of the Gibbs average of `exp ψ` is at most `S` in absolute value if `|ψ| ≤ S`. -/
theorem abs_log_sum_gibbsWeight_mul_exp_le [Nonempty A] (E : A → ℝ) {ψ : A → ℝ} {S : ℝ}
    (hψ : ∀ σ, |ψ σ| ≤ S) :
    |log (∑ σ, (exp (E σ) / ∑ τ, exp (E τ)) * exp (ψ σ))| ≤ S := by
  rw [← log_sum_exp_add_sub]
  simpa [add_comm] using abs_log_sum_exp_sub_le_of_forall E ψ 0 (by simpa using hψ)

/-- **The log of the Gibbs average of `exp ψ` is jointly integrable** for a random energy
`E(ω, ·)` and an independent random function `ψ(t, ·)` with an integrable bound `S(t)`. -/
theorem integrable_log_sum_gibbsWeight_mul_exp [Nonempty A] {T : Type*} [MeasurableSpace T]
    {P : Measure V} [IsFiniteMeasure P] {ν : Measure T} [SFinite ν] {E : V → A → ℝ}
    (hE : ∀ σ, Measurable fun v => E v σ) {ψ : T → A → ℝ} (hψm : ∀ σ, Measurable fun t => ψ t σ)
    {S : T → ℝ} (hS : Integrable S ν) (hψ : ∀ t σ, |ψ t σ| ≤ S t) :
    Integrable (fun z : V × T =>
      log (∑ σ, (exp (E z.1 σ) / ∑ τ, exp (E z.1 τ)) * exp (ψ z.2 σ))) (P.prod ν) := by
  have hEm (σ : A) : Measurable fun z : V × T => exp (E z.1 σ) :=
    ((hE σ).comp measurable_fst).exp
  exact Integrable.mono' (hS.comp_snd P) (Finset.measurable_sum _ fun σ _ =>
    ((hEm σ).div (Finset.measurable_sum _ fun τ _ => hEm τ)).mul
      ((hψm σ).comp measurable_snd).exp).log.aestronglyMeasurable
    (ae_of_all _ fun z => abs_log_sum_gibbsWeight_mul_exp_le _ (hψ z.2))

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
  have hpos := Weights.sum_mul_pos (fun σ _ => hμ0 σ) hμ1 fun σ _ => hy σ
  have h1 : ∑ σ, μ σ * y σ ≤ exp M := by
    calc ∑ σ, μ σ * y σ ≤ ∑ σ, μ σ * exp M := sum_le_sum fun σ _ =>
          mul_le_mul_of_nonneg_left (hup σ) (hμ0 σ)
      _ = exp M := by rw [← sum_mul, hμ1, one_mul]
  have h2 : exp (-M) ≤ ∑ σ, μ σ * y σ := by
    calc exp (-M) = ∑ σ, μ σ * exp (-M) := by rw [← sum_mul, hμ1, one_mul]
      _ ≤ ∑ σ, μ σ * y σ := sum_le_sum fun σ _ => mul_le_mul_of_nonneg_left (hlow σ) (hμ0 σ)
  exact Real.abs_log_le_of_exp_neg_le_of_le_exp h2 h1

omit [Fintype A] [MeasurableSpace V] in
/-- `1 + b ∑ μ R = ∑ μ (1 + b R)` for a probability weight. -/
theorem one_add_mul_sum_eq [Fintype A] (μ : A → ℝ) (hμ1 : ∑ σ, μ σ = 1) (b : ℝ) (R : A → ℝ) :
    1 + b * ∑ σ, μ σ * R σ = ∑ σ, μ σ * (1 + b * R σ) := by
  have : ∀ σ, μ σ * (1 + b * R σ) = μ σ + b * (μ σ * R σ) := fun σ => by ring
  simp_rw [this, sum_add_distrib, ← mul_sum, hμ1]

/-- **A weighted average of the factors `1 + b R_σ` stays in the class of the factors.** Let the
probability weights `μ σ v` depend measurably on `v`. If `1 + b R_σ > 0` and `log (1 + b R_σ)` is
integrable for every `σ`, then `X = ∑_σ μ_σ R_σ` satisfies `1 + b X > 0` and `log (1 + b X)` is
integrable: the average lies between the extreme terms, so its logarithm is dominated by
`∑_σ |log (1 + b R_σ)|`. -/
theorem integrable_log_one_add_mul_sum (Pz : Measure (ℝ × V)) (μ R : A → V → ℝ)
    (hμ0 : ∀ σ v, 0 ≤ μ σ v) (hμ1 : ∀ v, ∑ σ, μ σ v = 1) (hμm : ∀ σ, Measurable (μ σ))
    (hRm : ∀ σ, Measurable (R σ))
    (hpos : ∀ᵐ z ∂Pz, ∀ σ, 0 < 1 + z.1 * R σ z.2)
    (hint : ∀ σ, Integrable (fun z : ℝ × V => log (1 + z.1 * R σ z.2)) Pz) :
    (∀ᵐ z ∂Pz, 0 < 1 + z.1 * ∑ σ, μ σ z.2 * R σ z.2) ∧
      Integrable (fun z : ℝ × V => log (1 + z.1 * ∑ σ, μ σ z.2 * R σ z.2)) Pz := by
  refine ⟨hpos.mono fun z hz => ?_, ?_⟩
  · rw [one_add_mul_sum_eq (fun σ => μ σ z.2) (hμ1 z.2)]
    exact Weights.sum_mul_pos (fun σ _ => hμ0 σ z.2) (hμ1 z.2) fun σ _ => hz σ
  · have hm : Measurable fun z : ℝ × V => log (1 + z.1 * ∑ σ, μ σ z.2 * R σ z.2) :=
      Real.measurable_log.comp (measurable_const.add (measurable_fst.mul
        (Finset.measurable_sum _ fun σ _ =>
          ((hμm σ).comp measurable_snd).mul ((hRm σ).comp measurable_snd))))
    refine Integrable.mono' (integrable_finsetSum (univ : Finset A) fun σ _ => (hint σ).abs)
      hm.aestronglyMeasurable ?_
    filter_upwards [hpos] with z hz
    rw [Real.norm_eq_abs, one_add_mul_sum_eq (fun σ => μ σ z.2) (hμ1 z.2)]
    simpa using abs_log_sum_mul_le (fun σ => μ σ z.2) (fun σ => hμ0 σ z.2) (hμ1 z.2)
      (fun σ => 1 + z.1 * R σ z.2) hz

section ProductOfSums

variable {J S : Type*} [Fintype J] [Fintype S]

/-- **A product of averages `∏_j ∑_s r_j(s) g_j(s)` stays in the class of the factors.** For
measurable probability weights `r j s v` and measurable values `g j s v`, if
`1 + b ∏_j g_j(s_j) > 0` almost surely and `log (1 + b ∏_j g_j(s_j))` is integrable for every
configuration `s : J → S`, then the same holds for the product of averages
`∏_j ∑_s r_j(s) g_j(s)`: it is the average over `s` of `∏_j g_j(s_j)` for the product weights
`∏_j r_j(s_j)` (`Finset.prod_sum_mul_eq_sum_prod_mul_prod`). In Talagrand's Section 6.5 these are
the factors `m_j = ⟨f_j⟩_X` and `f_{j₀}(s) ∏_{j ≠ j₀} m_j`. -/
theorem integrable_log_one_add_mul_prod_sum (Pz : Measure (ℝ × V)) (r g : J → S → V → ℝ)
    (hr0 : ∀ j s v, 0 ≤ r j s v) (hr1 : ∀ j v, ∑ s, r j s v = 1) (hrm : ∀ j s, Measurable (r j s))
    (hgm : ∀ j s, Measurable (g j s))
    (hpos : ∀ᵐ z ∂Pz, ∀ s : J → S, 0 < 1 + z.1 * ∏ j, g j (s j) z.2)
    (hint : ∀ s : J → S, Integrable (fun z : ℝ × V => log (1 + z.1 * ∏ j, g j (s j) z.2)) Pz) :
    (∀ᵐ z ∂Pz, 0 < 1 + z.1 * ∏ j, ∑ s, r j s z.2 * g j s z.2) ∧
      Integrable (fun z : ℝ × V => log (1 + z.1 * ∏ j, ∑ s, r j s z.2 * g j s z.2)) Pz := by
  classical
  have h := integrable_log_one_add_mul_sum (A := J → S) Pz (fun s v => ∏ j, r j (s j) v)
    (fun s v => ∏ j, g j (s j) v) (fun s v => prod_nonneg fun j _ => hr0 _ _ _)
    (fun v => sum_prod_weights_eq_one (fun j s => r j s v) fun j => hr1 j v)
    (fun s => Finset.measurable_prod _ fun j _ => hrm _ _)
    (fun s => Finset.measurable_prod _ fun j _ => hgm _ _) hpos hint
  have e : ∀ v, ∑ s : J → S, (∏ j, r j (s j) v) * ∏ j, g j (s j) v =
      ∏ j, ∑ s, r j s v * g j s v := fun v =>
    (prod_sum_mul_eq_sum_prod_mul_prod (fun j s => r j s v) (fun j s => g j s v)).symm
  simp_rw [e] at h
  exact h

/-- The variant of `integrable_log_one_add_mul_prod_sum` in which the factor `j₀` is the value
`g_{j₀}(s₀)` at a point instead of an average: if `1 + b ∏_j g_j(s_j) > 0` almost surely and
`log (1 + b ∏_j g_j(s_j))` is integrable for every `s : J → S`, then the same holds for
`g_{j₀}(s₀) ∏_{j ≠ j₀} ∑_s r_j(s) g_j(s)`. -/
theorem integrable_log_one_add_mul_mul_prod_erase_sum [DecidableEq J] (Pz : Measure (ℝ × V))
    (r g : J → S → V → ℝ) (hr0 : ∀ j s v, 0 ≤ r j s v) (hr1 : ∀ j v, ∑ s, r j s v = 1)
    (hrm : ∀ j s, Measurable (r j s)) (hgm : ∀ j s, Measurable (g j s))
    (hpos : ∀ᵐ z ∂Pz, ∀ s : J → S, 0 < 1 + z.1 * ∏ j, g j (s j) z.2)
    (hint : ∀ s : J → S, Integrable (fun z : ℝ × V => log (1 + z.1 * ∏ j, g j (s j) z.2)) Pz)
    (j₀ : J) (s₀ : S) :
    (∀ᵐ z ∂Pz, 0 < 1 + z.1 *
        (g j₀ s₀ z.2 * ∏ j ∈ univ.erase j₀, ∑ s, r j s z.2 * g j s z.2)) ∧
      Integrable (fun z : ℝ × V => log (1 + z.1 *
        (g j₀ s₀ z.2 * ∏ j ∈ univ.erase j₀, ∑ s, r j s z.2 * g j s z.2))) Pz := by
  classical
  have h := integrable_log_one_add_mul_prod_sum Pz
    (Function.update r j₀ fun s _ => if s = s₀ then 1 else 0) g
    (fun j s v => by
      rcases eq_or_ne j j₀ with rfl | hj
      · simp only [Function.update_self]
        positivity
      · simp [hj, hr0])
    (fun j v => by rcases eq_or_ne j j₀ with rfl | hj <;> simp [*])
    (fun j s => by rcases eq_or_ne j j₀ with rfl | hj <;> simp [*]) hgm hpos hint
  have e (v : V) : ∏ j, ∑ s, Function.update r j₀ (fun s _ => if s = s₀ then 1 else 0) j s v *
      g j s v = g j₀ s₀ v * ∏ j ∈ univ.erase j₀, ∑ s, r j s v * g j s v := by
    rw [← mul_prod_erase univ _ (mem_univ j₀)]
    congr 1
    · simp
    · exact prod_congr rfl fun j hj => by simp [(mem_erase.1 hj).1]
  simpa only [e] using h

end ProductOfSums

/-- Forgetting the first coordinate `a` of a pair `(a, b)` in a product law `Qab ⊗ Pv` is measure
preserving onto the law `(b ~ Qab.map snd) ⊗ Pv` of `(b, v)`. -/
theorem measurePreserving_map_snd_prod {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (Qab : Measure (α × β)) [SFinite Qab] (Pv : Measure V) [SFinite Pv] :
    MeasurePreserving (fun x : (α × β) × V => (x.1.2, x.2)) (Qab.prod Pv)
      ((Qab.map Prod.snd).prod Pv) :=
  (MeasurePreserving.mk measurable_snd rfl : MeasurePreserving Prod.snd Qab _).prod
    (MeasurePreserving.id Pv)

/-- **The fresh factor `a (1 + b R)`.** For a random pair `(a, b)` of any joint law `Qab` (no
independence of `a` and `b` is needed) independent of `v ~ Pv`, a probability weight `μ`, `a > 0`
almost surely and `1 + b R(v, σ) > 0` almost surely (under the law `(Qab.map snd) ⊗ Pv` of
`(b, v)`),
`E log ∑_σ μ σ exp (log (a (1 + b R(v, σ)))) = E log a + E log (1 + b ∑_σ μ σ R(v, σ))`. -/
theorem integral_log_sum_mul_exp_log_mul_product (Qab : Measure (ℝ × ℝ))
    [IsProbabilityMeasure Qab] (Pv : Measure V) [IsProbabilityMeasure Pv]
    (μ : A → ℝ) (hμ0 : ∀ σ, 0 ≤ μ σ) (hμ1 : ∑ σ, μ σ = 1) (R : V → A → ℝ)
    (ha : ∀ᵐ ab ∂Qab, 0 < ab.1)
    (hpos : ∀ᵐ z ∂(Qab.map Prod.snd).prod Pv, ∀ σ, 0 < 1 + z.1 * R z.2 σ)
    (hla : Integrable (fun ab : ℝ × ℝ => log ab.1) Qab)
    (hl2 : Integrable (fun z : ℝ × V => log (1 + z.1 * ∑ σ, μ σ * R z.2 σ))
      ((Qab.map Prod.snd).prod Pv)) :
    ∫ x : (ℝ × ℝ) × V, log (∑ σ, μ σ * exp (log (x.1.1 * (1 + x.1.2 * R x.2 σ))))
        ∂Qab.prod Pv =
      ∫ ab, log ab.1 ∂Qab + ∫ z : ℝ × V, log (1 + z.1 * ∑ σ, μ σ * R z.2 σ)
        ∂(Qab.map Prod.snd).prod Pv := by
  have hbw := measurePreserving_map_snd_prod Qab Pv
  have hae1 : ∀ᵐ x ∂Qab.prod Pv, 0 < x.1.1 := Measure.quasiMeasurePreserving_fst.ae ha
  have hpos' : ∀ᵐ x ∂Qab.prod Pv, ∀ σ, 0 < 1 + x.1.2 * R x.2 σ :=
    hbw.quasiMeasurePreserving.ae hpos
  have hpt : ∀ᵐ x ∂Qab.prod Pv,
      log (∑ σ, μ σ * exp (log (x.1.1 * (1 + x.1.2 * R x.2 σ)))) =
        log x.1.1 + log (1 + x.1.2 * ∑ σ, μ σ * R x.2 σ) := by
    filter_upwards [hae1, hpos'] with x h1 h2
    have hy := Weights.sum_mul_pos (fun σ _ => hμ0 σ) hμ1 fun σ _ => h2 σ
    have hexp : ∀ σ, exp (log (x.1.1 * (1 + x.1.2 * R x.2 σ))) =
        x.1.1 * (1 + x.1.2 * R x.2 σ) := fun σ => Real.exp_log (mul_pos h1 (h2 σ))
    have hsum : ∑ σ, μ σ * exp (log (x.1.1 * (1 + x.1.2 * R x.2 σ))) =
        x.1.1 * ∑ σ, μ σ * (1 + x.1.2 * R x.2 σ) := by
      rw [mul_sum]; exact sum_congr rfl fun σ _ => by rw [hexp]; ring
    rw [hsum, Real.log_mul h1.ne' hy.ne', one_add_mul_sum_eq μ hμ1]
  have hf1 : Integrable (fun x : (ℝ × ℝ) × V => log x.1.1) (Qab.prod Pv) :=
    (measurePreserving_fst (μ := Qab) (ν := Pv)).integrable_comp_of_integrable hla
  have hf2 : Integrable (fun x : (ℝ × ℝ) × V => log (1 + x.1.2 * ∑ σ, μ σ * R x.2 σ))
      (Qab.prod Pv) := hbw.integrable_comp_of_integrable hl2
  rw [integral_congr_ae hpt, integral_add hf1 hf2]
  congr 1
  · have h := integral_map (measurePreserving_fst (μ := Qab) (ν := Pv)).aemeasurable
      (f := fun ab : ℝ × ℝ => log ab.1)
      (Real.measurable_log.comp measurable_fst).aestronglyMeasurable
    rw [(measurePreserving_fst (μ := Qab) (ν := Pv)).map_eq] at h
    exact h.symm
  · have h := integral_map hbw.aemeasurable (hbw.map_eq ▸ hl2.aestronglyMeasurable)
    rw [hbw.map_eq] at h
    exact h.symm

end MeasureTheory
