/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.PropertyC
public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# The diluted SK model: the pure state (Theorem 6.2.2)

Under the high-temperature condition (6.10) `16 γ₀ p E S e^{4S} ≤ 1`, Property `C(N, γ₀, K₀, K₀)`
holds for every number `N` of sites, with `K₀ = max 1 (4 p γ₀ (p (1 + γ₀) + 1))` depending only on
`p` and `γ₀`, as in the book. The proof is Talagrand's induction on `N`: adding a site acts as a
contraction on the constants (6.41), by Proposition 6.2.6.

Deviations from the book: the base cases are `N ≤ 1`, where the crude bound
`E |⟨f'⟩ / ⟨f⟩| ≤ Q` suffices because `B* ≥ 1` (the per-clause model is defined for every `N`);
the induction runs with `B = 4 p γ₀` and `B* = K₀` instead of the book's `K₁ = 2 p γ₀` and
`K₁* = 8 p² K₁ K̃ + 2 p² γ₀²`, because Proposition 6.2.6 is proved without the rare event `Ω₂` and
with `1 / (N - 1)` in place of `2 / N`; `E e^{4S} ≤ 1 + 4 E S e^{4S}` and (6.10) remove the
dependence of `K₀` on the law of `θ`. For `γ₀ < 0` the property is vacuous.

## Main declarations

* `SpinGlasses.DilutedPropertyC.mono`: Property `C` is monotone in `B` and `B*`.
* `SpinGlasses.dilutedPropertyC_of_neg`, `SpinGlasses.dilutedPropertyC_of_le`: the trivial cases
  `γ₀ < 0` and `N ≤ B*`.
* `SpinGlasses.propertyC_step_bound`: the arithmetic of (6.40)–(6.41).
* `SpinGlasses.dilutedPropertyC_succ`: the induction step (6.41).
* `SpinGlasses.dilutedPropertyC_four_mul_of_sixteen_mul_le_one`: Theorem 6.2.2 with the explicit
  `K₀` and the contraction constant `B = 4 p γ₀`.
* `SpinGlasses.dilutedPropertyC_of_sixteen_mul_le_one`: Theorem 6.2.2 with the explicit `K₀`.
* `SpinGlasses.exists_dilutedPropertyC`: Theorem 6.2.2, with `∃ K₀` quantified before the spin
  space, the law of `θ` and `N`.

## References

* [M. Talagrand, *Mean Field Models for Spin Glasses*, Vol. I, 2011], Section 6.2,
  Theorem 6.2.2, (6.40)–(6.41).
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal

namespace SpinGlasses

universe u v w w₁ w₂ w₃

variable {X T : Type*} [MeasurableSpace X] [MeasurableSpace T]

/-- Property `C(N, γ₀, B, B*)` for functions with values in a real Banach space is monotone in `B`
and `B*`. -/
theorem DilutedBanachPropertyC.mono {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {p : ℕ} {θ : T → (Fin p → X) → ℝ} {ν : Measure T} {η : Measure X} {N : ℕ}
    {γ₀ B₁ B₁' B₂ B₂' : ℝ} (h : DilutedBanachPropertyC.{u, v, w} E p θ ν η N γ₀ B₁ B₁')
    (hB : B₁ ≤ B₂) (hB' : B₁' ≤ B₂') : DilutedBanachPropertyC.{u, v, w} E p θ ν η N γ₀ B₂ B₂' := by
  intro ι _ _ hN κ _ _ lam hlam K i a b f f' Q hQ hfm hfb hf0 hf'm hfK hf'K hf'i hf'
  refine (h ι hN κ lam hlam K i a b hQ hfm hfb hf0 hf'm hfK hf'K hf'i hf').trans ?_
  gcongr

/-- Property `C(N, γ₀, B, B*)` is monotone in `B` and `B*`. -/
theorem DilutedPropertyC.mono {p : ℕ} {θ : T → (Fin p → X) → ℝ} {ν : Measure T} {η : Measure X}
    {N : ℕ} {γ₀ B₁ B₁' B₂ B₂' : ℝ} (h : DilutedPropertyC.{u, v} p θ ν η N γ₀ B₁ B₁')
    (hB : B₁ ≤ B₂) (hB' : B₁' ≤ B₂') : DilutedPropertyC.{u, v} p θ ν η N γ₀ B₂ B₂' :=
  dilutedPropertyC_iff_dilutedBanachPropertyC_real.2
    (dilutedPropertyC_iff_dilutedBanachPropertyC_real.1 h |>.mono hB hB')

/-- Property `C(N, γ₀, B, B*)` holds vacuously when `γ₀ < 0`: no rate `λ ≥ 0` satisfies
`λ binom(N - 1, p - 1) ≤ γ₀`. -/
theorem dilutedBanachPropertyC_of_neg {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (p : ℕ) (θ : T → (Fin p → X) → ℝ) (ν : Measure T) (η : Measure X)
    (N : ℕ) {γ₀ : ℝ} (hγ₀ : γ₀ < 0) (B B' : ℝ) :
    DilutedBanachPropertyC.{u, v, w} E p θ ν η N γ₀ B B' :=
  fun _ _ _ _ _ _ _ lam hlam => absurd (hlam.trans_lt hγ₀) (not_lt.2 (by positivity))

/-- The scalar case of `dilutedBanachPropertyC_of_neg`. -/
theorem dilutedPropertyC_of_neg (p : ℕ) (θ : T → (Fin p → X) → ℝ) (ν : Measure T) (η : Measure X)
    (N : ℕ) {γ₀ : ℝ} (hγ₀ : γ₀ < 0) (B B' : ℝ) : DilutedPropertyC.{u, v} p θ ν η N γ₀ B B' :=
  dilutedPropertyC_iff_dilutedBanachPropertyC_real.2
    (dilutedBanachPropertyC_of_neg p θ ν η N hγ₀ B B')

/-- Property `C(N, γ₀, B, B*)` holds trivially when `N ≤ B*`, by the crude bound (6.23)
`E ‖⟨f'⟩ / ⟨f⟩‖ ≤ Q`. -/
theorem dilutedBanachPropertyC_of_le {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (p : ℕ) (θ : T → (Fin p → X) → ℝ) (ν : Measure T)
    [IsProbabilityMeasure ν] (η : Measure X) {N : ℕ} {γ₀ B B' : ℝ} (hB : 0 ≤ B)
    (hN : (N : ℝ) ≤ B') : DilutedBanachPropertyC.{u, v, w} E p θ ν η N γ₀ B B' := by
  intro ι _ _ hNι κ _ _ lam hlam K i a b f f' Q hQ hfm hfb hf0 hf'm hfK hf'K hf'i hf'
  refine (integral_norm_gibbs_ratio_le p θ _ _ hQ hf').trans ?_
  have hNpos : (0 : ℝ) < N := by
    rw [← hNι]; exact_mod_cast Fintype.card_pos_iff.2 ⟨i⟩
  rw [le_div_iff₀ hNpos]
  have hK : 0 ≤ K.card * B * Q := mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hB) hQ
  nlinarith [mul_le_mul_of_nonneg_left hN hQ]

/-- The scalar case of `dilutedBanachPropertyC_of_le`. -/
theorem dilutedPropertyC_of_le (p : ℕ) (θ : T → (Fin p → X) → ℝ) (ν : Measure T)
    [IsProbabilityMeasure ν] (η : Measure X) {N : ℕ} {γ₀ B B' : ℝ} (hB : 0 ≤ B)
    (hN : (N : ℝ) ≤ B') : DilutedPropertyC.{u, v} p θ ν η N γ₀ B B' :=
  dilutedPropertyC_iff_dilutedBanachPropertyC_real.2 (dilutedBanachPropertyC_of_le p θ ν η hB hN)

/-- **The arithmetic of the induction step (6.40)–(6.41).** With `B = 4 p γ₀`, a constant
`B* ≥ p B (1 + γ₀ V)`, `N ≤ 2 D`, and `16 γ₀ p U ≤ 1` where `1 ≤ V ≤ 1 + 4 U`, the bound of
Proposition 6.2.6 is at most `(k B + B*) Q / N`. -/
theorem propertyC_step_bound {p : ℕ} {N D k Q γ γ₀ U V B' : ℝ} (hN0 : 0 < N) (hD0 : 0 < D)
    (hND : N ≤ 2 * D)
    (hk : 0 ≤ k) (hQ : 0 ≤ Q) (hγ : 0 ≤ γ) (hγγ₀ : γ ≤ γ₀) (hU : 0 ≤ U) (hV1 : 1 ≤ V)
    (hVU : V ≤ 1 + 4 * U) (h610 : 16 * γ₀ * p * U ≤ 1)
    (hB' : p * (4 * p * γ₀) * (1 + γ₀ * V) ≤ B') :
    Q * (p - 1 : ℕ) / D * (k * γ + 2 * (k * (4 * p * γ₀) + B' + (p - 1 : ℕ) * (4 * p * γ₀) *
      (1 + γ * V)) * γ * U * exp (γ * (V - 1))) ≤ (k * (4 * p * γ₀) + B') * Q / N := by
  set q : ℝ := ((p - 1 : ℕ) : ℝ)
  have hq0 : 0 ≤ q := Nat.cast_nonneg _
  have hqp : q ≤ p := Nat.cast_le.2 (Nat.sub_le p 1)
  have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg _
  have hγ₀ : 0 ≤ γ₀ := hγ.trans hγγ₀
  set B := 4 * p * γ₀
  have hB : 0 ≤ B := by positivity
  have hB'0 : 0 ≤ B' := le_trans (by positivity) hB'
  set E := γ * U * exp (γ * (V - 1))
  have hE0 : 0 ≤ E := by positivity
  -- `q E ≤ 1 / 8`
  have hqγU : q * γ * U ≤ 1 / 16 := by
    have h1 : q * γ * U ≤ p * γ₀ * U :=
      mul_le_mul_of_nonneg_right (mul_le_mul hqp hγγ₀ hγ hp0) hU
    nlinarith
  have hqE : q * E ≤ 1 / 8 := by
    rcases Nat.eq_zero_or_pos (p - 1) with h | h
    · simp only [q, h, Nat.cast_zero, zero_mul]; norm_num
    · have hq1 : (1 : ℝ) ≤ q := Nat.one_le_cast.2 h
      have hexp : exp (γ * (V - 1)) ≤ 2 := by
        have h1 : γ * (V - 1) ≤ 1 / 4 := by
          have : γ * (V - 1) ≤ γ * (4 * U) := mul_le_mul_of_nonneg_left (by linarith) hγ
          have : γ * U ≤ q * γ * U := by nlinarith [mul_nonneg hγ hU]
          nlinarith
        calc exp (γ * (V - 1)) ≤ exp (log 2) :=
              exp_le_exp.2 (h1.trans (by linarith [log_two_gt_d9]))
          _ = 2 := exp_log two_pos
      calc q * E = q * γ * U * exp (γ * (V - 1)) := by simp only [E]; ring
        _ ≤ 1 / 16 * 2 := mul_le_mul hqγU hexp (exp_pos _).le (by norm_num)
        _ = 1 / 8 := by norm_num
  -- `2 q X ≤ k B + B*`
  set X := k * γ + 2 * (k * B + B' + q * B * (1 + γ * V)) * E
  have hX0 : 0 ≤ X := by positivity
  have hA0 : 0 ≤ k * B + B' + q * B * (1 + γ * V) := by positivity
  have hqBV : q * B * (1 + γ * V) ≤ B' :=
    le_trans (mul_le_mul (mul_le_mul_of_nonneg_right hqp hB)
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right hγγ₀ (by linarith))) (by positivity)
      (by positivity)) hB'
  have h2qX : 2 * q * X ≤ k * B + B' := by
    have h1 : q * k * γ ≤ p * k * γ₀ := mul_le_mul (mul_le_mul_of_nonneg_right hqp hk) hγγ₀ hγ
      (by positivity)
    have h2 : 4 * (q * E) * (k * B + B' + q * B * (1 + γ * V)) ≤
        1 / 2 * (k * B + B' + q * B * (1 + γ * V)) :=
      mul_le_mul_of_nonneg_right (by linarith) hA0
    have hX : 2 * q * X = 2 * (q * k * γ) + 4 * (q * E) * (k * B + B' + q * B * (1 + γ * V)) := by
      simp only [X]; ring
    have hBdef : B = 4 * p * γ₀ := rfl
    rw [hX]
    nlinarith
  have hXeq : k * γ + 2 * (k * B + B' + q * B * (1 + γ * V)) * γ * U * exp (γ * (V - 1)) = X := by
    simp only [X, E]; ring
  rw [hXeq, div_mul_eq_mul_div, div_le_div_iff₀ hD0 hN0]
  calc Q * q * X * N ≤ Q * q * X * (2 * D) := mul_le_mul_of_nonneg_left hND (by positivity)
    _ = Q * D * (2 * q * X) := by ring
    _ ≤ Q * D * (k * B + B') := mul_le_mul_of_nonneg_left h2qX (by positivity)
    _ = (k * B + B') * Q * D := by ring

/-- **The induction step (6.41).** Under the high-temperature condition (6.10), Property
`C(N - 1, γ₀, 4 p γ₀, B*)` (for functions with values in a real Banach space `E`) implies
`C(N, γ₀, 4 p γ₀, B*)` for `N ≥ 2`, provided
`B* ≥ 4 p² γ₀ (1 + γ₀ E e^{4S})`. -/
theorem dilutedBanachPropertyC_succ {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (p : ℕ) {θ : T → (Fin p → X) → ℝ}
    (hθm : Measurable (Function.uncurry θ)) {Sθ : T → ℝ} (hSm : Measurable Sθ)
    (hθ : ∀ t x, |θ t x| ≤ Sθ t) (ν : Measure T) [IsProbabilityMeasure ν]
    (hU : Integrable (fun t => Sθ t * exp (4 * Sθ t)) ν) (η : Measure X)
    [IsProbabilityMeasure η] {γ₀ B' : ℝ} (h610 : 16 * γ₀ * p * ∫ t, Sθ t * exp (4 * Sθ t) ∂ν ≤ 1)
    (hB' : p * (4 * p * γ₀) * (1 + γ₀ * ∫ t, exp (4 * Sθ t) ∂ν) ≤ B') {N : ℕ} (hN : 2 ≤ N)
    (hC : DilutedBanachPropertyC.{u, v, w} E p θ ν η (N - 1) γ₀ (4 * p * γ₀) B') :
    DilutedBanachPropertyC.{u, v, w} E p θ ν η N γ₀ (4 * p * γ₀) B' := by
  have : Nonempty X := nonempty_of_isProbabilityMeasure η
  have hS0 : ∀ t, 0 ≤ Sθ t := fun t => (abs_nonneg _).trans (hθ t fun _ => Classical.arbitrary X)
  have hVi := integrable_exp_mul_of_integrable_mul_exp hSm.aemeasurable (ae_of_all _ hS0) 4 hU
  have hV1 := one_le_integral_exp_mul (by norm_num) (ae_of_all _ hS0) hVi
  have hVU := integral_exp_mul_le_one_add_mul_integral_mul_exp 4 hVi hU
  have hU0 : 0 ≤ ∫ t, Sθ t * exp (4 * Sθ t) ∂ν :=
    integral_nonneg fun t => mul_nonneg (hS0 t) (exp_pos _).le
  intro ι _ _ hNι κ _ _ lam hlam K i a b f f' Q hQ hfm hfb hf0 hf'm hfK hf'K hf'i hf'
  subst hNι
  have hγ₀ : 0 ≤ γ₀ := le_trans (by positivity) hlam
  have hB'0 : 0 ≤ B' := le_trans (by positivity) hB'
  obtain ⟨M, hfb⟩ := hfb
  refine (integral_abs_gibbs_ratio_le_of_propertyC p hθm hSm hθ ν hU η (by positivity) hB'0 hN hC
    lam le_rfl hlam K i a b hQ hfm hfb hf0 hf'm hfK hf'K hf'i hf').trans ?_
  have hD0 : (0 : ℝ) < ((Fintype.card ι - 1 : ℕ) : ℝ) := Nat.cast_pos.2 (by omega)
  have hND : (Fintype.card ι : ℝ) ≤ 2 * ((Fintype.card ι - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega)]
    have : (2 : ℝ) ≤ Fintype.card ι := by exact_mod_cast hN
    push_cast; linarith
  exact propertyC_step_bound (Nat.cast_pos.2 (by omega)) hD0 hND (Nat.cast_nonneg _) hQ
    (by positivity) hlam hU0 hV1 hVU h610 hB'

/-- **The induction step (6.41), scalar case.** -/
theorem dilutedPropertyC_succ (p : ℕ) {θ : T → (Fin p → X) → ℝ}
    (hθm : Measurable (Function.uncurry θ)) {Sθ : T → ℝ} (hSm : Measurable Sθ)
    (hθ : ∀ t x, |θ t x| ≤ Sθ t) (ν : Measure T) [IsProbabilityMeasure ν]
    (hU : Integrable (fun t => Sθ t * exp (4 * Sθ t)) ν) (η : Measure X)
    [IsProbabilityMeasure η] {γ₀ B' : ℝ} (h610 : 16 * γ₀ * p * ∫ t, Sθ t * exp (4 * Sθ t) ∂ν ≤ 1)
    (hB' : p * (4 * p * γ₀) * (1 + γ₀ * ∫ t, exp (4 * Sθ t) ∂ν) ≤ B') {N : ℕ} (hN : 2 ≤ N)
    (hC : DilutedPropertyC.{u, v} p θ ν η (N - 1) γ₀ (4 * p * γ₀) B') :
    DilutedPropertyC.{u, v} p θ ν η N γ₀ (4 * p * γ₀) B' :=
  dilutedPropertyC_iff_dilutedBanachPropertyC_real.2
    (dilutedBanachPropertyC_succ p hθm hSm hθ ν hU η h610 hB' hN
      (dilutedPropertyC_iff_dilutedBanachPropertyC_real.1 hC))

/-- **Theorem 6.2.2, with the contraction constant `B = 4 p γ₀`.** Under the high-temperature
condition (6.10) `16 γ₀ p E S e^{4S} ≤ 1`, Property `C(N, γ₀, 4 p γ₀, K₀)` holds for every number
`N` of sites, with `K₀ = max 1 (4 p γ₀ (p (1 + γ₀) + 1))`, which depends only on `p` and `γ₀`. -/
theorem dilutedBanachPropertyC_four_mul_of_sixteen_mul_le_one {E : Type w}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (p : ℕ) {θ : T → (Fin p → X) → ℝ}
    (hθm : Measurable (Function.uncurry θ)) {Sθ : T → ℝ} (hSm : Measurable Sθ)
    (hθ : ∀ t x, |θ t x| ≤ Sθ t) (ν : Measure T) [IsProbabilityMeasure ν]
    (hU : Integrable (fun t => Sθ t * exp (4 * Sθ t)) ν) (η : Measure X)
    [IsProbabilityMeasure η] {γ₀ : ℝ} (h610 : 16 * γ₀ * p * ∫ t, Sθ t * exp (4 * Sθ t) ∂ν ≤ 1)
    (N : ℕ) :
    DilutedBanachPropertyC.{u, v, w} E p θ ν η N γ₀ (4 * p * γ₀)
      (max 1 (4 * p * γ₀ * (p * (1 + γ₀) + 1))) := by
  rcases lt_or_ge γ₀ 0 with hγ₀ | hγ₀
  · exact dilutedBanachPropertyC_of_neg p θ ν η N hγ₀ _ _
  have : Nonempty X := nonempty_of_isProbabilityMeasure η
  have hS0 : ∀ t, 0 ≤ Sθ t := fun t => (abs_nonneg _).trans (hθ t fun _ => Classical.arbitrary X)
  have hVi := integrable_exp_mul_of_integrable_mul_exp hSm.aemeasurable (ae_of_all _ hS0) 4 hU
  have hVU := integral_exp_mul_le_one_add_mul_integral_mul_exp 4 hVi hU
  set K₀ := max 1 (4 * p * γ₀ * (p * (1 + γ₀) + 1))
  have hp : (0 : ℝ) ≤ p := Nat.cast_nonneg _
  -- `K₀` dominates the constant `B*` required by the induction step
  have hB' : p * (4 * p * γ₀) * (1 + γ₀ * ∫ t, exp (4 * Sθ t) ∂ν) ≤ K₀ := by
    refine le_max_of_le_right ?_
    have h1 : p * (4 * p * γ₀) * (γ₀ * ∫ t, exp (4 * Sθ t) ∂ν) ≤
        p * (4 * p * γ₀) * γ₀ + p * γ₀ * (16 * γ₀ * p * ∫ t, Sθ t * exp (4 * Sθ t) ∂ν) := by
      nlinarith [mul_le_mul_of_nonneg_left hVU (by positivity : 0 ≤ p * (4 * p * γ₀) * γ₀)]
    nlinarith [mul_le_mul_of_nonneg_left h610 (mul_nonneg hp hγ₀), mul_nonneg hp hγ₀]
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    rcases lt_or_ge N 2 with h | h
    · refine dilutedBanachPropertyC_of_le p θ ν η (by positivity)
        ((?_ : (N : ℝ) ≤ 1).trans (le_max_left _ _))
      exact_mod_cast Nat.lt_succ_iff.1 h
    · exact dilutedBanachPropertyC_succ p hθm hSm hθ ν hU η h610 hB' h (ih (N - 1) (by omega))

/-- **Theorem 6.2.2, with the contraction constant `B = 4 p γ₀` (scalar case).** -/
theorem dilutedPropertyC_four_mul_of_sixteen_mul_le_one (p : ℕ) {θ : T → (Fin p → X) → ℝ}
    (hθm : Measurable (Function.uncurry θ)) {Sθ : T → ℝ} (hSm : Measurable Sθ)
    (hθ : ∀ t x, |θ t x| ≤ Sθ t) (ν : Measure T) [IsProbabilityMeasure ν]
    (hU : Integrable (fun t => Sθ t * exp (4 * Sθ t)) ν) (η : Measure X)
    [IsProbabilityMeasure η] {γ₀ : ℝ} (h610 : 16 * γ₀ * p * ∫ t, Sθ t * exp (4 * Sθ t) ∂ν ≤ 1)
    (N : ℕ) :
    DilutedPropertyC.{u, v} p θ ν η N γ₀ (4 * p * γ₀)
      (max 1 (4 * p * γ₀ * (p * (1 + γ₀) + 1))) :=
  dilutedPropertyC_iff_dilutedBanachPropertyC_real.2
    (dilutedBanachPropertyC_four_mul_of_sixteen_mul_le_one p hθm hSm hθ ν hU η h610 N)

/-- **Theorem 6.2.2, with an explicit constant.** Under the high-temperature condition (6.10)
`16 γ₀ p E S e^{4S} ≤ 1`, Property `C(N, γ₀, K₀, K₀)` holds for every number `N` of sites, with
`K₀ = max 1 (4 p γ₀ (p (1 + γ₀) + 1))`, which depends only on `p` and `γ₀`. -/
theorem dilutedBanachPropertyC_of_sixteen_mul_le_one {E : Type w} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (p : ℕ) {θ : T → (Fin p → X) → ℝ}
    (hθm : Measurable (Function.uncurry θ)) {Sθ : T → ℝ} (hSm : Measurable Sθ)
    (hθ : ∀ t x, |θ t x| ≤ Sθ t) (ν : Measure T) [IsProbabilityMeasure ν]
    (hU : Integrable (fun t => Sθ t * exp (4 * Sθ t)) ν) (η : Measure X)
    [IsProbabilityMeasure η] {γ₀ : ℝ} (h610 : 16 * γ₀ * p * ∫ t, Sθ t * exp (4 * Sθ t) ∂ν ≤ 1)
    (N : ℕ) :
    DilutedBanachPropertyC.{u, v, w} E p θ ν η N γ₀ (max 1 (4 * p * γ₀ * (p * (1 + γ₀) + 1)))
      (max 1 (4 * p * γ₀ * (p * (1 + γ₀) + 1))) := by
  rcases lt_or_ge γ₀ 0 with hγ₀ | hγ₀
  · exact dilutedBanachPropertyC_of_neg p θ ν η N hγ₀ _ _
  have hp : (0 : ℝ) ≤ p := Nat.cast_nonneg _
  refine (dilutedBanachPropertyC_four_mul_of_sixteen_mul_le_one p hθm hSm hθ ν hU η h610 N).mono
    (le_max_of_le_right <|
      le_mul_of_one_le_right (by positivity) (by nlinarith [mul_nonneg hp hγ₀])) le_rfl

/-- **Theorem 6.2.2, with an explicit constant (scalar case).** -/
theorem dilutedPropertyC_of_sixteen_mul_le_one (p : ℕ) {θ : T → (Fin p → X) → ℝ}
    (hθm : Measurable (Function.uncurry θ)) {Sθ : T → ℝ} (hSm : Measurable Sθ)
    (hθ : ∀ t x, |θ t x| ≤ Sθ t) (ν : Measure T) [IsProbabilityMeasure ν]
    (hU : Integrable (fun t => Sθ t * exp (4 * Sθ t)) ν) (η : Measure X)
    [IsProbabilityMeasure η] {γ₀ : ℝ} (h610 : 16 * γ₀ * p * ∫ t, Sθ t * exp (4 * Sθ t) ∂ν ≤ 1)
    (N : ℕ) :
    DilutedPropertyC.{u, v} p θ ν η N γ₀ (max 1 (4 * p * γ₀ * (p * (1 + γ₀) + 1)))
      (max 1 (4 * p * γ₀ * (p * (1 + γ₀) + 1))) :=
  dilutedPropertyC_iff_dilutedBanachPropertyC_real.2
    (dilutedBanachPropertyC_of_sixteen_mul_le_one p hθm hSm hθ ν hU η h610 N)

/-- **Theorem 6.2.2 for functions with values in a real Banach space** (the vector-valued form
needed for Theorem 6.6.3). There is a constant `K₀`, depending only on `p` and `γ₀`, such that
under the high-temperature condition (6.10) `16 γ₀ p E S e^{4S} ≤ 1`, Property `C(N, γ₀, K₀, K₀)`
for functions `f'` with values in `E` holds for every number `N` of sites, every spin space, every
law of the random function `θ` and every real Banach space `E`. -/
theorem exists_dilutedBanachPropertyC (p : ℕ) (γ₀ : ℝ) :
    ∃ K₀ : ℝ, ∀ {X : Type w₁} {T : Type w₂} [MeasurableSpace X] [MeasurableSpace T]
      {θ : T → (Fin p → X) → ℝ}, Measurable (Function.uncurry θ) → ∀ {Sθ : T → ℝ},
      Measurable Sθ → (∀ t x, |θ t x| ≤ Sθ t) → ∀ (ν : Measure T) [IsProbabilityMeasure ν],
      Integrable (fun t => Sθ t * exp (4 * Sθ t)) ν → ∀ (η : Measure X) [IsProbabilityMeasure η],
      16 * γ₀ * p * ∫ t, Sθ t * exp (4 * Sθ t) ∂ν ≤ 1 →
      ∀ (E : Type w₃) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (N : ℕ),
        DilutedBanachPropertyC.{u, v, w₃} E p θ ν η N γ₀ K₀ K₀ :=
  ⟨_, fun hθm _ hSm hθ ν _ hU η _ h610 _ _ _ _ N =>
    dilutedBanachPropertyC_of_sixteen_mul_le_one p hθm hSm hθ ν hU η h610 N⟩

/-- **Theorem 6.2.2** (Talagrand). There is a constant `K₀`, depending only on `p` and `γ₀`, such
that under the high-temperature condition (6.10) `16 γ₀ p E S e^{4S} ≤ 1`, Property
`C(N, γ₀, K₀, K₀)` holds for every number `N` of sites, every spin space and every law of the
random function `θ`. The constant is explicit in `dilutedPropertyC_of_sixteen_mul_le_one`. -/
theorem exists_dilutedPropertyC (p : ℕ) (γ₀ : ℝ) :
    ∃ K₀ : ℝ, ∀ {X : Type w₁} {T : Type w₂} [MeasurableSpace X] [MeasurableSpace T]
      {θ : T → (Fin p → X) → ℝ}, Measurable (Function.uncurry θ) → ∀ {Sθ : T → ℝ},
      Measurable Sθ → (∀ t x, |θ t x| ≤ Sθ t) → ∀ (ν : Measure T) [IsProbabilityMeasure ν],
      Integrable (fun t => Sθ t * exp (4 * Sθ t)) ν → ∀ (η : Measure X) [IsProbabilityMeasure η],
      16 * γ₀ * p * ∫ t, Sθ t * exp (4 * Sθ t) ∂ν ≤ 1 →
      ∀ N, DilutedPropertyC.{u, v} p θ ν η N γ₀ K₀ K₀ :=
  ⟨_, fun hθm _ hSm hθ ν _ hU η _ h610 N =>
    dilutedPropertyC_of_sixteen_mul_le_one p hθm hSm hθ ν hU η h610 N⟩

end SpinGlasses
