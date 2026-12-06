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
holds for every number `N` of sites, with `K₀` depending only on `p`, `γ₀` and the law of the
random function `θ` (through `E e^{4S}`). The proof is Talagrand's induction on `N`: adding a site
acts as a contraction on the constants (6.41), by Proposition 6.2.6.

Deviation from the book: the base cases are `N ≤ 1`, where the crude bound `E |⟨f'⟩ / ⟨f⟩| ≤ Q`
suffices because `B* ≥ 1`; the constants are `K₁ = 4 p γ₀` and
`K₁* = max(1, 4 p² γ₀ (1 + γ₀ E e^{4S}))` instead of the book's `2 p γ₀` and
`8 p² K₁ K̃ + 2 p² γ₀²`, because Proposition 6.2.6 is proved without the rare event `Ω₂`.

## Main declarations

* `SpinGlasses.DilutedPropertyC.mono`: Property `C` is monotone in `B` and `B*`.
* `SpinGlasses.dilutedPropertyC_of_le`: the trivial case `N ≤ B*`.
* `SpinGlasses.dilutedPropertyC_succ`: the induction step (6.41).
* `SpinGlasses.exists_dilutedPropertyC`: Theorem 6.2.2.

## References

* [M. Talagrand, *Mean Field Models for Spin Glasses*, Vol. I, 2011], Section 6.2,
  Theorem 6.2.2, (6.40)–(6.41).
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal

namespace SpinGlasses

universe u v

variable {X T : Type*} [MeasurableSpace X] [MeasurableSpace T]

/-- Property `C(N, γ₀, B, B*)` is monotone in `B` and `B*`. -/
theorem DilutedPropertyC.mono {p : ℕ} {θ : T → (Fin p → X) → ℝ} {ν : Measure T} {η : Measure X}
    {N : ℕ} {γ₀ B₁ B₁' B₂ B₂' : ℝ} (h : DilutedPropertyC.{u, v} p θ ν η N γ₀ B₁ B₁')
    (hB : B₁ ≤ B₂) (hB' : B₁' ≤ B₂') : DilutedPropertyC.{u, v} p θ ν η N γ₀ B₂ B₂' := by
  intro ι _ _ hN κ _ _ lam hlam K i a b f f' Q hQ hfm hfb hf0 hf'm hfK hf'K hf'i hf'
  refine (h ι hN κ lam hlam K i a b hQ hfm hfb hf0 hf'm hfK hf'K hf'i hf').trans ?_
  gcongr

/-- Property `C(N, γ₀, B, B*)` holds trivially when `N ≤ B*`, by the crude bound (6.23)
`E |⟨f'⟩ / ⟨f⟩| ≤ Q`. -/
theorem dilutedPropertyC_of_le (p : ℕ) {θ : T → (Fin p → X) → ℝ}
    (hθm : Measurable (Function.uncurry θ)) {Sθ : T → ℝ} (hθ : ∀ t x, |θ t x| ≤ Sθ t)
    (ν : Measure T) [IsProbabilityMeasure ν] (η : Measure X) [IsProbabilityMeasure η] {N : ℕ}
    {γ₀ B B' : ℝ} (hB : 0 ≤ B) (hN : (N : ℝ) ≤ B') :
    DilutedPropertyC.{u, v} p θ ν η N γ₀ B B' := by
  intro ι _ _ hNι κ _ _ lam hlam K i a b f f' Q hQ hfm hfb hf0 hf'm hfK hf'K hf'i hf'
  obtain ⟨M, hfb⟩ := hfb
  have hfabs : ∀ σ, |f σ| ≤ M := fun σ => by rw [abs_of_nonneg (hf0 σ)]; exact hfb σ
  refine (integral_abs_gibbs_ratio_le p hθm hθ _ _ hQ hfm hfabs hf').trans ?_
  have hNpos : (0 : ℝ) < N := by
    rw [← hNι]; exact_mod_cast Fintype.card_pos_iff.2 ⟨i⟩
  rw [le_div_iff₀ hNpos]
  have hK : 0 ≤ K.card * B * Q := mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hB) hQ
  nlinarith [mul_le_mul_of_nonneg_left hN hQ]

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
`C(N - 1, γ₀, 4 p γ₀, B*)` implies `C(N, γ₀, 4 p γ₀, B*)` for `N ≥ 2`, provided
`B* ≥ 4 p² γ₀ (1 + γ₀ E e^{4S})`. -/
theorem dilutedPropertyC_succ (p : ℕ) {θ : T → (Fin p → X) → ℝ}
    (hθm : Measurable (Function.uncurry θ)) {Sθ : T → ℝ} (hSm : Measurable Sθ)
    (hθ : ∀ t x, |θ t x| ≤ Sθ t) (ν : Measure T) [IsProbabilityMeasure ν]
    (hU : Integrable (fun t => Sθ t * exp (4 * Sθ t)) ν) (η : Measure X)
    [IsProbabilityMeasure η] {γ₀ B' : ℝ} (hγ₀ : 0 ≤ γ₀)
    (h610 : 16 * γ₀ * p * ∫ t, Sθ t * exp (4 * Sθ t) ∂ν ≤ 1)
    (hB' : p * (4 * p * γ₀) * (1 + γ₀ * ∫ t, exp (4 * Sθ t) ∂ν) ≤ B') {N : ℕ} (hN : 2 ≤ N)
    (hC : DilutedPropertyC.{u, v} p θ ν η (N - 1) γ₀ (4 * p * γ₀) B') :
    DilutedPropertyC.{u, v} p θ ν η N γ₀ (4 * p * γ₀) B' := by
  have : Nonempty X := nonempty_of_isProbabilityMeasure η
  have hS0 : ∀ t, 0 ≤ Sθ t := fun t => (abs_nonneg _).trans (hθ t fun _ => Classical.arbitrary X)
  have hVi := integrable_exp_four_mul hSm hS0 hU
  have hV1 := one_le_integral_exp_four_mul hS0 hVi
  have hVU := integral_exp_four_mul_le hVi hU
  have hU0 : 0 ≤ ∫ t, Sθ t * exp (4 * Sθ t) ∂ν :=
    integral_nonneg fun t => mul_nonneg (hS0 t) (exp_pos _).le
  have hB : 0 ≤ 4 * (p : ℝ) * γ₀ := by positivity
  have hB'0 : 0 ≤ B' := le_trans (by positivity) hB'
  intro ι _ _ hNι κ _ _ lam hlam K i a b f f' Q hQ hfm hfb hf0 hf'm hfK hf'K hf'i hf'
  subst hNι
  obtain ⟨M, hfb⟩ := hfb
  refine (integral_abs_gibbs_ratio_le_of_propertyC p hθm hSm hθ ν hU η hB hB'0 hN hC lam le_rfl
    hlam K i a b hQ hfm hfb hf0 hf'm hfK hf'K hf'i hf').trans ?_
  have hD0 : (0 : ℝ) < ((Fintype.card ι - 1 : ℕ) : ℝ) := Nat.cast_pos.2 (by omega)
  have hND : (Fintype.card ι : ℝ) ≤ 2 * ((Fintype.card ι - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega)]
    have : (2 : ℝ) ≤ Fintype.card ι := by exact_mod_cast hN
    push_cast; linarith
  exact propertyC_step_bound (Nat.cast_pos.2 (by omega)) hD0 hND (Nat.cast_nonneg _) hQ
    (by positivity) hlam hU0 hV1 hVU h610 hB'

/-- **Theorem 6.2.2.** Under the high-temperature condition (6.10) `16 γ₀ p E S e^{4S} ≤ 1`, there
is a constant `K₀`, depending only on `p`, `γ₀` and `E e^{4S}`, such that Property
`C(N, γ₀, K₀, K₀)` holds for every number `N` of sites. -/
theorem exists_dilutedPropertyC (p : ℕ) {θ : T → (Fin p → X) → ℝ}
    (hθm : Measurable (Function.uncurry θ)) {Sθ : T → ℝ} (hSm : Measurable Sθ)
    (hθ : ∀ t x, |θ t x| ≤ Sθ t) (ν : Measure T) [IsProbabilityMeasure ν]
    (hU : Integrable (fun t => Sθ t * exp (4 * Sθ t)) ν) (η : Measure X)
    [IsProbabilityMeasure η] {γ₀ : ℝ} (hγ₀ : 0 ≤ γ₀)
    (h610 : 16 * γ₀ * p * ∫ t, Sθ t * exp (4 * Sθ t) ∂ν ≤ 1) :
    ∃ K₀ : ℝ, ∀ N, DilutedPropertyC.{u, v} p θ ν η N γ₀ K₀ K₀ := by
  set B' := max 1 (p * (4 * p * γ₀) * (1 + γ₀ * ∫ t, exp (4 * Sθ t) ∂ν))
  have hB : 0 ≤ 4 * (p : ℝ) * γ₀ := by positivity
  have hall : ∀ N, DilutedPropertyC.{u, v} p θ ν η N γ₀ (4 * p * γ₀) B' := by
    intro N
    induction N using Nat.strong_induction_on with
    | _ N ih =>
      rcases lt_or_ge N 2 with h | h
      · refine dilutedPropertyC_of_le p hθm hθ ν η hB ((?_ : (N : ℝ) ≤ 1).trans (le_max_left _ _))
        exact_mod_cast Nat.lt_succ_iff.1 h
      · exact dilutedPropertyC_succ p hθm hSm hθ ν hU η hγ₀ h610 (le_max_right _ _) h
          (ih (N - 1) (by omega))
  exact ⟨max (4 * p * γ₀) B', fun N => (hall N).mono (le_max_left _ _) (le_max_right _ _)⟩

end SpinGlasses
