/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Group.IntegralConvolution
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.MeanInequalitiesPow

/-!
# Norm moments of a convolution

`MeasureTheory.integral_norm_pow_conv_le`: if `μ` lives in the ball of radius `R`, then
`∫ ‖z‖ⁿ d(μ ∗ ν) ≤ 2^(n-1) (Rⁿ + ∫ ‖y‖ⁿ dν)` (Talagrand (4.152)–(4.153), where `μ = G'` lives in
the ball of radius `√T`).

`MeasureTheory.integral_norm_pow_prod_le`: for the sup norm on a product,
`∫ ‖p‖ⁿ d(μ ⊗ ν) ≤ ∫ ‖x‖ⁿ dμ + ∫ ‖y‖ⁿ dν` (used for two replicas in Talagrand (4.156)).
-/

@[expose] public section

open MeasureTheory

namespace MeasureTheory

/-- **Moments of a convolution with a measure of bounded support.** If `μ` lives in the ball of
radius `R` and `‖·‖ⁿ` is `ν`-integrable, then `‖·‖ⁿ` is `μ ∗ ν`-integrable and
`∫ ‖z‖ⁿ d(μ ∗ ν) ≤ 2^(n-1) (Rⁿ + ∫ ‖y‖ⁿ dν)`. -/
theorem integral_norm_pow_conv_le {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E] {μ ν : Measure E} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {R : ℝ} (hR : ∀ᵐ x ∂μ, ‖x‖ ≤ R) (n : ℕ)
    (hν : Integrable (fun y => ‖y‖ ^ n) ν) :
    Integrable (fun z => ‖z‖ ^ n) (μ ∗ ν) ∧
      ∫ z, ‖z‖ ^ n ∂(μ ∗ ν) ≤ 2 ^ (n - 1) * (R ^ n + ∫ y, ‖y‖ ^ n ∂ν) := by
  have hpt : ∀ x y : E, ‖x + y‖ ^ n ≤ 2 ^ (n - 1) * (‖x‖ ^ n + ‖y‖ ^ n) := fun x y =>
    (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le x y) n).trans
      (add_pow_le (norm_nonneg x) (norm_nonneg y) n)
  have hptR : ∀ᵐ x ∂μ, ∀ y : E, ‖x + y‖ ^ n ≤ 2 ^ (n - 1) * (R ^ n + ‖y‖ ^ n) :=
    hR.mono fun x hx y => (hpt x y).trans (by gcongr)
  have hint_y : ∀ x : E, Integrable (fun y => ‖x + y‖ ^ n) ν := fun x =>
    ((integrable_const (‖x‖ ^ n)).add hν).const_mul (2 ^ (n - 1)) |>.mono'
      (by fun_prop) (ae_of_all _ fun y => by
        rw [Real.norm_of_nonneg (by positivity)]; exact hpt x y)
  have hinner : ∀ᵐ x ∂μ, ∫ y, ‖x + y‖ ^ n ∂ν ≤ 2 ^ (n - 1) * (R ^ n + ∫ y, ‖y‖ ^ n ∂ν) :=
    hptR.mono fun x hx => by
      calc ∫ y, ‖x + y‖ ^ n ∂ν ≤ ∫ y, 2 ^ (n - 1) * (R ^ n + ‖y‖ ^ n) ∂ν :=
            integral_mono (hint_y x) (((integrable_const _).add hν).const_mul _) hx
        _ = _ := by rw [integral_const_mul, integral_add (integrable_const _) hν]; simp
  have hint_x : Integrable (fun x => ∫ y, ‖x + y‖ ^ n ∂ν) μ := by
    have hmeas : StronglyMeasurable fun x : E => ∫ y, ‖x + y‖ ^ n ∂ν :=
      (show StronglyMeasurable fun p : E × E => ‖p.1 + p.2‖ ^ n from
        (by fun_prop : Continuous fun p : E × E => ‖p.1 + p.2‖ ^ n).stronglyMeasurable
        ).integral_prod_right'
    refine (integrable_const (2 ^ (n - 1) * (R ^ n + ∫ y, ‖y‖ ^ n ∂ν))).mono'
      hmeas.aestronglyMeasurable (hinner.mono fun x hx => ?_)
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => by positivity)]
    exact hx
  have hconv : Integrable (fun z => ‖z‖ ^ n) (μ ∗ ν) := by
    refine (integrable_conv_iff (by fun_prop)).2 ⟨ae_of_all _ hint_y, ?_⟩
    simpa only [norm_pow, norm_norm] using hint_x
  refine ⟨hconv, ?_⟩
  rw [integral_conv hconv]
  calc ∫ x, ∫ y, ‖x + y‖ ^ n ∂ν ∂μ ≤ ∫ _x, 2 ^ (n - 1) * (R ^ n + ∫ y, ‖y‖ ^ n ∂ν) ∂μ :=
        integral_mono_ae hint_x (integrable_const _) hinner
    _ = _ := by simp

/-- **Moments of the sup norm under a product measure.** If `‖·‖ⁿ` is integrable under the
probability measures `μ` and `ν`, then `‖·‖ⁿ` (the sup norm on `α × β`) is `μ ⊗ ν`-integrable and
`∫ ‖p‖ⁿ d(μ ⊗ ν) ≤ ∫ ‖x‖ⁿ dμ + ∫ ‖y‖ⁿ dν`. -/
theorem integral_norm_pow_prod_le {α β : Type*} [NormedAddCommGroup α] [NormedAddCommGroup β]
    [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} {ν : Measure β}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (n : ℕ)
    (hμ : Integrable (fun x => ‖x‖ ^ n) μ) (hν : Integrable (fun y => ‖y‖ ^ n) ν) :
    Integrable (fun p : α × β => ‖p‖ ^ n) (μ.prod ν) ∧
      ∫ p, ‖p‖ ^ n ∂μ.prod ν ≤ ∫ x, ‖x‖ ^ n ∂μ + ∫ y, ‖y‖ ^ n ∂ν := by
  have e : ∀ p : α × β, ‖p‖ ^ n = max (‖p.1‖ ^ n) (‖p.2‖ ^ n) := fun p => by
    rw [Prod.norm_def]
    rcases le_total ‖p.1‖ ‖p.2‖ with h | h
    · rw [max_eq_right h, max_eq_right (pow_le_pow_left₀ (norm_nonneg _) h n)]
    · rw [max_eq_left h, max_eq_left (pow_le_pow_left₀ (norm_nonneg _) h n)]
  have h1 := hμ.comp_fst ν
  have h2 := hν.comp_snd μ
  have hle : ∀ p : α × β, ‖p‖ ^ n ≤ ‖p.1‖ ^ n + ‖p.2‖ ^ n := fun p => by
    rw [e]
    exact max_le (le_add_of_nonneg_right (by positivity)) (le_add_of_nonneg_left (by positivity))
  have hI : Integrable (fun p : α × β => ‖p‖ ^ n) (μ.prod ν) := by
    refine (h1.add h2).mono' ?_ (ae_of_all _ fun p => ?_)
    · simp_rw [e]
      exact h1.aestronglyMeasurable.sup h2.aestronglyMeasurable
    · rw [Real.norm_of_nonneg (by positivity)]
      exact hle p
  refine ⟨hI, (integral_mono hI (h1.add h2) hle).trans_eq ?_⟩
  change ∫ p : α × β, ‖p.1‖ ^ n + ‖p.2‖ ^ n ∂μ.prod ν = _
  rw [integral_add h1 h2, integral_fun_fst (fun x : α => ‖x‖ ^ n),
    integral_fun_snd (fun y : β => ‖y‖ ^ n)]
  simp

end MeasureTheory
