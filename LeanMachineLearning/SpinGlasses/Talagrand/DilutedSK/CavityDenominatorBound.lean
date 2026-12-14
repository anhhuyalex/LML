/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.CavityLaw
public import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.CavityEnergyBound
public import LeanMachineLearning.ForMathlib.Probability.Moments.SmallDenominator

/-!
# The cavity denominator is not small (Talagrand, Lemma 6.7.10, deterministic part)

For a fixed realization of the disorder, `⟨Av ℰ⟩ = ∫ exp (-H) dQ` is bounded below by
`exp (-⟨Av |H|⟩)` (Jensen) and `⟨Av |H|⟩` is bounded by the linear bound `Y` of
`cavityEnergyBound`, whose average over the disorder is controlled in
`CavityDenominatorMoment.lean`. This file proves the deterministic inequalities
`exp (-Y) ≤ ⟨Av ℰ⟩` and `|⟨Av f ℰ⟩| ≤ C ⟨Av ℰ⟩` for `|f| ≤ C`.

## Main declarations

* `SpinGlasses.integrable_abs_apply_cavityLaw`: the cavity law integrates every `|σ i|`.
* `SpinGlasses.exp_neg_cavityEnergyBound_le_integral_exp`: the Jensen lower bound.
* `SpinGlasses.abs_integral_mul_exp_le`: `|⟨Av f ℰ⟩| ≤ C ⟨Av ℰ⟩`.

## References

* [M. Talagrand, *Mean Field Models for Spin Glasses*, Vol. I, 2011], Lemma 6.7.10.
-/

@[expose] public section

open Finset MeasureTheory Real
open scoped NNReal

namespace SpinGlasses

variable {ι T : Type*} [Fintype ι] [LinearOrder ι] [MeasurableSpace T] {p : ℕ}
  {θ : T → (Fin p → ℝ) → ℝ}

omit [MeasurableSpace T] in
/-- The cavity law integrates every `|σ i|` when `η` integrates `|x|`. -/
theorem integrable_abs_apply_cavityLaw (hθm : ∀ t, Measurable (θ t)) (hθ0 : ∀ t x, θ t x ≤ 0)
    (η : Measure ℝ) [IsProbabilityMeasure η] (hη : Integrable (fun x : ℝ => |x|) η)
    (A : Finset ι) (r₀ : {J : Finset {j // j ∉ A} // J.card = p} → ℕ)
    (t₀ : {J : Finset {j // j ∉ A} // J.card = p} → ℕ → T) (i : ι) :
    Integrable (fun σ : ι → ℝ => |σ i|) (cavityLaw p θ η A r₀ t₀) := by
  have := isProbabilityMeasure_tilted_dilutedEnergy hθm hθ0 η (ι := {j // j ∉ A}) r₀ t₀
  have hm : Measurable fun σ : ι → ℝ => |σ i| :=
    continuous_abs.measurable.comp (measurable_pi_apply i)
  refine (integrable_map_measure (μ := cavityLaw p θ η A r₀ t₀) (f := fun σ : ι → ℝ => σ i)
    (g := fun x : ℝ => |x|) continuous_abs.aestronglyMeasurable
    (measurable_pi_apply i).aemeasurable).1 ?_
  by_cases h : i ∈ A
  · rw [map_apply_cavityLaw_of_mem η A r₀ t₀ h]
    exact hη
  · rw [map_apply_cavityLaw_of_notMem η A r₀ t₀ h]
    refine (integrable_map_measure (f := fun ρ : {j // j ∉ A} → ℝ => ρ ⟨i, h⟩)
      (g := fun x : ℝ => |x|) continuous_abs.aestronglyMeasurable
      (measurable_pi_apply (⟨i, h⟩ : {j // j ∉ A})).aemeasurable).2 ?_
    refine integrable_tilted_of_abs_le_envelope
      (e := dilutedEnergy p θ r₀ t₀) (b := fun ρ : {j // j ∉ A} → ℝ => |ρ ⟨i, h⟩|) (A := 0)
      (measurable_dilutedEnergy p hθm r₀ t₀).aemeasurable
      (continuous_abs.measurable.comp (measurable_pi_apply _)).aestronglyMeasurable ?_
      (ae_of_all _ (dilutedEnergy_nonpos hθ0 r₀ t₀)) (ae_of_all _ fun _ => by simp)
    have hmp := measurePreserving_eval (fun _ : {j // j ∉ A} => η) ⟨i, h⟩
    exact hmp.integrable_comp_of_integrable hη

omit [MeasurableSpace T] in
/-- The linear bound is non negative for non negative weights. -/
theorem cavityEnergyBound_nonneg (L : ℝ≥0) (A : Finset ι)
    (r : {I : Finset ι // I.card = p} → ℕ) (t : {I : Finset ι // I.card = p} → ℕ → T)
    {m : ι → ℝ} (hm : ∀ i, 0 ≤ m i) : 0 ≤ cavityEnergyBound p θ L A r t m :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    add_nonneg (abs_nonneg _) (mul_nonneg L.2 (Finset.sum_nonneg fun i _ => hm i))

omit [MeasurableSpace T] in
/-- **Jensen's lower bound for the cavity denominator (Lemma 6.7.10).**
`⟨Av ℰ⟩ ≥ exp (-Y)`, where `Y` is the linear bound `∑ (|θ (0)| + L ∑ ⟨|σ_i|⟩)` of the cavity
energy at the averages `⟨Av |σ_i|⟩`. -/
theorem exp_neg_cavityEnergyBound_le_integral_exp (hθm : ∀ t, Measurable (θ t))
    (hθ0 : ∀ t x, θ t x ≤ 0) {L : ℝ≥0}
    (hL : ∀ t (s s' : Fin p → ℝ), |θ t s - θ t s'| ≤ L * ∑ j, dist (s j) (s' j))
    (η : Measure ℝ) [IsProbabilityMeasure η] (hη : Integrable (fun x : ℝ => |x|) η)
    (A : Finset ι) (r : {I : Finset ι // I.card = p} → ℕ)
    (t : {I : Finset ι // I.card = p} → ℕ → T) :
    exp (-cavityEnergyBound p θ L A r t (fun i => ∫ σ, |σ i|
        ∂cavityLaw p θ η A (r ∘ restrictClause A) (t ∘ restrictClause A))) ≤
      ∫ σ, exp (dilutedEnergy p θ (fun I => if Disjoint I.1 A then 0 else r I) t σ)
        ∂cavityLaw p θ η A (r ∘ restrictClause A) (t ∘ restrictClause A) := by
  have := isProbabilityMeasure_cavityLaw hθm hθ0 η A (r ∘ restrictClause A)
    (t ∘ restrictClause A)
  obtain ⟨hBi, hBe⟩ := integral_cavityEnergyBound p θ L A r t
    (μ := cavityLaw p θ η A (r ∘ restrictClause A) (t ∘ restrictClause A))
    (integrable_abs_apply_cavityLaw hθm hθ0 η hη A _ _)
  rw [← hBe]
  refine exp_neg_integral_le_integral_exp hBi ?_ fun σ =>
    (abs_le.1 (abs_dilutedEnergy_cavity_le_cavityEnergyBound p hL A r t σ)).1
  refine Integrable.of_bound (C := 1)
    (measurable_exp.comp (measurable_dilutedEnergy p hθm _ t)).aestronglyMeasurable
    (ae_of_all _ fun σ => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]
  exact exp_le_one_iff.2 (dilutedEnergy_nonpos hθ0 _ t σ)

/-- **`|⟨Av f ℰ⟩| ≤ C ⟨Av ℰ⟩`** for a function bounded by `C`, since `ℰ = exp (-H) > 0`. -/
theorem abs_integral_mul_exp_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {E f : Ω → ℝ} (hE : Measurable E) (hE0 : ∀ ω, E ω ≤ 0)
    {C : ℝ} (hC : ∀ ω, |f ω| ≤ C) :
    |∫ ω, f ω * exp (E ω) ∂μ| ≤ C * ∫ ω, exp (E ω) ∂μ := by
  have hi : Integrable (fun ω => exp (E ω)) μ :=
    Integrable.of_bound (C := 1) (measurable_exp.comp hE).aestronglyMeasurable
      (ae_of_all _ fun ω => by
        rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]; exact exp_le_one_iff.2 (hE0 ω))
  rw [← integral_const_mul]
  have := norm_integral_le_of_norm_le (f := fun ω => f ω * exp (E ω)) (hi.const_mul C)
    (ae_of_all _ fun ω => by
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (exp_pos _)]
      exact mul_le_mul_of_nonneg_right (hC ω) (exp_pos _).le)
  simpa using this

end SpinGlasses
