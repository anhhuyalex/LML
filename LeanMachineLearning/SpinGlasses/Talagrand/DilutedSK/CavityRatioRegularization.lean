/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.CavityDenominatorBound
public import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.CavityLaw
public import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.RemovedSitesMagnetization
public import Mathlib.Probability.Distributions.Gaussian.Real
import LeanMachineLearning.ForMathlib.Algebra.Order.Field.ProdDivRegularization
import LeanMachineLearning.ForMathlib.Probability.Moments.SmallDenominator
import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.PureState

/-!
# Regularizing the denominator of the cavity ratio (Talagrand, Lemma 6.7.10)

Writing the disorder of all clauses as the pair `(ω₁, ω₀)` of the clause data meeting a set `A` of
sites (the terms of `H`, i.e. of `ℰ = exp (-H)`) and of the smaller system, the cavity ratio is
`⟨Av f ℰ⟩ / ⟨Av ℰ⟩`, the averages being integrals against the cavity law `⟨Av ·⟩`
(`SpinGlasses.cavityLaw`). Lemma 6.7.10 says that replacing `⟨Av ℰ⟩` by `δ + ⟨Av ℰ⟩` changes the
mean of the ratio by at most `C (√δ + K / log (1 / √δ))`, with `K` independent of the number of
sites. It is the combination of the deterministic Jensen bound `⟨Av ℰ⟩ ≥ exp (-Y)`
(`exp_neg_cavityEnergyBound_le_integral_exp`), the Markov step `integral_abs_div_sub_div_add_le`,
and the bound `E Y ≤ K` (`integral_cavityEnergyBound_glueDisorder_le`) from (6.173), (6.178) and
Lemma 6.7.3.

## Main declaration

* `SpinGlasses.exists_integral_abs_div_sub_div_add_le`: Lemma 6.7.10.
* `SpinGlasses.exists_integral_one_sub_abs_div_add_abs_le`: the case of the denominator itself.

## References

* [M. Talagrand, *Mean Field Models for Spin Glasses*, Vol. I, 2011], Lemma 6.7.10.
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory Real
open scoped NNReal

universe u v

namespace SpinGlasses

/-- The disorder of the clauses that meet the site set `A` and of the clauses outside `A`. -/
local notation "𝒟[" p ", " A ", " T "]" =>
  ({I : {I : Finset _ // Finset.card I = p} // ¬ Disjoint I.val A} → ℕ × (ℕ → T)) ×
    ({J : Finset {j // j ∉ A} // Finset.card J = p} → ℕ × (ℕ → T))

/-- **The denominator of the cavity ratio is bounded below by `exp (-Y)`.** Under (6.173),
(6.178) and the Gaussian law of the spin, there is `K`, independent of the number of sites, such
that for every set `A` of at most `k` sites the cavity denominator `⟨Av ℰ⟩` of the disorder pair
`(ω₁, ω₀)` is at least `exp (-Y)` for a nonnegative integrable `Y` of mean at most `K`
(Jensen's inequality and Lemma 6.7.3). -/
theorem exists_exp_neg_le_integral_exp_cavityLaw {w : ℝ≥0} (hw : w ≠ 0) (L : ℝ≥0) (γ₀ : ℝ)
    (k p : ℕ) {T : Type v} [MeasurableSpace T] {θ : T → (Fin p → ℝ) → ℝ}
    (hθm : Measurable (Function.uncurry θ))
    (hL : ∀ t (s s' : Fin p → ℝ), |θ t s - θ t s'| ≤ L * ∑ j, dist (s j) (s' j))
    (hθ0 : ∀ t s, θ t s ≤ 0) (ν : Measure T) [IsProbabilityMeasure ν]
    (hM : Integrable (fun t => θ t 0 ^ 2) ν) :
    ∃ K : ℝ, ∀ (ι : Type u) [Fintype ι] [LinearOrder ι] (lam : ℝ≥0),
      (lam : ℝ) * (Fintype.card ι - 1).choose (p - 1) ≤ γ₀ → ∀ A : Finset ι, A.card ≤ k →
      ∀ P : Measure 𝒟[p, A, T],
      P = (Measure.pi fun _ => (poissonMeasure lam).prod (Measure.infinitePi fun _ : ℕ => ν)).prod
        (Measure.pi fun _ => (poissonMeasure lam).prod (Measure.infinitePi fun _ : ℕ => ν)) →
      ∃ Y, (∀ z, 0 ≤ Y z) ∧ Integrable Y P ∧ ∫ z, Y z ∂P ≤ K ∧
        ∀ z, exp (-Y z) ≤ ∫ σ, exp (dilutedEnergy p θ
            (fun I => if Disjoint I.val A then 0 else (glueDisorder p A z.2 z.1 I).1)
            (fun I => (glueDisorder p A z.2 z.1 I).2) σ)
            ∂cavityLaw p θ (gaussianReal 0 w) A (fun J => (z.2 J).1) (fun J => (z.2 J).2) := by
  have hθmeas : ∀ t, Measurable (θ t) := fun t => hθm.comp measurable_prodMk_left
  have hb : Integrable (fun t => |θ t 0|) ν := by
    have h0 : Measurable fun t => θ t 0 := hθm.comp (measurable_id.prodMk measurable_const)
    exact ((memLp_two_iff_integrable_sq h0.aestronglyMeasurable).2 hM).integrable
      one_le_two |>.abs
  obtain ⟨K₅, hK₅⟩ := exists_integral_integral_abs_apply_cavityLaw_le.{u, v} hw L γ₀
  set K₆ : ℝ := max K₅ 0 with hK₆
  set M₀ : ℝ := ∫ t, |θ t 0| ∂ν with hM₀
  refine ⟨k * γ₀ * (M₀ + L * p * K₆), fun ι _ _ lam hlam A hA => ?_⟩
  rintro _ rfl
  set m : ι → ({J : Finset {j // j ∉ A} // J.card = p} → ℕ × (ℕ → T)) → ℝ := fun i ω₀ =>
    ∫ σ, |σ i| ∂cavityLaw p θ (gaussianReal 0 w) A (fun J => (ω₀ J).1) (fun J => (ω₀ J).2)
    with hm
  obtain ⟨hYi, hYle⟩ := integral_cavityEnergyBound_glueDisorder_le L ν hb lam hlam A hA m
    (fun i => (hK₅ ι p hθm hL hθ0 ν lam hlam A i).1)
    (fun i => (hK₅ ι p hθm hL hθ0 ν lam hlam A i).2.trans (le_max_left _ _)) (le_max_right _ _)
  have hη : Integrable (fun x : ℝ => |x|) (gaussianReal 0 w) :=
    ((memLp_id_gaussianReal 1).integrable le_rfl).abs
  refine ⟨_, fun z => ?_, hYi, hYle, fun z => ?_⟩
  · exact cavityEnergyBound_nonneg L A _ _ fun i => integral_nonneg fun _ => abs_nonneg _
  · have h := exp_neg_cavityEnergyBound_le_integral_exp hθmeas hθ0 hL (gaussianReal 0 w) hη A
      (fun I => (glueDisorder p A z.2 z.1 I).1) (fun I => (glueDisorder p A z.2 z.1 I).2)
    rwa [glueDisorder_comp_restrictClause (f := Prod.fst),
      glueDisorder_comp_restrictClause (f := Prod.snd)] at h

/-- **Lemma 6.7.10.** Let `θ` be non positive and `L`-Lipschitz in the clause spins (6.173) with
`E θ(0)² < ∞` (6.178), the spin law the Gaussian `𝒩(0, w)`, `lam binom (N - 1, p - 1) ≤ γ₀`, and
`A` a set of at most `k` sites (the book has `k = 1`). There is `K`, independent of the number of
sites `N`, such that for every `f` bounded by `C` (no measurability is needed) and `0 < δ < 1`,
the mean over the disorder of `|⟨Av f ℰ⟩ / ⟨Av ℰ⟩ - ⟨Av f ℰ⟩ / (δ + ⟨Av ℰ⟩)|` is at most
`C (√δ + K / log (1 / √δ))`. Here `ℰ = exp (cavity energy)` and `⟨Av ·⟩` is the integral against
the cavity law of the smaller system. -/
theorem exists_integral_abs_div_sub_div_add_le {w : ℝ≥0} (hw : w ≠ 0) (L : ℝ≥0) (γ₀ : ℝ)
    (k p : ℕ) {T : Type v} [MeasurableSpace T] {θ : T → (Fin p → ℝ) → ℝ}
    (hθm : Measurable (Function.uncurry θ))
    (hL : ∀ t (s s' : Fin p → ℝ), |θ t s - θ t s'| ≤ L * ∑ j, dist (s j) (s' j))
    (hθ0 : ∀ t s, θ t s ≤ 0) (ν : Measure T) [IsProbabilityMeasure ν]
    (hM : Integrable (fun t => θ t 0 ^ 2) ν) :
    ∃ K : ℝ, ∀ (ι : Type u) [Fintype ι] [LinearOrder ι] (lam : ℝ≥0),
      (lam : ℝ) * (Fintype.card ι - 1).choose (p - 1) ≤ γ₀ → ∀ A : Finset ι, A.card ≤ k →
      ∀ (f : (ι → ℝ) → ℝ) {C : ℝ}, (∀ σ, |f σ| ≤ C) → ∀ {δ : ℝ}, 0 < δ → δ < 1 →
      ∀ P : Measure 𝒟[p, A, T],
      P = (Measure.pi fun _ => (poissonMeasure lam).prod (Measure.infinitePi fun _ : ℕ => ν)).prod
        (Measure.pi fun _ => (poissonMeasure lam).prod (Measure.infinitePi fun _ : ℕ => ν)) →
      ∀ Q : 𝒟[p, A, T] → Measure (ι → ℝ), (∀ z, Q z =
        cavityLaw p θ (gaussianReal 0 w) A (fun J => (z.2 J).1) (fun J => (z.2 J).2)) →
      ∀ ℰ : 𝒟[p, A, T] → (ι → ℝ) → ℝ, (∀ z σ, ℰ z σ = exp (dilutedEnergy p θ
          (fun I => if Disjoint I.val A then 0 else (glueDisorder p A z.2 z.1 I).1)
          (fun I => (glueDisorder p A z.2 z.1 I).2) σ)) →
      ∫ z, |(∫ σ, f σ * ℰ z σ ∂Q z) / (∫ σ, ℰ z σ ∂Q z) -
        (∫ σ, f σ * ℰ z σ ∂Q z) / (δ + ∫ σ, ℰ z σ ∂Q z)| ∂P ≤
      C * (√δ + K / Real.log (1 / √δ)) := by
  obtain ⟨K, hK⟩ := exists_exp_neg_le_integral_exp_cavityLaw.{u, v} hw L γ₀ k p hθm hL hθ0 ν hM
  refine ⟨K, fun ι _ _ lam hlam A hA f C hC δ hδ0 hδ1 => ?_⟩
  rintro _ rfl Q hQ ℰ hℰ
  simp only [hQ, hℰ]
  have hθmeas : ∀ t, Measurable (θ t) := fun t => hθm.comp measurable_prodMk_left
  obtain ⟨Y, hY0, hYi, hYle, hXY⟩ := hK ι lam hlam A hA _ rfl
  refine integral_abs_div_sub_div_add_le (fun z => ?_) hY0 hXY hYi hYle hδ0 hδ1
  have := isProbabilityMeasure_cavityLaw hθmeas hθ0 (gaussianReal 0 w) A
    (fun J => (z.2 J).1) (fun J => (z.2 J).2)
  exact abs_integral_mul_exp_le (measurable_dilutedEnergy p hθmeas _ _)
    (dilutedEnergy_nonpos hθ0 _ _) hC

/-- **The defect of the regularized cavity denominator.** Under the hypotheses of
`exists_integral_abs_div_sub_div_add_le`, the mean over the disorder of
`1 - ⟨Av ℰ⟩ / (δ + ⟨Av ℰ⟩)` is at most `√δ + K / log (1 / √δ)` for `0 < δ < 1`, with `K` independent
of the number of sites: the case `f = 1` of Lemma 6.7.10. -/
theorem exists_integral_one_sub_abs_div_add_abs_le {w : ℝ≥0} (hw : w ≠ 0) (L : ℝ≥0) (γ₀ : ℝ)
    (k p : ℕ) {T : Type v} [MeasurableSpace T] {θ : T → (Fin p → ℝ) → ℝ}
    (hθm : Measurable (Function.uncurry θ))
    (hL : ∀ t (s s' : Fin p → ℝ), |θ t s - θ t s'| ≤ L * ∑ j, dist (s j) (s' j))
    (hθ0 : ∀ t s, θ t s ≤ 0) (ν : Measure T) [IsProbabilityMeasure ν]
    (hM : Integrable (fun t => θ t 0 ^ 2) ν) :
    ∃ K : ℝ, ∀ (ι : Type u) [Fintype ι] [LinearOrder ι] (lam : ℝ≥0),
      (lam : ℝ) * (Fintype.card ι - 1).choose (p - 1) ≤ γ₀ → ∀ A : Finset ι, A.card ≤ k →
      ∀ {δ : ℝ}, 0 < δ → δ < 1 →
      ∫ z : 𝒟[p, A, T],
        1 - |∫ σ, exp (dilutedEnergy p θ
            (fun I => if Disjoint I.val A then 0 else (glueDisorder p A z.2 z.1 I).1)
            (fun I => (glueDisorder p A z.2 z.1 I).2) σ)
            ∂cavityLaw p θ (gaussianReal 0 w) A (fun J => (z.2 J).1) (fun J => (z.2 J).2)| /
          (δ + |∫ σ, exp (dilutedEnergy p θ
            (fun I => if Disjoint I.val A then 0 else (glueDisorder p A z.2 z.1 I).1)
            (fun I => (glueDisorder p A z.2 z.1 I).2) σ)
            ∂cavityLaw p θ (gaussianReal 0 w) A (fun J => (z.2 J).1) (fun J => (z.2 J).2)|)
        ∂(Measure.pi fun _ : {I : {I : Finset ι // I.card = p} // ¬ Disjoint I.val A} =>
          (poissonMeasure lam).prod (Measure.infinitePi fun _ : ℕ => ν)).prod
        (Measure.pi fun _ : {J : Finset {j // j ∉ A} // J.card = p} =>
          (poissonMeasure lam).prod (Measure.infinitePi fun _ : ℕ => ν)) ≤
      √δ + K / Real.log (1 / √δ) := by
  obtain ⟨K, hK⟩ := exists_exp_neg_le_integral_exp_cavityLaw.{u, v} hw L γ₀ k p hθm hL hθ0 ν hM
  refine ⟨K, fun ι _ _ lam hlam A hA δ hδ0 hδ1 => ?_⟩
  obtain ⟨Y, hY0, hYi, hYle, hXY⟩ := hK ι lam hlam A hA _ rfl
  have hX z := (exp_pos _).trans_le (hXY z)
  refine le_trans (integral_congr_ae (ae_of_all _ fun z => ?_)).le ((integral_abs_div_sub_div_add_le
    (fun z => (abs_of_pos (hX z)).le.trans (one_mul _).ge) hY0 hXY hYi hYle
      hδ0 hδ1).trans_eq (one_mul _))
  have h := one_sub_abs_div_add_abs_mem_Icc hδ0 (∫ σ, exp (dilutedEnergy p θ
    (fun I => if Disjoint I.val A then 0 else (glueDisorder p A z.2 z.1 I).1)
    (fun I => (glueDisorder p A z.2 z.1 I).2) σ)
    ∂cavityLaw p θ (gaussianReal 0 w) A (fun J => (z.2 J).1) (fun J => (z.2 J).2))
  rw [abs_of_pos (hX z)] at h
  rw [abs_of_pos (hX z), div_self (hX z).ne', abs_of_nonneg h.1]

/-- **Lemma 6.7.10 for a product of cavity ratios (6.217).** Under the hypotheses of
`exists_integral_abs_div_sub_div_add_le`, for `n` functions `f_j` bounded by `1` the mean of
`|∏_j ⟨Av f_j ℰ⟩ / ⟨Av ℰ⟩ - ∏_j ⟨Av f_j ℰ⟩ / (δ + ⟨Av ℰ⟩)|` is at most
`n (√δ + K / log (1 / √δ))`. -/
theorem exists_integral_abs_prod_div_sub_prod_div_add_le {w : ℝ≥0} (hw : w ≠ 0) (L : ℝ≥0)
    (γ₀ : ℝ) (k p : ℕ) {T : Type v} [MeasurableSpace T] {θ : T → (Fin p → ℝ) → ℝ}
    (hθm : Measurable (Function.uncurry θ))
    (hL : ∀ t (s s' : Fin p → ℝ), |θ t s - θ t s'| ≤ L * ∑ j, dist (s j) (s' j))
    (hθ0 : ∀ t s, θ t s ≤ 0) (ν : Measure T) [IsProbabilityMeasure ν]
    (hM : Integrable (fun t => θ t 0 ^ 2) ν) :
    ∃ K : ℝ, ∀ (ι : Type u) [Fintype ι] [LinearOrder ι] (lam : ℝ≥0),
      (lam : ℝ) * (Fintype.card ι - 1).choose (p - 1) ≤ γ₀ → ∀ A : Finset ι, A.card ≤ k →
      ∀ (J : Type) [Fintype J] (f : J → (ι → ℝ) → ℝ), (∀ j σ, |f j σ| ≤ 1) →
      ∀ {δ : ℝ}, 0 < δ → δ < 1 →
      ∀ P : Measure 𝒟[p, A, T],
      P = (Measure.pi fun _ => (poissonMeasure lam).prod (Measure.infinitePi fun _ : ℕ => ν)).prod
        (Measure.pi fun _ => (poissonMeasure lam).prod (Measure.infinitePi fun _ : ℕ => ν)) →
      ∀ Q : 𝒟[p, A, T] → Measure (ι → ℝ), (∀ z, Q z =
        cavityLaw p θ (gaussianReal 0 w) A (fun J => (z.2 J).1) (fun J => (z.2 J).2)) →
      ∀ ℰ : 𝒟[p, A, T] → (ι → ℝ) → ℝ, (∀ z σ, ℰ z σ = exp (dilutedEnergy p θ
          (fun I => if Disjoint I.val A then 0 else (glueDisorder p A z.2 z.1 I).1)
          (fun I => (glueDisorder p A z.2 z.1 I).2) σ)) →
      ∫ z, |∏ j, (∫ σ, f j σ * ℰ z σ ∂Q z) / (∫ σ, ℰ z σ ∂Q z) -
        ∏ j, (∫ σ, f j σ * ℰ z σ ∂Q z) / (δ + ∫ σ, ℰ z σ ∂Q z)| ∂P ≤
      Fintype.card J * (√δ + K / Real.log (1 / √δ)) := by
  obtain ⟨K, hK⟩ := exists_exp_neg_le_integral_exp_cavityLaw.{u, v} hw L γ₀ k p hθm hL hθ0 ν hM
  refine ⟨K, fun ι _ _ lam hlam A hA J _ f hf δ hδ0 hδ1 => ?_⟩
  rintro _ rfl Q hQ ℰ hℰ
  simp only [hQ, hℰ]
  have hθmeas : ∀ t, Measurable (θ t) := fun t => hθm.comp measurable_prodMk_left
  obtain ⟨Y, hY0, hYi, hYle, hXY⟩ := hK ι lam hlam A hA _ rfl
  refine integral_abs_prod_div_sub_prod_div_add_le (fun j z => ?_) hY0 hXY hYi hYle hδ0 hδ1
  have := isProbabilityMeasure_cavityLaw hθmeas hθ0 (gaussianReal 0 w) A
    (fun J => (z.2 J).1) (fun J => (z.2 J).2)
  have h := abs_integral_mul_exp_le
    (μ := cavityLaw p θ (gaussianReal 0 w) A (fun J => (z.2 J).1) (fun J => (z.2 J).2))
    (measurable_dilutedEnergy p hθmeas
      (fun I => if Disjoint I.val A then 0 else (glueDisorder p A z.2 z.1 I).1)
      (fun I => (glueDisorder p A z.2 z.1 I).2))
    (dilutedEnergy_nonpos hθ0 _ _) (hf j)
  simpa using h

end SpinGlasses
