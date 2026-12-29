/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.GibbsSiteDensity
import LeanMachineLearning.ForMathlib.Probability.Gibbs.SiteExponentialMoment
import LeanMachineLearning.ForMathlib.Probability.Distributions.Poisson.PiGeneratingFunction
import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.RareEvent
public import Mathlib.Probability.Distributions.Poisson.Basic
public import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.Disorder
public import Mathlib.MeasureTheory.Measure.Tilted
public import Mathlib.Probability.Distributions.Gaussian.Real
import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.CavityGibbsAverage
import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.PureState

/-!
# One-site exponential moment of the Gibbs measure of the diluted model

Talagrand's Lemma 6.7.3: with the confining Gaussian `η = 𝒩(0, w)` as spin law and terms `θ` that
are non positive and `A`-Lipschitz for the `ℓ¹` distance of the clause spins ((6.172), (6.173)),
the Gibbs average of `exp (a |σ i|)` has expectation over the disorder bounded by a constant `K`
that depends only on `w`, `A`, `a` and the bound `γ₀` of the clause rate.

For a fixed realization of the disorder, with `r` the number of terms through `i`, the Gibbs
density of `σ i` is log-Lipschitz with constant `r A` (`exists_gibbs_siteDensity`), which gives
the bound `K₁ exp (K₁ r A)` (`exists_integral_exp_mul_abs_tilted_le`, from
`exists_integral_exp_mul_abs_pi_tilted_le`). The generating function of the Poisson number `r`
(`integrable_and_integral_pow_sum_pi_poissonMeasure_prod`) then gives the expectation. The book
bounds the Gibbs tail instead (Markov's inequality, `exp (K r²)` against `P (r > x)`); the route
here avoids the quadratic exponent by splitting at `|x| = 4 w (1 + r A)` and proves the bound for
every `a ≥ 0`, not only for `a = 1 / K`.

## Main declarations

* `SpinGlasses.exists_integral_exp_mul_abs_tilted_le`: the deterministic bound for one realization.
* `SpinGlasses.exists_integral_integral_exp_mul_abs_le`: Lemma 6.7.3.
* `SpinGlasses.exists_integral_integral_abs_apply_le`: the bound for `𝔼 ⟨|σ i|⟩`.

## References

* [M. Talagrand, *Mean Field Models for Spin Glasses*, Vol. I, 2011], Lemma 6.7.3.
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory Real
open scoped NNReal ENNReal

universe u v

namespace SpinGlasses

/-- **One-site exponential moment of the Gibbs measure, deterministic part of Lemma 6.7.3.**
For `η = 𝒩(0, w)`, terms that are non positive and `A`-Lipschitz, and every realization `(r, t)`
of the disorder, `⟨exp (a |σ i|)⟩ ≤ K exp (K A r_i)`, where `r_i` is the number of terms through
`i` and `K` depends only on `w`, `A` and `a`; `exp (a |σ i|)` is integrable. -/
theorem exists_integral_exp_mul_abs_tilted_le {w : ℝ≥0} (hw : w ≠ 0) (A : ℝ≥0) {a : ℝ}
    (ha : 0 ≤ a) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (ι : Type u) [Fintype ι] [LinearOrder ι] (p : ℕ) {T : Type v}
      {θ : T → (Fin p → ℝ) → ℝ},
      (∀ t (s s' : Fin p → ℝ), |θ t s - θ t s'| ≤ A * ∑ j, dist (s j) (s' j)) →
      (∀ t s, θ t s ≤ 0) → ∀ (r : {I : Finset ι // I.card = p} → ℕ)
      (t : {I : Finset ι // I.card = p} → ℕ → T) (i : ι),
      Integrable (fun σ => exp (a * |σ i|)) ((Measure.pi fun _ : ι => gaussianReal 0 w).tilted
        (dilutedEnergy p θ r t)) ∧
      ∫ σ, exp (a * |σ i|) ∂(Measure.pi fun _ : ι => gaussianReal 0 w).tilted
          (dilutedEnergy p θ r t) ≤
        K * exp (K * (A * ∑ I with i ∈ I.val, (r I : ℝ))) := by
  obtain ⟨K, hK0, hK⟩ := exists_integral_exp_mul_abs_pi_tilted_le.{u} hw ha
  refine ⟨K, hK0, fun ι _ _ p T θ hA hθ0 r t i => ?_⟩
  exact (hK ι i (measurable_dilutedEnergy p
    (fun t => (continuous_of_abs_sub_le_mul_sum_dist (hA t)).measurable) r t) (C := 0)
    (fun σ => Finset.sum_nonpos fun I _ => Finset.sum_nonpos fun k _ => hθ0 _ _)
    (mul_nonneg A.val_nonneg (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _)) fun σ x y => by
      have := abs_dilutedEnergy_update_sub_le p hA r t σ i x y
      rw [Real.dist_eq] at this
      have e : (A : ℝ) * |y - x| * ∑ I with i ∈ I.val, (r I : ℝ) =
          ((A : ℝ) * ∑ I with i ∈ I.val, (r I : ℝ)) * |y - x| := by ring
      exact sub_le_iff_le_add'.1 ((le_abs_self _).trans (this.trans_eq e)))

variable {ι : Type u} [LinearOrder ι] [Fintype ι]

/-- The number of clauses through a site is at most `binom (N - 1, p - 1)`. -/
theorem card_filter_mem_clause_le (p : ℕ) (i : ι) :
    #{I : {I : Finset ι // I.card = p} | i ∈ I.val} ≤ (Fintype.card ι - 1).choose (p - 1) := by
  have h := card_filter_subset_clause_le p ({i} : Finset ι)
  simpa using h

/-- **Lemma 6.7.3.** There is a constant `K`, depending only on the Gaussian variance `w`, the
Lipschitz constant `A`, the bound `γ₀` of the mean number `γ = lam * binom (N - 1, p - 1)` of
clauses through a site and the exponent `a`, such that for the diluted model with `lam` the rate
of each clause, non positive `A`-Lipschitz terms and the Gaussian spin law `𝒩(0, w)`,
`𝔼 ⟨exp (a |σ i|)⟩ ≤ K` for every site `i`, every `N` and every `p`. The Gibbs average is
integrable in the disorder. -/
theorem exists_integral_integral_exp_mul_abs_le {w : ℝ≥0} (hw : w ≠ 0) (A : ℝ≥0) (γ₀ : ℝ) {a : ℝ}
    (ha : 0 ≤ a) :
    ∃ K : ℝ, ∀ (ι : Type u) [Fintype ι] [LinearOrder ι] (p : ℕ) {T : Type v} [MeasurableSpace T]
      {θ : T → (Fin p → ℝ) → ℝ}, Measurable (Function.uncurry θ) →
      (∀ t (s s' : Fin p → ℝ), |θ t s - θ t s'| ≤ A * ∑ j, dist (s j) (s' j)) →
      (∀ t s, θ t s ≤ 0) → ∀ (ν : Measure T) [IsProbabilityMeasure ν] (lam : ℝ≥0),
      (lam : ℝ) * (Fintype.card ι - 1).choose (p - 1) ≤ γ₀ → ∀ i : ι,
      Integrable (fun ω : {I : Finset ι // I.card = p} → ℕ × (ℕ → T) =>
          ∫ σ, exp (a * |σ i|) ∂(Measure.pi fun _ : ι => gaussianReal 0 w).tilted
            (dilutedEnergy p θ (fun I => (ω I).1) (fun I => (ω I).2)))
        (dilutedDisorder ι p ν lam) ∧
      ∫ ω : {I : Finset ι // I.card = p} → ℕ × (ℕ → T),
          ∫ σ, exp (a * |σ i|) ∂(Measure.pi fun _ : ι => gaussianReal 0 w).tilted
            (dilutedEnergy p θ (fun I => (ω I).1) (fun I => (ω I).2))
        ∂(dilutedDisorder ι p ν lam) ≤ K := by
  obtain ⟨K₁, hK₁, hK₁le⟩ := exists_integral_exp_mul_abs_tilted_le.{u, v} hw A ha
  set c : ℝ := K₁ * A with hc
  have hc0 : 0 ≤ c := mul_nonneg hK₁ A.val_nonneg
  refine ⟨K₁ * exp (γ₀ * (exp c - 1)), fun ι _ _ p T _ θ hθm hA hθ0 ν _ lam hlam i => ?_⟩
  set S : Finset {I : Finset ι // I.card = p} := {I | i ∈ I.val} with hS
  set P : Measure ({I : Finset ι // I.card = p} → ℕ × (ℕ → T)) :=
    dilutedDisorder ι p ν lam with hP
  obtain ⟨hpi, hpe⟩ := integrable_and_integral_pow_sum_pi_poissonMeasure_prod
    (Measure.infinitePi fun _ : ℕ => ν) lam S (exp c)
  have hbd : ∀ ω : {I : Finset ι // I.card = p} → ℕ × (ℕ → T),
      ∫ σ, exp (a * |σ i|) ∂(Measure.pi fun _ : ι => gaussianReal 0 w).tilted
        (dilutedEnergy p θ (fun I => (ω I).1) (fun I => (ω I).2)) ≤
      K₁ * exp c ^ ∑ I ∈ S, (ω I).1 := fun ω => by
    refine (hK₁le ι p hA hθ0 (fun I => (ω I).1) (fun I => (ω I).2) i).2.trans_eq ?_
    rw [← Real.exp_natCast_mul]
    congr 2
    rw [hc, hS, Nat.cast_sum]
    ring
  have hmeas : Measurable fun ω : {I : Finset ι // I.card = p} → ℕ × (ℕ → T) =>
      ∫ σ, exp (a * |σ i|) ∂(Measure.pi fun _ : ι => gaussianReal 0 w).tilted
        (dilutedEnergy p θ (fun I => (ω I).1) (fun I => (ω I).2)) :=
    measurable_integral_tilted_dilutedEnergy p hθm (f := fun σ : ι → ℝ => exp (a * |σ i|))
      (by have : Measurable fun σ : ι → ℝ => σ i := measurable_pi_apply i
          fun_prop) _
  have hnn : ∀ ω : {I : Finset ι // I.card = p} → ℕ × (ℕ → T),
      0 ≤ ∫ σ, exp (a * |σ i|) ∂(Measure.pi fun _ : ι => gaussianReal 0 w).tilted
        (dilutedEnergy p θ (fun I => (ω I).1) (fun I => (ω I).2)) := fun ω =>
    integral_nonneg fun _ => (exp_pos _).le
  have hint : Integrable (fun ω : {I : Finset ι // I.card = p} → ℕ × (ℕ → T) =>
      ∫ σ, exp (a * |σ i|) ∂(Measure.pi fun _ : ι => gaussianReal 0 w).tilted
        (dilutedEnergy p θ (fun I => (ω I).1) (fun I => (ω I).2))) P :=
    (hpi.const_mul K₁).mono' hmeas.aestronglyMeasurable (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hnn ω)]
      exact hbd ω)
  refine ⟨hint, (integral_mono hint (hpi.const_mul K₁) hbd).trans ?_⟩
  rw [integral_const_mul, hP, dilutedDisorder, hpe]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hK₁
  have h1 : (S.card : ℝ) ≤ ((Fintype.card ι - 1).choose (p - 1) : ℕ) :=
    Nat.cast_le.2 (card_filter_mem_clause_le p i)
  have h2 : 1 ≤ exp c := Real.one_le_exp hc0
  calc (lam : ℝ) * S.card * (exp c - 1) ≤ lam * ((Fintype.card ι - 1).choose (p - 1) : ℕ) *
        (exp c - 1) := by gcongr
    _ ≤ γ₀ * (exp c - 1) := by gcongr

/-- The case of the absolute value in Lemma 6.7.3: `𝔼 ⟨|σ i|⟩ ≤ K` with a constant `K ≥ 0` that
depends only on `w`, `A` and `γ₀`; the Gibbs average is integrable in the disorder. -/
theorem exists_integral_integral_abs_apply_le {w : ℝ≥0} (hw : w ≠ 0) (A : ℝ≥0) (γ₀ : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (ι : Type u) [Fintype ι] [LinearOrder ι] (p : ℕ) {T : Type v}
      [MeasurableSpace T] {θ : T → (Fin p → ℝ) → ℝ}, Measurable (Function.uncurry θ) →
      (∀ t (s s' : Fin p → ℝ), |θ t s - θ t s'| ≤ A * ∑ j, dist (s j) (s' j)) →
      (∀ t s, θ t s ≤ 0) → ∀ (ν : Measure T) [IsProbabilityMeasure ν] (lam : ℝ≥0),
      (lam : ℝ) * (Fintype.card ι - 1).choose (p - 1) ≤ γ₀ → ∀ i : ι,
      Integrable (fun ω : {I : Finset ι // I.card = p} → ℕ × (ℕ → T) =>
          ∫ σ, |σ i| ∂(Measure.pi fun _ : ι => gaussianReal 0 w).tilted
            (dilutedEnergy p θ (fun I => (ω I).1) (fun I => (ω I).2)))
        (dilutedDisorder ι p ν lam) ∧
      ∫ ω : {I : Finset ι // I.card = p} → ℕ × (ℕ → T),
          ∫ σ, |σ i| ∂(Measure.pi fun _ : ι => gaussianReal 0 w).tilted
            (dilutedEnergy p θ (fun I => (ω I).1) (fun I => (ω I).2))
        ∂(dilutedDisorder ι p ν lam) ≤ K := by
  obtain ⟨K, hK⟩ := exists_integral_integral_exp_mul_abs_le.{u, v} hw A γ₀ (a := 1) zero_le_one
  obtain ⟨K₁, -, hK₁⟩ := exists_integral_exp_mul_abs_tilted_le.{u, v} hw A (a := 1) zero_le_one
  refine ⟨max K 0, le_max_right _ _, fun ι _ _ p T _ θ hθm hA hθ0 ν _ lam hlam i => ?_⟩
  obtain ⟨hI, hle⟩ := hK ι p hθm hA hθ0 ν lam hlam i
  have hmono (ω : {I : Finset ι // I.card = p} → ℕ × (ℕ → T)) :=
    integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _)
      (hK₁ ι p hA hθ0 (fun I => (ω I).1) (fun I => (ω I).2) i).1
      (ae_of_all _ fun σ => (by linarith [Real.add_one_le_exp (1 * |σ i|)] :
        |σ i| ≤ exp (1 * |σ i|)))
  have hint := hI.mono' (measurable_integral_tilted_dilutedEnergy p hθm
    (f := fun σ : ι → ℝ => |σ i|) (by fun_prop) _).aestronglyMeasurable (ae_of_all _ fun ω => by
      rw [Real.norm_of_nonneg (integral_nonneg fun _ => abs_nonneg _)]
      exact hmono ω)
  exact ⟨hint, (integral_mono hint hI hmono).trans (hle.trans (le_max_left _ _))⟩

end SpinGlasses
