/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.GibbsSiteDensity
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.LogLipschitzDensity
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Poisson.PiGeneratingFunction
public import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.RareEvent
public import Mathlib.Probability.Distributions.Poisson.Basic

/-!
# One-site exponential moment of the Gibbs measure of the diluted model

Talagrand's Lemma 6.7.3: with the confining Gaussian `η = 𝒩(0, w)` as spin law and terms `θ` that
are non positive and `A`-Lipschitz for the `ℓ¹` distance of the clause spins ((6.172), (6.173)),
the Gibbs average of `exp (a |σ i|)` has expectation over the disorder bounded by a constant `K`
that depends only on `w`, `A`, `a` and the bound `γ₀` of the clause rate.

For a fixed realization of the disorder, with `r` the number of terms through `i`, the Gibbs
density of `σ i` is log-Lipschitz with constant `r A` (`exists_gibbs_siteDensity`), which gives
the bound `K₁ exp (K₁ r A)` (`exists_integral_exp_mul_abs_tilted_le`, from
`exists_integral_exp_mul_abs_mul_le`). The generating function of the Poisson number `r`
(`integrable_and_integral_pow_sum_pi_poissonMeasure_prod`) then gives the expectation. The book
bounds the Gibbs tail instead (Markov's inequality, `exp (K r²)` against `P (r > x)`); the route
here avoids the quadratic exponent by splitting at `|x| = 4 w (1 + r A)` and proves the bound for
every `a ≥ 0`, not only for `a = 1 / K`.

## Main declarations

* `SpinGlasses.exists_integral_exp_mul_abs_tilted_le`: the deterministic bound for one realization.
* `SpinGlasses.exists_integral_integral_exp_mul_abs_le`: Lemma 6.7.3.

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
`i` and `K` depends only on `w`, `A` and `a`. -/
theorem exists_integral_exp_mul_abs_tilted_le {w : ℝ≥0} (hw : w ≠ 0) (A : ℝ≥0) {a : ℝ}
    (ha : 0 ≤ a) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (ι : Type u) [Fintype ι] [LinearOrder ι] (p : ℕ) {T : Type v}
      {θ : T → (Fin p → ℝ) → ℝ},
      (∀ t (s s' : Fin p → ℝ), |θ t s - θ t s'| ≤ A * ∑ j, dist (s j) (s' j)) →
      (∀ t s, θ t s ≤ 0) → ∀ (r : {I : Finset ι // I.card = p} → ℕ)
      (t : {I : Finset ι // I.card = p} → ℕ → T) (i : ι),
      ∫ σ, exp (a * |σ i|) ∂(Measure.pi fun _ : ι => gaussianReal 0 w).tilted
          (dilutedEnergy p θ r t) ≤
        K * exp (K * (A * ∑ I with i ∈ I.1, (r I : ℝ))) := by
  obtain ⟨K, hK0, hK⟩ := exists_integral_exp_mul_abs_mul_le hw ha
  refine ⟨K, hK0, fun ι _ _ p T θ hA hθ0 r t i => ?_⟩
  obtain ⟨Y, hYm, hY0, hlaw, hlip⟩ := exists_gibbs_siteDensity p hA hθ0 (gaussianReal 0 w) r t i
  have hEm : Measurable (dilutedEnergy p θ r t) := measurable_dilutedEnergy p
    (fun t => (continuous_of_abs_sub_le_mul_sum_dist (hA t)).measurable) r t
  have hprob : IsProbabilityMeasure ((Measure.pi fun _ : ι => gaussianReal 0 w).tilted
      (dilutedEnergy p θ r t)) :=
    isProbabilityMeasure_tilted_of_ae_le hEm.aemeasurable (C := 0) (ae_of_all _ fun σ =>
      Finset.sum_nonpos fun I _ => Finset.sum_nonpos fun k _ => hθ0 _ _)
  have hY1 : ∫ x, Y x ∂gaussianReal 0 w = 1 := by
    have h1 : (ENNReal.ofReal ∘ Y) = fun x => ENNReal.ofReal (Y x) := rfl
    have hu : (gaussianReal 0 w).withDensity (fun x => ENNReal.ofReal (Y x)) Set.univ = 1 := by
      rw [← hlaw, Measure.map_apply (measurable_pi_apply i) MeasurableSet.univ]
      simp
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at hu
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hY0) hYm.aestronglyMeasurable, hu]
    simp
  have hL : 0 ≤ (A : ℝ) * ∑ I with i ∈ I.1, (r I : ℝ) :=
    mul_nonneg A.2 (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _)
  obtain ⟨-, hle⟩ := hK hL hYm hY0 hY1 (fun x y => by
    refine (hlip x y).trans_eq ?_
    rw [Real.dist_eq])
  have hmeas : Measurable fun x : ℝ => exp (a * |x|) := by fun_prop
  have hev : Measurable fun σ : ι → ℝ => σ i := measurable_pi_apply i
  have e : ∫ σ, exp (a * |σ i|) ∂(Measure.pi fun _ : ι => gaussianReal 0 w).tilted
        (dilutedEnergy p θ r t) =
      ∫ x, exp (a * |x|) ∂((Measure.pi fun _ : ι => gaussianReal 0 w).tilted
        (dilutedEnergy p θ r t)).map (fun σ => σ i) :=
    (integral_map hev.aemeasurable hmeas.aestronglyMeasurable).symm
  rw [e, hlaw, integral_withDensity_eq_integral_toReal_smul
    (show Measurable fun x => ENNReal.ofReal (Y x) from ENNReal.measurable_ofReal.comp hYm)
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simpa [ENNReal.toReal_ofReal (hY0 _), mul_comm] using hle

variable {ι : Type u} [LinearOrder ι] [Fintype ι]

/-- The number of clauses through a site is at most `binom (N - 1, p - 1)`. -/
theorem card_filter_mem_clause_le (p : ℕ) (i : ι) :
    #{I : {I : Finset ι // I.card = p} | i ∈ I.1} ≤ (Fintype.card ι - 1).choose (p - 1) := by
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
        (Measure.pi fun _ : {I : Finset ι // I.card = p} =>
          (poissonMeasure lam).prod (Measure.infinitePi fun _ : ℕ => ν)) ∧
      ∫ ω : {I : Finset ι // I.card = p} → ℕ × (ℕ → T),
          ∫ σ, exp (a * |σ i|) ∂(Measure.pi fun _ : ι => gaussianReal 0 w).tilted
            (dilutedEnergy p θ (fun I => (ω I).1) (fun I => (ω I).2))
        ∂(Measure.pi fun _ : {I : Finset ι // I.card = p} =>
          (poissonMeasure lam).prod (Measure.infinitePi fun _ : ℕ => ν)) ≤ K := by
  obtain ⟨K₁, hK₁, hK₁le⟩ := exists_integral_exp_mul_abs_tilted_le.{u, v} hw A ha
  set c : ℝ := K₁ * A with hc
  have hc0 : 0 ≤ c := mul_nonneg hK₁ A.2
  refine ⟨K₁ * exp (γ₀ * (exp c - 1)), fun ι _ _ p T _ θ hθm hA hθ0 ν _ lam hlam i => ?_⟩
  set S : Finset {I : Finset ι // I.card = p} := {I | i ∈ I.1} with hS
  set P : Measure ({I : Finset ι // I.card = p} → ℕ × (ℕ → T)) :=
    Measure.pi fun _ : {I : Finset ι // I.card = p} =>
      (poissonMeasure lam).prod (Measure.infinitePi fun _ : ℕ => ν) with hP
  obtain ⟨hpi, hpe⟩ := integrable_and_integral_pow_sum_pi_poissonMeasure_prod
    (Measure.infinitePi fun _ : ℕ => ν) lam S (exp c)
  have hbd : ∀ ω : {I : Finset ι // I.card = p} → ℕ × (ℕ → T),
      ∫ σ, exp (a * |σ i|) ∂(Measure.pi fun _ : ι => gaussianReal 0 w).tilted
        (dilutedEnergy p θ (fun I => (ω I).1) (fun I => (ω I).2)) ≤
      K₁ * exp c ^ ∑ I ∈ S, (ω I).1 := fun ω => by
    refine (hK₁le ι p hA hθ0 (fun I => (ω I).1) (fun I => (ω I).2) i).trans_eq ?_
    rw [← Real.exp_nat_mul]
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
  rw [integral_const_mul, hpe]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hK₁
  have h1 : (S.card : ℝ) ≤ ((Fintype.card ι - 1).choose (p - 1) : ℕ) :=
    Nat.cast_le.2 (card_filter_mem_clause_le p i)
  have h2 : 1 ≤ exp c := Real.one_le_exp hc0
  calc (lam : ℝ) * S.card * (exp c - 1) ≤ lam * ((Fintype.card ι - 1).choose (p - 1) : ℕ) *
        (exp c - 1) := by gcongr
    _ ≤ γ₀ * (exp c - 1) := by gcongr

end SpinGlasses
