/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.GibbsSiteDensity
public import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.SpinIndependence
public import LeanMachineLearning.ForMathlib.Probability.Gibbs.SiteDensityClass
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Poisson.PiSubsetSum

/-!
# The law `μ_N` of the site density and Lemma 6.7.16

For the diluted model (non positive, `A`-Lipschitz terms) and a site `i`, the density of the law
of the spin `σ i` under the Gibbs measure is, for every realization `ω` of the disorder, a class
`Y ω ∈ L¹(η)`, and `ω ↦ Y ω` is measurable (`exists_measurable_gibbsSiteDensityClass`); the
law `μ_N` of Talagrand's Section 6.7 is the image of the disorder measure under it. Lemma 6.7.4
says that `Y ω` has a representative with `Y y ≤ Y x exp (r A dist y x)`, where `r` is the number
of terms through `i`, a Poisson variable; hence the lower bound (6.221)
`μ_N (𝒟 (k A)) ≥ P (r ≤ k)` of Lemma 6.7.16.

## Main declarations

* `SpinGlasses.exists_measurable_gibbsSiteDensityClass`: measurability of `ω ↦ [Y ω]` and
  Lemma 6.7.16.

## References

* [M. Talagrand, *Mean Field Models for Spin Glasses*, Vol. I, 2011], Lemma 6.7.16, (6.221).
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory Real
open scoped NNReal ENNReal

namespace SpinGlasses

variable {ι X T : Type*} [LinearOrder ι] [Fintype ι] [PseudoMetricSpace X] [MeasurableSpace X]
  [SecondCountableTopology X] [BorelSpace X] [MeasurableSpace T]

/-- **The law of the site density and Lemma 6.7.16, (6.221).** For the diluted model with
non positive `A`-Lipschitz terms, a spin law `η` and a site `i`, the `L¹(η)` class `Y ω` of the
density of the law of `σ i` under the Gibbs measure is a measurable function of the disorder `ω`,
a probability density, and for every `k` the law of `Y` under the disorder measure gives to the
set `𝒟 (k A)` of densities `f` with `f y ≤ f x exp (k A dist y x)` at least the probability
`P (r ≤ k)` that a Poisson variable `r` with mean `lam` times the number of clauses through `i`
(at most `binom (N - 1, p - 1)`) is at most `k`. -/
theorem exists_measurable_gibbsSiteDensityClass (p : ℕ) {θ : T → (Fin p → X) → ℝ} {A : ℝ≥0}
    (hθm : Measurable (Function.uncurry θ))
    (hA : ∀ t (s s' : Fin p → X), |θ t s - θ t s'| ≤ A * ∑ j, dist (s j) (s' j))
    (hθ0 : ∀ t s, θ t s ≤ 0) (η : Measure X) [IsProbabilityMeasure η]
    [MeasurableSpace (Lp ℝ 1 η)] [BorelSpace (Lp ℝ 1 η)]
    [TopologicalSpace.SeparableSpace (Lp ℝ 1 η)]
    (ν : Measure T) [IsProbabilityMeasure ν] (lam : ℝ≥0) (i : ι) :
    ∃ Y : ({I : Finset ι // I.card = p} → ℕ × (ℕ → T)) → Lp ℝ 1 η, Measurable Y ∧
      (∀ ω, 0 ≤ᵐ[η] Y ω ∧ ∫ x, Y ω x ∂η = 1) ∧
      (∀ ω, ((Measure.pi fun _ : ι => η).tilted
          (dilutedEnergy p θ (fun I => (ω I).1) (fun I => (ω I).2))).map (fun σ => σ i) =
        η.withDensity fun x => ENNReal.ofReal (Y ω x)) ∧
      ∀ k : ℕ, poissonMeasure (lam * #{I : {I : Finset ι // I.card = p} | i ∈ I.1}) {n | n ≤ k} ≤
        (dilutedDisorder ι p ν lam).map Y {D | 0 ≤ᵐ[η] D ∧ ∫ x, D x ∂η = 1 ∧
          ∃ f : X → ℝ, f =ᵐ[η] D ∧ ∀ x y, f y ≤ f x * exp (k * A * dist y x)} := by
  set U : ({I : Finset ι // I.card = p} → ℕ × (ℕ → T)) → (ι → X) → ℝ := fun ω =>
    dilutedEnergy p θ (fun I => (ω I).1) (fun I => (ω I).2) with hU
  have hUm : Measurable fun q : ({I : Finset ι // I.card = p} → ℕ × (ℕ → T)) × (ι → X) =>
      U q.1 q.2 :=
    (measurable_dilutedEnergy_uncurry p hθm).comp
      ((measurable_pi_iff.2 fun I => measurable_fst.comp
        ((measurable_pi_apply I).comp measurable_fst)).prodMk
        ((measurable_pi_iff.2 fun I => measurable_snd.comp
          ((measurable_pi_apply I).comp measurable_fst)).prodMk measurable_snd))
  have hU0 : ∀ ω σ, U ω σ ≤ 0 := fun ω σ =>
    Finset.sum_nonpos fun I _ => Finset.sum_nonpos fun k _ => hθ0 _ _
  obtain ⟨Y, hYm, hY1, hYe⟩ :=
    exists_measurable_siteDensityClass (η := fun _ : ι => η) i hUm hU0
  have hθm' : ∀ t, Measurable (θ t) := fun t =>
    (continuous_of_abs_sub_le_mul_sum_dist (hA t)).measurable
  have hUm' : ∀ ω, Measurable (U ω) := fun ω => measurable_dilutedEnergy p hθm' _ _
  have hlaw : ∀ ω, ((Measure.pi fun _ : ι => η).tilted (U ω)).map (fun σ => σ i) =
      η.withDensity fun x => ENNReal.ofReal (Y ω x) := fun ω => by
    rw [map_eval_pi_tilted_eq_withDensity (fun _ : ι => η) i (hUm' ω) (hU0 ω)]
    exact withDensity_congr_ae (by
      filter_upwards [hYe ω] with x hx
      rw [hx])
  refine ⟨Y, hYm, hY1, hlaw, fun k => ?_⟩
  set S : Finset {I : Finset ι // I.card = p} := {I | i ∈ I.1} with hS
  have hcount := hasLaw_sum_finset_pi_poissonMeasure_prod (fun _ => lam)
    (fun _ : {I : Finset ι // I.card = p} => Measure.infinitePi fun _ : ℕ => ν) S
  rw [Finset.sum_const, nsmul_eq_mul, mul_comm] at hcount
  have hE : poissonMeasure (lam * #S) {n | n ≤ k} =
      (dilutedDisorder ι p ν lam) {ω | ∑ I ∈ S, (ω I).1 ≤ k} := by
    rw [← hcount.map_eq, Measure.map_apply_of_aemeasurable hcount.aemeasurable (by measurability)]
    rfl
  rw [hE]
  refine (measure_mono fun ω hω => ?_).trans
    (Measure.le_map_apply hYm.aemeasurable _)
  obtain ⟨Y', hY'm, hY'0, hY'law, hY'lip⟩ := exists_gibbs_siteDensity p hA hθ0 η
    (fun I => (ω I).1) (fun I => (ω I).2) i
  have hae : Y' =ᵐ[η] Y ω := by
    have h1 := ae_eq_of_map_eval_pi_tilted_eq_withDensity (fun _ : ι => η) i (hUm' ω) (hU0 ω)
      hY'm hY'0 hY'law
    filter_upwards [h1, hYe ω] with x hx1 hx2
    rw [hx1, hx2]
  refine ⟨(hY1 ω).1, (hY1 ω).2, Y', hae, fun x y => ?_⟩
  refine (hY'lip x y).trans ?_
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (hY'0 x)
  have hr : (∑ I ∈ S, ((ω I).1 : ℝ)) ≤ k := by exact_mod_cast hω
  have := mul_le_mul_of_nonneg_left hr A.2
  exact mul_le_mul_of_nonneg_right (by simpa [mul_comm] using this) dist_nonneg

end SpinGlasses
