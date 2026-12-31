/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Probability.PointProcess.Poisson.ProcessLaw
public import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.Disorder
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.PointCloudSignedIntegral
import LeanMachineLearning.ForMathlib.Probability.UniformOnDirac
public import Mathlib.Probability.IdentDistrib
import LeanMachineLearning.ForMathlib.Probability.Distributions.Poisson.Thinning

/-!
# The diluted model with a single Poisson number of uniform clauses (Exercise 6.2.3)

Talagrand's Hamiltonian (6.4) has a `Po(αN)` number `M` of terms, the `k`-th term being a random
function `θ_k` of the spins of a `p`-subset `I_k` chosen uniformly, independently of everything
else.  The per-clause model of `dilutedDisorder` instead gives each `p`-subset its own
`Po(lam)` number of terms.  Exercise 6.2.3 asks to prove that the two Hamiltonians have the same
law when `lam * #clauses = αN`, which is Poisson splitting, or equivalently the uniqueness of the
law of a Poisson cloud with a given intensity.

* `SpinGlasses.identDistrib_pointCloud_uniformClauses`: the random point clouds of
  (clause, parameter) pairs of the two models have the same law.
* `SpinGlasses.identDistrib_energy_uniformClauses`: the two Hamiltonians, as random functions of
  the spins, have the same law.

## References

* [M. Talagrand, *Mean Field Models for Spin Glasses*, Vol. I, 2011], (6.4), Exercise 6.2.3.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset
open scoped NNReal ENNReal

namespace SpinGlasses

variable {ι T : Type*} [Fintype ι]

/-- **Exercise 6.2.3, point clouds.** The terms of (6.4), a `Po(lam * #C)` number of terms with
clause uniform among the `p`-subsets and i.i.d. parameter of law `ν`, form the same random point
cloud of (clause, parameter) pairs as the per-clause model `dilutedDisorder`. -/
theorem identDistrib_pointCloud_uniformClauses {p : ℕ} [MeasurableSpace T] (ν : Measure T)
    [IsProbabilityMeasure ν] (lam : ℝ≥0) [Nonempty {I : Finset ι // I.card = p}] :
    IdentDistrib
      (fun ω : ℕ × (ℕ → {I : Finset ι // I.card = p} × T) =>
        ∑ k ∈ range ω.1, Measure.dirac (ω.2 k))
      (fun ω : {I : Finset ι // I.card = p} → ℕ × (ℕ → T) =>
        ∑ I, ∑ j ∈ range (ω I).1, Measure.dirac (I, (ω I).2 j))
      ((Po(lam * Fintype.card {I : Finset ι // I.card = p})).prod
        (Measure.infinitePi fun _ => (uniformOn Set.univ).prod ν)) (dilutedDisorder ι p ν lam) := by
  have hmeas : ∀ I : {I : Finset ι // I.card = p}, Measurable fun x : ℕ × (ℕ → T) =>
      (x.1, fun l => (I, x.2 l)) := fun I => by fun_prop
  have h := identDistrib_poissonCountingMeasure_of_intensity_eq
    (P := (Po(lam * Fintype.card {I : Finset ι // I.card = p})).prod
      (Measure.infinitePi fun _ => (uniformOn Set.univ).prod ν))
    (Q := dilutedDisorder ι p ν lam) (ι := Unit) (ι' := {I : Finset ι // I.card = p})
    (ν := fun _ => (uniformOn Set.univ).prod ν)
    (r := fun _ => lam * Fintype.card {I : Finset ι // I.card = p})
    (ν' := fun I => ν.map (Prod.mk I)) (r' := fun _ => lam)
    (B := fun _ => id) iIndepFun.of_subsingleton (fun _ => HasLaw.id)
    (B' := fun I ω => ((ω I).1, fun l => (I, (ω I).2 l)))
    (iIndepFun_pi (X := fun I (x : ℕ × (ℕ → T)) => (x.1, fun l => (I, x.2 l)))
      (μ := fun _ => (Po(lam)).prod (Measure.infinitePi fun _ : ℕ => ν))
      fun I => (hmeas I).aemeasurable)
    (fun I => hasLaw_map_prod_infinitePi (measurePreserving_eval
      (fun _ : {I : Finset ι // I.card = p} => (Po(lam)).prod (Measure.infinitePi fun _ : ℕ => ν))
      I).hasLaw measurable_prodMk_left) ?_
  · simpa only [poissonCountingMeasure, Measure.sum_fintype, Finset.univ_unique,
      Finset.sum_singleton, id_eq] using h
  · have hU := card_smul_uniformOn_univ (Ω := {I : Finset ι // I.card = p})
    rw [← Measure.sum_fintype] at hU
    simp only [Measure.sum_fintype, Finset.univ_unique, Finset.sum_singleton, ENNReal.coe_mul,
      ENNReal.coe_natCast, mul_smul]
    rw [← Measure.prod_smul_left, hU, Measure.prod_sum_left]
    simp only [Measure.sum_fintype, Measure.dirac_prod, Finset.smul_sum]

/-- **Exercise 6.2.3.** The Hamiltonian of (6.4), `σ ↦ ∑_{k ≤ M} θ_k(σ_{i(k,1)}, …, σ_{i(k,p)})`
with a `Po(lam * #C)` number of terms, clause `I_k` uniform over the `p`-subsets and i.i.d.
parameters of law `ν`, has the same law, as a random function of the spins, as the per-clause
Hamiltonian of `dilutedDisorder`. -/
theorem identDistrib_energy_uniformClauses [LinearOrder ι] {p : ℕ} {X : Type*} [MeasurableSpace X]
    [MeasurableSpace T] {θ : T → (Fin p → X) → ℝ} (hθ : Measurable (Function.uncurry θ))
    (ν : Measure T) [IsProbabilityMeasure ν] (lam : ℝ≥0)
    [Nonempty {I : Finset ι // I.card = p}] :
    IdentDistrib
      (fun (ω : ℕ × (ℕ → {I : Finset ι // I.card = p} × T)) (σ : ι → X) =>
        ∑ k ∈ range ω.1, θ (ω.2 k).2 (σ ∘ (ω.2 k).1.val.orderEmbOfFin (ω.2 k).1.property))
      (fun (ω : {I : Finset ι // I.card = p} → ℕ × (ℕ → T)) (σ : ι → X) =>
        dilutedEnergy p θ (fun I => (ω I).1) (fun I => (ω I).2) σ)
      ((Po(lam * Fintype.card {I : Finset ι // I.card = p})).prod
        (Measure.infinitePi fun _ => (uniformOn Set.univ).prod ν)) (dilutedDisorder ι p ν lam) := by
  let g : (ι → X) → {I : Finset ι // I.card = p} × T → ℝ := fun σ z =>
    θ z.2 (σ ∘ z.1.val.orderEmbOfFin z.1.property)
  have hg : ∀ σ, Measurable (g σ) := fun σ =>
    hθ.comp (measurable_snd.prodMk ((measurable_of_finite fun I :
      {I : Finset ι // I.card = p} => σ ∘ I.val.orderEmbOfFin I.property).comp measurable_fst))
  let Φ : Measure ({I : Finset ι // I.card = p} × T) → (ι → X) → ℝ := fun m σ =>
    (∫⁻ z, ENNReal.ofReal (g σ z) ∂m).toReal - (∫⁻ z, ENNReal.ofReal (-g σ z) ∂m).toReal
  have hΦ : Measurable Φ :=
    measurable_pi_iff.2 fun σ => Measure.measurable_toReal_lintegral_sub (hg σ)
  have h := (identDistrib_pointCloud_uniformClauses (ι := ι) (p := p) ν lam).comp hΦ
  convert h using 1
  · refine funext fun ω => funext fun σ => ?_
    have := Measure.toReal_lintegral_sub_sum_sum_dirac (κ := Unit) (hg σ) (fun _ => ω.1)
      (fun _ => ω.2)
    simpa [Φ, g] using this.symm
  · refine funext fun ω => funext fun σ => ?_
    exact (Measure.toReal_lintegral_sub_sum_sum_dirac (hg σ) (fun I => (ω I).1)
      fun I l => (I, (ω I).2 l)).symm

end SpinGlasses
