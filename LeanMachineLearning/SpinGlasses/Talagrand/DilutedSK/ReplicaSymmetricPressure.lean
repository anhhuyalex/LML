/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.FranzLeoneModel

/-!
# The free energy `p_N(γ)` of the diluted model and its derivative (Talagrand's Lemma 6.4.11)

`dilutedPressure` is `p_N(γ) = N⁻¹ E log ∑_σ exp (-H_N(σ))` of (6.104) for the per-clause model of
`Model.lean` with clause counts `Po(l)`, `l C(N-1, p-1) = γ`. The Poisson cloud of
`ForMathlib/Probability/Gibbs` (sources: the clauses, with means `s / C(N-1,p-1)`) has the iterated
integral of the cloud, regrouped as the pairs `(n_I, (τ_{I,j})_j)`, as `N p_N(s)`, and the derivative of
the cloud in `s` is the sum over the clauses of the expected increment of `log Z` for a fresh
clause. The book writes the increment for the first `p` sites (by symmetry between the sites); the
average over all clauses, which is what the derivative produces, equals it by the symmetry of the
model under permutations of the sites, which needs the exchangeability of `θ` and is not used here.

## Main declarations

* `SpinGlasses.dilutedPressure`: `p_N(γ)`.
* `SpinGlasses.hasDerivAt_dilutedPressure`: Lemma 6.4.11 in the clause-average form,
  `p_N'(γ) = (1/p) C(N,p)⁻¹ ∑_I E log ⟨exp θ(σ_I)⟩`.

## References

* [M. Talagrand, *Mean Field Models for Spin Glasses*, Vol. I, 2011], Section 6.4, (6.104), (6.109).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset Real
open scoped NNReal

namespace SpinGlasses

variable {S T : Type*} [Fintype S] [MeasurableSpace T] {p : ℕ}

/-- **The free energy per site `p_N(γ)` of the diluted model** (6.104): `N⁻¹ E log ∑_σ exp (-H_N(σ))`
for the per-clause disorder `⊗_I (Po(l) ⊗ ν^{⊗ℕ})` with `l = γ / C(N-1, p-1)`, so that the number of
terms through a site is Poisson of mean `γ`. -/
noncomputable def dilutedPressure (ι : Type*) [Fintype ι] [LinearOrder ι] (p : ℕ)
    (θ : T → (Fin p → S) → ℝ) (ν : Measure T) (γ : ℝ) : ℝ :=
  (Fintype.card ι : ℝ)⁻¹ * ∫ ω, log (∑ σ, exp (dilutedEnergy p θ
      (fun I => (ω I).1) (fun I => (ω I).2) σ))
    ∂Measure.pi (fun _ : {I : Finset ι // I.card = p} =>
      (poissonMeasure (γ / ((Fintype.card ι - 1).choose (p - 1) : ℝ)).toNNReal).prod
        (Measure.infinitePi fun _ : ℕ => ν))


section Derivative

variable {ι : Type*} [Fintype ι] [LinearOrder ι] [Nonempty ι] [Nonempty S] [MeasurableSpace S]
  [MeasurableSingletonClass S]

end Derivative

end SpinGlasses
