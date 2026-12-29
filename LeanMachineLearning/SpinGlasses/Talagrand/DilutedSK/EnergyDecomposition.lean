/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.Model
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import LeanMachineLearning.ForMathlib.MeasureTheory.Constructions.PiSubtypeProd
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# The diluted SK model: decompositions of the energy

* **Removing one clause.** The energy of the diluted model is the energy with the terms of a clause
  `I` deleted (its count set to `0`) plus the terms of `I`. This is the decomposition
  `H_N = H^~ + H'_{m+1}` of Talagrand's proof of Lemma 6.7.7, (6.187)-(6.189), with the clause as
  the independent coordinate of the disorder.
* **The clauses that meet a set `A` of sites.** Their energy (the exponent of `ℰ` in Talagrand's
  (6.73)) is a sum over the *terms*: pairs `(I, a)` of a clause `I` meeting `A` and an index
  `a < r I`.
* **Removing a set `A` of sites.** The cavity identity (6.20) integrates the spins of `A` first
  (`MeasurableEquiv.piEquivPiSubtypeProd` glues the two groups of spins): the integral over all
  sites equals the integral, for the system on the sites outside `A`, of the *cavity average*
  `Av (f ℰ)`, where `ℰ = exp (∑_ℓ -H'(σ^ℓ))` and `H'` is the energy of the clauses that meet `A`.

In the last part a configuration of replicas is `σ : ι → κ → X` (site first, replica second, `κ`
any finite type), drawn from the product of a measure `η` on the spin space (a probability measure
in Section 6.2; the cavity identity needs only σ-finiteness). Gibbs averages enter Section 6.2 only
through ratios `⟨f'⟩ / ⟨f⟩`, in which the partition functions cancel, so we work with the
unnormalized integrals `∫ f σ exp (∑_ℓ -H(σ^ℓ))`.

## Main declarations

* `SpinGlasses.dilutedEnergy_eq_update_zero_add`: the removal of one clause.
* `SpinGlasses.dilutedEnergy_cavity_eq_sum_terms`: the energy with the counts
  `if Disjoint I A then 0 else r I` is `∑_{(I, a)} θ (t I a) (σ ∘ I.orderEmbOfFin)`, a sum over
  the sigma type of the clauses meeting `A` and the indices below their counts.
* `SpinGlasses.integral_mul_exp_dilutedEnergy_eq_cavity`: the cavity identity (6.20).

## References

* [M. Talagrand, *Mean Field Models for Spin Glasses*, Vol. I, 2011], (6.20)–(6.21), (6.73),
  (6.187)-(6.189).
-/

@[expose] public section

open Finset MeasureTheory Real

namespace SpinGlasses

section ClauseRemoval

variable {ι X T : Type*} [LinearOrder ι] [Fintype ι] (p : ℕ)
  [DecidableEq {I : Finset ι // I.card = p}]

/-- **Removing one clause.** The energy is the energy with the terms of the clause `I` deleted plus
the terms of `I`. -/
theorem dilutedEnergy_eq_update_zero_add (θ : T → (Fin p → X) → ℝ)
    (r : {I : Finset ι // I.card = p} → ℕ) (t : {I : Finset ι // I.card = p} → ℕ → T)
    (I : {I : Finset ι // I.card = p}) (σ : ι → X) :
    dilutedEnergy p θ r t σ = dilutedEnergy p θ (Function.update r I 0) t σ +
      ∑ k ∈ range (r I), θ (t I k) (σ ∘ I.val.orderEmbOfFin I.property) := by
  simp only [dilutedEnergy]
  rw [← Finset.add_sum_erase univ _ (mem_univ I), ← Finset.add_sum_erase univ _ (mem_univ I)]
  simp only [Function.update_self, range_zero, sum_empty, zero_add]
  rw [add_comm]
  congr 1
  refine sum_congr rfl fun J hJ => ?_
  rw [Function.update_of_ne (ne_of_mem_erase hJ)]

end ClauseRemoval

section CavityTerms

variable {ι X T : Type*} [Fintype ι] [LinearOrder ι]

/-- **The cavity energy as a sum over terms.** -/
theorem dilutedEnergy_cavity_eq_sum_terms (p : ℕ) (θ : T → (Fin p → X) → ℝ)
    (r : {I : Finset ι // I.card = p} → ℕ) (t : {I : Finset ι // I.card = p} → ℕ → T)
    (A : Finset ι) (σ : ι → X) :
    dilutedEnergy p θ (fun I => if Disjoint I.val A then 0 else r I) t σ =
      ∑ j : (Σ I : {I : {I : Finset ι // I.card = p} // ¬ Disjoint I.val A}, Fin (r I.val)),
        θ (t j.1.val j.2) (σ ∘ j.1.val.val.orderEmbOfFin j.1.val.property) := by
  rw [← Finset.univ_sigma_univ, Finset.sum_sigma, dilutedEnergy]
  have h1 : ∑ I : {I : Finset ι // I.card = p},
      ∑ a ∈ range (if Disjoint I.val A then 0 else r I), θ (t I a)
          (σ ∘ I.val.orderEmbOfFin I.property) =
      ∑ I ∈ univ.filter fun I : {I : Finset ι // I.card = p} => ¬ Disjoint I.val A,
        ∑ a ∈ range (r I), θ (t I a) (σ ∘ I.val.orderEmbOfFin I.property) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun I _ => ?_
    by_cases h : Disjoint I.val A <;> simp [h]
  rw [h1, Finset.sum_subtype (univ.filter fun I : {I : Finset ι // I.card = p} =>
    ¬ Disjoint I.val A) (p := fun I : {I : Finset ι // I.card = p} => ¬ Disjoint I.val A)
    (fun I => by simp)]
  refine Finset.sum_congr rfl fun I _ => ?_
  exact Fin.sum_univ_eq_sum_range (fun a => θ (t I.val a)
      (σ ∘ I.val.val.orderEmbOfFin I.val.property)) _ |>.symm

end CavityTerms

section CavityIdentity

variable {ι κ X T E : Type*} [Fintype ι] [LinearOrder ι] [Fintype κ] [MeasurableSpace X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Cavity identity** (Talagrand (6.20)), for unnormalized replica Gibbs integrals of a function
`f` with values in a real normed space (`E = ℝ` for the book). Removing a set `A` of sites, the
Gibbs integral of `f` equals the Gibbs integral, for the system on the sites outside `A`, of the
cavity average of `ℰ • f`, where `ℰ` is the exponential of the energy of the clauses that meet
`A`. -/
theorem integral_mul_exp_dilutedEnergy_eq_cavity (p : ℕ) (θ : T → (Fin p → X) → ℝ)
    (r : {I : Finset ι // I.card = p} → ℕ) (t : {I : Finset ι // I.card = p} → ℕ → T)
    (A : Finset ι) (η : Measure X) [SigmaFinite η] {f : (ι → κ → X) → E}
    (hf : Integrable (fun σ => exp (∑ l, dilutedEnergy p θ r t fun j => σ j l) • f σ)
      (Measure.pi fun _ : ι => Measure.pi fun _ => η)) :
    ∫ σ, exp (∑ l, dilutedEnergy p θ r t fun j => σ j l) • f σ
        ∂(Measure.pi fun _ : ι => Measure.pi fun _ => η) =
      ∫ ρ, exp (∑ l, dilutedEnergy p θ (r ∘ restrictClause A) (t ∘ restrictClause A)
          fun j => ρ j l) •
        ∫ τ, exp (∑ l, dilutedEnergy p θ (fun I => if Disjoint I.val A then 0 else r I) t
            fun i => (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => κ → X) (· ∉ A)).symm
              (ρ, τ) i l) •
          f ((MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => κ → X) (· ∉ A)).symm (ρ, τ))
          ∂(Measure.pi fun _ : {j // ¬ j ∉ A} => Measure.pi fun _ => η)
        ∂(Measure.pi fun _ : {j // j ∉ A} => Measure.pi fun _ => η) := by
  rw [integral_pi_eq_integral_integral_piEquivPiSubtypeProd_symm _ (· ∉ A) hf]
  refine integral_congr_ae (ae_of_all _ fun ρ => ?_)
  simp only
  rw [← integral_smul]
  refine integral_congr_ae (ae_of_all _ fun τ => ?_)
  simp only
  set e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => κ → X) (· ∉ A)
  have h : ∀ l, dilutedEnergy p θ r t (fun j => e.symm (ρ, τ) j l) =
      dilutedEnergy p θ (r ∘ restrictClause A) (t ∘ restrictClause A) (fun j => ρ j l) +
        dilutedEnergy p θ (fun I => if Disjoint I.val A then 0 else r I) t
          fun j => e.symm (ρ, τ) j l := fun l => by
    rw [dilutedEnergy_eq_restrict_add p θ r t _ A]
    congr 2
    funext j
    exact congrFun (piEquivPiSubtypeProd_symm_comp_val (α := fun _ : ι => κ → X) _ ρ τ j) l
  simp_rw [h, sum_add_distrib, exp_add, mul_smul]

end CavityIdentity

end SpinGlasses
