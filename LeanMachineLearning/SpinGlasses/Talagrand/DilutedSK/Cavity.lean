/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.Model
public import LeanMachineLearning.ForMathlib.MeasureTheory.Constructions.PiSubtypeProd
public import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# The diluted SK model: the cavity identity for replica Gibbs integrals

A configuration of replicas is `σ : ι → κ → X` (site first, replica second), drawn from
the product of a measure `η` on the spin space (a probability measure in Section 6.2; the cavity
identity needs only σ-finiteness). Gibbs averages enter Section 6.2 only
through ratios `⟨f'⟩ / ⟨f⟩`, in which the partition functions cancel, so we work with the
unnormalized integrals `∫ f σ exp (∑_ℓ -H(σ^ℓ))`.

Removing a set `A` of sites, the cavity identity (Talagrand (6.20)) integrates the spins of `A`
first (`MeasurableEquiv.piEquivPiSubtypeProd` glues the two groups of spins): the integral over
all sites equals the integral, for the system on the sites outside `A`,
of the *cavity average* `Av (f ℰ)`, where `ℰ = exp (∑_ℓ -H'(σ^ℓ))` and `H'` is the energy of the
clauses that meet `A` (`integral_mul_exp_dilutedEnergy_eq_cavity`). The replicas form any finite
type `κ`.

## Main declarations

* `SpinGlasses.integral_mul_exp_dilutedEnergy_eq_cavity`: the cavity identity (6.20).

## References

* [M. Talagrand, *Mean Field Models for Spin Glasses*, Vol. I, 2011], (6.20)–(6.21).
-/

@[expose] public section

open Finset MeasureTheory Real

namespace SpinGlasses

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

end SpinGlasses
