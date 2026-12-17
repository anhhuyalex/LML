/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.CavityObservable
public import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.RemovedSitesTermsField
public import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.TermsCavityAverage

/-!
# The cavity observable of disjoint terms under independent means

For the removal of one site `a`, if the blocks `I ∖ {a}` of the terms of the clauses meeting `a`
are pairwise disjoint, the average of the cavity observable `F = Av_ε ℰ(·, ε)` under the product of
the spin laws with means `x` is `⟨Av ℰ⟩_X` of Talagrand's (6.105) for these terms:
`termsCavityAverage`, with the parameters read through the slot permutations that move `a` to the
last slot, and the means `x` read along the injection of the blocks.

## Main declarations

* `SpinGlasses.exists_sum_prod_mul_cavityObservable_eq_termsCavityAverage`: the identity.

## References

* [M. Talagrand, *Mean Field Models for Spin Glasses*, Vol. I, 2011], Lemma 6.4.9, (6.105),
  (6.114), (6.115).
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory Real

namespace SpinGlasses

variable {ι T : Type*} [Fintype ι] [LinearOrder ι]

/-- **The cavity observable of disjoint terms is `⟨Av ℰ⟩_X`.** If the blocks `I ∖ {a}` of the
terms `(I, k)` of the clauses meeting `a` are pairwise disjoint, there are an injection `β` of the
blocks into the sites outside `a` and slot permutations `σ j` such that for all parameters `t` and
means `x ∈ [-1, 1]`, the average of the cavity observable under the product of the spin laws with
means `x` is `termsCavityAverage` of the parameters `θ_{t_j} ∘ σ_j` and the means `x ∘ β`. -/
theorem exists_sum_prod_mul_cavityObservable_eq_termsCavityAverage (q : ℕ) (a : ι)
    (θ : T → (Fin (q + 1) → ℤˣ) → ℝ) (r : {I : Finset ι // I.card = q + 1} → ℕ)
    (hdisj : Pairwise (Function.onFun Disjoint fun j : (Σ I : {I : {I : Finset ι // I.card = q + 1}
      // ¬ Disjoint I.1 ({a} : Finset ι)}, Fin (r I.1)) =>
        j.1.1.1.subtype (· ∉ ({a} : Finset ι)))) :
    ∃ (β : (Σ I : {I : {I : Finset ι // I.card = q + 1} // ¬ Disjoint I.1 ({a} : Finset ι)},
        Fin (r I.1)) × Fin q → {j // j ∉ ({a} : Finset ι)})
      (σ : (Σ I : {I : {I : Finset ι // I.card = q + 1} // ¬ Disjoint I.1 ({a} : Finset ι)},
        Fin (r I.1)) → Equiv.Perm (Fin (q + 1))), Function.Injective β ∧
      ∀ (t : {I : Finset ι // I.card = q + 1} → ℕ → T) (x : {j // j ∉ ({a} : Finset ι)} → ℝ),
        (∀ i, |x i| ≤ 1) →
        ∑ ρ : {j // j ∉ ({a} : Finset ι)} → ℤˣ, (∏ i, (1 + x i * ((ρ i : ℤ) : ℝ)) / 2) *
            cavityObservable (q + 1) θ a r t ρ =
          termsCavityAverage (F := Σ I : {I : {I : Finset ι // I.card = q + 1} //
            ¬ Disjoint I.1 ({a} : Finset ι)}, Fin (r I.1))
            (fun j s => θ (t j.1.1 j.2) (s ∘ σ j)) fun i => x (β i) := by
  set a₀ : {j // ¬ j ∉ ({a} : Finset ι)} := ⟨a, by simp⟩ with ha₀
  have hlab : ∀ (j : Σ I : {I : {I : Finset ι // I.card = q + 1} //
      ¬ Disjoint I.1 ({a} : Finset ι)}, Fin (r I.1)) (u : Fin (q + 1)),
      j.1.1.1.orderEmbOfFin j.1.1.2 u ∈ ({a} : Finset ι) →
        j.1.1.1.orderEmbOfFin j.1.1.2 u = (fun _ => a₀) j := fun j u h => Finset.mem_singleton.1 h
  obtain ⟨β, σ, hβ, hσ⟩ := exists_term_blocks q ({a} : Finset ι) r (fun _ => a₀) hlab hdisj
  refine ⟨β, σ, hβ, fun t x hx => ?_⟩
  have hsub : ∀ ε : {j // ¬ j ∉ ({a} : Finset ι)} → ℤˣ, ε = fun _ => ε a₀ := fun ε =>
    funext fun i => congrArg ε (Subtype.ext (by
      have h1 := Finset.mem_singleton.1 (not_not.1 i.2)
      exact h1))
  have hterm : ∀ (ρ : {j // j ∉ ({a} : Finset ι)} → ℤˣ) (y : ℤˣ),
      dilutedEnergy (q + 1) θ (fun I => if Disjoint I.1 {a} then 0 else r I) t
        ((MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => ℤˣ) (· ∉ ({a} : Finset ι))).symm
          (ρ, fun _ => y)) =
      ∑ j : (Σ I : {I : {I : Finset ι // I.card = q + 1} // ¬ Disjoint I.1 ({a} : Finset ι)},
        Fin (r I.1)), θ (t j.1.1 j.2) (Fin.snoc (α := fun _ => ℤˣ)
          (fun k => ρ (β (j, k))) y ∘ σ j) := by
    intro ρ y
    rw [dilutedEnergy_cavity_eq_sum_terms]
    exact sum_congr rfl fun j _ => by rw [hσ j ρ y]
  have hobs : ∀ ρ : {j // j ∉ ({a} : Finset ι)} → ℤˣ, cavityObservable (q + 1) θ a r t ρ =
      (2 : ℝ)⁻¹ * ∑ y : ℤˣ, Real.exp (∑ j : (Σ I : {I : {I : Finset ι // I.card = q + 1} //
        ¬ Disjoint I.1 ({a} : Finset ι)}, Fin (r I.1)), θ (t j.1.1 j.2)
          (Fin.snoc (α := fun _ => ℤˣ) (fun k => ρ (β (j, k))) y ∘ σ j)) := by
    intro ρ
    rw [cavityObservable]
    congr 1
    have : Unique {j // ¬ j ∉ ({a} : Finset ι)} :=
      ⟨⟨a₀⟩, fun i => Subtype.ext (Finset.mem_singleton.1 (not_not.1 i.2) |>.trans rfl)⟩
    rw [← Fintype.sum_equiv (Equiv.funUnique {j // ¬ j ∉ ({a} : Finset ι)} ℤˣ).symm
      (fun y => Real.exp (∑ j, θ (t j.1.1 j.2) (Fin.snoc (α := fun _ => ℤˣ)
        (fun k => ρ (β (j, k))) y ∘ σ j))) (fun ε => Real.exp (dilutedEnergy (q + 1) θ
          (fun I => if Disjoint I.1 {a} then 0 else r I) t
            ((MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => ℤˣ)
              (· ∉ ({a} : Finset ι))).symm (ρ, ε)))) fun y => ?_]
    rw [← hterm]
    simp
  simp only [hobs]
  have h := sum_prod_mul_eq_termsCavityAverage (F := Σ I : {I : {I : Finset ι // I.card = q + 1} //
    ¬ Disjoint I.1 ({a} : Finset ι)}, Fin (r I.1)) (ι' := {j // j ∉ ({a} : Finset ι)})
    (fun j s => θ (t j.1.1 j.2) (s ∘ σ j)) hx hβ
  exact h

end SpinGlasses
