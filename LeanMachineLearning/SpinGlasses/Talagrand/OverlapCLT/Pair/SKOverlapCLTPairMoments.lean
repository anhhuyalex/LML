/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Algebra.BigOperators.Subtype
import LeanMachineLearning.SpinGlasses.Talagrand.SKModel.Notation
import LeanMachineLearning.SpinGlasses.Talagrand.OverlapCLT.Pair.SKOverlapCLTPairRecurrence
import LeanMachineLearning.SpinGlasses.Talagrand.OverlapCLT.Contractions.SKOverlapCLTFreshMoments
public import LeanMachineLearning.SpinGlasses.Talagrand.OverlapCLT.ReplicaSymmetricParameters

/-!
# Pair-factor recurrence for the actual Gibbs-mean T-moments

Transport the deterministic fresh-factor recurrence back to the disorder-dependent
T-basis moments. No replica labels or Gibbs means are assumed to be independent.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset
open scoped BigOperators Real

namespace SpinGlasses

/-- The uniform pair recurrence on an arbitrary finite factor set. The proof applies
the full-family theorem to the factor subtype; erased products and class multiplicities
are transported by the standard finite-set map API. The ambient factor type may be infinite. -/
theorem sk_T_pair_recurrence_finset_uniform
    {Θ : Set (ℝ × ℝ × ℝ)} (hΘ : IsUniformlyReplicaSymmetric Θ)
    {R J : Type*} [Fintype R] [LinearOrder R] [DecidableEq J]
    (s : Finset J) (L S : J → Bool) (p : J) (hp : p ∈ s) (hLp : L p = true) (hSp : S p = true)
    (a b : J → R) (hord : ∀ j ∈ s, L j = true → S j = true → a j < b j)
    (u₀ : J) (hu₀ : u₀ ∈ s)
    (href : ((s.filter fun u =>
        L u = true ∧ S u = true ∧ a u = a p ∧ b u = b p).erase p).Nonempty →
      u₀ ∈ (s.filter fun u =>
        L u = true ∧ S u = true ∧ a u = a p ∧ b u = b p).erase p) :
    ∃ C : ℝ, 0 < C ∧ ∀ (β h q : ℝ), (β, h, q) ∈ Θ → ∀ N : ℕ,
      ∀ bmean : (FinPairs (N + 1) → ℝ) → Fin (N + 1) → ℝ,
      (∀ g i, bmean g i = ∫ σ : Fin (N + 1) → ℤˣ, (σ i : ℝ)
        ∂(Measure.count.tilted ((skEnergy% N β h) g))) →
      ∀ νT : Finset J → ℝ, (∀ t, νT t = ∫ g, ∫ ρ : R → Fin (N + 1) → ℤˣ,
        ∏ j ∈ t, (((N + 1 : ℝ)⁻¹ * ∑ i,
          (if L j then (ρ (a j) i : ℝ) - bmean g i else bmean g i) *
          (if S j then (ρ (b j) i : ℝ) - bmean g i else bmean g i)) -
            (if L j || S j then 0 else q))
        ∂(Measure.pi fun _ : R => Measure.count.tilted ((skEnergy% N β h) g))
        ∂(Measure.pi fun _ : FinPairs (N + 1) => gaussianReal 0 1)) →
      ∀ α : ℝ,
        α = (∫ t : ℝ, Real.tanh (β * t * Real.sqrt q + h) ^ 4 ∂gaussianReal 0 1) - 2 * q + 1 →
    |(1 - β ^ 2 * α) * νT s - (α / (N + 1 : ℝ)) *
        (((s.filter fun u => L u = true ∧ S u = true ∧ a u = a p ∧ b u = b p).card - 1 : ℕ) : ℝ) *
        νT ((s.erase p).erase u₀)| ≤
      C / ((N : ℝ) + 1) ^ (((s.card + 1 : ℕ) : ℝ) / 2) := by
  let p' : s := ⟨p, hp⟩
  let u' : s := ⟨u₀, hu₀⟩
  have href' : (((univ : Finset s).filter fun u =>
      L u.val = true ∧ S u.val = true ∧ a u.val = a p ∧ b u.val = b p).erase p').Nonempty →
      u' ∈ ((univ : Finset s).filter fun u =>
        L u.val = true ∧ S u.val = true ∧ a u.val = a p ∧ b u.val = b p).erase p' := by
    rintro ⟨v, hv⟩
    simp only [mem_erase, mem_filter, mem_univ, true_and, ne_eq, Subtype.ext_iff] at hv ⊢
    have hu := href ⟨v, mem_erase.2 ⟨hv.1, mem_filter.2 ⟨v.property, hv.2⟩⟩⟩
    exact ⟨ne_of_mem_erase hu, (mem_filter.1 (mem_of_mem_erase hu)).2⟩
  obtain ⟨C, hC0, hC⟩ := sk_cavity_fresh_pair_recurrence_uniform hΘ
    (fun j : s => L j.val) (fun j : s => S j.val) p' hLp hSp
    (fun j : s => a j.val) (fun j : s => b j.val) (fun j => hord j.val j.property) u' href'
  refine ⟨C, hC0, fun β h q hx N bmean hb νT hνT α hα => ?_⟩
  have h1 := hC β h q hx N _ rfl _ (fun _ => rfl) α hα
  have havg (t : Finset s) (t' : Finset J) (ht : ∀ f : J → ℝ, ∏ j ∈ t, f j = ∏ j ∈ t', f j) :=
    (hνT t').trans (Eq.trans (by simp only [← ht]) (sk_flagged_T_moment_eq_fresh N q hb
      (fun j : s => a j.val) (fun j => b j.val) (fun j => L j.val) (fun j => S j.val) t))
  have hcard := card_univ_filter_coe s fun u =>
    L u = true ∧ S u = true ∧ a u = a p ∧ b u = b p
  rw [havg univ s (prod_coe_sort s), havg _ _ (prod_univ_erase_erase_coe s p' u'), ← hcard,
    ← Fintype.card_coe s]
  exact h1

end SpinGlasses
