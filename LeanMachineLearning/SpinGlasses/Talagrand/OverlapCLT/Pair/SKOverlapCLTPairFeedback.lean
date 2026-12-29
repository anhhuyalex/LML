/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.SpinGlasses.Talagrand.SKModel.Notation
import LeanMachineLearning.SpinGlasses.Talagrand.OverlapCLT.HigherOrderCavity.SKCavityHigherOrderCorollary
import LeanMachineLearning.SpinGlasses.Talagrand.OverlapCLT.Contractions.SKOverlapCLTTermI
public import LeanMachineLearning.SpinGlasses.Talagrand.OverlapCLT.ReplicaSymmetricParameters
import LeanMachineLearning.SpinGlasses.Talagrand.OverlapCLT.Contractions.SKOverlapCLTFreshContractions

/-!
# The leading pair-factor feedback before Talagrand's Eq. (1.313)

The leading factor is a rectangular combination of last spins on four different replicas, so the
feedback is Eq. (1.301) of Corollary 1.10.3 for the product of the remaining factors.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset
open scoped BigOperators Real Matrix

namespace SpinGlasses

/-- **The leading rectangular term immediately before Eq. (1.313).** All factors are
explicit fresh-overlap kernels. The constant precedes the model parameters and site count
on `Θ`; the original factor labels are fixed. -/
theorem sk_cavity_fresh_pair_feedback_uniform
    {Θ : Set (ℝ × ℝ × ℝ)} (hΘ : IsUniformlyReplicaSymmetric Θ)
    {R J : Type*} [Fintype R] [LinearOrder R] [Fintype J] [DecidableEq J]
    (L S : J → Bool) (p : J) (hLp : L p = true) (hSp : S p = true)
    (a b : J → R) (hord : ∀ j, L j = true → S j = true → a j < b j) :
    ∃ C : ℝ, 0 < C ∧ ∀ (β h q qh : ℝ), (β, h, q) ∈ Θ →
      ∫ t : ℝ, Real.tanh (β * t * Real.sqrt q + h) ^ 4 ∂gaussianReal 0 1 = qh → ∀ N : ℕ,
      ∀ V : J → ((R ⊕ (J ⊕ J)) → Fin N → ℤˣ) → ℝ, V = skReplicaOverlapStat% N N q L S a b →
      ∀ e : J → (R ⊕ (J ⊕ J) → ℤˣ) → ℝ,
      (∀ j ε, e j ε = (if L j then (ε (.inl (a j)) : ℝ) - (ε (.inr (.inl j)) : ℝ)
          else (ε (.inr (.inl j)) : ℝ)) *
        (if S j then (ε (.inl (b j)) : ℝ) - (ε (.inr (.inr j)) : ℝ)
          else (ε (.inr (.inr j)) : ℝ))) →
      ∀ ν : (((R ⊕ (J ⊕ J)) → Fin (N + 1) → ℤˣ) → ℝ) → ℝ, (∀ f, ν f = ∫ g, ∫ σ, f σ
        ∂(Measure.pi fun _ : R ⊕ (J ⊕ J) => Measure.count.tilted ((skEnergy% N β h) g))
        ∂(Measure.pi fun _ : FinPairs (N + 1) => gaussianReal 0 1)) →
    |ν (fun σ => (∏ j ∈ univ.erase p, V j (fun r v => σ r v.castSucc)) *
        e p (fun r => σ r (Fin.last N))) -
      β ^ 2 * (1 - 2 * q + qh) * ν (fun σ => ∏ j, V j (fun r v => σ r v.castSucc))| ≤
      C / ((N : ℝ) + 1) ^ (((Fintype.card J + 1 : ℕ) : ℝ) / 2) := by
  obtain ⟨C, hC0, hC⟩ := sk_cavity_rect_lincomb_expansion_uniform hΘ
    (i₁ := (.inl (a p) : R ⊕ (J ⊕ J))) (i₂ := .inr (.inl p)) (j₁ := .inl (b p))
    (j₂ := .inr (.inr p)) (by simpa using (hord p hLp hSp).ne) (by simp) (by simp) (by simp)
    fun (k : ↥(univ.erase p)) (i : Bool × Bool) =>
      (if L k then if i.1 then 1 else -1 else if i.1 then 1 else 0) *
        (if S k then if i.2 then 1 else -1 else if i.2 then 1 else 0)
  refine ⟨C, hC0, fun β h q qh hx hqh N V hV e he ν hν => ?_⟩
  have hprod (ρ : R ⊕ (J ⊕ J) → Fin N → ℤˣ) :
      ∏ j, V j ρ = (∏ j ∈ univ.erase p, V j ρ) * V p ρ :=
    (mul_prod_erase univ (fun j => V j ρ) (mem_univ p)).symm.trans (mul_comm _ _)
  have ht := hC β h q qh hx hqh N _ _ (fun k i => flagged_pair_ne (a k) (b k) k.val (L k) (S k)
    (fun hL hS => (hord k hL hS).ne) i) (fun ρ => ∏ j ∈ univ.erase p, V j ρ)
    (hV ▸ prod_fresh_overlap_eq_prod_sum L S a b (univ.erase p) N q) ν hν
  rw [show Fintype.card J + 1 = Fintype.card ↥(univ.erase p) + 2 by
    rw [Fintype.card_coe, ← card_univ, ← card_erase_add_one (mem_univ p)]]
  simp only [hprod, he, hLp, hSp, ite_true]
  simpa only [hV, hLp, hSp, ite_true, Bool.true_or, sub_zero] using ht

end SpinGlasses
