/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Talagrand.SKModel.Notation
public import LeanMachineLearning.SpinGlasses.Talagrand.OverlapCLT.Contractions.SKOverlapCLTFreshContractions
public import LeanMachineLearning.SpinGlasses.Talagrand.OverlapCLT.HigherOrderCavity.SKCavityHigherOrderCorollary

/-!
# The single-factor feedback (1.317)-(1.318) for fresh factors

Apply Corollary 1.10.3, Eq. (1.302), to a leading single factor on the fresh-replica space
`R ⊕ (J ⊕ J)`. The product of the remaining fresh factors does not depend on the last fresh
replica of the leading factor, which is the independence hypothesis of (1.302).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset
open scoped BigOperators Real Matrix

namespace SpinGlasses

/-- **Eq. (1.317)-(1.318) for the actual fresh single factor.** The leading single factor times
the product of the remaining truncated fresh factors equals `β² (1-4q+3q̂)` times the average of
the product of all truncated factors, plus the term II over the other replicas, up to
`C/(N+1)^((card J + 1)/2)`. The constant precedes the temperature, field and site count. -/
theorem sk_cavity_fresh_single_feedback_uniform
    {Θ : Set (ℝ × ℝ × ℝ)} (hΘ : IsUniformlyReplicaSymmetric Θ)
    {R J : Type*} [Fintype R] [DecidableEq R] [Fintype J] [DecidableEq J]
    (L S : J → Bool) (p : J) (hLp : L p = true) (hSp : S p = false)
    (a b : J → R) (hab : ∀ j, L j = true → S j = true → a j ≠ b j) :
    ∃ C : ℝ, 0 < C ∧ ∀ (β h q : ℝ),
      (β, h, q) ∈ Θ → ∀ N : ℕ,
    let Esk : (FinPairs (N + 1) → ℝ) → (Fin (N + 1) → ℤˣ) → ℝ := (skEnergy% N β h)
    let V : J → ((R ⊕ (J ⊕ J)) → Fin N → ℤˣ) → ℝ := skReplicaOverlapStat% N N q L S a b
    let ep : J → (R ⊕ (J ⊕ J) → ℤˣ) → ℝ := fun j ε =>
      (if L j then (ε (.inl (a j)) : ℝ) - (ε (.inr (.inl j)) : ℝ)
        else (ε (.inr (.inl j)) : ℝ)) *
      (if S j then (ε (.inl (b j)) : ℝ) - (ε (.inr (.inr j)) : ℝ)
        else (ε (.inr (.inr j)) : ℝ))
    let ν : (((R ⊕ (J ⊕ J)) → Fin (N + 1) → ℤˣ) → ℝ) → ℝ := fun f =>
      ∫ g, ∫ σ, f σ
        ∂(Measure.pi fun _ : R ⊕ (J ⊕ J) => Measure.count.tilted (Esk g))
        ∂(Measure.pi fun _ : FinPairs (N + 1) => gaussianReal 0 1)
    let ν₂ : ((Option (Option (R ⊕ (J ⊕ J))) → Fin (N + 1) → ℤˣ) → ℝ) → ℝ := fun f =>
      ∫ g, ∫ σ, f σ
        ∂(Measure.pi fun _ : Option (Option (R ⊕ (J ⊕ J))) => Measure.count.tilted (Esk g))
        ∂(Measure.pi fun _ : FinPairs (N + 1) => gaussianReal 0 1)
    let qh : ℝ := ∫ t : ℝ, Real.tanh (β * t * Real.sqrt q + h) ^ 4 ∂gaussianReal 0 1
    let Jf : Option (Option (R ⊕ (J ⊕ J))) → Option (Option (R ⊕ (J ⊕ J))) → ℝ := fun x y =>
      ν₂ (fun σ => (∏ j ∈ Finset.univ.erase p, V j (fun r v => σ (some (some r)) v.castSucc)) *
        ((N + 1 : ℝ)⁻¹ * ((fun v : Fin N => (σ x v.castSucc : ℝ)) ⬝ᵥ
          fun v : Fin N => (σ y v.castSucc : ℝ)) - q))
    |ν (fun σ => (∏ j ∈ Finset.univ.erase p, V j (fun r v => σ r v.castSucc)) *
        ep p (fun r => σ r (Fin.last N))) -
      (β ^ 2 * (1 - 4 * q + 3 * qh) *
        ν (fun σ => ∏ j, V j (fun r v => σ r v.castSucc)) +
      β ^ 2 * (q - qh) *
        ∑ l ∈ Finset.univ.filter (fun l : R ⊕ (J ⊕ J) =>
            l ≠ .inl (a p) ∧ l ≠ .inr (.inl p) ∧ l ≠ .inr (.inr p)),
          (Jf (some (some (.inl (a p)))) (some (some l)) -
            Jf (some (some (.inr (.inl p)))) (some (some l)) -
            (Jf (some (some (.inl (a p)))) (some none) -
              Jf (some (some (.inr (.inl p)))) (some none))))| ≤
      C / ((N : ℝ) + 1) ^ (((Fintype.card J + 1 : ℕ) : ℝ) / 2) := by
  obtain ⟨C, hC0, hC⟩ := sk_cavity_sub_third_lincomb_expansion_uniform hΘ
    (i₁ := (.inl (a p) : R ⊕ (J ⊕ J))) (i₂ := .inr (.inl p)) (r := .inr (.inr p)) (by simp)
    (by simp) (by simp) fun (k : ↥(univ.erase p)) (i : Bool × Bool) =>
      (if L k then if i.1 then 1 else -1 else if i.1 then 1 else 0) *
        (if S k then if i.2 then 1 else -1 else if i.2 then 1 else 0)
  refine ⟨C, hC0, fun β h q hx N => ?_⟩
  intro Esk V ep ν ν₂ qh Jf
  have hprod (ρ : R ⊕ (J ⊕ J) → Fin N → ℤˣ) :
      ∏ j, V j ρ = (∏ j ∈ univ.erase p, V j ρ) * V p ρ :=
    (mul_prod_erase univ (fun j => V j ρ) (mem_univ p)).symm.trans (mul_comm _ _)
  have hind (ρ : R ⊕ (J ⊕ J) → Fin N → ℤˣ) (z : Fin N → ℤˣ) :
      ∏ j ∈ univ.erase p, V j (Function.update ρ (.inr (.inr p)) z) =
        ∏ j ∈ univ.erase p, V j ρ := by
    refine prod_congr rfl fun j hj => ?_
    have hj' : j ≠ p := ne_of_mem_erase hj
    simp [V, Function.update_apply, hj']
  have ht := hC β h q hx N _ _ (fun k i => flagged_pair_ne (a k) (b k) k.val (L k) (S k) (hab k) i)
    (fun ρ => ∏ j ∈ univ.erase p, V j ρ)
    (prod_fresh_overlap_eq_prod_sum L S a b (univ.erase p) N q) hind
  rw [show Fintype.card J + 1 = Fintype.card ↥(univ.erase p) + 2 by
    rw [Fintype.card_coe, ← card_univ, ← card_erase_add_one (mem_univ p)]]
  simp only [hprod]
  simp only [ep, V, hLp, hSp, ite_true, Bool.true_or, sub_zero, Bool.false_eq_true, ite_false]
  exact ht

end SpinGlasses
