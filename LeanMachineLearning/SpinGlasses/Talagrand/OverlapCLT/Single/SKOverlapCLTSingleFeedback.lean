/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Talagrand.SKModel.Notation
public import LeanMachineLearning.SpinGlasses.Talagrand.OverlapCLT.Pair.SKOverlapCLTPairFeedback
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
its truncated overlap increment, plus the term II over the other replicas, up to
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
        (Jf (some (some (.inl (a p)))) (some (some (.inr (.inr p)))) -
          Jf (some (some (.inr (.inl p)))) (some (some (.inr (.inr p))))) +
      β ^ 2 * (q - qh) *
        ∑ l ∈ Finset.univ.filter (fun l : R ⊕ (J ⊕ J) =>
            l ≠ .inl (a p) ∧ l ≠ .inr (.inl p) ∧ l ≠ .inr (.inr p)),
          (Jf (some (some (.inl (a p)))) (some (some l)) -
            Jf (some (some (.inr (.inl p)))) (some (some l)) -
            (Jf (some (some (.inl (a p)))) (some none) -
              Jf (some (some (.inr (.inl p)))) (some none))))| ≤
      C / ((N : ℝ) + 1) ^ (((Fintype.card J + 1 : ℕ) : ℝ) / 2) := by
  let Q := R ⊕ (J ⊕ J)
  let e : Q ≃ Fin (Fintype.card Q) := Fintype.equivFin Q
  let ee : Option (Option Q) ≃ Option (Option (Fin (Fintype.card Q))) :=
    e.optionCongr.optionCongr
  obtain ⟨A, B, c, hAB, hABp, hF⟩ := exists_fin_prod_sum_eq_prod_erase_fresh_overlap L S p a b hab
  have h12 : e (.inl (a p)) ≠ e (.inr (.inl p)) := e.injective.ne (by simp)
  have h1r : e (.inl (a p)) ≠ e (.inr (.inr p)) := e.injective.ne (by simp)
  have h2r : e (.inr (.inl p)) ≠ e (.inr (.inr p)) :=
    e.injective.ne (by intro h; cases h)
  obtain ⟨C, hC0, hC⟩ := sk_cavity_sub_third_lincomb_expansion_uniform hΘ
    (Fintype.card Q) (Finset.univ.erase p).card h12 h1r h2r c
  refine ⟨C, hC0, ?_⟩
  intro β h q hx N Esk V ep ν ν₂ qh Jf
  have hqhat : ∫ t : ℝ, Real.tanh (β * Real.sqrt q * t + h) ^ 4 ∂gaussianReal 0 1 = qh :=
    (integral_tanh_pow_mul_z_sqrt_eq β q h 4).symm
  have ht := hC β h q qh hx hqhat N (fun j i => e (A j i)) (fun j i => e (B j i))
    (fun j i => e.injective.ne (hAB j i)) fun ρ z => Finset.prod_congr rfl fun j _ =>
      Finset.sum_congr rfl fun i _ => by
        simp only [Function.update_of_ne (e.injective.ne (hABp j i).1),
          Function.update_of_ne (e.injective.ne (hABp j i).2)]
  dsimp only [] at ht
  have hFfull (σ : Fin (Fintype.card Q) → Fin (N + 1) → ℤˣ) :=
    hF N q fun r v => σ (e r) v.castSucc
  have hFfull₂ (σ : Option (Option (Fin (Fintype.card Q))) → Fin (N + 1) → ℤˣ) :=
    hF N q fun r v => σ (some (some (e r))) v.castSucc
  simp_rw [hFfull, hFfull₂] at ht
  have havg (H : (Q → Fin (N + 1) → ℤˣ) → ℝ) : ν H =
      ∫ g, ∫ σ : Fin (Fintype.card Q) → Fin (N + 1) → ℤˣ,
        H (fun r => σ (e r))
        ∂(Measure.pi fun _ : Fin (Fintype.card Q) => Measure.count.tilted (Esk g))
        ∂(Measure.pi fun _ : FinPairs (N + 1) => gaussianReal 0 1) := by
    dsimp only [ν]
    apply integral_congr_ae (ae_of_all _ fun g => ?_)
    exact integral_pi_comp_equiv (μ := Measure.count.tilted (Esk g)) e H
  have hJ (x y : Option (Option Q)) : Jf x y =
      ∫ g, ∫ σ : Option (Option (Fin (Fintype.card Q))) → Fin (N + 1) → ℤˣ,
        (∏ j ∈ Finset.univ.erase p, V j fun r v => σ (some (some (e r))) v.castSucc) *
          ((N + 1 : ℝ)⁻¹ * ((fun v : Fin N => (σ (ee x) v.castSucc : ℝ)) ⬝ᵥ
            fun v : Fin N => (σ (ee y) v.castSucc : ℝ)) - q)
        ∂(Measure.pi fun _ : Option (Option (Fin (Fintype.card Q))) =>
          Measure.count.tilted (Esk g))
        ∂(Measure.pi fun _ : FinPairs (N + 1) => gaussianReal 0 1) :=
    integral_congr_ae (ae_of_all _ fun g =>
      integral_pi_comp_equiv (μ := Measure.count.tilted (Esk g)) ee _)
  have hdegree : (Finset.univ.erase p).card + 2 = Fintype.card J + 1 := by
    have hpos : 0 < Fintype.card J := Fintype.card_pos_iff.mpr ⟨p⟩
    rw [Finset.card_erase_of_mem (Finset.mem_univ p), Finset.card_univ]
    omega
  rw [hdegree] at ht
  rw [havg]
  simp only [ep, hLp, hSp, ite_true, Bool.false_eq_true, ite_false]
  convert ht using 3
  simp only [hJ]
  congr 2
  rw [Finset.sum_filter, Finset.sum_filter, ← e.sum_comp]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [ne_eq, e.apply_eq_iff_eq]
  rfl

end SpinGlasses
