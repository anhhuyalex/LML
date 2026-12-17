/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Talagrand.SKModel.Notation
public import LeanMachineLearning.SpinGlasses.Talagrand.OverlapCLT.Pair.SKOverlapCLTPairFeedback
public import LeanMachineLearning.SpinGlasses.Talagrand.OverlapCLT.Contractions.SKOverlapCLTTermIMultiplicity
public import LeanMachineLearning.SpinGlasses.Talagrand.OverlapCLT.Contractions.SKOverlapCLTRecurrence

/-!
# The pair-factor recurrence of Talagrand, Eq. (1.313)

The leading rectangular feedback and the multiplicity calculation evaluate the two terms of
`sk_cavity_fresh_recurrence_of_leading_of_term_I` when the selected factor is a pair.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset
open scoped BigOperators Real Matrix

namespace SpinGlasses

/-- **Eq. (1.313), for the actual enumerated fresh-factor products.** The selected factor
is a pair factor; the multiplicity counts its other ordered-pair matches. The finite
factor data are fixed, while the constant precedes the model parameters throughout the
high-temperature range and precedes the site count. -/
theorem sk_cavity_fresh_pair_recurrence_uniform (β₀ : ℝ) (hβ₀ : 4 * β₀ ^ 2 < 1)
    {R J : Type*} [Fintype R] [LinearOrder R] [Fintype J] [DecidableEq J]
    (L S : J → Bool) (p : J) (hLp : L p = true) (hSp : S p = true)
    (a b : J → R) (hord : ∀ j, L j = true → S j = true → a j < b j)
    (u₀ : J)
    (href : ((Finset.univ.filter fun u =>
        L u = true ∧ S u = true ∧ a u = a p ∧ b u = b p).erase p).Nonempty →
      u₀ ∈ (Finset.univ.filter fun u =>
        L u = true ∧ S u = true ∧ a u = a p ∧ b u = b p).erase p) :
    ∃ C : ℝ, 0 < C ∧ ∀ (β h q : ℝ),
      (∫ t : ℝ, Real.tanh (β * Real.sqrt q * t + h) ^ 2 ∂gaussianReal 0 1 = q) →
      β ^ 2 ≤ β₀ ^ 2 → ∀ N : ℕ,
    let Esk : (FinPairs (N + 1) → ℝ) → (Fin (N + 1) → ℤˣ) → ℝ := (skEnergy% N β h)
    let U : J → ((R ⊕ (J ⊕ J)) → Fin (N + 1) → ℤˣ) → ℝ := skReplicaOverlapStat% (N + 1) N q L S a b
    let ν : (((R ⊕ (J ⊕ J)) → Fin (N + 1) → ℤˣ) → ℝ) → ℝ := fun f =>
      ∫ g, ∫ σ, f σ
        ∂(Measure.pi fun _ : R ⊕ (J ⊕ J) => Measure.count.tilted (Esk g))
        ∂(Measure.pi fun _ : FinPairs (N + 1) => gaussianReal 0 1)
    let α : ℝ := (∫ t : ℝ, Real.tanh (β * t * Real.sqrt q + h) ^ 4
      ∂gaussianReal 0 1) - 2 * q + 1
    let cls : Finset J := Finset.univ.filter fun u =>
      L u = true ∧ S u = true ∧ a u = a p ∧ b u = b p
    |(1 - β ^ 2 * α) * ν (fun σ => ∏ j, U j σ) -
      (α / (N + 1 : ℝ)) * ((cls.card - 1 : ℕ) : ℝ) *
        ν (fun σ => ∏ j ∈ (Finset.univ.erase p).erase u₀, U j σ)| ≤
      C / ((N : ℝ) + 1) ^ (((Fintype.card J + 1 : ℕ) : ℝ) / 2) := by
  obtain ⟨C₁, hC₁, hfeed⟩ := sk_cavity_fresh_pair_feedback_uniform β₀ hβ₀ L S p hLp hSp a b hord
  obtain ⟨C₂, hC₂, hterm⟩ := sk_cavity_term_I_multiplicity β₀ hβ₀ (R := R) L S p hLp hSp
  have hpcls : p ∈ Finset.univ.filter fun u =>
      L u = true ∧ S u = true ∧ a u = a p ∧ b u = b p :=
    Finset.mem_filter.2 ⟨Finset.mem_univ p, hLp, hSp, rfl, rfl⟩
  obtain ⟨C, hC, hrec⟩ := sk_cavity_fresh_recurrence_of_leading_of_term_I β₀ hβ₀ L S p
    (by rw [hLp, Bool.true_or]) a b (fun j hL hS => (hord j hL hS).ne) u₀
    ((Finset.univ.filter fun u => L u = true ∧ S u = true ∧ a u = a p ∧ b u = b p).card - 1)
    fun hm => Finset.ne_of_mem_erase (href (Finset.card_pos.1
      (by rw [Finset.card_erase_of_mem hpcls]; exact Nat.pos_of_ne_zero hm)))
  refine ⟨C + C₁ + C₂, by positivity, ?_⟩
  intro β h q hfix hb N Esk U ν α cls
  have hα : |α| ≤ 1 := by
    have hh := tanh_fourth_sub_two_mul_add_one_mem_Icc_of_fixedPoint hfix
    exact abs_le.mpr ⟨by linarith only [hh.1], hh.2⟩
  have h := hrec β h q hfix hb N (X := 0) (hα.trans (by norm_num)) hα
    (by rw [add_zero]; exact hfeed β h q hfix hb N) (hterm β h q hfix hb N a b hord u₀ href)
  rwa [sub_zero] at h

/-- **Eq. (1.313) with fixed model parameters.** This specializes the uniform
recurrence and keeps the error constant before the site count. -/
theorem sk_cavity_fresh_pair_recurrence (β h q : ℝ) (hβ : 4 * β ^ 2 < 1)
    (hfix : ∫ t : ℝ, Real.tanh (β * Real.sqrt q * t + h) ^ 2 ∂gaussianReal 0 1 = q)
    {R J : Type*} [Fintype R] [LinearOrder R] [Fintype J] [DecidableEq J]
    (L S : J → Bool) (p : J) (hLp : L p = true) (hSp : S p = true)
    (a b : J → R) (hord : ∀ j, L j = true → S j = true → a j < b j)
    (u₀ : J)
    (href : ((Finset.univ.filter fun u =>
        L u = true ∧ S u = true ∧ a u = a p ∧ b u = b p).erase p).Nonempty →
      u₀ ∈ (Finset.univ.filter fun u =>
        L u = true ∧ S u = true ∧ a u = a p ∧ b u = b p).erase p) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ,
    let Esk : (FinPairs (N + 1) → ℝ) → (Fin (N + 1) → ℤˣ) → ℝ := (skEnergy% N β h)
    let U : J → ((R ⊕ (J ⊕ J)) → Fin (N + 1) → ℤˣ) → ℝ := skReplicaOverlapStat% (N + 1) N q L S a b
    let ν : (((R ⊕ (J ⊕ J)) → Fin (N + 1) → ℤˣ) → ℝ) → ℝ := fun f =>
      ∫ g, ∫ σ, f σ
        ∂(Measure.pi fun _ : R ⊕ (J ⊕ J) => Measure.count.tilted (Esk g))
        ∂(Measure.pi fun _ : FinPairs (N + 1) => gaussianReal 0 1)
    let α : ℝ := (∫ t : ℝ, Real.tanh (β * t * Real.sqrt q + h) ^ 4
      ∂gaussianReal 0 1) - 2 * q + 1
    let cls : Finset J := Finset.univ.filter fun u =>
      L u = true ∧ S u = true ∧ a u = a p ∧ b u = b p
    |(1 - β ^ 2 * α) * ν (fun σ => ∏ j, U j σ) -
      (α / (N + 1 : ℝ)) * ((cls.card - 1 : ℕ) : ℝ) *
        ν (fun σ => ∏ j ∈ (Finset.univ.erase p).erase u₀, U j σ)| ≤
      C / ((N : ℝ) + 1) ^ (((Fintype.card J + 1 : ℕ) : ℝ) / 2) := by
  obtain ⟨C, hC0, hC⟩ :=
    sk_cavity_fresh_pair_recurrence_uniform β hβ L S p hLp hSp a b hord u₀ href
  exact ⟨C, hC0, hC β h q hfix le_rfl⟩

end SpinGlasses
