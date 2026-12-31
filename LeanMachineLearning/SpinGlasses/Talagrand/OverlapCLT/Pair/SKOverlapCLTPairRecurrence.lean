/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.SpinGlasses.Talagrand.SKModel.Notation
import LeanMachineLearning.SpinGlasses.Talagrand.OverlapCLT.Pair.SKOverlapCLTPairFeedback
import LeanMachineLearning.SpinGlasses.Talagrand.OverlapCLT.Contractions.SKOverlapCLTTermI
import LeanMachineLearning.SpinGlasses.Talagrand.OverlapCLT.Contractions.SKOverlapCLTRecurrence
public import LeanMachineLearning.SpinGlasses.Talagrand.OverlapCLT.ReplicaSymmetricParameters
import LeanMachineLearning.SpinGlasses.Talagrand.SKModel.FixedPoint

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
factor data are fixed, while the constant precedes the parameters of `Θ` and
precedes the site count. -/
theorem sk_cavity_fresh_pair_recurrence_uniform
    {Θ : Set (ℝ × ℝ × ℝ)} (hΘ : IsUniformlyReplicaSymmetric Θ)
    {R J : Type*} [Fintype R] [LinearOrder R] [Fintype J] [DecidableEq J]
    (L S : J → Bool) (p : J) (hLp : L p = true) (hSp : S p = true)
    (a b : J → R) (hord : ∀ j, L j = true → S j = true → a j < b j)
    (u₀ : J)
    (href : ((Finset.univ.filter fun u =>
        L u = true ∧ S u = true ∧ a u = a p ∧ b u = b p).erase p).Nonempty →
      u₀ ∈ (Finset.univ.filter fun u =>
        L u = true ∧ S u = true ∧ a u = a p ∧ b u = b p).erase p) :
    ∃ C : ℝ, 0 < C ∧ ∀ (β h q : ℝ), (β, h, q) ∈ Θ → ∀ N : ℕ,
      ∀ U : J → ((R ⊕ (J ⊕ J)) → Fin (N + 1) → ℤˣ) → ℝ,
        U = skReplicaOverlapStat% (N + 1) N q L S a b →
      ∀ ν : (((R ⊕ (J ⊕ J)) → Fin (N + 1) → ℤˣ) → ℝ) → ℝ, (∀ f, ν f = ∫ g, ∫ σ, f σ
        ∂(Measure.pi fun _ : R ⊕ (J ⊕ J) => Measure.count.tilted ((skEnergy% N β h) g))
        ∂(Measure.pi fun _ : FinPairs (N + 1) => gaussianReal 0 1)) →
      ∀ α : ℝ,
        α = (∫ t : ℝ, Real.tanh (β * t * Real.sqrt q + h) ^ 4 ∂gaussianReal 0 1) - 2 * q + 1 →
    |(1 - β ^ 2 * α) * ν (fun σ => ∏ j, U j σ) -
      (α / (N + 1 : ℝ)) * (((univ.filter fun u =>
        L u = true ∧ S u = true ∧ a u = a p ∧ b u = b p).card - 1 : ℕ) : ℝ) *
        ν (fun σ => ∏ j ∈ (Finset.univ.erase p).erase u₀, U j σ)| ≤
      C / ((N : ℝ) + 1) ^ (((Fintype.card J + 1 : ℕ) : ℝ) / 2) := by
  obtain ⟨C₁, hC₁, hfeed⟩ := sk_cavity_fresh_pair_feedback_uniform hΘ L S p hLp hSp a b hord
  obtain ⟨C₂, hC₂, hterm⟩ := sk_cavity_term_I_multiplicity hΘ (R := R) L S p hLp
    (by simp [hSp])
  have hpcls : p ∈ Finset.univ.filter fun u =>
      L u = true ∧ S u = true ∧ a u = a p ∧ b u = b p :=
    Finset.mem_filter.2 ⟨Finset.mem_univ p, hLp, hSp, rfl, rfl⟩
  obtain ⟨C, hC, hrec⟩ := sk_cavity_fresh_recurrence_of_leading_of_term_I hΘ L S p
    (by rw [hLp, Bool.true_or]) a b (fun j hL hS => (hord j hL hS).ne) u₀
    ((Finset.univ.filter fun u => L u = true ∧ S u = true ∧ a u = a p ∧ b u = b p).card - 1)
    fun hm => Finset.ne_of_mem_erase (href (Finset.card_pos.1
      (by rw [Finset.card_erase_of_mem hpcls]; exact Nat.pos_of_ne_zero hm)))
  refine ⟨C + C₁ + C₂, by positivity, ?_⟩
  intro β h q hx N U hU ν hν α hα1
  have hfix := hΘ.fixedPoint hx
  have hα2 : 1 - 2 * q + ∫ t : ℝ, Real.tanh (β * t * Real.sqrt q + h) ^ 4 ∂gaussianReal 0 1 =
      α := by
    rw [hα1]
    ring
  have hα : |α| ≤ 1 := by
    rw [hα1]
    have hh := tanh_fourth_sub_two_mul_add_one_mem_Icc_of_fixedPoint hfix
    exact abs_le.mpr ⟨by linarith only [hh.1], hh.2⟩
  have h := hrec β h q hx N U hU _ rfl _ (fun _ _ => rfl) ν hν (X := 0) (hα.trans (by norm_num)) hα
    (by
      rw [add_zero, ← hα2]
      exact hfeed β h q _ hx rfl N _ rfl _ (fun _ _ => rfl) ν hν)
    (hterm β h q _ hx rfl N a b (fun j hL hS => (hord j hL hS).ne) (fun _ u hL hS hab =>
      lt_asymm (hord p hLp hSp) (by rw [hab.1, hab.2]; exact hord u hL hS))
      _ _ ν rfl (fun _ _ => rfl) hν
      (by simp only [hSp, ite_true, hα1]) (by simp [hSp]) href)
  rwa [sub_zero] at h

end SpinGlasses
