/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.SpinGlasses.Talagrand.SKModel.Notation
import LeanMachineLearning.SpinGlasses.Talagrand.OverlapCLT.Single.SKOverlapCLTSingleFeedback
import LeanMachineLearning.SpinGlasses.Talagrand.OverlapCLT.Contractions.SKOverlapCLTTermI
import LeanMachineLearning.SpinGlasses.Talagrand.OverlapCLT.Contractions.SKOverlapCLTRecurrence
public import LeanMachineLearning.SpinGlasses.Talagrand.OverlapCLT.ReplicaSymmetricParameters
import LeanMachineLearning.SpinGlasses.Talagrand.SKModel.FixedPoint

/-!
# The single-factor recurrence with the term II, Eqs. (1.316)-(1.320)

Combine the last-site expansion, the single-factor feedback (1.317), the multiplicity count
(1.316) and the truncated-to-full comparison. The term II (1.318) is kept explicit; its
evaluation (1.319) is the content of the next step.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset
open scoped BigOperators Real Matrix

namespace SpinGlasses

/-- **Eq. (1.320) before the evaluation of the term II.** The selected factor `p` is a single
factor; the multiplicity counts the other singles with the same label. The identity holds up to
`C/(N+1)^((card J + 1)/2)`, with `C` chosen before the model parameters and the site count. -/
theorem sk_cavity_fresh_single_recurrence_uniform
    {Θ : Set (ℝ × ℝ × ℝ)} (hΘ : IsUniformlyReplicaSymmetric Θ)
    {R J : Type*} [Fintype R] [DecidableEq R] [Fintype J] [DecidableEq J]
    (L S : J → Bool) (hLS : ∀ j, S j = true → L j = true) (p : J) (hLp : L p = true)
    (hSp : S p = false) (a b : J → R) (hab : ∀ j, L j = true → S j = true → a j ≠ b j)
    (u₀ : J)
    (href : ((Finset.univ.filter fun u =>
        L u = true ∧ S u = false ∧ a u = a p).erase p).Nonempty →
      u₀ ∈ (Finset.univ.filter fun u =>
        L u = true ∧ S u = false ∧ a u = a p).erase p) :
    ∃ C : ℝ, 0 < C ∧ ∀ (β h q qh : ℝ), (β, h, q) ∈ Θ →
      ∫ t : ℝ, Real.tanh (β * t * Real.sqrt q + h) ^ 4 ∂gaussianReal 0 1 = qh → ∀ N : ℕ,
      ∀ U : J → ((R ⊕ (J ⊕ J)) → Fin (N + 1) → ℤˣ) → ℝ,
        U = skReplicaOverlapStat% (N + 1) N q L S a b →
      ∀ V : J → ((R ⊕ (J ⊕ J)) → Fin N → ℤˣ) → ℝ, V = skReplicaOverlapStat% N N q L S a b →
      ∀ ν : (((R ⊕ (J ⊕ J)) → Fin (N + 1) → ℤˣ) → ℝ) → ℝ, (∀ f, ν f = ∫ g, ∫ σ, f σ
        ∂(Measure.pi fun _ : R ⊕ (J ⊕ J) => Measure.count.tilted ((skEnergy% N β h) g))
        ∂(Measure.pi fun _ : FinPairs (N + 1) => gaussianReal 0 1)) →
      ∀ I : Option (Option (R ⊕ (J ⊕ J))) → Option (Option (R ⊕ (J ⊕ J))) → ℝ,
      (∀ x y, I x y = ∫ g, ∫ σ : Option (Option (R ⊕ (J ⊕ J))) → Fin (N + 1) → ℤˣ,
        (∏ j ∈ univ.erase p, V j fun r v => σ (some (some r)) v.castSucc) *
          ((N + 1 : ℝ)⁻¹ * ((fun v : Fin N => (σ x v.castSucc : ℝ)) ⬝ᵥ
            fun v : Fin N => (σ y v.castSucc : ℝ)) - q)
        ∂(Measure.pi fun _ : Option (Option (R ⊕ (J ⊕ J))) =>
          Measure.count.tilted ((skEnergy% N β h) g))
        ∂(Measure.pi fun _ : FinPairs (N + 1) => gaussianReal 0 1)) →
    |(1 - β ^ 2 * (1 - 4 * q + 3 * qh)) * ν (fun σ => ∏ j, U j σ) -
      ((q - qh) / (N + 1 : ℝ)) *
        (((univ.filter fun u => L u = true ∧ S u = false ∧ a u = a p).card - 1 : ℕ) : ℝ) *
        ν (fun σ => ∏ j ∈ (Finset.univ.erase p).erase u₀, U j σ) -
      β ^ 2 * (q - qh) *
        ∑ l ∈ univ.filter (fun l : R ⊕ (J ⊕ J) =>
            l ≠ .inl (a p) ∧ l ≠ .inr (.inl p) ∧ l ≠ .inr (.inr p)),
          (I (some (some (.inl (a p)))) (some (some l)) -
            I (some (some (.inr (.inl p)))) (some (some l)) -
            (I (some (some (.inl (a p)))) (some none) -
              I (some (some (.inr (.inl p)))) (some none)))| ≤
      C / ((N : ℝ) + 1) ^ (((Fintype.card J + 1 : ℕ) : ℝ) / 2) := by
  obtain ⟨C₁, hC₁, hfeed⟩ := sk_cavity_fresh_single_feedback_uniform hΘ L S p hLp hSp a b hab
  obtain ⟨C₂, hC₂, hterm⟩ := sk_cavity_term_I_multiplicity hΘ (R := R) L S p hLp
    fun _ => hLS
  have hpcls : p ∈ Finset.univ.filter fun u => L u = true ∧ S u = false ∧ a u = a p :=
    Finset.mem_filter.2 ⟨Finset.mem_univ p, hLp, hSp, rfl⟩
  obtain ⟨C, hC, hrec⟩ := sk_cavity_fresh_recurrence_of_leading_of_term_I hΘ L S p
    (by rw [hLp, Bool.true_or]) a b hab u₀
    ((Finset.univ.filter fun u => L u = true ∧ S u = false ∧ a u = a p).card - 1)
    fun hm => Finset.ne_of_mem_erase (href (Finset.card_pos.1
      (by rw [Finset.card_erase_of_mem hpcls]; exact Nat.pos_of_ne_zero hm)))
  refine ⟨C + C₁ + C₂, by positivity, ?_⟩
  intro β h q qh hx hqh N U hU V hV ν hν I hI
  have hfix := hΘ.fixedPoint hx
  exact hrec β h q hx N U hU V hV _ (fun _ _ => rfl) ν hν
    (hqh ▸ abs_one_sub_four_mul_add_three_mul_le hfix)
    (hqh ▸ abs_sub_integral_tanh_fourth_le_one_of_fixedPoint hfix)
    (hfeed β h q qh hx hqh N V hV _ (fun _ _ => rfl) ν hν I hI)
    (hterm β h q qh hx hqh N a b hab (by simp [hSp]) V _ ν hV (fun _ _ => rfl)
      hν (by simp [hSp]) (by simp [hSp]) href)

end SpinGlasses
