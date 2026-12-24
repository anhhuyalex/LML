/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Talagrand.SKModel.Notation
public import LeanMachineLearning.SpinGlasses.Talagrand.OverlapCLT.Global.SKOverlapCLTGlobalFeedback
public import LeanMachineLearning.SpinGlasses.Talagrand.OverlapCLT.Global.SKOverlapCLTGlobalTermI

/-!
# The recurrence for the global factors (Talagrand, proof of Theorem 1.10.1)

Combining the last-site expansion (1.325), the term I (1.326), the leading cavity term
(Lemma 1.10.2) and its evaluation (1.327)-(1.328) gives, with `ν_j = 𝔼 T^j`,
`(1 - β²(1-4q+3q̂)) ν_k = (k-1) E ν_{k-2} + O(k+1)` where
`E = (q̂-q²)/(N+1) + β²(q̂-q²) A²/(N+1) + 2β²(2q+q²-3q̂) B²/(N+1)`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset
open scoped BigOperators Real Matrix

namespace SpinGlasses

/-- **The recurrence for `ν_k = 𝔼 T^k`** (Theorem 1.10.1, the induction step). -/
theorem sk_T_global_recurrence_uniform {Θ : Set (ℝ × ℝ × ℝ)} (hΘ : IsUniformlyReplicaSymmetric Θ)
    {V : Type*} [Fintype V] (p : V) :
    ∃ C : ℝ, 0 < C ∧ ∀ (β h q : ℝ),
      (β, h, q) ∈ Θ → ∀ N : ℕ,
    let Esk : (FinPairs (N + 1) → ℝ) → (Fin (N + 1) → ℤˣ) → ℝ := (skEnergy% N β h)
    let bmean : (FinPairs (N + 1) → ℝ) → Fin (N + 1) → ℝ := fun g i =>
      ∫ σ : Fin (N + 1) → ℤˣ, (σ i : ℝ) ∂(Measure.count.tilted (Esk g))
    let Tg : (FinPairs (N + 1) → ℝ) → ℝ := fun g =>
      ((N + 1 : ℝ)⁻¹ * ∑ i, bmean g i * bmean g i) - q
    let qh : ℝ := ∫ t : ℝ, Real.tanh (β * t * Real.sqrt q + h) ^ 4 ∂gaussianReal 0 1
    let α : ℝ := qh - 2 * q + 1
    let ν : ℕ → ℝ := fun j =>
      ∫ g, Tg g ^ j ∂(Measure.pi fun _ : FinPairs (N + 1) => gaussianReal 0 1)
    let B2 : ℝ := (q - qh) * (1 + β ^ 2 * (α / (1 - β ^ 2 * α))) /
      (1 - β ^ 2 * (1 - 4 * q + 3 * qh)) / (N + 1 : ℝ)
    let A2 : ℝ := α / (1 - β ^ 2 * α) / (N + 1 : ℝ)
    |(1 - β ^ 2 * (1 - 4 * q + 3 * qh)) * ν (Fintype.card V) -
        ((Fintype.card V - 1 : ℕ) : ℝ) * ((qh - q ^ 2) / (N + 1 : ℝ) +
          β ^ 2 * (qh - q ^ 2) * A2 + 2 * β ^ 2 * (2 * q + q ^ 2 - 3 * qh) * B2) *
          ν (Fintype.card V - 2)| ≤
      C / ((N : ℝ) + 1) ^ (((Fintype.card V + 1 : ℕ) : ℝ) / 2) := by
  classical
  let n := Fintype.card (V ⊕ V)
  let e : V ⊕ V ≃ Fin n := Fintype.equivFin (V ⊕ V)
  obtain ⟨C₁, hC₁0, hC₁⟩ := sk_global_step_uniform hΘ e p
  obtain ⟨C₂, hC₂0, hC₂⟩ := sk_global_feedback_uniform hΘ e p
  obtain ⟨C₃, hC₃0, hC₃⟩ := sk_global_feedback_eval_uniform hΘ e p
  obtain ⟨C₄, hC₄0, hC₄⟩ := sk_global_termI_uniform hΘ e p
  refine ⟨C₁ + C₂ + C₃ + C₄, by positivity, fun β h q hx N => ?_⟩
  have h1 := hC₁ β h q hx N
  have h2 := hC₂ β h q _ hx (integral_tanh_pow_mul_z_sqrt_eq β q h 4).symm N
  have h3 := hC₃ β h q hx N
  have h4 := hC₄ β h q hx N
  have hblocks := sk_global_blocks_moment (fun u : V => e (.inl u)) (fun u => e (.inr u))
    ((Sum.elim_comp_inl_inr e).symm ▸ e.injective) univ N β h q
  dsimp only at h1 h2 h3 h4 hblocks ⊢
  rw [hblocks, card_univ] at h1
  refine (le_of_eq (congrArg abs ?_)).trans (((abs_add_le _ _).trans (add_le_add
    ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add h1 h2)) h3))
    h4)).trans_eq ?_)
  · ring
  · ring

end SpinGlasses
