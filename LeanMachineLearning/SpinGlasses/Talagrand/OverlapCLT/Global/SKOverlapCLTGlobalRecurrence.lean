/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.SpinGlasses.Talagrand.SKModel.Notation
import LeanMachineLearning.SpinGlasses.Talagrand.OverlapCLT.Global.SKOverlapCLTGlobalFeedback
import LeanMachineLearning.SpinGlasses.Talagrand.OverlapCLT.HigherOrderCavity.SKCavityHigherOrderPair
import LeanMachineLearning.SpinGlasses.Talagrand.OverlapCLT.Global.SKOverlapCLTGlobalTermI
public import LeanMachineLearning.SpinGlasses.Talagrand.OverlapCLT.ReplicaSymmetricParameters
import LeanMachineLearning.ForMathlib.Analysis.RatioBound
import LeanMachineLearning.SpinGlasses.Talagrand.OverlapCLT.Global.SKOverlapCLTGlobalStep
import LeanMachineLearning.SpinGlasses.Talagrand.OverlapCLT.Single.SKOverlapCLTSingleFinal

/-!
# The recurrence for the global factors (Talagrand, proof of Theorem 1.10.1)

Combining the last-site expansion (1.325), the term I (1.326), the leading cavity term
(Lemma 1.10.2) and its evaluation (1.327)-(1.328) gives, with `ν_j = 𝔼 T^j`,
`(1 - β²(1-4q+3q̂)) ν_k = (k-1) E ν_{k-2} + O(k+1)` where
`E = (q̂-q²)/(N+1) + β²(q̂-q²) A²/(N+1) + 2β²(2q+q²-3q̂) B²/(N+1)`. The quotient of `E` and
`1 - β²(1-4q+3q̂)` is `C²/(N+1)`, where `C²` is `skGlobalLimitVariance`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset
open scoped BigOperators Real Matrix

namespace SpinGlasses

/-- **The recurrence for `ν_k = 𝔼 T^k`** (Theorem 1.10.1, the induction step), divided by
`1 - β²(1-4q+3q̂)`: `ν_k = (k-1) C² ν_{k-2} / (N+1) + O(k+1)`, where `C²` is
`skGlobalLimitVariance β q q̂`. -/
theorem sk_T_global_recurrence_uniform {Θ : Set (ℝ × ℝ × ℝ)} (hΘ : IsUniformlyReplicaSymmetric Θ)
    {V : Type*} [Fintype V] (p : V) :
    ∃ C : ℝ, 0 < C ∧ ∀ (β h q qhat : ℝ), (β, h, q) ∈ Θ →
      ∫ t : ℝ, Real.tanh (β * t * Real.sqrt q + h) ^ 4 ∂gaussianReal 0 1 = qhat → ∀ N : ℕ,
      ∀ bmean : (FinPairs (N + 1) → ℝ) → Fin (N + 1) → ℝ,
      (∀ g i, bmean g i = ∫ σ : Fin (N + 1) → ℤˣ, (σ i : ℝ)
        ∂(Measure.count.tilted ((skEnergy% N β h) g))) →
      ∀ ν : ℕ → ℝ, (∀ j, ν j = ∫ g, ((N + 1 : ℝ)⁻¹ * ∑ i, bmean g i * bmean g i - q) ^ j
        ∂(Measure.pi fun _ : FinPairs (N + 1) => gaussianReal 0 1)) →
    |ν (Fintype.card V) - ((Fintype.card V - 1 : ℕ) : ℝ) *
        (skGlobalLimitVariance β q qhat / (N + 1 : ℝ)) * ν (Fintype.card V - 2)| ≤
      C / ((N : ℝ) + 1) ^ (((Fintype.card V + 1 : ℕ) : ℝ) / 2) := by
  classical
  let n := Fintype.card (V ⊕ V)
  let e : V ⊕ V ≃ Fin n := Fintype.equivFin (V ⊕ V)
  have hinj {x y} (hxy : x ≠ y) : e x ≠ e y := e.injective.ne hxy
  obtain ⟨C₁, hC₁0, hC₁⟩ := sk_global_step_uniform hΘ e p
  obtain ⟨C₂, hC₂0, hC₂⟩ := sk_cavity_pair_lincomb_expansion_uniform hΘ n
    (κ := {u : V // u ≠ p}) (hinj (Sum.inl_ne_inr (a := p) (b := p))) (ι := fun _ => Unit)
    (fun _ _ => (1 : ℝ))
  obtain ⟨C₃, hC₃0, hC₃⟩ := sk_global_feedback_eval_uniform hΘ e p
  obtain ⟨C₄, hC₄0, hC₄⟩ := sk_global_termI_uniform hΘ e p
  obtain ⟨A₀, hA₀, hbd⟩ := hΘ.exists_bound
  have hA₀0 : 0 < A₀ := one_pos.trans_le hA₀
  refine ⟨A₀ * (C₁ + C₂ + C₃ + C₄), by positivity, fun β h q qhat hx hqhat N bmean hb ν hν => ?_⟩
  have h1 := hC₁ β h q hx N _ fun _ => rfl
  have h2 := hC₂ β h q qhat hx hqhat N (fun u _ => e (.inl u.val)) (fun u _ => e (.inr u.val))
    (fun _ _ => hinj Sum.inl_ne_inr) _ fun _ => rfl
  have h3 := hC₃ β h q qhat hx hqhat N bmean hb ν hν
  have h4 := hC₄ β h q qhat hx hqhat N _ (fun _ => rfl) bmean hb
  have hblocks := sk_global_blocks_moment (fun u : V => e (.inl u)) (fun u => e (.inr u))
    ((Sum.elim_comp_inl_inr e).symm ▸ e.injective) univ N β h q bmean hb
  have hcard : Fintype.card {u : V // u ≠ p} + 2 = Fintype.card V + 1 := by
    have h0 := Fintype.card_pos_iff.2 ⟨p⟩
    rw [Fintype.card_subtype, filter_ne', card_erase_of_mem (mem_univ p), card_univ]
    omega
  simp only [univ_unique, sum_singleton, one_mul, dotProduct, hcard,
    fun σ : Fin n → Fin (N + 1) → ℤˣ => mul_comm (∏ u : {u : V // u ≠ p}, ((N + 1 : ℝ)⁻¹ *
      ∑ v : Fin N, (σ (e (.inl u.val)) v.castSucc : ℝ) * (σ (e (.inr u.val)) v.castSucc : ℝ) - q))]
    at h2
  rw [hblocks, card_univ, ← hν] at h1
  rw [← hν] at h4
  have hD := (sk_single_variance_coefficient_bounds hA₀0 (hΘ.fixedPoint hx) hqhat.symm
    (hqhat ▸ (hbd hx).2)).2.1
  have key := (abs_add_le _ _).trans (add_le_add
    ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add h1 h2)) h3)) h4)
  refine Eq.trans_le ?_ ((abs_sub_div_mul_le_of_inv_le (ν (Fintype.card V))
    (ν (Fintype.card V - 2)) (((Fintype.card V - 1 : ℕ) : ℝ) * (((qhat - q ^ 2) +
      β ^ 2 * (qhat - q ^ 2) * skPairLimitVariance β q qhat + 2 * β ^ 2 *
      (2 * q + q ^ 2 - 3 * qhat) * skSingleLimitVariance β q qhat) / (N + 1 : ℝ))) hA₀0 hD
        ((congrArg abs ?_).trans_le key)).trans_eq ?_)
  · rw [skGlobalLimitVariance_def]
    exact congrArg abs (by ring)
  · ring
  · ring

end SpinGlasses
