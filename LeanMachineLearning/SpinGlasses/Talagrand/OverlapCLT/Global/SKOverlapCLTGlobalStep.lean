/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.SpinGlasses.Talagrand.SKModel.Notation
import LeanMachineLearning.SpinGlasses.Talagrand.OverlapCLT.Contractions.SKOverlapCLTComparison
import LeanMachineLearning.SpinGlasses.Talagrand.OverlapCLT.Global.SKOverlapCLTGlobalClassify
import LeanMachineLearning.ForMathlib.Algebra.Order.Ring.AbsMul
public import LeanMachineLearning.SpinGlasses.Talagrand.OverlapCLT.ReplicaSymmetricParameters
import LeanMachineLearning.ForMathlib.Data.Int.Order.Units
import LeanMachineLearning.SpinGlasses.Talagrand.OverlapCLT.Contractions.SKOverlapCLTStep
import LeanMachineLearning.SpinGlasses.Talagrand.SKModel.FixedPoint

/-!
# The last-site expansion for the global factors (Talagrand, Eq. (1.325))

The `k` blocks `{e (inl u), e (inr u)}` of `2k` replicas carry the global factors
`R_{u} - q = N⁻¹ ∑ σ^{e(inl u)} σ^{e(inr u)} - q`. Splitting off the leading block `p` and applying
the last-site expansion of `SKOverlapCLTStep.lean` with the one-site observable
`ξ = ε^{x} ε^{y} - q` expresses `ν(∏_u (R_u - q))` through the cavity quantity
`ν(ξ ∏_{u ≠ p} U_u⁻)` and the sum of the corrections `ν(ξ e_u ∏_{w ≠ u} U_w⁻)`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset
open scoped BigOperators Real Matrix

namespace SpinGlasses

/-- **The last-site expansion of the product of global blocks.** -/
theorem sk_global_step_uniform {Θ : Set (ℝ × ℝ × ℝ)} (hΘ : IsUniformlyReplicaSymmetric Θ)
    {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ} (e : V ⊕ V ≃ Fin n) (p : V) :
    ∃ C : ℝ, 0 < C ∧ ∀ (β h q : ℝ), (β, h, q) ∈ Θ → ∀ N : ℕ,
      ∀ ν : ((Fin n → Fin (N + 1) → ℤˣ) → ℝ) → ℝ, skReplicaAverage% N β h ν n →
    |ν (fun σ => ∏ u : V, ((N + 1 : ℝ)⁻¹ * ∑ v : Fin (N + 1),
          (σ (e (.inl u)) v : ℝ) * (σ (e (.inr u)) v : ℝ) - q)) -
      (ν (fun σ => (((σ (e (.inl p)) (Fin.last N) : ℝ) * (σ (e (.inr p)) (Fin.last N) : ℝ)) - q) *
          ∏ u : {u // u ≠ p}, ((N + 1 : ℝ)⁻¹ * ∑ v : Fin N,
            (σ (e (.inl u.val)) v.castSucc : ℝ) * (σ (e (.inr u.val)) v.castSucc : ℝ) - q)) +
        (N + 1 : ℝ)⁻¹ * ∑ u : {u // u ≠ p}, ν (fun σ =>
          (((σ (e (.inl p)) (Fin.last N) : ℝ) * (σ (e (.inr p)) (Fin.last N) : ℝ)) - q) *
            (((σ (e (.inl u.val)) (Fin.last N) : ℝ) * (σ (e (.inr u.val)) (Fin.last N) : ℝ)) *
              ∏ w ∈ Finset.univ.erase u, ((N + 1 : ℝ)⁻¹ * ∑ v : Fin N,
                (σ (e (.inl w.val)) v.castSucc : ℝ) * (σ (e (.inr w.val)) v.castSucc : ℝ) - q))))| ≤
      C / ((N : ℝ) + 1) ^ (((Fintype.card V + 1 : ℕ) : ℝ) / 2) := by
  obtain ⟨C, hC0, hC⟩ := sk_overlap_step_expansion hΘ (κ := {u : V // u ≠ p})
    (ι := fun _ => Unit) (fun _ _ => 1) 2
  refine ⟨C, hC0, fun β h q hx N ν hν => ?_⟩
  have hfix := hΘ.fixedPoint hx
  have hq : q ∈ Set.Icc (0 : ℝ) 1 := fixedPoint_mem_Icc hfix
  let a : {u : V // u ≠ p} → Unit → Fin n := fun u _ => e (.inl u.val)
  let b : {u : V // u ≠ p} → Unit → Fin n := fun u _ => e (.inr u.val)
  have hab : ∀ j i, a j i ≠ b j i := fun j i => e.injective.ne (by simp)
  let ξ : (Fin n → ℤˣ) → ℝ := fun ε => (ε (e (.inl p)) : ℝ) * (ε (e (.inr p)) : ℝ) - q
  have hξ : ∀ ε, |ξ ε| ≤ 2 := fun ε => by
    dsimp only [ξ]
    have h1 : |(ε (e (.inl p)) : ℝ) * (ε (e (.inr p)) : ℝ)| ≤ 1 :=
      (abs_mul_le_mul_of_abs_le (Int.abs_units_cast_le_one _)
        (Int.abs_units_cast_le_one _)).trans (by norm_num)
    have h2 : |q| ≤ 1 := by rw [abs_of_nonneg hq.1]; exact hq.2
    linarith [abs_sub (( ε (e (.inl p)) : ℝ) * (ε (e (.inr p)) : ℝ)) q]
  have hs := hC β h q hx N n a b hab ν hν
    (fun j σ => (N + 1 : ℝ)⁻¹ * ∑ v : Fin (N + 1),
      (σ (e (.inl j.val)) v : ℝ) * (σ (e (.inr j.val)) v : ℝ) - q)
    (fun j σ => (N + 1 : ℝ)⁻¹ * ∑ v : Fin N,
      (σ (e (.inl j.val)) v.castSucc : ℝ) * (σ (e (.inr j.val)) v.castSucc : ℝ) - q)
    (fun j σ => (σ (e (.inl j.val)) (Fin.last N) : ℝ) * (σ (e (.inr j.val)) (Fin.last N) : ℝ))
    (fun j σ => by simp [a, b, dotProduct])
    (fun j σ => by simp [a, b, dotProduct])
    (fun j σ => by simp [a, b]) ξ hξ
  beta_reduce at hs
  have hpt : ∀ σ : Fin n → Fin (N + 1) → ℤˣ, ((N + 1 : ℝ)⁻¹ * ∑ v : Fin (N + 1),
        ξ (fun r => σ r v)) * ∏ j : {u : V // u ≠ p}, ((N + 1 : ℝ)⁻¹ * ∑ v : Fin (N + 1),
          (σ (e (.inl j.val)) v : ℝ) * (σ (e (.inr j.val)) v : ℝ) - q) =
      ∏ u : V, ((N + 1 : ℝ)⁻¹ * ∑ v : Fin (N + 1),
          (σ (e (.inl u)) v : ℝ) * (σ (e (.inr u)) v : ℝ) - q) := fun σ => by
    rw [Fintype.prod_eq_mul_prod_subtype_ne (fun u : V => ((N + 1 : ℝ)⁻¹ * ∑ v : Fin (N + 1),
          (σ (e (.inl u)) v : ℝ) * (σ (e (.inr u)) v : ℝ) - q)) p]
    congr 1
    simp only [ξ, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_sub]
    push_cast
    field_simp
  have hcard : Fintype.card {u : V // u ≠ p} + 2 = Fintype.card V + 1 := by
    have h0 : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨p⟩
    have : Fintype.card {u : V // u ≠ p} = Fintype.card V - 1 := by
      rw [Fintype.card_subtype, Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ p),
        Finset.card_univ]
    omega
  rw [hcard] at hs
  simp only [hpt] at hs
  exact hs

end SpinGlasses
