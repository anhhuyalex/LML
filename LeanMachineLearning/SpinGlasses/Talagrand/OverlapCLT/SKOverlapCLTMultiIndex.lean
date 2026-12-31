/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.SpinGlasses.Talagrand.SKModel.Notation
import LeanMachineLearning.SpinGlasses.Talagrand.OverlapCLT.SKOverlapCLTMixed
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Finset.Sigma
public import LeanMachineLearning.SpinGlasses.Talagrand.OverlapCLT.ReplicaSymmetricParameters
import LeanMachineLearning.ForMathlib.Probability.Moments.FiniteRecurrence

/-!
# The overlap moment theorem with multiplicities

Talagrand (1.290) groups equal pair, single and global factors into powers. We obtain
this presentation by enumerating each factor with its multiplicity and applying the
already proved mixed-moment estimate. Pair exponents vanish outside the ordered pairs.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset
open scoped BigOperators Real

namespace SpinGlasses

/-- **Theorem 1.10.1 (1.290), multi-index form.** The variances of the reference are
`skPairLimitVariance`, `skSingleLimitVariance` and `skGlobalLimitVariance`, divided by the system
size. Pair multiplicities are zero off `x < y`. -/
theorem sk_T_multiindex_gaussian_moment_uniform
    {Θ : Set (ℝ × ℝ × ℝ)} (hΘ : IsUniformlyReplicaSymmetric Θ)
    {R : Type*} [Fintype R] [LinearOrder R] [Nonempty R]
    (kP : R × R → ℕ) (kS : R → ℕ) (kG : ℕ)
    (hord : ∀ p, 0 < kP p → p.1 < p.2) :
    ∃ C : ℝ, 0 < C ∧ ∀ (β h q qhat : ℝ), (β, h, q) ∈ Θ →
      ∫ t : ℝ, Real.tanh (β * t * Real.sqrt q + h) ^ 4 ∂gaussianReal 0 1 = qhat → ∀ N : ℕ,
      ∀ bmean : (FinPairs (N + 1) → ℝ) → Fin (N + 1) → ℝ,
      (∀ g i, bmean g i = ∫ σ : Fin (N + 1) → ℤˣ, (σ i : ℝ)
        ∂(Measure.count.tilted ((skEnergy% N β h) g))) →
    |(∫ g, ∫ ρ : R → Fin (N + 1) → ℤˣ,
        (∏ p : R × R, ((N + 1 : ℝ)⁻¹ * ∑ i, ((ρ p.1 i : ℝ) - bmean g i) *
          ((ρ p.2 i : ℝ) - bmean g i)) ^ kP p) *
        (∏ r, ((N + 1 : ℝ)⁻¹ * ∑ i, ((ρ r i : ℝ) - bmean g i) * bmean g i) ^ kS r) *
        ((N + 1 : ℝ)⁻¹ * ∑ i, bmean g i * bmean g i - q) ^ kG
        ∂(Measure.pi fun _ : R => Measure.count.tilted ((skEnergy% N β h) g))
        ∂(Measure.pi fun _ : FinPairs (N + 1) => gaussianReal 0 1)) -
      (∏ p, ∫ x : ℝ, (√(skPairLimitVariance β q qhat / (N + 1 : ℝ)) * x) ^ kP p ∂gaussianReal 0 1) *
      (∏ r, ∫ x : ℝ, (√(skSingleLimitVariance β q qhat / (N + 1 : ℝ)) * x) ^ kS r
        ∂gaussianReal 0 1) *
      (∫ x : ℝ, (√(skGlobalLimitVariance β q qhat / (N + 1 : ℝ)) * x) ^ kG ∂gaussianReal 0 1)| ≤
        C / ((N : ℝ) + 1) ^ ((((∑ p, kP p) + (∑ r, kS r) + kG + 1 : ℕ) : ℝ) / 2) := by
  obtain ⟨r₀⟩ := ‹Nonempty R›
  obtain ⟨m, hmP, hmS, hmG⟩ : ∃ m : (R × R) ⊕ (R ⊕ Unit) → ℕ, (∀ p, m (.inl p) = kP p) ∧
      (∀ r, m (.inr (.inl r)) = kS r) ∧ ∀ u, m (.inr (.inr u)) = kG :=
    ⟨Sum.elim kP (Sum.elim kS fun _ => kG), fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
  obtain ⟨L, S, a, b, hP, hS, hG⟩ : ∃ (L S : (Σ κ, Fin (m κ)) → Bool)
      (a b : (Σ κ, Fin (m κ)) → R),
      (∀ p n, L ⟨.inl p, n⟩ = true ∧ S ⟨.inl p, n⟩ = true ∧ a ⟨.inl p, n⟩ = p.1 ∧
        b ⟨.inl p, n⟩ = p.2) ∧
      (∀ r n, L ⟨.inr (.inl r), n⟩ = true ∧ S ⟨.inr (.inl r), n⟩ = false ∧
        a ⟨.inr (.inl r), n⟩ = r) ∧
      ∀ u n, L ⟨.inr (.inr u), n⟩ = false ∧ S ⟨.inr (.inr u), n⟩ = false :=
    ⟨fun j => Sum.elim (fun _ => true) (Sum.elim (fun _ => true) fun _ => false) j.1,
      fun j => Sum.elim (fun _ => true) (fun _ => false) j.1,
      fun j => Sum.elim Prod.fst (Sum.elim id fun _ => r₀) j.1,
      fun j => Sum.elim Prod.snd (fun _ => r₀) j.1,
      fun _ _ => ⟨rfl, rfl, rfl, rfl⟩, fun _ _ => ⟨rfl, rfl, rfl⟩, fun _ _ => ⟨rfl, rfl⟩⟩
  have ho : ∀ j, L j = true → S j = true → a j < b j := by
    rintro ⟨p | r | u, n⟩
    · rw [(hP p n).2.2.1, (hP p n).2.2.2]
      exact fun _ _ => hord p ((Nat.zero_lt_of_lt n.isLt).trans_eq (hmP p))
    all_goals simp [hS, hG]
  have hcount (κ) (Q : (Σ κ, Fin (m κ)) → Prop) [DecidablePred Q] (hQ : ∀ j, Q j ↔ j.1 = κ) :
      (univ.filter Q).card = m κ := by
    rw [filter_congr fun j _ => hQ j, ← univ_sigma_univ, filter_sigma, card_sigma]
    exact (sum_eq_single κ (fun κ' _ h => by simp [h]) (by simp)).trans (by simp)
  have hcP (p : R × R) := (hcount (.inl p) (fun j => (L j = true ∧ S j = true) ∧ (a j, b j) = p)
    (by rintro ⟨_ | _ | _, _⟩ <;> simp [hP, hS, hG])).trans (hmP p)
  have hcS (r : R) := (hcount (.inr (.inl r)) (fun j => (L j = true ∧ S j = false) ∧ a j = r)
    (by rintro ⟨_ | _ | _, _⟩ <;> simp [hP, hS, hG])).trans (hmS r)
  have hcG := (hcount (.inr (.inr ())) (fun j => L j = false ∧ S j = false)
    (by rintro ⟨_ | _ | _, _⟩ <;> simp [hP, hS, hG])).trans (hmG ())
  have hcard : (univ : Finset (Σ κ, Fin (m κ))).card = (∑ p, kP p) + (∑ r, kS r) + kG := by
    simp [Fintype.card_sigma, Fintype.sum_sum_type, add_assoc, hmP, hmS, hmG]
  obtain ⟨C, hC0, hC⟩ := sk_T_mixed_gaussian_moment_uniform hΘ L S a b univ
    (by rintro ⟨_ | _ | _, _⟩ <;> simp [hP, hS, hG]) fun j _ => ho j
  refine ⟨C, hC0, fun β h q qhat hx hqhat N bmean hb => ?_⟩
  have h := hC β h q qhat hx hqhat N bmean hb
  simp_rw [hcP, hcS, hcG] at h
  rw [hcard] at h
  refine (congrArg (|· - _|) (integral_congr_ae (ae_of_all _ fun g =>
    integral_congr_ae (ae_of_all _ fun ρ => ?_)))).trans_le h
  simp only [Fintype.prod_sigma, Fintype.prod_sum_type, hP, hS, hG, prod_const, card_univ,
    Fintype.card_fin, hmP, hmS, hmG, ite_true, Bool.false_eq_true, ite_false, Bool.true_or,
    Bool.or_false, sub_zero, Fintype.card_unit, pow_one]
  exact mul_assoc _ _ _

/-- **Talagrand (1.291).** Normalized mixed moments have error at most `C / sqrt (N+1)`;
the Gaussian reference variances here are independent of system size. -/
theorem sk_T_multiindex_gaussian_moment_normalized_uniform
    {Θ : Set (ℝ × ℝ × ℝ)} (hΘ : IsUniformlyReplicaSymmetric Θ)
    {R : Type*} [Fintype R] [LinearOrder R] [Nonempty R]
    (kP : R × R → ℕ) (kS : R → ℕ) (kG : ℕ)
    (hord : ∀ p, 0 < kP p → p.1 < p.2) :
    ∃ C : ℝ, 0 < C ∧ ∀ (β h q qhat : ℝ), (β, h, q) ∈ Θ →
      ∫ t : ℝ, Real.tanh (β * t * Real.sqrt q + h) ^ 4 ∂gaussianReal 0 1 = qhat → ∀ N : ℕ,
      ∀ bmean : (FinPairs (N + 1) → ℝ) → Fin (N + 1) → ℝ,
      (∀ g i, bmean g i = ∫ σ : Fin (N + 1) → ℤˣ, (σ i : ℝ)
        ∂(Measure.count.tilted ((skEnergy% N β h) g))) →
    |((N : ℝ) + 1) ^ ((((∑ p, kP p) + (∑ r, kS r) + kG : ℕ) : ℝ) / 2) *
      (∫ g, ∫ ρ : R → Fin (N + 1) → ℤˣ,
        (∏ p : R × R, ((N + 1 : ℝ)⁻¹ * ∑ i, ((ρ p.1 i : ℝ) - bmean g i) *
          ((ρ p.2 i : ℝ) - bmean g i)) ^ kP p) *
        (∏ r, ((N + 1 : ℝ)⁻¹ * ∑ i, ((ρ r i : ℝ) - bmean g i) * bmean g i) ^ kS r) *
        ((N + 1 : ℝ)⁻¹ * ∑ i, bmean g i * bmean g i - q) ^ kG
        ∂(Measure.pi fun _ : R => Measure.count.tilted ((skEnergy% N β h) g))
        ∂(Measure.pi fun _ : FinPairs (N + 1) => gaussianReal 0 1)) -
      (∏ p, ∫ x : ℝ, (√(skPairLimitVariance β q qhat) * x) ^ kP p ∂gaussianReal 0 1) *
      (∏ r, ∫ x : ℝ, (√(skSingleLimitVariance β q qhat) * x) ^ kS r ∂gaussianReal 0 1) *
      (∫ x : ℝ, (√(skGlobalLimitVariance β q qhat) * x) ^ kG ∂gaussianReal 0 1)| ≤
        C / Real.sqrt ((N : ℝ) + 1) := by
  obtain ⟨C, hC0, hC⟩ := sk_T_multiindex_gaussian_moment_uniform hΘ kP kS kG hord
  refine ⟨C, hC0, fun β h q qhat hx hqhat N bmean hb => ?_⟩
  have h0 := hC β h q qhat hx hqhat N bmean hb
  set A2 := skPairLimitVariance β q qhat
  set B2 := skSingleLimitVariance β q qhat
  set C2 := skGlobalLimitVariance β q qhat
  let G : ℝ := (∏ p, ∫ x : ℝ, (Real.sqrt A2 * x) ^ kP p ∂gaussianReal 0 1) *
    (∏ r, ∫ x : ℝ, (Real.sqrt B2 * x) ^ kS r ∂gaussianReal 0 1) *
      (∫ x : ℝ, (Real.sqrt C2 * x) ^ kG ∂gaussianReal 0 1)
  have hm : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hmoment (v : ℝ) (n : ℕ) :
      (∫ x : ℝ, (Real.sqrt (v / (N + 1 : ℝ)) * x) ^ n ∂gaussianReal 0 1) =
        (∫ x : ℝ, (Real.sqrt v * x) ^ n ∂gaussianReal 0 1) /
          Real.sqrt (N + 1 : ℝ) ^ n := by
    simp_rw [Real.sqrt_div' v hm.le, div_mul_eq_mul_div, div_pow, integral_div]
  have href :
      (∏ p, ∫ x : ℝ, (Real.sqrt (A2 / (N + 1 : ℝ)) * x) ^ kP p ∂gaussianReal 0 1) *
      (∏ r, ∫ x : ℝ, (Real.sqrt (B2 / (N + 1 : ℝ)) * x) ^ kS r ∂gaussianReal 0 1) *
      (∫ x : ℝ, (Real.sqrt (C2 / (N + 1 : ℝ)) * x) ^ kG ∂gaussianReal 0 1) =
        G / ((N : ℝ) + 1) ^ ((((∑ p, kP p) + (∑ r, kS r) + kG : ℕ) : ℝ) / 2) := by
    simp only [hmoment, Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum, div_mul_div_comm,
      ← pow_add]
    rw [Real.rpow_div_two_eq_sqrt _ hm.le, Real.rpow_natCast]
  rw [href] at h0
  apply (abs_normalized_moment_sub_le_iff hm).2
  simpa only [Nat.cast_add, Nat.cast_one, add_div] using h0

end SpinGlasses
