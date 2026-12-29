/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.SpinGlasses.Talagrand.Hanen.SKHanenTaylor
import LeanMachineLearning.ForMathlib.Algebra.BigOperators.InvolutiveProduct
public import LeanMachineLearning.SpinGlasses.Talagrand.Hanen.SKHanenIteratedDeriv
public import LeanMachineLearning.SpinGlasses.Talagrand.OverlapCLT.ReplicaSymmetricParameters
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.LogRpow
import LeanMachineLearning.ForMathlib.Data.Int.Order.Units
import LeanMachineLearning.SpinGlasses.Talagrand.CavityMethod.SKCavityInterpolation
import LeanMachineLearning.SpinGlasses.Talagrand.Hanen.SKHanenPathCalculus

/-!
# Spin-difference estimates for products of full overlaps

Talagrand Corollary 1.11.7 for odd or even numbers of spin differences. Expanding the
last-spin corrections reduces the full-overlap estimate to the truncated-overlap estimate
with an additional spin monomial; repeated spin factors cancel by the generic involution API.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset
open scoped BigOperators Real Matrix
namespace SpinGlasses

/-- The product of the centered full overlaps, expanded in the last-spin contributions: the full
overlap is the truncated overlap plus `(N+1)⁻¹ ε ε'`. -/
theorem prod_sk_overlap_succ_sub_eq_sum {n N m : ℕ} (x y : Fin m → Fin n) (c : ℝ)
    (σ : Fin n → Fin (N + 1) → ℤˣ) :
    ∏ j, ((N + 1 : ℝ)⁻¹ * ((fun i : Fin (N + 1) => (σ (x j) i : ℝ)) ⬝ᵥ
        fun i : Fin (N + 1) => (σ (y j) i : ℝ)) - c) =
      ∑ I : Finset (Fin m), (N + 1 : ℝ)⁻¹ ^ I.card *
        ((∏ j ∈ I, (σ (x j) (Fin.last N) : ℝ) * (σ (y j) (Fin.last N) : ℝ)) *
          ∏ j ∈ Iᶜ, ((N + 1 : ℝ)⁻¹ * ((fun i : Fin N => (σ (x j) i.castSucc : ℝ)) ⬝ᵥ
            fun i : Fin N => (σ (y j) i.castSucc : ℝ)) - c)) := by
  have hd (j : Fin m) : (N + 1 : ℝ)⁻¹ * ((fun i : Fin (N + 1) => (σ (x j) i : ℝ)) ⬝ᵥ
        fun i : Fin (N + 1) => (σ (y j) i : ℝ)) - c =
      (N + 1 : ℝ)⁻¹ * ((σ (x j) (Fin.last N) : ℝ) * (σ (y j) (Fin.last N) : ℝ)) +
        ((N + 1 : ℝ)⁻¹ * ((fun i : Fin N => (σ (x j) i.castSucc : ℝ)) ⬝ᵥ
          fun i : Fin N => (σ (y j) i.castSucc : ℝ)) - c) := by
    rw [sk_overlap_succ_eq_cavity]
    ring
  simp only [hd, Fintype.prod_add, Finset.prod_mul_distrib, Finset.prod_const, mul_assoc]

/-- **One term of the expansion of the full overlaps.** The last-spin contributions of the overlaps
in `I` are a product of at most `2 |I|` last spins, because repeated spins cancel. They cost `|I|`
orders of `(N+1)^{-1/2}` in the bound for the truncated overlaps, and the factor `(N+1)^{-|I|}`
compensates for that. -/
theorem sk_eta_overlap_expansion_term_bound {Θ : Set (ℝ × ℝ × ℝ)}
    (hΘ : IsUniformlyReplicaSymmetric Θ) (n s m : ℕ) (L : ℝ) (I : Finset (Fin m)) :
    ∃ K : ℝ, 0 < K ∧ ∀ (β h q q' : ℝ), (β, h, q) ∈ Θ →
      ∀ (N : ℕ) (pairMap : Fin s → Fin n × Fin n),
      (∀ u v : Fin s, u ≠ v →
        (pairMap u).1 ≠ (pairMap v).1 ∧ (pairMap u).1 ≠ (pairMap v).2 ∧
        (pairMap u).2 ≠ (pairMap v).1 ∧ (pairMap u).2 ≠ (pairMap v).2) →
      ∀ x y : Fin m → Fin n, (∀ j, x j ≠ y j) → |q - q'| ≤ L / ((N : ℝ) + 1) →
      (N + 1 : ℝ)⁻¹ ^ I.card * |skCavityPathMean N n β q h 1 (fun σ =>
          (∏ w : Fin s, ((σ (pairMap w).1 (Fin.last N) : ℝ) -
            (σ (pairMap w).2 (Fin.last N) : ℝ))) *
          ((∏ j ∈ I, (σ (x j) (Fin.last N) : ℝ) * (σ (y j) (Fin.last N) : ℝ)) *
            ∏ j ∈ Iᶜ, ((N + 1 : ℝ)⁻¹ * ((fun i : Fin N => (σ (x j) i.castSucc : ℝ)) ⬝ᵥ
              fun i : Fin N => (σ (y j) i.castSucc : ℝ)) - q')))| ≤
        K / ((N : ℝ) + 1) ^ (((((s + 1) / 2 + m : ℕ) : ℝ)) / 2) := by
  obtain ⟨K, hK, hbound⟩ := sk_eta_trunc_overlap_spin_bound hΘ n s (2 * I.card) Iᶜ.card L
  refine ⟨K, hK, ?_⟩
  intro β h q q' hx N pairMap hdisj x y hxy hshift
  obtain ⟨J, hJ, hprod⟩ := Finset.exists_pair_prod_eq_prod_of_mul_self_eq_one
    (G := ℝ) I (fun j => (x j, y j))
  let e : Fin Iᶜ.card ≃ {j // j ∈ Iᶜ} := Iᶜ.equivFin.symm
  have key := hbound β h q q' hx N pairMap hdisj J
    ((Finset.card_le_card Finset.inter_subset_right).trans hJ)
    (fun j => x (e j).val) (fun j => y (e j).val) (fun j => hxy (e j).val) hshift
  have hobs (σ : Fin n → Fin (N + 1) → ℤˣ) :
      (∏ j ∈ I, (σ (x j) (Fin.last N) : ℝ) * (σ (y j) (Fin.last N) : ℝ)) *
          ∏ j ∈ Iᶜ, ((N + 1 : ℝ)⁻¹ * ((fun i : Fin N => (σ (x j) i.castSucc : ℝ)) ⬝ᵥ
            fun i : Fin N => (σ (y j) i.castSucc : ℝ)) - q') =
        (∏ j ∈ J, (σ j (Fin.last N) : ℝ)) * ∏ j : Fin Iᶜ.card, ((N + 1 : ℝ)⁻¹ *
          ((fun i : Fin N => (σ (x (e j).val) i.castSucc : ℝ)) ⬝ᵥ
            fun i : Fin N => (σ (y (e j).val) i.castSucc : ℝ)) - q') := by
    rw [hprod (fun j => (σ j (Fin.last N) : ℝ)) fun j => by
      simpa only [pow_two] using Int.units_cast_sq (σ j (Fin.last N)), ← Finset.prod_coe_sort Iᶜ]
    exact congrArg _ (Fintype.prod_equiv e _ _ fun _ => rfl).symm
  simp only [hobs, ← mul_assoc (∏ w : Fin s, _)]
  have hI : I.card ≤ m := by simpa using Finset.card_le_univ I
  refine (mul_le_mul_of_nonneg_left key (by positivity)).trans
    (Real.inv_pow_mul_div_rpow_half_le (le_add_of_nonneg_left (Nat.cast_nonneg N)) hK.le ?_)
  rw [Finset.card_compl, Fintype.card_fin]
  omega

/-- Talagrand Corollary 1.11.7 for full overlaps, either parity of the number of spin
differences, and a centering within `L/(N+1)` of the fixed point. -/
theorem sk_eta_full_overlap_shift_bound {Θ : Set (ℝ × ℝ × ℝ)}
    (hΘ : IsUniformlyReplicaSymmetric Θ)
    (n s m : ℕ) (L : ℝ) :
    ∃ K : ℝ, 0 < K ∧ ∀ (β h q q' : ℝ), (β, h, q) ∈ Θ →
      ∀ (N : ℕ) (pairMap : Fin s → Fin n × Fin n),
      (∀ u v : Fin s, u ≠ v →
        (pairMap u).1 ≠ (pairMap v).1 ∧ (pairMap u).1 ≠ (pairMap v).2 ∧
        (pairMap u).2 ≠ (pairMap v).1 ∧ (pairMap u).2 ≠ (pairMap v).2) →
      ∀ x y : Fin m → Fin n, (∀ j, x j ≠ y j) → |q - q'| ≤ L / ((N : ℝ) + 1) →
      |skCavityPathMean N n β q h 1 (fun σ =>
          (∏ w : Fin s, (((σ (pairMap w).1 (Fin.last N) : ℤˣ) : ℝ) -
            ((σ (pairMap w).2 (Fin.last N) : ℤˣ) : ℝ))) *
          ∏ j : Fin m, (((N + 1 : ℝ)⁻¹ *
            (fun i : Fin (N + 1) => (σ (x j) i : ℝ)) ⬝ᵥ
              (fun i : Fin (N + 1) => (σ (y j) i : ℝ))) - q'))| ≤
      K / ((N : ℝ) + 1) ^ (((((s + 1) / 2 + m : ℕ) : ℝ)) / 2) := by
  choose K hK hbound using sk_eta_overlap_expansion_term_bound hΘ n s m L
  refine ⟨∑ I, K I, Finset.sum_pos (fun I _ => hK I) Finset.univ_nonempty, ?_⟩
  intro β h q q' hx N pairMap hdisj x y hxy hshift
  simp only [prod_sk_overlap_succ_sub_eq_sum, Finset.mul_sum,
    mul_left_comm (∏ w : Fin s, _) ((N + 1 : ℝ)⁻¹ ^ (_ : ℕ))]
  rw [skCavityPathMean_finset_sum, Finset.sum_div]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun I _ => ?_)
  rw [abs_mul, abs_of_nonneg (by positivity)]
  exact hbound I β h q q' hx N pairMap hdisj x y hxy hshift

end SpinGlasses
