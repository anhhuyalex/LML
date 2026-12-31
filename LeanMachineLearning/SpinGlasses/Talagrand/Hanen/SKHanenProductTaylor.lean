/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Data.Int.Order.Units
import LeanMachineLearning.SpinGlasses.Talagrand.Hanen.SKHanenEndpointBound
import LeanMachineLearning.ForMathlib.Analysis.Calculus.TaylorCoefficient
public import LeanMachineLearning.SpinGlasses.Talagrand.Hanen.SKHanenIteratedDeriv
public import LeanMachineLearning.SpinGlasses.Talagrand.OverlapCLT.ReplicaSymmetricParameters
import LeanMachineLearning.SpinGlasses.Talagrand.Hanen.SKHanenIterBound
import LeanMachineLearning.SpinGlasses.Talagrand.SKModel.FixedPoint

/-!
# The leading Taylor term of a two-site spin product

Both parities use the same expansion. The first potentially nonzero endpoint derivative
is retained exactly; higher terms are controlled by the reduced-system endpoint bound.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset
open scoped BigOperators Real Matrix
namespace SpinGlasses

/-- The product of the spin differences of `s` pairs of replicas at two sites is at most `4 ^ s`. -/
theorem abs_two_site_spin_prod_le {n s N : ℕ} (pairMap : Fin s → Fin n × Fin n)
    (σ : Fin n → Fin (N + 2) → ℤˣ) :
    |(∏ w : Fin s, ((σ (pairMap w).1 (Fin.last N).castSucc : ℝ) -
        (σ (pairMap w).2 (Fin.last N).castSucc : ℝ))) *
      ∏ w : Fin s, ((σ (pairMap w).1 (Fin.last (N + 1)) : ℝ) -
        (σ (pairMap w).2 (Fin.last (N + 1)) : ℝ))| ≤ 4 ^ s := by
  have hp (i : Fin (N + 2)) :
      |∏ w : Fin s, ((σ (pairMap w).1 i : ℝ) - (σ (pairMap w).2 i : ℝ))| ≤ 2 ^ s := by
    simpa using Int.abs_prod_units_cast_sub_le_two_pow (R := ℝ) univ
      (fun w : Fin s => σ (pairMap w).1 i)
      (fun w : Fin s => σ (pairMap w).2 i)
  rw [abs_mul]
  exact (mul_le_mul (hp _) (hp _) (abs_nonneg _) (by positivity)).trans_eq
    (by rw [← mul_pow]; norm_num)

/-- Division by a factorial does not increase the absolute value. -/
private theorem abs_inv_factorial_mul_le (m : ℕ) (z : ℝ) : |(m.factorial : ℝ)⁻¹ * z| ≤ |z| := by
  rw [abs_mul, abs_inv, Nat.abs_cast]
  exact mul_le_of_le_one_left (abs_nonneg _)
    (inv_le_one_of_one_le₀ (mod_cast Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero m)))

/-- Isolate the first potentially nonzero Taylor term for any number of disjoint replica
spin differences. The error has one extra half-power of system size in the even case. -/
theorem sk_hanen_spin_product_taylor {Θ : Set (ℝ × ℝ × ℝ)}
    (hΘ : IsUniformlyReplicaSymmetric Θ) (L : ℝ) (n s : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ (β h q qm : ℝ), (β, h, q) ∈ Θ → ∀ N : ℕ,
      (β * √(((N : ℝ) + 1) / ((N : ℝ) + 2)), h, qm) ∈ Θ → |q - qm| ≤ L / ((N : ℝ) + 2) →
      ∀ pairMap : Fin s → Fin n × Fin n,
      (∀ u v : Fin s, u ≠ v →
        (pairMap u).1 ≠ (pairMap v).1 ∧ (pairMap u).1 ≠ (pairMap v).2 ∧
        (pairMap u).2 ≠ (pairMap v).1 ∧ (pairMap u).2 ≠ (pairMap v).2) →
      |skCavityPathMean (N + 1) n β q h 1 (fun σ =>
          (∏ w : Fin s, ((σ (pairMap w).1 (Fin.last N).castSucc : ℝ) -
            (σ (pairMap w).2 (Fin.last N).castSucc : ℝ))) *
          ∏ w : Fin s, ((σ (pairMap w).1 (Fin.last (N + 1)) : ℝ) -
            (σ (pairMap w).2 (Fin.last (N + 1)) : ℝ))) -
        (((s + 1) / 2).factorial : ℝ)⁻¹ * iteratedDerivWithin ((s + 1) / 2)
          (fun u => skCavityPathMean (N + 1) n β q h u (fun σ =>
            (∏ w : Fin s, ((σ (pairMap w).1 (Fin.last N).castSucc : ℝ) -
              (σ (pairMap w).2 (Fin.last N).castSucc : ℝ))) *
            ∏ w : Fin s, ((σ (pairMap w).1 (Fin.last (N + 1)) : ℝ) -
              (σ (pairMap w).2 (Fin.last (N + 1)) : ℝ))))
          (Set.Icc 0 1) 0| ≤
        K / ((N : ℝ) + 2) ^ (((s : ℝ) + 1) / 2) := by
  choose C hC hCb using fun m : ℕ => sk_hanen_endpoint_derivative_bound hΘ L n s m
  obtain ⟨D, hD, hDb⟩ := abs_iteratedDerivWithin_skCavityPathMean_le hΘ (s + 1) n
  have hK : 0 ≤ ∑ m ∈ Finset.range (s + 1), C m := Finset.sum_nonneg fun m _ => (hC m).le
  refine ⟨∑ m ∈ Finset.range (s + 1), C m + D * 4 ^ s, by positivity, ?_⟩
  intro β h q qm hx N hxm hqm pairMap hdisj
  set φ : ℝ → ℝ := fun u => skCavityPathMean (N + 1) n β q h u (fun σ =>
    (∏ w : Fin s, ((σ (pairMap w).1 (Fin.last N).castSucc : ℝ) -
      (σ (pairMap w).2 (Fin.last N).castSucc : ℝ))) *
    ∏ w : Fin s, ((σ (pairMap w).1 (Fin.last (N + 1)) : ℝ) -
      (σ (pairMap w).2 (Fin.last (N + 1)) : ℝ)))
  set t : ℝ := (N : ℝ) + 2 with ht
  have ht1 : 1 ≤ t := by linarith [Nat.cast_nonneg (α := ℝ) N]
  have ht0 : 0 < t := one_pos.trans_le ht1
  have hq := fixedPoint_mem_Icc (hΘ.fixedPoint hx)
  have hder (u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) 1) :
      ‖iteratedDerivWithin (s + 1) φ (Set.Icc 0 1) u‖ ≤ D * 4 ^ s / t ^ (((s : ℝ) + 1) / 2) := by
    have hb : |iteratedDerivWithin (s + 1) φ (Set.Icc 0 1) u| ≤ _ := hDb β h q hx (N + 1) _ u hu
    simp only [Nat.cast_succ, add_assoc, one_add_one_eq_two, ← ht] at hb
    refine (hb.trans (mul_le_mul_of_nonneg_left (sqrt_skCavityPathMean_sq_le (N + 1) n β q h 1
      (abs_two_site_spin_prod_le pairMap)) (by positivity))).trans_eq (by ring)
  have hlow (m : ℕ) (hm : m < (s + 1) / 2) : iteratedDerivWithin m φ (Set.Icc 0 1) 0 = 0 := by
    have hvan := iteratedDerivWithin_skCavityPathMean_zero_vanishing (N + 1) m n β q h hq
      (Finset.univ : Finset (Fin s)) pairMap (fun u _ v _ huv => hdisj u v huv)
      ∅ (by simp) (r := 0) (by simp only [Finset.card_univ, Fintype.card_fin]; omega)
      (fun ρ => ∏ w : Fin s, ((ρ (pairMap w).1 (Fin.last N) : ℝ) -
        (ρ (pairMap w).2 (Fin.last N) : ℝ))) (fun _ => 1) (by intros; rfl)
    simpa only [Finset.prod_empty, mul_one] using hvan
  have hterm (m : ℕ) (_ : m ∈ Finset.range (s + 1)) (hne : m ≠ (s + 1) / 2) :
      ‖(m.factorial : ℝ)⁻¹ • iteratedDerivWithin m φ (Set.Icc 0 1) 0‖ ≤
        C m / t ^ (((s : ℝ) + 1) / 2) := by
    rcases lt_or_gt_of_ne hne with hl | hl
    · rw [hlow m hl, smul_zero, norm_zero]
      exact div_nonneg (hC m).le (by positivity)
    · refine (abs_inv_factorial_mul_le m _).trans
        ((hCb m β h q qm hx N hxm hqm pairMap hdisj).trans ?_)
      have hcast : (s : ℝ) + 1 ≤ (((s + 1) / 2 + m : ℕ) : ℝ) := mod_cast (by omega)
      exact div_le_div_of_nonneg_left (hC m).le (by positivity)
        (Real.rpow_le_rpow_of_exponent_le ht1 (by linarith))
  refine (norm_sub_taylor_coefficient_le (s := s) (by omega)
    (contDiffOn_skCavityPathMean (N + 1) n β q h hq _ (s + 1)) _ hterm hder).trans ?_
  rw [← Finset.sum_div, ← add_div]
  exact div_le_div_of_nonneg_right (add_le_add_left (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.erase_subset _ _) fun m _ _ => (hC m).le) _) (by positivity)

end SpinGlasses
