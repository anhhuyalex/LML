/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Algebra.Order.Ring.AbsMul
import LeanMachineLearning.ForMathlib.Data.Int.Order.Units
import LeanMachineLearning.SpinGlasses.Talagrand.Hanen.SKHanenReducedSystem
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Iterated.IteratedBound
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.FiniteTilted
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Units
public import LeanMachineLearning.SpinGlasses.Talagrand.Hanen.SKHanenPathVanishing
public import LeanMachineLearning.SpinGlasses.Talagrand.OverlapCLT.ReplicaSymmetricParameters
import LeanMachineLearning.SpinGlasses.Talagrand.Hanen.SKHanenIterStructure
import LeanMachineLearning.SpinGlasses.Talagrand.SKModel.FixedPoint

/-!
# Bounds for the endpoint derivatives in Hanen's moment proof

The exact iterated-kernel expansion and decoupled factorization reduce every term to
an old-system overlap product. The reduced-system bound then supplies the extra decay
coming from the spin differences at the second site (Talagrand Eq. (1.352)).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset
open scoped BigOperators Real Matrix
namespace SpinGlasses

/-- At the decoupled endpoint, spin differences and spin pairs of the last site cost the factor
`2 ^ s` in the bound of the mean of a function of the old spins. -/
theorem abs_skCavityPathMean_zero_mul_spin_prod_le {n s m : ℕ} (N : ℕ) (β q h : ℝ)
    (pairMap : Fin s → Fin n × Fin n) (p : Fin m → Fin n × Fin n)
    (F : (Fin n → Fin N → ℤˣ) → ℝ) {B : ℝ}
    (hF : |∫ g' : FinPairs N → ℝ, ∫ ρ : Fin n → Fin N → ℤˣ, F ρ
      ∂(Measure.pi fun _ : Fin n => Measure.count.tilted (skCavityOldEnergy N β h g'))
      ∂(Measure.pi fun _ : FinPairs N => gaussianReal 0 1)| ≤ B) :
    |skCavityPathMean N n β q h 0 (fun σ => F (fun r i => σ r i.castSucc) *
      ((∏ v : Fin s, ((σ (pairMap v).1 (Fin.last N) : ℝ) - (σ (pairMap v).2 (Fin.last N) : ℝ))) *
        ∏ r : Fin m, (σ (p r).1 (Fin.last N) : ℝ) * (σ (p r).2 (Fin.last N) : ℝ)))| ≤
      2 ^ s * B := by
  have hG (ε : Fin n → ℤˣ) : |(∏ v : Fin s, ((ε (pairMap v).1 : ℝ) - (ε (pairMap v).2 : ℝ))) *
      ∏ r : Fin m, (ε (p r).1 : ℝ) * (ε (p r).2 : ℝ)| ≤ 2 ^ s := by
    have hε : |∏ r : Fin m, (ε (p r).1 : ℝ) * (ε (p r).2 : ℝ)| = 1 := by
      rw [Finset.abs_prod]
      simp [abs_mul, abs_unit_intCast]
    rw [abs_mul, hε, mul_one]
    simpa using Int.abs_prod_units_cast_sub_le_two_pow (R := ℝ) univ
      (fun v : Fin s => ε (pairMap v).1)
      (fun v : Fin s => ε (pairMap v).2)
  have key := skCavityPathMean_zero_mul N n β q h F
    (fun ε => (∏ v : Fin s, ((ε (pairMap v).1 : ℝ) - (ε (pairMap v).2 : ℝ))) *
      ∏ r : Fin m, (ε (p r).1 : ℝ) * (ε (p r).2 : ℝ))
  refine (congrArg abs key).trans_le ?_
  exact abs_mul_le_mul_of_abs_le (abs_integral_le_of_forall_abs_le _ fun _ =>
    abs_integral_le_of_forall_abs_le _ hG) hF

/-- Talagrand Eq. (1.352): the `m`-th endpoint derivative of the two-site product
of `s` disjoint spin differences is of order `(N+2)^(-(ceil(s/2)+m)/2)`. -/
theorem sk_hanen_endpoint_derivative_bound {Θ : Set (ℝ × ℝ × ℝ)}
    (hΘ : IsUniformlyReplicaSymmetric Θ) (L : ℝ) (n s m : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ (β h q qm : ℝ), (β, h, q) ∈ Θ → ∀ N : ℕ,
      (β * √(((N : ℝ) + 1) / ((N : ℝ) + 2)), h, qm) ∈ Θ → |q - qm| ≤ L / ((N : ℝ) + 2) →
      ∀ pairMap : Fin s → Fin n × Fin n,
      (∀ u v : Fin s, u ≠ v →
        (pairMap u).1 ≠ (pairMap v).1 ∧ (pairMap u).1 ≠ (pairMap v).2 ∧
        (pairMap u).2 ≠ (pairMap v).1 ∧ (pairMap u).2 ≠ (pairMap v).2) →
      |iteratedDerivWithin m (fun t => skCavityPathMean (N + 1) n β q h t
        (fun σ => (∏ w : Fin s,
          ((σ (pairMap w).1 (Fin.last N).castSucc : ℝ) -
            (σ (pairMap w).2 (Fin.last N).castSucc : ℝ))) *
          ∏ w : Fin s, ((σ (pairMap w).1 (Fin.last (N + 1)) : ℝ) -
            (σ (pairMap w).2 (Fin.last (N + 1)) : ℝ)))) (Set.Icc 0 1) 0| ≤
        K / ((N : ℝ) + 2) ^ (((((s + 1) / 2 + m : ℕ) : ℝ)) / 2) := by
  obtain ⟨C, hC, hbound⟩ :=
    sk_hanen_reduced_overlap_bound hΘ L (skCavityIterReplicaCount m n) s m
  obtain ⟨A, hA1, hAb⟩ := hΘ.exists_bound
  have hA0 : 0 ≤ A := zero_le_one.trans hA1
  have hK : 0 ≤ A ^ m * (2 ^ s * C) * skCavityIterWeightBound m n :=
    mul_nonneg (by positivity) (skCavityIterWeightBound_nonneg m n)
  refine ⟨A ^ m * (2 ^ s * C) * skCavityIterWeightBound m n + 1, by linarith, ?_⟩
  intro β h q qm hx N hxm hqm pairMap hdisj
  let ι := skCavityIterOldEmbedding m n
  have hder := iteratedDerivWithin_skCavityPathMean_eq_choice_sum (N + 1) m n β q h
    (fixedPoint_mem_Icc (hΘ.fixedPoint hx))
    (fun ρ => ∏ w : Fin s, ((ρ (pairMap w).1 (Fin.last N) : ℝ) -
      (ρ (pairMap w).2 (Fin.last N) : ℝ)))
    (fun ε => ∏ w : Fin s, ((ε (pairMap w).1 : ℝ) - (ε (pairMap w).2 : ℝ)))
    0 ⟨le_rfl, zero_le_one⟩
  have hN : ((N + 1 : ℕ) : ℝ) + 1 = (N : ℝ) + 2 := by push_cast; ring
  simp only [hN] at hder
  rw [hder, abs_mul, abs_of_nonneg (by positivity)]
  have hterm (c) := abs_skCavityPathMean_zero_mul_spin_prod_le (N + 1) β q h
    (fun v => (ι (pairMap v).1, ι (pairMap v).2)) (skCavityChoiceEndpoints m n c) _
    (hbound β h q qm hx N hxm hqm (fun v => (ι (pairMap v).1, ι (pairMap v).2))
      (fun u v huv => (hdisj u v huv).imp ι.injective.ne
        (.imp ι.injective.ne (.imp ι.injective.ne ι.injective.ne)))
      _ _ (skCavityChoiceEndpoints_ne m n c))
  calc
    _ ≤ A ^ m * ∑ c, |skCavityChoiceWeight m n c| *
        (2 ^ s * (C / ((N : ℝ) + 2) ^ (((((s + 1) / 2 + m : ℕ) : ℝ)) / 2))) := by
      refine mul_le_mul (pow_le_pow_left₀ (sq_nonneg _) (hAb hx).1 m)
        ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun c _ => ?_)) (abs_nonneg _) (by positivity)
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hterm c) (abs_nonneg _)
    _ = A ^ m * (2 ^ s * C) * skCavityIterWeightBound m n /
        ((N : ℝ) + 2) ^ (((((s + 1) / 2 + m : ℕ) : ℝ)) / 2) := by
      rw [← sum_mul, sum_abs_skCavityChoiceWeight]
      ring
    _ ≤ _ := div_le_div_of_nonneg_right (by linarith) (by positivity)

end SpinGlasses
