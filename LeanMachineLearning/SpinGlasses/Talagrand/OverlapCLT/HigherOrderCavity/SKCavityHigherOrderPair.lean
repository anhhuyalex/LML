/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.SpinGlasses.Talagrand.SKModel.Notation
import LeanMachineLearning.SpinGlasses.Talagrand.OverlapCLT.HigherOrderCavity.SKCavityHigherOrderFinite
import LeanMachineLearning.SpinGlasses.Talagrand.OverlapSecondMoments.SKTBasisAlgebra
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Moment.SqSub
public import LeanMachineLearning.SpinGlasses.Talagrand.OverlapCLT.ReplicaSymmetricParameters
public import LeanMachineLearning.SpinGlasses.Talagrand.OverlapSecondMoments.SKCavityCovariance
import LeanMachineLearning.ForMathlib.Data.Int.Order.Units
import LeanMachineLearning.SpinGlasses.Talagrand.OverlapCLT.Contractions.SKOverlapCLTStep
import LeanMachineLearning.SpinGlasses.Talagrand.OverlapCLT.HigherOrderCavity.SKCavityHigherOrder
import LeanMachineLearning.SpinGlasses.Talagrand.OverlapSecondMoments.SKCovarianceRows
import LeanMachineLearning.SpinGlasses.Talagrand.SKModel.FixedPoint

/-!
# The higher-order pair expansion (Talagrand's Lemma 1.10.2)

The second-order cavity expansion evaluates the derivative by Lemma 1.8.2. Each old-spin
average in its signed replica sum is then replaced by the full average, with one additional
centered overlap factor. The factors are finite linear combinations of truncated overlaps, as in the
extension following Eq. (1.300). The coefficients are fixed before the system size; the replica
labels may vary with it. The constants precede the system size.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset
open scoped BigOperators Real Matrix

namespace SpinGlasses

/-- **Lemma 1.10.2, Eq. (1.300), for products of finite linear combinations.** For a product `f⁻`
of `k` linear combinations of truncated centered overlaps, the average of `f⁻ (ε_x ε_y - q)` is the
signed sum over the replica pairs of the derivative at the decoupled endpoint, up to
`C / (N+1)^((k+2)/2)`. The right-hand side uses the full SK measure with two additional replicas,
not the old-spin measure. -/
theorem sk_cavity_pair_lincomb_expansion_uniform
    {Θ : Set (ℝ × ℝ × ℝ)} (hΘ : IsUniformlyReplicaSymmetric Θ)
    (n : ℕ) {κ : Type*} [Fintype κ] {x y : Fin n} (hxy : x ≠ y)
    {ι : κ → Type*} [∀ j, Fintype (ι j)] (c : ∀ j, ι j → ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (β h q qhat : ℝ), (β, h, q) ∈ Θ →
      ∫ t : ℝ, Real.tanh (β * t * Real.sqrt q + h) ^ 4 ∂gaussianReal 0 1 = qhat →
      ∀ (N : ℕ) (a b : ∀ j, ι j → Fin n), (∀ j i, a j i ≠ b j i) →
      ∀ F : (Fin n → Fin N → ℤˣ) → ℝ, (∀ ρ, F ρ = ∏ j : κ, ∑ i : ι j,
        c j i * ((N + 1 : ℝ)⁻¹ * ((fun v : Fin N => (ρ (a j i) v : ℝ)) ⬝ᵥ
          fun v : Fin N => (ρ (b j i) v : ℝ)) - q)) →
    |(∫ g, ∫ σ : Fin n → Fin (N + 1) → ℤˣ, F (fun r i => σ r i.castSucc) *
          ((σ x (Fin.last N) : ℝ) * (σ y (Fin.last N) : ℝ) - q)
        ∂(Measure.pi fun _ : Fin n => Measure.count.tilted ((skEnergy% N β h) g))
        ∂(Measure.pi fun _ : FinPairs (N + 1) => gaussianReal 0 1)) -
      ∑ j : SKCavityReplicaPair n, skCavityReplicaPairWeight n j *
        (skCavityBCoef β q qhat (skCavityReplicaPairCoincidences x y j) *
          ∫ g, ∫ σ : Option (Option (Fin n)) → Fin (N + 1) → ℤˣ,
            F (fun r i => σ (some (some r)) i.castSucc) * ((N + 1 : ℝ)⁻¹ *
              ((fun i : Fin N => (σ (skCavityReplicaPairMap j).1 i.castSucc : ℝ)) ⬝ᵥ
                fun i : Fin N => (σ (skCavityReplicaPairMap j).2 i.castSucc : ℝ)) - q)
          ∂(Measure.pi fun _ : Option (Option (Fin n)) =>
            Measure.count.tilted ((skEnergy% N β h) g))
          ∂(Measure.pi fun _ : FinPairs (N + 1) => gaussianReal 0 1))| ≤
      C / ((N : ℝ) + 1) ^ (((Fintype.card κ + 2 : ℕ) : ℝ) / 2) := by
  obtain ⟨H, hH0, hH⟩ := sk_cavity_lincomb_sq_le_finset hΘ univ 2 c
  obtain ⟨C₀, hC₀0, hC₀⟩ :=
    sk_cavity_expansion_of_sq_le_uniform hΘ n (Fintype.card κ) H hH0.le
  let _ (j : Option κ) : Fintype (j.elim PUnit ι) :=
    j.rec PUnit.fintype fun j => (inferInstance : Fintype (ι j))
  obtain ⟨C₁, hC₁0, hC₁⟩ := sk_cavity_lincomb_old_spin_compare_uniform hΘ
    (R := Option (Option (Fin n))) univ (ι := fun j => j.elim PUnit ι) fun
      | none => fun _ => 1
      | some j => c j
  obtain ⟨A₀, hA₀, hbd⟩ := hΘ.exists_bound
  have hA₀0 : 0 < A₀ := one_pos.trans_le hA₀
  refine ⟨C₀ + (∑ j, |skCavityReplicaPairWeight n j|) * (A₀ * C₁), by positivity, ?_⟩
  intro β h q qhat hx hhat N a b hab F hF
  have hfix := hΘ.fixedPoint hx
  have hq := fixedPoint_mem_Icc hfix
  have ht := (hC₀ β h q hx N (fun σ => F (fun r i => σ r i.castSucc) *
    ((σ x (Fin.last N) : ℝ) * (σ y (Fin.last N) : ℝ) - q)) (by
      simpa only [hF, card_univ, mul_comm (_ - q) (∏ _, _)] using
        hH β h q hx N n a b (fun j _ => hab j) _
          fun σ => Int.abs_units_cast_mul_sub_le_two _ _ hq) _ _ rfl rfl).2
  have hz := sk_cavity_decoupled_pair_zero N β q h
    ((integral_tanh_pow_mul_z_sqrt_eq β q h 2).trans hfix) hxy F
  have hl := sk_cavity_deriv_zero_pair N n β q h hfix qhat
    ((integral_tanh_pow_mul_z_sqrt_eq β q h 4).symm.trans hhat) hxy F
  rw [hz, hl, sub_zero] at ht
  obtain rfl : (fun ρ => _) = F := (funext hF).symm
  have hv (j : SKCavityReplicaPair n) := hC₁ β h q hx N
    (fun | none => fun _ => (skCavityReplicaPairMap j).1 | some k => fun i => some (some (a k i)))
    (fun | none => fun _ => (skCavityReplicaPairMap j).2 | some k => fun i => some (some (b k i)))
    (fun
      | none, _, _ => skCavityReplicaPair_ne j
      | some k, _, i => by simpa using hab k i) _ fun _ => rfl
  have hs := abs_sum_skCavityBCoef_mul_sub_le (β := β) (qhat := qhat) hq
    (hhat ▸ integral_tanh_pow_mem_Icc (by decide) _) x y fun j => (abs_sub_comm _ _).trans_le (hv j)
  have h1 (z : ℝ) : ∑ _i : (none : Option κ).elim PUnit ι, z = z :=
    Fintype.sum_unique fun _ : PUnit => z
  simp only [Fintype.prod_option, card_univ, Fintype.card_option, h1, one_mul,
    mul_comm (_ - q) (∏ _, _), add_assoc, one_add_one_eq_two] at hs
  refine (abs_sub_le _ _ _).trans ((add_le_add ht hs).trans ?_)
  rw [add_div, mul_div_assoc, mul_div_assoc]
  gcongr
  exact (hbd hx).1

end SpinGlasses
