/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.SpinGlasses.Talagrand.SKModel.Notation
import LeanMachineLearning.SpinGlasses.Talagrand.OverlapCLT.Global.SKOverlapCLTGlobalInterface
import LeanMachineLearning.SpinGlasses.Talagrand.OverlapCLT.Global.SKOverlapCLTGlobalStep
import LeanMachineLearning.SpinGlasses.Talagrand.OverlapCLT.Contractions.SKOverlapCLTTermI
import LeanMachineLearning.SpinGlasses.Talagrand.OverlapSecondMoments.SKCavityCovariance
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.AddPowEstimates
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Moment.SqSub
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.FiniteTilted
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Units
public import LeanMachineLearning.SpinGlasses.Talagrand.OverlapCLT.ReplicaSymmetricParameters
import LeanMachineLearning.ForMathlib.Data.Fintype.SumEquivExtend
import LeanMachineLearning.ForMathlib.Data.Int.Order.Units
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Replica.ReplicaOverlaps
import LeanMachineLearning.SpinGlasses.Talagrand.OverlapCLT.Contractions.SKOverlapCLTComparison
import LeanMachineLearning.SpinGlasses.Talagrand.SKModel.FixedPoint

/-!
# Term I for the global factors (Talagrand, Eq. (1.326))

The sum of the corrections `(N+1)⁻¹ ∑_u ν(ξ e_u ∏_{w ≠ p,u} U_w⁻)` of the last-site expansion of
`SKOverlapCLTGlobalStep.lean` equals `(k-1)/(N+1) (q̂ - q²) ν(T^{k-2})` up to `O(k+1)`. Each term
contracts the last-site factor `(ε^x ε^y - q) ε^{a_u} ε^{b_u}`, a product over four distinct
replicas, to the decoupled value `q̂ - q²`; the truncated products are then replaced by the full
ones, whose average is `𝔼 T^{k-2}` by the exact integration of the replicas.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset
open scoped BigOperators Real Matrix

namespace SpinGlasses

/-- **A single term of the sum in Eq. (1.326).** -/
theorem sk_global_termI_term_uniform {Θ : Set (ℝ × ℝ × ℝ)} (hΘ : IsUniformlyReplicaSymmetric Θ)
    {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ} (e : V ⊕ V ≃ Fin n) (p : V) (u : {u // u ≠ p}) :
    ∃ C : ℝ, 0 < C ∧ ∀ (β h q qh : ℝ), (β, h, q) ∈ Θ →
      ∫ t : ℝ, Real.tanh (β * t * Real.sqrt q + h) ^ 4 ∂gaussianReal 0 1 = qh → ∀ N : ℕ,
      ∀ ν : ((Fin n → Fin (N + 1) → ℤˣ) → ℝ) → ℝ, skReplicaAverage% N β h ν n →
    |ν (fun σ => (((σ (e (.inl p)) (Fin.last N) : ℝ) * (σ (e (.inr p)) (Fin.last N) : ℝ)) - q) *
          (((σ (e (.inl u.val)) (Fin.last N) : ℝ) * (σ (e (.inr u.val)) (Fin.last N) : ℝ)) *
            ∏ w ∈ Finset.univ.erase u, ((N + 1 : ℝ)⁻¹ * ∑ v : Fin N,
              (σ (e (.inl w.val)) v.castSucc : ℝ) * (σ (e (.inr w.val)) v.castSucc : ℝ) - q))) -
      (qh - q ^ 2) * ν (fun σ => ∏ w ∈ Finset.univ.erase u, ((N + 1 : ℝ)⁻¹ * ∑ v : Fin (N + 1),
          (σ (e (.inl w.val)) v : ℝ) * (σ (e (.inr w.val)) v : ℝ) - q))| ≤
      C / ((N : ℝ) + 1) ^ (((Fintype.card V - 2 + 1 : ℕ) : ℝ) / 2) := by
  obtain ⟨C₀, hC₀0, hC₀⟩ := sk_cavity_prod_contraction_compare hΘ (R := Fin n)
    (univ.erase u) (ι := fun _ => Unit) (fun _ _ => (1 : ℝ))
  obtain ⟨C₁, hC₁0, hC₁⟩ := sk_overlap_prod_full_sub_truncated_uniform hΘ
    (κ := ↥(univ.erase u)) (ι := fun _ => Unit) (fun _ _ => (1 : ℝ))
  refine ⟨C₀ + 2 * C₁, by positivity, fun β h q qh hx hqh N ν hν => ?_⟩
  have hfix := hΘ.fixedPoint hx
  have hq : q ∈ Set.Icc (0 : ℝ) 1 := fixedPoint_mem_Icc hfix
  have hcoef : |qh - q ^ 2| ≤ 2 := le_trans (by
    simpa [skCavityBUnscaled_def] using
      abs_skCavityBUnscaled_le hq (hqh ▸ integral_tanh_pow_mem_Icc (by decide) _) 0) one_le_two
  have hexact := sk_cavity_decoupled_endpoint_pair_cov N β q h hfix qh
    ((integral_tanh_pow_mul_z_sqrt_eq β q h 4).symm.trans hqh) (x := e (.inl p)) (y := e (.inr p))
    (a := e (.inl u.val)) (b := e (.inr u.val)) (by simp) (by simp)
    fun ρ => ∏ j ∈ univ.erase u, ∑ _i : Unit, (1 : ℝ) * ((N + 1 : ℝ)⁻¹ *
      ((fun v : Fin N => (ρ (e (.inl j.val)) v : ℝ)) ⬝ᵥ
        fun v : Fin N => (ρ (e (.inr j.val)) v : ℝ)) - q)
  rw [show skCavityCoincidences (e (.inl p)) (e (.inr p)) (e (.inl u.val)) (e (.inr u.val)) = 0 by
      simp [skCavityCoincidences_def, u.property.symm],
    show skCavityBUnscaled q qh 0 = qh - q ^ 2 by simp [skCavityBUnscaled_def]] at hexact
  have htrunc := hC₀ β h q hx N _ _ (fun _ _ _ => by simp) (fun ε =>
    (((ε (e (.inl p)) : ℝ) * (ε (e (.inr p)) : ℝ)) - q) *
      ((ε (e (.inl u.val)) : ℝ) * (ε (e (.inr u.val)) : ℝ))) (fun ε => by
    rw [← mul_assoc, Int.abs_mul_units_cast_mul_units_cast]
    exact (Int.abs_units_cast_mul_sub_le_two _ _ hq).trans (by norm_num)) _ hcoef
    _ (fun _ => rfl) ν hν hexact
  have hfull := hC₁ β h q hx N (Fin n) (fun j _ => e (.inl j.val.val))
    (fun j _ => e (.inr j.val.val)) (fun _ _ => by simp) _ rfl _ _ (fun _ _ => rfl) fun _ _ => rfl
  rw [← hν, ← hν] at hfull
  have hcard : (univ.erase u).card = Fintype.card V - 2 := by
    rw [card_erase_of_mem (mem_univ u), card_univ, show Fintype.card {v // v ≠ p} = _ from
      Set.card_ne_eq p, Nat.sub_sub]
  simp only [univ_unique, sum_singleton, one_mul, dotProduct, hcard,
    fun (σ : Fin n → Fin (N + 1) → ℤˣ) => mul_rotate' (∏ j ∈ univ.erase u, ((N + 1 : ℝ)⁻¹ *
      ∑ v : Fin N, (σ (e (.inl j.val)) v.castSucc : ℝ) * (σ (e (.inr j.val)) v.castSucc : ℝ) - q))]
    at htrunc
  simp only [univ_unique, sum_singleton, one_mul, Fintype.card_coe, hcard,
    fun σ : Fin n → Fin (N + 1) → ℤˣ => prod_coe_sort (univ.erase u) fun j => (N + 1 : ℝ)⁻¹ *
      ∑ v, (σ (e (.inl j.val)) v : ℝ) * (σ (e (.inr j.val)) v : ℝ) - q,
    fun σ : Fin n → Fin (N + 1) → ℤˣ => prod_coe_sort (univ.erase u) fun j => (N + 1 : ℝ)⁻¹ *
      ∑ v : Fin N, (σ (e (.inl j.val)) v.castSucc : ℝ) * (σ (e (.inr j.val)) v.castSucc : ℝ) - q]
    at hfull
  refine (abs_sub_le _ _ _).trans ((add_le_add htrunc ?_).trans_eq (add_div _ _ _).symm)
  rw [← mul_sub, abs_mul, mul_div_assoc]
  exact mul_le_mul hcoef ((abs_sub_comm _ _).trans_le hfull) (abs_nonneg _) zero_le_two

/-- **The average of a product of block overlaps is a power of `T`.** -/
theorem sk_global_blocks_moment {ι : Type*} {n : ℕ} (ca da : ι → Fin n)
    (hinj : Function.Injective (Sum.elim ca da : ι ⊕ ι → Fin n)) (W : Finset ι)
    (N : ℕ) (β h q : ℝ) (bmean : (FinPairs (N + 1) → ℝ) → Fin (N + 1) → ℝ)
    (hb : ∀ g i, bmean g i = ∫ σ : Fin (N + 1) → ℤˣ, (σ i : ℝ)
      ∂(Measure.count.tilted ((skEnergy% N β h) g))) :
    (∫ g, ∫ σ : Fin n → Fin (N + 1) → ℤˣ, ∏ w ∈ W, ((N + 1 : ℝ)⁻¹ * ∑ v : Fin (N + 1),
        (σ (ca w) v : ℝ) * (σ (da w) v : ℝ) - q)
      ∂(Measure.pi fun _ : Fin n => Measure.count.tilted ((skEnergy% N β h) g))
      ∂(Measure.pi fun _ : FinPairs (N + 1) => gaussianReal 0 1)) =
      ∫ g, ((N + 1 : ℝ)⁻¹ * ∑ i, bmean g i * bmean g i - q) ^ W.card
        ∂(Measure.pi fun _ : FinPairs (N + 1) => gaussianReal 0 1) := by
  refine integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)
  have := integral_pi_prod_overlap_blocks _
    (fun (σ : Fin (N + 1) → ℤˣ) i => (σ i : ℝ)) (bmean g) (fun i => (hb g i).symm) ((N + 1 : ℝ)⁻¹) q
    (fun ρ a a' => ((N + 1 : ℝ)⁻¹ * ∑ i, (ρ a i : ℝ) * (ρ a' i : ℝ)) - q) (fun _ _ _ => rfl)
    ((N + 1 : ℝ)⁻¹ * ∑ i, bmean g i * bmean g i - q) rfl ca da hinj W (fun _ => 1)
    (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl)
  simpa using this

/-- **Term I of Eq. (1.325) (Eq. (1.326)).** -/
theorem sk_global_termI_uniform {Θ : Set (ℝ × ℝ × ℝ)} (hΘ : IsUniformlyReplicaSymmetric Θ)
    {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ} (e : V ⊕ V ≃ Fin n) (p : V) :
    ∃ C : ℝ, 0 < C ∧ ∀ (β h q qh : ℝ), (β, h, q) ∈ Θ →
      ∫ t : ℝ, Real.tanh (β * t * Real.sqrt q + h) ^ 4 ∂gaussianReal 0 1 = qh → ∀ N : ℕ,
      ∀ ν : ((Fin n → Fin (N + 1) → ℤˣ) → ℝ) → ℝ, skReplicaAverage% N β h ν n →
      ∀ bmean : (FinPairs (N + 1) → ℝ) → Fin (N + 1) → ℝ,
      (∀ g i, bmean g i = ∫ σ : Fin (N + 1) → ℤˣ, (σ i : ℝ)
        ∂(Measure.count.tilted ((skEnergy% N β h) g))) →
    |(N + 1 : ℝ)⁻¹ * ∑ u : {u // u ≠ p}, ν (fun σ =>
          (((σ (e (.inl p)) (Fin.last N) : ℝ) * (σ (e (.inr p)) (Fin.last N) : ℝ)) - q) *
            (((σ (e (.inl u.val)) (Fin.last N) : ℝ) * (σ (e (.inr u.val)) (Fin.last N) : ℝ)) *
              ∏ w ∈ Finset.univ.erase u, ((N + 1 : ℝ)⁻¹ * ∑ v : Fin N,
                (σ (e (.inl w.val)) v.castSucc : ℝ) * (σ (e (.inr w.val)) v.castSucc : ℝ) - q))) -
      (((Fintype.card V - 1 : ℕ) : ℝ) * (qh - q ^ 2) / (N + 1 : ℝ)) *
        ∫ g, ((N + 1 : ℝ)⁻¹ * ∑ i, bmean g i * bmean g i - q) ^ (Fintype.card V - 2)
          ∂(Measure.pi fun _ : FinPairs (N + 1) => gaussianReal 0 1)| ≤
      C / ((N : ℝ) + 1) ^ (((Fintype.card V + 1 : ℕ) : ℝ) / 2) := by
  choose C hC0 hC using fun u : {u // u ≠ p} => sk_global_termI_term_uniform hΘ e p u
  refine ⟨(∑ u, C u) + 1, add_pos_of_nonneg_of_pos (sum_nonneg fun u _ => (hC0 u).le) one_pos,
    fun β h q qh hx hqh N ν hν bmean hb => ?_⟩
  have hcard : Fintype.card {u : V // u ≠ p} = Fintype.card V - 1 := Set.card_ne_eq p
  have ht := fun u => hC u β h q qh hx hqh N ν hν
  simp only [fun u => (hν _).trans (sk_global_blocks_moment (fun w : {u // u ≠ p} => e (.inl w.val))
    (fun w : {u // u ≠ p} => e (.inr w.val)) (e.injective.sumElim_subtype_val _)
    (univ.erase u) N β h q bmean hb), card_erase_of_mem (mem_univ _), card_univ, hcard,
    Nat.sub_sub] at ht
  rcases Nat.lt_or_ge 1 (Fintype.card V) with hV | hV
  swap
  · have : IsEmpty {u : V // u ≠ p} := Fintype.card_eq_zero_iff.1 (by omega)
    simp only [univ_eq_empty, sum_empty, mul_zero, zero_add, show Fintype.card V - 1 = 0 by omega,
      Nat.cast_zero, zero_mul, zero_div, sub_zero, abs_zero]
    positivity
  have hsum := abs_inv_succ_mul_sum_sub_le _ _ C (Fintype.card V - 2) N ht
  simp only [sum_const, card_univ, hcard, nsmul_eq_mul,
    show Fintype.card V - 2 + 3 = Fintype.card V + 1 by omega] at hsum
  refine (le_of_eq ?_).trans (hsum.trans (div_le_div_of_nonneg_right (by linarith) (by positivity)))
  congr 2
  ring

end SpinGlasses
