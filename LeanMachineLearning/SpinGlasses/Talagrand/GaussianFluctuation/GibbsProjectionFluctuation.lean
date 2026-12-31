/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Talagrand.GaussianFluctuation.GaussianProjectionPath
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Replica.CenteredReplica
import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaMarginal
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.FiniteTilted
public import Mathlib.MeasureTheory.Measure.Tilted

/-!
# The general Gibbs fluctuation principle (Talagrand, Theorem 1.7.11): Gibbs-side algebra

This file contains the finite-sum and replica bookkeeping behind Theorem 1.7.11, independent of
any model.  For a Gibbs measure `count.tilted f` on a finite configuration space, a vector field
`u : α → ℝ^N` (in the application `u a i = (ξ_i(a) - ⟨ξ_i⟩) / √N` for observables `ξ_i`) with Gibbs
mean zero gives replica data `u(σ_l)` whose Gram entries are
`T_{l k} = u(σ_l) ⬝ u(σ_k) - v² δ_{l k}`.

## Main declarations

* `SpinGlasses.exists_of_pairCount_eq_one`: a replica occurring once in a list of pairs.
* `SpinGlasses.integral_pairProd_centered_eq_zero`: **parity vanishing**: the replica average
  (for any probability measure on a finite set, in particular a Gibbs measure) of a product of
  Gram entries in which some replica occurs exactly once is `0`.
* `SpinGlasses.integral_projSum_centered_zero_eq_zero`: vanishing of the Gibbs average of the
  projection path functional at `s = 0` for `r < m`.

## References

* M. Talagrand, *Spin Glasses: A Challenge for Mathematicians*, Vol. I, Theorem 1.7.11.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset

namespace SpinGlasses

section Parity

variable {m r : ℕ}

/-- If a replica occurs exactly once in a list of pairs, it sits in one pair with a different
replica and in no other pair. -/
theorem exists_of_pairCount_eq_one (p : Fin r → Fin m × Fin m) (ℓ : Fin m)
    (h : pairCount p ℓ = 1) :
    ∃ (i₀ : Fin r) (ℓ' : Fin m), ℓ' ≠ ℓ ∧ (p i₀ = (ℓ, ℓ') ∨ p i₀ = (ℓ', ℓ)) ∧
      ∀ i, i ≠ i₀ → (p i).1 ≠ ℓ ∧ (p i).2 ≠ ℓ := by
  set t : Fin r → ℕ := fun i => (if (p i).1 = ℓ then 1 else 0) + (if (p i).2 = ℓ then 1 else 0)
    with ht
  have hsum : ∑ i, t i = 1 := h
  obtain ⟨i₀, -, hi₀⟩ : ∃ i₀ ∈ (Finset.univ : Finset (Fin r)), t i₀ ≠ 0 := by
    by_contra hcon
    push Not at hcon
    simp [Finset.sum_eq_zero fun i hi => hcon i hi] at hsum
  have hle : t i₀ ≤ 1 := hsum ▸ Finset.single_le_sum (f := t) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ i₀)
  have hone : t i₀ = 1 := by omega
  have hrest : ∀ i, i ≠ i₀ → t i = 0 := by
    intro i hi
    have := Finset.sum_erase_add (s := (Finset.univ : Finset (Fin r))) t (Finset.mem_univ i₀)
    have h0 : ∑ j ∈ Finset.univ.erase i₀, t j = 0 := by omega
    exact (Finset.sum_eq_zero_iff.1 h0) i (Finset.mem_erase.2 ⟨hi, Finset.mem_univ i⟩)
  refine ⟨i₀, ?_⟩
  by_cases h1 : (p i₀).1 = ℓ
  · have h2 : (p i₀).2 ≠ ℓ := by
      intro h2; simp [ht, h1, h2] at hone
    refine ⟨(p i₀).2, h2, Or.inl (Prod.ext h1 rfl), fun i hi => ?_⟩
    have := hrest i hi
    simp only [ht] at this
    constructor <;> intro hh <;> simp [hh] at this
  · have h2 : (p i₀).2 = ℓ := by
      by_contra h2; simp [ht, h1, h2] at hone
    refine ⟨(p i₀).1, h1, Or.inr (Prod.ext rfl h2), fun i hi => ?_⟩
    have := hrest i hi
    simp only [ht] at this
    constructor <;> intro hh <;> simp [hh] at this

end Parity


section CenteredObservable

variable {α : Type*} [Fintype α] [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α]
  {N : ℕ} (u : α → Fin N → ℝ)

omit [Fintype α] in
/-- The centered scaled observable `u a j = N^{-1/2} (ξ_j(a) - ⟨ξ_j⟩)` has Gibbs mean zero. -/
theorem integral_centered_eq_zero [Finite α] (ξ : Fin N → α → ℝ) (f : α → ℝ)
    (hu : ∀ a j, u a j = (Real.sqrt N)⁻¹ * (ξ j a - ∫ b, ξ j b ∂(Measure.count.tilted f)))
    (j : Fin N) : ∫ a, u a j ∂(Measure.count.tilted f) = 0 := by
  have := Fintype.ofFinite α
  simp_rw [hu]
  rw [integral_const_mul, integral_sub Integrable.of_finite (integrable_const _)]
  simp

omit [Fintype α] [Nonempty α] in
/-- **Parity vanishing (the replica-centering step of Theorem 1.7.11).**  If a replica occurs
exactly once in a list of pairs, the average of the product of the corresponding Gram entries
under `m` independent replicas of a probability measure `μ` on a finite set vanishes, because
every entry is linear in the replica data `u` and `∫ u dμ = 0`. -/
theorem integral_pairProd_centered_eq_zero [Finite α] (μ : Measure α) [IsProbabilityMeasure μ]
    (hu : ∀ j, ∫ a, u a j ∂μ = 0) (v : ℝ) {m r : ℕ}
    (p : Fin r → Fin m × Fin m) (ℓ : Fin m) (hℓ : pairCount p ℓ = 1) :
    ∫ σ : Fin m → α,
      ∏ i, (u (σ (p i).1) ⬝ᵥ u (σ (p i).2) - if (p i).1 = (p i).2 then v ^ 2 else 0)
      ∂(Measure.pi fun _ : Fin m => μ) = 0 := by
  obtain ⟨i₀, ℓ', hne, hp, hrest⟩ := exists_of_pairCount_eq_one p ℓ hℓ
  let H : (Fin m → α) → ℝ := fun σ =>
    ∏ i ∈ Finset.univ.erase i₀,
      (u (σ (p i).1) ⬝ᵥ u (σ (p i).2) - if (p i).1 = (p i).2 then v ^ 2 else 0)
  have hmain : ∀ σ : Fin m → α,
      (∏ i, (u (σ (p i).1) ⬝ᵥ u (σ (p i).2) - if (p i).1 = (p i).2 then v ^ 2 else 0)) =
      H σ * ∑ j, u (σ ℓ) j * u (σ ℓ') j := fun σ => by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀), mul_comm]
    congr 1
    rcases hp with hp | hp
    · rw [hp]
      simp only [dotProduct, ite_eq_right (Ne.symm hne), sub_zero]
    · rw [hp]
      simp only [dotProduct, ite_eq_right hne, sub_zero]
      exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  simp_rw [hmain]
  refine integral_pi_centered_replica_eq_zero μ ℓ Finset.univ (fun j a => u a j)
    (fun j _ => hu j) H (fun j σ => u (σ ℓ') j) (fun σ a => ?_) (fun j _ σ a => ?_)
    (fun j _ => Integrable.of_finite)
  · refine Finset.prod_congr rfl fun i hi => ?_
    have hi' := hrest i (Finset.ne_of_mem_erase hi)
    simp only [dotProduct, Function.update_of_ne hi'.1, Function.update_of_ne hi'.2]
  · simp only [Function.update_of_ne hne]

omit [Fintype α] [Nonempty α] in
/-- At s = 0, the Gibbs average of the path functional vanishes for any `r < m`, by parity
vanishing and Gaussian vanishing. -/
theorem integral_projSum_centered_zero_eq_zero [Finite α] {m r : ℕ} (V : ℝ → ℝ) (hV : ExpTame V)
    (hr : r < m) (f : α → ℝ)
    (hu : ∀ j, ∫ a, u a j ∂(Measure.count.tilted f) = 0) (v : ℝ)
    (hV0 : ∫ t, V (v * t) ∂(gaussianReal 0 1) = 0) :
    ∫ σ : Fin m → α, projSum V (fun l => u (σ l)) v r 0
      ∂(Measure.pi fun _ : Fin m => Measure.count.tilted f) = 0 := by
  have hm : 0 < m := by omega
  have := Fintype.ofFinite α
  have hterm : ∀ σ : Fin m → α, projSum V (fun l => u (σ l)) v r 0 =
      ∑ p : Fin r → Fin m × Fin m,
        (∏ j, (u (σ (p j).1) ⬝ᵥ u (σ (p j).2) - if (p j).1 = (p j).2 then v ^ 2 else 0)) *
        ∫ ξ' : Fin m → ℝ, ∏ ℓ, deriv^[(pairCount p) ℓ] V ((v * ξ' ℓ))
          ∂(Measure.pi fun _ : Fin m => gaussianReal 0 1) := fun σ => by
    simp only [projSum_def]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [integral_derivProd_projPath_zero]
  simp_rw [hterm]
  rw [integral_finsetSum _ fun p _ => Integrable.of_finite]
  refine Finset.sum_eq_zero fun p _ => ?_
  rw [integral_mul_const]
  obtain ⟨ℓ, h0 | h1⟩ := exists_pairCount_le_one_of_lt p hr
  · have hz := hV.integral_derivProd_projPath_zero_eq_zero hm
      (fun (_ : Fin m) (_ : Fin N) => (0 : ℝ)) v (pairCount p) ℓ h0 hV0
    rw [integral_derivProd_projPath_zero] at hz
    rw [hz, mul_zero]
  · rcases isEmpty_or_nonempty α with hα | hα
    · have : IsEmpty (Fin m → α) := ⟨fun σ => hα.elim (σ ⟨0, hm⟩)⟩
      rw [integral_of_isEmpty, zero_mul]
    · rw [integral_pairProd_centered_eq_zero u _ hu v p ℓ h1, zero_mul]

end CenteredObservable


end SpinGlasses
