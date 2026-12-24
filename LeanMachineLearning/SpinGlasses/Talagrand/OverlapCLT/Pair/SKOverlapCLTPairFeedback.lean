/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Talagrand.SKModel.Notation
public import LeanMachineLearning.SpinGlasses.Talagrand.OverlapCLT.HigherOrderCavity.SKCavityHigherOrderCorollary
public import LeanMachineLearning.SpinGlasses.Talagrand.OverlapCLT.Contractions.SKOverlapCLTTermIMultiplicity
public import LeanMachineLearning.SpinGlasses.Talagrand.OverlapCLT.Contractions.SKOverlapCLTComparison

/-!
# The leading pair-factor feedback before Talagrand's Eq. (1.313)

The source's fresh-factor product is transported to `Fin` once, so that Corollary 1.10.3
applies directly. The resulting average is transported back to the original replica type.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset
open scoped BigOperators Real Matrix

namespace SpinGlasses

/-- **The product of the fresh factors other than `p` as a product over `Fin`** of linear
combinations of centered overlaps. The pairs of replicas are distinct, and they do not contain the
last fresh replica of the factor `p`. The coefficients do not depend on the size or on `q`. -/
theorem exists_fin_prod_sum_eq_prod_erase_fresh_overlap {R J : Type*} [Fintype J] [DecidableEq J]
    (L S : J → Bool) (p : J) (a b : J → R) (hab : ∀ j, L j = true → S j = true → a j ≠ b j) :
    ∃ (A B : Fin (Finset.univ.erase p).card → Bool × Bool → R ⊕ (J ⊕ J))
      (c : Fin (Finset.univ.erase p).card → Bool × Bool → ℝ), (∀ j i, A j i ≠ B j i) ∧
      (∀ j i, A j i ≠ .inr (.inr p) ∧ B j i ≠ .inr (.inr p)) ∧
      ∀ (N : ℕ) (q : ℝ) (ρ : R ⊕ (J ⊕ J) → Fin N → ℤˣ),
        ∏ j, ∑ i, c j i * ((N + 1 : ℝ)⁻¹ * ((fun v : Fin N => (ρ (A j i) v : ℝ)) ⬝ᵥ
          fun v : Fin N => (ρ (B j i) v : ℝ)) - q) =
        ∏ j ∈ Finset.univ.erase p, (skReplicaOverlapStat% N N q L S a b) j ρ := by
  let f := (Finset.univ.erase p).equivFin
  refine ⟨fun j i => if L (f.symm j) && i.1 then .inl (a (f.symm j)) else .inr (.inl (f.symm j)),
    fun j i => if S (f.symm j) && i.2 then .inl (b (f.symm j)) else .inr (.inr (f.symm j)),
    fun j i => (if L (f.symm j) then if i.1 then 1 else -1 else if i.1 then 1 else 0) *
      (if S (f.symm j) then if i.2 then 1 else -1 else if i.2 then 1 else 0),
    fun j i => flagged_pair_ne _ _ _ _ _ (hab _) i, fun j i => ⟨?_, ?_⟩, fun N q ρ => ?_⟩
  · beta_reduce
    split_ifs <;> simp
  · have hjp : (f.symm j).val ≠ p := Finset.ne_of_mem_erase (f.symm j).property
    beta_reduce
    split_ifs <;> simp [hjp]
  · rw [← Finset.prod_coe_sort (Finset.univ.erase p), ← Equiv.prod_comp f.symm]
    refine Finset.prod_congr rfl fun j _ => ?_
    simpa only [dotProduct] using Finset.sum_centered_pairs_eq_fresh_overlap
      (fun (s : Fin N → ℤˣ) (v : Fin N) => (s v : ℝ)) ρ (a (f.symm j)) (b (f.symm j))
      (f.symm j : J) (L (f.symm j)) (S (f.symm j)) (N + 1 : ℝ)⁻¹ q

/-- **The leading rectangular term immediately before Eq. (1.313).** All factors are
explicit fresh-overlap kernels. The constant precedes the model parameters and site count
on `Θ`; the original factor labels are fixed. -/
theorem sk_cavity_fresh_pair_feedback_uniform
    {Θ : Set (ℝ × ℝ × ℝ)} (hΘ : IsUniformlyReplicaSymmetric Θ)
    {R J : Type*} [Fintype R] [LinearOrder R] [Fintype J] [DecidableEq J]
    (L S : J → Bool) (p : J) (hLp : L p = true) (hSp : S p = true)
    (a b : J → R) (hord : ∀ j, L j = true → S j = true → a j < b j) :
    ∃ C : ℝ, 0 < C ∧ ∀ (β h q : ℝ),
      (β, h, q) ∈ Θ → ∀ N : ℕ,
    let Esk : (FinPairs (N + 1) → ℝ) → (Fin (N + 1) → ℤˣ) → ℝ := (skEnergy% N β h)
    let V : J → ((R ⊕ (J ⊕ J)) → Fin N → ℤˣ) → ℝ := skReplicaOverlapStat% N N q L S a b
    let ep : J → (R ⊕ (J ⊕ J) → ℤˣ) → ℝ := fun j ε =>
      (if L j then (ε (.inl (a j)) : ℝ) - (ε (.inr (.inl j)) : ℝ)
        else (ε (.inr (.inl j)) : ℝ)) *
      (if S j then (ε (.inl (b j)) : ℝ) - (ε (.inr (.inr j)) : ℝ)
        else (ε (.inr (.inr j)) : ℝ))
    let ν : (((R ⊕ (J ⊕ J)) → Fin (N + 1) → ℤˣ) → ℝ) → ℝ := fun f =>
      ∫ g, ∫ σ, f σ
        ∂(Measure.pi fun _ : R ⊕ (J ⊕ J) => Measure.count.tilted (Esk g))
        ∂(Measure.pi fun _ : FinPairs (N + 1) => gaussianReal 0 1)
    let α : ℝ := (∫ t : ℝ, Real.tanh (β * t * Real.sqrt q + h) ^ 4
      ∂gaussianReal 0 1) - 2 * q + 1
    |ν (fun σ => (∏ j ∈ Finset.univ.erase p, V j (fun r v => σ r v.castSucc)) *
        ep p (fun r => σ r (Fin.last N))) -
      β ^ 2 * α * ν (fun σ => ∏ j, V j (fun r v => σ r v.castSucc))| ≤
      C / ((N : ℝ) + 1) ^ (((Fintype.card J + 1 : ℕ) : ℝ) / 2) := by
  let Q := R ⊕ (J ⊕ J)
  let e : Q ≃ Fin (Fintype.card Q) := Fintype.equivFin Q
  obtain ⟨A, B, c, hAB, -, hF⟩ := exists_fin_prod_sum_eq_prod_erase_fresh_overlap L S p a b
    fun j hL hS => ne_of_lt (hord j hL hS)
  have h13 : e (.inl (a p)) ≠ e (.inl (b p)) :=
    e.injective.ne (Sum.inl_injective.ne (ne_of_lt (hord p hLp hSp)))
  obtain ⟨C, hC0, hC⟩ := sk_cavity_rect_lincomb_expansion_uniform hΘ
    (Fintype.card Q) (Finset.univ.erase p).card
    (i₁ := e (.inl (a p))) (i₂ := e (.inr (.inl p)))
    (j₁ := e (.inl (b p))) (j₂ := e (.inr (.inr p)))
    (e.injective.ne (by simp)) h13 (e.injective.ne (by simp))
    (e.injective.ne (by simp))
    (e.injective.ne (by intro h; cases h))
    c
  refine ⟨C, hC0, ?_⟩
  intro β h q hx N Esk V ep ν α
  let qhat := ∫ t : ℝ, Real.tanh (β * t * Real.sqrt q + h) ^ 4 ∂gaussianReal 0 1
  have hqhat : ∫ t : ℝ, Real.tanh (β * Real.sqrt q * t + h) ^ 4
      ∂gaussianReal 0 1 = qhat :=
    (integral_tanh_pow_mul_z_sqrt_eq β q h 4).symm
  have hrect (ρ : Q → Fin N → ℤˣ) :
      (N + 1 : ℝ)⁻¹ * ((fun i : Fin N => (ρ (.inl (a p)) i : ℝ)) ⬝ᵥ
          fun i : Fin N => (ρ (.inl (b p)) i : ℝ)) -
        (N + 1 : ℝ)⁻¹ * ((fun i : Fin N => (ρ (.inr (.inl p)) i : ℝ)) ⬝ᵥ
          fun i : Fin N => (ρ (.inl (b p)) i : ℝ)) -
        (N + 1 : ℝ)⁻¹ * ((fun i : Fin N => (ρ (.inl (a p)) i : ℝ)) ⬝ᵥ
          fun i : Fin N => (ρ (.inr (.inr p)) i : ℝ)) +
        (N + 1 : ℝ)⁻¹ * ((fun i : Fin N => (ρ (.inr (.inl p)) i : ℝ)) ⬝ᵥ
          fun i : Fin N => (ρ (.inr (.inr p)) i : ℝ)) = V p ρ := by
    simp only [V, hLp, hSp, ite_true, Bool.true_or, sub_zero, dotProduct,
      sub_mul, mul_sub, Finset.sum_sub_distrib]
    ring
  have havg (H : (Q → Fin (N + 1) → ℤˣ) → ℝ) : ν H =
      ∫ g, ∫ σ : Fin (Fintype.card Q) → Fin (N + 1) → ℤˣ,
        H (fun r => σ (e r))
        ∂(Measure.pi fun _ : Fin (Fintype.card Q) => Measure.count.tilted (Esk g))
        ∂(Measure.pi fun _ : FinPairs (N + 1) => gaussianReal 0 1) := by
    dsimp only [ν]
    apply integral_congr_ae (ae_of_all _ fun g => ?_)
    exact integral_pi_comp_equiv (μ := Measure.count.tilted (Esk g)) e H
  have ht := hC β h q qhat hx hqhat N (fun j i => e (A j i)) (fun j i => e (B j i))
    fun j i => e.injective.ne (hAB j i)
  dsimp only [] at ht
  have hFfull (σ : Fin (Fintype.card Q) → Fin (N + 1) → ℤˣ) :=
    hF N q fun r v => σ (e r) v.castSucc
  simp_rw [hFfull] at ht
  have hrectfull (σ : Fin (Fintype.card Q) → Fin (N + 1) → ℤˣ) :=
    hrect (fun r v => σ (e r) v.castSucc)
  simp_rw [hrectfull] at ht
  have hprod (σ : Q → Fin N → ℤˣ) : (∏ j ∈ Finset.univ.erase p, V j σ) * V p σ = ∏ j, V j σ := by
    simpa only [mul_comm] using
      (Finset.mul_prod_erase (Finset.univ : Finset J) (fun j => V j σ)
        (Finset.mem_univ p))
  have hprod_fun :
      (fun σ : Fin (Fintype.card Q) → Fin (N + 1) → ℤˣ =>
        (∏ j ∈ Finset.univ.erase p, V j (fun r v => σ (e r) v.castSucc)) *
          V p (fun r v => σ (e r) v.castSucc)) =
      (fun σ => ∏ j, V j (fun r v => σ (e r) v.castSucc)) :=
    funext fun σ => hprod (fun r v => σ (e r) v.castSucc)
  rw [hprod_fun] at ht
  have hdegree : (Finset.univ.erase p).card + 2 = Fintype.card J + 1 := by
    have hpos : 0 < Fintype.card J := Fintype.card_pos_iff.mpr ⟨p⟩
    rw [Finset.card_erase_of_mem (Finset.mem_univ p), Finset.card_univ]
    omega
  have hα : 1 - 2 * q + qhat = α := by dsimp only [α, qhat]; ring
  rw [hdegree, hα] at ht
  rw [havg, havg]
  simpa only [ep, hLp, hSp, ite_true] using ht

end SpinGlasses
