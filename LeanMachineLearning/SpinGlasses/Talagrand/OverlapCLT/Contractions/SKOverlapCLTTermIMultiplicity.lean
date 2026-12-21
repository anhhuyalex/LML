/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Talagrand.SKModel.Notation
public import LeanMachineLearning.SpinGlasses.Talagrand.OverlapCLT.Contractions.SKOverlapCLTTermI
public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.FreshReplicas

/-!
# Multiplicity form of term I (Talagrand, Eq. (1.312))

Represent all three source factor classes by Boolean flags. The finite pairing sum
then groups into one common moment times the number of matching pairs minus one.
Fresh-pair integration identifies the deleted moments, including vanishing factors.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset
open scoped BigOperators Real Matrix

namespace SpinGlasses

private theorem ordered_class_indicator {R : Type*} [LinearOrder R]
    (x y a b : R) (L S : Bool) (hxy : x < y)
    (hab : L = true → S = true → a < b) :
    (if L && S then (if x = a ∧ y = b then (1 : ℝ) else 0) +
      (if x = b ∧ y = a then 1 else 0) else 0) =
      if L = true ∧ S = true ∧ a = x ∧ b = y then 1 else 0 := by
  cases L <;> cases S
  · simp
  · simp
  · simp
  · simp only [Bool.and_self, ↓reduceIte, true_and]
    have hr : ¬(x = b ∧ y = a) := by
      rintro ⟨rfl, rfl⟩
      exact lt_asymm hxy (hab rfl rfl)
    simp only [hr, ↓reduceIte, add_zero]
    simp only [eq_comm]

/-- **Eq. (1.312), with the actual multiplicity of the leading ordered pair.**
The pair, single and global factor classes are encoded by fixed Boolean flags. The
reference deleted factor is chosen from the matching class when that class is nonempty;
if no other matching pair exists the coefficient is zero and the reference is arbitrary.
The constant is uniform over the temperature range and chosen before every site count
and original replica label. -/
theorem sk_cavity_term_I_multiplicity (β₀ : ℝ) (hβ₀ : 4 * β₀ ^ 2 < 1)
    {R J : Type*} [Fintype R] [LinearOrder R] [Fintype J] [DecidableEq J]
    (L S : J → Bool) (p : J) (hLp : L p = true) (hSp : S p = true) :
    ∃ C : ℝ, 0 < C ∧ ∀ (β h q : ℝ),
      (∫ t : ℝ, Real.tanh (β * Real.sqrt q * t + h) ^ 2 ∂gaussianReal 0 1 = q) →
      β ^ 2 ≤ β₀ ^ 2 → ∀ (N : ℕ) (a b : J → R),
      (∀ j, L j = true → S j = true → a j < b j) →
    let Esk : (FinPairs (N + 1) → ℝ) → (Fin (N + 1) → ℤˣ) → ℝ := (skEnergy% N β h)
    let V : J → ((R ⊕ (J ⊕ J)) → Fin N → ℤˣ) → ℝ := skReplicaOverlapStat% N N q L S a b
    let G : J → ((R ⊕ (J ⊕ J)) → Fin N → ℤˣ) → ℝ := fun u ρ =>
      ∏ j ∈ (Finset.univ.erase p).erase u, V j ρ
    let e : J → (R ⊕ (J ⊕ J) → ℤˣ) → ℝ := fun j ε =>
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
    let cls : Finset J := Finset.univ.filter fun u =>
      L u = true ∧ S u = true ∧ a u = a p ∧ b u = b p
    ∀ (u₀ : J), ((cls.erase p).Nonempty → u₀ ∈ cls.erase p) →
    |(N + 1 : ℝ)⁻¹ * (∑ u ∈ Finset.univ.erase p,
        ν (fun σ => G u (fun r v => σ r v.castSucc) *
          (e p (fun r => σ r (Fin.last N)) * e u (fun r => σ r (Fin.last N))))) -
      (α / (N + 1 : ℝ)) * ((cls.card - 1 : ℕ) : ℝ) *
        ν (fun σ => G u₀ (fun r v => σ r v.castSucc))| ≤
      C / ((N : ℝ) + 1) ^ (((Fintype.card J + 1 : ℕ) : ℝ) / 2) := by
  let base : Finset J := Finset.univ.erase p
  let c : J → Bool × Bool → ℝ := fun j i =>
    (if L j then if i.1 then 1 else -1 else if i.1 then 1 else 0) *
    (if S j then if i.2 then 1 else -1 else if i.2 then 1 else 0)
  have hcard (u : base) : (base.erase (u : J)).card = Fintype.card J - 2 := by
    rw [Finset.card_erase_of_mem u.property]
    dsimp [base]
    rw [Finset.card_erase_of_mem (Finset.mem_univ p), Finset.card_univ]
    omega
  obtain ⟨C, hC0, hC⟩ := sk_cavity_fresh_term_sum_compare β₀ hβ₀
    (R := R) (J := J) (fun u : base => base.erase (u : J))
    (Fintype.card J - 2) hcard c
  refine ⟨C, hC0, ?_⟩
  intro β h q hfix hb N a b hord Esk V G e ν α cls u₀ href
  let A : J → Bool × Bool → R ⊕ (J ⊕ J) := fun j i =>
    if L j && i.1 then .inl (a j) else .inr (.inl j)
  let B : J → Bool × Bool → R ⊕ (J ⊕ J) := fun j i =>
    if S j && i.2 then .inl (b j) else .inr (.inr j)
  have hAB (j : J) (i : Bool × Bool) : A j i ≠ B j i :=
    flagged_pair_ne (a j) (b j) j (L j) (S j)
      (fun hL hS => ne_of_lt (hord j hL hS)) i
  have hV (j : J) (ρ : (R ⊕ (J ⊕ J)) → Fin N → ℤˣ) :
      (∑ i : Bool × Bool, c j i * ((N + 1 : ℝ)⁻¹ *
        ((fun v : Fin N => (ρ (A j i) v : ℝ)) ⬝ᵥ
          fun v : Fin N => (ρ (B j i) v : ℝ)) - q)) = V j ρ := by
    simpa only [dotProduct] using Finset.sum_centered_pairs_eq_fresh_overlap
      (fun (s : Fin N → ℤˣ) (v : Fin N) => (s v : ℝ)) ρ
      (a j) (b j) j (L j) (S j) (N + 1 : ℝ)⁻¹ q
  have hVfull (j : J) (σ : (R ⊕ (J ⊕ J)) → Fin (N + 1) → ℤˣ) :
      (∑ i : Bool × Bool, c j i * ((N + 1 : ℝ)⁻¹ *
        ((fun v : Fin N => (σ (A j i) v.castSucc : ℝ)) ⬝ᵥ
          fun v : Fin N => (σ (B j i) v.castSucc : ℝ)) - q)) =
        V j (fun r v => σ r v.castSucc) := hV j (fun r v => σ r v.castSucc)
  let δ : J → ℝ := fun u => if L u && S u then
    (if a p = a u ∧ b p = b u then 1 else 0) +
    (if a p = b u ∧ b p = a u then 1 else 0) else 0
  have ht := hC β h q hfix hb N (a p) (b p)
    (fun u : base => a u) (fun u : base => b u) (ne_of_lt (hord p hLp hSp))
    p (fun u : base => (u : J)) (fun u h => (Finset.ne_of_mem_erase u.property) h.symm)
    (fun u : base => L u) (fun u : base => S u)
    (fun u hL hS => ne_of_lt (hord u hL hS)) A B (fun _ j _ i => hAB j i)
  dsimp only [] at ht
  simp_rw [hVfull] at ht
  have ht' : |(N + 1 : ℝ)⁻¹ * (∑ u ∈ base,
      ν (fun σ => G u (fun r v => σ r v.castSucc) *
        (e p (fun r => σ r (Fin.last N)) * e u (fun r => σ r (Fin.last N))))) -
      (α / (N + 1 : ℝ)) * ∑ u ∈ base,
        δ u * ν (fun σ => G u (fun r v => σ r v.castSucc))| ≤
      C / ((N : ℝ) + 1) ^ (((Fintype.card J - 2 + 3 : ℕ) : ℝ) / 2) := by
    rw [← Finset.sum_coe_sort base, ← Finset.sum_coe_sort base]
    simpa only [G, ν, Esk, e, δ, α, base, hLp, hSp, ite_true,
      mul_assoc] using ht
  have hδ (u : J) : δ u = if L u = true ∧ S u = true ∧ a u = a p ∧ b u = b p then 1 else 0 :=
    ordered_class_indicator (a p) (b p) (a u) (b u) (L u) (S u)
      (hord p hLp hSp) (hord u)
  refine abs_sub_mul_class_card_mul_le
    (P := fun u => L u = true ∧ S u = true ∧ a u = a p ∧ b u = b p)
    ⟨hLp, hSp, rfl, rfl⟩ hC0.le
    (by linarith only [Nat.cast_nonneg (α := ℝ) N]) hδ href (fun u hup hu hu₀p hu₀ => ?_) ht'
  dsimp only [ν, G]
  refine integral_congr_ae (ae_of_all _ fun g => ?_)
  exact MeasureTheory.integral_fresh_overlap_prod_erase_eq
    (Measure.count.tilted (Esk g))
    (fun (s : Fin (N + 1) → ℤˣ) (v : Fin N) => (s v.castSucc : ℝ))
    (N + 1 : ℝ)⁻¹ q a b L S base (Finset.mem_erase.2 ⟨hup, Finset.mem_univ u⟩)
    (Finset.mem_erase.2 ⟨hu₀p, Finset.mem_univ u₀⟩)
    (hu.1.trans hu₀.1.symm) (hu.2.1.trans hu₀.2.1.symm)
    (fun _ => hu.2.2.1.trans hu₀.2.2.1.symm) (fun _ => hu.2.2.2.trans hu₀.2.2.2.symm)

end SpinGlasses
