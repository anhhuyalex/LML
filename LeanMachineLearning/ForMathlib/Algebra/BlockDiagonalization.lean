/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.RingTheory.Nilpotent.Exp
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Abel

/-!
# Block diagonalization in a nilpotently filtered algebra

Let `B` be a `ℚ`-algebra with a filtration `J` whose steps multiply and which vanishes after step
`N`, let `C` be a subalgebra of "block diagonal" elements with a projection `π`, and let `D ∈ C` be
a unit such that `S ↦ D⁻¹ S D - S` is invertible on the kernel of `π`, respecting the filtration.
Then for every `M ≡ 1` there is exactly one `S ≡ 0` in the kernel of `π` such that the conjugate of
`D M` by `exp S` is block diagonal.

No Baker-Campbell-Hausdorff series enters. Uniqueness makes the conjugator compatible with every
operation which preserves the data, for instance tensor products.

## Main results

* `AddSubgroup.existsUnique_of_linear_approx`: a map of a filtered abelian group which is an
  invertible linear map to first order has exactly one zero.
* `IsNilpotent.existsUnique_exp_conj_mem`: block diagonalization.

## References

* Jinzheng Li, Yuqi Li, Yidi Qi, Hao-Yu Sun, *Differential transcendence and non-holonomicity of the
  three-dimensional Ising model*, arXiv:2612.02396, Lemma A.3, the resonant normal form. The
  statement here, its uniqueness and the proof without the Baker-Campbell-Hausdorff series are from
  no source.
-/

public section

open Finset

namespace AddSubgroup

/-- **Solving degree by degree.** Let `J` be a decreasing filtration which vanishes after step `N`,
and `π` a projection respecting it. Let `F` be, to first order in the filtration, the map `L`,
which preserves the kernel of `π`, is onto it at each step and reflects the filtration there. If the
part of `F 0` in the kernel is small, then there is exactly one small `S` in the kernel with
`F S = π (F S)`. -/
theorem existsUnique_of_linear_approx {G : Type*} [AddCommGroup G] {J : ℕ → AddSubgroup G} {N : ℕ}
    (hanti : Antitone J) (hN : J (N + 1) = ⊥) (π : G →+ G) (hππ : ∀ x, π (π x) = π x)
    (hπJ : ∀ k, ∀ x ∈ J k, π x ∈ J k) (F L : G → G) (hL : ∀ x, π x = 0 → π (L x) = 0)
    (hsurj : ∀ k, ∀ y ∈ J k, π y = 0 → ∃ δ ∈ J k, π δ = 0 ∧ L δ = y)
    (hrefl : ∀ k S, π S = 0 → L S ∈ J k → S ∈ J k) (h0 : F 0 - π (F 0) ∈ J 1)
    (hlin : ∀ k, 1 ≤ k → ∀ S ∈ J 1, ∀ δ ∈ J k, F (S + δ) - F S - L δ ∈ J (k + 1)) :
    ∃! S, S ∈ J 1 ∧ π S = 0 ∧ F S - π (F S) = 0 := by
  have hbot (x : G) (hx : x ∈ J (N + 1)) : x = 0 := by rwa [hN, mem_bot] at hx
  -- The part of the error in the kernel of `π` is linearized by `L`.
  have herr (k : ℕ) (hk : 1 ≤ k) (S : G) (hS : S ∈ J 1) (δ : G) (hδ : δ ∈ J k) (hπδ : π δ = 0) :
      (F (S + δ) - π (F (S + δ))) - (F S - π (F S)) - L δ ∈ J (k + 1) := by
    have h := hlin k hk S hS δ hδ
    have h' : (F (S + δ) - π (F (S + δ))) - (F S - π (F S)) - L δ =
        (F (S + δ) - F S - L δ) - π (F (S + δ) - F S - L δ) := by
      rw [map_sub π, map_sub π, hL δ hπδ]
      abel
    exact h' ▸ sub_mem h (hπJ _ _ h)
  have hex (k : ℕ) : ∃ S ∈ J 1, π S = 0 ∧ F S - π (F S) ∈ J (k + 1) := by
    induction k with
    | zero => exact ⟨0, zero_mem _, map_zero _, h0⟩
    | succ k ih =>
      obtain ⟨S, hS, hπS, hk⟩ := ih
      obtain ⟨δ, hδ, hπδ, hLδ⟩ := hsurj (k + 1) (-(F S - π (F S))) (neg_mem hk)
        (by rw [map_neg, map_sub, hππ, sub_self, neg_zero])
      refine ⟨S + δ, add_mem hS (hanti (by lia) hδ), by rw [map_add, hπS, hπδ, add_zero], ?_⟩
      have h := herr (k + 1) (by lia) S hS δ hδ hπδ
      rwa [hLδ, sub_neg_eq_add, sub_add_cancel] at h
  obtain ⟨S, hS, hπS, hN'⟩ := hex N
  refine ⟨S, ⟨hS, hπS, hbot _ hN'⟩, fun S' ⟨hS', hπS', h'⟩ ↦ ?_⟩
  have hπd : π (S' - S) = 0 := by rw [map_sub, hπS, hπS', sub_zero]
  have hdiff (k : ℕ) : S' - S ∈ J (k + 1) := by
    induction k with
    | zero => exact sub_mem hS' hS
    | succ k ih =>
      refine hrefl _ _ hπd ?_
      have h := herr (k + 1) (by lia) S hS _ ih hπd
      rwa [add_sub_cancel, h', hbot _ hN', sub_zero, zero_sub, neg_mem_iff] at h
  exact sub_eq_zero.1 (hbot _ (hdiff N))

end AddSubgroup

namespace IsNilpotent

variable {B : Type*} [Ring B] [Algebra ℚ B] {J : ℕ → Submodule ℚ B} {N : ℕ}
  (hJ0 : J 0 = ⊤) (hmul : ∀ i j, ∀ x ∈ J i, ∀ y ∈ J j, x * y ∈ J (i + j))
  (hanti : Antitone J) (hN : J (N + 1) = ⊥)

include hJ0 hmul in
private lemma pow_mem_filtration {x : B} (hx : x ∈ J 1) (n : ℕ) : x ^ n ∈ J n := by
  induction n with
  | zero => simp [hJ0]
  | succ n ih => rw [_root_.pow_succ]; exact hmul _ _ _ ih _ hx

include hJ0 hmul hN in
private lemma exp_eq_sum_of_mem {x : B} (hx : x ∈ J 1) :
    IsNilpotent.exp x = ∑ n ∈ range (N + 1), (n.factorial : ℚ)⁻¹ • x ^ n :=
  exp_eq_sum <| (Submodule.mem_bot ℚ).1 <| hN ▸ pow_mem_filtration hJ0 hmul hx _

include hJ0 hmul hN in
private lemma exp_sub_one_mem (hanti : Antitone J) {x : B} (hx : x ∈ J 1) :
    IsNilpotent.exp x - 1 ∈ J 1 := by
  rw [exp_eq_sum_of_mem hJ0 hmul hN hx, sum_range_succ']
  simp only [Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, one_smul, add_sub_cancel_right]
  exact sum_mem fun n _ ↦ Submodule.smul_mem _ _ <|
    hanti (Nat.le_add_left 1 n) (pow_mem_filtration hJ0 hmul hx _)

include hJ0 hmul hanti hN in
/-- The exponential is the identity to first order. -/
private lemma exp_add_sub_exp_sub_mem {k : ℕ} (hk : 1 ≤ k) {x δ : B} (hx : x ∈ J 1)
    (hδ : δ ∈ J k) : IsNilpotent.exp (x + δ) - IsNilpotent.exp x - δ ∈ J (k + 1) := by
  have hxδ : x + δ ∈ J 1 := add_mem hx (hanti hk hδ)
  have hdiff (n : ℕ) : (x + δ) ^ (n + 1) - x ^ (n + 1) ∈ J (k + n) := by
    induction n with
    | zero => simpa using hδ
    | succ n ih =>
      have h : (x + δ) ^ (n + 2) - x ^ (n + 2) =
          (x + δ) ^ (n + 1) * δ + ((x + δ) ^ (n + 1) - x ^ (n + 1)) * x := by
        rw [_root_.pow_succ (x + δ) (n + 1), _root_.pow_succ x (n + 1)]
        noncomm_ring
      rw [h]
      refine add_mem ?_ (hmul _ _ _ ih _ hx)
      rw [Nat.add_comm k]
      exact hmul _ _ _ (pow_mem_filtration hJ0 hmul hxδ _) _ hδ
  have hsum : IsNilpotent.exp (x + δ) - IsNilpotent.exp x =
      ∑ n ∈ range (N + 2), ((n + 1).factorial : ℚ)⁻¹ • ((x + δ) ^ (n + 1) - x ^ (n + 1)) := by
    have h (y : B) (hy : y ∈ J 1) : IsNilpotent.exp y =
        (∑ n ∈ range (N + 2), ((n + 1).factorial : ℚ)⁻¹ • y ^ (n + 1)) + 1 := by
      have h0 (m : ℕ) (hm : N + 1 ≤ m) : y ^ m = 0 :=
        (Submodule.mem_bot ℚ).1 <| hN ▸ hanti hm (pow_mem_filtration hJ0 hmul hy _)
      rw [exp_eq_sum (h0 (N + 3) (by lia)), sum_range_succ']
      simp
    rw [h _ hxδ, h _ hx, add_sub_add_right_eq_sub, ← sum_sub_distrib]
    simp only [smul_sub]
  rw [hsum, sum_range_succ']
  simp only [zero_add, Nat.factorial_one, Nat.cast_one, inv_one, one_smul, pow_one,
    add_sub_cancel_left, add_sub_cancel_right]
  exact sum_mem fun n _ ↦ Submodule.smul_mem _ _ <| hanti (by lia) (hdiff (n + 1))

include hJ0 hmul hanti hN in
/-- To first order a change of `S` changes the conjugate by the commutator with `D`. -/
private lemma exp_conj_sub_mem (D : Bˣ) {M : B} (hM : M - 1 ∈ J 1) {k : ℕ} (hk : 1 ≤ k)
    {S δ : B} (hS : S ∈ J 1) (hδ : δ ∈ J k) :
    ↑D⁻¹ * IsNilpotent.exp (S + δ) * D * M * IsNilpotent.exp (-(S + δ)) -
      ↑D⁻¹ * IsNilpotent.exp S * D * M * IsNilpotent.exp (-S) - (↑D⁻¹ * δ * D - δ) ∈
        J (k + 1) := by
  have h0 (x : B) : x ∈ J 0 := hJ0 ▸ Submodule.mem_top
  have hconj (j : ℕ) (x : B) (hx : x ∈ J j) : ↑D⁻¹ * x * D ∈ J j := by
    have h1 : ↑D⁻¹ * x ∈ J j := by simpa using hmul 0 j (↑D⁻¹ : B) (h0 _) x hx
    exact hmul j 0 _ h1 (D : B) (h0 _)
  set a := ↑D⁻¹ * IsNilpotent.exp S * D with ha
  set a' := ↑D⁻¹ * IsNilpotent.exp (S + δ) * D with ha'
  set b := IsNilpotent.exp (-S) with hb
  set b' := IsNilpotent.exp (-(S + δ)) with hb'
  have h1 : a' - a - ↑D⁻¹ * δ * D ∈ J (k + 1) := by
    have h := hconj _ _ (exp_add_sub_exp_sub_mem hJ0 hmul hanti hN hk hS hδ)
    simpa only [ha, ha', mul_sub, sub_mul] using h
  have h2 : b' - b + δ ∈ J (k + 1) := by
    have h := exp_add_sub_exp_sub_mem hJ0 hmul hanti hN hk (neg_mem hS) (neg_mem hδ)
    simpa only [hb, hb', neg_add, sub_neg_eq_add] using h
  have h3 : M * b - 1 ∈ J 1 := by
    have h : M * b - 1 = (M - 1) * b + (b - 1) := by noncomm_ring
    rw [h]
    exact add_mem (hmul 1 0 _ hM b (h0 _))
      (exp_sub_one_mem hJ0 hmul hN hanti (neg_mem hS))
  have h4 : a * M - 1 ∈ J 1 := by
    have ha1 : a - 1 ∈ J 1 := by
      have h := hconj _ _ (exp_sub_one_mem hJ0 hmul hN hanti hS)
      simpa only [ha, mul_sub, sub_mul, mul_one, Units.inv_mul] using h
    have h : a * M - 1 = a * (M - 1) + (a - 1) := by noncomm_ring
    rw [h]
    exact add_mem (hmul 0 1 a (h0 _) _ hM) ha1
  have hδ' : ↑D⁻¹ * δ * D ∈ J k := hconj _ _ hδ
  have hb'b : b' - b ∈ J k := by
    have h : b' - b = (b' - b + δ) - δ := by abel
    rw [h]
    exact sub_mem (hanti (Nat.le_succ k) h2) hδ
  have h : ↑D⁻¹ * IsNilpotent.exp (S + δ) * D * M * IsNilpotent.exp (-(S + δ)) -
        ↑D⁻¹ * IsNilpotent.exp S * D * M * IsNilpotent.exp (-S) - (↑D⁻¹ * δ * D - δ) =
      (a' - a - ↑D⁻¹ * δ * D) * M * b' + ↑D⁻¹ * δ * D * (M * b - 1) +
        (↑D⁻¹ * δ * D * M) * (b' - b) + (a * M - 1) * (b' - b) + (b' - b + δ) := by
    simp only [← ha, ← ha', ← hb, ← hb']
    noncomm_ring
  rw [h]
  refine add_mem (add_mem (add_mem (add_mem ?_ ?_) ?_) ?_) h2
  · exact hmul (k + 1) 0 _ (hmul (k + 1) 0 _ h1 M (h0 _)) b' (h0 _)
  · exact hmul k 1 _ hδ' _ h3
  · have h5 : ↑D⁻¹ * δ * D * M ∈ J k := hmul k 0 _ hδ' M (h0 _)
    exact hanti (by lia) (hmul k k _ h5 _ hb'b)
  · rw [Nat.add_comm k 1]
    exact hmul 1 k _ h4 _ hb'b

include hJ0 hmul hanti hN in
/-- **Block diagonalization** (the resonant normal form of Li, Li, Qi and Sun, Lemma A.3). Let `π`
be a projection onto the subalgebra `C` respecting the filtration, and `D ∈ C` a unit such that
`S ↦ D⁻¹ S D - S` maps the kernel of `π` to itself, is onto it at each step of the filtration and
reflects the filtration. Then for `M ≡ 1` there is exactly one `S ≡ 0` with `π S = 0` for which
`exp S * (D * M) * exp (-S)` belongs to `C`. -/
theorem existsUnique_exp_conj_mem (C : Subalgebra ℚ B) (π : B →ₗ[ℚ] B) (hπC : ∀ x, π x ∈ C)
    (hCπ : ∀ x ∈ C, π x = x) (hπJ : ∀ k, ∀ x ∈ J k, π x ∈ J k) (D : Bˣ) (hD : (D : B) ∈ C)
    (hDinv : (↑D⁻¹ : B) ∈ C) (hker : ∀ S, π S = 0 → π (↑D⁻¹ * S * D - S) = 0)
    (hsurj : ∀ k, ∀ y ∈ J k, π y = 0 → ∃ δ ∈ J k, π δ = 0 ∧ ↑D⁻¹ * δ * D - δ = y)
    (hrefl : ∀ k S, π S = 0 → ↑D⁻¹ * S * D - S ∈ J k → S ∈ J k) {M : B} (hM : M - 1 ∈ J 1) :
    ∃! S, S ∈ J 1 ∧ π S = 0 ∧ IsNilpotent.exp S * (D * M) * IsNilpotent.exp (-S) ∈ C := by
  set E : B → B := fun S ↦ ↑D⁻¹ * IsNilpotent.exp S * D * M * IsNilpotent.exp (-S) with hE
  have hmem (S : B) :
      IsNilpotent.exp S * (D * M) * IsNilpotent.exp (-S) ∈ C ↔ E S - π (E S) = 0 := by
    have h : IsNilpotent.exp S * (D * M) * IsNilpotent.exp (-S) = D * E S := by
      simp only [hE, mul_assoc, Units.mul_inv_cancel_left]
    rw [h, sub_eq_zero]
    refine ⟨fun h' ↦ (hCπ _ ?_).symm, fun h' ↦ mul_mem hD (h' ▸ hπC _)⟩
    simpa using mul_mem hDinv h'
  have h0 : E 0 - π (E 0) ∈ J 1 := by
    have h : E 0 = M := by simp [hE]
    have h' : M - π M = (M - 1) - π (M - 1) := by
      rw [map_sub, hCπ 1 (one_mem C)]
      abel
    rw [h, h']
    exact sub_mem hM (hπJ _ _ hM)
  simp only [hmem]
  exact AddSubgroup.existsUnique_of_linear_approx (J := fun k ↦ (J k).toAddSubgroup) (N := N)
    (fun _ _ h ↦ hanti h) (by simp [hN]) π.toAddMonoidHom (fun x ↦ hCπ _ (hπC x)) hπJ E
    (fun S ↦ (↑D⁻¹ : B) * S * D - S) hker hsurj hrefl h0
    fun k hk S hS δ hδ ↦ exp_conj_sub_mem hJ0 hmul hanti hN D hM hk hS hδ

end IsNilpotent
