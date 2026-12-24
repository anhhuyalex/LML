/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.Model
public import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.Hyperbolic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Data.Finset.Piecewise
public import LeanMachineLearning.ForMathlib.Algebra.BigOperators.FinsetTelescope
public import Mathlib.MeasureTheory.MeasurableSpace.Constructions

/-!
# The diluted SK model: swapping two replicas at a set of sites

Talagrand's transformation `T_i` (Section 6.2) exchanges the spins of two replicas at the site `i`.
For a configuration of replicas `σ : ι → κ → X` (site first, replica second) and a finite set `S`
of sites, swapping the replicas `a` and `b` at every site of `S` is written with Mathlib's
`Finset.piecewise`:

`S.piecewise (fun i => σ i ∘ Equiv.swap a b) σ`,

so that `T_i` is the case `S = {i}` and `∏_{i ∈ J} T_i` is the case `S = J`. This file proves the
algebra of these swaps and the deterministic estimates of Section 6.2 that do not involve the
cavity average:

* swapping at the sites of every clause that carries a term leaves the replica sum of energies
  unchanged (`sum_dilutedEnergy_piecewise_swap`, the key step of Lemma 6.2.4);
* the decomposition (6.31)–(6.32) of a function that changes sign under a swap at `J` into
  increments, one per site of `J`, and their antisymmetry (6.33)
  (`eq_sum_piecewise_swap_sub_div_two`, `piecewise_swap_filter_sub_update`);
* the pointwise part of Lemma 6.2.5 (`abs_exp_sum_dilutedEnergy_piecewise_swap_sub_le`): one more
  swapped site changes `ℰ = exp (∑_ℓ -H(σ^ℓ))` by at most `4 S_j e^{4S} ℰ`, for any number of
  replicas.

The spin space `X`, the replica type `κ` and the site type are arbitrary.

## References

* [M. Talagrand, *Mean Field Models for Spin Glasses*, Vol. I, 2011], Section 6.2,
  (6.28)–(6.38).
-/

@[expose] public section

open Finset Real

namespace SpinGlasses

variable {ι κ X T : Type*} [DecidableEq κ]

section

variable [DecidableEq ι]

/-- A swap of the replicas `a`, `b` does not move the other replicas. -/
theorem piecewise_swap_apply_of_ne (S : Finset ι) {a b l : κ} (ha : l ≠ a) (hb : l ≠ b)
    (σ : ι → κ → X) (i : ι) :
    S.piecewise (fun i => σ i ∘ Equiv.swap a b) σ i l = σ i l := by
  by_cases hi : i ∈ S
  · simp [Finset.piecewise_eq_of_mem _ _ _ hi, Equiv.swap_apply_of_ne_of_ne ha hb]
  · simp [Finset.piecewise_eq_of_notMem _ _ _ hi]

/-- Swapping two replicas at the same sites twice is the identity (`T_i² = id`). -/
theorem piecewise_swap_piecewise_swap (S : Finset ι) (a b : κ) (σ : ι → κ → X) :
    S.piecewise (fun i => S.piecewise (fun i => σ i ∘ Equiv.swap a b) σ i ∘ Equiv.swap a b)
      (S.piecewise (fun i => σ i ∘ Equiv.swap a b) σ) = σ := by
  funext i l
  by_cases hi : i ∈ S <;> simp [Finset.piecewise_eq_of_mem, Finset.piecewise_eq_of_notMem, hi]

/-- Swapping at one more site `j` is swapping at the old sites and then at `j`. -/
theorem piecewise_swap_insert {S : Finset ι} {j : ι} (hj : j ∉ S) (a b : κ) (σ : ι → κ → X) :
    (insert j S).piecewise (fun i => σ i ∘ Equiv.swap a b) σ =
      Function.update (S.piecewise (fun i => σ i ∘ Equiv.swap a b) σ) j
        (σ j ∘ Equiv.swap a b) := by
  funext i
  by_cases hij : i = j
  · subst hij; simp
  · by_cases hi : i ∈ S <;>
      simp [Finset.piecewise_eq_of_mem, Finset.piecewise_eq_of_notMem, hi, hij]

/-- A swap at sites `S` commutes with changing the spins of a site outside `S`. -/
theorem piecewise_swap_update {S : Finset ι} {j : ι} (hj : j ∉ S) (a b : κ) (σ : ι → κ → X)
    (v : κ → X) :
    S.piecewise (fun i => Function.update σ j v i ∘ Equiv.swap a b) (Function.update σ j v) =
      Function.update (S.piecewise (fun i => σ i ∘ Equiv.swap a b) σ) j v := by
  funext i
  by_cases hij : i = j
  · subst hij; simp [Finset.piecewise_eq_of_notMem _ _ _ hj]
  · by_cases hi : i ∈ S <;>
      simp [Finset.piecewise_eq_of_mem, Finset.piecewise_eq_of_notMem, hi, hij]

/-- Swaps at disjoint sets of sites compose to the swap at their union; equivalently, swapping at
`S ∪ S'` after `S'` is swapping at `S`. -/
theorem piecewise_swap_union {S S' : Finset ι} (h : Disjoint S S') (a b : κ) (σ : ι → κ → X) :
    (S ∪ S').piecewise
        (fun i => S'.piecewise (fun i => σ i ∘ Equiv.swap a b) σ i ∘ Equiv.swap a b)
        (S'.piecewise (fun i => σ i ∘ Equiv.swap a b) σ) =
      S.piecewise (fun i => σ i ∘ Equiv.swap a b) σ := by
  funext i l
  by_cases hi : i ∈ S
  · have hi' : i ∉ S' := disjoint_left.1 h hi
    simp [hi, hi', Finset.piecewise_eq_of_mem, Finset.piecewise_eq_of_notMem]
  · by_cases hi' : i ∈ S' <;> simp [hi, hi', Finset.piecewise_eq_of_mem,
      Finset.piecewise_eq_of_notMem]

/-- A swap of two replicas at a set of sites is measurable. -/
theorem measurable_piecewise_swap [MeasurableSpace X] (S : Finset ι) (a b : κ) :
    Measurable fun σ : ι → κ → X => S.piecewise (fun i => σ i ∘ Equiv.swap a b) σ := by
  refine measurable_pi_iff.2 fun i => ?_
  by_cases hi : i ∈ S
  · simp only [Finset.piecewise_eq_of_mem _ _ _ hi]
    exact measurable_pi_iff.2 fun l => (measurable_pi_apply _).comp (measurable_pi_apply i)
  · simp only [Finset.piecewise_eq_of_notMem _ _ _ hi]
    exact measurable_pi_apply i

end

section Telescope

variable [DecidableEq ι] [LinearOrder ι]

/-- **Decomposition (6.31)–(6.32).** If swapping two replicas at the sites of `J` changes the sign
of `F`, then `F` is half the sum of the increments obtained by swapping at the sites of `J` one at a
time, in increasing order. The function `F` takes values in any real vector space (`ℝ` for the
book). -/
theorem eq_sum_piecewise_swap_sub_div_two {E : Type*} [AddCommGroup E] [Module ℝ E] {J : Finset ι}
    (a b : κ) {F : (ι → κ → X) → E}
    (hF : ∀ ρ, F (J.piecewise (fun i => ρ i ∘ Equiv.swap a b) ρ) = -F ρ) (ρ : ι → κ → X) :
    F ρ = (2 : ℝ)⁻¹ • ∑ j ∈ J, (F ({x ∈ J | x < j}.piecewise (fun i => ρ i ∘ Equiv.swap a b) ρ) -
      F ({x ∈ J | x ≤ j}.piecewise (fun i => ρ i ∘ Equiv.swap a b) ρ)) := by
  rw [Finset.sum_filter_lt_sub_filter_le
    (fun S => F (S.piecewise (fun i => ρ i ∘ Equiv.swap a b) ρ)) J]
  simp only [Finset.piecewise_empty, hF]
  module

/-- **Antisymmetry (6.33)** of the increments of the decomposition (6.31): the increment at the
site `j` changes sign when the two replicas are swapped at `j`. -/
theorem piecewise_swap_filter_sub_update {E : Type*} [AddCommGroup E] {J : Finset ι} {j : ι}
    (hj : j ∈ J) (a b : κ)
    (F : (ι → κ → X) → E) (ρ : ι → κ → X) :
    F ({x ∈ J | x < j}.piecewise
          (fun i => Function.update ρ j (ρ j ∘ Equiv.swap a b) i ∘ Equiv.swap a b)
          (Function.update ρ j (ρ j ∘ Equiv.swap a b))) -
        F ({x ∈ J | x ≤ j}.piecewise
          (fun i => Function.update ρ j (ρ j ∘ Equiv.swap a b) i ∘ Equiv.swap a b)
          (Function.update ρ j (ρ j ∘ Equiv.swap a b))) =
      -(F ({x ∈ J | x < j}.piecewise (fun i => ρ i ∘ Equiv.swap a b) ρ) -
        F ({x ∈ J | x ≤ j}.piecewise (fun i => ρ i ∘ Equiv.swap a b) ρ)) := by
  have hnot : j ∉ {x ∈ J | x < j} := by simp
  have hle (τ : ι → κ → X) : {x ∈ J | x ≤ j}.piecewise (fun i => τ i ∘ Equiv.swap a b) τ =
      Function.update ({x ∈ J | x < j}.piecewise (fun i => τ i ∘ Equiv.swap a b) τ) j
        (τ j ∘ Equiv.swap a b) := by
    rw [Finset.filter_le_eq_insert_filter_lt_of_mem hj]
    exact piecewise_swap_insert hnot a b τ
  have hfix : Function.update ({x ∈ J | x < j}.piecewise (fun i => ρ i ∘ Equiv.swap a b) ρ) j
      ((ρ j ∘ Equiv.swap a b) ∘ Equiv.swap a b) =
        {x ∈ J | x < j}.piecewise (fun i => ρ i ∘ Equiv.swap a b) ρ := by
    rw [Function.update_eq_self_iff, Finset.piecewise_eq_of_notMem _ _ _ hnot]
    funext l; simp
  have hlt := piecewise_swap_update hnot a b ρ (ρ j ∘ Equiv.swap a b)
  have hle' := hle (Function.update ρ j (ρ j ∘ Equiv.swap a b))
  rw [hlt, Function.update_idem, Function.update_self, hfix] at hle'
  rw [hlt, hle', hle ρ, neg_sub]

end Telescope

section Energy

variable [Fintype ι] [LinearOrder ι]

/-- Swapping two replicas at every site of the clauses that carry a term leaves the replica sum of
energies unchanged. -/
theorem sum_dilutedEnergy_piecewise_swap (p : ℕ) (θ : T → (Fin p → X) → ℝ)
    (r : {I : Finset ι // I.card = p} → ℕ) (t : {I : Finset ι // I.card = p} → ℕ → T)
    [Fintype κ] {S : Finset ι} (hS : ∀ I, r I ≠ 0 → I.val ⊆ S) (a b : κ) (σ : ι → κ → X) :
    ∑ l, dilutedEnergy p θ r t (fun i => S.piecewise (fun i => σ i ∘ Equiv.swap a b) σ i l) =
      ∑ l, dilutedEnergy p θ r t fun i => σ i l := by
  have h : ∀ l, dilutedEnergy p θ r t (fun i => S.piecewise (fun i => σ i ∘ Equiv.swap a b) σ i l)
      = dilutedEnergy p θ r t fun i => σ i (Equiv.swap a b l) := fun l => by
    refine sum_congr rfl fun I _ => ?_
    by_cases hr : r I = 0
    · simp [hr]
    refine sum_congr rfl fun k _ => congrArg _ (funext fun m => ?_)
    simp [Finset.piecewise_eq_of_mem _ _ _ (hS I hr (I.val.orderEmbOfFin_mem I.property m))]
  simp_rw [h]
  exact Equiv.sum_comp (Equiv.swap a b) fun l => dilutedEnergy p θ r t fun i => σ i l

omit [Fintype ι] in
/-- The energy of a family `C` of clauses is bounded by the sum of the bounds of its terms. -/
theorem abs_dilutedEnergy_le (p : ℕ) (θ : T → (Fin p → X) → ℝ)
    (r : {I : Finset ι // I.card = p} → ℕ) (t : {I : Finset ι // I.card = p} → ℕ → T)
    {Sθ : T → ℝ} (hθ : ∀ t x, |θ t x| ≤ Sθ t) (C : Finset {I : Finset ι // I.card = p})
    (y : ι → X) :
    |∑ I ∈ C, ∑ k ∈ range (r I), θ (t I k) (y ∘ I.val.orderEmbOfFin I.property)| ≤
      ∑ I ∈ C, ∑ k ∈ range (r I), Sθ (t I k) :=
  (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun _ _ =>
    (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun _ _ => hθ _ _))

/-- **Lemma 6.2.5, pointwise part** (Talagrand (6.35)–(6.38) and the bound on `Δ`). Swapping two
replicas at one more site `j` changes `ℰ = exp (∑_ℓ -H(σ^ℓ))` by at most `4 S_j e^{4S} ℰ(σ)`, where
`S` bounds the energy and `S_j` the part of it coming from the clauses through `j`. The bound
does not depend on the number of replicas. -/
theorem abs_exp_sum_dilutedEnergy_piecewise_swap_sub_le [Nonempty X] (p : ℕ)
    (θ : T → (Fin p → X) → ℝ)
    (r : {I : Finset ι // I.card = p} → ℕ) (t : {I : Finset ι // I.card = p} → ℕ → T)
    [Fintype κ] {Sθ : T → ℝ} (hθ : ∀ t x, |θ t x| ≤ Sθ t) {S : Finset ι} {j : ι} (hj : j ∉ S)
    (a b : κ) (σ : ι → κ → X) :
    |exp (∑ l, dilutedEnergy p θ r t fun i => S.piecewise (fun i => σ i ∘ Equiv.swap a b) σ i l) -
      exp (∑ l, dilutedEnergy p θ r t
        fun i => (insert j S).piecewise (fun i => σ i ∘ Equiv.swap a b) σ i l)| ≤
      4 * (∑ I with j ∈ I.val, ∑ k ∈ range (r I), Sθ (t I k)) *
        exp (4 * ∑ I, ∑ k ∈ range (r I), Sθ (t I k)) *
        exp (∑ l, dilutedEnergy p θ r t fun i => σ i l) := by
  have hS0 : ∀ t, 0 ≤ Sθ t := fun t => (abs_nonneg _).trans (hθ t fun _ => Classical.arbitrary X)
  have hs0 (C : Finset {I : Finset ι // I.card = p}) :
      0 ≤ ∑ I ∈ C, ∑ k ∈ range (r I), Sθ (t I k) :=
    sum_nonneg fun I _ => sum_nonneg fun k _ => hS0 _
  set y := S.piecewise (fun i => σ i ∘ Equiv.swap a b) σ
  have hy' : (insert j S).piecewise (fun i => σ i ∘ Equiv.swap a b) σ =
    Function.update y j (σ j ∘ Equiv.swap a b) := piecewise_swap_insert hj a b σ
  -- replicas other than `a`, `b` are untouched
  have hR (S' : Finset ι) (l : κ) (hl : l ∉ ({a, b} : Finset κ)) : dilutedEnergy p θ r t
      (fun i => S'.piecewise (fun i => σ i ∘ Equiv.swap a b) σ i l) =
        dilutedEnergy p θ r t fun i => σ i l := by
    simp only [mem_insert, mem_singleton, not_or] at hl
    simp [piecewise_swap_apply_of_ne _ hl.1 hl.2]
  have hsplit (y : ι → X) := sum_filter_add_sum_filter_not univ
    (fun I : {I : Finset ι // I.card = p} => j ∈ I.val)
    fun I => ∑ k ∈ range (r I), θ (t I k) (y ∘ I.val.orderEmbOfFin I.property)
  -- the energies of a replica differ only in the clauses through `j`
  have hd (l : κ) : |dilutedEnergy p θ r t (fun i => y i l) - dilutedEnergy p θ r t
      (fun i => (insert j S).piecewise (fun i => σ i ∘ Equiv.swap a b) σ i l)| ≤
        2 * ∑ I with j ∈ I.val, ∑ k ∈ range (r I), Sθ (t I k) := by
    have hC : ∑ I with j ∉ I.val, ∑ k ∈ range (r I),
        θ (t I k) ((fun i => y i l) ∘ I.val.orderEmbOfFin I.property) =
        ∑ I with j ∉ I.val, ∑ k ∈ range (r I), θ (t I k)
          ((fun i => Function.update y j (σ j ∘ Equiv.swap a b) i l) ∘
            I.val.orderEmbOfFin I.property) := by
      refine sum_congr rfl fun I hI => sum_congr rfl fun k _ => congrArg _ (funext fun m => ?_)
      have hm : I.val.orderEmbOfFin I.property m ≠ j := fun h =>
        (mem_filter.1 hI).2 (h ▸ I.val.orderEmbOfFin_mem I.property m)
      simp only [Function.comp_apply, Function.update_of_ne hm]
    have hsub : dilutedEnergy p θ r t (fun i => y i l) - dilutedEnergy p θ r t
        (fun i => Function.update y j (σ j ∘ Equiv.swap a b) i l) = _ :=
      (congrArg₂ (· - ·) (((hsplit _).symm.trans (congrArg _ hC))) (hsplit _).symm).trans
        (add_sub_add_right_eq_sub _ _ _)
    rw [hy', hsub, two_mul]
    exact (abs_sub _ _).trans (add_le_add (abs_dilutedEnergy_le p θ r t hθ _ _)
      (abs_dilutedEnergy_le p θ r t hθ _ _))
  refine (abs_exp_sum_sub_exp_sum_le_of_forall_notMem (P := {a, b}) (n := 2) card_le_two (hs0 univ)
    (mul_nonneg zero_le_two (hs0 _)) (hR S) (hR _) (fun l _ => abs_dilutedEnergy_le p θ r t hθ _ _)
    (fun l _ => abs_dilutedEnergy_le p θ r t hθ _ _)
    (fun l _ => abs_dilutedEnergy_le p θ r t hθ _ _) fun l _ => hd l).trans_eq ?_
  push_cast
  ring_nf

end Energy

end SpinGlasses
