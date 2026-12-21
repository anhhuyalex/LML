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
  rw [sub_neg_eq_add, ← two_smul ℝ (F ρ), smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]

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
  have hins : {x ∈ J | x ≤ j} = insert j {x ∈ J | x < j} := by
    ext x; simp only [mem_filter, mem_insert]
    constructor
    · rintro ⟨hx, hxj⟩; exact hxj.eq_or_lt.imp id fun h => ⟨hx, h⟩
    · rintro (rfl | ⟨hx, hxj⟩); exacts [⟨hj, le_rfl⟩, ⟨hx, hxj.le⟩]
  rw [hins, piecewise_swap_insert hnot, piecewise_swap_insert hnot, piecewise_swap_update hnot,
    Function.update_idem, Function.update_self]
  have hfix : Function.update ({x ∈ J | x < j}.piecewise (fun i => ρ i ∘ Equiv.swap a b) ρ) j
      ((ρ j ∘ Equiv.swap a b) ∘ Equiv.swap a b) =
        {x ∈ J | x < j}.piecewise (fun i => ρ i ∘ Equiv.swap a b) ρ := by
    rw [Function.update_eq_self_iff, Finset.piecewise_eq_of_notMem _ _ _ hnot]
    funext l; simp
  rw [hfix]
  abel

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
  set s := ∑ I, ∑ k ∈ range (r I), Sθ (t I k)
  set sj := ∑ I with j ∈ I.val, ∑ k ∈ range (r I), Sθ (t I k)
  set c0 := ∑ I with j ∉ I.val, ∑ k ∈ range (r I), Sθ (t I k)
  have hsj : 0 ≤ sj := sum_nonneg fun I _ => sum_nonneg fun k _ => hS0 _
  have hs : c0 + sj = s := sum_filter_not_add_sum_filter _ _ _
  set y := S.piecewise (fun i => σ i ∘ Equiv.swap a b) σ
  set y' := (insert j S).piecewise (fun i => σ i ∘ Equiv.swap a b) σ
  -- the energy of replica `l`, split into the clauses avoiding `j` and those through `j`
  set C : (ι → κ → X) → κ → ℝ := fun z l => ∑ I with j ∉ I.val, ∑ k ∈ range (r I),
    θ (t I k) ((fun i => z i l) ∘ I.val.orderEmbOfFin I.property)
  set D : (ι → κ → X) → κ → ℝ := fun z l => ∑ I with j ∈ I.val, ∑ k ∈ range (r I),
    θ (t I k) ((fun i => z i l) ∘ I.val.orderEmbOfFin I.property)
  have hE : ∀ z l, dilutedEnergy p θ r t (fun i => z i l) = C z l + D z l := fun z l =>
    (sum_filter_not_add_sum_filter _ _ _).symm
  have hC : ∀ l, C y l = C y' l := fun l => by
    refine sum_congr rfl fun I hI => sum_congr rfl fun k _ => congrArg _ (funext fun m => ?_)
    have hm : I.val.orderEmbOfFin I.property m ≠ j := fun h =>
      (mem_filter.1 hI).2 (h ▸ I.val.orderEmbOfFin_mem I.property m)
    simp only [Function.comp_apply, y', piecewise_swap_insert hj, y]
    rw [Function.update_of_ne hm]
  have hCb : ∀ z l, |C z l| ≤ c0 := fun z l => abs_dilutedEnergy_le p θ r t hθ _ _
  have hDb : ∀ z l, |D z l| ≤ sj := fun z l => abs_dilutedEnergy_le p θ r t hθ _ _
  have hEb : ∀ (z : ι → κ → X) l, |dilutedEnergy p θ r t (fun i => z i l)| ≤ s := fun z l => by
    rw [hE, ← hs]; exact (abs_add_le _ _).trans (add_le_add (hCb z l) (hDb z l))
  -- replicas other than `a`, `b` are untouched
  have hR : ∀ l ∉ ({a, b} : Finset κ), dilutedEnergy p θ r t (fun i => y i l) =
      dilutedEnergy p θ r t (fun i => σ i l) ∧
      dilutedEnergy p θ r t (fun i => y' i l) = dilutedEnergy p θ r t (fun i => σ i l) :=
    fun l hl => by
    simp only [mem_insert, mem_singleton, not_or] at hl
    simp [y, y', piecewise_swap_apply_of_ne _ hl.1 hl.2]
  have hpair : ∀ (g : κ → ℝ) (M : ℝ), (∀ l, |g l| ≤ M) →
      |∑ l ∈ ({a, b} : Finset κ), g l| ≤ 2 * M := fun g M h => by
    have hM : 0 ≤ M := (abs_nonneg _).trans (h a)
    have h2 : (({a, b} : Finset κ).card : ℝ) ≤ 2 := by exact_mod_cast card_le_two
    calc |∑ l ∈ ({a, b} : Finset κ), g l| ≤ ∑ l ∈ ({a, b} : Finset κ), |g l| :=
          abs_sum_le_sum_abs _ _
      _ ≤ ({a, b} : Finset κ).card * M := by
          simpa using sum_le_card_nsmul _ _ _ fun l _ => h l
      _ ≤ 2 * M := mul_le_mul_of_nonneg_right h2 hM
  have hsplit : ∀ z, ∑ l, dilutedEnergy p θ r t (fun i => z i l) =
      (∑ l ∈ {a, b}, C z l + ∑ l ∈ {a, b}, D z l) +
        ∑ l ∈ ({a, b} : Finset κ)ᶜ, dilutedEnergy p θ r t (fun i => z i l) := fun z => by
    rw [← sum_add_sum_compl ({a, b} : Finset κ), ← sum_add_distrib]
    simp_rw [hE]
  set R := ∑ l ∈ ({a, b} : Finset κ)ᶜ, dilutedEnergy p θ r t (fun i => σ i l)
  have hRy : ∑ l ∈ ({a, b} : Finset κ)ᶜ, dilutedEnergy p θ r t (fun i => y i l) = R :=
    sum_congr rfl fun l hl => (hR l (mem_compl.1 hl)).1
  have hRy' : ∑ l ∈ ({a, b} : Finset κ)ᶜ, dilutedEnergy p θ r t (fun i => y' i l) = R :=
    sum_congr rfl fun l hl => (hR l (mem_compl.1 hl)).2
  set c := ∑ l ∈ {a, b}, C y l
  set d := ∑ l ∈ {a, b}, D y l
  set d' := ∑ l ∈ {a, b}, D y' l
  have hc' : ∑ l ∈ {a, b}, C y' l = c := sum_congr rfl fun l _ => (hC l).symm
  have hcb : |c| ≤ 2 * c0 := hpair _ _ (hCb y)
  have hDs : ∀ z, |∑ l ∈ ({a, b} : Finset κ), D z l| ≤ 2 * sj := fun z => hpair _ _ (hDb z)
  -- the energy of the pair `a`, `b` at `σ`
  have hPσ : |∑ l ∈ ({a, b} : Finset κ), dilutedEnergy p θ r t (fun i => σ i l)| ≤ 2 * s :=
    hpair _ _ (hEb σ)
  have hσ : exp (∑ l, dilutedEnergy p θ r t fun i => σ i l) =
      exp (∑ l ∈ ({a, b} : Finset κ), dilutedEnergy p θ r t (fun i => σ i l)) * exp R := by
    rw [← exp_add, sum_add_sum_compl]
  rw [hsplit y, hsplit y', hRy, hRy', hc', exp_add, exp_add, exp_add, exp_add, ← sub_mul,
    ← mul_sub, hσ, abs_mul, abs_mul, abs_of_pos (exp_pos R), abs_of_pos (exp_pos c)]
  have hdd : |exp d - exp d'| ≤ exp (2 * sj) * (4 * sj) :=
    (abs_exp_sub_exp_le_of_abs_le (hDs y) (hDs y')).trans (mul_le_mul_of_nonneg_left
      ((abs_sub _ _).trans (by linarith [hDs y, hDs y'])) (exp_pos _).le)
  have hcexp : exp c ≤ exp (2 * c0) := exp_le_exp.2 (le_of_abs_le hcb)
  have hP : 1 ≤ exp (∑ l ∈ ({a, b} : Finset κ), dilutedEnergy p θ r t (fun i => σ i l)) *
      exp (2 * s) := by
    rw [← exp_add, one_le_exp_iff]; linarith [neg_abs_le
      (∑ l ∈ ({a, b} : Finset κ), dilutedEnergy p θ r t (fun i => σ i l))]
  have h4 : exp (4 * s) = exp (2 * c0) * exp (2 * sj) * exp (2 * s) := by
    rw [← exp_add, ← exp_add, ← hs]; ring_nf
  rw [h4]
  calc exp c * |exp d - exp d'| * exp R
      ≤ exp (2 * c0) * (exp (2 * sj) * (4 * sj)) * exp R := by gcongr
    _ ≤ exp (2 * c0) * (exp (2 * sj) * (4 * sj)) * exp R *
        (exp (∑ l ∈ ({a, b} : Finset κ), dilutedEnergy p θ r t (fun i => σ i l)) *
          exp (2 * s)) := le_mul_of_one_le_right (by positivity) hP
    _ = _ := by ring

end Energy

end SpinGlasses
