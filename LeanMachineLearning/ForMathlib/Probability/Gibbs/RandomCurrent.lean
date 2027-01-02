/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Topology.Algebra.InfiniteSum.PiProd
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Nat.Choose.Cast
public import Mathlib.Data.Pi.Interval
public import Mathlib.RingTheory.IntegralDomain

/-!
# The random current representation and the switching lemma

Let `X` be a finite group of configurations and `χ e : X →* ℤˣ` characters with values `±1`, the
interactions, with couplings `J e`. A *current* is a function `n : E → ℕ`; its weight is
`∏ e, J e ^ n e / (n e)!` and its *source* is the character `∏ e, χ e ^ n e`. Expanding the
exponential of the energy turns every correlation function into a sum over the currents with a given
source. The switching lemma moves sources between two currents.

For the Ising model on a graph `X = V → ℤˣ`, `χ e` is the product of the two spins of an edge, and
the source of a current is the product of the spins at the vertices of odd degree. Fields and
many-body interactions are further characters, so that no ghost vertex is needed. No sign condition
on the couplings is used.

## Main results

* `MeasureTheory.Current.hasSum_current`: the random current representation.
* `MeasureTheory.Current.card_prod_eq`: subsets with a given product in a group of exponent two.
* `MeasureTheory.Current.tsum_switching_subset`, `tsum_switching`: the switching lemma.
* `MeasureTheory.Current.tsum_current_mul_le_sum_boundary`: the Simon–Lieb inequality for currents.
* `MeasureTheory.Current.tsum_current_mul_sub`: truncated correlations as a double current.
* `MeasureTheory.Current.tsum_pair_eq_mul_of_disjoint`: factorization over independent edge sets.

## References

* R. B. Griffiths, C. A. Hurst, S. Sherman, *Concavity of magnetization of an Ising ferromagnet in
  a positive external field*, J. Math. Phys. 11 (1970), 790–795.
* M. Aizenman, *Geometric analysis of `φ⁴` fields and Ising models*, Comm. Math. Phys. 86 (1982),
  1–48.
* H. Duminil-Copin, V. Tassion, *A new proof of the sharpness of the phase transition for Bernoulli
  percolation and the Ising model*, Comm. Math. Phys. 343 (2016), 725–745, Lemma 2.2.
-/

public section

open Finset
open scoped Nat symmDiff

namespace MeasureTheory.Current

/-- In a commutative group of exponent two, either no subset of a family has the product `ψ`, or
as many subsets have the product `ψ` as have the product `1`. -/
theorem card_prod_eq {A D : Type*} [Fintype A] [CommGroup D] [DecidableEq D]
    (hD : ∀ x : D, x * x = 1) (g : A → D) (ψ : D) :
    #{s : Finset A | ∏ a ∈ s, g a = ψ} =
      if ∃ s : Finset A, ∏ a ∈ s, g a = ψ then #{s : Finset A | ∏ a ∈ s, g a = 1} else 0 := by
  classical
  have hmul (s t : Finset A) : ∏ a ∈ s ∆ t, g a = (∏ a ∈ s, g a) * ∏ a ∈ t, g a := by
    have hsq : (∏ a ∈ s ∩ t, g a) * ∏ a ∈ s ∩ t, g a = 1 := hD _
    have hs := prod_inter_mul_prod_sdiff s t g
    have ht := prod_inter_mul_prod_sdiff t s g
    rw [inter_comm t s] at ht
    rw [← hs, ← ht, symmDiff_def, prod_union disjoint_sdiff_sdiff,
      mul_mul_mul_comm, hsq, one_mul]
  split_ifs with h
  swap
  · exact card_eq_zero.2 (filter_eq_empty_iff.2 fun s _ hs ↦ h ⟨s, hs⟩)
  obtain ⟨t, ht⟩ := h
  refine card_nbij' (· ∆ t) (· ∆ t) (fun s hs ↦ ?_) (fun s hs ↦ ?_)
    (fun s _ ↦ symmDiff_symmDiff_cancel_right _ _)
    fun s _ ↦ symmDiff_symmDiff_cancel_right _ _
  · simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hs ⊢
    rw [hmul, hs, ht, hD]
  · simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hs ⊢
    rw [hmul, hs, one_mul, ht]

variable {X E : Type*} [Group X] [Fintype E] [DecidableEq E] (χ : E → X →* ℤˣ) (J : E → ℝ)

/-- The source of a current. -/
local notation "∂ " n:max => ∏ e, χ e ^ (n : E → ℕ) e

/-- The weight of a current. -/
local notation "w " n:max => ∏ e, J e ^ (n : E → ℕ) e / ((n : E → ℕ) e)!

omit [Group X] in
/-- A character with values `±1` is its own inverse. -/
theorem character_mul_self {M : Type*} [MulOneClass M] (ρ : M →* ℤˣ) : ρ * ρ = 1 :=
  MonoidHom.ext fun x ↦ Int.units_mul_self (ρ x)

/-- Counting the sub-currents `m ≤ N` with a given source, with their multiplicities, is counting
subsets of the multiset of the edges of `N`. -/
private lemma sum_Iic_prod_choose_eq_card [DecidableEq (X →* ℤˣ)] (N : E → ℕ) (ψ : X →* ℤˣ) :
    ∑ m ∈ Iic N with (∂ m) = ψ, ∏ e, (N e).choose (m e) =
      #{s : Finset (Σ e, Fin (N e)) | ∏ a ∈ s, χ a.1 = ψ} := by
  set T : Finset (∀ e, Finset (Fin (N e))) := {t | ∏ e, χ e ^ #(t e) = ψ} with hT
  have h1 : #{s : Finset (Σ e, Fin (N e)) | ∏ a ∈ s, χ a.1 = ψ} = #T := by
    have hprod (t : ∀ e, Finset (Fin (N e))) :
        ∏ a ∈ univ.sigma t, χ a.1 = ∏ e, χ e ^ #(t e) := by
      rw [prod_sigma]
      simp
    have hself (s : Finset (Σ e, Fin (N e))) :
        (univ.sigma fun e ↦ {i | (⟨e, i⟩ : Σ e, Fin (N e)) ∈ s}) = s := by
      ext ⟨e, i⟩
      simp
    set f : Finset (Σ e, Fin (N e)) → ∀ e, Finset (Fin (N e)) :=
      fun s e ↦ {i | (⟨e, i⟩ : Σ e, Fin (N e)) ∈ s} with hf
    set g : (∀ e, Finset (Fin (N e))) → Finset (Σ e, Fin (N e)) := fun t ↦ univ.sigma t with hg
    have hgf (s) : g (f s) = s := hself s
    have hfg (t) : f (g t) = t := funext fun e ↦ by
      ext i
      simp [hf, hg]
    refine card_nbij' f g (fun s hs ↦ ?_) (fun t ht ↦ ?_) (fun s _ ↦ hgf s) fun t _ ↦ hfg t
    · simp only [hT, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hs ⊢
      rw [← hprod, show univ.sigma (f s) = s from hgf s, hs]
    · simp only [hT, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at ht ⊢
      rw [show g t = univ.sigma t from rfl, hprod, ht]
  have hmaps : ∀ t ∈ T, (fun e ↦ #(t e)) ∈ {m ∈ Iic N | (∂ m) = ψ} := fun t ht ↦ by
    refine mem_filter.2 ⟨mem_Iic.2 fun e ↦ ?_, (mem_filter.1 ht).2⟩
    simpa using card_le_univ (t e)
  rw [h1, card_eq_sum_card_fiberwise hmaps]
  refine sum_congr rfl fun m hm ↦ ?_
  have hfib : {t ∈ T | (fun e ↦ #(t e)) = m} =
      Fintype.piFinset fun e ↦ powersetCard (m e) univ := by
    ext t
    simp only [hT, mem_filter, mem_univ, true_and, Fintype.mem_piFinset, mem_powersetCard,
      subset_univ, funext_iff, and_iff_right_iff_imp]
    intro h
    simp_rw [h]
    exact (mem_filter.1 hm).2
  rw [hfib, Fintype.card_piFinset]
  simp

omit [DecidableEq E] in
/-- The weights of the currents are summable. -/
theorem summable_current_weight : Summable fun n : E → ℕ ↦ w n :=
  summable_prod_pi (f := fun e k ↦ J e ^ k / k !) fun e ↦ Real.summable_pow_div_factorial (J e)

omit [DecidableEq E] in
/-- The Boltzmann factor expanded in currents. -/
private lemma hasSum_weight_mul_source (x : X) :
    HasSum (fun n : E → ℕ ↦ (w n) * (((∂ n) x : ℤ) : ℝ))
      (Real.exp (∑ e, J e * ((χ e x : ℤ) : ℝ))) := by
  set f : E → ℕ → ℝ := fun e k ↦ (J e * ((χ e x : ℤ) : ℝ)) ^ k / k ! with hf
  have hs (e : E) : Summable (f e) := Real.summable_pow_div_factorial _
  have hterm (n : E → ℕ) : ∏ e, f e (n e) = (w n) * (((∂ n) x : ℤ) : ℝ) := by
    simp only [hf, mul_pow, prod_apply, pow_apply, Units.coe_prod,
      Units.val_pow_eq_pow_val, Int.cast_prod, Int.cast_pow, ← prod_mul_distrib]
    exact prod_congr rfl fun e _ ↦ by ring
  have hval : ∏ e, ∑' k, f e k = Real.exp (∑ e, J e * ((χ e x : ℤ) : ℝ)) := by
    rw [Real.exp_sum]
    refine prod_congr rfl fun e _ ↦ ?_
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  have := (summable_prod_pi hs).hasSum
  rw [tsum_prod_pi hs, hval] at this
  exact this.congr_fun fun n ↦ (hterm n).symm

omit [DecidableEq E] in
/-- **The random current representation**: a correlation function is the total weight of the
currents with the corresponding source. -/
theorem hasSum_current [Fintype X] [DecidableEq (X →* ℤˣ)] (ψ : X →* ℤˣ) :
    HasSum (fun n : E → ℕ ↦ if (∂ n) = ψ then Fintype.card X * w n else 0)
      (∑ x, ((ψ x : ℤ) : ℝ) * Real.exp (∑ e, J e * ((χ e x : ℤ) : ℝ))) := by
  have h := hasSum_sum fun x (_ : x ∈ univ) ↦
    (hasSum_weight_mul_source χ J x).mul_left ((ψ x : ℤ) : ℝ)
  refine h.congr_fun fun n ↦ ?_
  set ρ : X →* ℝ := ((Int.castRingHom ℝ).toMonoidHom.comp (Units.coeHom ℤ)).comp (ψ * ∂ n) with hρ
  have hsum : ∑ x, ((ψ x : ℤ) : ℝ) * ((w n) * (((∂ n) x : ℤ) : ℝ)) = (w n) * ∑ x, ρ x := by
    rw [mul_sum]
    refine sum_congr rfl fun x _ ↦ ?_
    simp [hρ]
    ring
  have hiff : (∂ n) = ψ ↔ ψ * (∂ n) = 1 := by
    constructor
    · intro h
      rw [h, character_mul_self]
    · intro h
      exact mul_left_cancel (h.trans (character_mul_self ψ).symm)
  rw [hsum]
  split_ifs with hn
  · have h1 : ρ = 1 := by
      ext x
      simp [hρ, hiff.1 hn]
    simp [h1, mul_comm]
  · have h1 : ρ ≠ 1 := fun h1 ↦ hn <| hiff.2 <| MonoidHom.ext fun x ↦ by
      have h2 : ((((ψ * ∂ n) x : ℤˣ) : ℤ) : ℝ) = 1 := DFunLike.congr_fun h1 x
      rw [one_apply]
      exact Units.ext (Int.cast_injective (α := ℝ) (h2.trans Int.cast_one.symm))
    rw [sum_hom_units_eq_zero ρ h1, mul_zero]

omit [DecidableEq E] in
/-- The weight of a current times the falling factorials of the part which was added to it. -/
theorem current_weight_mul_descFactorial (m k : E → ℕ) :
    (w (m + k)) * ∏ e, (((m + k) e).descFactorial (k e) : ℝ) = (∏ e, J e ^ k e) * w m := by
  rw [← prod_mul_distrib, ← prod_mul_distrib]
  refine prod_congr rfl fun e _ ↦ ?_
  have h := Nat.factorial_mul_descFactorial (Nat.le_add_left (k e) (m e))
  rw [Nat.add_sub_cancel] at h
  have h0 : (((m e + k e).descFactorial (k e) : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.2 (mt Nat.descFactorial_eq_zero_iff_lt.1 (by omega))
  have hm : ((m e)! : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  rw [Pi.add_apply, ← h, Nat.cast_mul, pow_add]
  field_simp

omit [DecidableEq E] in
/-- **Factorial moments of a current**: inserting the falling factorials `(n e)_(k e)` into the sum
over the currents with source `ψ` multiplies it by `∏ e, J e ^ k e` and moves the source to
`ψ * ∂ k`. -/
theorem tsum_current_mul_descFactorial [DecidableEq (X →* ℤˣ)] (ψ : X →* ℤˣ) (k : E → ℕ) :
    ∑' n : E → ℕ, (if (∂ n) = ψ then (w n) * ∏ e, ((n e).descFactorial (k e) : ℝ) else 0) =
      (∏ e, J e ^ k e) * ∑' n : E → ℕ, if (∂ n) = ψ * ∂ k then w n else 0 := by
  rw [← tsum_mul_left, ← (add_left_injective k).tsum_eq]
  · refine tsum_congr fun m ↦ ?_
    have hsource : (∂ (m + k)) = ψ ↔ (∂ m) = ψ * ∂ k := by
      simp only [Pi.add_apply, pow_add, prod_mul_distrib]
      constructor
      · intro h
        rw [← h, mul_assoc, character_mul_self, mul_one]
      · intro h
        rw [h, mul_assoc, character_mul_self, mul_one]
    by_cases hm : (∂ m) = ψ * ∂ k
    · rw [ite_eq_left (hsource.2 hm), ite_eq_left hm, current_weight_mul_descFactorial]
    · rw [ite_eq_right (mt hsource.1 hm), ite_eq_right hm, mul_zero]
  · intro n hn
    rw [Function.mem_support] at hn
    refine ⟨n - k, funext fun e ↦ Nat.sub_add_cancel (not_lt.1 fun he ↦ hn ?_)⟩
    have h0 : ∏ e, (((n e).descFactorial (k e) : ℕ) : ℝ) = 0 :=
      prod_eq_zero (mem_univ e) (by rw [Nat.descFactorial_eq_zero_iff_lt.2 he, Nat.cast_zero])
    rw [h0, mul_zero, ite_self]

omit [DecidableEq E] in
/-- With nonnegative couplings, the weight of a current is nonnegative. -/
theorem current_weight_nonneg (hJ : ∀ e, 0 ≤ J e) (n : E → ℕ) : 0 ≤ w n :=
  prod_nonneg fun e _ ↦ div_nonneg (pow_nonneg (hJ e) _) (Nat.cast_nonneg _)

omit [DecidableEq E] in
/-- With nonnegative couplings, a sum over currents is nonnegative. -/
theorem tsum_current_nonneg (hJ : ∀ e, 0 ≤ J e) (P : (E → ℕ) → Prop) [DecidablePred P] :
    0 ≤ ∑' n : E → ℕ, if P n then w n else 0 :=
  tsum_nonneg fun n ↦ by
    split_ifs
    · exact current_weight_nonneg J hJ n
    · exact le_rfl

omit [DecidableEq E] in
/-- With nonnegative couplings, a double current of a nonnegative function is nonnegative. -/
theorem tsum_current_pair_nonneg (hJ : ∀ e, 0 ≤ J e) (P : (E → ℕ) × (E → ℕ) → Prop)
    [DecidablePred P] {F : (E → ℕ) → ℝ} (hF : ∀ n, 0 ≤ F n) :
    0 ≤ ∑' p : (E → ℕ) × (E → ℕ), if P p then (w p.1) * (w p.2) * F (p.1 + p.2) else 0 :=
  tsum_nonneg fun p ↦ by
    split_ifs
    · exact mul_nonneg (mul_nonneg (current_weight_nonneg J hJ _)
        (current_weight_nonneg J hJ _)) (hF _)
    · exact le_rfl

/-- Some set of units of the current `M` has source `ψ` if and only if some sub-current of `M`
has source `ψ`. -/
private lemma exists_prod_eq_iff_exists_subcurrent (M : E → ℕ) (ψ : X →* ℤˣ) :
    (∃ s : Finset (Σ e, Fin (M e)), ∏ a ∈ s, χ a.1 = ψ) ↔ ∃ k ∈ Iic M, (∂ k) = ψ := by
  have : DecidableEq (X →* ℤˣ) := Classical.decEq _
  have hcard : (∃ s : Finset (Σ e, Fin (M e)), ∏ a ∈ s, χ a.1 = ψ) ↔
      0 < ∑ m ∈ Iic M with (∂ m) = ψ, ∏ e, (M e).choose (m e) := by
    rw [sum_Iic_prod_choose_eq_card, card_pos, filter_nonempty_iff]
    simp
  rw [hcard]
  constructor
  · intro h
    obtain ⟨k, hk, -⟩ := exists_ne_zero_of_sum_ne_zero h.ne'
    exact ⟨k, (mem_filter.1 hk).1, (mem_filter.1 hk).2⟩
  · rintro ⟨k, hk, hk2⟩
    refine sum_pos' (fun _ _ ↦ Nat.zero_le _) ⟨k, mem_filter.2 ⟨hk, hk2⟩, ?_⟩
    exact prod_pos fun e _ ↦ Nat.choose_pos (mem_Iic.1 hk e)

/-- The switching lemma at a fixed total current `N`, the second current running over the
sub-currents of `M`, where `M` agrees with `N` or vanishes on each edge. -/
private lemma sum_Iic_switching [DecidableEq (X →* ℤˣ)] (ψ₁ ψ₂ : X →* ℤˣ) (N M : E → ℕ)
    (hM : ∀ e, M e = N e ∨ M e = 0) (c : ℝ) :
    ∑ m ∈ Iic M, (if (∂ (N - m)) = ψ₁ ∧ (∂ m) = ψ₂ then (w (N - m)) * (w m) * c else 0) =
      ∑ m ∈ Iic M, if (∂ (N - m)) = ψ₁ * ψ₂ ∧ (∂ m) = 1 then
        (w (N - m)) * (w m) * (c * if ∃ k ∈ Iic M, (∂ k) = ψ₂ then 1 else 0) else 0 := by
  have hMN : M ≤ N := fun e ↦ (hM e).elim le_of_eq fun h ↦ h ▸ Nat.zero_le _
  have hsub {m : E → ℕ} (hm : m ∈ Iic M) : m ∈ Iic N := mem_Iic.2 ((mem_Iic.1 hm).trans hMN)
  have hchoose {m : E → ℕ} (hm : m ∈ Iic M) (e : E) : (N e).choose (m e) = (M e).choose (m e) := by
    rcases hM e with h | h
    · rw [h]
    · have h0 : m e = 0 := Nat.le_zero.1 (h ▸ mem_Iic.1 hm e)
      rw [h0, Nat.choose_zero_right, Nat.choose_zero_right]
  have hsrc {m : E → ℕ} (hm : m ∈ Iic N) : (∂ (N - m)) * (∂ m) = ∂ N := by
    rw [← prod_mul_distrib]
    refine prod_congr rfl fun e _ ↦ ?_
    rw [← pow_add, Pi.sub_apply, Nat.sub_add_cancel (mem_Iic.1 hm e)]
  have hw {m : E → ℕ} (hm : m ∈ Iic N) :
      (w (N - m)) * (w m) = (w N) * ∏ e, ((N e).choose (m e) : ℝ) := by
    rw [← prod_mul_distrib, ← prod_mul_distrib]
    refine prod_congr rfl fun e _ ↦ ?_
    have h := mem_Iic.1 hm e
    rw [Pi.sub_apply, Nat.cast_choose ℝ h]
    have : J e ^ N e = J e ^ (N e - m e) * J e ^ m e := by
      rw [← pow_add, Nat.sub_add_cancel h]
    rw [this]
    field_simp
  have hside (ρ₁ ρ₂ : X →* ℤˣ) (c : ℝ) :
      ∑ m ∈ Iic M, (if (∂ (N - m)) = ρ₁ ∧ (∂ m) = ρ₂ then (w (N - m)) * (w m) * c else 0) =
        if (∂ N) = ρ₁ * ρ₂ then
          (w N) * c * (#{s : Finset (Σ e, Fin (M e)) | ∏ a ∈ s, χ a.1 = ρ₂} : ℝ) else 0 := by
    have hcond {m : E → ℕ} (hm : m ∈ Iic M) :
        (∂ (N - m)) = ρ₁ ∧ (∂ m) = ρ₂ ↔ (∂ N) = ρ₁ * ρ₂ ∧ (∂ m) = ρ₂ := by
      refine and_congr_left fun h2 ↦ ?_
      rw [← hsrc (hsub hm), h2]
      exact ⟨fun h ↦ by rw [h], mul_right_cancel⟩
    rw [sum_congr rfl fun m hm ↦ if_congr (hcond hm) rfl rfl]
    simp only [ite_and]
    split_ifs with hN
    swap
    · exact sum_const_zero
    rw [← sum_Iic_prod_choose_eq_card, Nat.cast_sum, mul_sum, sum_filter]
    refine sum_congr rfl fun m hm ↦ if_congr Iff.rfl ?_ rfl
    rw [hw (hsub hm), Nat.cast_prod,
      prod_congr rfl fun e (_ : e ∈ univ) ↦ congrArg (Nat.cast : ℕ → ℝ) (hchoose hm e)]
    ring
  rw [hside, hside, card_prod_eq character_mul_self (fun a : Σ e, Fin (M e) ↦ χ a.1) ψ₂,
    mul_one, if_congr (exists_prod_eq_iff_exists_subcurrent χ M ψ₂) rfl rfl]
  split_ifs <;> simp

/-- A sum over pairs of currents, organised by the total current. -/
private lemma tsum_prod_eq_tsum_sum_Iic {f : (E → ℕ) × (E → ℕ) → ℝ} (hf : Summable f) :
    ∑' p, f p = ∑' N : E → ℕ, ∑ m ∈ Iic N, f (N - m, m) := by
  let e : (Σ N : E → ℕ, Iic N) ≃ (E → ℕ) × (E → ℕ) :=
    { toFun := fun q ↦ (q.1 - q.2.val, q.2.val)
      invFun := fun p ↦ ⟨p.1 + p.2, p.2, mem_Iic.2 le_add_self⟩
      left_inv := by
        rintro ⟨N, m, hm⟩
        have h : N - m + m = N := funext fun e ↦ Nat.sub_add_cancel (mem_Iic.1 hm e)
        refine Sigma.subtype_ext h rfl
      right_inv := fun p ↦ Prod.ext (funext fun _ ↦ Nat.add_sub_cancel _ _) rfl }
  rw [← e.tsum_eq, Summable.tsum_sigma' (fun _ ↦ Summable.of_finite)]
  · exact tsum_congr fun N ↦ (tsum_fintype _).trans (sum_coe_sort (Iic N) fun m ↦ f (N - m, m))
  · exact (Equiv.summable_iff e).2 hf

omit [DecidableEq E] in
/-- A double current weighted by a bounded function converges. -/
theorem summable_current_pair {P : (E → ℕ) × (E → ℕ) → Prop} [DecidablePred P]
    {F : (E → ℕ) → ℝ} {C : ℝ} (hF : ∀ n, |F n| ≤ C) :
    Summable fun p : (E → ℕ) × (E → ℕ) ↦
      if P p then (w p.1) * (w p.2) * F (p.1 + p.2) else 0 := by
  have h := (summable_current_weight J).abs.mul_of_nonneg (summable_current_weight J).abs
    (fun _ ↦ abs_nonneg _) fun _ ↦ abs_nonneg _
  refine Summable.of_norm_bounded (h.mul_right C) fun p ↦ ?_
  have hC : 0 ≤ C := (abs_nonneg _).trans (hF 0)
  rw [Real.norm_eq_abs]
  split_ifs
  · rw [abs_mul, abs_mul]
    exact mul_le_mul_of_nonneg_left (hF _) (mul_nonneg (abs_nonneg _) (abs_nonneg _))
  · rw [abs_zero]
    exact mul_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) hC

/-- **The switching lemma** (Griffiths–Hurst–Sherman), with the second current carried by the
edges of `A`. In a sum over pairs of currents with sources `ψ₁` and `ψ₂`, the source `ψ₂` can be
moved to the first current, at the price of the indicator that the total current has a sub-current
on `A` with source `ψ₂`. -/
theorem tsum_switching_subset [DecidableEq (X →* ℤˣ)] (A : Finset E) (ψ₁ ψ₂ : X →* ℤˣ)
    {F : (E → ℕ) → ℝ} {C : ℝ} (hF : ∀ n, |F n| ≤ C) :
    ∑' p : (E → ℕ) × (E → ℕ),
        (if (∂ p.1) = ψ₁ ∧ (∂ p.2) = ψ₂ ∧ ∀ e ∉ A, p.2 e = 0 then
          (w p.1) * (w p.2) * F (p.1 + p.2) else 0) =
      ∑' p : (E → ℕ) × (E → ℕ),
        if (∂ p.1) = ψ₁ * ψ₂ ∧ (∂ p.2) = 1 ∧ ∀ e ∉ A, p.2 e = 0 then
          (w p.1) * (w p.2) * (F (p.1 + p.2) *
            if ∃ k ∈ Iic fun e ↦ if e ∈ A then (p.1 + p.2) e else 0, (∂ k) = ψ₂ then 1 else 0)
        else 0 := by
  have hF' (n : E → ℕ) : |F n *
      if ∃ k ∈ Iic fun e ↦ if e ∈ A then n e else 0, (∂ k) = ψ₂ then (1 : ℝ) else 0| ≤ C := by
    split_ifs
    · simpa using hF n
    · simpa using (abs_nonneg _).trans (hF n)
  rw [tsum_prod_eq_tsum_sum_Iic (summable_current_pair J hF),
    tsum_prod_eq_tsum_sum_Iic (summable_current_pair J
      (F := fun n ↦ F n *
        if ∃ k ∈ Iic fun e ↦ if e ∈ A then n e else 0, (∂ k) = ψ₂ then (1 : ℝ) else 0) hF')]
  refine tsum_congr fun N ↦ ?_
  set M : E → ℕ := fun e ↦ if e ∈ A then N e else 0 with hMdef
  have hM (e : E) : M e = N e ∨ M e = 0 := by
    by_cases h : e ∈ A
    · exact .inl (ite_eq_left h)
    · exact .inr (ite_eq_right h)
  have hMN : M ≤ N := fun e ↦ (hM e).elim le_of_eq fun h ↦ h ▸ Nat.zero_le _
  have hN {m : E → ℕ} (hm : m ∈ Iic N) : N - m + m = N :=
    funext fun e ↦ Nat.sub_add_cancel (mem_Iic.1 hm e)
  have hzero {m : E → ℕ} (hm : m ∈ Iic N) : (∀ e ∉ A, m e = 0) ↔ m ∈ Iic M := by
    refine ⟨fun h ↦ mem_Iic.2 fun e ↦ ?_, fun h e he ↦ ?_⟩
    · by_cases he : e ∈ A
      · simpa [hMdef, he] using mem_Iic.1 hm e
      · simp [h e he]
    · simpa [hMdef, he] using mem_Iic.1 h e
  have hres (f : (E → ℕ) → ℝ) (P : (E → ℕ) → Prop) [DecidablePred P] :
      ∑ m ∈ Iic N, (if P m ∧ ∀ e ∉ A, m e = 0 then f m else 0) =
        ∑ m ∈ Iic M, if P m then f m else 0 := by
    rw [← sum_subset (Iic_subset_Iic.2 hMN) fun m hm h ↦ ite_eq_right fun h' ↦ h
      ((hzero hm).1 h'.2)]
    exact sum_congr rfl fun m hm ↦ if_congr
      (and_iff_left ((hzero (Iic_subset_Iic.2 hMN hm)).2 hm)) rfl rfl
  simp only [← and_assoc]
  refine (sum_congr rfl fun m hm ↦ ?_).trans ((hres (fun m ↦ (w (N - m)) * (w m) * F N)
    (fun m ↦ (∂ (N - m)) = ψ₁ ∧ (∂ m) = ψ₂)).trans
      ((sum_Iic_switching χ J ψ₁ ψ₂ N M hM (F N)).trans
        ((hres (fun m ↦ (w (N - m)) * (w m) * (F N * if ∃ k ∈ Iic M, (∂ k) = ψ₂ then 1 else 0))
          (fun m ↦ (∂ (N - m)) = ψ₁ * ψ₂ ∧ (∂ m) = 1)).symm.trans
            (sum_congr rfl fun m hm ↦ ?_))))
  · rw [hN hm]
  · rw [hN hm]

/-- **The switching lemma** (Griffiths–Hurst–Sherman). In a sum over pairs of currents with sources
`ψ₁` and `ψ₂`, the source `ψ₂` can be moved to the first current, at the price of the indicator
that the total current has a sub-current with source `ψ₂`. -/
theorem tsum_switching [DecidableEq (X →* ℤˣ)] (ψ₁ ψ₂ : X →* ℤˣ) {F : (E → ℕ) → ℝ} {C : ℝ}
    (hF : ∀ n, |F n| ≤ C) :
    ∑' p : (E → ℕ) × (E → ℕ), (if (∂ p.1) = ψ₁ ∧ (∂ p.2) = ψ₂ then
        (w p.1) * (w p.2) * F (p.1 + p.2) else 0) =
      ∑' p : (E → ℕ) × (E → ℕ), if (∂ p.1) = ψ₁ * ψ₂ ∧ (∂ p.2) = 1 then
        (w p.1) * (w p.2) *
          (F (p.1 + p.2) * if ∃ k ∈ Iic (p.1 + p.2), (∂ k) = ψ₂ then 1 else 0) else 0 := by
  have h := tsum_switching_subset χ J univ ψ₁ ψ₂ hF
  simp only [mem_univ, not_true_eq_false, IsEmpty.forall_iff, implies_true, and_true,
    ite_true] at h
  exact h

omit [DecidableEq E] in
/-- A product of two sums over currents as a sum over pairs of currents. -/
private lemma tsum_mul_tsum_eq_tsum_pair (P Q : (E → ℕ) → Prop) [DecidablePred P]
    [DecidablePred Q] :
    (∑' n : E → ℕ, if P n then w n else 0) * ∑' n : E → ℕ, (if Q n then w n else 0) =
      ∑' p : (E → ℕ) × (E → ℕ), if P p.1 ∧ Q p.2 then (w p.1) * (w p.2) * 1 else 0 := by
  have h (R : (E → ℕ) → Prop) [DecidablePred R] :
      Summable fun n : E → ℕ ↦ ‖if R n then w n else 0‖ := by
    refine (summable_current_weight J).abs.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ ?_
    split_ifs
    · exact le_of_eq (Real.norm_eq_abs _)
    · rw [norm_zero]
      exact abs_nonneg _
  rw [tsum_mul_tsum_of_summable_norm (h P) (h Q)]
  refine tsum_congr fun p ↦ ?_
  split_ifs <;> simp_all

/-- **Truncated correlations as a double current.** The difference
`Z (ψ ρ) Z 1 - Z ψ Z ρ` is the weight of the pairs of currents with sources `ψ ρ` and `1` whose
total current has no sub-current with source `ρ`. -/
theorem tsum_current_mul_sub [DecidableEq (X →* ℤˣ)] (ψ ρ : X →* ℤˣ) :
    (∑' n : E → ℕ, if (∂ n) = ψ * ρ then w n else 0) *
          (∑' n : E → ℕ, if (∂ n) = 1 then w n else 0) -
        (∑' n : E → ℕ, if (∂ n) = ψ then w n else 0) *
          (∑' n : E → ℕ, if (∂ n) = ρ then w n else 0) =
      ∑' p : (E → ℕ) × (E → ℕ), if (∂ p.1) = ψ * ρ ∧ (∂ p.2) = 1 then
        (w p.1) * (w p.2) * (if ∃ k ∈ Iic (p.1 + p.2), (∂ k) = ρ then 0 else 1) else 0 := by
  rw [tsum_mul_tsum_eq_tsum_pair J (fun n ↦ (∂ n) = ψ * ρ) (fun n ↦ (∂ n) = 1),
    tsum_mul_tsum_eq_tsum_pair J (fun n ↦ (∂ n) = ψ) (fun n ↦ (∂ n) = ρ),
    tsum_switching χ J ψ ρ (F := fun _ ↦ 1) (C := 1) (fun _ ↦ by simp),
    ← Summable.tsum_sub (summable_current_pair J (F := fun _ ↦ 1) (C := 1) fun _ ↦ by simp)
      (summable_current_pair J (F := fun n ↦ 1 * if ∃ k ∈ Iic n, (∂ k) = ρ then (1 : ℝ) else 0)
        (C := 1) fun n ↦ by split_ifs <;> simp)]
  refine tsum_congr fun p ↦ ?_
  split_ifs <;> ring

/-- A product supported on two disjoint sets of edges. -/
private lemma prod_eq_mul_of_disjoint {M : Type*} [CommMonoid M] {A B : Finset E}
    (hAB : Disjoint A B) (f : E → M) (hf : ∀ e ∉ A ∪ B, f e = 1) :
    ∏ e, f e = (∏ a : A, f a) * ∏ b : B, f b := by
  rw [← prod_subset (subset_univ (A ∪ B)) fun e _ he ↦ hf e he, prod_union hAB,
    ← prod_coe_sort A, ← prod_coe_sort B]

/-- A current supported on two sets of edges with independent characters has the source `γ δ` if
and only if its two parts have the sources `γ` and `δ`. -/
private lemma source_eq_mul_iff {A B : Finset E} (hAB : Disjoint A B) {H K : Subgroup (X →* ℤˣ)}
    (hH : ∀ a ∈ A, χ a ∈ H) (hK : ∀ b ∈ B, χ b ∈ K) (hHK : Disjoint H K) {γ δ : X →* ℤˣ}
    (hγ : γ ∈ H) (hδ : δ ∈ K) {n : E → ℕ}
    (hn : ∀ e ∉ A ∪ B, n e = 0) :
    (∂ n) = γ * δ ↔ ∏ a : A, χ a ^ n a = γ ∧ ∏ b : B, χ b ^ n b = δ := by
  classical
  rw [prod_eq_mul_of_disjoint hAB (fun e ↦ χ e ^ n e) fun e he ↦ by rw [hn e he, pow_zero]]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h.1, h.2]⟩
  have hm : ∏ a : A, χ a ^ n a ∈ H := prod_mem fun a _ ↦ pow_mem (hH a a.property) _
  have hk : ∏ b : B, χ b ^ n b ∈ K := prod_mem fun b _ ↦ pow_mem (hK b b.property) _
  have hq : γ⁻¹ * ∏ a : A, χ a ^ n a = δ * (∏ b : B, χ b ^ n b)⁻¹ := by
    rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, eq_mul_inv_iff_mul_eq, h]
  have h1 := Subgroup.disjoint_def.1 hHK (mul_mem (inv_mem hγ) hm) (hq ▸ mul_mem hδ (inv_mem hk))
  refine ⟨(inv_mul_eq_one.1 h1).symm, ?_⟩
  rw [hq] at h1
  exact (mul_inv_eq_one.1 h1).symm

omit [Fintype E] in
/-- A sum over pairs of currents supported on two disjoint sets of edges is a sum over pairs of
currents on each of them. -/
private lemma tsum_pair_eq_tsum_restrict {A B : Finset E} (hAB : Disjoint A B)
    {f : (E → ℕ) × (E → ℕ) → ℝ} {g : ((A → ℕ) × (A → ℕ)) × ((B → ℕ) × (B → ℕ)) → ℝ}
    (hsupp : ∀ p, f p ≠ 0 → ∀ e ∉ A ∪ B, p.1 e = 0 ∧ p.2 e = 0)
    (hfg : ∀ p : (E → ℕ) × (E → ℕ), (∀ e ∉ A ∪ B, p.1 e = 0) → (∀ e ∉ A ∪ B, p.2 e = 0) →
      f p = g ((fun a ↦ p.1 a, fun a ↦ p.2 a), (fun b ↦ p.1 b, fun b ↦ p.2 b))) :
    ∑' p, f p = ∑' x, g x := by
  set G : (A → ℕ) → (B → ℕ) → E → ℕ := fun m k e ↦
    if h : e ∈ A then m ⟨e, h⟩ else if h : e ∈ B then k ⟨e, h⟩ else 0 with hG
  have hA (m k) : (fun a : A ↦ G m k a) = m := funext fun a ↦ by simp [hG]
  have hB (m k) : (fun b : B ↦ G m k b) = k := funext fun b ↦ by
    simp [hG, disjoint_right.1 hAB b.property]
  have h0 (m k) : ∀ e ∉ A ∪ B, G m k e = 0 := fun e he ↦ by
    rw [mem_union, not_or] at he
    simp [hG, he.1, he.2]
  set Φ : ((A → ℕ) × (A → ℕ)) × ((B → ℕ) × (B → ℕ)) → (E → ℕ) × (E → ℕ) :=
    fun x ↦ (G x.1.1 x.2.1, G x.1.2 x.2.2) with hΦ
  have hres (x) : (((fun a : A ↦ (Φ x).1 a), fun a : A ↦ (Φ x).2 a),
      ((fun b : B ↦ (Φ x).1 b), fun b : B ↦ (Φ x).2 b)) = x := by
    simp only [hΦ, hA, hB]
  have hinj : Function.Injective Φ := fun x y h ↦ by rw [← hres x, ← hres y, h]
  have hrange : Function.support f ⊆ Set.range Φ := by
    intro p hp
    have hp0 := hsupp p hp
    have hglue (n : E → ℕ) (hn : ∀ e ∉ A ∪ B, n e = 0) :
        G (fun a ↦ n a) (fun b ↦ n b) = n := funext fun e ↦ by
      by_cases ha : e ∈ A
      · simp [hG, ha]
      by_cases hb : e ∈ B
      · simp [hG, ha, hb]
      simp [hG, ha, hb, hn e (by simp [ha, hb])]
    exact ⟨((fun a ↦ p.1 a, fun a ↦ p.2 a), (fun b ↦ p.1 b, fun b ↦ p.2 b)),
      Prod.ext (hglue p.1 fun e he ↦ (hp0 e he).1) (hglue p.2 fun e he ↦ (hp0 e he).2)⟩
  rw [← hinj.tsum_eq hrange]
  exact tsum_congr fun x ↦ (hfg (Φ x) (h0 _ _) (h0 _ _)).trans (congrArg g (hres x))

/-- **Factorization of double currents.** Let the characters of the edges in `A` and in `B` lie
in subgroups `H` and `K` which meet only in `1`. If `F` vanishes on the currents which use an edge
    outside `A ∪ B`, and
does not depend on the current on `A`, then the double current weighted by `F` is the product of the
two sums over currents on `A` and a double current on `B`. -/
theorem tsum_pair_eq_mul_of_disjoint [DecidableEq (X →* ℤˣ)] {A B : Finset E}
    (hAB : Disjoint A B) {H K : Subgroup (X →* ℤˣ)} (hH : ∀ a ∈ A, χ a ∈ H)
    (hK : ∀ b ∈ B, χ b ∈ K) (hHK : Disjoint H K) {α α' β β' : X →* ℤˣ} (hα : α ∈ H)
    (hα' : α' ∈ H) (hβ : β ∈ K) (hβ' : β' ∈ K) {F : (E → ℕ) → ℝ} {C : ℝ} (hF : ∀ n, |F n| ≤ C)
    (hsupp : ∀ n, F n ≠ 0 → ∀ e ∉ A ∪ B, n e = 0)
    (hdep : ∀ n n', (∀ e ∉ A, n e = n' e) → F n = F n') :
    ∑' p : (E → ℕ) × (E → ℕ), (if (∂ p.1) = α * β ∧ (∂ p.2) = α' * β' then
        (w p.1) * (w p.2) * F (p.1 + p.2) else 0) =
      (∑' m : A → ℕ, if ∏ a : A, χ a ^ m a = α then ∏ a : A, J a ^ m a / (m a)! else 0) *
        (∑' m : A → ℕ, if ∏ a : A, χ a ^ m a = α' then ∏ a : A, J a ^ m a / (m a)! else 0) *
        ∑' q : (B → ℕ) × (B → ℕ),
          if ∏ b : B, χ b ^ q.1 b = β ∧ ∏ b : B, χ b ^ q.2 b = β' then
            (∏ b : B, J b ^ q.1 b / (q.1 b)!) * (∏ b : B, J b ^ q.2 b / (q.2 b)!) *
              F (fun e ↦ if h : e ∈ B then (q.1 + q.2) ⟨e, h⟩ else 0) else 0 := by
  have hnorm {ι : Type _} {f : ι → ℝ} (h : Summable f) : Summable fun x ↦ ‖f x‖ := by
    simpa only [Real.norm_eq_abs] using h.abs
  have h1 := hnorm (summable_current_pair (fun a : A ↦ J a)
    (P := fun x ↦ ∏ a : A, χ a ^ x.1 a = α ∧ ∏ a : A, χ a ^ x.2 a = α')
    (F := fun _ ↦ 1) (C := 1) fun _ ↦ by simp)
  have h2 := hnorm (summable_current_pair (fun b : B ↦ J b)
    (P := fun x ↦ ∏ b : B, χ b ^ x.1 b = β ∧ ∏ b : B, χ b ^ x.2 b = β')
    (F := fun n ↦ F (fun e ↦ if h : e ∈ B then n ⟨e, h⟩ else 0)) fun _ ↦ hF _)
  rw [tsum_mul_tsum_eq_tsum_pair (fun a : A ↦ J a) (fun n ↦ ∏ a : A, χ a ^ n a = α)
      (fun n ↦ ∏ a : A, χ a ^ n a = α'), tsum_mul_tsum_of_summable_norm h1 h2]
  refine tsum_pair_eq_tsum_restrict hAB (fun p hp e he ↦ ?_) fun p h1 h2 ↦ ?_
  · refine Nat.add_eq_zero_iff.1 (hsupp (p.1 + p.2) (fun h ↦ hp ?_) e he)
    rw [h, mul_zero, ite_self]
  have hw (n : E → ℕ) (hn : ∀ e ∉ A ∪ B, n e = 0) :
      (w n) = (∏ a : A, J a ^ n a / (n a)!) * ∏ b : B, J b ^ n b / (n b)! :=
    prod_eq_mul_of_disjoint hAB (fun e ↦ J e ^ n e / (n e)!) fun e he ↦ by simp [hn e he]
  have hobs : F (p.1 + p.2) =
      F (fun e ↦ if h : e ∈ B then
        ((fun b : B ↦ p.1 b) + fun b : B ↦ p.2 b) ⟨e, h⟩ else 0) := by
    refine hdep _ _ fun e he ↦ ?_
    by_cases h : e ∈ B
    · simp [h]
    · simp [h, h1 e (by simp [he, h]), h2 e (by simp [he, h])]
  dsimp only
  rw [hobs, hw p.1 h1, hw p.2 h2]
  simp only [source_eq_mul_iff χ hAB hH hK hHK hα hβ h1,
    source_eq_mul_iff χ hAB hH hK hHK hα' hβ' h2]
  rw [ite_zero_mul_ite_zero]
  exact if_congr and_and_and_comm (by ring) rfl

/-- A pair of currents whose first current uses the edge `e` is a pair with one unit of current
removed from `e`, at the price of the factor `J e`. -/
private lemma tsum_pair_unit_le (hJ : ∀ e, 0 ≤ J e) (e : E)
    {P Q : (E → ℕ) × (E → ℕ) → Prop} [DecidablePred P] [DecidablePred Q]
    (h : ∀ p, P (p.1 + Pi.single e 1, p.2) → Q p) :
    ∑' p : (E → ℕ) × (E → ℕ), (if P p ∧ p.1 e ≠ 0 then (w p.1) * (w p.2) * 1 else 0) ≤
      J e * ∑' p : (E → ℕ) × (E → ℕ), if Q p then (w p.1) * (w p.2) * 1 else 0 := by
  have h0 := current_weight_nonneg J hJ
  set f : (E → ℕ) × (E → ℕ) → ℝ := fun p ↦
    if P p ∧ p.1 e ≠ 0 then (w p.1) * (w p.2) * 1 else 0 with hf
  set Φ : (E → ℕ) × (E → ℕ) → (E → ℕ) × (E → ℕ) := fun p ↦ (p.1 + Pi.single e 1, p.2) with hΦ
  have hinj : Function.Injective Φ := fun p q hpq ↦
    Prod.ext (add_right_cancel (Prod.ext_iff.1 hpq).1) (Prod.ext_iff.1 hpq).2
  have hrange : Function.support f ⊆ Set.range Φ := by
    intro p hp
    have he : p.1 e ≠ 0 := fun he ↦ hp (ite_eq_right fun h ↦ h.2 he)
    have hle : Pi.single e 1 ≤ p.1 := fun e' ↦ by
      rcases eq_or_ne e' e with rfl | h'
      · rw [Pi.single_eq_same]
        exact Nat.one_le_iff_ne_zero.2 he
      · rw [Pi.single_eq_of_ne h']
        exact Nat.zero_le _
    exact ⟨(fun e' ↦ p.1 e' - (Pi.single e 1 : E → ℕ) e', p.2),
      Prod.ext (funext fun e' ↦ Nat.sub_add_cancel (hle e')) rfl⟩
  have hw (n : E → ℕ) : (w (n + Pi.single e 1)) ≤ J e * w n := by
    rw [← prod_erase_mul _ _ (mem_univ e), ← prod_erase_mul univ _ (mem_univ e),
      prod_congr rfl fun e' he' ↦ by
        rw [Pi.add_apply, Pi.single_eq_of_ne (ne_of_mem_erase he'), add_zero],
      Pi.add_apply, Pi.single_eq_same, mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ (prod_nonneg fun e' _ ↦ by have := hJ e'; positivity)
    rw [pow_succ', mul_div_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (hJ e)
    exact div_le_div_of_nonneg_left (pow_nonneg (hJ e) _) (by positivity)
      (mod_cast Nat.factorial_le (Nat.le_succ _))
  have hsum (R : (E → ℕ) × (E → ℕ) → Prop) [DecidablePred R] :=
    summable_current_pair J (P := R) (F := fun _ ↦ 1) (C := 1) fun _ ↦ by simp
  rw [← hinj.tsum_eq hrange, ← tsum_mul_left]
  refine Summable.tsum_le_tsum (fun p ↦ ?_) ((hsum fun p ↦ P p ∧ p.1 e ≠ 0).comp_injective hinj)
    ((hsum Q).mul_left _)
  by_cases hp : P (Φ p) ∧ (Φ p).1 e ≠ 0
  · simp only [hf, ite_eq_left hp, ite_eq_left (h p hp.1), mul_one, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hw _) (h0 _)
  · simp only [hf, ite_eq_right hp]
    refine mul_nonneg (hJ e) ?_
    split_ifs
    · rw [mul_one]
      exact mul_nonneg (h0 _) (h0 _)
    · exact le_rfl

/-- The term of one boundary edge `e` in the Simon–Lieb inequality: a unit of current is removed
from `e`, and the source `τ` is switched back to the current on `A`. -/
private lemma tsum_boundary_term_le [DecidableEq (X →* ℤˣ)] (hJ : ∀ e, 0 ≤ J e) {A : Finset E}
    {e : E} (he : e ∉ A) (ψ τ : X →* ℤˣ) :
    ∑' p : (E → ℕ) × (E → ℕ), (if ((∂ p.1) = ψ ∧ (∂ p.2) = 1 ∧ (∀ e' ∉ A, p.2 e' = 0) ∧
          ∃ k ∈ Iic fun e' ↦ if e' ∈ A then (p.1 + p.2) e' else 0, (∂ k) = τ) ∧ p.1 e ≠ 0
        then (w p.1) * (w p.2) * 1 else 0) ≤
      J e * (∑' n : E → ℕ, if (∂ n) = τ ∧ ∀ e' ∉ A, n e' = 0 then w n else 0) *
        ∑' n : E → ℕ, (if (∂ n) = ψ * χ e * τ then w n else 0) := by
  have hself (ρ : X →* ℤˣ) : ρ * ρ = 1 := character_mul_self ρ
  set Q : (E → ℕ) → Prop := fun n ↦
    ∃ k ∈ Iic fun e' ↦ if e' ∈ A then n e' else 0, (∂ k) = τ with hQ
  rw [mul_assoc, mul_comm (∑' n : E → ℕ, if (∂ n) = τ ∧ _ then w n else 0),
    tsum_mul_tsum_eq_tsum_pair J (fun n ↦ (∂ n) = ψ * χ e * τ)
      (fun n ↦ (∂ n) = τ ∧ ∀ e' ∉ A, n e' = 0),
    tsum_switching_subset χ J A _ _ (F := fun _ ↦ 1) (C := 1) fun _ ↦ by simp]
  have hψ : ψ * χ e * τ * τ = ψ * χ e := by rw [mul_assoc, hself, mul_one]
  refine (tsum_pair_unit_le J hJ e (Q := fun p ↦ (∂ p.1) = ψ * χ e ∧ (∂ p.2) = 1 ∧
    (∀ e' ∉ A, p.2 e' = 0) ∧ Q (p.1 + p.2)) fun p hp ↦ ?_).trans_eq
      (congrArg (J e * ·) (tsum_congr fun p ↦ ?_))
  · obtain ⟨h1, h2, h3, h4⟩ := hp
    refine ⟨?_, h2, h3, ?_⟩
    · have hsrc : (∂ (p.1 + Pi.single e 1)) = (∂ p.1) * χ e := by
        simp only [Pi.add_apply, pow_add, prod_mul_distrib]
        congr 1
        rw [Fintype.prod_eq_single e fun e' h' ↦ by rw [Pi.single_eq_of_ne h', pow_zero],
          Pi.single_eq_same, pow_one]
      rw [← h1, hsrc, mul_assoc, hself, mul_one]
    · have hres : (fun e' ↦ if e' ∈ A then (p.1 + (Pi.single e 1 : E → ℕ) + p.2) e' else 0) =
          fun e' ↦ if e' ∈ A then (p.1 + p.2) e' else 0 := funext fun e' ↦ by
        split_ifs with h'
        · have hne : e' ≠ e := fun hee ↦ he (hee ▸ h')
          simp [Pi.single_eq_of_ne hne]
        · rfl
      simpa only [hQ, hres] using h4
  · rw [hψ]
    by_cases h2 : Q (p.1 + p.2)
    · simp only [hQ] at h2
      simp only [hQ, h2, and_true, ite_true, mul_one]
    · simp only [hQ] at h2
      simp only [hQ, h2, and_false, ite_false, mul_zero, ite_self]

/-- **Correlations pass through a boundary** (the random current form of the Simon–Lieb
inequality). Let `A` be a set of edges and `e i`, `i ∈ B`, edges outside `A`. Suppose that for every
current `n` with source `ψ` and every sourceless current `m` on `A`, the current `n` uses one of
the edges `e i` such that `n + m` has a sub-current on `A` with source `τ i`. Then
`Z ψ Z_A 1 ≤ ∑_{i ∈ B} J (e i) Z_A (τ i) Z (ψ χ (e i) τ i)`, where `Z_A` sums over the currents
on `A`. -/
theorem tsum_current_mul_le_sum_boundary [DecidableEq (X →* ℤˣ)] (hJ : ∀ e, 0 ≤ J e)
    {ι : Type*} {A : Finset E} {B : Finset ι} {e : ι → E} (hB : ∀ i ∈ B, e i ∉ A) (ψ : X →* ℤˣ)
    (τ : ι → X →* ℤˣ)
    (h : ∀ n m : E → ℕ, (∂ n) = ψ → (∂ m) = 1 → (∀ e ∉ A, m e = 0) →
      ∃ i ∈ B, n (e i) ≠ 0 ∧
        ∃ k ∈ Iic fun e' ↦ if e' ∈ A then (n + m) e' else 0, (∂ k) = τ i) :
    (∑' n : E → ℕ, if (∂ n) = ψ then w n else 0) *
        ∑' n : E → ℕ, (if (∂ n) = 1 ∧ ∀ e ∉ A, n e = 0 then w n else 0) ≤
      ∑ i ∈ B, J (e i) *
        (∑' n : E → ℕ, if (∂ n) = τ i ∧ ∀ e' ∉ A, n e' = 0 then w n else 0) *
        ∑' n : E → ℕ, (if (∂ n) = ψ * χ (e i) * τ i then w n else 0) := by
  have h0 := current_weight_nonneg J hJ
  have hsum (R : (E → ℕ) × (E → ℕ) → Prop) [DecidablePred R] :=
    summable_current_pair J (P := R) (F := fun _ ↦ 1) (C := 1) fun _ ↦ by simp
  have hterm (i : ι) (hi : i ∈ B) := tsum_boundary_term_le χ J hJ (hB i hi) ψ (τ i)
  rw [tsum_mul_tsum_eq_tsum_pair J (fun n ↦ (∂ n) = ψ)
    (fun n ↦ (∂ n) = 1 ∧ ∀ e ∉ A, n e = 0)]
  refine le_trans ?_ (sum_le_sum hterm)
  rw [← Summable.tsum_finsetSum fun i _ ↦ hsum _]
  refine Summable.tsum_le_tsum (fun p ↦ ?_) (hsum _) (summable_sum fun i _ ↦ hsum _)
  have hnn (P : Prop) [Decidable P] : 0 ≤ if P then (w p.1) * (w p.2) * 1 else 0 := by
    split_ifs
    · rw [mul_one]
      exact mul_nonneg (h0 _) (h0 _)
    · exact le_rfl
  by_cases hp : (∂ p.1) = ψ ∧ (∂ p.2) = 1 ∧ ∀ e ∉ A, p.2 e = 0
  · obtain ⟨i, hi, hne, hk⟩ := h p.1 p.2 hp.1 hp.2.1 hp.2.2
    rw [ite_eq_left hp]
    refine le_trans (le_of_eq (ite_eq_left ?_).symm) (single_le_sum (fun i _ ↦ hnn _) hi)
    exact ⟨⟨hp.1, hp.2.1, hp.2.2, hk⟩, hne⟩
  · rw [ite_eq_right hp]
    exact sum_nonneg fun i _ ↦ hnn _

end MeasureTheory.Current
