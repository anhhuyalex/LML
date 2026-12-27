/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Topology.Algebra.InfiniteSum.PiProd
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
* `MeasureTheory.Current.tsum_switching`: the switching lemma.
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

/-- The switching lemma at a fixed total current. -/
private lemma sum_Iic_switching [DecidableEq (X →* ℤˣ)] (ψ₁ ψ₂ : X →* ℤˣ) (N : E → ℕ) (c : ℝ) :
    ∑ m ∈ Iic N, (if (∂ (N - m)) = ψ₁ ∧ (∂ m) = ψ₂ then (w (N - m)) * (w m) * c else 0) =
      ∑ m ∈ Iic N, if (∂ (N - m)) = ψ₁ * ψ₂ ∧ (∂ m) = 1 then
        (w (N - m)) * (w m) * (c * if ∃ k ∈ Iic N, (∂ k) = ψ₂ then 1 else 0) else 0 := by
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
      ∑ m ∈ Iic N, (if (∂ (N - m)) = ρ₁ ∧ (∂ m) = ρ₂ then (w (N - m)) * (w m) * c else 0) =
        if (∂ N) = ρ₁ * ρ₂ then
          (w N) * c * (#{s : Finset (Σ e, Fin (N e)) | ∏ a ∈ s, χ a.1 = ρ₂} : ℝ) else 0 := by
    have hcond {m : E → ℕ} (hm : m ∈ Iic N) :
        (∂ (N - m)) = ρ₁ ∧ (∂ m) = ρ₂ ↔ (∂ N) = ρ₁ * ρ₂ ∧ (∂ m) = ρ₂ := by
      refine and_congr_left fun h2 ↦ ?_
      rw [← hsrc hm, h2]
      exact ⟨fun h ↦ by rw [h], mul_right_cancel⟩
    rw [sum_congr rfl fun m hm ↦ if_congr (hcond hm) rfl rfl]
    simp only [ite_and]
    split_ifs with hN
    swap
    · exact sum_const_zero
    rw [← sum_Iic_prod_choose_eq_card, Nat.cast_sum, mul_sum, sum_filter]
    refine sum_congr rfl fun m hm ↦ if_congr Iff.rfl ?_ rfl
    rw [hw hm, Nat.cast_prod]
    ring
  have hex : (∃ s : Finset (Σ e, Fin (N e)), ∏ a ∈ s, χ a.1 = ψ₂) ↔ ∃ k ∈ Iic N, (∂ k) = ψ₂ := by
    have hcard : (∃ s : Finset (Σ e, Fin (N e)), ∏ a ∈ s, χ a.1 = ψ₂) ↔
        0 < ∑ m ∈ Iic N with (∂ m) = ψ₂, ∏ e, (N e).choose (m e) := by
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
  rw [hside, hside, card_prod_eq character_mul_self (fun a : Σ e, Fin (N e) ↦ χ a.1) ψ₂,
    mul_one, if_congr hex rfl rfl]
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
  have hF' (n : E → ℕ) : |F n * if ∃ k ∈ Iic n, (∂ k) = ψ₂ then (1 : ℝ) else 0| ≤ C := by
    split_ifs
    · simpa using hF n
    · simpa using (abs_nonneg _).trans (hF n)
  rw [tsum_prod_eq_tsum_sum_Iic (summable_current_pair J hF),
    tsum_prod_eq_tsum_sum_Iic (summable_current_pair J
      (F := fun n ↦ F n * if ∃ k ∈ Iic n, (∂ k) = ψ₂ then (1 : ℝ) else 0) hF')]
  refine tsum_congr fun N ↦ ?_
  have hN {m : E → ℕ} (hm : m ∈ Iic N) : N - m + m = N :=
    funext fun e ↦ Nat.sub_add_cancel (mem_Iic.1 hm e)
  refine (sum_congr rfl fun m hm ↦ ?_).trans
    ((sum_Iic_switching χ J ψ₁ ψ₂ N (F N)).trans (sum_congr rfl fun m hm ↦ ?_))
  · rw [hN hm]
  · rw [hN hm]

omit [DecidableEq E] in
/-- A product of two sums over currents as a sum over pairs of currents. -/
private lemma tsum_mul_tsum_eq_tsum_pair [DecidableEq (X →* ℤˣ)] (ψ₁ ψ₂ : X →* ℤˣ) :
    (∑' n : E → ℕ, if (∂ n) = ψ₁ then w n else 0) *
        ∑' n : E → ℕ, (if (∂ n) = ψ₂ then w n else 0) =
      ∑' p : (E → ℕ) × (E → ℕ),
        if (∂ p.1) = ψ₁ ∧ (∂ p.2) = ψ₂ then (w p.1) * (w p.2) * 1 else 0 := by
  have h (ψ : X →* ℤˣ) : Summable fun n : E → ℕ ↦ ‖if (∂ n) = ψ then w n else 0‖ := by
    refine (summable_current_weight J).abs.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ ?_
    split_ifs
    · exact le_of_eq (Real.norm_eq_abs _)
    · rw [norm_zero]
      exact abs_nonneg _
  rw [tsum_mul_tsum_of_summable_norm (h ψ₁) (h ψ₂)]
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
  rw [tsum_mul_tsum_eq_tsum_pair, tsum_mul_tsum_eq_tsum_pair,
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
  rw [tsum_mul_tsum_eq_tsum_pair (fun a : A ↦ χ a) (fun a : A ↦ J a) α α',
    tsum_mul_tsum_of_summable_norm h1 h2]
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
  split_ifs <;> first | (exfalso; tauto) | ring

end MeasureTheory.Current
