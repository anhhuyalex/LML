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

private lemma mul_self_eq_one (ρ : X →* ℤˣ) : ρ * ρ = 1 :=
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
private lemma summable_weight : Summable fun n : E → ℕ ↦ w n :=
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
      rw [h, mul_self_eq_one]
    · intro h
      exact mul_left_cancel (h.trans (mul_self_eq_one ψ).symm)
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
  rw [hside, hside, card_prod_eq mul_self_eq_one (fun a : Σ e, Fin (N e) ↦ χ a.1) ψ₂,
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
private lemma summable_pair {P : (E → ℕ) × (E → ℕ) → Prop} [DecidablePred P]
    {F : (E → ℕ) → ℝ} {C : ℝ} (hF : ∀ n, |F n| ≤ C) :
    Summable fun p : (E → ℕ) × (E → ℕ) ↦
      if P p then (w p.1) * (w p.2) * F (p.1 + p.2) else 0 := by
  have h := (summable_weight J).abs.mul_of_nonneg (summable_weight J).abs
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
  rw [tsum_prod_eq_tsum_sum_Iic (summable_pair J hF),
    tsum_prod_eq_tsum_sum_Iic (summable_pair J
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
    refine (summable_weight J).abs.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ ?_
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
    ← Summable.tsum_sub (summable_pair J (F := fun _ ↦ 1) (C := 1) fun _ ↦ by simp)
      (summable_pair J (F := fun n ↦ 1 * if ∃ k ∈ Iic n, (∂ k) = ρ then (1 : ℝ) else 0)
        (C := 1) fun n ↦ by split_ifs <;> simp)]
  refine tsum_congr fun p ↦ ?_
  split_ifs <;> ring

end MeasureTheory.Current
