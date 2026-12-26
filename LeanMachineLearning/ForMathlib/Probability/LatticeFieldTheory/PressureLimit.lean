/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Analysis.NearlyAdditive
public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.LogIntegral.LogIntegralExp
public import TauCeti.Probability.LatticeFieldTheory.GibbsMeasure
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Existence of the pressure of a lattice field with bounded spins

For a translation-invariant, absolutely summable pair coupling `J` on `ℤ^ι` and a finite
single-site measure `ρ` with bounded support, the
pressure `log Z_n / |Λ_n|` of the free-boundary system on the boxes `Λ_n` converges as all the sides
tend to infinity. No sign condition is imposed on the couplings. Ising spins in an external field
are the case `ρ = e^h δ₁ + e^{-h} δ₋₁`.

## Main results

* `TauCeti.LatticeFieldTheory.abs_log_partitionFunction_sub_le`: the log partition function is
  Lipschitz in the couplings.
* `TauCeti.LatticeFieldTheory.abs_log_partitionFunction_union_sub_le`: it is additive over disjoint
  volumes up to the couplings between them.
* `TauCeti.LatticeFieldTheory.exists_tendsto_log_partitionFunction_box_div`: existence of the
  pressure.

## References

* S. Friedli, Y. Velenik, *Statistical Mechanics of Lattice Systems*, Cambridge University Press
  (2017), Theorem 3.6.
-/

public section

open MeasureTheory Finset Filter
open scoped Topology

namespace TauCeti.LatticeFieldTheory

variable {V : Type*} [Fintype V] [DecidableEq V] {ρ : Measure ℝ} {R : ℝ}

private lemma abs_hamiltonian_sub_le (J J' : Sym2 V → ℝ) {φ : V → ℝ} (hφ : ∀ x, |φ x| ≤ R) :
    |hamiltonian J φ - hamiltonian J' φ| ≤ R ^ 2 / 2 * ∑ x, ∑ y, |J s(x, y) - J' s(x, y)| := by
  have h : hamiltonian J φ - hamiltonian J' φ = -(∑ x, ∑ y,
      if x = y then 0 else (J s(x, y) - J' s(x, y)) * (φ x * φ y)) / 2 := by
    have hite : ∀ x y : V, (if x = y then 0 else (J s(x, y) - J' s(x, y)) * (φ x * φ y)) =
        (if x = y then 0 else J s(x, y) * (φ x * φ y)) -
          (if x = y then 0 else J' s(x, y) * (φ x * φ y)) := fun x y ↦ by split_ifs <;> ring
    simp_rw [hamiltonian_eq_sum_sum, hite, sum_sub_distrib]
    ring
  rw [h, abs_div, abs_neg, abs_two, div_mul_eq_mul_div, mul_sum]
  refine div_le_div_of_nonneg_right ?_ zero_le_two
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ ↦ ?_)
  rw [mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun y _ ↦ ?_)
  split_ifs
  · rw [abs_zero]
    positivity
  · rw [abs_mul, abs_mul, mul_comm (R ^ 2), sq]
    have hR : 0 ≤ R := (abs_nonneg _).trans (hφ x)
    gcongr
    exacts [hφ x, hφ y]

variable [IsFiniteMeasure ρ]

omit [DecidableEq V] in
private lemma ae_forall_abs_le (hρ : ∀ᵐ x ∂ρ, |x| ≤ R) :
    ∀ᵐ φ ∂Measure.pi fun _ : V ↦ ρ, ∀ x, |φ x| ≤ R :=
  ae_all_iff.2 fun x ↦ (Measure.quasiMeasurePreserving_eval (fun _ : V ↦ ρ) x).ae hρ

private lemma integrable_exp_neg_hamiltonian (J : Sym2 V → ℝ) (hρ : ∀ᵐ x ∂ρ, |x| ≤ R) :
    Integrable (fun φ ↦ Real.exp (-hamiltonian J φ)) (Measure.pi fun _ : V ↦ ρ) := by
  refine .of_bound (by fun_prop) (Real.exp (R ^ 2 / 2 * ∑ x, ∑ y, |J s(x, y)|)) ?_
  filter_upwards [ae_forall_abs_le hρ] with φ hφ
  have h := abs_hamiltonian_sub_le J 0 hφ
  simp only [hamiltonian_zero_left, sub_zero, Pi.zero_apply] at h
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp]
  exact (neg_le_abs _).trans h

variable [NeZero ρ]

private lemma toReal_partitionFunction_pos (J : Sym2 V → ℝ) (hρ : ∀ᵐ x ∂ρ, |x| ≤ R) :
    0 < (partitionFunction J ρ).toReal :=
  ENNReal.toReal_pos partitionFunction_pos.ne'
    (partitionFunction_ne_top_iff.2 (integrable_exp_neg_hamiltonian J hρ))

/-- The log partition function of bounded spins is Lipschitz in the couplings. -/
theorem abs_log_partitionFunction_sub_le (J J' : Sym2 V → ℝ) (hρ : ∀ᵐ x ∂ρ, |x| ≤ R) :
    |Real.log (partitionFunction J ρ).toReal - Real.log (partitionFunction J' ρ).toReal| ≤
      R ^ 2 / 2 * ∑ x, ∑ y, |J s(x, y) - J' s(x, y)| := by
  have : NeZero (Measure.pi fun _ : V ↦ ρ) :=
    ⟨fun h ↦ (partitionFunction_pos (J := J) (ρ := ρ)).ne'
      (partitionFunction_eq_zero_iff.2 h)⟩
  rw [toReal_partitionFunction, toReal_partitionFunction]
  refine abs_log_integral_exp_sub_le (integrable_exp_neg_hamiltonian J hρ)
    (integrable_exp_neg_hamiltonian J' hρ) ?_
  filter_upwards [ae_forall_abs_le hρ] with φ hφ
  rw [neg_sub_neg, abs_sub_comm]
  exact abs_hamiltonian_sub_le J J' hφ

/-- The log partition function on `V₁ ⊕ V₂` is the sum of those on `V₁` and on `V₂` up to the
couplings between the two parts. -/
theorem abs_log_partitionFunction_sum_sub_le {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁]
    [Fintype V₂] [DecidableEq V₂] (J : Sym2 (V₁ ⊕ V₂) → ℝ) (hρ : ∀ᵐ x ∂ρ, |x| ≤ R) :
    |Real.log (partitionFunction J ρ).toReal -
        (Real.log (partitionFunction (J ∘ Sym2.map .inl) ρ).toReal +
          Real.log (partitionFunction (J ∘ Sym2.map .inr) ρ).toReal)| ≤
      R ^ 2 * ∑ x, ∑ y, |J s(.inl x, .inr y)| := by
  -- the coupling with the bonds between the two parts removed
  set J' : Sym2 (V₁ ⊕ V₂) → ℝ := Sym2.lift
    ⟨fun x y ↦ if x.isLeft = y.isLeft then J s(x, y) else 0, fun x y ↦ by
      simp only [eq_comm (a := x.isLeft), Sym2.eq_swap]⟩ with hJ'
  have hl : J' ∘ Sym2.map .inl = J ∘ Sym2.map .inl := by
    ext e
    induction e using Sym2.ind with
    | _ x y => simp [hJ']
  have hr : J' ∘ Sym2.map .inr = J ∘ Sym2.map .inr := by
    ext e
    induction e using Sym2.ind with
    | _ x y => simp [hJ']
  have hfac := partitionFunction_eq_mul_of_forall_inl_inr (J := J') (ρ := ρ) (by simp [hJ'])
  rw [hl, hr] at hfac
  rw [← Real.log_mul (toReal_partitionFunction_pos _ hρ).ne'
    (toReal_partitionFunction_pos _ hρ).ne', ← ENNReal.toReal_mul, ← hfac]
  refine (abs_log_partitionFunction_sub_le J J' hρ).trans_eq ?_
  have hsum : ∑ x, ∑ y, |J s(x, y) - J' s(x, y)| = 2 * ∑ x, ∑ y, |J s(.inl x, .inr y)| := by
    have hswap : ∑ y : V₂, ∑ x : V₁, |J s(.inr y, .inl x)| =
        ∑ x : V₁, ∑ y : V₂, |J s(.inl x, .inr y)| := by
      rw [sum_comm]
      simp_rw [Sym2.eq_swap]
    simp [Fintype.sum_sum_type, hJ', hswap, two_mul]
  rw [hsum]
  ring

/-! ### Volumes in an ambient set of sites -/

variable {G : Type*} [DecidableEq G]

/-- **Near additivity over disjoint volumes.** -/
theorem abs_log_partitionFunction_union_sub_le (J : Sym2 G → ℝ) {s t : Finset G}
    (hst : Disjoint s t) (hρ : ∀ᵐ x ∂ρ, |x| ≤ R) :
    |Real.log (partitionFunction (J ∘ Sym2.map ((↑) : ↥(s ∪ t) → G)) ρ).toReal -
        (Real.log (partitionFunction (J ∘ Sym2.map ((↑) : s → G)) ρ).toReal +
          Real.log (partitionFunction (J ∘ Sym2.map ((↑) : t → G)) ρ).toReal)| ≤
      R ^ 2 * ∑ x ∈ s, ∑ y ∈ t, |J s(x, y)| := by
  have h := abs_log_partitionFunction_sum_sub_le
    ((J ∘ Sym2.map ((↑) : ↥(s ∪ t) → G)) ∘ Sym2.map (Equiv.Finset.union s t hst)) hρ
  have hl : (J ∘ Sym2.map ((↑) : ↥(s ∪ t) → G)) ∘ Sym2.map (Equiv.Finset.union s t hst) ∘
      Sym2.map .inl = J ∘ Sym2.map ((↑) : s → G) := by
    ext e
    induction e using Sym2.ind with
    | _ x y => rfl
  have hr : (J ∘ Sym2.map ((↑) : ↥(s ∪ t) → G)) ∘ Sym2.map (Equiv.Finset.union s t hst) ∘
      Sym2.map .inr = J ∘ Sym2.map ((↑) : t → G) := by
    ext e
    induction e using Sym2.ind with
    | _ x y => rfl
  rw [partitionFunction_comp_equiv, Function.comp_assoc (J ∘ _), Function.comp_assoc (J ∘ _), hl,
    hr] at h
  refine h.trans_eq (congrArg _ ?_)
  rw [← sum_coe_sort s]
  refine sum_congr rfl fun x _ ↦ ?_
  rw [← sum_coe_sort t]
  rfl

omit [IsFiniteMeasure ρ] [NeZero ρ] in
/-- Translating the volume does not change the partition function of a translation-invariant
coupling. -/
theorem partitionFunction_map_addRight [AddGroup G] (J : Sym2 G → ℝ)
    (hJ : ∀ (v : G) e, J (e.map (· + v)) = J e) (s : Finset G) (v : G) :
    partitionFunction (J ∘ Sym2.map ((↑) : s.map (Equiv.addRight v).toEmbedding → G)) ρ =
      partitionFunction (J ∘ Sym2.map ((↑) : s → G)) ρ := by
  let e : s ≃ s.map (Equiv.addRight v).toEmbedding :=
    (Equiv.addRight v).subtypeEquiv fun x ↦ by simp
  rw [← partitionFunction_comp_equiv e
    (J ∘ Sym2.map ((↑) : s.map (Equiv.addRight v).toEmbedding → G))]
  congr 1
  ext p
  induction p using Sym2.ind with
  | _ x y => exact hJ v s((x : G), (y : G))

/-! ### Boxes in `ℤ^ι` -/

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Cutting a box of `ℤ^ι` across the direction `i`. -/
private lemma piFinset_Ico_update_add (n : ι → ℕ) (i : ι) (a b : ℕ) :
    Fintype.piFinset (fun j ↦ Ico (0 : ℤ) (Function.update n i (a + b) j)) =
      Fintype.piFinset (fun j ↦ Ico (0 : ℤ) (Function.update n i a j)) ∪
        (Fintype.piFinset fun j ↦ Ico (0 : ℤ) (Function.update n i b j)).map
          (Equiv.addRight (Pi.single i (a : ℤ))).toEmbedding := by
  ext x
  simp only [mem_union, mem_map_equiv, Equiv.addRight_symm, Equiv.coe_addRight,
    Fintype.mem_piFinset, mem_Ico, Pi.add_apply, Pi.neg_apply]
  have hsplit : ∀ c : ℕ, ∀ y : ι → ℤ, (∀ j, 0 ≤ y j ∧ y j < Function.update n i c j) ↔
      (0 ≤ y i ∧ y i < c) ∧ ∀ j ≠ i, 0 ≤ y j ∧ y j < n j := by
    refine fun c y ↦ ⟨fun h ↦ ⟨by simpa using h i, fun j hj ↦ by simpa [hj] using h j⟩,
      fun h j ↦ ?_⟩
    rcases eq_or_ne j i with rfl | hj
    · simpa using h.1
    · simpa [hj] using h.2 j hj
  have hshift : ∀ j ≠ i, x j + -(Pi.single i (a : ℤ) : ι → ℤ) j = x j := fun j hj ↦ by
    simp [hj]
  have h3 := hsplit b (x + -Pi.single i (a : ℤ))
  simp only [Pi.add_apply, Pi.neg_apply] at h3
  have h4 : (∀ j ≠ i, 0 ≤ x j + -(Pi.single i (a : ℤ) : ι → ℤ) j ∧
      x j + -(Pi.single i (a : ℤ) : ι → ℤ) j < n j) ↔ ∀ j ≠ i, 0 ≤ x j ∧ x j < n j :=
    forall₂_congr fun j hj ↦ by rw [hshift j hj]
  rw [hsplit, hsplit, h3, h4, Pi.single_eq_same, ← or_and_right]
  refine and_congr_left' ?_
  push_cast
  omega

/-- A displacement `v` crosses the cut of a box normal to the direction `i` from at most `|v i|`
times the area of the cut many sites. -/
private lemma card_filter_add_mem_le (n : ι → ℕ) (i : ι) (a b : ℕ) (v : ι → ℤ) :
    (((Fintype.piFinset fun k ↦ Ico (0 : ℤ) (Function.update n i a k)).filter fun x ↦
        x + v ∈ (Fintype.piFinset fun k ↦ Ico (0 : ℤ) (Function.update n i b k)).map
          (Equiv.addRight (Pi.single i (a : ℤ))).toEmbedding).card : ℝ) ≤
      |(v i : ℝ)| * ∏ k ∈ univ.erase i, (n k : ℝ) := by
  refine (Nat.cast_le.2 (card_le_card (t := Fintype.piFinset
    (Function.update (fun k ↦ Ico (0 : ℤ) (n k)) i (Ico (a - v i) a))) fun x hx ↦ ?_)).trans ?_
  · rw [mem_filter, mem_map_equiv] at hx
    simp only [Equiv.addRight_symm, Equiv.coe_addRight, Fintype.mem_piFinset, mem_Ico] at hx
    refine Fintype.mem_piFinset.2 fun k ↦ ?_
    rcases eq_or_ne k i with rfl | hk
    · have h1 := hx.1 k
      have h2 := hx.2 k
      simp only [Function.update_self, Pi.add_apply, Pi.neg_apply, Pi.single_eq_same,
        mem_Ico] at h1 h2 ⊢
      omega
    · simpa [hk] using hx.1 k
  rw [Fintype.card_piFinset, Nat.cast_prod, ← mul_prod_erase _ _ (mem_univ i),
    Function.update_self]
  refine mul_le_mul ?_ (prod_le_prod₀ (fun _ _ ↦ Nat.cast_nonneg _) fun k hk ↦ ?_)
    (prod_nonneg fun _ _ ↦ Nat.cast_nonneg _) (abs_nonneg _)
  · rw [Int.card_Ico, sub_sub_cancel, ← Int.cast_abs, ← Int.cast_natCast, Int.cast_le,
      Int.toNat_eq_max]
    exact max_le (le_abs_self _) (abs_nonneg _)
  · simp [ne_of_mem_erase hk]

/-- The couplings across a cut of a box are bounded by the area of the cut times the first moment
of the coupling in the direction normal to the cut. -/
private lemma sum_sum_abs_le_tsum_mul (j : (ι → ℤ) → ℝ) (n : ι → ℕ) (i : ι) (a b : ℕ)
    (hj : Summable fun v : ι → ℤ ↦ |j v| * |(v i : ℝ)|) :
    ∑ x ∈ Fintype.piFinset (fun k ↦ Ico (0 : ℤ) (Function.update n i a k)),
        ∑ y ∈ (Fintype.piFinset fun k ↦ Ico (0 : ℤ) (Function.update n i b k)).map
          (Equiv.addRight (Pi.single i (a : ℤ))).toEmbedding, |j (y - x)| ≤
      (∑' v : ι → ℤ, |j v| * |(v i : ℝ)|) * ∏ k ∈ univ.erase i, (n k : ℝ) := by
  set A := Fintype.piFinset (fun k ↦ Ico (0 : ℤ) (Function.update n i a k)) with hA
  set B := (Fintype.piFinset fun k ↦ Ico (0 : ℤ) (Function.update n i b k)).map
    (Equiv.addRight (Pi.single i (a : ℤ))).toEmbedding with hB
  set D := (B ×ˢ A).image fun p ↦ p.1 - p.2 with hD
  -- sum over the displacements
  have hreindex : ∀ x ∈ A, ∑ y ∈ B, |j (y - x)| = ∑ v ∈ D, if x + v ∈ B then |j v| else 0 := by
    intro x hx
    rw [← sum_filter]
    refine sum_nbij' (· - x) (x + ·) (fun y hy ↦ ?_) (fun v hv ↦ (mem_filter.1 hv).2)
      (fun y _ ↦ add_sub_cancel _ _) (fun v _ ↦ add_sub_cancel_left _ _) fun _ _ ↦ rfl
    rw [mem_filter, add_sub_cancel]
    exact ⟨mem_image.2 ⟨(y, x), mem_product.2 ⟨hy, hx⟩, rfl⟩, hy⟩
  rw [sum_congr rfl hreindex, sum_comm]
  calc ∑ v ∈ D, ∑ x ∈ A, (if x + v ∈ B then |j v| else 0)
      = ∑ v ∈ D, |j v| * (A.filter fun x ↦ x + v ∈ B).card := by
        refine sum_congr rfl fun v _ ↦ ?_
        rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ ∑ v ∈ D, |j v| * |(v i : ℝ)| * ∏ k ∈ univ.erase i, (n k : ℝ) := by
        refine sum_le_sum fun v _ ↦ ?_
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (card_filter_add_mem_le n i a b v) (abs_nonneg _)
    _ ≤ (∑' v : ι → ℤ, |j v| * |(v i : ℝ)|) * ∏ k ∈ univ.erase i, (n k : ℝ) := by
        rw [← sum_mul]
        exact mul_le_mul_of_nonneg_right
          (hj.sum_le_tsum D fun v _ ↦ mul_nonneg (abs_nonneg _) (abs_nonneg _))
          (prod_nonneg fun _ _ ↦ Nat.cast_nonneg _)

/-- **Existence of the pressure** (thermodynamic limit) for a lattice field with bounded spins and a
translation-invariant coupling of finite first moment, with free boundary conditions. -/
private lemma exists_tendsto_box_div_of_summable_mul (J : Sym2 (ι → ℤ) → ℝ)
    (hJ : ∀ (v : ι → ℤ) e, J (e.map (· + v)) = J e)
    (hsum : ∀ i, Summable fun v : ι → ℤ ↦ |J s(0, v)| * |(v i : ℝ)|) (hρ : ∀ᵐ x ∂ρ, |x| ≤ R) :
    ∃ p, Tendsto (fun n : ι → ℕ ↦
      Real.log (partitionFunction (J ∘ Sym2.map
        ((↑) : Fintype.piFinset (fun i ↦ Ico (0 : ℤ) (n i)) → ι → ℤ)) ρ).toReal / ∏ i, (n i : ℝ))
      atTop (𝓝 p) := by
  have h := exists_tendsto_inv_prod_smul_of_norm_update_add_sub_le
    (f := fun n : ι → ℕ ↦ Real.log (partitionFunction (J ∘ Sym2.map
      ((↑) : Fintype.piFinset (fun i ↦ Ico (0 : ℤ) (n i)) → ι → ℤ)) ρ).toReal)
    (c := fun i ↦ R ^ 2 * ∑' v : ι → ℤ, |J s(0, v)| * |(v i : ℝ)|) ?_
  · simpa only [smul_eq_mul, inv_mul_eq_div] using h
  intro n i a b _ _ _
  have htrans : ∀ x y : ι → ℤ, J s(x, y) = J s(0, y - x) := fun x y ↦ by
    have h := hJ x s(0, y - x)
    rwa [Sym2.map_mk, zero_add, sub_add_cancel] at h
  have hdisj : Disjoint (Fintype.piFinset fun j ↦ Ico (0 : ℤ) (Function.update n i a j))
      ((Fintype.piFinset fun j ↦ Ico (0 : ℤ) (Function.update n i b j)).map
        (Equiv.addRight (Pi.single i (a : ℤ))).toEmbedding) := by
    refine disjoint_left.2 fun x hx hx' ↦ ?_
    rw [mem_map_equiv] at hx'
    have h1 := Fintype.mem_piFinset.1 hx i
    have h2 := Fintype.mem_piFinset.1 hx' i
    simp only [Function.update_self, Equiv.addRight_symm, Equiv.coe_addRight, Pi.add_apply,
      Pi.neg_apply, Pi.single_eq_same, mem_Ico] at h1 h2
    omega
  have h := abs_log_partitionFunction_union_sub_le J hdisj hρ
  rw [partitionFunction_map_addRight J hJ, ← piFinset_Ico_update_add] at h
  rw [Real.norm_eq_abs, sub_sub, mul_assoc]
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg R))
  rw [sum_congr rfl fun x _ ↦ sum_congr rfl fun y _ ↦ congrArg abs (htrans x y)]
  exact sum_sum_abs_le_tsum_mul (fun v ↦ J s(0, v)) n i a b (hsum i)

omit [DecidableEq ι] in
/-- A coupling `J'` that agrees with `J` except on pairs whose difference lies where `J s(0, ·)` has
total mass at most `ε` changes the pressure of every box by at most `R ^ 2 / 2 * ε`. -/
private lemma abs_log_partitionFunction_box_div_sub_le (J J' : Sym2 (ι → ℤ) → ℝ)
    (f : (ι → ℤ) → ℝ) (hf : Summable f) (hf0 : ∀ v, 0 ≤ f v)
    (h : ∀ x y, |J s(x, y) - J' s(x, y)| ≤ f (y - x)) (hρ : ∀ᵐ x ∂ρ, |x| ≤ R)
    (s : Finset (ι → ℤ)) :
    |Real.log (partitionFunction (J ∘ Sym2.map ((↑) : s → ι → ℤ)) ρ).toReal / s.card -
        Real.log (partitionFunction (J' ∘ Sym2.map ((↑) : s → ι → ℤ)) ρ).toReal / s.card| ≤
      R ^ 2 / 2 * ∑' v, f v := by
  have hrow (x : ι → ℤ) : ∑ y ∈ s, f (y - x) ≤ ∑' v, f v := by
    have h := sum_le_hasSum (s.map (Equiv.subRight x).toEmbedding) (fun v _ ↦ hf0 v) hf.hasSum
    rwa [sum_map] at h
  have hB : 0 ≤ R ^ 2 / 2 * ∑' v, f v := mul_nonneg (by positivity) (tsum_nonneg hf0)
  rw [← sub_div, abs_div, Nat.abs_cast]
  refine div_le_of_le_mul₀ (Nat.cast_nonneg _) hB ?_
  refine (abs_log_partitionFunction_sub_le _ _ hρ).trans ?_
  rw [mul_assoc, mul_comm (∑' v, f v), ← nsmul_eq_mul, ← sum_const]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  simp only [Function.comp_apply, Sym2.map_mk]
  rw [sum_coe_sort s (fun x ↦ ∑ y : s, |J s(x, ↑y) - J' s(x, ↑y)|)]
  refine sum_le_sum fun x _ ↦ ?_
  rw [sum_coe_sort s (fun y ↦ |J s(x, y) - J' s(x, y)|)]
  exact (sum_le_sum fun y _ ↦ h x y).trans (hrow x)

/-- **The pressure exists** for every translation-invariant, absolutely summable pair coupling and
every finite single-site measure with bounded support. The limit is taken over boxes all of whose
sides tend to infinity, and the couplings may have either sign. -/
theorem exists_tendsto_log_partitionFunction_box_div (J : Sym2 (ι → ℤ) → ℝ)
    (hJ : ∀ (v : ι → ℤ) e, J (e.map (· + v)) = J e)
    (hsum : Summable fun v : ι → ℤ ↦ |J s(0, v)|) (hρ : ∀ᵐ x ∂ρ, |x| ≤ R) :
    ∃ p, Tendsto (fun n : ι → ℕ ↦
      Real.log (partitionFunction (J ∘ Sym2.map
        ((↑) : Fintype.piFinset (fun i ↦ Ico (0 : ℤ) (n i)) → ι → ℤ)) ρ).toReal / ∏ i, (n i : ℝ))
      atTop (𝓝 p) := by
  -- the coupling cut off at range `r`
  let Jr (r : ℕ) : Sym2 (ι → ℤ) → ℝ := Sym2.lift
    ⟨fun x y ↦ if ∀ i, |x i - y i| ≤ r then J s(x, y) else 0, fun x y ↦ by
      simp only [abs_sub_comm (x _), Sym2.eq_swap]⟩
  let tail (r : ℕ) (v : ι → ℤ) : ℝ := if ∀ i, |v i| ≤ r then 0 else |J s(0, v)|
  have htail0 (r v) : 0 ≤ tail r v := by simp only [tail]; split_ifs <;> positivity
  have htail (r v) : ‖tail r v‖ ≤ |J s(0, v)| := by
    rw [Real.norm_of_nonneg (htail0 r v)]; exact ite_le_sup _ _ _ |>.trans (by simp)
  have hlim : Tendsto (fun r ↦ R ^ 2 / 2 * ∑' v, tail r v) atTop (𝓝 0) := by
    have h := tendsto_tsum_of_dominated_convergence (𝓕 := atTop) (f := tail) (g := 0) hsum
      (fun v ↦ ?_) (Eventually.of_forall htail)
    · simpa using h.const_mul (R ^ 2 / 2)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop (∑ i, (v i).natAbs)] with r hr
    refine (ite_eq_left fun i ↦ ?_).symm
    rw [Int.abs_eq_natAbs]
    exact_mod_cast (single_le_sum (fun j _ ↦ Nat.zero_le (v j).natAbs) (mem_univ i)).trans hr
  have hfin (r : ℕ) := exists_tendsto_box_div_of_summable_mul (Jr r) (fun v e ↦ ?_) (fun i ↦ ?_) hρ
  rotate_left
  · induction e using Sym2.ind with
    | _ x y =>
      have h : J s(x + v, y + v) = J s(x, y) := by simpa using hJ v s(x, y)
      simp [Jr, h]
  · have hbox := Set.Finite.pi fun _ : ι ↦ Set.finite_Icc (-(r : ℤ)) r
    refine summable_of_hasFiniteSupport (hbox.subset fun v hv ↦ ?_)
    have h : ∀ i, |v i| ≤ r := by
      by_contra h
      exact hv (by simp [Jr, h])
    exact fun i _ ↦ abs_le.1 (h i)
  refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff'.2 fun ε hε ↦ ?_)
  obtain ⟨r, hr⟩ := (hlim.eventually_lt_const (by positivity : (0 : ℝ) < ε / 3)).exists
  obtain ⟨p, hp⟩ := hfin r
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff'.1 hp.cauchySeq (ε / 3) (by positivity)
  refine ⟨N, fun n hn ↦ ?_⟩
  have happrox (m : ι → ℕ) := abs_log_partitionFunction_box_div_sub_le J (Jr r) (tail r)
    (Summable.of_norm_bounded hsum (htail r)) (htail0 r) (fun x y ↦ ?_) hρ
    (Fintype.piFinset fun i ↦ Ico (0 : ℤ) (m i))
  · simp only [Fintype.card_piFinset, Int.card_Ico, sub_zero, Int.toNat_natCast,
      Nat.cast_prod] at happrox
    have h1 := abs_le.1 (happrox n)
    have h2 := abs_le.1 (happrox N)
    have h3 := abs_lt.1 (hN n hn)
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]
  have htrans : J s(x, y) = J s(0, y - x) := by simpa using hJ x s(0, y - x)
  have habs : (∀ i, |x i - y i| ≤ r) ↔ ∀ i, |(y - x) i| ≤ r := by
    simp only [Pi.sub_apply, abs_sub_comm]
  simp only [Jr, tail, Sym2.lift_mk, ← habs]
  split_ifs <;> simp [htrans]

end TauCeti.LatticeFieldTheory
