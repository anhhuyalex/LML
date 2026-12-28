/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import Mathlib.Analysis.Normed.Ring.Lemmas
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Continuity of `det (1 + A)` in the entrywise `ℓ¹` norm

The determinant `det (1 + A)` is Lipschitz in the entrywise `ℓ¹` norm of `A`, with a constant
exponential in the norm. Hence for an absolutely summable infinite matrix `K` the determinants of
`1 + K` restricted to finite sets of indices converge: this is the determinant `det (1 + K)`.

## Main results

* `Matrix.norm_det_sub_det_le`: a column-wise bound for `‖det X - det Y‖`.
* `Matrix.norm_det_one_add_sub_le`:
  `‖det (1 + A) - det (1 + B)‖ ≤ ‖A - B‖₁ exp (‖A‖₁ + ‖B‖₁)`.
* `Matrix.exists_tendsto_det_one_add`: the determinants of the finite truncations converge.
* `Matrix.tendsto_det_one_add_of_sum_norm_sub_le`: the limit is stable under `ℓ¹` perturbations.
* `Matrix.tendsto_det_one_add_mul`: the determinant of the infinite matrix is multiplicative.

## References

* B. Simon, *Trace Ideals and Their Applications*, 2nd ed., American Mathematical Society (2005),
  Chapter 3 (determinants of trace class perturbations of the identity).

## Provenance

Adapted from `PhyslibExt/CondensedMatter/IsingModel/Onsager/StrongSzegoKreinAlgebra.lean` of the
Atlas fork https://github.com/ChironTheCentaur/atlas-lean at commit
`241a235c5b3ce5a9c3cf6b18248aa24dae28845d`, Copyright (c) Meta Platforms, Inc. and affiliates,
released under the Apache 2.0 license. The statements are generalized from `ℂ` and `Fin n` to
normed commutative rings and arbitrary index types.
-/

public section

open Filter Finset Real
open scoped Topology

/-- The difference of two products is at most the sum over the factors of the difference of the
factor times the bounds of the others. -/
theorem Finset.norm_prod_sub_prod_le {ι 𝕜 : Type*} [DecidableEq ι] [NormedCommRing 𝕜]
    [NormOneClass 𝕜] (s : Finset ι) (x y : ι → 𝕜) (m : ι → ℝ) (hx : ∀ k, ‖x k‖ ≤ m k)
        (hy : ∀ k, ‖y k‖ ≤ m k) :
    ‖∏ k ∈ s, x k - ∏ k ∈ s, y k‖ ≤ ∑ j ∈ s, ‖x j - y j‖ * ∏ k ∈ s.erase j, m k := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [prod_insert ha, prod_insert ha, sum_insert ha, erase_insert ha]
    have hys : ‖∏ k ∈ s, y k‖ ≤ ∏ k ∈ s, m k := by
      exact (s.norm_prod_le _).trans (prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun k _ ↦ hy k)
    rw [show x a * ∏ k ∈ s, x k - y a * ∏ k ∈ s, y k =
      (x a - y a) * ∏ k ∈ s, y k + x a * (∏ k ∈ s, x k - ∏ k ∈ s, y k) by ring]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left hys (norm_nonneg _))
    · refine (norm_mul_le _ _).trans ?_
      refine (mul_le_mul (hx a) ih (norm_nonneg _) ((norm_nonneg _).trans (hx a))).trans_eq ?_
      rw [mul_sum]
      refine sum_congr rfl fun j hj ↦ ?_
      have hja : a ≠ j := fun h ↦ ha (h ▸ hj)
      rw [erase_insert_of_ne hja, prod_insert fun h ↦ ha (mem_of_mem_erase h)]
      ring

namespace Matrix

variable {ι κ 𝕜 : Type*} [Fintype ι] [DecidableEq ι] [NormedCommRing 𝕜] [NormOneClass 𝕜]

/-- **A column-wise Lipschitz bound for determinants**: if `‖X i k‖` and `‖Y i k‖` are at most
`m i k`, then `‖det X - det Y‖ ≤ ∑ j, (∑ i, ‖X i j - Y i j‖) ∏ k ≠ j, ∑ i, m i k`. -/
theorem norm_det_sub_det_le (X Y : Matrix ι ι 𝕜) (m : ι → ι → ℝ) (hX : ∀ i k, ‖X i k‖ ≤ m i k)
    (hY : ∀ i k, ‖Y i k‖ ≤ m i k) :
    ‖X.det - Y.det‖ ≤ ∑ j, (∑ i, ‖X i j - Y i j‖) * ∏ k ∈ univ.erase j, ∑ i, m i k := by
  set g : (ι → ι) → ℝ := fun f ↦
    ∑ j, ‖X (f j) j - Y (f j) j‖ * ∏ k ∈ univ.erase j, m (f k) k with hg
  have hg0 (f : ι → ι) : 0 ≤ g f := sum_nonneg fun j _ ↦
    mul_nonneg (norm_nonneg _) (prod_nonneg fun k _ ↦ (norm_nonneg _).trans (hX _ _))
  have hperm : ∑ σ : Equiv.Perm ι, g σ ≤ ∑ f, g f := by
    refine le_of_eq_of_le (sum_map univ ⟨_, DFunLike.coe_injective⟩ g).symm ?_
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun f _ _ ↦ hg0 f
  have h1 : ‖X.det - Y.det‖ ≤ ∑ σ : Equiv.Perm ι, g σ := by
    rw [det_apply, det_apply, ← sum_sub_distrib]
    refine (norm_sum_le _ _).trans (sum_le_sum fun σ _ ↦ ?_)
    have hs (z : 𝕜) : ‖Equiv.Perm.sign σ • z‖ = ‖z‖ := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
    rw [← smul_sub, hs]
    exact univ.norm_prod_sub_prod_le _ _ (fun k ↦ m (σ k) k) (fun _ ↦ hX _ _) fun _ ↦ hY _ _
  refine (h1.trans hperm).trans_eq ?_
  rw [hg, sum_comm]
  refine sum_congr rfl fun j _ ↦ ?_
  have key (f : ι → ι) : ‖X (f j) j - Y (f j) j‖ * ∏ k ∈ univ.erase j, m (f k) k =
      ∏ k, if k = j then ‖X (f k) k - Y (f k) k‖ else m (f k) k := by
    rw [← mul_prod_erase univ _ (mem_univ j), ite_eq_left rfl]
    exact congrArg _ (prod_congr rfl fun k hk ↦ (ite_eq_right (ne_of_mem_erase hk)).symm)
  simp_rw [key]
  rw [← Fintype.piFinset_univ,
    ← prod_univ_sum (fun _ : ι ↦ univ) fun k i ↦ if k = j then ‖X i k - Y i k‖ else m i k,
    ← mul_prod_erase univ _ (mem_univ j)]
  simp only [ite_true]
  exact congrArg _ (prod_congr rfl fun k hk ↦ by simp only [ite_eq_right (ne_of_mem_erase hk)])

/-- `‖det (1 + A) - det (1 + B)‖ ≤ ‖A - B‖₁ exp (‖A‖₁ + ‖B‖₁)` with entrywise `ℓ¹` norms. -/
theorem norm_det_one_add_sub_le (A B : Matrix ι ι 𝕜) :
    ‖(1 + A).det - (1 + B).det‖ ≤
      (∑ i, ∑ j, ‖A i j - B i j‖) * exp (∑ i, ∑ j, (‖A i j‖ + ‖B i j‖)) := by
  set m : ι → ι → ℝ := fun i k ↦ ‖(1 : Matrix ι ι 𝕜) i k‖ + (‖A i k‖ + ‖B i k‖) with hm
  have h := norm_det_sub_det_le (1 + A) (1 + B) m
    (fun i k ↦ (norm_add_le _ _).trans (by simp only [hm]; linarith [norm_nonneg (B i k)]))
    fun i k ↦ (norm_add_le _ _).trans (by simp only [hm]; linarith [norm_nonneg (A i k)])
  set E := exp (∑ i, ∑ j, (‖A i j‖ + ‖B i j‖))
  have hcol (k : ι) : ∑ i, m i k = 1 + ∑ i, (‖A i k‖ + ‖B i k‖) := by
    have : ∑ i, ‖(1 : Matrix ι ι 𝕜) i k‖ = 1 := by
      rw [sum_eq_single_of_mem k (mem_univ k) fun i _ hi ↦ by rw [one_apply_ne hi, norm_zero],
        one_apply_eq, norm_one]
    rw [sum_add_distrib, this]
  have h1 (k : ι) : 1 ≤ ∑ i, m i k := by
    rw [hcol]
    exact le_add_of_nonneg_right <|
      sum_nonneg fun i _ ↦ add_nonneg (norm_nonneg _) (norm_nonneg _)
  have hP (j : ι) : ∏ k ∈ univ.erase j, ∑ i, m i k ≤ E := by
    refine (prod_le_prod_of_subset_of_one_le₀ (erase_subset j univ)
      (fun k _ ↦ zero_le_one.trans (h1 k)) fun k _ _ ↦ h1 k).trans ?_
    refine (prod_le_prod₀ (fun k _ ↦ zero_le_one.trans (h1 k)) fun k _ ↦ ?_).trans_eq
      (show ∏ k, exp (∑ i, (‖A i k‖ + ‖B i k‖)) = E by rw [← exp_sum, sum_comm])
    rw [hcol, add_comm]
    exact add_one_le_exp _
  refine h.trans ((sum_le_sum (g := fun j ↦ (∑ i, ‖A i j - B i j‖) * E) fun j _ ↦ ?_).trans_eq ?_)
  · have hsub (i : ι) : (1 + A) i j - (1 + B) i j = A i j - B i j := add_sub_add_left_eq_sub ..
    simp_rw [hsub]
    exact mul_le_mul_of_nonneg_left (hP j) (sum_nonneg fun _ _ ↦ norm_nonneg _)
  · rw [← sum_mul, sum_comm]

/-- Padding a matrix by zeros does not change `det (1 + ·)`. -/
theorem det_one_add_ite_mem {R : Type*} [CommRing R] {s t : Finset κ} [DecidableEq κ] (hst : s ⊆ t)
    (K : κ → κ → R) :
    (1 + of fun i j : t ↦ if (i : κ) ∈ s ∧ (j : κ) ∈ s then K i j else 0).det =
      (1 + of fun i j : s ↦ K i j).det := by
  rw [twoBlockTriangular_det _ fun i : t ↦ (i : κ) ∈ s]
  · have h1 : (1 + of fun i j : t ↦ if (i : κ) ∈ s ∧ (j : κ) ∈ s then K i j else 0
        ).toBlock (fun i : t ↦ (i : κ) ∉ s) (fun i : t ↦ (i : κ) ∉ s) = 1 := by
      ext ⟨i, hi⟩ ⟨j, hj⟩
      change (1 : Matrix t t R) i j + ite _ _ _ = _
      rw [ite_eq_right fun h ↦ hi h.1, add_zero]
      rcases eq_or_ne i j with rfl | h
      · rw [one_apply_eq, one_apply_eq]
      · rw [one_apply_ne h, one_apply_ne fun h' ↦ h (congrArg Subtype.val h')]
    let e : s ≃ {i : t // (i : κ) ∈ s} :=
      { toFun := fun i ↦ ⟨⟨i, hst i.property⟩, i.property⟩
        invFun := fun i ↦ ⟨i.val.val, i.property⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [h1, det_one, mul_one, ← det_submatrix_equiv_self e]
    congr 1
    ext i j
    change (1 : Matrix t t R) (e i).val (e j).val + ite _ _ _ = (1 : Matrix s s R) i j + K i j
    refine congrArg₂ (· + ·) ?_ (ite_eq_left ⟨i.property, j.property⟩)
    rcases eq_or_ne i j with rfl | h
    · rw [one_apply_eq, one_apply_eq]
    · rw [one_apply_ne h]
      refine one_apply_ne fun h' ↦ h (Subtype.ext ?_)
      have h2 : (e i).val.val = (e j).val.val := congrArg Subtype.val h'
      exact h2
  · intro i hi j hj
    have hij : i ≠ j := fun h ↦ hi (h ▸ hj)
    simp [hij, hi]

/-- **The determinants of `1 + K` on finite sets form a Cauchy net** when the infinite matrix `K`
is absolutely summable. -/
theorem cauchySeq_det_one_add [DecidableEq κ] (K : κ → κ → 𝕜)
    (hK : Summable fun p : κ × κ ↦ ‖K p.1 p.2‖) :
    CauchySeq fun s : Finset κ ↦ (1 + of fun i j : s ↦ K i j).det := by
  set f : κ × κ → ℝ := fun p ↦ ‖K p.1 p.2‖ with hf
  have hf0 (p : κ × κ) : 0 ≤ f p := norm_nonneg _
  set T : Finset κ → ℝ := fun s ↦ ∑' p : {p // p ∉ s ×ˢ s}, f p with hT
  have hT0 : Tendsto T atTop (𝓝 0) := by
    refine (tendsto_tsum_compl_atTop_zero f).comp <|
      tendsto_atTop_finset_of_monotone (fun a b h ↦ product_subset_product h h) fun x ↦
        ⟨{x.1, x.2}, by simp⟩
  have hstep (s t : Finset κ) (hst : s ⊆ t) :
      dist (1 + of fun i j : t ↦ K i j).det (1 + of fun i j : s ↦ K i j).det ≤
        T s * exp (2 * ∑' p, f p) := by
    rw [dist_eq_norm, ← det_one_add_ite_mem hst K]
    refine (norm_det_one_add_sub_le _ _).trans ?_
    have hsum (g : κ × κ → ℝ) :
        ∑ i : t, ∑ j : t, g (i.val, j.val) = ∑ p ∈ t ×ˢ t, g p := by
      rw [sum_product, ← sum_coe_sort t]
      exact sum_congr rfl fun i _ ↦ sum_coe_sort t fun j ↦ g (i.val, j)
    refine mul_le_mul ?_ (exp_le_exp.2 ?_) (exp_pos _).le (tsum_nonneg fun p ↦ hf0 p.val)
    · set g : κ × κ → ℝ := fun p ↦ if p ∈ s ×ˢ s then 0 else f p with hg
      have hgt : ∑ i : t, ∑ j : t, ‖(of fun i j : t ↦ K i j) i j -
          (of fun i j : t ↦ if (i : κ) ∈ s ∧ (j : κ) ∈ s then K i j else 0) i j‖ =
            ∑ i : t, ∑ j : t, g (i.val, j.val) := by
        refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ ?_
        simp only [of_apply, hg, mem_product]
        split_ifs <;> simp [hf]
      have hgT : T s = ∑' p, g p := by
        rw [hT]
        refine (tsum_subtype {p | p ∉ s ×ˢ s} f).trans (tsum_congr fun p ↦ ?_)
        by_cases hp : p ∈ s ×ˢ s
        · rw [Set.indicator_of_notMem (s := {p | p ∉ s ×ˢ s}) (by simpa using hp)]
          exact (ite_eq_left hp).symm
        · rw [Set.indicator_of_mem (s := {p | p ∉ s ×ˢ s}) hp]
          exact (ite_eq_right hp).symm
      rw [hgt, hsum, hgT]
      refine (hK.of_nonneg_of_le (fun p ↦ ?_) fun p ↦ ?_).sum_le_tsum _ fun p _ ↦ ?_ <;>
        simp only [hg] <;> split_ifs <;> first | exact le_rfl | exact hf0 p
    · refine (sum_le_sum (g := fun i : t ↦ ∑ j : t, 2 * f (i.val, j.val)) fun i _ ↦
        sum_le_sum fun j _ ↦ ?_).trans ?_
      · simp only [of_apply, hf]
        split_ifs <;> simp [two_mul]
      · rw [hsum fun p ↦ 2 * f p, ← mul_sum]
        exact mul_le_mul_of_nonneg_left (hK.sum_le_tsum _ fun p _ ↦ hf0 p) zero_le_two
  refine cauchySeq_of_le_tendsto_0 (fun s ↦ 2 * (T s * exp (2 * ∑' p, f p)))
    (fun a b s ha hb ↦ ?_) (by simpa using (hT0.mul_const _).const_mul 2)
  refine (dist_triangle_right _ _ _).trans ((add_le_add (hstep s a ha) (hstep s b hb)).trans_eq ?_)
  ring

/-- **The determinant of `1 + K` for an absolutely summable infinite matrix** `K` is the limit of
the determinants on finite sets of indices. -/
theorem exists_tendsto_det_one_add [CompleteSpace 𝕜] [DecidableEq κ] (K : κ → κ → 𝕜)
    (hK : Summable fun p : κ × κ ↦ ‖K p.1 p.2‖) :
    ∃ L, Tendsto (fun s : Finset κ ↦ (1 + of fun i j : s ↦ K i j).det) atTop (𝓝 L) :=
  cauchySeq_tendsto_of_complete (cauchySeq_det_one_add K hK)

omit [NormOneClass 𝕜] in
/-- The entries of `(1 + A) (1 + B) - 1` for infinite matrices `A`, `B` differ from those of the
product of the truncations to `s` by a sum over the indices outside `s`, which is small in `ℓ¹`. -/
private lemma sum_norm_tsum_sub_sum_mul_le [CompleteSpace 𝕜] {A B : κ → κ → 𝕜}
    (hA : Summable fun p : κ × κ ↦ ‖A p.1 p.2‖) (hB : Summable fun p : κ × κ ↦ ‖B p.1 p.2‖)
    (s : Finset κ) :
    ∑ i : s, ∑ j : s, ‖∑' k, A i k * B k j - ∑ k : s, A i k * B k j‖ ≤
      (∑' k : {k // k ∉ s}, ∑' i, ‖A i k‖) * ∑' p : κ × κ, ‖B p.1 p.2‖ := by
  have hA' : Summable fun p : κ × κ ↦ ‖A p.2 p.1‖ := hA.prod_symm
  have hBk (k : κ) : Summable fun j ↦ ‖B k j‖ := hB.prod_factor k
  have hBle (k : κ) (t : Finset κ) : ∑ j ∈ t, ‖B k j‖ ≤ ∑' p : κ × κ, ‖B p.1 p.2‖ :=
    ((hBk k).sum_le_tsum t fun _ _ ↦ norm_nonneg _).trans
      (tsum_comp_le_tsum_of_inj hB (fun _ ↦ norm_nonneg _) (Prod.mk_right_injective k))
  have hsum (i j : κ) : Summable fun k ↦ ‖A i k‖ * ‖B k j‖ :=
    .of_nonneg_of_le (fun _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _))
      (fun k ↦ mul_le_mul_of_nonneg_left
        (by simpa using hBle k {j}) (norm_nonneg _)) ((hA.prod_factor i).mul_right _)
  have hsum' (i j : κ) : Summable fun k ↦ A i k * B k j :=
    .of_norm_bounded (hsum i j) fun _ ↦ norm_mul_le _ _
  have htail (i j : κ) : ‖∑' k, A i k * B k j - ∑ k : s, A i k * B k j‖ ≤
      ∑' k : {k // k ∉ s}, ‖A i k‖ * ‖B k j‖ := by
    rw [sum_coe_sort s fun k ↦ A i k * B k j, ← (hsum' i j).sum_add_tsum_subtype_compl s,
      add_sub_cancel_left]
    exact tsum_of_norm_bounded ((hsum i j).subtype _).hasSum fun _ ↦ norm_mul_le _ _
  have h1 (i j : κ) : Summable fun k : {k // k ∉ s} ↦ ‖A i k‖ * ‖B k j‖ := (hsum i j).subtype _
  refine (sum_le_sum fun (i : s) _ ↦ sum_le_sum fun (j : s) _ ↦ htail i j).trans ?_
  simp_rw [← Summable.tsum_finsetSum fun (j : s) _ ↦ h1 _ j]
  rw [← Summable.tsum_finsetSum fun (i : s) _ ↦ summable_sum fun (j : s) _ ↦ h1 i j,
    ← tsum_mul_right]
  refine Summable.tsum_le_tsum (fun k ↦ ?_)
    (summable_sum fun (i : s) _ ↦ summable_sum fun (j : s) _ ↦ h1 i j)
    ((hA'.prod.subtype _).mul_right _)
  simp_rw [← mul_sum]
  rw [← sum_mul]
  refine mul_le_mul ?_ ?_ (sum_nonneg fun _ _ ↦ norm_nonneg _) (tsum_nonneg fun _ ↦ norm_nonneg _)
  · rw [sum_coe_sort s fun i ↦ ‖A i k‖]
    exact (hA'.prod_factor k.val).sum_le_tsum s fun _ _ ↦ norm_nonneg _
  · rw [sum_coe_sort s fun j ↦ ‖B k j‖]
    exact hBle k s

omit [NormOneClass 𝕜] in
/-- The entrywise `ℓ¹` norm of a truncation is at most that of the infinite matrix. -/
private lemma sum_norm_truncation_le {K : κ → κ → 𝕜}
    (hK : Summable fun p : κ × κ ↦ ‖K p.1 p.2‖) (s : Finset κ) :
    ∑ i : s, ∑ j : s, ‖K i j‖ ≤ ∑' p : κ × κ, ‖K p.1 p.2‖ := by
  simp_rw [fun i : s ↦ sum_coe_sort s fun j ↦ ‖K i j‖]
  rw [sum_coe_sort s fun i ↦ ∑ j ∈ s, ‖K i j‖, ← sum_product' s s fun i j ↦ ‖K i j‖]
  exact hK.sum_le_tsum _ fun _ _ ↦ norm_nonneg _

omit [NormOneClass 𝕜] in
/-- The entrywise `ℓ¹` norm of matrices is submultiplicative. -/
private lemma sum_norm_mul_le {ι : Type*} [Fintype ι] (M N : Matrix ι ι 𝕜) :
    ∑ i, ∑ j, ‖(M * N) i j‖ ≤ (∑ i, ∑ j, ‖M i j‖) * ∑ i, ∑ j, ‖N i j‖ := by
  rw [sum_mul]
  refine sum_le_sum fun i _ ↦ ?_
  simp_rw [Matrix.mul_apply]
  refine (sum_le_sum fun j _ ↦ (norm_sum_le _ _).trans
    (sum_le_sum fun _ _ ↦ norm_mul_le _ _)).trans ?_
  rw [sum_comm, sum_mul]
  refine sum_le_sum fun k _ ↦ ?_
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (single_le_sum (f := fun k ↦ ∑ j, ‖N k j‖)
    (fun _ _ ↦ sum_nonneg fun _ _ ↦ norm_nonneg _) (mem_univ k)) (norm_nonneg _)

/-- **Perturbation of the determinant of `1 + K`**: if `det (1 + P s)` converges, `P s` stays
bounded in the entrywise `ℓ¹` norm and `C s - P s` tends to `0` in it, then `det (1 + C s)` has
the same limit. -/
theorem tendsto_det_one_add_of_sum_norm_sub_le {α : Type*} {l : Filter α} {ι : α → Type*}
    [∀ a, Fintype (ι a)] [∀ a, DecidableEq (ι a)] {C P : ∀ a, Matrix (ι a) (ι a) 𝕜} {L : 𝕜}
    {M : ℝ} {T : α → ℝ} (hP : Tendsto (fun a ↦ (1 + P a).det) l (𝓝 L))
    (hPM : ∀ a, ∑ i, ∑ j, ‖P a i j‖ ≤ M) (hCP : ∀ a, ∑ i, ∑ j, ‖C a i j - P a i j‖ ≤ T a)
    (hT : Tendsto T l (𝓝 0)) : Tendsto (fun a ↦ (1 + C a).det) l (𝓝 L) := by
  have h0 : Tendsto (fun a ↦ (1 + C a).det - (1 + P a).det) l (𝓝 0) := by
    have hg : Tendsto (fun a ↦ T a * exp (M + T a + M)) l (𝓝 0) := by
      simpa using hT.mul ((Real.continuous_exp.tendsto _).comp ((hT.const_add M).add_const M))
    refine squeeze_zero_norm (fun a ↦ ?_) hg
    refine (norm_det_one_add_sub_le _ _).trans (mul_le_mul (hCP a) (exp_le_exp.2 ?_)
      (exp_pos _).le ((sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ norm_nonneg _).trans (hCP a)))
    have hC : ∑ i, ∑ j, ‖C a i j‖ ≤ M + T a := by
      refine le_trans (sum_le_sum (g := fun i ↦ ∑ j, (‖P a i j‖ + ‖C a i j - P a i j‖))
        fun i _ ↦ sum_le_sum fun j _ ↦ norm_le_norm_add_norm_sub' _ _) ?_
      simp only [sum_add_distrib]
      exact add_le_add (hPM a) (hCP a)
    simp only [sum_add_distrib]
    exact add_le_add hC (hPM a)
  simpa using h0.add hP

/-- **The determinant of `1 + K` is multiplicative**: for absolutely summable infinite matrices,
`det ((1 + A) (1 + B)) = det (1 + A) det (1 + B)`. -/
theorem tendsto_det_one_add_mul [CompleteSpace 𝕜] [DecidableEq κ] {A B : κ → κ → 𝕜}
    (hA : Summable fun p : κ × κ ↦ ‖A p.1 p.2‖) (hB : Summable fun p : κ × κ ↦ ‖B p.1 p.2‖)
    {a b : 𝕜}
    (ha : Tendsto (fun s : Finset κ ↦ (1 + of fun i j : s ↦ A i j).det) atTop (𝓝 a))
    (hb : Tendsto (fun s : Finset κ ↦ (1 + of fun i j : s ↦ B i j).det) atTop (𝓝 b)) :
    Tendsto (fun s : Finset κ ↦
      (1 + of fun i j : s ↦ A i j + B i j + ∑' k, A i k * B k j).det) atTop (𝓝 (a * b)) := by
  set NA := ∑' p : κ × κ, ‖A p.1 p.2‖ with hNA
  set NB := ∑' p : κ × κ, ‖B p.1 p.2‖ with hNB
  set P : (s : Finset κ) → Matrix s s 𝕜 := fun s ↦
    of (fun i j : s ↦ A i j) + of (fun i j : s ↦ B i j) +
      of (fun i j : s ↦ A i j) * of (fun i j : s ↦ B i j) with hP
  have hPdet : Tendsto (fun s ↦ (1 + P s).det) atTop (𝓝 (a * b)) := by
    refine (ha.mul hb).congr fun s ↦ ?_
    rw [← det_mul, hP]
    congr 1
    rw [mul_add, mul_one, add_mul, one_mul]
    simp only [add_assoc]
  have hPM (s : Finset κ) : ∑ i, ∑ j, ‖P s i j‖ ≤ NA + NB + NA * NB := by
    have hmul := (sum_norm_mul_le (of fun i j : s ↦ A i j) (of fun i j : s ↦ B i j)).trans
      (mul_le_mul (sum_norm_truncation_le hA s) (sum_norm_truncation_le hB s)
        (sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ norm_nonneg _)
        (tsum_nonneg fun _ ↦ norm_nonneg _))
    refine le_trans (sum_le_sum (g := fun i : s ↦ ∑ j : s, (‖A i j‖ + ‖B i j‖ +
      ‖(of (fun i j : s ↦ A i j) * of (fun i j : s ↦ B i j)) i j‖))
      fun i _ ↦ sum_le_sum fun j _ ↦ norm_add₃_le) ?_
    simp only [sum_add_distrib]
    exact add_le_add (add_le_add (sum_norm_truncation_le hA s) (sum_norm_truncation_le hB s)) hmul
  refine tendsto_det_one_add_of_sum_norm_sub_le hPdet hPM
    (T := fun s ↦ (∑' k : {k // k ∉ s}, ∑' i, ‖A i k‖) * NB) (fun s ↦ ?_)
    (by simpa using (tendsto_tsum_compl_atTop_zero fun k ↦ ∑' i, ‖A i k‖).mul_const NB)
  refine le_of_eq_of_le (sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ ?_)
    (sum_norm_tsum_sub_sum_mul_le hA hB s)
  simp only [hP, of_apply, Matrix.add_apply, Matrix.mul_apply]
  rw [add_sub_add_left_eq_sub]

end Matrix
