/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import TauCeti.Analysis.Matrix.RestrictedIsometry
public import TauCeti.InformationTheory.Hamming
public import TauCeti.Analysis.InnerProductSpace.Euclidean.LpSparsity

/-!
# Approximate minimizers of the lasso are close to the minimizer

Let `x` satisfy the optimality conditions of the lasso objective
`f b = ‖y - A b‖² / 2 + lam ‖b‖₁` up to a gradient of norm `ε`: there is a subgradient `v` of
the `ℓ¹` norm at `x` with `⟪lam v - Aᵀ (y - A x), r⟫ ≥ -ε ‖r‖`. If `f (x + r) ≤ f x`, then
`‖r‖ ≤ 8 ε / c²` for `ε` small, provided `A` is bounded below by `c` on the vectors supported on
the coordinates with `|v i| ≥ 1 - κ` and `k` more coordinates.

This is the deterministic step which turns an iteration that almost solves the lasso into a bound
on its distance to the solution. It strengthens Lemma 3.1 of Bayati and Montanari: the bound is
linear in `ε`, and no a priori bound on `‖r‖` is assumed.

## Main results

* `Matrix.HasRIP.submatrix_equiv`: invariance under reindexing.
* `Matrix.HasRIP.sqrt_mul_norm_le_of_card`: the restricted lower bound on a set and `k` further
  coordinates.
* `norm_le_of_lasso_objective_le_of_hasRIP`: stability for a design with the restricted isometry
  property.
* `norm_le_of_penalized_objective_le`: the bound `‖r‖ ≤ 8 ε / c²` for an arbitrary penalty whose
  convexity gap dominates a part of `r` (no source for this generality; the `ℓ¹` case is
  Bayati and Montanari's lemma).
* `norm_le_of_lasso_objective_le`: the lasso case.

## References

* M. Bayati and A. Montanari, *The LASSO risk for Gaussian matrices*, IEEE Trans. Inform. Theory 58,
  2012, Lemma 3.1.
* S. Foucart and H. Rauhut, *A mathematical introduction to compressive sensing*, 2013,
  Proposition 2.3 (Stechkin's bound).
-/

public section

open Finset
open scoped RealInnerProductSpace

variable {ι F : Type*} [Fintype ι] [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- The tail of a vector off a set `S` and off `k` further coordinates, chosen largest, is at most
the `ℓ¹` norm off `S` divided by `√k`. -/
private theorem exists_card_le_norm_tail_le [DecidableEq ι] (r : EuclideanSpace ℝ ι)
    (S : Finset ι) {k : ℕ} (hk : 1 ≤ k) :
    ∃ T : Finset ι, #T ≤ k ∧
      ‖WithLp.toLp 2 (fun i => if i ∈ S ∪ T then 0 else r i)‖ ≤ (∑ i ∈ Sᶜ, |r i|) / √k := by
  have h0 : 0 ≤ (∑ i ∈ Sᶜ, |r i|) / √k :=
    div_nonneg (sum_nonneg fun i _ => abs_nonneg _) (Real.sqrt_nonneg _)
  rcases le_or_gt k (Fintype.card ι) with hkι | hkι
  swap
  · refine ⟨univ, by rw [card_univ]; exact hkι.le, le_of_eq_of_le (norm_eq_zero.2 ?_) h0⟩
    ext i
    simp
  set z : EuclideanSpace ℝ ι := WithLp.toLp 2 (fun i => if i ∈ S then 0 else r i) with hz
  obtain ⟨T, hT, hmax⟩ := z.exists_card_eq_and_forall_abs_le hkι
  refine ⟨T, hT.le, ?_⟩
  have h1 : z.restrictedL1Norm univ = ∑ i ∈ Sᶜ, |r i| := by
    rw [EuclideanSpace.restrictedL1Norm_def, ← sum_add_sum_compl S]
    have h : ∑ i ∈ S, |z i| = 0 := sum_eq_zero fun i hi => by simp [hz, hi]
    rw [h, zero_add]
    exact sum_congr rfl fun i hi => by simp [hz, mem_compl.1 hi]
  have h2 := z.restrictedLpNorm_compl_le one_le_two hk T hT hmax
  rw [h1, show ((2 : ℝ)⁻¹ - 1) = -(1 / 2) by norm_num, Real.rpow_neg (Nat.cast_nonneg _),
    ← Real.sqrt_eq_rpow, inv_mul_eq_div, EuclideanSpace.restrictedLpNorm_def,
    ← one_div, ← Real.sqrt_eq_rpow] at h2
  refine le_trans ?_ h2
  rw [EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt ?_
  rw [← sum_add_sum_compl T]
  have h : ∑ i ∈ T, ‖(if i ∈ S ∪ T then 0 else r i)‖ ^ 2 = 0 :=
    sum_eq_zero fun i hi => by simp [hi]
  rw [h, zero_add]
  refine sum_le_sum fun i hi => le_of_eq ?_
  have hiT : i ∉ T := mem_compl.1 hi
  by_cases hiS : i ∈ S <;> simp [hz, hiS, hiT]

/-- **Stability of penalized least squares** (the argument of Bayati and Montanari, Lemma 3.1,
for any penalty). Let `σ` be the linear term of the penalty `g` at `x` in the direction `r`, let
the gradient `σ - ⟪y - A x, A r⟫` be at least `-ε ‖r‖`, and let `x + r` have an objective no
larger than that of `x`. Suppose that the convexity gap `g (x + r) - g x - σ` is at least `M ‖u‖`
for a part `u` of `r`, that `A` has operator norm at most `L`, and that `A` is bounded below by
`c` on `r - u`. If `ε` is small compared with `M`, then `‖r‖ ≤ 8 ε / c²`. No convexity of `g` is
used beyond the sign of this gap. -/
theorem norm_le_of_penalized_objective_le {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (A : E →ₗ[ℝ] F) (y : F) (g : E → ℝ) {c L M ε σ : ℝ} {x r u : E} (hc : 0 < c) (hM : 0 < M)
    (hε : 0 ≤ ε) (hg : -(ε * ‖r‖) ≤ σ - ⟪y - A x, A r⟫)
    (hmin : ‖y - A (x + r)‖ ^ 2 / 2 + g (x + r) ≤ ‖y - A x‖ ^ 2 / 2 + g x)
    (hgap : M * ‖u‖ ≤ g (x + r) - g x - σ) (hL0 : 0 ≤ L) (hL : ∀ w, ‖A w‖ ≤ L * ‖w‖)
    (hlow : c * ‖r - u‖ ≤ ‖A (r - u)‖) (hsmall : 2 * ((L + c) * ε) ≤ c * M) :
    ‖r‖ ≤ 8 * ε / c ^ 2 := by
  have h : y - A (x + r) = y - A x - A r := by rw [map_add]; abel
  rw [h, norm_sub_sq_real] at hmin
  have hsum : g (x + r) - g x - σ + ‖A r‖ ^ 2 / 2 ≤ ε * ‖r‖ := by linarith
  have hu1 : (L + c) * ‖u‖ ≤ c / 2 * ‖r‖ := by
    have h1 : M * ‖u‖ ≤ ε * ‖r‖ := by linarith [sq_nonneg ‖A r‖]
    refine le_of_mul_le_mul_right ?_ hM
    nlinarith [mul_le_mul_of_nonneg_left h1 (add_nonneg hL0 hc.le),
      mul_le_mul_of_nonneg_right hsmall (norm_nonneg r)]
  have hlin : c / 2 * ‖r‖ ≤ ‖A r‖ := by
    have h1 : ‖r‖ ≤ ‖r - u‖ + ‖u‖ := norm_le_norm_sub_add _ _
    have h2 : ‖A (r - u)‖ ≤ ‖A r‖ + L * ‖u‖ := by
      rw [map_sub]
      exact (norm_sub_le _ _).trans (add_le_add le_rfl (hL u))
    nlinarith [mul_le_mul_of_nonneg_left h1 hc.le]
  have hAr : ‖A r‖ ^ 2 ≤ 2 * (ε * ‖r‖) := by
    linarith [(mul_nonneg hM.le (norm_nonneg u)).trans hgap]
  have hsq : (c / 2 * ‖r‖) ^ 2 ≤ 2 * (ε * ‖r‖) :=
    (pow_le_pow_left₀ (mul_nonneg (half_pos hc).le (norm_nonneg r)) hlin 2).trans hAr
  rw [le_div_iff₀ (pow_pos hc 2)]
  rcases (norm_nonneg r).eq_or_lt with h | h
  · rw [← h, zero_mul]
    positivity
  exact le_of_mul_le_mul_right (by nlinarith) h

/-- The convexity gap of the `ℓ¹` norm at `x` controls the `ℓ¹` norm of `r` off the nearly
saturated coordinates. -/
private theorem mul_sum_abs_le_l1_gap [DecidableEq ι] {κ : ℝ} {x r : EuclideanSpace ℝ ι}
    {v : ι → ℝ} (hκ : 0 ≤ κ) (hv : ∀ i, |v i| ≤ 1) (hvx : ∀ i, v i * x i = |x i|) :
    κ * ∑ i ∈ (univ.filter fun i => 1 - κ ≤ |v i|)ᶜ, |r i| ≤
      ∑ i, (|x i + r i| - |x i| - v i * r i) := by
  set S := univ.filter fun i => 1 - κ ≤ |v i| with hS
  have hD (i : ι) : 0 ≤ |x i + r i| - |x i| - v i * r i := by
    have h : v i * (x i + r i) ≤ |x i + r i| :=
      (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) (hv i))
    linarith [hvx i, mul_add (v i) (x i) (r i)]
  have hoff (i : ι) (hi : i ∈ Sᶜ) : κ * |r i| ≤ |x i + r i| - |x i| - v i * r i := by
    have hvi : |v i| < 1 - κ := by
      rw [mem_compl, hS, mem_filter] at hi
      exact not_le.1 fun h => hi ⟨mem_univ _, h⟩
    have hxi : x i = 0 := by
      by_contra h
      have h1 : |v i| * |x i| = 1 * |x i| := by rw [← abs_mul, hvx i, abs_abs, one_mul]
      have h2 := mul_right_cancel₀ (abs_ne_zero.2 h) h1
      linarith
    have h : v i * r i ≤ |v i| * |r i| := (le_abs_self _).trans_eq (abs_mul _ _)
    rw [hxi, zero_add, abs_zero, sub_zero]
    nlinarith [mul_le_mul_of_nonneg_right hvi.le (abs_nonneg (r i))]
  rw [mul_sum]
  exact (sum_le_sum hoff).trans
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => hD i)

/-- **An approximate solution of the lasso is close to every better point** (after Bayati and
Montanari, Lemma 3.1). Let `v` be a subgradient of the `ℓ¹` norm at `x` for which the gradient
`lam v - Aᵀ (y - A x)` has norm at most `ε` against `r`, let `x + r` have an objective no larger
than that of `x`, let `A` have operator norm at most `L` and be bounded below by `c` on vectors
supported on `{i | 1 - κ ≤ |v i|}` and at most `k` further coordinates. If `ε` is small enough,
then `‖r‖ ≤ 8 ε / c²`. -/
theorem norm_le_of_lasso_objective_le (A : EuclideanSpace ℝ ι →ₗ[ℝ] F) (y : F)
    {lam κ c L ε : ℝ} {k : ℕ} {x r : EuclideanSpace ℝ ι} {v : ι → ℝ} (hlam : 0 < lam)
    (hκ : 0 < κ) (hc : 0 < c) (hk : 1 ≤ k) (hε : 0 ≤ ε) (hv : ∀ i, |v i| ≤ 1)
    (hvx : ∀ i, v i * x i = |x i|)
    (hg : -(ε * ‖r‖) ≤ lam * ∑ i, v i * r i - ⟪y - A x, A r⟫)
    (hmin : ‖y - A (x + r)‖ ^ 2 / 2 + lam * ∑ i, |(x + r) i| ≤
      ‖y - A x‖ ^ 2 / 2 + lam * ∑ i, |x i|)
    (hL0 : 0 ≤ L) (hL : ∀ w, ‖A w‖ ≤ L * ‖w‖)
    (hlow : ∀ T : Finset ι, #T ≤ k → ∀ w : EuclideanSpace ℝ ι,
      (∀ i ∉ T, |v i| < 1 - κ → w i = 0) → c * ‖w‖ ≤ ‖A w‖)
    (hsmall : 2 * ((L + c) * ε) ≤ c * (lam * κ * √k)) :
    ‖r‖ ≤ 8 * ε / c ^ 2 := by
  classical
  set S := univ.filter fun i => 1 - κ ≤ |v i| with hS
  obtain ⟨T, hT, htail⟩ := exists_card_le_norm_tail_le r S hk
  set u : EuclideanSpace ℝ ι := WithLp.toLp 2 (fun i => if i ∈ S ∪ T then 0 else r i) with hu
  have hw := hlow T hT (r - u) fun i hiT hvi => by
    have hi : i ∉ S ∪ T := by
      simp only [mem_union, hS, mem_filter, mem_univ, true_and, not_or, not_le]
      exact ⟨hvi, hiT⟩
    obtain ⟨hiS, hiT'⟩ := not_or.1 (mem_union.not.1 hi)
    simp [hu, hiS, hiT']
  have hsk : 0 < √(k : ℝ) := Real.sqrt_pos.2 (Nat.cast_pos.2 hk)
  refine norm_le_of_penalized_objective_le A y (fun b => lam * ∑ i, |b i|)
    (M := lam * κ * √k) (σ := lam * ∑ i, v i * r i) (u := u) hc (by positivity) hε hg hmin ?_
    hL0 hL hw hsmall
  rw [le_div_iff₀ hsk] at htail
  have h := mul_le_mul_of_nonneg_left (mul_sum_abs_le_l1_gap (r := r) hκ.le hv hvx) hlam.le
  rw [sum_sub_distrib, sum_sub_distrib] at h
  simp only [PiLp.add_apply]
  nlinarith [mul_le_mul_of_nonneg_left htail (mul_pos hlam hκ).le]

/-- The restricted isometry property does not depend on the names of the rows and columns. -/
theorem Matrix.HasRIP.submatrix_equiv {m m' ι' : Type*} [Fintype m] [Fintype m'] [Fintype ι']
    [DecidableEq ι] [DecidableEq ι'] {A : Matrix m ι ℝ} {s : ℕ} {δ : ℝ} (hA : A.HasRIP s δ)
    (e : m' ≃ m) (f : ι' ≃ ι) : (A.submatrix e f).HasRIP s δ := by
  refine (Matrix.hasRIP_def _ _ _).2 fun x hx => ?_
  set y : EuclideanSpace ℝ ι := WithLp.toLp 2 (WithLp.ofLp x ∘ f.symm) with hy
  have hxy : ‖y‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    exact f.symm.sum_comp fun i => ‖x i‖ ^ 2
  have hA' : ‖(A.submatrix e f).toEuclideanLin x‖ ^ 2 = ‖A.toEuclideanLin y‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    simp only [Matrix.toLpLin_apply, hy, Matrix.submatrix_mulVec_equiv]
    exact e.sum_comp fun i => ‖(A.mulVec (WithLp.ofLp x ∘ f.symm)) i‖ ^ 2
  rw [hA', ← hxy]
  refine (Matrix.hasRIP_def _ _ _).1 hA y ?_
  simpa only [hy, Equiv.hammingNorm_comp] using hx

/-- **The lower bound of the restricted isometry property on a set and `k` further
coordinates**: if `#S + k ≤ s`, then `√(1 - δ) ‖w‖ ≤ ‖A w‖` for `w` supported on `S` and at most
`k` other coordinates. -/
theorem Matrix.HasRIP.sqrt_mul_norm_le_of_card {m : Type*} [Fintype m] [DecidableEq ι]
    {A : Matrix m ι ℝ} {s k : ℕ} {δ : ℝ} (hA : A.HasRIP s δ) (hδ : δ < 1) {S T : Finset ι}
    (hS : #S + k ≤ s) (hT : #T ≤ k) (w : EuclideanSpace ℝ ι)
    (hw : ∀ i ∉ T, i ∉ S → w i = 0) : √(1 - δ) * ‖w‖ ≤ ‖A.toEuclideanLin w‖ := by
  have hδ' : 0 < 1 - δ := sub_pos.2 hδ
  have hsub : ({i | w i ≠ 0} : Finset ι) ⊆ S ∪ T := by
    intro i hi
    by_contra h
    rw [mem_union, not_or] at h
    exact (mem_filter.1 hi).2 (hw i h.2 h.1)
  have hsparse : hammingNorm (WithLp.ofLp w) ≤ s :=
    (card_le_card hsub).trans ((card_union_le _ _).trans ((Nat.add_le_add_left hT _).trans hS))
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [mul_pow, Real.sq_sqrt hδ'.le]
  exact ((Matrix.hasRIP_def _ _ _).1 hA w hsparse).1

/-- **Stability of the lasso for a design with the restricted isometry property** (after Bayati and
Montanari, Lemma 3.1): the lower bound of `norm_le_of_lasso_objective_le` holds with `c = √(1 - δ)`
when `A` has the restricted isometry property of an order `s` which is at least `k` plus the number
of nearly saturated coordinates. Tau Ceti's `rip_of_subgaussian` provides it for random designs. -/
theorem norm_le_of_lasso_objective_le_of_hasRIP {m : Type*} [Fintype m] [DecidableEq ι]
    (A : Matrix m ι ℝ) (y : EuclideanSpace ℝ m) {lam κ δ L ε : ℝ} {k s : ℕ}
    {x r : EuclideanSpace ℝ ι} {v : ι → ℝ} (hlam : 0 < lam) (hκ : 0 < κ) (hk : 1 ≤ k)
    (hε : 0 ≤ ε) (hv : ∀ i, |v i| ≤ 1) (hvx : ∀ i, v i * x i = |x i|)
    (hg : -(ε * ‖r‖) ≤ lam * ∑ i, v i * r i - ⟪y - A.toEuclideanLin x, A.toEuclideanLin r⟫)
    (hmin : ‖y - A.toEuclideanLin (x + r)‖ ^ 2 / 2 + lam * ∑ i, |(x + r) i| ≤
      ‖y - A.toEuclideanLin x‖ ^ 2 / 2 + lam * ∑ i, |x i|)
    (hL0 : 0 ≤ L) (hL : ∀ w, ‖A.toEuclideanLin w‖ ≤ L * ‖w‖)
    (hA : A.HasRIP s δ) (hδ : δ < 1) (hsat : #{i | 1 - κ ≤ |v i|} + k ≤ s)
    (hsmall : 2 * ((L + √(1 - δ)) * ε) ≤ √(1 - δ) * (lam * κ * √k)) :
    ‖r‖ ≤ 8 * ε / (1 - δ) := by
  have hδ' : 0 < 1 - δ := sub_pos.2 hδ
  rw [← Real.sq_sqrt hδ'.le]
  refine norm_le_of_lasso_objective_le A.toEuclideanLin y hlam hκ (Real.sqrt_pos.2 hδ') hk hε hv
    hvx hg hmin hL0 hL (fun T hT w hw => ?_) hsmall
  exact hA.sqrt_mul_norm_le_of_card hδ hsat hT w fun i hiT hiS =>
    hw i hiT (not_le.1 fun h => hiS (mem_filter.2 ⟨mem_univ _, h⟩))
