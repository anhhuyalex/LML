/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Moments.NegativeMoment
public import LeanMachineLearning.ForMathlib.Analysis.Convex.Integral
public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.ReplicaIntegrateOut
public import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.PiUpdate
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Random weighted sums with independent weights

Talagrand, *Mean Field Models for Spin Glasses*, Section 7.4 and Lemmas 7.5.3 and 7.5.11, in a
model-free form. The weights `ε k` are independent random variables; the sums are
`∑ k, x k * ε k` for deterministic coefficients `x`.

* `integral_sq_sum_mul_eq`: the exact second moment
  `E (∑ x ε)² = ∑ x_k² Var ε_k + (∑ x_k E ε_k)²` (the corrected (7.40)). The book's
  constant in (7.40) is too small by about a factor 2: the off-diagonal sum is over ordered pairs.
* `mgf_neg_sum_mul_le_prod`: the Laplace product bound (7.56)
  `E e^{-t ∑ u ε} ≤ ∏ (E e^{-t ε_k})^{u_k}` for `0 ≤ u ≤ 1`.
* `integrable_rpow_neg_sum_mul`: Lemma 7.4.8 for general weight laws: if every weight satisfies
  `E e^{-t ε} ≤ t^{-θ}` for `t ≥ 1`, then `E (∑ u ε)^{-k} ≤ (e/(θs))^k θs/(θs - k)` whenever
  `s ≤ ∑ u` and `0 < k < θ s`.
* `integral_sq_inv_one_add_sub_le`: Lemma 7.5.3, (7.64), in the sharp form;
  `integral_sq_inv_one_add_sub_pi_le` is the case of i.i.d. weights in `[0, 1]`.
* `integral_sq_div_sq_mul_sq_le`: Proposition 7.4.5 in a three-term form that needs neither of
  the book's unstated hypotheses `b ≤ 1` and `M ≤ LN`.
* `integral_sq_inv_sub_inv_le`: Lemma 7.5.11, (7.77).
* `lintegral_sq_sum_div_sq_mul_sq_le_of_indep`: the diagonal plus off-diagonal bound for
  `E (∑ D(x_k))² / (S² S'²)` when `S`, `S'` have lower bounds that do not depend on one or two
  coordinates (Talagrand, Propositions 7.6.7 and 7.6.8);
  `MeasureTheory.lintegral_pi_mul_of_update_eq` integrates out one coordinate.
-/

@[expose] public section

open MeasureTheory Set Real Finset
open scoped ENNReal

namespace ProbabilityTheory

variable {ι Ω : Type*} [Fintype ι] {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ε : ι → Ω → ℝ}

/-! ### Elementary lemmas -/

/-- **First difference of an inverse power.** For `0 < w ≤ z` and `p > 0`,
`|z^{-p} - w^{-p}| ≤ p w^{-p-1} (z - w)`. -/
theorem abs_rpow_neg_sub_rpow_neg_le {p w z : ℝ} (hp : 0 < p) (hw : 0 < w) (hwz : w ≤ z) :
    |z ^ (-p) - w ^ (-p)| ≤ p * w ^ (-p - 1) * (z - w) := by
  have hd : ∀ v ∈ Ici w, HasDerivWithinAt (fun v : ℝ => v ^ (-p)) (-p * v ^ (-p - 1)) (Ici w) v :=
    fun v hv => (hasDerivAt_rpow_const (Or.inl (hw.trans_le hv).ne')).hasDerivWithinAt
  have hb : ∀ v ∈ Ici w, ‖-p * v ^ (-p - 1)‖ ≤ p * w ^ (-p - 1) := fun v (hv : w ≤ v) => by
    rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos hp,
      abs_of_pos (rpow_pos_of_pos (hw.trans_le hv) _)]
    exact mul_le_mul_of_nonneg_left (rpow_le_rpow_of_nonpos hw hv (by linarith)) hp.le
  have h := (convex_Ici w).norm_image_sub_le_of_norm_hasDerivWithin_le hd hb
    (show w ∈ Ici w from le_rfl) (show z ∈ Ici w from hwz)
  rwa [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 hwz)] at h

/-- **Second difference of an inverse power.** For `S > 0`, `x, y ≥ 0` and `p > 0`,
`|(S + x + y)^{-p} - (S + x)^{-p} - (S + y)^{-p} + S^{-p}| ≤ p (p + 1) S^{-p-2} x y`. This is the
Taylor bound behind Talagrand (7.54), in the symmetric form that needs no first-order term. -/
theorem abs_rpow_neg_second_difference_le {p S x y : ℝ} (hp : 0 < p) (hS : 0 < S) (hx : 0 ≤ x)
    (hy : 0 ≤ y) :
    |(S + x + y) ^ (-p) - (S + x) ^ (-p) - (S + y) ^ (-p) + S ^ (-p)| ≤
      p * (p + 1) * S ^ (-p - 2) * x * y := by
  have hd : ∀ v ∈ Ici S, HasDerivWithinAt (fun v : ℝ => (v + x) ^ (-p) - v ^ (-p))
      (-p * (v + x) ^ (-p - 1) - -p * v ^ (-p - 1)) (Ici S) v := fun v (hv : S ≤ v) =>
    ((((hasDerivAt_id v).add_const x).rpow_const (Or.inl (by simp; linarith))).congr_deriv
      (by simp) |>.sub (hasDerivAt_rpow_const (Or.inl (hS.trans_le hv).ne'))).hasDerivWithinAt
  have hb : ∀ v ∈ Ici S, ‖-p * (v + x) ^ (-p - 1) - -p * v ^ (-p - 1)‖ ≤
      p * (p + 1) * S ^ (-p - 2) * x := fun v (hv : S ≤ v) => by
    have hv0 : 0 < v := hS.trans_le hv
    have h1 := abs_rpow_neg_sub_rpow_neg_le (p := p + 1) (by linarith) hv0
      (show v ≤ v + x by linarith)
    rw [show -(p + 1) = -p - 1 by ring, show -p - 1 - 1 = -p - 2 by ring, add_sub_cancel_left] at h1
    rw [Real.norm_eq_abs, show -p * (v + x) ^ (-p - 1) - -p * v ^ (-p - 1) =
      -p * ((v + x) ^ (-p - 1) - v ^ (-p - 1)) by ring, abs_mul, abs_neg, abs_of_pos hp]
    calc p * |(v + x) ^ (-p - 1) - v ^ (-p - 1)| ≤ p * ((p + 1) * v ^ (-p - 2) * x) :=
          mul_le_mul_of_nonneg_left h1 hp.le
      _ ≤ p * ((p + 1) * S ^ (-p - 2) * x) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (rpow_le_rpow_of_nonpos hS hv (by linarith)) (by linarith)) hx) hp.le
      _ = p * (p + 1) * S ^ (-p - 2) * x := by ring
  have h := (convex_Ici S).norm_image_sub_le_of_norm_hasDerivWithin_le hd hb
    (show S ∈ Ici S from le_rfl) (show S + y ∈ Ici S by simp [hy])
  rw [Real.norm_eq_abs, Real.norm_eq_abs, add_sub_cancel_left, abs_of_nonneg hy,
    show S + y + x = S + x + y by ring] at h
  rw [show (S + x + y) ^ (-p) - (S + x) ^ (-p) - (S + y) ^ (-p) + S ^ (-p) =
    (S + x + y) ^ (-p) - (S + y) ^ (-p) - ((S + x) ^ (-p) - S ^ (-p)) by ring]
  exact h

/-- Setting one coefficient to zero removes one term of a weighted sum. -/
theorem sum_update_zero_mul (u a : ι → ℝ) [DecidableEq ι] (k : ι) :
    ∑ j, Function.update u k 0 j * a j = ∑ j, u j * a j - u k * a k := by
  have h : ∀ j, Function.update u k 0 j * a j = u j * a j - if j = k then u k * a k else 0 :=
    fun j => by
      by_cases hj : j = k
      · subst hj; simp
      · simp [hj]
  rw [Finset.sum_congr rfl fun j _ => h j, Finset.sum_sub_distrib, Finset.sum_ite_eq']
  simp

/-- A weighted sum whose coefficient at `k` vanishes does not depend on the `k`-th coordinate. -/
theorem sum_mul_update_of_eq_zero {v : ι → ℝ} [DecidableEq ι] {k : ι} (hv : v k = 0) (a : ι → ℝ)
    (t : ℝ) : ∑ j, v j * Function.update a k t j = ∑ j, v j * a j := by
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hj : j = k
  · subst hj; simp [hv]
  · simp [hj]

/-- Zeroing one entry of `u : ι → [0, 1]` preserves `[0, 1]` bounds and lowers the sum by at most
`1`. -/
lemma update_zero_bounds_and_sum {u : ι → ℝ} [DecidableEq ι] (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    {s : ℝ} (hs : s + 1 ≤ ∑ j, u j) (k : ι) :
    0 ≤ Function.update u k 0 ∧ Function.update u k 0 ≤ 1 ∧
      s ≤ ∑ j, Function.update u k 0 j := by
  refine ⟨fun j => by simp only [Function.update_apply]; split_ifs <;> [exact le_rfl; exact hu0 j],
    fun j => by simp only [Function.update_apply]; split_ifs <;> [exact zero_le_one; exact hu1 j],
    ?_⟩
  have h1 := sum_update_zero_mul u (fun _ => (1 : ℝ)) k
  simp only [mul_one] at h1
  have huk : u k ≤ 1 := hu1 k
  linarith

/-- Zeroing two distinct entries of `u : ι → [0, 1]` preserves `[0, 1]` bounds and lowers the sum
by at most `2`. -/
lemma update_zero_two_bounds_and_sum {u : ι → ℝ} [DecidableEq ι] (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    {s : ℝ} (hs : s + 2 ≤ ∑ j, u j) {k l : ι} (hkl : k ≠ l) :
    let v := Function.update (Function.update u k 0) l 0
    v k = 0 ∧ v l = 0 ∧ 0 ≤ v ∧ v ≤ 1 ∧ s ≤ ∑ j, v j := by
  intro v
  have ⟨h0k, h1k, hsk⟩ := update_zero_bounds_and_sum hu0 hu1 (s := s + 1) (by linarith) k
  have ⟨h0l, h1l, hsl⟩ := update_zero_bounds_and_sum h0k h1k (s := s) (by linarith) l
  exact ⟨by simp [v, Function.update_of_ne hkl], by simp [v], h0l, h1l, hsl⟩

/-! ### Second moments -/

/-- **Second moment of an independent weighted sum** (corrected Talagrand (7.40)). For pairwise
independent square-integrable `ε k` and real coefficients `x k`,
`E (∑ x_k ε_k)² = ∑ x_k² Var ε_k + (∑ x_k E ε_k)²`. -/
theorem integral_sq_sum_mul_eq [IsProbabilityMeasure P]
    (hind : Pairwise fun k l => IndepFun (ε k) (ε l) P)
    (hL2 : ∀ k, MemLp (ε k) 2 P) (x : ι → ℝ) :
    ∫ ω, (∑ k, x k * ε k ω) ^ 2 ∂P =
      ∑ k, x k ^ 2 * Var[ε k; P] + (∑ k, x k * ∫ ω, ε k ω ∂P) ^ 2 := by
  set X : ι → Ω → ℝ := fun k ω => x k * ε k ω with hX
  have hXL2 : ∀ k, MemLp (X k) 2 P := fun k => (hL2 k).const_mul (x k)
  have hZ : MemLp (∑ k, X k) 2 P := memLp_finsetSum' _ fun k _ => hXL2 k
  have hvar : Var[∑ k, X k; P] = ∑ k, x k ^ 2 * Var[ε k; P] := by
    rw [IndepFun.variance_sum (fun k _ => hXL2 k) fun k _ l _ hkl =>
      (hind hkl).comp (measurable_const.mul measurable_id) (measurable_const.mul measurable_id)]
    exact Finset.sum_congr rfl fun k _ => variance_const_mul _ _ _
  have hmean : ∫ ω, (∑ k, X k) ω ∂P = ∑ k, x k * ∫ ω, ε k ω ∂P := by
    simp only [Finset.sum_apply]
    rw [integral_finsetSum _ fun k _ => (hXL2 k).integrable one_le_two]
    exact Finset.sum_congr rfl fun k _ => integral_const_mul _ _
  have h := variance_eq_sub hZ
  rw [hvar, hmean] at h
  rw [h, sub_add_cancel]
  simp [hX, Pi.pow_apply, Finset.sum_apply]

/-- **Second moment of an independent weighted sum, common mean.** If every `ε k` has mean `m`
and variance at most `v`, then `E (∑ x_k ε_k)² ≤ v ∑ x_k² + m² (∑ x_k)²`. -/
theorem integral_sq_sum_mul_le [IsProbabilityMeasure P]
    (hind : Pairwise fun k l => IndepFun (ε k) (ε l) P)
    (hL2 : ∀ k, MemLp (ε k) 2 P) {m v : ℝ} (hm : ∀ k, ∫ ω, ε k ω ∂P = m)
    (hv : ∀ k, Var[ε k; P] ≤ v) (x : ι → ℝ) :
    ∫ ω, (∑ k, x k * ε k ω) ^ 2 ∂P ≤ v * ∑ k, x k ^ 2 + m ^ 2 * (∑ k, x k) ^ 2 := by
  rw [integral_sq_sum_mul_eq hind hL2]
  simp_rw [hm, ← Finset.sum_mul]
  have h : ∑ k, x k ^ 2 * Var[ε k; P] ≤ v * ∑ k, x k ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun k _ => by
      rw [mul_comm v]; exact mul_le_mul_of_nonneg_left (hv k) (sq_nonneg _)
  rw [mul_pow, mul_comm ((∑ k, x k) ^ 2)]
  linarith

/-- **Lemma 7.5.3, (7.64).** For pairwise independent square-integrable weights `ε k ≥ 0` with
common mean `m` and variance at most `v`, and coefficients `w, w' ≥ 0`,
`E (1/(1 + ∑ ε w) - 1/(1 + ∑ ε w'))² ≤ v ∑ (w - w')² + m² (∑ (w - w'))²`. The book's
`2/(β² N) ∑ (w - w')²` follows for the uniform-cost law when `β ≤ 2`. -/
theorem integral_sq_inv_one_add_sub_le [IsProbabilityMeasure P]
    (hind : Pairwise fun k l => IndepFun (ε k) (ε l) P)
    (hL2 : ∀ k, MemLp (ε k) 2 P) (hε0 : ∀ k, 0 ≤ᵐ[P] ε k) {m v : ℝ}
    (hm : ∀ k, ∫ ω, ε k ω ∂P = m) (hv : ∀ k, Var[ε k; P] ≤ v) {w w' : ι → ℝ} (hw : 0 ≤ w)
    (hw' : 0 ≤ w') :
    ∫ ω, (1 / (1 + ∑ k, ε k ω * w k) - 1 / (1 + ∑ k, ε k ω * w' k)) ^ 2 ∂P ≤
      v * ∑ k, (w k - w' k) ^ 2 + m ^ 2 * (∑ k, (w k - w' k)) ^ 2 := by
  have hsq := integral_sq_sum_mul_le hind hL2 hm hv (w - w')
  simp only [Pi.sub_apply] at hsq
  have hint : Integrable (fun ω => (∑ k, (w k - w' k) * ε k ω) ^ 2) P :=
    (memLp_finsetSum _ fun k _ => (hL2 k).const_mul (w k - w' k)).integrable_sq
  have h0 : ∀ᵐ ω ∂P, ∀ k, 0 ≤ ε k ω := ae_all_iff.2 hε0
  have hbound : ∀ᵐ ω ∂P, (1 / (1 + ∑ k, ε k ω * w k) - 1 / (1 + ∑ k, ε k ω * w' k)) ^ 2 ≤
      (∑ k, (w k - w' k) * ε k ω) ^ 2 := by
    filter_upwards [h0] with ω hω
    have hA : 0 ≤ ∑ k, ε k ω * w k := Finset.sum_nonneg fun k _ => mul_nonneg (hω k) (hw k)
    have hB : 0 ≤ ∑ k, ε k ω * w' k := Finset.sum_nonneg fun k _ => mul_nonneg (hω k) (hw' k)
    have hdiff : 1 / (1 + ∑ k, ε k ω * w k) - 1 / (1 + ∑ k, ε k ω * w' k) =
        -(∑ k, (w k - w' k) * ε k ω) / ((1 + ∑ k, ε k ω * w k) * (1 + ∑ k, ε k ω * w' k)) := by
      have h1 : ∑ k, (w k - w' k) * ε k ω = ∑ k, ε k ω * w k - ∑ k, ε k ω * w' k := by
        rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun k _ => by ring
      rw [h1]
      field_simp
      ring
    rw [hdiff, div_pow, neg_sq]
    refine div_le_self (sq_nonneg _) ?_
    nlinarith [mul_nonneg hA hB]
  refine (integral_mono_ae ?_ hint hbound).trans hsq
  refine Integrable.mono' (integrable_const (1 : ℝ)) ?_ ?_
  · exact (((aemeasurable_const.add (Finset.aemeasurable_fun_sum _ fun k _ =>
      ((hL2 k).aestronglyMeasurable.aemeasurable.mul_const _))).inv.const_mul 1).sub
      ((aemeasurable_const.add (Finset.aemeasurable_fun_sum _ fun k _ =>
      ((hL2 k).aestronglyMeasurable.aemeasurable.mul_const _))).inv.const_mul 1)).pow_const
      _ |>.aestronglyMeasurable
  · filter_upwards [h0] with ω hω
    have hA : 0 ≤ ∑ k, ε k ω * w k := Finset.sum_nonneg fun k _ => mul_nonneg (hω k) (hw k)
    have hB : 0 ≤ ∑ k, ε k ω * w' k := Finset.sum_nonneg fun k _ => mul_nonneg (hω k) (hw' k)
    have h1 : 0 ≤ 1 / (1 + ∑ k, ε k ω * w k) := by positivity
    have h2 : 1 / (1 + ∑ k, ε k ω * w k) ≤ 1 := by
      rw [div_le_one (by linarith)]; linarith
    have h3 : 0 ≤ 1 / (1 + ∑ k, ε k ω * w' k) := by positivity
    have h4 : 1 / (1 + ∑ k, ε k ω * w' k) ≤ 1 := by
      rw [div_le_one (by linarith)]; linarith
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    nlinarith

/-! ### Laplace transforms and negative moments -/

/-- **Laplace product bound** (Talagrand (7.56)). For independent weights `ε k ≥ 0`, coefficients
`0 ≤ u k ≤ 1` and `t ≥ 0`, `E e^{-t ∑ u ε} ≤ ∏ (E e^{-t ε_k})^{u_k}`: independence and Jensen's
inequality for the concave `y ↦ y^{u_k}`. -/
theorem mgf_neg_sum_mul_le_prod (hind : iIndepFun ε P) (hm : ∀ k, AEMeasurable (ε k) P)
    (hε0 : ∀ k, 0 ≤ᵐ[P] ε k) {u : ι → ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) {t : ℝ} (ht : 0 ≤ t) :
    mgf (fun ω => ∑ k, u k * ε k ω) P (-t) ≤ ∏ k, mgf (ε k) P (-t) ^ u k := by
  have : IsProbabilityMeasure P := hind.isProbabilityMeasure
  have hprod :=
    (hind.comp (fun k y => u k * y) fun k => measurable_const.mul measurable_id).mgf_sum₀
      (fun k => (hm k).const_mul _) Finset.univ (t := -t)
  have hsum : (∑ k, (fun k y => u k * y) k ∘ ε k) = fun ω => ∑ k, u k * ε k ω := by
    funext ω; simp [Finset.sum_apply]
  rw [hsum] at hprod
  rw [hprod]
  refine Finset.prod_le_prod₀ (fun k _ => mgf_nonneg) fun k _ => ?_
  have hJ := integral_rpow_le_rpow_integral (hu0 k) (hu1 k)
    (ae_of_all P fun ω => (exp_pos (-t * ε k ω)).le)
    (integrable_exp_neg_mul_of_ae_nonneg (hm k) (hε0 k) ht)
  refine le_of_eq_of_le ?_ hJ.2
  simp only [mgf, Function.comp_apply]
  exact integral_congr_ae (ae_of_all _ fun ω => by
    simp only
    rw [← exp_mul]; ring_nf)

/-- **Laplace bound for a weighted sum** (Talagrand (7.56), general weight laws). If every
weight `ε k ≥ 0` satisfies `E e^{-t ε_k} ≤ t^{-θ}` for `t ≥ 1`, and `0 ≤ u ≤ 1` with
`s ≤ ∑ u`, then `E e^{-t ∑ u ε} ≤ t^{-θ s}` for `t ≥ 1`. -/
theorem mgf_neg_sum_mul_le_rpow (hind : iIndepFun ε P) (hm : ∀ k, AEMeasurable (ε k) P)
    (hε0 : ∀ k, 0 ≤ᵐ[P] ε k) {θ : ℝ} (hθ : 0 ≤ θ)
    (hL : ∀ k, ∀ t, 1 ≤ t → mgf (ε k) P (-t) ≤ t ^ (-θ)) {u : ι → ℝ} (hu0 : 0 ≤ u)
    (hu1 : u ≤ 1) {s : ℝ} (hs : s ≤ ∑ k, u k) {t : ℝ} (ht : 1 ≤ t) :
    mgf (fun ω => ∑ k, u k * ε k ω) P (-t) ≤ t ^ (-(θ * s)) := by
  have ht0 : 0 < t := zero_lt_one.trans_le ht
  refine (mgf_neg_sum_mul_le_prod hind hm hε0 hu0 hu1 ht0.le).trans ?_
  calc ∏ k, mgf (ε k) P (-t) ^ u k ≤ ∏ k, (t ^ (-θ)) ^ u k :=
        Finset.prod_le_prod₀ (fun k _ => rpow_nonneg mgf_nonneg _) fun k _ =>
          rpow_le_rpow mgf_nonneg (hL k t ht) (hu0 k)
    _ = t ^ (-(θ * ∑ k, u k)) := by
        simp_rw [← rpow_mul ht0.le]
        rw [← rpow_sum_of_pos ht0, Finset.mul_sum, ← Finset.sum_neg_distrib]
        congr 1; exact Finset.sum_congr rfl fun k _ => by ring
    _ ≤ t ^ (-(θ * s)) :=
        rpow_le_rpow_of_exponent_le ht (by nlinarith)

/-- **Negative moments of a weighted sum** (Talagrand, Lemma 7.4.8, general weight laws). If every
weight `ε k ≥ 0` satisfies `E e^{-t ε_k} ≤ t^{-θ}` for `t ≥ 1`, and `0 ≤ u ≤ 1` with `s ≤ ∑ u`,
then for every real `0 < k < θ s`, `(∑ u ε)^{-k}` is integrable and
`E (∑ u ε)^{-k} ≤ (e / (θ s))^k · θ s / (θ s - k)`. -/
theorem integrable_rpow_neg_sum_mul (hind : iIndepFun ε P) (hm : ∀ k, AEMeasurable (ε k) P)
    (hε0 : ∀ k, 0 ≤ᵐ[P] ε k) {θ : ℝ} (hθ : 0 ≤ θ)
    (hL : ∀ k, ∀ t, 1 ≤ t → mgf (ε k) P (-t) ≤ t ^ (-θ)) {u : ι → ℝ} (hu0 : 0 ≤ u)
    (hu1 : u ≤ 1) {s : ℝ} (hs : s ≤ ∑ k, u k) {q : ℝ} (hq : 0 < q) (hqs : q < θ * s) :
    Integrable (fun ω => (∑ k, u k * ε k ω) ^ (-q)) P ∧
      ∫ ω, (∑ k, u k * ε k ω) ^ (-q) ∂P ≤ (exp 1 / (θ * s)) ^ q * (θ * s / (θ * s - q)) := by
  have : IsProbabilityMeasure P := hind.isProbabilityMeasure
  refine integrable_rpow_neg_of_mgf_neg_le
    (Finset.aemeasurable_fun_sum _ fun k _ => (hm k).const_mul _) ?_
    (fun t ht => mgf_neg_sum_mul_le_rpow hind hm hε0 hθ hL hu0 hu1 hs ht) hq hqs
  filter_upwards [ae_all_iff.2 hε0] with ω hω
  exact Finset.sum_nonneg fun k _ => mul_nonneg (hu0 k) (hω k)

/-- Under the hypotheses of `integrable_rpow_neg_sum_mul`, the weighted sum is positive almost
surely. -/
theorem ae_pos_sum_mul (hind : iIndepFun ε P) (hm : ∀ k, AEMeasurable (ε k) P)
    (hε0 : ∀ k, 0 ≤ᵐ[P] ε k) {θ : ℝ} (hθ : 0 ≤ θ)
    (hL : ∀ k, ∀ t, 1 ≤ t → mgf (ε k) P (-t) ≤ t ^ (-θ)) {u : ι → ℝ} (hu0 : 0 ≤ u)
    (hu1 : u ≤ 1) {s : ℝ} (hs : s ≤ ∑ k, u k) (hθs : 0 < θ * s) :
    ∀ᵐ ω ∂P, 0 < ∑ k, u k * ε k ω := by
  have : IsProbabilityMeasure P := hind.isProbabilityMeasure
  refine ae_pos_of_mgf_neg_le (Finset.aemeasurable_fun_sum _ fun k _ => (hm k).const_mul _) ?_
    hθs fun t ht => mgf_neg_sum_mul_le_rpow hind hm hε0 hθ hL hu0 hu1 hs ht
  filter_upwards [ae_all_iff.2 hε0] with ω hω
  exact Finset.sum_nonneg fun k _ => mul_nonneg (hu0 k) (hω k)

/-! ### Proposition 7.4.5: independent identically distributed weights -/

section IID

variable {ρ : Measure ℝ} [IsProbabilityMeasure ρ]

/-- **Integrating out one coordinate of a product measure.** If `g` does not depend on the
`i`-th coordinate, then `∫ f (x i) * g x = (∫ f) * ∫ g` under `Measure.pi fun _ => μ`. -/
theorem _root_.MeasureTheory.integral_pi_mul_of_update_eq [DecidableEq ι] {α : Type*}
    [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ] (i : ι) (f : α → ℝ)
    {g : (ι → α) → ℝ}
    (hg : ∀ x t, g (Function.update x i t) = g x)
    (hint : Integrable (fun x => f (x i) * g x) (Measure.pi fun _ : ι => μ)) :
    ∫ x, f (x i) * g x ∂(Measure.pi fun _ : ι => μ) =
      (∫ t, f t ∂μ) * ∫ x, g x ∂(Measure.pi fun _ : ι => μ) := by
  rw [MeasureTheory.integral_pi_integrate_out_replica_of_integrable μ i (fun x t => f t * g x)
    (fun x s t => by simp only [hg]) hint]
  simp_rw [integral_mul_const]
  exact integral_const_mul _ _

/-- **Integrating out one coordinate, `lintegral` form.** If `g` does not depend on coordinate
`k`, then `∫⁻ x, f (x k) * g x = (∫⁻ y, f y ∂ν) * ∫⁻ x, g x` under `Measure.pi fun _ => ν`. -/
theorem _root_.MeasureTheory.lintegral_pi_mul_of_update_eq [DecidableEq ι]
    (ν : Measure Ω) [IsProbabilityMeasure ν] (k : ι)
    {f : Ω → ℝ≥0∞} (hf : Measurable f) {g : (ι → Ω) → ℝ≥0∞} (hg : Measurable g)
    (hupd : ∀ x y, g (Function.update x k y) = g x) :
    ∫⁻ x, f (x k) * g x ∂(Measure.pi fun _ : ι => ν) =
      (∫⁻ y, f y ∂ν) * ∫⁻ x, g x ∂(Measure.pi fun _ : ι => ν) := by
  set P := Measure.pi fun _ : ι => ν
  have hmp := measurePreserving_update_pi (fun _ : ι => ν) k
  have hfg : Measurable (fun x : ι → Ω => f (x k) * g x) :=
    (hf.comp (measurable_pi_apply k)).mul hg
  rw [← hmp.lintegral_comp hfg,
    lintegral_prod (f := fun p : (ι → Ω) × Ω => f (Function.update p.1 k p.2 k) *
      g (Function.update p.1 k p.2)) (hfg.comp hmp.measurable).aemeasurable]
  have hinner : ∀ x : ι → Ω, ∫⁻ y, f (Function.update x k y k) * g (Function.update x k y) ∂ν =
      (∫⁻ y, f y ∂ν) * g x := fun x => by
    simp_rw [Function.update_self, hupd]
    exact lintegral_mul_const (g x) hf
  simp_rw [hinner]
  exact lintegral_const_mul _ hg

/-- Generic diagonal + off-diagonal second-moment bound for `(∑_k D (x k))^2 / (S x ^ 2 * S' x ^ 2)`
under an independent product measure `P = Measure.pi (fun _ : ι => ν)`.
Suppose `0 ≤ D` a.e. with `D, D^2 ∈ L^1(ν)`, and `S, S'` have lower bounds `S_k, S'_k`
(independent of coordinate `k`) and `S_{kl}, S'_{kl}` (independent of coordinates `k ≠ l`) with
`E [S_k^{-4}], E [S'_k^{-4}], E [S_{kl}^{-4}], E [S'_{kl}^{-4}] ≤ M4`.
Then
`∫⁻ x, ENNReal.ofReal ((∑ k, D (x k)) ^ 2 / (S x ^ 2 * S' x ^ 2)) ∂P ≤
  ENNReal.ofReal (|ι| * (∫ D^2 dν) * M4 + |ι|^2 * (∫ D dν)^2 * M4)`.

In Talagrand's Section 7.6 this handles both Proposition 7.6.7 (repaired term I) and
Proposition 7.6.8. -/
theorem lintegral_sq_sum_div_sq_mul_sq_le_of_indep [DecidableEq ι]
    (ν : Measure Ω) [IsProbabilityMeasure ν]
    (D : Ω → ℝ) (hDm : Measurable D) (hD0 : ∀ᵐ y ∂ν, 0 ≤ D y)
    (hD1 : Integrable D ν) (hD2 : Integrable (fun y => D y ^ 2) ν)
    (S S' : (ι → Ω) → ℝ)
    {M4 : ℝ} (hM4 : 0 ≤ M4)
    (h1 : ∀ k : ι, ∃ (Sk Sk' : (ι → Ω) → ℝ),
      Measurable Sk ∧ Measurable Sk' ∧
      (∀ x y, Sk (Function.update x k y) = Sk x) ∧
      (∀ x y, Sk' (Function.update x k y) = Sk' x) ∧
      (∀ᵐ x ∂(Measure.pi fun _ : ι => ν), 0 < Sk x ∧ Sk x ≤ S x ∧ 0 < Sk' x ∧ Sk' x ≤ S' x) ∧
      Integrable (fun x => Sk x ^ (-4 : ℝ)) (Measure.pi fun _ : ι => ν) ∧
      Integrable (fun x => Sk' x ^ (-4 : ℝ)) (Measure.pi fun _ : ι => ν) ∧
      ∫ x, Sk x ^ (-4 : ℝ) ∂(Measure.pi fun _ : ι => ν) ≤ M4 ∧
      ∫ x, Sk' x ^ (-4 : ℝ) ∂(Measure.pi fun _ : ι => ν) ≤ M4)
    (h2 : ∀ k l : ι, k ≠ l → ∃ (Skl Skl' : (ι → Ω) → ℝ),
      Measurable Skl ∧ Measurable Skl' ∧
      (∀ x y, Skl (Function.update x k y) = Skl x) ∧
      (∀ x y, Skl (Function.update x l y) = Skl x) ∧
      (∀ x y, Skl' (Function.update x k y) = Skl' x) ∧
      (∀ x y, Skl' (Function.update x l y) = Skl' x) ∧
      (∀ᵐ x ∂(Measure.pi fun _ : ι => ν),
        0 < Skl x ∧ Skl x ≤ S x ∧ 0 < Skl' x ∧ Skl' x ≤ S' x) ∧
      Integrable (fun x => Skl x ^ (-4 : ℝ)) (Measure.pi fun _ : ι => ν) ∧
      Integrable (fun x => Skl' x ^ (-4 : ℝ)) (Measure.pi fun _ : ι => ν) ∧
      ∫ x, Skl x ^ (-4 : ℝ) ∂(Measure.pi fun _ : ι => ν) ≤ M4 ∧
      ∫ x, Skl' x ^ (-4 : ℝ) ∂(Measure.pi fun _ : ι => ν) ≤ M4) :
    let P := Measure.pi fun _ : ι => ν
    ∫⁻ x, ENNReal.ofReal ((∑ k : ι, D (x k)) ^ 2 / (S x ^ 2 * S' x ^ 2)) ∂P ≤
      ENNReal.ofReal ((Fintype.card ι : ℝ) * (∫ y, D y ^ 2 ∂ν) * M4 +
        (Fintype.card ι : ℝ) ^ 2 * (∫ y, D y ∂ν) ^ 2 * M4) := by
  intro P
  have hD0_pi : ∀ᵐ x ∂P, ∀ k : ι, 0 ≤ D (x k) := by
    rw [ae_all_iff]
    intro k
    exact (measurePreserving_eval (fun _ : ι => ν) k).quasiMeasurePreserving.ae hD0
  -- Helper: `1 / (a^2 * b^2) ≤ (a^{-4} + b^{-4}) / 2` for `a, b > 0`
  have hAMGM : ∀ {a b : ℝ}, 0 < a → 0 < b →
      (a ^ 2 * b ^ 2)⁻¹ ≤ (a ^ (-4 : ℝ) + b ^ (-4 : ℝ)) / 2 := fun {a b} ha hb => by
    have ha4 : a ^ (-4 : ℝ) = (a ^ 2)⁻¹ ^ 2 := by
      rw [rpow_neg ha.le, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, rpow_natCast, inv_pow]; ring
    have hb4 : b ^ (-4 : ℝ) = (b ^ 2)⁻¹ ^ 2 := by
      rw [rpow_neg hb.le, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, rpow_natCast, inv_pow]; ring
    rw [ha4, hb4, mul_inv]
    nlinarith [sq_nonneg ((a ^ 2)⁻¹ - (b ^ 2)⁻¹)]
  -- Helper: bound `∫⁻ x, ENNReal.ofReal ((A x ^ (-4) + B x ^ (-4)) / 2) ∂P ≤ ENNReal.ofReal M4`
  have hM4_bound : ∀ {A B : (ι → Ω) → ℝ},
      (∀ᵐ x ∂P, 0 < A x ∧ 0 < B x) →
      Integrable (fun x => A x ^ (-4 : ℝ)) P →
      Integrable (fun x => B x ^ (-4 : ℝ)) P →
      ∫ x, A x ^ (-4 : ℝ) ∂P ≤ M4 → ∫ x, B x ^ (-4 : ℝ) ∂P ≤ M4 →
      ∫⁻ x, ENNReal.ofReal ((A x ^ (-4 : ℝ) + B x ^ (-4 : ℝ)) / 2) ∂P ≤ ENNReal.ofReal M4 := by
    intro A B hpos hAint hBint hAle hBle
    have hsum_int : Integrable (fun x => (A x ^ (-4 : ℝ) + B x ^ (-4 : ℝ)) / 2) P :=
      (hAint.add hBint).div_const 2
    have hnn : ∀ᵐ x ∂P, 0 ≤ (A x ^ (-4 : ℝ) + B x ^ (-4 : ℝ)) / 2 :=
      hpos.mono fun x ⟨ha, hb⟩ => by positivity
    rw [← ofReal_integral_eq_lintegral_ofReal hsum_int hnn]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [integral_div, integral_add hAint hBint]
    linarith
  -- Choose a measurable upper bound `G k l` for each term `D (x k) * D (x l) / (S^2 S'^2)`
  have hterm : ∀ k l : ι, ∃ G : (ι → Ω) → ℝ≥0∞,
      Measurable G ∧
      (∀ᵐ x ∂P, ENNReal.ofReal (D (x k) * D (x l) / (S x ^ 2 * S' x ^ 2)) ≤ G x) ∧
      ∫⁻ x, G x ∂P ≤ if k = l then ENNReal.ofReal ((∫ y, D y ^ 2 ∂ν) * M4)
        else ENNReal.ofReal ((∫ y, D y ∂ν) ^ 2 * M4) := by
    intro k l
    by_cases hkl : k = l
    · subst hkl
      obtain ⟨Sk, Sk', hSkm, hSk'm, hSk_u, hSk'_u, hSk_ae, hSk_int, hSk'_int, hSk_le, hSk'_le⟩ :=
        h1 k
      let g : (ι → Ω) → ℝ≥0∞ := fun x =>
        ENNReal.ofReal ((Sk x ^ (-4 : ℝ) + Sk' x ^ (-4 : ℝ)) / 2)
      have hgm : Measurable g :=
        (((hSkm.pow_const (-4 : ℝ)).add (hSk'm.pow_const (-4 : ℝ))).div_const 2).ennreal_ofReal
      refine ⟨fun x => ENNReal.ofReal (D (x k) ^ 2) * g x,
        ((hDm.comp (measurable_pi_apply k)).pow_const 2).ennreal_ofReal.mul hgm, ?_, ?_⟩
      · filter_upwards [hD0_pi, hSk_ae] with x hD ⟨hSk0, hSkS, hSk'0, hSk'S⟩
        rw [← ENNReal.ofReal_mul (sq_nonneg _)]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [← sq (D (x k)), div_eq_mul_inv]
        refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
        have hS2 : Sk x ^ 2 * Sk' x ^ 2 ≤ S x ^ 2 * S' x ^ 2 :=
          mul_le_mul (pow_le_pow_left₀ hSk0.le hSkS 2) (pow_le_pow_left₀ hSk'0.le hSk'S 2)
            (sq_nonneg _) (sq_nonneg _)
        exact (inv_anti₀ (by positivity) hS2).trans (hAMGM hSk0 hSk'0)
      · simp only [↓reduceIte]
        rw [lintegral_pi_mul_of_update_eq ν k (hDm.pow_const 2).ennreal_ofReal hgm
          (fun x y => by simp only [g, hSk_u, hSk'_u])]
        rw [← ofReal_integral_eq_lintegral_ofReal hD2
          (Filter.Eventually.of_forall fun _ => sq_nonneg _),
          ENNReal.ofReal_mul (integral_nonneg fun _ => sq_nonneg _)]
        exact mul_le_mul_right (hM4_bound (hSk_ae.mono fun _ h => ⟨h.1, h.2.2.1⟩)
          hSk_int hSk'_int hSk_le hSk'_le) _
    · obtain ⟨Skl, Skl', hSklm, hSkl'm, hSkl_uk, hSkl_ul, hSkl'_uk, hSkl'_ul, hSkl_ae,
        hSkl_int, hSkl'_int, hSkl_le, hSkl'_le⟩ := h2 k l hkl
      let g : (ι → Ω) → ℝ≥0∞ := fun x =>
        ENNReal.ofReal ((Skl x ^ (-4 : ℝ) + Skl' x ^ (-4 : ℝ)) / 2)
      have hgm : Measurable g :=
        (((hSklm.pow_const (-4 : ℝ)).add (hSkl'm.pow_const (-4 : ℝ))).div_const 2).ennreal_ofReal
      refine ⟨fun x => ENNReal.ofReal (D (x k)) * (ENNReal.ofReal (D (x l)) * g x),
        (hDm.comp (measurable_pi_apply k)).ennreal_ofReal.mul
          ((hDm.comp (measurable_pi_apply l)).ennreal_ofReal.mul hgm), ?_, ?_⟩
      · filter_upwards [hD0_pi, hSkl_ae] with x hD ⟨hS0, hSS, hS'0, hS'S⟩
        rw [← mul_assoc, ← ENNReal.ofReal_mul (hD k),
          ← ENNReal.ofReal_mul (mul_nonneg (hD k) (hD l))]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [div_eq_mul_inv]
        refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (hD k) (hD l))
        have hS2 : Skl x ^ 2 * Skl' x ^ 2 ≤ S x ^ 2 * S' x ^ 2 :=
          mul_le_mul (pow_le_pow_left₀ hS0.le hSS 2) (pow_le_pow_left₀ hS'0.le hS'S 2)
            (sq_nonneg _) (sq_nonneg _)
        exact (inv_anti₀ (by positivity) hS2).trans (hAMGM hS0 hS'0)
      · simp only [hkl, ↓reduceIte]
        rw [lintegral_pi_mul_of_update_eq ν k hDm.ennreal_ofReal
          (g := fun x => ENNReal.ofReal (D (x l)) * g x)
          ((hDm.comp (measurable_pi_apply l)).ennreal_ofReal.mul hgm)
          (fun x y => by
            dsimp only [g]; rw [Function.update_of_ne (Ne.symm hkl), hSkl_uk, hSkl'_uk]),
          lintegral_pi_mul_of_update_eq ν l hDm.ennreal_ofReal hgm
          (fun x y => by dsimp only [g]; rw [hSkl_ul, hSkl'_ul])]
        rw [← ofReal_integral_eq_lintegral_ofReal hD1 hD0]
        have hED0 : 0 ≤ ∫ y, D y ∂ν := integral_nonneg_of_ae hD0
        rw [ENNReal.ofReal_mul (sq_nonneg _), ENNReal.ofReal_pow hED0, sq, mul_assoc]
        exact mul_le_mul_right (mul_le_mul_right
          (hM4_bound (hSkl_ae.mono fun _ h => ⟨h.1, h.2.2.1⟩)
            hSkl_int hSkl'_int hSkl_le hSkl'_le) _) _
  choose G hGm hGae hGle using hterm
  have hpt : ∀ᵐ x ∂P,
      ENNReal.ofReal ((∑ k : ι, D (x k)) ^ 2 / (S x ^ 2 * S' x ^ 2)) ≤
        ∑ k : ι, ∑ l : ι, G k l x := by
    have hall : ∀ᵐ x ∂P, ∀ k l : ι,
        ENNReal.ofReal (D (x k) * D (x l) / (S x ^ 2 * S' x ^ 2)) ≤ G k l x := by
      rw [ae_all_iff]; intro k; rw [ae_all_iff]; intro l; exact hGae k l
    filter_upwards [hD0_pi, hall] with x hD hG
    rw [sq, sum_mul_sum, sum_div]
    have hsum_eq : (∑ k : ι, ∑ l : ι, D (x k) * D (x l)) / (S x ^ 2 * S' x ^ 2) =
        ∑ k : ι, ∑ l : ι, D (x k) * D (x l) / (S x ^ 2 * S' x ^ 2) := by
      rw [sum_div]; exact sum_congr rfl fun k _ => sum_div _ _ _
    rw [← sum_div, hsum_eq,
      ENNReal.ofReal_sum_of_nonneg fun k _ => sum_nonneg fun l _ =>
        div_nonneg (mul_nonneg (hD k) (hD l)) (by positivity)]
    refine sum_le_sum fun k _ => ?_
    rw [ENNReal.ofReal_sum_of_nonneg fun l _ =>
      div_nonneg (mul_nonneg (hD k) (hD l)) (by positivity)]
    exact sum_le_sum fun l _ => hG k l
  refine (lintegral_mono_ae hpt).trans ?_
  rw [lintegral_finsetSum _ fun k _ => Finset.measurable_sum _ fun l _ => hGm k l]
  have hsum_le : ∑ k : ι, ∫⁻ x, ∑ l : ι, G k l x ∂P ≤
      ∑ k : ι, ∑ l : ι,
        (if k = l then ENNReal.ofReal ((∫ y, D y ^ 2 ∂ν) * M4)
          else ENNReal.ofReal ((∫ y, D y ∂ν) ^ 2 * M4)) := by
    refine sum_le_sum fun k _ => ?_
    rw [lintegral_finsetSum _ fun l _ => hGm k l]
    exact sum_le_sum fun l _ => hGle k l
  refine hsum_le.trans ?_
  -- Split `if k = l` into diagonal (`card ι` terms) + off-diagonal (`≤ (card ι)^2` terms)
  have hsplit : ∀ k : ι,
      ∑ l : ι, (if k = l then ENNReal.ofReal ((∫ y, D y ^ 2 ∂ν) * M4)
        else ENNReal.ofReal ((∫ y, D y ∂ν) ^ 2 * M4)) ≤
        ENNReal.ofReal ((∫ y, D y ^ 2 ∂ν) * M4) +
          (Fintype.card ι : ℝ≥0∞) * ENNReal.ofReal ((∫ y, D y ∂ν) ^ 2 * M4) := fun k => by
    calc ∑ l : ι, (if k = l then ENNReal.ofReal ((∫ y, D y ^ 2 ∂ν) * M4)
            else ENNReal.ofReal ((∫ y, D y ∂ν) ^ 2 * M4))
        ≤ ∑ l : ι, ((if k = l then ENNReal.ofReal ((∫ y, D y ^ 2 ∂ν) * M4) else 0) +
            ENNReal.ofReal ((∫ y, D y ∂ν) ^ 2 * M4)) :=
          sum_le_sum fun l _ => by split_ifs <;> simp
      _ = ENNReal.ofReal ((∫ y, D y ^ 2 ∂ν) * M4) +
            (Fintype.card ι : ℝ≥0∞) * ENNReal.ofReal ((∫ y, D y ∂ν) ^ 2 * M4) := by
          rw [sum_add_distrib, sum_ite_eq, ite_eq_left (Finset.mem_univ k), sum_const, card_univ,
            nsmul_eq_mul]
  refine (sum_le_sum fun k _ => hsplit k).trans ?_
  rw [sum_add_distrib, sum_const, sum_const, card_univ, nsmul_eq_mul, nsmul_eq_mul, ← mul_assoc]
  have h1nn : 0 ≤ (Fintype.card ι : ℝ) * (∫ y, D y ^ 2 ∂ν) * M4 :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (integral_nonneg fun _ => sq_nonneg _)) hM4
  have h2nn : 0 ≤ (Fintype.card ι : ℝ) ^ 2 * (∫ y, D y ∂ν) ^ 2 * M4 :=
    mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) hM4
  rw [ENNReal.ofReal_add h1nn h2nn, mul_assoc (Fintype.card ι : ℝ),
    ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
    mul_assoc ((Fintype.card ι : ℝ) ^ 2),
    ENNReal.ofReal_mul (sq_nonneg (Fintype.card ι : ℝ)),
    ENNReal.ofReal_pow (Nat.cast_nonneg _), ENNReal.ofReal_natCast, sq (Fintype.card ι : ℝ≥0∞)]

/-- The coordinates of `Measure.pi fun _ => ρ`, for a law `ρ` on `[0, 1]` with
`E e^{-t a} ≤ t^{-θ}` (`t ≥ 1`): weighted sums `∑ v a` with `0 ≤ v ≤ 1` and `s ≤ ∑ v` are positive
almost surely, and for `0 < q` with `2 q ≤ θ s`, `E (∑ v a)^{-q} ≤ 2 (e / (θ s))^q`. -/
theorem integral_rpow_neg_sum_mul_pi_le (h01 : ∀ᵐ t ∂ρ, t ∈ Icc (0 : ℝ) 1) {θ : ℝ}
    (hθ : 0 ≤ θ) (hL : ∀ t, 1 ≤ t → ∫ x, exp (-(t * x)) ∂ρ ≤ t ^ (-θ)) {v : ι → ℝ} (hv0 : 0 ≤ v)
    (hv1 : v ≤ 1) {s : ℝ} (hs : s ≤ ∑ k, v k) {q : ℝ} (hq : 0 < q) (hqs : 2 * q ≤ θ * s) :
    (∀ᵐ a ∂(Measure.pi fun _ : ι => ρ), 0 < ∑ k, v k * a k) ∧
      Integrable (fun a : ι → ℝ => (∑ k, v k * a k) ^ (-q)) (Measure.pi fun _ : ι => ρ) ∧
      ∫ a, (∑ k, v k * a k) ^ (-q) ∂(Measure.pi fun _ : ι => ρ) ≤ 2 * (exp 1 / (θ * s)) ^ q := by
  have hind : iIndepFun (fun k (a : ι → ℝ) => a k) (Measure.pi fun _ : ι => ρ) :=
    iIndepFun_pi (X := fun _ => id) fun _ => aemeasurable_id
  have hm : ∀ k, AEMeasurable (fun a : ι → ℝ => a k) (Measure.pi fun _ : ι => ρ) :=
    fun k => (measurable_pi_apply k).aemeasurable
  have h0 : ∀ k, 0 ≤ᵐ[Measure.pi fun _ : ι => ρ] fun a : ι → ℝ => a k := fun k =>
    (Measure.tendsto_eval_ae_ae.eventually h01).mono fun a h => h.1
  have hL' : ∀ k, ∀ t, 1 ≤ t → mgf (fun a : ι → ℝ => a k) (Measure.pi fun _ : ι => ρ) (-t) ≤
      t ^ (-θ) := fun k t ht => by
    refine le_of_eq_of_le ?_ (hL t ht)
    simp only [mgf, neg_mul]
    exact integral_comp_eval (μ := fun _ : ι => ρ) (i := k) (f := fun x : ℝ => exp (-(t * x)))
      (by fun_prop)
  have hc : 0 < θ * s := by linarith
  have hqc : q < θ * s := by linarith
  refine ⟨ae_pos_sum_mul hind hm h0 hθ hL' hv0 hv1 hs hc, ?_⟩
  obtain ⟨hint, hle⟩ := integrable_rpow_neg_sum_mul hind hm h0 hθ hL' hv0 hv1 hs hq hqc
  refine ⟨hint, hle.trans ?_⟩
  rw [mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  rw [div_le_iff₀ (by linarith)]
  linarith

/-- Under a law on `[0, 1]`, almost every point of `Measure.pi fun _ => ρ` has all coordinates in
`[0, 1]`. -/
theorem ae_forall_mem_Icc_pi (h01 : ∀ᵐ t ∂ρ, t ∈ Icc (0 : ℝ) 1) :
    ∀ᵐ a ∂(Measure.pi fun _ : ι => ρ), ∀ k, a k ∈ Icc (0 : ℝ) 1 :=
  ae_all_iff.2 fun _ => Measure.tendsto_eval_ae_ae.eventually h01

/-- The mean of a law on `[0, 1]` lies in `[0, 1]`, and its centered second moment is at most its
second moment. -/
theorem integral_mem_Icc_and_integral_sq_sub_le (h01 : ∀ᵐ t ∂ρ, t ∈ Icc (0 : ℝ) 1) :
    ∫ t, t ∂ρ ∈ Icc (0 : ℝ) 1 ∧ ∫ t, (t - ∫ t, t ∂ρ) ^ 2 ∂ρ ≤ ∫ t, t ^ 2 ∂ρ := by
  have hint : Integrable (fun t : ℝ => t) ρ := Integrable.of_bound aestronglyMeasurable_id 1
    (h01.mono fun t h => by rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [h.1, h.2])
  refine ⟨⟨integral_nonneg_of_ae (h01.mono fun t h => h.1), ?_⟩, ?_⟩
  · calc ∫ t, t ∂ρ ≤ ∫ _, (1 : ℝ) ∂ρ :=
          integral_mono_ae hint (integrable_const _) (h01.mono fun t h => h.2)
      _ = 1 := by simp
  · have h1 := variance_le_expectation_sq (μ := ρ) (X := id) aestronglyMeasurable_id
    rw [variance_eq_integral aemeasurable_id] at h1
    simpa using h1

/-- **Lemma 7.5.3 for i.i.d. weights in `[0, 1]`.** Let `ρ` be a law on `[0, 1]` with `E a ≤ m₁` and
`E a² ≤ m₂`. For coefficients `w, w' ≥ 0`,
`E (1/(1 + ∑ a w) - 1/(1 + ∑ a w'))² ≤ m₂ ∑ (w - w')² + m₁² (∑ (w - w'))²`. -/
theorem integral_sq_inv_one_add_sub_pi_le (h01 : ∀ᵐ t ∂ρ, t ∈ Icc (0 : ℝ) 1) {m₁ m₂ : ℝ}
    (hm₁ : ∫ t, t ∂ρ ≤ m₁) (hm₂ : ∫ t, t ^ 2 ∂ρ ≤ m₂) {w w' : ι → ℝ} (hw : 0 ≤ w) (hw' : 0 ≤ w') :
    ∫ a, (1 / (1 + ∑ k, a k * w k) - 1 / (1 + ∑ k, a k * w' k)) ^ 2
        ∂(Measure.pi fun _ : ι => ρ) ≤
      m₂ * ∑ k, (w k - w' k) ^ 2 + m₁ ^ 2 * (∑ k, (w k - w' k)) ^ 2 := by
  obtain ⟨⟨hμ0, -⟩, hvar⟩ := integral_mem_Icc_and_integral_sq_sub_le h01
  have hbox := ae_forall_mem_Icc_pi (ι := ι) h01
  have hmean : ∀ k, ∫ a, a k ∂(Measure.pi fun _ : ι => ρ) = ∫ t, t ∂ρ := fun k =>
    integral_comp_eval (μ := fun _ : ι => ρ) (f := fun t => t) (by fun_prop)
  have hv : ∀ k, Var[fun a : ι → ℝ => a k; Measure.pi fun _ : ι => ρ] ≤ m₂ := fun k => by
    rw [variance_eq_integral (measurable_pi_apply k).aemeasurable, hmean k,
      integral_comp_eval (μ := fun _ : ι => ρ) (f := fun t => (t - ∫ t, t ∂ρ) ^ 2) (by fun_prop)]
    exact hvar.trans hm₂
  have hind : iIndepFun (fun k (a : ι → ℝ) => a k) (Measure.pi fun _ : ι => ρ) :=
    iIndepFun_pi (X := fun _ => id) fun _ => aemeasurable_id
  refine (integral_sq_inv_one_add_sub_le (fun k l hkl => hind.indepFun hkl)
    (fun k => MemLp.of_bound (measurable_pi_apply k).aestronglyMeasurable 1
      (hbox.mono fun a ha => by rw [Real.norm_eq_abs, abs_of_nonneg (ha k).1]; exact (ha k).2))
    (fun k => hbox.mono fun a ha => (ha k).1) hmean hv hw hw').trans ?_
  gcongr

/-- **Diagonal terms of Proposition 7.4.5** (step 4 of the proof in the notes). For a law `ρ` on
`[0, 1]` with `E e^{-t a} ≤ t^{-θ}` (`t ≥ 1`), coefficients `0 ≤ u ≤ 1` with `s + 1 ≤ ∑ u` and
`8 ≤ θ s`, the centered weight `ȧ_k = a_k - E a` satisfies
`E ȧ_k² (∑ u a)^{-4} ≤ E a² · 2 (e / (θ s))^4`. -/
theorem integral_sq_sub_mul_rpow_neg_four_le (h01 : ∀ᵐ t ∂ρ, t ∈ Icc (0 : ℝ) 1) {θ : ℝ}
    (hθ : 0 ≤ θ) (hL : ∀ t, 1 ≤ t → ∫ x, exp (-(t * x)) ∂ρ ≤ t ^ (-θ)) {u : ι → ℝ} (hu0 : 0 ≤ u)
    (hu1 : u ≤ 1) {s : ℝ} (hs : s + 1 ≤ ∑ k, u k) (hθs : 8 ≤ θ * s) (k : ι) :
    Integrable (fun a : ι → ℝ => (a k - ∫ t, t ∂ρ) ^ 2 * (∑ j, u j * a j) ^ (-4 : ℝ))
        (Measure.pi fun _ : ι => ρ) ∧
      ∫ a, (a k - ∫ t, t ∂ρ) ^ 2 * (∑ j, u j * a j) ^ (-4 : ℝ) ∂(Measure.pi fun _ : ι => ρ) ≤
        (∫ t, t ^ 2 ∂ρ) * (2 * (exp 1 / (θ * s)) ^ (4 : ℝ)) := by
  classical
  obtain ⟨⟨hμ0, hμ1⟩, hvar⟩ := integral_mem_Icc_and_integral_sq_sub_le h01
  set μ := ∫ t, t ∂ρ with hμ
  set v := Function.update u k 0 with hv
  have hv0 : 0 ≤ v := fun j => by
    simp only [hv, Function.update_apply]; split_ifs
    · exact le_rfl
    · exact hu0 j
  have hv1 : v ≤ 1 := fun j => by
    simp only [hv, Function.update_apply]; split_ifs
    · exact zero_le_one
    · exact hu1 j
  have hY : ∀ a : ι → ℝ, ∑ j, u j * a j = ∑ j, v j * a j + u k * a k := fun a => by
    rw [hv, sum_update_zero_mul]; ring
  have hsv : s ≤ ∑ j, v j := by
    have h := hY fun _ => 1
    have h1 : u k ≤ 1 := hu1 k
    simp only [mul_one] at h
    linarith
  obtain ⟨hSpos, hSint, hSle⟩ :=
    integral_rpow_neg_sum_mul_pi_le h01 hθ hL hv0 hv1 hsv (q := 4) (by norm_num) (by linarith)
  obtain ⟨-, hYint, -⟩ :=
    integral_rpow_neg_sum_mul_pi_le h01 hθ hL hu0 hu1 (by linarith : s ≤ ∑ j, u j) (q := 4)
      (by norm_num) (by linarith)
  have hbox := ae_forall_mem_Icc_pi (ι := ι) h01
  have hf1 : ∀ᵐ a ∂(Measure.pi fun _ : ι => ρ), ‖(a k - μ) ^ 2‖ ≤ 1 := hbox.mono fun a ha => by
    have := ha k
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    nlinarith [this.1, this.2]
  have hfm : AEStronglyMeasurable (fun a : ι → ℝ => (a k - μ) ^ 2) (Measure.pi fun _ : ι => ρ) :=
    (by fun_prop : Measurable fun a : ι → ℝ => (a k - μ) ^ 2).aestronglyMeasurable
  have hint := hYint.bdd_mul hfm hf1
  refine ⟨hint, ?_⟩
  calc ∫ a, (a k - μ) ^ 2 * (∑ j, u j * a j) ^ (-4 : ℝ) ∂(Measure.pi fun _ : ι => ρ)
      ≤ ∫ a, (a k - μ) ^ 2 * (∑ j, v j * a j) ^ (-4 : ℝ) ∂(Measure.pi fun _ : ι => ρ) := by
        refine integral_mono_ae hint (hSint.bdd_mul hfm hf1) ?_
        filter_upwards [hbox, hSpos] with a ha hpos
        refine mul_le_mul_of_nonneg_left (rpow_le_rpow_of_nonpos hpos ?_ (by norm_num))
          (sq_nonneg _)
        rw [hY]; linarith [mul_nonneg (hu0 k) (ha k).1]
    _ = (∫ t, (t - μ) ^ 2 ∂ρ) * ∫ a, (∑ j, v j * a j) ^ (-4 : ℝ) ∂(Measure.pi fun _ : ι => ρ) :=
        integral_pi_mul_of_update_eq ρ k (fun t => (t - μ) ^ 2)
          (fun a t => by rw [sum_mul_update_of_eq_zero (by simp [hv])]) (hSint.bdd_mul hfm hf1)
    _ ≤ (∫ t, t ^ 2 ∂ρ) * (2 * (exp 1 / (θ * s)) ^ (4 : ℝ)) :=
        mul_le_mul hvar hSle (integral_nonneg_of_ae (hSpos.mono fun a h => rpow_nonneg h.le _))
          (integral_nonneg fun _ => sq_nonneg _)

/-- **Off-diagonal terms of Proposition 7.4.5** (step 5 of the proof in the notes). For a law `ρ`
on `[0, 1]` with `E e^{-t a} ≤ t^{-θ}` (`t ≥ 1`), coefficients `0 ≤ u ≤ 1` with `s + 2 ≤ ∑ u` and
`12 ≤ θ s`, and `k ≠ l`, the centered weights satisfy
`|E ȧ_k ȧ_l (∑ u a)^{-4}| ≤ 20 (E a)² · 2 (e / (θ s))^6`. The proof subtracts the three terms
that do not depend on both `a_k` and `a_l` (each has mean zero) and bounds the second difference
of `x ↦ x^{-4}` by `abs_rpow_neg_second_difference_le`. -/
theorem abs_integral_mul_sub_mul_rpow_neg_four_le (h01 : ∀ᵐ t ∂ρ, t ∈ Icc (0 : ℝ) 1) {θ : ℝ}
    (hθ : 0 ≤ θ) (hL : ∀ t, 1 ≤ t → ∫ x, exp (-(t * x)) ∂ρ ≤ t ^ (-θ)) {u : ι → ℝ} (hu0 : 0 ≤ u)
    (hu1 : u ≤ 1) {s : ℝ} (hs : s + 2 ≤ ∑ k, u k) (hθs : 12 ≤ θ * s) {k l : ι} (hkl : k ≠ l) :
    Integrable (fun a : ι → ℝ =>
        (a k - ∫ t, t ∂ρ) * (a l - ∫ t, t ∂ρ) * (∑ j, u j * a j) ^ (-4 : ℝ))
        (Measure.pi fun _ : ι => ρ) ∧
      |∫ a, (a k - ∫ t, t ∂ρ) * (a l - ∫ t, t ∂ρ) * (∑ j, u j * a j) ^ (-4 : ℝ)
          ∂(Measure.pi fun _ : ι => ρ)| ≤
        20 * (∫ t, t ∂ρ) ^ 2 * (2 * (exp 1 / (θ * s)) ^ (6 : ℝ)) := by
  classical
  obtain ⟨⟨hμ0, hμ1⟩, -⟩ := integral_mem_Icc_and_integral_sq_sub_le h01
  set μ := ∫ t, t ∂ρ with hμ
  set w := Function.update u k 0 with hw
  set v := Function.update w l 0 with hv
  have hvk : v k = 0 := by simp [hv, hw, Function.update_of_ne hkl]
  have hvl : v l = 0 := by simp [hv]
  have hv0 : 0 ≤ v := fun j => by
    simp only [hv, hw, Function.update_apply]; split_ifs
    · exact le_rfl
    · exact le_rfl
    · exact hu0 j
  have hv1 : v ≤ 1 := fun j => by
    simp only [hv, hw, Function.update_apply]; split_ifs
    · exact zero_le_one
    · exact zero_le_one
    · exact hu1 j
  have hY : ∀ a : ι → ℝ, ∑ j, u j * a j = ∑ j, v j * a j + u k * a k + u l * a l := fun a => by
    rw [hv, sum_update_zero_mul, hw, sum_update_zero_mul, Function.update_of_ne hkl.symm]; ring
  have hsv : s ≤ ∑ j, v j := by
    have h := hY fun _ => 1
    have h1 : u k ≤ 1 := hu1 k
    have h2 : u l ≤ 1 := hu1 l
    simp only [mul_one] at h
    linarith
  obtain ⟨hSpos, hS4int, -⟩ :=
    integral_rpow_neg_sum_mul_pi_le h01 hθ hL hv0 hv1 hsv (q := 4) (by norm_num) (by linarith)
  obtain ⟨-, hS6int, hS6le⟩ :=
    integral_rpow_neg_sum_mul_pi_le h01 hθ hL hv0 hv1 hsv (q := 6) (by norm_num) (by linarith)
  have hbox := ae_forall_mem_Icc_pi (ι := ι) h01
  set S : (ι → ℝ) → ℝ := fun a => ∑ j, v j * a j with hSdef
  set F : (ι → ℝ) → ℝ := fun a => (a k - μ) * (a l - μ) with hFdef
  have hF1 : ∀ᵐ a ∂(Measure.pi fun _ : ι => ρ), |F a| ≤ 1 := hbox.mono fun a ha => by
    have hk := ha k
    have hl := ha l
    rw [hFdef, abs_mul]
    calc |a k - μ| * |a l - μ| ≤ 1 * 1 :=
          mul_le_mul (abs_le.2 ⟨by linarith [hk.1], by linarith [hk.2]⟩)
            (abs_le.2 ⟨by linarith [hl.1], by linarith [hl.2]⟩) (abs_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  -- every term `F a * (S a + c a) ^ (-4)` with `c ≥ 0` is dominated by `S ^ (-4)`
  have hdom : ∀ c : (ι → ℝ) → ℝ, Measurable c → (∀ᵐ a ∂(Measure.pi fun _ : ι => ρ), 0 ≤ c a) →
      Integrable (fun a => F a * (S a + c a) ^ (-4 : ℝ)) (Measure.pi fun _ : ι => ρ) := by
    intro c hc hc0
    refine hS4int.mono' (by fun_prop) ?_
    filter_upwards [hF1, hSpos, hc0] with a h1 hpos h0
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (rpow_nonneg (by linarith) _)]
    calc |F a| * (S a + c a) ^ (-4 : ℝ) ≤ 1 * (S a + c a) ^ (-4 : ℝ) :=
          mul_le_mul_of_nonneg_right h1 (rpow_nonneg (by linarith) _)
      _ ≤ S a ^ (-4 : ℝ) := by
          rw [one_mul]; exact rpow_le_rpow_of_nonpos hpos (by linarith) (by norm_num)
  have hck : ∀ᵐ a ∂(Measure.pi fun _ : ι => ρ), 0 ≤ u k * a k :=
    hbox.mono fun a ha => mul_nonneg (hu0 k) (ha k).1
  have hcl : ∀ᵐ a ∂(Measure.pi fun _ : ι => ρ), 0 ≤ u l * a l :=
    hbox.mono fun a ha => mul_nonneg (hu0 l) (ha l).1
  have hG := hdom (fun a => u k * a k + u l * a l) (by fun_prop)
    (by filter_upwards [hck, hcl] with a h1 h2; linarith)
  have hB := hdom (fun a => u k * a k) (by fun_prop) hck
  have hC := hdom (fun a => u l * a l) (by fun_prop) hcl
  have hE := hdom (fun _ => 0) measurable_const (ae_of_all _ fun _ => le_rfl)
  simp only [add_zero] at hE
  have hGeq : (fun a : ι → ℝ => (a k - μ) * (a l - μ) * (∑ j, u j * a j) ^ (-4 : ℝ)) =
      fun a => F a * (S a + (u k * a k + u l * a l)) ^ (-4 : ℝ) := by
    funext a; rw [hY a, hFdef, hSdef, add_assoc]
  rw [hGeq]
  refine ⟨hG, ?_⟩
  -- the three terms with mean zero
  have hid : Integrable (fun t : ℝ => t) ρ := Integrable.of_bound aestronglyMeasurable_id 1
    (h01.mono fun t h => by rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [h.1, h.2])
  have hmean0 : ∫ t, (t - μ) ∂ρ = 0 := by
    rw [integral_sub hid (integrable_const μ)]
    simp [hμ]
  have hSk : ∀ a t, S (Function.update a k t) = S a := fun a t =>
    sum_mul_update_of_eq_zero hvk a t
  have hSl : ∀ a t, S (Function.update a l t) = S a := fun a t =>
    sum_mul_update_of_eq_zero hvl a t
  have hB0 : ∫ a, F a * (S a + u k * a k) ^ (-4 : ℝ) ∂(Measure.pi fun _ : ι => ρ) = 0 := by
    have h := integral_pi_mul_of_update_eq ρ l (fun t => t - μ)
      (g := fun a => (a k - μ) * (S a + u k * a k) ^ (-4 : ℝ))
      (fun a t => by simp only [Function.update_of_ne hkl, hSl])
      (hB.congr (ae_of_all _ fun a => by simp only [hFdef]; ring))
    rw [hmean0, zero_mul] at h
    rw [← h]
    exact integral_congr_ae (ae_of_all _ fun a => by simp only [hFdef]; ring)
  have hC0 : ∫ a, F a * (S a + u l * a l) ^ (-4 : ℝ) ∂(Measure.pi fun _ : ι => ρ) = 0 := by
    have h := integral_pi_mul_of_update_eq ρ k (fun t => t - μ)
      (g := fun a => (a l - μ) * (S a + u l * a l) ^ (-4 : ℝ))
      (fun a t => by simp only [Function.update_of_ne hkl.symm, hSk])
      (hC.congr (ae_of_all _ fun a => by simp only [hFdef]; ring))
    rw [hmean0, zero_mul] at h
    rw [← h]
    exact integral_congr_ae (ae_of_all _ fun a => by simp only [hFdef]; ring)
  have hE0 : ∫ a, F a * S a ^ (-4 : ℝ) ∂(Measure.pi fun _ : ι => ρ) = 0 := by
    have h := integral_pi_mul_of_update_eq ρ k (fun t => t - μ)
      (g := fun a => (a l - μ) * S a ^ (-4 : ℝ))
      (fun a t => by simp only [Function.update_of_ne hkl.symm, hSk])
      (hE.congr (ae_of_all _ fun a => by simp only [hFdef]; ring))
    rw [hmean0, zero_mul] at h
    rw [← h]
    exact integral_congr_ae (ae_of_all _ fun a => by simp only [hFdef]; ring)
  -- the second difference
  have hA : Integrable (fun a => F a * (S a + (u k * a k + u l * a l)) ^ (-4 : ℝ) -
      F a * (S a + u k * a k) ^ (-4 : ℝ) - F a * (S a + u l * a l) ^ (-4 : ℝ) +
      F a * S a ^ (-4 : ℝ)) (Measure.pi fun _ : ι => ρ) := ((hG.sub hB).sub hC).add hE
  have h1 := integral_add ((hG.sub hB).sub hC) hE
  have h2 := integral_sub (hG.sub hB) hC
  have h3 := integral_sub hG hB
  simp only [Pi.sub_apply] at h1 h2 h3
  have hGA : ∫ a, F a * (S a + (u k * a k + u l * a l)) ^ (-4 : ℝ)
      ∂(Measure.pi fun _ : ι => ρ) = ∫ a, (F a * (S a + (u k * a k + u l * a l)) ^ (-4 : ℝ) -
      F a * (S a + u k * a k) ^ (-4 : ℝ) - F a * (S a + u l * a l) ^ (-4 : ℝ) +
      F a * S a ^ (-4 : ℝ)) ∂(Measure.pi fun _ : ι => ρ) := by
    rw [h1, h2, h3, hB0, hC0, hE0]; ring
  have hS6m : Integrable (fun a : ι → ℝ => a l * S a ^ (-6 : ℝ)) (Measure.pi fun _ : ι => ρ) :=
    hS6int.bdd_mul (c := 1) (measurable_pi_apply l).aestronglyMeasurable (hbox.mono fun a ha => by
      rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [(ha l).1, (ha l).2])
  have hS6mm : Integrable (fun a : ι → ℝ => a k * (a l * S a ^ (-6 : ℝ)))
      (Measure.pi fun _ : ι => ρ) :=
    hS6m.bdd_mul (c := 1) (measurable_pi_apply k).aestronglyMeasurable (hbox.mono fun a ha => by
      rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [(ha k).1, (ha k).2])
  have hAbound : ∀ᵐ a ∂(Measure.pi fun _ : ι => ρ),
      |F a * (S a + (u k * a k + u l * a l)) ^ (-4 : ℝ) - F a * (S a + u k * a k) ^ (-4 : ℝ) -
        F a * (S a + u l * a l) ^ (-4 : ℝ) + F a * S a ^ (-4 : ℝ)| ≤
        20 * (a k * (a l * S a ^ (-6 : ℝ))) := by
    filter_upwards [hbox, hSpos, hF1] with a ha hpos h1
    have hk := ha k
    have hl := ha l
    have hd := abs_rpow_neg_second_difference_le (p := 4) (by norm_num) hpos
      (mul_nonneg (hu0 k) hk.1) (mul_nonneg (hu0 l) hl.1)
    have hAa : F a * (S a + (u k * a k + u l * a l)) ^ (-4 : ℝ) -
        F a * (S a + u k * a k) ^ (-4 : ℝ) - F a * (S a + u l * a l) ^ (-4 : ℝ) +
        F a * S a ^ (-4 : ℝ) = F a * ((S a + u k * a k + u l * a l) ^ (-4 : ℝ) -
        (S a + u k * a k) ^ (-4 : ℝ) - (S a + u l * a l) ^ (-4 : ℝ) + S a ^ (-4 : ℝ)) := by
      rw [← add_assoc]; ring
    rw [hAa, abs_mul]
    have hxk : u k * a k ≤ a k := mul_le_of_le_one_left hk.1 (hu1 k)
    have hxl : u l * a l ≤ a l := mul_le_of_le_one_left hl.1 (hu1 l)
    have h6 : 0 ≤ S a ^ (-6 : ℝ) := rpow_nonneg hpos.le _
    rw [show (4 : ℝ) * (4 + 1) = 20 by norm_num, show -(4 : ℝ) - 2 = -6 by norm_num] at hd
    calc |F a| * |(S a + u k * a k + u l * a l) ^ (-4 : ℝ) - (S a + u k * a k) ^ (-4 : ℝ) -
          (S a + u l * a l) ^ (-4 : ℝ) + S a ^ (-4 : ℝ)| ≤
          1 * (20 * S a ^ (-6 : ℝ) * (u k * a k) * (u l * a l)) :=
          mul_le_mul h1 hd (abs_nonneg _) zero_le_one
      _ ≤ 20 * (a k * (a l * S a ^ (-6 : ℝ))) := by
          rw [one_mul]
          have := mul_le_mul hxk hxl (mul_nonneg (hu0 l) hl.1) hk.1
          nlinarith [mul_nonneg h6 (mul_nonneg (mul_nonneg (hu0 k) hk.1) (mul_nonneg (hu0 l) hl.1))]
  have hint2 : ∫ a, a k * (a l * S a ^ (-6 : ℝ)) ∂(Measure.pi fun _ : ι => ρ) =
      μ * (μ * ∫ a, S a ^ (-6 : ℝ) ∂(Measure.pi fun _ : ι => ρ)) := by
    rw [integral_pi_mul_of_update_eq ρ k (fun t => t) (g := fun a => a l * S a ^ (-6 : ℝ))
      (fun a t => by simp only [Function.update_of_ne hkl.symm, hSk]) hS6mm,
      integral_pi_mul_of_update_eq ρ l (fun t => t) (g := fun a => S a ^ (-6 : ℝ))
      (fun a t => hSl a t ▸ rfl) hS6m]
  rw [hGA]
  calc _ ≤ ∫ a, |F a * (S a + (u k * a k + u l * a l)) ^ (-4 : ℝ) -
          F a * (S a + u k * a k) ^ (-4 : ℝ) - F a * (S a + u l * a l) ^ (-4 : ℝ) +
          F a * S a ^ (-4 : ℝ)| ∂(Measure.pi fun _ : ι => ρ) := abs_integral_le_integral_abs
    _ ≤ ∫ a, 20 * (a k * (a l * S a ^ (-6 : ℝ))) ∂(Measure.pi fun _ : ι => ρ) :=
        integral_mono_ae hA.abs (hS6mm.const_mul 20) hAbound
    _ = 20 * μ ^ 2 * ∫ a, S a ^ (-6 : ℝ) ∂(Measure.pi fun _ : ι => ρ) := by
        rw [integral_const_mul, hint2]; ring
    _ ≤ 20 * μ ^ 2 * (2 * (exp 1 / (θ * s)) ^ (6 : ℝ)) :=
        mul_le_mul_of_nonneg_left hS6le (by positivity)

/-- **One-denominator form of Proposition 7.4.5.** For a law `ρ` on `[0, 1]` with `E a ≤ m₁`,
`E a² ≤ m₂` and `E e^{-t a} ≤ t^{-θ}` (`t ≥ 1`), coefficients `0 ≤ u ≤ 1` with `s + 2 ≤ ∑ u` and
`12 ≤ θ s`, and any `y`,
`E (∑ y a)² (∑ u a)^{-4} ≤ 4 (e/(θs))⁴ (m₁² (∑ y)² + m₂ ∑ y²) + 80 m₁² (e/(θs))⁶ (∑ |y|)²`. -/
theorem integral_sq_mul_rpow_neg_four_le (h01 : ∀ᵐ t ∂ρ, t ∈ Icc (0 : ℝ) 1) {m₁ m₂ θ : ℝ}
    (hm₁ : ∫ t, t ∂ρ ≤ m₁) (hm₂ : ∫ t, t ^ 2 ∂ρ ≤ m₂) (hθ : 0 ≤ θ)
    (hL : ∀ t, 1 ≤ t → ∫ x, exp (-(t * x)) ∂ρ ≤ t ^ (-θ)) {u : ι → ℝ} (hu0 : 0 ≤ u)
    (hu1 : u ≤ 1) {s : ℝ} (hs : s + 2 ≤ ∑ k, u k) (hθs : 12 ≤ θ * s) (y : ι → ℝ) :
    Integrable (fun a : ι → ℝ => (∑ k, y k * a k) ^ 2 * (∑ k, u k * a k) ^ (-4 : ℝ))
        (Measure.pi fun _ : ι => ρ) ∧
      ∫ a, (∑ k, y k * a k) ^ 2 * (∑ k, u k * a k) ^ (-4 : ℝ) ∂(Measure.pi fun _ : ι => ρ) ≤
        4 * (exp 1 / (θ * s)) ^ 4 * (m₁ ^ 2 * (∑ k, y k) ^ 2 + m₂ * ∑ k, y k ^ 2) +
          80 * m₁ ^ 2 * (exp 1 / (θ * s)) ^ 6 * (∑ k, |y k|) ^ 2 := by
  classical
  obtain ⟨⟨hμ0, hμ1⟩, -⟩ := integral_mem_Icc_and_integral_sq_sub_le h01
  set μ := ∫ t, t ∂ρ with hμ
  obtain ⟨hYpos, hYint, hYle⟩ := integral_rpow_neg_sum_mul_pi_le h01 hθ hL hu0 hu1
    (by linarith : s ≤ ∑ k, u k) (q := 4) (by norm_num) (by linarith)
  have hbox := ae_forall_mem_Icc_pi (ι := ι) h01
  set Y : (ι → ℝ) → ℝ := fun a => ∑ k, u k * a k with hYdef
  set E4 : ℝ := (exp 1 / (θ * s)) ^ 4 with hE4
  set E6 : ℝ := (exp 1 / (θ * s)) ^ 6 with hE6
  have hE4' : (exp 1 / (θ * s)) ^ (4 : ℝ) = E4 := by rw [hE4]; norm_cast
  have hE6' : (exp 1 / (θ * s)) ^ (6 : ℝ) = E6 := by rw [hE6]; norm_cast
  have hc : 0 < θ * s := by linarith
  have hE4n : 0 ≤ E4 := by positivity
  have hE6n : 0 ≤ E6 := by positivity
  have hm₁0 : 0 ≤ m₁ := hμ0.trans hm₁
  have hm₂0 : 0 ≤ m₂ := (integral_nonneg fun t => sq_nonneg t).trans hm₂
  -- the centered products
  have hGint : ∀ k l, Integrable (fun a : ι → ℝ => (a k - μ) * (a l - μ) * Y a ^ (-4 : ℝ))
      (Measure.pi fun _ : ι => ρ) := fun k l =>
    hYint.bdd_mul (c := 1) (by fun_prop) (hbox.mono fun a ha => by
      have hk := ha k
      have hl := ha l
      rw [Real.norm_eq_abs, abs_mul]
      calc |a k - μ| * |a l - μ| ≤ 1 * 1 :=
            mul_le_mul (abs_le.2 ⟨by linarith [hk.1], by linarith [hk.2]⟩)
              (abs_le.2 ⟨by linarith [hl.1], by linarith [hl.2]⟩) (abs_nonneg _) zero_le_one
        _ = 1 := one_mul 1)
  have hGle : ∀ k l, y k * y l * ∫ a, (a k - μ) * (a l - μ) * Y a ^ (-4 : ℝ)
      ∂(Measure.pi fun _ : ι => ρ) ≤
      |y k| * |y l| * ((if k = l then m₂ * (2 * E4) else 0) + 20 * m₁ ^ 2 * (2 * E6)) := by
    intro k l
    by_cases hkl : k = l
    · subst hkl
      obtain ⟨-, hd⟩ := integral_sq_sub_mul_rpow_neg_four_le h01 hθ hL hu0 hu1
        (by linarith : s + 1 ≤ ∑ k, u k) (by linarith) k
      rw [hE4'] at hd
      have hI : ∫ a, (a k - μ) * (a k - μ) * Y a ^ (-4 : ℝ) ∂(Measure.pi fun _ : ι => ρ) =
          ∫ a, (a k - μ) ^ 2 * (∑ j, u j * a j) ^ (-4 : ℝ) ∂(Measure.pi fun _ : ι => ρ) :=
        integral_congr_ae (ae_of_all _ fun a => by simp only [hYdef]; ring)
      have hI0 : 0 ≤ ∫ a, (a k - μ) ^ 2 * (∑ j, u j * a j) ^ (-4 : ℝ)
          ∂(Measure.pi fun _ : ι => ρ) :=
        integral_nonneg_of_ae (hYpos.mono fun a h => mul_nonneg (sq_nonneg _) (rpow_nonneg h.le _))
      simp only [↓reduceIte]
      rw [hI, abs_mul_abs_self]
      have h2 : ∫ a, (a k - μ) ^ 2 * (∑ j, u j * a j) ^ (-4 : ℝ) ∂(Measure.pi fun _ : ι => ρ) ≤
          m₂ * (2 * E4) := hd.trans (mul_le_mul_of_nonneg_right hm₂ (by positivity))
      exact mul_le_mul_of_nonneg_left (h2.trans (le_add_of_nonneg_right (by positivity)))
        (mul_self_nonneg _)
    · obtain ⟨-, hd⟩ := abs_integral_mul_sub_mul_rpow_neg_four_le h01 hθ hL hu0 hu1 hs hθs hkl
      rw [hE6'] at hd
      simp only [hkl, ↓reduceIte, zero_add]
      have hμm : μ ^ 2 ≤ m₁ ^ 2 := pow_le_pow_left₀ hμ0 hm₁ 2
      calc y k * y l * ∫ a, (a k - μ) * (a l - μ) * Y a ^ (-4 : ℝ) ∂(Measure.pi fun _ : ι => ρ)
          ≤ |y k * y l| * |∫ a, (a k - μ) * (a l - μ) * Y a ^ (-4 : ℝ)
              ∂(Measure.pi fun _ : ι => ρ)| := by
            rw [← abs_mul]; exact le_abs_self _
        _ ≤ |y k| * |y l| * (20 * m₁ ^ 2 * (2 * E6)) := by
            rw [abs_mul]
            refine mul_le_mul_of_nonneg_left (hd.trans ?_) (by positivity)
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hμm (by norm_num))
              (by positivity)
  -- pointwise domination
  have hX : ∀ a : ι → ℝ, ∑ k, y k * a k = μ * ∑ k, y k + ∑ k, y k * (a k - μ) := fun a => by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  have hdouble : ∀ a : ι → ℝ, (∑ k, y k * (a k - μ)) ^ 2 * Y a ^ (-4 : ℝ) =
      ∑ k, ∑ l, y k * y l * ((a k - μ) * (a l - μ) * Y a ^ (-4 : ℝ)) := fun a => by
    rw [sq, Finset.sum_mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ => by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun l _ => by ring
  have hRint : Integrable (fun a : ι → ℝ => 2 * (μ * ∑ k, y k) ^ 2 * Y a ^ (-4 : ℝ) +
      2 * ∑ k, ∑ l, y k * y l * ((a k - μ) * (a l - μ) * Y a ^ (-4 : ℝ)))
      (Measure.pi fun _ : ι => ρ) :=
    (hYint.const_mul _).add ((integrable_finsetSum _ fun k _ =>
      integrable_finsetSum _ fun l _ => (hGint k l).const_mul _).const_mul _)
  have hpt : ∀ᵐ a ∂(Measure.pi fun _ : ι => ρ),
      (∑ k, y k * a k) ^ 2 * Y a ^ (-4 : ℝ) ≤ 2 * (μ * ∑ k, y k) ^ 2 * Y a ^ (-4 : ℝ) +
        2 * ∑ k, ∑ l, y k * y l * ((a k - μ) * (a l - μ) * Y a ^ (-4 : ℝ)) := by
    filter_upwards [hYpos] with a hpos
    rw [← hdouble, hX]
    have h4 : 0 ≤ Y a ^ (-4 : ℝ) := rpow_nonneg hpos.le _
    nlinarith [mul_nonneg h4 (sq_nonneg (μ * ∑ k, y k - ∑ k, y k * (a k - μ)))]
  have hLint : Integrable (fun a : ι → ℝ => (∑ k, y k * a k) ^ 2 * Y a ^ (-4 : ℝ))
      (Measure.pi fun _ : ι => ρ) := by
    refine hRint.mono' (by fun_prop) ?_
    filter_upwards [hpt, hYpos] with a h hpos
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (rpow_nonneg hpos.le _))]
    exact h
  refine ⟨hLint, (integral_mono_ae hLint hRint hpt).trans ?_⟩
  rw [integral_add (hYint.const_mul _) ((integrable_finsetSum _ fun k _ =>
      integrable_finsetSum _ fun l _ => (hGint k l).const_mul _).const_mul _),
    integral_const_mul, integral_const_mul,
    integral_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ => (hGint k l).const_mul _]
  simp_rw [integral_finsetSum _ fun l _ => (hGint _ l).const_mul _, integral_const_mul]
  have hsum : ∑ k, ∑ l, y k * y l * ∫ a, (a k - μ) * (a l - μ) * Y a ^ (-4 : ℝ)
      ∂(Measure.pi fun _ : ι => ρ) ≤
      m₂ * (2 * E4) * ∑ k, y k ^ 2 + 20 * m₁ ^ 2 * (2 * E6) * (∑ k, |y k|) ^ 2 := by
    calc _ ≤ ∑ k, ∑ l, |y k| * |y l| *
          ((if k = l then m₂ * (2 * E4) else 0) + 20 * m₁ ^ 2 * (2 * E6)) :=
          Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun l _ => hGle k l
      _ = _ := by
          simp only [mul_add, Finset.sum_add_distrib, mul_ite, mul_zero, Finset.sum_ite_eq,
            Finset.mem_univ, ↓reduceIte]
          rw [sq (∑ k, |y k|), Finset.sum_mul_sum, Finset.mul_sum, Finset.mul_sum]
          congr 1
          · exact Finset.sum_congr rfl fun k _ => by rw [abs_mul_abs_self]; ring
          · exact Finset.sum_congr rfl fun k _ => by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ => by ring
  have hμm : μ ^ 2 ≤ m₁ ^ 2 := pow_le_pow_left₀ hμ0 hm₁ 2
  rw [hE4'] at hYle
  have hY0 : 0 ≤ ∫ a, Y a ^ (-4 : ℝ) ∂(Measure.pi fun _ : ι => ρ) :=
    integral_nonneg_of_ae (hYpos.mono fun a h => rpow_nonneg h.le _)
  have h1 : 2 * (μ * ∑ k, y k) ^ 2 * ∫ a, Y a ^ (-4 : ℝ) ∂(Measure.pi fun _ : ι => ρ) ≤
      2 * (m₁ ^ 2 * (∑ k, y k) ^ 2) * (2 * E4) := by
    rw [mul_pow]
    refine mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hμm (sq_nonneg _))
      (by norm_num)) hYle hY0 (by positivity)
  nlinarith [hsum, h1]

/-- **Proposition 7.4.5, three-term form.** For a law `ρ` on `[0, 1]` with `E a ≤ m₁`,
`E a² ≤ m₂` and `E e^{-t a} ≤ t^{-θ}` (`t ≥ 1`), coefficients `0 ≤ u, u' ≤ 1` with
`s + 2 ≤ ∑ u`, `s + 2 ≤ ∑ u'` and `12 ≤ θ s`, and any `y`,
`E (∑ y a)² / ((∑ u a)² (∑ u' a)²)` is at most
`4 (e/(θs))⁴ (m₁² (∑ y)² + m₂ ∑ y²) + 80 m₁² (e/(θs))⁶ (∑ |y|)²`.

For the uniform-cost law (`m₁ = 1/γ`, `m₂ = 1/(2γ)`, `θ = 1/(2γ)`) this is (7.41) without the
book's unstated hypotheses `b ≤ 1` and `M ≤ L N`. -/
theorem integral_sq_div_sq_mul_sq_le (h01 : ∀ᵐ t ∂ρ, t ∈ Icc (0 : ℝ) 1) {m₁ m₂ θ : ℝ}
    (hm₁ : ∫ t, t ∂ρ ≤ m₁) (hm₂ : ∫ t, t ^ 2 ∂ρ ≤ m₂) (hθ : 0 ≤ θ)
    (hL : ∀ t, 1 ≤ t → ∫ x, exp (-(t * x)) ∂ρ ≤ t ^ (-θ)) {u u' : ι → ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    (hu0' : 0 ≤ u') (hu1' : u' ≤ 1) {s : ℝ} (hs : s + 2 ≤ ∑ k, u k) (hs' : s + 2 ≤ ∑ k, u' k)
    (hθs : 12 ≤ θ * s) (y : ι → ℝ) :
    ∫ a, (∑ k, y k * a k) ^ 2 / ((∑ k, u k * a k) ^ 2 * (∑ k, u' k * a k) ^ 2)
        ∂(Measure.pi fun _ : ι => ρ) ≤
      4 * (exp 1 / (θ * s)) ^ 4 * (m₁ ^ 2 * (∑ k, y k) ^ 2 + m₂ * ∑ k, y k ^ 2) +
        80 * m₁ ^ 2 * (exp 1 / (θ * s)) ^ 6 * (∑ k, |y k|) ^ 2 := by
  obtain ⟨hint, hle⟩ := integral_sq_mul_rpow_neg_four_le h01 hm₁ hm₂ hθ hL hu0 hu1 hs hθs y
  obtain ⟨hint', hle'⟩ := integral_sq_mul_rpow_neg_four_le h01 hm₁ hm₂ hθ hL hu0' hu1' hs' hθs y
  obtain ⟨hpos, -, -⟩ := integral_rpow_neg_sum_mul_pi_le h01 hθ hL hu0 hu1
    (by linarith : s ≤ ∑ k, u k) (q := 4) (by norm_num) (by linarith)
  obtain ⟨hpos', -, -⟩ := integral_rpow_neg_sum_mul_pi_le h01 hθ hL hu0' hu1'
    (by linarith : s ≤ ∑ k, u' k) (q := 4) (by norm_num) (by linarith)
  have hR : Integrable (fun a : ι → ℝ => 1 / 2 * ((∑ k, y k * a k) ^ 2 *
      (∑ k, u k * a k) ^ (-4 : ℝ) + (∑ k, y k * a k) ^ 2 * (∑ k, u' k * a k) ^ (-4 : ℝ)))
      (Measure.pi fun _ : ι => ρ) := (hint.add hint').const_mul (1 / 2 : ℝ)
  have hpt : ∀ᵐ a ∂(Measure.pi fun _ : ι => ρ),
      (∑ k, y k * a k) ^ 2 / ((∑ k, u k * a k) ^ 2 * (∑ k, u' k * a k) ^ 2) ≤
        1 / 2 * ((∑ k, y k * a k) ^ 2 * (∑ k, u k * a k) ^ (-4 : ℝ) +
          (∑ k, y k * a k) ^ 2 * (∑ k, u' k * a k) ^ (-4 : ℝ)) := by
    filter_upwards [hpos, hpos'] with a h h'
    set Y := ∑ k, u k * a k
    set Y' := ∑ k, u' k * a k
    have e1 : Y ^ (-4 : ℝ) = ((Y ^ 2)⁻¹) ^ 2 := by
      rw [rpow_neg h.le, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, rpow_natCast]; ring
    have e2 : Y' ^ (-4 : ℝ) = ((Y' ^ 2)⁻¹) ^ 2 := by
      rw [rpow_neg h'.le, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, rpow_natCast]; ring
    rw [e1, e2, div_eq_mul_inv, mul_inv]
    nlinarith [mul_nonneg (sq_nonneg (∑ k, y k * a k)) (sq_nonneg ((Y ^ 2)⁻¹ - (Y' ^ 2)⁻¹))]
  have hLint : Integrable (fun a : ι → ℝ =>
      (∑ k, y k * a k) ^ 2 / ((∑ k, u k * a k) ^ 2 * (∑ k, u' k * a k) ^ 2))
      (Measure.pi fun _ : ι => ρ) := by
    refine hR.mono' ((by fun_prop : Measurable fun a : ι → ℝ => (∑ k, y k * a k) ^ 2).div
      (by fun_prop : Measurable fun a : ι → ℝ =>
        (∑ k, u k * a k) ^ 2 * (∑ k, u' k * a k) ^ 2)).aestronglyMeasurable ?_
    filter_upwards [hpt] with a h
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact h
  refine (integral_mono_ae hLint hR hpt).trans ?_
  rw [integral_const_mul, integral_add hint hint']
  linarith

/-- **Lemma 7.5.11, (7.77).** Under the hypotheses of `integral_sq_div_sq_mul_sq_le`,
`E (1/∑ u a - 1/∑ u' a)² ≤ 4 (e/(θs))⁴ (m₁² (∑ (u - u'))² + m₂ ∑ (u - u')²) +
80 m₁² (e/(θs))⁶ (∑ |u - u'|)²`. When `∑ u = ∑ u'` (the book's hypothesis) the first term
vanishes. The book omits the hypothesis `u, u' ≤ 1`, which (7.41) needs. -/
theorem integral_sq_inv_sub_inv_le (h01 : ∀ᵐ t ∂ρ, t ∈ Icc (0 : ℝ) 1) {m₁ m₂ θ : ℝ}
    (hm₁ : ∫ t, t ∂ρ ≤ m₁) (hm₂ : ∫ t, t ^ 2 ∂ρ ≤ m₂) (hθ : 0 ≤ θ)
    (hL : ∀ t, 1 ≤ t → ∫ x, exp (-(t * x)) ∂ρ ≤ t ^ (-θ)) {u u' : ι → ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    (hu0' : 0 ≤ u') (hu1' : u' ≤ 1) {s : ℝ} (hs : s + 2 ≤ ∑ k, u k) (hs' : s + 2 ≤ ∑ k, u' k)
    (hθs : 12 ≤ θ * s) :
    ∫ a, (1 / ∑ k, u k * a k - 1 / ∑ k, u' k * a k) ^ 2 ∂(Measure.pi fun _ : ι => ρ) ≤
      4 * (exp 1 / (θ * s)) ^ 4 *
          (m₁ ^ 2 * (∑ k, (u k - u' k)) ^ 2 + m₂ * ∑ k, (u k - u' k) ^ 2) +
        80 * m₁ ^ 2 * (exp 1 / (θ * s)) ^ 6 * (∑ k, |u k - u' k|) ^ 2 := by
  obtain ⟨hpos, -, -⟩ := integral_rpow_neg_sum_mul_pi_le h01 hθ hL hu0 hu1
    (by linarith : s ≤ ∑ k, u k) (q := 4) (by norm_num) (by linarith)
  obtain ⟨hpos', -, -⟩ := integral_rpow_neg_sum_mul_pi_le h01 hθ hL hu0' hu1'
    (by linarith : s ≤ ∑ k, u' k) (q := 4) (by norm_num) (by linarith)
  refine le_of_eq_of_le (integral_congr_ae ?_) (integral_sq_div_sq_mul_sq_le h01 hm₁ hm₂ hθ hL
    hu0 hu1 hu0' hu1' hs hs' hθs fun k => u k - u' k)
  filter_upwards [hpos, hpos'] with a h h'
  have hd : ∑ k, (u k - u' k) * a k = ∑ k, u k * a k - ∑ k, u' k * a k := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun k _ => by ring
  rw [hd]
  field_simp
  ring

/-- Specialize the reciprocal estimate to nonnegative coefficient differences of total mass
one. Such a vector has both sum of absolute values and sum of squares bounded by one. -/
theorem integral_sq_inv_sub_inv_le_of_sum_sub_eq_one
    (h01 : ∀ᵐ t ∂ρ, t ∈ Set.Icc (0 : ℝ) 1) {m₁ m₂ θ : ℝ}
    (hm₁ : ∫ t, t ∂ρ ≤ m₁) (hm₂ : ∫ t, t ^ 2 ∂ρ ≤ m₂) (hθ : 0 ≤ θ)
    (hL : ∀ t, 1 ≤ t → ∫ x, exp (-(t * x)) ∂ρ ≤ t ^ (-θ))
    {u v : ι → ℝ} (hu : ∀ j, u j ∈ Set.Icc 0 1) (hv : ∀ j, v j ∈ Set.Icc 0 1)
    (hvu : ∀ j, v j ≤ u j) (hδ : ∑ j, (u j - v j) = 1)
    {s : ℝ} (hs : s + 2 ≤ ∑ j, v j) (hθs : 12 ≤ θ * s) :
    ∫ b, (1 / ∑ j, u j * b j - 1 / ∑ j, v j * b j) ^ 2 ∂(Measure.pi fun _ : ι => ρ) ≤
      4 * (exp 1 / (θ * s)) ^ 4 * (m₁ ^ 2 + m₂) + 80 * m₁ ^ 2 * (exp 1 / (θ * s)) ^ 6 := by
  have hsumu := hs.trans (sum_le_sum fun j _ => hvu j)
  have habs : (∑ j, |u j - v j|) = 1 := by
    simp_rw [fun j => abs_of_nonneg (sub_nonneg.2 (hvu j))]
    exact hδ
  have hsq : ∑ j, (u j - v j) ^ 2 ≤ 1 := by
    have h := sum_sq_le_sq_sum_of_nonneg (s := (univ : Finset ι))
      (f := fun j => u j - v j) fun j _ => sub_nonneg.2 (hvu j)
    simpa only [hδ, one_pow] using h
  refine (integral_sq_inv_sub_inv_le h01 hm₁ hm₂ hθ hL
    (fun j => (hu j).1) (fun j => (hu j).2) (fun j => (hv j).1) (fun j => (hv j).2)
    hsumu hs hθs).trans ?_
  simp only [hδ, habs, one_pow, mul_one]
  have hm₂0 : 0 ≤ m₂ := (integral_nonneg fun _ => sq_nonneg _).trans hm₂
  have hm₂' : m₂ * ∑ k, (u k - v k) ^ 2 ≤ m₂ := by
    simpa using mul_le_mul_of_nonneg_left hsq hm₂0
  exact add_le_add
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl hm₂') (by positivity)) le_rfl

end IID

end ProbabilityTheory
