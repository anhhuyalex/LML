/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Algebra.Order.Ring.AbsMul
public import LeanMachineLearning.ForMathlib.Algebra.BigOperators.Update
public import LeanMachineLearning.ForMathlib.Probability.Moments.NegativeMoment
public import LeanMachineLearning.ForMathlib.Analysis.Convex.Integral
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.CovarianceDecoupling
public import LeanMachineLearning.ForMathlib.MeasureTheory.Constructions.PiAeMem
public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Pi.FiniteProduct
public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Replica.ReplicaIntegrateOut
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
* `integral_sum_comp_eval_pi`, `integral_sq_sum_comp_mul_le`: the mean of `∑ i, f (x i)` and a
  bound for the second moment of `∑ i, f (x i) w i` when the `x i` are independent of one law.
* `mgf_neg_sum_mul_le_prod`: the Laplace product bound (7.56)
  `E e^{-t ∑ u ε} ≤ ∏ (E e^{-t ε_k})^{u_k}` for `0 ≤ u ≤ 1`.
* `integrable_rpow_neg_sum_mul`: Lemma 7.4.8 for general weight laws: if every weight satisfies
  `E e^{-t ε} ≤ t^{-θ}` for `t ≥ 1`, then `E (∑ u ε)^{-k} ≤ (e/(θs))^k θs/(θs - k)` whenever
  `s ≤ ∑ u` and `0 < k < θ s`. `integrable_rpow_neg_sum_mul_pi` is the case of a product measure.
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
  rw [Finset.sum_apply_update (Finset.mem_univ k) (fun j r => r * a j), zero_mul, zero_add,
    ← Finset.add_sum_erase _ (fun j => u j * a j) (Finset.mem_univ k), add_sub_cancel_left]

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

/-- **Mean of a sum of i.i.d. variables.** If the `x i`, `i ∈ ι`, are independent of law `μ`,
then `E ∑ i, f (x i) = |ι| ∫ f dμ`. -/
theorem integral_sum_comp_eval_pi {E : Type*} [MeasurableSpace E] {μ : Measure E}
    [IsProbabilityMeasure μ] {f : E → ℝ} (hf : Integrable f μ) :
    ∫ x, ∑ i, f (x i) ∂(Measure.pi fun _ : ι => μ) = Fintype.card ι * ∫ t, f t ∂μ := by
  rw [integral_finsetSum (f := fun i (x : ι → E) => f (x i)) _ fun i _ =>
    (measurePreserving_eval (fun _ : ι => μ) i).integrable_comp_of_integrable hf]
  simp only [integral_comp_eval (μ := fun _ : ι => μ) hf.aestronglyMeasurable, sum_const,
    card_univ, nsmul_eq_mul]

/-- **Second moment of a weighted sum of independent copies.** If `f` has mean at most `d₁` in
absolute value and second moment at most `d₂` under `μ`, and the `x i` are independent of law `μ`,
then `E (∑ i, f (x i) w i)² ≤ d₂ ∑ w² + d₁² (∑ w)²`. -/
theorem integral_sq_sum_comp_mul_le {E : Type*} [MeasurableSpace E] {μ : Measure E}
    [IsProbabilityMeasure μ] {f : E → ℝ} (hf : MemLp f 2 μ) {d₁ d₂ : ℝ} (hd₁ : |∫ t, f t ∂μ| ≤ d₁)
    (hd₂ : ∫ t, f t ^ 2 ∂μ ≤ d₂) (w : ι → ℝ) :
    ∫ x, (∑ i, f (x i) * w i) ^ 2 ∂(Measure.pi fun _ : ι => μ) ≤
      d₂ * ∑ i, w i ^ 2 + d₁ ^ 2 * (∑ i, w i) ^ 2 := by
  have hL2 (i : ι) : MemLp (fun x : ι → E => f (x i)) 2 (Measure.pi fun _ => μ) :=
    hf.comp_measurePreserving (measurePreserving_eval (fun _ : ι => μ) i)
  have hind : Pairwise fun i j : ι =>
      IndepFun (fun x : ι → E => f (x i)) (fun x => f (x j)) (Measure.pi fun _ => μ) :=
    fun i j hij => (iIndepFun_pi (μ := fun _ : ι => μ) (X := fun _ => f)
      fun _ => hf.aestronglyMeasurable.aemeasurable).indepFun hij
  have hvar (i : ι) : Var[fun x : ι → E => f (x i); Measure.pi fun _ => μ] ≤ d₂ :=
    (variance_le_expectation_sq (hL2 i).aestronglyMeasurable).trans
      ((integral_comp_eval (μ := fun _ : ι => μ) (f := fun t => f t ^ 2)
        (hf.aestronglyMeasurable.pow 2)).trans_le hd₂)
  have h := integral_sq_sum_mul_le hind hL2
    (fun i => integral_comp_eval (μ := fun _ : ι => μ) hf.aestronglyMeasurable) hvar w
  have hd₁_sq : (∫ t, f t ∂μ) ^ 2 ≤ d₁ ^ 2 := sq_le_sq.2 (hd₁.trans (le_abs_self d₁))
  simp only [mul_comm (f _)]
  exact h.trans (by gcongr)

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

/-- **Integrating out one coordinate, `lintegral` form.** If `g` does not depend on coordinate
`k`, then `∫⁻ x, f (x k) * g x = (∫⁻ y, f y ∂ν) * ∫⁻ x, g x` under `Measure.pi fun _ => ν`. -/
theorem _root_.MeasureTheory.lintegral_pi_mul_of_update_eq [DecidableEq ι]
    (ν : Measure Ω) [IsProbabilityMeasure ν] (k : ι)
    {f : Ω → ℝ≥0∞} (hf : Measurable f) {g : (ι → Ω) → ℝ≥0∞} (hg : Measurable g)
    (hupd : ∀ x y, g (Function.update x k y) = g x) :
    ∫⁻ x, f (x k) * g x ∂(Measure.pi fun _ : ι => ν) =
      (∫⁻ y, f y ∂ν) * ∫⁻ x, g x ∂(Measure.pi fun _ : ι => ν) := by
  rw [lintegral_pi_integrate_out_coordinate (fun _ : ι => ν) k (Φ := fun x t => f t * g x)
    ((hf.comp measurable_snd).mul (hg.comp measurable_fst)) fun x s t => by simp only [hupd]]
  simp only [lintegral_mul_const _ hf]
  exact lintegral_const_mul _ hg

/-- For `0 < a ≤ a'` and `0 < b ≤ b'`, the inverse of `a'² b'²` is at most the mean of `a⁻⁴` and
`b⁻⁴`. -/
private lemma inv_sq_mul_sq_le {a b a' b' : ℝ} (ha : 0 < a) (hb : 0 < b) (haa' : a ≤ a')
    (hbb' : b ≤ b') : (a' ^ 2 * b' ^ 2)⁻¹ ≤ (a ^ (-4 : ℝ) + b ^ (-4 : ℝ)) / 2 := by
  have h4 : ∀ {c : ℝ}, 0 < c → c ^ (-4 : ℝ) = (c ^ 2)⁻¹ ^ 2 := fun {c} hc => by
    rw [rpow_neg hc.le, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, rpow_natCast, inv_pow]; ring
  calc (a' ^ 2 * b' ^ 2)⁻¹ ≤ (a ^ 2 * b ^ 2)⁻¹ := by gcongr
    _ ≤ (a ^ (-4 : ℝ) + b ^ (-4 : ℝ)) / 2 := by
        rw [h4 ha, h4 hb, mul_inv]
        nlinarith [sq_nonneg ((a ^ 2)⁻¹ - (b ^ 2)⁻¹)]

/-- If the means of `A⁻⁴` and `B⁻⁴` are at most `M`, so is the mean of `(A⁻⁴ + B⁻⁴) / 2`. -/
private lemma lintegral_half_add_rpow_neg_four_le {A B : Ω → ℝ} {M : ℝ}
    (hpos : ∀ᵐ ω ∂P, 0 < A ω ∧ 0 < B ω) (hA : Integrable (fun ω => A ω ^ (-4 : ℝ)) P)
    (hB : Integrable (fun ω => B ω ^ (-4 : ℝ)) P) (hAM : ∫ ω, A ω ^ (-4 : ℝ) ∂P ≤ M)
    (hBM : ∫ ω, B ω ^ (-4 : ℝ) ∂P ≤ M) :
    ∫⁻ ω, ENNReal.ofReal ((A ω ^ (-4 : ℝ) + B ω ^ (-4 : ℝ)) / 2) ∂P ≤ ENNReal.ofReal M := by
  have hint : Integrable (fun ω => (A ω ^ (-4 : ℝ) + B ω ^ (-4 : ℝ)) / 2) P :=
    (hA.add hB).div_const 2
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (hpos.mono fun ω ⟨ha, hb⟩ => by positivity), integral_div, integral_add hA hB]
  exact ENNReal.ofReal_le_ofReal (by linarith)

/-- If `g` does not depend on the coordinate `k` and has mean at most `M`, then the mean of
`f (x k) g x` is at most `(∫ f) M`. -/
private lemma lintegral_ofReal_comp_eval_mul_le [DecidableEq ι] {ν : Measure Ω}
    [IsProbabilityMeasure ν] (k : ι) {f : Ω → ℝ} (hfm : Measurable f) (hf : Integrable f ν)
    (hf0 : 0 ≤ᵐ[ν] f) {g : (ι → Ω) → ℝ≥0∞} (hgm : Measurable g)
    (hg : ∀ x y, g (Function.update x k y) = g x) {M : ℝ}
    (hM : ∫⁻ x, g x ∂(Measure.pi fun _ : ι => ν) ≤ ENNReal.ofReal M) :
    ∫⁻ x, ENNReal.ofReal (f (x k)) * g x ∂(Measure.pi fun _ : ι => ν) ≤
      ENNReal.ofReal ((∫ y, f y ∂ν) * M) := by
  rw [lintegral_pi_mul_of_update_eq ν k hfm.ennreal_ofReal hgm hg,
    ← ofReal_integral_eq_lintegral_ofReal hf hf0, ENNReal.ofReal_mul (integral_nonneg_of_ae hf0)]
  exact mul_le_mul_right hM _

/-- The square of a sum of nonnegative numbers, divided by `c ≥ 0`, as a double sum in `[0, ∞]`. -/
private lemma ofReal_sq_sum_div_eq {d : ι → ℝ} (hd : ∀ k, 0 ≤ d k) {c : ℝ} (hc : 0 ≤ c) :
    ENNReal.ofReal ((∑ k, d k) ^ 2 / c) = ∑ k, ∑ l, ENNReal.ofReal (d k * d l / c) := by
  have h0 : ∀ k l, 0 ≤ d k * d l / c := fun k l => div_nonneg (mul_nonneg (hd k) (hd l)) hc
  rw [sq, sum_mul_sum, sum_div, ENNReal.ofReal_sum_of_nonneg fun k _ => by
    rw [sum_div]; exact sum_nonneg fun l _ => h0 k l]
  exact sum_congr rfl fun k _ => by rw [sum_div, ENNReal.ofReal_sum_of_nonneg fun l _ => h0 k l]

/-- A double sum with diagonal terms `a` and off-diagonal terms `b` is at most `n a + n² b`. -/
private lemma sum_sum_ite_le [DecidableEq ι] (a b : ℝ≥0∞) :
    ∑ k : ι, ∑ l : ι, (if k = l then a else b) ≤
      (Fintype.card ι : ℝ≥0∞) * a + (Fintype.card ι : ℝ≥0∞) ^ 2 * b := by
  calc ∑ k : ι, ∑ l : ι, (if k = l then a else b)
      ≤ ∑ k : ι, ∑ l : ι, ((if k = l then a else 0) + b) := by
        gcongr with k _ l _; split_ifs <;> simp
    _ = (Fintype.card ι : ℝ≥0∞) * a + (Fintype.card ι : ℝ≥0∞) ^ 2 * b := by
        simp [sum_add_distrib, sq, mul_assoc]

/-- The mean of `(∑ d)² / c` is at most `n a + n² b` when the terms `d k d l / c` have measurable
upper bounds with mean at most `a` for `k = l` and at most `b` for `k ≠ l`. -/
private lemma lintegral_ofReal_sq_sum_div_le [DecidableEq ι] {α : Type*} [MeasurableSpace α]
    {P : Measure α} {d : ι → α → ℝ} {c : α → ℝ} (hd : ∀ᵐ x ∂P, ∀ k, 0 ≤ d k x)
    (hc : ∀ x, 0 ≤ c x) {a b : ℝ≥0∞}
    (h : ∀ k l, ∃ G : α → ℝ≥0∞, Measurable G ∧
      (∀ᵐ x ∂P, ENNReal.ofReal (d k x * d l x / c x) ≤ G x) ∧
      ∫⁻ x, G x ∂P ≤ if k = l then a else b) :
    ∫⁻ x, ENNReal.ofReal ((∑ k, d k x) ^ 2 / c x) ∂P ≤
      (Fintype.card ι : ℝ≥0∞) * a + (Fintype.card ι : ℝ≥0∞) ^ 2 * b := by
  choose G hGm hGae hGle using h
  calc _ ≤ ∫⁻ x, ∑ k : ι, ∑ l : ι, G k l x ∂P := by
        refine lintegral_mono_ae ?_
        filter_upwards [hd, ae_all_iff.2 fun k => ae_all_iff.2 fun l => hGae k l] with x hD hG
        rw [ofReal_sq_sum_div_eq hD (hc x)]
        exact sum_le_sum fun k _ => sum_le_sum fun l _ => hG k l
    _ = ∑ k : ι, ∑ l : ι, ∫⁻ x, G k l x ∂P := by
        rw [lintegral_finsetSum _ fun k _ => Finset.measurable_sum _ fun l _ => hGm k l]
        exact sum_congr rfl fun k _ => lintegral_finsetSum _ fun l _ => hGm k l
    _ ≤ _ := (sum_le_sum fun k _ => sum_le_sum fun l _ => hGle k l).trans (sum_sum_ite_le _ _)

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
  have hD0_pi : ∀ᵐ x ∂P, ∀ k : ι, 0 ≤ D (x k) := Measure.ae_forall_pi_of_ae _ hD0
  let W (A B : (ι → Ω) → ℝ) (x : ι → Ω) : ℝ≥0∞ :=
    ENNReal.ofReal ((A x ^ (-4 : ℝ) + B x ^ (-4 : ℝ)) / 2)
  have hW : ∀ {A B}, Measurable A → Measurable B → Measurable (W A B) := fun hA hB => by fun_prop
  -- each term `D (x k) D (x l) / (S² S'²)` has a measurable upper bound with a small mean
  have hterm : ∀ k l : ι, ∃ G : (ι → Ω) → ℝ≥0∞, Measurable G ∧
      (∀ᵐ x ∂P, ENNReal.ofReal (D (x k) * D (x l) / (S x ^ 2 * S' x ^ 2)) ≤ G x) ∧
      ∫⁻ x, G x ∂P ≤ if k = l then ENNReal.ofReal ((∫ y, D y ^ 2 ∂ν) * M4)
        else ENNReal.ofReal ((∫ y, D y ∂ν) * ((∫ y, D y ∂ν) * M4)) := by
    intro k l
    by_cases hkl : k = l
    · subst hkl
      obtain ⟨A, B, hA, hB, hAk, hBk, hpos, hAi, hBi, hAM, hBM⟩ := h1 k
      have hWm := hW hA hB
      refine ⟨fun x => ENNReal.ofReal (D (x k) ^ 2) * W A B x, by fun_prop, ?_, ?_⟩
      · filter_upwards [hpos] with x ⟨hA0, hAS, hB0, hBS⟩
        rw [← ENNReal.ofReal_mul (sq_nonneg _), ← sq, div_eq_mul_inv]
        exact ENNReal.ofReal_le_ofReal
          (mul_le_mul_of_nonneg_left (inv_sq_mul_sq_le hA0 hB0 hAS hBS) (sq_nonneg _))
      · simpa only [↓reduceIte] using lintegral_ofReal_comp_eval_mul_le k (hDm.pow_const 2) hD2
          (ae_of_all _ fun _ => sq_nonneg _) hWm (fun x y => by simp only [W, hAk, hBk])
          (lintegral_half_add_rpow_neg_four_le (hpos.mono fun _ h => ⟨h.1, h.2.2.1⟩) hAi hBi hAM
            hBM)
    · obtain ⟨A, B, hA, hB, hAk, hAl, hBk, hBl, hpos, hAi, hBi, hAM, hBM⟩ := h2 k l hkl
      have hWm := hW hA hB
      refine ⟨fun x => ENNReal.ofReal (D (x k)) * (ENNReal.ofReal (D (x l)) * W A B x),
        by fun_prop, ?_, ?_⟩
      · filter_upwards [hD0_pi, hpos] with x hD ⟨hA0, hAS, hB0, hBS⟩
        rw [← mul_assoc, ← ENNReal.ofReal_mul (hD k),
          ← ENNReal.ofReal_mul (mul_nonneg (hD k) (hD l)), div_eq_mul_inv]
        exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
          (inv_sq_mul_sq_le hA0 hB0 hAS hBS) (mul_nonneg (hD k) (hD l)))
      · simpa only [hkl, ↓reduceIte] using lintegral_ofReal_comp_eval_mul_le k hDm hD1 hD0
          (by fun_prop)
          (fun x y => by simp only [W, hAk, hBk, Function.update_of_ne (Ne.symm hkl)])
          (lintegral_ofReal_comp_eval_mul_le l hDm hD1 hD0 hWm
            (fun x y => by simp only [W, hAl, hBl]) (lintegral_half_add_rpow_neg_four_le
              (hpos.mono fun _ h => ⟨h.1, h.2.2.1⟩) hAi hBi hAM hBM))
  refine (lintegral_ofReal_sq_sum_div_le (d := fun k x => D (x k))
    (c := fun x => S x ^ 2 * S' x ^ 2) hD0_pi (fun x => by positivity) hterm).trans_eq ?_
  have hDnn : 0 ≤ ∫ y, D y ∂ν := integral_nonneg_of_ae hD0
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_pow (Nat.cast_nonneg _),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1; ring

/-- `integral_sq_sum_comp_mul_le` for the lower Lebesgue integral. -/
theorem lintegral_sq_sum_comp_mul_le {E : Type*} [MeasurableSpace E]
    {ν : Measure E} [IsProbabilityMeasure ν] {D : E → ℝ} (hD : MemLp D 2 ν)
    {d₁ d₂ : ℝ} (hd₁ : |∫ z, D z ∂ν| ≤ d₁) (hd₂ : ∫ z, D z ^ 2 ∂ν ≤ d₂) (w : ι → ℝ) :
    ∫⁻ x, ENNReal.ofReal ((∑ k, D (x k) * w k) ^ 2) ∂(Measure.pi fun _ : ι => ν) ≤
      ENNReal.ofReal (d₂ * ∑ k, w k ^ 2 + d₁ ^ 2 * (∑ k, w k) ^ 2) := by
  have hint : Integrable (fun x : ι → E => (∑ k, D (x k) * w k) ^ 2) (Measure.pi fun _ => ν) :=
    (memLp_finsetSum (f := fun k (x : ι → E) => D (x k) * w k) univ fun k _ =>
      (hD.comp_measurePreserving (measurePreserving_eval (fun _ : ι => ν) k)).mul_const
        (w k)).integrable_sq
  rw [← ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun _ => sq_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (integral_sq_sum_comp_mul_le hD hd₁ hd₂ w)

/-- **Negative moments of a weighted sum of the coordinates of a product measure.** Let `ρ` be a law
on `[0, ∞)` with `E e^{-t a} ≤ t^{-θ}` for `t ≥ 1`, and let `0 ≤ v ≤ 1` with `s ≤ ∑ v`. For every
real `0 < q < θ s`, the sum `∑ v a` is positive almost surely, `(∑ v a)^{-q}` is integrable and
`E (∑ v a)^{-q} ≤ (e / (θ s))^q · θ s / (θ s - q)`. -/
theorem integrable_rpow_neg_sum_mul_pi (h0 : ∀ᵐ t ∂ρ, 0 ≤ t) {θ : ℝ} (hθ : 0 ≤ θ)
    (hL : ∀ t, 1 ≤ t → ∫ x, exp (-(t * x)) ∂ρ ≤ t ^ (-θ)) {v : ι → ℝ} (hv0 : 0 ≤ v)
    (hv1 : v ≤ 1) {s : ℝ} (hs : s ≤ ∑ k, v k) {q : ℝ} (hq : 0 < q) (hqs : q < θ * s) :
    (∀ᵐ a ∂(Measure.pi fun _ : ι => ρ), 0 < ∑ k, v k * a k) ∧
      Integrable (fun a : ι → ℝ => (∑ k, v k * a k) ^ (-q)) (Measure.pi fun _ : ι => ρ) ∧
      ∫ a, (∑ k, v k * a k) ^ (-q) ∂(Measure.pi fun _ : ι => ρ) ≤
        (exp 1 / (θ * s)) ^ q * (θ * s / (θ * s - q)) := by
  have hind : iIndepFun (fun k (a : ι → ℝ) => a k) (Measure.pi fun _ : ι => ρ) :=
    iIndepFun_pi (X := fun _ => id) fun _ => aemeasurable_id
  have hm : ∀ k, AEMeasurable (fun a : ι → ℝ => a k) (Measure.pi fun _ : ι => ρ) :=
    fun k => (measurable_pi_apply k).aemeasurable
  have h0' : ∀ k, 0 ≤ᵐ[Measure.pi fun _ : ι => ρ] fun a : ι → ℝ => a k := fun k =>
    (Measure.tendsto_eval_ae_ae.eventually h0).mono fun _ h => h
  have hL' : ∀ k, ∀ t, 1 ≤ t → mgf (fun a : ι → ℝ => a k) (Measure.pi fun _ : ι => ρ) (-t) ≤
      t ^ (-θ) := fun k t ht => by
    refine le_of_eq_of_le ?_ (hL t ht)
    simp only [mgf, neg_mul]
    exact integral_comp_eval (μ := fun _ : ι => ρ) (i := k) (f := fun x : ℝ => exp (-(t * x)))
      (by fun_prop)
  exact ⟨ae_pos_sum_mul hind hm h0' hθ hL' hv0 hv1 hs (hq.trans hqs),
    integrable_rpow_neg_sum_mul hind hm h0' hθ hL' hv0 hv1 hs hq hqs⟩

/-- The coordinates of `Measure.pi fun _ => ρ`, for a law `ρ` on `[0, 1]` with
`E e^{-t a} ≤ t^{-θ}` (`t ≥ 1`): weighted sums `∑ v a` with `0 ≤ v ≤ 1` and `s ≤ ∑ v` are positive
almost surely, and for `0 < q` with `2 q ≤ θ s`, `E (∑ v a)^{-q} ≤ 2 (e / (θ s))^q`. -/
theorem integral_rpow_neg_sum_mul_pi_le (h01 : ∀ᵐ t ∂ρ, t ∈ Icc (0 : ℝ) 1) {θ : ℝ}
    (hθ : 0 ≤ θ) (hL : ∀ t, 1 ≤ t → ∫ x, exp (-(t * x)) ∂ρ ≤ t ^ (-θ)) {v : ι → ℝ} (hv0 : 0 ≤ v)
    (hv1 : v ≤ 1) {s : ℝ} (hs : s ≤ ∑ k, v k) {q : ℝ} (hq : 0 < q) (hqs : 2 * q ≤ θ * s) :
    (∀ᵐ a ∂(Measure.pi fun _ : ι => ρ), 0 < ∑ k, v k * a k) ∧
      Integrable (fun a : ι → ℝ => (∑ k, v k * a k) ^ (-q)) (Measure.pi fun _ : ι => ρ) ∧
      ∫ a, (∑ k, v k * a k) ^ (-q) ∂(Measure.pi fun _ : ι => ρ) ≤ 2 * (exp 1 / (θ * s)) ^ q := by
  have hc : 0 < θ * s := by linarith
  obtain ⟨hpos, hint, hle⟩ := integrable_rpow_neg_sum_mul_pi (h01.mono fun _ h => h.1) hθ hL
    hv0 hv1 hs hq (by linarith)
  refine ⟨hpos, hint, hle.trans ?_⟩
  rw [mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  rw [div_le_iff₀ (by linarith)]
  linarith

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
  have hbox := Measure.ae_forall_pi_of_ae (ι := ι) _ h01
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
  have hbox := Measure.ae_forall_pi_of_ae (ι := ι) _ h01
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
        integral_pi_mul_of_update_eq (fun _ => ρ) k (fun t => (t - μ) ^ 2)
          fun a t => by rw [sum_mul_update_of_eq_zero (by simp [hv])]
    _ ≤ (∫ t, t ^ 2 ∂ρ) * (2 * (exp 1 / (θ * s)) ^ (4 : ℝ)) :=
        mul_le_mul hvar hSle (integral_nonneg_of_ae (hSpos.mono fun a h => rpow_nonneg h.le _))
          (integral_nonneg fun _ => sq_nonneg _)

private lemma abs_sub_mul_sub_le_one {x y m : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (hy : y ∈ Set.Icc (0 : ℝ) 1) (hm : m ∈ Set.Icc (0 : ℝ) 1) : |(x - m) * (y - m)| ≤ 1 := by
  have h : ∀ {z : ℝ}, z ∈ Set.Icc (0 : ℝ) 1 → |z - m| ≤ 1 := fun hz =>
    abs_le.2 ⟨by linarith [hz.1, hm.2], by linarith [hz.2, hm.1]⟩
  exact (abs_mul_le_mul_of_abs_le (h hx) (h hy)).trans_eq (one_mul 1)

/-- If `|F| ≤ 1`, `S > 0`, `c ≥ 0` almost surely and `S⁻⁴` is integrable, then `F (S + c)⁻⁴` is
integrable. -/
private lemma integrable_mul_add_rpow_neg_four {F S c : Ω → ℝ} (hFm : Measurable F)
    (hSm : Measurable S) (hcm : Measurable c) (hF : ∀ᵐ ω ∂P, |F ω| ≤ 1) (hS : ∀ᵐ ω ∂P, 0 < S ω)
    (hc : ∀ᵐ ω ∂P, 0 ≤ c ω) (hint : Integrable (fun ω => S ω ^ (-4 : ℝ)) P) :
    Integrable (fun ω => F ω * (S ω + c ω) ^ (-4 : ℝ)) P := by
  refine hint.mono' (by fun_prop) ?_
  filter_upwards [hF, hS, hc] with ω hF hS hc
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (rpow_nonneg (by linarith) _)]
  exact (mul_le_of_le_one_left (rpow_nonneg (by linarith) _) hF).trans
    (rpow_le_rpow_of_nonpos hS (by linarith) (by norm_num))

/-- The second difference of `x ↦ x⁻⁴` in two directions `p x`, `q y` with `p, q, x, y ∈ [0, 1]`,
with a factor `|f| ≤ 1`. -/
private lemma abs_mul_second_difference_rpow_neg_four_le {f s p q x y : ℝ} (hf : |f| ≤ 1)
    (hs : 0 < s) (hp : p ∈ Set.Icc (0 : ℝ) 1) (hq : q ∈ Set.Icc (0 : ℝ) 1) (hx : 0 ≤ x)
    (hy : 0 ≤ y) :
    |f * (s + (p * x + q * y)) ^ (-4 : ℝ) - f * (s + p * x) ^ (-4 : ℝ) -
        f * (s + q * y) ^ (-4 : ℝ) + f * s ^ (-4 : ℝ)| ≤ 20 * (x * (y * s ^ (-6 : ℝ))) := by
  have hd := abs_rpow_neg_second_difference_le (p := 4) (by norm_num) hs (mul_nonneg hp.1 hx)
    (mul_nonneg hq.1 hy)
  rw [show (4 : ℝ) * (4 + 1) = 20 by norm_num, show -(4 : ℝ) - 2 = -6 by norm_num] at hd
  rw [← add_assoc, ← mul_sub, ← mul_sub, ← mul_add, abs_mul]
  calc _ ≤ 1 * (20 * s ^ (-6 : ℝ) * (p * x) * (q * y)) :=
        mul_le_mul hf hd (abs_nonneg _) zero_le_one
    _ ≤ 1 * (20 * s ^ (-6 : ℝ) * (1 * x) * (1 * y)) := by
        have := hp.1; have := hq.1; gcongr; exacts [hp.2, hq.2]
    _ = 20 * (x * (y * s ^ (-6 : ℝ))) := by ring

/-- An integral is not changed when a second difference of terms with mean zero is subtracted. -/
private lemma integral_eq_integral_second_difference {α : Type*} [MeasurableSpace α] {P : Measure α}
    {G B C E : α → ℝ} (hG : Integrable G P) (hB : Integrable B P) (hC : Integrable C P)
    (hE : Integrable E P) (hB0 : ∫ a, B a ∂P = 0) (hC0 : ∫ a, C a ∂P = 0)
    (hE0 : ∫ a, E a ∂P = 0) : ∫ a, G a ∂P = ∫ a, (G a - B a - C a + E a) ∂P := by
  have h₁ := integral_add ((hG.sub hB).sub hC) hE
  have h₂ := integral_sub (hG.sub hB) hC
  have h₃ := integral_sub hG hB
  simp only [Pi.sub_apply] at h₁ h₂ h₃
  rw [h₁, h₂, h₃, hB0, hC0, hE0]
  ring

/-- **Core of the off-diagonal estimate.** Let `S > 0` be a function of the other coordinates than
`k` and `l`, and let `p, q ∈ [0, 1]`. Then the centered weights satisfy
`|E ȧ_k ȧ_l (S + p a_k + q a_l)⁻⁴| ≤ 20 (E a)² E S⁻⁶`. -/
private theorem abs_integral_mul_sub_mul_add_rpow_neg_four_le [DecidableEq ι]
    (h01 : ∀ᵐ t ∂ρ, t ∈ Icc (0 : ℝ) 1) {k l : ι} (hkl : k ≠ l) {S : (ι → ℝ) → ℝ}
    (hSm : Measurable S) (hSk : ∀ a t, S (Function.update a k t) = S a)
    (hSl : ∀ a t, S (Function.update a l t) = S a) {p q : ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1) (hq : q ∈ Set.Icc (0 : ℝ) 1)
    (hpos : ∀ᵐ a ∂(Measure.pi fun _ : ι => ρ), 0 < S a)
    (h4 : Integrable (fun a => S a ^ (-4 : ℝ)) (Measure.pi fun _ : ι => ρ))
    (h6 : Integrable (fun a => S a ^ (-6 : ℝ)) (Measure.pi fun _ : ι => ρ)) :
    |∫ a, (a k - ∫ t, t ∂ρ) * (a l - ∫ t, t ∂ρ) * (S a + (p * a k + q * a l)) ^ (-4 : ℝ)
        ∂(Measure.pi fun _ : ι => ρ)| ≤
      20 * (∫ t, t ∂ρ) ^ 2 * ∫ a, S a ^ (-6 : ℝ) ∂(Measure.pi fun _ : ι => ρ) := by
  obtain ⟨⟨hμ0, hμ1⟩, -⟩ := integral_mem_Icc_and_integral_sq_sub_le h01
  set μ := ∫ t, t ∂ρ
  set P := Measure.pi fun _ : ι => ρ
  have hbox : ∀ᵐ a ∂P, ∀ k, a k ∈ Icc (0 : ℝ) 1 := Measure.ae_forall_pi_of_ae _ h01
  let F (a : ι → ℝ) : ℝ := (a k - μ) * (a l - μ)
  have hF1 : ∀ᵐ a ∂P, |F a| ≤ 1 := hbox.mono fun a ha =>
    abs_sub_mul_sub_le_one (ha k) (ha l) ⟨hμ0, hμ1⟩
  have hk0 : ∀ᵐ a ∂P, 0 ≤ p * a k := hbox.mono fun a ha => mul_nonneg hp.1 (ha k).1
  have hl0 : ∀ᵐ a ∂P, 0 ≤ q * a l := hbox.mono fun a ha => mul_nonneg hq.1 (ha l).1
  have hint : ∀ {c : (ι → ℝ) → ℝ}, Measurable c → (∀ᵐ a ∂P, 0 ≤ c a) →
      Integrable (fun a => F a * (S a + c a) ^ (-4 : ℝ)) P := fun hc hc0 =>
    integrable_mul_add_rpow_neg_four (by fun_prop) hSm hc hF1 hpos hc0 h4
  have hG := hint (c := fun a => p * a k + q * a l) (by fun_prop)
    (by filter_upwards [hk0, hl0] with a h h' using add_nonneg h h')
  have hB := hint (c := fun a => p * a k) (by fun_prop) hk0
  have hC := hint (c := fun a => q * a l) (by fun_prop) hl0
  have hE := hint (c := fun _ => 0) (by fun_prop) (ae_of_all _ fun _ => le_rfl)
  simp only [add_zero] at hE
  -- the three terms with mean zero
  have hB0 : ∫ a, F a * (S a + p * a k) ^ (-4 : ℝ) ∂P = 0 := by
    rw [← integral_sub_integral_mul_eq_zero_of_update (μ := fun _ : ι => ρ) (i := l)
      (φ := fun _ t => t) (ψ := fun a => (a k - μ) * (S a + p * a k) ^ (-4 : ℝ)) (fun _ _ => rfl)
      fun a t => by simp only [hSl, Function.update_of_ne hkl]]
    exact integral_congr_ae (ae_of_all _ fun a => by simp only [F]; ring)
  have hC0 : ∀ r : ℝ, ∫ a, F a * (S a + r * a l) ^ (-4 : ℝ) ∂P = 0 := fun r => by
    rw [← integral_sub_integral_mul_eq_zero_of_update (μ := fun _ : ι => ρ) (i := k)
      (φ := fun _ t => t) (ψ := fun a => (a l - μ) * (S a + r * a l) ^ (-4 : ℝ)) (fun _ _ => rfl)
      fun a t => by simp only [hSk, Function.update_of_ne hkl.symm]]
    exact integral_congr_ae (ae_of_all _ fun a => by simp only [F]; ring)
  have hE0 := hC0 0
  simp only [zero_mul, add_zero] at hE0
  have hle1 : ∀ i, ∀ᵐ a ∂P, ‖a i‖ ≤ 1 := fun i => hbox.mono fun a ha => by
    rw [Real.norm_eq_abs, abs_of_nonneg (ha i).1]; exact (ha i).2
  have h6l : Integrable (fun a : ι → ℝ => a l * S a ^ (-6 : ℝ)) P :=
    h6.bdd_mul (c := 1) (measurable_pi_apply l).aestronglyMeasurable (hle1 l)
  have h6kl : Integrable (fun a : ι → ℝ => a k * (a l * S a ^ (-6 : ℝ))) P :=
    h6l.bdd_mul (c := 1) (measurable_pi_apply k).aestronglyMeasurable (hle1 k)
  rw [integral_eq_integral_second_difference hG hB hC hE hB0 (hC0 q) hE0, ← Real.norm_eq_abs]
  calc _ ≤ ∫ a, 20 * (a k * (a l * S a ^ (-6 : ℝ))) ∂P := by
        refine norm_integral_le_of_norm_le (h6kl.const_mul 20) ?_
        filter_upwards [hbox, hpos, hF1] with a ha hpos hF
        exact abs_mul_second_difference_rpow_neg_four_le hF hpos hp hq (ha k).1 (ha l).1
    _ = 20 * μ ^ 2 * ∫ a, S a ^ (-6 : ℝ) ∂P := by
        rw [integral_const_mul, integral_pi_mul_of_update_eq (fun _ => ρ) k (fun t => t)
          (g := fun a => a l * S a ^ (-6 : ℝ))
          (fun a t => by simp only [Function.update_of_ne hkl.symm, hSk]),
          integral_pi_mul_of_update_eq (fun _ => ρ) l (fun t => t) (g := fun a => S a ^ (-6 : ℝ))
          fun a t => by simp only [hSl]]
        ring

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
  set v := Function.update (Function.update u k 0) l 0 with hv
  obtain ⟨hvk, hvl, hv0, hv1, hsv⟩ := update_zero_two_bounds_and_sum hu0 hu1 hs hkl
  have hY : ∀ a : ι → ℝ, ∑ j, u j * a j = ∑ j, v j * a j + (u k * a k + u l * a l) := fun a => by
    rw [hv, sum_update_zero_mul, sum_update_zero_mul, Function.update_of_ne hkl.symm]; ring
  obtain ⟨hpos, h4, -⟩ :=
    integral_rpow_neg_sum_mul_pi_le h01 hθ hL hv0 hv1 hsv (q := 4) (by norm_num) (by linarith)
  obtain ⟨-, h6, h6le⟩ :=
    integral_rpow_neg_sum_mul_pi_le h01 hθ hL hv0 hv1 hsv (q := 6) (by norm_num) (by linarith)
  obtain ⟨-, hu4, -⟩ := integral_rpow_neg_sum_mul_pi_le h01 hθ hL hu0 hu1
    (by linarith : s ≤ ∑ j, u j) (q := 4) (by norm_num) (by linarith)
  obtain ⟨⟨hμ0, hμ1⟩, -⟩ := integral_mem_Icc_and_integral_sq_sub_le h01
  refine ⟨hu4.bdd_mul (c := 1) (by fun_prop) ((Measure.ae_forall_pi_of_ae (ι := ι) _ h01).mono
    fun a ha => abs_sub_mul_sub_le_one (ha k) (ha l) ⟨hμ0, hμ1⟩), ?_⟩
  simp only [hY]
  exact (abs_integral_mul_sub_mul_add_rpow_neg_four_le h01 hkl (by fun_prop)
    (sum_mul_update_of_eq_zero hvk) (sum_mul_update_of_eq_zero hvl) ⟨hu0 k, hu1 k⟩ ⟨hu0 l, hu1 l⟩
    hpos h4 h6).trans (mul_le_mul_of_nonneg_left h6le (by positivity))

/-- **Second moment of a weighted sum against a weight `W`.** If `|X k - μ| ≤ 1` and `W ≥ 0` almost
surely, then `E (∑ y X)² W ≤ 2 (μ ∑ y)² E W + 2 ∑ₖ ∑ₗ yₖ yₗ E (Xₖ - μ) (Xₗ - μ) W`. -/
private theorem integral_sq_sum_mul_mul_le {X : ι → Ω → ℝ} {W : Ω → ℝ} {μ : ℝ} (y : ι → ℝ)
    (hXm : ∀ k, Measurable (X k)) (hX : ∀ᵐ ω ∂P, ∀ k, |X k ω - μ| ≤ 1) (hW0 : ∀ᵐ ω ∂P, 0 ≤ W ω)
    (hW : Integrable W P) :
    Integrable (fun ω => (∑ k, y k * X k ω) ^ 2 * W ω) P ∧
      ∫ ω, (∑ k, y k * X k ω) ^ 2 * W ω ∂P ≤ 2 * (μ * ∑ k, y k) ^ 2 * ∫ ω, W ω ∂P +
        2 * ∑ k, ∑ l, y k * y l * ∫ ω, (X k ω - μ) * (X l ω - μ) * W ω ∂P := by
  have hI : ∀ k l, Integrable (fun ω => y k * y l * ((X k ω - μ) * (X l ω - μ) * W ω)) P :=
    fun k l => (hW.bdd_mul (c := 1) (by fun_prop) (hX.mono fun ω h => by
      rw [Real.norm_eq_abs, abs_mul]
      exact (mul_le_mul (h k) (h l) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1))).const_mul _
  have hR₁ : Integrable (fun ω => 2 * (μ * ∑ k, y k) ^ 2 * W ω) P := hW.const_mul _
  have hR₂ : Integrable (fun ω => 2 * ∑ k, ∑ l, y k * y l * ((X k ω - μ) * (X l ω - μ) * W ω)) P :=
    (integrable_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ => hI k l).const_mul 2
  have hle : ∀ᵐ ω ∂P, (∑ k, y k * X k ω) ^ 2 * W ω ≤ 2 * (μ * ∑ k, y k) ^ 2 * W ω +
      2 * ∑ k, ∑ l, y k * y l * ((X k ω - μ) * (X l ω - μ) * W ω) := hW0.mono fun ω h => by
    have hsum : ∑ k, y k * X k ω = μ * ∑ k, y k + ∑ k, y k * (X k ω - μ) := by
      rw [mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun k _ => by ring
    have hsq : ∑ k, ∑ l, y k * y l * ((X k ω - μ) * (X l ω - μ) * W ω) =
        (∑ k, y k * (X k ω - μ)) ^ 2 * W ω := by
      rw [sq, sum_mul_sum, sum_mul]
      exact sum_congr rfl fun k _ => by rw [sum_mul]; exact sum_congr rfl fun l _ => by ring
    rw [hsq, hsum]
    nlinarith [mul_nonneg h (sq_nonneg (μ * ∑ k, y k - ∑ k, y k * (X k ω - μ)))]
  have hint : Integrable (fun ω => (∑ k, y k * X k ω) ^ 2 * W ω) P := by
    refine (hR₁.add hR₂).mono' (.mul (by fun_prop) hW.aestronglyMeasurable) ?_
    filter_upwards [hle, hW0] with ω h h0
    rwa [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) h0)]
  refine ⟨hint, (integral_mono_ae hint (hR₁.add hR₂) hle).trans_eq ?_⟩
  refine (integral_add hR₁ hR₂).trans ?_
  rw [integral_const_mul, integral_const_mul,
    integral_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ => hI k l]
  simp only [integral_finsetSum _ fun l _ => hI _ l, integral_const_mul]

/-- A quadratic form with coefficients bounded by `D + O` on the diagonal and by `O` off the
diagonal. -/
private lemma sum_sum_mul_mul_le [DecidableEq ι] {I : ι → ι → ℝ} {D O : ℝ}
    (hI : ∀ k l, |I k l| ≤ (if k = l then D else 0) + O) (y : ι → ℝ) :
    ∑ k, ∑ l, y k * y l * I k l ≤ D * ∑ k, y k ^ 2 + O * (∑ k, |y k|) ^ 2 := by
  calc ∑ k, ∑ l, y k * y l * I k l
      ≤ ∑ k, ∑ l, |y k| * |y l| * ((if k = l then D else 0) + O) := by
        refine sum_le_sum fun k _ => sum_le_sum fun l _ => (le_abs_self _).trans ?_
        rw [abs_mul, abs_mul]
        exact mul_le_mul_of_nonneg_left (hI k l) (by positivity)
    _ = D * ∑ k, y k ^ 2 + O * (∑ k, |y k|) ^ 2 := by
        simp only [mul_add, sum_add_distrib, mul_ite, mul_zero, sum_ite_eq, Finset.mem_univ,
          ↓reduceIte, ← sum_mul, ← mul_sum, ← sq, sq_abs]
        ring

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
  obtain ⟨hpos, hint, hle⟩ := integral_rpow_neg_sum_mul_pi_le h01 hθ hL hu0 hu1
    (by linarith : s ≤ ∑ k, u k) (q := 4) (by norm_num) (by linarith)
  set μ := ∫ t, t ∂ρ
  set P := Measure.pi fun _ : ι => ρ
  let W (a : ι → ℝ) : ℝ := (∑ k, u k * a k) ^ (-4 : ℝ)
  have hW0 : ∀ᵐ a ∂P, 0 ≤ W a := hpos.mono fun a h => rpow_nonneg h.le _
  set E4 : ℝ := (exp 1 / (θ * s)) ^ 4 with hE4
  set E6 : ℝ := (exp 1 / (θ * s)) ^ 6 with hE6
  have hE4' : (exp 1 / (θ * s)) ^ (4 : ℝ) = E4 := by rw [hE4]; norm_cast
  have hE6' : (exp 1 / (θ * s)) ^ (6 : ℝ) = E6 := by rw [hE6]; norm_cast
  obtain ⟨hI, hIle⟩ := integral_sq_sum_mul_mul_le (X := fun k a => a k) (W := W) (μ := μ) y
    (fun k => measurable_pi_apply k)
    ((Measure.ae_forall_pi_of_ae (ι := ι) _ h01).mono fun a ha k =>
      abs_le.2 ⟨by linarith [(ha k).1], by linarith [(ha k).2]⟩) hW0 hint
  refine ⟨hI, hIle.trans ?_⟩
  -- the diagonal and the off-diagonal terms
  have hterm : ∀ k l, |∫ a, (a k - μ) * (a l - μ) * W a ∂P| ≤
      (if k = l then m₂ * (2 * E4) else 0) + 20 * m₁ ^ 2 * (2 * E6) := fun k l => by
    by_cases hkl : k = l
    · subst hkl
      obtain ⟨-, hd⟩ := integral_sq_sub_mul_rpow_neg_four_le h01 hθ hL hu0 hu1
        (by linarith : s + 1 ≤ ∑ k, u k) (by linarith) k
      rw [hE4'] at hd
      simp only [↓reduceIte, ← sq]
      rw [abs_of_nonneg (integral_nonneg_of_ae (hW0.mono fun a h => mul_nonneg (sq_nonneg _) h))]
      exact (hd.trans (by gcongr)).trans (le_add_of_nonneg_right (by positivity))
    · obtain ⟨-, hd⟩ := abs_integral_mul_sub_mul_rpow_neg_four_le h01 hθ hL hu0 hu1 hs hθs hkl
      rw [hE6'] at hd
      simp only [hkl, ↓reduceIte, zero_add]
      exact hd.trans (by gcongr)
  have hsum := sum_sum_mul_mul_le hterm y
  have hW : (μ * ∑ k, y k) ^ 2 * ∫ a, W a ∂P ≤ m₁ ^ 2 * (∑ k, y k) ^ 2 * (2 * E4) := by
    rw [mul_pow, ← hE4']
    have := integral_nonneg_of_ae hW0
    gcongr
  linarith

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
    linarith [mul_nonneg (sq_nonneg (∑ k, y k * a k)) (sq_nonneg ((Y ^ 2)⁻¹ - (Y' ^ 2)⁻¹))]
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
