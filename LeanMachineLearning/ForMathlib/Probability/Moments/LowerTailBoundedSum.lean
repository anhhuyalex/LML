/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Probability.Moments.Basic
public import Mathlib.MeasureTheory.Measure.Real

/-!
# Lower tail of a sum of independent variables in `[0, 1]`, uniformly over a finite family

Talagrand, *Mean Field Models for Spin Glasses*, Lemma 4.3.9. If `X₁, …, X_N` are independent with
values in `[0, 1]` and `S = ∑ E Xᵢ`, then `E exp (-∑ Xᵢ) ≤ exp (-S / 2)` since
`exp (-x) ≤ 1 - x / 2 ≤ exp (-x / 2)` on `[0, 1]`, so the Chernoff bound at `-1` gives
`P (∑ Xᵢ ≤ a) ≤ exp (a - S / 2)`. A union bound over a finite family of such sums, with threshold
`S v / 2 - log |A| - t`, gives total failure probability at most `exp (-t)`. No identical laws, and
no dependence between the test points, are needed; the sums may be indexed by any finite set.
-/

@[expose] public section

open MeasureTheory Finset

namespace ProbabilityTheory

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- `exp (-x) ≤ 1 - x / 2` for `x ∈ [0, 1]`. -/
theorem _root_.Real.exp_neg_le_one_sub_div_two {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    Real.exp (-x) ≤ 1 - x / 2 := by
  have h2 : Real.exp (-x) * (1 + x) ≤ 1 :=
    calc Real.exp (-x) * (1 + x) ≤ Real.exp (-x) * Real.exp x := by
          gcongr; linarith [Real.add_one_le_exp x]
      _ = 1 := by rw [← Real.exp_add]; simp
  refine le_of_mul_le_mul_right ?_ (by linarith : 0 < 1 + x)
  nlinarith [mul_nonneg h0 (sub_nonneg.2 h1)]

/-- `exp (-X)` is integrable for a nonnegative almost everywhere measurable `X`. -/
theorem integrable_exp_neg_mul_of_nonneg {X : Ω → ℝ} [IsFiniteMeasure P] (hX : AEMeasurable X P)
    (h0 : ∀ᵐ ω ∂P, 0 ≤ X ω) : Integrable (fun ω => Real.exp (-1 * X ω)) P :=
  (integrable_const (1 : ℝ)).mono' ((hX.const_mul (-1)).exp.aestronglyMeasurable) (by
    filter_upwards [h0] with ω h
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.2 (by linarith))

/-- For `0 ≤ X ≤ 1` almost everywhere, `E exp (-X) ≤ exp (-E X / 2)`. -/
theorem mgf_neg_one_le_exp_neg_half {X : Ω → ℝ} [IsProbabilityMeasure P] (hX : AEMeasurable X P)
    (h0 : ∀ᵐ ω ∂P, 0 ≤ X ω) (h1 : ∀ᵐ ω ∂P, X ω ≤ 1) :
    mgf X P (-1) ≤ Real.exp (-(P[X] / 2)) := by
  have hint : Integrable X P := (integrable_const (1 : ℝ)).mono' hX.aestronglyMeasurable (by
    filter_upwards [h0, h1] with ω a b
    rw [Real.norm_eq_abs, abs_of_nonneg a]
    exact b)
  calc mgf X P (-1) = P[fun ω => Real.exp (-1 * X ω)] := rfl
    _ ≤ P[fun ω => 1 - X ω / 2] :=
        integral_mono_ae (integrable_exp_neg_mul_of_nonneg hX h0)
          ((integrable_const _).sub (hint.div_const 2)) (by
            filter_upwards [h0, h1] with ω a b
            simpa using Real.exp_neg_le_one_sub_div_two a b)
    _ = 1 - P[X] / 2 := by
        rw [integral_sub (integrable_const _) (hint.div_const 2), integral_div]; simp
    _ ≤ Real.exp (-(P[X] / 2)) := by linarith [Real.add_one_le_exp (-(P[X] / 2))]

variable {ι : Type*} [Fintype ι]

/-- **Lower tail of a sum of independent variables in `[0, 1]`.** For independent `Xᵢ` with
`0 ≤ Xᵢ ≤ 1` almost everywhere, `P (∑ Xᵢ ≤ a) ≤ exp (a - (∑ E Xᵢ) / 2)`. -/
theorem measureReal_sum_le_le_exp [IsProbabilityMeasure P] {X : ι → Ω → ℝ}
    (hind : iIndepFun X P) (hX : ∀ i, AEMeasurable (X i) P) (h0 : ∀ i, ∀ᵐ ω ∂P, 0 ≤ X i ω)
    (h1 : ∀ i, ∀ᵐ ω ∂P, X i ω ≤ 1) (a : ℝ) :
    P.real {ω | ∑ i, X i ω ≤ a} ≤ Real.exp (a - (∑ i, P[X i]) / 2) := by
  have hsum : AEMeasurable (∑ i, X i) P := Finset.aemeasurable_sum _ fun i _ => hX i
  have hnn : ∀ᵐ ω ∂P, 0 ≤ (∑ i, X i) ω := by
    filter_upwards [ae_all_iff.2 h0] with ω h
    simpa only [Finset.sum_apply] using Finset.sum_nonneg fun i _ => h i
  have hmgf : mgf (∑ i, X i) P (-1) ≤ Real.exp (-((∑ i, P[X i]) / 2)) := by
    rw [hind.mgf_sum₀ hX]
    calc ∏ i, mgf (X i) P (-1) ≤ ∏ i, Real.exp (-(P[X i] / 2)) :=
          Finset.prod_le_prod₀ (fun i _ => mgf_nonneg) fun i _ =>
            mgf_neg_one_le_exp_neg_half (hX i) (h0 i) (h1 i)
      _ = Real.exp (-((∑ i, P[X i]) / 2)) := by
          rw [← Real.exp_sum, Finset.sum_neg_distrib, Finset.sum_div]
  have hcher := measure_le_le_exp_mul_mgf (μ := P) (X := ∑ i, X i) a (t := -1) (by norm_num)
    (integrable_exp_neg_mul_of_nonneg hsum hnn)
  simp only [Finset.sum_apply] at hcher
  refine hcher.trans ?_
  rw [neg_neg, one_mul, sub_eq_add_neg, Real.exp_add]
  exact mul_le_mul_of_nonneg_left (by simpa using hmgf) (Real.exp_pos _).le

/-- **Uniform lower tail over a finite family (Talagrand, Lemma 4.3.9).** For each `v` in a finite
set `A` let `X v i` (`i ∈ ι`) be independent with values in `[0, 1]` almost everywhere, with no
relation between different `v`. With probability at least `1 - exp (-t)`, simultaneously for all
`v ∈ A`, `∑ᵢ X v i > (∑ᵢ E X v i) / 2 - log |A| - t`. -/
theorem measureReal_exists_sum_le_le_exp {V : Type*} [IsProbabilityMeasure P] (A : Finset V)
    {X : V → ι → Ω → ℝ} (hind : ∀ v, iIndepFun (X v) P) (hX : ∀ v i, AEMeasurable (X v i) P)
    (h0 : ∀ v i, ∀ᵐ ω ∂P, 0 ≤ X v i ω) (h1 : ∀ v i, ∀ᵐ ω ∂P, X v i ω ≤ 1) (t : ℝ) :
    P.real {ω | ∃ v ∈ A, ∑ i, X v i ω ≤ (∑ i, P[X v i]) / 2 - Real.log A.card - t} ≤
      Real.exp (-t) := by
  rcases A.eq_empty_or_nonempty with rfl | hA
  · simp [(Real.exp_pos _).le]
  have hcard : (0 : ℝ) < A.card := by exact_mod_cast hA.card_pos
  have hU : {ω | ∃ v ∈ A, ∑ i, X v i ω ≤ (∑ i, P[X v i]) / 2 - Real.log A.card - t} =
      ⋃ v ∈ A, {ω | ∑ i, X v i ω ≤ (∑ i, P[X v i]) / 2 - Real.log A.card - t} := by
    ext ω; simp
  rw [hU]
  refine (measureReal_biUnion_finset_le A _).trans ?_
  calc ∑ v ∈ A, P.real {ω | ∑ i, X v i ω ≤ (∑ i, P[X v i]) / 2 - Real.log A.card - t}
      ≤ ∑ _v ∈ A, Real.exp (-Real.log A.card - t) :=
        sum_le_sum fun v _ => by
          refine (measureReal_sum_le_le_exp (hind v) (hX v) (h0 v) (h1 v) _).trans_eq ?_
          congr 1; ring
    _ = Real.exp (-t) := by
        rw [sum_const, nsmul_eq_mul, sub_eq_add_neg, Real.exp_add, Real.exp_neg,
          Real.exp_log hcard]
        field_simp

end ProbabilityTheory
