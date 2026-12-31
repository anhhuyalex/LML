/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Moments.SubExponential
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.Matrix.Defs
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Moment.ExpMoment
import LeanMachineLearning.ForMathlib.MeasureTheory.Order.FinsetSup
import LeanMachineLearning.ForMathlib.Probability.Moments.ExpNormFiniteFamily
import LeanMachineLearning.ForMathlib.Probability.Moments.SubExponentialWeightedSum
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The images of finitely many vectors under a random matrix with sub-exponential entries

Let `A` be a random matrix with independent sub-exponential entries, and let `v t` be finitely many
vectors with norm at most `1` whose coordinates are at most `r` in absolute value. This file bounds
the mean and the tail of `maxₜ ‖A v(t)‖²`. For a small `r` the bound uses the exponential moments
of the entries far beyond the range that a bound for the operator norm could use, because in
`⟪y, A v⟫` the coefficient of an entry is at most `r ‖y‖`. For example, let `A` have `N` columns and
let the vectors be the `2 ^ N` vectors of signs divided by `√N`. If the entries have a small
variance and exponential moments of high order, then `maxₜ ‖A v(t)‖` is much smaller than `√N`.

## Main results

* `ProbabilityTheory.iIndepFun.integral_sup'_sum_sq_mul_le`: the bound for the mean of the maximum.
* `ProbabilityTheory.iIndepFun.measureReal_sq_le_sup'_sum_sq_mul_le`: the bound for the tail.

## References

* [R. Vershynin, *High-Dimensional Probability*, 2018], Section 4.4, for the method of nets.
-/

public section

open MeasureTheory
open scoped RealInnerProductSpace

namespace ProbabilityTheory

variable {Ω κ ι T : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [Fintype κ] [Fintype ι]
  {A : Ω → Matrix κ ι ℝ} {V b r l : ℝ}

/-- The bilinear forms of a random matrix with independent sub-exponential entries. -/
private theorem hasSubexponentialMGF_inner_image
    (hA : iIndepFun (fun (p : κ × ι) ω => A ω p.1 p.2) P)
    (hX : ∀ a i, HasSubexponentialMGF (fun ω => A ω a i) V b P) (hV : 0 ≤ V) (hb : 0 ≤ b)
    {u : ι → ℝ} (hu : ∑ i, u i ^ 2 ≤ 1) (hr : ∀ i, |u i| ≤ r) {y : EuclideanSpace ℝ κ}
    (hy : ‖y‖ ≤ 1) :
    HasSubexponentialMGF
      (fun ω => ⟪y, (WithLp.toLp 2 fun a => ∑ i, A ω a i * u i : EuclideanSpace ℝ κ)⟫)
      V (r * b) P := by
  have hy2 : ∑ a, y a ^ 2 ≤ 1 := by
    rw [← EuclideanSpace.real_norm_sq_eq]
    exact pow_le_one₀ (norm_nonneg _) hy
  have hya (a : κ) : |y a| ≤ 1 := (PiLp.norm_apply_le y a).trans hy
  have h := HasSubexponentialMGF.fun_sum_mul_of_iIndepFun hA (V := fun _ => V) hb
    (fun p => hX p.1 p.2) (a := fun p => y p.1 * u p.2) (c := r) fun p => by
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (hya _)).trans (hr _)
  have he (ω : Ω) : ∑ p : κ × ι, y p.1 * u p.2 * A ω p.1 p.2 =
      ⟪y, (WithLp.toLp 2 fun a => ∑ i, A ω a i * u i : EuclideanSpace ℝ κ)⟫ := by
    simp only [Fintype.sum_prod_type, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
      Finset.sum_mul]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun i _ => by ring
  simp only [he] at h
  refine h.mono ?_ le_rfl
  simp only [mul_pow, ← Finset.sum_mul, Fintype.sum_prod_type, ← Finset.mul_sum]
  exact mul_le_of_le_one_left hV
    ((mul_le_of_le_one_right (Finset.sum_nonneg fun _ _ => sq_nonneg _) hu).trans hy2)

/-- The exponential moments of the largest norm of the images of finitely many vectors. -/
private theorem integral_exp_mul_sup'_norm_image_le {s : Finset T} (hs : s.Nonempty)
    (hA : iIndepFun (fun (p : κ × ι) ω => A ω p.1 p.2) P)
    (hX : ∀ a i, HasSubexponentialMGF (fun ω => A ω a i) V b P) (hV : 0 ≤ V) (hb : 0 ≤ b)
    {v : T → ι → ℝ} (hv : ∀ t ∈ s, ∑ i, v t i ^ 2 ≤ 1) (hr : ∀ t ∈ s, ∀ i, |v t i| ≤ r)
    (hl : 0 < l) (hlr : l * r * b ≤ 1) :
    Integrable (fun ω => Real.exp (l / 2 * s.sup' hs fun t =>
        ‖(WithLp.toLp 2 fun a => ∑ i, A ω a i * v t i : EuclideanSpace ℝ κ)‖)) P ∧
      ∫ ω, Real.exp (l / 2 * s.sup' hs fun t =>
        ‖(WithLp.toLp 2 fun a => ∑ i, A ω a i * v t i : EuclideanSpace ℝ κ)‖) ∂P ≤
          Real.exp (Real.log s.card + Fintype.card κ * Real.log 5 + V * l ^ 2 / 2) := by
  let ξ (t : T) (ω : Ω) : EuclideanSpace ℝ κ := WithLp.toLp 2 fun a => ∑ i, A ω a i * v t i
  have hξ (t : T) : AEStronglyMeasurable (ξ t) P :=
    ((PiLp.continuous_toLp 2 _).measurable.comp_aemeasurable (AEMeasurable.of_eval fun a =>
      Finset.aemeasurable_fun_sum _ fun i _ =>
        (hX a i).aemeasurable.mul_const _)).aestronglyMeasurable
  have hmgf (t : T) (ht : t ∈ s) (y : EuclideanSpace ℝ κ) (hy : ‖y‖ ≤ 1) :=
    hasSubexponentialMGF_inner_image hA hX hV hb (hv t ht) (hr t ht) hy
  have hlb : r * b * |l| ≤ 1 := by rwa [abs_of_pos hl, mul_right_comm, mul_comm r]
  obtain ⟨h1, h2⟩ := integral_exp_mul_sup'_norm_le (ξ := ξ) (l := l) hs hl.le (fun t _ => hξ t)
    (fun t ht y hy => (hmgf t ht y hy).integrable_exp_mul l hlb)
    fun t ht y hy => (hmgf t ht y hy).mgf_le l hlb
  refine ⟨h1, h2.trans_eq ?_⟩
  have h5 : Real.exp (Fintype.card κ * Real.log 5) = 5 ^ Module.finrank ℝ (EuclideanSpace ℝ κ) := by
    rw [Real.exp_natCast_mul, Real.exp_log (by norm_num), finrank_euclideanSpace]
  rw [Real.exp_add, Real.exp_add, Real.exp_log (Nat.cast_pos.2 hs.card_pos), h5]

/-- **The images of finitely many vectors under a random matrix.** Let the entries of the random
matrix `A` with `m` rows be independent and sub-exponential with the parameters `V` and `b`. Let
`v t`, for `t ∈ s`, be vectors with norm at most `1` and coordinates in `[-r, r]`. Then for every
`l > 0` with `l r b ≤ 1` the mean of `maxₜ ‖A v(t)‖²` is at most
`16 / l² (4 + (log |s| + m log 5 + V l² / 2)²)`. -/
theorem iIndepFun.integral_sup'_sum_sq_mul_le {s : Finset T} (hs : s.Nonempty)
    (hA : iIndepFun (fun (p : κ × ι) ω => A ω p.1 p.2) P)
    (hX : ∀ a i, HasSubexponentialMGF (fun ω => A ω a i) V b P) (hV : 0 ≤ V) (hb : 0 ≤ b)
    {v : T → ι → ℝ} (hv : ∀ t ∈ s, ∑ i, v t i ^ 2 ≤ 1) (hr : ∀ t ∈ s, ∀ i, |v t i| ≤ r)
    (hl : 0 < l) (hlr : l * r * b ≤ 1) :
    Integrable (fun ω => s.sup' hs fun t => ∑ a, (∑ i, A ω a i * v t i) ^ 2) P ∧
      ∫ ω, s.sup' hs (fun t => ∑ a, (∑ i, A ω a i * v t i) ^ 2) ∂P ≤
        16 / l ^ 2 * (4 + (Real.log s.card + Fintype.card κ * Real.log 5 + V * l ^ 2 / 2) ^ 2) := by
  have := hA.isProbabilityMeasure
  obtain ⟨h1, h2⟩ := integral_exp_mul_sup'_norm_image_le hs hA hX hV hb hv hr hl hlr
  let ξ (t : T) (ω : Ω) : EuclideanSpace ℝ κ := WithLp.toLp 2 fun a => ∑ i, A ω a i * v t i
  have hn0 (ω : Ω) : 0 ≤ s.sup' hs fun t => ‖ξ t ω‖ :=
    (norm_nonneg _).trans (Finset.le_sup' (fun t => ‖ξ t ω‖) hs.choose_spec)
  obtain ⟨h3, h4⟩ := integral_pow_le_of_integral_exp_le
    (.of_forall fun ω => mul_nonneg (by positivity) (hn0 ω)) h1 h2 2
  have hle (ω : Ω) : s.sup' hs (fun t => ∑ a, (∑ i, A ω a i * v t i) ^ 2) ≤
      4 / l ^ 2 * (l / 2 * s.sup' hs fun t => ‖ξ t ω‖) ^ 2 := by
    have e : 4 / l ^ 2 * (l / 2 * s.sup' hs fun t => ‖ξ t ω‖) ^ 2 =
        (s.sup' hs fun t => ‖ξ t ω‖) ^ 2 := by
      field_simp
      norm_num
    rw [e]
    refine Finset.sup'_le _ _ fun t ht => ?_
    refine (EuclideanSpace.real_norm_sq_eq (ξ t ω)).symm.trans_le
      (pow_le_pow_left₀ (norm_nonneg _) (Finset.le_sup' (fun t => ‖ξ t ω‖) ht) 2)
  have hm : AEStronglyMeasurable
      (fun ω => s.sup' hs fun t => ∑ a, (∑ i, A ω a i * v t i) ^ 2) P :=
    Finset.aestronglyMeasurable_fun_sup' hs fun t _ =>
      (Finset.aemeasurable_fun_sum _ fun a _ => (Finset.aemeasurable_fun_sum _ fun i _ =>
        (hX a i).aemeasurable.mul_const _).pow_const 2).aestronglyMeasurable
  have hint := (h3.const_mul (4 / l ^ 2)).mono' hm (.of_forall fun ω => by
    rw [Real.norm_of_nonneg ((Finset.sum_nonneg fun _ _ => sq_nonneg _).trans
      (Finset.le_sup' (fun t => ∑ a, (∑ i, A ω a i * v t i) ^ 2) hs.choose_spec))]
    exact hle ω)
  refine ⟨hint, (integral_mono hint (h3.const_mul _) hle).trans ?_⟩
  rw [integral_const_mul]
  refine (mul_le_mul_of_nonneg_left h4 (by positivity)).trans_eq ?_
  ring

/-- **The tail of the largest image.** Under the assumptions of
`iIndepFun.integral_sup'_sum_sq_mul_le`, for every `u ≥ 0` the probability of `maxₜ ‖A v(t)‖² ≥ u²`
is at most `exp (log |s| + m log 5 + V l² / 2 - l u / 2)`. -/
theorem iIndepFun.measureReal_sq_le_sup'_sum_sq_mul_le {s : Finset T} (hs : s.Nonempty)
    (hA : iIndepFun (fun (p : κ × ι) ω => A ω p.1 p.2) P)
    (hX : ∀ a i, HasSubexponentialMGF (fun ω => A ω a i) V b P) (hV : 0 ≤ V) (hb : 0 ≤ b)
    {v : T → ι → ℝ} (hv : ∀ t ∈ s, ∑ i, v t i ^ 2 ≤ 1) (hr : ∀ t ∈ s, ∀ i, |v t i| ≤ r)
    (hl : 0 < l) (hlr : l * r * b ≤ 1) {u : ℝ} (hu : 0 ≤ u) :
    P.real {ω | u ^ 2 ≤ s.sup' hs fun t => ∑ a, (∑ i, A ω a i * v t i) ^ 2} ≤
      Real.exp (Real.log s.card + Fintype.card κ * Real.log 5 + V * l ^ 2 / 2 - l * u / 2) := by
  have := hA.isProbabilityMeasure
  obtain ⟨h1, h2⟩ := integral_exp_mul_sup'_norm_image_le hs hA hX hV hb hv hr hl hlr
  let ξ (t : T) (ω : Ω) : EuclideanSpace ℝ κ := WithLp.toLp 2 fun a => ∑ i, A ω a i * v t i
  have hsub : {ω | u ^ 2 ≤ s.sup' hs fun t => ∑ a, (∑ i, A ω a i * v t i) ^ 2} ⊆
      {ω | Real.exp (l * u / 2) ≤ Real.exp (l / 2 * s.sup' hs fun t => ‖ξ t ω‖)} := fun ω hω => by
    obtain ⟨t, ht, h⟩ := (Finset.le_sup'_iff hs (f := fun t =>
      ∑ a, (∑ i, A ω a i * v t i) ^ 2)).1 hω
    have h3 : u ≤ ‖ξ t ω‖ := (sq_le_sq₀ hu (norm_nonneg _)).1
      (h.trans_eq (EuclideanSpace.real_norm_sq_eq (ξ t ω)).symm)
    refine Real.exp_le_exp.2 ((mul_div_right_comm l u 2).trans_le ?_)
    exact mul_le_mul_of_nonneg_left (h3.trans (Finset.le_sup' (fun t => ‖ξ t ω‖) ht))
      (by positivity)
  have h3 := mul_meas_ge_le_integral_of_nonneg (.of_forall fun ω => (Real.exp_pos _).le) h1
    (Real.exp (l * u / 2))
  rw [Real.exp_sub, le_div_iff₀' (Real.exp_pos _)]
  exact (mul_le_mul_of_nonneg_left (measureReal_mono hsub) (Real.exp_pos _).le).trans (h3.trans h2)

end ProbabilityTheory
