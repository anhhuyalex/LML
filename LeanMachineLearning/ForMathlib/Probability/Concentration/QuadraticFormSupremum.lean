/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Moments.Variance
public import TauCeti.Probability.Moments.SubGamma
import LeanMachineLearning.ForMathlib.Probability.Concentration.SelfControlledVarianceProxy
import LeanMachineLearning.ForMathlib.Probability.OneSidedEfronStein
import TauCeti.LinearAlgebra.Matrix.QuadraticForm
import TauCeti.Probability.Moments.Basic

/-!
# The supremum of finitely many quadratic forms in independent bounded variables

Let `x i` be independent centred variables with `|x i| ≤ 1`, for example independent signs. Let
`M t` be finitely many symmetric matrices with a zero diagonal. This file bounds the fluctuations of
the supremum `Z = ⨆ t, x ⬝ᵥ M t *ᵥ x` in terms of `W = ⨆ t, ∑ i, (M t *ᵥ x) i ^ 2`, whose
expectation is the variance proxy, and of a bound `B` for the squared operator norms of the `M t`.

Both suprema have the same structure. If one coordinate of `x` is resampled, the drop of a supremum
is at most the drop of the function that attains it at `x`, and the sum of the mean squared drops is
at most `8 W` for `Z` and `8 B W` for `W`. Thus `W` is a variance proxy for `Z` that controls
itself.

## Main results

* `ProbabilityTheory.sum_lintegral_sq_max_ciSup_sub_le`: the mean squared drops of a finite supremum
  under a one-sided linear bound for the differences.
* `ProbabilityTheory.variance_ciSup_dotProduct_mulVec_pi_le`: `Var Z ≤ 8 E W`.
* `ProbabilityTheory.variance_ciSup_sum_sq_mulVec_pi_le`: `Var W ≤ 8 B E W`.
* `ProbabilityTheory.hasSubgammaMGF_ciSup_sum_sq_mulVec_pi`: `W - E W` is sub-gamma with the
  variance factor `8 B E W` and the scale `4 B`.
* `ProbabilityTheory.integrable_and_cgf_ciSup_dotProduct_mulVec_pi_le`:
  `log E exp (s Z) ≤ s E Z + 4 s² E W / (1 - 4 √B s)²`.
* `ProbabilityTheory.hasSubgammaMGF_ciSup_dotProduct_mulVec_pi`: `Z - E Z` is sub-gamma with the
  variance factor `8 E W` and the scale `8 √B`.

## References

* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities*, Oxford University Press
  (2013), Exercise 6.9. The book has the variance factor `16 E W` and the scale `64 B`
  in the last bound. This scale is wrong, see
  `ProbabilityTheory.exists_lt_log_mgf_dotProduct_mulVec_pi_rademacherMeasure`.
-/

public section

open MeasureTheory Real Set Function Matrix
open scoped NNReal ENNReal

namespace ProbabilityTheory

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Finite κ] [Nonempty κ] {P : ι → Measure ℝ}
  [∀ i, IsProbabilityMeasure (P i)]

/-- The mean squared distance of a centred variable with values in `[-1, 1]` from a point of
`[-1, 1]` is at most two. -/
private theorem integrable_and_integral_sub_sq_le_two {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h1 : ∀ᵐ y ∂μ, |y| ≤ 1) (h0 : ∫ y, y ∂μ = 0) {a : ℝ} (ha : |a| ≤ 1) :
    Integrable (fun y ↦ (a - y) ^ 2) μ ∧ ∫ y, (a - y) ^ 2 ∂μ ≤ 2 := by
  have hi : Integrable (fun y : ℝ ↦ y) μ :=
    .of_bound (C := 1) measurable_id.aestronglyMeasurable h1
  have hi2 : Integrable (fun y : ℝ ↦ y ^ 2) μ := by
    refine .of_bound (C := 1) (by fun_prop) ?_
    filter_upwards [h1] with y hy
    rw [norm_pow, Real.norm_eq_abs]
    exact pow_le_one₀ (abs_nonneg y) hy
  have h (y : ℝ) : (a - y) ^ 2 = a ^ 2 - 2 * a * y + y ^ 2 := by ring
  have hc : Integrable (fun y ↦ a ^ 2 - 2 * a * y) μ := (integrable_const _).sub (hi.const_mul _)
  simp only [h]
  refine ⟨hc.add hi2, ?_⟩
  have h2 : ∫ y, y ^ 2 ∂μ ≤ 1 := by
    refine (integral_mono_ae hi2 (integrable_const 1) ?_).trans_eq (by simp)
    filter_upwards [h1] with y hy using (sq_le_one_iff_abs_le_one y).2 hy
  rw [integral_add hc hi2, integral_sub (integrable_const _) (hi.const_mul _), integral_const_mul,
    h0]
  simp only [integral_const, probReal_univ, one_smul, mul_zero, sub_zero]
  linarith [(sq_le_one_iff_abs_le_one a).2 ha]

/-- **The mean squared drops of a finite supremum.** Let the coordinates be centred with values in
`[-1, 1]`. Suppose that `h t x - h t (update x i y) ≤ (x i - y) g t i` at a point `x`, for instance
because `g t` is a subgradient of the convex function `h t` at `x`, and that `∑ i, g t i ^ 2 ≤ v`.
Then the sum over the coordinates of the mean squared drops of `⨆ t, h t` at `x` is at most
`2 v`. -/
theorem sum_lintegral_sq_max_ciSup_sub_le (h1 : ∀ i, ∀ᵐ y ∂P i, |y| ≤ 1)
    (h0 : ∀ i, ∫ y, y ∂P i = 0) {h : κ → (ι → ℝ) → ℝ} {x : ι → ℝ} (hx : ∀ i, |x i| ≤ 1)
    {g : κ → ι → ℝ} {v : ℝ} (hg : ∀ t i y, h t x - h t (update x i y) ≤ (x i - y) * g t i)
    (hv : ∀ t, ∑ i, g t i ^ 2 ≤ v) :
    ∑ i, ∫⁻ y, ENNReal.ofReal (max ((⨆ t, h t x) - ⨆ t, h t (update x i y)) 0 ^ 2) ∂P i ≤
      ENNReal.ofReal (2 * v) := by
  obtain ⟨t, ht⟩ := exists_eq_ciSup_of_finite (f := fun t ↦ h t x)
  have hdrop (i : ι) (y : ℝ) : max ((⨆ t, h t x) - ⨆ t, h t (update x i y)) 0 ^ 2 ≤
      g t i ^ 2 * (x i - y) ^ 2 := by
    have h2 : h t (update x i y) ≤ ⨆ t, h t (update x i y) :=
      le_ciSup (Set.finite_range fun t ↦ h t (update x i y)).bddAbove t
    rw [← mul_pow, sq_le_sq, abs_of_nonneg (le_max_right _ _)]
    rw [← ht, mul_comm (g t i)]
    exact max_le (((sub_le_sub_left h2 _).trans (hg t i y)).trans (le_abs_self _)) (abs_nonneg _)
  have hi (i : ι) : ∫⁻ y, ENNReal.ofReal
      (max ((⨆ t, h t x) - ⨆ t, h t (update x i y)) 0 ^ 2) ∂P i ≤
      ENNReal.ofReal (2 * g t i ^ 2) := by
    obtain ⟨hint, hle⟩ := integrable_and_integral_sub_sq_le_two (h1 i) (h0 i) (hx i)
    refine (lintegral_mono fun y ↦ ENNReal.ofReal_le_ofReal (hdrop i y)).trans ?_
    rw [← ofReal_integral_eq_lintegral_ofReal (hint.const_mul _)
      (.of_forall fun y ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)), integral_const_mul, mul_comm 2]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hle (sq_nonneg _))
  refine (Finset.sum_le_sum fun i _ ↦ hi i).trans ?_
  rw [← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ by positivity, ← Finset.mul_sum]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hv t) zero_le_two)

variable {M : κ → Matrix ι ι ℝ} {B : ℝ≥0}

omit [∀ i, IsProbabilityMeasure (P i)] [DecidableEq ι] in
/-- Independent coordinates with values in `[-1, 1]` have these values simultaneously. -/
private theorem ae_pi_forall_abs_le [∀ i, SigmaFinite (P i)] (h1 : ∀ i, ∀ᵐ y ∂P i, |y| ≤ 1) :
    ∀ᵐ x ∂Measure.pi P, ∀ i, |x i| ≤ 1 :=
  ae_all_iff.2 fun i ↦ (Measure.quasiMeasurePreserving_eval P i).ae (h1 i)

omit [DecidableEq ι] [Nonempty κ] in
private theorem measurable_ciSup_sum_sq_mulVec :
    Measurable fun x : ι → ℝ ↦ ⨆ t, ∑ i, (M t *ᵥ x) i ^ 2 :=
  .iSup fun t ↦ (by fun_prop : Continuous fun x ↦ ∑ i, (M t *ᵥ x) i ^ 2).measurable

omit [DecidableEq ι] [Nonempty κ] in
private theorem measurable_ciSup_dotProduct_mulVec :
    Measurable fun x : ι → ℝ ↦ ⨆ t, x ⬝ᵥ M t *ᵥ x :=
  .iSup fun t ↦ (by fun_prop : Continuous fun x ↦ x ⬝ᵥ M t *ᵥ x).measurable

omit [DecidableEq ι] [Finite κ] [Nonempty κ] in
private theorem ciSup_sum_sq_mulVec_nonneg (x : ι → ℝ) : 0 ≤ ⨆ t, ∑ i, (M t *ᵥ x) i ^ 2 :=
  Real.iSup_nonneg fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

omit [DecidableEq ι] [Finite κ] in
private theorem ciSup_sum_sq_mulVec_le (hB : ∀ t x, ∑ i, (M t *ᵥ x) i ^ 2 ≤ B * ∑ i, x i ^ 2)
    {x : ι → ℝ} (hx : ∀ i, |x i| ≤ 1) :
    ⨆ t, ∑ i, (M t *ᵥ x) i ^ 2 ≤ B * Fintype.card ι := by
  refine ciSup_le fun t ↦ (hB t x).trans (mul_le_mul_of_nonneg_left ?_ B.coe_nonneg)
  calc ∑ i, x i ^ 2 ≤ Finset.univ.card • (1 : ℝ) :=
        Finset.sum_le_card_nsmul _ _ 1 fun i _ ↦ (sq_le_one_iff_abs_le_one _).2 (hx i)
    _ = Fintype.card ι := by simp

/-- The sum of the mean squared drops of the supremum of the quadratic forms. -/
private theorem sum_lintegral_sq_max_dotProduct_mulVec_le (h1 : ∀ i, ∀ᵐ y ∂P i, |y| ≤ 1)
    (h0 : ∀ i, ∫ y, y ∂P i = 0) (hM : ∀ t, (M t).IsSymm) (hd : ∀ t i, M t i i = 0)
    {x : ι → ℝ} (hx : ∀ i, |x i| ≤ 1) :
    ∑ i, ∫⁻ y, ENNReal.ofReal (max ((⨆ t, x ⬝ᵥ M t *ᵥ x) -
        ⨆ t, update x i y ⬝ᵥ M t *ᵥ update x i y) 0 ^ 2) ∂P i ≤
      ENNReal.ofReal (8 * ⨆ t, ∑ i, (M t *ᵥ x) i ^ 2) := by
  refine (sum_lintegral_sq_max_ciSup_sub_le (h := fun t x ↦ x ⬝ᵥ M t *ᵥ x) h1 h0 hx
    (g := fun t i ↦ 2 * (M t *ᵥ x) i) (v := 4 * ⨆ t, ∑ i, (M t *ᵥ x) i ^ 2)
    (fun t i y ↦ ?_) fun t ↦ ?_).trans_eq (by ring_nf)
  · have hu : update x i y = x + (y - x i) • Pi.single i 1 := by
      ext j
      rcases eq_or_ne j i with rfl | hj <;> simp [*]
    rw [hu, (hM t).dotProduct_mulVec_add_smul]
    simp only [single_dotProduct, one_mul, mulVec_single_one, col_apply, hd]
    linarith
  · simp only [mul_pow, ← Finset.mul_sum]
    have h2 := le_ciSup (Set.finite_range fun t ↦ ∑ i, (M t *ᵥ x) i ^ 2).bddAbove t
    linarith

/-- The sum of the mean squared drops of the supremum of the squared lengths. -/
private theorem sum_lintegral_sq_max_sum_sq_mulVec_le (h1 : ∀ i, ∀ᵐ y ∂P i, |y| ≤ 1)
    (h0 : ∀ i, ∫ y, y ∂P i = 0) (hM : ∀ t, (M t).IsSymm)
    (hB : ∀ t x, ∑ i, (M t *ᵥ x) i ^ 2 ≤ B * ∑ i, x i ^ 2) {x : ι → ℝ} (hx : ∀ i, |x i| ≤ 1) :
    ∑ i, ∫⁻ y, ENNReal.ofReal (max ((⨆ t, ∑ j, (M t *ᵥ x) j ^ 2) -
        ⨆ t, ∑ j, (M t *ᵥ update x i y) j ^ 2) 0 ^ 2) ∂P i ≤
      ENNReal.ofReal (8 * B * ⨆ t, ∑ i, (M t *ᵥ x) i ^ 2) := by
  refine (sum_lintegral_sq_max_ciSup_sub_le (h := fun t x ↦ ∑ j, (M t *ᵥ x) j ^ 2) h1 h0 hx
    (g := fun t i ↦ 2 * (M t *ᵥ (M t *ᵥ x)) i) (v := 4 * (B * ⨆ t, ∑ i, (M t *ᵥ x) i ^ 2))
    (fun t i y ↦ ?_) fun t ↦ ?_).trans_eq (by ring_nf)
  · have hu : update x i y = x + (y - x i) • Pi.single i 1 := by
      ext j
      rcases eq_or_ne j i with rfl | hj <;> simp [*]
    have hs : (M t *ᵥ (M t *ᵥ x)) i = ∑ j, M t j i * (M t *ᵥ x) j := by
      rw [mulVec, dotProduct]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [(hM t).apply]
    rw [hs, hu, ← Finset.sum_sub_distrib]
    simp only [mulVec_add, mulVec_smul, mulVec_single_one, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, col_apply]
    linarith [sq_nonneg ((y - x i) * M t j i)]
  · simp only [mul_pow, ← Finset.mul_sum]
    have h2 := le_ciSup (Set.finite_range fun t ↦ ∑ i, (M t *ᵥ x) i ^ 2).bddAbove t
    have h3 := (hB t (M t *ᵥ x)).trans (mul_le_mul_of_nonneg_left h2 B.coe_nonneg)
    linarith

omit [DecidableEq ι] in
private theorem integrable_ciSup_sum_sq_mulVec (h1 : ∀ i, ∀ᵐ y ∂P i, |y| ≤ 1)
    (hB : ∀ t x, ∑ i, (M t *ᵥ x) i ^ 2 ≤ B * ∑ i, x i ^ 2) :
    Integrable (fun x ↦ ⨆ t, ∑ i, (M t *ᵥ x) i ^ 2) (Measure.pi P) := by
  refine .of_bound (C := B * Fintype.card ι) measurable_ciSup_sum_sq_mulVec.aestronglyMeasurable ?_
  filter_upwards [ae_pi_forall_abs_le h1] with x hx
  rw [Real.norm_eq_abs, abs_of_nonneg (ciSup_sum_sq_mulVec_nonneg x)]
  exact ciSup_sum_sq_mulVec_le hB hx

omit [DecidableEq ι] [Nonempty κ] in
/-- The squared lengths are bounded by the squared Frobenius norm, so some bound exists. -/
private theorem exists_forall_sum_sq_mulVec_le (M : κ → Matrix ι ι ℝ) :
    ∃ B : ℝ≥0, ∀ t x, ∑ i, (M t *ᵥ x) i ^ 2 ≤ B * ∑ i, x i ^ 2 := by
  have h0 (t : κ) : 0 ≤ ∑ i, ∑ j, M t i j ^ 2 := by positivity
  refine ⟨⟨⨆ t, ∑ i, ∑ j, M t i j ^ 2, Real.iSup_nonneg h0⟩, fun t x ↦ ?_⟩
  have h2 : ∑ i, ∑ j, M t i j ^ 2 ≤ ⨆ t, ∑ i, ∑ j, M t i j ^ 2 :=
    le_ciSup (Set.finite_range fun t ↦ ∑ i, ∑ j, M t i j ^ 2).bddAbove t
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h2 (by positivity))
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ ↦ Finset.sum_mul_sq_le_sq_mul_sq _ _ _

omit [DecidableEq ι] in
/-- The supremum of the quadratic forms is square integrable, and its variance is at most
`8 E W`. -/
private theorem memLp_and_variance_ciSup_dotProduct_mulVec_pi_le (h1 : ∀ i, ∀ᵐ y ∂P i, |y| ≤ 1)
    (h0 : ∀ i, ∫ y, y ∂P i = 0) (hM : ∀ t, (M t).IsSymm) (hd : ∀ t i, M t i i = 0) :
    MemLp (fun x ↦ ⨆ t, x ⬝ᵥ M t *ᵥ x) 2 (Measure.pi P) ∧
      Var[fun x ↦ ⨆ t, x ⬝ᵥ M t *ᵥ x; Measure.pi P] ≤
        8 * ∫ x, ⨆ t, ∑ i, (M t *ᵥ x) i ^ 2 ∂Measure.pi P := by
  classical
  obtain ⟨B, hB⟩ := exists_forall_sum_sq_mulVec_le M
  rw [← integral_const_mul]
  refine memLp_and_variance_pi_le_integral_of_sum_lintegral_le measurable_ciSup_dotProduct_mulVec
    ((integrable_ciSup_sum_sq_mulVec h1 hB).const_mul 8)
    (.of_forall fun x ↦ mul_nonneg (by norm_num) (ciSup_sum_sq_mulVec_nonneg x)) ?_
  filter_upwards [ae_pi_forall_abs_le h1] with x hx
  exact sum_lintegral_sq_max_dotProduct_mulVec_le h1 h0 hM hd hx

omit [DecidableEq ι] in
/-- **The variance of a supremum of quadratic forms** (Boucheron, Lugosi and Massart, Exercise
6.9). For independent centred variables with values in `[-1, 1]` and finitely many symmetric
matrices `M t` with a zero diagonal, the variance of `⨆ t, x ⬝ᵥ M t *ᵥ x` is at most eight times the
expectation of `⨆ t, ∑ i, (M t *ᵥ x) i ^ 2`. -/
theorem variance_ciSup_dotProduct_mulVec_pi_le (h1 : ∀ i, ∀ᵐ y ∂P i, |y| ≤ 1)
    (h0 : ∀ i, ∫ y, y ∂P i = 0) (hM : ∀ t, (M t).IsSymm) (hd : ∀ t i, M t i i = 0) :
    Var[fun x ↦ ⨆ t, x ⬝ᵥ M t *ᵥ x; Measure.pi P] ≤
      8 * ∫ x, ⨆ t, ∑ i, (M t *ᵥ x) i ^ 2 ∂Measure.pi P :=
  (memLp_and_variance_ciSup_dotProduct_mulVec_pi_le h1 h0 hM hd).2

omit [DecidableEq ι] in
/-- **The variance of the variance proxy** (Boucheron, Lugosi and Massart, Exercise 6.9). If `B`
bounds the squared operator norms of the symmetric matrices `M t`, then the variance of
`W = ⨆ t, ∑ i, (M t *ᵥ x) i ^ 2` is at most `8 B E W`. -/
theorem variance_ciSup_sum_sq_mulVec_pi_le (h1 : ∀ i, ∀ᵐ y ∂P i, |y| ≤ 1)
    (h0 : ∀ i, ∫ y, y ∂P i = 0) (hM : ∀ t, (M t).IsSymm)
    (hB : ∀ t x, ∑ i, (M t *ᵥ x) i ^ 2 ≤ B * ∑ i, x i ^ 2) :
    Var[fun x ↦ ⨆ t, ∑ i, (M t *ᵥ x) i ^ 2; Measure.pi P] ≤
      8 * B * ∫ x, ⨆ t, ∑ i, (M t *ᵥ x) i ^ 2 ∂Measure.pi P := by
  classical
  rw [← integral_const_mul]
  refine (memLp_and_variance_pi_le_integral_of_sum_lintegral_le measurable_ciSup_sum_sq_mulVec
    ((integrable_ciSup_sum_sq_mulVec h1 hB).const_mul _)
    (.of_forall fun x ↦ mul_nonneg (by positivity) (ciSup_sum_sq_mulVec_nonneg x)) ?_).2
  filter_upwards [ae_pi_forall_abs_le h1] with x hx
  exact sum_lintegral_sq_max_sum_sq_mulVec_le h1 h0 hM hB hx

omit [DecidableEq ι] in
/-- **The upper tail of the variance proxy** (Boucheron, Lugosi and Massart, Exercise 6.9). If `B`
bounds the squared operator norms of the symmetric matrices `M t`, then for
`W = ⨆ t, ∑ i, (M t *ᵥ x) i ^ 2` and `0 ≤ s < 1 / (4 B)`,
`log E exp (s (W - E W)) ≤ 4 B s² E W / (1 - 4 B s)`. The book has `8 B` in place of `4 B`. -/
theorem hasSubgammaMGF_ciSup_sum_sq_mulVec_pi (h1 : ∀ i, ∀ᵐ y ∂P i, |y| ≤ 1)
    (h0 : ∀ i, ∫ y, y ∂P i = 0) (hM : ∀ t, (M t).IsSymm)
    (hB : ∀ t x, ∑ i, (M t *ᵥ x) i ^ 2 ≤ B * ∑ i, x i ^ 2) :
    TauCeti.HasSubgammaMGF (fun x ↦ (⨆ t, ∑ i, (M t *ᵥ x) i ^ 2) -
        ∫ y, ⨆ t, ∑ i, (M t *ᵥ y) i ^ 2 ∂Measure.pi P)
      (8 * B * (∫ y, ⨆ t, ∑ i, (M t *ᵥ y) i ^ 2 ∂Measure.pi P).toNNReal) (4 * B)
      (Measure.pi P) := by
  have hm : 0 ≤ ∫ y, ⨆ t, ∑ i, (M t *ᵥ y) i ^ 2 ∂Measure.pi P :=
    integral_nonneg ciSup_sum_sq_mulVec_nonneg
  classical
  have key {s : ℝ} (hs : 0 ≤ s) (hsB : 4 * B * s < 1) :=
    integrable_and_cgf_pi_le_of_drop_le_mul_self (C := 8 * B) measurable_ciSup_sum_sq_mulVec
      (integrable_ciSup_sum_sq_mulVec h1 hB) (.of_forall ciSup_sum_sq_mulVec_nonneg)
      ((ae_pi_forall_abs_le h1).mono fun x hx ↦ by
        push_cast
        exact sum_lintegral_sq_max_sum_sq_mulVec_le h1 h0 hM hB hx) hs
      (by push_cast; linarith)
  refine ⟨fun s hs hsB ↦ ?_, fun s hs hsB ↦ ?_⟩ <;> push_cast at hsB <;>
    obtain ⟨hi, hle⟩ := key hs hsB
  · exact integrable_exp_mul_sub_const_iff.2 hi
  · rw [mgf_sub_const, ← exp_cgf hi, ← exp_add, exp_le_exp]
    push_cast [Real.coe_toNNReal _ hm]
    have h2 : 1 - 4 * B * s ≠ 0 := by linarith
    have h3 : 1 - ((8 * B : ℝ≥0) : ℝ) / 2 * s = 1 - 4 * B * s := by push_cast; ring
    rw [h3] at hle
    refine (add_le_add_right hle _).trans_eq ?_
    rw [mul_comm 2, ← div_div, eq_div_iff two_ne_zero, eq_div_iff h2]
    rw [mul_right_comm, add_mul, div_mul_cancel₀ _ h2]
    ring

omit [DecidableEq ι] in
/-- **The exponential moments of a supremum of quadratic forms** (Boucheron, Lugosi and Massart,
Exercise 6.9, with a corrected bound). Let `B` bound the squared operator norms of the symmetric
matrices `M t` with a zero diagonal, let `Z = ⨆ t, x ⬝ᵥ M t *ᵥ x`, and let
`W = ⨆ t, ∑ i, (M t *ᵥ x) i ^ 2`. Then
`log E exp (s Z) ≤ s E Z + 4 s² E W / (1 - 4 √B s)²` for `0 ≤ s < 1 / (4 √B)`. -/
theorem integrable_and_cgf_ciSup_dotProduct_mulVec_pi_le (h1 : ∀ i, ∀ᵐ y ∂P i, |y| ≤ 1)
    (h0 : ∀ i, ∫ y, y ∂P i = 0) (hM : ∀ t, (M t).IsSymm) (hd : ∀ t i, M t i i = 0)
    (hB : ∀ t x, ∑ i, (M t *ᵥ x) i ^ 2 ≤ B * ∑ i, x i ^ 2) {s : ℝ} (hs : 0 ≤ s)
    (hsB : 4 * √B * s < 1) :
    Integrable (fun x ↦ exp (s * ⨆ t, x ⬝ᵥ M t *ᵥ x)) (Measure.pi P) ∧
      cgf (fun x ↦ ⨆ t, x ⬝ᵥ M t *ᵥ x) (Measure.pi P) s ≤
        s * (∫ y, ⨆ t, y ⬝ᵥ M t *ᵥ y ∂Measure.pi P) +
          4 * s ^ 2 * (∫ x, ⨆ t, ∑ i, (M t *ᵥ x) i ^ 2 ∂Measure.pi P) / (1 - 4 * √B * s) ^ 2 := by
  classical
  have hcube := ae_pi_forall_abs_le h1
  have hq : √(((8 : ℝ≥0) : ℝ) * (8 * B : ℝ≥0)) = 8 * √B := by
    push_cast
    rw [← mul_assoc, sqrt_mul (by norm_num), sqrt_mul_self (by norm_num)]
  have key := integrable_and_cgf_pi_le_of_drop_le_mul_selfControlled (A := 8) (C := 8 * B)
    measurable_ciSup_dotProduct_mulVec measurable_ciSup_sum_sq_mulVec
    (integrable_ciSup_sum_sq_mulVec h1 hB) (.of_forall ciSup_sum_sq_mulVec_nonneg)
    (hcube.mono fun x hx ↦ sum_lintegral_sq_max_dotProduct_mulVec_le h1 h0 hM hd hx)
    (hcube.mono fun x hx ↦ by
      push_cast
      exact sum_lintegral_sq_max_sum_sq_mulVec_le h1 h0 hM hB hx) hs (by rw [hq]; linarith)
  have h2 : 1 - 8 * √B / 2 * s = 1 - 4 * √B * s := by ring
  rw [hq, h2] at key
  refine ⟨key.1, key.2.trans_eq ?_⟩
  rw [NNReal.coe_ofNat, ← mul_div_mul_left _ (_ ^ 2) (two_ne_zero (α := ℝ))]
  ring_nf

omit [DecidableEq ι] in
/-- **A supremum of quadratic forms is sub-gamma** (Boucheron, Lugosi and Massart, Exercise 6.9,
with a corrected scale). Let `B` bound the squared operator norms of the symmetric matrices `M t`
with a zero diagonal, let `Z = ⨆ t, x ⬝ᵥ M t *ᵥ x`, and let `W = ⨆ t, ∑ i, (M t *ᵥ x) i ^ 2`. Then
`log E exp (s (Z - E Z)) ≤ 8 s² E W / (2 (1 - 8 √B s))` for `0 ≤ s < 1 / (8 √B)`. -/
theorem hasSubgammaMGF_ciSup_dotProduct_mulVec_pi (h1 : ∀ i, ∀ᵐ y ∂P i, |y| ≤ 1)
    (h0 : ∀ i, ∫ y, y ∂P i = 0) (hM : ∀ t, (M t).IsSymm) (hd : ∀ t i, M t i i = 0)
    (hB : ∀ t x, ∑ i, (M t *ᵥ x) i ^ 2 ≤ B * ∑ i, x i ^ 2) :
    TauCeti.HasSubgammaMGF
      (fun x ↦ (⨆ t, x ⬝ᵥ M t *ᵥ x) - ∫ y, ⨆ t, y ⬝ᵥ M t *ᵥ y ∂Measure.pi P)
      (8 * (∫ y, ⨆ t, ∑ i, (M t *ᵥ y) i ^ 2 ∂Measure.pi P).toNNReal) (8 * NNReal.sqrt B)
      (Measure.pi P) := by
  classical
  have hcube := ae_pi_forall_abs_le h1
  have key := hasSubgammaMGF_sub_integral_pi_of_drop_le_mul_selfControlled (A := 8) (C := 8 * B)
    measurable_ciSup_dotProduct_mulVec measurable_ciSup_sum_sq_mulVec
    (integrable_ciSup_sum_sq_mulVec h1 hB) (.of_forall ciSup_sum_sq_mulVec_nonneg)
    (hcube.mono fun x hx ↦ sum_lintegral_sq_max_dotProduct_mulVec_le h1 h0 hM hd hx)
    (hcube.mono fun x hx ↦ by
      push_cast
      exact sum_lintegral_sq_max_sum_sq_mulVec_le h1 h0 hM hB hx)
  rwa [← mul_assoc, NNReal.sqrt_mul, NNReal.sqrt_mul_self] at key

end ProbabilityTheory
