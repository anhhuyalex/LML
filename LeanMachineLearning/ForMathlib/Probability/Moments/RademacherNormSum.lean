/-
Copyright (c) 2027 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import TauCeti.Statistics.Learning.Risk.Basic
import TauCeti.Statistics.Learning.Rademacher.Basic
import LeanMachineLearning.ForMathlib.Probability.Concentration.SelfNormalizedSupremum
import LeanMachineLearning.ForMathlib.Probability.UniformOn
import Mathlib.Analysis.Normed.Module.HahnBanach
import LeanMachineLearning.ForMathlib.Probability.Moments.LogMeanExp.CGFConvex
import TauCeti.Probability.McDiarmid.Basic

/-!
# Exponential moments of the norm of a sum with random signs

Let `x i` be vectors of a normed space and let `σ i` be independent uniform signs. If one sign
changes, the norm of `∑ i, σ i • x i` changes by at most `2 * ‖x i‖`. So the norm is sub-Gaussian
about its mean with the variance proxy `∑ i, ‖x i‖ ^ 2`.

* `TauCeti.expect_exp_mul_norm_sum_labelSign_smul_le`: the bound for the exponential moment.
* `TauCeti.expect_exp_mul_norm_sum_labelSign_smul_le_of_sum_sq_le`: the same with the weak variance
  `⨆ ‖g‖ ≤ 1, ∑ i, g (x i) ^ 2`, multiplied by `4`. For the rows of a matrix in a Euclidean space
  the first variance is the square of the Frobenius norm, and the weak variance is the square of the
  operator norm.
* `TauCeti.expect_exp_mul_norm_sum_labelSign_smul_pi_le`: the supremum norm in finite dimension.
* `Finset.expect_le_add_sqrt_of_forall_expect_exp_le`: a bound for an average from bounds for the
  exponential moments.

## References

* M. Telgarsky, *Deep learning theory lecture notes* (2021), Lemma 14.3 and Remark 14.6.
-/

public section

open MeasureTheory ProbabilityTheory Real
open scoped BigOperators NNReal

/-- **From exponential moments to the mean.** If the average of `exp (l * S i)` is at most
`K * exp (l * m + v * l ^ 2 / 2)` for all `l ≥ 0`, where `K ≥ 1`, then the average of `S` is at most
`m + √(2 * v * log K)`. This is `integral_le_add_sqrt_of_forall_mgf_le` for a uniform law. -/
theorem Finset.expect_le_add_sqrt_of_forall_expect_exp_le {ι : Type*} [Fintype ι] [Nonempty ι]
    {S : ι → ℝ} {K m v : ℝ} (hK : 1 ≤ K) (hv : 0 ≤ v)
    (h : ∀ l, 0 ≤ l → 𝔼 i, exp (l * S i) ≤ K * exp (l * m + v * l ^ 2 / 2)) :
    𝔼 i, S i ≤ m + √(2 * v * log K) := by
  let _ : MeasurableSpace ι := ⊤
  have hmgf (l : ℝ) : mgf S (uniformOn Set.univ) l = 𝔼 i, exp (l * S i) :=
    TauCeti.Probability.integral_uniformOn_univ_eq_expect _
  rw [← TauCeti.Probability.integral_uniformOn_univ_eq_expect]
  exact integral_le_add_sqrt_of_forall_mgf_le .of_finite hK hv (fun _ _ ↦ .of_finite)
    fun l hl ↦ (hmgf l).trans_le (h l hl)

namespace TauCeti

/-- The sub-Gaussian bound for uniform signs, written with averages. -/
private theorem expect_exp_mul_le_of_hasSubgaussianMGF {ι : Type*} [Fintype ι] [DecidableEq ι]
    {F : (ι → Bool) → ℝ} {v : ℝ≥0} (h : HasSubgaussianMGF (fun σ ↦ F σ - ∫ τ, F τ
      ∂Measure.pi fun _ : ι ↦ uniformOn (Set.univ : Set Bool)) v
      (Measure.pi fun _ : ι ↦ uniformOn (Set.univ : Set Bool))) (l : ℝ) :
    𝔼 σ, exp (l * F σ) ≤ exp (l * (𝔼 σ, F σ) + v * l ^ 2 / 2) := by
  have hmgf := h.mgf_le l
  rw [mgf, integral_pi_uniformOn_univ_eq_expect, integral_pi_uniformOn_univ_eq_expect] at hmgf
  rw [Real.exp_add]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hmgf (exp_nonneg _))
  rw [Finset.mul_expect]
  refine Finset.expect_congr rfl fun σ _ ↦ ?_
  rw [← Real.exp_add]
  ring_nf

/-- **The exponential moment of the norm of a sum with random signs**, in every normed space: it is
at most the exponential moment of a Gaussian variable with the same mean and with the variance
`∑ i, ‖x i‖ ^ 2`. -/
theorem expect_exp_mul_norm_sum_labelSign_smul_le {ι E : Type*} [Fintype ι] [DecidableEq ι]
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] (x : ι → E) (l : ℝ) :
    𝔼 σ : ι → Bool, exp (l * ‖∑ i, labelSign (σ i) • x i‖) ≤
      exp (l * (𝔼 σ : ι → Bool, ‖∑ i, labelSign (σ i) • x i‖) + (∑ i, ‖x i‖ ^ 2) * l ^ 2 / 2) := by
  have h := TauCeti.Probability.hasSubgaussianMGF_of_bounded_differences
    (fun _ : ι ↦ uniformOn (Set.univ : Set Bool)) (fun σ ↦ ‖∑ i, labelSign (σ i) • x i‖)
    (measurable_of_finite _) (fun i ↦ 2 * ‖x i‖) fun i σ τ hστ ↦ by
      refine (abs_norm_sub_norm_le _ _).trans ?_
      rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i
        (fun j _ hj ↦ by rw [hστ j hj, sub_self]) (by simp), ← sub_smul, norm_smul]
      gcongr
      rw [Real.norm_eq_abs]
      linarith [abs_sub (labelSign (σ i)) (labelSign (τ i)), abs_labelSign (σ i),
        abs_labelSign (τ i)]
  have hv : ((∑ i, (2 * ‖x i‖).toNNReal ^ 2 / 4 : ℝ≥0) : ℝ) = ∑ i, ‖x i‖ ^ 2 := by
    push_cast
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Real.coe_toNNReal _ (by positivity)]
    ring
  rw [← hv]
  exact expect_exp_mul_le_of_hasSubgaussianMGF h l

/-- **The exponential moment of the norm of a sum with random signs and the weak variance**: let
`∑ i, g (x i) ^ 2 ≤ v` for every continuous linear functional `g` of norm at most `1`. Then the
norm of `∑ i, σ i • x i` is sub-Gaussian about its mean with the variance proxy `4 * v`. -/
theorem expect_exp_mul_norm_sum_labelSign_smul_le_of_sum_sq_le {ι E : Type*} [Fintype ι]
    [DecidableEq ι] [NormedAddCommGroup E] [NormedSpace ℝ E] (x : ι → E) {v : ℝ}
    (hv : ∀ g : E →L[ℝ] ℝ, ‖g‖ ≤ 1 → ∑ i, g (x i) ^ 2 ≤ v) (l : ℝ) :
    𝔼 σ : ι → Bool, exp (l * ‖∑ i, labelSign (σ i) • x i‖) ≤
      exp (l * (𝔼 σ : ι → Bool, ‖∑ i, labelSign (σ i) • x i‖) + 4 * v * l ^ 2 / 2) := by
  have hv0 : 0 ≤ v := by simpa using hv 0 (by simp)
  have hnorm (σ : ι → Bool) : ⨆ g : Metric.closedBall (0 : E →L[ℝ] ℝ) 1,
      ((0 : ℝ) + ∑ i, labelSign (σ i) * g.val (x i)) = ‖∑ i, labelSign (σ i) • x i‖ := by
    have hg (g : E →L[ℝ] ℝ) :
        (0 : ℝ) + ∑ i, labelSign (σ i) * g (x i) = g (∑ i, labelSign (σ i) • x i) := by
      simp [map_sum]
    simp only [hg]
    have hle (g : Metric.closedBall (0 : E →L[ℝ] ℝ) 1) :
        g.val (∑ i, labelSign (σ i) • x i) ≤ ‖∑ i, labelSign (σ i) • x i‖ :=
      (le_abs_self _).trans (g.val.le_of_opNorm_le (mem_closedBall_zero_iff.1 g.property) _ |>.trans
        (one_mul _).le)
    obtain ⟨g, hg1, hg2⟩ := exists_dual_vector'' ℝ (∑ i, labelSign (σ i) • x i)
    exact le_antisymm (ciSup_le hle) (hg2.symm.le.trans
      (le_ciSup (f := fun g : Metric.closedBall (0 : E →L[ℝ] ℝ) 1 ↦
        g.val (∑ i, labelSign (σ i) • x i)) ⟨_, Set.forall_mem_range.2 hle⟩
        ⟨g, mem_closedBall_zero_iff.2 hg1⟩))
  have h := hasSubgaussianMGF_iSup_add_sum_labelSign
    (fun _ : Metric.closedBall (0 : E →L[ℝ] ℝ) 1 ↦ 0) (fun g i ↦ g.val (x i))
    (w := ⟨4 * v, by positivity⟩) fun g ↦ by
      simp only [mul_pow, ← Finset.mul_sum]
      have := hv g (mem_closedBall_zero_iff.1 g.property)
      change _ ≤ 4 * v
      linarith
  simp only [hnorm] at h
  exact expect_exp_mul_le_of_hasSubgaussianMGF h l

/-- **The exponential moment of the largest coordinate of a sum with random signs**, by a union
bound: if `∑ i, x i j ^ 2 ≤ v` for every coordinate `j`, then the constant is twice the number of
coordinates, and `2` if there is no coordinate. -/
theorem expect_exp_mul_norm_sum_labelSign_smul_pi_le {ι p : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype p] (x : ι → p → ℝ) {v l : ℝ} (hv0 : 0 ≤ v) (hv : ∀ j, ∑ i, x i j ^ 2 ≤ v)
    (hl : 0 ≤ l) :
    𝔼 σ : ι → Bool, exp (l * ‖∑ i, labelSign (σ i) • x i‖) ≤
      2 * max (Fintype.card p : ℝ) 1 * exp (v * l ^ 2 / 2) := by
  rcases isEmpty_or_nonempty p with hp | hp
  · simp only [norm_of_subsingleton, mul_zero, exp_zero, Finset.expect_const
      Finset.univ_nonempty, Fintype.card_eq_zero, Nat.cast_zero, zero_le_one, max_eq_right, mul_one]
    linarith [one_le_exp (by positivity : 0 ≤ v * l ^ 2 / 2)]
  have hcoord (c : ℝ) (hc : c ^ 2 = l ^ 2) (j : p) :
      𝔼 σ : ι → Bool, exp (c * ∑ i, labelSign (σ i) * x i j) ≤ exp (v * l ^ 2 / 2) := by
    have h := sum_exp_sum_labelSign_mul_le fun i ↦ c * x i j
    rw [Fintype.expect_eq_sum_div_card, div_le_iff₀' (by positivity)]
    simp only [Finset.mul_sum, mul_left_comm c]
    have hq : ∑ i, (c * x i j) ^ 2 / 2 ≤ v * l ^ 2 / 2 := by
      simp only [mul_pow, hc, ← Finset.sum_div, ← Finset.mul_sum]
      nlinarith [hv j, sq_nonneg l]
    have hcard : (Fintype.card (ι → Bool) : ℝ) = 2 ^ Fintype.card ι := by simp
    rw [hcard]
    exact h.trans (mul_le_mul_of_nonneg_left (exp_le_exp.2 hq) (by positivity))
  have hpt (σ : ι → Bool) : exp (l * ‖∑ i, labelSign (σ i) • x i‖) ≤
      ∑ j, (exp (l * ∑ i, labelSign (σ i) * x i j) + exp (-l * ∑ i, labelSign (σ i) * x i j)) := by
    obtain ⟨j, hj⟩ := Finite.exists_max fun j ↦ ‖(∑ i, labelSign (σ i) • x i) j‖
    have hn : ‖∑ i, labelSign (σ i) • x i‖ ≤ |∑ i, labelSign (σ i) * x i j| := by
      refine (pi_norm_le_iff_of_nonneg (abs_nonneg _)).2 fun k ↦ (hj k).trans_eq ?_
      simp [Finset.sum_apply]
    refine le_trans ?_ (Finset.single_le_sum (f := fun j ↦
      exp (l * ∑ i, labelSign (σ i) * x i j) + exp (-l * ∑ i, labelSign (σ i) * x i j))
      (fun _ _ ↦ by positivity) (Finset.mem_univ j))
    refine (exp_le_exp.2 (mul_le_mul_of_nonneg_left hn hl)).trans ?_
    rcases abs_choice (∑ i, labelSign (σ i) * x i j) with h | h <;> rw [h]
    · exact le_add_of_nonneg_right (exp_pos _).le
    · rw [mul_neg, ← neg_mul]
      exact le_add_of_nonneg_left (exp_pos _).le
  calc _ ≤ 𝔼 σ : ι → Bool, ∑ j, (exp (l * ∑ i, labelSign (σ i) * x i j) +
          exp (-l * ∑ i, labelSign (σ i) * x i j)) := Finset.expect_le_expect fun σ _ ↦ hpt σ
    _ = ∑ j, ((𝔼 σ : ι → Bool, exp (l * ∑ i, labelSign (σ i) * x i j)) +
          𝔼 σ : ι → Bool, exp (-l * ∑ i, labelSign (σ i) * x i j)) := by
        rw [Finset.expect_sum_comm]
        simp only [Finset.expect_add_distrib]
    _ ≤ ∑ _j : p, 2 * exp (v * l ^ 2 / 2) := Finset.sum_le_sum fun j _ ↦ by
        linarith [hcoord l rfl j, hcoord (-l) (neg_sq l) j]
    _ = 2 * (Fintype.card p : ℝ) * exp (v * l ^ 2 / 2) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring
    _ ≤ _ := by
        gcongr
        exact le_max_left _ _

end TauCeti
