/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Distributions.RademacherProduct
public import Mathlib.Probability.Moments.SubGaussian
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.MaximumVarianceLowerBound
import LeanMachineLearning.ForMathlib.Probability.Moments.PaleyZygmund
import TauCeti.Probability.Moments.SubGaussian.Basic
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# The distance of random signs to a half cube

A convex `1`-Lipschitz function of `n` independent random signs is sub-Gaussian about its mean with
the variance proxy `4`, for every `n`
(`ConvexOn.hasSubgaussianMGF_sub_integral_pi_of_lipschitzWith`).
The Euclidean distance to the half cube `{y ∈ {-1, 1}ⁿ | ∑ i, y i ≤ 0}` shows that convexity is
needed. The distance is zero with probability at least `1 / 2`, and at least `n ^ (1 / 4)` with
probability at least `3 / 32`. Its variance is therefore at least `3 / 64 * √n`.

The reason is that `‖x - y‖² = 2 ∑ i, |x i - y i|` for two sign vectors `x` and `y`, so a sign
vector with the sum `s` has at least the distance `√(2 s)` to the half cube.

## Main definitions

* `halfCube`: the vectors in `{-1, 1}ⁿ` whose coordinates have a sum at most `0`

## Main results

* `ProbabilityTheory.half_le_measureReal_sum_nonpos_pi_rademacherMeasure`,
  `ProbabilityTheory.measureReal_lt_sum_pi_rademacherMeasure_ge`: the sum of `n` independent signs
  is at most `0` with probability at least `1 / 2`, and larger than `√n / 2` with probability at
  least `3 / 32`
* `ProbabilityTheory.le_variance_infDist_halfCube`: the variance is at least `3 / 64 * √n`
* `ProbabilityTheory.not_exists_forall_lipschitzWith_hasSubgaussianMGF`: no variance proxy serves
  for all `1`-Lipschitz functions of random signs in all dimensions

## References

* R. van Handel, *Probability in High Dimension*, Problem 4.9.
* M. Talagrand, *An isoperimetric theorem on the cube and the Kintchine-Kahane inequalities*,
  Proc. Amer. Math. Soc. 104 (1988).
-/

public section

open MeasureTheory Metric Set TauCeti.Probability
open scoped NNReal Nat

variable {ι : Type*} [Fintype ι]

variable (ι) in
/-- The half cube: the vectors in `{-1, 1}ⁿ` whose coordinates have a sum at most `0`. -/
@[expose] def halfCube : Set (EuclideanSpace ℝ ι) :=
  {y | (∀ i, y i = 1 ∨ y i = -1) ∧ ∑ i, y i ≤ 0}

theorem halfCube_nonempty : (halfCube ι).Nonempty :=
  ⟨WithLp.toLp 2 fun _ ↦ -1, fun _ ↦ .inr rfl, by simp⟩

/-- For two sign vectors, twice the difference of the sums is at most the squared distance. -/
theorem two_mul_sum_sub_sum_le_dist_sq {x y : EuclideanSpace ℝ ι} (hx : ∀ i, x i = 1 ∨ x i = -1)
    (hy : ∀ i, y i = 1 ∨ y i = -1) : 2 * (∑ i, x i - ∑ i, y i) ≤ dist x y ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [Real.dist_eq, sq_abs]
  rcases hx i with h | h <;> rcases hy i with h' | h' <;> rw [h, h'] <;> norm_num

/-- A sign vector with the sum `s` has at least the distance `√(2 s)` to the half cube. -/
theorem sqrt_two_mul_sum_le_infDist_halfCube {x : EuclideanSpace ℝ ι}
    (hx : ∀ i, x i = 1 ∨ x i = -1) : √(2 * ∑ i, x i) ≤ infDist x (halfCube ι) := by
  refine (le_infDist halfCube_nonempty).2 fun y hy ↦ Real.sqrt_le_iff.2 ⟨dist_nonneg, ?_⟩
  linarith [two_mul_sum_sub_sum_le_dist_sq hx hy.1, hy.2]

namespace ProbabilityTheory

local notation "𝐏" => Measure.pi fun _ : ι ↦ rademacherMeasure

/-- The sum of independent signs is at most `0` with probability at least `1 / 2`. -/
theorem half_le_measureReal_sum_nonpos_pi_rademacherMeasure :
    1 / 2 ≤ 𝐏.real {x | ∑ i, x i ≤ 0} := by
  have hm : MeasurableSet {x : ι → ℝ | ∑ i, x i ≤ 0} := measurableSet_le (by fun_prop) (by fun_prop)
  have h := measurePreserving_neg_pi_rademacherMeasure.measureReal_preimage hm.nullMeasurableSet
  have hu : (univ : Set (ι → ℝ)) ⊆ {x | ∑ i, x i ≤ 0} ∪ (fun x ↦ -x) ⁻¹' {x | ∑ i, x i ≤ 0} := by
    intro x _
    simpa [Finset.sum_neg_distrib] using le_total (∑ i, x i) 0
  have h1 := (measureReal_mono (μ := 𝐏) hu).trans (measureReal_union_le _ _)
  rw [h, probReal_univ] at h1
  linarith

/-- **The sum of `n ≥ 1` independent signs is larger than `√n / 2` with probability at least
`3 / 32`.** -/
theorem measureReal_lt_sum_pi_rademacherMeasure_ge [Nonempty ι] :
    3 / 32 ≤ 𝐏.real {x | √(Fintype.card ι) / 2 < ∑ i, x i} := by
  have hL : MemLp (fun x : ι → ℝ ↦ ∑ i, x i) 4 𝐏 :=
    memLp_finsetSum _ fun i _ ↦ (hasLaw_eval_pi_rademacherMeasure i).memLp_rademacherMeasure 4
  have hsymm : IdentDistrib (fun x : ι → ℝ ↦ ∑ i, x i) (fun x ↦ -∑ i, x i) 𝐏 𝐏 := by
    refine ⟨by fun_prop, by fun_prop, ?_⟩
    rw [← measurePreserving_neg_pi_rademacherMeasure.map_eq, Measure.map_map (by fun_prop)
      (by fun_prop), measurePreserving_neg_pi_rademacherMeasure.map_eq]
    simp [Function.comp_def]
  have h := one_sub_sq_mul_sq_integral_sq_le_of_identDistrib_neg hL hsymm (θ := 1 / 4)
    (by norm_num) (by norm_num)
  have hs : √(1 / 4 * Fintype.card ι) = √(Fintype.card ι) / 2 := by
    rw [Real.sqrt_mul (by norm_num), show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
    ring
  have h4 := integral_sum_pow_pi_rademacherMeasure_le (ι := ι) Finset.univ 2
  rw [integral_sum_sq_pi_rademacherMeasure, Finset.card_univ, hs] at h
  norm_num [Nat.doubleFactorial] at h4
  have hn : 0 < (Fintype.card ι : ℝ) := Nat.cast_pos.2 Fintype.card_pos
  refine le_of_mul_le_mul_left (a := 96 * (Fintype.card ι : ℝ) ^ 2) ?_ (by positivity)
  linarith [mul_le_mul_of_nonneg_right h4 (measureReal_nonneg (μ := 𝐏)
    (s := {x | √(Fintype.card ι) / 2 < ∑ i, x i}))]

/-- The distance of random signs to the half cube is `0` with probability at least `1 / 2`. So `0`
is a median. -/
theorem half_le_measureReal_infDist_halfCube_eq_zero :
    1 / 2 ≤ 𝐏.real {x | infDist (WithLp.toLp 2 x) (halfCube ι) = 0} := by
  refine (half_le_measureReal_sum_nonpos_pi_rademacherMeasure (ι := ι)).trans ?_
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [ae_eq_one_or_eq_neg_one_pi_rademacherMeasure (ι := ι)] with x hx h
  exact infDist_zero_of_mem ⟨hx, h⟩

/-- **The distance of `n ≥ 1` random signs to the half cube is at least `n ^ (1 / 4)` with
probability at least `3 / 32`.** -/
theorem measureReal_le_infDist_halfCube_ge [Nonempty ι] :
    3 / 32 ≤ 𝐏.real {x | √√(Fintype.card ι) ≤ infDist (WithLp.toLp 2 x) (halfCube ι)} := by
  refine (measureReal_lt_sum_pi_rademacherMeasure_ge (ι := ι)).trans ?_
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [ae_eq_one_or_eq_neg_one_pi_rademacherMeasure (ι := ι)] with x hx h
  have h : √(Fintype.card ι) / 2 < ∑ i, x i := h
  exact (Real.sqrt_le_sqrt (by linarith)).trans (sqrt_two_mul_sum_le_infDist_halfCube hx)

/-- The distance of random signs to the half cube is square integrable. -/
theorem memLp_infDist_halfCube :
    MemLp (fun x : ι → ℝ ↦ infDist (WithLp.toLp 2 x) (halfCube ι)) 2 𝐏 := by
  refine .of_bound (Measurable.aestronglyMeasurable (by fun_prop))
    (infDist 0 (halfCube ι) + √(Fintype.card ι)) ?_
  filter_upwards [ae_eq_one_or_eq_neg_one_pi_rademacherMeasure (ι := ι)] with x hx
  have h : ‖(WithLp.toLp 2 x : EuclideanSpace ℝ ι)‖ = √(Fintype.card ι) := by
    rw [EuclideanSpace.norm_eq, Finset.sum_congr rfl fun i _ ↦
      show ‖x i‖ ^ 2 = 1 by rcases hx i with h | h <;> simp [h]]
    simp
  rw [Real.norm_of_nonneg infDist_nonneg, ← h, ← dist_zero_right]
  exact infDist_le_infDist_add_dist

/-- **The variance of the distance of `n` random signs to the half cube is at least
`3 / 64 * √n`.** -/
theorem le_variance_infDist_halfCube :
    3 / 64 * √(Fintype.card ι) ≤
      Var[fun x : ι → ℝ ↦ infDist (WithLp.toLp 2 x) (halfCube ι); 𝐏] := by
  cases isEmpty_or_nonempty ι
  · simp [variance_nonneg]
  have h := measureReal_mul_measureReal_mul_sq_le_variance (memLp_infDist_halfCube (ι := ι))
    (Real.sqrt_nonneg √(Fintype.card ι))
  rw [sub_zero, Real.sq_sqrt (Real.sqrt_nonneg _)] at h
  refine le_trans ?_ h
  gcongr
  have h0 : 1 / 2 ≤ 𝐏.real {x | infDist (WithLp.toLp 2 x) (halfCube ι) ≤ 0} :=
    half_le_measureReal_infDist_halfCube_eq_zero.trans (measureReal_mono fun x hx ↦ hx.le)
  calc (3 : ℝ) / 64 = 1 / 2 * (3 / 32) := by norm_num
    _ ≤ _ := by gcongr; exact measureReal_le_infDist_halfCube_ge

/-- A variance proxy for the distance of `n` random signs to the half cube is at least
`3 / 64 * √n`. -/
theorem HasSubgaussianMGF.le_of_infDist_halfCube {v : ℝ≥0}
    (h : HasSubgaussianMGF (fun x : ι → ℝ ↦ infDist (WithLp.toLp 2 x) (halfCube ι) -
      ∫ y, infDist (WithLp.toLp 2 y) (halfCube ι) ∂𝐏) v 𝐏) :
    3 / 64 * √(Fintype.card ι) ≤ v := by
  refine le_variance_infDist_halfCube.trans ?_
  rw [variance_eq_integral memLp_infDist_halfCube.aemeasurable]
  exact h.integral_sq_le

/-- **Convexity is needed for the concentration of Lipschitz functions of random signs**: no
variance proxy serves for all `1`-Lipschitz functions in all dimensions. -/
theorem not_exists_forall_lipschitzWith_hasSubgaussianMGF :
    ¬ ∃ v : ℝ≥0, ∀ (n : ℕ) (f : EuclideanSpace ℝ (Fin n) → ℝ), LipschitzWith 1 f →
      HasSubgaussianMGF (fun x ↦ f (WithLp.toLp 2 x) -
        ∫ y, f (WithLp.toLp 2 y) ∂Measure.pi fun _ : Fin n ↦ rademacherMeasure) v
        (Measure.pi fun _ : Fin n ↦ rademacherMeasure) := by
  rintro ⟨v, h⟩
  obtain ⟨n, hn⟩ := exists_nat_gt ((64 / 3 * (v : ℝ)) ^ 2)
  have h1 := (h n _ (lipschitz_infDist_pt (halfCube (Fin n)))).le_of_infDist_halfCube
  have h2 := Real.lt_sqrt_of_sq_lt hn
  rw [Fintype.card_fin] at h1
  linarith

end ProbabilityTheory
