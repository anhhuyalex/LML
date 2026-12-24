/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Matrix.StandardGaussianOperator
public import Mathlib.Analysis.Real.Pi.Bounds
import LeanMachineLearning.ForMathlib.Analysis.Convex.OrthantSeparation
import TauCeti.MeasureTheory.Function.LpSeminorm.Comp
import TauCeti.Probability.Distributions.Chi.Gaussian
import TauCeti.Probability.Distributions.Gaussian.Concentration
import TauCeti.Probability.Distributions.Gaussian.Integrable
import TauCeti.Probability.Moments.SubGaussian.Basic

/-!
# Random systems of Gaussian linear inequalities

Let `A : E → ℝ^κ` be a standard Gaussian operator: in coordinates, `(A y) k = ⟪g k, y⟫` for
independent standard Gaussian vectors `g k` of `E`. This file decides, up to exponentially small
probability, whether the system `b k ≤ (A y) k`, `k ∈ κ`, has a solution. Write `x₊ = max x 0`, let
`z` be a standard Gaussian variable and let `d = dim E`.

* **Solvable side.** If `∑ k, E (b k + R z)₊² ≤ ((1 - η) R)² d`, then outside an event of
  probability at most `4 exp (-η² d / (18 π²))` the system `b k + v k ≤ (A y) k` has a solution
  with `‖y‖ ≤ R` for all `v` with `‖v‖ ≤ η R √d / 3` at the same time.
* **Infeasible side.** If `∑ k, E (b k + z)₊² ≥ (1 + η)² d`, then a solution with `‖y‖ = 1` exists
  with probability at most `4 exp (-η² d / (8 π²))`.

For a constant threshold `b k = τ` and `R = 1` the two conditions meet at
`card κ · E (τ + z)₊² = d`, which is Gardner's capacity `α(τ) = 1 / E (τ + z)₊²`.

The proofs combine Gordon's min-max comparison
(`IsStandardGaussianOperator.measureReal_exists_forall_inner_le_le`), the separation of a compact
convex set from the nonnegative orthant by a unit vector
(`EuclideanSpace.exists_nonneg_norm_eq_one_forall_inner_lt`), and Gaussian concentration for the two
Lipschitz functions `R ‖g‖` and `‖(b + R h)₊‖`. A single event serves all right-hand sides, because
the separating vector has norm one.

## Main results

* `LipschitzWith.integral_sq_stdGaussian_le`: `(E f)² ≤ E f² ≤ (E f)² + 3 K²`.
* `LipschitzWith.measureReal_prod_stdGaussian_le`: comparison of two independent Lipschitz
  functions.
* `ProbabilityTheory.IsStandardGaussianOperator.measureReal_not_forall_exists_norm_le_le_exp` and
  `..._exp_finrank`: the solvable side.
* `ProbabilityTheory.IsStandardGaussianOperator.measureReal_exists_norm_eq_one_le_exp` and
  `..._exp_finrank`: the infeasible side.

## References

* E. Gardner, *The space of interactions in neural network models*, J. Phys. A 21 (1988), 257-270.
* M. Shcherbina, B. Tirozzi, *Rigorous solution of the Gardner problem*, Comm. Math. Phys. 234
  (2003), 383-422.
* M. Stojnic, *Another look at the Gardner problem*, arXiv:1306.3979 (2013).
* M. Talagrand, *Mean Field Models for Spin Glasses*, Volume II, Section 8.4 (Conjecture 8.4.4).
-/

@[expose] public section

open MeasureTheory Filter Topology TopologicalSpace
open scoped RealInnerProductSpace NNReal

namespace ProbabilityTheory

variable {E F Ω κ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
  [Fintype κ] {mΩ : MeasurableSpace Ω} {P : Measure Ω}

section Concentration

/-- The second moment of a `K`-Lipschitz function of a standard Gaussian vector exceeds the square
of its mean by at most `3 K²`. -/
theorem _root_.LipschitzWith.integral_sq_stdGaussian_le {f : E → ℝ} {K : ℝ≥0}
    (hf : LipschitzWith K f) :
    (∫ x, f x ∂stdGaussian E) ^ 2 ≤ ∫ x, f x ^ 2 ∂stdGaussian E ∧
      ∫ x, f x ^ 2 ∂stdGaussian E ≤ (∫ x, f x ∂stdGaussian E) ^ 2 + 3 * (K : ℝ) ^ 2 := by
  have hfL : MemLp f 2 (stdGaussian E) :=
    hf.comp_memLp_of_isFiniteMeasure IsGaussian.memLp_two_id
  have hsub := hf.hasSubgaussianMGF_stdGaussian_sub_integral
  set m := ∫ x, f x ∂stdGaussian E
  have hv : ∫ x, (f x - m) ^ 2 ∂stdGaussian E = ∫ x, f x ^ 2 ∂stdGaussian E - m ^ 2 := by
    rw [← variance_eq_integral hfL.aemeasurable, variance_eq_sub hfL]
    rfl
  have h0 : 0 ≤ ∫ x, (f x - m) ^ 2 ∂stdGaussian E := integral_nonneg fun x => sq_nonneg _
  have h1 := hsub.integral_sq_le
  have hpi : ((NNReal.pi ^ 2 / 4 * K ^ 2 : ℝ≥0) : ℝ) ≤ 3 * (K : ℝ) ^ 2 := by
    push_cast [NNReal.coe_real_pi]
    have : Real.pi ^ 2 / 4 ≤ 3 := by nlinarith [Real.pi_pos, Real.pi_lt_d4]
    exact mul_le_mul_of_nonneg_right this (sq_nonneg _)
  exact ⟨by linarith, by linarith⟩

/-- **Comparison of Lipschitz functions of independent Gaussian vectors.** If the mean of `f`
exceeds the mean of `f'` by `Δ ≥ 0`, then `f ≤ f'` has probability at most
`2 exp (-Δ² / (2 π² K²))`. -/
theorem _root_.LipschitzWith.measureReal_prod_stdGaussian_le {f : E → ℝ} {f' : F → ℝ} {K : ℝ≥0}
    (hf : LipschitzWith K f) (hf' : LipschitzWith K f') {Δ : ℝ} (hΔ : 0 ≤ Δ)
    (h : ∫ x, f' x ∂stdGaussian F + Δ ≤ ∫ x, f x ∂stdGaussian E) :
    ((stdGaussian E).prod (stdGaussian F)).real {z | f z.1 ≤ f' z.2} ≤
      2 * Real.exp (-Δ ^ 2 / (2 * Real.pi ^ 2 * (K : ℝ) ^ 2)) := by
  have h1 := hf.hasSubgaussianMGF_stdGaussian_sub_integral.neg.measure_ge_le
    (by positivity : 0 ≤ Δ / 2)
  have h2 := hf'.hasSubgaussianMGF_stdGaussian_sub_integral.measure_ge_le
    (by positivity : 0 ≤ Δ / 2)
  have hexp : -(Δ / 2) ^ 2 / (2 * ((NNReal.pi ^ 2 / 4 * K ^ 2 : ℝ≥0) : ℝ)) =
      -Δ ^ 2 / (2 * Real.pi ^ 2 * (K : ℝ) ^ 2) := by
    push_cast [NNReal.coe_real_pi]
    field_simp
    ring
  rw [hexp] at h1 h2
  have hsub : {z : E × F | f z.1 ≤ f' z.2} ⊆
      {x | Δ / 2 ≤ -(f x - ∫ y, f y ∂stdGaussian E)} ×ˢ Set.univ ∪
        Set.univ ×ˢ {x | Δ / 2 ≤ f' x - ∫ y, f' y ∂stdGaussian F} := by
    rintro ⟨x, y⟩ hz
    simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_prod, Set.mem_univ, and_true,
      true_and] at hz ⊢
    by_contra! hcon
    linarith [hcon.1, hcon.2]
  refine (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans ?_)
  rw [measureReal_prod_prod, measureReal_prod_prod, probReal_univ, probReal_univ, one_mul, mul_one]
  exact (add_le_add h1 h2).trans_eq (two_mul _).symm

end Concentration

section PositivePart

/-- The Euclidean norm of the positive part is a `1`-Lipschitz function. -/
theorem _root_.EuclideanSpace.lipschitzWith_sqrt_sum_max_sq :
    LipschitzWith 1 fun x : EuclideanSpace ℝ κ => √(∑ k, max (x k) 0 ^ 2) := by
  have hn (x : EuclideanSpace ℝ κ) : √(∑ k, max (x k) 0 ^ 2) =
      ‖(WithLp.toLp 2 fun k => max (x k) 0 : EuclideanSpace ℝ κ)‖ := by
    simp [EuclideanSpace.norm_eq]
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [NNReal.coe_one, one_mul, hn, hn, Real.dist_eq, dist_eq_norm]
  refine (abs_norm_sub_norm_le _ _).trans ?_
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun k _ => ?_)
  simpa using pow_le_pow_left₀ (abs_nonneg _) (abs_max_sub_max_le_abs (x k) (y k) 0) 2

/-- For a nonnegative vector `u`, the inner product `⟪u, x⟫` is at most `‖u‖` times the norm of the
positive part of `x`. -/
theorem _root_.EuclideanSpace.inner_le_norm_mul_sqrt_sum_max_sq {u : EuclideanSpace ℝ κ}
    (hu : ∀ k, 0 ≤ u k) (x : EuclideanSpace ℝ κ) :
    ⟪u, x⟫ ≤ ‖u‖ * √(∑ k, max (x k) 0 ^ 2) := by
  rw [EuclideanSpace.norm_eq, PiLp.inner_apply]
  simp only [Real.norm_eq_abs, sq_abs]
  refine le_trans (Finset.sum_le_sum fun k _ => ?_) (Real.sum_mul_le_sqrt_mul_sqrt _ _ _)
  simpa [mul_comm] using mul_le_mul_of_nonneg_left (le_max_left (x k) 0) (hu k)

/-- The coordinates of a standard Gaussian vector are standard Gaussian variables. -/
theorem measurePreserving_apply_stdGaussian (k : κ) :
    MeasurePreserving (fun x : EuclideanSpace ℝ κ => x k) (stdGaussian (EuclideanSpace ℝ κ))
      (gaussianReal 0 1) := by
  refine ⟨by fun_prop, ?_⟩
  rw [← map_pi_eq_stdGaussian, Measure.map_map (by fun_prop) (by fun_prop)]
  exact (measurePreserving_eval (fun _ : κ => gaussianReal 0 1) k).map_eq

/-- The map `x ↦ ‖(b + R x)₊‖` is Lipschitz with constant `|R|`. -/
theorem _root_.EuclideanSpace.lipschitzWith_sqrt_sum_max_add_mul_sq (b : κ → ℝ) (R : ℝ) :
    LipschitzWith ‖R‖₊ fun x : EuclideanSpace ℝ κ => √(∑ k, max (b k + R * x k) 0 ^ 2) := by
  have h1 : LipschitzWith ‖R‖₊ fun x : EuclideanSpace ℝ κ => WithLp.toLp 2 b + R • x := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [dist_add_left, dist_smul₀, coe_nnNorm]
  simpa [Function.comp_def] using EuclideanSpace.lipschitzWith_sqrt_sum_max_sq.comp h1

/-- Two-sided bounds for the mean norm of the positive part of `b + R h`, for a standard Gaussian
vector `h`, by the sum of the coordinate second moments. -/
theorem integral_sqrt_sum_max_sq_stdGaussian (b : κ → ℝ) (R : ℝ) :
    ∫ x : EuclideanSpace ℝ κ, √(∑ k, max (b k + R * x k) 0 ^ 2)
        ∂stdGaussian (EuclideanSpace ℝ κ) ≤
      √(∑ k, ∫ z, max (b k + R * z) 0 ^ 2 ∂gaussianReal 0 1) ∧
    √((∑ k, ∫ z, max (b k + R * z) 0 ^ 2 ∂gaussianReal 0 1) - 3 * R ^ 2) ≤
      ∫ x : EuclideanSpace ℝ κ, √(∑ k, max (b k + R * x k) 0 ^ 2)
        ∂stdGaussian (EuclideanSpace ℝ κ) := by
  have hL := EuclideanSpace.lipschitzWith_sqrt_sum_max_add_mul_sq b R
  obtain ⟨h1, h2⟩ := hL.integral_sq_stdGaussian_le
  have hi (k : κ) : Integrable (fun z : ℝ => max (b k + R * z) 0 ^ 2) (gaussianReal 0 1) := by
    have : MemLp (fun z : ℝ => b k + R * z) 2 (gaussianReal 0 1) :=
      (memLp_const _).add ((memLp_id_gaussianReal 2).const_mul R)
    exact this.pos_part.integrable_sq
  have hsq : ∫ x : EuclideanSpace ℝ κ, √(∑ k, max (b k + R * x k) 0 ^ 2) ^ 2
      ∂stdGaussian (EuclideanSpace ℝ κ) =
      ∑ k, ∫ z, max (b k + R * z) 0 ^ 2 ∂gaussianReal 0 1 := by
    simp only [Real.sq_sqrt (Finset.sum_nonneg fun k _ => sq_nonneg _)]
    have hi' (k : κ) : Integrable (fun x : EuclideanSpace ℝ κ => max (b k + R * x k) 0 ^ 2)
        (stdGaussian (EuclideanSpace ℝ κ)) :=
      (measurePreserving_apply_stdGaussian k).integrable_comp_of_integrable (hi k)
    rw [integral_finsetSum _ fun k _ => hi' k]
    exact Finset.sum_congr rfl fun k _ => by
      rw [← (measurePreserving_apply_stdGaussian k).map_eq,
        integral_map (by fun_prop) (by fun_prop)]
  rw [hsq] at h1 h2
  have h0 : 0 ≤ ∫ x : EuclideanSpace ℝ κ, √(∑ k, max (b k + R * x k) 0 ^ 2)
      ∂stdGaussian (EuclideanSpace ℝ κ) := integral_nonneg fun x => Real.sqrt_nonneg _
  refine ⟨Real.le_sqrt_of_sq_le h1, Real.sqrt_le_iff.2 ⟨h0, ?_⟩⟩
  have : ((‖R‖₊ : ℝ)) ^ 2 = R ^ 2 := by simp
  rw [this] at h2
  linarith

/-- The mean norm of a standard Gaussian vector lies between `√(d - 3)` and `√d`, where `d` is the
dimension. -/
theorem integral_norm_stdGaussian_bounds :
    ∫ x : E, ‖x‖ ∂stdGaussian E ≤ √(Module.finrank ℝ E) ∧
      √(Module.finrank ℝ E - 3) ≤ ∫ x : E, ‖x‖ ∂stdGaussian E := by
  obtain ⟨h1, h2⟩ := (lipschitzWith_one_norm (E := E)).integral_sq_stdGaussian_le
  rw [TauCeti.Probability.integral_norm_sq_stdGaussian] at h1 h2
  refine ⟨Real.le_sqrt_of_sq_le h1, Real.sqrt_le_iff.2 ⟨integral_nonneg fun _ => norm_nonneg _, ?_⟩⟩
  simp only [NNReal.coe_one] at h2
  linarith

end PositivePart

section Solvable

/-- **Dual reduction for a random system of linear inequalities.** For a standard Gaussian operator
`A : E → ℝ^κ`, the probability that for some right-hand side `v` with `‖v‖ ≤ s` the system
`b k + v k ≤ (A y) k`, `k ∈ κ`, has no solution in the ball of radius `R`, is at most twice the
probability of `R ‖g‖ ≤ s + ‖(b - R h)₊‖`. -/
theorem IsStandardGaussianOperator.measureReal_not_forall_exists_norm_le_le
    {A : Ω → E →L[ℝ] EuclideanSpace ℝ κ} (hA : IsStandardGaussianOperator A P) {R : ℝ}
    (hR : 0 ≤ R) (b : κ → ℝ) {s : ℝ} (hs : 0 ≤ s) :
    P.real {ω | ¬∀ v : EuclideanSpace ℝ κ, ‖v‖ ≤ s → ∃ y, ‖y‖ ≤ R ∧ ∀ k, b k + v k ≤ A ω y k} ≤
      2 * ((stdGaussian E).prod (stdGaussian (EuclideanSpace ℝ κ))).real
        {z | R * ‖z.1‖ ≤ s + √(∑ k, max (b k + -R * z.2 k) 0 ^ 2)} := by
  have := hA.isGaussianProcess.isProbabilityMeasure
  let S : Set (EuclideanSpace ℝ κ) := Metric.sphere 0 1 ∩ {u | ∀ k, 0 ≤ u k}
  have hS : IsCompact S := (isCompact_sphere _ _).inter_right (by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun k => isClosed_le continuous_const (by fun_prop))
  let b' : EuclideanSpace ℝ κ := WithLp.toLp 2 b
  refine (measureReal_mono fun ω hω => ?_).trans
    ((hA.measureReal_exists_forall_inner_le_le hS (Metric.closedBall 0 R)
      (ψ := fun u _ => ⟪u, b'⟫ + s) (by fun_prop)).trans
      (mul_le_mul_of_nonneg_left (measureReal_mono ?_) zero_le_two))
  · simp only [Set.mem_ofPred_eq, not_forall] at hω
    obtain ⟨v, hv, hno⟩ := hω
    obtain ⟨u, hu0, hu1, hu⟩ := EuclideanSpace.exists_nonneg_norm_eq_one_forall_inner_lt
      (K := A ω '' Metric.closedBall 0 R) (Metric.nonempty_closedBall.2 hR |>.image _)
      ((convex_closedBall 0 R).linear_image (A ω).toLinearMap)
      ((isCompact_closedBall 0 R).image (A ω).continuous) (b' + v) (by
        rintro ⟨_, ⟨y, hy, rfl⟩, h⟩
        exact hno ⟨y, by simpa using hy, h⟩)
    refine ⟨u, ⟨by simpa using hu1, hu0⟩, fun y hy => (hu _ ⟨y, hy, rfl⟩).le.trans ?_⟩
    rw [inner_add_right]
    have := real_inner_le_norm u v
    rw [hu1, one_mul] at this
    linarith
  · rintro ⟨g, h⟩ ⟨u, ⟨hu1, hu0⟩, hu⟩
    have hu1 : ‖u‖ = 1 := by simpa using hu1
    change R * ‖g‖ ≤ s + _
    rcases eq_or_ne g 0 with rfl | hg
    · rw [norm_zero, mul_zero]
      positivity
    have h1 : R * ‖g‖ + R * ⟪u, h⟫ ≤ ⟪u, b'⟫ + s := by
      have hg' : ‖g‖ ≠ 0 := norm_ne_zero_iff.2 hg
      have hn : ‖(R * ‖g‖⁻¹) • g‖ = R := by
        rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_assoc, inv_mul_cancel₀ hg', mul_one]
      have := hu ((R * ‖g‖⁻¹) • g) (by simp [hn])
      rw [hn, hu1, one_mul, real_inner_smul_left, real_inner_self_eq_norm_sq] at this
      convert this using 2
      field_simp
    have h2 := EuclideanSpace.inner_le_norm_mul_sqrt_sum_max_sq hu0 (b' + (-R) • h)
    rw [inner_add_right, real_inner_smul_right, hu1, one_mul] at h2
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, b'] at h2
    linarith

/-- The second moment of the positive part of `a + R z` does not depend on the sign of `R`. -/
theorem integral_max_add_neg_mul_sq_gaussianReal (a R : ℝ) :
    ∫ z, max (a + -R * z) 0 ^ 2 ∂gaussianReal 0 1 =
      ∫ z, max (a + R * z) 0 ^ 2 ∂gaussianReal 0 1 := by
  have h : (gaussianReal 0 1).map (fun x : ℝ => -x) = gaussianReal 0 1 := by
    simpa using gaussianReal_map_neg (μ := 0) (v := 1)
  conv_rhs => rw [← h, integral_map (by fun_prop) (by fun_prop)]
  simp

/-- **Solvability of a random system of linear inequalities, uniformly in the right-hand side.**
Let `A : E → ℝ^κ` be a standard Gaussian operator and `R > 0`. If
`s + √(∑ k, E (b k + R z)₊²) + Δ ≤ R √(dim E - 3)`, then outside an event of probability at most
`4 exp (-Δ² / (2 π² R²))`, for every `v` with `‖v‖ ≤ s` at once the system `b k + v k ≤ (A y) k`,
`k ∈ κ`, has a solution `y` with `‖y‖ ≤ R`. -/
theorem IsStandardGaussianOperator.measureReal_not_forall_exists_norm_le_le_exp
    {A : Ω → E →L[ℝ] EuclideanSpace ℝ κ} (hA : IsStandardGaussianOperator A P) {R : ℝ}
    (hR : 0 < R) (b : κ → ℝ) {s Δ : ℝ} (hs : 0 ≤ s) (hΔ : 0 ≤ Δ)
    (h : s + √(∑ k, ∫ z, max (b k + R * z) 0 ^ 2 ∂gaussianReal 0 1) + Δ ≤
      R * √(Module.finrank ℝ E - 3)) :
    P.real {ω | ¬∀ v : EuclideanSpace ℝ κ, ‖v‖ ≤ s → ∃ y, ‖y‖ ≤ R ∧ ∀ k, b k + v k ≤ A ω y k} ≤
      4 * Real.exp (-Δ ^ 2 / (2 * Real.pi ^ 2 * R ^ 2)) := by
  have hf : LipschitzWith ‖R‖₊ fun x : E => R * ‖x‖ := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [Real.dist_eq, ← mul_sub, abs_mul, coe_nnNorm, Real.norm_eq_abs, dist_eq_norm]
    exact mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le _ _) (abs_nonneg _)
  have hf0 := EuclideanSpace.lipschitzWith_sqrt_sum_max_add_mul_sq b (-R)
  have hf' : LipschitzWith ‖R‖₊ fun x : EuclideanSpace ℝ κ =>
      s + √(∑ k, max (b k + -R * x k) 0 ^ 2) := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    simpa using hf0.dist_le_mul x y
  have hmean : ∫ x : EuclideanSpace ℝ κ, (s + √(∑ k, max (b k + -R * x k) 0 ^ 2))
      ∂stdGaussian (EuclideanSpace ℝ κ) + Δ ≤ ∫ x : E, R * ‖x‖ ∂stdGaussian E := by
    rw [integral_add (integrable_const _) (IsGaussian.integrable_of_lipschitzWith hf0),
      integral_const_mul, integral_const, probReal_univ, one_smul]
    have h1 := (integral_sqrt_sum_max_sq_stdGaussian b (-R)).1
    simp only [integral_max_add_neg_mul_sq_gaussianReal] at h1
    have h2 := mul_le_mul_of_nonneg_left (integral_norm_stdGaussian_bounds (E := E)).2 hR.le
    linarith
  have h3 := hf.measureReal_prod_stdGaussian_le hf' hΔ hmean
  rw [coe_nnNorm, Real.norm_of_nonneg hR.le] at h3
  have h4 := hA.measureReal_not_forall_exists_norm_le_le hR.le b hs
  linarith

private theorem one_le_four_mul_exp {x : ℝ} (hx : -1 ≤ x) : 1 ≤ 4 * Real.exp x := by
  have h : 1 ≤ 4 * Real.exp (-1) := by
    rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos 1)]
    linarith [Real.exp_one_lt_d9]
  linarith [Real.exp_le_exp.2 hx]

/-- **Solvability with exponentially small failure probability.** If the mean of
`∑ k, (b k + R z)₊²` is at most `((1 - η) R)² dim E`, then, outside an event of probability at most
`4 exp (-η² dim E / (18 π²))`, for all `v` with `‖v‖ ≤ η R √(dim E) / 3` at once the system
`b k + v k ≤ (A y) k` has a solution with `‖y‖ ≤ R`. -/
theorem IsStandardGaussianOperator.measureReal_not_forall_exists_norm_le_le_exp_finrank
    {A : Ω → E →L[ℝ] EuclideanSpace ℝ κ} (hA : IsStandardGaussianOperator A P) {R η : ℝ}
    (hR : 0 < R) (hη : 0 ≤ η) (hη1 : η ≤ 1) (b : κ → ℝ)
    (h : ∑ k, ∫ z, max (b k + R * z) 0 ^ 2 ∂gaussianReal 0 1 ≤
      ((1 - η) * R) ^ 2 * Module.finrank ℝ E) :
    P.real {ω | ¬∀ v : EuclideanSpace ℝ κ, ‖v‖ ≤ η * R * √(Module.finrank ℝ E) / 3 →
        ∃ y, ‖y‖ ≤ R ∧ ∀ k, b k + v k ≤ A ω y k} ≤
      4 * Real.exp (-(η ^ 2 * Module.finrank ℝ E) / (18 * Real.pi ^ 2)) := by
  have := hA.isGaussianProcess.isProbabilityMeasure
  set N : ℝ := (Module.finrank ℝ E : ℝ)
  have hN : 0 ≤ N := Nat.cast_nonneg _
  rcases le_or_gt (η * √N) 6 with hsmall | hlarge
  · have h1 : (η * √N) ^ 2 ≤ 6 ^ 2 := pow_le_pow_left₀ (by positivity) hsmall 2
    rw [mul_pow, Real.sq_sqrt hN] at h1
    refine measureReal_le_one.trans (one_le_four_mul_exp ?_)
    rw [le_div_iff₀ (by positivity)]
    nlinarith [Real.pi_gt_three]
  · refine (hA.measureReal_not_forall_exists_norm_le_le_exp hR b (Δ := η * R * √N / 3)
      (by positivity) (by positivity) ?_).trans_eq ?_
    · have h1 : √(∑ k, ∫ z, max (b k + R * z) 0 ^ 2 ∂gaussianReal 0 1) ≤ (1 - η) * R * √N := by
        refine Real.sqrt_le_iff.2 ⟨by have := sub_nonneg.2 hη1; positivity, ?_⟩
        rwa [mul_pow, Real.sq_sqrt hN]
      have h2 : √N - 2 ≤ √(N - 3) := by
        have h6 : 6 ≤ √N := hlarge.le.trans (mul_le_of_le_one_left (Real.sqrt_nonneg _) hη1)
        refine Real.le_sqrt_of_sq_le ?_
        nlinarith [Real.sq_sqrt hN]
      have h3 := mul_le_mul_of_nonneg_left h2 hR.le
      have h4 := mul_lt_mul_of_pos_left hlarge hR
      linarith
    · congr 2
      rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt hN]
      field_simp
      ring

end Solvable

section Infeasible

/-- **Dual reduction for the unit sphere.** For a standard Gaussian operator `A : E → ℝ^κ`, the
probability that some unit vector `y` satisfies `b k ≤ (A y) k` for all `k` is at most twice the
probability of `‖(b + g)₊‖ ≤ ‖h‖`, where `g` and `h` are independent standard Gaussian vectors of
`ℝ^κ` and `E`. -/
theorem IsStandardGaussianOperator.measureReal_exists_norm_eq_one_le
    {A : Ω → E →L[ℝ] EuclideanSpace ℝ κ} (hA : IsStandardGaussianOperator A P) (b : κ → ℝ) :
    P.real {ω | ∃ y, ‖y‖ = 1 ∧ ∀ k, b k ≤ A ω y k} ≤
      2 * ((stdGaussian (EuclideanSpace ℝ κ)).prod (stdGaussian E)).real
        {z | √(∑ k, max (b k + 1 * z.1 k) 0 ^ 2) ≤ ‖z.2‖} := by
  have := hA.isGaussianProcess.isProbabilityMeasure
  let b' : EuclideanSpace ℝ κ := WithLp.toLp 2 b
  refine (measureReal_mono fun ω hω => ?_).trans
    ((hA.adjoint.neg.measureReal_exists_forall_inner_le_le (isCompact_sphere (0 : E) 1)
      {u | ∀ k, 0 ≤ u k} (ψ := fun _ u => -⟪u, b'⟫) (by fun_prop)).trans
      (mul_le_mul_of_nonneg_left (measureReal_mono ?_) zero_le_two))
  · obtain ⟨y, hy, h⟩ := hω
    refine ⟨y, by simpa using hy, fun u hu => ?_⟩
    change ⟪y, -(A ω).adjoint u⟫ ≤ _
    rw [inner_neg_right, ContinuousLinearMap.adjoint_inner_right,
      real_inner_comm, neg_le_neg_iff, PiLp.inner_apply, PiLp.inner_apply]
    refine Finset.sum_le_sum fun k _ => ?_
    simpa [b', mul_comm] using mul_le_mul_of_nonneg_left (h k) (hu k)
  · rintro ⟨g, h⟩ ⟨y, hy, hu⟩
    have hy : ‖y‖ = 1 := by simpa using hy
    let u : EuclideanSpace ℝ κ := WithLp.toLp 2 fun k => max (b k + 1 * g k) 0
    have hun : ‖u‖ = √(∑ k, max (b k + 1 * g k) 0 ^ 2) := by simp [u, EuclideanSpace.norm_eq]
    have h1 := hu u fun k => le_max_right _ _
    have h2 : ⟪u, b'⟫ + ⟪u, g⟫ = ‖u‖ ^ 2 := by
      rw [← inner_add_right, ← real_inner_self_eq_norm_sq, PiLp.inner_apply, PiLp.inner_apply]
      refine Finset.sum_congr rfl fun k _ => ?_
      rcases le_total (b k + g k) 0 with hk | hk <;> simp [u, b', hk]
    have h3 := (abs_le.1 (abs_real_inner_le_norm y h)).1
    change √(∑ k, max (b k + 1 * g k) 0 ^ 2) ≤ ‖h‖
    rw [← hun]
    rcases (norm_nonneg u).eq_or_lt with h0 | h0
    · rw [← h0]; exact norm_nonneg h
    · rw [hy, one_mul] at h1 h3
      have h4 := mul_le_mul_of_nonneg_left h3 h0.le
      refine le_of_mul_le_mul_left ?_ h0
      linarith

/-- **Infeasibility on the unit sphere.** If `√(dim E) + Δ ≤ √(∑ k, E (b k + z)₊² - 3)`, then the
probability that some unit vector `y` satisfies `b k ≤ (A y) k` for all `k` is at most
`4 exp (-Δ² / (2 π²))`. -/
theorem IsStandardGaussianOperator.measureReal_exists_norm_eq_one_le_exp
    {A : Ω → E →L[ℝ] EuclideanSpace ℝ κ} (hA : IsStandardGaussianOperator A P) (b : κ → ℝ) {Δ : ℝ}
    (hΔ : 0 ≤ Δ) (h : √(Module.finrank ℝ E) + Δ ≤
      √((∑ k, ∫ z, max (b k + z) 0 ^ 2 ∂gaussianReal 0 1) - 3)) :
    P.real {ω | ∃ y, ‖y‖ = 1 ∧ ∀ k, b k ≤ A ω y k} ≤
      4 * Real.exp (-Δ ^ 2 / (2 * Real.pi ^ 2)) := by
  have hf := EuclideanSpace.lipschitzWith_sqrt_sum_max_add_mul_sq b 1
  rw [nnNorm_one] at hf
  have h1 := (integral_sqrt_sum_max_sq_stdGaussian b 1).2
  simp only [one_mul, one_pow, mul_one] at h1
  have h2 := hf.measureReal_prod_stdGaussian_le (lipschitzWith_one_norm (E := E)) hΔ (by
    simp only [one_mul]
    linarith [(integral_norm_stdGaussian_bounds (E := E)).1])
  have h3 := hA.measureReal_exists_norm_eq_one_le b
  simp only [NNReal.coe_one, one_pow, mul_one] at h2
  linarith

/-- **Infeasibility with exponentially small failure probability.** If the mean of
`∑ k, (b k + z)₊²` is at least `(1 + η)² dim E`, then the probability that some unit vector `y`
satisfies `b k ≤ (A y) k` for all `k` is at most `4 exp (-η² dim E / (8 π²))`. -/
theorem IsStandardGaussianOperator.measureReal_exists_norm_eq_one_le_exp_finrank
    {A : Ω → E →L[ℝ] EuclideanSpace ℝ κ} (hA : IsStandardGaussianOperator A P) (b : κ → ℝ) {η : ℝ}
    (hη : 0 ≤ η) (h : (1 + η) ^ 2 * Module.finrank ℝ E ≤
      ∑ k, ∫ z, max (b k + z) 0 ^ 2 ∂gaussianReal 0 1) :
    P.real {ω | ∃ y, ‖y‖ = 1 ∧ ∀ k, b k ≤ A ω y k} ≤
      4 * Real.exp (-(η ^ 2 * Module.finrank ℝ E) / (8 * Real.pi ^ 2)) := by
  have := hA.isGaussianProcess.isProbabilityMeasure
  set N : ℝ := (Module.finrank ℝ E : ℝ)
  have hN : 0 ≤ N := Nat.cast_nonneg _
  rcases le_or_gt (η * √N) 4 with hsmall | hlarge
  · refine measureReal_le_one.trans (one_le_four_mul_exp ?_)
    have h1 : (η * √N) ^ 2 ≤ 4 ^ 2 := pow_le_pow_left₀ (by positivity) hsmall 2
    rw [mul_pow, Real.sq_sqrt hN] at h1
    rw [le_div_iff₀ (by positivity)]
    nlinarith [Real.pi_gt_three]
  · refine (hA.measureReal_exists_norm_eq_one_le_exp b (Δ := η * √N / 2)
      (by positivity) ?_).trans_eq ?_
    · refine Real.le_sqrt_of_sq_le ((le_sub_iff_add_le.2 ?_).trans (sub_le_sub_right h 3))
      nlinarith [Real.sq_sqrt hN, Real.sqrt_nonneg N, mul_nonneg hη (Real.sqrt_nonneg N)]
    · congr 2
      rw [div_pow, mul_pow, Real.sq_sqrt hN]
      field_simp
      ring

end Infeasible
end ProbabilityTheory
