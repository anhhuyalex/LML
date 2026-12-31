/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.Optimization.Lasso.Basic
import LeanMachineLearning.ForMathlib.Analysis.Convex.Subgradient.SoftThreshold
public import TauCeti.Analysis.SpecialFunctions.SoftThreshold

/-!
# The lasso minimizers are the fixed points of the proximal gradient step

For a positive semidefinite `M`, a vector `x` minimizes the lasso objective with penalty
`κ ‖·‖₁` if and only if `x = softThreshold (η κ) (x + η (r - M x))` coordinatewise, for any step
size `η > 0`. With `M = Aᵀ A` and `r = Aᵀ y` this is the statement that a fixed point of the
approximate message passing recursion solves the lasso (Krzakala–Zdeborová, (12.154)).

## Main results

* `Lasso.isLassoMinimizer_iff_forall_le`: the coordinatewise optimality conditions.
* `Lasso.isLassoMinimizer_iff_eq_softThreshold`: the fixed-point characterization.
-/

@[expose] public section

open TauCeti Filter Finset
open scoped Matrix Topology

namespace Lasso

variable {ι : Type*} [Fintype ι]

/-- The lasso objective is the quadratic loss plus the sum of the absolute values. -/
theorem lassoObjective_eq_add_sum_abs (M : Matrix ι ι ℝ) (r x : EuclideanSpace ℝ ι)
    (lambda μ : ℝ) :
    lassoObjective M r lambda μ x = quadraticLoss M r x + (lambda + 1 / μ) * ∑ i, |x i| := by
  rw [lassoObjective, PiLp.norm_eq_of_L1]
  simp [Real.norm_eq_abs]

/-- The exact second-order expansion of the quadratic loss of a symmetric matrix. -/
theorem quadraticLoss_add {M : Matrix ι ι ℝ} (hM : M.IsSymm) (r x d : EuclideanSpace ℝ ι) :
    quadraticLoss M r (x + d) =
      quadraticLoss M r x + inner ℝ (matVec M x - r) d + 1 / 2 * inner ℝ d (matVec M d) := by
  have h : inner ℝ x (matVec M d) = inner ℝ (matVec M x) d :=
    inner_matVec_comm_of_isSymm M hM x d
  rw [quadraticLoss, quadraticLoss, matVec_add]
  rw [inner_add_left, inner_add_right, inner_add_right]
  rw [inner_add_right, inner_sub_left, h]
  rw [real_inner_comm d (matVec M x)]
  ring

/-- The restriction of the lasso objective to a coordinate line bounds the slope of the penalty:
this is the necessity half of the optimality conditions. -/
private theorem mul_abs_add_le_of_isLassoMinimizer {M : Matrix ι ι ℝ} (hM : M.IsSymm)
    {r x : EuclideanSpace ℝ ι} {lambda μ : ℝ} (hκ : 0 ≤ lambda + 1 / μ)
    (hx : IsLassoMinimizer M r lambda μ x) (i : ι) (b : ℝ) :
    (lambda + 1 / μ) * |x i| + (r - matVec M x) i * (b - x i) ≤ (lambda + 1 / μ) * |b| := by
  classical
  set κ := lambda + 1 / μ
  set e : EuclideanSpace ℝ ι := EuclideanSpace.single i (b - x i)
  set c := inner ℝ e (matVec M e)
  have hstep : ∀ s ∈ Set.Ioo (0 : ℝ) 1,
      0 ≤ κ * (|b| - |x i|) - (r - matVec M x) i * (b - x i) + s * (c / 2) := by
    intro s hs
    have hmin : lassoObjective M r lambda μ x ≤ lassoObjective M r lambda μ (x + s • e) :=
      hx (Set.mem_univ _)
    have hsum : ∑ j, |(x + s • e) j| = ∑ j, |x j| + (|x i + s * (b - x i)| - |x i|) := by
      rw [← sub_eq_iff_eq_add', ← sum_sub_distrib, Fintype.sum_eq_single i fun j hj => ?_]
      · simp [e]
      · simp [e, hj]
    have habs : |x i + s * (b - x i)| ≤ (1 - s) * |x i| + s * |b| := by
      rw [show x i + s * (b - x i) = (1 - s) * x i + s * b by ring]
      refine (abs_add_le _ _).trans_eq ?_
      rw [abs_mul, abs_mul, abs_of_pos (sub_pos.2 hs.2), abs_of_pos hs.1]
    have hlin : inner ℝ (matVec M x - r) (s • e) =
        -(s * ((r - matVec M x) i * (b - x i))) := by
      rw [real_inner_smul_right, EuclideanSpace.inner_single_right]
      simp only [PiLp.sub_apply, conj_trivial]
      ring
    have hquad : inner ℝ (s • e) (matVec M (s • e)) = s ^ 2 * c := by
      rw [matVec_smul_eq, real_inner_smul_left, real_inner_smul_right]
      ring
    rw [lassoObjective_eq_add_sum_abs, lassoObjective_eq_add_sum_abs, quadraticLoss_add hM] at hmin
    rw [hsum, hlin, hquad] at hmin
    refine nonneg_of_mul_nonneg_right ?_ hs.1
    linear_combination hmin + κ * habs
  have hlim : Tendsto (fun s : ℝ => κ * (|b| - |x i|) - (r - matVec M x) i * (b - x i) +
      s * (c / 2)) (𝓝[>] 0)
      (𝓝 (κ * (|b| - |x i|) - (r - matVec M x) i * (b - x i))) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds ?_
    exact Continuous.tendsto' (by fun_prop) 0 _ (by ring)
  have := ge_of_tendsto hlim (mem_of_superset (Ioo_mem_nhdsGT zero_lt_one) hstep)
  linarith

/-- **Optimality conditions of the lasso**: `x` is a minimizer if and only if in each coordinate
`r - M x` is a subgradient of the penalty. -/
theorem isLassoMinimizer_iff_forall_le {M : Matrix ι ι ℝ} (hM : M.PosSemidef)
    {r x : EuclideanSpace ℝ ι} {lambda μ : ℝ} (hκ : 0 ≤ lambda + 1 / μ) :
    IsLassoMinimizer M r lambda μ x ↔ ∀ i b,
      (lambda + 1 / μ) * |x i| + (r - matVec M x) i * (b - x i) ≤ (lambda + 1 / μ) * |b| := by
  refine ⟨fun hx => mul_abs_add_le_of_isLassoMinimizer hM.isHermitian.isSymm hκ hx, fun h => ?_⟩
  refine isMinOn_univ_iff.2 fun w => ?_
  have hsum := sum_le_sum fun i (_ : i ∈ univ) => h i (w i)
  rw [sum_add_distrib, ← mul_sum, ← mul_sum] at hsum
  have hinner : inner ℝ (matVec M x - r) (w - x) =
      -∑ i, (r - matVec M x) i * (w i - x i) := by
    rw [PiLp.inner_apply, ← sum_neg_distrib]
    refine sum_congr rfl fun i _ => ?_
    simp only [PiLp.sub_apply, RCLike.inner_apply, conj_trivial]
    ring
  have hw := quadraticLoss_add hM.isHermitian.isSymm r x (w - x)
  rw [add_sub_cancel, hinner] at hw
  rw [lassoObjective_eq_add_sum_abs, lassoObjective_eq_add_sum_abs, hw]
  linarith [inner_matVec_self_nonneg hM (w - x)]

/-- **The lasso minimizers are the fixed points of the proximal gradient step**, (12.154). -/
theorem isLassoMinimizer_iff_eq_softThreshold {M : Matrix ι ι ℝ}
    (hM : M.PosSemidef) {r x : EuclideanSpace ℝ ι} {lambda μ η : ℝ}
    (hκ : 0 ≤ lambda + 1 / μ) (hη : 0 < η) :
    IsLassoMinimizer M r lambda μ x ↔ ∀ i,
      x i = softThreshold (η * (lambda + 1 / μ)) (x i + η * (r - matVec M x) i) := by
  rw [isLassoMinimizer_iff_forall_le hM hκ]
  exact forall_congr' fun i => forall_mul_abs_add_le_iff_eq_softThreshold hκ hη

end Lasso
