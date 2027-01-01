/-
Copyright (c) 2027 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.Optimization.ConvexOpt.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import TauCeti.Analysis.Calculus.Clarke.Basic
import LeanMachineLearning.ForMathlib.Analysis.Calculus.Clarke.EulerIdentity
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.Softplus

/-!
# Gradient descent for positively homogeneous models that are not smooth

The model has margins `m k : E → ℝ` which are positively homogeneous of degree one and
`1`-Lipschitz, such as the outputs of a two-layer ReLU network with fixed outer weights. They are
not smooth and not convex. The risk is `∑ k, p k * ℓ (m k w)` for a convex loss `ℓ`.

Gradient descent uses at each step `i` a generalized gradient `φ i k` of `m k` at the iterate `w i`.
By Euler's identity `⟪w i, φ i k⟫ = m k (w i)`. So step `i` is also a step of gradient descent for
the convex risk `v ↦ ∑ k, p k * ℓ ⟪v, φ i k⟫` of the linear model with features `φ i k`. If
`(ℓ')² ≤ ℓ`, as for the logistic loss, the square of the gradient is at most the risk, and the
squared distance to any point `z` is controlled without smoothness.

* `ConvexOpt.norm_sub_sq_add_sum_le_of_norm_sq_le`: the potential argument for general steps.
* `ConvexOpt.norm_sub_sq_add_sum_le_of_features`: linear models whose features change with `i`.
* `ConvexOpt.norm_sub_sq_add_sum_le_of_homogeneous`: positively homogeneous models.
* `ConvexOpt.norm_sub_sq_add_sum_le_of_shallow`: two-layer networks with fixed outer weights and the
  logistic loss.

## References

* M. Telgarsky, *Deep learning theory lecture notes* (2021), Lemma 9.4.
* Z. Ji and M. Telgarsky, *Polylogarithmic width suffices for gradient descent to achieve
  arbitrarily small test error with shallow ReLU networks*, ICLR 2020, Lemma 2.6.
-/

public section

open Finset Set TauCeti Topology
open scoped NNReal RealInnerProductSpace

namespace ConvexOpt

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {w : ℕ → E} {η : ℕ → ℝ} {t : ℕ}

/-- **The potential argument for gradients bounded by the risk.** Let
`w (i + 1) = w i - η i • g i` with `η i ≥ 0`. If `⟪g i, z - w i⟫ ≤ s i - r i` and `‖g i‖² ≤ r i`,
then `‖w t - z‖² + ∑ i < t, η i (2 - η i) r i ≤ ‖w 0 - z‖² + 2 ∑ i < t, η i s i`. Here `r i` is the
risk at `w i` and `s i` the risk at `z`, for a convex risk which may depend on `i`. -/
theorem norm_sub_sq_add_sum_le_of_norm_sq_le {g : ℕ → E} {r s : ℕ → ℝ} {z : E}
    (hstep : ∀ i < t, w (i + 1) = w i - η i • g i) (hη : ∀ i < t, 0 ≤ η i)
    (hg : ∀ i < t, ⟪g i, z - w i⟫ ≤ s i - r i) (hr : ∀ i < t, ‖g i‖ ^ 2 ≤ r i) :
    ‖w t - z‖ ^ 2 + ∑ i ∈ range t, η i * (2 - η i) * r i ≤
      ‖w 0 - z‖ ^ 2 + 2 * ∑ i ∈ range t, η i * s i := by
  rw [norm_sub_sq_eq_add_sum_of_step hstep z, add_assoc, ← sum_add_distrib, mul_sum]
  gcongr with i hi
  have hi := mem_range.1 hi
  have h₁ := mul_le_mul_of_nonneg_left (hg i hi) (mul_nonneg zero_le_two (hη i hi))
  have h₂ := mul_le_mul_of_nonneg_left (hr i hi) (sq_nonneg (η i))
  linarith

variable {κ : Type*} [Fintype κ] {p : κ → ℝ} {ℓ ℓ' : ℝ → ℝ}

/-- **Gradient descent on linear models with changing features.** Let `p` be nonnegative weights
with sum at most `1`, and `ℓ` a convex loss, given by its tangent lines with slopes `ℓ'`, such that
`(ℓ')² ≤ ℓ`. At step `i` the iterate moves along minus the gradient of
`v ↦ ∑ k, p k * ℓ ⟪v, φ i k⟫` with features of norm at most `1`. Then the squared distance to any
point `z` satisfies the bound below. -/
theorem norm_sub_sq_add_sum_le_of_features (hp : ∀ k, 0 ≤ p k) (hp1 : ∑ k, p k ≤ 1)
    (hℓ : ∀ x y, ℓ x + ℓ' x * (y - x) ≤ ℓ y) (hself : ∀ x, ℓ' x ^ 2 ≤ ℓ x) {φ : ℕ → κ → E}
    (hφ : ∀ i < t, ∀ k, ‖φ i k‖ ≤ 1) (hη : ∀ i < t, 0 ≤ η i)
    (hstep : ∀ i < t, w (i + 1) = w i - η i • ∑ k, (p k * ℓ' ⟪w i, φ i k⟫) • φ i k) (z : E) :
    ‖w t - z‖ ^ 2 + ∑ i ∈ range t, η i * (2 - η i) * ∑ k, p k * ℓ ⟪w i, φ i k⟫ ≤
      ‖w 0 - z‖ ^ 2 + 2 * ∑ i ∈ range t, η i * ∑ k, p k * ℓ ⟪z, φ i k⟫ := by
  refine norm_sub_sq_add_sum_le_of_norm_sq_le hstep hη (fun i _ ↦ ?_) fun i hi ↦ ?_
  · rw [sum_inner, ← sum_sub_distrib]
    refine sum_le_sum fun k _ ↦ ?_
    have h := mul_le_mul_of_nonneg_left (hℓ ⟪w i, φ i k⟫ ⟪z, φ i k⟫) (hp k)
    rw [real_inner_smul_left, inner_sub_right, real_inner_comm z, real_inner_comm (w i)]
    linarith
  · have h₁ : ‖∑ k, (p k * ℓ' ⟪w i, φ i k⟫) • φ i k‖ ≤ ∑ k, p k * |ℓ' ⟪w i, φ i k⟫| := by
      refine (norm_sum_le _ _).trans (sum_le_sum fun k _ ↦ ?_)
      rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hp k)]
      exact mul_le_of_le_one_right (mul_nonneg (hp k) (abs_nonneg _)) (hφ i hi k)
    have h₂ : (∑ k, p k * |ℓ' ⟪w i, φ i k⟫|) ^ 2 ≤
        (∑ k, p k) * ∑ k, p k * ℓ' ⟪w i, φ i k⟫ ^ 2 :=
      sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun k _ ↦ hp k)
        (fun k _ ↦ mul_nonneg (hp k) (sq_nonneg _)) fun k _ ↦ by rw [mul_pow, sq_abs, sq, mul_assoc]
    calc ‖∑ k, (p k * ℓ' ⟪w i, φ i k⟫) • φ i k‖ ^ 2
        ≤ (∑ k, p k) * ∑ k, p k * ℓ' ⟪w i, φ i k⟫ ^ 2 :=
          (pow_le_pow_left₀ (norm_nonneg _) h₁ 2).trans h₂
      _ ≤ ∑ k, p k * ℓ' ⟪w i, φ i k⟫ ^ 2 :=
          mul_le_of_le_one_left (sum_nonneg fun k _ ↦ mul_nonneg (hp k) (sq_nonneg _)) hp1
      _ ≤ ∑ k, p k * ℓ ⟪w i, φ i k⟫ :=
          sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (hself _) (hp k)

variable [CompleteSpace E]

/-- **Gradient descent on positively homogeneous models that are not smooth.** The margins `m k` are
`1`-Lipschitz and positively homogeneous of degree one, and `φ i k` is a generalized gradient of
`m k` at the iterate `w i`. Let `p` be nonnegative weights with sum at most `1`, and `ℓ` a convex
loss, given by its tangent lines with slopes `ℓ'`, such that `(ℓ')² ≤ ℓ`. Then, for every `z`, the
risks `∑ k, p k * ℓ (m k (w i))` at the iterates are bounded by the risks
`∑ k, p k * ℓ ⟪z, φ i k⟫` of the linear models at `z`. -/
theorem norm_sub_sq_add_sum_le_of_homogeneous (hp : ∀ k, 0 ≤ p k) (hp1 : ∑ k, p k ≤ 1)
    (hℓ : ∀ x y, ℓ x + ℓ' x * (y - x) ≤ ℓ y) (hself : ∀ x, ℓ' x ^ 2 ≤ ℓ x) {m : κ → E → ℝ}
    (hm : ∀ k, LipschitzWith 1 (m k)) (hhom : ∀ k, ∀ c : ℝ, 0 < c → ∀ v, m k (c • v) = c * m k v)
    {φ : ℕ → κ → E} (hφ : ∀ i < t, ∀ k, InnerProductSpace.toDual ℝ E (φ i k) ∈
      clarkeSubdiff (m k) (w i)) (hη : ∀ i < t, 0 ≤ η i)
    (hstep : ∀ i < t, w (i + 1) = w i - η i • ∑ k, (p k * ℓ' (m k (w i))) • φ i k) (z : E) :
    ‖w t - z‖ ^ 2 + ∑ i ∈ range t, η i * (2 - η i) * ∑ k, p k * ℓ (m k (w i)) ≤
      ‖w 0 - z‖ ^ 2 + 2 * ∑ i ∈ range t, η i * ∑ k, p k * ℓ ⟪z, φ i k⟫ := by
  have heuler : ∀ i < t, ∀ k, ⟪w i, φ i k⟫ = m k (w i) := fun i hi k ↦ by
    have h := apply_self_eq_of_mem_clarkeSubdiff_of_forall_pos (L := 1)
      ((hm k).lipschitzOnWith (s := univ)) Filter.univ_mem (by simpa using hhom k) (hφ i hi k)
    rwa [InnerProductSpace.toDual_apply_apply, one_mul, real_inner_comm] at h
  have hnorm : ∀ i < t, ∀ k, ‖φ i k‖ ≤ 1 := fun i hi k ↦ by
    simpa using norm_le_of_mem_clarkeSubdiff Filter.univ_mem
      ((hm k).lipschitzOnWith (s := univ)) (hφ i hi k)
  have h := norm_sub_sq_add_sum_le_of_features (w := w) hp hp1 hℓ hself hnorm hη
    (fun i hi ↦ by simp only [heuler i hi, hstep i hi]) z
  refine le_trans (le_of_eq ?_) h
  congr 1
  exact sum_congr rfl fun i hi ↦ by simp only [heuler i (mem_range.1 hi)]

/-- A two-layer network `v ↦ ∑ j, a j * σ ⟪v j, x⟫` is `1`-Lipschitz in its inner weights if `σ` is
`1`-Lipschitz, `∑ j, a j ^ 2 ≤ 1` and `‖x‖ ≤ 1`. -/
theorem lipschitzWith_sum_mul_comp_inner {ι F : Type*} [Fintype ι] [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] {σ : ℝ → ℝ} (hσ : LipschitzWith 1 σ) {a : ι → ℝ}
    (ha : ∑ j, a j ^ 2 ≤ 1) {x : F} (hx : ‖x‖ ≤ 1) :
    LipschitzWith 1 fun v : PiLp 2 fun _ : ι ↦ F ↦ ∑ j, a j * σ ⟪v j, x⟫ := by
  refine LipschitzWith.mk_one fun v v' ↦ ?_
  rw [Real.dist_eq, dist_eq_norm, ← sum_sub_distrib]
  have h (j : ι) : |a j * σ ⟪v j, x⟫ - a j * σ ⟪v' j, x⟫| ≤ |a j| * ‖(v - v') j‖ := by
    rw [← mul_sub, abs_mul]
    gcongr
    calc |σ ⟪v j, x⟫ - σ ⟪v' j, x⟫| ≤ |⟪v j, x⟫ - ⟪v' j, x⟫| := by
          simpa [Real.dist_eq] using hσ.dist_le_mul ⟪v j, x⟫ ⟪v' j, x⟫
      _ = |⟪(v - v') j, x⟫| := by rw [PiLp.sub_apply, inner_sub_left]
      _ ≤ ‖(v - v') j‖ * ‖x‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖(v - v') j‖ := mul_le_of_le_one_right (norm_nonneg _) hx
  refine ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ ↦ h j)).trans ?_
  refine abs_le_of_sq_le_sq' ?_ (norm_nonneg _) |>.2
  calc (∑ j, |a j| * ‖(v - v') j‖) ^ 2 ≤ (∑ j, |a j| ^ 2) * ∑ j, ‖(v - v') j‖ ^ 2 :=
        sum_mul_sq_le_sq_mul_sq _ _ _
    _ = (∑ j, a j ^ 2) * ‖v - v'‖ ^ 2 := by simp only [sq_abs, PiLp.norm_sq_eq_of_L2]
    _ ≤ ‖v - v'‖ ^ 2 := mul_le_of_le_one_left (sq_nonneg _) ha

/-- **Gradient descent on a two-layer ReLU network with the logistic loss.** The network is
`v ↦ ∑ j, a j * σ ⟪v j, x k⟫` with fixed outer weights `∑ j, a j ^ 2 ≤ 1`, inputs `‖x k‖ ≤ 1`,
labels `|y k| ≤ 1`, and an activation `σ` which is `1`-Lipschitz and positively homogeneous. The
loss of example `k` is `log (1 + exp (-(y k * output)))`, the weights `p k ≥ 0` of the examples
have sum at most `1`, and `φ i k` is any generalized gradient of `v ↦ -(y k * output)` at the
iterate `w i`. If the steps `η i` lie in `[0, 1]`, then for every `z` the risks at the iterates are
bounded by the risks at `z` of the linear models with features `φ i k`, without any condition on
the width. -/
theorem norm_sub_sq_add_sum_le_of_shallow {ι F : Type*} [Fintype ι] [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [CompleteSpace F] (hp : ∀ k, 0 ≤ p k) (hp1 : ∑ k, p k ≤ 1)
    {σ : ℝ → ℝ} (hσ : LipschitzWith 1 σ) (hhom : ∀ c : ℝ, 0 < c → ∀ u, σ (c * u) = c * σ u)
    {a : ι → ℝ} (ha : ∑ j, a j ^ 2 ≤ 1) {x : κ → F} (hx : ∀ k, ‖x k‖ ≤ 1) {y : κ → ℝ}
    (hy : ∀ k, |y k| ≤ 1) {w : ℕ → PiLp 2 fun _ : ι ↦ F} {φ : ℕ → κ → PiLp 2 fun _ : ι ↦ F}
    (hφ : ∀ i < t, ∀ k, InnerProductSpace.toDual ℝ _ (φ i k) ∈
      clarkeSubdiff (fun v ↦ -(y k * ∑ j, a j * σ ⟪v j, x k⟫)) (w i))
    (hη : ∀ i < t, 0 ≤ η i) (hη1 : ∀ i < t, η i ≤ 1)
    (hstep : ∀ i < t, w (i + 1) = w i - η i • ∑ k,
      (p k * Real.sigmoid (-(y k * ∑ j, a j * σ ⟪w i j, x k⟫))) • φ i k)
    (z : PiLp 2 fun _ : ι ↦ F) :
    ‖w t - z‖ ^ 2 + ∑ i ∈ range t, η i *
        ∑ k, p k * Real.log (1 + Real.exp (-(y k * ∑ j, a j * σ ⟪w i j, x k⟫))) ≤
      ‖w 0 - z‖ ^ 2 + 2 * ∑ i ∈ range t, η i *
        ∑ k, p k * Real.log (1 + Real.exp ⟪z, φ i k⟫) := by
  have hm (k : κ) : LipschitzWith 1 fun v : PiLp 2 fun _ : ι ↦ F ↦
      -(y k * ∑ j, a j * σ ⟪v j, x k⟫) := by
    refine LipschitzWith.mk_one fun v v' ↦ ?_
    have h := (lipschitzWith_sum_mul_comp_inner hσ ha (hx k)).dist_le_mul v v'
    rw [NNReal.coe_one, one_mul, Real.dist_eq] at h
    rw [dist_neg_neg, Real.dist_eq, ← mul_sub, abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hy k)).trans h
  have h := norm_sub_sq_add_sum_le_of_homogeneous hp hp1 Real.log_one_add_exp_add_sigmoid_mul_le
    Real.sigmoid_sq_le_log_one_add_exp hm (fun k c hc v ↦ ?_) hφ hη hstep z
  · refine le_trans (add_le_add_right (sum_le_sum fun i hi ↦ ?_) _) h
    have hi := mem_range.1 hi
    refine mul_le_mul_of_nonneg_right ?_ (sum_nonneg fun k _ ↦ mul_nonneg (hp k) ?_)
    · exact le_mul_of_one_le_right (hη i hi) (by linarith [hη1 i hi])
    · exact Real.log_nonneg (by linarith [Real.exp_pos (-(y k * ∑ j, a j * σ ⟪w i j, x k⟫))])
  · simp only [PiLp.smul_apply, real_inner_smul_left, hhom c hc, mul_left_comm _ c, ← mul_sum,
      mul_neg]

end ConvexOpt
