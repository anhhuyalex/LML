/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.Optimization.Renormalization.DeepLinear.BalancedFlowRate
import LeanMachineLearning.Optimization.Renormalization.DeepLinear.PowerLawTask
import LeanMachineLearning.ForMathlib.Analysis.Asymptotics.RpowTheta
import LeanMachineLearning.Optimization.Renormalization.DeepLinear.BalancedFlowExistence
import TauCeti.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# The training rate of a deep linear network for data with power laws

A deep linear network with `L = n + 1` weight matrices and balanced weights is trained by gradient
flow on the squared loss of `PowerLawTask`. The eigenvalues have the order `i ^ (-a)` and the target
coefficients the order `i ^ (-b)`, with bounds from both sides. Let `p = (a + 2 * b - 1) / a` lie in
`(0, 1)`. Then the loss has the order `t ^ (-(p * L / (1 + p * (L - 1))))`.

* `balancedFlow_powerLaw_isTheta_iff`: this rate holds if and only if the loss at some time is
  smaller than the loss of the zero predictor.
* `balancedFlow_powerLaw_isLittleO`: for three or more matrices the loss is of smaller order than
  `t ^ (-(2 * p / (1 + p)))`, the rate for two matrices.
* `exists_balancedFlow_powerLaw_isTheta`: a flow with this rate exists, for a start with one
  coordinate.

The exponent is the one of Theorem F.1 in Watanabe, Karakida and Teramae, *Depth Improves
Training-Time Scaling for Difficult Tasks in Deep Linear Networks*, arXiv 2610.35514. They treat
Gaussian weights in finite dimension on a bounded range of times. Here the weights are balanced, the
dimension is infinite, and the statement concerns all large times.
-/

public section

open Set Filter Asymptotics ConvexOpt

namespace NeuralNetwork

variable {f : lp (fun _ : ℕ => ℝ) 2 → ℝ} {μ β : ℕ → ℝ} {a b k K d D p : ℝ} {n : ℕ}
  {z : ℝ → lp (fun _ : ℕ => ℝ) 2}

section Regularity

variable (hf : ∀ θ, f θ = 2⁻¹ * ∑' i, μ i * (β i - θ i) ^ 2) (hk : 0 < k) (hd : 0 < d)
  (hμ : ∀ i : ℕ, μ i ∈ Icc (k * ((i : ℝ) + 1) ^ (-a)) (K * ((i : ℝ) + 1) ^ (-a)))
  (hβ : ∀ i : ℕ, |β i| ∈ Icc (d * ((i : ℝ) + 1) ^ (-b)) (D * ((i : ℝ) + 1) ^ (-b)))
  (hab : 1 < a + 2 * b) (hb : b < 1 / 2)

include hk hμ hβ hab hb in
/-- The conditions of `PowerLawTask` on the eigenvalues, from bounds of power type. -/
theorem powerLaw_bounds :
    (∀ i, 0 < μ i) ∧ (∀ i, μ i ≤ K) ∧ Summable fun i => μ i * β i ^ 2 := by
  have h0 (i) : 0 < μ i := lt_of_lt_of_le (by positivity) (hμ i).1
  have hK : 0 ≤ K := by simpa using (h0 0).le.trans (hμ 0).2
  refine ⟨h0, fun i => (hμ i).2.trans (mul_le_of_le_one_right hK ?_),
    summable_mul_sq_of_le_rpow (fun i => ⟨(h0 i).le, (hμ i).2⟩) (fun i => (hβ i).2) hab⟩
  exact Real.rpow_le_one_of_one_le_of_nonpos (le_add_of_nonneg_left i.cast_nonneg) (by linarith)

include hf hk hd hμ hβ hab hb

/-- **The rate for data with power laws.** Let the eigenvalues have the order `i ^ (-a)` and the
target coefficients the order `i ^ (-b)`, with `1 < a + 2 * b` and `b < 1 / 2`, and let
`p = (a + 2 * b - 1) / a`. Then the loss of a balanced network with `L = n + 1` weight matrices has
the exact order `t ^ (-(p * L / (1 + p * (L - 1))))` if and only if the loss at some time is smaller
than `f 0`, the loss of the zero predictor. -/
theorem balancedFlow_powerLaw_isTheta_iff (hp : p = (a + 2 * b - 1) / a)
    (hzc : ContinuousOn z (Ici 0))
    (hz : ∀ t > 0, HasDerivAt z (-(‖z t‖ ^ n • gradient f (‖z t‖ ^ n • z t))) t) :
    (fun t => f (‖z t‖ ^ n • z t)) =Θ[atTop] (fun t => t ^ (-(p * (n + 1) / (1 + p * n)))) ↔
      ∃ t₀ ≥ 0, f (‖z t₀‖ ^ n • z t₀) < f 0 := by
  obtain ⟨h0, hK, hs⟩ := powerLaw_bounds hk hμ hβ hab hb
  have h0' (i) := (h0 i).le
  have ha : 0 < a := by linarith
  have hg : 0 < a + 2 * b - 1 := by linarith
  have he : 0 < 1 - 2 * b := by linarith
  obtain ⟨C, hC⟩ := exists_squaredLoss_le_rpow hf (fun i => ⟨h0' i, (hμ i).2⟩)
    (fun i => (hβ i).2) hab hb
  obtain ⟨c, hc, hc'⟩ := exists_rpow_le_squaredLoss hf hk hd ha.le hb
    (fun i => ⟨(hμ i).1, hK i⟩) (fun i => (hβ i).1) hs
  rw [← balancedFlow_loss_isTheta_iff (differentiable_squaredLoss hf h0' hK hs)
    (isConvex_squaredLoss hf h0' hK hs) hzc hz (by positivity) hc hc' hC, hp]
  have h1 : 0 < a + (a + 2 * b - 1) * n := by positivity
  have h2 : 0 < 2 * (a + 2 * b - 1) * (n + 1) + (1 - 2 * b) * 2 := by positivity
  have h3 : (a + 2 * b - 1) / a * (n + 1) / (1 + (a + 2 * b - 1) / a * n) =
      2 * (a + 2 * b - 1) / (1 - 2 * b) * (n + 1) /
        (2 * (a + 2 * b - 1) / (1 - 2 * b) * (n + 1) + 2) := by
    field_simp
    ring
  rw [h3]

/-- **Three or more matrices are faster than two.** For `n + 1 ≥ 3` weight matrices the loss is of
smaller order than `t ^ (-(2 * p / (1 + p)))`, which is the exact order for two matrices. -/
theorem balancedFlow_powerLaw_isLittleO (hp : p = (a + 2 * b - 1) / a) (hn : 2 ≤ n)
    (hzc : ContinuousOn z (Ici 0))
    (hz : ∀ t > 0, HasDerivAt z (-(‖z t‖ ^ n • gradient f (‖z t‖ ^ n • z t))) t)
    {t₀ : ℝ} (ht₀ : 0 ≤ t₀) (h0 : f (‖z t₀‖ ^ n • z t₀) < f 0) :
    (fun t => f (‖z t‖ ^ n • z t)) =o[atTop] fun t => t ^ (-(2 * p / (1 + p))) := by
  refine ((balancedFlow_powerLaw_isTheta_iff hf hk hd hμ hβ hab hb hp hzc hz).2
    ⟨t₀, ht₀, h0⟩).1.trans_isLittleO (TauCeti.isLittleO_rpow_rpow_atTop (neg_lt_neg ?_))
  have hp0 : 0 < p := by rw [hp]; exact div_pos (by linarith) (by linarith)
  have hp1 : p < 1 := by rw [hp, div_lt_one (by linarith)]; linarith
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_pos (mul_pos hp0 (sub_pos.2 hp1)) (by linarith : (0 : ℝ) < n - 1)]

/-- **A flow with this rate exists.** Start at the vector with the single coordinate `x` at the
place `i`, where `x` has the sign of `β i` and `|x| ^ (n + 1) < 2 * |β i|`. Then the balanced flow
has a solution on `[0, ∞)`, and its loss has the exact order of
`balancedFlow_powerLaw_isTheta_iff`. -/
theorem exists_balancedFlow_powerLaw_isTheta (hp : p = (a + 2 * b - 1) / a) (n : ℕ) {i : ℕ} {x : ℝ}
    (hx : 0 < x * β i) (hxβ : |x| ^ (n + 1) < 2 * |β i|) :
    ∃ z : ℝ → lp (fun _ : ℕ => ℝ) 2, z 0 = lp.single 2 i x ∧ ContinuousOn z (Ici 0) ∧
      (∀ t > 0, HasDerivAt z (-(‖z t‖ ^ n • gradient f (‖z t‖ ^ n • z t))) t) ∧
        (fun t => f (‖z t‖ ^ n • z t)) =Θ[atTop] fun t => t ^ (-(p * (n + 1) / (1 + p * n))) := by
  obtain ⟨h0, hK, hs⟩ := powerLaw_bounds hk hμ hβ hab hb
  have h0' (i) := (h0 i).le
  obtain ⟨M, hM, hlip⟩ := exists_gradient_squaredLoss_sub_le hf h0' hK hs
  have hf0 (θ) : 0 ≤ f θ := by
    rw [hf]
    exact mul_nonneg (by norm_num) (tsum_nonneg fun i => mul_nonneg (h0' i) (sq_nonneg _))
  obtain ⟨Φ, hΦ0, hΦ, hΦc⟩ := exists_balancedFlow (differentiable_squaredLoss hf h0' hK hs) hf0
    (fun _ => ⟨M, hM, fun x y _ _ => hlip x y⟩) n
  have hc : ContinuousOn (Φ (lp.single 2 i x)) (Ici 0) :=
    Continuous.continuousOn (hΦc.comp (.prodMk_right (lp.single 2 i x)) :)
  refine ⟨Φ (lp.single 2 i x), hΦ0 _, hc, hΦ _,
    (balancedFlow_powerLaw_isTheta_iff hf hk hd hμ hβ hab hb hp hc (hΦ _)).2 ⟨0, le_rfl, ?_⟩⟩
  have hx0 : 0 < |x| := abs_pos.2 (left_ne_zero_of_mul hx.ne')
  rw [hΦ0, lp.norm_single (by simp), ← lp.single_smul, squaredLoss_single_lt hf h0' hK hs (h0 i)]
  rw [Real.norm_eq_abs, smul_eq_mul, mul_assoc]
  exact ⟨by positivity, by simpa [abs_mul, ← pow_succ] using hxβ⟩

end Regularity

end NeuralNetwork
