/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.Optimization.Renormalization.DeepLinear.PowerLawRate
public import LeanMachineLearning.Optimization.Renormalization.DeepLinear.WeightFlow
import LeanMachineLearning.Optimization.Renormalization.DeepLinear.BalancedFlowExistence
public import LeanMachineLearning.Optimization.ConvexOpt.Basic
public import Mathlib.Analysis.InnerProductSpace.l2Space
import LeanMachineLearning.Optimization.Renormalization.DeepLinear.BalancedFlow
import LeanMachineLearning.Optimization.Renormalization.DeepLinear.BalancedFlowRate
import LeanMachineLearning.Optimization.Renormalization.DeepLinear.PowerLawTask

/-!
# The training rate for the weight matrices of a deep linear network

`WeightFlow` shows that gradient flow on balanced weights is the balanced flow. This file transfers
the existence theorem and the rates of the loss to the weights. The network has `n + 1` layers. The
input space and the hidden spaces are real Hilbert spaces of any dimension.

* `exists_isLinearNetworkFlow`: gradient flow exists on `[0, ∞)` for every balanced start whose loss
  is smaller than the loss of the zero predictor.
* `IsLinearNetworkFlow.loss_isTheta_iff`: the rate for a convex loss.
* `IsLinearNetworkFlow.powerLaw_isTheta_iff`, `.powerLaw_isLittleO`: the rate for the squared loss
  and data with power laws, and the comparison with two layers.
* `exists_isLinearNetworkFlow_powerLaw_isTheta`: this rate for every balanced start with a loss
  below that of the zero predictor.
* `exists_balanced_isLinearNetworkFlow_powerLaw_isTheta`: such starts exist for all hidden spaces
  that are not zero.

For power laws the input space has a Hilbert basis `e` of eigenvectors of the covariance. The loss
is `f θ = 2⁻¹ * ∑' i, μ i * (β i - ⟪e i, θ⟫) ^ 2`.
-/

public section

open Set Filter Asymptotics ContinuousLinearMap InnerProductSpace ConvexOpt
open scoped RealInnerProductSpace

namespace NeuralNetwork

variable {H : ℕ → Type*} [∀ k, NormedAddCommGroup (H k)] [∀ k, InnerProductSpace ℝ (H k)]
  [∀ k, CompleteSpace (H k)] {f : H 0 → ℝ} {n : ℕ} {W : ∀ k, ℝ → H k →L[ℝ] H (k + 1)}
  {b a : ∀ k, ℝ → H k}

section General

/-- **Existence of gradient flow on balanced weights.** Let `f` be differentiable and bounded below,
with a gradient that is Lipschitz on every ball. Let the matrices `T k` and the last layer `y n` be
balanced, with predictor `y 0` and `f (y 0) < f 0`. Then gradient flow on the network has a solution
on `[0, ∞)` with this start. -/
theorem exists_isLinearNetworkFlow (hf : Differentiable ℝ f) {m : ℝ} (hm : ∀ x, m ≤ f x)
    (hg : ∀ A : ℝ, ∃ K : ℝ, 0 ≤ K ∧ ∀ x y : H 0, ‖x‖ ≤ A → ‖y‖ ≤ A →
      ‖gradient f x - gradient f y‖ ≤ K * ‖x - y‖)
    {T : ∀ k, H k →L[ℝ] H (k + 1)} {y : ∀ k, H k}
    (hy : ∀ k < n, y k = adjoint (T k) (y (k + 1)))
    (h1 : ∀ k, k + 1 < n → T k ∘L adjoint (T k) = adjoint (T (k + 1)) ∘L T (k + 1))
    (h2 : ∀ k, k + 1 = n → T k ∘L adjoint (T k) = rankOne ℝ (y (k + 1)) (y (k + 1)))
    (h0 : f (y 0) < f 0) :
    ∃ (W : ∀ k, ℝ → H k →L[ℝ] H (k + 1)) (b a : ∀ k, ℝ → H k), IsLinearNetworkFlow f n W b a ∧
      (∀ k < n, W k 0 = T k) ∧ ∀ k ≤ n, b k 0 = y k := by
  have hyn : y n ≠ 0 := fun h => h0.ne (congrArg f (Nat.decreasingInduction'
    (motive := fun k => y k = 0) (fun k hk _ ih => by rw [hy k hk, ih, map_zero]) n.zero_le h))
  obtain ⟨u, hu, hT⟩ := exists_unit_of_balanced hy h1 h2 hyn
  obtain ⟨Φ, hΦ0, hΦ, hΦc⟩ := exists_balancedFlow hf hm hg n
  have hnorm : ‖‖y n‖ • u 0‖ = ‖y n‖ := by rw [norm_smul, (hu 0 n.zero_le).1]; simp
  have hc : ContinuousOn (Φ (‖y n‖ • u 0)) (Ici 0) :=
    Continuous.continuousOn (hΦc.comp (.prodMk_right (‖y n‖ • u 0)) :)
  have hz0 (t : ℝ) (ht : 0 ≤ t) : Φ (‖y n‖ • u 0) t ≠ 0 := fun h => by
    have h3 := antitoneOn_comp_balancedFlow hf hc (hΦ _) self_mem_Ici ht ht
    simp only [h, smul_zero, hΦ0, hnorm, smul_smul, ← pow_succ] at h3
    have h4 := (hu 0 n.zero_le).2
    rw [Nat.sub_zero] at h4
    rw [← h4] at h3
    exact h3.not_gt h0
  obtain ⟨W, b, a, h, hb, hbn, hW⟩ := exists_isLinearNetworkFlow_of_balancedFlow
    (fun k hk => (hu k hk).1) hc hz0 (by rw [hΦ0, hnorm]) (hΦ _)
  rw [hΦ0, hnorm] at hbn hW
  have hW' (k) (hk : k < n) : W k 0 = T k := (hW k hk).trans (hT k hk).symm
  refine ⟨W, b, a, h, hW', fun k hk => ?_⟩
  refine Nat.decreasingInduction' (motive := fun k => b k 0 = y k)
    (fun k hk _ ih => by rw [h.backward k hk, ih, hW' k hk, ← hy k hk]) hk ?_
  have h5 := (hu n le_rfl).2
  rw [Nat.sub_self, zero_add, pow_one] at h5
  exact hbn.trans h5.symm

/-- **The rate of the loss for the weights.** This is `balancedFlow_loss_isTheta_iff` for gradient
flow on the layers of a network that is balanced at time `0`. If the infimum of the convex loss `f`
over the ball of radius `R` has the order `R ^ (-q)`, then the loss has the exact order
`t ^ (-(q (n + 1) / (q (n + 1) + 2)))` if and only if the loss at some time is smaller than
`f 0`. -/
theorem IsLinearNetworkFlow.loss_isTheta_iff (h : IsLinearNetworkFlow f n W b a)
    (h1 : ∀ k, k + 1 < n → W k 0 ∘L adjoint (W k 0) = adjoint (W (k + 1) 0) ∘L W (k + 1) 0)
    (h2 : ∀ k, k + 1 = n → W k 0 ∘L adjoint (W k 0) = rankOne ℝ (b (k + 1) 0) (b (k + 1) 0))
    (hf : Differentiable ℝ f) (hconv : IsConvex f) {c C q : ℝ} (hq : 0 < q) (hc : 0 < c)
    (hlow : ∀ᶠ R in atTop, ∀ x, ‖x‖ ≤ R → c * R ^ (-q) ≤ f x)
    (hup : ∀ᶠ R in atTop, ∃ u, ‖u‖ ≤ R ∧ f u ≤ C * R ^ (-q)) :
    (fun t => f (b 0 t)) =Θ[atTop] (fun t => t ^ (-(q * (n + 1) / (q * (n + 1) + 2)))) ↔
      ∃ t₀ ≥ 0, f (b 0 t₀) < f 0 := by
  obtain ⟨z, hz, -, hzc, hzd⟩ := h.exists_balancedFlow_eq h1 h2
  have h3 : (fun t => f (b 0 t)) =ᶠ[atTop] fun t => f (‖z t‖ ^ n • z t) :=
    (eventually_ge_atTop 0).mono fun t ht => congrArg f (hz t ht)
  refine Iff.trans ⟨h3.symm.trans_isTheta, h3.trans_isTheta⟩ ?_
  rw [balancedFlow_loss_isTheta_iff hf hconv hzc hzd hq hc hlow hup]
  exact exists_congr fun t => and_congr_right fun ht => by rw [hz t ht]

end General

section PowerLaw

variable {μ β : ℕ → ℝ} {α γ k K d D p : ℝ} (e : HilbertBasis ℕ ℝ (H 0))

/-- The gradient in the coordinates of a Hilbert basis. -/
private theorem gradient_comp_repr {g : lp (fun _ : ℕ => ℝ) 2 → ℝ} (hg : Differentiable ℝ g)
    (hfg : ∀ x, f x = g (e.repr x)) (x : H 0) : e.repr (gradient f x) = gradient g (e.repr x) := by
  have h1 : HasFDerivAt f ((fderiv ℝ g (e.repr x)) ∘L (e.repr : H 0 →L[ℝ] _)) x := by
    rw [funext hfg]
    exact (hg _).hasFDerivAt.comp x (e.repr : H 0 →L[ℝ] lp (fun _ : ℕ => ℝ) 2).hasFDerivAt
  refine ext_inner_right ℝ fun y => ?_
  rw [← e.repr.apply_symm_apply y, e.repr.inner_map_map, gradient, toDual_symm_apply]
  rw [gradient, toDual_symm_apply, h1.fderiv]
  rfl

/-- Matrices of rank one that are built from unit vectors `u k` and a number `r`, with the last
layer `r • u n`, are balanced. The vectors of backpropagation are `r ^ (n - k + 1) • u k`. -/
theorem balanced_of_rankOne {T : ∀ k, H k →L[ℝ] H (k + 1)} {u : ∀ k, H k} {r : ℝ}
    (hu : ∀ k ≤ n, ‖u k‖ = 1) (hT : ∀ k < n, T k = r • rankOne ℝ (u (k + 1)) (u k)) :
    (∀ k < n, r ^ (n - k + 1) • u k = adjoint (T k) (r ^ (n - (k + 1) + 1) • u (k + 1))) ∧
      (∀ k, k + 1 < n → T k ∘L adjoint (T k) = adjoint (T (k + 1)) ∘L T (k + 1)) ∧
        ∀ k, k + 1 = n → T k ∘L adjoint (T k) =
          rankOne ℝ (r ^ (n - (k + 1) + 1) • u (k + 1)) (r ^ (n - (k + 1) + 1) • u (k + 1)) := by
  refine ⟨fun k hk => ?_, fun k hk => ?_, fun k hk => ?_⟩
  · rw [hT k hk, show n - k = n - (k + 1) + 1 by omega]
    simp [hu (k + 1) hk, smul_smul, pow_succ, mul_comm]
  · rw [hT k (by omega), hT (k + 1) hk]
    ext x
    simp [hu k (by omega), hu (k + 2) hk, smul_smul]
  · rw [hT k (by omega), ← hk, Nat.sub_self]
    ext x
    simp [hu k (by omega), smul_smul]

variable (hf : ∀ θ, f θ = 2⁻¹ * ∑' i, μ i * (β i - ⟪e i, θ⟫) ^ 2) (hk : 0 < k) (hd : 0 < d)
  (hμ : ∀ i : ℕ, μ i ∈ Icc (k * ((i : ℝ) + 1) ^ (-α)) (K * ((i : ℝ) + 1) ^ (-α)))
  (hβ : ∀ i : ℕ, |β i| ∈ Icc (d * ((i : ℝ) + 1) ^ (-γ)) (D * ((i : ℝ) + 1) ^ (-γ)))
  (hab : 1 < α + 2 * γ) (hb : γ < 1 / 2) (hp : p = (α + 2 * γ - 1) / α)

omit [∀ k, CompleteSpace (H k)] in
include hf in
/-- The loss in the coordinates of the Hilbert basis. -/
private theorem eq_comp_repr (x : H 0) :
    f x = 2⁻¹ * ∑' i, μ i * (β i - e.repr x i) ^ 2 := by
  simp only [hf, e.repr_apply_apply]

include hf hk hμ hβ hab hb

/-- Gradient flow on balanced weights as a balanced flow in `ℓ²`. -/
private theorem exists_balancedFlow_repr (h : IsLinearNetworkFlow f n W b a)
    (h1 : ∀ k, k + 1 < n → W k 0 ∘L adjoint (W k 0) = adjoint (W (k + 1) 0) ∘L W (k + 1) 0)
    (h2 : ∀ k, k + 1 = n → W k 0 ∘L adjoint (W k 0) = rankOne ℝ (b (k + 1) 0) (b (k + 1) 0))
    {g : lp (fun _ : ℕ => ℝ) 2 → ℝ} (hg : ∀ θ, g θ = 2⁻¹ * ∑' i, μ i * (β i - θ i) ^ 2) :
    ∃ z : ℝ → lp (fun _ : ℕ => ℝ) 2, ContinuousOn z (Ici 0) ∧
      (∀ t > 0, HasDerivAt z (-(‖z t‖ ^ n • gradient g (‖z t‖ ^ n • z t))) t) ∧
        ∀ t ≥ 0, f (b 0 t) = g (‖z t‖ ^ n • z t) := by
  obtain ⟨h0, hK, hs⟩ := powerLaw_bounds hk hμ hβ hab hb
  have hfg (x) : f x = g (e.repr x) := by rw [eq_comp_repr e hf, hg]
  obtain ⟨z, hz, -, hzc, hzd⟩ := h.exists_balancedFlow_eq h1 h2
  refine ⟨fun t => e.repr (z t), e.repr.continuous.comp_continuousOn hzc, fun t ht => ?_,
    fun t ht => by rw [hz t ht, hfg, map_smul, e.repr.norm_map]⟩
  have h3 := (e.repr : H 0 →L[ℝ] lp (fun _ : ℕ => ℝ) 2).hasFDerivAt.comp_hasDerivAt t (hzd t ht)
  refine h3.congr_deriv ?_
  rw [e.repr.norm_map, ← map_smul, ← gradient_comp_repr e
    (differentiable_squaredLoss hg (fun i => (h0 i).le) hK hs) hfg]
  simp

include hd hp

/-- **The rate for the weights and data with power laws.** Let the eigenvalues have the order `i ^
(-α)` and the target coefficients the order `i ^ (-γ)`, with `1 < α + 2 * γ` and `γ < 1 / 2`, and
let `p = (α + 2 * γ - 1) / α`. Let the layers of a network with `L = n + 1` layers solve gradient
flow and be balanced at time `0`. Then the loss has the exact order `t ^ (-(p * L / (1 + p * (L -
1))))` if and only if the loss at some time is smaller than the loss `f 0` of the zero predictor. -/
theorem IsLinearNetworkFlow.powerLaw_isTheta_iff (h : IsLinearNetworkFlow f n W b a)
    (h1 : ∀ k, k + 1 < n → W k 0 ∘L adjoint (W k 0) = adjoint (W (k + 1) 0) ∘L W (k + 1) 0)
    (h2 : ∀ k, k + 1 = n → W k 0 ∘L adjoint (W k 0) = rankOne ℝ (b (k + 1) 0) (b (k + 1) 0)) :
    (fun t => f (b 0 t)) =Θ[atTop] (fun t => t ^ (-(p * (n + 1) / (1 + p * n)))) ↔
      ∃ t₀ ≥ 0, f (b 0 t₀) < f 0 := by
  obtain ⟨g, hg⟩ : ∃ g : lp (fun _ : ℕ => ℝ) 2 → ℝ,
    ∀ θ, g θ = 2⁻¹ * ∑' i, μ i * (β i - θ i) ^ 2 := ⟨_, fun _ => rfl⟩
  obtain ⟨z, hzc, hzd, hz⟩ := exists_balancedFlow_repr e hf hk hμ hβ hab hb h h1 h2 hg
  have h0 : f 0 = g 0 := by rw [eq_comp_repr e hf, hg, map_zero]
  have h3 : (fun t => f (b 0 t)) =ᶠ[atTop] fun t => g (‖z t‖ ^ n • z t) :=
    (eventually_ge_atTop 0).mono hz
  refine Iff.trans ⟨h3.symm.trans_isTheta, h3.trans_isTheta⟩ ?_
  rw [balancedFlow_powerLaw_isTheta_iff hg hk hd hμ hβ hab hb hp hzc hzd]
  exact exists_congr fun t => and_congr_right fun ht => by rw [hz t ht, h0]

/-- **Three or more balanced layers are faster than two.** For `n + 1 ≥ 3` layers the loss is of
smaller order than `t ^ (-(2 * p / (1 + p)))`, the exact order for two layers. -/
theorem IsLinearNetworkFlow.powerLaw_isLittleO (h : IsLinearNetworkFlow f n W b a)
    (h1 : ∀ k, k + 1 < n → W k 0 ∘L adjoint (W k 0) = adjoint (W (k + 1) 0) ∘L W (k + 1) 0)
    (h2 : ∀ k, k + 1 = n → W k 0 ∘L adjoint (W k 0) = rankOne ℝ (b (k + 1) 0) (b (k + 1) 0))
    (hn : 2 ≤ n) {t₀ : ℝ} (ht₀ : 0 ≤ t₀) (h0 : f (b 0 t₀) < f 0) :
    (fun t => f (b 0 t)) =o[atTop] fun t => t ^ (-(2 * p / (1 + p))) := by
  obtain ⟨g, hg⟩ : ∃ g : lp (fun _ : ℕ => ℝ) 2 → ℝ,
    ∀ θ, g θ = 2⁻¹ * ∑' i, μ i * (β i - θ i) ^ 2 := ⟨_, fun _ => rfl⟩
  obtain ⟨z, hzc, hzd, hz⟩ := exists_balancedFlow_repr e hf hk hμ hβ hab hb h h1 h2 hg
  have h3 : f 0 = g 0 := by rw [eq_comp_repr e hf, hg, map_zero]
  exact (balancedFlow_powerLaw_isLittleO hg hk hd hμ hβ hab hb hp hn hzc hzd ht₀
    (by rwa [← hz t₀ ht₀, ← h3])).congr' ((eventually_ge_atTop 0).mono fun t ht => (hz t ht).symm)
      .rfl

/-- **Every balanced start below the zero predictor has this rate.** Let the matrices `T k` and the
last layer `y n` be balanced, with predictor `y 0` and `f (y 0) < f 0`. Then gradient flow on the
network has a solution on `[0, ∞)` with this start, and its loss has the exact order of
`IsLinearNetworkFlow.powerLaw_isTheta_iff`. -/
theorem exists_isLinearNetworkFlow_powerLaw_isTheta {T : ∀ k, H k →L[ℝ] H (k + 1)} {y : ∀ k, H k}
    (hy : ∀ k < n, y k = adjoint (T k) (y (k + 1)))
    (h1 : ∀ k, k + 1 < n → T k ∘L adjoint (T k) = adjoint (T (k + 1)) ∘L T (k + 1))
    (h2 : ∀ k, k + 1 = n → T k ∘L adjoint (T k) = rankOne ℝ (y (k + 1)) (y (k + 1)))
    (h0 : f (y 0) < f 0) :
    ∃ (W : ∀ k, ℝ → H k →L[ℝ] H (k + 1)) (b a : ∀ k, ℝ → H k), IsLinearNetworkFlow f n W b a ∧
      (∀ k < n, W k 0 = T k) ∧ (∀ k ≤ n, b k 0 = y k) ∧
        (fun t => f (b 0 t)) =Θ[atTop] fun t => t ^ (-(p * (n + 1) / (1 + p * n))) := by
  obtain ⟨hμ0, hK, hs⟩ := powerLaw_bounds hk hμ hβ hab hb
  have hμ0' (i) := (hμ0 i).le
  obtain ⟨g, hg⟩ : ∃ g : lp (fun _ : ℕ => ℝ) 2 → ℝ,
    ∀ θ, g θ = 2⁻¹ * ∑' i, μ i * (β i - θ i) ^ 2 := ⟨_, fun _ => rfl⟩
  have hfg (x) : f x = g (e.repr x) := by rw [eq_comp_repr e hf, hg]
  have hgd := differentiable_squaredLoss hg hμ0' hK hs
  obtain ⟨M, hM, hlip⟩ := exists_gradient_squaredLoss_sub_le hg hμ0' hK hs
  have hf0 (θ) : 0 ≤ f θ := by
    rw [hf]
    exact mul_nonneg (by norm_num) (tsum_nonneg fun i => mul_nonneg (hμ0' i) (sq_nonneg _))
  have hfd : Differentiable ℝ f := by
    rw [funext hfg]
    exact hgd.comp (e.repr : H 0 →L[ℝ] lp (fun _ : ℕ => ℝ) 2).differentiable
  obtain ⟨W, b, a, h, hW, hbk⟩ := exists_isLinearNetworkFlow hfd hf0
    (fun _ => ⟨M, hM, fun x y _ _ => by
      rw [← e.repr.norm_map (x - y), ← e.repr.norm_map, map_sub, map_sub]
      rw [gradient_comp_repr e hgd hfg, gradient_comp_repr e hgd hfg]
      exact hlip _ _⟩) hy h1 h2 h0
  refine ⟨W, b, a, h, hW, hbk, (h.powerLaw_isTheta_iff e hf hk hd hμ hβ hab hb hp ?_ ?_).2
    ⟨0, le_rfl, by rwa [hbk 0 n.zero_le]⟩⟩
  · intro k hk
    rw [hW k (by omega), hW (k + 1) hk, h1 k hk]
  · intro k hk
    rw [hW k (by omega), hbk (k + 1) hk.le, h2 k hk]

/-- **Such starts exist for every width.** Let the hidden spaces be different from zero. Let `x`
have the sign of `β i` and `|x| ^ (n + 1) < 2 * |β i|`. Then there is a gradient flow on `n + 1`
layers that is balanced at time `0`, starts at the predictor `(|x| ^ n * x) • e i`, and has the
exact rate. -/
theorem exists_balanced_isLinearNetworkFlow_powerLaw_isTheta [∀ k, Nontrivial (H (k + 1))] (n : ℕ)
    {i : ℕ} {x : ℝ} (hx : 0 < x * β i) (hxβ : |x| ^ (n + 1) < 2 * |β i|) :
    ∃ (W : ∀ k, ℝ → H k →L[ℝ] H (k + 1)) (b a : ∀ k, ℝ → H k), IsLinearNetworkFlow f n W b a ∧
      (∀ k, k + 1 < n → W k 0 ∘L adjoint (W k 0) = adjoint (W (k + 1) 0) ∘L W (k + 1) 0) ∧
      (∀ k, k + 1 = n → W k 0 ∘L adjoint (W k 0) = rankOne ℝ (b (k + 1) 0) (b (k + 1) 0)) ∧
      b 0 0 = (|x| ^ n * x) • e i ∧
        (fun t => f (b 0 t)) =Θ[atTop] fun t => t ^ (-(p * (n + 1) / (1 + p * n))) := by
  obtain ⟨hμ0, hK, hs⟩ := powerLaw_bounds hk hμ hβ hab hb
  have hx0 : 0 < |x| := abs_pos.2 (left_ne_zero_of_mul hx.ne')
  choose v hv using fun k => exists_norm_eq (H (k + 1)) zero_le_one
  obtain ⟨u, hu0, hus⟩ : ∃ u : ∀ k, H k, u 0 = (|x|⁻¹ * x) • e i ∧ ∀ k, u (k + 1) = v k :=
    ⟨fun k => Nat.casesOn k ((|x|⁻¹ * x) • e i) v, rfl, fun _ => rfl⟩
  have hu (k) : ‖u k‖ = 1 := by
    cases k with
    | zero => rw [hu0, norm_smul, e.orthonormal.1 i]; simp [hx0.ne']
    | succ k => rw [hus, hv]
  obtain ⟨h3, h4, h5⟩ := balanced_of_rankOne (n := n) (r := |x|)
    (T := fun k => |x| • rankOne ℝ (u (k + 1)) (u k)) (fun k _ => hu k) fun _ _ => rfl
  have h6 : |x| ^ (n - 0 + 1) • u 0 = (|x| ^ n * x) • e i := by
    rw [hu0, smul_smul, Nat.sub_zero]
    rw [pow_succ, mul_assoc, mul_inv_cancel_left₀ hx0.ne']
  obtain ⟨W, b, a, h, hW, hbk, hrate⟩ := exists_isLinearNetworkFlow_powerLaw_isTheta e hf hk hd hμ
    hβ hab hb hp (y := fun k => |x| ^ (n - k + 1) • u k) h3 h4 h5 (by
      obtain ⟨g, hg⟩ : ∃ g : lp (fun _ : ℕ => ℝ) 2 → ℝ,
        ∀ θ, g θ = 2⁻¹ * ∑' i, μ i * (β i - θ i) ^ 2 := ⟨_, fun _ => rfl⟩
      have h7 : e.repr ((|x| ^ n * x) • e i) = lp.single 2 i (|x| ^ n * x) := by
        rw [map_smul, e.repr_self, ← lp.single_smul]
        simp
      have hfg (x) : f x = g (e.repr x) := by rw [eq_comp_repr e hf, hg]
      rw [h6, hfg, hfg, h7]
      rw [map_zero, squaredLoss_single_lt hg (fun i => (hμ0 i).le) hK hs (hμ0 i), mul_assoc]
      exact ⟨by positivity, by simpa [abs_mul, ← pow_succ] using hxβ⟩)
  refine ⟨W, b, a, h, fun k hk => ?_, fun k hk => ?_, (hbk 0 n.zero_le).trans h6, hrate⟩
  · rw [hW k (by omega), hW (k + 1) hk, h4 k hk]
  · rw [hW k (by omega), hbk (k + 1) hk.le, h5 k hk]

end PowerLaw

end NeuralNetwork
