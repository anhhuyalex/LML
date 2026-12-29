/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.Optimization.Renormalization.DeepLinear.BalancedFlow
public import Mathlib.Analysis.InnerProductSpace.Adjoint
import LeanMachineLearning.ForMathlib.Analysis.Calculus.ConstantOnHalfLine
import LeanMachineLearning.ForMathlib.Analysis.InnerProductSpace.AdjointDeriv
import LeanMachineLearning.ForMathlib.Analysis.InnerProductSpace.RankOneGram
import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Calculus.Gradient.Basic

/-!
# Gradient flow on the weight matrices of a deep linear network

A deep linear network with one output has the weight matrices `W 0, …, W (n - 1)` and a last layer,
which is a vector `v` of the last hidden space. So there are `L = n + 1` layers. The network
computes `x ↦ ⟪v, W (n - 1) (… (W 0 x))⟫ = ⟪θ, x⟫`. The input space `H 0` and the hidden spaces `H
1, …, H n` are real Hilbert spaces of any dimension.

The vectors `b k` and `a k` are those of backpropagation: `b n = v`, `b k = (W k)† (b (k + 1))`, and
`a 0 = ∇f θ`, `a (k + 1) = W k (a k)`. In particular `b 0 = θ`. The gradient of the loss `f θ` with
respect to `W k` is the operator of rank one `x ↦ ⟪a k, x⟫ • b (k + 1)`, in matrices `b aᵀ`, and the
gradient with respect to `v` is `a n`. This is the content of `hasDerivAt_comp_linearNetwork`.

* `IsLinearNetworkFlow`: gradient flow on all layers.
* `hasDerivAt_adjoint_comp_sub_comp_adjoint`: the conservation law for two consecutive layers, for
  every output space.
* `IsLinearNetworkFlow.adjoint_comp_sub_comp_adjoint_eq`, `.rankOne_sub_comp_adjoint_eq`: the
  differences `(W (k + 1))† (W (k + 1)) - (W k) (W k)†` do not change in time.
* `IsLinearNetworkFlow.balanced`: weights that are balanced at time `0` stay balanced.
* `exists_unit_of_balanced`: balanced weights have rank one and one common norm.
* `IsLinearNetworkFlow.exists_balancedFlow_eq`: for balanced weights, `θ = ‖z‖ ^ n • z` with a
  solution `z` of the balanced flow of `BalancedFlow`.
* `exists_isLinearNetworkFlow_of_balancedFlow`: conversely, a balanced flow without zeros comes from
  balanced weights.

The conservation law and the equation for the product of the matrices are Theorem 1 of Arora, Cohen
and Hazan, *On the Optimization of Deep Networks: Implicit Acceleration by Overparameterization*,
arXiv 1802.06509, equations (7) to (9). Claim 2 there is the case of one output.
-/

public section

open Set Filter ContinuousLinearMap InnerProductSpace
open scoped RealInnerProductSpace

namespace NeuralNetwork

section Pair

variable {E F G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]

/-- **Conservation law for two consecutive layers.** Let `A` be a layer and `B` the next one.
Gradient flow on `F (B ∘ A)` has the form `A' = B† ∘ M` and `B' = M ∘ A†`, where `M` is minus the
gradient of `F` at `B ∘ A`. Then `B† ∘ B - A ∘ A†` has derivative zero. The other layers of a deep
network are part of `F`. -/
theorem hasDerivAt_adjoint_comp_sub_comp_adjoint {A : ℝ → E →L[ℝ] F} {B : ℝ → F →L[ℝ] G}
    {M : E →L[ℝ] G} {t : ℝ} (hA : HasDerivAt A (adjoint (B t) ∘L M) t)
    (hB : HasDerivAt B (M ∘L adjoint (A t)) t) :
    HasDerivAt (fun s => adjoint (B s) ∘L B s - A s ∘L adjoint (A s)) 0 t := by
  refine ((hB.adjoint.clm_comp hB).sub
    (hA.clm_comp hA.adjoint)).congr_deriv ?_
  simp only [adjoint_comp, adjoint_adjoint, comp_assoc]
  abel

end Pair

variable {H : ℕ → Type*} [∀ k, NormedAddCommGroup (H k)] [∀ k, InnerProductSpace ℝ (H k)]
  [∀ k, CompleteSpace (H k)]

/-- **Gradient flow on a deep linear network with one output.** The layers are `W 0, …, W (n - 1)`
and the vector `b n`. The predictor is `θ = b 0`, and the loss is `f θ`. The vectors `b k` and `a k`
are those of backpropagation, see the head of the file. The curves are continuous on `[0, ∞)` and
solve the equation for `t > 0`. -/
structure IsLinearNetworkFlow (f : H 0 → ℝ) (n : ℕ) (W : ∀ k, ℝ → H k →L[ℝ] H (k + 1))
    (b a : ∀ k, ℝ → H k) : Prop where
  /-- The vectors `b` are computed from the last layer to the first. -/
  backward : ∀ k < n, ∀ t, b k t = adjoint (W k t) (b (k + 1) t)
  /-- The vector `a 0` is the gradient of the loss with respect to the predictor. -/
  forward_zero : ∀ t, a 0 t = gradient f (b 0 t)
  /-- The vectors `a` are computed from the first layer to the last. -/
  forward : ∀ k < n, ∀ t, a (k + 1) t = W k t (a k t)
  /-- The matrices are continuous on `[0, ∞)`. -/
  continuousOn_weight : ∀ k < n, ContinuousOn (W k) (Ici 0)
  /-- The last layer is continuous on `[0, ∞)`. -/
  continuousOn_last : ContinuousOn (b n) (Ici 0)
  /-- Each matrix moves along minus its gradient. -/
  hasDerivAt_weight : ∀ k < n, ∀ t > 0,
    HasDerivAt (W k) (-rankOne ℝ (b (k + 1) t) (a k t)) t
  /-- The last layer moves along minus its gradient. -/
  hasDerivAt_last : ∀ t > 0, HasDerivAt (b n) (-a n t) t

variable {f : H 0 → ℝ} {n : ℕ} {W : ∀ k, ℝ → H k →L[ℝ] H (k + 1)} {b a : ∀ k, ℝ → H k}

/-- **The differential of the loss of a deep linear network.** Let the matrices move with velocities
`V k` and the last layer with velocity `w`. Then the loss changes at the rate
`∑ k, ⟪b (k + 1), V k (a k)⟫ + ⟪w, a n⟫`. For matrices, `⟪b, V a⟫` is the Frobenius inner product of
`b aᵀ` and `V`. So `b (k + 1) (a k)ᵀ` is the gradient with respect to `W k`. -/
theorem hasDerivAt_comp_linearNetwork {t : ℝ} {V : ∀ k, H k →L[ℝ] H (k + 1)} {w : H n}
    (hb : ∀ k < n, ∀ s, b k s = adjoint (W k s) (b (k + 1) s))
    (ha0 : a 0 t = gradient f (b 0 t)) (ha : ∀ k < n, a (k + 1) t = W k t (a k t))
    (hf : DifferentiableAt ℝ f (b 0 t)) (hW : ∀ k < n, HasDerivAt (W k) (V k) t)
    (hv : HasDerivAt (b n) w t) :
    HasDerivAt (fun s => f (b 0 s))
      (∑ k ∈ Finset.range n, ⟪b (k + 1) t, V k (a k t)⟫ + ⟪w, a n t⟫) t := by
  obtain ⟨y, hy, hy'⟩ : ∃ y, HasDerivAt (b 0) y t ∧
      ⟪y, a 0 t⟫ = ∑ k ∈ Finset.Ico 0 n, ⟪b (k + 1) t, V k (a k t)⟫ + ⟪w, a n t⟫ := by
    refine Nat.decreasingInduction' (motive := fun m => ∃ y, HasDerivAt (b m) y t ∧
      ⟪y, a m t⟫ = ∑ k ∈ Finset.Ico m n, ⟪b (k + 1) t, V k (a k t)⟫ + ⟪w, a n t⟫)
      (fun k hk _ ⟨y, hy, hy'⟩ => ?_) n.zero_le ⟨w, hv, by simp⟩
    refine ⟨_, ((HasDerivAt.adjoint (hW k hk)).clm_apply hy).congr_of_eventuallyEq
      (.of_forall (hb k hk)), ?_⟩
    rw [Finset.sum_eq_sum_Ico_succ_bot hk, add_assoc, ← hy', ha k hk]
    rw [inner_add_left, adjoint_inner_left, adjoint_inner_left]
  rw [Finset.range_eq_Ico, ← hy', ha0, real_inner_comm]
  refine HasDerivAt.congr_deriv (f := fun s => f (b 0 s)) (hf.hasFDerivAt.comp_hasDerivAt t hy) ?_
  rw [gradient, toDual_symm_apply]

namespace IsLinearNetworkFlow

/-- **Conservation law between two matrices.** Along gradient flow on a deep linear network the
operator `(W (k + 1))† (W (k + 1)) - (W k) (W k)†` is constant. -/
theorem adjoint_comp_sub_comp_adjoint_eq (h : IsLinearNetworkFlow f n W b a) {k : ℕ}
    (hk : k + 1 < n) {t : ℝ} (ht : 0 ≤ t) :
    adjoint (W (k + 1) t) ∘L W (k + 1) t - W k t ∘L adjoint (W k t) =
      adjoint (W (k + 1) 0) ∘L W (k + 1) 0 - W k 0 ∘L adjoint (W k 0) := by
  have hc := h.continuousOn_weight k (by omega)
  have hc' := h.continuousOn_weight (k + 1) hk
  have hadj {i : ℕ} (hi : ContinuousOn (W i) (Ici 0)) :
      ContinuousOn (fun s => adjoint (W i s)) (Ici 0) :=
    (LinearIsometryEquiv.continuous _).comp_continuousOn hi
  refine eq_of_hasDerivAt_zero_of_continuousOn
    (g := fun s => adjoint (W (k + 1) s) ∘L W (k + 1) s - W k s ∘L adjoint (W k s))
    (((hadj hc').clm_comp hc').sub (hc.clm_comp (hadj hc))) (fun s hs => ?_) ht
  refine hasDerivAt_adjoint_comp_sub_comp_adjoint (M := -rankOne ℝ (b (k + 2) s) (a k s))
    ((h.hasDerivAt_weight k (by omega) s hs).congr_deriv ?_)
    ((h.hasDerivAt_weight (k + 1) hk s hs).congr_deriv ?_)
  · rw [comp_neg, comp_rankOne, ← h.backward (k + 1) hk]
  · rw [neg_comp, rankOne_comp, adjoint_adjoint, ← h.forward k (by omega)]

/-- **Conservation law at the last layer.** The last layer is a vector `v = b n`, and
`x ↦ ⟪v, x⟫ • v - (W (n - 1)) (W (n - 1))† x` is constant. -/
theorem rankOne_sub_comp_adjoint_eq (h : IsLinearNetworkFlow f n W b a) {k : ℕ}
    (hk : k + 1 = n) {t : ℝ} (ht : 0 ≤ t) :
    rankOne ℝ (b (k + 1) t) (b (k + 1) t) - W k t ∘L adjoint (W k t) =
      rankOne ℝ (b (k + 1) 0) (b (k + 1) 0) - W k 0 ∘L adjoint (W k 0) := by
  subst hk
  have hc := h.continuousOn_weight k (by omega)
  have hv := h.continuousOn_last
  have hadj : ContinuousOn (fun s => adjoint (W k s)) (Ici 0) :=
    (LinearIsometryEquiv.continuous _).comp_continuousOn hc
  have hr (y : H (k + 1)) : rankOne ℝ y y = adjoint (innerSL ℝ y) ∘L innerSL ℝ y := by
    ext x
    refine ext_inner_right ℝ fun w => ?_
    simp [adjoint_inner_left, inner_smul_left, mul_comm]
  have hv' : ContinuousOn (fun s => innerSL ℝ (b (k + 1) s)) (Ici 0) :=
    (innerSL ℝ).continuous.comp_continuousOn hv
  simp only [hr]
  refine eq_of_hasDerivAt_zero_of_continuousOn
    (g := fun s => adjoint (innerSL ℝ (b (k + 1) s)) ∘L innerSL ℝ (b (k + 1) s) -
      W k s ∘L adjoint (W k s))
    ((((LinearIsometryEquiv.continuous _).comp_continuousOn hv').clm_comp hv').sub
      (hc.clm_comp hadj)) (fun s hs => ?_) ht
  refine hasDerivAt_adjoint_comp_sub_comp_adjoint (M := -innerSL ℝ (a k s))
    ((h.hasDerivAt_weight k (by omega) s hs).congr_deriv ?_)
    (((innerSL ℝ).hasFDerivAt.comp_hasDerivAt s (h.hasDerivAt_last s hs)).congr_deriv ?_)
  · ext x
    refine ext_inner_right ℝ fun w => ?_
    simp [adjoint_inner_left, inner_smul_left, mul_comm]
  · ext x
    simp only [map_neg, comp_apply, neg_apply, innerSL_apply_apply, h.forward k k.lt_succ_self,
      adjoint_inner_right]
    rfl

end IsLinearNetworkFlow


section Static

variable {T : ∀ k, H k →L[ℝ] H (k + 1)} {y : ∀ k, H k} {n : ℕ}

/-- **Balanced weights have rank one.** Suppose that the matrices `T k` and the last layer `y n ≠ 0`
are balanced. Then there are unit vectors `u k` such that `T k` is `‖y n‖` times the operator
`x ↦ ⟪u k, x⟫ • u (k + 1)`, and `y k = ‖y n‖ ^ (n - k + 1) • u k`. -/
theorem exists_unit_of_balanced (hy : ∀ k < n, y k = adjoint (T k) (y (k + 1)))
    (h1 : ∀ k, k + 1 < n → T k ∘L adjoint (T k) = adjoint (T (k + 1)) ∘L T (k + 1))
    (h2 : ∀ k, k + 1 = n → T k ∘L adjoint (T k) = rankOne ℝ (y (k + 1)) (y (k + 1)))
    (h0 : y n ≠ 0) :
    ∃ u : ∀ k, H k, (∀ k ≤ n, ‖u k‖ = 1 ∧ y k = ‖y n‖ ^ (n - k + 1) • u k) ∧
      ∀ k < n, T k = ‖y n‖ • rankOne ℝ (u (k + 1)) (u k) := by
  obtain ⟨r, hr⟩ : ∃ r, r = ‖y n‖ := ⟨_, rfl⟩
  have hr0 : 0 < r := by rw [hr]; exact norm_pos_iff.2 h0
  rw [← hr]
  obtain ⟨u, hu⟩ : ∃ u : ∀ k, H k, ∀ k, u k = (r ^ (n - k + 1))⁻¹ • y k := ⟨_, fun _ => rfl⟩
  have hyu (k) : y k = r ^ (n - k + 1) • u k := by
    rw [hu, smul_inv_smul₀ (by positivity)]
  have key (m) (hm : m ≤ n) :
      ‖u m‖ = 1 ∧ (m < n → ‖u (m + 1)‖ = 1 ∧ T m = r • rankOne ℝ (u (m + 1)) (u m)) := by
    refine Nat.decreasingInduction' (motive := fun m =>
      ‖u m‖ = 1 ∧ (m < n → ‖u (m + 1)‖ = 1 ∧ T m = r • rankOne ℝ (u (m + 1)) (u m)))
      (fun k hk _ ⟨h3, h4⟩ => ?_) hm ⟨?_, fun h => absurd h (lt_irrefl n)⟩
    · have h5 : T k ∘L adjoint (T k) = ((r ^ 2 : ℝ) : ℝ) • rankOne ℝ (u (k + 1)) (u (k + 1)) := by
        rcases (Nat.succ_le_of_lt hk).eq_or_lt with h | h
        · rw [h2 k h, hyu (k + 1), show n - (k + 1) + 1 = 1 by omega]
          simp [smul_smul, sq]
        · rw [h1 k h, (h4 h).2]
          ext x
          simp [smul_smul, (h4 h).1, sq]
      have h6 : adjoint (T k) (u (k + 1)) = r • u k := by
        have h8 : n - k = n - (k + 1) + 1 := by omega
        rw [hu (k + 1), hu k, map_smul, ← hy k hk]
        rw [smul_smul, h8, pow_succ r (n - (k + 1) + 1)]
        congr 1
        field_simp
      have h7 := norm_adjoint_apply_of_comp_adjoint_eq (𝕜 := ℝ) hr0.le h3 h5
      rw [h6, norm_smul, Real.norm_of_nonneg hr0.le] at h7
      refine ⟨by simpa [hr0.ne'] using h7, fun _ => ⟨h3, ?_⟩⟩
      rw [eq_rankOne_of_comp_adjoint_eq h3 h5, h6]
      simp
    · rw [hu, Nat.sub_self, norm_smul, ← hr]
      simp [abs_of_pos, hr0, hr0.ne']
  exact ⟨u, fun k hk => ⟨(key k hk).1, hyu k⟩, fun k hk => ((key k hk.le).2 hk).2⟩

end Static

namespace IsLinearNetworkFlow

/-- The derivative of the predictor at a time at which the weights are balanced and not zero. -/
private theorem hasDerivAt_predictor (h : IsLinearNetworkFlow f n W b a) {t : ℝ} (ht : 0 < t)
    {u : ∀ k, H k}
    (hu : ∀ k ≤ n, ‖u k‖ = 1 ∧ b k t = ‖b n t‖ ^ (n - k + 1) • u k)
    (hW : ∀ k < n, W k t = ‖b n t‖ • rankOne ℝ (u (k + 1)) (u k)) :
    HasDerivAt (b 0) (-(‖b n t‖ ^ (2 * n) • (a 0 t + (n * ⟪u 0, a 0 t⟫) • u 0))) t := by
  generalize ‖b n t‖ = r at hu hW
  refine Nat.decreasingInduction' (n := n) (motive := fun k => HasDerivAt (b k)
    (-(r ^ (2 * (n - k)) • (a k t + (((n - k : ℕ) : ℝ) * ⟪u k, a k t⟫) • u k))) t)
    (fun k hk _ ih => ?_) n.zero_le (by simpa using h.hasDerivAt_last t ht)
  refine (((HasDerivAt.adjoint (h.hasDerivAt_weight k hk t ht)).clm_apply ih).congr_of_eventuallyEq
    (.of_forall (h.backward k hk))).congr_deriv ?_
  obtain ⟨m, hm⟩ : ∃ m, n = k + 1 + m := ⟨n - (k + 1), by omega⟩
  have e1 : n - (k + 1) = m := by omega
  have e2 : n - k = m + 1 := by omega
  rw [h.forward k hk, (hu (k + 1) hk).2, hW k hk]
  rw [e1, e2]
  have h3 := (hu (k + 1) hk).1
  have h4 := (hu k hk.le).1
  simp only [map_neg, map_smul, map_add, adjoint_rankOne, neg_apply, rankOne_apply, smul_apply,
    inner_smul_right, real_inner_self_eq_norm_sq, h3]
  push_cast
  module

variable (h : IsLinearNetworkFlow f n W b a)
  (h1 : ∀ k, k + 1 < n → W k 0 ∘L adjoint (W k 0) = adjoint (W (k + 1) 0) ∘L W (k + 1) 0)
  (h2 : ∀ k, k + 1 = n → W k 0 ∘L adjoint (W k 0) = rankOne ℝ (b (k + 1) 0) (b (k + 1) 0))
include h h1 h2

/-- **Balanced weights stay balanced** along gradient flow on a deep linear network. -/
theorem balanced {t : ℝ} (ht : 0 ≤ t) :
    (∀ k, k + 1 < n → W k t ∘L adjoint (W k t) = adjoint (W (k + 1) t) ∘L W (k + 1) t) ∧
      ∀ k, k + 1 = n → W k t ∘L adjoint (W k t) = rankOne ℝ (b (k + 1) t) (b (k + 1) t) := by
  refine ⟨fun k hk => ?_, fun k hk => ?_⟩
  · have := h.adjoint_comp_sub_comp_adjoint_eq hk ht
    rw [h1 k hk, sub_self, sub_eq_zero] at this
    exact this.symm
  · have := h.rankOne_sub_comp_adjoint_eq hk ht
    rw [h2 k hk, sub_self, sub_eq_zero] at this
    exact this.symm

/-- For balanced weights the norm of the predictor is the norm of the last layer to the power
`n + 1`. -/
theorem norm_predictor_eq {t : ℝ} (ht : 0 ≤ t) : ‖b 0 t‖ = ‖b n t‖ ^ (n + 1) := by
  rcases eq_or_ne (b n t) 0 with h0 | h0
  · have h3 : b 0 t = 0 := Nat.decreasingInduction' (motive := fun k => b k t = 0)
      (fun k hk _ h3 => by rw [h.backward k hk, h3, map_zero]) n.zero_le h0
    simp [h3, h0]
  · obtain ⟨h3, h4⟩ := h.balanced h1 h2 ht
    obtain ⟨u, hu, -⟩ := exists_unit_of_balanced (T := fun k => W k t) (y := fun k => b k t)
      (fun k hk => h.backward k hk t) h3 h4 h0
    obtain ⟨h5, h6⟩ := hu 0 n.zero_le
    rw [h6, norm_smul, h5]
    simp

/-- The vector `z = θ / ‖v‖ ^ n` solves the balanced flow. At a zero of `v` the derivative of `v` is
zero, because the last matrix is zero too. -/
private theorem hasDerivAt_normalized {t : ℝ} (ht : 0 < t) {z : ℝ → H 0}
    (hz : ∀ t, z t = (‖b n t‖ ^ n)⁻¹ • b 0 t) (hzn : ∀ t ≥ 0, ‖z t‖ = ‖b n t‖) :
    HasDerivAt z (-(‖z t‖ ^ n • a 0 t)) t := by
  obtain ⟨h3, h4⟩ := h.balanced h1 h2 ht.le
  have hv := h.hasDerivAt_last t ht
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [funext hz]
    simpa using hv
  rw [hzn t ht.le]
  rcases eq_or_ne (b n t) 0 with h0 | h0
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have h5 : a (m + 1) t = 0 := by
      have h6 : adjoint (W m t) = 0 := by
        rw [← norm_eq_zero, ← mul_self_eq_zero, ← norm_adjoint_comp_self, adjoint_adjoint]
        simp [h4 m rfl, h0]
      rw [h.forward m m.lt_succ_self, ← adjoint_adjoint (W m t), h6]
      simp
    rw [h5, neg_zero, hasDerivAt_iff_isLittleO] at hv
    have h7 : z t = 0 := norm_eq_zero.1 (by rw [hzn t ht.le, h0, norm_zero])
    have h8 : -(‖b (m + 1) t‖ ^ (m + 1) • a 0 t) = 0 := by simp [h0]
    rw [h8, hasDerivAt_iff_isLittleO]
    refine Asymptotics.IsLittleO.congr' (Asymptotics.IsLittleO.of_norm_left ?_) .rfl .rfl
    refine hv.norm_left.congr' ?_ .rfl
    filter_upwards [eventually_gt_nhds ht] with s hs
    simp [h0, h7, hzn s hs.le]
  obtain ⟨u, hu, hW⟩ := exists_unit_of_balanced (T := fun k => W k t) (y := fun k => b k t)
    (fun k hk => h.backward k hk t) h3 h4 h0
  have hθ := h.hasDerivAt_predictor ht hu hW
  obtain ⟨hu0, hb0⟩ := hu 0 n.zero_le
  have hr0 : 0 < ‖b n t‖ := norm_pos_iff.2 h0
  have hinn : ⟪b n t, a n t⟫ = ⟪b 0 t, a 0 t⟫ :=
    (Nat.decreasingInduction' (motive := fun k => ⟪b k t, a k t⟫ = ⟪b n t, a n t⟫)
      (fun k hk _ ih => by rw [h.backward k hk, adjoint_inner_left, ← h.forward k hk, ih])
      n.zero_le rfl).symm
  have hρ : HasDerivAt (fun s => ‖b n s‖) (-(‖b n t‖ ^ n * ⟪u 0, a 0 t⟫)) t := by
    have h5 := (hv.norm_sq.sqrt (by positivity))
    simp only [Real.sqrt_sq (norm_nonneg _)] at h5
    refine h5.congr_deriv ?_
    rw [inner_neg_right, hinn, hb0, inner_smul_left]
    simp only [Nat.sub_zero, RCLike.conj_to_real]
    field_simp
    ring
  rw [funext hz]
  refine (((hρ.pow n).inv (pow_ne_zero n hr0.ne')).smul hθ).congr_deriv ?_
  simp only [Pi.inv_apply, Pi.pow_apply]
  rw [hb0]
  generalize ‖b n t‖ = r at hr0
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp only [smul_smul, smul_neg, smul_add, Nat.sub_zero, Nat.add_sub_cancel]
  match_scalars <;>
  · field_simp
    ring

/-- **Gradient flow on balanced weights is the balanced flow.** Let the weights of a deep linear
network with `n + 1` layers solve gradient flow, and let them be balanced at time `0`. Then the
predictor is `θ = ‖z‖ ^ n • z`, where `z` solves `z' = -(‖z‖ ^ n • ∇f (‖z‖ ^ n • z))`. The norm of
`z` is the norm of the last layer. Nothing is assumed about `f`. -/
theorem exists_balancedFlow_eq :
    ∃ z : ℝ → H 0, (∀ t ≥ 0, b 0 t = ‖z t‖ ^ n • z t) ∧ (∀ t ≥ 0, ‖z t‖ = ‖b n t‖) ∧
      ContinuousOn z (Ici 0) ∧
        ∀ t > 0, HasDerivAt z (-(‖z t‖ ^ n • gradient f (‖z t‖ ^ n • z t))) t := by
  obtain ⟨z, hz⟩ : ∃ z : ℝ → H 0, ∀ t, z t = (‖b n t‖ ^ n)⁻¹ • b 0 t := ⟨_, fun _ => rfl⟩
  have hzn (t : ℝ) (ht : 0 ≤ t) : ‖z t‖ = ‖b n t‖ := by
    rw [hz, norm_smul, h.norm_predictor_eq h1 h2 ht]
    rw [norm_inv, norm_pow, norm_norm]
    rcases eq_or_ne ‖b n t‖ 0 with h0 | h0
    · rw [h0]; simp
    · rw [pow_succ, inv_mul_cancel_left₀ (pow_ne_zero n h0)]
  have hzb (t : ℝ) (ht : 0 ≤ t) : b 0 t = ‖z t‖ ^ n • z t := by
    rw [hzn t ht, hz]
    rcases eq_or_ne (b n t) 0 with h0 | h0
    · have h3 := h.norm_predictor_eq h1 h2 ht
      rw [h0, norm_zero, zero_pow n.succ_ne_zero, norm_eq_zero] at h3
      simp [h3]
    · rw [smul_inv_smul₀ (pow_ne_zero n (norm_ne_zero_iff.2 h0))]
  have hbc : ContinuousOn (b 0) (Ici 0) :=
    Nat.decreasingInduction' (motive := fun k => ContinuousOn (b k) (Ici 0))
      (fun k hk _ ih => (((LinearIsometryEquiv.continuous _).comp_continuousOn
        (h.continuousOn_weight k hk)).clm_apply ih).congr fun t _ => h.backward k hk t)
      n.zero_le h.continuousOn_last
  refine ⟨z, hzb, hzn, fun t ht => ?_, fun t ht => ?_⟩
  · rcases eq_or_ne (b n t) 0 with h0 | h0
    · have h3 : z t = 0 := norm_eq_zero.1 (by rw [hzn t ht, h0, norm_zero])
      rw [ContinuousWithinAt, h3, tendsto_zero_iff_norm_tendsto_zero]
      have h4 := (h.continuousOn_last.norm t ht).tendsto
      rw [h0, norm_zero] at h4
      exact h4.congr' (eventually_mem_nhdsWithin.mono fun s hs => (hzn s hs).symm)
    · rw [funext hz]
      exact ((h.continuousOn_last.norm t ht).pow n |>.inv₀
        (pow_ne_zero n (norm_ne_zero_iff.2 h0))).smul (hbc t ht)
  · rw [← hzb t ht.le, ← h.forward_zero t]
    exact h.hasDerivAt_normalized h1 h2 ht hz hzn

end IsLinearNetworkFlow

section Construction

variable {u : ∀ k, H k} {z : ℝ → H 0}

/-- The derivative of the norm along the balanced flow. -/
private theorem hasDerivAt_norm_of_balancedFlow {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {z : ℝ → E} {t : ℝ} {m : ℕ} {g : E} (h0 : z t ≠ 0)
    (hz : HasDerivAt z (-(‖z t‖ ^ (m + 1) • g)) t) :
    HasDerivAt (fun s => ‖z s‖) (-(‖z t‖ ^ m * ⟪z t, g⟫)) t := by
  have h1 : 0 < ‖z t‖ := norm_pos_iff.2 h0
  have h2 := hz.norm_sq.sqrt (by positivity)
  simp only [Real.sqrt_sq (norm_nonneg _)] at h2
  refine h2.congr_deriv ?_
  rw [inner_neg_right, inner_smul_right]
  field_simp
  ring

/-- The weights that belong to a balanced flow `z` without zeros and to unit vectors `u`. -/
private theorem isLinearNetworkFlow_of_balancedFlow (hu : ∀ k ≤ n, ‖u k‖ = 1)
    (hzc : ContinuousOn z (Ici 0)) (hz0 : ∀ t ≥ 0, z t ≠ 0)
    (hz : ∀ t > 0, HasDerivAt z (-(‖z t‖ ^ n • a 0 t)) t)
    (ha0 : ∀ t, a 0 t = gradient f (‖z t‖ ^ n • z t))
    (ha : ∀ k t, a (k + 1) t = (‖z t‖ ^ k * ⟪z t, a 0 t⟫) • u (k + 1))
    (hb0 : ∀ t, b 0 t = ‖z t‖ ^ n • z t)
    (hb : ∀ k t, b (k + 1) t = ‖z t‖ ^ (n - k) • u (k + 1))
    (hW0 : ∀ t, W 0 t = rankOne ℝ (u 1) (z t))
    (hW : ∀ k t, W (k + 1) t = ‖z t‖ • rankOne ℝ (u (k + 2)) (u (k + 1))) :
    IsLinearNetworkFlow f n W b a where
  backward k hk t := by
    obtain ⟨m, rfl⟩ : ∃ m, n = k + 1 + m := ⟨n - (k + 1), by omega⟩
    cases k with
    | zero => simp [hW0, hb0, hb, hu 1 hk]
    | succ k =>
      have e1 : k + 1 + 1 + m - k = m + 1 + 1 := by omega
      have e2 : k + 1 + 1 + m - (k + 1) = m + 1 := by omega
      rw [hW, hb, hb]
      rw [e1, e2]
      simp [hu (k + 2) hk, smul_smul, pow_succ]
  forward_zero t := by rw [hb0, ha0]
  forward k hk t := by
    cases k with
    | zero => simp [hW0, ha]
    | succ k =>
      rw [ha, ha, hW]
      simp [hu (k + 1) hk.le, smul_smul, pow_succ, mul_comm, mul_left_comm]
  continuousOn_weight k _ := by
    cases k with
    | zero => exact ((rankOne ℝ (u 1)).continuous.comp_continuousOn hzc).congr fun t _ => hW0 t
    | succ k => exact (hzc.norm.smul continuousOn_const).congr fun t _ => hW k t
  continuousOn_last := by
    cases n with
    | zero => exact hzc.congr fun t _ => by simp [hb0]
    | succ m => exact ((hzc.norm.pow _).smul continuousOn_const).congr fun t _ => hb m t
  hasDerivAt_weight k hk t ht := by
    obtain ⟨m, rfl⟩ : ∃ m, n = k + 1 + m := ⟨n - (k + 1), by omega⟩
    cases k with
    | zero =>
      rw [funext hW0]
      refine ((rankOne ℝ (u 1)).hasFDerivAt.comp_hasDerivAt t (hz t ht)).congr_deriv ?_
      simp [hb]
    | succ k =>
      rw [funext (hW k)]
      have h1 := hasDerivAt_norm_of_balancedFlow (m := k + 1 + m) (g := a 0 t) (hz0 t ht.le)
        ((hz t ht).congr_deriv (by ring_nf))
      refine (h1.smul_const (rankOne ℝ (u (k + 2)) (u (k + 1)))).congr_deriv ?_
      rw [hb, ha, show k + 1 + 1 + m - (k + 1) = m + 1 by omega]
      simp only [map_smul, smul_apply, smul_smul, neg_smul]
      ring_nf
  hasDerivAt_last t ht := by
    cases n with
    | zero =>
      have h1 : b 0 = z := funext fun t => by simp [hb0]
      simpa [h1] using hz t ht
    | succ m =>
      have h1 : b (m + 1) = fun t => ‖z t‖ • u (m + 1) := funext fun t => by simp [hb]
      rw [h1, ha, ← neg_smul]
      exact (hasDerivAt_norm_of_balancedFlow (hz0 t ht.le) (hz t ht)).smul_const _

/-- **Every balanced flow without zeros comes from weights.** Let `u k` be unit vectors of the
spaces `H k`, and let `z` solve the balanced flow with `z t ≠ 0` for all `t` and `z 0 = ‖z 0‖ • u
0`. Then there is a gradient flow on a deep linear network with predictor `‖z‖ ^ n • z` that starts
at the weights of rank one `‖z 0‖ • u (k + 1) (u k)ᵀ`. -/
theorem exists_isLinearNetworkFlow_of_balancedFlow (hu : ∀ k ≤ n, ‖u k‖ = 1)
    (hzc : ContinuousOn z (Ici 0)) (hz0 : ∀ t ≥ 0, z t ≠ 0) (hzu : z 0 = ‖z 0‖ • u 0)
    (hz : ∀ t > 0, HasDerivAt z (-(‖z t‖ ^ n • gradient f (‖z t‖ ^ n • z t))) t) :
    ∃ (W : ∀ k, ℝ → H k →L[ℝ] H (k + 1)) (b a : ∀ k, ℝ → H k), IsLinearNetworkFlow f n W b a ∧
      (∀ t, b 0 t = ‖z t‖ ^ n • z t) ∧ b n 0 = ‖z 0‖ • u n ∧
        ∀ k < n, W k 0 = ‖z 0‖ • rankOne ℝ (u (k + 1)) (u k) := by
  refine ⟨fun k => Nat.casesOn k (fun t => rankOne ℝ (u 1) (z t))
      fun k t => ‖z t‖ • rankOne ℝ (u (k + 2)) (u (k + 1)),
    fun k => Nat.casesOn k (fun t => ‖z t‖ ^ n • z t) fun k t => ‖z t‖ ^ (n - k) • u (k + 1),
    fun k => Nat.casesOn k (fun t => gradient f (‖z t‖ ^ n • z t))
      fun k t => (‖z t‖ ^ k * ⟪z t, gradient f (‖z t‖ ^ n • z t)⟫) • u (k + 1),
    isLinearNetworkFlow_of_balancedFlow hu hzc hz0 hz (fun _ => rfl) (fun _ _ => rfl)
      (fun _ => rfl) (fun _ _ => rfl) (fun _ => rfl) fun _ _ => rfl, fun _ => rfl, ?_, ?_⟩
  · cases n with
    | zero => simpa using hzu
    | succ m => simp
  · intro k _
    cases k with
    | zero =>
      refine (congrArg (rankOne ℝ (u 1)) hzu).trans ?_
      simp
    | succ k => rfl

end Construction

end NeuralNetwork
