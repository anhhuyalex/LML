/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Operator.Bilinear

/-!
# Lipschitz bounds and linear growth

A Lipschitz map grows at most linearly, with a constant that also controls the value at zero.
The real-valued corollary produces the lower bound `-D' * (1 + |x|) ≤ u x` from a bounded
derivative. A function of finitely many real variables with bounded partial derivatives, and a
product of bounded Lipschitz maps into a normed ring, are Lipschitz. The last statement holds
for every bounded bilinear map, for example for the rank-one operators formed from two bounded
Lipschitz maps.
-/

@[expose] public section

open scoped NNReal

/-- A Lipschitz map satisfies `‖f x‖ ≤ C * (1 + ‖x‖)` with `C = max K ‖f 0‖`. -/
theorem LipschitzWith.norm_le_max_mul_one_add_norm {E F : Type*} [SeminormedAddCommGroup E]
    [SeminormedAddCommGroup F] {K : ℝ≥0} {f : E → F} (hf : LipschitzWith K f) (x : E) :
    ‖f x‖ ≤ max (K : ℝ) ‖f 0‖ * (1 + ‖x‖) := by
  have h : ‖f x - f 0‖ ≤ K * ‖x‖ := by simpa using hf.norm_sub_le x 0
  have h1 := norm_le_norm_add_norm_sub' (f x) (f 0)
  have h2 : (K : ℝ) * ‖x‖ ≤ max (K : ℝ) ‖f 0‖ * ‖x‖ :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
  linarith [le_max_right (K : ℝ) ‖f 0‖]

/-- A Lipschitz map satisfies `‖f x‖ ≤ C * (1 + ‖x‖) ^ n` with `C = max K ‖f 0‖`, for every `n ≠ 0`:
this is the form of a polynomial growth hypothesis. -/
theorem LipschitzWith.norm_le_max_mul_one_add_norm_pow {E F : Type*} [SeminormedAddCommGroup E]
    [SeminormedAddCommGroup F] {K : ℝ≥0} {f : E → F} (hf : LipschitzWith K f) {n : ℕ} (hn : n ≠ 0)
    (x : E) : ‖f x‖ ≤ max (K : ℝ) ‖f 0‖ * (1 + ‖x‖) ^ n := by
  refine (hf.norm_le_max_mul_one_add_norm x).trans ?_
  gcongr
  exact le_self_pow₀ (le_add_of_nonneg_right (norm_nonneg x)) hn

/-- A bounded derivative gives a Lipschitz bound, for `f : 𝕜 → G` with `𝕜` an `RCLike` field
and `G` a normed space over it. -/
theorem norm_sub_le_mul_norm_sub_of_norm_deriv_le {𝕜 G : Type*} [RCLike 𝕜]
    [NormedAddCommGroup G] [NormedSpace 𝕜 G] {f : 𝕜 → G} {D : ℝ} (hf : Differentiable 𝕜 f)
    (hD : ∀ x, ‖deriv f x‖ ≤ D) (a b : 𝕜) : ‖f a - f b‖ ≤ D * ‖a - b‖ :=
  convex_univ.norm_image_sub_le_of_norm_deriv_le (fun z _ => hf z) (fun z _ => hD z)
    (Set.mem_univ b) (Set.mem_univ a)

/-- A differentiable function with `|U'| ≤ D` has the Lipschitz constant `D`. -/
theorem Differentiable.lipschitzWith_of_abs_deriv_le {U : ℝ → ℝ} (hU : Differentiable ℝ U) {D : ℝ}
    (hD : ∀ x, |deriv U x| ≤ D) : LipschitzWith D.toNNReal U :=
  .of_dist_le_mul fun x y => by
    rw [Real.coe_toNNReal D ((abs_nonneg _).trans (hD 0))]
    exact norm_sub_le_mul_norm_sub_of_norm_deriv_le hU hD x y

/-- A function with a bounded derivative has a linear lower bound, after enlarging the
constant. -/
theorem exists_ge_neg_mul_one_add_abs_of_abs_deriv_le {u : ℝ → ℝ} {D : ℝ}
    (hu : Differentiable ℝ u) (hD : ∀ x, |deriv u x| ≤ D) :
    ∃ D' : ℝ, D ≤ D' ∧ ∀ x, -D' * (1 + |x|) ≤ u x := by
  have hD0 : 0 ≤ D := (abs_nonneg _).trans (hD 0)
  refine ⟨max D |u 0|, le_max_left _ _, fun x => ?_⟩
  have h := (hu.lipschitzWith_of_abs_deriv_le hD).norm_le_max_mul_one_add_norm x
  simp only [Real.norm_eq_abs, Real.coe_toNNReal D hD0] at h
  rw [neg_mul]
  exact neg_le_of_abs_le h

/-- A bound `|f x - f 0| ≤ D * ‖x‖` and the lower bound `-D` at zero give the linear lower bound
`-D * (1 + ‖x‖)` with the same constant. No regularity of `f` is used. -/
theorem neg_mul_one_add_norm_le_of_abs_sub_apply_zero_le {E : Type*} [SeminormedAddCommGroup E]
    {f : E → ℝ} {D : ℝ} (hf : ∀ x, |f x - f 0| ≤ D * ‖x‖) (h0 : -D ≤ f 0) (x : E) :
    -D * (1 + ‖x‖) ≤ f x := by
  linarith [neg_le_of_abs_le (hf x)]

/-- A derivative bounded by `D` and the lower bound `-D` at zero give the linear lower bound
`-D * (1 + |x|)` with the same constant. -/
theorem neg_mul_one_add_abs_le_of_abs_deriv_le {u : ℝ → ℝ} {D : ℝ} (hu : Differentiable ℝ u)
    (hD : ∀ x, |deriv u x| ≤ D) (h0 : -D ≤ u 0) (x : ℝ) : -D * (1 + |x|) ≤ u x :=
  neg_mul_one_add_norm_le_of_abs_sub_apply_zero_le
    (fun y => by simpa only [sub_zero, Real.norm_eq_abs] using
      norm_sub_le_mul_norm_sub_of_norm_deriv_le hu hD y 0) h0 x

/-- A function of finitely many real variables with partial derivatives bounded by `L` is
Lipschitz for the sup norm. -/
theorem lipschitzWith_of_abs_partial_le {ι : Type*} [Fintype ι] {g : (ι → ℝ) → ℝ}
    {g' : (ι → ℝ) → ι → ℝ}
    (hg : ∀ x, HasFDerivAt g
      (∑ a, g' x a • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) a) x)
    {L : ℝ≥0} (hL : ∀ x a, |g' x a| ≤ L) : LipschitzWith (Fintype.card ι * L) g := by
  refine lipschitzWith_of_nnNorm_fderiv_le (fun x => (hg x).differentiableAt) fun x => ?_
  rw [(hg x).fderiv, ← NNReal.coe_le_coe, coe_nnNorm]
  push_cast
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y => ?_
  rw [sum_apply]
  refine (norm_sum_le _ _).trans ?_
  have h (a : ι) : ‖(g' x a • ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : ι => ℝ) a) y‖ ≤ L * ‖y‖ := by
    rw [smul_apply, norm_smul, Real.norm_eq_abs]
    exact mul_le_mul (hL x a) (norm_le_pi_norm y a) (norm_nonneg _) L.coe_nonneg
  refine (Finset.sum_le_sum fun a _ => h a).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc]

/-- A Lipschitz function on the line plus an affine function is Lipschitz. -/
theorem LipschitzWith.add_affine {f : ℝ → ℝ} {K : ℝ≥0} (hf : LipschitzWith K f) (a c : ℝ) :
    LipschitzWith (K + ‖a‖₊) fun x => f x + (a * x + c) :=
  hf.add (.of_dist_le_mul fun x y => by
    simp [Real.dist_eq])

/-- The product of two bounded Lipschitz maps into a normed ring is Lipschitz. -/
theorem LipschitzWith.mul_of_norm_le {α R : Type*} [PseudoMetricSpace α]
    [NonUnitalSeminormedRing R] {g h : α → R} {Lg Lh Bg Bh : ℝ≥0} (hg : LipschitzWith Lg g)
    (hh : LipschitzWith Lh h) (hBg : ∀ x, ‖g x‖ ≤ Bg) (hBh : ∀ x, ‖h x‖ ≤ Bh) :
    LipschitzWith (Bg * Lh + Bh * Lg) fun x => g x * h x := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [dist_eq_norm, show g x * h x - g y * h y = g x * (h x - h y) + (g x - g y) * h y by
    rw [mul_sub, sub_mul, sub_add_sub_cancel]]
  refine (norm_add_le _ _).trans ?_
  push_cast
  rw [add_mul, mul_assoc, mul_assoc]
  refine add_le_add ((norm_mul_le _ _).trans ?_) ((norm_mul_le _ _).trans ?_)
  · rw [← dist_eq_norm]
    exact mul_le_mul (hBg x) (hh.dist_le_mul x y) dist_nonneg Bg.coe_nonneg
  · rw [mul_comm, ← dist_eq_norm]
    exact mul_le_mul (hBh y) (hg.dist_le_mul x y) dist_nonneg Bh.coe_nonneg

/-- A bounded bilinear map of two bounded Lipschitz maps is Lipschitz. -/
theorem LipschitzWith.bilinear_of_norm_le {α E F G : Type*} [PseudoMetricSpace α]
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] [SeminormedAddCommGroup F] [NormedSpace ℝ F]
    [SeminormedAddCommGroup G] [NormedSpace ℝ G] (B : E →L[ℝ] F →L[ℝ] G) {f : α → E} {g : α → F}
    {Lf Lg Bf Bg : ℝ≥0} (hf : LipschitzWith Lf f) (hg : LipschitzWith Lg g)
    (hBf : ∀ x, ‖f x‖ ≤ Bf) (hBg : ∀ x, ‖g x‖ ≤ Bg) :
    LipschitzWith (‖B‖₊ * (Bf * Lg + Bg * Lf)) fun x => B (f x) (g x) := by
  refine .of_dist_le_mul fun x y => ?_
  have e : B (f x) (g x) - B (f y) (g y) = B (f x) (g x - g y) + B (f x - f y) (g y) := by
    simp
  have h1 := B.le_of_opNorm₂_le_of_le le_rfl (hBf x) ((dist_eq_norm _ _).symm.trans_le
    (hg.dist_le_mul x y))
  have h2 := B.le_of_opNorm₂_le_of_le le_rfl ((dist_eq_norm _ _).symm.trans_le
    (hf.dist_le_mul x y)) (hBg y)
  rw [dist_eq_norm, e]
  refine ((norm_add_le _ _).trans (add_le_add h1 h2)).trans_eq ?_
  push_cast
  ring

/-- The rank-one operators `u ↦ f x u • g x` of two bounded Lipschitz maps are Lipschitz in `x`. -/
theorem LipschitzWith.smulRight_of_norm_le {α E F : Type*} [PseudoMetricSpace α]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : α → E →L[ℝ] ℝ} {g : α → F} {Lf Lg Bf Bg : ℝ≥0} (hf : LipschitzWith Lf f)
    (hg : LipschitzWith Lg g) (hBf : ∀ x, ‖f x‖ ≤ Bf) (hBg : ∀ x, ‖g x‖ ≤ Bg) :
    LipschitzWith (Bf * Lg + Bg * Lf) fun x => (f x).smulRight (g x) := by
  have h := hf.bilinear_of_norm_le (StrongDual.smulRightL ℝ E F) hg hBf hBg
  refine h.weaken (mul_le_of_le_one_left zero_le ?_)
  exact ContinuousLinearMap.opNorm_le_bound₂ _ zero_le_one fun c v => by simp

/-- A finite sum of fixed vectors with bounded Lipschitz coefficients is bounded and Lipschitz. -/
theorem exists_lipschitzWith_sum_smul_const {α κ E : Type*} [PseudoMetricSpace α]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (s : Finset κ) {f : κ → α → ℝ}
    (hf : ∀ k ∈ s, ∃ B Λ : ℝ≥0, LipschitzWith Λ (f k) ∧ ∀ x, ‖f k x‖ ≤ B) (e : κ → E) :
    ∃ B Λ : ℝ≥0, LipschitzWith Λ (fun x => ∑ k ∈ s, f k x • e k) ∧
      ∀ x, ‖∑ k ∈ s, f k x • e k‖ ≤ B := by
  induction s using Finset.cons_induction_on with
  | empty => exact ⟨0, 0, by simp, by simp⟩
  | cons k s hk ih =>
    obtain ⟨B, Λ, h1, h2⟩ := ih fun k hk => hf k (Finset.mem_cons_of_mem hk)
    obtain ⟨B', Λ', h3, h4⟩ := hf k (Finset.mem_cons_self k s)
    refine ⟨B' * ‖e k‖₊ + B, Λ' * ‖e k‖₊ + Λ, ?_, fun x => ?_⟩
    · simp only [Finset.sum_cons]
      refine LipschitzWith.add (.of_dist_le_mul fun x y => ?_) h1
      rw [dist_eq_norm, ← sub_smul, norm_smul, ← dist_eq_norm]
      push_cast
      rw [mul_right_comm]
      exact mul_le_mul_of_nonneg_right (h3.dist_le_mul x y) (norm_nonneg _)
    · rw [Finset.sum_cons]
      refine (norm_add_le _ _).trans ?_
      push_cast
      rw [norm_smul]
      exact add_le_add (mul_le_mul_of_nonneg_right (h4 x) (norm_nonneg _)) (h2 x)
