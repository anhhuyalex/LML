/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import LeanMachineLearning.ForMathlib.Analysis.Calculus.QuadraticTaylor
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Topology.Algebra.Support

/-!
# Expansion of a function along a rotation

If `(s, w)` is a pair of independent standard Gaussian variables, then `cos θ s + sin θ w` is again
standard Gaussian. So a cavity argument that adds a coordinate to a normalized sum replaces `s` by
`cos θ s + sin θ w` with a small angle `θ`. This file has the corresponding second-order expansion
in `θ`, with an error that is uniform in `s`.
-/

@[expose] public section

open Set

/-- **The third derivative along a rotation is bounded.** Let `g₁`, `g₂` and `g₃` be bounded
functions that vanish outside the ball of radius `R`, in the place of the derivatives of a function
`f`. At the point `u = cos t s + sin t w` with the velocity `v = -sin t s + cos t w`, the third
derivative `g₃ v³ - 3 g₂ u v - g₁ v` is at most a constant times `1 + |w|³`, uniformly in `s`. -/
theorem norm_third_deriv_comp_rotation_le {g₁ g₂ g₃ : ℝ → ℝ} {D₁ D₂ D₃ R : ℝ}
    (hD₁ : ∀ x, ‖g₁ x‖ ≤ D₁) (hD₂ : ∀ x, ‖g₂ x‖ ≤ D₂) (hD₃ : ∀ x, ‖g₃ x‖ ≤ D₃) (hR1 : 1 ≤ R)
    (hz1 : ∀ x, R < |x| → g₁ x = 0) (hz2 : ∀ x, R < |x| → g₂ x = 0)
    (hz3 : ∀ x, R < |x| → g₃ x = 0) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {s w u v : ℝ}
    (hu : u = Real.cos t * s + Real.sin t * w) (hv : v = -Real.sin t * s + Real.cos t * w) :
    ‖g₃ u * v ^ 3 - 3 * g₂ u * u * v - g₁ u * v‖ ≤
      (D₃ + 3 * D₂ * R + D₁) * (32 * R ^ 3) * (1 + |w| ^ 3) := by
  have h1 := (norm_nonneg _).trans (hD₁ 0)
  have h2 := (norm_nonneg _).trans (hD₂ 0)
  have h3 := (norm_nonneg _).trans (hD₃ 0)
  by_cases hut : R < |u|
  · rw [hz1 _ hut, hz2 _ hut, hz3 _ hut]
    simp only [zero_mul, mul_zero, sub_zero, norm_zero]
    positivity
  rw [not_lt] at hut
  have hcos : 1 / 2 ≤ Real.cos t := by
    have := Real.one_sub_sq_div_two_le_cos (x := t)
    nlinarith [ht.1, ht.2]
  have hvw : Real.cos t * v = w - Real.sin t * u := by
    rw [hu, hv]
    linear_combination w * Real.sin_sq_add_cos_sq t
  have hw := abs_nonneg w
  have hvt : |v| ≤ 2 * R * (1 + |w|) := by
    have h4 : |Real.cos t * v| ≤ |w| + R := by
      rw [hvw]
      refine (abs_sub _ _).trans (add_le_add_right ?_ _)
      rw [abs_mul]
      exact (mul_le_mul (Real.abs_sin_le_one t) hut (abs_nonneg _) zero_le_one).trans_eq
        (one_mul R)
    rw [abs_mul, abs_of_pos (by linarith)] at h4
    have h5 : 1 / 2 * |v| ≤ |w| + R :=
      (mul_le_mul_of_nonneg_right hcos (abs_nonneg _)).trans h4
    nlinarith
  have hV : 1 ≤ 2 * R * (1 + |w|) := by nlinarith
  have hV3 : (2 * R * (1 + |w|)) ^ 3 ≤ 32 * R ^ 3 * (1 + |w| ^ 3) := by
    have h6 : (1 + |w|) ^ 3 ≤ 4 * (1 + |w| ^ 3) := by
      nlinarith [mul_nonneg (add_nonneg zero_le_one hw) (sq_nonneg (|w| - 1))]
    calc _ = 8 * R ^ 3 * (1 + |w|) ^ 3 := by ring
      _ ≤ 8 * R ^ 3 * (4 * (1 + |w| ^ 3)) := by gcongr
      _ = _ := by ring
  have hv3 : |v| ^ 3 ≤ (2 * R * (1 + |w|)) ^ 3 := by gcongr
  have hv1 : |v| ≤ (2 * R * (1 + |w|)) ^ 3 := hvt.trans (le_self_pow₀ hV (by simp))
  calc _ ≤ D₃ * |v| ^ 3 + 3 * D₂ * R * |v| + D₁ * |v| := by
        refine (norm_sub_le _ _).trans
          (add_le_add ((norm_sub_le _ _).trans (add_le_add ?_ ?_)) ?_)
        · rw [norm_mul, norm_pow, Real.norm_eq_abs v]
          gcongr
          exact hD₃ _
        · rw [norm_mul, norm_mul, norm_mul, Real.norm_eq_abs v, Real.norm_eq_abs u,
            Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 3)]
          gcongr
          exact hD₂ _
        · rw [norm_mul, Real.norm_eq_abs v]
          gcongr
          exact hD₁ _
    _ ≤ (D₃ + 3 * D₂ * R + D₁) * (2 * R * (1 + |w|)) ^ 3 := by
        rw [add_mul, add_mul]
        gcongr
    _ ≤ (D₃ + 3 * D₂ * R + D₁) * (32 * R ^ 3 * (1 + |w| ^ 3)) := by gcongr
    _ = _ := by ring

/-- **Second-order expansion along a rotation.** Let `f` be `C³` with compact support. For a small
angle `θ ≥ 0`, `f (cos θ s + sin θ w)` is
`f s + θ w f' s + θ² / 2 (w² f'' s - s f' s)` up to an error of at most `C θ³ (1 + |w|³)`, uniformly
in `s`. The point `s` can be far from `0`, because the derivatives have compact support. -/
theorem exists_forall_abs_comp_rotation_sub_le {f : ℝ → ℝ} (hf : ContDiff ℝ 3 f)
    (hfc : HasCompactSupport f) : ∃ C, 0 ≤ C ∧ ∀ θ ∈ Icc (0 : ℝ) 1, ∀ s w : ℝ,
      |f (Real.cos θ * s + Real.sin θ * w) - f s - θ * (w * deriv f s) -
        θ ^ 2 / 2 * (w ^ 2 * deriv (deriv f) s - s * deriv f s)| ≤ C * θ ^ 3 * (1 + |w| ^ 3) := by
  have hf1 : ContDiff ℝ 2 (deriv f) := (contDiff_succ_iff_deriv (n := 2).1 hf).2.2
  have hf2 : ContDiff ℝ 1 (deriv (deriv f)) := (contDiff_succ_iff_deriv (n := 1).1 hf1).2.2
  have hf3 : Continuous (deriv (deriv (deriv f))) := hf2.continuous_deriv le_rfl
  have hd0 (x) : HasDerivAt f (deriv f x) x := (hf.differentiable (by simp) x).hasDerivAt
  have hd1 (x) : HasDerivAt (deriv f) (deriv (deriv f) x) x :=
    (hf1.differentiable (by simp) x).hasDerivAt
  have hd2 (x) : HasDerivAt (deriv (deriv f)) (deriv (deriv (deriv f)) x) x :=
    (hf2.differentiable (by simp) x).hasDerivAt
  obtain ⟨D₁, hD₁⟩ := hfc.deriv.exists_bound_of_continuous hf1.continuous
  obtain ⟨D₂, hD₂⟩ := hfc.deriv.deriv.exists_bound_of_continuous hf2.continuous
  obtain ⟨D₃, hD₃⟩ := hfc.deriv.deriv.deriv.exists_bound_of_continuous hf3
  have h1 := (norm_nonneg _).trans (hD₁ 0)
  have h2 := (norm_nonneg _).trans (hD₂ 0)
  have h3 := (norm_nonneg _).trans (hD₃ 0)
  obtain ⟨R₀, hR₀⟩ := hfc.isCompact.isBounded.subset_closedBall (0 : ℝ)
  obtain ⟨R, hR1, hR⟩ : ∃ R : ℝ, 1 ≤ R ∧ ∀ x, R < |x| → x ∉ tsupport f :=
    ⟨max 1 R₀, le_max_left _ _, fun x hx h => by
      have := hR₀ h
      rw [mem_closedBall_zero_iff, Real.norm_eq_abs] at this
      exact absurd hx (not_lt.2 (this.trans (le_max_right _ _)))⟩
  have hz1 (x : ℝ) (hx : R < |x|) : deriv f x = 0 :=
    image_eq_zero_of_notMem_tsupport fun h => hR x hx (tsupport_deriv_subset h)
  have hz2 (x : ℝ) (hx : R < |x|) : deriv (deriv f) x = 0 :=
    image_eq_zero_of_notMem_tsupport fun h => hR x hx (tsupport_deriv_subset
      (tsupport_deriv_subset h))
  have hz3 (x : ℝ) (hx : R < |x|) : deriv (deriv (deriv f)) x = 0 :=
    image_eq_zero_of_notMem_tsupport fun h => hR x hx (tsupport_deriv_subset
      (tsupport_deriv_subset (tsupport_deriv_subset h)))
  refine ⟨(D₃ + 3 * D₂ * R + D₁) * (32 * R ^ 3) / 6, by positivity, fun θ hθ s w => ?_⟩
  -- the point and the velocity on the path
  let u : ℝ → ℝ := fun t => Real.cos t * s + Real.sin t * w
  let v : ℝ → ℝ := fun t => -Real.sin t * s + Real.cos t * w
  have hu (t) : HasDerivAt u (v t) t :=
    ((Real.hasDerivAt_cos t).mul_const s).add ((Real.hasDerivAt_sin t).mul_const w)
  have hv (t) : HasDerivAt v (-u t) t := by
    refine (((Real.hasDerivAt_sin t).neg.mul_const s).add
      ((Real.hasDerivAt_cos t).mul_const w)).congr_deriv ?_
    simp only [u]; ring
  have e1 (t) : HasDerivAt (fun t => f (u t)) (deriv f (u t) * v t) t := (hd0 _).comp t (hu t)
  have e2 (t) : HasDerivAt (fun t => deriv f (u t) * v t)
      (deriv (deriv f) (u t) * v t ^ 2 - deriv f (u t) * u t) t :=
    (((hd1 _).comp t (hu t)).mul (hv t)).congr_deriv (by simp only [Function.comp_apply]; ring)
  have e3 (t) : HasDerivAt (fun t => deriv (deriv f) (u t) * v t ^ 2 - deriv f (u t) * u t)
      (deriv (deriv (deriv f)) (u t) * v t ^ 3 - 3 * deriv (deriv f) (u t) * u t * v t -
        deriv f (u t) * v t) t :=
    ((((hd2 _).comp t (hu t)).mul ((hv t).pow 2)).sub
      (((hd1 _).comp t (hu t)).mul (hu t))).congr_deriv (by
        simp only [Function.comp_apply, Pi.pow_apply]; push_cast; ring)
  -- the third derivative
  have hb (t) (ht : t ∈ Icc (0 : ℝ) 1) := norm_third_deriv_comp_rotation_le hD₁ hD₂ hD₃ hR1 hz1 hz2
    hz3 ht (s := s) (w := w) (u := u t) (v := v t) rfl rfl
  have hsub : uIcc 0 θ ⊆ Icc (0 : ℝ) 1 := by
    rw [uIcc_of_le hθ.1]; exact Icc_subset_Icc_right hθ.2
  have hT := norm_sub_sub_smul_sub_smul_le_of_norm_deriv_sub_le_mul_abs (x₀ := 0) (x := θ)
    (fun t _ => (e1 t).hasDerivWithinAt) (fun t _ => (e2 t).hasDerivWithinAt) (fun t ht => by
      simpa using norm_sub_le_of_norm_deriv_le_mul_abs_pow (n := 0) (x₀ := 0) (x := t)
        (fun r _ => (e3 r).hasDerivWithinAt) fun r hr => by
          simpa using hb r (hsub (uIcc_subset_uIcc_left ht hr)))
  simp only [u, v, Real.cos_zero, Real.sin_zero, one_mul, zero_mul, add_zero, neg_zero, zero_add,
    sub_zero, smul_eq_mul, Real.norm_eq_abs, abs_of_nonneg hθ.1] at hT
  refine (le_of_eq (congrArg _ ?_)).trans (hT.trans_eq ?_) <;> ring
