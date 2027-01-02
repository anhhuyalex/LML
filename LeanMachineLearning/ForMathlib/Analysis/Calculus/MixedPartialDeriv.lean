/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.UniformLimitsDeriv

/-!
# Exchanging the two partial derivatives on the plane

For a function `V` which is `C²` near a point of `ℝ × ℝ`, the derivative in the first variable of
the partial derivative in the second variable is the derivative in the second variable of the
partial derivative in the first. This is the form in which an equation `∂ₜ V = g` is differentiated
in the space variable.

## Main results

* `ContDiffAt.hasDerivAt_fderiv_apply_snd`: if `∂ₜ V (t, y) = g y` for `y` near `x`, then
  `∂ₜ ∂ₓ V (t, x) = g' x`.
* `hasDerivAt_of_continuousAt_mixed`: the same if `V` has the two first derivatives and `∂ₓ ∂ₜ V` is
  continuous at one point. No other second derivative has to exist.
-/

public section

open Filter
open scoped Topology

/-- **Differentiating `∂ₜ V = g` in the space variable**: if `V` is `C²` at `(t, x)` and the
derivative in the first variable at `t` equals `g y` for `y` near `x`, then the derivative in the
first variable of the partial derivative in the second variable is the derivative of `g`. -/
theorem ContDiffAt.hasDerivAt_fderiv_apply_snd {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {V : ℝ × ℝ → F} {g : ℝ → F} {g' : F} {t x : ℝ} (hV : ContDiffAt ℝ 2 V (t, x))
    (hg : ∀ᶠ y in 𝓝 x, HasDerivAt (fun r => V (r, y)) (g y) t) (hg' : HasDerivAt g g' x) :
    HasDerivAt (fun r => fderiv ℝ V (r, x) (0, 1)) g' t := by
  have hl (r y : ℝ) : HasDerivAt (fun z : ℝ => (r, z)) ((0, 1) : ℝ × ℝ) y := by
    simpa using ((hasFDerivAt_const r y).prodMk (hasFDerivAt_id y)).hasDerivAt
  have hr (r y : ℝ) : HasDerivAt (fun z : ℝ => (z, y)) ((1, 0) : ℝ × ℝ) r := by
    simpa using ((hasFDerivAt_id r).prodMk (hasFDerivAt_const y r)).hasDerivAt
  have hd : DifferentiableAt ℝ (fderiv ℝ V) (t, x) :=
    (hV.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have h1 : HasDerivAt (fun r => fderiv ℝ V (r, x) (0, 1))
      (fderiv ℝ (fderiv ℝ V) (t, x) (1, 0) (0, 1)) t := by
    have h := hd.hasFDerivAt.comp_hasDerivAt t (hr t x)
    refine (h.clm_apply
      (hasDerivAt_const t ((0, 1) : ℝ × ℝ))).congr_deriv ?_
    rw [map_zero, add_zero]
  have h2 : HasDerivAt (fun y => fderiv ℝ V (t, y) (1, 0))
      (fderiv ℝ (fderiv ℝ V) (t, x) (0, 1) (1, 0)) x := by
    have h := hd.hasFDerivAt.comp_hasDerivAt x (hl t x)
    refine (h.clm_apply
      (hasDerivAt_const x ((1, 0) : ℝ × ℝ))).congr_deriv ?_
    rw [map_zero, add_zero]
  have h3 : g =ᶠ[𝓝 x] fun y => fderiv ℝ V (t, y) (1, 0) := by
    have h4 : ∀ᶠ p in 𝓝 (t, x), DifferentiableAt ℝ V p :=
      (hV.eventually (by simp)).mono fun p hp => hp.differentiableAt two_ne_zero
    filter_upwards [(Continuous.prodMk_right t).tendsto x |>.eventually h4, hg] with y hy hgy
    exact hgy.unique (hy.hasFDerivAt.comp_hasDerivAt t (hr t y))
  have hsym := hV.isSymmSndFDerivAt (by simp) (1, 0) (0, 1)
  exact h1.congr_deriv (hsym.trans ((h2.congr_of_eventuallyEq h3).unique hg'))

/-- A difference quotient is as close to `c` as the derivative is on the segment. -/
private theorem norm_inv_smul_sub_sub_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {G G' : ℝ → F} {c : F} {x h C : ℝ} (h0 : h ≠ 0)
    (hG : ∀ z ∈ segment ℝ x (x + h), HasDerivAt G (G' z) z)
    (hC : ∀ z ∈ segment ℝ x (x + h), ‖G' z - c‖ ≤ C) :
    ‖h⁻¹ • (G (x + h) - G x) - c‖ ≤ C := by
  have h1 := (convex_segment x (x + h)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun z => G z - z • c) (f' := fun z => G' z - c) (C := C)
    (fun z hz => (((hG z hz).fun_sub ((hasDerivAt_id z).smul_const c)).congr_deriv
      (by rw [one_smul])).hasDerivWithinAt) hC (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _)
  have e : h⁻¹ • (G (x + h) - G x) - c = h⁻¹ • (G (x + h) - (x + h) • c - (G x - x • c)) := by
    refine smul_right_injective F h0 ?_
    simp only [smul_sub, smul_inv_smul₀ h0, add_smul]
    abel
  rw [e, norm_smul, norm_inv]
  exact (inv_mul_le_iff₀ (norm_pos_iff.2 h0)).2 (by simpa [mul_comm] using h1)

/-- **Exchanging the derivatives when only one mixed derivative is continuous.** Near `(t, x)` let
`H = ∂ₜ V` and `H' = ∂ₓ H` exist, and let `W r = ∂ₓ V (r, x)` for `r` near `t`. If `H'` is
continuous at `(t, x)`, then `∂ₜ W = H'` at `t`. -/
theorem hasDerivAt_of_continuousAt_mixed {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {V H H' : ℝ → ℝ → F} {W : ℝ → F} {t x : ℝ}
    (hV : ∀ᶠ p : ℝ × ℝ in 𝓝 (t, x), HasDerivAt (fun r => V r p.2) (H p.1 p.2) p.1)
    (hH : ∀ᶠ p : ℝ × ℝ in 𝓝 (t, x), HasDerivAt (H p.1) (H' p.1 p.2) p.2)
    (hW : ∀ᶠ r in 𝓝 t, HasDerivAt (V r) (W r) x)
    (hc : ContinuousAt (fun p : ℝ × ℝ => H' p.1 p.2) (t, x)) : HasDerivAt W (H' t x) t := by
  have h0 : Tendsto (fun p : ℝ × ℝ => (p.2, x + p.1)) (𝓝[≠] (0 : ℝ) ×ˢ 𝓝 t) (𝓝 (t, x)) := by
    have h : Tendsto (fun p : ℝ × ℝ => (p.2, x + p.1)) (𝓝 (0 : ℝ) ×ˢ 𝓝 t) (𝓝 (t, x)) := by
      rw [← nhds_prod_eq]
      have h1 : Continuous fun p : ℝ × ℝ => (p.2, x + p.1) := by fun_prop
      simpa using h1.tendsto (0, t)
    exact h.mono_left (prod_mono nhdsWithin_le_nhds le_rfl)
  have h1 : Tendsto (fun p : ℝ × ℝ => (p.2, x)) (𝓝[≠] (0 : ℝ) ×ˢ 𝓝 t) (𝓝 (t, x)) :=
    tendsto_snd.prodMk_nhds tendsto_const_nhds
  -- the difference quotients in `x` converge locally uniformly with their derivatives in `t`
  refine hasDerivAt_of_tendstoUniformlyOnFilter (l := 𝓝[≠] (0 : ℝ))
    (f := fun h r => h⁻¹ • (V r (x + h) - V r x)) (f' := fun h r => h⁻¹ • (H r (x + h) - H r x))
    (g' := fun r => H' r x) ?_ ?_ ?_
  · refine Metric.tendstoUniformlyOnFilter_iff.2 fun ε hε => ?_
    obtain ⟨d, hd, hb⟩ := Metric.eventually_nhds_iff_ball.1
      (hH.and (hc.eventually (Metric.ball_mem_nhds _ (half_pos hε))))
    filter_upwards [h0.eventually (Metric.ball_mem_nhds _ hd),
      h1.eventually (Metric.ball_mem_nhds _ hd),
      tendsto_fst.eventually (self_mem_nhdsWithin (a := (0 : ℝ)) (s := {0}ᶜ))] with p h2 h3 h4
    have h5 (z) (hz : z ∈ segment ℝ x (x + p.1)) : (p.2, z) ∈ Metric.ball (t, x) d := by
      have h6 := (convex_ball (t, x) d).segment_subset h3 h2
      obtain ⟨a, b, ha, hb, hab, rfl⟩ := hz
      refine h6 ⟨a, b, ha, hb, hab, ?_⟩
      simp [← add_mul, hab]
    have h7 := norm_inv_smul_sub_sub_le (G := H p.2) h4 (fun z hz => (hb _ (h5 z hz)).1)
      fun z hz => (dist_eq_norm (H' p.2 z) (H' t x) ▸ (hb _ (h5 z hz)).2.le)
    have h8 : dist (H' p.2 x) (H' t x) < ε / 2 := (hb _ h3).2
    calc dist (H' p.2 x) (p.1⁻¹ • (H p.2 (x + p.1) - H p.2 x))
        ≤ dist (H' p.2 x) (H' t x) + dist (H' t x) (p.1⁻¹ • (H p.2 (x + p.1) - H p.2 x)) :=
          dist_triangle _ _ _
      _ < ε / 2 + ε / 2 := by
          refine add_lt_add_of_lt_of_le h8 ?_
          rwa [dist_comm, dist_eq_norm]
      _ = ε := add_halves ε
  · filter_upwards [h0.eventually hV, h1.eventually hV] with p h2 h3
    exact (h2.sub h3).const_smul _
  · exact hW.mono fun r hr => hr.tendsto_slope_zero
