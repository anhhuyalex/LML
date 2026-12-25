/-
Copyright (c) 2025 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.Optimization.ConvexOpt.StationaryPoints
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Topology.MetricSpace.Sequences
import TauCeti.Analysis.Convex.Strong

/-!
# Smooth+convex convergence rates (Theorems 7.3 and 7.4)

This file proves convergence bounds for gradient descent and gradient flow when the
objective is both `β`-smooth **and** convex (Telgarsky 2021, §7.1.2).

The key innovation in the presentation is the use of an **arbitrary reference point** `z`
instead of a minimizer.  This is essential for applications (e.g., margin maximization)
where no minimizer exists.

## Strategy

Both proofs telescope a potential function.

**GD (Theorem 7.3):** The potential is `‖wᵢ - z‖²`.  Expanding the step and using
convexity + the descent lemma gives
  `‖w_{i+1} - z‖² ≤ ‖wᵢ - z‖² + 2/β · (f(z) - f(w_{i+1}))`.
Summing over `i < t` and using monotone decrease of `f(wᵢ)` yields the bound.

**GF (Theorem 7.4):** The potential is `½‖w(s) - z‖²`.  Differentiating and using convexity gives
  `d/ds (½‖w(s) - z‖²) ≤ f(z) - f(w(s))`.
Integrating over `[0, t]` and using monotone decrease of `f(w(s))` yields the bound.

## Main results

| Name | Statement |
|------|-----------|
| `ConvexOpt.gd_convex_potential_step` | Per-step potential decrease for GD |
| `ConvexOpt.gd_convex_convergence` | Theorem 7.3: `f(wₜ) - f(z) ≤ β/2t · ‖w₀ - z‖²` |
| `ConvexOpt.gf_convex_convergence` | Theorem 7.4: `f(w(t)) - f(z) ≤ ‖w(0) - z‖²/(2t)` |
| `ConvexOpt.ForwardGFTrajectory.antitoneOn_norm_sub` | Distance to a minimizer decreases |
| `ConvexOpt.ForwardGFTrajectory.exists_tendsto_of_convex` | Convergence to a minimizer |
| `ConvexOpt.ForwardGFTrajectory.exists_tendsto_of_convexOn` | The same, `f` convex on a set |

-/

@[expose] public section

open Real MeasureTheory Filter Set Topology

namespace ConvexOpt

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-! ### GD smooth+convex: potential step (auxiliary lemma) -/

/-- For one gradient descent step on a `β`-smooth convex function with `η = 1/β`,
the squared distance to any reference point `z` satisfies
  `‖w' - z‖² ≤ ‖w - z‖² + 2/β · (f(z) - f(w'))`. -/
lemma gd_convex_potential_step {f : E → ℝ} {β : ℝ} (hβ : 0 < β)
    (hf : BetaSmooth f β) (hcvx : IsConvex f)
    (w z : E) :
    let w' := w - β⁻¹ • gradient f w
    ‖w' - z‖ ^ 2 ≤ ‖w - z‖ ^ 2 + 2 / β * (f z - f w') := by
  intro w'
  -- Expand ‖w' - z‖² = ‖w - z - β⁻¹ • ∇f(w)‖²
  have hexp : ‖w' - z‖ ^ 2 = ‖w - z‖ ^ 2
      - 2 * β⁻¹ * inner ℝ (gradient f w) (w - z)
      + (β⁻¹)^2 * ‖gradient f w‖ ^ 2 := by
    dsimp [w']
    calc
      ‖(w - β⁻¹ • gradient f w) - z‖ ^ 2
          = ‖(w - z) - (β⁻¹ • gradient f w)‖ ^ 2 := by abel_nf
      _ = ‖w - z‖ ^ 2 - 2 * inner ℝ (w - z) (β⁻¹ • gradient f w) + ‖β⁻¹ • gradient f w‖ ^ 2 := by
        rw [norm_sub_sq_real]
      _ = ‖w - z‖ ^ 2 - 2 * inner ℝ (w - z) (β⁻¹ • gradient f w) +
            (β⁻¹)^2 * ‖gradient f w‖ ^ 2 := by
        have hnorm : ‖β⁻¹ • gradient f w‖ ^ 2 = (β⁻¹)^2 * ‖gradient f w‖ ^ 2 := by
          calc
            ‖β⁻¹ • gradient f w‖ ^ 2 = (‖β⁻¹‖ * ‖gradient f w‖) ^ 2 := by rw [norm_smul]
            _ = (|β⁻¹| * ‖gradient f w‖) ^ 2 := by rw [Real.norm_eq_abs]
            _ = (β⁻¹ * ‖gradient f w‖) ^ 2 := by rw [abs_of_pos (inv_pos.mpr hβ)]
            _ = (β⁻¹)^2 * ‖gradient f w‖ ^ 2 := by ring
        rw [hnorm]
      _ = ‖w - z‖ ^ 2 - 2 * (β⁻¹ * inner ℝ (w - z) (gradient f w)) +
            (β⁻¹)^2 * ‖gradient f w‖ ^ 2 := by
        simp [inner_smul_right]
      _ = ‖w - z‖ ^ 2 - 2 * β⁻¹ * inner ℝ (gradient f w) (w - z) +
            (β⁻¹)^2 * ‖gradient f w‖ ^ 2 := by
        rw [real_inner_comm (w - z) (gradient f w)]
        ring
  rw [hexp]
  -- By convexity: ⟪∇f(w), w - z⟫ ≥ f(w) - f(z), so -⟨∇f(w), w - z⟩ ≤ f(z) - f(w)
  have hcvx_ineq : inner ℝ (gradient f w) (w - z) ≥ f w - f z := by
    have h := hcvx w z
    -- h : f w + inner ℝ (gradient f w) (z - w) ≤ f z
    have hinner : inner ℝ (gradient f w) (z - w) = -inner ℝ (gradient f w) (w - z) := by
      rw [inner_sub_right (gradient f w) z w, inner_sub_right (gradient f w) w z]
      ring
    rw [hinner] at h
    linarith
  -- By descent: (β⁻¹)² ‖∇f(w)‖² ≤ 2β⁻¹(f(w) - f(w'))
  have hpos_inv : 0 < β⁻¹ := inv_pos.mpr hβ
  have hpos_two_inv : 0 ≤ 2 * β⁻¹ := by nlinarith
  have hdescent : (β⁻¹)^2 * ‖gradient f w‖ ^ 2 ≤ 2 * β⁻¹ * (f w - f w') := by
    have hstep := gd_descent_step hβ hf w
    -- hstep : f w' ≤ f w - (2 * β)⁻¹ * ‖gradient f w‖ ^ 2
    have hdiff : f w - f w' ≥ (2 * β)⁻¹ * ‖gradient f w‖ ^ 2 := by linarith
    have hcalc : 2 * β⁻¹ * ((2 * β)⁻¹ * ‖gradient f w‖ ^ 2) = (β⁻¹)^2 * ‖gradient f w‖ ^ 2 := by
      ring
    have hineq : 2 * β⁻¹ * (f w - f w') ≥ 2 * β⁻¹ * ((2 * β)⁻¹ * ‖gradient f w‖ ^ 2) := by
      nlinarith
    rw [hcalc] at hineq
    exact hineq
  rw [div_eq_mul_inv]
  have hneg : -2 * β⁻¹ * inner ℝ (gradient f w) (w - z) ≤ 2 * β⁻¹ * (f z - f w) := by
    have htemp : inner ℝ (gradient f w) (w - z) ≥ f w - f z := hcvx_ineq
    nlinarith
  have hsum : -2 * β⁻¹ * inner ℝ (gradient f w) (w - z) + (β⁻¹)^2 * ‖gradient f w‖ ^ 2 ≤
      2 * β⁻¹ * (f z - f w') := by
    nlinarith
  nlinarith

/-! ### GD smooth+convex convergence (Theorem 7.3) -/

/-- **Theorem 7.3** (Telgarsky 2021, Theorem 7.3).

On a `β`-smooth convex function with GD step size `η = 1/β`, for any reference point `z ∈ E`:
  `f(wₜ) - f(z) ≤ β/(2t) · (‖w₀ - z‖² - ‖wₜ - z‖²) ≤ β/(2t) · ‖w₀ - z‖²`.

Setting `z = argmin f` (when it exists) recovers the classical `O(β ‖w₀ - w*‖² / t)` rate. -/
theorem gd_convex_convergence {f : E → ℝ} {β : ℝ} (hβ : 0 < β)
    (hf : BetaSmooth f β) (hcvx : IsConvex f) (w₀ z : E) {t : ℕ} (ht : 0 < t) :
    f (gdIterate f (fun _ => β⁻¹) w₀ t) - f z ≤
    β / (2 * t) * (‖w₀ - z‖ ^ 2 - ‖gdIterate f (fun _ => β⁻¹) w₀ t - z‖ ^ 2) := by
  have ht' : (0 : ℝ) < t := Nat.cast_pos.2 ht
  set x := gdIterate f (fun _ => β⁻¹) w₀
  have hanti : Antitone fun i => f (x i) := antitone_nat_of_succ_le (gd_monotone hβ hf w₀)
  have hstep : ∀ i, 2 / β * (f (x (i + 1)) - f z) ≤ ‖x i - z‖ ^ 2 - ‖x (i + 1) - z‖ ^ 2 :=
    fun i => by
      have h : ‖x (i + 1) - z‖ ^ 2 ≤ ‖x i - z‖ ^ 2 + 2 / β * (f z - f (x (i + 1))) :=
        gd_convex_potential_step hβ hf hcvx (x i) z
      linarith
  have hsum : ∑ i ∈ Finset.range t, 2 / β * (f (x t) - f z) ≤ ‖x 0 - z‖ ^ 2 - ‖x t - z‖ ^ 2 := by
    rw [← Finset.sum_range_sub' (fun i => ‖x i - z‖ ^ 2)]
    refine Finset.sum_le_sum fun i hi => le_trans ?_ (hstep i)
    exact mul_le_mul_of_nonneg_left (sub_le_sub_right (hanti (Finset.mem_range.1 hi)) _)
      (by positivity)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
  calc f (x t) - f z = β / (2 * t) * (t * (2 / β * (f (x t) - f z))) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hsum (by positivity)

/-- The final iterate bound: `f(wₜ) - f(z) ≤ β‖w₀ - z‖² / (2t)`. -/
theorem gd_convex_convergence_simplified {f : E → ℝ} {β : ℝ} (hβ : 0 < β)
    (hf : BetaSmooth f β) (hcvx : IsConvex f) (w₀ z : E) {t : ℕ} (ht : 0 < t) :
    f (gdIterate f (fun _ => β⁻¹) w₀ t) - f z ≤ β * ‖w₀ - z‖ ^ 2 / (2 * t) := by
  have h := gd_convex_convergence hβ hf hcvx w₀ z ht
  have hsq := sq_nonneg ‖gdIterate f (fun _ => β⁻¹) w₀ t - z‖
  have ht_pos : 0 < (t : ℝ) := by exact_mod_cast ht
  have hβ_nonneg : 0 ≤ β := hβ.le
  have h_coeff_nonneg : 0 ≤ β / (2 * (t : ℝ)) := by positivity
  have h_sub : ‖w₀ - z‖ ^ 2 - ‖gdIterate f (fun _ => β⁻¹) w₀ t - z‖ ^ 2 ≤ ‖w₀ - z‖ ^ 2 := by
    nlinarith
  have h_mul : β / (2 * (t : ℝ)) * (‖w₀ - z‖ ^ 2 - ‖gdIterate f (fun _ => β⁻¹) w₀ t - z‖ ^ 2) ≤
      β / (2 * (t : ℝ)) * ‖w₀ - z‖ ^ 2 := by
    nlinarith
  have h_eq : β / (2 * (t : ℝ)) * ‖w₀ - z‖ ^ 2 = β * ‖w₀ - z‖ ^ 2 / (2 * (t : ℝ)) := by ring
  rw [h_eq] at h_mul
  have h_trans : f (gdIterate f (fun _ => β⁻¹) w₀ t) - f z ≤ β * ‖w₀ - z‖ ^ 2 / (2 * (t : ℝ)) := by
    linarith
  simpa using h_trans

/-! ### GF smooth+convex convergence (Theorem 7.4) -/

/-- **Theorem 7.4** (Telgarsky 2021, Theorem 7.4).

For a convex function `f` and gradient flow trajectory `w(t)`, for any reference point `z`:
  `t · f(w(t)) + ½‖w(t) - z‖² ≤ t · f(z) + ½‖w(0) - z‖²`.

In particular, `f(w(t)) - f(z) ≤ ‖w(0) - z‖² / (2t)`.

Differentiability is only asked along the trajectory, and convexity only as the gradient inequality
between the points of the trajectory and `z`, so `f` may be convex on a domain only.

The GF bound is sharper than GD by a factor of `β` (no smoothness constant needed),
which corresponds to the "arc length units" observation: GD with step `1/β` takes
`t/β` units of arc length, while GF takes `t`. -/
theorem gf_convex_convergence {f : E → ℝ} {w₀ : E} {w : ℝ → E}
    (hw : ForwardGFTrajectory f w₀ w) (z : E) {t : ℝ} (ht : 0 < t)
    (hf : ∀ s ∈ Set.Icc 0 t, DifferentiableAt ℝ f (w s))
    (hcvx : ∀ s ∈ Set.Ioo 0 t, f (w s) + inner ℝ (gradient f (w s)) (z - w s) ≤ f z) :
    t * f (w t) + (1 / 2) * ‖w t - z‖ ^ 2 ≤ t * f z + (1 / 2) * ‖w 0 - z‖ ^ 2 := by
  have hd : ∀ s ∈ interior (Set.Icc 0 t), HasDerivAt
      (fun s => s * f (w s) + (1 / 2) * ‖w s - z‖ ^ 2)
      (1 * f (w s) + s * -‖gradient f (w s)‖ ^ 2 +
        (1 / 2) * (2 * inner ℝ (w s - z) (-gradient f (w s)))) s := fun s hs => by
    rw [interior_Icc] at hs
    exact ((hasDerivAt_id s).fun_mul
      (hw.hasDerivAt_comp hs.1 (hf _ (Set.Ioo_subset_Icc_self hs)))).add
      ((HasDerivAt.norm_sq ((hw.ode s hs.1).sub_const z)).const_mul _)
  have h := (convex_Icc 0 t).image_sub_le_mul_sub_of_deriv_le
    (f := fun s => s * f (w s) + (1 / 2) * ‖w s - z‖ ^ 2)
    ((continuousOn_id.mul (hw.continuousOn_comp hf)).add (continuousOn_const.mul
      (((hw.continuousOn.mono Set.Icc_subset_Ici_self).sub continuousOn_const).norm.pow 2)))
    (fun s hs => (hd s hs).differentiableAt.differentiableWithinAt) (C := f z)
    (fun s hs => by
      rw [(hd s hs).deriv, inner_neg_right, real_inner_comm]
      have hs0 : 0 ≤ s * ‖gradient f (w s)‖ ^ 2 :=
        mul_nonneg (interior_subset hs).1 (sq_nonneg _)
      have hc := hcvx s (by rwa [interior_Icc] at hs)
      rw [← neg_sub, inner_neg_right] at hc
      linarith)
    0 ⟨le_rfl, ht.le⟩ t ⟨ht.le, le_rfl⟩ ht.le
  linarith

/-- Simplified form: `f(w(t)) - f(z) ≤ ‖w(0) - z‖² / (2t)`. -/
theorem gf_convex_convergence_simplified {f : E → ℝ} {w₀ : E} {w : ℝ → E}
    (hw : ForwardGFTrajectory f w₀ w) (z : E) {t : ℝ} (ht : 0 < t)
    (hf : ∀ s ∈ Set.Icc 0 t, DifferentiableAt ℝ f (w s))
    (hcvx : ∀ s ∈ Set.Ioo 0 t, f (w s) + inner ℝ (gradient f (w s)) (z - w s) ≤ f z) :
    f (w t) - f z ≤ ‖w 0 - z‖ ^ 2 / (2 * t) := by
  have h := gf_convex_convergence hw z ht hf hcvx
  rw [le_div_iff₀ (by positivity)]
  nlinarith [sq_nonneg ‖w t - z‖]

/-- Gradient flow does not move away from a point `z` which lies below the trajectory and satisfies
the gradient inequality against it. -/
theorem ForwardGFTrajectory.antitoneOn_norm_sub {f : E → ℝ} {w₀ : E} {w : ℝ → E}
    (hw : ForwardGFTrajectory f w₀ w) {z : E} (hmin : ∀ s, 0 < s → f z ≤ f (w s))
    (hcvx : ∀ s, 0 < s → f (w s) + inner ℝ (gradient f (w s)) (z - w s) ≤ f z) :
    AntitoneOn (fun s => ‖w s - z‖) (Set.Ici 0) := by
  have hsq : AntitoneOn (fun s => ‖w s - z‖ ^ 2) (Set.Ici 0) := by
    have hd : ∀ s ∈ interior (Set.Ici (0 : ℝ)), HasDerivAt (fun s => ‖w s - z‖ ^ 2)
        (2 * inner ℝ (w s - z) (-gradient f (w s))) s := fun s hs => by
      rw [interior_Ici] at hs
      exact HasDerivAt.norm_sq ((hw.ode s hs).sub_const z)
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0)
      ((hw.continuousOn.sub continuousOn_const).norm.pow 2)
      (fun s hs => (hd s hs).differentiableAt.differentiableWithinAt) fun s hs => ?_
    rw [(hd s hs).deriv, inner_neg_right, real_inner_comm]
    rw [interior_Ici] at hs
    have hc := hcvx s hs
    rw [← neg_sub, inner_neg_right] at hc
    linarith [hmin s hs]
  exact fun a ha b hb hab =>
    (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (hsq ha hb hab)

/-- **Convex gradient flow converges to a minimizer** in a proper space. Let `K` be a closed set
containing the trajectory on which `f` is differentiable and satisfies the gradient inequality, and
suppose that `f` attains its minimum over `K` at `z`. Then the trajectory converges to a point of
`K` where `f` takes the same value. The minimizer need not be unique. (The continuous-time
analogue of `TauCeti.tendsto_gradientDescent_of_convex`, after Bruck, 1975.) -/
theorem ForwardGFTrajectory.exists_tendsto_of_convex [ProperSpace E] {f : E → ℝ} {w₀ : E}
    {w : ℝ → E} (hw : ForwardGFTrajectory f w₀ w) {K : Set E} (hK : IsClosed K)
    (hwK : ∀ s, 0 ≤ s → w s ∈ K) (hf : ∀ x ∈ K, DifferentiableAt ℝ f x)
    (hcvx : ∀ x ∈ K, ∀ y ∈ K, f x + inner ℝ (gradient f x) (y - x) ≤ f y)
    {z : E} (hz : z ∈ K) (hmin : ∀ x ∈ K, f z ≤ f x) :
    ∃ z' ∈ K, f z' = f z ∧ Tendsto w atTop (𝓝 z') := by
  have hmono : ∀ m ∈ K, f m = f z → AntitoneOn (fun s => ‖w s - m‖) (Set.Ici 0) :=
    fun m hm hfm => hw.antitoneOn_norm_sub (fun s hs => hfm ▸ hmin _ (hwK s hs.le))
      fun s hs => hcvx _ (hwK s hs.le) m hm
  have hbdd : ∀ n : ℕ, w n ∈ Metric.closedBall z ‖w 0 - z‖ := fun n => by
    rw [mem_closedBall_iff_norm]
    exact hmono z hz rfl Set.self_mem_Ici n.cast_nonneg n.cast_nonneg
  obtain ⟨z', -, φ, hφ, hlim⟩ := tendsto_subseq_of_bounded Metric.isBounded_closedBall hbdd
  have hφ' : Tendsto (fun n => (φ n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop
  have hz' : z' ∈ K :=
    hK.mem_of_tendsto hlim (Eventually.of_forall fun n => hwK _ (Nat.cast_nonneg _))
  have hval : Tendsto (fun t => f (w t)) atTop (𝓝 (f z)) := by
    have hup : Tendsto (fun t => f z + ‖w 0 - z‖ ^ 2 / (2 * t)) atTop (𝓝 (f z)) := by
      simpa using tendsto_const_nhds.add
        (tendsto_const_nhds.div_atTop (tendsto_id.const_mul_atTop (zero_lt_two' ℝ)))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
    · filter_upwards [eventually_ge_atTop 0] with t ht using hmin _ (hwK t ht)
    · filter_upwards [eventually_gt_atTop 0] with t ht
      have := gf_convex_convergence_simplified hw z ht (fun s hs => hf _ (hwK s hs.1))
        fun s hs => hcvx _ (hwK s hs.1.le) z hz
      linarith
  have hfz' : f z' = f z :=
    tendsto_nhds_unique ((hf z' hz').continuousAt.tendsto.comp hlim) (hval.comp hφ')
  refine ⟨z', hz', hfz', tendsto_iff_norm_sub_tendsto_zero.2 ?_⟩
  refine Metric.tendsto_atTop.2 fun ε hε => ?_
  obtain ⟨n, hn⟩ :=
    (Metric.tendsto_atTop.1 (tendsto_iff_norm_sub_tendsto_zero.1 hlim)) ε hε
  refine ⟨φ n, fun t ht => ?_⟩
  have h0 : (0 : ℝ) ≤ φ n := Nat.cast_nonneg _
  have hle := hmono z' hz' hfz' h0 (h0.trans ht) ht
  have hn' := hn n le_rfl
  simp only [dist_zero_right, norm_norm, Function.comp_apply] at hn' ⊢
  exact hle.trans_lt hn'

/-- Convex gradient flow converges to a minimizer: the version for a function which is convex on a
set `S` containing the closed set `K` in which the trajectory stays. -/
theorem ForwardGFTrajectory.exists_tendsto_of_convexOn [ProperSpace E] {f : E → ℝ} {w₀ : E}
    {w : ℝ → E} (hw : ForwardGFTrajectory f w₀ w) {S K : Set E} (hS : ConvexOn ℝ S f)
    (hKS : K ⊆ S) (hK : IsClosed K) (hwK : ∀ s, 0 ≤ s → w s ∈ K)
    (hf : ∀ x ∈ K, DifferentiableAt ℝ f x) {z : E} (hz : z ∈ K) (hmin : ∀ x ∈ K, f z ≤ f x) :
    ∃ z' ∈ K, f z' = f z ∧ Tendsto w atTop (𝓝 z') := by
  refine hw.exists_tendsto_of_convex hK hwK hf (fun x hx y hy => ?_) hz hmin
  have := hS.add_le_of_hasFDerivWithinAt (hKS hx) (hKS hy)
    (hf x hx).hasGradientAt.hasFDerivAt.hasFDerivWithinAt
  simpa using this

end ConvexOpt

end
