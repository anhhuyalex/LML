/-
Copyright (c) 2025 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.Optimization.ConvexOpt.ConvexConvergence
public import Mathlib.Analysis.Convex.Strong.Basic
public import Mathlib.Analysis.ODE.Gronwall
import LeanMachineLearning.Optimization.NTK.Foundations.ODE
import TauCeti.Analysis.Convex.Function.Minimizer

/-!
# Strongly convex convergence rates (Theorems 7.5–7.7)

This file proves exponential convergence rates for gradient descent and gradient flow
on `mu`-strongly convex functions (Telgarsky 2021, §7.2).

Strong convexity improves the convergence rate from `O(1/t)` to exponential `exp(-Ω(t))`.
The key inequalities are:
- For GD: each step contracts the distance to `w*` by factor `(1 - mu/β)`.
- For GF: Gronwall's inequality from the strong convexity ODE `d/dt ½‖w(t)-w*‖² ≤ -mu‖w(t)-w*‖²`.

## Main results

| Name | Statement |
|------|-----------|
| `ConvexOpt.sc_gradient_inner` | Strong convexity implies `⟪∇f(w) - ∇f(v), w - v⟫ ≥ mu‖w - v‖²` |
| `ConvexOpt.IsStronglyConvex.existsUnique_forall_le` | existence and uniqueness of the minimizer |
| `ConvexOpt.gd_strongly_convex_convergence` | Theorem 7.5: linear rate `(1 - mu/β)ᵗ` for GD |
| `ConvexOpt.gf_strongly_convex_convergence` | Theorem 7.6: exponential rate `exp(-2mut)` for GF |
| `ConvexOpt.gf_strongly_convex_exists_minimizer` | Theorem 7.6: the minimizer exists, both rates |
| `ConvexOpt.gd_strongly_convex_ref` | Theorem 7.7: combined bound with reference point `z` |

-/

@[expose] public section

open Real MeasureTheory Filter Set

namespace ConvexOpt

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-! ### Basic properties of strong convexity -/

/-- Strong convexity implies a lower bound on gradient inner products ("co-coercivity" direction):
  `⟪∇f(w) - ∇f(v), w - v⟫ ≥ mu‖w - v‖²`.

This follows from the first-order strong convexity inequality applied symmetrically to
`(w, v)` and `(v, w)`. -/
lemma sc_gradient_inner {f : E → ℝ} {mu : ℝ}
    (hf : IsStronglyConvex f mu) (w v : E) :
    inner ℝ (gradient f w - gradient f v) (w - v) ≥ mu * ‖w - v‖ ^ 2 := by
  rw [inner_sub_left]
  have h1 := hf w v
  have h2 := hf v w
  have hsum := add_le_add h1 h2
  have hnorm_sq_eq : ‖v - w‖ ^ 2 = ‖w - v‖ ^ 2 := by rw [norm_sub_rev]
  rw [hnorm_sq_eq] at hsum
  have hinner_swap : inner ℝ (gradient f w) (v - w) = - inner ℝ (gradient f w) (w - v) := by
    calc
      inner ℝ (gradient f w) (v - w) = inner ℝ (gradient f w) (-(w - v)) := by simp
      _ = - inner ℝ (gradient f w) (w - v) := by simp
  rw [hinner_swap] at hsum
  linarith

/-- The first-order notion of strong convexity implies Mathlib's `StrongConvexOn`. -/
theorem IsStronglyConvex.strongConvexOn {f : E → ℝ} {mu : ℝ} (hsc : IsStronglyConvex f mu) :
    StrongConvexOn Set.univ mu f := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  obtain rfl : a = 1 - b := by linarith
  have h1 := mul_le_mul_of_nonneg_left (hsc ((1 - b) • x + b • y) x) ha
  have h2 := mul_le_mul_of_nonneg_left (hsc ((1 - b) • x + b • y) y) hb
  have e1 : x - ((1 - b) • x + b • y) = b • (x - y) := by module
  have e2 : y - ((1 - b) • x + b • y) = (b - 1) • (x - y) := by module
  have hnorm (c : ℝ) : ‖c • (x - y)‖ ^ 2 = c ^ 2 * ‖x - y‖ ^ 2 := by
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  rw [e1, real_inner_smul_right, hnorm] at h1
  rw [e2, real_inner_smul_right, hnorm] at h2
  simp only [smul_eq_mul]
  linear_combination h1 + h2

/-- A strongly convex function is lower semicontinuous, because it is the supremum of its
supporting parabolas. The function need not be differentiable. -/
theorem IsStronglyConvex.lowerSemicontinuous {f : E → ℝ} {mu : ℝ} (hsc : IsStronglyConvex f mu) :
    LowerSemicontinuous f := by
  intro w y hy
  have h : ContinuousAt
      (fun v => f w + inner ℝ (gradient f w) (v - w) + mu / 2 * ‖v - w‖ ^ 2) w := by fun_prop
  filter_upwards [h.eventually_const_lt (by simpa using hy)] with v hv
  exact hv.trans_le (hsc w v)

/-- **Existence and uniqueness of the minimizer.** On a Hilbert space a strongly convex function
has exactly one minimizer. -/
theorem IsStronglyConvex.existsUnique_forall_le {f : E → ℝ} {mu : ℝ} (hmu : 0 < mu)
    (hsc : IsStronglyConvex f mu) : ∃! z, ∀ v, f z ≤ f v := by
  simpa [isMinOn_iff] using hsc.strongConvexOn.existsUnique_isMinOn hmu isComplete_univ
    Set.univ_nonempty (hsc.lowerSemicontinuous.lowerSemicontinuousOn _)

/-! ### GD strongly convex rate (Theorem 7.5) -/

/-- **Theorem 7.5** (Telgarsky 2021, Theorem 7.5).

For `β`-smooth `mu`-strongly convex `f` with minimizer `w*`, GD with `η = 1/β` satisfies:
  `‖w_{i+1} - w*‖² ≤ (1 - mu/β) · ‖wᵢ - w*‖²`.

This gives the geometric rate `‖wₜ - w*‖² ≤ (1 - mu/β)ᵗ · ‖w₀ - w*‖²`. -/
theorem gd_strongly_convex_step {f : E → ℝ} {β mu : ℝ} (hβ : 0 < β) (hmu : 0 ≤ mu)
    (hf : BetaSmooth f β) (hsc : IsStronglyConvex f mu)
    {wstar : E} (hwstar : gradient f wstar = 0)
    (w : E) :
    let w' := w - β⁻¹ • gradient f w
    ‖w' - wstar‖ ^ 2 ≤ (1 - mu / β) * ‖w - wstar‖ ^ 2 := by
  intro w'
  -- Expand ‖w' - w*‖² = ‖(w - w*) - β⁻¹ ∇f(w)‖²
  have hexp : ‖w' - wstar‖ ^ 2 = ‖w - wstar‖ ^ 2
      - 2 * β⁻¹ * inner ℝ (gradient f w) (w - wstar)
      + (β⁻¹)^2 * ‖gradient f w‖ ^ 2 := by
    dsimp [w']
    calc
      ‖(w - β⁻¹ • gradient f w) - wstar‖ ^ 2
          = ‖(w - wstar) - (β⁻¹ • gradient f w)‖ ^ 2 := by abel_nf
      _ = ‖w - wstar‖ ^ 2 - 2 * inner ℝ (w - wstar) (β⁻¹ • gradient f w) +
            ‖β⁻¹ • gradient f w‖ ^ 2 := by
        rw [norm_sub_sq_real]
      _ = ‖w - wstar‖ ^ 2 - 2 * inner ℝ (w - wstar) (β⁻¹ • gradient f w) +
            (β⁻¹)^2 * ‖gradient f w‖ ^ 2 := by
        have hnorm : ‖β⁻¹ • gradient f w‖ ^ 2 = (β⁻¹)^2 * ‖gradient f w‖ ^ 2 := by
          calc
            ‖β⁻¹ • gradient f w‖ ^ 2 = (‖β⁻¹‖ * ‖gradient f w‖) ^ 2 := by rw [norm_smul]
            _ = (|β⁻¹| * ‖gradient f w‖) ^ 2 := by rw [Real.norm_eq_abs]
            _ = (β⁻¹ * ‖gradient f w‖) ^ 2 := by rw [abs_of_pos (inv_pos.mpr hβ)]
            _ = (β⁻¹)^2 * ‖gradient f w‖ ^ 2 := by ring
        rw [hnorm]
      _ = ‖w - wstar‖ ^ 2 - 2 * (β⁻¹ * inner ℝ (w - wstar) (gradient f w)) +
            (β⁻¹)^2 * ‖gradient f w‖ ^ 2 := by
        simp [inner_smul_right]
      _ = ‖w - wstar‖ ^ 2 - 2 * β⁻¹ * inner ℝ (gradient f w) (w - wstar) +
            (β⁻¹)^2 * ‖gradient f w‖ ^ 2 := by
        rw [real_inner_comm (w - wstar) (gradient f w)]
        ring
  rw [hexp]
  -- Strong convexity: ⟪∇f(w) - ∇f(w*), w - w*⟫ ≥ mu‖w - w*‖², and ∇f(w*) = 0
  have hsc_ineq : inner ℝ (gradient f w) (w - wstar) ≥
      f w - f wstar + mu / 2 * ‖w - wstar‖ ^ 2 := by
    have h := hsc w wstar
    have hinner_swap' :
        inner ℝ (gradient f w) (wstar - w) = - inner ℝ (gradient f w) (w - wstar) := by
      calc
        inner ℝ (gradient f w) (wstar - w) = inner ℝ (gradient f w) (-(w - wstar)) := by simp
        _ = - inner ℝ (gradient f w) (w - wstar) := by simp
    have hnorm_sq_eq' : ‖wstar - w‖ ^ 2 = ‖w - wstar‖ ^ 2 := by rw [norm_sub_rev]
    rw [hinner_swap', hnorm_sq_eq'] at h
    linarith
  -- Smoothness + descent: (β⁻¹)^2 ‖∇f(w)‖² ≤ 2β⁻¹(f(w) - f(w'))
  have hdescent : (β⁻¹)^2 * ‖gradient f w‖ ^ 2 ≤ 2 * β⁻¹ * (f w - f w') := by
    have hgstep := gd_descent_step hβ hf w
    -- hgstep: f w' ≤ f w - (2*β)⁻¹ * ‖gradient f w‖²
    have htemp : (2 * β)⁻¹ * ‖gradient f w‖ ^ 2 ≤ f w - f w' := by linarith
    have hpos : 0 ≤ 2 * β⁻¹ := mul_nonneg (by norm_num) (inv_nonneg.mpr hβ.le)
    have hcalc : (β⁻¹)^2 * ‖gradient f w‖ ^ 2 = 2 * β⁻¹ * ((2 * β)⁻¹ * ‖gradient f w‖ ^ 2) := by
      field_simp [hβ.ne.symm]
    rw [hcalc]
    exact mul_le_mul_of_nonneg_left htemp hpos
  -- f(w') ≥ f(w*)
  have hfmin : f wstar ≤ f w' := by
    have h := hsc wstar w'
    -- h: f wstar + inner ℝ (gradient f wstar) (w' - wstar) + mu/2 * ‖w' - wstar‖² ≤ f w'
    rw [hwstar] at h
    -- gradient f wstar becomes 0
    have hzero_inner : inner ℝ (0 : E) (w' - wstar) = 0 := by simp
    rw [hzero_inner, add_zero] at h
    -- h: f wstar + mu/2 * ‖w' - wstar‖² ≤ f w'
    have hsq_nonneg : 0 ≤ mu / 2 * ‖w' - wstar‖ ^ 2 := by
      have : 0 ≤ mu / 2 := div_nonneg hmu (by norm_num)
      have : 0 ≤ ‖w' - wstar‖ ^ 2 := sq_nonneg _
      exact mul_nonneg ‹_› ‹_›
    linarith
  have hβ_pos : (0 : ℝ) < β := hβ
  have hc_nonpos : -2 * β⁻¹ ≤ 0 := by
    have hpos' : 0 ≤ 2 * β⁻¹ := mul_nonneg (by norm_num) (inv_nonneg.mpr hβ.le)
    linarith
  have hneg_ineq : -2 * β⁻¹ * inner ℝ (gradient f w) (w - wstar) ≤
      -2 * β⁻¹ * (f w - f wstar + mu / 2 * ‖w - wstar‖ ^ 2) :=
    mul_le_mul_of_nonpos_left hsc_ineq hc_nonpos
  have hneg : -2 * β⁻¹ * inner ℝ (gradient f w) (w - wstar) ≤
      -2 * β⁻¹ * (f w - f wstar) - mu * β⁻¹ * ‖w - wstar‖ ^ 2 := by
    linarith
  have hsum : -2 * β⁻¹ * inner ℝ (gradient f w) (w - wstar) + (β⁻¹)^2 * ‖gradient f w‖ ^ 2 ≤
      - mu * β⁻¹ * ‖w - wstar‖ ^ 2 - 2 * β⁻¹ * (f w' - f wstar) := by
    linarith
  -- Now we need to show: S + (-2*β⁻¹*I + (β⁻¹)²*G) ≤ (1 - mu/β)*S
  -- where S = ‖w - wstar‖², I = inner, G = ‖gradient f w‖²
  -- From hsum: -2*β⁻¹*I + (β⁻¹)²*G ≤ -mu*β⁻¹*S - 2*β⁻¹*(f w' - f wstar)
  -- So LHS ≤ S - mu*β⁻¹*S - 2*β⁻¹*(f w' - f wstar) = (1 - mu/β)*S - 2*β⁻¹*(f w' - f wstar)
  -- Since hfmin: f wstar ≤ f w', we have f w' - f wstar ≥ 0, so -2*β⁻¹*(f w' - f wstar) ≤ 0
  -- Hence LHS ≤ (1 - mu/β)*S
  have hfinal : ‖w - wstar‖ ^ 2 - 2 * β⁻¹ * inner ℝ (gradient f w) (w - wstar) +
      (β⁻¹)^2 * ‖gradient f w‖ ^ 2 ≤ (1 - mu / β) * ‖w - wstar‖ ^ 2 := by
    have htemp := add_le_add_right hsum (‖w - wstar‖ ^ 2)
    -- htemp: S + (-2*β⁻¹*I + (β⁻¹)²*G) ≤ S + (-mu*β⁻¹*S - 2*β⁻¹*(f w' - f wstar))
    -- = (1 - mu/β)*S - 2*β⁻¹*(f w' - f wstar)
    have h_nonneg_diff : 0 ≤ f w' - f wstar := by linarith [hfmin]
    have h_nonpos_last : -2 * β⁻¹ * (f w' - f wstar) ≤ 0 := by
      have h_nonneg_c : 0 ≤ 2 * β⁻¹ := mul_nonneg (by norm_num) (inv_nonneg.mpr hβ.le)
      nlinarith
    have h_target : (1 - mu / β) * ‖w - wstar‖ ^ 2 - 2 * β⁻¹ * (f w' - f wstar) ≤
        (1 - mu / β) * ‖w - wstar‖ ^ 2 := by linarith
    -- Show htemp gives the desired bound
    calc
      ‖w - wstar‖ ^ 2 - 2 * β⁻¹ * inner ℝ (gradient f w) (w - wstar) +
          (β⁻¹)^2 * ‖gradient f w‖ ^ 2
          = ‖w - wstar‖ ^ 2 + (-2 * β⁻¹ * inner ℝ (gradient f w) (w - wstar) +
              (β⁻¹)^2 * ‖gradient f w‖ ^ 2) := by ring
      _ ≤ ‖w - wstar‖ ^ 2 + (- mu * β⁻¹ * ‖w - wstar‖ ^ 2 - 2 * β⁻¹ * (f w' - f wstar)) := by
        gcongr
      _ = (1 - mu / β) * ‖w - wstar‖ ^ 2 - 2 * β⁻¹ * (f w' - f wstar) := by ring
      _ ≤ (1 - mu / β) * ‖w - wstar‖ ^ 2 := h_target
  exact hfinal

/-- Geometric rate for GD under strong convexity.

No hypothesis `mu ≤ β` is needed: if `1 - mu / β < 0`, the one-step bound
`gd_strongly_convex_step` forces every point to equal `wstar`, and both sides vanish. -/
theorem gd_strongly_convex_convergence {f : E → ℝ} {β mu : ℝ} (hβ : 0 < β) (hmu : 0 ≤ mu)
    (hf : BetaSmooth f β) (hsc : IsStronglyConvex f mu)
    {wstar : E} (hwstar : gradient f wstar = 0)
    (w₀ : E) (t : ℕ) :
    ‖gdIterate f (fun _ => β⁻¹) w₀ t - wstar‖ ^ 2 ≤
    (1 - mu / β) ^ t * ‖w₀ - wstar‖ ^ 2 := by
  have hstep : ∀ w : E, ‖w - β⁻¹ • gradient f w - wstar‖ ^ 2 ≤
      (1 - mu / β) * ‖w - wstar‖ ^ 2 := gd_strongly_convex_step hβ hmu hf hsc hwstar
  rcases le_or_gt 0 (1 - mu / β) with hq | hq
  · induction t with
    | zero => simp [gdIterate]
    | succ t ih =>
      calc ‖gdIterate f (fun _ => β⁻¹) w₀ (t + 1) - wstar‖ ^ 2
          ≤ (1 - mu / β) * ‖gdIterate f (fun _ => β⁻¹) w₀ t - wstar‖ ^ 2 := hstep _
        _ ≤ (1 - mu / β) * ((1 - mu / β) ^ t * ‖w₀ - wstar‖ ^ 2) :=
          mul_le_mul_of_nonneg_left ih hq
        _ = (1 - mu / β) ^ (t + 1) * ‖w₀ - wstar‖ ^ 2 := by ring
  · -- A negative contraction factor forces `‖w - wstar‖ = 0` for every `w`.
    have hzero : ∀ w : E, ‖w - wstar‖ ^ 2 = 0 := by
      intro w
      have h1 := hstep w
      have h2 := sq_nonneg (‖w - β⁻¹ • gradient f w - wstar‖)
      have h3 := sq_nonneg (‖w - wstar‖)
      exact le_antisymm (by nlinarith) h3
    rw [hzero, hzero, mul_zero]

/-! ### GF strongly convex rate (Theorem 7.6) -/

/-- **Theorem 7.6** (Telgarsky 2021), distance to the minimizer: for a `mu`-strongly convex `f`
with critical point `w*`, gradient flow satisfies `‖w(t) - w*‖² ≤ ‖w(0) - w*‖² · exp(-2 mu t)`. -/
theorem gf_strongly_convex_convergence {f : E → ℝ} {mu : ℝ}
    (hsc : IsStronglyConvex f mu)
    {wstar w₀ : E} (hwstar : gradient f wstar = 0)
    {w : ℝ → E} (hw : ForwardGFTrajectory f w₀ w) {t : ℝ} (ht : 0 ≤ t) :
    ‖w t - wstar‖ ^ 2 ≤ ‖w₀ - wstar‖ ^ 2 * exp (-2 * mu * t) := by
  have h := NTK.gronwall_exponential_decay_Icc (E := fun s => ‖w s - wstar‖ ^ 2)
    (c := 2 * mu) ht
    (((hw.continuousOn.sub continuousOn_const).norm.pow 2).mono Set.Icc_subset_Ici_self)
    (fun s hs => HasDerivAt.norm_sq ((hw.ode s hs.1).sub_const wstar)) (fun s _ => by
      have := sc_gradient_inner hsc (w s) wstar
      rw [hwstar, sub_zero] at this
      rw [inner_neg_right, real_inner_comm]
      linarith) t ⟨ht, le_rfl⟩
  rwa [hw.init, ← neg_mul] at h

/-- For `mu > 0`, a `mu`-strongly convex function satisfies
`2 mu (f(w) - f(v)) ≤ ‖∇f(w)‖²` for all `w, v` (Telgarsky 2021, §7.2). -/
theorem IsStronglyConvex.mul_sub_le_norm_gradient_sq {f : E → ℝ} {mu : ℝ} (hmu : 0 < mu)
    (hsc : IsStronglyConvex f mu) (w v : E) :
    2 * mu * (f w - f v) ≤ ‖gradient f w‖ ^ 2 := by
  have h1 := hsc w v
  have h2 := neg_le_of_abs_le (abs_real_inner_le_norm (gradient f w) (v - w))
  nlinarith [sq_nonneg (‖gradient f w‖ - mu * ‖v - w‖)]

/-- **Theorem 7.6** (Telgarsky 2021), objective value: under strong convexity,
`f(w(t)) - f(z) ≤ (f(w(0)) - f(z)) · exp(-2 mu t)` along gradient flow. The source takes `z` to be
the minimizer; the bound holds for every reference point. -/
theorem gf_strongly_convex_obj_convergence {f : E → ℝ} {mu : ℝ} (hmu : 0 < mu)
    (hf : Differentiable ℝ f) (hsc : IsStronglyConvex f mu)
    (z : E) {w₀ : E} {w : ℝ → E} (hw : ForwardGFTrajectory f w₀ w) {t : ℝ} (ht : 0 ≤ t) :
    f (w t) - f z ≤ (f w₀ - f z) * exp (-2 * mu * t) := by
  have h := NTK.gronwall_exponential_decay_Icc (E := fun s => f (w s) - f z) (c := 2 * mu) ht
    ((hw.continuousOn_comp fun s _ => hf _).sub continuousOn_const)
    (fun s hs => (hw.hasDerivAt_comp hs.1 (hf _)).sub_const (f z))
    (fun s _ => by linarith [hsc.mul_sub_le_norm_gradient_sq hmu (w s) z]) t ⟨ht, le_rfl⟩
  rwa [hw.init, ← neg_mul] at h

/-- **Theorem 7.6** (Telgarsky 2021): a differentiable strongly convex function has a minimizer
`z`, and along every gradient flow trajectory `‖w(t) - z‖²` and `f(w(t)) - f(z)` decay at the rate
`exp(-2 mu t)`. By `IsStronglyConvex.existsUnique_forall_le` the minimizer is unique. -/
theorem gf_strongly_convex_exists_minimizer {f : E → ℝ} {mu : ℝ} (hmu : 0 < mu)
    (hf : Differentiable ℝ f) (hsc : IsStronglyConvex f mu) :
    ∃ z, (∀ v, f z ≤ f v) ∧ ∀ (w₀ : E) (w : ℝ → E), ForwardGFTrajectory f w₀ w →
      ∀ t, 0 ≤ t → ‖w t - z‖ ^ 2 ≤ ‖w₀ - z‖ ^ 2 * exp (-2 * mu * t) ∧
        f (w t) - f z ≤ (f w₀ - f z) * exp (-2 * mu * t) := by
  obtain ⟨z, hz, -⟩ := hsc.existsUnique_forall_le hmu
  have hmin : IsLocalMin f z := .of_forall hz
  have hg : gradient f z = 0 := by simp [gradient, hmin.fderiv_eq_zero]
  exact ⟨z, hz, fun w₀ w hw t ht => ⟨gf_strongly_convex_convergence hsc hg hw ht,
    gf_strongly_convex_obj_convergence hmu hf hsc z hw ht⟩⟩

/-! ### Combined bound with reference point (Theorem 7.7) -/

/-- One step of **Theorem 7.7** (Telgarsky 2021): for `η = 2/(β + mu)` the potential
`f(w) - f(z) + mu/2 · ‖w - z‖²` contracts by the factor `(β - mu)/(β + mu)`. -/
theorem gd_strongly_convex_ref_step {f : E → ℝ} {β mu : ℝ} (hβ : 0 < β) (hmu : 0 ≤ mu)
    (hf : BetaSmooth f β) (hsc : IsStronglyConvex f mu) (w z : E) :
    f (w - (2 / (β + mu)) • gradient f w) - f z
      + mu / 2 * ‖w - (2 / (β + mu)) • gradient f w - z‖ ^ 2
    ≤ (β - mu) / (β + mu) * (f w - f z + mu / 2 * ‖w - z‖ ^ 2) := by
  have hs : 0 < β + mu := by linarith
  set p := gradient f w with hp
  set η := 2 / (β + mu) with hη
  have hηs : η * (β + mu) = 2 := div_mul_cancel₀ _ hs.ne'
  have h1 := smooth_upper_bound hβ.le hf w (w - η • p)
  have h2 := hsc w z
  rw [← hp] at h1 h2
  have e1 : w - η • p - w = -(η • p) := by abel
  have e2 : w - η • p - z = (w - z) - η • p := by abel
  rw [e1, inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq, norm_neg,
    norm_smul, mul_pow, Real.norm_eq_abs, sq_abs] at h1
  rw [← neg_sub w z, inner_neg_right, norm_neg] at h2
  rw [e2, norm_sub_sq_real, real_inner_smul_right, real_inner_comm, norm_smul, mul_pow,
    Real.norm_eq_abs, sq_abs]
  have hρ : (β - mu) / (β + mu) = 1 - η * mu := by rw [hη]; field_simp; ring
  rw [hρ]
  have h3 := mul_le_mul_of_nonneg_left h2 (mul_nonneg (div_pos two_pos hs).le hmu)
  rw [← hη] at h3
  linear_combination h1 + h3 + η * ‖p‖ ^ 2 / 2 * hηs

/-- **Theorem 7.7** (Telgarsky 2021). For `β`-smooth `mu`-strongly convex `f` and step size
`η = 2/(β + mu)`, for any reference point `z`:
  `f(wₜ) - f(z) + mu/2 · ‖wₜ - z‖²
  ≤ ((β - mu)/(β + mu))ᵗ · (f(w₀) - f(z) + mu/2 · ‖w₀ - z‖²)`.
No minimizer is needed, and `mu ≤ β` is not a hypothesis: it can only fail on the zero space. -/
theorem gd_strongly_convex_ref {f : E → ℝ} {β mu : ℝ} (hβ : 0 < β) (hmu : 0 ≤ mu)
    (hf : BetaSmooth f β) (hsc : IsStronglyConvex f mu)
    (w₀ z : E) (t : ℕ) :
    f (gdIterate f (fun _ => 2 / (β + mu)) w₀ t) - f z
    + mu / 2 * ‖gdIterate f (fun _ => 2 / (β + mu)) w₀ t - z‖ ^ 2
    ≤ ((β - mu) / (β + mu)) ^ t *
      (f w₀ - f z + mu / 2 * ‖w₀ - z‖ ^ 2) := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · rw [Subsingleton.elim (gdIterate f (fun _ => 2 / (β + mu)) w₀ t) z, Subsingleton.elim w₀ z]
    simp
  obtain ⟨a, b, hab⟩ := exists_pair_ne E
  have hle : mu ≤ β := by
    have h1 := smooth_upper_bound hβ.le hf a b
    have h2 := hsc a b
    have h3 : 0 < ‖b - a‖ ^ 2 := by have := norm_pos_iff.2 (sub_ne_zero.2 hab.symm); positivity
    nlinarith
  induction t with
  | zero => simp [gdIterate]
  | succ t ih =>
    refine (gd_strongly_convex_ref_step hβ hmu hf hsc _ z).trans ?_
    rw [pow_succ' ((β - mu) / (β + mu)) t, mul_assoc]
    exact mul_le_mul_of_nonneg_left ih (div_nonneg (sub_nonneg.2 hle) (by linarith))

/-- The contraction ratio `(β - mu)/(β + mu)` is strictly less than 1 when `mu > 0`. -/
lemma contraction_ratio_lt_one {β mu : ℝ} (hβ : 0 < β) (hmu : 0 < mu) :
    (β - mu) / (β + mu) < 1 := by
  rw [div_lt_one (by linarith)]
  linarith

/-- The condition number `κ = β/mu` satisfies `κ ≥ 1` when `β ≥ mu > 0`. -/
lemma condition_number_ge_one {β mu : ℝ} (hmu : 0 < mu) (hβmu : mu ≤ β) :
    1 ≤ β / mu := by
  exact ((one_le_div hmu).mpr hβmu)

end ConvexOpt

end
