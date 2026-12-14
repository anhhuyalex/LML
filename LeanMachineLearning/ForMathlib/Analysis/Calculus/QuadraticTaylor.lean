/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Local second-order Taylor expansion in little-o form

For a map `f : F → E` between real normed spaces on a convex set `s : Set F` with `x₀ ∈ s`, if
`f` has Fréchet derivative `f' x` within `s` at every `x ∈ s` and `f'` has symmetric Fréchet
derivative `f''` within `s` at `x₀`, then
`f x - f x₀ - f' x₀ (x - x₀) - (1 / 2 : ℝ) • f'' (x - x₀) (x - x₀) = o(‖x - x₀‖ ^ 2)` along
`𝓝[s] x₀`.

Unlike `ContDiffOn` Taylor theorems, this requires second-order differentiability only at the
single point `x₀`, works in arbitrary normed spaces on any convex set `s`, and directly gives the
one-dimensional critical-point expansion used in Laplace's method.
-/

@[expose] public section

open Set Filter Asymptotics ContinuousLinearMap
open scoped Topology

section NormedSpace

variable {F E : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Local second-order Taylor expansion in normed spaces** on a convex set `s`: if `f` has
Fréchet derivative `f' x` within `s` for all `x ∈ s`, and `f'` has symmetric Fréchet derivative
`f''` within `s` at `x₀ ∈ s`, then
`f x - f x₀ - f' x₀ (x - x₀) - (1 / 2 : ℝ) • f'' (x - x₀) (x - x₀) = o(‖x - x₀‖ ^ 2)`
along `𝓝[s] x₀`. -/
theorem isLittleO_sub_taylor_two_of_hasFDerivWithinAt {f : F → E} {f' : F → F →L[ℝ] E}
    {f'' : F →L[ℝ] F →L[ℝ] E} {s : Set F} {x₀ : F} (hs : Convex ℝ s) (hx₀ : x₀ ∈ s)
    (hf : ∀ x ∈ s, HasFDerivWithinAt f (f' x) s x) (hf' : HasFDerivWithinAt f' f'' s x₀)
    (hsymm : ∀ u v, f'' u v = f'' v u) :
    (fun x : F => f x - f x₀ - f' x₀ (x - x₀) - (1 / 2 : ℝ) • f'' (x - x₀) (x - x₀)) =o[𝓝[s] x₀]
      fun x : F => ‖x - x₀‖ ^ 2 := by
  let g : F → E := fun x => f x - f x₀ - f' x₀ (x - x₀) - (1 / 2 : ℝ) • f'' (x - x₀) (x - x₀)
  let g' : F → F →L[ℝ] E := fun x => f' x - f' x₀ - f'' (x - x₀)
  have hg₀ : g x₀ = 0 := by simp [g]
  have hderiv : ∀ x ∈ s, HasFDerivWithinAt g (g' x) s x := fun x hx => by
    have hsub : HasFDerivAt (fun y : F => y - x₀) (ContinuousLinearMap.id ℝ F) x :=
      (hasFDerivAt_id x).sub_const x₀
    have h1 : HasFDerivWithinAt (fun y => f y - f x₀) (f' x) s x := (hf x hx).sub_const (f x₀)
    have h2 : HasFDerivAt (fun y => f' x₀ (y - x₀)) (f' x₀) x :=
      ((f' x₀).hasFDerivAt.comp x hsub).congr_fderiv (by ext v; simp)
    have hq_bilin : HasFDerivAt (fun y => f'' (y - x₀) (y - x₀)) (2 • f'' (x - x₀)) x := by
      have hcomp := (f''.hasFDerivAt.comp x hsub).clm_apply hsub
      refine hcomp.congr_fderiv ?_
      ext v
      simp only [add_apply, comp_apply, id_apply, flip_apply, Function.comp_apply, smul_apply]
      rw [hsymm v (x - x₀), two_smul]
    have h3 : HasFDerivAt (fun y => (1 / 2 : ℝ) • f'' (y - x₀) (y - x₀)) (f'' (x - x₀)) x :=
      (hq_bilin.const_smul (1 / 2 : ℝ)).congr_fderiv (by
        ext v
        simp only [two_smul, smul_add]
        rw [← two_smul ℝ, smul_smul, show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_smul])
    exact ((h1.sub h2.hasFDerivWithinAt).sub h3.hasFDerivWithinAt)
  have hg' : g' =o[𝓝[s] x₀] fun x : F => ‖x - x₀‖ ^ 1 := by
    simpa [g', pow_one] using hasFDerivWithinAt_iff_isLittleO.1 hf'
  simpa [g, hg₀] using hs.isLittleO_pow_succ hx₀ hderiv hg'

/-- **Neighborhood form** of `isLittleO_sub_taylor_two_of_hasFDerivWithinAt`: if `f` has Fréchet
derivative `f' x` near `x₀` and `f'` has symmetric Fréchet derivative `f''` at `x₀`, then
`f x - f x₀ - f' x₀ (x - x₀) - (1 / 2 : ℝ) • f'' (x - x₀) (x - x₀) = o(‖x - x₀‖ ^ 2)`
along `𝓝 x₀`. -/
theorem isLittleO_sub_taylor_two_of_hasFDerivAt {f : F → E} {f' : F → F →L[ℝ] E}
    {f'' : F →L[ℝ] F →L[ℝ] E} {x₀ : F} (hf : ∀ᶠ x in 𝓝 x₀, HasFDerivAt f (f' x) x)
    (hf' : HasFDerivAt f' f'' x₀) (hsymm : ∀ u v, f'' u v = f'' v u) :
    (fun x : F => f x - f x₀ - f' x₀ (x - x₀) - (1 / 2 : ℝ) • f'' (x - x₀) (x - x₀)) =o[𝓝 x₀]
      fun x : F => ‖x - x₀‖ ^ 2 := by
  obtain ⟨δ, hδ0, hδ⟩ := Metric.eventually_nhds_iff.1 hf
  have h := isLittleO_sub_taylor_two_of_hasFDerivWithinAt (convex_ball x₀ δ)
    (Metric.mem_ball_self hδ0) (fun x hx => (hδ hx).hasFDerivWithinAt)
    hf'.hasFDerivWithinAt hsymm
  rwa [nhdsWithin_eq_nhds.2 (Metric.ball_mem_nhds x₀ hδ0)] at h

end NormedSpace

section RealDomain

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- One-dimensional specialization on a convex set `s : Set ℝ` from `HasDerivWithinAt`:
`f x - f x₀ - (x - x₀) • f' x₀ - ((x - x₀) ^ 2 / 2) • f'' = o((x - x₀) ^ 2)` along `𝓝[s] x₀`. -/
theorem isLittleO_sub_taylor_two_of_hasDerivWithinAt {f f' : ℝ → E} {s : Set ℝ} {x₀ : ℝ}
    {f'' : E} (hs : Convex ℝ s) (hx₀ : x₀ ∈ s)
    (hfd : ∀ x ∈ s, HasDerivWithinAt f (f' x) s x) (hf'' : HasDerivWithinAt f' f'' s x₀) :
    (fun x : ℝ => f x - f x₀ - (x - x₀) • f' x₀ - ((x - x₀) ^ 2 / 2) • f'') =o[𝓝[s] x₀]
      fun x : ℝ => (x - x₀) ^ 2 := by
  let F' : ℝ → ℝ →L[ℝ] E := fun x => (ContinuousLinearMap.id ℝ ℝ).smulRight (f' x)
  let F'' : ℝ →L[ℝ] ℝ →L[ℝ] E :=
    (ContinuousLinearMap.id ℝ ℝ).smulRight ((ContinuousLinearMap.id ℝ ℝ).smulRight f'')
  have hF : ∀ x ∈ s, HasFDerivWithinAt f (F' x) s x := fun x hx =>
    (hfd x hx).hasFDerivWithinAt
  have hF' : HasFDerivWithinAt F' F'' s x₀ := by
    have h := (ContinuousLinearMap.smulRightL ℝ ℝ E
      (ContinuousLinearMap.id ℝ ℝ)).hasFDerivAt.comp_hasFDerivWithinAt x₀ hf''.hasFDerivWithinAt
    refine h.congr_fderiv ?_
    ext
    simp [F'']
  have hsymm : ∀ u v : ℝ, F'' u v = F'' v u := fun u v => by
    simp [F'', smul_smul, mul_comm]
  have h := isLittleO_sub_taylor_two_of_hasFDerivWithinAt hs hx₀ hF hF' hsymm
  refine h.congr' (Eventually.of_forall fun x => ?_) (Eventually.of_forall fun x => ?_)
  · dsimp only [F', F'']
    simp only [smul_apply, smulRight_apply, id_apply, smul_smul]
    rw [show (1 / 2 : ℝ) * ((x - x₀) * (x - x₀)) = (x - x₀) ^ 2 / 2 by ring]
  · simp [Real.norm_eq_abs, sq_abs]

/-- One-dimensional neighborhood specialization from `HasDerivAt`. -/
theorem isLittleO_sub_taylor_two_of_hasDerivAt {f f' : ℝ → E} {x₀ : ℝ} {f'' : E}
    (hfd : ∀ᶠ t in 𝓝 x₀, HasDerivAt f (f' t) t) (hf'' : HasDerivAt f' f'' x₀) :
    (fun x : ℝ => f x - f x₀ - (x - x₀) • f' x₀ - ((x - x₀) ^ 2 / 2) • f'') =o[𝓝 x₀]
      fun x : ℝ => (x - x₀) ^ 2 := by
  obtain ⟨δ, hδ0, hδ⟩ := Metric.eventually_nhds_iff.1 hfd
  have h := isLittleO_sub_taylor_two_of_hasDerivWithinAt (convex_ball x₀ δ)
    (Metric.mem_ball_self hδ0) (fun x hx => (hδ hx).hasDerivWithinAt) hf''.hasDerivWithinAt
  rwa [nhdsWithin_eq_nhds.2 (Metric.ball_mem_nhds x₀ hδ0)] at h

/-- Critical-point specialization of `isLittleO_sub_taylor_two_of_hasDerivAt` when `f' x₀ = 0`. -/
theorem isLittleO_sub_taylor_two_of_hasDerivAt_eq_zero {f f' : ℝ → ℝ} {x₀ f'' : ℝ}
    (hfd : ∀ᶠ t in 𝓝 x₀, HasDerivAt f (f' t) t) (hz : f' x₀ = 0) (hf'' : HasDerivAt f' f'' x₀) :
    (fun x : ℝ => f x - f x₀ - (f'' / 2) * (x - x₀) ^ 2) =o[𝓝 x₀]
      fun x : ℝ => (x - x₀) ^ 2 := by
  have h := isLittleO_sub_taylor_two_of_hasDerivAt hfd hf''
  refine h.congr' (Eventually.of_forall fun x => ?_) (Eventually.of_forall fun _ => rfl)
  simp only [hz, smul_eq_mul, mul_zero, sub_zero]
  ring

/-- `ContDiffOn ℝ 2 f s` at an interior local maximizer `x₀ ∈ interior s` satisfies the second-order
little-o Taylor expansion with `f'' = iteratedDeriv 2 f x₀`. -/
theorem isLittleO_sub_taylor_two_of_contDiffOn {f : ℝ → ℝ} {s : Set ℝ} {x₀ : ℝ}
    (hs_nhds : s ∈ 𝓝 x₀) (hf : ContDiffOn ℝ 2 f s) (hmax : IsLocalMax f x₀) :
    (fun x : ℝ => f x - f x₀ - (iteratedDeriv 2 f x₀ / 2) * (x - x₀) ^ 2) =o[𝓝 x₀]
      fun x : ℝ => (x - x₀) ^ 2 := by
  obtain ⟨δ, hδ0, hδ⟩ := Metric.mem_nhds_iff.1 hs_nhds
  have hf_ball : ContDiffOn ℝ 2 f (Metric.ball x₀ δ) := hf.mono hδ
  have hdiff1 : DifferentiableOn ℝ f (Metric.ball x₀ δ) := hf_ball.differentiableOn (by norm_num)
  have hfd : ∀ᶠ t in 𝓝 x₀, HasDerivAt f (deriv f t) t := by
    filter_upwards [Metric.ball_mem_nhds x₀ hδ0] with t ht
    exact (hdiff1.differentiableAt (Metric.isOpen_ball.mem_nhds ht)).hasDerivAt
  have hderiv_diff : DifferentiableOn ℝ (deriv f) (Metric.ball x₀ δ) := by
    have h1 : ContDiffOn ℝ 1 (derivWithin f (Metric.ball x₀ δ)) (Metric.ball x₀ δ) :=
      hf_ball.derivWithin Metric.isOpen_ball.uniqueDiffOn (by norm_num)
    have heq : Set.EqOn (derivWithin f (Metric.ball x₀ δ)) (deriv f) (Metric.ball x₀ δ) :=
      fun t ht => derivWithin_of_isOpen Metric.isOpen_ball ht
    exact (h1.differentiableOn one_ne_zero).congr fun t ht => (heq ht).symm
  have hf'' : HasDerivAt (deriv f) (iteratedDeriv 2 f x₀) x₀ := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    exact (hderiv_diff.differentiableAt (Metric.ball_mem_nhds x₀ hδ0)).hasDerivAt
  exact isLittleO_sub_taylor_two_of_hasDerivAt_eq_zero hfd hmax.deriv_eq_zero hf''

end RealDomain
