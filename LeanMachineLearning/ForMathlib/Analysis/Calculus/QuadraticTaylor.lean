/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Local second-order Taylor expansion in little-o form

For a map `f : F → E` between real normed spaces on a convex set `s : Set F` with `x₀ ∈ s`, if
`f` has Fréchet derivative `f' x` within `s` at every `x ∈ s` and `f'` has symmetric Fréchet
derivative `f''` within `s` at `x₀`, then
`f x - f x₀ - f' x₀ (x - x₀) - (1 / 2 : ℝ) • f'' (x - x₀) (x - x₀) = o(‖x - x₀‖ ^ 2)` along
`𝓝[s] x₀`.

Unlike `ContDiffOn` Taylor theorems such as Mathlib's `taylor_isLittleO`, this requires
second-order differentiability only at the single point `x₀` and works in arbitrary normed spaces
on any convex set `s`. The one-dimensional forms below keep that weaker hypothesis; only the `C²`
form `isLittleO_sub_taylor_two_of_contDiffOn` is derived from `taylor_isLittleO`.

The last section has bounds with the sharp constants `1 / 2` and `1 / 6`, if the last derivative
is Lipschitz at the base point; the hypotheses are only needed between the two points. The
second-order bound is also proved for functions on a normed space.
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
    have h := (ContinuousLinearMap.smulRightL ℝ ℝ ℝ ℝ E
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
little-o Taylor expansion with `f'' = iteratedDeriv 2 f x₀`. This is Mathlib's `taylor_isLittleO`
at order `2` on a ball around `x₀`, where the first-order term vanishes. -/
theorem isLittleO_sub_taylor_two_of_contDiffOn {f : ℝ → ℝ} {s : Set ℝ} {x₀ : ℝ}
    (hs_nhds : s ∈ 𝓝 x₀) (hf : ContDiffOn ℝ 2 f s) (hmax : IsLocalMax f x₀) :
    (fun x : ℝ => f x - f x₀ - (iteratedDeriv 2 f x₀ / 2) * (x - x₀) ^ 2) =o[𝓝 x₀]
      fun x : ℝ => (x - x₀) ^ 2 := by
  obtain ⟨δ, hδ0, hδ⟩ := Metric.mem_nhds_iff.1 hs_nhds
  have hx₀ := Metric.mem_ball_self (x := x₀) hδ0
  have h := taylor_isLittleO (convex_ball x₀ δ) hx₀ (hf.mono hδ)
  rw [nhdsWithin_eq_nhds.2 (Metric.ball_mem_nhds x₀ hδ0)] at h
  refine h.congr' (Eventually.of_forall fun x => ?_) (Eventually.of_forall fun _ => rfl)
  have h1 := iteratedDerivWithin_of_isOpen (n := 1) (f := f) Metric.isOpen_ball hx₀
  have h2 := iteratedDerivWithin_of_isOpen (n := 2) (f := f) Metric.isOpen_ball hx₀
  rw [iteratedDeriv_one, hmax.deriv_eq_zero] at h1
  simp [taylor_within_apply, h1, h2]
  ring

end RealDomain

section LipschitzDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- If the derivative of `f` is at most `C |t - x₀| ^ n` in norm on the segment between `x₀` and
`x`, then the increment of `f` is at most `C |x - x₀| ^ (n + 1) / (n + 1)`. -/
theorem norm_sub_le_of_norm_deriv_le_mul_abs_pow {f f' : ℝ → E} {x₀ x C : ℝ} {n : ℕ}
    (hf : ∀ t ∈ uIcc x₀ x, HasDerivAt f (f' t) t)
    (hC : ∀ t ∈ uIcc x₀ x, ‖f' t‖ ≤ C * |t - x₀| ^ n) :
    ‖f x - f x₀‖ ≤ C / (n + 1) * |x - x₀| ^ (n + 1) := by
  have key : ∀ (g g' : ℝ → E) (y : ℝ), 0 ≤ y → (∀ t ∈ Icc 0 y, HasDerivAt g (g' t) t) →
      (∀ t ∈ Icc 0 y, ‖g' t‖ ≤ C * |t| ^ n) →
      ‖g y - g 0‖ ≤ C / (n + 1) * y ^ (n + 1) := fun g g' y hy hg hg' => by
    refine image_norm_le_of_norm_deriv_right_le_deriv_boundary (a := 0) (b := y)
      (f := fun t => g t - g 0) (f' := g') (B := fun t => C / (n + 1) * t ^ (n + 1))
      (B' := fun t => C * t ^ n)
      (fun t ht => ((hg t ht).sub_const _).continuousAt.continuousWithinAt)
      (fun t ht => ((hg t (Ico_subset_Icc_self ht)).sub_const _).hasDerivWithinAt) (by simp)
      (fun t => ?_) (fun t ht => by
        simpa only [abs_of_nonneg ht.1] using hg' t (Ico_subset_Icc_self ht)) ⟨hy, le_rfl⟩
    refine ((hasDerivAt_pow (n + 1) t).const_mul (C / (n + 1))).congr_deriv ?_
    push_cast
    field_simp
  rcases le_total x₀ x with h | h
  · rw [uIcc_of_le h] at hf hC
    have hm : ∀ t ∈ Icc 0 (x - x₀), x₀ + t ∈ Icc x₀ x := fun t ht =>
      ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have := key (fun t => f (x₀ + t)) (fun t => f' (x₀ + t)) (x - x₀) (sub_nonneg.2 h)
      (fun t ht => (hf (x₀ + t) (hm t ht)).comp_const_add x₀ t)
      (fun t ht => by simpa using hC (x₀ + t) (hm t ht))
    simpa [abs_of_nonneg (sub_nonneg.2 h)] using this
  · rw [uIcc_of_ge h] at hf hC
    have hm : ∀ t ∈ Icc 0 (x₀ - x), x₀ - t ∈ Icc x x₀ := fun t ht =>
      ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have := key (fun t => f (x₀ - t)) (fun t => -f' (x₀ - t)) (x₀ - x) (sub_nonneg.2 h)
      (fun t ht => (hf (x₀ - t) (hm t ht)).comp_const_sub x₀ t)
      (fun t ht => by simpa using hC (x₀ - t) (hm t ht))
    simpa [abs_sub_comm x x₀, abs_of_nonneg (sub_nonneg.2 h)] using this

/-- **First-order Taylor bound** if `f'` is Lipschitz at the base point, along the segment. -/
theorem norm_sub_sub_smul_le_of_norm_deriv_sub_le_mul_abs {f f' : ℝ → E} {x₀ x L : ℝ}
    (hf : ∀ t ∈ uIcc x₀ x, HasDerivAt f (f' t) t)
    (hL : ∀ t ∈ uIcc x₀ x, ‖f' t - f' x₀‖ ≤ L * |t - x₀|) :
    ‖f x - f x₀ - (x - x₀) • f' x₀‖ ≤ L / 2 * |x - x₀| ^ 2 := by
  have := norm_sub_le_of_norm_deriv_le_mul_abs_pow (n := 1)
    (f := fun t => f t - (t - x₀) • f' x₀) (f' := fun t => f' t - f' x₀) (x₀ := x₀) (x := x)
    (C := L) (fun t ht => ((hf t ht).sub
      (((hasDerivAt_id t).sub_const x₀).smul_const (f' x₀))).congr_deriv (by simp))
    (fun t ht => by simpa using hL t ht)
  convert this using 2
  · simp only [sub_self, zero_smul, sub_zero]; abel
  · norm_num

/-- **Second-order Taylor bound** if `f''` is Lipschitz at the base point, along the segment. -/
theorem norm_sub_sub_smul_sub_smul_le_of_norm_deriv_sub_le_mul_abs {f f' f'' : ℝ → E}
    {x₀ x L : ℝ} (hf : ∀ t ∈ uIcc x₀ x, HasDerivAt f (f' t) t)
    (hf' : ∀ t ∈ uIcc x₀ x, HasDerivAt f' (f'' t) t)
    (hL : ∀ t ∈ uIcc x₀ x, ‖f'' t - f'' x₀‖ ≤ L * |t - x₀|) :
    ‖f x - f x₀ - (x - x₀) • f' x₀ - ((x - x₀) ^ 2 / 2) • f'' x₀‖ ≤ L / 6 * |x - x₀| ^ 3 := by
  have := norm_sub_le_of_norm_deriv_le_mul_abs_pow (n := 2)
    (f := fun t => f t - (t - x₀) • f' x₀ - ((t - x₀) ^ 2 / 2) • f'' x₀)
    (f' := fun t => f' t - f' x₀ - (t - x₀) • f'' x₀) (x₀ := x₀) (x := x) (C := L / 2)
    (fun t ht => by
      refine ((hf t ht).sub (((hasDerivAt_id t).sub_const x₀).smul_const (f' x₀))).sub
        ((((hasDerivAt_id t).sub_const x₀).pow 2 |>.div_const 2).smul_const (f'' x₀))
          |>.congr_deriv ?_
      simp)
    (fun t ht =>
      have hsub := uIcc_subset_uIcc_left ht
      norm_sub_sub_smul_le_of_norm_deriv_sub_le_mul_abs (fun u hu => hf' u (hsub hu))
        fun u hu => hL u (hsub hu))
  convert this using 2
  · simp only [sub_self, zero_smul, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, zero_div]
    abel
  · push_cast; ring

/-- **Second-order Taylor bound in normed spaces** if the second Fréchet derivative is Lipschitz at
the base point. -/
theorem norm_sub_sub_apply_sub_apply_apply_le {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : F → E} {f' : F → F →L[ℝ] E}
    {f'' : F → F →L[ℝ] F →L[ℝ] E} {x₀ : F} {L : ℝ} (hf : ∀ x, HasFDerivAt f (f' x) x)
    (hf' : ∀ x, HasFDerivAt f' (f'' x) x) (hL : ∀ x, ‖f'' x - f'' x₀‖ ≤ L * ‖x - x₀‖) (x : F) :
    ‖f x - f x₀ - f' x₀ (x - x₀) - (1 / 2 : ℝ) • f'' x₀ (x - x₀) (x - x₀)‖ ≤
      L / 6 * ‖x - x₀‖ ^ 3 := by
  set h := x - x₀ with hh
  have hl : ∀ t : ℝ, HasDerivAt (fun t : ℝ => x₀ + t • h) h t := fun t => by
    simpa using ((hasDerivAt_id t).smul_const h).const_add x₀
  have h1 : ∀ t : ℝ, HasDerivAt (fun t => f (x₀ + t • h)) (f' (x₀ + t • h) h) t := fun t =>
    (hf _).comp_hasDerivAt t (hl t)
  have h2 : ∀ t : ℝ, HasDerivAt (fun t => f' (x₀ + t • h) h) (f'' (x₀ + t • h) h h) t := fun t => by
    simpa using ((hf' _).comp_hasDerivAt t (hl t)).clm_apply (hasDerivAt_const t h)
  have := norm_sub_sub_smul_sub_smul_le_of_norm_deriv_sub_le_mul_abs (x₀ := 0)
    (x := 1) (L := L * ‖h‖ ^ 3) (fun t _ => h1 t) (fun t _ => h2 t) (fun t _ => by
      rw [zero_smul, add_zero, ← sub_apply, ← sub_apply]
      refine (ContinuousLinearMap.le_opNorm₂ _ _ _).trans ?_
      have := hL (x₀ + t • h)
      rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs] at this
      calc _ ≤ L * (|t| * ‖h‖) * ‖h‖ * ‖h‖ := by gcongr
        _ = _ := by rw [sub_zero]; ring)
  simp only [one_smul, zero_smul, add_zero, sub_zero, one_pow, abs_one, mul_one] at this
  rw [hh, add_sub_cancel, ← hh] at this
  exact this.trans_eq (by ring)

end LipschitzDerivative
