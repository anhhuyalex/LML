/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import TauCeti.Analysis.Calculus.MeanValue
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
second-order bound is also proved for functions on a normed space, for a bounded third derivative,
and for derivatives of polynomial growth.

`ContDiffAt.exists_norm_sub_sub_fderiv_le_mul_sq` gives a uniform quadratic remainder on any set
for a bounded function that is `C²` at the base point.

`exists_forall_abs_le_mul_abs_sub_of_abs_sub_sub_le` goes in the other direction: a function with
a uniform first-order expansion on a bounded set is Lipschitz there, and so is its derivative.

`norm_sub_sub_fderiv_le_of_lipschitz_fderiv` is the bound `(L / 2) ‖x - x₀‖²` on a ball for a
derivative which is `L`-Lipschitz at the center.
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
    (hf : ∀ t ∈ uIcc x₀ x, HasDerivWithinAt f (f' t) (uIcc x₀ x) t)
    (hC : ∀ t ∈ uIcc x₀ x, ‖f' t‖ ≤ C * |t - x₀| ^ n) :
    ‖f x - f x₀‖ ≤ C / (n + 1) * |x - x₀| ^ (n + 1) :=
  (TauCeti.norm_image_sub_le_of_norm_deriv_le_mul_abs_sub_pow hf hC left_mem_uIcc
    right_mem_uIcc).trans_eq (by ring)

/-- **First-order Taylor bound** if `f'` is Lipschitz at the base point, along the segment. -/
theorem norm_sub_sub_smul_le_of_norm_deriv_sub_le_mul_abs {f f' : ℝ → E} {x₀ x L : ℝ}
    (hf : ∀ t ∈ uIcc x₀ x, HasDerivWithinAt f (f' t) (uIcc x₀ x) t)
    (hL : ∀ t ∈ uIcc x₀ x, ‖f' t - f' x₀‖ ≤ L * |t - x₀|) :
    ‖f x - f x₀ - (x - x₀) • f' x₀‖ ≤ L / 2 * |x - x₀| ^ 2 := by
  have := norm_sub_le_of_norm_deriv_le_mul_abs_pow (n := 1)
    (f := fun t => f t - (t - x₀) • f' x₀) (f' := fun t => f' t - f' x₀) (x₀ := x₀) (x := x)
    (C := L) (fun t ht => ((hf t ht).sub
      (((hasDerivAt_id t).sub_const x₀).smul_const (f' x₀)).hasDerivWithinAt).congr_deriv (by simp))
    (fun t ht => by simpa using hL t ht)
  convert this using 2
  · simp only [sub_self, zero_smul, sub_zero]; abel
  · norm_num

/-- **First-order Taylor bound** if the second derivative has norm at most `C` along the segment. -/
theorem norm_sub_sub_smul_le_of_norm_deriv_deriv_le {f f' f'' : ℝ → E} {x₀ x C : ℝ}
    (hf : ∀ t ∈ uIcc x₀ x, HasDerivWithinAt f (f' t) (uIcc x₀ x) t)
    (hf' : ∀ t ∈ uIcc x₀ x, HasDerivWithinAt f' (f'' t) (uIcc x₀ x) t)
    (hC : ∀ t ∈ uIcc x₀ x, ‖f'' t‖ ≤ C) :
    ‖f x - f x₀ - (x - x₀) • f' x₀‖ ≤ C / 2 * |x - x₀| ^ 2 :=
  norm_sub_sub_smul_le_of_norm_deriv_sub_le_mul_abs hf fun _ ht =>
    (convex_uIcc x₀ x).norm_image_sub_le_of_norm_hasDerivWithin_le hf' hC left_mem_uIcc ht

/-- **Second-order Taylor bound** if `f''` is Lipschitz at the base point, along the segment. -/
theorem norm_sub_sub_smul_sub_smul_le_of_norm_deriv_sub_le_mul_abs {f f' f'' : ℝ → E}
    {x₀ x L : ℝ} (hf : ∀ t ∈ uIcc x₀ x, HasDerivWithinAt f (f' t) (uIcc x₀ x) t)
    (hf' : ∀ t ∈ uIcc x₀ x, HasDerivWithinAt f' (f'' t) (uIcc x₀ x) t)
    (hL : ∀ t ∈ uIcc x₀ x, ‖f'' t - f'' x₀‖ ≤ L * |t - x₀|) :
    ‖f x - f x₀ - (x - x₀) • f' x₀ - ((x - x₀) ^ 2 / 2) • f'' x₀‖ ≤ L / 6 * |x - x₀| ^ 3 := by
  have := norm_sub_le_of_norm_deriv_le_mul_abs_pow (n := 2)
    (f := fun t => f t - (t - x₀) • f' x₀ - ((t - x₀) ^ 2 / 2) • f'' x₀)
    (f' := fun t => f' t - f' x₀ - (t - x₀) • f'' x₀) (x₀ := x₀) (x := x) (C := L / 2)
    (fun t ht => by
      refine ((hf t ht).sub
        (((hasDerivAt_id t).sub_const x₀).smul_const (f' x₀)).hasDerivWithinAt).sub
        ((((hasDerivAt_id t).sub_const x₀).pow 2 |>.div_const 2).smul_const
          (f'' x₀)).hasDerivWithinAt
          |>.congr_deriv ?_
      simp)
    (fun t ht =>
      have hsub := uIcc_subset_uIcc_left ht
      norm_sub_sub_smul_le_of_norm_deriv_sub_le_mul_abs (fun u hu => (hf' u (hsub hu)).mono hsub)
        fun u hu => hL u (hsub hu))
  convert this using 2
  · simp only [sub_self, zero_smul, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, zero_div]
    abel
  · push_cast; ring

/-- **Second-order Taylor bound** if the third derivative is at most `L` along the segment. -/
theorem norm_sub_sub_smul_sub_smul_le_of_norm_deriv_le {f f₁ f₂ f₃ : ℝ → E} {x₀ x L : ℝ}
    (hf : ∀ t ∈ uIcc x₀ x, HasDerivWithinAt f (f₁ t) (uIcc x₀ x) t)
    (hf₁ : ∀ t ∈ uIcc x₀ x, HasDerivWithinAt f₁ (f₂ t) (uIcc x₀ x) t)
    (hf₂ : ∀ t ∈ uIcc x₀ x, HasDerivWithinAt f₂ (f₃ t) (uIcc x₀ x) t)
    (hL : ∀ t ∈ uIcc x₀ x, ‖f₃ t‖ ≤ L) :
    ‖f x - f x₀ - (x - x₀) • f₁ x₀ - ((x - x₀) ^ 2 / 2) • f₂ x₀‖ ≤ L / 6 * |x - x₀| ^ 3 :=
  norm_sub_sub_smul_sub_smul_le_of_norm_deriv_sub_le_mul_abs hf hf₁ fun t ht => by
    have hsub := uIcc_subset_uIcc_left ht
    simpa using norm_sub_le_of_norm_deriv_le_mul_abs_pow (n := 0) (C := L)
      (fun r hr => (hf₂ r (hsub hr)).mono hsub) fun r hr => by simpa using hL r (hsub hr)

/-- **Second-order Taylor bound for derivatives of polynomial growth.** If the first derivative at
`t` is at most `L (1 + |t - x₀|)`, the second derivative at `x₀` is at most `L`, and the third
derivative at `t` is at most `L (1 + |t - x₀|) ^ 3`, then the error is at most `4 L |x - x₀| ^ 3`,
for small and for large `|x - x₀|`. -/
theorem norm_sub_sub_smul_sub_smul_le_of_norm_deriv_le_mul_one_add_abs {f f₁ f₂ f₃ : ℝ → E}
    {x₀ x L : ℝ} (hf : ∀ t ∈ uIcc x₀ x, HasDerivWithinAt f (f₁ t) (uIcc x₀ x) t)
    (hf₁ : ∀ t ∈ uIcc x₀ x, HasDerivWithinAt f₁ (f₂ t) (uIcc x₀ x) t)
    (hf₂ : ∀ t ∈ uIcc x₀ x, HasDerivWithinAt f₂ (f₃ t) (uIcc x₀ x) t)
    (h1 : ∀ t ∈ uIcc x₀ x, ‖f₁ t‖ ≤ L * (1 + |t - x₀|)) (h2 : ‖f₂ x₀‖ ≤ L)
    (h3 : ∀ t ∈ uIcc x₀ x, ‖f₃ t‖ ≤ L * (1 + |t - x₀|) ^ 3) :
    ‖f x - f x₀ - (x - x₀) • f₁ x₀ - ((x - x₀) ^ 2 / 2) • f₂ x₀‖ ≤ 4 * L * |x - x₀| ^ 3 := by
  have hL : 0 ≤ L := (norm_nonneg _).trans h2
  rcases le_total |x - x₀| 1 with hy | hy
  · refine (norm_sub_sub_smul_sub_smul_le_of_norm_deriv_le hf hf₁ hf₂ (L := 8 * L) fun t ht =>
      (h3 t ht).trans ?_).trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
    have : (1 + |t - x₀|) ^ 3 ≤ 2 ^ 3 := pow_le_pow_left₀ (by positivity)
      (by linarith [abs_sub_left_of_mem_uIcc ht]) 3
    nlinarith
  · have h := norm_sub_le_of_norm_deriv_le_mul_abs_pow (n := 0) (C := L * (1 + |x - x₀|)) hf
      fun t ht => by
        rw [pow_zero, mul_one]
        exact (h1 t ht).trans
          (mul_le_mul_of_nonneg_left (by linarith [abs_sub_left_of_mem_uIcc ht]) hL)
    simp only [Nat.cast_zero, zero_add, div_one, pow_one] at h
    have e1 : ‖(x - x₀) • f₁ x₀‖ ≤ |x - x₀| * L := by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (by simpa using h1 x₀ left_mem_uIcc) (abs_nonneg _)
    have e2 : ‖((x - x₀) ^ 2 / 2) • f₂ x₀‖ ≤ |x - x₀| ^ 2 / 2 * L := by
      rw [norm_smul, norm_div, norm_pow, Real.norm_eq_abs, Real.norm_two]
      exact mul_le_mul_of_nonneg_left h2 (by positivity)
    refine (norm_sub_le _ _).trans ((add_le_add ((norm_sub_le _ _).trans (add_le_add h e1))
      e2).trans ?_)
    have hy2 : |x - x₀| ≤ |x - x₀| ^ 2 := by nlinarith
    have hy3 : |x - x₀| ^ 2 ≤ |x - x₀| ^ 3 := by nlinarith [sq_nonneg |x - x₀|]
    nlinarith [mul_le_mul_of_nonneg_left hy2 hL, mul_le_mul_of_nonneg_left hy3 hL]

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
    (x := 1) (L := L * ‖h‖ ^ 3) (fun t _ => (h1 t).hasDerivWithinAt)
    (fun t _ => (h2 t).hasDerivWithinAt) (fun t _ => by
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

section BoundedRemainder

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **A global quadratic Taylor bound from local smoothness**: a function that is bounded on `s`
and `C²` at `a` (inside `s` or not) has a remainder `O(‖t - a‖²)` uniformly over `t ∈ s`. -/
theorem ContDiffAt.exists_norm_sub_sub_fderiv_le_mul_sq {h : E → F} {a : E}
    (hd : ContDiffAt ℝ 2 h a) {s : Set E} {B : ℝ} (hb : ∀ t ∈ s, ‖h t‖ ≤ B) :
    ∃ M, ∀ t ∈ s, ‖h t - h a - fderiv ℝ h a (t - a)‖ ≤ M * ‖t - a‖ ^ 2 := by
  obtain ⟨K, U, hU, hK⟩ :=
    (hd.fderiv_right (m := 1) (by norm_num)).exists_lipschitzOnWith
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp
    (Filter.inter_mem hU (hd.eventually (by simp)))
  set L := fderiv ℝ h a
  refine ⟨max (K : ℝ) ((max B 0 + ‖h a‖) / δ ^ 2 + ‖L‖ / δ), fun t ht => ?_⟩
  by_cases htδ : ‖t - a‖ < δ
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
    have hseg : segment ℝ a t ⊆ Metric.ball a δ :=
      (convex_ball a δ).segment_subset (Metric.mem_ball_self hδ) (mem_ball_iff_norm.mpr htδ)
    have hle : ∀ z ∈ segment ℝ a t, ‖fderiv ℝ h z - L‖ ≤ K * ‖t - a‖ := fun z hz => by
      refine (hK.norm_sub_le (hball (hseg hz)).1 (mem_of_mem_nhds hU)).trans
        (mul_le_mul_of_nonneg_left ?_ K.coe_nonneg)
      simpa [dist_eq_norm, norm_sub_rev] using
        (convex_closedBall a ‖t - a‖).segment_subset (Metric.mem_closedBall_self (norm_nonneg _))
          (mem_closedBall_iff_norm.mpr le_rfl) hz
    have hmv := (convex_segment a t).norm_image_sub_le_of_norm_hasFDerivWithin_le'
      (f := h) (f' := fderiv ℝ h) (φ := L)
      (fun z hz => ((show ContDiffAt ℝ 2 h z from (hball (hseg hz)).2).differentiableAt
        two_ne_zero).hasFDerivAt.hasFDerivWithinAt) hle (left_mem_segment ℝ a t)
      (right_mem_segment ℝ a t)
    exact hmv.trans_eq (by ring)
  · have hδt : δ ≤ ‖t - a‖ := not_lt.mp htδ
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))
    have h1 : max B 0 + ‖h a‖ ≤ (max B 0 + ‖h a‖) / δ ^ 2 * ‖t - a‖ ^ 2 := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      exact mul_le_mul_of_nonneg_left (by gcongr) (by positivity)
    have h2 : ‖L‖ * ‖t - a‖ ≤ ‖L‖ / δ * ‖t - a‖ ^ 2 := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hδ, sq, mul_assoc]
      gcongr
    rw [add_mul]
    refine le_trans ?_ (add_le_add h1 h2)
    refine (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans ?_) (L.le_opNorm _))
    exact add_le_add ((hb t ht).trans (le_max_left _ _)) le_rfl

/-- **Uniform quadratic remainder under quadratic growth**: the bound of
`ContDiffAt.exists_norm_sub_sub_fderiv_le_mul_sq` holds when `‖h t‖ ≤ B (1 + ‖t - a‖²)` on `s`. -/
theorem ContDiffAt.exists_norm_sub_sub_fderiv_le_mul_sq_of_growth {h : E → F} {a : E}
    (hd : ContDiffAt ℝ 2 h a) {s : Set E} {B : ℝ}
    (hb : ∀ t ∈ s, ‖h t‖ ≤ B * (1 + ‖t - a‖ ^ 2)) :
    ∃ M, ∀ t ∈ s, ‖h t - h a - fderiv ℝ h a (t - a)‖ ≤ M * ‖t - a‖ ^ 2 := by
  obtain ⟨M, hM⟩ := hd.exists_norm_sub_sub_fderiv_le_mul_sq
    (s := s ∩ Metric.closedBall a 1) (B := max B 0 * 2) fun t ht => by
      have h1 : ‖t - a‖ ≤ 1 := by simpa [dist_eq_norm] using ht.2
      exact (hb t ht.1).trans (mul_le_mul (le_max_left _ _)
        (by nlinarith [norm_nonneg (t - a)]) (by positivity) (le_max_right _ _))
  refine ⟨max M (2 * max B 0 + ‖h a‖ + ‖fderiv ℝ h a‖), fun t ht => ?_⟩
  rcases le_or_gt ‖t - a‖ 1 with h1 | h1
  · refine (hM t ⟨ht, by simpa [dist_eq_norm] using h1⟩).trans ?_
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))
    have hu : ‖t - a‖ ≤ ‖t - a‖ ^ 2 := by nlinarith
    have hu1 : (1 : ℝ) ≤ ‖t - a‖ ^ 2 := by nlinarith
    have ht' : ‖h t‖ ≤ max B 0 * (1 + ‖t - a‖ ^ 2) :=
      (hb t ht).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    have hD := (fderiv ℝ h a).le_opNorm (t - a)
    refine (norm_sub_le _ _).trans ((add_le_add (norm_sub_le _ _) le_rfl).trans ?_)
    nlinarith [le_max_right B 0, norm_nonneg (h a), norm_nonneg (fderiv ℝ h a),
      mul_le_mul_of_nonneg_left hu (norm_nonneg (fderiv ℝ h a)),
      mul_le_mul_of_nonneg_left hu1 (norm_nonneg (h a)),
      mul_le_mul_of_nonneg_left hu1 (le_max_right B 0)]

end BoundedRemainder

/-- **`C^{1,1}` Taylor bound (first-order remainder under a Lipschitz derivative).** Let `G : E → F`
be Fréchet differentiable with derivative `G' z` at every `z` in the closed ball of radius `r`
around `x₀`, and suppose `‖G' z - G' x₀‖ ≤ L ‖z - x₀‖` there. Then for `‖x - x₀‖ ≤ r`,
`‖G x - G x₀ - G' x₀ (x - x₀)‖ ≤ (L / 2) ‖x - x₀‖²`. Mathlib's Taylor theorems need `n + 1` times
continuous differentiability (`taylor_mean_remainder_bound`); this only needs a Lipschitz derivative
and keeps the sharp constant `1 / 2`. The proof applies
`image_norm_le_of_norm_deriv_right_le_deriv_boundary` on `[0, 1]` to `s ↦ G (x₀ + s (x - x₀)) - ...`
with boundary `L ‖x - x₀‖² s² / 2`. -/
theorem norm_sub_sub_fderiv_le_of_lipschitz_fderiv
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {G : E → F} {G' : E → E →L[ℝ] F} {x₀ x : E} {r L : ℝ}
    (hd : ∀ z, ‖z - x₀‖ ≤ r → HasFDerivAt G (G' z) z)
    (hlip : ∀ z, ‖z - x₀‖ ≤ r → ‖G' z - G' x₀‖ ≤ L * ‖z - x₀‖) (hx : ‖x - x₀‖ ≤ r) :
    ‖G x - G x₀ - G' x₀ (x - x₀)‖ ≤ L / 2 * ‖x - x₀‖ ^ 2 := by
  set Δ := x - x₀ with hΔ
  have hseg : ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖x₀ + s • Δ - x₀‖ ≤ r := fun s hs => by
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) hs.2).trans hx
  set g : ℝ → F := fun s => G (x₀ + s • Δ) - G x₀ - s • G' x₀ Δ with hg
  have hgd : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt g ((G' (x₀ + s • Δ) - G' x₀) Δ) s := by
    intro s hs
    have hline : HasDerivAt (fun u : ℝ => x₀ + u • Δ) Δ s := by
      simpa using ((hasDerivAt_id s).smul_const Δ).const_add x₀
    have h1 := (hd _ (hseg s hs)).comp_hasDerivAt s hline
    have h2 := (h1.sub_const (G x₀)).sub ((hasDerivAt_id s).smul_const (G' x₀ Δ))
    refine h2.congr_deriv ?_
    simp
  have hbound := image_norm_le_of_norm_deriv_right_le_deriv_boundary
    (f := g) (a := 0) (b := 1) (B := fun s => L * ‖Δ‖ ^ 2 * s ^ 2 / 2)
    (B' := fun s => L * ‖Δ‖ ^ 2 * s)
    (fun s hs => (hgd s hs).continuousAt.continuousWithinAt)
    (fun s hs => (hgd s ⟨hs.1, hs.2.le⟩).hasDerivWithinAt)
    (by simp [hg])
    (fun s => by
      have := ((hasDerivAt_pow 2 s).const_mul (L * ‖Δ‖ ^ 2)).div_const 2
      convert this using 1
      push_cast
      ring)
    (fun s hs => by
      have hs' : s ∈ Set.Icc (0 : ℝ) 1 := ⟨hs.1, hs.2.le⟩
      calc ‖(G' (x₀ + s • Δ) - G' x₀) Δ‖
          ≤ ‖G' (x₀ + s • Δ) - G' x₀‖ * ‖Δ‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ (L * ‖s • Δ‖) * ‖Δ‖ := by
            gcongr
            simpa using hlip _ (hseg s hs')
        _ = L * ‖Δ‖ ^ 2 * s := by
            rw [norm_smul, Real.norm_of_nonneg hs.1]; ring)
    (x := 1) ⟨zero_le_one, le_rfl⟩
  have hxΔ : x₀ + Δ = x := by rw [hΔ]; abel
  simp only [hg, one_smul, hxΔ] at hbound
  linarith

/-- **A function with a uniform first-order expansion is Lipschitz, and so is its derivative.** Let
`|f y - f x - f' x (y - x)| ≤ L (y - x)²` for all `x`, `y` in a bounded set `s`. Then `f` and `f'`
are bounded and Lipschitz on `s`, with one constant `b`. No differentiability is assumed. -/
theorem exists_forall_abs_le_mul_abs_sub_of_abs_sub_sub_le {f f' : ℝ → ℝ} {s : Set ℝ} {L : ℝ}
    (hs : Bornology.IsBounded s)
    (h : ∀ x ∈ s, ∀ y ∈ s, |f y - f x - f' x * (y - x)| ≤ L * (y - x) ^ 2) :
    ∃ b, (∀ x ∈ s, |f x| ≤ b ∧ |f' x| ≤ b) ∧
      ∀ x ∈ s, ∀ y ∈ s, |f y - f x| ≤ b * |y - x| ∧ |f' y - f' x| ≤ b * |y - x| := by
  rcases s.eq_empty_or_nonempty with rfl | ⟨z, hz⟩
  · exact ⟨0, by simp, by simp⟩
  obtain ⟨d, hd⟩ := Metric.isBounded_iff.1 hs
  have hd' (x) (hx : x ∈ s) (y) (hy : y ∈ s) : |y - x| ≤ |d| := (hd hy hx).trans (le_abs_self d)
  -- the expansions at `x` and at `y` bound the increment of `f'`
  have h1 (x) (hx : x ∈ s) (y) (hy : y ∈ s) : |f' y - f' x| ≤ 2 * |L| * |y - x| := by
    rcases eq_or_ne y x with rfl | hxy
    · simp
    refine le_of_mul_le_mul_right ?_ (abs_pos.2 (sub_ne_zero.2 hxy))
    calc |f' y - f' x| * |y - x|
        = |(f y - f x - f' x * (y - x)) + (f x - f y - f' y * (x - y))| := by
          rw [← abs_mul]; ring_nf
      _ ≤ L * (y - x) ^ 2 + L * (x - y) ^ 2 := (abs_add_le _ _).trans
          (add_le_add (h x hx y hy) (h y hy x hx))
      _ = 2 * L * |y - x| * |y - x| := by rw [mul_assoc, abs_mul_abs_self]; ring
      _ ≤ 2 * |L| * |y - x| * |y - x| := by gcongr; exact le_abs_self L
  have h2 (x) (hx : x ∈ s) : |f' x| ≤ |f' z| + 2 * |L| * |d| := by
    have h3 := (h1 z hz x hx).trans (mul_le_mul_of_nonneg_left (hd' z hz x hx) (by positivity))
    linarith [abs_sub_abs_le_abs_sub (f' x) (f' z)]
  set b₁ := |f' z| + 2 * |L| * |d|
  have hb₁ : 0 ≤ b₁ := by positivity
  have h3 (x) (hx : x ∈ s) (y) (hy : y ∈ s) : |f y - f x| ≤ (b₁ + |L| * |d|) * |y - x| :=
    calc |f y - f x| = |f' x * (y - x) + (f y - f x - f' x * (y - x))| := by ring_nf
      _ ≤ b₁ * |y - x| + |L| * |d| * |y - x| := (abs_add_le _ _).trans <| add_le_add
          ((abs_mul _ _).trans_le (by gcongr; exact h2 x hx)) <| (h x hx y hy).trans <| by
            rw [← sq_abs (y - x), sq, ← mul_assoc]
            exact mul_le_mul_of_nonneg_right (mul_le_mul (le_abs_self L) (hd' x hx y hy)
              (abs_nonneg _) (abs_nonneg _)) (abs_nonneg _)
      _ = _ := by ring
  have h4 (x) (hx : x ∈ s) : |f x| ≤ |f z| + (b₁ + |L| * |d|) * |d| := by
    have h5 := (h3 z hz x hx).trans (mul_le_mul_of_nonneg_left (hd' z hz x hx) (by positivity))
    linarith [abs_sub_abs_le_abs_sub (f x) (f z)]
  refine ⟨|f z| + (b₁ + |L| * |d|) * |d| + b₁ + |L| * |d| + 2 * |L|, fun x hx =>
    ⟨(h4 x hx).trans ?_, (h2 x hx).trans ?_⟩, fun x hx y hy =>
      ⟨(h3 x hx y hy).trans ?_, (h1 x hx y hy).trans ?_⟩⟩
  · linarith [show 0 ≤ |L| * |d| by positivity, abs_nonneg L]
  · linarith [show 0 ≤ (b₁ + |L| * |d|) * |d| by positivity, show 0 ≤ |L| * |d| by positivity,
      abs_nonneg L, abs_nonneg (f z)]
  · refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    linarith [show 0 ≤ (b₁ + |L| * |d|) * |d| by positivity, abs_nonneg L, abs_nonneg (f z)]
  · refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    linarith [show 0 ≤ (b₁ + |L| * |d|) * |d| by positivity, show 0 ≤ |L| * |d| by positivity,
      abs_nonneg (f z)]
