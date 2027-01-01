/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import TauCeti.Analysis.Convex.Bregman
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Functions with a jointly convex Bregman divergence

The Bregman divergence `D(x, y) = Φ x - Φ y - Φ'(y) (x - y)` of a convex function `Φ` is convex in
`x`. It need not be convex in the pair `(x, y)`. `HasJointlyConvexBregman Φ s` says that `Φ` is a
convex function on the closed convex set `s` for which it is. These are the functions whose
`Φ`-entropy `∫ Φ(f) dμ - Φ(∫ f dμ)` is subadditive on product spaces.

On the line, a function with `Φ'' > 0` has this property if `1 / Φ''` is concave
(`HasJointlyConvexBregman.of_concaveOn_inv`), which is how Boucheron, Lugosi and Massart define
their class `𝒞`. The definition used here needs no second derivative and makes sense in every
normed space.

## Main results

* `HasJointlyConvexBregman.of_concaveOn_inv`: the criterion on the line.
* `hasJointlyConvexBregman_norm_sq`: `‖x‖ ^ 2` on a real inner product space.
* `hasJointlyConvexBregman_mul_log`: `x * log x` on `[0, ∞)`.
* `hasJointlyConvexBregman_rpow`: `x ^ p` on `[0, ∞)`, for `1 ≤ p ≤ 2`.

## References

* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities*, Oxford University Press
  (2013), Section 14.1.
-/

public section

open Set Real TauCeti

/-- `Φ` is a continuous convex function on the closed convex set `s`, which has interior points,
continuously differentiable in the interior, and its Bregman divergence is convex as a function of
two variables there. -/
structure HasJointlyConvexBregman {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Φ : E → ℝ) (s : Set E) : Prop where
  isClosed : IsClosed s
  nonempty_interior : (interior s).Nonempty
  convexOn : ConvexOn ℝ s Φ
  continuousOn : ContinuousOn Φ s
  differentiableOn : DifferentiableOn ℝ Φ (interior s)
  continuousOn_fderiv : ContinuousOn (fderiv ℝ Φ) (interior s)
  convexOn_bregmanDiv :
    ConvexOn ℝ (interior s ×ˢ interior s) fun p => bregmanDiv Φ p.1 p.2

namespace HasJointlyConvexBregman

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {Φ : E → ℝ} {s : Set E}

theorem differentiableAt (h : HasJointlyConvexBregman Φ s) {y : E} (hy : y ∈ interior s) :
    DifferentiableAt ℝ Φ y :=
  h.differentiableOn.differentiableAt (isOpen_interior.mem_nhds hy)

theorem bregmanDiv_nonneg (h : HasJointlyConvexBregman Φ s) {x y : E} (hx : x ∈ s)
    (hy : y ∈ interior s) : 0 ≤ bregmanDiv Φ x y :=
  h.convexOn.bregmanDiv_nonneg hx (interior_subset hy) (h.differentiableAt hy)

theorem continuousOn_bregmanDiv (h : HasJointlyConvexBregman Φ s) :
    ContinuousOn (fun p : E × E => bregmanDiv Φ p.1 p.2) (s ×ˢ interior s) := by
  simp only [bregmanDiv_def]
  have h1 : MapsTo Prod.fst (s ×ˢ interior s) s := fun p hp => hp.1
  have h2 : MapsTo Prod.snd (s ×ˢ interior s) (interior s) := fun p hp => hp.2
  exact ((h.continuousOn.comp continuousOn_fst h1).sub
    (h.continuousOn.comp continuousOn_snd (h2.mono_right interior_subset))).sub
      ((h.continuousOn_fderiv.comp continuousOn_snd h2).clm_apply
        (continuousOn_fst.sub continuousOn_snd))

end HasJointlyConvexBregman

/-- A weighted Cauchy–Schwarz inequality for two terms. -/
private theorem sq_add_mul_le {a b P Q K u v : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hP : 0 < P)
    (hQ : 0 < Q) (hK : 0 < K) (h : a * P⁻¹ + b * Q⁻¹ ≤ K⁻¹) :
    (a * u + b * v) ^ 2 * K ≤ a * (u ^ 2 * P) + b * (v ^ 2 * Q) := by
  have h1 : (a * u + b * v) ^ 2 ≤
      (a * P⁻¹ + b * Q⁻¹) * (a * (u ^ 2 * P) + b * (v ^ 2 * Q)) := by
    have h2 : (a * P⁻¹ + b * Q⁻¹) * (a * (u ^ 2 * P) + b * (v ^ 2 * Q)) - (a * u + b * v) ^ 2 =
        a * b * (P * Q)⁻¹ * (u * P - v * Q) ^ 2 := by
      field_simp
      ring
    have h3 : 0 ≤ a * b * (P * Q)⁻¹ * (u * P - v * Q) ^ 2 := by positivity
    linarith
  have h4 : 0 ≤ a * (u ^ 2 * P) + b * (v ^ 2 * Q) := by positivity
  calc (a * u + b * v) ^ 2 * K ≤ K⁻¹ * (a * (u ^ 2 * P) + b * (v ^ 2 * Q)) * K :=
        mul_le_mul_of_nonneg_right (h1.trans (mul_le_mul_of_nonneg_right h h4)) hK.le
    _ = _ := by field_simp

/-- The Bregman divergence on the line, for a given derivative. -/
theorem HasDerivAt.bregmanDiv_eq {Φ : ℝ → ℝ} {d y : ℝ} (h : HasDerivAt Φ d y) (x : ℝ) :
    bregmanDiv Φ x y = Φ x - Φ y - d * (x - y) := by
  rw [bregmanDiv_def, h.hasFDerivAt.fderiv]
  simp [mul_comm]

/-- **A lower bound of the Bregman divergence on the line** by an increment of the derivative:
`(Φ'(m) - Φ'(y)) (y - u) ≤ D(u, m)` for every intermediate point `y`. -/
theorem ConvexOn.deriv_sub_mul_sub_le_bregmanDiv {Φ : ℝ → ℝ} {S : Set ℝ} (hΦ : ConvexOn ℝ S Φ)
    {u y m : ℝ} (hu : u ∈ S) (hy : y ∈ S) (hm : m ∈ S) (hdy : DifferentiableAt ℝ Φ y)
    (hdm : DifferentiableAt ℝ Φ m) :
    (deriv Φ m - deriv Φ y) * (y - u) ≤ bregmanDiv Φ u m := by
  have h1 := hΦ.bregmanDiv_nonneg hu hy hdy
  have h2 := hΦ.bregmanDiv_nonneg hy hm hdm
  rw [hdy.hasDerivAt.bregmanDiv_eq] at h1
  rw [hdm.hasDerivAt.bregmanDiv_eq] at h2 ⊢
  linarith only [h1, h2]

section Line

variable {Φ Φ' Φ'' : ℝ → ℝ} {S : Set ℝ}

/-- The derivative of the Bregman divergence when the second point moves away from the first one on
a line. -/
private theorem hasDerivAt_bregman_segment (h1 : ∀ x ∈ S, HasDerivAt Φ (Φ' x) x)
    (h2 : ∀ x ∈ S, HasDerivAt Φ' (Φ'' x) x) {z d t : ℝ} (hz : z + t * d ∈ S) :
    HasDerivAt (fun t => Φ z - Φ (z + t * d) - Φ' (z + t * d) * (z - (z + t * d)))
      (t * (d ^ 2 * Φ'' (z + t * d))) t := by
  have h0 : HasDerivAt (fun t => z + t * d) d t := by
    simpa using ((hasDerivAt_id t).mul_const d).const_add z
  have h3 := ((h1 _ hz).comp t h0).const_sub (Φ z)
  have h4 := ((h2 _ hz).comp t h0).mul (h0.const_sub z)
  refine (h3.sub h4).congr_deriv ?_
  simp only [Function.comp_apply]
  ring

/-- **The Bregman divergence is jointly convex** on an interval where `Φ'' > 0` and `1 / Φ''` is
concave. -/
theorem convexOn_bregmanDiv_of_concaveOn_inv (hS : Convex ℝ S)
    (h1 : ∀ x ∈ S, HasDerivAt Φ (Φ' x) x) (h2 : ∀ x ∈ S, HasDerivAt Φ' (Φ'' x) x)
    (hpos : ∀ x ∈ S, 0 < Φ'' x) (hconc : ConcaveOn ℝ S fun x => (Φ'' x)⁻¹) :
    ConvexOn ℝ (S ×ˢ S) fun p => bregmanDiv Φ p.1 p.2 := by
  refine ⟨hS.prod hS, fun p hp q hq a b ha hb hab => ?_⟩
  set r := a • p + b • q
  have hr : r ∈ S ×ˢ S := hS.prod hS hp hq ha hb hab
  -- Move the second point of each pair from the first point to its place.
  let G (p : ℝ × ℝ) (t : ℝ) : ℝ := Φ p.1 - Φ (p.1 + t * (p.2 - p.1)) -
    Φ' (p.1 + t * (p.2 - p.1)) * (p.1 - (p.1 + t * (p.2 - p.1)))
  have hmem {p : ℝ × ℝ} (hp : p ∈ S ×ˢ S) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
      p.1 + t * (p.2 - p.1) ∈ S := hS.add_smul_sub_mem hp.1 hp.2 ht
  have hG {p : ℝ × ℝ} (hp : p ∈ S ×ˢ S) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :=
    hasDerivAt_bregman_segment h1 h2 (hmem hp ht)
  have hG1 {p : ℝ × ℝ} (hp : p ∈ S ×ˢ S) : bregmanDiv Φ p.1 p.2 = G p 1 := by
    simp only [G, (h1 _ hp.2).bregmanDiv_eq, one_mul, add_sub_cancel]
  have hd {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :=
    (((hG hp ht).const_mul a).add ((hG hq ht).const_mul b)).sub (hG hr ht)
  have hmono : MonotoneOn (fun t => a * G p t + b * G q t - G r t) (Icc 0 1) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 1)
      (fun t ht => (hd ht).continuousAt.continuousWithinAt)
      (fun t ht => (hd (interior_subset ht)).hasDerivWithinAt) fun t ht => ?_
    have ht' := interior_subset ht
    have hpt := hmem hp ht'
    have hqt := hmem hq ht'
    have hrt : r.1 + t * (r.2 - r.1) =
        a * (p.1 + t * (p.2 - p.1)) + b * (q.1 + t * (q.2 - q.1)) := by
      simp only [r, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring
    have hrd : r.2 - r.1 = a * (p.2 - p.1) + b * (q.2 - q.1) := by
      simp only [r, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring
    have h := sq_add_mul_le (u := p.2 - p.1) (v := q.2 - q.1) ha hb (hpos _ hpt) (hpos _ hqt)
      (hpos _ (hmem hr ht')) (by rw [hrt]; exact hconc.2 hpt hqt ha hb hab)
    rw [← hrd] at h
    have := mul_le_mul_of_nonneg_left h ht'.1
    linarith
  have h01 := hmono (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) zero_le_one
  have h0 : a * G p 0 + b * G q 0 - G r 0 = 0 := by simp [G]
  simp only [h0] at h01
  simp only [smul_eq_mul, hG1 hp, hG1 hq, hG1 hr]
  linarith

/-- **The criterion on the line** (Boucheron, Lugosi and Massart, Section 14.1): a continuous
function on a closed interval with `Φ'' > 0` and `1 / Φ''` concave in the interior has a jointly
convex Bregman divergence. -/
theorem HasJointlyConvexBregman.of_concaveOn_inv {s : Set ℝ} (hs : IsClosed s)
    (hsc : Convex ℝ s) (hne : (interior s).Nonempty) (hc : ContinuousOn Φ s)
    (h1 : ∀ x ∈ interior s, HasDerivAt Φ (Φ' x) x)
    (h2 : ∀ x ∈ interior s, HasDerivAt Φ' (Φ'' x) x) (hpos : ∀ x ∈ interior s, 0 < Φ'' x)
    (hconc : ConcaveOn ℝ (interior s) fun x => (Φ'' x)⁻¹) : HasJointlyConvexBregman Φ s where
  isClosed := hs
  nonempty_interior := hne
  convexOn := convexOn_of_hasDerivWithinAt2_nonneg hsc hc (fun x hx => (h1 x hx).hasDerivWithinAt)
    (fun x hx => (h2 x hx).hasDerivWithinAt) fun x hx => (hpos x hx).le
  continuousOn := hc
  differentiableOn x hx := (h1 x hx).differentiableAt.differentiableWithinAt
  continuousOn_fderiv := by
    have h (x) (hx : x ∈ interior s) : ContinuousAt (deriv Φ) x :=
      (h2 x hx).continuousAt.congr <| (isOpen_interior.eventually_mem hx).mono fun y hy =>
        (h1 y hy).deriv.symm
    have he : fderiv ℝ Φ = fun x => deriv Φ x • (1 : ℝ →L[ℝ] ℝ) := by
      ext x
      simp
    rw [he]
    exact fun x hx => ((h x hx).smul continuousAt_const).continuousWithinAt
  convexOn_bregmanDiv := convexOn_bregmanDiv_of_concaveOn_inv hsc.interior h1 h2 hpos hconc

end Line

/-- The square of the norm of a real inner product space: its `Φ`-entropy is the variance. -/
theorem hasJointlyConvexBregman_norm_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] : HasJointlyConvexBregman (fun x : E => ‖x‖ ^ 2) univ where
  isClosed := isClosed_univ
  nonempty_interior := by simp
  convexOn := convexOn_univ_norm.pow (fun x _ => norm_nonneg x) 2
  continuousOn := by fun_prop
  differentiableOn := (contDiff_norm_sq ℝ (n := 1)).differentiable one_ne_zero |>.differentiableOn
  continuousOn_fderiv :=
    ((contDiff_norm_sq ℝ (n := 1)).continuous_fderiv one_ne_zero).continuousOn
  convexOn_bregmanDiv := by
    simp only [interior_univ, univ_prod_univ, bregmanDiv_norm_sq]
    exact (convexOn_univ_norm.pow (fun x _ => norm_nonneg x) 2).comp_linearMap
      (LinearMap.fst ℝ E E - LinearMap.snd ℝ E E)

/-- The function `x * log x` on `[0, ∞)`: its `Φ`-entropy is the entropy. -/
theorem hasJointlyConvexBregman_mul_log :
    HasJointlyConvexBregman (fun x : ℝ => x * log x) (Ici 0) := by
  have hi : interior (Ici (0 : ℝ)) = Ioi 0 := interior_Ici
  refine .of_concaveOn_inv (Φ' := fun x => log x + 1) (Φ'' := fun x => x⁻¹) isClosed_Ici
    (convex_Ici 0) (by simp) continuous_mul_log.continuousOn ?_ ?_ ?_ ?_ <;> rw [hi]
  · exact fun x hx => hasDerivAt_mul_log (ne_of_gt hx)
  · exact fun x hx => (hasDerivAt_log (ne_of_gt hx)).add_const 1
  · exact fun x hx => inv_pos.2 hx
  · simp only [inv_inv]
    exact concaveOn_id (convex_Ioi 0)

/-- The power `x ^ p` on `[0, ∞)` for `1 ≤ p ≤ 2`. -/
theorem hasJointlyConvexBregman_rpow {p : ℝ} (h1 : 1 ≤ p) (h2 : p ≤ 2) :
    HasJointlyConvexBregman (fun x : ℝ => x ^ p) (Ici 0) := by
  have hi : interior (Ici (0 : ℝ)) = Ioi 0 := interior_Ici
  rcases h1.eq_or_lt with rfl | h1
  · simp only [rpow_one]
    have hd : fderiv ℝ (fun x : ℝ => x) = fun _ => .id ℝ ℝ := funext fun x => fderiv_fun_id
    exact ⟨isClosed_Ici, by simp, convexOn_id (convex_Ici 0), continuousOn_id,
      differentiableOn_id, by rw [hd]; exact continuousOn_const,
      by simpa [bregmanDiv_def] using convexOn_const 0 ((convex_Ioi 0).prod (convex_Ioi 0))⟩
  have hp : 0 < p * (p - 1) := mul_pos (by linarith) (by linarith)
  refine .of_concaveOn_inv (Φ' := fun x => p * x ^ (p - 1))
    (Φ'' := fun x => p * (p - 1) * x ^ (p - 2)) isClosed_Ici (convex_Ici 0) (by simp)
    (continuousOn_id.rpow_const fun _ _ => .inr (by linarith)) ?_ ?_ ?_ ?_ <;> rw [hi]
  · exact fun x hx => hasDerivAt_rpow_const (.inl (ne_of_gt hx))
  · intro x hx
    convert (hasDerivAt_rpow_const (p := p - 1) (.inl (ne_of_gt hx))).const_mul p using 1
    ring_nf
  · exact fun x hx => mul_pos hp (rpow_pos_of_pos hx _)
  · have h := ((concaveOn_rpow (p := 2 - p) (by linarith) (by linarith)).subset
      Ioi_subset_Ici_self (convex_Ioi 0)).smul (inv_pos.2 hp).le
    refine h.congr fun x hx => ?_
    simp only [smul_eq_mul, mul_inv]
    rw [← rpow_neg (le_of_lt hx), neg_sub]
