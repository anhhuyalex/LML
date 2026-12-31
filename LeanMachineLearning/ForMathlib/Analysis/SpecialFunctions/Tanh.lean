/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.Hyperbolic
public import TauCeti.Analysis.SpecialFunctions.Hyperbolic
import TauCeti.Analysis.SpecialFunctions.Artanh

/-!
# Continuity and derivatives of `Real.tanh`

This file provides continuity and derivative identities for `Real.tanh` and `Real.tanh ^ 2`,
together with second derivative bounds for the fixed-point analysis of the Sherrington-Kirkpatrick
model (Talagrand Section 1.7). `Real.convexOn_log_cosh` and `Real.abs_log_cosh_sub_log_cosh_le`
(convexity and the Lipschitz constant `1` of `log cosh`) are used for Lemma 4.5.1.
-/

@[expose] public section

open Set

namespace Real

/-- `x ↦ log (cosh x)` is continuous, since `cosh` is positive. -/
@[fun_prop]
theorem continuous_log_cosh : Continuous fun x => Real.log (Real.cosh x) :=
  continuous_cosh.log fun x => (cosh_pos x).ne'

/-- Composition form of `Real.continuous_log_cosh`, for `fun_prop`. -/
@[fun_prop]
theorem _root_.Continuous.log_cosh {α : Type*} [TopologicalSpace α] {f : α → ℝ}
    (hf : Continuous f) : Continuous fun x => Real.log (Real.cosh (f x)) :=
  continuous_log_cosh.comp hf

/-- The derivative of `Real.tanh` is `1 - tanh² x`. -/
theorem hasDerivAt_tanh_one_sub_sq (x : ℝ) : HasDerivAt Real.tanh (1 - Real.tanh x ^ 2) x := by
  have h := (Real.hasDerivAt_sinh x).div (Real.hasDerivAt_cosh x) (Real.cosh_pos x).ne'
  have heq : Real.tanh = Real.sinh / Real.cosh := by
    ext y; exact Real.tanh_eq_sinh_div_cosh y
  rw [heq]
  have h_id : (Real.cosh x * Real.cosh x - Real.sinh x * Real.sinh x) / Real.cosh x ^ 2 =
      1 - (Real.sinh x / Real.cosh x) ^ 2 := by
    have hc : Real.cosh x ≠ 0 := (Real.cosh_pos x).ne'
    have hcs : Real.cosh x * Real.cosh x - Real.sinh x * Real.sinh x = 1 := by
      calc Real.cosh x * Real.cosh x - Real.sinh x * Real.sinh x
        _ = Real.cosh x ^ 2 - Real.sinh x ^ 2 := by ring
        _ = 1 := Real.cosh_sq_sub_sinh_sq x
    rw [hcs, div_pow]
    field_simp
    rw [(Real.cosh_sq_sub_sinh_sq x).symm]
  rwa [h_id] at h

/-- `log (2 cosh x) = log 2 + log cosh x`. -/
theorem log_two_mul_cosh (x : ℝ) :
    Real.log (2 * Real.cosh x) = Real.log 2 + Real.log (Real.cosh x) :=
  Real.log_mul two_ne_zero (Real.cosh_pos x).ne'

/-- The derivative of `x ↦ log (2 cosh x)` is `tanh x`. -/
theorem hasDerivAt_log_two_mul_cosh (x : ℝ) :
    HasDerivAt (fun y => Real.log (2 * Real.cosh y)) (Real.tanh x) x := by
  simpa only [Real.log_two_mul_cosh] using (Real.hasDerivAt_log_cosh x).const_add (Real.log 2)

/-- `0 ≤ log (cosh x)`. -/
theorem log_cosh_nonneg (x : ℝ) : 0 ≤ Real.log (Real.cosh x) :=
  Real.log_nonneg (Real.one_le_cosh x)

/-- `|log (cosh x)| ≤ |x|`. -/
theorem abs_log_cosh_le_abs (x : ℝ) : |Real.log (Real.cosh x)| ≤ |x| := by
  rw [abs_of_nonneg (log_cosh_nonneg x)]
  exact log_cosh_le_abs x

/-- `0 ≤ 1 - tanh² x ≤ 1`, the second derivative of `log cosh`. -/
theorem abs_one_sub_tanh_sq_le (x : ℝ) : |1 - Real.tanh x ^ 2| ≤ 1 := by
  rw [abs_of_nonneg (by linarith [Real.tanh_sq_lt_one x])]
  linarith [sq_nonneg (Real.tanh x)]

/-- The factor `(1 - tanh² y)²` does not increase the absolute value of a number. -/
theorem abs_one_sub_tanh_sq_sq_mul_le {c K : ℝ} (hc : |c| ≤ K) (y : ℝ) :
    |(1 - Real.tanh y ^ 2) ^ 2 * c| ≤ K := by
  have h1 := Real.tanh_sq_lt_one y
  rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
  exact (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ (by linarith)
    (by linarith [sq_nonneg (Real.tanh y)]))).trans hc

/-- The function `(1 - tanh²)²`, the squared derivative of `tanh`, is at most `1`. -/
theorem abs_one_sub_tanh_sq_sq_le (y : ℝ) : |(1 - Real.tanh y ^ 2) ^ 2| ≤ 1 := by
  simpa using abs_one_sub_tanh_sq_sq_mul_le (c := 1) (K := 1) (by simp) y

/-- The derivative of `x ↦ tanh² x` is `2 tanh x (1 - tanh² x)`. -/
theorem hasDerivAt_tanh_sq (x : ℝ) :
    HasDerivAt (fun y => Real.tanh y ^ 2) (2 * Real.tanh x * (1 - Real.tanh x ^ 2)) x := by
  have h : HasDerivAt (fun y => (Real.tanh y) ^ 2)
      (2 * Real.tanh x ^ (2 - 1) * (1 - Real.tanh x ^ 2)) x :=
    (hasDerivAt_tanh_one_sub_sq x).pow 2
  have h_eq : 2 * Real.tanh x ^ (2 - 1) * (1 - Real.tanh x ^ 2) =
      2 * Real.tanh x * (1 - Real.tanh x ^ 2) := by
    simp only [Nat.reduceSub, pow_one]
  exact h_eq ▸ h

/-- The derivative of `x ↦ 2 tanh x (1 - tanh² x)` is `2 (1 - tanh² x) (1 - 3 tanh² x)`. -/
theorem hasDerivAt_tanh_sq_deriv (x : ℝ) :
    HasDerivAt (fun y => 2 * Real.tanh y * (1 - Real.tanh y ^ 2))
      (2 * (1 - Real.tanh x ^ 2) * (1 - 3 * Real.tanh x ^ 2)) x := by
  have h1 : HasDerivAt (fun y => 2 * Real.tanh y) (2 * (1 - Real.tanh x ^ 2)) x :=
    (hasDerivAt_tanh_one_sub_sq x).const_mul 2
  have h2 : HasDerivAt (fun y => 1 - Real.tanh y ^ 2)
      (- (2 * Real.tanh x * (1 - Real.tanh x ^ 2))) x := by
    have hsub := (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_tanh_sq x)
    rw [zero_sub] at hsub
    exact hsub
  have hprod := h1.mul h2
  have hid : 2 * (1 - Real.tanh x ^ 2) * (1 - Real.tanh x ^ 2) +
      2 * Real.tanh x * (- (2 * Real.tanh x * (1 - Real.tanh x ^ 2))) =
      2 * (1 - Real.tanh x ^ 2) * (1 - 3 * Real.tanh x ^ 2) := by
    ring
  exact hid ▸ hprod

/-- The second derivative of `tanh²` is bounded by 2 in absolute value. -/
theorem abs_tanh_sq_second_deriv_le (x : ℝ) :
    |2 * (1 - Real.tanh x ^ 2) * (1 - 3 * Real.tanh x ^ 2)| ≤ 2 := by
  set u := Real.tanh x ^ 2
  have hu0 : 0 ≤ u := sq_nonneg _
  have hu1 : u < 1 := Real.tanh_sq_lt_one x
  rw [abs_le]
  constructor
  · nlinarith
  · nlinarith

/-- The first derivative of `tanh²` is bounded by 2 in absolute value. -/
theorem abs_deriv_tanh_sq_le (x : ℝ) : |2 * Real.tanh x * (1 - Real.tanh x ^ 2)| ≤ 2 := by
  have ht : |Real.tanh x| ≤ 1 := (Real.abs_tanh_lt_one x).le
  have hu1 : Real.tanh x ^ 2 ≤ 1 := (Real.tanh_sq_lt_one x).le
  have hpos : 0 ≤ 1 - Real.tanh x ^ 2 := by linarith
  rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2), abs_of_nonneg hpos]
  nlinarith

/-- The smooth truncations `tanh (s a) / s` of `a` converge to `a` as `s ↓ 0`. -/
theorem tendsto_inv_mul_tanh_mul (a : ℝ) :
    Filter.Tendsto (fun s : ℝ => s⁻¹ * Real.tanh (s * a)) (nhdsWithin 0 (Set.Ioi 0)) (nhds a) := by
  have h : HasDerivAt (fun s : ℝ => Real.tanh (s * a)) a 0 := by
    simpa [Function.comp_def] using (Real.hasDerivAt_tanh_one_sub_sq (0 * a)).comp (0 : ℝ)
      ((hasDerivAt_id (0 : ℝ)).mul_const a)
  simpa using h.tendsto_slope_zero_right

/-- `|tanh x| ≤ |x|`. -/
theorem abs_tanh_le_abs (x : ℝ) : |Real.tanh x| ≤ |x| := by
  simpa using abs_tanh_sub_tanh_le x 0

/-- `tanh (h + x) + tanh (h - x) = 2 sinh (2 h) / (cosh (2 h) + cosh (2 x))`. -/
theorem tanh_add_tanh_sub (h x : ℝ) :
    Real.tanh (h + x) + Real.tanh (h - x) =
      2 * Real.sinh (2 * h) / (Real.cosh (2 * h) + Real.cosh (2 * x)) := by
  have h1 := Real.cosh_pos (h + x)
  have h2 := Real.cosh_pos (h - x)
  have hsum : Real.sinh (h + x) * Real.cosh (h - x) + Real.cosh (h + x) * Real.sinh (h - x) =
      Real.sinh (2 * h) := by
    rw [← Real.sinh_add]; ring_nf
  have hprod : Real.cosh (h + x) * Real.cosh (h - x) =
      (Real.cosh (2 * h) + Real.cosh (2 * x)) / 2 := by
    rw [Real.cosh_mul_cosh]; ring_nf
  simp only [Real.tanh_eq_sinh_div_cosh]
  rw [div_add_div _ _ h1.ne' h2.ne', hsum, hprod]
  field_simp

/-- `tanh' = 1 - tanh²`. -/
theorem deriv_tanh_eq : deriv Real.tanh = fun y => 1 - Real.tanh y ^ 2 :=
  funext fun y => (Real.hasDerivAt_tanh_one_sub_sq y).deriv

/-- The second derivative `1 - tanh² x` of `log cosh` is decreasing on `[0, ∞)`. -/
theorem antitoneOn_deriv_deriv_log_cosh :
    AntitoneOn (deriv (deriv fun x : ℝ => Real.log (Real.cosh x))) (Ici 0) := by
  rw [Real.deriv_log_cosh, Real.deriv_tanh_eq]
  intro x hx y hy hxy
  have := Real.tanh_nonneg_iff.2 hx
  have := Real.tanh_strictMono.monotone hxy
  dsimp only
  gcongr

/-- `tanh x ≠ 0` for `x ≠ 0`. -/
theorem tanh_ne_zero {x : ℝ} (hx : x ≠ 0) : Real.tanh x ≠ 0 := by
  simpa using Real.tanh_strictMono.injective.ne hx

/-- `tanh'' y = -2 tanh y (1 - tanh² y)`. -/
theorem hasDerivAt_deriv_tanh (y : ℝ) :
    HasDerivAt (deriv Real.tanh) (-(2 * Real.tanh y * (1 - Real.tanh y ^ 2))) y := by
  rw [deriv_tanh_eq]
  have hsub := (hasDerivAt_const y (1 : ℝ)).sub (Real.hasDerivAt_tanh_sq y)
  rw [zero_sub] at hsub
  exact hsub

/-- `tanh'' < 0` on `(0, ∞)`. -/
theorem neg_two_mul_tanh_mul_lt_zero {y : ℝ} (hy : 0 < y) :
    -(2 * Real.tanh y * (1 - Real.tanh y ^ 2)) < 0 := by
  have ht : 0 < Real.tanh y := by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_pos (Real.sinh_pos_iff.2 hy) (Real.cosh_pos y)
  have := Real.tanh_sq_lt_one y
  nlinarith only [ht, this]

/-- The tangent line of `log cosh` at `x` lies below the graph. -/
theorem log_cosh_add_tanh_mul_sub_le_log_cosh (x y : ℝ) :
    Real.log (Real.cosh x) + Real.tanh x * (y - x) ≤ Real.log (Real.cosh y) := by
  set u : ℝ → ℝ := fun t => Real.log (Real.cosh t) - Real.tanh x * t with hu
  have hd : ∀ t, HasDerivAt u (Real.tanh t - Real.tanh x) t := fun t => by
    have h1 : HasDerivAt (fun t => Real.tanh x * t) (Real.tanh x) t := by
      simpa using (hasDerivAt_id t).const_mul (Real.tanh x)
    exact (hasDerivAt_log_cosh t).sub h1
  have hcont : Continuous u := continuous_iff_continuousAt.2 fun t => (hd t).continuousAt
  have key : u x ≤ u y := by
    rcases le_total x y with hxy | hxy
    · refine monotoneOn_of_deriv_nonneg (convex_Ici x) hcont.continuousOn
        (fun t _ => (hd t).differentiableAt.differentiableWithinAt) (fun t ht => ?_)
        (mem_Ici.2 le_rfl) (mem_Ici.2 hxy) hxy
      rw [(hd t).deriv, sub_nonneg]
      exact tanh_strictMono.monotone (interior_Ici (a := x) ▸ ht).le
    · refine antitoneOn_of_deriv_nonpos (convex_Iic x) hcont.continuousOn
        (fun t _ => (hd t).differentiableAt.differentiableWithinAt) (fun t ht => ?_)
        (mem_Iic.2 hxy) (mem_Iic.2 le_rfl) hxy
      rw [(hd t).deriv, sub_nonpos]
      exact tanh_strictMono.monotone (interior_Iic (a := x) ▸ ht).le
  simp only [hu] at key
  linarith

/-- `log cosh x ≤ x tanh x`: the tangent line of `log cosh` at `x` is at most `0` at `0`. -/
theorem log_cosh_le_mul_tanh (x : ℝ) : Real.log (Real.cosh x) ≤ x * Real.tanh x := by
  have h := log_cosh_add_tanh_mul_sub_le_log_cosh x 0
  simp only [Real.cosh_zero, Real.log_one] at h
  linarith

/-- `x tanh x` differs from `|x|` by at most `log 2`. -/
theorem abs_sub_log_two_le_mul_tanh (x : ℝ) : |x| - Real.log 2 ≤ x * Real.tanh x :=
  (abs_sub_log_two_le_log_cosh x).trans (log_cosh_le_mul_tanh x)

/-- `|tanh|` is an increasing function of the absolute value. -/
theorem abs_tanh_le_abs_tanh {x y : ℝ} : |Real.tanh x| ≤ |Real.tanh y| ↔ |x| ≤ |y| := by
  rw [abs_tanh, abs_tanh, tanh_strictMono.le_iff_le]

/-- `|tanh|` is a strictly increasing function of the absolute value. -/
theorem abs_tanh_lt_abs_tanh {x y : ℝ} : |Real.tanh x| < |Real.tanh y| ↔ |x| < |y| := by
  rw [abs_tanh, abs_tanh, tanh_strictMono.lt_iff_lt]

/-- `|tanh x| < |x|` for `x ≠ 0`. -/
theorem abs_tanh_lt_abs {x : ℝ} (hx : x ≠ 0) : |Real.tanh x| < |x| := by
  have h := Real.self_lt_artanh (Real.tanh_pos_iff.2 (abs_pos.2 hx)) (Real.tanh_lt_one _)
  rwa [Real.artanh_tanh, ← abs_tanh] at h

/-- `|tanh² x| ≤ 1`, the form used to dominate `tanh²` in integrals. -/
theorem abs_tanh_sq_le_one (x : ℝ) : |Real.tanh x ^ 2| ≤ 1 := by
  rw [abs_of_nonneg (sq_nonneg _)]
  exact (Real.tanh_sq_lt_one x).le

/-- **`log cosh` is convex** (its derivative `tanh` is increasing). -/
theorem convexOn_log_cosh : ConvexOn ℝ univ fun x => Real.log (Real.cosh x) := by
  refine Monotone.convexOn_univ_of_deriv (fun x => (hasDerivAt_log_cosh x).differentiableAt) ?_
  rw [deriv_log_cosh]
  exact tanh_strictMono.monotone

/-- `log (1 + exp (-2 x))` is the difference between `log (2 cosh x)` and `x`. -/
theorem log_one_add_exp_neg_two_mul (x : ℝ) :
    log (1 + exp (-(2 * x))) = log (2 * cosh x) - x := by
  have h : 2 * cosh x = exp x * (1 + exp (-(2 * x))) := by
    rw [cosh_eq, mul_one_add, ← exp_add, show x + -(2 * x) = -x by ring]
    ring
  rw [h, log_mul (exp_pos _).ne' (by positivity), log_exp, add_sub_cancel_left]

/-- `|x| ≤ log (2 cosh x)`. -/
theorem abs_le_log_two_mul_cosh (x : ℝ) : |x| ≤ Real.log (2 * Real.cosh x) := by
  have h2 : 0 < 2 * Real.cosh x := mul_pos two_pos (Real.cosh_pos x)
  rw [Real.le_log_iff_exp_le h2, Real.cosh_eq]
  have h3 := Real.exp_pos x
  have h4 := Real.exp_pos (-x)
  rcases abs_cases x with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> linarith

/-- The tangent line of `log (2 cosh)` at `x` lies below the graph. -/
theorem log_two_mul_cosh_add_tanh_mul_sub_le (x y : ℝ) :
    Real.log (2 * Real.cosh x) + Real.tanh x * (y - x) ≤ Real.log (2 * Real.cosh y) := by
  simp only [Real.log_two_mul_cosh]
  linarith [Real.log_cosh_add_tanh_mul_sub_le_log_cosh x y]

/-- `log (2 cosh)` is `1`-Lipschitz. -/
theorem abs_log_two_mul_cosh_sub_le (x y : ℝ) :
    |Real.log (2 * Real.cosh x) - Real.log (2 * Real.cosh y)| ≤ |x - y| := by
  have key (x y : ℝ) : Real.log (2 * Real.cosh x) - Real.log (2 * Real.cosh y) ≤ |x - y| := by
    have h : |Real.tanh x * (x - y)| ≤ |x - y| := by
      rw [abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) (Real.abs_tanh_lt_one x).le
    linarith [log_two_mul_cosh_add_tanh_mul_sub_le x y, le_abs_self (Real.tanh x * (x - y))]
  exact abs_sub_le_iff.2 ⟨key x y, abs_sub_comm x y ▸ key y x⟩

/-- `log (2 cosh)` is `1`-Lipschitz, as a statement about the function. -/
theorem lipschitzWith_log_two_mul_cosh :
    LipschitzWith 1 fun x : ℝ => Real.log (2 * Real.cosh x) :=
  .of_dist_le_mul fun x y => by simpa [Real.dist_eq] using abs_log_two_mul_cosh_sub_le x y

/-- Translates of `log (2 cosh)` are `1`-Lipschitz. -/
theorem lipschitzWith_log_two_mul_cosh_add (v : ℝ) :
    LipschitzWith 1 fun x : ℝ => Real.log (2 * Real.cosh (x + v)) :=
  .of_dist_le_mul fun x y => by
    simpa [Real.dist_eq] using abs_log_two_mul_cosh_sub_le (x + v) (y + v)

/-- The function `log cosh` has the Lipschitz constant `1`. -/
theorem lipschitzWith_log_cosh : LipschitzWith 1 fun x => Real.log (Real.cosh x) := by
  have e : (fun x => Real.log (Real.cosh x)) = fun x => Real.log (2 * Real.cosh x) - Real.log 2 :=
    funext fun x => by rw [Real.log_mul two_ne_zero (Real.cosh_pos x).ne']; ring
  rw [e]
  exact .of_dist_le_mul fun x y => by
    simpa using lipschitzWith_log_two_mul_cosh.dist_le_mul x y

theorem continuous_log_two_mul_cosh : Continuous fun x : ℝ => Real.log (2 * Real.cosh x) :=
  (continuous_const.mul Real.continuous_cosh).log fun x => (mul_pos two_pos (Real.cosh_pos x)).ne'

/-- `0 ≤ log (2 cosh x) ≤ log 2 + |x|`. -/
theorem abs_log_two_mul_cosh_le (x : ℝ) : |Real.log (2 * Real.cosh x)| ≤ Real.log 2 + |x| := by
  have h0 : 0 ≤ Real.log (2 * Real.cosh x) := by
    rw [Real.log_two_mul_cosh]
    exact add_nonneg (Real.log_nonneg one_le_two) (Real.log_cosh_nonneg x)
  rw [abs_of_nonneg h0, Real.log_two_mul_cosh]
  exact by linarith [Real.log_cosh_le_abs x]

/-- `cosh J + p * sinh J > 0` for `|p| ≤ 1`. -/
theorem cosh_add_mul_sinh_pos {p : ℝ} (hp : |p| ≤ 1) (J : ℝ) : 0 < cosh J + p * sinh J := by
  have h : cosh J + p * sinh J = (1 + p) / 2 * Real.exp J + (1 - p) / 2 * Real.exp (-J) := by
    rw [cosh_eq, sinh_eq]; ring
  have hp' := abs_le.1 hp
  have h1 : Real.exp (-|J|) ≤ Real.exp J := exp_le_exp.2 (neg_abs_le J)
  have h2 : Real.exp (-|J|) ≤ Real.exp (-J) := exp_le_exp.2 (neg_le_neg (le_abs_self J))
  rw [h]
  have hlow : Real.exp (-|J|) ≤ (1 + p) / 2 * Real.exp J + (1 - p) / 2 * Real.exp (-J) := by
    nlinarith [mul_le_mul_of_nonneg_left h1 (show 0 ≤ (1 + p) / 2 by linarith),
      mul_le_mul_of_nonneg_left h2 (show 0 ≤ (1 - p) / 2 by linarith)]
  exact (exp_pos _).trans_le hlow

/-- The partition function of a link, `cosh J + p sinh J` with `|p| ≤ 1`, has a logarithm
bounded by `|J|`. -/
theorem abs_log_cosh_add_mul_sinh_le {p : ℝ} (hp : |p| ≤ 1) (J : ℝ) :
    |log (cosh J + p * sinh J)| ≤ |J| := by
  have hp' := abs_le.1 hp
  have h : cosh J + p * sinh J = (1 + p) / 2 * Real.exp J + (1 - p) / 2 * Real.exp (-J) := by
    rw [cosh_eq, sinh_eq]
    ring
  have h1 : Real.exp (-|J|) ≤ Real.exp J := exp_le_exp.2 (neg_abs_le J)
  have h2 : Real.exp (-|J|) ≤ Real.exp (-J) := exp_le_exp.2 (neg_le_neg (le_abs_self J))
  have h3 : Real.exp J ≤ Real.exp |J| := exp_le_exp.2 (le_abs_self J)
  have h4 : Real.exp (-J) ≤ Real.exp |J| := exp_le_exp.2 (neg_le_abs J)
  have ha : 0 ≤ (1 + p) / 2 := by linarith
  have hb : 0 ≤ (1 - p) / 2 := by linarith
  have hlow : Real.exp (-|J|) ≤ cosh J + p * sinh J := by
    rw [h]
    nlinarith [mul_le_mul_of_nonneg_left h1 ha, mul_le_mul_of_nonneg_left h2 hb]
  have hup : cosh J + p * sinh J ≤ Real.exp |J| := by
    rw [h]
    nlinarith [mul_le_mul_of_nonneg_left h3 ha, mul_le_mul_of_nonneg_left h4 hb]
  exact abs_le.2 ⟨(le_log_iff_exp_le (cosh_add_mul_sinh_pos hp J)).2 hlow,
    (log_le_iff_le_exp (cosh_add_mul_sinh_pos hp J)).2 hup⟩

/-- `cosh J + p sinh J = cosh J (1 + p tanh J)`. -/
theorem cosh_add_mul_sinh (J p : ℝ) : cosh J + p * sinh J = cosh J * (1 + p * tanh J) := by
  have := (cosh_pos J).ne'
  rw [tanh_eq_sinh_div_cosh]
  field_simp

/-- **The zero-temperature limit of `log cosh`**: `log (cosh (β x(β))) / β → |a|` as `β → ∞`
when `x(β) → a`. -/
theorem tendsto_log_cosh_mul_div_atTop {x : ℝ → ℝ} {a : ℝ}
    (hx : Filter.Tendsto x Filter.atTop (nhds a)) :
    Filter.Tendsto (fun β => Real.log (Real.cosh (β * x β)) / β) Filter.atTop (nhds |a|) := by
  have hlow : Filter.Tendsto (fun β => |x β| - Real.log 2 / β) Filter.atTop (nhds |a|) := by
    simpa using hx.abs.sub (Filter.Tendsto.const_div_atTop Filter.tendsto_id (Real.log 2))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hx.abs ?_ ?_
  all_goals
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with β hβ
    have habs : |β * x β| = β * |x β| := by rw [abs_mul, abs_of_pos hβ]
  · have h := abs_le_log_two_mul_cosh (β * x β)
    rw [log_two_mul_cosh, habs] at h
    rw [le_div_iff₀ hβ, sub_mul, div_mul_cancel₀ _ hβ.ne']
    linarith
  · rw [div_le_iff₀ hβ, mul_comm |x β|, ← habs]
    exact log_cosh_le_abs _

/-- **`log cosh` is `1`-Lipschitz:** `|log cosh x - log cosh y| ≤ |x - y|`, from the tangent lines
and `|tanh| ≤ 1`. -/
theorem abs_log_cosh_sub_log_cosh_le (x y : ℝ) :
    |Real.log (Real.cosh x) - Real.log (Real.cosh y)| ≤ |x - y| := by
  have h1 := log_cosh_add_tanh_mul_sub_le_log_cosh x y
  have h2 := log_cosh_add_tanh_mul_sub_le_log_cosh y x
  have hx : Real.tanh x * (x - y) ≤ |x - y| := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (Real.abs_tanh_lt_one x).le
  have hy : Real.tanh y * (y - x) ≤ |x - y| := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul, abs_sub_comm y]
    exact mul_le_of_le_one_left (abs_nonneg _) (Real.abs_tanh_lt_one y).le
  rw [abs_sub_le_iff]
  constructor <;> nlinarith

end Real
