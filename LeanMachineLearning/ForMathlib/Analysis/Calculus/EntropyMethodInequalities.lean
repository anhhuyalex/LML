/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Differential inequalities of the entropy method for suprema of empirical processes

The entropy method bounds the logarithm `L` of an exponential moment by a differential inequality.
This file solves the two inequalities in the proof of the inequalities of Klein and Rio for the
supremum `Z` of an empirical process, with the mean `E` and the bound `V` for the variances.

For the upper tail, `t L' - (1 + t e ^ (2 t)) L ≤ t² / 2 e ^ (2 t) V`, and an integrating factor
gives the solution. For the lower tail, `L` is not differentiable, and the inequality holds for the
functions which touch `L` from above. The bound `-t E + (V + 2 E) / 9 (e ^ (3 t) - 3 t - 1) -
V (e ^ t - t - 1)` is a supersolution on `[0, 2 / 5]`. A convexity argument extends the resulting
bound for the exponential moment to all `t`.

Klein and Rio solve the second inequality by a different argument.

## Main results

* `le_mul_exp_exp_of_mul_deriv_sub_le`: the inequality of the upper tail.
* `le_exp_three_mul_of_forall_exists_hasDerivAt`: the inequality of the lower tail.
* `ConvexOn.le_exp_three_mul_remainder`: the extension to all `t`.

## References

* T. Klein and E. Rio, *Concentration around the mean for maxima of empirical processes*, Ann.
  Probab. 33 (2005), 1060–1077.
* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities*, Oxford University Press
  (2013), Theorems 12.9 and 12.10.
-/

public section

open Filter Real Set Topology

/-- Cubic Taylor bounds with a quartic remainder. -/
private lemma exp_three_mul_bounds {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 2 / 5) :
    1 + 3 * t + 9 / 2 * t ^ 2 + 9 / 2 * t ^ 3 ≤ exp (3 * t) ∧
      exp (3 * t) ≤ 1 + 3 * t + 9 / 2 * t ^ 2 + 9 / 2 * t ^ 3 + 5 * t ^ 4 := by
  constructor
  · have h := sum_le_exp_of_nonneg (x := 3 * t) (by positivity) 4
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    linarith
  · have h := exp_bound' (x := 3 / 2 * t) (n := 5) (by positivity) (by linarith) (by norm_num)
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    have h2 : exp (3 * t) = exp (3 / 2 * t) ^ 2 := by
      rw [← exp_natCast_mul]
      congr 1
      push_cast
      ring
    rw [h2]
    have h3 : exp (3 / 2 * t) ≤ 1 + 3 / 2 * t + 9 / 8 * t ^ 2 + 9 / 16 * t ^ 3 + 2 / 7 * t ^ 4 := by
      have h4 : t ^ 5 ≤ 2 / 5 * t ^ 4 := by
        rw [pow_succ']
        exact mul_le_mul_of_nonneg_right h1 (by positivity)
      have h5 := pow_nonneg h0 4
      nlinarith
    refine (pow_le_pow_left₀ (exp_nonneg _) h3 2).trans ?_
    have h5 : t ^ 5 ≤ 2 / 5 * t ^ 4 := by
      rw [pow_succ']; exact mul_le_mul_of_nonneg_right h1 (by positivity)
    have h6 : t ^ 6 ≤ 2 / 5 * t ^ 5 := by
      rw [pow_succ' t 5]; exact mul_le_mul_of_nonneg_right h1 (by positivity)
    have h7 : t ^ 7 ≤ 2 / 5 * t ^ 6 := by
      rw [pow_succ' t 6]; exact mul_le_mul_of_nonneg_right h1 (by positivity)
    have h8 : t ^ 8 ≤ 2 / 5 * t ^ 7 := by
      rw [pow_succ' t 7]; exact mul_le_mul_of_nonneg_right h1 (by positivity)
    have h9 := pow_nonneg h0 4
    nlinarith

private lemma exp_add_sq_half_le {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 2 / 5) :
    exp (t + t ^ 2 / 2) ≤ 1 + (t + t ^ 2 / 2) + (t + t ^ 2 / 2) ^ 2 / 2 +
      2 / 9 * (t + t ^ 2 / 2) ^ 3 := by
  have h := exp_bound' (x := t + t ^ 2 / 2) (n := 3) (by positivity) (by nlinarith) (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  linarith

/-- The part of the supersolution inequality with the mean of the supremum. -/
private lemma barrier_mean {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 2 / 5) :
    0 ≤ 2 / 3 * t * (exp (3 * t) - 1) - 2 / 9 * (exp (3 * t) - 3 * t - 1) -
      (t + t ^ 2 / 2) * exp (t + t ^ 2 / 2) * (t - 2 / 9 * (exp (3 * t) - 3 * t - 1)) := by
  obtain ⟨ha, ha'⟩ := exp_three_mul_bounds h0 h1
  have hW := exp_add_sq_half_le h0 h1
  have hW0 := exp_nonneg (t + t ^ 2 / 2)
  set a := exp (3 * t)
  set W := exp (t + t ^ 2 / 2)
  set U := 1 + (t + t ^ 2 / 2) + (t + t ^ 2 / 2) ^ 2 / 2 + 2 / 9 * (t + t ^ 2 / 2) ^ 3 with hU
  set a' := 1 + 3 * t + 9 / 2 * t ^ 2 + 9 / 2 * t ^ 3 with ha0
  have h4 : t ^ 4 ≤ 2 / 5 * t ^ 3 := by
    rw [pow_succ']; exact mul_le_mul_of_nonneg_right h1 (by positivity)
  have h2 : 0 ≤ t - 2 / 9 * (a - 3 * t - 1) := by
    have h3 : t ^ 2 ≤ 2 / 5 * t := by nlinarith
    have h5 : t ^ 3 ≤ 2 / 5 * t ^ 2 := by nlinarith
    linarith
  have hl : 0 ≤ t + t ^ 2 / 2 := by positivity
  have h6 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hW hl) h2
  have hr : 0 ≤ a - a' := sub_nonneg.2 ha
  have hU0 : 0 ≤ U := by positivity
  have h7 : 0 ≤ (a - a') * (2 / 3 * t + 2 / 9 * ((t + t ^ 2 / 2) * U)) := by positivity
  have h8 : 0 ≤ t ^ 3 * (t ^ 8 / 72 + t ^ 7 / 8 + 71 / 144 * t ^ 6 + 53 / 48 * t ^ 5 +
      79 / 48 * t ^ 4 + 137 / 72 * t ^ 3 + 16 / 9 * t ^ 2 + 26 / 9 * t + 3 / 2) := by positivity
  have h9 : 2 / 3 * t * (a' - 1) - 2 / 9 * (a' - 3 * t - 1) -
      (t + t ^ 2 / 2) * U * (t - 2 / 9 * (a' - 3 * t - 1)) - 2 / 9 * (5 * t ^ 4) =
      t ^ 3 * (t ^ 8 / 72 + t ^ 7 / 8 + 71 / 144 * t ^ 6 + 53 / 48 * t ^ 5 +
      79 / 48 * t ^ 4 + 137 / 72 * t ^ 3 + 16 / 9 * t ^ 2 + 26 / 9 * t + 3 / 2) := by
    rw [hU, ha0]
    ring
  linarith

private lemma sq_div_two_le {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 2 / 5) :
    t ^ 2 / 2 ≤ 1 + (t - 1) * exp t := by
  have hb' : exp t ≤ 1 + t + t ^ 2 / 2 + t ^ 3 / 6 + t ^ 4 * (5 / 96) := by
    have h := exp_bound' (x := t) (n := 4) h0 (by linarith) (by norm_num)
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    linarith
  have h8 : (1 - t) * exp t ≤ (1 - t) * (1 + t + t ^ 2 / 2 + t ^ 3 / 6 + t ^ 4 * (5 / 96)) :=
    mul_le_mul_of_nonneg_left hb' (by linarith)
  nlinarith [pow_nonneg h0 3, pow_nonneg h0 4, pow_nonneg h0 5]

/-- The part of the supersolution inequality with the largest variance. -/
private lemma barrier_variance {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 2 / 5) :
    0 ≤ t * (exp (3 * t) - 1) / 3 - t * (exp t - 1) -
      (1 - (t + t ^ 2 / 2) * exp (t + t ^ 2 / 2)) *
        ((exp (3 * t) - 3 * t - 1) / 9 - (exp t - t - 1)) -
      (exp (t + t ^ 2 / 2) - 1) * (1 + (t - 1) * exp t) := by
  obtain ⟨ha, ha'⟩ := exp_three_mul_bounds h0 h1
  have hW := exp_add_sq_half_le h0 h1
  have hW1 : 1 ≤ exp (t + t ^ 2 / 2) := one_le_exp (by positivity)
  have hb : 1 + t + t ^ 2 / 2 + t ^ 3 / 6 ≤ exp t := by
    have h := sum_le_exp_of_nonneg h0 4
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    linarith
  set a := exp (3 * t)
  set b := exp t
  set W := exp (t + t ^ 2 / 2)
  set U := 1 + (t + t ^ 2 / 2) + (t + t ^ 2 / 2) ^ 2 / 2 + 2 / 9 * (t + t ^ 2 / 2) ^ 3 with hU
  set a' := 1 + 3 * t + 9 / 2 * t ^ 2 + 9 / 2 * t ^ 3 with ha0
  set b' := 1 + t + t ^ 2 / 2 + t ^ 3 / 6 with hb0
  have hl : 0 ≤ t + t ^ 2 / 2 := by positivity
  have hU1 : 1 ≤ U := hW1.trans hW
  -- replace `W` by `U`
  have h4 : t ^ 4 ≤ 2 / 5 * t ^ 3 := by
    rw [pow_succ']; exact mul_le_mul_of_nonneg_right h1 (by positivity)
  have h5 : t ^ 3 ≤ 2 / 5 * t ^ 2 := by nlinarith
  have h6 : (a - 3 * t - 1) / 9 - (b - t - 1) ≤ t ^ 2 / 2 := by
    have := pow_nonneg h0 3
    linarith
  have h7 : t ^ 2 / 2 ≤ 1 + (t - 1) * b := sq_div_two_le h0 h1
  have h8 : (t + t ^ 2 / 2) * ((a - 3 * t - 1) / 9 - (b - t - 1)) ≤ 1 + (t - 1) * b := by
    refine (mul_le_mul_of_nonneg_left h6 hl).trans (le_trans ?_ h7)
    exact mul_le_of_le_one_left (by positivity) (by nlinarith only [h0, h1])
  have h9 := mul_le_mul_of_nonneg_left h8 (sub_nonneg.2 hW)
  -- replace `b` by `b'`
  have h10 : 0 ≤ (b - b') * (U * (1 - 2 * t - t ^ 2 / 2)) :=
    mul_nonneg (sub_nonneg.2 hb) (mul_nonneg (by positivity)
      (by nlinarith only [h0, h1]))
  -- replace `a` by `a'`
  have h11 : 0 ≤ (a - a') * (t / 3 + (t + t ^ 2 / 2) * U / 9) :=
    mul_nonneg (sub_nonneg.2 ha) (by positivity)
  have h12 : 0 ≤ t ^ 3 * (t ^ 8 / 216 + 7 / 216 * t ^ 7 + 41 / 432 * t ^ 6 + 55 / 432 * t ^ 5 +
      11 / 216 * t ^ 4 + (1 / 6 + 5 / 18 * t - 13 / 36 * t ^ 2 - 59 / 432 * t ^ 3)) := by
    have : 0 ≤ 1 / 6 + 5 / 18 * t - 13 / 36 * t ^ 2 - 59 / 432 * t ^ 3 := by
      nlinarith only [h0, h1, h5]
    positivity
  have h13 : t * (a' - 1) / 3 - t * (b' - 1) -
      (1 - (t + t ^ 2 / 2) * U) * ((a' - 3 * t - 1) / 9 - (b' - t - 1)) -
      (U - 1) * (1 + (t - 1) * b') - 1 / 9 * (5 * t ^ 4) =
      t ^ 3 * (t ^ 8 / 216 + 7 / 216 * t ^ 7 + 41 / 432 * t ^ 6 + 55 / 432 * t ^ 5 +
      11 / 216 * t ^ 4 + (1 / 6 + 5 / 18 * t - 13 / 36 * t ^ 2 - 59 / 432 * t ^ 3)) := by
    rw [hU, ha0, hb0]
    ring
  linarith

/-- The remainders `e ^ t - t - 1` at `t` and at `3 t`. -/
private lemma exp_remainder_comparison (t : ℝ) (ht : 0 ≤ t) :
    0 ≤ 2 / 9 * (exp (3 * t) - 3 * t - 1) ∧
      0 ≤ (exp (3 * t) - 3 * t - 1) / 9 - (exp t - t - 1) := by
  refine ⟨by linarith [add_one_le_exp (3 * t)], ?_⟩
  have hd (s : ℝ) : HasDerivAt (fun s ↦ (exp (3 * s) - 3 * s - 1) / 9 - (exp s - s - 1))
      ((exp (3 * s) * (3 * 1) - 3 * 1) / 9 - (exp s - 1)) s :=
    ((((hasDerivAt_id s).const_mul 3).exp.sub ((hasDerivAt_id s).const_mul 3)).sub_const 1
      |>.div_const 9).sub (((hasDerivAt_exp s).sub (hasDerivAt_id s)).sub_const 1)
  have hm : MonotoneOn (fun s ↦ (exp (3 * s) - 3 * s - 1) / 9 - (exp s - s - 1)) (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun s _ ↦ (hd s).continuousAt.continuousWithinAt)
      (fun s _ ↦ (hd s).differentiableAt.differentiableWithinAt) fun s hs ↦ ?_
    have hs0 : 0 ≤ s := interior_subset hs
    rw [(hd s).deriv]
    have h1 : exp (3 * s) = exp s ^ 3 := by rw [← exp_natCast_mul]; norm_num
    have h2 := one_le_exp hs0
    rw [h1]
    nlinarith [mul_nonneg (sub_nonneg.2 h2) (sub_nonneg.2 h2),
      mul_nonneg (mul_nonneg (sub_nonneg.2 h2) (sub_nonneg.2 h2)) (sub_nonneg.2 h2)]
  simpa using hm self_mem_Ici ht ht

/-- A convex function with the bound `v / 9 (e ^ (3 t) - 3 t - 1)` on `(0, 2 / 5]` and the trivial
bound `t E + V (e ^ t - t - 1)` satisfies the first bound for all `t`, if `v = V + 2 E`. -/
theorem ConvexOn.le_exp_three_mul_remainder {K : ℝ → ℝ} {E V : ℝ} (hE : 0 ≤ E) (hV : 0 ≤ V)
    (hK : ConvexOn ℝ univ K)
    (h1 : ∀ t ∈ Ioc (0 : ℝ) (2 / 5), K t ≤ (V + 2 * E) / 9 * (exp (3 * t) - 3 * t - 1))
    (h2 : ∀ t, 0 ≤ t → K t ≤ t * E + V * (exp t - t - 1)) {t : ℝ} (ht : 0 < t) :
    K t ≤ (V + 2 * E) / 9 * (exp (3 * t) - 3 * t - 1) := by
  rcases le_or_gt t (2 / 5) with h | h
  · exact h1 t ⟨ht, h⟩
  rcases le_or_gt (3 / 4) t with h3 | h3
  · refine (h2 t ht.le).trans ?_
    have h4 := (exp_remainder_comparison t ht.le).2
    have h5 : 9 / 2 * t ≤ exp (3 * t) - 3 * t - 1 := by
      have h := sum_le_exp_of_nonneg (x := 3 * t) (by positivity) 4
      norm_num [Finset.sum_range_succ, Nat.factorial] at h
      nlinarith [mul_nonneg ht.le (sub_nonneg.2 h3), mul_nonneg (sq_nonneg t) (sub_nonneg.2 h3)]
    linarith [mul_le_mul_of_nonneg_left h5 hE, mul_nonneg hV h4]
  · -- the chord between the points `2 / 5` and `3 / 4`
    have h4 := hK.2 (mem_univ (2 / 5)) (mem_univ (3 / 4)) 
      (div_nonneg (by linarith) (by norm_num) : 0 ≤ (3 / 4 - t) / (7 / 20))
      (div_nonneg (by linarith) (by norm_num) : 0 ≤ (t - 2 / 5) / (7 / 20)) (by ring)
    have h5 : ((3 / 4 - t) / (7 / 20)) • (2 / 5 : ℝ) + ((t - 2 / 5) / (7 / 20)) • (3 / 4 : ℝ) =
        t := by
      simp only [smul_eq_mul]
      ring
    rw [h5, smul_eq_mul, smul_eq_mul] at h4
    have h6 := h1 (2 / 5) ⟨by norm_num, le_rfl⟩
    have h7 := h2 (3 / 4) (by norm_num)
    have h8 : (329 / 100 : ℝ) ≤ exp (3 * (2 / 5)) := by
      have h := sum_le_exp_of_nonneg (x := 3 * (2 / 5 : ℝ)) (by positivity) 5
      norm_num [Finset.sum_range_succ, Nat.factorial] at h ⊢
      linarith
    have h9 : exp (3 / 4) ≤ 17 / 8 := by
      have h := exp_bound' (x := (3 / 4 : ℝ)) (n := 4) (by norm_num) (by norm_num) (by norm_num)
      norm_num [Finset.sum_range_succ, Nat.factorial] at h
      linarith
    have h10 : exp (3 * (2 / 5)) * (1 + (3 * t - 3 * (2 / 5))) ≤ exp (3 * t) := by
      have h := mul_le_mul_of_nonneg_left (add_one_le_exp (3 * t - 3 * (2 / 5)))
        (exp_nonneg (3 * (2 / 5)))
      rw [← exp_add, add_sub_cancel] at h
      linarith
    set a := exp (3 * (2 / 5) : ℝ)
    have h11 := mul_le_mul_of_nonneg_left h6 (by linarith : 0 ≤ 3 / 4 - t)
    have h12 := mul_le_mul_of_nonneg_left h7 (by linarith : 0 ≤ t - 2 / 5)
    have h13 : (3 / 4 - t) * (a - 3 * (2 / 5) - 1) + (t - 2 / 5) * (27 / 8) ≤
        7 / 20 * (exp (3 * t) - 3 * t - 1) := by
      nlinarith [mul_nonneg (by linarith : 0 ≤ t - 2 / 5) (sub_nonneg.2 h8)]
    have h14 : V * (exp (3 / 4) - 3 / 4 - 1) ≤ V / 9 * (27 / 8) := by nlinarith
    have h15 := mul_le_mul_of_nonneg_left h14 (by linarith : 0 ≤ t - 2 / 5)
    have h16 := mul_le_mul_of_nonneg_left h13 (by positivity : 0 ≤ (V + 2 * E) / 9)
    linarith

/-- The differential inequality of the upper tail, integrated with an integrating factor. -/
theorem le_mul_exp_exp_of_mul_deriv_sub_le {L L' : ℝ → ℝ} {E V : ℝ}
    (hd : ∀ t, 0 < t → HasDerivAt L (L' t) t)
    (h : ∀ t, 0 < t → t * L' t - (1 + t * exp (2 * t)) * L t ≤ t ^ 2 / 2 * exp (2 * t) * V)
    (h0 : Tendsto (fun t ↦ L t / t) (𝓝[>] 0) (𝓝 E)) {t : ℝ} (ht : 0 < t) :
    L t ≤ t * ((E + V / 2) * exp ((exp (2 * t) - 1) / 2) - V / 2) := by
  set G : ℝ → ℝ := fun s ↦ (L s / s + V / 2) * exp (-((exp (2 * s) - 1) / 2)) with hG
  have hexp (s : ℝ) : HasDerivAt (fun s ↦ exp (-((exp (2 * s) - 1) / 2)))
      (exp (-((exp (2 * s) - 1) / 2)) * -exp (2 * s)) s := by
    have h1 := (((hasDerivAt_id s).const_mul 2).exp.sub_const 1).div_const 2 |>.neg.exp
    refine h1.congr_deriv ?_
    simp only [id, Pi.neg_apply]
    ring
  have hGd (s : ℝ) (hs : 0 < s) : HasDerivAt G (((L' s * s - L s * 1) / s ^ 2) *
      exp (-((exp (2 * s) - 1) / 2)) + (L s / s + V / 2) *
        (exp (-((exp (2 * s) - 1) / 2)) * -exp (2 * s))) s :=
    (((hd s hs).div (hasDerivAt_id s) hs.ne').add_const (V / 2)).mul (hexp s)
  have hanti : AntitoneOn G (Ioi 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ioi 0)
      (fun s hs ↦ (hGd s hs).continuousAt.continuousWithinAt)
      (fun s hs ↦ (hGd s (interior_subset hs)).differentiableAt.differentiableWithinAt)
      fun s hs ↦ ?_
    have hs0 : 0 < s := interior_subset hs
    rw [(hGd s hs0).deriv]
    have h2 : (L' s * s - L s * 1) / s ^ 2 ≤ (L s / s + V / 2) * exp (2 * s) := by
      rw [div_le_iff₀ (by positivity)]
      have h3 : (L s / s + V / 2) * exp (2 * s) * s ^ 2 =
          s * exp (2 * s) * L s + s ^ 2 / 2 * exp (2 * s) * V := by field_simp
      linarith [h s hs0]
    have h4 := mul_le_mul_of_nonneg_right h2 (exp_nonneg (-((exp (2 * s) - 1) / 2)))
    linarith
  have hlim : Tendsto G (𝓝[>] 0) (𝓝 (E + V / 2)) := by
    have h1 := (hexp 0).continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    have h2 := (h0.add_const (V / 2)).mul h1
    simpa using h2
  have hle : G t ≤ E + V / 2 := by
    refine ge_of_tendsto hlim ?_
    filter_upwards [Ioo_mem_nhdsGT ht] with s hs
    exact hanti hs.1 ht hs.2.le
  have h5 := mul_le_mul_of_nonneg_right hle (exp_nonneg ((exp (2 * t) - 1) / 2))
  rw [hG, mul_assoc, ← exp_add] at h5
  rw [neg_add_cancel, exp_zero, mul_one] at h5
  have h6 : L t / t ≤ (E + V / 2) * exp ((exp (2 * t) - 1) / 2) - V / 2 := by linarith
  rwa [div_le_iff₀' ht] at h6

/-- The differential inequality of the lower tail on `(0, 2 / 5]`. The function need not be
differentiable: at every point it lies below a differentiable function which touches it. -/
theorem le_exp_three_mul_of_forall_exists_hasDerivAt {L : ℝ → ℝ} {E V : ℝ} (hE : 0 ≤ E) (hV : 0 ≤ V)
    (hcont : ContinuousOn L (Ioc 0 (2 / 5)))
    (h : ∀ t ∈ Ioo (0 : ℝ) (2 / 5), ∃ H : ℝ → ℝ, ∃ D : ℝ, H t = L t ∧ (∀ s, 0 ≤ s → L s ≤ H s) ∧
      HasDerivAt H D t ∧ t * D ≤ (1 - (t + t ^ 2 / 2) * exp (t + t ^ 2 / 2)) * L t +
        (exp (t + t ^ 2 / 2) - 1) * (V * (1 + (t - 1) * exp t)))
    (h0 : ∀ δ > 0, ∀ᶠ t in 𝓝[>] 0, L t ≤ t * (-E + δ)) {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) (2 / 5)) :
    L t ≤ -t * E + (V + 2 * E) / 9 * (exp (3 * t) - 3 * t - 1) - V * (exp t - t - 1) := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hδ : 0 < ε / t := div_pos hε ht.1
  set δ := ε / t with hδ'
  obtain ⟨s, hs, hst⟩ := ((h0 δ hδ).and (Ioo_mem_nhdsGT ht.1)).exists
  choose! H D hH hLH hHD hD using h
  set B : ℝ → ℝ := fun u ↦ -u * E + (V + 2 * E) / 9 * (exp (3 * u) - 3 * u - 1) -
    V * (exp u - u - 1) + δ * u with hB
  have hBd (u : ℝ) : HasDerivAt B (-1 * E + (V + 2 * E) / 9 * (exp (3 * u) * (3 * 1) - 3 * 1) -
      V * (exp u - 1) + δ * 1) u := by
    have h1 := (hasDerivAt_id u).neg.mul_const E
    have h2 := (((hasDerivAt_id u).const_mul 3).exp.sub ((hasDerivAt_id u).const_mul 3)).sub_const 1
      |>.const_mul ((V + 2 * E) / 9)
    have h3 := (((hasDerivAt_exp u).sub (hasDerivAt_id u)).sub_const 1).const_mul V
    exact ((h1.add h2).sub h3).add ((hasDerivAt_id u).const_mul δ)
  have hkey := image_le_of_liminf_slope_right_lt_deriv_boundary' (f := L) (f' := D) (a := s)
    (b := t) (hcont.mono fun u hu ↦ ⟨hst.1.trans_le hu.1, hu.2.trans ht.2⟩)
    (fun u hu r hr ↦ ?_) (B := B) ?_ (fun u _ ↦ (hBd u).continuousAt.continuousWithinAt)
    (fun u _ ↦ (hBd u).hasDerivWithinAt) (fun u hu huB ↦ ?_) (right_mem_Icc.2 hst.2.le)
  · refine hkey.trans_eq ?_
    simp only [hB, hδ']
    rw [div_mul_cancel₀ _ ht.1.ne']
  · have hu' : u ∈ Ioo (0 : ℝ) (2 / 5) := ⟨hst.1.trans_le hu.1, hu.2.trans_le ht.2⟩
    have h1 := (hasDerivAt_iff_tendsto_slope.1 (hHD u hu')).mono_left
      (nhdsWithin_mono u (s := Ioi u) fun z hz ↦ mem_compl_singleton_iff.2 (ne_of_gt hz))
    refine (((h1.eventually (gt_mem_nhds hr)).and self_mem_nhdsWithin).mono
      fun z hz ↦ lt_of_le_of_lt ?_ hz.1).frequently
    have hz' : u < z := hz.2
    rw [slope_def_field, slope_def_field, hH u hu']
    exact div_le_div_of_nonneg_right (sub_le_sub_right (hLH u hu' z (hu'.1.trans hz').le) _)
      (sub_pos.2 hz').le
  · have h1 := exp_remainder_comparison s hst.1.le
    have h2 := mul_nonneg hE h1.1
    have h3 := mul_nonneg hV h1.2
    simp only [hB]
    linarith
  · have hu' : u ∈ Ioo (0 : ℝ) (2 / 5) := ⟨hst.1.trans_le hu.1, hu.2.trans_le ht.2⟩
    have h1 := hD u hu'
    rw [huB] at h1
    have h2 := mul_nonneg hE (barrier_mean hu'.1.le hu'.2.le)
    have h3 := mul_nonneg hV (barrier_variance hu'.1.le hu'.2.le)
    have h4 : 0 < δ * u * ((u + u ^ 2 / 2) * exp (u + u ^ 2 / 2)) := by
      have := hu'.1
      positivity
    refine lt_of_mul_lt_mul_left ?_ hu'.1.le
    refine h1.trans_lt ?_
    simp only [hB]
    linarith
