/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.ConstraintRepair
public import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.DisorderNotation
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner

/-!
# Hard constraints after a small change of the disorder

Let `S k x = N^{-1/2} ⟪g k, b (x + b h y)⟫` with `b = 1 / √(2 κ)`, the local fields of the
Shcherbina-Tirozzi model with the external field written as a shift. Suppose that for a disorder
`(g', y')` the points with small violations of the constraints `τ k ≤ S k` have a large Gaussian
measure. If `(g, y)` is within the distance `t √N` of `(g', y')` for a small `t`, and the
constraints of `g` can be solved with some room, then the points that satisfy the constraints of
`(g, y)` exactly have a large Gaussian measure, up to a factor `exp (-ε N)`.

Together with the concentration of the Gaussian measure around sets of measure one half, this
extends a lower bound that holds with probability one half to a lower bound that fails with an
exponentially small probability only.

## Main results

* `SpinGlasses.exists_exp_neg_mul_le_hardConstraint_of_norm_sub_sq_le`: the comparison.

## References

* M. Talagrand, *Mean Field Models for Spin Glasses*, Volume II, Springer, 2011, Section 8.3.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped RealInnerProductSpace SpinGlasses.DisorderNotation

namespace SpinGlasses

/-- A small number for three conditions at once. -/
private theorem exists_pos_le_one_mul_le {p₁ p₂ p₃ q₁ q₂ q₃ : ℝ} (hp₁ : 0 ≤ p₁) (hp₂ : 0 ≤ p₂)
    (hp₃ : 0 ≤ p₃) (hq₁ : 0 < q₁) (hq₂ : 0 < q₂) (hq₃ : 0 < q₃) :
    ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ t * p₁ ≤ q₁ ∧ t * p₂ ≤ q₂ ∧ t * p₃ ≤ q₃ := by
  have key {t p q : ℝ} (hp : 0 ≤ p) (hq : 0 < q) (h : t ≤ q / (p + 1)) : t * p ≤ q := by
    refine (mul_le_mul_of_nonneg_right h hp).trans ?_
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    linarith only [hq]
  refine ⟨min 1 (min (q₁ / (p₁ + 1)) (min (q₂ / (p₂ + 1)) (q₃ / (p₃ + 1)))), by positivity,
    min_le_left _ _, key hp₁ hq₁ ?_, key hp₂ hq₂ ?_, key hp₃ hq₃ ?_⟩
  · exact (min_le_right _ _).trans (min_le_left _ _)
  · exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  · exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))

/-- The violations of the constraints change little when the disorder changes little. -/
private theorem sum_violation_sq_le_of_sum_norm_sub_sq_le {N M : ℕ} (hN : 0 < N)
    {τ : Fin M → ℝ} {s W : ℝ}
    (g g' : Fin M → ℝ^N) (z : ℝ^N) (hg : ∑ k, ‖g k - g' k‖ ^ 2 ≤ s * N) (hz : ‖z‖ ^ 2 ≤ W) :
    ∑ k, max (τ k - (Real.sqrt N)⁻¹ * ⟪g k, z⟫) 0 ^ 2 ≤
      2 * ∑ k, max (τ k - (Real.sqrt N)⁻¹ * ⟪g' k, z⟫) 0 ^ 2 + 2 * (s * W) := by
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have hW : 0 ≤ W := (sq_nonneg _).trans hz
  have h1 (k : Fin M) : max (τ k - (Real.sqrt N)⁻¹ * ⟪g k, z⟫) 0 ^ 2 ≤
      2 * max (τ k - (Real.sqrt N)⁻¹ * ⟪g' k, z⟫) 0 ^ 2 +
        2 * ((N : ℝ)⁻¹ * W * ‖g k - g' k‖ ^ 2) := by
    set v := max (τ k - (Real.sqrt N)⁻¹ * ⟪g' k, z⟫) 0 with hv
    set a := (Real.sqrt N)⁻¹ * ⟪g k - g' k, z⟫ with ha
    have h2 : max (τ k - (Real.sqrt N)⁻¹ * ⟪g k, z⟫) 0 ≤ v + |a| := by
      refine max_le ?_ (add_nonneg (le_max_right _ _) (abs_nonneg _))
      have h3 : τ k - (Real.sqrt N)⁻¹ * ⟪g' k, z⟫ ≤ v := le_max_left _ _
      rw [inner_sub_left, mul_sub] at ha
      linarith only [h3, neg_abs_le a, ha]
    have h4 : a ^ 2 ≤ (N : ℝ)⁻¹ * W * ‖g k - g' k‖ ^ 2 := by
      simp only [ha, mul_pow, inv_pow, Real.sq_sqrt N.cast_nonneg, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [mul_comm, ← sq_abs]
      refine (pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) 2).trans ?_
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left hz (sq_nonneg _)
    refine (pow_le_pow_left₀ (le_max_right _ _) h2 2).trans ?_
    linarith only [h4, sq_abs a, sq_nonneg (v - |a|)]
  refine (Finset.sum_le_sum fun k _ => h1 k).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
  have h5 := mul_le_mul_of_nonneg_left hg (show 0 ≤ (N : ℝ)⁻¹ * W by positivity)
  have h6 : (N : ℝ)⁻¹ * W * (s * N) = s * W := by field_simp
  linarith only [h5, h6]

/-- The squared norm changes by at most `4 t N` under a change of length `t √N` of a vector of
length at most `2 √N`, and it stays below `9 N`. -/
private theorem norm_sq_bounds_of_norm_sub_sq_le {N : ℕ} {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1)
    {y y' : ℝ^N} (hy' : ‖y'‖ ^ 2 ≤ 4 * N) (hyy : ‖y - y'‖ ^ 2 ≤ t ^ 2 * N) :
    ‖y‖ ^ 2 ≤ 9 * N ∧ ‖y'‖ ^ 2 - 4 * (t * N) ≤ ‖y‖ ^ 2 := by
  set r := Real.sqrt N with hr
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hr2 : r ^ 2 = N := Real.sq_sqrt N.cast_nonneg
  rw [← hr2] at hy' hyy ⊢
  have h1 : ‖y'‖ ≤ 2 * r := le_of_sq_le_sq (by linarith only [hy']) (by positivity)
  have h2 : ‖y - y'‖ ≤ t * r := le_of_sq_le_sq (by linarith only [hyy]) (by positivity)
  have h3 : ‖y‖ ≤ ‖y'‖ + ‖y - y'‖ := by
    simpa only [add_sub_cancel] using norm_add_le y' (y - y')
  have h4 : t * r ≤ r := mul_le_of_le_one_left hr0 ht1
  have h5 : ‖y'‖ ≤ ‖y‖ + ‖y - y'‖ := by
    simpa only [sub_sub_cancel] using norm_sub_le y (y - y')
  constructor
  · have h6 : ‖y‖ ≤ 3 * r := by linarith only [h1, h2, h3, h4]
    linarith only [pow_le_pow_left₀ (norm_nonneg _) h6 2]
  · have h6 : 0 ≤ (‖y‖ + ‖y - y'‖ - ‖y'‖) * (‖y‖ + ‖y'‖) :=
      mul_nonneg (by linarith only [h5]) (by positivity)
    have h7 := mul_nonneg (by linarith only [h2] : 0 ≤ t * r - ‖y - y'‖) (norm_nonneg y')
    have h8 := mul_nonneg (mul_nonneg ht hr0) (by linarith only [h1] : 0 ≤ 2 * r - ‖y'‖)
    rcases le_total ‖y'‖ ‖y‖ with h | h
    · have h9 := pow_le_pow_left₀ (norm_nonneg _) h 2
      have h10 : 0 ≤ t * r ^ 2 := by positivity
      linarith only [h9, h10]
    · have h9 := mul_le_mul_of_nonneg_left h (norm_nonneg (y - y'))
      linarith only [h6, h7, h8, h9]

/-- The factor of the external field loses little when the norm of the field decreases little. -/
private theorem exp_field_le {κ₀ κ h h₀ t ε n a a' : ℝ} (hκ₀ : 0 < κ₀) (hκ : κ₀ ≤ κ)
    (hh : h ^ 2 ≤ h₀ ^ 2) (ht : 0 ≤ t) (hn : 0 ≤ n) (ha : a' - 4 * (t * n) ≤ a)
    (hε : t * (h₀ ^ 2 / κ₀) ≤ ε) :
    Real.exp (-(ε * n)) * Real.exp (h ^ 2 * a' / (4 * κ)) ≤ Real.exp (h ^ 2 * a / (4 * κ)) := by
  have hκ0 : 0 < κ := hκ₀.trans_le hκ
  rw [← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have h1 : h ^ 2 / κ ≤ h₀ ^ 2 / κ₀ := div_le_div₀ (sq_nonneg _) hh hκ₀ hκ
  have h2 := mul_le_mul_of_nonneg_right h1 (mul_nonneg ht hn)
  have h3 := mul_le_mul_of_nonneg_right hε hn
  have h4 := mul_le_mul_of_nonneg_left ha (show 0 ≤ h ^ 2 / κ by positivity)
  have h5 (w : ℝ) : h ^ 2 * w / (4 * κ) = h ^ 2 / κ * w / 4 := by field_simp
  rw [h5, h5]
  linarith only [h2, h3, h4]

/-- Two losses of a factor `exp (-(ε / 2) n)` together. -/
private theorem exp_neg_mul_mul_le {ε n a a' v v' : ℝ} (h₁ : Real.exp (-(ε / 2 * n)) * a' ≤ a)
    (h₂ : Real.exp (-(ε / 2 * n)) * v' ≤ v) (ha : 0 ≤ a) (hv' : 0 ≤ v') :
    Real.exp (-(ε * n)) * (a' * v') ≤ a * v := by
  have h3 := mul_le_mul_of_nonneg_right h₁ (mul_nonneg (Real.exp_pos (-(ε / 2 * n))).le hv')
  have h4 := mul_le_mul_of_nonneg_left h₂ ha
  have h5 : Real.exp (-(ε * n)) = Real.exp (-(ε / 2 * n)) * Real.exp (-(ε / 2 * n)) := by
    rw [← Real.exp_add]; ring_nf
  rw [h5]
  linarith only [h3, h4]

/-- The squared norm of a shifted and rescaled configuration. -/
private theorem norm_sq_smul_add_le_mul {N : ℕ} {b β ρ A : ℝ} (hb : b ^ 2 ≤ β) {x m : ℝ^N}
    (hx : ‖x‖ ^ 2 ≤ ρ * N) (hm : ‖m‖ ^ 2 ≤ A * N) :
    ‖b • (x + m)‖ ^ 2 ≤ β * (2 * (ρ + A) * N) := by
  rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  refine mul_le_mul hb ?_ (sq_nonneg _) ((sq_nonneg _).trans hb)
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans ?_
  linarith only [hx, hm, sq_nonneg (‖x‖ - ‖m‖)]

/-- The variance, the field, and the length of the shift for parameters in a compact set. -/
private theorem shift_bounds {κ₀ κ h h₀ : ℝ} (hκ₀ : 0 < κ₀) (hκ : κ₀ ≤ κ) (hh : |h| ≤ h₀) :
    (Real.sqrt (2 * κ))⁻¹ ^ 2 ≤ 1 / (2 * κ₀) ∧ h ^ 2 ≤ h₀ ^ 2 ∧ ∀ {N : ℕ} (w : ℝ^N),
      ‖((Real.sqrt (2 * κ))⁻¹ * h) • w‖ ^ 2 ≤ h₀ ^ 2 / (2 * κ₀) * ‖w‖ ^ 2 := by
  have hκ0 : 0 < κ := hκ₀.trans_le hκ
  have hb2 : (Real.sqrt (2 * κ))⁻¹ ^ 2 ≤ 1 / (2 * κ₀) := by
    rw [inv_pow, Real.sq_sqrt (by positivity), ← one_div]
    exact one_div_le_one_div_of_le (by positivity) (by linarith only [hκ])
  have hh2 : h ^ 2 ≤ h₀ ^ 2 := by rw [← sq_abs h]; exact pow_le_pow_left₀ (abs_nonneg _) hh 2
  refine ⟨hb2, hh2, fun w => ?_⟩
  simp only [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  have := mul_le_mul hb2 hh2 (sq_nonneg _) (by positivity)
  linarith only [this, show h₀ ^ 2 / (2 * κ₀) = 1 / (2 * κ₀) * h₀ ^ 2 by ring]

/-- **Lower bounds for hard constraints survive a small change of the disorder.** Fix bounds
`κ₀, κ₁, h₀, α₀, ρ`, a margin `(δ, c, R)` and `ε > 0`. There are `0 < t ≤ 1` and `η > 0` with the
following property. Let `(g, y)` and `(g', y')` be within the distance `t √N`, let `‖y'‖² ≤ 4 N`,
and let the constraints `τ k ≤ N^{-1/2} ⟪g k, σ⟫` be solvable with the margin. Then the partition
function of the hard constraints for `(g, y)` is at least `exp (-ε N)` times the one of the points
`x` with `‖x‖² ≤ ρ N` that violate the constraints for `(g', y')` by at most `η N` in the sum of the
squares. -/
theorem exists_exp_neg_mul_le_hardConstraint_of_norm_sub_sq_le {κ₀ κ₁ α₀ h₀ δ c R ρ ε : ℝ}
    (hκ₀ : 0 < κ₀) (hδ : 0 < δ) (hc : 0 < c) (hρ : 0 ≤ ρ) (hε : 0 < ε) :
    ∃ t η : ℝ, 0 < t ∧ t ≤ 1 ∧ 0 < η ∧ ∀ (N M : ℕ) (τ : Fin M → ℝ) (κ h : ℝ) (g g' : Fin M → ℝ^N)
      (y y' : ℝ^N),
      0 < N → (M : ℝ) ≤ α₀ * N → κ₀ ≤ κ → κ ≤ κ₁ → |h| ≤ h₀ →
      ∑ k, ‖g k - g' k‖ ^ 2 + ‖y - y'‖ ^ 2 ≤ t ^ 2 * N → ‖y'‖ ^ 2 ≤ 4 * N →
      (∀ v : Fin M → ℝ, ∑ k, v k ^ 2 ≤ c ^ 2 * N →
        ∃ r : ℝ^N, ‖r‖ ^ 2 ≤ R ^ 2 * N ∧ ∀ k, τ k + δ + v k ≤ (Real.sqrt N)⁻¹ * ⟪g k, r⟫) →
      Real.exp (-(ε * N)) * (Real.exp (h ^ 2 * ‖y'‖ ^ 2 / (4 * κ)) *
          (stdGaussian (ℝ^N)).real {x | ∑ k, max (τ k - (Real.sqrt N)⁻¹ * ⟪g' k,
            (Real.sqrt (2 * κ))⁻¹ • (x + ((Real.sqrt (2 * κ))⁻¹ * h) • y')⟫) 0 ^ 2 ≤ η * N ∧
              ‖x‖ ^ 2 ≤ ρ * N}) ≤
        Real.exp (h ^ 2 * ‖y‖ ^ 2 / (4 * κ)) * (stdGaussian (ℝ^N)).real {x | ∀ k,
          τ k ≤ (Real.sqrt N)⁻¹ * ⟪g k,
            (Real.sqrt (2 * κ))⁻¹ • (x + ((Real.sqrt (2 * κ))⁻¹ * h) • y)⟫} := by
  set A : ℝ := h₀ ^ 2 / (2 * κ₀) * 9 with hA
  have hA0 : 0 ≤ A := by positivity
  obtain ⟨l, η, hl, -, hη, hrep⟩ := exists_exp_neg_mul_stdGaussian_real_le_of_sum_violation_sq_le
    (α₀ := α₀) (R := R) (A := A) (B := Real.sqrt (2 * κ₁)) hδ hc (half_pos hε)
  obtain ⟨t, ht, ht1, h1, h2, h3⟩ := exists_pos_le_one_mul_le (p₁ := h₀ ^ 2 / (2 * κ₀))
    (p₂ := 4 * ((ρ + A) / (2 * κ₀))) (p₃ := h₀ ^ 2 / κ₀) (q₁ := l ^ 2) (q₂ := η / 2)
    (q₃ := ε / 2) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
    (by positivity)
  have ht2 : t ^ 2 ≤ t := by rw [sq]; exact mul_le_of_le_one_left ht.le ht1
  refine ⟨t, η / 4, ht, ht1, by positivity, fun N M τ κ h g g' y y' hN hM hκ hκ' hh hd hy' hs => ?_⟩
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have hκ0 : 0 < κ := hκ₀.trans_le hκ
  set b := (Real.sqrt (2 * κ))⁻¹ with hb
  have hb0 : 0 < b := by positivity
  obtain ⟨hb2, hh2, hm⟩ := shift_bounds hκ₀ hκ hh
  have hgd : ∑ k, ‖g k - g' k‖ ^ 2 ≤ t ^ 2 * N := by linarith only [hd, sq_nonneg ‖y - y'‖]
  have hyd : ‖y - y'‖ ^ 2 ≤ t ^ 2 * N :=
    (le_add_of_nonneg_left (Finset.sum_nonneg fun k _ => sq_nonneg _)).trans hd
  obtain ⟨hy9, hy4⟩ := norm_sq_bounds_of_norm_sub_sq_le ht.le ht1 hy' hyd
  have hp0 : 0 ≤ h₀ ^ 2 / (2 * κ₀) := by positivity
  set D : Set (ℝ^N) := {x |
    ∑ k, max (τ k - (Real.sqrt N)⁻¹ * ⟪g' k, b • (x + (b * h) • y')⟫) 0 ^ 2 ≤ η / 4 * N ∧
      ‖x‖ ^ 2 ≤ ρ * N} with hD
  have hDm : MeasurableSet D := by
    rw [hD, ofPred_and]
    exact (measurableSet_le (by fun_prop) measurable_const).inter
      (measurableSet_le (by fun_prop) measurable_const)
  have key := hrep N M τ g b ((b * h) • y) ((b * h) • y') D hM hb0
    (by rw [hb, inv_inv]; exact Real.sqrt_le_sqrt (by linarith only [hκ']))
    ((hm y).trans (by rw [hA, mul_assoc]; exact mul_le_mul_of_nonneg_left hy9 hp0)) (by
      rw [← smul_sub]
      refine (hm _).trans ?_
      rw [norm_sub_rev]
      have h4 := mul_le_mul_of_nonneg_left hyd hp0
      have h5 := mul_le_mul_of_nonneg_right ht2 (mul_nonneg hp0 hN'.le)
      linarith only [h4, h5, mul_le_mul_of_nonneg_right h1 hN'.le]) hs hDm fun x hx => ?_
  · exact exp_neg_mul_mul_le (exp_field_le hκ₀ hκ hh2 ht.le hN'.le hy4 h3) key
      (Real.exp_pos _).le measureReal_nonneg
  · have hm' : ‖(b * h) • y'‖ ^ 2 ≤ A * N := (hm y').trans (by
      rw [hA, mul_assoc]
      exact mul_le_mul_of_nonneg_left (by linarith only [hy', hN']) hp0)
    have h4 := sum_violation_sq_le_of_sum_norm_sub_sq_le (τ := τ) hN g g' _ hgd
      (norm_sq_smul_add_le_mul hb2 hx.2 hm')
    have h5 := mul_le_mul_of_nonneg_right ht2
      (show 0 ≤ 4 * ((ρ + A) / (2 * κ₀)) * N by positivity)
    have h6 := mul_le_mul_of_nonneg_right h2 hN'.le
    have h7 : 2 * (t ^ 2 * (1 / (2 * κ₀) * (2 * (ρ + A) * N))) =
        t ^ 2 * (4 * ((ρ + A) / (2 * κ₀)) * N) := by ring
    linarith only [h4, h7, hx.1, h5, h6]

end SpinGlasses
