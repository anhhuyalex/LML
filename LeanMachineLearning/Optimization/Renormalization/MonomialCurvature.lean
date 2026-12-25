/-
Copyright (c) 2026 Anh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anh Nguyen
-/
module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Topology.Order.IntermediateValue

/-!
# Monotonicity of the Ricci scalar of a monomial network

For the activation `z ^ q` the Ricci scalar of the infinite width metric is a positive multiple of
`-t ((d + 2) z + (d - 2)(2 q - 1) t) / ((t + z) ^ q ((2 q - 1) t + z) ^ 2)`, where `t = σ² ‖x‖²`
and `z` is the bias variance (J. Zavatone-Veth, *Statistical mechanics of Bayesian inference and
learning in neural networks* (2024), Eq. (J.135), up to the constant). The thesis observes from its
derivative (J.138) that `R` "suggests" a non-monotonic shape. We prove it for `d ≥ 2` and `q > 1/2`:
`R` strictly decreases and then strictly increases, because `p t / t` is strictly increasing for the
cubic `p` of (J.138).

## Main results

* `LearningTheory.exists_strictAntiOn_strictMonoOn_monomialCurvature`
* `LearningTheory.strictAntiOn_strictMonoOn_monomialCurvature_two`: the threshold (J.140).
-/

public section

open Set

namespace LearningTheory

variable {q d z C : ℝ}

/-- The derivative (J.138) of the curvature profile. -/
private lemma hasDerivAt_monomialCurvature (q d : ℝ) {z t : ℝ} (htz : 0 < t + z)
    (hat : 0 < (2 * q - 1) * t + z) :
    HasDerivAt (fun t => -(t * ((d + 2) * z + (d - 2) * (2 * q - 1) * t))
        / ((t + z) ^ q * ((2 * q - 1) * t + z) ^ 2))
      ((q * (d - 2) * (2 * q - 1) ^ 2 * t ^ 3 + (2 * q - 1) * ((2 * q - 1) * d + 6) * z * t ^ 2
          - (8 + q * (d - 14)) * z ^ 2 * t - (d + 2) * z ^ 3)
        / ((t + z) ^ q * (t + z) * ((2 * q - 1) * t + z) ^ 3)) t := by
  have hrp : (t + z) ^ q ≠ 0 := (Real.rpow_pos_of_pos htz q).ne'
  have hnum := ((hasDerivAt_id t).mul (((hasDerivAt_id t).const_mul
    ((d - 2) * (2 * q - 1))).const_add ((d + 2) * z))).neg
  have hden := (((hasDerivAt_id t).add_const z).rpow_const (p := q) (Or.inl htz.ne')).mul
    ((((hasDerivAt_id t).const_mul (2 * q - 1)).add_const z).fun_pow 2)
  refine (hnum.div hden (mul_ne_zero hrp (pow_ne_zero 2 hat.ne'))).congr_deriv ?_
  simp only [id, Pi.mul_apply, Pi.neg_apply]
  rw [Real.rpow_sub_one htz.ne']
  have := htz.ne'
  have := hat.ne'
  field_simp
  ring

/-- If the cubic of (J.138) vanishes at `C > 0`, then the curvature profile decreases on `[0, C]`
and increases on `[C, ∞)`. -/
theorem strictAntiOn_strictMonoOn_monomialCurvature (hq : 1 / 2 < q) (hd : 2 ≤ d) (hz : 0 < z)
    (hC : 0 < C)
    (hroot : q * (d - 2) * (2 * q - 1) ^ 2 * C ^ 3
      + (2 * q - 1) * ((2 * q - 1) * d + 6) * z * C ^ 2
      - (8 + q * (d - 14)) * z ^ 2 * C - (d + 2) * z ^ 3 = 0) :
    let R : ℝ → ℝ := fun t => -(t * ((d + 2) * z + (d - 2) * (2 * q - 1) * t))
      / ((t + z) ^ q * ((2 * q - 1) * t + z) ^ 2)
    StrictAntiOn R (Icc 0 C) ∧ StrictMonoOn R (Ici C) := by
  intro R
  set p : ℝ → ℝ := fun t => q * (d - 2) * (2 * q - 1) ^ 2 * t ^ 3
    + (2 * q - 1) * ((2 * q - 1) * d + 6) * z * t ^ 2
    - (8 + q * (d - 14)) * z ^ 2 * t - (d + 2) * z ^ 3 with hp
  have ha : 0 < 2 * q - 1 := by linarith
  have h3 : 0 ≤ q * (d - 2) * (2 * q - 1) ^ 2 :=
    mul_nonneg (mul_nonneg (by linarith) (by linarith)) (sq_nonneg _)
  have h2 : 0 < (2 * q - 1) * ((2 * q - 1) * d + 6) * z :=
    mul_pos (mul_pos ha (by nlinarith)) hz
  have h0 : 0 < (d + 2) * z ^ 3 := mul_pos (by linarith) (pow_pos hz 3)
  -- `p t / t` is strictly increasing
  have hmono : ∀ s t : ℝ, 0 < s → s < t → p s * t < p t * s := fun s t hs hst => by
    have ht : 0 < t := hs.trans hst
    have e : p t * s - p s * t = (t - s) * (q * (d - 2) * (2 * q - 1) ^ 2 * (s * t) * (s + t)
        + (2 * q - 1) * ((2 * q - 1) * d + 6) * z * (s * t) + (d + 2) * z ^ 3) := by
      simp only [hp]; ring
    have : 0 < (t - s) * (q * (d - 2) * (2 * q - 1) ^ 2 * (s * t) * (s + t)
        + (2 * q - 1) * ((2 * q - 1) * d + 6) * z * (s * t) + (d + 2) * z ^ 3) :=
      mul_pos (sub_pos.2 hst) (add_pos (add_pos_of_nonneg_of_pos
        (mul_nonneg (mul_nonneg h3 (by positivity)) (by positivity))
        (mul_pos h2 (mul_pos hs ht))) h0)
    linarith
  have hpC : p C = 0 := hroot
  have hneg : ∀ t, 0 < t → t < C → p t < 0 := fun t ht htC => by
    have h := hmono t C ht htC
    rw [hpC, zero_mul] at h
    exact neg_of_mul_neg_left h hC.le
  have hpos : ∀ t, C < t → 0 < p t := fun t htC => by
    have h := hmono C t hC htC
    rw [hpC, zero_mul] at h
    exact pos_of_mul_pos_left h hC.le
  have hR : ∀ t, 0 ≤ t → HasDerivAt R
      (p t / ((t + z) ^ q * (t + z) * ((2 * q - 1) * t + z) ^ 3)) t := fun t ht =>
    hasDerivAt_monomialCurvature q d (by linarith) (by nlinarith)
  have hden : ∀ t, 0 ≤ t → 0 < (t + z) ^ q * (t + z) * ((2 * q - 1) * t + z) ^ 3 := fun t ht => by
    have htz : 0 < t + z := by linarith
    have hat : 0 < (2 * q - 1) * t + z := by nlinarith
    exact mul_pos (mul_pos (Real.rpow_pos_of_pos htz q) htz) (pow_pos hat 3)
  constructor
  · refine strictAntiOn_of_deriv_neg (convex_Icc 0 C)
      (fun t ht => (hR t ht.1).continuousAt.continuousWithinAt) fun t ht => ?_
    rw [interior_Icc] at ht
    rw [(hR t ht.1.le).deriv]
    exact div_neg_of_neg_of_pos (hneg t ht.1 ht.2) (hden t ht.1.le)
  · refine strictMonoOn_of_deriv_pos (convex_Ici C)
      (fun t ht => (hR t (hC.le.trans ht)).continuousAt.continuousWithinAt) fun t ht => ?_
    rw [interior_Ici] at ht
    rw [(hR t (hC.trans ht).le).deriv]
    exact div_pos (hpos t ht) (hden t (hC.trans ht).le)

/-- **The curvature of a monomial network is not monotonic**: it decreases and then increases. -/
theorem exists_strictAntiOn_strictMonoOn_monomialCurvature (hq : 1 / 2 < q) (hd : 2 ≤ d)
    (hz : 0 < z) :
    let R : ℝ → ℝ := fun t => -(t * ((d + 2) * z + (d - 2) * (2 * q - 1) * t))
      / ((t + z) ^ q * ((2 * q - 1) * t + z) ^ 2)
    ∃ C, 0 < C ∧ StrictAntiOn R (Icc 0 C) ∧ StrictMonoOn R (Ici C) := by
  intro R
  set p : ℝ → ℝ := fun t => q * (d - 2) * (2 * q - 1) ^ 2 * t ^ 3
    + (2 * q - 1) * ((2 * q - 1) * d + 6) * z * t ^ 2
    - (8 + q * (d - 14)) * z ^ 2 * t - (d + 2) * z ^ 3 with hp
  have ha : 0 < 2 * q - 1 := by linarith
  have h3 : 0 ≤ q * (d - 2) * (2 * q - 1) ^ 2 :=
    mul_nonneg (mul_nonneg (by linarith) (by linarith)) (sq_nonneg _)
  set c₂ := (2 * q - 1) * ((2 * q - 1) * d + 6) * z with hc₂
  have h2 : 0 < c₂ := mul_pos (mul_pos ha (by nlinarith)) hz
  set c₁ := (8 + q * (d - 14)) * z ^ 2 with hc₁
  set c₀ := (d + 2) * z ^ 3 with hc₀
  have h0 : 0 < c₀ := mul_pos (by linarith) (pow_pos hz 3)
  set M := 1 + (|c₁| + c₀) / c₂ with hM
  have hM1 : 1 ≤ M := le_add_of_nonneg_right (div_nonneg (by positivity) h2.le)
  have hpM : 0 < p M := by
    have hcM : c₂ * M = c₂ + |c₁| + c₀ := by rw [hM]; field_simp; ring
    have h : (c₂ + |c₁| + c₀) * M ≤ c₂ * M ^ 2 := le_of_eq (by rw [← hcM]; ring)
    have h1 : c₁ * M ≤ |c₁| * M := mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith)
    have h4 : c₀ ≤ c₀ * M := le_mul_of_one_le_right h0.le hM1
    have h5 : 0 ≤ q * (d - 2) * (2 * q - 1) ^ 2 * M ^ 3 := mul_nonneg h3 (pow_nonneg
      (by linarith) 3)
    have h6 : 0 < c₂ * M := mul_pos h2 (by linarith)
    have e : p M = q * (d - 2) * (2 * q - 1) ^ 2 * M ^ 3 + c₂ * M ^ 2 - c₁ * M - c₀ := rfl
    nlinarith
  have hp0 : p 0 < 0 := by
    have : p 0 = -c₀ := by simp only [hp, hc₀]; ring
    linarith
  obtain ⟨C, hC, hpC⟩ := intermediate_value_Ioo (by linarith : (0 : ℝ) ≤ M)
    (by fun_prop : ContinuousOn p (Icc 0 M)) ⟨hp0, hpM⟩
  exact ⟨C, hC.1, strictAntiOn_strictMonoOn_monomialCurvature hq hd hz hC.1 hpC⟩

/-- **The threshold in two dimensions**, Eqs. (J.139)–(J.140). -/
theorem strictAntiOn_strictMonoOn_monomialCurvature_two (hq : 1 / 2 < q) (hz : 0 < z) :
    let R : ℝ → ℝ := fun t => -(t * (4 * z)) / ((t + z) ^ q * ((2 * q - 1) * t + z) ^ 2)
    let C := (√(17 * q ^ 2 - 8 * q) - 3 * q + 2) / (2 * (2 * q ^ 2 + q - 1)) * z
    StrictAntiOn R (Icc 0 C) ∧ StrictMonoOn R (Ici C) := by
  intro R C
  have hA : 0 < 2 * q ^ 2 + q - 1 := by nlinarith
  have hD : 0 ≤ 17 * q ^ 2 - 8 * q := by nlinarith
  have hs := Real.sq_sqrt hD
  have hC : 0 < C := by
    refine mul_pos (div_pos ?_ (by positivity)) hz
    have : 3 * q - 2 < √(17 * q ^ 2 - 8 * q) := by
      rcases lt_or_ge (3 * q - 2) 0 with h | h
      · exact h.trans_le (Real.sqrt_nonneg _)
      · exact (Real.lt_sqrt h).2 (by nlinarith)
    linarith
  have e2 : 2 * (2 * q ^ 2 + q - 1) * C = (√(17 * q ^ 2 - 8 * q) - 3 * q + 2) * z := by
    simp only [C]
    rw [← mul_assoc, mul_div_cancel₀ _ (by positivity)]
  have hroot : (2 * q ^ 2 + q - 1) * C ^ 2 + (3 * q - 2) * z * C - z ^ 2 = 0 := by
    refine (mul_eq_zero.1 (?_ : 4 * (2 * q ^ 2 + q - 1) * _ = 0)).resolve_left (by positivity)
    linear_combination (2 * (2 * q ^ 2 + q - 1) * C
      + (√(17 * q ^ 2 - 8 * q) - 3 * q + 2) * z + 2 * (3 * q - 2) * z) * e2 + z ^ 2 * hs
  have h := strictAntiOn_strictMonoOn_monomialCurvature (d := 2) hq le_rfl hz hC
    (by linear_combination 4 * z * hroot)
  have e : R = fun t => -(t * (((2 : ℝ) + 2) * z + (2 - 2) * (2 * q - 1) * t))
      / ((t + z) ^ q * ((2 * q - 1) * t + z) ^ 2) := funext fun t => by simp only [R]; ring
  rw [e]
  exact h

end LearningTheory
