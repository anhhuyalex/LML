/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import TauCeti.Probability.Distributions.Gaussian.IsoperimetricProfile
import LeanMachineLearning.ForMathlib.Analysis.Calculus.NegQuadraticBound
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import TauCeti.Probability.Distributions.Gaussian.Quantile

/-!
# Two-point inequalities for the Gaussian isoperimetric function

Let `I = φ ∘ Φ⁻¹` be the Gaussian isoperimetric function,
`TauCeti.Probability.gaussianIsoperimetricProfile`. It satisfies `I' = -Φ⁻¹` and `I I'' = -1`, so
the second derivative of `I ^ 2` is `2 (I') ^ 2 - 2`, and `(I') ^ 2 = -2 log (√(2π) I)`. We prove
the inequalities for one Bernoulli variable that give Bobkov's inequality and the inequality
of Tillich and Zémor on the cube.

## Main results

* `TauCeti.Probability.gaussianIsoperimetricProfile_add_div_two_le`: Bobkov's inequality for a
  random sign.
* `TauCeti.Probability.gaussianIsoperimetricProfile_mul_add_one_sub_mul_le`: the inequality of
  Tillich and Zémor for a Bernoulli variable with an arbitrary parameter.

## References

* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities*, Oxford University Press
  (2013), Lemmas 10.4, 10.5 and 10.9.
-/

public section

open Set Real ProbabilityTheory

namespace TauCeti.Probability

/-- The Gaussian isoperimetric function `φ ∘ Φ⁻¹`. -/
local notation "I" => gaussianIsoperimetricProfile

/-- The quantile function `Φ⁻¹` of the standard Gaussian law. -/
local notation "Q" => MeasureTheory.Measure.quantile (gaussianReal 0 1)

variable {a b c p t u : ℝ}

/-- The square of the Gaussian quantile function in terms of the isoperimetric function:
`Φ⁻¹ ^ 2 = -2 log (√(2π) I)`. -/
theorem sq_quantile_gaussianReal_eq_neg_two_mul_log (hu : u ∈ Ioo 0 1) :
    Q u ^ 2 = -(2 * log (√(2 * π) * I u)) := by
  have h : √(2 * π) * I u = exp (-Q u ^ 2 / 2) := by
    rw [gaussianIsoperimetricProfile_of_mem_Ioo hu, gaussianPDFReal]
    simp [← mul_assoc, pi_pos.le, pi_ne_zero]
  rw [h, log_exp]
  ring

/-- The difference of the squares of two Gaussian quantiles. -/
theorem sq_quantile_gaussianReal_sub_sq (ht : t ∈ Ioo 0 1) (hu : u ∈ Ioo 0 1) :
    Q t ^ 2 - Q u ^ 2 = 2 * log (I u) - 2 * log (I t) := by
  have h : √(2 * π) ≠ 0 := by positivity
  rw [sq_quantile_gaussianReal_eq_neg_two_mul_log ht,
    sq_quantile_gaussianReal_eq_neg_two_mul_log hu,
    log_mul h (gaussianIsoperimetricProfile_pos_iff.2 ht).ne',
    log_mul h (gaussianIsoperimetricProfile_pos_iff.2 hu).ne']
  ring

/-- The derivative of `I ^ 2`. -/
private lemma hasDerivAt_sq (hu : u ∈ Ioo 0 1) :
    HasDerivAt (fun u => I u ^ 2) (-(2 * I u * Q u)) u :=
  ((hasDerivAt_gaussianIsoperimetricProfile hu).pow 2).congr_deriv (by ring)

/-- The second derivative of `I ^ 2`. -/
private lemma hasDerivAt_neg_mul (hu : u ∈ Ioo 0 1) :
    HasDerivAt (fun u => -(2 * I u * Q u)) (2 * Q u ^ 2 - 2) u := by
  have h := (gaussianIsoperimetricProfile_pos_iff.2 hu).ne'
  have hq := hasDerivAt_quantile_gaussianReal 0 1 hu
  rw [← gaussianIsoperimetricProfile_of_mem_Ioo hu] at hq
  refine (((hasDerivAt_gaussianIsoperimetricProfile hu).const_mul 2).mul hq).neg.congr_deriv ?_
  field_simp
  ring

/-- **The first inequality of Lemma 10.5** of Boucheron, Lugosi and Massart, for `x` of any sign.
The second derivative in `x` is nonnegative, since `I` is concave and so `log I` is concave. -/
theorem two_mul_sq_quantile_mul_sq_le (hc : c ∈ Ioo 0 1) {x : ℝ} (h1 : c + x ∈ Ioo 0 1)
    (h2 : c - x ∈ Ioo 0 1) :
    2 * Q c ^ 2 * x ^ 2 ≤ I (c + x) ^ 2 + I (c - x) ^ 2 + 2 * x ^ 2 - 2 * I c ^ 2 := by
  have hm (t : ℝ) (ht : t ∈ uIcc 0 x) : c + t ∈ Ioo 0 1 ∧ c - t ∈ Ioo 0 1 := by
    simp only [mem_Ioo, mem_uIcc] at *
    rcases ht with ht | ht <;> exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  have hplus (t : ℝ) : HasDerivAt (fun t => c + t) 1 t := (hasDerivAt_id t).const_add c
  have hminus (t : ℝ) : HasDerivAt (fun t => c - t) (-1) t := (hasDerivAt_id t).const_sub c
  have h := add_mul_sub_add_mul_sq_le_of_le_deriv_deriv (a := 0) (y := 0) (x := x)
    (f := fun t => I (c + t) ^ 2 + I (c - t) ^ 2 + (2 - 2 * Q c ^ 2) * t ^ 2)
    (f' := fun t => -(2 * I (c + t) * Q (c + t)) - -(2 * I (c - t) * Q (c - t)) +
      2 * (2 - 2 * Q c ^ 2) * t)
    (f'' := fun t => 2 * Q (c + t) ^ 2 - 2 + (2 * Q (c - t) ^ 2 - 2) + 2 * (2 - 2 * Q c ^ 2))
    (fun t ht => (((((hasDerivAt_sq (hm t ht).1).comp t (hplus t))).add
      ((hasDerivAt_sq (hm t ht).2).comp t (hminus t))).add
        ((hasDerivAt_pow 2 t).const_mul (2 - 2 * Q c ^ 2))).congr_deriv (by push_cast; ring))
    (fun t ht => (((((hasDerivAt_neg_mul (hm t ht).1).comp t (hplus t))).sub
      ((hasDerivAt_neg_mul (hm t ht).2).comp t (hminus t))).add
        ((hasDerivAt_id t).const_mul (2 * (2 - 2 * Q c ^ 2)))).congr_deriv (by ring))
    (fun t ht => by
      obtain ⟨h3, h4⟩ := hm t ht
      have h5 := sq_quantile_gaussianReal_sub_sq h3 hc
      have h6 := sq_quantile_gaussianReal_sub_sq h4 hc
      have h7 := strictConcaveOn_gaussianIsoperimetricProfile.concaveOn.2
        (Ioo_subset_Icc_self h3) (Ioo_subset_Icc_self h4)
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      simp only [smul_eq_mul, show 1 / 2 * (c + t) + 1 / 2 * (c - t) = c by ring] at h7
      have p3 := gaussianIsoperimetricProfile_pos_iff.2 h3
      have p4 := gaussianIsoperimetricProfile_pos_iff.2 h4
      have p5 := gaussianIsoperimetricProfile_pos_iff.2 hc
      have h8 : log (I (c + t) * I (c - t)) ≤ log (I c ^ 2) := log_le_log (by positivity)
        (by nlinarith [sq_nonneg (I (c + t) - I (c - t))])
      rw [log_mul p3.ne' p4.ne', log_pow] at h8
      push_cast at h8
      linarith)
  simp only [add_zero, sub_zero] at h
  linarith

/-- **The second inequality of Lemma 10.5** of Boucheron, Lugosi and Massart, where `-Φ⁻¹` is the
derivative of `I`; the case `x = 0` is included. -/
theorem sq_gaussianIsoperimetricProfile_sub_sq_mem (hc2 : c ≤ 1 / 2) {x : ℝ} (hx : 0 ≤ x)
    (h1 : c + x ∈ Ioo 0 1)
    (h2 : c - x ∈ Ioo 0 1) :
    0 ≤ I (c + x) ^ 2 - I (c - x) ^ 2 ∧
      I (c + x) ^ 2 - I (c - x) ^ 2 ≤ -(4 * I c * Q c * x) := by
  have hm (t : ℝ) (ht : t ∈ uIcc 0 x) : 0 ≤ t ∧ c + t ∈ Ioo 0 1 ∧ c - t ∈ Ioo 0 1 := by
    rw [uIcc_of_le hx] at ht
    simp only [mem_Ioo, mem_Icc] at *
    exact ⟨ht.1, ⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  have hle (t : ℝ) (ht : t ∈ uIcc 0 x) : I (c - t) ≤ I (c + t) := by
    obtain ⟨h0, h3, h4⟩ := hm t ht
    have := strictConcaveOn_gaussianIsoperimetricProfile.concaveOn.min_le_of_mem_Icc
      (Ioo_subset_Icc_self h4) (y := 1 - (c - t))
      ⟨by linarith [h4.2], by linarith [h4.1]⟩ (z := c + t) ⟨by linarith, by linarith⟩
    simpa using this
  refine ⟨sub_nonneg.2 (pow_le_pow_left₀ (gaussianIsoperimetricProfile_nonneg _)
    (hle x right_mem_uIcc) 2), ?_⟩
  have hplus (t : ℝ) : HasDerivAt (fun t => c + t) 1 t := (hasDerivAt_id t).const_add c
  have hminus (t : ℝ) : HasDerivAt (fun t => c - t) (-1) t := (hasDerivAt_id t).const_sub c
  have h := add_mul_sub_add_mul_sq_le_of_le_deriv_deriv (a := 0) (y := 0) (x := x)
    (f := fun t => I (c - t) ^ 2 - I (c + t) ^ 2)
    (f' := fun t => -(-(2 * I (c - t) * Q (c - t))) - -(2 * I (c + t) * Q (c + t)))
    (f'' := fun t => 2 * Q (c - t) ^ 2 - 2 - (2 * Q (c + t) ^ 2 - 2))
    (fun t ht => (((hasDerivAt_sq (hm t ht).2.2).comp t (hminus t)).sub
      ((hasDerivAt_sq (hm t ht).2.1).comp t (hplus t))).congr_deriv (by ring))
    (fun t ht => ((((hasDerivAt_neg_mul (hm t ht).2.2).comp t (hminus t)).neg).sub
      ((hasDerivAt_neg_mul (hm t ht).2.1).comp t (hplus t))).congr_deriv (by ring))
    (fun t ht => by
      obtain ⟨h0, h3, h4⟩ := hm t ht
      have h5 := sq_quantile_gaussianReal_sub_sq h4 h3
      have := log_le_log (gaussianIsoperimetricProfile_pos_iff.2 h4) (hle t ht)
      linarith)
  simp only [add_zero, sub_zero] at h
  linarith

/-- Bobkov's inequality for two points, if `b ≤ a` and the mean is at most `1 / 2`. -/
private lemma two_point_aux (ha : a ∈ Ioo 0 1) (hb : b ∈ Ioo 0 1) (hba : b ≤ a) (hab : a + b ≤ 1) :
    I ((a + b) / 2) ≤
      (√(I a ^ 2 + ((a - b) / 2) ^ 2) + √(I b ^ 2 + ((a - b) / 2) ^ 2)) / 2 := by
  obtain ⟨c, hc⟩ : ∃ c, c = (a + b) / 2 := ⟨_, rfl⟩
  obtain ⟨x, hx⟩ : ∃ x, x = (a - b) / 2 := ⟨_, rfl⟩
  have e1 : c + x = a := by rw [hc, hx]; ring
  have e2 : c - x = b := by rw [hc, hx]; ring
  have hcm : c ∈ Ioo 0 1 := ⟨by linarith [ha.1, hb.1], by linarith [ha.2, hb.2]⟩
  have h1 :=
    two_mul_sq_quantile_mul_sq_le hcm (e1 ▸ ha) (e2 ▸ hb)
  obtain ⟨h2, h3⟩ :=
    sq_gaussianIsoperimetricProfile_sub_sq_mem (by linarith)
      (by linarith : 0 ≤ x) (e1 ▸ ha) (e2 ▸ hb)
  rw [← hc, ← hx]
  rw [e1, e2] at h1 h2 h3
  have h4 := pow_le_pow_left₀ h2 h3 2
  have h5 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 8 * I c ^ 2)
  set A := I a ^ 2 + x ^ 2 with hA
  set B := I b ^ 2 + x ^ 2 with hB
  have h6 : (4 * I c ^ 2 - A - B) ^ 2 ≤ 4 * (A * B) := by rw [hA, hB]; linarith
  have h7 := (le_abs_self _).trans (abs_le_sqrt h6)
  have h8 : √(4 * (A * B)) = 2 * (√A * √B) := by
    rw [sqrt_mul (by norm_num), sqrt_mul (by positivity), show (4 : ℝ) = 2 ^ 2 by norm_num,
      sqrt_sq zero_le_two]
  rw [h8] at h7
  have h9 := sq_sqrt (by positivity : 0 ≤ A)
  have h10 := sq_sqrt (by positivity : 0 ≤ B)
  refine le_of_sq_le_sq ?_ (by positivity)
  linarith

/-- The open unit square is dense in the closed one. -/
private lemma mem_closure_Ioo_prod_Ioo (ha : a ∈ Icc 0 1) (hb : b ∈ Icc 0 1) :
    (a, b) ∈ closure (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) := by
  rw [closure_prod_eq, closure_Ioo zero_ne_one]
  exact ⟨ha, hb⟩

/-- **Bobkov's inequality for one random sign** (Boucheron, Lugosi and Massart, Lemma 10.4): for
values `a` and `b` in `[0, 1]` and `x = (a - b) / 2`,
`I ((a + b) / 2) ≤ (√(I a ^ 2 + x ^ 2) + √(I b ^ 2 + x ^ 2)) / 2`. -/
theorem gaussianIsoperimetricProfile_add_div_two_le (ha : a ∈ Icc 0 1) (hb : b ∈ Icc 0 1) :
    I ((a + b) / 2) ≤
      (√(I a ^ 2 + ((a - b) / 2) ^ 2) + √(I b ^ 2 + ((a - b) / 2) ^ 2)) / 2 := by
  have hI := continuous_gaussianIsoperimetricProfile
  refine le_on_closure (s := Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) (f := fun z => I ((z.1 + z.2) / 2))
    (g := fun z => (√(I z.1 ^ 2 + ((z.1 - z.2) / 2) ^ 2) +
      √(I z.2 ^ 2 + ((z.1 - z.2) / 2) ^ 2)) / 2) (x := (a, b)) ?_ (by fun_prop) (by fun_prop)
    (mem_closure_Ioo_prod_Ioo ha hb)
  rintro ⟨a, b⟩ ⟨ha, hb⟩
  dsimp only at ha hb ⊢
  wlog hba : b ≤ a generalizing a b
  · have h := this b a hb ha (le_of_not_ge hba)
    have e : (b - a) / 2 = -((a - b) / 2) := by ring
    rwa [add_comm b a, add_comm √(I b ^ 2 + _), e, neg_sq] at h
  rcases le_total (a + b) 1 with hab | hab
  · exact two_point_aux ha hb hba hab
  · have h := two_point_aux (a := 1 - b) (b := 1 - a) ⟨by linarith [hb.2], by linarith [hb.1]⟩
      ⟨by linarith [ha.2], by linarith [ha.1]⟩ (by linarith) (by linarith)
    rw [show (1 - b + (1 - a)) / 2 = 1 - (a + b) / 2 by ring,
      show 1 - b - (1 - a) = a - b by ring] at h
    simpa only [gaussianIsoperimetricProfile_one_sub, add_comm √(I b ^ 2 + _)] using h

/-- The second derivative in the proof of `weighted_aux` is nonnegative. -/
private lemma weighted_second_deriv_nonneg (hp : 0 < p) (hp1 : p ≤ 1) (h3 : t ∈ Ioo 0 1)
    (hb : b ∈ Ioo 0 1) (h4 : p * t + (1 - p) * b ∈ Ioo 0 1) :
    0 ≤ p ^ 2 * (2 * Q t ^ 2 - 2 + 4 * log (1 / p)) +
      2 * p * (-(p * Q (p * t + (1 - p) * b)) * Q (p * t + (1 - p) * b) +
        (I (p * t + (1 - p) * b) - (1 - p) * I b) * (p * (I (p * t + (1 - p) * b))⁻¹)) := by
  have h5 := sq_quantile_gaussianReal_sub_sq h3 h4
  have h6 := strictConcaveOn_gaussianIsoperimetricProfile.concaveOn.2
    (Ioo_subset_Icc_self h3) (Ioo_subset_Icc_self hb) hp.le (sub_nonneg.2 hp1) (by ring)
  simp only [smul_eq_mul] at h6
  have p3 := gaussianIsoperimetricProfile_pos_iff.2 h3
  have p4 := gaussianIsoperimetricProfile_pos_iff.2 h4
  have hIb := mul_nonneg (sub_nonneg.2 hp1) (gaussianIsoperimetricProfile_nonneg b)
  set m := I (p * t + (1 - p) * b)
  set qm := Q (p * t + (1 - p) * b)
  have h7 := log_le_sub_one_of_pos (by positivity : 0 < p * I t / m)
  rw [log_div (by positivity) p4.ne', log_mul hp.ne' p3.ne'] at h7
  have h8 : p * I t / m ≤ 1 - (1 - p) * I b / m := by
    rw [← sub_nonneg, show 1 - (1 - p) * I b / m - p * I t / m =
      (m - (p * I t + (1 - p) * I b)) / m by field_simp; ring]
    exact div_nonneg (sub_nonneg.2 h6) p4.le
  have h9 : 0 ≤ (1 - p) * I b / m := div_nonneg hIb p4.le
  have h10 : p ^ 2 * (2 * Q t ^ 2 - 2 + 4 * log (1 / p)) +
      2 * p * (-(p * qm) * qm + (m - (1 - p) * I b) * (p * m⁻¹)) =
      2 * p ^ 2 * ((Q t ^ 2 - qm ^ 2) + 2 * log (1 / p) - (1 - p) * I b / m) := by
    field_simp
    ring
  rw [h10, h5, one_div, log_inv]
  exact mul_nonneg (by positivity) (by linarith)

/-- The squared form of the weighted inequality. The difference of the two sides and its derivative
vanish for `a = b`, and its second derivative in `a` is nonnegative. -/
private lemma weighted_aux (hp : 0 < p) (hp1 : p ≤ 1) (ha : a ∈ Ioo 0 1) (hb : b ∈ Ioo 0 1) :
    (I (p * a + (1 - p) * b) - (1 - p) * I b) ^ 2 ≤
      p ^ 2 * (I a ^ 2 + 2 * log (1 / p) * (a - b) ^ 2) := by
  have hm (t : ℝ) (ht : t ∈ uIcc b a) : t ∈ Ioo 0 1 ∧ p * t + (1 - p) * b ∈ Ioo 0 1 := by
    have h : t ∈ Ioo 0 1 := (ordConnected_Ioo.uIcc_subset hb ha) ht
    exact ⟨h, by simpa using (convex_Ioo (0 : ℝ) 1) h hb hp.le (sub_nonneg.2 hp1) (by ring)⟩
  have hG (t : ℝ) (ht : t ∈ uIcc b a) : HasDerivAt
      (fun t => I (p * t + (1 - p) * b) - (1 - p) * I b) (-(p * Q (p * t + (1 - p) * b))) t :=
    (((hasDerivAt_gaussianIsoperimetricProfile (hm t ht).2).comp t
      (((hasDerivAt_id t).const_mul p).add_const _)).sub_const _).congr_deriv (by ring)
  have hQ (t : ℝ) (ht : t ∈ uIcc b a) : HasDerivAt (fun t => Q (p * t + (1 - p) * b))
      (p * (I (p * t + (1 - p) * b))⁻¹) t := by
    have hq := hasDerivAt_quantile_gaussianReal 0 1 (hm t ht).2
    rw [← gaussianIsoperimetricProfile_of_mem_Ioo (hm t ht).2] at hq
    exact (hq.comp t (((hasDerivAt_id t).const_mul p).add_const _)).congr_deriv (by ring)
  have hl (t : ℝ) : HasDerivAt (fun t => t - b) 1 t := (hasDerivAt_id t).sub_const b
  have h := add_mul_sub_add_mul_sq_le_of_le_deriv_deriv (a := 0) (y := b) (x := a)
    (f := fun t => p ^ 2 * (I t ^ 2 + 2 * log (1 / p) * (t - b) ^ 2) -
      (I (p * t + (1 - p) * b) - (1 - p) * I b) ^ 2)
    (f' := fun t => p ^ 2 * (-(2 * I t * Q t) + 4 * log (1 / p) * (t - b)) +
      2 * p * ((I (p * t + (1 - p) * b) - (1 - p) * I b) * Q (p * t + (1 - p) * b)))
    (f'' := fun t => p ^ 2 * (2 * Q t ^ 2 - 2 + 4 * log (1 / p)) +
      2 * p * (-(p * Q (p * t + (1 - p) * b)) * Q (p * t + (1 - p) * b) +
        (I (p * t + (1 - p) * b) - (1 - p) * I b) * (p * (I (p * t + (1 - p) * b))⁻¹)))
    (fun t ht => ((((hasDerivAt_sq (hm t ht).1).add
      (((hl t).pow 2).const_mul (2 * log (1 / p)))).const_mul (p ^ 2)).sub
        ((hG t ht).pow 2)).congr_deriv (by push_cast; ring))
    (fun t ht => ((((hasDerivAt_neg_mul (hm t ht).1).add
      ((hl t).const_mul (4 * log (1 / p)))).const_mul (p ^ 2)).add
        (((hG t ht).mul (hQ t ht)).const_mul (2 * p))).congr_deriv (by ring))
    (fun t ht => weighted_second_deriv_nonneg hp hp1 (hm t ht).1 hb (hm t ht).2)
  have e : p * b + (1 - p) * b = b := by ring
  simp only [e] at h
  linarith

/-- **The inequality of Tillich and Zémor for one Bernoulli variable** (Boucheron, Lugosi and
Massart, Lemma 10.9): a variable takes the value `a` with probability `p` and the value `b`
otherwise. In the book `b ≤ a`; the proof does not need this. -/
theorem gaussianIsoperimetricProfile_mul_add_one_sub_mul_le (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (ha : a ∈ Icc 0 1) (hb : b ∈ Icc 0 1) :
    I (p * a + (1 - p) * b) ≤
      p * √(I a ^ 2 + 2 * log (1 / p) * (a - b) ^ 2) + (1 - p) * I b := by
  rcases hp.eq_or_lt with rfl | hp
  · simp
  have hI := continuous_gaussianIsoperimetricProfile
  refine le_on_closure (s := Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1)
    (f := fun z => I (p * z.1 + (1 - p) * z.2))
    (g := fun z => p * √(I z.1 ^ 2 + 2 * log (1 / p) * (z.1 - z.2) ^ 2) + (1 - p) * I z.2)
    (x := (a, b)) ?_ (by fun_prop) (by fun_prop) (mem_closure_Ioo_prod_Ioo ha hb)
  rintro ⟨a, b⟩ ⟨ha, hb⟩
  have h := (le_abs_self _).trans (abs_le_sqrt (weighted_aux hp hp1 ha hb))
  rw [sqrt_mul (by positivity), sqrt_sq hp.le] at h
  exact sub_le_iff_le_add.1 h

end TauCeti.Probability
