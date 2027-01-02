/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import TauCeti.MeasureTheory.Integral.Entropy.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntegrableOn
import TauCeti.MeasureTheory.Integral.Entropy.Duality

/-!
# The entropy of the exponential of a maximum

Let `X i`, `i ∈ S`, be centered functions on a probability space with `|X i| ≤ 1`, and let `c i` be
real numbers. Let `τ y` be an index at which `c i + X i y` is largest, and `g y` the largest value.
For `t ≥ 0`,

`(1 + K) Ent (e ^ (t g)) ≤ K ∫ e ^ (t g) t X τ + t² / 2 e ^ (2 t) ∫ e ^ (t g) v τ`,

where `K = t e ^ (2 t)` and `v i` is the variance of `X i`. There is a similar inequality for
`e ^ (-g)`, if the functions `Y i` in place of `X i` are normalized by `∫ e ^ (-Y i) = 1`. These are
the inequalities for one coordinate in the proof of the inequalities of Klein and Rio for suprema of
empirical processes.

The original proof averages over the conditional law of the index of the maximum. Here the entropy
of `e ^ g` is compared with the entropy of the function of each single index. The result is then
applied to the index `τ y` and integrated over `y`.

## Main results

* `MeasureTheory.entropy_exp_le_entropy_exp_add`: a comparison of the entropies of two functions.
* `MeasureTheory.mul_entropy_exp_le_of_isMax`: the inequality for the exponential of a maximum.
* `MeasureTheory.mul_entropy_exp_neg_le_of_isMax`: the inequality for the exponential of a minimum.

## References

* T. Klein and E. Rio, *Concentration around the mean for maxima of empirical processes*, Ann.
  Probab. 33 (2005), 1060–1077, Sections 3 and 4.
* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities*, Oxford University Press
  (2013), Theorems 12.9 and 12.10.
-/

public section

open MeasureTheory Real Set

namespace MeasureTheory

variable {β : Type*} [MeasurableSpace β] {μ : Measure β} [IsProbabilityMeasure μ]

private lemma integrable_exp_mul_of_abs_le {g k : β → ℝ} (hg : Measurable g) (hk : Measurable k)
    {A B : ℝ} (hgA : ∀ y, |g y| ≤ A) (hkB : ∀ y, |k y| ≤ B) :
    Integrable (fun y ↦ exp (g y) * k y) μ :=
  .of_bound (by fun_prop) (exp A * B) (.of_forall fun y ↦ by
    rw [norm_mul, norm_of_nonneg (exp_nonneg _), norm_eq_abs]
    exact mul_le_mul (exp_le_exp.2 ((le_abs_self _).trans (hgA y))) (hkB y) (abs_nonneg _)
      (exp_nonneg _))

private lemma integrable_exp_of_abs_le {g : β → ℝ} (hg : Measurable g) {A : ℝ}
    (hgA : ∀ y, |g y| ≤ A) : Integrable (fun y ↦ exp (g y)) μ := by
  simpa using integrable_exp_mul_of_abs_le (μ := μ) hg (measurable_const (a := (1 : ℝ))) hgA
    (B := 1) (by simp)

/-- **Comparison of two entropies**: if `(e ^ g - e ^ h) (g - log ∫ e ^ g) ≤ K (e ^ g - e ^ h)`,
then `Ent (e ^ g) ≤ Ent (e ^ h) + K (∫ e ^ g - ∫ e ^ h)`. The constant `K` may have any sign. -/
theorem entropy_exp_le_entropy_exp_add {g h : β → ℝ} (hg : Measurable g) (hh : Measurable h)
    {A B K : ℝ} (hgA : ∀ y, |g y| ≤ A) (hhB : ∀ y, |h y| ≤ B)
    (hK : ∀ y, (exp (g y) - exp (h y)) * (g y - log (∫ z, exp (g z) ∂μ)) ≤
      K * (exp (g y) - exp (h y))) :
    μ.entropy (fun y ↦ exp (g y)) ≤
      μ.entropy (fun y ↦ exp (h y)) + K * (∫ y, exp (g y) ∂μ - ∫ y, exp (h y) ∂μ) := by
  set m := ∫ z, exp (g z) ∂μ with hm
  have hgi := integrable_exp_of_abs_le (μ := μ) hg hgA
  have hhi := integrable_exp_of_abs_le (μ := μ) hh hhB
  have hm0 : 0 < m := integral_exp_pos hgi
  have hgl := integrable_exp_mul_of_abs_le (μ := μ) hg hg hgA hgA
  have hhl := integrable_exp_mul_of_abs_le (μ := μ) hh hh hhB hhB
  have hhg := integrable_exp_mul_of_abs_le (μ := μ) hh hg hhB hgA
  have hent : μ.entropy (fun y ↦ exp (g y)) = ∫ y, exp (g y) * (g y - log m) ∂μ := by
    simp only [mul_sub, Measure.entropy_def, log_exp]
    rw [integral_sub hgl (hgi.mul_const _), integral_mul_const]
  have hone : ∫ y, exp (g y - log m) ∂μ = 1 := by
    simp only [exp_sub, exp_log hm0]
    rw [integral_div, ← hm, div_self hm0.ne']
  have hW : Integrable (fun y ↦ (g y - log m) * exp (h y)) μ :=
    (hhg.sub (hhi.mul_const (log m))).congr (.of_forall fun y ↦ by simp only [Pi.sub_apply]; ring)
  have hdual := Measure.integral_mul_le_entropy_add_mul_log_integral_exp μ
    (g := fun y ↦ exp (h y)) (W := fun y ↦ g y - log m) (.of_forall fun y ↦ exp_nonneg _) hhi
    (by simpa using hhl)
    ((hgi.div_const m).congr (.of_forall fun y ↦ by simp [exp_sub, exp_log hm0])) hW
  rw [hone, log_one, mul_zero, add_zero] at hdual
  have hgW : Integrable (fun y ↦ exp (g y) * (g y - log m)) μ :=
    (hgl.sub (hgi.mul_const (log m))).congr (.of_forall fun y ↦ by simp only [Pi.sub_apply]; ring)
  have hint : ∫ y, (exp (g y) * (g y - log m) - (g y - log m) * exp (h y)) ∂μ ≤
      ∫ y, K * (exp (g y) - exp (h y)) ∂μ :=
    integral_mono (hgW.sub hW) ((hgi.sub hhi).const_mul K) fun y ↦ by
      simpa only [sub_mul, mul_comm (g y - log m)] using hK y
  rw [integral_sub hgW hW, integral_const_mul, integral_sub hgi hhi] at hint
  rw [hent]
  linarith

/-- The difference of two values of the exponential function, by the larger one. -/
private lemma exp_sub_exp_le {a b : ℝ} : exp b - exp a ≤ exp b * (b - a) := by
  have h := mul_le_mul_of_nonneg_left (add_one_le_exp (a - b)) (exp_nonneg b)
  rw [← exp_add, add_sub_cancel] at h
  linarith

private lemma one_sub_sq_div_two_le {v : ℝ} (hv : 0 ≤ v) : 1 - v ^ 2 / 2 ≤ (1 + v) * exp (-v) := by
  have hd (x : ℝ) : HasDerivAt (fun v ↦ (1 + v) * exp (-v) + v ^ 2 / 2) (x * (1 - exp (-x))) x := by
    have h := (((hasDerivAt_id x).const_add 1).mul (hasDerivAt_neg x).exp).add
      ((hasDerivAt_pow 2 x).div_const 2)
    refine h.congr_deriv ?_
    simp only [id_eq]
    push_cast
    ring
  have hmono : MonotoneOn (fun v ↦ (1 + v) * exp (-v) + v ^ 2 / 2) (Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0) (fun x _ ↦ (hd x).continuousAt.continuousWithinAt)
      (fun x _ ↦ (hd x).differentiableAt.differentiableWithinAt) fun x hx ↦ by
        rw [interior_Ici, mem_Ioi] at hx
        rw [(hd x).deriv]
        exact mul_nonneg hx.le (sub_nonneg.2 (exp_le_one_iff.2 (by linarith)))
  have h := hmono (mem_Ici.2 le_rfl) (mem_Ici.2 hv) hv
  simp only [neg_zero, exp_zero] at h
  linarith

private lemma exp_remainder_le {t x : ℝ} (ht : 0 ≤ t) (hx : x ≤ 1) :
    exp (t * x) * (t * x) - exp (t * x) + 1 + t * (1 - exp (t * x)) ≤
      -t ^ 2 * x + t ^ 2 / 2 * x ^ 2 := by
  obtain ⟨u, hu⟩ : ∃ u, u = t * x := ⟨_, rfl⟩
  have hut : u ≤ t := hu ▸ mul_le_of_le_one_right ht hx
  have h1 := mul_nonneg (sub_nonneg.2 hut) (sub_nonneg.2 (add_one_le_exp u))
  suffices h : 1 + u + u ^ 2 / 2 - exp u ≤ (t - u) * (exp u - (u + 1)) by
    rw [← hu]
    linear_combination h + (u / 2 + t * x / 2 - t) * hu
  rcases le_total 0 u with h0 | h0
  · linarith [quadratic_le_exp_of_nonneg h0]
  · have h2 := one_sub_sq_div_two_le (neg_nonneg.2 h0)
    have h3 := mul_nonneg ht (sub_nonneg.2 (add_one_le_exp u))
    rw [neg_neg] at h2
    linarith

/-- Integration of a pointwise bound for the entropy of `e ^ g`, whose right side contains
`e ^ g (g - log ∫ e ^ g)`, a function with the integral `Ent (e ^ g)`. -/
private lemma entropy_exp_le_of_forall_le {g u v : β → ℝ} (hg : Measurable g) (hu : Measurable u)
    (hv : Measurable v) {A B C p q s : ℝ} (hgA : ∀ y, |g y| ≤ A) (huB : ∀ y, |u y| ≤ B)
    (hvC : ∀ y, |v y| ≤ C)
    (h : ∀ y, μ.entropy (fun z ↦ exp (g z)) ≤ p * (exp (g y) * v y) + q * (exp (g y) * u y +
      s * (exp (g y) * g y - log (∫ z, exp (g z) ∂μ) * exp (g y)))) :
    μ.entropy (fun y ↦ exp (g y)) ≤ p * ∫ y, exp (g y) * v y ∂μ +
      q * (∫ y, exp (g y) * u y ∂μ + s * μ.entropy (fun y ↦ exp (g y))) := by
  have hgi := integrable_exp_of_abs_le (μ := μ) hg hgA
  have h1 := integrable_exp_mul_of_abs_le (μ := μ) hg hv hgA hvC
  have h2 := integrable_exp_mul_of_abs_le (μ := μ) hg hu hgA huB
  have h3 := integrable_exp_mul_of_abs_le (μ := μ) hg hg hgA hgA
  have h4 := (h3.sub (hgi.const_mul (log (∫ z, exp (g z) ∂μ)))).const_mul s
  have hD : ∫ y, (exp (g y) * g y - log (∫ z, exp (g z) ∂μ) * exp (g y)) ∂μ =
      μ.entropy fun y ↦ exp (g y) := by
    rw [integral_sub h3 (hgi.const_mul _), integral_const_mul, Measure.entropy_def]
    simp only [log_exp]
    ring
  have hint := integral_mono (integrable_const _)
    ((h1.const_mul p).add ((h2.add h4).const_mul q)) h
  have h5 := integral_add (h1.const_mul p) ((h2.add h4).const_mul q)
  have h6 := integral_add h2 h4
  simp only [Pi.add_apply, Pi.sub_apply, integral_const_mul, integral_const, probReal_univ,
    one_smul] at hint h5 h6
  rwa [h5, h6, hD] at hint

section Single

variable {g : β → ℝ} {A : ℝ}

/-- If `c + Y ≤ g` and `∫ e ^ (-Y) = 1`, then `∫ e ^ (-g) ≤ e ^ (-c)`. -/
private lemma log_integral_exp_neg_le {Y : β → ℝ} {b c : ℝ} (hg : Measurable g)
    (hgA : ∀ y, |-g y| ≤ A) (hY : Measurable Y) (hYb : ∀ y, |Y y| ≤ b)
    (hY1 : ∫ y, exp (-Y y) ∂μ = 1) (hle : ∀ y, c + Y y ≤ g y) :
    log (∫ y, exp (-g y) ∂μ) ≤ -c := by
  have hgi : Integrable (fun y ↦ exp (-g y)) μ := integrable_exp_of_abs_le hg.neg hgA
  rw [log_le_iff_le_exp (integral_exp_pos hgi)]
  calc ∫ y, exp (-g y) ∂μ ≤ ∫ y, exp (-c) * exp (-Y y) ∂μ :=
        integral_mono hgi ((integrable_exp_of_abs_le (μ := μ) hY.neg (A := b) fun y ↦ by
          rw [Pi.neg_apply, abs_neg]; exact hYb y).const_mul _) fun y ↦ by
            rw [← exp_add]
            exact exp_le_exp.2 (by linarith [hle y])
    _ = exp (-c) := by rw [integral_const_mul, hY1, mul_one]

/-- If `t (c + X) ≤ g` for a centered function `X`, then `e ^ (t c) ≤ ∫ e ^ g`. -/
private lemma le_log_integral_exp {X : β → ℝ} {c t : ℝ} (hg : Measurable g)
    (hgA : ∀ y, |g y| ≤ A) (hX : Integrable X μ) (hmean : ∫ y, X y ∂μ = 0)
    (hle : ∀ y, t * (c + X y) ≤ g y) : t * c ≤ log (∫ y, exp (g y) ∂μ) := by
  have hgi := integrable_exp_of_abs_le (μ := μ) hg hgA
  rw [le_log_iff_exp_le (integral_exp_pos hgi)]
  calc exp (t * c) = ∫ y, exp (t * c) * (1 + t * X y) ∂μ := by
        rw [integral_const_mul, integral_add (integrable_const _) (hX.const_mul t),
          integral_const_mul, hmean]
        simp
    _ ≤ ∫ y, exp (g y) ∂μ := by
        refine integral_mono (((integrable_const _).add (hX.const_mul t)).const_mul _) hgi
          fun y ↦ ?_
        calc exp (t * c) * (1 + t * X y) ≤ exp (t * c) * exp (t * X y) := by
              gcongr
              linarith [add_one_le_exp (t * X y)]
          _ ≤ exp (g y) := by
              rw [← exp_add, ← mul_add]
              exact exp_le_exp.2 (hle y)

/-- The entropy of `e ^ (t (c + X))` with a correction for its mean. -/
private lemma entropy_exp_mul_add_le {X : β → ℝ} {c t : ℝ} (ht : 0 ≤ t) (hXm : Measurable X)
    (hX : ∀ y, |X y| ≤ 1) (hmean : ∫ y, X y ∂μ = 0) :
    μ.entropy (fun y ↦ exp (t * (c + X y))) +
        t * (exp (t * c) - ∫ y, exp (t * (c + X y)) ∂μ) ≤
      exp (t * c) * (t ^ 2 / 2 * ∫ y, X y ^ 2 ∂μ) := by
  have hhm : Measurable fun y ↦ t * (c + X y) := (hXm.const_add _).const_mul _
  have hhB (y : β) : |t * (c + X y)| ≤ t * (|c| + 1) := by
    rw [abs_mul, abs_of_nonneg ht]
    exact mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add_right (hX y) _)) ht
  have hX1 : Integrable X μ := .of_bound hXm.aestronglyMeasurable 1 (.of_forall hX)
  have hX2 : Integrable (fun y ↦ X y ^ 2) μ :=
    .of_bound (hXm.pow_const 2).aestronglyMeasurable 1 (.of_forall fun y ↦ by
      rw [norm_eq_abs, abs_pow]
      exact pow_le_one₀ (abs_nonneg _) (hX y))
  have hhi := integrable_exp_of_abs_le (μ := μ) hhm hhB
  have hhl := integrable_exp_mul_of_abs_le (μ := μ) hhm hhm hhB hhB
  have h2 := Measure.entropy_le_integral_mul_log_sub μ (integral_exp_pos hhi).le hhi
    (by simpa using hhl) (exp_pos (t * c))
  simp only [log_exp] at h2
  have h4 : Integrable (fun y ↦ exp (t * (c + X y)) *
      (t * (c + X y) - t * c) - (exp (t * (c + X y)) - exp (t * c))) μ :=
    ((hhl.sub (hhi.mul_const (t * c))).sub (hhi.sub (integrable_const (exp (t * c))))).congr
      (.of_forall fun y ↦ by simp only [Pi.sub_apply]; ring)
  have h6 : Integrable (fun y ↦ t * (exp (t * c) - exp (t * (c + X y)))) μ :=
    ((integrable_const _).sub hhi).const_mul t
  refine (add_le_add_left h2 _).trans ?_
  calc _ = ∫ y, ((exp (t * (c + X y)) * (t * (c + X y) - t * c) -
        (exp (t * (c + X y)) - exp (t * c))) + t * (exp (t * c) - exp (t * (c + X y)))) ∂μ := by
        rw [integral_add h4 h6, integral_const_mul, integral_sub (integrable_const _) hhi]
        simp
    _ ≤ ∫ y, exp (t * c) * (-t ^ 2 * X y + t ^ 2 / 2 * X y ^ 2) ∂μ := by
        refine integral_mono (h4.add h6)
          (((hX1.const_mul _).add (hX2.const_mul _)).const_mul _) fun y ↦ ?_
        have h7 := mul_le_mul_of_nonneg_left (exp_remainder_le ht (abs_le.1 (hX y)).2)
          (exp_nonneg (t * c))
        refine le_trans (le_of_eq ?_) h7
        simp only [mul_add, exp_add]
        ring
    _ = _ := by
        rw [integral_const_mul, integral_add (hX1.const_mul _) (hX2.const_mul _),
          integral_const_mul]
        rw [integral_const_mul, hmean]
        ring

/-- The entropy of `e ^ (-(c + Y))`, if `∫ e ^ (-Y) = 1`. -/
private lemma integral_and_entropy_exp_neg_add {Y : β → ℝ} {b c : ℝ} (hYm : Measurable Y)
    (hYb : ∀ y, |Y y| ≤ b) (hY1 : ∫ y, exp (-Y y) ∂μ = 1) :
    ∫ y, exp (-(c + Y y)) ∂μ = exp (-c) ∧ μ.entropy (fun y ↦ exp (-(c + Y y))) =
      exp (-c) * μ.entropy (fun y ↦ exp (-Y y)) := by
  have hYb' (y : β) : |-Y y| ≤ b := (abs_neg _).trans_le (hYb y)
  have hexp (y : β) : exp (-(c + Y y)) = exp (-c) * exp (-Y y) := by rw [← exp_add, neg_add]
  simp only [hexp]
  refine ⟨by rw [integral_const_mul, hY1, mul_one], ?_⟩
  exact Measure.entropy_const_mul μ _ _ (integrable_exp_of_abs_le hYm.neg hYb')
    (by simpa using integrable_exp_mul_of_abs_le (μ := μ) hYm.neg hYm.neg hYb' hYb')

/-- The entropy of `e ^ (-Y)` for `|Y| ≤ b` and `∫ e ^ (-Y) = 1` lies between `0` and `b e ^ b`. -/
lemma entropy_exp_neg_mem_Icc {Y : β → ℝ} {b : ℝ} (hYm : Measurable Y)
    (hYb : ∀ y, |Y y| ≤ b) (hY1 : ∫ y, exp (-Y y) ∂μ = 1) :
    μ.entropy (fun y ↦ exp (-Y y)) ∈ Icc 0 (exp b * b) := by
  have hYb' (y : β) : |-Y y| ≤ b := (abs_neg _).trans_le (hYb y)
  have h1 := integrable_exp_of_abs_le (μ := μ) hYm.neg hYb'
  have h2 := integrable_exp_mul_of_abs_le (μ := μ) hYm.neg hYm.neg hYb' hYb'
  refine ⟨Measure.entropy_nonneg μ (.of_forall fun y ↦ exp_nonneg _) h1 (by simpa using h2), ?_⟩
  simp only [Measure.entropy_def, hY1, log_exp, log_one, mul_zero, sub_zero]
  refine (integral_mono h2 (integrable_const (exp b * b)) fun y ↦ ?_).trans_eq (by simp)
  have h3 := (le_abs_self _).trans (hYb' y)
  exact (mul_le_mul_of_nonneg_left h3 (exp_nonneg _)).trans
    (mul_le_mul_of_nonneg_right (exp_le_exp.2 h3) ((abs_nonneg _).trans (hYb y)))

/-- The comparison of `g` with one function `t (c + X)`. -/
private lemma entropy_exp_le_single {X : β → ℝ} {c t : ℝ} (ht : 0 ≤ t) (hg : Measurable g)
    (hgA : ∀ y, |g y| ≤ A) (hXm : Measurable X) (hX : ∀ y, |X y| ≤ 1) (hmean : ∫ y, X y ∂μ = 0)
    (hle : ∀ y, t * (c + X y) ≤ g y) (hup : ∀ y, g y ≤ log (∫ y, exp (g y) ∂μ) + t) :
    μ.entropy (fun y ↦ exp (g y)) ≤ exp (t * c) * (t ^ 2 / 2 * ∫ y, X y ^ 2 ∂μ) +
      t * (∫ y, exp (g y) ∂μ - exp (t * c)) := by
  have h1 := entropy_exp_le_entropy_exp_add (μ := μ) (K := t) hg
    ((hXm.const_add c).const_mul t) hgA (B := t * (|c| + 1)) (fun y ↦ by
      rw [abs_mul, abs_of_nonneg ht]
      exact mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add_right (hX y) _)) ht)
    fun y ↦ by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (sub_le_iff_le_add'.2 (hup y))
        (sub_nonneg.2 (exp_le_exp.2 (hle y)))
  linarith [entropy_exp_mul_add_le (c := c) ht hXm hX hmean]

/-- The comparison of `g` with one function `c + Y`, if `∫ e ^ (-Y) = 1`. -/
private lemma entropy_exp_neg_le_single {Y : β → ℝ} {b c l : ℝ} (hg : Measurable g)
    (hgA : ∀ y, |-g y| ≤ A) (hYm : Measurable Y) (hYb : ∀ y, |Y y| ≤ b)
    (hY1 : ∫ y, exp (-Y y) ∂μ = 1) (hle : ∀ y, c + Y y ≤ g y)
    (hup : ∀ y, log (∫ y, exp (-g y) ∂μ) + g y ≤ l) :
    μ.entropy (fun y ↦ exp (-g y)) ≤ exp (-c) * μ.entropy (fun y ↦ exp (-Y y)) +
      l * (exp (-c) - ∫ y, exp (-g y) ∂μ) := by
  have h1 := entropy_exp_le_entropy_exp_add (μ := μ) (K := -l) hg.neg (hYm.const_add c).neg hgA
    (B := |c| + b)
    (fun y ↦ (abs_neg _).trans_le ((abs_add_le _ _).trans (add_le_add_right (hYb y) _))) fun y ↦ by
      rw [mul_comm]
      refine mul_le_mul_of_nonpos_right ?_ (sub_nonpos.2 (exp_le_exp.2 (neg_le_neg (hle y))))
      simp only [Pi.neg_apply]
      linarith [hup y]
  obtain ⟨h2, h3⟩ := integral_and_entropy_exp_neg_add (c := c) hYm hYb hY1
  simp only [Pi.neg_apply, h2, h3] at h1
  linarith

private lemma integral_sq_mem_Icc {X : β → ℝ} (hX : ∀ y, |X y| ≤ 1) :
    ∫ y, X y ^ 2 ∂μ ∈ Icc (0 : ℝ) 1 := by
  refine ⟨integral_nonneg fun y ↦ sq_nonneg _, (integral_mono_of_nonneg
    (.of_forall fun y ↦ sq_nonneg _) (integrable_const 1) (.of_forall fun y ↦ ?_)).trans_eq
      (by simp)⟩
  exact (sq_le_one_iff_abs_le_one _).2 (hX y)

end Single

omit [MeasurableSpace β] in
/-- The values of a maximum of functions with a bounded oscillation are bounded. -/
private lemma abs_max_le {S : Type*} {Y : S → β → ℝ} {c : S → ℝ} {τ : β → S} {b : ℝ}
    (hYb : ∀ i y, |Y i y| ≤ b) (hτ : ∀ y i, c i + Y i y ≤ c (τ y) + Y (τ y) y) (y z : β) :
    c (τ y) + Y (τ y) y ≤ c (τ z) + Y (τ z) z + 2 * b ∧
      |c (τ y) + Y (τ y) y| ≤ |c (τ z) + Y (τ z) z| + 2 * b := by
  have h (y z : β) : c (τ y) + Y (τ y) y ≤ c (τ z) + Y (τ z) z + 2 * b := by
    linarith [hτ z (τ y), abs_le.1 (hYb (τ y) y), abs_le.1 (hYb (τ y) z)]
  refine ⟨h y z, abs_le.2 ⟨?_, ?_⟩⟩
  · linarith [h z y, neg_abs_le (c (τ z) + Y (τ z) z)]
  · linarith [h y z, le_abs_self (c (τ z) + Y (τ z) z)]

variable {S : Type*} {X : S → β → ℝ} {c : S → ℝ} {t : ℝ} {τ : β → S}

/-- **The entropy of the exponential of a maximum, one coordinate.** Let `X i` be centered and
`|X i| ≤ 1`, let `τ y` be an index at which `c i + X i y` is largest, and `g y` this largest value.
The index `τ y` enters on the right side through `X (τ y) y` and the variance of `X (τ y)`. -/
theorem mul_entropy_exp_le_of_isMax (hXm : ∀ i, Measurable (X i)) (hX : ∀ i y, |X i y| ≤ 1)
    (hmean : ∀ i, ∫ y, X i y ∂μ = 0) (ht : 0 ≤ t)
    (hτ : ∀ y i, c i + X i y ≤ c (τ y) + X (τ y) y)
    (hgm : Measurable fun y ↦ c (τ y) + X (τ y) y) (hum : Measurable fun y ↦ X (τ y) y)
    (hvm : Measurable fun y ↦ ∫ z, X (τ y) z ^ 2 ∂μ) :
    (1 + t * exp (2 * t)) * μ.entropy (fun y ↦ exp (t * (c (τ y) + X (τ y) y))) ≤
      t * exp (2 * t) * ∫ y, exp (t * (c (τ y) + X (τ y) y)) * (t * X (τ y) y) ∂μ +
        t ^ 2 / 2 * exp (2 * t) * ∫ y, exp (t * (c (τ y) + X (τ y) y)) *
          (∫ z, X (τ y) z ^ 2 ∂μ) ∂μ := by
  obtain ⟨y₀⟩ := μ.nonempty_of_neZero
  set g : β → ℝ := fun y ↦ c (τ y) + X (τ y) y with hg
  have hosc := abs_max_le hX hτ
  have hgA (y : β) : |t * g y| ≤ t * (|g y₀| + 2 * 1) := by
    rw [abs_mul, abs_of_nonneg ht]
    exact mul_le_mul_of_nonneg_left (hosc y y₀).2 ht
  have hgm' : Measurable fun y ↦ t * g y := hgm.const_mul t
  have hgi := integrable_exp_of_abs_le (μ := μ) hgm' hgA
  have hle (i : S) (y : β) : t * (c i + X i y) ≤ t * g y := mul_le_mul_of_nonneg_left (hτ y i) ht
  have hXi (i : S) : Integrable (X i) μ := .of_bound (hXm i).aestronglyMeasurable 1
    (.of_forall fun y ↦ hX i y)
  have hmc (i : S) := le_log_integral_exp (c := c i) hgm' hgA (hXi i) (hmean i) (hle i)
  set m := ∫ y, exp (t * g y) ∂μ with hm
  have hm0 : 0 < m := integral_exp_pos hgi
  have hup (y : β) : t * g y - log m ≤ t * X (τ y) y := by
    have := hmc (τ y)
    simp only [hg, mul_add]
    linarith
  have hlow (y : β) : m ≤ exp (2 * t) * exp (t * g y) := by
    rw [← exp_add]
    refine (integral_mono hgi (integrable_const (exp (2 * t + t * g y))) fun z ↦
      exp_le_exp.2 ?_).trans_eq (by simp)
    linarith [mul_le_mul_of_nonneg_left (hosc z y).1 ht]
  have hone (i : S) := entropy_exp_le_single ht hgm' hgA (hXm i) (hX i) (hmean i) (hle i) fun y ↦
    sub_le_iff_le_add'.1 ((hup y).trans (mul_le_of_le_one_right ht (abs_le.1 (hX (τ y) y)).2))
  -- take the index of the maximum and integrate
  have hv (y : β) : ∫ z, X (τ y) z ^ 2 ∂μ ∈ Icc (0 : ℝ) 1 :=
    integral_sq_mem_Icc (hX _)
  have h := entropy_exp_le_of_forall_le (μ := μ) (p := t ^ 2 / 2 * exp (2 * t))
    (q := t * exp (2 * t)) (s := -1) (B := t) (C := 1) hgm' (hum.const_mul t) hvm hgA
    (fun y ↦ by rw [abs_mul, abs_of_nonneg ht]; exact mul_le_of_le_one_right ht (hX _ _))
    (fun y ↦ abs_le.2 ⟨by linarith [(hv y).1], (hv y).2⟩) fun y ↦ by
      have h1 : exp (t * c (τ y)) ≤ exp (2 * t) * exp (t * g y) := by
        rw [← exp_add]
        refine exp_le_exp.2 ?_
        have := mul_le_mul_of_nonneg_left (abs_le.1 (hX (τ y) y)).1 ht
        simp only [hg]
        linarith
      have h2 := mul_le_mul_of_nonneg_right h1 (mul_nonneg (by positivity : 0 ≤ t ^ 2 / 2) (hv y).1)
      have h4 := exp_sub_exp_le (a := t * c (τ y)) (b := log m)
      have h6 : log m - t * c (τ y) = t * X (τ y) y - (t * g y - log m) := by
        simp only [hg]
        ring
      rw [exp_log hm0, h6] at h4
      have h7 := mul_le_mul_of_nonneg_left (h4.trans (mul_le_mul_of_nonneg_right (hlow y)
        (sub_nonneg.2 (hup y)))) ht
      linarith [hone (τ y)]
  linarith

/-- **The entropy of the exponential of a minimum, one coordinate.** Let `∫ e ^ (-Y i) = 1` and
`Y i ≤ l`, let `τ y` be an index at which `c i + Y i y` is largest, and `g y` this largest value.
The index `τ y` enters on the right side through `Y (τ y) y` and the entropy of `e ^ (-Y (τ y))`. -/
theorem mul_entropy_exp_neg_le_of_isMax {Y : S → β → ℝ} {b l : ℝ} (hYm : ∀ i, Measurable (Y i))
    (hYb : ∀ i y, |Y i y| ≤ b) (hYl : ∀ i y, Y i y ≤ l) (hl : 0 ≤ l)
    (hmean : ∀ i, ∫ y, exp (-Y i y) ∂μ = 1)
    (hτ : ∀ y i, c i + Y i y ≤ c (τ y) + Y (τ y) y)
    (hgm : Measurable fun y ↦ c (τ y) + Y (τ y) y) (hum : Measurable fun y ↦ Y (τ y) y)
    (hem : Measurable fun y ↦ μ.entropy fun z ↦ exp (-Y (τ y) z)) :
    (1 - l * exp l) * μ.entropy (fun y ↦ exp (-(c (τ y) + Y (τ y) y))) ≤
      exp l * ∫ y, exp (-(c (τ y) + Y (τ y) y)) * μ.entropy (fun z ↦ exp (-Y (τ y) z)) ∂μ +
        l * exp l * ∫ y, exp (-(c (τ y) + Y (τ y) y)) * Y (τ y) y ∂μ := by
  obtain ⟨y₀⟩ := μ.nonempty_of_neZero
  set g : β → ℝ := fun y ↦ c (τ y) + Y (τ y) y with hg
  have hgA (y : β) : |-g y| ≤ |g y₀| + 2 * b := (abs_neg _).trans_le (abs_max_le hYb hτ y y₀).2
  have hgi := integrable_exp_of_abs_le (μ := μ) hgm.neg hgA
  have hmc (i : S) := log_integral_exp_neg_le (c := c i) hgm hgA (hYm i) (hYb i) (hmean i)
    fun y ↦ hτ y i
  set m := ∫ y, exp (-g y) ∂μ with hm
  have hm0 : 0 < m := integral_exp_pos hgi
  have hup (y : β) : log m + g y ≤ Y (τ y) y := by
    have := hmc (τ y)
    simp only [hg]
    linarith
  have hone (i : S) := entropy_exp_neg_le_single hgm hgA (hYm i) (hYb i) (hmean i)
    (fun y ↦ hτ y i) fun y ↦ (hup y).trans (hYl (τ y) y)
  have he (i : S) := entropy_exp_neg_mem_Icc (hYm i) (hYb i) (hmean i)
  -- take the index of the maximum and integrate
  have h := entropy_exp_le_of_forall_le (μ := μ) (p := exp l) (q := l * exp l) (s := 1)
    (C := exp b * b) hgm.neg hum hem hgA (fun y ↦ hYb (τ y) y)
    (fun y ↦ abs_le.2 ⟨by linarith [(he (τ y)).1, (he (τ y)).2], (he (τ y)).2⟩) fun y ↦ by
      have h0 : exp (-c (τ y)) = exp (-g y) * exp (Y (τ y) y) := by
        rw [← exp_add]
        simp only [hg]
        congr 1
        ring
      have h1 := mul_le_mul_of_nonneg_left (exp_le_exp.2 (hYl (τ y) y)) (exp_nonneg (-g y))
      have h2 := mul_le_mul_of_nonneg_right h1 (he (τ y)).1
      have h3 : exp (-c (τ y)) - m ≤ exp (-g y) * exp l * (Y (τ y) y - (log m + g y)) := by
        have h4 : m = exp (-g y) * exp (log m + g y) := by
          rw [← exp_add, neg_add_cancel_comm_assoc, exp_log hm0]
        have h5 := mul_le_mul_of_nonneg_left
          (exp_sub_exp_le (a := log m + g y) (b := Y (τ y) y)) (exp_nonneg (-g y))
        calc _ = exp (-g y) * (exp (Y (τ y) y) - exp (log m + g y)) := by rw [mul_sub, ← h4, ← h0]
          _ ≤ exp (-g y) * exp (Y (τ y) y) * (Y (τ y) y - (log m + g y)) := by rwa [mul_assoc]
          _ ≤ _ := mul_le_mul_of_nonneg_right h1 (sub_nonneg.2 (hup y))
      have h7 := mul_le_mul_of_nonneg_left h3 hl
      rw [← h0] at h2
      simp only [Pi.neg_apply, ← hm]
      linarith [hone (τ y)]
  simp only [Pi.neg_apply] at h
  linarith

end MeasureTheory
