/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Algebra.Order.Group.EvenFunction
public import LeanMachineLearning.ForMathlib.MeasureTheory.Constructions.PiNeg
public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.TiltedAssociation
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.ChangeOfVariables
public import LeanMachineLearning.ForMathlib.Probability.Moments.GaussianLogMeanExpGrowth

/-!
# Tilted Gaussian steps and functions that are nondecreasing in the absolute value

A function `A : ℝ → ℝ` is nondecreasing in the absolute value if `A x ≤ A y` for `|x| ≤ |y|`. Such a
function is even. This file proves that a Gaussian step from `x`, tilted by `exp W` with an even
function `W`, maps these functions to functions of the same type. The reason is that the density of
the absolute value of the next point is proportional to `exp (-y ^ 2 / (2 s ^ 2)) cosh (x y / s ^ 2)
exp (W y)`, and the ratio of these densities at two starting points is monotone in `|y|`.

## Main declarations

* `Real.cosh_mul_cosh_le_cosh_mul_cosh`: `cosh (b z) / cosh (a z)` is nondecreasing in `|z|`, for
  `|a| ≤ |b|`.
* `ProbabilityTheory.integral_comp_add_mul_gaussianReal_of_even`: the Gaussian mean of an even
  function around `x`, as a mean around `0` with the density `cosh`.
* `ProbabilityTheory.integral_tilted_comp_add_mul_gaussianReal_le_of_abs_le`: the preservation.
* `ProbabilityTheory.logMeanExp_sub_logMeanExp_le_of_abs_le`: if `V - V'` is nondecreasing in the
  absolute value, then the difference of their log-mean-exponentials has the same property.

## References

* D. Panchenko, *On the Parisi formula for the free energy in the Sherrington-Kirkpatrick model*,
  Lemma 2, and OpenAI, *The free energy of the Ising random perceptron*, 2026, Lemma 3.4.
-/

@[expose] public section

open MeasureTheory Asymptotics

/-- The ratio `cosh (b z) / cosh (a z)` is nondecreasing in `|z|` for `|a| ≤ |b|`, in a form without
division. -/
theorem Real.cosh_mul_cosh_le_cosh_mul_cosh {a b z w : ℝ} (hab : |a| ≤ |b|) (hzw : |z| ≤ |w|) :
    Real.cosh (b * z) * Real.cosh (a * w) ≤ Real.cosh (b * w) * Real.cosh (a * z) := by
  have e : ∀ c u : ℝ, Real.cosh (c * u) = Real.cosh (|c| * |u|) := fun c u => by
    rw [← abs_mul, Real.cosh_abs]
  rw [e b z, e a w, e b w, e a z]
  have ha := abs_nonneg a
  have hz := abs_nonneg z
  generalize |a| = a at *
  generalize |b| = b at *
  generalize |z| = z at *
  generalize |w| = w at *
  have key : ∀ u v : ℝ, Real.cosh u * Real.cosh v = (Real.cosh (u + v) + Real.cosh (u - v)) / 2 :=
    fun u v => by rw [Real.cosh_add, Real.cosh_sub]; ring
  rw [key, key]
  have h1 : 0 ≤ (b - a) * (w - z) := mul_nonneg (sub_nonneg.2 hab) (sub_nonneg.2 hzw)
  have h2 : 0 ≤ (b - a) * (w + z) := mul_nonneg (sub_nonneg.2 hab) (by linarith)
  have h3 : 0 ≤ a * z := mul_nonneg ha hz
  have h4 : 0 ≤ a * (w - z) := mul_nonneg ha (sub_nonneg.2 hzw)
  have h5 : 0 ≤ (b - a) * z := mul_nonneg (sub_nonneg.2 hab) hz
  refine div_le_div_of_nonneg_right (add_le_add (Real.cosh_le_cosh.2 ?_)
    (Real.cosh_le_cosh.2 ?_)) two_pos.le
  · rw [abs_of_nonneg (by nlinarith), abs_of_nonneg (by nlinarith)]
    nlinarith
  · rw [abs_of_nonneg (by nlinarith : 0 ≤ b * w - a * z)]
    exact abs_le.2 ⟨by nlinarith, by nlinarith⟩

namespace ProbabilityTheory

variable {A B W V V' : ℝ → ℝ} {s t x x' C : ℝ}

/-- **The Gaussian mean of an even function around `x`** is a mean around `0` with a density that is
proportional to `cosh ((x / s) y)`. -/
theorem integral_comp_add_mul_gaussianReal_of_even (hB : B.Even) (hs : s ≠ 0) (x : ℝ)
    (hi : ∀ a, Integrable (fun y => Real.exp (a * y) * B (s * y)) (gaussianReal 0 1)) :
    ∫ y, B (x + s * y) ∂gaussianReal 0 1 =
      Real.exp (-((x / s) ^ 2 / 2)) *
        ∫ y, Real.cosh (x / s * y) * B (s * y) ∂gaussianReal 0 1 := by
  have h1 : ∫ y, B (x + s * y) ∂gaussianReal 0 1 = Real.exp (-((x / s) ^ 2 / 2)) *
      ∫ y, Real.exp (x / s * y) * B (s * y) ∂gaussianReal 0 1 := by
    rw [← integral_const_mul]
    calc ∫ y, B (x + s * y) ∂gaussianReal 0 1 = ∫ y, B (s * (y + x / s)) ∂gaussianReal 0 1 := by
          simp only [mul_add, mul_div_cancel₀ _ hs, add_comm]
      _ = _ := by
          rw [integral_gaussianReal_add_const_eq_smul (fun y => B (s * y))]
          refine integral_congr_ae (.of_forall fun y => ?_)
          simp only [smul_eq_mul, sub_eq_neg_add, Real.exp_add, mul_assoc]
  have h2 : ∫ y, Real.exp (x / s * y) * B (s * y) ∂gaussianReal 0 1 =
      ∫ y, Real.exp (-(x / s) * y) * B (s * y) ∂gaussianReal 0 1 := by
    rw [← integral_neg_gaussianReal]
    refine integral_congr_ae (.of_forall fun y => ?_)
    simp only [mul_neg, hB.eq, neg_mul]
  rw [h1]
  congr 1
  calc ∫ y, Real.exp (x / s * y) * B (s * y) ∂gaussianReal 0 1
      = ((∫ y, Real.exp (x / s * y) * B (s * y) ∂gaussianReal 0 1) +
          ∫ y, Real.exp (-(x / s) * y) * B (s * y) ∂gaussianReal 0 1) / 2 := by rw [← h2]; ring
    _ = ∫ y, Real.cosh (x / s * y) * B (s * y) ∂gaussianReal 0 1 := by
        rw [← integral_add (hi _) (hi _), ← integral_div]
        refine integral_congr_ae (.of_forall fun y => ?_)
        simp only [Real.cosh_eq, neg_mul]
        ring

private theorem exp_add_log_cosh (a b : ℝ) :
    Real.exp (a + Real.log (Real.cosh b)) = Real.cosh b * Real.exp a := by
  rw [Real.exp_add, Real.exp_log (Real.cosh_pos _), mul_comm]

/-- The mean of an even function `A` under a Gaussian step from `x`, tilted by the even function
`W`, is a mean around `0` with the additional tilt `log (cosh ((x / s) y))`. -/
private theorem integral_tilted_comp_add_mul_eq (hA : A.Even) (hW : W.Even)
    (hs : s ≠ 0)
    (hi : ∀ a, Integrable (fun y => Real.exp (a * y + W (s * y))) (gaussianReal 0 1))
    (hiA : ∀ a, Integrable (fun y => A (s * y) * Real.exp (a * y + W (s * y))) (gaussianReal 0 1))
    (x : ℝ) :
    ∫ y, A (x + s * y) ∂(gaussianReal 0 1).tilted (fun y => W (x + s * y)) =
      ∫ y, A (s * y) ∂(gaussianReal 0 1).tilted fun y =>
        W (s * y) + Real.log (Real.cosh (x / s * y)) := by
  have hdiv : ∀ (f g : ℝ → ℝ) (c : ℝ), ∫ y, f y / c * g y ∂gaussianReal 0 1 =
      (∫ y, f y * g y ∂gaussianReal 0 1) / c := fun f g c => by
    simp only [div_mul_eq_mul_div, integral_div]
  have h1 := integral_comp_add_mul_gaussianReal_of_even (B := fun y => Real.exp (W y))
    (fun x => by simp only [hW.eq]) hs x fun a => by simpa only [Real.exp_add] using hi a
  have h2 := integral_comp_add_mul_gaussianReal_of_even (B := fun y => Real.exp (W y) * A y)
    (fun x => by simp only [hW.eq, hA.eq]) hs x fun a => (hiA a).congr (.of_forall fun y => by
      simp only [Real.exp_add]; ring)
  simp only [integral_tilted, smul_eq_mul, exp_add_log_cosh, hdiv]
  rw [h1, h2, mul_div_mul_left _ _ (Real.exp_pos _).ne']
  simp only [mul_assoc]

/-- **A tilted Gaussian step preserves the functions that are nondecreasing in the absolute value.**
Let `W` be even and let `A x ≤ A y` for `|x| ≤ |y|`. Then the mean of `A (x + s G)` under the
Gaussian measure tilted by `W (x + s G)` is nondecreasing in `|x|`. The function `A` need not be
bounded. -/
theorem integral_tilted_comp_add_mul_gaussianReal_le_of_abs_le
    (hA : ∀ x y, |x| ≤ |y| → A x ≤ A y) (hW : W.Even)
    (hi : ∀ a, Integrable (fun y => Real.exp (a * y + W (s * y))) (gaussianReal 0 1))
    (hiA : ∀ a, Integrable (fun y => A (s * y) * Real.exp (a * y + W (s * y))) (gaussianReal 0 1))
    (h : |x| ≤ |x'|) :
    ∫ y, A (x + s * y) ∂(gaussianReal 0 1).tilted (fun y => W (x + s * y)) ≤
      ∫ y, A (x' + s * y) ∂(gaussianReal 0 1).tilted fun y => W (x' + s * y) := by
  rcases eq_or_ne s 0 with rfl | hs
  · simpa using hA _ _ h
  have hAe : A.Even := fun x =>
    le_antisymm (hA _ _ (abs_neg x).le) (hA _ _ (abs_neg x).ge)
  have hc : ∀ x : ℝ, Integrable (fun y => Real.exp (W (s * y) + Real.log (Real.cosh (x / s * y))))
      (gaussianReal 0 1) := fun x => by
    refine (((hi (x / s)).add (hi (-(x / s)))).div_const 2).congr (.of_forall fun y => ?_)
    simp only [Pi.add_apply, exp_add_log_cosh]
    simp only [Real.exp_add, Real.cosh_eq, neg_mul]
    ring
  have hcA : ∀ x : ℝ, Integrable (fun y => A (s * y)) ((gaussianReal 0 1).tilted fun y =>
      W (s * y) + Real.log (Real.cosh (x / s * y))) := fun x => by
    refine (integrable_tilted_iff (hc x) _).2
      ((((hiA (x / s)).add (hiA (-(x / s)))).div_const 2).congr (.of_forall fun y => ?_))
    simp only [Pi.add_apply, smul_eq_mul, exp_add_log_cosh]
    simp only [Real.exp_add, Real.cosh_eq, neg_mul]
    ring
  rw [integral_tilted_comp_add_mul_eq hAe hW hs hi hiA,
    integral_tilted_comp_add_mul_eq hAe hW hs hi hiA]
  have hab : |x / s| ≤ |x' / s| := by
    rw [abs_div, abs_div]
    exact div_le_div_of_nonneg_right h (abs_nonneg s)
  have hlog : ∀ y w, |y| ≤ |w| →
      Real.log (Real.cosh (x' / s * y)) - Real.log (Real.cosh (x / s * y)) ≤
        Real.log (Real.cosh (x' / s * w)) - Real.log (Real.cosh (x / s * w)) := by
    intro y w hyw
    have := Real.log_le_log (mul_pos (Real.cosh_pos _) (Real.cosh_pos _))
      (Real.cosh_mul_cosh_le_cosh_mul_cosh hab hyw)
    rw [Real.log_mul (Real.cosh_pos _).ne' (Real.cosh_pos _).ne',
      Real.log_mul (Real.cosh_pos _).ne' (Real.cosh_pos _).ne'] at this
    linarith
  have hsA : ∀ y w, |y| ≤ |w| → A (s * y) ≤ A (s * w) := fun y w hyw => hA _ _ (by
    rw [abs_mul, abs_mul]
    exact mul_le_mul_of_nonneg_left hyw (abs_nonneg s))
  refine integral_tilted_le_integral_tilted (hc x) (hc x') (hcA x) (hcA x') fun y w => ?_
  rcases le_total |y| |w| with hyw | hyw
  · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 (hsA _ _ hyw)) (by
      linarith [hlog _ _ hyw])
  · exact mul_nonneg (sub_nonneg.2 (hsA _ _ hyw)) (by linarith [hlog _ _ hyw])

/-- A function of at most linear growth has all exponential moments under a Gaussian measure, also
with an additional linear term. -/
private theorem integrable_exp_mul_add_comp_mul (hV : Measurable V)
    (hO : V =O[⊤] fun x => 1 + |x|) (t s a : ℝ) :
    Integrable (fun y => Real.exp (a * y + t * V (s * y))) (gaussianReal 0 1) := by
  obtain ⟨C, hC, h⟩ := hO.exists_abs_le_one_add_abs
  have hU : (fun y => a * y + t * V (s * y)) =O[⊤] fun y => 1 + |y| :=
    .of_bound (|a| + |t| * (C * (1 + |s|))) (.of_forall fun y => by
      rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
      calc |a * y + t * V (s * y)| ≤ |a| * |y| + |t| * (C * (1 + |s| * |y|)) := by
            refine (abs_add_le _ _).trans (add_le_add (abs_mul _ _).le ?_)
            rw [abs_mul, ← abs_mul s]
            exact mul_le_mul_of_nonneg_left (h _) (abs_nonneg t)
        _ ≤ |a| * (1 + |y|) + |t| * (C * ((1 + |s|) * (1 + |y|))) := by
            gcongr
            · linarith
            · nlinarith [abs_nonneg s, abs_nonneg y]
        _ = _ := by ring)
  simpa using integrable_exp_mul_comp_gaussianReal_of_isBigO (by fun_prop) hU 1 0 1

/-- The preservation for a bounded function `A` and the tilt `t V` with an even function `V` of at
most linear growth. -/
theorem integral_tilted_mul_comp_add_mul_le_of_abs_le (hV : Measurable V)
    (hO : V =O[⊤] fun x => 1 + |x|) (hVe : V.Even) (hAm : Measurable A)
    (hC : ∀ x, |A x| ≤ C) (hA : ∀ x y, |x| ≤ |y| → A x ≤ A y) (t s : ℝ) (h : |x| ≤ |x'|) :
    ∫ y, A (x + s * y) ∂(gaussianReal 0 1).tilted (fun y => t * V (x + s * y)) ≤
      ∫ y, A (x' + s * y) ∂(gaussianReal 0 1).tilted fun y => t * V (x' + s * y) := by
  have hi := integrable_exp_mul_add_comp_mul hV hO t s
  exact integral_tilted_comp_add_mul_gaussianReal_le_of_abs_le (W := fun z => t * V z) hA
    (fun x => by simp only [hVe.eq]) hi (fun a => (hi a).bdd_mul (c := C)
      (hAm.comp (measurable_const_mul s)).aestronglyMeasurable (.of_forall fun y => hC _)) h

/-- The case of the weight `0`: a Gaussian step without tilt preserves a function of at most linear
growth that is nondecreasing in the absolute value. -/
private theorem integral_comp_add_mul_le_of_abs_le (hV : Measurable V)
    (hO : V =O[⊤] fun x => 1 + |x|) (hd : ∀ x y, |x| ≤ |y| → V x ≤ V y) (s : ℝ) (h : |x| ≤ |x'|) :
    ∫ y, V (x + s * y) ∂gaussianReal 0 1 ≤ ∫ y, V (x' + s * y) ∂gaussianReal 0 1 := by
  have hexp := integrable_exp_mul_add_comp_mul hV hO
  have := integral_tilted_comp_add_mul_gaussianReal_le_of_abs_le (W := fun _ => 0) (s := s) hd
    (fun _ => rfl) (fun a => by simpa using hexp 0 s a)
    (fun a => ((hexp 1 s a).add (hexp (-1) s a)).mono'
      (Measurable.aestronglyMeasurable (by fun_prop)) (.of_forall fun y => ?_)) h
  · simpa only [tilted_const] using this
  · simp only [Pi.add_apply]
    generalize V (s * y) = u
    rw [Real.exp_add _ (1 * u), Real.exp_add _ (-1 * u), ← mul_add, norm_mul, mul_comm, add_zero,
      Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_left (abs_le'.2 ⟨?_, ?_⟩) (Real.exp_pos _).le
    · linarith [Real.add_one_le_exp (1 * u), Real.exp_pos (-1 * u)]
    · linarith [Real.add_one_le_exp (-1 * u), Real.exp_pos (1 * u)]

/-- **The difference of two log-mean-exponentials with the same weight.** If `V'` is even and
`V - V'` is nondecreasing in the absolute value, then the difference of the log-mean-exponentials of
`V (x + s G)` and `V' (x + s G)` with the weight `0 ≤ t` is nondecreasing in `|x|`. -/
theorem logMeanExp_sub_logMeanExp_le_of_abs_le (hV : Measurable V)
    (hO : V =O[⊤] fun x => 1 + |x|) (hV' : Measurable V') (hO' : V' =O[⊤] fun x => 1 + |x|)
    (hVe : V'.Even) (hd : ∀ x y, |x| ≤ |y| → V x - V' x ≤ V y - V' y) (ht : 0 ≤ t)
    (s : ℝ) (h : |x| ≤ |x'|) :
    logMeanExp (fun y => V (x + s * y)) (gaussianReal 0 1) t -
        logMeanExp (fun y => V' (x + s * y)) (gaussianReal 0 1) t ≤
      logMeanExp (fun y => V (x' + s * y)) (gaussianReal 0 1) t -
        logMeanExp (fun y => V' (x' + s * y)) (gaussianReal 0 1) t := by
  rcases ht.eq_or_lt with rfl | ht'
  · have := integral_comp_add_mul_le_of_abs_le (V := fun z => V z - V' z) (hV.sub hV') (hO.sub hO')
      hd s h
    rw [integral_sub (integrable_comp_gaussianReal_of_isBigO hV hO _ s)
      (integrable_comp_gaussianReal_of_isBigO hV' hO' _ s),
      integral_sub (integrable_comp_gaussianReal_of_isBigO hV hO _ s)
      (integrable_comp_gaussianReal_of_isBigO hV' hO' _ s)] at this
    simpa only [logMeanExp_zero] using this
  · have hi := fun x => integrable_exp_mul_comp_gaussianReal_of_isBigO hV hO t x s
    have hi' := fun x => integrable_exp_mul_comp_gaussianReal_of_isBigO hV' hO' t x s
    have e : ∀ x, logMeanExp (fun y => V (x + s * y)) (gaussianReal 0 1) t -
        logMeanExp (fun y => V' (x + s * y)) (gaussianReal 0 1) t =
          t⁻¹ * Real.log (∫ y, Real.exp (t * (V (x + s * y) - V' (x + s * y)))
            ∂(gaussianReal 0 1).tilted fun y => t * V' (x + s * y)) := fun x => by
      rw [logMeanExp_of_ne_zero ht'.ne', logMeanExp_of_ne_zero ht'.ne', ← mul_sub,
        ← Real.log_div (integral_exp_pos (hi x)).ne' (integral_exp_pos (hi' x)).ne',
        integral_tilted, ← integral_div]
      refine congrArg (fun r => t⁻¹ * Real.log r) (integral_congr_ae (.of_forall fun y => ?_))
      simp only [smul_eq_mul]
      rw [div_mul_eq_mul_div, ← Real.exp_add]
      ring_nf
    have hp : ∀ x, Integrable (fun y => Real.exp (t * (V (x + s * y) - V' (x + s * y))))
        ((gaussianReal 0 1).tilted fun y => t * V' (x + s * y)) := fun x =>
      (integrable_tilted_iff (hi' x) _).2 ((hi x).congr (.of_forall fun y => by
        simp only [smul_eq_mul, ← Real.exp_add]
        ring_nf))
    have := fun x => isProbabilityMeasure_tilted (hi' x)
    rw [e, e]
    refine mul_le_mul_of_nonneg_left (Real.log_le_log (integral_exp_pos (hp x)) ?_)
      (inv_nonneg.2 ht)
    refine integral_tilted_comp_add_mul_gaussianReal_le_of_abs_le (W := fun z => t * V' z)
      (A := fun z => Real.exp (t * (V z - V' z))) (fun y z hyz => Real.exp_le_exp.2
        (mul_le_mul_of_nonneg_left (hd y z hyz) ht)) (fun x => by simp only [hVe.eq])
      (integrable_exp_mul_add_comp_mul hV' hO' t s) (fun a => ?_) h
    refine (integrable_exp_mul_add_comp_mul hV hO t s a).congr (.of_forall fun y => ?_)
    simp only [← Real.exp_add]
    ring_nf

end ProbabilityTheory
