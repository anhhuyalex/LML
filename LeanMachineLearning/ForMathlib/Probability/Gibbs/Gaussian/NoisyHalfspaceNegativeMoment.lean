/-
Copyright (c) 2027 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Moments.ExpSq
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Tail.HazardLipschitz
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Tail.MillsRatio
public import LeanMachineLearning.ForMathlib.Probability.Gibbs.Gaussian.WeaklyCorrelatedCount

/-!
# A negative moment of the mass of a noisy random half-space

Talagrand, *Mean Field Models for Spin Glasses*, Volume II, Proposition 9.3.11, without the
perceptron model. Unit vectors `σ t` are weakly correlated under `G`, `g` and `z` are independent
standard Gaussians, and `w t` is the sum of a multiple of `⟪σ t, g⟫`, of a common term `√q z`, and
of independent noise. The mean over `t` and over the noise of a function `f` with
`1_[τ, ∞) ≤ f ≤ 1` at `w t`, truncated from below at `b`, has an inverse twelfth moment of order at
most `exp (C τ ^ 2)`.

The book treats the cases `v ≥ 1 / 2` and `v ≤ 1 / 2` separately. Here both `⟪σ t, g⟫` and the noise
are asked to exceed the level `2 τ`, which covers every `v` because `√v + √(1 - v) ≥ 1`.

## Main results

* `ProbabilityTheory.exists_forall_integral_max_noisy_halfspace_rpow_neg_le`
-/

public section

open MeasureTheory Set
open scoped RealInnerProductSpace

universe u v

namespace ProbabilityTheory

/-- The probability that the independent noise of the threshold event reaches `m`. -/
private theorem exp_neg_sq_div_le_measureReal_prod_Ici (m : ℝ) :
    Real.exp (-m ^ 2) / (4 * √2) ≤
      ((gaussianReal 0 1).prod (gaussianReal 0 1)).real (Ici 0 ×ˢ Ici m) := by
  have h := exp_neg_mul_sq_div_le_measureReal_Ici one_pos m
  rw [inv_one, show (1 : ℝ) + 1 = 2 by norm_num, show 2 * m ^ 2 / 2 = m ^ 2 by ring] at h
  have h0 : (gaussianReal 0 1).real (Ici 0) = 1 / 2 := by
    have h1 := measureReal_gaussianReal_Ici_neg 0
    have h2 := TauCeti.Probability.cdf_gaussianReal_zero_one_neg 0
    rw [neg_zero] at h1 h2
    linarith
  rw [measureReal_prod_prod, h0]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 1 / 2))
  ring

/-- Above the level `2 τ` of both the field and the noise, the sum exceeds `τ`. -/
private theorem le_add_of_two_mul_le {a b' v q τ X x y z : ℝ} (ha : 1 / 2 ≤ a) (hb' : 0 ≤ b')
    (hv0 : 0 ≤ v) (hv1 : v ≤ 1) (hq1 : q < 1) (hτ : 0 ≤ τ) (hX : 2 * τ ≤ X) (hx : 0 ≤ x)
    (hy : (2 * τ - √q * z) / √(1 - q) ≤ y) :
    τ ≤ √v * (a * X + b' * x) + √(1 - v) * (√q * z + √(1 - q) * y) := by
  have h1 : τ ≤ a * X + b' * x := by
    nlinarith [mul_nonneg hb' hx, mul_le_mul ha hX (by positivity) (by linarith)]
  have h2 : τ ≤ √q * z + √(1 - q) * y := by
    rw [div_le_iff₀ (Real.sqrt_pos.2 (by linarith))] at hy
    linarith
  have h3 : 1 ≤ √v + √(1 - v) := by
    have h4 := Real.sq_sqrt hv0
    have h5 := Real.sq_sqrt (sub_nonneg.2 hv1)
    nlinarith [Real.sqrt_nonneg v, Real.sqrt_nonneg (1 - v),
      mul_nonneg (Real.sqrt_nonneg v) (Real.sqrt_nonneg (1 - v))]
  calc τ ≤ (√v + √(1 - v)) * τ := le_mul_of_one_le_left hτ h3
    _ = √v * τ + √(1 - v) * τ := add_mul _ _ _
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg _))
      (mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg _))

/-- The moment in the common variable `z` of the inverse twelfth power of the noise probability. -/
private theorem exp_twelve_mul_sq_le {q τ z : ℝ} (hq0 : 0 ≤ q) (hq : q ≤ 1 / 97) :
    Real.exp (12 * ((2 * τ - √q * z) / √(1 - q)) ^ 2) ≤
      Real.exp (97 * τ ^ 2) * Real.exp (1 / 4 * z ^ 2) := by
  rw [← Real.exp_add, Real.exp_le_exp, div_pow, Real.sq_sqrt (by linarith), mul_div_assoc',
    div_le_iff₀ (by linarith)]
  have h1 : (2 * τ - √q * z) ^ 2 ≤ 8 * τ ^ 2 + 2 * q * z ^ 2 := by
    have h := Real.sq_sqrt hq0
    nlinarith [sq_nonneg (2 * τ + √q * z)]
  have h2 := mul_le_mul_of_nonneg_right hq (sq_nonneg z)
  have h3 := mul_le_mul_of_nonneg_right hq (sq_nonneg τ)
  nlinarith [sq_nonneg τ, sq_nonneg z]

/-- The mean over `t` and over the noise is at least the probability of the noise event times the
mass of the half-space at level `2 τ`. -/
private theorem mul_measureReal_le_integral_integral_noisy {T : Type*} [MeasurableSpace T]
    {G : Measure T} [IsProbabilityMeasure G] {X : T → ℝ} (hX : Measurable X) {f : ℝ → ℝ}
    (hf : Measurable f) (hf0 : ∀ x, 0 ≤ f x) (hf1 : ∀ x, f x ≤ 1) {a b' v q τ z : ℝ}
    (hfτ : ∀ x, τ ≤ x → f x = 1) (ha : 1 / 2 ≤ a) (hb' : 0 ≤ b') (hv0 : 0 ≤ v) (hv1 : v ≤ 1)
    (hq1 : q < 1) (hτ : 0 ≤ τ) :
    ((gaussianReal 0 1).prod (gaussianReal 0 1)).real
        (Ici 0 ×ˢ Ici ((2 * τ - √q * z) / √(1 - q))) * G.real {t | 2 * τ ≤ X t} ≤
      ∫ t, ∫ x, f (√v * (a * X t + b' * x.1) + √(1 - v) * (√q * z + √(1 - q) * x.2))
        ∂(gaussianReal 0 1).prod (gaussianReal 0 1) ∂G := by
  set γ2 := (gaussianReal 0 1).prod (gaussianReal 0 1)
  set A : Set (ℝ × ℝ) := Ici 0 ×ˢ Ici ((2 * τ - √q * z) / √(1 - q)) with hA
  set S : Set T := {t | 2 * τ ≤ X t} with hS
  have hSm : MeasurableSet S := measurableSet_le measurable_const hX
  have hAm : MeasurableSet A := measurableSet_Ici.prod measurableSet_Ici
  set F : T → ℝ × ℝ → ℝ := fun t x =>
    f (√v * (a * X t + b' * x.1) + √(1 - v) * (√q * z + √(1 - q) * x.2)) with hF
  have hFm : Measurable (Function.uncurry F) := hf.comp (by fun_prop)
  have hbound (t : T) (x : ℝ × ℝ) : ‖F t x‖ ≤ 1 := by
    rw [Real.norm_of_nonneg (hf0 _)]
    exact hf1 _
  have hi (t : T) : Integrable (F t) γ2 :=
    .of_bound hFm.of_uncurry_left.aestronglyMeasurable 1 (.of_forall (hbound t))
  have hI : Integrable (fun t => ∫ x, F t x ∂γ2) G :=
    .of_bound hFm.stronglyMeasurable.integral_prod_right.aestronglyMeasurable 1
      (.of_forall fun t => (norm_integral_le_of_norm_le_const (.of_forall (hbound t))).trans
        (by simp))
  have h (t : T) : S.indicator (fun _ => γ2.real A) t ≤ ∫ x, F t x ∂γ2 := by
    refine indicator_le' (fun t ht => ?_) (fun t _ => integral_nonneg fun x => hf0 _) t
    rw [← integral_indicator_one hAm]
    refine integral_mono ((integrable_const 1).indicator hAm) (hi t) fun x => ?_
    refine indicator_le' (g := F t) (fun y hy => ?_) (fun y _ => hf0 _) x
    exact (hfτ _ (le_add_of_two_mul_le ha hb' hv0 hv1 hq1 hτ ht hy.1 hy.2)).ge
  have h' := integral_mono ((integrable_const (γ2.real A)).indicator hSm) hI h
  rwa [integral_indicator_const _ hSm, smul_eq_mul, mul_comm] at h'

/-- The pointwise bound of the inverse twelfth power of the truncated mean. -/
private theorem max_rpow_neg_le_mul {q τ z b m I : ℝ} (hq0 : 0 ≤ q) (hq : q ≤ 1 / 97) (hb : 0 < b)
    (h : ((gaussianReal 0 1).prod (gaussianReal 0 1)).real
      (Ici 0 ×ˢ Ici ((2 * τ - √q * z) / √(1 - q))) * m ≤ I) :
    max b I ^ (-12 : ℝ) ≤ (4 * √2) ^ 12 * Real.exp (97 * τ ^ 2) * max b m ^ (-12 : ℝ) *
      Real.exp (1 / 4 * z ^ 2) := by
  set w : ℝ := (2 * τ - √q * z) / √(1 - q) with hw
  set d : ℝ := ((gaussianReal 0 1).prod (gaussianReal 0 1)).real (Ici 0 ×ˢ Ici w)
  have hd : Real.exp (-w ^ 2) / (4 * √2) ≤ d := exp_neg_sq_div_le_measureReal_prod_Ici w
  have hd0 : 0 < d := lt_of_lt_of_le (by positivity) hd
  have hM : 0 < max b m := hb.trans_le (le_max_left _ _)
  have h1 : d * max b m ≤ max b I := by
    rw [mul_max_of_nonneg _ _ hd0.le]
    exact max_le_max (mul_le_of_le_one_left hb.le measureReal_le_one) h
  have h2 : max b I ^ (-12 : ℝ) ≤ (d * max b m) ^ (-12 : ℝ) :=
    Real.rpow_le_rpow_of_nonpos (mul_pos hd0 hM) h1 (by norm_num)
  have h3 : d ^ (-12 : ℝ) ≤ (4 * √2) ^ 12 * Real.exp (12 * w ^ 2) := by
    refine (Real.rpow_le_rpow_of_nonpos (by positivity) hd (by norm_num)).trans_eq ?_
    rw [Real.rpow_neg (by positivity), show (12 : ℝ) = ((12 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast, Real.exp_natCast_mul, ← inv_pow, inv_div, Real.exp_neg, div_inv_eq_mul,
      mul_pow]
  rw [Real.mul_rpow hd0.le hM.le] at h2
  refine h2.trans ?_
  refine (mul_le_mul_of_nonneg_right (h3.trans (mul_le_mul_of_nonneg_left
    (exp_twelve_mul_sq_le (τ := τ) (z := z) hq0 hq) (by positivity)))
    (Real.rpow_nonneg hM.le _)).trans_eq ?_
  ring

/-- The mean over `t` and over the noise is measurable in the two Gaussian variables. -/
private theorem measurable_integral_integral_noisy {E T : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace T] {G : Measure T} [SFinite G] {σ : T → E} (hσ : Measurable σ) {f : ℝ → ℝ}
    (hf : Measurable f) {q s a a' : ℝ} :
    Measurable fun p : E × ℝ => ∫ t, ∫ x,
      f (√s * (a * ⟪σ t, p.1⟫ + a' * x.1) + √(1 - s) * (√q * p.2 + √(1 - q) * x.2))
      ∂(gaussianReal 0 1).prod (gaussianReal 0 1) ∂G := by
  have hm : Measurable fun y : ((E × ℝ) × T) × (ℝ × ℝ) =>
      f (√s * (a * ⟪σ y.1.2, y.1.1.1⟫ + a' * y.2.1) +
        √(1 - s) * (√q * y.1.1.2 + √(1 - q) * y.2.2)) := by
    have : Measurable fun y : ((E × ℝ) × T) × (ℝ × ℝ) => ⟪σ y.1.2, y.1.1.1⟫ :=
      continuous_inner.measurable2 (hσ.comp (by fun_prop)) (by fun_prop)
    exact hf.comp (by fun_prop)
  exact (hm.stronglyMeasurable.integral_prod_right'.integral_prod_right').measurable

/-- **A negative moment of the mass of a noisy random half-space** (Talagrand, Volume II,
Proposition 9.3.11). The vectors and the condition on their correlations are those of Corollary
9.3.6 (`exists_forall_integral_max_measureReal_inner_rpow_neg_le`). -/
theorem exists_forall_integral_max_noisy_halfspace_rpow_neg_le :
    ∃ c C : ℝ, 0 < c ∧ c ≤ 1 / 2 ∧ 0 < C ∧ ∀ (E : Type u) [NormedAddCommGroup E]
      [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
      (T : Type v) [MeasurableSpace T] (G : Measure T) [IsProbabilityMeasure G] (σ : T → E)
      (f : ℝ → ℝ) (η b τ q s a a' : ℝ), Measurable σ → (∀ t, ‖σ t‖ = 1) →
      (G.prod G).real {p | c < ⟪σ p.1, σ p.2⟫} ≤ η → C * η ≤ b ^ 2 → 0 < b →
      Measurable f → (∀ x, 0 ≤ f x) → (∀ x, f x ≤ 1) → (∀ x, τ ≤ x → f x = 1) → 0 ≤ τ →
      0 ≤ q → q ≤ 1 / 97 → 0 ≤ s → s ≤ 1 → 1 / 2 ≤ a → 0 ≤ a' →
      let I : E × ℝ → ℝ := fun p => ∫ t, ∫ x,
        f (√s * (a * ⟪σ t, p.1⟫ + a' * x.1) + √(1 - s) * (√q * p.2 + √(1 - q) * x.2))
        ∂(gaussianReal 0 1).prod (gaussianReal 0 1) ∂G
      Integrable (fun p => max b (I p) ^ (-12 : ℝ)) ((stdGaussian E).prod (gaussianReal 0 1)) ∧
        ∫ p, max b (I p) ^ (-12 : ℝ) ∂(stdGaussian E).prod (gaussianReal 0 1) ≤
          C * Real.exp (C * τ ^ 2) := by
  obtain ⟨c, C, hc0, hc, hC, h⟩ := exists_forall_integral_max_measureReal_inner_rpow_neg_le.{u, v}
  set D : ℝ := (4 * √2) ^ 12 with hD
  have hD0 : 0 < D := by positivity
  set C' : ℝ := C + 2 * D * C + (4 * C + 97) with hC'
  have hDC : 0 ≤ 2 * D * C := by positivity
  refine ⟨c, C', hc0, hc, by linarith, ?_⟩
  intro E _ _ _ _ _ T _ G _ σ f η b τ q s a a' hσ hσ1 hG hη hb hf hf0 hf1 hfτ hτ hq0 hq hs0 hs1
    ha ha' I
  have hη0 : 0 ≤ η := measureReal_nonneg.trans hG
  obtain ⟨hint, hle⟩ := h E T G σ η b (2 * τ) hσ hσ1 hG
    ((mul_le_mul_of_nonneg_right (by linarith) hη0).trans hη) hb
  set M : E → ℝ := fun g => max b (G.real {t | 2 * τ ≤ ⟪σ t, g⟫}) ^ (-12 : ℝ)
  set Z : ℝ → ℝ := fun z => Real.exp (1 / 4 * z ^ 2)
  have hZ := integral_exp_mul_sq_gaussianReal_le_two (l := 1 / 4) (v := 1) (by norm_num)
  have hpt (p : E × ℝ) : max b (I p) ^ (-12 : ℝ) ≤ D * Real.exp (97 * τ ^ 2) * (M p.1 * Z p.2) := by
    have hX : Measurable fun t => ⟪σ t, p.1⟫ :=
      continuous_inner.measurable2 hσ measurable_const
    refine (max_rpow_neg_le_mul hq0 hq hb
      (mul_measureReal_le_integral_integral_noisy (G := G) hX hf hf0 hf1 hfτ ha ha' hs0 hs1
        (by linarith) hτ)).trans_eq ?_
    rw [← mul_assoc]
  have hI : Measurable I := measurable_integral_integral_noisy hσ hf
  have hR := (hint.mul_prod hZ.1).const_mul (D * Real.exp (97 * τ ^ 2))
  have hL : Integrable (fun p => max b (I p) ^ (-12 : ℝ))
      ((stdGaussian E).prod (gaussianReal 0 1)) := by
    refine hR.mono' ((measurable_const.max hI).pow_const _).aestronglyMeasurable
      (.of_forall fun p => ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (hb.le.trans (le_max_left _ _)) _)]
    exact hpt p
  refine ⟨hL, (integral_mono hL hR hpt).trans ?_⟩
  have e := integral_prod_mul (μ := stdGaussian E) (ν := gaussianReal 0 1) M Z
  rw [integral_const_mul, e]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul hle hZ.2 (integral_nonneg fun z =>
    (Real.exp_pos _).le) (by positivity)) (by positivity)).trans ?_
  rw [show D * Real.exp (97 * τ ^ 2) * (C * Real.exp (C * (2 * τ) ^ 2) * 2) =
    2 * D * C * Real.exp ((4 * C + 97) * τ ^ 2) by
      rw [show (4 * C + 97) * τ ^ 2 = 97 * τ ^ 2 + C * (2 * τ) ^ 2 by ring, Real.exp_add]
      ring]
  exact mul_le_mul (by linarith) (Real.exp_le_exp.2
    (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg τ))) (Real.exp_pos _).le (by linarith)

end ProbabilityTheory
