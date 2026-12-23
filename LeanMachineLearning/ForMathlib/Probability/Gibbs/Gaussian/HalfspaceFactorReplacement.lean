/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Analysis.Convex.Integral
public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.CauchySchwarz
public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.PiSnoc
public import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Constructions
public import LeanMachineLearning.ForMathlib.Probability.Gibbs.Gaussian.HalfspaceMassNegativeMoment

/-!
# Products of functions of independent Gaussian processes: replacing the factors

Let `u` be a centered Gaussian process with unit variances on a probability space `(T, ν)`, let
`x a` be `M` independent copies of the disorder, and consider the partition functions

`Z(w) = ∫ t, ∏ a, w (u t (x a)) ∂ν`

for functions `w` with `1_[τ, ∞) ≤ w ≤ 1`. A soft constraint is `w = exp f`, and the hard
constraint is `w = 1_[τ, ∞)`. Let `c < 1`, and suppose that two independent points of `ν` have a
covariance larger than `c` with probability at most `b ^ 14`. Then two bounds hold for the numbers
`Z(w)`, truncated from below at `b`, with constants `C` which depend on `τ` and `c` only:

* a negative moment of `Z(w)` grows at most like `C ^ M`;
* the mean of the logarithm changes by at most `M C (𝔼 (w - w')(g)) ^ m`, with a standard
  Gaussian `g` and `m = (1 - c)² / 3072`, if `w` is replaced by `w' ≤ w`.

The second bound allows to exchange the limit of many coordinates and the limit of a hard
constraint. It follows by replacing one factor at a time.

A second form of this bound has a weaker condition. It uses the truncation level `b` for `Z(w)` and
another level `β` for the ratio of two successive partition functions, and it needs only that the
covariance with any given point is larger than `c` with probability at most `b β ^ 12`. For the
discrete cube of dimension `N` this allows every level `b = exp (-κ N)` with `κ < log 2`. The two
levels and the condition for each point follow Fu and Sohn.

## Main results

* `ProbabilityTheory.IsGaussianProcess.integral_max_integral_prod_rpow_neg_le`: the negative moment
  of the partition function.
* `ProbabilityTheory.IsGaussianProcess.neg_mul_le_integral_log_max_integral_prod`: a lower bound for
  the mean logarithm of the partition function.
* `ProbabilityTheory.IsGaussianProcess.integral_log_max_sub_log_max_prod_le`: the replacement of
  all factors.
* `ProbabilityTheory.IsGaussianProcess.integral_log_max_sub_log_max_prod_le_add`: the same with two
  levels of truncation.

## References

* M. Talagrand, *Mean Field Models for Spin Glasses*, Volume II, Sections 8.3 and 9.2,
  Theorem 9.2.3.
* D. Fu, Y. Sohn, *Parisi formula for Ising and spherical perceptrons*, 2026, Proposition 8.6.
-/

@[expose] public section

open MeasureTheory Set

/-- **Two truncated logarithms with a common factor.** For `0 < Z ≤ 1`, `0 ≤ x ≤ y` and an exponent
`0 < m ≤ 1`, the truncated logarithms of `Z y` and `Z x` differ by at most
`((y - x) / max b x) ^ m / m`. The bound does not contain `Z`. -/
theorem Real.log_max_mul_sub_log_max_mul_le {b Z x y m : ℝ} (hb : 0 < b) (hZ : 0 < Z) (hZ1 : Z ≤ 1)
    (hxy : x ≤ y) (hm : 0 < m) (hm1 : m ≤ 1) :
    Real.log (max b (Z * y)) - Real.log (max b (Z * x)) ≤
      (y - x) ^ m * max b x ^ (-m) / m := by
  have hx : 0 < max b x := hb.trans_le (le_max_left _ _)
  have hZx : 0 < max b (Z * x) := hb.trans_le (le_max_left _ _)
  have hZy : 0 < max b (Z * y) := hb.trans_le (le_max_left _ _)
  have hr : 0 ≤ (y - x) / max b x := div_nonneg (sub_nonneg.2 hxy) hx.le
  have h1 : max b (Z * y) ≤ max b (Z * x) + Z * (y - x) := by
    refine max_le ((le_max_left _ _).trans (le_add_of_nonneg_right
      (mul_nonneg hZ.le (sub_nonneg.2 hxy)))) ?_
    linarith [le_max_right b (Z * x)]
  have h2 : Z * max b x ≤ max b (Z * x) := by
    rw [mul_max_of_nonneg _ _ hZ.le]
    exact max_le_max (mul_le_of_le_one_left hb.le hZ1) le_rfl
  have h3 : max b (Z * y) / max b (Z * x) ≤ 1 + (y - x) / max b x := by
    rw [div_le_iff₀ hZx]
    have h : Z * (y - x) ≤ (y - x) / max b x * max b (Z * x) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hx]
      linarith [mul_le_mul_of_nonneg_left h2 (sub_nonneg.2 hxy)]
    linarith
  have h4 : (1 + (y - x) / max b x) ^ m ≤ 1 + ((y - x) / max b x) ^ m := by
    simpa using Real.rpow_add_le_add_rpow zero_le_one hr hm.le hm1
  rw [← Real.log_div hZy.ne' hZx.ne', le_div_iff₀ hm]
  calc Real.log (max b (Z * y) / max b (Z * x)) * m
      ≤ Real.log (1 + (y - x) / max b x) * m :=
        mul_le_mul_of_nonneg_right (Real.log_le_log (div_pos hZy hZx) h3) hm.le
    _ = Real.log ((1 + (y - x) / max b x) ^ m) := by
        rw [Real.log_rpow (by linarith), mul_comm]
    _ ≤ (1 + (y - x) / max b x) ^ m - 1 :=
        Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos (by linarith) _)
    _ ≤ ((y - x) / max b x) ^ m := by linarith
    _ = _ := by rw [Real.div_rpow (sub_nonneg.2 hxy) hx.le, Real.rpow_neg hx.le, div_eq_mul_inv]

/-- **Two truncated logarithms with a common factor, with two levels of truncation.** For numbers
`0 ≤ x ≤ y ≤ 1` and `0 < Z ≤ 1`, the logarithms of `Z y` and `Z x`, truncated at `b`, differ by at
most `((y - x) / max β x) ^ m / m` if `β ≤ x`, and by at most `-log b` if `x < β`. -/
theorem Real.log_max_mul_sub_log_max_mul_le_add {b β Z x y m : ℝ} (hb : 0 < b) (hb1 : b ≤ 1)
    (hβ : 0 < β) (hZ : 0 < Z) (hZ1 : Z ≤ 1) (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) (hm : 0 < m)
    (hm1 : m ≤ 1) : Real.log (max b (Z * y)) - Real.log (max b (Z * x)) ≤
      (y - x) ^ m * max β x ^ (-m) / m +
        -Real.log b * (β ^ (2 * m) * max β x ^ (-(2 * m))) := by
  have hlog : 0 ≤ -Real.log b := neg_nonneg.2 (Real.log_nonpos hb.le hb1)
  have h0 := Real.rpow_nonneg (sub_nonneg.2 hxy) m
  rcases le_or_gt β x with h | h
  · refine (Real.log_max_mul_sub_log_max_mul_le hb hZ hZ1 hxy hm hm1).trans
      (le_add_of_le_of_nonneg ?_ (by positivity))
    rw [max_eq_right h]
    have h1 := Real.rpow_le_rpow_of_nonpos (hβ.trans_le h) (le_max_right b x) (neg_nonpos.2 hm.le)
    gcongr
  · rw [max_eq_left h.le, ← Real.rpow_add hβ, add_neg_cancel, Real.rpow_zero, mul_one]
    refine le_add_of_nonneg_of_le (by positivity) ?_
    have h1 := Real.log_le_log hb (le_max_left b (Z * x))
    have h2 := Real.log_nonpos (hb.le.trans (le_max_left b (Z * y)))
      (max_le hb1 ((mul_le_of_le_one_left (hx.trans hxy) hZ1).trans hy))
    linarith

namespace ProbabilityTheory

variable {T Ω : Type*} [MeasurableSpace T] [MeasurableSpace Ω] {ν : Measure T}
  [IsProbabilityMeasure ν] {P : Measure Ω} {u : T → Ω → ℝ} {b β c m p τ : ℝ}
  {W : T → ℝ} {w w' : ℝ → ℝ} {M : ℕ}

/-- A centered Gaussian variable with second moment one has the standard Gaussian law. -/
theorem HasGaussianLaw.map_eq_gaussianReal_zero_one {X : Ω → ℝ} (h : HasGaussianLaw X P)
    (h0 : ∫ ω, X ω ∂P = 0) (h1 : ∫ ω, X ω ^ 2 ∂P = 1) : P.map X = gaussianReal 0 1 := by
  rw [h.map_eq_gaussianReal, variance_of_integral_eq_zero h.aemeasurable h0, h0]
  simp only [h1, Real.toNNReal_one]

omit [IsProbabilityMeasure ν] in
/-- The partition function is a measurable function of the disorder. -/
theorem measurable_integral_mul_prod_comp [SFinite ν]
    (hum : Measurable fun z : T × Ω => u z.1 z.2) (hW : Measurable W) (hw : Measurable w) (M : ℕ) :
    Measurable fun x : Fin M → Ω => ∫ t, W t * ∏ a, w (u t (x a)) ∂ν := by
  refine (StronglyMeasurable.integral_prod_right
    (f := fun (x : Fin M → Ω) t => W t * ∏ a, w (u t (x a)))
    (Measurable.stronglyMeasurable ?_)).measurable
  exact (hW.comp measurable_snd).mul (Finset.measurable_fun_prod _ fun a _ =>
    hw.comp (hum.comp (by fun_prop : Measurable fun z : (Fin M → Ω) × T => (z.2, z.1 a))))

/-- The integral of a weight with values in `[0, 1]` lies in `[0, 1]`. -/
theorem integral_mem_Icc_of_forall_mem_Icc {f : T → ℝ} (h0 : ∀ t, 0 ≤ f t) (h1 : ∀ t, f t ≤ 1) :
    ∫ t, f t ∂ν ∈ Icc (0 : ℝ) 1 := by
  refine ⟨integral_nonneg h0, ?_⟩
  simpa using integral_mono_of_nonneg (μ := ν) (.of_forall h0) (integrable_const 1) (.of_forall h1)

/-- A truncated logarithm of a number in `[0, 1]` is bounded by the level of the truncation. -/
theorem abs_log_max_le {b x : ℝ} (hb : 0 < b) (hb1 : b ≤ 1) (hx : x ≤ 1) :
    |Real.log (max b x)| ≤ -Real.log b := by
  have h1 := Real.log_le_log hb (le_max_left b x)
  have h2 := Real.log_nonpos (hb.le.trans (le_max_left b x)) (max_le hb1 hx)
  rw [abs_of_nonpos h2]
  exact neg_le_neg h1

/-- The exponent `m = (1 - c)² / 3072` is positive and at most `1 / 2`. -/
private theorem pos_and_two_mul_le_one (hc0 : 0 ≤ c) (hc1 : c < 1)
    (hm : (1 - c) ^ 2 = 3072 * m) : 0 < m ∧ 2 * m ≤ 1 := by
  have h : 0 < 1 - c := sub_pos.2 hc1
  constructor <;> linarith [pow_pos h 2, pow_le_one₀ (n := 2) h.le (by linarith : 1 - c ≤ 1)]

/-- If all sections of a set of pairs have a probability of at most `r`, then so does the set. -/
theorem measureReal_prod_le_of_forall_measureReal_le {T' : Type*} [MeasurableSpace T']
    {μ : Measure T} {μ' : Measure T'} [IsProbabilityMeasure μ] [IsProbabilityMeasure μ']
    {S : Set (T × T')} (hS : MeasurableSet S) {r : ℝ}
    (h : ∀ t, μ'.real (Prod.mk t ⁻¹' S) ≤ r) : (μ.prod μ').real S ≤ r := by
  obtain ⟨t⟩ := nonempty_of_isProbabilityMeasure μ
  have hr : 0 ≤ r := measureReal_nonneg.trans (h t)
  refine ENNReal.toReal_le_of_le_ofReal hr ?_
  rw [Measure.prod_apply hS]
  refine (lintegral_mono fun t => (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) hr).2
    (h t)).trans_eq (by simp)

/-- The mean of the replacement error of one factor is a Gaussian mean. -/
private theorem IsGaussianProcess.integral_integral_sub_comp_eq {G : Measure T}
    [IsProbabilityMeasure G] (hu : IsGaussianProcess u P)
    (hum : Measurable fun z : T × Ω => u z.1 z.2) (hu0 : ∀ t, ∫ ω, u t ω ∂P = 0)
    (hu1 : ∀ t, ∫ ω, u t ω ^ 2 ∂P = 1) (hw : Measurable w) (hw' : Measurable w')
    (hw0 : ∀ x, 0 ≤ w' x) (hww : ∀ x, w' x ≤ w x) (hw1 : ∀ x, w x ≤ 1) :
    ∫ ω, ∫ t, (w (u t ω) - w' (u t ω)) ∂G ∂P = ∫ x, (w x - w' x) ∂gaussianReal 0 1 := by
  have := hu.isProbabilityMeasure
  have hDu : Measurable fun z : Ω × T => w (u z.2 z.1) - w' (u z.2 z.1) :=
    (hw.sub hw').comp (hum.comp measurable_swap)
  rw [integral_integral_swap (.of_bound hDu.aestronglyMeasurable 1 (.of_forall fun z => by
    rw [Function.uncurry_def, Real.norm_of_nonneg (sub_nonneg.2 (hww _))]
    linarith [hw0 (u z.2 z.1), hw1 (u z.2 z.1)]))]
  have h (t : T) : ∫ ω, (w (u t ω) - w' (u t ω)) ∂P = ∫ x, (w x - w' x) ∂gaussianReal 0 1 := by
    rw [← (hu.hasGaussianLaw_eval t).map_eq_gaussianReal_zero_one (hu0 t) (hu1 t),
      integral_map (hu.hasGaussianLaw_eval t).aemeasurable (f := fun x => w x - w' x)
        (hw.sub hw').aestronglyMeasurable]
  simp only [h, integral_const, probReal_univ, one_smul]

/-- **The replacement of a Gaussian factor, for a normalized weight.** The mean of the product of
a small power of `D = ∫ t, (w (u t) - w' (u t)) ∂G` and of a small negative power of the truncated
number `∫ t, w' (u t) ∂G`, by the Cauchy-Schwarz inequality. -/
theorem IsGaussianProcess.integral_rpow_mul_max_rpow_neg_le {G : Measure T}
    [IsProbabilityMeasure G] (hu : IsGaussianProcess u P)
    (hum : Measurable fun z : T × Ω => u z.1 z.2) (hu0 : ∀ t, ∫ ω, u t ω ∂P = 0)
    (hu1 : ∀ t, ∫ ω, u t ω ^ 2 ∂P = 1) (hb : 0 < b)
    (hc0 : 0 ≤ c) (hc1 : c < 1) (hm : (1 - c) ^ 2 = 3072 * m)
    (hcov : (G.prod G).real {q | c < ∫ ω, u q.1 ω * u q.2 ω ∂P} ≤ b ^ 12)
    (hw : Measurable w) (hw' : Measurable w') (hw0 : ∀ x, 0 ≤ w' x) (hww : ∀ x, w' x ≤ w x)
    (hw1 : ∀ x, w x ≤ 1) (hwτ : ∀ x, τ ≤ x → w' x = 1) :
    Integrable (fun ω => (∫ t, (w (u t ω) - w' (u t ω)) ∂G) ^ m *
        max b (∫ t, w' (u t ω) ∂G) ^ (-m)) P ∧
      ∫ ω, (∫ t, (w (u t ω) - w' (u t ω)) ∂G) ^ m *
          max b (∫ t, w' (u t ω) ∂G) ^ (-m) ∂P ≤
        (∫ x, (w x - w' x) ∂gaussianReal 0 1) ^ m *
          √(2 * Real.exp (2 + τ ^ 2 / 2)) := by
  have := hu.isProbabilityMeasure
  obtain ⟨hm0, hm1⟩ := pos_and_two_mul_le_one hc0 hc1 hm
  have hε : 0 ≤ ∫ x, (w x - w' x) ∂gaussianReal 0 1 :=
    integral_nonneg fun x => sub_nonneg.2 (hww x)
  have hD (ω : Ω) : ∫ t, (w (u t ω) - w' (u t ω)) ∂G ∈ Icc (0 : ℝ) 1 :=
    integral_mem_Icc_of_forall_mem_Icc (fun t => sub_nonneg.2 (hww _))
      fun t => by linarith [hw0 (u t ω), hw1 (u t ω)]
  have hDu : Measurable fun z : Ω × T => w (u z.2 z.1) - w' (u z.2 z.1) :=
    (hw.sub hw').comp (hum.comp measurable_swap)
  have hDm : Measurable fun ω => ∫ t, (w (u t ω) - w' (u t ω)) ∂G :=
    (hDu.stronglyMeasurable.integral_prod_right (ν := G)).measurable
  have hVm : Measurable fun ω => ∫ t, w' (u t ω) ∂G :=
    ((hw'.comp (hum.comp measurable_swap)).stronglyMeasurable.integral_prod_right'
      (ν := G)).measurable
  have hX : MemLp (fun ω => (∫ t, (w (u t ω) - w' (u t ω)) ∂G) ^ m) 2 P :=
    .of_bound (hDm.pow_const _).aestronglyMeasurable 1 (.of_forall fun ω => by
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (hD ω).1 _)]
      exact Real.rpow_le_one (hD ω).1 (hD ω).2 hm0.le)
  have hY : MemLp (fun ω => max b (∫ t, w' (u t ω) ∂G) ^ (-m)) 2 P :=
    .of_bound ((measurable_const.max hVm).pow_const _).aestronglyMeasurable
      (b ^ (-m)) (.of_forall fun ω => by
        rw [Real.norm_of_nonneg (by positivity)]
        exact Real.rpow_le_rpow_of_nonpos hb (le_max_left _ _) (by linarith))
  have hmean := hu.integral_integral_sub_comp_eq (G := G) hum hu0 hu1 hw hw' hw0 hww hw1
  refine ⟨hX.integrable_mul hY, (le_abs_self _).trans (abs_integral_mul_le_of_integral_sq_le hX hY
    (by positivity) (Real.sqrt_nonneg _) ?_ ?_)⟩
  · simp only [← Real.rpow_natCast, ← Real.rpow_mul (hD _).1, ← Real.rpow_mul hε]
    rw [← hmean]
    have h : ∫ ω, (∫ t, (w (u t ω) - w' (u t ω)) ∂G) ^ (m * 2) ∂P ≤
        (∫ ω, ∫ t, (w (u t ω) - w' (u t ω)) ∂G ∂P) ^ (m * 2) :=
      (integral_rpow_le_rpow_integral (by linarith) (by linarith)
      (.of_forall fun ω => (hD ω).1) (.of_bound hDm.aestronglyMeasurable 1 (.of_forall fun ω => by
        rw [Real.norm_of_nonneg (hD ω).1]; exact (hD ω).2))).2
    simpa only [Nat.cast_ofNat] using h
  · rw [Real.sq_sqrt (by positivity)]
    refine (integral_congr_ae (.of_forall fun ω => ?_)).trans_le
      (hu.integral_max_integral_comp_rpow_neg_le (τ := τ) (p := 2 * m) hum hu0 hu1 hb hc0 hc1
        (by linarith) hcov hw' hw0 (fun x => (hww x).trans (hw1 x)) hwτ)
    simp only [← Real.rpow_natCast]
    rw [← Real.rpow_mul (by positivity)]
    congr 1
    push_cast
    ring

/-- **Normalization of the weight.** A bound `K ≥ 0` for the mean difference of the truncated
logarithms holds for all weights `W` with values in `[0, 1]`, if it holds for all `Z G`, where
`Z ∈ [b, 1]` is a number and `G` is a probability measure with a density at most `Z⁻¹` with respect
to `ν`. If the integral of `W` is less than `b`, then both truncated logarithms are `log b`. -/
theorem integral_log_max_sub_log_max_le_of_forall_isProbabilityMeasure
    (hb : 0 < b) (hW : Measurable W) (hW0 : ∀ t, 0 ≤ W t) (hW1 : ∀ t, W t ≤ 1)
    (hw0 : ∀ x, 0 ≤ w' x) (hww : ∀ x, w' x ≤ w x) (hw1 : ∀ x, w x ≤ 1) {K : ℝ} (hK : 0 ≤ K)
    (h : ∀ (G : Measure T) (Z : ℝ), IsProbabilityMeasure G → b ≤ Z → Z ≤ 1 →
      (∀ S, G.real S ≤ ν.real S / Z) → (∀ S, (G.prod G).real S ≤ (ν.prod ν).real S / Z ^ 2) →
      ∫ ω, (Real.log (max b (Z * ∫ t, w (u t ω) ∂G)) -
        Real.log (max b (Z * ∫ t, w' (u t ω) ∂G))) ∂P ≤ K) :
    ∫ ω, (Real.log (max b (∫ t, W t * w (u t ω) ∂ν)) -
        Real.log (max b (∫ t, W t * w' (u t ω) ∂ν))) ∂P ≤ K := by
  have hWi : Integrable W ν := .of_bound hW.aestronglyMeasurable 1
    (.of_forall fun t => by rw [Real.norm_of_nonneg (hW0 t)]; exact hW1 t)
  rcases lt_or_ge (∫ t, W t ∂ν) b with hZb | hZb
  · have h {v : ℝ → ℝ} (hv0 : ∀ x, 0 ≤ v x) (hv1 : ∀ x, v x ≤ 1) (ω : Ω) :
        max b (∫ t, W t * v (u t ω) ∂ν) = b :=
      max_eq_left ((integral_mono_of_nonneg (.of_forall fun t => mul_nonneg (hW0 t) (hv0 _)) hWi
        (.of_forall fun t => mul_le_of_le_one_right (hW0 t) (hv1 _))).trans hZb.le)
    simpa only [h (fun x => (hw0 x).trans (hww x)) hw1, h hw0 fun x => (hww x).trans (hw1 x),
      sub_self, integral_zero] using hK
  have hZ : 0 < ∫ t, W t ∂ν := hb.trans_le hZb
  obtain ⟨G, hG, hGi, hG1, hG2⟩ := exists_isProbabilityMeasure_integral_eq_div hW hW0 hW1 hZ
  have hmul (v : ℝ → ℝ) (ω : Ω) :
      ∫ t, W t * v (u t ω) ∂ν = (∫ t, W t ∂ν) * ∫ t, v (u t ω) ∂G := by
    rw [hGi, mul_div_cancel₀ _ hZ.ne']
  simp only [hmul]
  exact h G _ hG hZb (by simpa using integral_mono hWi (integrable_const 1) hW1) hG1 hG2

/-- The integrals of two functions `0 ≤ w' ≤ w ≤ 1` of the process with respect to a probability
measure: `0 ≤ ∫ w' (u t) ≤ ∫ w (u t) ≤ 1`, and the difference of the integrals is the integral of
the difference. -/
private theorem integral_comp_bounds {G : Measure T} [IsProbabilityMeasure G]
    (hum : Measurable fun z : T × Ω => u z.1 z.2) (hw : Measurable w) (hw' : Measurable w')
    (hw0 : ∀ x, 0 ≤ w' x) (hww : ∀ x, w' x ≤ w x) (hw1 : ∀ x, w x ≤ 1) (ω : Ω) :
    0 ≤ ∫ t, w' (u t ω) ∂G ∧ ∫ t, w' (u t ω) ∂G ≤ ∫ t, w (u t ω) ∂G ∧ ∫ t, w (u t ω) ∂G ≤ 1 ∧
      ∫ t, w (u t ω) ∂G - ∫ t, w' (u t ω) ∂G = ∫ t, (w (u t ω) - w' (u t ω)) ∂G := by
  have hi {v : ℝ → ℝ} (hv : Measurable v) (hv0 : ∀ x, 0 ≤ v x) (hv1 : ∀ x, v x ≤ 1) :
      Integrable (fun t => v (u t ω)) G :=
    .of_bound (hv.comp (hum.comp measurable_prodMk_right)).aestronglyMeasurable 1
      (.of_forall fun t => by rw [Real.norm_of_nonneg (hv0 _)]; exact hv1 _)
  have hw0' (x : ℝ) : 0 ≤ w x := (hw0 x).trans (hww x)
  have h1 := hi hw hw0' hw1
  have h2 := hi hw' hw0 fun x => (hww x).trans (hw1 x)
  exact ⟨integral_nonneg fun t => hw0 _, integral_mono h2 h1 fun t => hww _,
    (integral_mem_Icc_of_forall_mem_Icc (fun t => hw0' _) fun t => hw1 _).2,
    (integral_sub h1 h2).symm⟩

/-- **The mean of the difference of two truncated logarithms, for one Gaussian factor.** -/
theorem IsGaussianProcess.integral_log_max_sub_log_max_le (hu : IsGaussianProcess u P)
    (hum : Measurable fun z : T × Ω => u z.1 z.2) (hu0 : ∀ t, ∫ ω, u t ω ∂P = 0)
    (hu1 : ∀ t, ∫ ω, u t ω ^ 2 ∂P = 1) (hb : 0 < b)
    (hc0 : 0 ≤ c) (hc1 : c < 1) (hm : (1 - c) ^ 2 = 3072 * m)
    (hcov : (ν.prod ν).real {q | c < ∫ ω, u q.1 ω * u q.2 ω ∂P} ≤ b ^ 14)
    (hW : Measurable W) (hW0 : ∀ t, 0 ≤ W t) (hW1 : ∀ t, W t ≤ 1) (hw : Measurable w)
    (hw' : Measurable w') (hw0 : ∀ x, 0 ≤ w' x) (hww : ∀ x, w' x ≤ w x) (hw1 : ∀ x, w x ≤ 1)
    (hwτ : ∀ x, τ ≤ x → w' x = 1) :
    ∫ ω, (Real.log (max b (∫ t, W t * w (u t ω) ∂ν)) -
        Real.log (max b (∫ t, W t * w' (u t ω) ∂ν))) ∂P ≤
      m⁻¹ * √(2 * Real.exp (2 + τ ^ 2 / 2)) * (∫ x, (w x - w' x) ∂gaussianReal 0 1) ^ m := by
  have := hu.isProbabilityMeasure
  obtain ⟨hm0, hm1⟩ := pos_and_two_mul_le_one hc0 hc1 hm
  have hε : 0 ≤ ∫ x, (w x - w' x) ∂gaussianReal 0 1 :=
    integral_nonneg fun x => sub_nonneg.2 (hww x)
  refine integral_log_max_sub_log_max_le_of_forall_isProbabilityMeasure hb hW hW0 hW1 hw0 hww hw1
    (by positivity) fun G Z hG hZb hZ1 _ hG2 => ?_
  have hZ : 0 < Z := hb.trans_le hZb
  have hGcov : (G.prod G).real {q | c < ∫ ω, u q.1 ω * u q.2 ω ∂P} ≤ b ^ 12 := by
    refine (hG2 _).trans ((div_le_iff₀ (by positivity)).2 (hcov.trans ?_))
    rw [show b ^ 14 = b ^ 12 * b ^ 2 by ring]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hb.le hZb 2) (by positivity)
  obtain ⟨hi, h⟩ := hu.integral_rpow_mul_max_rpow_neg_le (τ := τ) hum hu0 hu1 hb hc0 hc1 hm hGcov
    hw hw' hw0 hww hw1 hwτ
  have hV := integral_comp_bounds (G := G) hum hw hw' hw0 hww hw1
  refine (integral_mono_of_nonneg (.of_forall fun ω => sub_nonneg.2 (Real.log_le_log
    (hb.trans_le (le_max_left _ _)) (max_le_max le_rfl (mul_le_mul_of_nonneg_left (hV ω).2.1
      hZ.le)))) (hi.const_mul m⁻¹) (.of_forall fun ω => ?_)).trans ?_
  · beta_reduce
    rw [← (hV ω).2.2.2]
    exact (Real.log_max_mul_sub_log_max_mul_le hb hZ hZ1 (hV ω).2.1 hm0 (by linarith)).trans_eq
      (div_eq_inv_mul _ _)
  · rw [integral_const_mul, mul_assoc, mul_comm (√_)]
    exact mul_le_mul_of_nonneg_left h (inv_nonneg.2 hm0.le)

/-- **One Gaussian factor, with two levels of truncation.** The logarithm is truncated at `b`, as in
`IsGaussianProcess.integral_log_max_sub_log_max_le`, and the integrals with respect to the
normalized measure are truncated at a second level `β`. The condition is that a covariance larger
than `c` with any given point `t` has a `ν`-probability of at most `b β ^ 12`. So the level `b` can
be close to the probability of one point. The price is an additional term, which is small with
`β`. -/
theorem IsGaussianProcess.integral_log_max_sub_log_max_le_add (hu : IsGaussianProcess u P)
    (hum : Measurable fun z : T × Ω => u z.1 z.2) (hu0 : ∀ t, ∫ ω, u t ω ∂P = 0)
    (hu1 : ∀ t, ∫ ω, u t ω ^ 2 ∂P = 1) (hb : 0 < b) (hb1 : b ≤ 1) (hβ : 0 < β)
    (hc0 : 0 ≤ c) (hc1 : c < 1) (hm : (1 - c) ^ 2 = 3072 * m)
    (hcov : ∀ t, ν.real {t' | c < ∫ ω, u t ω * u t' ω ∂P} ≤ b * β ^ 12)
    (hW : Measurable W) (hW0 : ∀ t, 0 ≤ W t) (hW1 : ∀ t, W t ≤ 1) (hw : Measurable w)
    (hw' : Measurable w') (hw0 : ∀ x, 0 ≤ w' x) (hww : ∀ x, w' x ≤ w x) (hw1 : ∀ x, w x ≤ 1)
    (hwτ : ∀ x, τ ≤ x → w' x = 1) :
    ∫ ω, (Real.log (max b (∫ t, W t * w (u t ω) ∂ν)) -
        Real.log (max b (∫ t, W t * w' (u t ω) ∂ν))) ∂P ≤
      m⁻¹ * √(2 * Real.exp (2 + τ ^ 2 / 2)) * (∫ x, (w x - w' x) ∂gaussianReal 0 1) ^ m +
        -Real.log b * (β ^ (2 * m) * (2 * Real.exp (2 + τ ^ 2 / 2))) := by
  have := hu.isProbabilityMeasure
  obtain ⟨hm0, hm1⟩ := pos_and_two_mul_le_one hc0 hc1 hm
  have hε : 0 ≤ ∫ x, (w x - w' x) ∂gaussianReal 0 1 :=
    integral_nonneg fun x => sub_nonneg.2 (hww x)
  have hlog : 0 ≤ -Real.log b := neg_nonneg.2 (Real.log_nonpos hb.le hb1)
  refine integral_log_max_sub_log_max_le_of_forall_isProbabilityMeasure hb hW hW0 hW1 hw0 hww hw1
    (by positivity) fun G Z hG hZb hZ1 hG1 _ => ?_
  have hZ : 0 < Z := hb.trans_le hZb
  have hGcov : (G.prod G).real {q | c < ∫ ω, u q.1 ω * u q.2 ω ∂P} ≤ β ^ 12 :=
    measureReal_prod_le_of_forall_measureReal_le (measurableSet_lt measurable_const
      (measurable_integral_mul_process hum)) fun t => (hG1 _).trans ((div_le_iff₀ hZ).2
        ((hcov t).trans (by rw [mul_comm]; gcongr)))
  obtain ⟨hi, h⟩ := hu.integral_rpow_mul_max_rpow_neg_le (τ := τ) hum hu0 hu1 hβ hc0 hc1 hm hGcov
    hw hw' hw0 hww hw1 hwτ
  have h2 := hu.integral_max_integral_comp_rpow_neg_le (τ := τ) (p := 2 * m) hum hu0 hu1 hβ hc0 hc1
    (by linarith) hGcov hw' hw0 (fun x => (hww x).trans (hw1 x)) hwτ
  have hV := integral_comp_bounds (G := G) hum hw hw' hw0 hww hw1
  have hi2 : Integrable (fun ω => max β (∫ t, w' (u t ω) ∂G) ^ (-(2 * m))) P :=
    .of_bound ((measurable_const.max ((hw'.comp (hum.comp
      measurable_swap)).stronglyMeasurable.integral_prod_right' (ν := G)).measurable).pow_const
        _).aestronglyMeasurable (β ^ (-(2 * m))) (.of_forall fun ω => by
          rw [Real.norm_of_nonneg (by positivity)]
          exact Real.rpow_le_rpow_of_nonpos hβ (le_max_left _ _) (by linarith))
  refine (integral_mono_of_nonneg (.of_forall fun ω => sub_nonneg.2 (Real.log_le_log
    (hb.trans_le (le_max_left _ _)) (max_le_max le_rfl (mul_le_mul_of_nonneg_left (hV ω).2.1
      hZ.le)))) ((hi.const_mul m⁻¹).add ((hi2.const_mul (β ^ (2 * m))).const_mul (-Real.log b)))
        (.of_forall fun ω => ?_)).trans ?_
  · simp only [Pi.add_apply]
    rw [← (hV ω).2.2.2, ← div_eq_inv_mul]
    exact Real.log_max_mul_sub_log_max_mul_le_add hb hb1 hβ hZ hZ1 (hV ω).1 (hV ω).2.1
      (hV ω).2.2.1 hm0 (by linarith)
  · simp only [Pi.add_apply]
    rw [integral_add (hi.const_mul _) ((hi2.const_mul _).const_mul _), integral_const_mul,
      integral_const_mul, integral_const_mul, mul_assoc m⁻¹, mul_comm (√_)]
    gcongr

omit [MeasurableSpace Ω] [IsProbabilityMeasure ν] in
/-- **Splitting off one factor of the partition function:** the last factor joins the weight. -/
theorem integral_mul_prod_snoc_comp (W : T → ℝ) (w : ℝ → ℝ) (u : T → Ω → ℝ) (a : Fin M → Ω)
    (c : Ω) :
    ∫ t, W t * ∏ i, w (u t (Fin.snoc (α := fun _ : Fin (M + 1) => Ω) a c i)) ∂ν =
      ∫ t, W t * w (u t c) * ∏ i, w (u t (a i)) ∂ν := by
  refine integral_congr_ae (.of_forall fun t => ?_)
  simp only [Fin.prod_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]
  ring

/-- **A negative moment of the partition function.** For `M` independent copies of the Gaussian
process and a function `w` with `1_[τ, ∞) ≤ w ≤ 1`, the partition function, truncated from below at
`b`, has a negative moment which grows at most like the `M`-th power of a function of `τ`. A weight
`W` with values in `[0, 1]` is allowed. -/
theorem IsGaussianProcess.integral_max_integral_prod_rpow_neg_le (hu : IsGaussianProcess u P)
    (hum : Measurable fun z : T × Ω => u z.1 z.2) (hu0 : ∀ t, ∫ ω, u t ω ∂P = 0)
    (hu1 : ∀ t, ∫ ω, u t ω ^ 2 ∂P = 1) (hb : 0 < b)
    (hc0 : 0 ≤ c) (hc1 : c < 1) (hp : (1 - c) ^ 2 = 1536 * p)
    (hcov : (ν.prod ν).real {q | c < ∫ ω, u q.1 ω * u q.2 ω ∂P} ≤ b ^ 14)
    (hw : Measurable w) (hw0 : ∀ x, 0 ≤ w x) (hw1 : ∀ x, w x ≤ 1) (hwτ : ∀ x, τ ≤ x → w x = 1)
    (M : ℕ) (hW : Measurable W) (hW0 : ∀ t, 0 ≤ W t) (hW1 : ∀ t, W t ≤ 1) :
    ∫ x : Fin M → Ω, max b (∫ t, W t * ∏ a, w (u t (x a)) ∂ν) ^ (-p)
        ∂(Measure.pi fun _ => P) ≤
      (2 * Real.exp (2 + τ ^ 2 / 2)) ^ M * max b (∫ t, W t ∂ν) ^ (-p) := by
  have := hu.isProbabilityMeasure
  have hp0 : -p ≤ 0 := by linarith [sq_nonneg (1 - c)]
  induction M generalizing W with
  | zero => simp
  | succ M ih =>
    have hF {n : ℕ} : Measurable fun x : Fin n → Ω =>
        max b (∫ t, W t * ∏ a, w (u t (x a)) ∂ν) ^ (-p) :=
      (measurable_const.max (measurable_integral_mul_prod_comp hum hW hw n)).pow_const _
    have hB (s : ℝ) : ‖max b s ^ (-p)‖ ≤ b ^ (-p) := by
      rw [Real.norm_of_nonneg (by positivity)]
      exact Real.rpow_le_rpow_of_nonpos hb (le_max_left _ _) hp0
    have hsn : Measurable fun p : Ω × (Fin M → Ω) =>
        (Fin.snoc (α := fun _ : Fin (M + 1) => Ω) p.2 p.1 : Fin (M + 1) → Ω) :=
      (measurable_fin_snoc_pair (α := fun _ => Ω)).comp measurable_swap
    rw [integral_integral_pi_snoc P _
      (.of_bound (hF.comp hsn).aestronglyMeasurable _ (.of_forall fun p => hB _))]
    have hWc (c : Ω) : Measurable fun t => W t * w (u t c) :=
      hW.mul (hw.comp (hum.comp measurable_prodMk_right))
    simp only [integral_mul_prod_snoc_comp]
    have h1 : Measurable fun c => ∫ t, W t * w (u t c) ∂ν := by
      refine (Measurable.stronglyMeasurable (f := fun z : Ω × T => W z.2 * w (u z.2 z.1))
        ?_).integral_prod_right'.measurable
      exact (hW.comp measurable_snd).mul (hw.comp (hum.comp measurable_swap))
    calc ∫ c, ∫ a : Fin M → Ω, max b (∫ t, W t * w (u t c) * ∏ i, w (u t (a i)) ∂ν) ^
            (-p) ∂(Measure.pi fun _ => P) ∂P
        ≤ ∫ c, (2 * Real.exp (2 + τ ^ 2 / 2)) ^ M *
            max b (∫ t, W t * w (u t c) ∂ν) ^ (-p) ∂P :=
          integral_mono_of_nonneg (.of_forall fun c => integral_nonneg fun a => by positivity)
            ((Integrable.of_bound ((measurable_const.max h1).pow_const _).aestronglyMeasurable _
              (.of_forall fun c => hB _)).const_mul _)
            (.of_forall fun c => ih (hWc c) (fun t => mul_nonneg (hW0 t) (hw0 _))
              fun t => (mul_le_of_le_one_right (hW0 t) (hw1 _)).trans (hW1 t))
      _ ≤ (2 * Real.exp (2 + τ ^ 2 / 2)) ^ M * (2 * Real.exp (2 + τ ^ 2 / 2) *
            max b (∫ t, W t ∂ν) ^ (-p)) := by
          rw [integral_const_mul]
          exact mul_le_mul_of_nonneg_left (hu.integral_max_integral_mul_rpow_neg_le hum hu0 hu1 hb
            hc0 hc1 hp hcov hW hW0 hW1 hw hw0 hw1 hwτ) (by positivity)
      _ = _ := by ring

/-- **A lower bound for the mean logarithm of the partition function.** For `M` independent copies
of the Gaussian process, the mean of the logarithm of the partition function, truncated from below
at `b`, is at least `-p⁻¹ (3 + τ² / 2) M`. The constant depends on `τ` only. -/
theorem IsGaussianProcess.neg_mul_le_integral_log_max_integral_prod (hu : IsGaussianProcess u P)
    (hum : Measurable fun z : T × Ω => u z.1 z.2) (hu0 : ∀ t, ∫ ω, u t ω ∂P = 0)
    (hu1 : ∀ t, ∫ ω, u t ω ^ 2 ∂P = 1) (hb : 0 < b) (hb1 : b ≤ 1)
    (hc0 : 0 ≤ c) (hc1 : c < 1) (hp : (1 - c) ^ 2 = 1536 * p)
    (hcov : (ν.prod ν).real {q | c < ∫ ω, u q.1 ω * u q.2 ω ∂P} ≤ b ^ 14)
    (hw : Measurable w) (hw0 : ∀ x, 0 ≤ w x) (hw1 : ∀ x, w x ≤ 1) (hwτ : ∀ x, τ ≤ x → w x = 1)
    (M : ℕ) :
    -(p⁻¹ * (3 + τ ^ 2 / 2) * M) ≤
      ∫ x : Fin M → Ω, Real.log (max b (∫ t, ∏ a, w (u t (x a)) ∂ν)) ∂(Measure.pi fun _ => P) := by
  have := hu.isProbabilityMeasure
  have hp0 : 0 < p := by linarith [pow_pos (sub_pos.2 hc1) 2]
  set A := 2 * Real.exp (2 + τ ^ 2 / 2) with hA
  have hA0 : 0 < A := by positivity
  set X : (Fin M → Ω) → ℝ := fun x => max b (∫ t, ∏ a, w (u t (x a)) ∂ν) with hX
  have hX0 (x : Fin M → Ω) : 0 < X x := hb.trans_le (le_max_left _ _)
  have hXm : Measurable X := by
    have h := measurable_integral_mul_prod_comp (ν := ν) (W := fun _ => 1) hum measurable_const hw M
    simp only [one_mul] at h
    exact measurable_const.max h
  have hi : Integrable (fun x => X x ^ (-p)) (Measure.pi fun _ => P) :=
    .of_bound (hXm.pow_const _).aestronglyMeasurable (b ^ (-p)) (.of_forall fun x => by
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (hX0 x).le _)]
      exact Real.rpow_le_rpow_of_nonpos hb (le_max_left _ _) (by linarith))
  have hil : Integrable (fun x => Real.log (X x)) (Measure.pi fun _ => P) :=
    .of_bound (Real.measurable_log.comp hXm).aestronglyMeasurable (-Real.log b)
      (.of_forall fun x => abs_log_max_le hb hb1 (integral_mem_Icc_of_forall_mem_Icc
        (fun t => Finset.prod_nonneg fun i _ => hw0 _)
        fun t => Finset.prod_le_one₀ (fun i _ => hw0 _) fun i _ => hw1 _).2)
  have h := hu.integral_max_integral_prod_rpow_neg_le (τ := τ) (ν := ν) (W := fun _ => 1) hum hu0
    hu1 hb hc0 hc1 hp hcov hw hw0 hw1 hwτ M measurable_const (fun _ => zero_le_one) fun _ => le_rfl
  simp only [one_mul, integral_const, probReal_univ, one_smul, max_eq_right hb1, Real.one_rpow,
    mul_one] at h
  have hpt (x : Fin M → Ω) : -p * Real.log (X x) ≤
      X x ^ (-p) / A ^ M + (M * Real.log A - 1) := by
    have h1 : 0 < X x ^ (-p) := Real.rpow_pos_of_pos (hX0 x) _
    have h2 := Real.log_le_sub_one_of_pos (div_pos h1 (pow_pos hA0 M))
    rw [Real.log_div h1.ne' (pow_pos hA0 M).ne', Real.log_rpow (hX0 x), Real.log_pow] at h2
    linarith
  have h3 := integral_mono (hil.const_mul (-p))
    ((hi.div_const _).add (integrable_const (M * Real.log A - 1))) hpt
  simp only [Pi.add_apply] at h3
  rw [integral_const_mul, integral_add (hi.div_const _) (integrable_const _), integral_div,
    integral_const, probReal_univ, one_smul] at h3
  have h4 : (∫ x, X x ^ (-p) ∂(Measure.pi fun _ => P)) / A ^ M ≤ 1 :=
    (div_le_one (pow_pos hA0 M)).2 h
  have h5 : Real.log A ≤ 3 + τ ^ 2 / 2 := by
    rw [hA, Real.log_mul two_ne_zero (Real.exp_pos _).ne', Real.log_exp]
    linarith [Real.log_two_lt_d9]
  have h6 := mul_le_mul_of_nonneg_left h5 (Nat.cast_nonneg M)
  rw [mul_assoc, ← mul_neg, inv_mul_le_iff₀ hp0]
  linarith

/-- The truncated logarithm of a partition function with one separate factor is integrable. -/
theorem integrable_log_max_integral_mul_prod [IsProbabilityMeasure P]
    (hum : Measurable fun z : T × Ω => u z.1 z.2) (hb : 0 < b) (hb1 : b ≤ 1)
    (hW : Measurable W) (hW0 : ∀ t, 0 ≤ W t) (hW1 : ∀ t, W t ≤ 1) (hw : Measurable w)
    (hw0 : ∀ x, 0 ≤ w x) (hw1 : ∀ x, w x ≤ 1) (hw' : Measurable w') (hw0' : ∀ x, 0 ≤ w' x)
    (hw1' : ∀ x, w' x ≤ 1) (M : ℕ) :
    Integrable (fun p : Ω × (Fin M → Ω) =>
      Real.log (max b (∫ t, W t * w (u t p.1) * ∏ i, w' (u t (p.2 i)) ∂ν)))
      (P.prod (Measure.pi fun _ => P)) := by
  have hm : Measurable fun p : Ω × (Fin M → Ω) =>
      ∫ t, W t * w (u t p.1) * ∏ i, w' (u t (p.2 i)) ∂ν := by
    refine (Measurable.stronglyMeasurable (f := fun z : (Ω × (Fin M → Ω)) × T =>
      W z.2 * w (u z.2 z.1.1) * ∏ i, w' (u z.2 (z.1.2 i))) ?_).integral_prod_right'.measurable
    refine ((hW.comp measurable_snd).mul (hw.comp (hum.comp (by fun_prop :
      Measurable fun z : (Ω × (Fin M → Ω)) × T => (z.2, z.1.1))))).mul
      (Finset.measurable_fun_prod _ fun i _ => hw'.comp (hum.comp (by fun_prop :
        Measurable fun z : (Ω × (Fin M → Ω)) × T => (z.2, z.1.2 i))))
  refine .of_bound (Real.measurable_log.comp (measurable_const.max hm)).aestronglyMeasurable
    (-Real.log b) (.of_forall fun p => abs_log_max_le hb hb1 (integral_mem_Icc_of_forall_mem_Icc
      (fun t => ?_) fun t => ?_).2)
  · exact mul_nonneg (mul_nonneg (hW0 t) (hw0 _)) (Finset.prod_nonneg fun i _ => hw0' _)
  · exact (mul_le_of_le_one_right (mul_nonneg (hW0 t) (hw0 _))
      (Finset.prod_le_one₀ (fun i _ => hw0' _) fun i _ => hw1' _)).trans
        ((mul_le_of_le_one_right (hW0 t) (hw1 _)).trans (hW1 t))

/-- **The replacement of all factors, from the replacement of one factor.** Suppose that the
replacement of `w` by `w' ≤ w` in one factor changes the mean of the truncated logarithm by at most
`K`, for every weight `W` with values in `[0, 1]`. Then the replacement in `M` independent factors
changes it by at most `M K`. -/
theorem integral_log_max_sub_log_max_prod_le_of_forall [IsProbabilityMeasure P]
    (hum : Measurable fun z : T × Ω => u z.1 z.2) (hb : 0 < b) (hb1 : b ≤ 1) (hw : Measurable w)
    (hw' : Measurable w') (hw0 : ∀ x, 0 ≤ w' x) (hww : ∀ x, w' x ≤ w x) (hw1 : ∀ x, w x ≤ 1)
    {K : ℝ} (hK : ∀ {W : T → ℝ}, Measurable W → (∀ t, 0 ≤ W t) → (∀ t, W t ≤ 1) →
      ∫ ω, (Real.log (max b (∫ t, W t * w (u t ω) ∂ν)) -
        Real.log (max b (∫ t, W t * w' (u t ω) ∂ν))) ∂P ≤ K) (M : ℕ) (hW : Measurable W)
    (hW0 : ∀ t, 0 ≤ W t) (hW1 : ∀ t, W t ≤ 1) :
    ∫ x : Fin M → Ω, (Real.log (max b (∫ t, W t * ∏ a, w (u t (x a)) ∂ν)) -
        Real.log (max b (∫ t, W t * ∏ a, w' (u t (x a)) ∂ν))) ∂(Measure.pi fun _ => P) ≤
      M * K := by
  have hw0' (x : ℝ) : 0 ≤ w x := (hw0 x).trans (hww x)
  have hw1' (x : ℝ) : w' x ≤ 1 := (hww x).trans (hw1 x)
  induction M generalizing W with
  | zero => simp
  | succ M ih =>
    have hi {v v' : ℝ → ℝ} (hv : Measurable v) (hv0 : ∀ x, 0 ≤ v x) (hv1 : ∀ x, v x ≤ 1)
        (hv' : Measurable v') (hv0' : ∀ x, 0 ≤ v' x) (hv1' : ∀ x, v' x ≤ 1) :=
      integrable_log_max_integral_mul_prod (P := P) (ν := ν) (b := b) hum hb hb1 hW hW0 hW1
        hv hv0 hv1 hv' hv0' hv1' M
    have h1 := (hi hw hw0' hw1 hw hw0' hw1).sub (hi hw hw0' hw1 hw' hw0 hw1')
    have h2 := (hi hw hw0' hw1 hw' hw0 hw1').sub (hi hw' hw0 hw1' hw' hw0 hw1')
    have hcomp (v : ℝ → ℝ) (hv : Measurable v) (c : Ω) : Measurable fun t => v (u t c) :=
      hv.comp (hum.comp measurable_prodMk_right)
    rw [integral_pi_snoc]
    simp only [integral_mul_prod_snoc_comp]
    calc _ = ∫ c, ∫ a : Fin M → Ω, _ ∂(Measure.pi fun _ => P) ∂P +
          ∫ a : Fin M → Ω, ∫ c, _ ∂P ∂(Measure.pi fun _ => P) := by
          rw [← integral_prod _ h1, ← integral_prod_symm _ h2, ← integral_add h1 h2]
          exact integral_congr_ae (.of_forall fun p => (sub_add_sub_cancel _ _ _).symm)
      _ ≤ M * K + K := by
          refine add_le_add ((integral_mono h1.integral_prod_left (integrable_const (M * K))
            fun c => ih (hW.mul (hcomp w hw c)) (fun t => mul_nonneg (hW0 t) (hw0' _))
              fun t => (mul_le_of_le_one_right (hW0 t) (hw1 _)).trans (hW1 t)).trans_eq (by simp))
            ((integral_mono h2.integral_prod_right (integrable_const K) fun a => ?_).trans_eq
              (by simp))
          have hp0 (t : T) : 0 ≤ ∏ i, w' (u t (a i)) := Finset.prod_nonneg fun i _ => hw0 _
          have h := hK
            (hW.mul (Finset.measurable_fun_prod _ fun i _ => hcomp w' hw' (a i)))
            (fun t => mul_nonneg (hW0 t) (hp0 t)) (fun t => (mul_le_of_le_one_right (hW0 t)
              (Finset.prod_le_one₀ (fun i _ => hw0 _) fun i _ => hw1' _)).trans (hW1 t))
          simpa only [Pi.sub_apply, Pi.mul_apply, mul_right_comm] using h
      _ = _ := by push_cast; ring

/-- **The replacement of all Gaussian factors.** Let `1_[τ, ∞) ≤ w' ≤ w ≤ 1`. For `M` independent
copies of the Gaussian process, the mean of the logarithm of the partition function, truncated from
below at `b`, changes by at most `M` times a constant which depends on `τ` and `c` only, times a
small power of the Gaussian mean of `w - w'`. The bound does not depend on the space `T`. -/
theorem IsGaussianProcess.integral_log_max_sub_log_max_prod_le (hu : IsGaussianProcess u P)
    (hum : Measurable fun z : T × Ω => u z.1 z.2) (hu0 : ∀ t, ∫ ω, u t ω ∂P = 0)
    (hu1 : ∀ t, ∫ ω, u t ω ^ 2 ∂P = 1) (hb : 0 < b) (hb1 : b ≤ 1)
    (hc0 : 0 ≤ c) (hc1 : c < 1) (hm : (1 - c) ^ 2 = 3072 * m)
    (hcov : (ν.prod ν).real {q | c < ∫ ω, u q.1 ω * u q.2 ω ∂P} ≤ b ^ 14)
    (hw : Measurable w) (hw' : Measurable w') (hw0 : ∀ x, 0 ≤ w' x) (hww : ∀ x, w' x ≤ w x)
    (hw1 : ∀ x, w x ≤ 1) (hwτ : ∀ x, τ ≤ x → w' x = 1) (M : ℕ) (hW : Measurable W)
    (hW0 : ∀ t, 0 ≤ W t) (hW1 : ∀ t, W t ≤ 1) :
    ∫ x : Fin M → Ω, (Real.log (max b (∫ t, W t * ∏ a, w (u t (x a)) ∂ν)) -
        Real.log (max b (∫ t, W t * ∏ a, w' (u t (x a)) ∂ν))) ∂(Measure.pi fun _ => P) ≤
      M * (m⁻¹ * √(2 * Real.exp (2 + τ ^ 2 / 2)) *
        (∫ x, (w x - w' x) ∂gaussianReal 0 1) ^ m) := by
  have := hu.isProbabilityMeasure
  exact integral_log_max_sub_log_max_prod_le_of_forall hum hb hb1 hw hw' hw0 hww hw1
    (fun hW hW0 hW1 => hu.integral_log_max_sub_log_max_le hum hu0 hu1 hb hc0 hc1 hm hcov hW hW0 hW1
      hw hw' hw0 hww hw1 hwτ) M hW hW0 hW1

/-- **The replacement of all Gaussian factors, with two levels of truncation.** As
`IsGaussianProcess.integral_log_max_sub_log_max_prod_le`, under the condition of
`IsGaussianProcess.integral_log_max_sub_log_max_le_add`: a covariance larger than `c` with any given
point has a `ν`-probability of at most `b β ^ 12`. -/
theorem IsGaussianProcess.integral_log_max_sub_log_max_prod_le_add (hu : IsGaussianProcess u P)
    (hum : Measurable fun z : T × Ω => u z.1 z.2) (hu0 : ∀ t, ∫ ω, u t ω ∂P = 0)
    (hu1 : ∀ t, ∫ ω, u t ω ^ 2 ∂P = 1) (hb : 0 < b) (hb1 : b ≤ 1) (hβ : 0 < β)
    (hc0 : 0 ≤ c) (hc1 : c < 1) (hm : (1 - c) ^ 2 = 3072 * m)
    (hcov : ∀ t, ν.real {t' | c < ∫ ω, u t ω * u t' ω ∂P} ≤ b * β ^ 12)
    (hw : Measurable w) (hw' : Measurable w') (hw0 : ∀ x, 0 ≤ w' x) (hww : ∀ x, w' x ≤ w x)
    (hw1 : ∀ x, w x ≤ 1) (hwτ : ∀ x, τ ≤ x → w' x = 1) (M : ℕ) (hW : Measurable W)
    (hW0 : ∀ t, 0 ≤ W t) (hW1 : ∀ t, W t ≤ 1) :
    ∫ x : Fin M → Ω, (Real.log (max b (∫ t, W t * ∏ a, w (u t (x a)) ∂ν)) -
        Real.log (max b (∫ t, W t * ∏ a, w' (u t (x a)) ∂ν))) ∂(Measure.pi fun _ => P) ≤
      M * (m⁻¹ * √(2 * Real.exp (2 + τ ^ 2 / 2)) * (∫ x, (w x - w' x) ∂gaussianReal 0 1) ^ m +
        -Real.log b * (β ^ (2 * m) * (2 * Real.exp (2 + τ ^ 2 / 2)))) := by
  have := hu.isProbabilityMeasure
  exact integral_log_max_sub_log_max_prod_le_of_forall hum hb hb1 hw hw' hw0 hww hw1
    (fun hW hW0 hW1 => hu.integral_log_max_sub_log_max_le_add hum hu0 hu1 hb hb1 hβ hc0 hc1 hm hcov
      hW hW0 hW1 hw hw' hw0 hww hw1 hwτ) M hW hW0 hW1

end ProbabilityTheory
