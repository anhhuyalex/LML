/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Moments.SubExponential
import LeanMachineLearning.ForMathlib.Algebra.Order.Clamp
import LeanMachineLearning.ForMathlib.Probability.Moments.SubExponentialCriterion

/-!
# Truncation of a standardized variable with exponential moments

Let `y` have mean `0`, variance `1` and exponential moments. Then there is a bounded function `g y`
of `y`, also with mean `0` and variance `1`, such that the difference `y - g y` is sub-exponential
with a small first parameter: `𝔼 exp (t (y - g y)) ≤ exp (V t² / 2)` for `|t| ≤ K`, where `K` is
given and `V` is as small as we want. The bound for `g` depends only on `K`, on `V` and on a bound
for one exponential moment of `y`. So the truncation is uniform over families of laws.

The function `g` projects `y` to an interval `[-r, r]`, subtracts the mean of the projection and
divides by its standard deviation. The error is at most a constant times `exp |y| / r`.

## Main results

* `ProbabilityTheory.exists_forall_exists_truncation_hasSubexponentialMGF`: the truncation.
-/

public section

open MeasureTheory

namespace ProbabilityTheory

variable {μ : Measure ℝ} {D r : ℝ}

/-- The projection to `[-r, r]`. -/
local notation "clamp[" r ", " y "]" => max (-r) (min r y)

private theorem abs_clamp_le_abs (hr : 0 ≤ r) (y : ℝ) : |clamp[r, y]| ≤ |y| := by
  rw [abs_max_neg_min_eq_min_abs hr]
  exact min_le_right _ _

private theorem abs_sub_clamp_eq (hr : 0 ≤ r) (y : ℝ) : |y - clamp[r, y]| = max (|y| - r) 0 := by
  rcases le_total |y| r with h | h
  · rw [TauCeti.max_neg_min_eq_self_of_abs_le h, sub_self, abs_zero, max_eq_right (sub_nonpos.2 h)]
  · rw [max_eq_left (sub_nonneg.2 h)]
    rcases le_abs.1 h with h1 | h1
    · rw [min_eq_left h1, max_eq_right (by linarith), abs_of_nonneg (by linarith),
        abs_of_nonneg (by linarith)]
    · rw [min_eq_right (by linarith), max_eq_left (by linarith), abs_of_nonpos (by linarith),
        abs_of_nonpos (by linarith)]
      ring

private theorem abs_sub_clamp_le (hr : 0 < r) (y : ℝ) : |y - clamp[r, y]| ≤ y ^ 2 / r := by
  rw [abs_sub_clamp_eq hr.le, le_div_iff₀ hr, ← sq_abs y]
  rcases le_total (|y| - r) 0 with h | h
  · rw [max_eq_right h, zero_mul]
    positivity
  · rw [max_eq_left h]
    nlinarith [sq_nonneg (|y| - r), abs_nonneg y]

/-- The first three powers of `|y|` in terms of `exp |y|`. -/
private theorem abs_pow_le_exp (y : ℝ) :
    1 + |y| ≤ Real.exp |y| ∧ y ^ 2 ≤ 2 * Real.exp |y| ∧ |y| ^ 3 ≤ 6 * Real.exp |y| := by
  have h2 := Real.pow_div_factorial_le_exp |y| (abs_nonneg y) 2
  have h3 := Real.pow_div_factorial_le_exp |y| (abs_nonneg y) 3
  norm_num [Nat.factorial] at h2 h3
  exact ⟨by linarith [Real.add_one_le_exp |y|], by linarith, by linarith⟩

/-- The mean and the variance of the projection to `[-r, r]` of a standardized variable. -/
private theorem mean_and_variance_clamp [IsProbabilityMeasure μ] (hr : 1 ≤ r) (hD : 1 ≤ D)
    (hrD : 52 * D ≤ r) (h0 : ∫ y, y ∂μ = 0) (h1 : ∫ y, y ^ 2 ∂μ = 1)
    (hi : Integrable (fun y => Real.exp |y|) μ) (hiD : ∫ y, Real.exp |y| ∂μ ≤ D) :
    |∫ y, clamp[r, y] ∂μ| ≤ 1 / r ∧
      1 - 13 * D / r ≤ ∫ y, clamp[r, y] ^ 2 ∂μ - (∫ y, clamp[r, y] ∂μ) ^ 2 ∧
      ∫ y, clamp[r, y] ^ 2 ∂μ - (∫ y, clamp[r, y] ∂μ) ^ 2 ≤ 1 := by
  have hr0 : 0 < r := by linarith
  have hsq : Integrable (fun y : ℝ => y ^ 2) μ := (hi.const_mul 2).mono' (by fun_prop)
    (.of_forall fun y => by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact (abs_pow_le_exp y).2.1)
  have hid : Integrable (fun y : ℝ => y) μ := hi.mono' (by fun_prop)
    (.of_forall fun y => by rw [Real.norm_eq_abs]; linarith [(abs_pow_le_exp y).1])
  have hT : Integrable (fun y => clamp[r, y]) μ :=
    .of_bound (by fun_prop) r (.of_forall fun y => abs_max_neg_min_left_le hr0.le y)
  have hT2 : Integrable (fun y => clamp[r, y] ^ 2) μ := hsq.mono' (by fun_prop)
    (.of_forall fun y => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact sq_le_sq.2 (abs_clamp_le_abs hr0.le y))
  have hm : |∫ y, clamp[r, y] ∂μ| ≤ 1 / r := by
    have h2 : ∫ y, clamp[r, y] ∂μ = -∫ y, (y - clamp[r, y]) ∂μ := by
      rw [integral_sub hid hT, h0, zero_sub, neg_neg]
    rw [h2, abs_neg, ← h1, ← integral_div]
    exact abs_integral_le_integral_abs.trans (integral_mono (hid.sub hT).abs (hsq.div_const r)
      fun y => abs_sub_clamp_le hr0 y)
  have hle : ∫ y, clamp[r, y] ^ 2 ∂μ ≤ 1 := h1 ▸ integral_mono hT2 hsq fun y =>
    sq_le_sq.2 (abs_clamp_le_abs hr0.le y)
  have hge : 1 - ∫ y, clamp[r, y] ^ 2 ∂μ ≤ 12 * D / r := by
    rw [← h1, ← integral_sub hsq hT2]
    refine (integral_mono (hsq.sub hT2) (hi.const_mul (12 / r)) fun y => ?_).trans ?_
    · have h3 := abs_sub_clamp_le hr0 y
      have h4 := abs_clamp_le_abs hr0.le y
      have h5 : y ^ 2 - clamp[r, y] ^ 2 = (y - clamp[r, y]) * (y + clamp[r, y]) := by ring
      have h6 : |y + clamp[r, y]| ≤ 2 * |y| := (abs_add_le _ _).trans (by linarith)
      calc y ^ 2 - clamp[r, y] ^ 2 ≤ |y - clamp[r, y]| * |y + clamp[r, y]| := by
            rw [h5, ← abs_mul]
            exact le_abs_self _
        _ ≤ y ^ 2 / r * (2 * |y|) := by gcongr
        _ = 2 / r * |y| ^ 3 := by rw [← sq_abs y]; ring
        _ ≤ 2 / r * (6 * Real.exp |y|) := by gcongr; exact (abs_pow_le_exp y).2.2
        _ = 12 / r * Real.exp |y| := by ring
    · rw [integral_const_mul, div_mul_eq_mul_div]
      gcongr
  have hm2 : (∫ y, clamp[r, y] ∂μ) ^ 2 ≤ D / r := by
    rw [← sq_abs]
    calc |∫ y, clamp[r, y] ∂μ| ^ 2 ≤ (1 / r) ^ 2 := by gcongr
      _ ≤ 1 / r := pow_le_of_le_one (by positivity) (by rwa [div_le_one hr0]) two_ne_zero
      _ ≤ D / r := by gcongr
  have e : 13 * D / r = 12 * D / r + D / r := by ring
  exact ⟨hm, by linarith, by linarith [sq_nonneg (∫ y, clamp[r, y] ∂μ)]⟩

/-- The standardized projection does not change a variable with the values `±1`. -/
private theorem standardize_clamp_ae_eq_id (hr : 1 ≤ r) (h0 : ∫ y, y ∂μ = 0)
    (h1 : ∫ y, y ^ 2 ∂μ = 1) (h : ∀ᵐ y ∂μ, |y| = 1) :
    (fun y => (clamp[r, y] - ∫ z, clamp[r, z] ∂μ) /
      √(∫ z, clamp[r, z] ^ 2 ∂μ - (∫ z, clamp[r, z] ∂μ) ^ 2)) =ᵐ[μ] id := by
  have h2 : (fun y => clamp[r, y]) =ᵐ[μ] id := h.mono fun y hy =>
    TauCeti.max_neg_min_eq_self_of_abs_le (hy.le.trans hr)
  have h3 : ∫ y, clamp[r, y] ∂μ = 0 := (integral_congr_ae h2).trans h0
  have h4 : ∫ y, clamp[r, y] ^ 2 ∂μ = 1 :=
    (integral_congr_ae (h2.mono fun y hy => congrArg (· ^ 2) hy)).trans h1
  filter_upwards [h2] with y hy
  simpa [h3, h4] using hy

/-- The error of the truncation. Here `m` and `s` are the mean and the standard deviation of the
projection. -/
private theorem abs_sub_div_le {m s : ℝ} (hr : 1 ≤ r) (hD : 1 ≤ D) (hm : |m| ≤ 1 / r)
    (hs : 1 / 2 ≤ s) (hs1 : s ≤ 1) (hsD : 1 - s ≤ 13 * D / r) (y : ℝ) :
    |y - (clamp[r, y] - m) / s| ≤ 78 * D / r * Real.exp |y| ∧
      |y - (clamp[r, y] - m) / s| ≤ 4 * |y| + 2 := by
  have hr0 : 0 < r := by linarith
  have hs0 : 0 < s := by linarith
  have he : y - (clamp[r, y] - m) / s = ((s - 1) * y + (y - clamp[r, y]) + m) / s := by
    field_simp
    ring
  have h1 : |(s - 1) * y + (y - clamp[r, y]) + m| ≤
      (1 - s) * |y| + |y - clamp[r, y]| + |m| := by
    refine (abs_add_three _ _ _).trans_eq ?_
    rw [abs_mul, abs_of_nonpos (by linarith : s - 1 ≤ 0), neg_sub]
  have h2 {C : ℝ} (hC : |(s - 1) * y + (y - clamp[r, y]) + m| ≤ C) :
      |y - (clamp[r, y] - m) / s| ≤ 2 * C := by
    rw [he, abs_div, abs_of_pos hs0, div_le_iff₀ hs0]
    nlinarith [(abs_nonneg _).trans hC]
  obtain ⟨h3, h4, -⟩ := abs_pow_le_exp y
  constructor
  · refine (h2 (h1.trans (add_le_add (add_le_add (mul_le_mul_of_nonneg_right hsD (abs_nonneg y))
      (abs_sub_clamp_le hr0 y)) hm))).trans ?_
    have h5 : 13 * D / r * |y| + y ^ 2 / r + 1 / r ≤ 13 * D / r * (|y| + y ^ 2 + 1) := by
      have h6 : 1 / r ≤ 13 * D / r := by gcongr; linarith
      have h7 : y ^ 2 / r = 1 / r * y ^ 2 := by ring
      rw [h7]
      nlinarith [sq_nonneg y]
    have h8 : 13 * D / r * (|y| + y ^ 2 + 1) ≤ 13 * D / r * (3 * Real.exp |y|) := by
      gcongr
      linarith
    refine (mul_le_mul_of_nonneg_left (h5.trans h8) zero_le_two).trans_eq ?_
    ring
  · have h5 : |y - clamp[r, y]| ≤ |y| := by
      rw [abs_sub_clamp_eq hr0.le]
      exact max_le (by linarith) (abs_nonneg y)
    have h6 : |m| ≤ 1 := hm.trans ((div_le_one hr0).2 hr)
    refine (h2 (h1.trans (add_le_add (add_le_add (mul_le_mul_of_nonneg_right
      (by linarith : 1 - s ≤ 1) (abs_nonneg y)) h5) h6))).trans_eq ?_
    ring

/-- The mean and the variance of a standardized variable. -/
private theorem integral_standardize {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : Integrable X P)
    (hX2 : Integrable (fun ω => X ω ^ 2) P) {v : ℝ}
    (hv : ∫ ω, X ω ^ 2 ∂P - (∫ ω, X ω ∂P) ^ 2 = v) (hv0 : 0 < v) :
    ∫ ω, (X ω - ∫ x, X x ∂P) / √v ∂P = 0 ∧ ∫ ω, ((X ω - ∫ x, X x ∂P) / √v) ^ 2 ∂P = 1 := by
  set m := ∫ ω, X ω ∂P
  constructor
  · rw [integral_div, integral_sub hX (integrable_const m)]
    simp [m]
  · have e (ω : Ω) : ((X ω - m) / √v) ^ 2 = (X ω ^ 2 - 2 * m * X ω + m ^ 2) / v := by
      rw [div_pow, Real.sq_sqrt hv0.le]
      ring
    have h1 : Integrable (fun ω => 2 * m * X ω) P := hX.const_mul _
    have h2 : Integrable (fun ω => X ω ^ 2 - 2 * m * X ω) P := hX2.sub h1
    simp only [e]
    rw [integral_div, div_eq_one_iff_eq hv0.ne', integral_add h2 (integrable_const _)]
    rw [integral_sub hX2 h1, integral_const_mul]
    simp only [integral_const, probReal_univ, one_smul]
    rw [← hv]
    ring

/-- A centered function `f y` with `|f y| ≤ c exp |y|` and `|f y| ≤ 4 |y| + 2` is sub-exponential,
with a first parameter of order `c²`. -/
private theorem hasSubexponentialMGF_of_abs_le_mul_exp [IsProbabilityMeasure μ] {f : ℝ → ℝ}
    (hf : Measurable f) {K c : ℝ} (hK : 0 < K) (h0 : ∫ y, f y ∂μ = 0)
    (h1 : ∀ y, |f y| ≤ c * Real.exp |y|) (h2 : ∀ y, |f y| ≤ 4 * |y| + 2)
    (hi : Integrable (fun y => Real.exp ((4 * K + 2) * |y|)) μ)
    (hD : ∫ y, Real.exp ((4 * K + 2) * |y|) ∂μ ≤ D) :
    HasSubexponentialMGF f (c ^ 2 * Real.exp (2 * K) * D) K⁻¹ μ := by
  have hle (y : ℝ) : f y ^ 2 * Real.exp (K * |f y|) ≤
      c ^ 2 * Real.exp (2 * K) * Real.exp ((4 * K + 2) * |y|) := by
    have h3 := mul_le_mul_of_nonneg_left (h2 y) hK.le
    rw [← sq_abs]
    calc _ ≤ (c * Real.exp |y|) ^ 2 * Real.exp (K * (4 * |y| + 2)) := by
          gcongr
          exact h1 y
      _ = c ^ 2 * (Real.exp |y| ^ 2 * Real.exp (K * (4 * |y| + 2))) := by ring
      _ = c ^ 2 * (Real.exp (2 * K) * Real.exp ((4 * K + 2) * |y|)) := by
          rw [← Real.exp_natCast_mul, ← Real.exp_add, ← Real.exp_add]
          push_cast
          ring_nf
      _ = _ := by ring
  have hi2 : Integrable (fun y => f y ^ 2 * Real.exp (K * |f y|)) μ :=
    (hi.const_mul _).mono' (by fun_prop) (.of_forall fun y => by
      rw [Real.norm_of_nonneg (by positivity)]
      exact hle y)
  refine hasSubexponentialMGF_of_integral_sq_mul_exp_le hf.aemeasurable hK h0 hi2
    ((integral_mono hi2 (hi.const_mul _) hle).trans ?_)
  rw [integral_const_mul]
  gcongr

/-- **Truncation of a standardized variable.** Let `K, V > 0` and let `D` be a number. Then there is
a bound `R` with the following property. Let `μ` be a law with mean `0`, variance `1` and
`∫ exp ((4 K + 2) |y|) dμ ≤ D`. Then there is a function `g` with values in `[-R, R]` such that
`g y` has mean `0` and variance `1`, and `y - g y` is sub-exponential with the parameters `V` and
`K⁻¹`. If `|y| = 1` almost surely, then `g y = y` almost surely. -/
theorem exists_forall_exists_truncation_hasSubexponentialMGF {K V : ℝ} (hK : 0 < K) (hV : 0 < V)
    (D : ℝ) : ∃ R : ℝ, ∀ (μ : Measure ℝ) [IsProbabilityMeasure μ], ∫ y, y ∂μ = 0 →
      ∫ y, y ^ 2 ∂μ = 1 → Integrable (fun y => Real.exp ((4 * K + 2) * |y|)) μ →
      ∫ y, Real.exp ((4 * K + 2) * |y|) ∂μ ≤ D →
      ∃ g : ℝ → ℝ, Measurable g ∧ (∀ y, |g y| ≤ R) ∧ ∫ y, g y ∂μ = 0 ∧ ∫ y, g y ^ 2 ∂μ = 1 ∧
        ((∀ᵐ y ∂μ, |y| = 1) → g =ᵐ[μ] id) ∧
        HasSubexponentialMGF (fun y => y - g y) V K⁻¹ μ := by
  set D' := max D 1 with hD'
  have hD1 : 1 ≤ D' := le_max_right _ _
  set C := (78 * D') ^ 2 * Real.exp (2 * K) * D' with hC
  obtain ⟨r, hr1, hr2⟩ : ∃ r, 52 * D' ≤ r ∧ C / V ≤ r := ⟨_, le_max_left _ _, le_max_right _ _⟩
  have hr : 1 ≤ r := by linarith
  have hr0 : 0 < r := by linarith
  refine ⟨2 * (r + 1), fun μ _ h0 h1 hi hiD => ?_⟩
  have hexp (y : ℝ) : Real.exp |y| ≤ Real.exp ((4 * K + 2) * |y|) :=
    Real.exp_le_exp.2 (le_mul_of_one_le_left (abs_nonneg y) (by linarith))
  have hi1 : Integrable (fun y => Real.exp |y|) μ := hi.mono' (by fun_prop)
    (.of_forall fun y => by rw [Real.norm_of_nonneg (Real.exp_pos _).le]; exact hexp y)
  obtain ⟨hm, hv, hv1⟩ := mean_and_variance_clamp hr hD1 hr1 h0 h1 hi1
    ((integral_mono hi1 hi hexp).trans (hiD.trans (le_max_left _ _)))
  set m := ∫ y, clamp[r, y] ∂μ with hmdef
  set v := ∫ y, clamp[r, y] ^ 2 ∂μ - m ^ 2 with hvdef
  have hDr : 13 * D' / r ≤ 1 / 4 := by rw [div_le_iff₀ hr0]; linarith
  have hv0 : 0 < v := by linarith
  have hs : 1 / 2 ≤ √v := Real.le_sqrt_of_sq_le (by linarith)
  have hs1 : √v ≤ 1 := Real.sqrt_le_one.2 hv1
  have hsv : v ≤ √v := by nlinarith [Real.sq_sqrt hv0.le]
  have hT : Integrable (fun y => clamp[r, y]) μ :=
    .of_bound (by fun_prop) r (.of_forall fun y => abs_max_neg_min_left_le hr0.le y)
  have hT2 : Integrable (fun y => clamp[r, y] ^ 2) μ :=
    .of_bound (by fun_prop) (r ^ 2) (.of_forall fun y => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact sq_le_sq.2 ((abs_max_neg_min_left_le hr0.le y).trans (le_abs_self r)))
  have herr := abs_sub_div_le (D := D') hr hD1 hm hs hs1 (by linarith)
  have hid : Integrable (fun y : ℝ => y) μ := hi1.mono' (by fun_prop)
    (.of_forall fun y => by rw [Real.norm_eq_abs]; linarith [(abs_pow_le_exp y).1])
  obtain ⟨hg0, hg1⟩ := integral_standardize hT hT2 hvdef.symm hv0
  have hgi : Integrable (fun y => (clamp[r, y] - m) / √v) μ :=
    (hT.sub (integrable_const m)).div_const _
  refine ⟨fun y => (clamp[r, y] - m) / √v, by fun_prop, fun y => ?_, hg0, hg1, fun h => ?_, ?_⟩
  · have h2 := (abs_sub (clamp[r, y]) m).trans (add_le_add (abs_max_neg_min_left_le hr0.le y)
      (hm.trans ((div_le_one hr0).2 hr)))
    rw [abs_div, abs_of_pos (by linarith : 0 < √v), div_le_iff₀ (by linarith)]
    nlinarith
  · exact standardize_clamp_ae_eq_id hr h0 h1 h
  · refine (hasSubexponentialMGF_of_abs_le_mul_exp (by fun_prop) hK ?_ (fun y => (herr y).1)
      (fun y => (herr y).2) hi (hiD.trans (le_max_left D 1))).mono ?_ le_rfl
    · rw [integral_sub hid hgi, hg0, h0, sub_zero]
    · calc (78 * D' / r) ^ 2 * Real.exp (2 * K) * D' = C / r ^ 2 := by rw [hC]; ring
        _ ≤ C / r := by
            gcongr
            exact le_self_pow₀ hr two_ne_zero
        _ ≤ V := by rwa [div_le_iff₀ hr0, ← div_le_iff₀' hV]

end ProbabilityTheory
