/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Analysis.Calculus.QuadraticTaylor
public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Moment.BoundedMoments
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.BoundedTilted
public import Mathlib.Probability.Moments.MGFAnalytic
public import Mathlib.Probability.Moments.Tilted
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Integrated fluctuations of an exponentially tilted bounded variable

Krzakala--Zdeborová, Appendix 1.C, Lemma 6 (the fluctuation--dissipation argument). For a
finite measure `μ ≠ 0` and a variable `X` with values in `[A, B]`, the tilted mean
`t ↦ 𝔼_{μ.tilted (t X)} X` is the derivative of the cumulant generating function, and its
derivative is the tilted variance. Integrating over `[a, b]` gives

`∫ t in a..b, Var[X; μ.tilted (t X)] = 𝔼_b X - 𝔼_a X ≤ B - A`,

which is `2 B` for `|X| ≤ B`.

In the Curie--Weiss model `X = N · (mean spin)`, `t = β h` and `B = N`; the bound says that the
variance of the magnetization is at most `2 / N` on average over the field.

The derivatives of the tilted mean and of the tilted variance are the tilted variance and the third
central moment (`hasDerivAt_integral_tilted_mul_self`, `hasDerivAt_variance_tilted_mul`). These
formulas hold for every variable with exponential moments. For a bounded variable, they give the
second-order expansion of the cumulant generating function (`abs_cgf_sub_le`) and the first-order
expansion of the tilted mean (`abs_integral_tilted_mul_sub_le`), with explicit remainders.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real

namespace ProbabilityTheory

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → ℝ}

/-- The mean of a variable with values in `[A, B]` under any exponential tilt lies in `[A, B]`:
`(cgf X μ)'(t) ∈ [A, B]`. -/
theorem deriv_cgf_mem_Icc_of_ae_mem_Icc [IsFiniteMeasure μ] [NeZero μ] {A B : ℝ}
    (hX : AEMeasurable X μ) (hb : ∀ᵐ ω ∂μ, X ω ∈ Set.Icc A B) (t : ℝ) :
    deriv (cgf X μ) t ∈ Set.Icc A B := by
  have hset := integrableExpSet_eq_univ_of_ae_abs_le hX
    (hb.mono fun ω hω => abs_le_max_abs_abs hω.1 hω.2)
  have hexp : Integrable (fun ω => Real.exp (t * X ω)) μ := by
    change t ∈ integrableExpSet X μ
    simp [hset]
  have := isProbabilityMeasure_tilted hexp
  rw [← integral_tilted_mul_self (by simp [hset])]
  have hac := tilted_absolutelyContinuous μ fun ω => t * X ω
  exact integral_mem_Icc_of_ae_mem_Icc (hX.mono_ac hac).aestronglyMeasurable (hac.ae_le hb)

/-- The mean of a bounded variable under any exponential tilt is bounded by the same constant:
`|(cgf X μ)'(t)| ≤ B`. -/
theorem abs_deriv_cgf_le_of_abs_le [IsFiniteMeasure μ] [NeZero μ] {B : ℝ}
    (hX : AEMeasurable X μ) (hb : ∀ᵐ ω ∂μ, |X ω| ≤ B) (t : ℝ) :
    |deriv (cgf X μ) t| ≤ B :=
  abs_le.2 (deriv_cgf_mem_Icc_of_ae_mem_Icc hX (hb.mono fun _ hω => abs_le.1 hω) t)

/-- **The cumulant generating function of a variable bounded by `B` is `B`-Lipschitz**, for every
finite measure `μ ≠ 0`. -/
theorem lipschitzWith_cgf_of_ae_abs_le [IsFiniteMeasure μ] [NeZero μ] {B : NNReal}
    (hX : AEMeasurable X μ) (hb : ∀ᵐ ω ∂μ, |X ω| ≤ B) : LipschitzWith B (cgf X μ) :=
  lipschitzWith_of_nnNorm_deriv_le (fun t => by
    have ht : t ∈ interior (integrableExpSet X μ) := by
      simp [integrableExpSet_eq_univ_of_ae_abs_le hX hb]
    exact (analyticAt_cgf ht).differentiableAt) fun t => abs_deriv_cgf_le_of_abs_le hX hb t

/-- **The second derivative of the cumulant generating function of a bounded variable.** For a
variable with values in `[A, B]` and `m = (cgf X μ)'(t)`, the second derivative at `t` is
nonnegative and at most `(B - m) (m - A)`. It is the variance under the tilted measure, whose mean
is `m`. -/
theorem deriv_deriv_cgf_mem_Icc_of_ae_mem_Icc [IsFiniteMeasure μ] [NeZero μ] {A B : ℝ}
    (hX : AEMeasurable X μ) (hb : ∀ᵐ ω ∂μ, X ω ∈ Set.Icc A B) (t : ℝ) :
    deriv (deriv (cgf X μ)) t ∈
      Set.Icc 0 ((B - deriv (cgf X μ) t) * (deriv (cgf X μ) t - A)) := by
  have hset := integrableExpSet_eq_univ_of_ae_abs_le hX
    (hb.mono fun ω hω => abs_le_max_abs_abs hω.1 hω.2)
  have ht : t ∈ interior (integrableExpSet X μ) := by simp [hset]
  have := isProbabilityMeasure_tilted (interior_subset ht)
  have hac := tilted_absolutelyContinuous μ fun ω => t * X ω
  have h : deriv (deriv (cgf X μ)) t = Var[X; μ.tilted fun ω => t * X ω] := by
    rw [variance_tilted_mul ht, iteratedDeriv_succ, iteratedDeriv_one]
  rw [h, ← integral_tilted_mul_self ht]
  exact ⟨variance_nonneg _ _, variance_le_sub_mul_sub (hac.ae_le hb) (hX.mono_ac hac)⟩

section Derivatives

variable {t : ℝ}

/-- **The derivative of a tilted moment.** For `t` in the interior of the set of the parameters with
an exponential moment, the derivative of the average of `X ^ n` under the tilted measure is the
tilted covariance of `X ^ n` and `X`. -/
theorem hasDerivAt_integral_pow_tilted_mul (ht : t ∈ interior (integrableExpSet X μ)) (n : ℕ) :
    HasDerivAt (fun s => ∫ a, X a ^ n ∂μ.tilted (fun a => s * X a))
      ((∫ a, X a ^ (n + 1) ∂μ.tilted (fun a => t * X a)) -
        (∫ a, X a ^ n ∂μ.tilted (fun a => t * X a)) * ∫ a, X a ∂μ.tilted (fun a => t * X a)) t := by
  rcases eq_or_ne μ 0 with rfl | hμ
  · simpa using hasDerivAt_const t (0 : ℝ)
  have h0 : mgf X μ t ≠ 0 := (mgf_pos' hμ (interior_subset ht)).ne'
  simp only [integral_tilted_eq_div]
  refine ((hasDerivAt_integral_pow_mul_exp_real ht n).div (hasDerivAt_mgf ht) h0).congr_deriv ?_
  simp only [mgf] at h0 ⊢
  field_simp

/-- The derivative of the tilted mean is the tilted variance. -/
theorem hasDerivAt_integral_tilted_mul_self (ht : t ∈ interior (integrableExpSet X μ)) :
    HasDerivAt (fun s => ∫ a, X a ∂μ.tilted (fun a => s * X a))
      Var[X; μ.tilted (fun a => t * X a)] t := by
  rw [variance_tilted_mul ht, iteratedDeriv_succ, iteratedDeriv_one]
  refine (analyticAt_cgf ht).deriv.differentiableAt.hasDerivAt.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_interior.mem_nhds ht] with s hs using integral_tilted_mul_self hs

/-- The derivative of the tilted variance is the third central moment under the tilted measure. -/
theorem hasDerivAt_variance_tilted_mul (ht : t ∈ interior (integrableExpSet X μ)) :
    HasDerivAt (fun s => Var[X; μ.tilted (fun a => s * X a)])
      (∫ a, (X a - ∫ b, X b ∂μ.tilted (fun a => t * X a)) ^ 3 ∂μ.tilted (fun a => t * X a)) t := by
  rcases eq_or_ne μ 0 with rfl | hμ
  · simpa using hasDerivAt_const t (0 : ℝ)
  have : NeZero μ := ⟨hμ⟩
  have hP : ∀ s ∈ interior (integrableExpSet X μ), IsProbabilityMeasure (μ.tilted (s * X ·)) :=
    fun s hs => isProbabilityMeasure_tilted (interior_subset (s := integrableExpSet X μ) hs)
  have hvar : ∀ s ∈ interior (integrableExpSet X μ), Var[X; μ.tilted (fun a => s * X a)] =
      (∫ a, X a ^ 2 ∂μ.tilted (fun a => s * X a)) - (∫ a, X a ∂μ.tilted (fun a => s * X a)) ^ 2 :=
    fun s hs => by
      have := hP s hs
      exact variance_eq_sub (memLp_tilted_mul hs 2)
  refine (((hasDerivAt_integral_pow_tilted_mul ht 2).sub
    ((hasDerivAt_integral_tilted_mul_self ht).pow 2)).congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [isOpen_interior.mem_nhds ht] with s hs using hvar s hs
  have := hP t ht
  rw [hvar t ht]
  set ρ := μ.tilted fun a => t * X a
  set m := ∫ a, X a ∂ρ with hm
  have hi : ∀ n : ℕ, Integrable (fun a => X a ^ n) ρ := fun n => by
    have h := memLp_tilted_mul ht n
    exact h.integrable_norm_pow'.mono' (h.aestronglyMeasurable.pow n)
      (ae_of_all _ fun a => by simp)
  have i1 : Integrable X ρ := by simpa using hi 1
  have e : ∀ a, (X a - m) ^ 3 = X a ^ 3 - 3 * m * X a ^ 2 + 3 * m ^ 2 * X a - m ^ 3 :=
    fun a => by ring
  simp only [e]
  rw [integral_sub (by exact (((hi 3).sub ((hi 2).const_mul _)).add (i1.const_mul _)))
      (integrable_const _), integral_add (by exact (hi 3).sub ((hi 2).const_mul _))
      (i1.const_mul _), integral_sub (hi 3) ((hi 2).const_mul _), integral_const_mul,
    integral_const_mul, ← hm]
  simp
  ring

end Derivatives

/-- **Fluctuation--dissipation identity:** the tilted variance integrated over an interval is the
increment of the tilted mean, `∫ t in a..b, Var[X; μ.tilted (t X)] = 𝔼_b X - 𝔼_a X`. The variable
needs exponential moments near every point of the interval, and need not be bounded. -/
theorem intervalIntegral_variance_tilted_mul_eq_sub {a b : ℝ}
    (h : Set.uIcc a b ⊆ interior (integrableExpSet X μ)) :
    ∫ t in a..b, Var[X; μ.tilted (t * X ·)] =
      (∫ ω, X ω ∂μ.tilted (b * X ·)) - ∫ ω, X ω ∂μ.tilted (a * X ·) :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun _ ht => hasDerivAt_integral_tilted_mul_self (h ht))
    (ContinuousOn.intervalIntegrable fun _ ht =>
      (hasDerivAt_variance_tilted_mul (h ht)).continuousAt.continuousWithinAt)

/-- **Fluctuation--dissipation bound for a variable with values in `[A, B]`:** the tilted variance
integrated over any interval is at most the length of the range,
`∫ t in a..b, Var[X; μ.tilted (t X)] ≤ B - A`. -/
theorem intervalIntegral_variance_tilted_mul_le_sub [IsFiniteMeasure μ] [NeZero μ] {A B : ℝ}
    (hX : AEMeasurable X μ) (hb : ∀ᵐ ω ∂μ, X ω ∈ Set.Icc A B) {a b : ℝ} :
    ∫ t in a..b, Var[X; μ.tilted (t * X ·)] ≤ B - A := by
  have hb' := hb.mono fun ω hω => abs_le_max_abs_abs hω.1 hω.2
  have hset := integrableExpSet_eq_univ_of_ae_abs_le hX hb'
  rw [intervalIntegral_variance_tilted_mul_eq_sub (by simp [hset]),
    integral_tilted_mul_self (by simp [hset]), integral_tilted_mul_self (by simp [hset])]
  exact sub_le_sub (deriv_cgf_mem_Icc_of_ae_mem_Icc hX hb b).2
    (deriv_cgf_mem_Icc_of_ae_mem_Icc hX hb a).1

/-- **Fluctuation--dissipation bound** (Krzakala--Zdeborová, Lemma 6). For `|X| ≤ B` almost
surely, the tilted variance integrated over any interval is at most `2 B`:
`∫ t in a..b, Var[X; μ.tilted (t X)] ≤ 2 B`. -/
theorem intervalIntegral_variance_tilted_mul_le [IsFiniteMeasure μ] [NeZero μ] {B : ℝ}
    (hX : AEMeasurable X μ) (hb : ∀ᵐ ω ∂μ, |X ω| ≤ B) {a b : ℝ} :
    ∫ t in a..b, Var[X; μ.tilted (t * X ·)] ≤ 2 * B :=
  (intervalIntegral_variance_tilted_mul_le_sub hX (hb.mono fun _ hω => abs_le.1 hω)).trans_eq
    (by ring)

section Bounded
variable {C : ℝ}

/-- The third central moment of a variable bounded by `C` is at most `2 C³`. -/
theorem abs_integral_sub_integral_pow_three_le_of_ae_abs_le {ρ : Measure Ω}
    [IsProbabilityMeasure ρ] (hX : AEMeasurable X ρ) (hb : ∀ᵐ a ∂ρ, |X a| ≤ C) :
    |∫ a, (X a - ∫ b, X b ∂ρ) ^ 3 ∂ρ| ≤ 2 * C ^ 3 := by
  have hm : |∫ b, X b ∂ρ| ≤ C := by
    simpa using norm_integral_le_of_norm_le_const (f := X) (μ := ρ) (C := C) hb
  have hv := variance_le_sq_of_bounded (hb.mono fun a ha => abs_le.1 ha) hX
  have hi : Integrable (fun a => (X a - ∫ b, X b ∂ρ) ^ 2) ρ :=
    (((memLp_top_of_bound hX.aestronglyMeasurable C hb).mono_exponent
      le_top).sub (memLp_const _)).integrable_sq
  calc _ ≤ ∫ a, 2 * C * (X a - ∫ b, X b ∂ρ) ^ 2 ∂ρ := by
        refine norm_integral_le_of_norm_le (f := fun a => (X a - ∫ b, X b ∂ρ) ^ 3)
          (hi.const_mul (2 * C)) (hb.mono fun a ha => ?_)
        rw [Real.norm_eq_abs, abs_pow, pow_succ', sq_abs]
        exact mul_le_mul_of_nonneg_right ((abs_sub _ _).trans (by linarith)) (sq_nonneg _)
    _ = 2 * C * Var[X; ρ] := by rw [integral_const_mul, variance_eq_integral hX]
    _ ≤ 2 * C * ((C - -C) / 2) ^ 2 := by
        have := (abs_nonneg _).trans hm
        gcongr
    _ = _ := by ring

/-- The tilted variance of a variable bounded by `C` is a `2 C³`-Lipschitz function of the
parameter. -/
theorem abs_variance_tilted_mul_sub_le [IsFiniteMeasure μ] [NeZero μ] (hX : AEMeasurable X μ)
    (hb : ∀ᵐ a ∂μ, |X a| ≤ C) (s t : ℝ) :
    |Var[X; μ.tilted (fun a => s * X a)] - Var[X; μ.tilted (fun a => t * X a)]| ≤
      2 * C ^ 3 * |s - t| := by
  have hi : ∀ r, r ∈ interior (integrableExpSet X μ) := fun r => by
    simp [integrableExpSet_eq_univ_of_ae_abs_le hX hb]
  refine convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun r _ => (hasDerivAt_variance_tilted_mul (hi r)).hasDerivWithinAt)
    (fun r _ => ?_) (Set.mem_univ t) (Set.mem_univ s)
  have hac := tilted_absolutelyContinuous μ fun a => r * X a
  have := isProbabilityMeasure_tilted (interior_subset (s := integrableExpSet X μ) (hi r))
  exact abs_integral_sub_integral_pow_three_le_of_ae_abs_le (hX.mono_ac hac) (hac.ae_le hb)

/-- **The second-order expansion of the cumulant generating function** of a variable bounded by
`C`: the remainder is at most `C³ |t|³ / 3`. -/
theorem abs_cgf_sub_le [IsProbabilityMeasure μ] (hX : AEMeasurable X μ)
    (hb : ∀ᵐ a ∂μ, |X a| ≤ C) (t : ℝ) :
    |cgf X μ t - (t * (∫ a, X a ∂μ) + t ^ 2 / 2 * Var[X; μ])| ≤ C ^ 3 / 3 * |t| ^ 3 := by
  have hi : ∀ r, r ∈ interior (integrableExpSet X μ) := fun r => by
    simp [integrableExpSet_eq_univ_of_ae_abs_le hX hb]
  have h0 : μ.tilted (fun a => 0 * X a) = μ := by simp
  have := norm_sub_sub_smul_sub_smul_le_of_norm_deriv_sub_le_mul_abs (x₀ := 0)
    (x := t) (fun s _ => (hasDerivAt_log_integral_exp_mul_of_ae_abs_le hX hb s).hasDerivWithinAt)
    (fun s _ => (hasDerivAt_integral_tilted_mul_self (hi s)).hasDerivWithinAt)
    (fun s _ => abs_variance_tilted_mul_sub_le hX hb s 0)
  rw [h0] at this
  simp only [sub_zero, zero_mul, Real.exp_zero, integral_const, probReal_univ, smul_eq_mul,
    mul_one, Real.log_one, sub_sub, Real.norm_eq_abs] at this
  exact this.trans_eq (by ring)

/-- **The first-order expansion of the tilted mean** of a variable bounded by `C`: the remainder is
at most `C³ t²`. -/
theorem abs_integral_tilted_mul_sub_le [IsProbabilityMeasure μ] (hX : AEMeasurable X μ)
    (hb : ∀ᵐ a ∂μ, |X a| ≤ C) (t : ℝ) :
    |(∫ a, X a ∂μ.tilted (fun a => t * X a)) - ((∫ a, X a ∂μ) + t * Var[X; μ])| ≤
      C ^ 3 * t ^ 2 := by
  have hi : ∀ r, r ∈ interior (integrableExpSet X μ) := fun r => by
    simp [integrableExpSet_eq_univ_of_ae_abs_le hX hb]
  have h0 : μ.tilted (fun a => 0 * X a) = μ := by simp
  have := norm_sub_sub_smul_le_of_norm_deriv_sub_le_mul_abs (x₀ := 0) (x := t)
    (fun s _ => (hasDerivAt_integral_tilted_mul_self (hi s)).hasDerivWithinAt)
    (fun s _ => abs_variance_tilted_mul_sub_le hX hb s 0)
  rw [h0] at this
  simp only [sub_zero, smul_eq_mul, sub_sub, Real.norm_eq_abs, sq_abs] at this
  exact this.trans_eq (by ring)

end Bounded

end ProbabilityTheory
