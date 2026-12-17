/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.BoundedMoments
public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.BoundedTilted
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

The last section has the derivatives of the tilted mean and of the tilted variance. They are the
tilted variance and the third central moment.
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

/-- **Fluctuation--dissipation identity for a bounded variable:** the tilted variance integrated
over an interval is the increment of the tilted mean,
`∫ t in a..b, Var[X; μ.tilted (t X)] = 𝔼_b X - 𝔼_a X`. -/
theorem intervalIntegral_variance_tilted_mul_eq_sub [IsFiniteMeasure μ] {B : ℝ}
    (hX : AEMeasurable X μ) (hb : ∀ᵐ ω ∂μ, |X ω| ≤ B) (a b : ℝ) :
    ∫ t in a..b, Var[X; μ.tilted (t * X ·)] =
      (∫ ω, X ω ∂μ.tilted (b * X ·)) - ∫ ω, X ω ∂μ.tilted (a * X ·) := by
  have hint : ∀ t : ℝ, t ∈ interior (integrableExpSet X μ) := fun t => by
    simp [integrableExpSet_eq_univ_of_ae_abs_le hX hb]
  have hd1 : ∀ t, AnalyticAt ℝ (deriv (cgf X μ)) t := fun t => (analyticAt_cgf (hint t)).deriv
  have hd2 : ∀ t, AnalyticAt ℝ (deriv (deriv (cgf X μ))) t := fun t => (hd1 t).deriv
  have hvar : ∀ t, Var[X; μ.tilted (t * X ·)] = deriv (deriv (cgf X μ)) t := fun t => by
    rw [variance_tilted_mul (hint t), iteratedDeriv_succ, iteratedDeriv_one]
  simp_rw [hvar, integral_tilted_mul_self (hint _)]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => (hd1 t).differentiableAt.hasDerivAt)
    ((continuous_iff_continuousAt.2 fun t => (hd2 t).continuousAt).intervalIntegrable _ _)

/-- **Fluctuation--dissipation bound for a variable with values in `[A, B]`:** the tilted variance
integrated over any interval is at most the length of the range,
`∫ t in a..b, Var[X; μ.tilted (t X)] ≤ B - A`. -/
theorem intervalIntegral_variance_tilted_mul_le_sub [IsFiniteMeasure μ] [NeZero μ] {A B : ℝ}
    (hX : AEMeasurable X μ) (hb : ∀ᵐ ω ∂μ, X ω ∈ Set.Icc A B) {a b : ℝ} :
    ∫ t in a..b, Var[X; μ.tilted (t * X ·)] ≤ B - A := by
  have hb' := hb.mono fun ω hω => abs_le_max_abs_abs hω.1 hω.2
  have hset := integrableExpSet_eq_univ_of_ae_abs_le hX hb'
  rw [intervalIntegral_variance_tilted_mul_eq_sub hX hb',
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

section Derivatives

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ] [NeZero μ]
  {X : α → ℝ} {C : ℝ}

omit [NeZero μ] in
/-- The derivative of the tilted mean of a bounded variable is the tilted variance. -/
theorem hasDerivAt_integral_tilted_mul_self_of_ae_abs_le (hX : AEMeasurable X μ)
    (hb : ∀ᵐ a ∂μ, |X a| ≤ C) (t : ℝ) :
    HasDerivAt (fun s => ∫ a, X a ∂μ.tilted (fun a => s * X a))
      Var[X; μ.tilted (fun a => t * X a)] t := by
  have hint : ∀ t : ℝ, t ∈ interior (integrableExpSet X μ) := fun t => by
    simp [integrableExpSet_eq_univ_of_ae_abs_le hX hb]
  simp only [integral_tilted_mul_self (hint _), variance_tilted_mul (hint t), iteratedDeriv_succ]
  exact (analyticAt_cgf (hint t)).deriv.differentiableAt.hasDerivAt

/-- The derivative of the tilted variance of a bounded variable is the third central moment under
the tilted measure. -/
theorem hasDerivAt_variance_tilted_mul_of_ae_abs_le (hX : AEMeasurable X μ)
    (hb : ∀ᵐ a ∂μ, |X a| ≤ C) (t : ℝ) :
    HasDerivAt (fun s => Var[X; μ.tilted (fun a => s * X a)])
      (∫ a, (X a - ∫ b, X b ∂μ.tilted (fun a => t * X a)) ^ 3 ∂μ.tilted (fun a => t * X a)) t := by
  have hac := fun r : ℝ => tilted_absolutelyContinuous μ fun a => r * X a
  have hP : ∀ r : ℝ, IsProbabilityMeasure (μ.tilted fun a => r * X a) := fun r =>
    isProbabilityMeasure_tilted (by
      change r ∈ integrableExpSet X μ
      simp [integrableExpSet_eq_univ_of_ae_abs_le hX hb])
  have hM : ∀ r, MemLp X ⊤ (μ.tilted fun a => r * X a) := fun r =>
    memLp_top_of_bound (hX.mono_ac (hac r)).aestronglyMeasurable C ((hac r).ae_le hb)
  have hvar : ∀ r, Var[X; μ.tilted (fun a => r * X a)] =
      (∫ a, X a ^ 2 ∂μ.tilted (fun a => r * X a)) - (∫ a, X a ∂μ.tilted (fun a => r * X a)) ^ 2 :=
    fun r => variance_eq_sub ((hM r).mono_exponent le_top)
  have h1 := hasDerivAt_integral_tilted_mul_self_of_ae_abs_le hX hb t
  have h2 := hasDerivAt_integral_tilted_mul_of_ae_abs_le hX (hX.pow_const 2) hb
    (B := C ^ 2) (hb.mono fun a ha => by
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) ha 2) t
  simp only [funext hvar]
  refine (h2.sub (h1.pow 2)).congr_deriv ?_
  have := hP t
  rw [hvar t]
  set ρ := μ.tilted fun a => t * X a
  set m := ∫ a, X a ∂ρ with hm
  have i1 : Integrable X ρ := (hM t).integrable le_top
  have i2 : Integrable (fun a => X a ^ 2) ρ := ((hM t).mono_exponent le_top).integrable_sq
  have i3 : Integrable (fun a => X a ^ 3) ρ := by
    refine (((hM t).mono_exponent (p := 3) le_top).integrable_norm_pow (by norm_num)).mono'
      (i1.aestronglyMeasurable.pow 3) (ae_of_all _ fun a => by simp)
  have e : ∀ a, (X a - m) ^ 3 = X a ^ 3 - 3 * m * X a ^ 2 + 3 * m ^ 2 * X a - m ^ 3 :=
    fun a => by ring
  simp only [e, ← pow_succ]
  rw [integral_sub (by exact ((i3.sub (i2.const_mul _)).add (i1.const_mul _)))
      (integrable_const _), integral_add (by exact i3.sub (i2.const_mul _)) (i1.const_mul _),
    integral_sub i3 (i2.const_mul _), integral_const_mul, integral_const_mul, ← hm]
  simp
  ring

/-- The third central moment of a variable bounded by `C` is at most `2 C³`. -/
theorem abs_integral_sub_integral_pow_three_le_of_ae_abs_le {ρ : Measure α}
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
theorem abs_variance_tilted_mul_sub_le (hX : AEMeasurable X μ) (hb : ∀ᵐ a ∂μ, |X a| ≤ C)
    (s t : ℝ) :
    |Var[X; μ.tilted (fun a => s * X a)] - Var[X; μ.tilted (fun a => t * X a)]| ≤
      2 * C ^ 3 * |s - t| := by
  refine convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun r _ => (hasDerivAt_variance_tilted_mul_of_ae_abs_le hX hb r).hasDerivWithinAt)
    (fun r _ => ?_) (Set.mem_univ t) (Set.mem_univ s)
  have hac := tilted_absolutelyContinuous μ fun a => r * X a
  have := isProbabilityMeasure_tilted (μ := μ) (f := fun a => r * X a) (by
    change r ∈ integrableExpSet X μ
    simp [integrableExpSet_eq_univ_of_ae_abs_le hX hb])
  exact abs_integral_sub_integral_pow_three_le_of_ae_abs_le (hX.mono_ac hac) (hac.ae_le hb)
end Derivatives

end ProbabilityTheory
