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

end ProbabilityTheory
