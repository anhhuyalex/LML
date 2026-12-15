/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Probability.Moments.MGFAnalytic
public import Mathlib.Probability.Moments.Tilted
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Integrated fluctuations of an exponentially tilted bounded variable

Krzakala--Zdeborová, Appendix 1.C, Lemma 6 (the fluctuation--dissipation argument). For a
probability measure `μ` and a variable `X` with `|X| ≤ B`, the tilted mean
`t ↦ 𝔼_{μ.tilted (t X)} X` is the derivative of the cumulant generating function, and its
derivative is the tilted variance. Integrating over `[a, b]` gives

`∫ t in a..b, Var[X; μ.tilted (t X)] = 𝔼_b X - 𝔼_a X ≤ 2 B`.

In the Curie--Weiss model `X = N · (mean spin)`, `t = β h` and `B = N`; the bound says that the
variance of the magnetization is at most `2 / N` on average over the field.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real

namespace ProbabilityTheory

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → ℝ}

/-- For a bounded variable every exponential moment is finite, so the cumulant generating
function is analytic on all of `ℝ`. -/
theorem integrableExpSet_eq_univ_of_abs_le [IsFiniteMeasure μ] {B : ℝ}
    (hX : AEStronglyMeasurable X μ) (hb : ∀ᵐ ω ∂μ, |X ω| ≤ B) :
    integrableExpSet X μ = Set.univ := by
  refine Set.eq_univ_of_forall fun t => ?_
  refine Integrable.of_bound (C := Real.exp (|t| * B))
    (Real.continuous_exp.comp_aestronglyMeasurable (hX.const_mul t)) ?_
  filter_upwards [hb] with ω hω
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_exp.2 ((le_abs_self _).trans (by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left hω (abs_nonneg t)))

/-- The mean of a bounded variable under any exponential tilt is bounded by the same constant:
`|(cgf X μ)'(t)| ≤ B`. -/
theorem abs_deriv_cgf_le_of_abs_le [IsProbabilityMeasure μ] {B : ℝ}
    (hX : AEStronglyMeasurable X μ) (hb : ∀ᵐ ω ∂μ, |X ω| ≤ B) (t : ℝ) :
    |deriv (cgf X μ) t| ≤ B := by
  have hset := integrableExpSet_eq_univ_of_abs_le hX hb
  have ht : t ∈ interior (integrableExpSet X μ) := by simp [hset]
  have hi : Integrable (fun ω => Real.exp (t * X ω)) μ := by
    have : t ∈ integrableExpSet X μ := by simp [hset]
    exact this
  have hpos : 0 < mgf X μ t := mgf_pos hi
  have hXe : Integrable (fun ω => X ω * Real.exp (t * X ω)) μ := by
    refine Integrable.of_bound (C := B * Real.exp (|t| * B))
      (hX.mul (Real.continuous_exp.comp_aestronglyMeasurable (hX.const_mul t))) ?_
    filter_upwards [hb] with ω hω
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul hω (Real.exp_le_exp.2 ((le_abs_self _).trans (by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left hω (abs_nonneg t)))) (Real.exp_pos _).le
      ((abs_nonneg _).trans hω)
  rw [deriv_cgf ht, abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
  calc |∫ ω, X ω * Real.exp (t * X ω) ∂μ| ≤ ∫ ω, |X ω * Real.exp (t * X ω)| ∂μ :=
        abs_integral_le_integral_abs
    _ ≤ ∫ ω, B * Real.exp (t * X ω) ∂μ := by
        refine integral_mono_ae hXe.abs (hi.const_mul B) ?_
        filter_upwards [hb] with ω hω
        rw [abs_mul, abs_of_pos (Real.exp_pos _)]
        exact mul_le_mul_of_nonneg_right hω (Real.exp_pos _).le
    _ = B * mgf X μ t := by rw [integral_const_mul, mgf]

/-- **Fluctuation--dissipation bound** (Krzakala--Zdeborová, Lemma 6). For `|X| ≤ B` almost
surely, the tilted variance integrated over any interval is at most `2 B`:
`∫ t in a..b, Var[X; μ.tilted (t X)] ≤ 2 B`. -/
theorem intervalIntegral_variance_tilted_mul_le [IsProbabilityMeasure μ] {B : ℝ}
    (hX : AEStronglyMeasurable X μ) (hb : ∀ᵐ ω ∂μ, |X ω| ≤ B) {a b : ℝ} :
    ∫ t in a..b, Var[X; μ.tilted (t * X ·)] ≤ 2 * B := by
  have hset := integrableExpSet_eq_univ_of_abs_le hX hb
  have hint : ∀ t : ℝ, t ∈ interior (integrableExpSet X μ) := fun t => by simp [hset]
  have hd1 : ∀ t, AnalyticAt ℝ (deriv (cgf X μ)) t := fun t => (analyticAt_cgf (hint t)).deriv
  have hd2 : ∀ t, AnalyticAt ℝ (deriv (deriv (cgf X μ))) t := fun t => (hd1 t).deriv
  have hvar : ∀ t, Var[X; μ.tilted (t * X ·)] = deriv (deriv (cgf X μ)) t := fun t => by
    rw [variance_tilted_mul (hint t), iteratedDeriv_succ, iteratedDeriv_one]
  simp_rw [hvar]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := deriv (cgf X μ))
    (fun t _ => (hd1 t).differentiableAt.hasDerivAt)
    ((continuous_iff_continuousAt.2 fun t => (hd2 t).continuousAt).intervalIntegrable _ _)]
  have h1 := abs_deriv_cgf_le_of_abs_le hX hb b
  have h2 := abs_deriv_cgf_le_of_abs_le hX hb a
  linarith [(abs_le.1 h1).2, (abs_le.1 h2).1]

end ProbabilityTheory
