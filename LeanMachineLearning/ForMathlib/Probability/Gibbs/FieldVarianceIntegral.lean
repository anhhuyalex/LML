/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.BoundedTilted
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The variance of a bounded observable is integrable in the conjugate field

For a finite measure `μ` and the exponential family `μ_B = μ.tilted (d + B b)` with weights
`exp (d x + B b x)`, the mean `⟨b⟩_B` of a bounded observable `b` has derivative
`⟨b²⟩_B - ⟨b⟩_B²` in `B` (`hasDerivAt_integral_tilted_of_bounded` with `F = b`).  If `|b| ≤ K`,
the fundamental theorem of calculus therefore bounds the variance integrated over any interval of
fields by the oscillation of the mean:
`∫_{B₁}^{B₂} Var_B (b) dB = ⟨b⟩_{B₂} - ⟨b⟩_{B₁} ≤ 2 K`.  This is the concentration argument of
Krzakala--Zdeborová, Exercise 2.2 (2), for the magnetization of the random field Ising model, and
the same mechanism as Talagrand's field-integrated overlap concentration.

* `integral_tilted_variance_eq_sub`: the integrated variance is the increment of the mean.
* `integral_tilted_variance_le`: the bound `2 K`, for an arbitrary finite measure.
* `integral_gibbs_variance_le`: the finite Gibbs sum (counting measure) form.
-/

@[expose] public section

open MeasureTheory intervalIntegral Filter Topology

/-- The mean of a bounded observable `F` under the exponential family `μ.tilted (d + B b)` is
differentiable in the field `B`, with derivative the covariance `⟨F b⟩ - ⟨F⟩⟨b⟩`. -/
theorem hasDerivAt_integral_tilted_add_mul {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] [NeZero μ] {d b F : α → ℝ} (hd : Measurable d) (hb : Measurable b)
    (hF : Measurable F) {D K C : ℝ} (hD : ∀ a, d a ≤ D) (hK : ∀ a, |b a| ≤ K)
    (hC : ∀ a, |F a| ≤ C) (B : ℝ) :
    HasDerivAt (fun r : ℝ => ∫ a, F a ∂μ.tilted (fun a => d a + r * b a))
      ((∫ a, F a * b a ∂μ.tilted (fun a => d a + B * b a)) -
        (∫ a, F a ∂μ.tilted (fun a => d a + B * b a)) *
          ∫ a, b a ∂μ.tilted (fun a => d a + B * b a)) B := by
  refine hasDerivAt_integral_tilted_of_bounded (E := fun r a => d a + r * b a)
    (E' := fun _ => b) (s := Metric.ball B 1) (Metric.ball_mem_nhds B one_pos)
    (fun r _ => hd.add (hb.const_mul r)) hb (A := D + (|B| + 1) * K) ?_
    (integrable_const K) (fun _ _ a => hK a) (fun a r _ => ?_) hF hC
  · intro r hr a
    have hr' : |r| ≤ |B| + 1 := by
      have := Metric.mem_ball.1 hr
      rw [Real.dist_eq] at this
      calc |r| = |(r - B) + B| := by ring_nf
        _ ≤ |r - B| + |B| := abs_add_le _ _
        _ ≤ |B| + 1 := by linarith
    have hK0 : 0 ≤ K := (abs_nonneg _).trans (hK a)
    have : r * b a ≤ (|B| + 1) * K := by
      calc r * b a ≤ |r * b a| := le_abs_self _
        _ = |r| * |b a| := abs_mul _ _
        _ ≤ (|B| + 1) * K := mul_le_mul hr' (hK a) (abs_nonneg _) (by positivity)
    linarith [hD a]
  · simpa using ((hasDerivAt_id r).mul_const (b a)).const_add (d a)

/-- **The variance integrated over an interval of fields** is the increment of the mean.  For a
finite measure `μ` and the exponential family `μ_B = μ.tilted (d + B b)` with `d` bounded above and
`b` bounded, `∫_{B₁}^{B₂} (⟨b²⟩_B - ⟨b⟩_B²) dB = ⟨b⟩_{B₂} - ⟨b⟩_{B₁}`. -/
theorem integral_tilted_variance_eq_sub {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] [NeZero μ] {d b : α → ℝ} (hd : Measurable d) (hb : Measurable b)
    {D K : ℝ} (hD : ∀ a, d a ≤ D) (hK : ∀ a, |b a| ≤ K) (B₁ B₂ : ℝ) :
    ∫ B in B₁..B₂, ((∫ a, b a ^ 2 ∂μ.tilted (fun a => d a + B * b a)) -
      (∫ a, b a ∂μ.tilted (fun a => d a + B * b a)) ^ 2) =
    (∫ a, b a ∂μ.tilted (fun a => d a + B₂ * b a)) -
      ∫ a, b a ∂μ.tilted (fun a => d a + B₁ * b a) := by
  have h1 : ∀ B, HasDerivAt (fun r : ℝ => ∫ a, b a ∂μ.tilted (fun a => d a + r * b a))
      ((∫ a, b a ^ 2 ∂μ.tilted (fun a => d a + B * b a)) -
        (∫ a, b a ∂μ.tilted (fun a => d a + B * b a)) ^ 2) B := fun B => by
    have := hasDerivAt_integral_tilted_add_mul (μ := μ) hd hb hb hD hK hK B
    simpa only [sq] using this
  have h2 : Continuous fun B : ℝ => ∫ a, b a ^ 2 ∂μ.tilted (fun a => d a + B * b a) :=
    continuous_iff_continuousAt.2 fun B =>
      (hasDerivAt_integral_tilted_add_mul (μ := μ) hd hb (hb.pow_const 2) hD hK
        (C := K ^ 2) (fun a => by
          rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hK a) 2) B).continuousAt
  have hcont : Continuous fun B : ℝ => (∫ a, b a ^ 2 ∂μ.tilted (fun a => d a + B * b a)) -
      (∫ a, b a ∂μ.tilted (fun a => d a + B * b a)) ^ 2 :=
    h2.sub ((continuous_iff_continuousAt.2 fun B => (h1 B).continuousAt).pow 2)
  exact integral_eq_sub_of_hasDerivAt (fun B _ => h1 B) (hcont.intervalIntegrable _ _)

/-- **The integrated variance in the conjugate field is at most twice the bound.** For a finite
measure `μ` and the exponential family `μ_B = μ.tilted (d + B b)` with `d` bounded above and
`|b| ≤ K`, `∫_{B₁}^{B₂} (⟨b²⟩_B - ⟨b⟩_B²) dB ≤ 2 K`. -/
theorem integral_tilted_variance_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] [NeZero μ] {d b : α → ℝ} (hd : Measurable d) (hb : Measurable b)
    {D K : ℝ} (hD : ∀ a, d a ≤ D) (hK : ∀ a, |b a| ≤ K) (B₁ B₂ : ℝ) :
    ∫ B in B₁..B₂, ((∫ a, b a ^ 2 ∂μ.tilted (fun a => d a + B * b a)) -
      (∫ a, b a ∂μ.tilted (fun a => d a + B * b a)) ^ 2) ≤ 2 * K := by
  rw [integral_tilted_variance_eq_sub hd hb hD hK]
  have hm : ∀ B : ℝ, |∫ a, b a ∂μ.tilted (fun a => d a + B * b a)| ≤ K := fun B => by
    have : IsProbabilityMeasure (μ.tilted (fun a => d a + B * b a)) :=
      isProbabilityMeasure_tilted_of_ae_le (C := D + |B| * K)
        (hd.add (hb.const_mul B)).aemeasurable (ae_of_all _ fun a => by
          have : B * b a ≤ |B| * K := by
            calc B * b a ≤ |B * b a| := le_abs_self _
              _ = |B| * |b a| := abs_mul _ _
              _ ≤ |B| * K := mul_le_mul_of_nonneg_left (hK a) (abs_nonneg _)
          linarith [hD a])
    calc _ ≤ ∫ a, |b a| ∂μ.tilted (fun a => d a + B * b a) :=
          abs_integral_le_integral_abs
      _ ≤ ∫ _, K ∂μ.tilted (fun a => d a + B * b a) :=
          integral_mono_of_nonneg (ae_of_all _ fun a => abs_nonneg _)
            (integrable_const K) (ae_of_all _ hK)
      _ = K := by simp
  linarith [(abs_le.1 (hm B₂)).2, (abs_le.1 (hm B₁)).1]

/-- **The integrated variance in the conjugate field, finite Gibbs sums.** For weights
`exp (d x + B b x)` on a finite nonempty type with `|b| ≤ K`,
`∫_{B₁}^{B₂} (⟨b²⟩_B - ⟨b⟩_B²) dB ≤ 2 K`, where `⟨f⟩_B = ∑ exp (d + B b) f / ∑ exp (d + B b)`.
This is `integral_tilted_variance_le` for the counting measure. -/
theorem integral_gibbs_variance_le {α : Type*} [Fintype α] [Nonempty α] (d b : α → ℝ) {K : ℝ}
    (hK : ∀ x, |b x| ≤ K) (B₁ B₂ : ℝ) :
    ∫ B in B₁..B₂, ((∑ x, Real.exp (d x + B * b x) * b x ^ 2) / ∑ x, Real.exp (d x + B * b x) -
      ((∑ x, Real.exp (d x + B * b x) * b x) / ∑ x, Real.exp (d x + B * b x)) ^ 2) ≤ 2 * K := by
  let : MeasurableSpace α := ⊤
  have : MeasurableSingletonClass α := ⟨fun _ => trivial⟩
  have : NeZero (Measure.count : Measure α) := ⟨by
    intro h
    have := congrArg (fun μ : Measure α => μ {Classical.arbitrary α}) h
    simp at this⟩
  obtain ⟨x₀, hx₀⟩ := Finite.exists_max d
  have hm : ∀ f : α → ℝ, Measurable f := fun f _ _ => trivial
  have key := integral_tilted_variance_le (μ := (Measure.count : Measure α)) (hm d) (hm b)
    (D := d x₀) hx₀ hK B₁ B₂
  convert key using 3 with B
  simp only [integral_tilted_eq_div, integral_count, mul_comm (b _), mul_comm (b _ ^ 2)]
