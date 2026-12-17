/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Analysis.Convex.DerivConvergence
public import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.LogSumExpTilt
public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.FiniteReplicaTilted
public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.SqrtCauchySchwarz
public import LeanMachineLearning.ForMathlib.Probability.Gibbs.FieldVarianceIntegral
public import LeanMachineLearning.ForMathlib.Probability.Moments.TanhMeanFieldEstimate
public import LeanMachineLearning.SpinGlasses.Gibbs.GibbsMeasure

/-!
# Concentration of an observable under a random Gibbs measure, on average over its coefficient

Let `X` and `b` be random functions on a finite set. Let `⟨·⟩ₜ` be the average with respect to the
Gibbs measure with the weights `exp (X a + t b a)`, let `φ t = log ∑ₐ exp (X a + t b a)`, and let
`m t = 𝔼⟨b⟩ₜ`. If the free energy `φ t` is concentrated, then `b` is close to `m t` under the Gibbs
measure, for most values of `t`. There are two sources of fluctuations.

* The fluctuations of `b` under the Gibbs measure: the variance `⟨b²⟩ₜ - ⟨b⟩ₜ²` is the derivative
  of `⟨b⟩ₜ`, so its integral over `t` is an increment of `⟨b⟩ₜ`.
* The fluctuations of `⟨b⟩ₜ` in the randomness: `⟨b⟩ₜ` is the derivative of the convex function `φ`,
  and two close convex functions have close derivatives (`ConvexOn.abs_deriv_sub_deriv_le`).

This is the argument of Panchenko, Theorem 3.3. There `b` is one term of a Gaussian perturbation of
the Hamiltonian. Nothing about the law of `X` and `b` is needed.

## Main declarations

* `ProbabilityTheory.hasDerivAt_integral_log_sum_exp_add_mul_random`,
  `ProbabilityTheory.convexOn_integral_log_sum_exp_add_mul`: `𝔼 φ` is convex, with derivative `m`.
* `ProbabilityTheory.intervalIntegral_integral_abs_sub_integral_count_tilted_le`: the fluctuations
  under the Gibbs measure.
* `ProbabilityTheory.integral_abs_integral_count_tilted_sub_le`: the fluctuations of `⟨b⟩ₜ`.
* `ProbabilityTheory.intervalIntegral_integral_abs_sub_count_tilted_le`: the two bounds together.

## References

* [D. Panchenko, *The Sherrington-Kirkpatrick Model*, Springer, 2013], Section 3.2.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset Set intervalIntegral

namespace ProbabilityTheory

section Deterministic

variable {α : Type*} [Finite α] [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α]

/-- **Fluctuations under the Gibbs measure**, for fixed `X` and `b`: the mean absolute deviation of
`b` from its Gibbs average, integrated over `t ∈ [t₁, t₂]`, is at most
`√((t₂ - t₁) (⟨b⟩_{t₂} - ⟨b⟩_{t₁}))`. -/
theorem intervalIntegral_integral_abs_sub_integral_count_tilted_le (X b : α → ℝ) {t₁ t₂ : ℝ}
    (ht : t₁ ≤ t₂) :
    ∫ t in t₁..t₂, ∫ a, |b a - ∫ c, b c ∂Measure.count.tilted fun c => X c + t * b c|
        ∂(Measure.count.tilted fun c => X c + t * b c) ≤
      √((t₂ - t₁) * ((∫ a, b a ∂Measure.count.tilted fun c => X c + t₂ * b c) -
        ∫ a, b a ∂Measure.count.tilted fun c => X c + t₁ * b c)) := by
  have := Fintype.ofFinite α
  have : NeZero (Measure.count : Measure α) := ⟨fun h => by
    simpa using congrArg (fun μ : Measure α => μ {Classical.arbitrary α}) h⟩
  obtain ⟨D, hD⟩ := Finite.bddAbove_range X
  obtain ⟨K, hK⟩ := Finite.bddAbove_range fun a => |b a|
  have hK' : ∀ a, |b a| ≤ K := fun a => hK ⟨a, rfl⟩
  have hc : ∀ {F : ℝ → α → ℝ}, (∀ a, Continuous fun t => F t a) →
      Continuous fun t => ∫ a, F t a ∂(Measure.count.tilted fun c => X c + t * b c) :=
    fun {F} hF => by
      simp_rw [integral_count_tilted]
      exact continuous_finsetSum _ fun a _ => ((by fun_prop : Continuous fun t : ℝ =>
        Real.exp (X a + t * b a)).div (by fun_prop) fun t => (sum_pos (fun c _ => Real.exp_pos _)
          univ_nonempty).ne').mul (hF a)
  have hm : Continuous fun t => ∫ c, b c ∂(Measure.count.tilted fun c => X c + t * b c) :=
    hc fun _ => continuous_const
  have hV : ∀ t, Var[b; Measure.count.tilted fun c => X c + t * b c] =
      (∫ a, b a ^ 2 ∂(Measure.count.tilted fun c => X c + t * b c)) -
        (∫ a, b a ∂(Measure.count.tilted fun c => X c + t * b c)) ^ 2 := fun t => by
    have : IsProbabilityMeasure (Measure.count.tilted fun c => X c + t * b c) :=
      isProbabilityMeasure_tilted .of_finite
    exact variance_eq_sub (MemLp.of_discrete)
  have hVc : Continuous fun t => Var[b; Measure.count.tilted fun c => X c + t * b c] := by
    simp_rw [hV]
    exact (hc (F := fun _ a => b a ^ 2) fun _ => continuous_const).sub (hm.pow 2)
  calc _ ≤ ∫ t in t₁..t₂, √(Var[b; Measure.count.tilted fun c => X c + t * b c]) * √1 := by
        refine integral_mono_on ht ((hc fun a => (continuous_const.sub hm).abs).intervalIntegrable
          _ _) ((hVc.sqrt.mul continuous_const).intervalIntegrable _ _) fun t _ => ?_
        have : IsProbabilityMeasure (Measure.count.tilted fun c => X c + t * b c) :=
          isProbabilityMeasure_tilted .of_finite
        simpa using integral_abs_sub_integral_le_sqrt_variance (X := b)
          (ν := Measure.count.tilted fun c => X c + t * b c) MemLp.of_discrete
    _ ≤ √(∫ t in t₁..t₂, Var[b; Measure.count.tilted fun c => X c + t * b c]) *
        √(∫ _ in t₁..t₂, 1) := by
        simp only [integral_of_le ht]
        exact integral_sqrt_mul_sqrt_le_of_integrable
          ((hVc.intervalIntegrable t₁ t₂).1) (by simp)
          (ae_of_all _ fun t => variance_nonneg _ _) (ae_of_all _ fun _ => zero_le_one)
    _ = _ := by
        simp_rw [hV]
        rw [integral_tilted_variance_eq_sub (measurable_of_finite X) (measurable_of_finite b)
          (fun a => hD ⟨a, rfl⟩) hK' t₁ t₂, ← Real.sqrt_mul' _ (by simpa using ht)]
        simp [mul_comm]

end Deterministic

variable {α Ω : Type*} [Fintype α] [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α]
  [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X b : Ω → α → ℝ}

omit [IsProbabilityMeasure P] in
/-- A Gibbs average is measurable in the coefficient `t` and the randomness together. -/
theorem aemeasurable_integral_count_tilted_add_mul {α : Type*} [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {X b : Ω → α → ℝ}
    (hX : ∀ a, AEMeasurable (fun ω => X ω a) P) (hb : ∀ a, AEMeasurable (fun ω => b ω a) P)
    [SFinite P] {μ : Measure ℝ} [SFinite μ] {F : ℝ × Ω → α → ℝ}
    (hF : ∀ a, AEMeasurable (fun p => F p a) (μ.prod P)) :
    AEMeasurable (fun p : ℝ × Ω =>
      ∫ a, F p a ∂(Measure.count.tilted fun c => X p.2 c + p.1 * b p.2 c)) (μ.prod P) := by
  have := Fintype.ofFinite α
  have h : ∀ a, AEMeasurable (fun p : ℝ × Ω => Real.exp (X p.2 a + p.1 * b p.2 a)) (μ.prod P) :=
    fun a => ((hX a).comp_snd.add (measurable_fst.aemeasurable.mul (hb a).comp_snd)).exp
  simp_rw [integral_count_tilted]
  exact Finset.aemeasurable_fun_sum _ fun a _ =>
    ((h a).div (Finset.aemeasurable_fun_sum _ fun c _ => h c)).mul (hF a)

omit [IsProbabilityMeasure P] in
/-- The mean free energy `𝔼 log ∑ₐ exp (X a + t b a)` is finite and has the derivative `𝔼⟨b⟩ₜ`. -/
theorem hasDerivAt_integral_log_sum_exp_add_mul_random
    (hX : ∀ a, AEMeasurable (fun ω => X ω a) P) (hb : ∀ a, Integrable (fun ω => b ω a) P)
    (hZ : Integrable (fun ω => Real.log (∑ a, Real.exp (X ω a))) P) (t : ℝ) :
    Integrable (fun ω => Real.log (∑ a, Real.exp (X ω a + t * b ω a))) P ∧
    HasDerivAt (fun t => ∫ ω, Real.log (∑ a, Real.exp (X ω a + t * b ω a)) ∂P)
      (∫ ω, ∫ a, b ω a ∂(Measure.count.tilted fun c => X ω c + t * b ω c) ∂P) t := by
  have hB : Integrable (fun ω => ∑ a, |b ω a|) P := integrable_finsetSum _ fun a _ => (hb a).abs
  have hle : ∀ ω a, |b ω a| ≤ ∑ a, |b ω a| := fun ω a =>
    single_le_sum (f := fun a => |b ω a|) (fun _ _ => abs_nonneg _) (mem_univ a)
  have hm : ∀ t a, AEMeasurable (fun ω => X ω a + t * b ω a) P := fun t a =>
    (hX a).add ((hb a).aemeasurable.const_mul t)
  have hi : Integrable (fun ω => Real.log (∑ a, Real.exp (X ω a + t * b ω a))) P := by
    refine (hZ.abs.add (hB.const_mul |t|)).mono'
      (Finset.aemeasurable_fun_sum _ fun a _ => (hm t a).exp).log.aestronglyMeasurable
      (ae_of_all _ fun ω => ?_)
    have := abs_log_sum_exp_sub_le_of_forall (fun _ => 0) (fun a => X ω a + t * b ω a) (X ω)
      (M := |t| * ∑ a, |b ω a|) fun a => by
        rw [add_sub_cancel_left, abs_mul]
        exact mul_le_mul_of_nonneg_left (hle ω a) (abs_nonneg _)
    simp only [add_zero] at this
    have h2 := abs_sub_abs_le_abs_sub (Real.log (∑ a, Real.exp (X ω a + t * b ω a)))
      (Real.log (∑ a, Real.exp (X ω a)))
    simp only [Real.norm_eq_abs, Pi.add_apply]
    linarith
  exact ⟨hi, SpinGlasses.hasDerivAt_integral_log_sum_exp_path (S := Set.univ)
    (f := fun t ω a => X ω a + t * b ω a) (f' := fun _ ω a => b ω a) Filter.univ_mem hm
    (fun a => (hb a).aemeasurable) hi
    (fun ω s _ a => by simpa using ((hasDerivAt_id s).mul_const (b ω a)).const_add (X ω a))
    hB fun ω _ _ a => hle ω a⟩

omit [IsProbabilityMeasure P] in
/-- The mean free energy `𝔼 log ∑ₐ exp (X a + t b a)` is convex in `t`. -/
theorem convexOn_integral_log_sum_exp_add_mul
    (hX : ∀ a, AEMeasurable (fun ω => X ω a) P) (hb : ∀ a, Integrable (fun ω => b ω a) P)
    (hZ : Integrable (fun ω => Real.log (∑ a, Real.exp (X ω a))) P) :
    ConvexOn ℝ Set.univ fun t => ∫ ω, Real.log (∑ a, Real.exp (X ω a + t * b ω a)) ∂P :=
  integral_convexOn_of_integrand_ae convex_univ
    (ae_of_all _ fun ω => convexOn_log_sum_exp_add_mul (X ω) (b ω)) fun s _ =>
      (hasDerivAt_integral_log_sum_exp_add_mul_random hX hb hZ s).1

/-- **Fluctuations of the Gibbs average.**  If `𝔼|φ s - 𝔼 φ s| ≤ v` at the three points
`s = t - y, t, t + y`, then `𝔼|⟨b⟩ₜ - m t| ≤ m (t + y) - m (t - y) + 3 v / y`. -/
theorem integral_abs_integral_count_tilted_sub_le
    (hX : ∀ a, AEMeasurable (fun ω => X ω a) P) (hb : ∀ a, Integrable (fun ω => b ω a) P)
    (hZ : Integrable (fun ω => Real.log (∑ a, Real.exp (X ω a))) P) {φ : ℝ → Ω → ℝ}
    (hφ : ∀ t ω, φ t ω = Real.log (∑ a, Real.exp (X ω a + t * b ω a))) {m : ℝ → ℝ}
    (hm : ∀ t, m t = ∫ ω, ∫ a, b ω a ∂(Measure.count.tilted fun c => X ω c + t * b ω c) ∂P)
    {t y v : ℝ} (hy : 0 < y)
    (hv : ∀ s ∈ ({t - y, t, t + y} : Set ℝ), ∫ ω, |φ s ω - ∫ ω', φ s ω' ∂P| ∂P ≤ v) :
    ∫ ω, |∫ a, b ω a ∂(Measure.count.tilted fun c => X ω c + t * b ω c) - m t| ∂P ≤
      m (t + y) - m (t - y) + 3 * v / y := by
  have hd := hasDerivAt_integral_log_sum_exp_add_mul_random hX hb hZ
  have hθ := convexOn_integral_log_sum_exp_add_mul hX hb hZ
  simp only [← hm, ← hφ] at hd hθ
  have hi : ∀ s, Integrable (fun ω => |φ s ω - ∫ ω', φ s ω' ∂P|) P := fun s =>
    ((hd s).1.sub (integrable_const _)).abs
  have hsum : Integrable (fun ω => |φ (t + y) ω - ∫ ω', φ (t + y) ω' ∂P| +
      |φ (t - y) ω - ∫ ω', φ (t - y) ω' ∂P| + |φ t ω - ∫ ω', φ t ω' ∂P|) P :=
    ((hi (t + y)).add (hi (t - y))).add (hi t)
  calc _ ≤ ∫ ω, (m (t + y) - m (t - y) + (|φ (t + y) ω - ∫ ω', φ (t + y) ω' ∂P| +
          |φ (t - y) ω - ∫ ω', φ (t - y) ω' ∂P| + |φ t ω - ∫ ω', φ t ω' ∂P|) / y) ∂P := by
        refine integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _)
          ((integrable_const _).add (hsum.div_const y)) (ae_of_all _ fun ω => ?_)
        have h1 := convexOn_log_sum_exp_add_mul (X ω) (b ω)
        have h2 := SpinGlasses.hasDerivAt_log_sum_exp_path (t := t)
          (f := fun s a => X ω a + s * b ω a) (f' := b ω) fun a => by
            simpa using ((hasDerivAt_id t).mul_const (b ω a)).const_add (X ω a)
        simp only [← hφ] at h1 h2
        exact h1.abs_deriv_sub_deriv_le hθ hy (mem_univ _) (mem_univ _) h2
          (hd t).2 (hd _).2 (hd _).2
    _ = m (t + y) - m (t - y) + (∫ ω, |φ (t + y) ω - ∫ ω', φ (t + y) ω' ∂P| ∂P +
          ∫ ω, |φ (t - y) ω - ∫ ω', φ (t - y) ω' ∂P| ∂P +
            ∫ ω, |φ t ω - ∫ ω', φ t ω' ∂P| ∂P) / y := by
        rw [MeasureTheory.integral_add (integrable_const _) (hsum.div_const y),
          MeasureTheory.integral_div,
          MeasureTheory.integral_add (f := fun ω => |φ (t + y) ω - ∫ ω', φ (t + y) ω' ∂P| +
            |φ (t - y) ω - ∫ ω', φ (t - y) ω' ∂P|) ((hi _).add (hi _)) (hi _),
          MeasureTheory.integral_add (hi _) (hi _)]
        simp
    _ ≤ m (t + y) - m (t - y) + (v + v + v) / y := by
        gcongr <;> exact hv _ (by simp)
    _ = _ := by ring

omit [IsProbabilityMeasure P] in
/-- The average `𝔼⟨b⟩ₜ` is nondecreasing in the coefficient `t` of `b`. -/
theorem monotone_integral_integral_count_tilted_add_mul
    (hX : ∀ a, AEMeasurable (fun ω => X ω a) P) (hb : ∀ a, Integrable (fun ω => b ω a) P)
    (hZ : Integrable (fun ω => Real.log (∑ a, Real.exp (X ω a))) P) :
    Monotone fun t => ∫ ω, ∫ a, b ω a ∂(Measure.count.tilted fun c => X ω c + t * b ω c) ∂P := by
  have hd := hasDerivAt_integral_log_sum_exp_add_mul_random hX hb hZ
  have := (convexOn_integral_log_sum_exp_add_mul hX hb hZ).monotoneOn_deriv
    fun x _ => (hd x).2.differentiableAt
  intro s t hst
  simpa only [(hd _).2.deriv] using this (mem_univ s) (mem_univ t) hst

omit [IsProbabilityMeasure P] in
/-- If `|m| ≤ M` on `[t₁ - y, t₂ + y]`, then `∫ (m (t + y) - m (t - y)) dt ≤ 4 y M` over
`[t₁, t₂]`. -/
theorem intervalIntegral_sub_comp_add_sub_le (hX : ∀ a, AEMeasurable (fun ω => X ω a) P)
    (hb : ∀ a, Integrable (fun ω => b ω a) P)
    (hZ : Integrable (fun ω => Real.log (∑ a, Real.exp (X ω a))) P) {m : ℝ → ℝ}
    (hm : ∀ t, m t = ∫ ω, ∫ a, b ω a ∂(Measure.count.tilted fun c => X ω c + t * b ω c) ∂P)
    {t₁ t₂ y M : ℝ} (ht : t₁ ≤ t₂) (hy : 0 ≤ y) (hM : ∀ t ∈ Icc (t₁ - y) (t₂ + y), |m t| ≤ M) :
    ∫ t in t₁..t₂, (m (t + y) - m (t - y)) ≤ 4 * y * M := by
  have hmono : Monotone m := by
    simpa only [← hm] using monotone_integral_integral_count_tilted_add_mul hX hb hZ
  have hi : ∀ s t, IntervalIntegrable m volume s t := fun s t => hmono.intervalIntegrable
  have hb : ∀ s ∈ Icc (t₁ - y) (t₂ + y), ∀ t ∈ Icc (t₁ - y) (t₂ + y), s ≤ t →
      |∫ x in s..t, m x| ≤ M * (t - s) := fun s hs t ht' hst => by
    have := norm_integral_le_of_norm_le_const (a := s) (b := t) (f := m) (C := M) fun x hx => by
      rw [uIoc_of_le hst] at hx
      exact hM x ⟨hs.1.trans hx.1.le, hx.2.trans ht'.2⟩
    rwa [abs_of_nonneg (sub_nonneg.2 hst)] at this
  have e1 : ∫ t in t₁..t₂, m (t + y) = ∫ x in (t₁ + y)..(t₂ + y), m x :=
    integral_comp_add_right m y
  have e2 : ∫ t in t₁..t₂, m (t - y) = ∫ x in (t₁ - y)..(t₂ - y), m x :=
    integral_comp_sub_right m y
  have m1 : Monotone fun t => m (t + y) := fun a b h => hmono (by linarith)
  have m2 : Monotone fun t => m (t - y) := fun a b h => hmono (by linarith)
  rw [intervalIntegral.integral_sub m1.intervalIntegrable m2.intervalIntegrable, e1, e2]
  have h1 := integral_add_adjacent_intervals (hi (t₁ - y) (t₁ + y)) (hi (t₁ + y) (t₂ + y))
  have h2 := integral_add_adjacent_intervals (hi (t₁ - y) (t₂ - y)) (hi (t₂ - y) (t₂ + y))
  have h3 := (abs_le.1 (hb (t₁ - y) ⟨le_rfl, by linarith⟩ (t₁ + y) ⟨by linarith, by linarith⟩
    (by linarith))).1
  have h4 := (abs_le.1 (hb (t₂ - y) ⟨by linarith, by linarith⟩ (t₂ + y) ⟨by linarith, le_rfl⟩
    (by linarith))).2
  linarith

/-- **An observable is concentrated under a random Gibbs measure, on average over its coefficient**
(the argument of Panchenko, Theorem 3.3).  Let `φ t = log ∑ₐ exp (X a + t b a)` and `m t = 𝔼⟨b⟩ₜ`.
If `𝔼|φ t - 𝔼 φ t| ≤ v` and `|m t| ≤ M` for `t ∈ [t₁ - y, t₂ + y]`, then
`∫ 𝔼⟨|b - m t|⟩ₜ dt ≤ √((t₂ - t₁) (m t₂ - m t₁)) + 4 y M + 3 (t₂ - t₁) v / y` over `[t₁, t₂]`. -/
theorem intervalIntegral_integral_abs_sub_count_tilted_le
    (hX : ∀ a, AEMeasurable (fun ω => X ω a) P) (hb : ∀ a, Integrable (fun ω => b ω a) P)
    (hZ : Integrable (fun ω => Real.log (∑ a, Real.exp (X ω a))) P) {φ : ℝ → Ω → ℝ}
    (hφ : ∀ t ω, φ t ω = Real.log (∑ a, Real.exp (X ω a + t * b ω a))) {m : ℝ → ℝ}
    (hm : ∀ t, m t = ∫ ω, ∫ a, b ω a ∂(Measure.count.tilted fun c => X ω c + t * b ω c) ∂P)
    {t₁ t₂ y v M : ℝ} (ht : t₁ ≤ t₂) (hy : 0 < y)
    (hv : ∀ t ∈ Icc (t₁ - y) (t₂ + y), ∫ ω, |φ t ω - ∫ ω', φ t ω' ∂P| ∂P ≤ v)
    (hM : ∀ t ∈ Icc (t₁ - y) (t₂ + y), |m t| ≤ M) :
    IntervalIntegrable (fun t => ∫ ω, ∫ a, |b ω a - m t|
      ∂(Measure.count.tilted fun c => X ω c + t * b ω c) ∂P) volume t₁ t₂ ∧
    ∫ t in t₁..t₂, ∫ ω, ∫ a, |b ω a - m t|
        ∂(Measure.count.tilted fun c => X ω c + t * b ω c) ∂P ≤
      √((t₂ - t₁) * (m t₂ - m t₁)) + (4 * y * M + (t₂ - t₁) * (3 * v / y)) := by
  have hmM := intervalIntegral_sub_comp_add_sub_le hX hb hZ hm ht hy.le hM
  have hmono : Monotone m := by
    simpa only [← hm] using monotone_integral_integral_count_tilted_add_mul hX hb hZ
  have hbm := fun a => (hb a).aemeasurable
  set L : ℝ × Ω → ℝ := fun p =>
    ∫ a, b p.2 a ∂(Measure.count.tilted fun c => X p.2 c + p.1 * b p.2 c) with hL
  set B : Ω → ℝ := fun ω => ∑ a, |b ω a| with hBdef
  have hB : Integrable B P := integrable_finsetSum _ fun a _ => (hb a).abs
  have hle : ∀ ω a, |b ω a| ≤ B ω := fun ω a =>
    single_le_sum (f := fun a => |b ω a|) (fun _ _ => abs_nonneg _) (mem_univ a)
  have hprob : ∀ t ω, IsProbabilityMeasure
      (Measure.count.tilted fun c => X ω c + t * b ω c) := fun t ω =>
    isProbabilityMeasure_tilted .of_finite
  have hLB : ∀ t ω, |L (t, ω)| ≤ B ω := fun t ω => by
    simpa using norm_integral_le_of_norm_le_const (f := b ω) (C := B ω)
      (μ := Measure.count.tilted fun c => X ω c + t * b ω c) (ae_of_all _ fun a => hle ω a)
  set ν : Measure ℝ := volume.restrict (Ioc t₁ t₂)
  have hLm : AEMeasurable L (ν.prod P) :=
    aemeasurable_integral_count_tilted_add_mul hX hbm fun a => (hbm a).comp_snd
  have hmm : AEMeasurable (fun p : ℝ × Ω => m p.1) (ν.prod P) :=
    (hmono.measurable.comp measurable_fst).aemeasurable
  have hmB : ∀ t ∈ Ioc t₁ t₂, |m t| ≤ M := fun t ht =>
    hM t ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hIoc : ∀ᵐ p ∂ν.prod P, p.1 ∈ Ioc t₁ t₂ :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
  have hdom : Integrable (fun p : ℝ × Ω => 2 * B p.2 + |M|) (ν.prod P) :=
    ((hB.comp_snd ν).const_mul 2).add (integrable_const _)
  -- the three functions of the parameter and the disorder are integrable
  have hG : ∀ {u : ℝ × Ω → ℝ}, AEMeasurable u (ν.prod P) →
      (∀ᵐ p ∂ν.prod P, |u p| ≤ B p.2 + |M|) → Integrable (fun p : ℝ × Ω => ∫ a, |b p.2 a - u p|
        ∂(Measure.count.tilted fun c => X p.2 c + p.1 * b p.2 c)) (ν.prod P) :=
    fun {u} hu hub => by
      refine hdom.mono' (aemeasurable_integral_count_tilted_add_mul hX hbm fun a =>
        ((hbm a).comp_snd.sub hu).norm).aestronglyMeasurable (hub.mono fun p hp => ?_)
      have := norm_integral_le_of_norm_le_const
        (μ := Measure.count.tilted fun c => X p.2 c + p.1 * b p.2 c)
        (f := fun a => |b p.2 a - u p|) (C := 2 * B p.2 + |M|) (ae_of_all _ fun a => by
          rw [Real.norm_eq_abs, abs_abs]
          linarith [abs_sub (b p.2 a) (u p), hle p.2 a])
      simpa using this
  have h0 := hG hmm (hIoc.mono fun p hp => (hmB _ hp).trans ((le_abs_self M).trans
    (le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => abs_nonneg _))))
  have h1 := hG hLm (ae_of_all _ fun p => (hLB p.1 p.2).trans
    (le_add_of_nonneg_right (abs_nonneg _)))
  have h2 : Integrable (fun p : ℝ × Ω => |L p - m p.1|) (ν.prod P) :=
    hdom.mono' (hLm.sub hmm).norm.aestronglyMeasurable (hIoc.mono fun p hp => by
      rw [Real.norm_eq_abs, abs_abs]
      have := hLB p.1 p.2
      linarith [abs_sub (L p) (m p.1), hmB _ hp, le_abs_self M, abs_nonneg (L p)])
  -- first term: the fluctuations in the Gibbs measure
  have hfirst : ∫ t in t₁..t₂, ∫ ω, ∫ a, |b ω a - L (t, ω)|
      ∂(Measure.count.tilted fun c => X ω c + t * b ω c) ∂P ≤ √((t₂ - t₁) * (m t₂ - m t₁)) := by
    have hLi : ∀ t, Integrable (fun ω => L (t, ω)) P := fun t => by
      refine hB.mono' ?_ (ae_of_all _ fun ω => hLB t ω)
      simp_rw [hL, integral_count_tilted]
      exact (Finset.aemeasurable_fun_sum _ fun a _ => (aemeasurable_gibbsWeight (fun c =>
        (hX c).add ((hbm c).const_mul t)) a).mul (hbm a)).aestronglyMeasurable
    have hsq := (((hLi t₂).sub (hLi t₁)).const_mul (t₂ - t₁))
    have hpos : ∀ ω, 0 ≤ (t₂ - t₁) * (L (t₂, ω) - L (t₁, ω)) := fun ω => by
      refine mul_nonneg (sub_nonneg.2 ht) (sub_nonneg.2 ?_)
      have := monotone_integral_integral_count_tilted_add_mul (P := Measure.dirac ())
        (X := fun _ => X ω) (b := fun _ => b ω) (fun _ => aemeasurable_const)
        (fun _ => integrable_const _) (integrable_const _) ht
      simpa only [integral_dirac] using this
    simp only [integral_of_le ht]
    rw [integral_integral_swap h1]
    calc _ ≤ ∫ ω, √((t₂ - t₁) * (L (t₂, ω) - L (t₁, ω))) ∂P := by
          refine integral_mono h1.integral_prod_right
            ((memLp_two_sqrt_of_integrable hsq (ae_of_all _ hpos)).integrable one_le_two)
            fun ω => ?_
          have := intervalIntegral_integral_abs_sub_integral_count_tilted_le (X ω) (b ω) ht
          simpa only [integral_of_le ht] using this
      _ ≤ √(∫ ω, (t₂ - t₁) * (L (t₂, ω) - L (t₁, ω)) ∂P) :=
          integral_sqrt_le_sqrt_integral_of_integrable hsq (ae_of_all _ hpos)
      _ = _ := by
          rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_sub (hLi _) (hLi _),
            hm, hm]
  -- second term: the fluctuations of the Gibbs average
  have hsecond : ∫ t in t₁..t₂, ∫ ω, |L (t, ω) - m t| ∂P ≤
      4 * y * M + (t₂ - t₁) * (3 * v / y) := by
    have m1 : Monotone fun t => m (t + y) := fun a b h => hmono (by linarith)
    have m2 : Monotone fun t => m (t - y) := fun a b h => hmono (by linarith)
    have hmi := m1.intervalIntegrable (μ := volume) (a := t₁) (b := t₂) |>.sub
      (m2.intervalIntegrable (μ := volume) (a := t₁) (b := t₂))
    calc _ ≤ ∫ t in t₁..t₂, (m (t + y) - m (t - y) + 3 * v / y) := by
          refine integral_mono_on ht ?_ (hmi.add intervalIntegrable_const) fun t ht' => ?_
          · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht]
            exact h2.integral_prod_left
          · refine integral_abs_integral_count_tilted_sub_le hX hb hZ hφ hm hy fun s hs => hv s ?_
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hs
            obtain rfl | rfl | rfl := hs <;> constructor <;> linarith [ht'.1, ht'.2]
      _ = (∫ t in t₁..t₂, (m (t + y) - m (t - y))) + (t₂ - t₁) * (3 * v / y) := by
          rw [intervalIntegral.integral_add hmi intervalIntegrable_const,
            intervalIntegral.integral_const, smul_eq_mul]
      _ ≤ _ := by gcongr
  refine ⟨?_, ?_⟩
  · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht]
    exact h0.integral_prod_left
  refine le_trans ?_ (add_le_add hfirst hsecond)
  simp only [integral_of_le ht]
  rw [← MeasureTheory.integral_add h1.integral_prod_left h2.integral_prod_left]
  refine integral_mono_ae h0.integral_prod_left (h1.integral_prod_left.add h2.integral_prod_left) ?_
  filter_upwards [h0.prod_right_ae, h1.prod_right_ae, h2.prod_right_ae] with t ht0 ht1 ht2
  rw [← MeasureTheory.integral_add ht1 ht2]
  refine integral_mono ht0 (ht1.add ht2) fun ω => ?_
  calc _ ≤ ∫ a, (|b ω a - L (t, ω)| + |L (t, ω) - m t|)
        ∂(Measure.count.tilted fun c => X ω c + t * b ω c) :=
        integral_mono .of_finite .of_finite fun a => abs_sub_le _ _ _
    _ = _ := by
        rw [MeasureTheory.integral_add .of_finite .of_finite]
        simp

end ProbabilityTheory
