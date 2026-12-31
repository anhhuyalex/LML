/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.LogSumExpTilt
import LeanMachineLearning.ForMathlib.Analysis.Convex.TangentGap
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Replica.FiniteReplicaTilted
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Parametric.IntervalIntegralBound
import LeanMachineLearning.ForMathlib.Probability.Moments.LogMeanExp.CGFConvex
import LeanMachineLearning.ForMathlib.Probability.Moments.Tilted.Basic
import LeanMachineLearning.ForMathlib.Probability.Gibbs.FiniteGibbsMeasure
import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaAverageContinuity
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.FiniteTilted
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Tilted
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.LogSumExp
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.LogSumExpMax
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.TiltedAverageContinuity

/-!
# Concentration of an observable under a random Gibbs measure

Let `X` and `b` be random functions on a finite set. Let `⟨·⟩ₜ` be the average with respect to the
Gibbs measure with the weights `exp (X a + t b a)`, let `φ t = log ∑ₐ exp (X a + t b a)`, let
`F t = 𝔼 φ t`, and let `m = 𝔼⟨b⟩ₜ`, which is the derivative of `F` at `t`. If the free energy `φ` is
concentrated at the three points `t - y`, `t`, `t + y`, on the scale `v`, then
`y 𝔼⟨|b - m|⟩ₜ ≤ log 2 + (F (t + y) + F (t - y) - 2 F t) + 3 v`.

The proof is one application of Jensen's inequality, for a fixed sample. The logarithms of the
exponential moments `⟨exp (± y (b - m))⟩ₜ` are the increments `φ (t ± y) - φ t ∓ y m`. They are
close to the increments of `F`, and `F t ± y m ≤ F (t ± y)` because `F` is convex.

There are two ways to use the bound. The second difference of `F` is small compared with `y` on
average over `t` (Panchenko, Theorem 3.3). It is also small compared with `y` at a fixed point `t`,
if `F` is close to a function that is differentiable at `t` (Panchenko, Theorem 3.8). The book
treats the fluctuations of `b` under the Gibbs measure and the fluctuations of `⟨b⟩ₜ` in the
randomness separately. Nothing about the law of `X` and `b` is needed.

## Main declarations

* `ProbabilityTheory.hasDerivAt_integral_log_sum_exp_add_mul_random`,
  `ProbabilityTheory.convexOn_integral_log_sum_exp_add_mul`: `F` is convex, with derivative `m`.
* `ProbabilityTheory.abs_integral_log_sum_exp_add_mul_sub_le`: `F` is Lipschitz with the constant
  `sup |b|`.
* `ProbabilityTheory.mul_integral_integral_abs_sub_count_tilted_le`: the bound above.
* `ProbabilityTheory.intervalIntegral_integral_abs_sub_count_tilted_le`: the bound on average over
  `t` in an interval.

## References

* [D. Panchenko, *The Sherrington-Kirkpatrick Model*, Springer, 2013], Sections 3.2 and 3.7.
-/

@[expose] public section

open MeasureTheory Finset Set Filter Topology

namespace ProbabilityTheory

variable {α Ω : Type*} [Fintype α] [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α]
  [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X b : Ω → α → ℝ}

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
  have hi := integrable_log_sum_exp_add_of_integrable hX hZ fun a => (hb a).const_mul t
  exact ⟨hi, MeasureTheory.hasDerivAt_integral_log_sum_exp_path (S := Set.univ)
    (f := fun t ω a => X ω a + t * b ω a) (f' := fun _ ω a => b ω a) Filter.univ_mem hm hi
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

/-- The mean free energy `𝔼 log ∑ₐ exp (X a + t b a)` is a Lipschitz function of `t` with the
constant `C` if `|b| ≤ C`. -/
theorem abs_integral_log_sum_exp_add_mul_sub_le (hX : ∀ a, AEMeasurable (fun ω => X ω a) P)
    (hb : ∀ a, AEMeasurable (fun ω => b ω a) P)
    (hZ : Integrable (fun ω => Real.log (∑ a, Real.exp (X ω a))) P) {C : ℝ}
    (hC : ∀ ω a, |b ω a| ≤ C) (x y : ℝ) :
    |∫ ω, Real.log (∑ a, Real.exp (X ω a + x * b ω a)) ∂P -
      ∫ ω, Real.log (∑ a, Real.exp (X ω a + y * b ω a)) ∂P| ≤ C * |x - y| := by
  have hbi (a : α) : Integrable (fun ω => b ω a) P :=
    .of_bound (hb a).aestronglyMeasurable C (ae_of_all _ fun ω => hC ω a)
  have hi (x : ℝ) := (hasDerivAt_integral_log_sum_exp_add_mul_random hX hbi hZ x).1
  rw [← integral_sub (hi x) (hi y)]
  have h (ω : Ω) : ‖Real.log (∑ a, Real.exp (X ω a + x * b ω a)) -
      Real.log (∑ a, Real.exp (X ω a + y * b ω a))‖ ≤ C * |x - y| := by
    have h := abs_log_sum_exp_sub_le_of_forall (X ω) (fun a => x * b ω a) (fun a => y * b ω a)
      (M := C * |x - y|) fun a => by
        rw [← sub_mul, abs_mul, mul_comm]
        exact mul_le_mul_of_nonneg_right (hC ω a) (abs_nonneg _)
    simpa [add_comm] using h
  simpa using norm_integral_le_of_norm_le_const (μ := P) (ae_of_all _ h)

/-- **An observable is concentrated under a random Gibbs measure** (the argument of Panchenko,
Theorems 3.3 and 3.8).  Let `φ t = log ∑ₐ exp (X a + t b a)`, and let `𝔼 φ` have the derivative `m`
at `t`. If `𝔼|φ s - 𝔼 φ s| ≤ v` at the three points `s = t - y, t, t + y`, then
`y 𝔼⟨|b - m|⟩ₜ ≤ log 2 + (𝔼 φ (t + y) + 𝔼 φ (t - y) - 2 𝔼 φ t) + 3 v`. -/
theorem mul_integral_integral_abs_sub_count_tilted_le
    (hX : ∀ a, AEMeasurable (fun ω => X ω a) P) (hb : ∀ a, Integrable (fun ω => b ω a) P)
    (hZ : Integrable (fun ω => Real.log (∑ a, Real.exp (X ω a))) P) {φ : ℝ → Ω → ℝ}
    (hφ : ∀ t ω, φ t ω = Real.log (∑ a, Real.exp (X ω a + t * b ω a))) {m t y v : ℝ}
    (hm : m = ∫ ω, ∫ a, b ω a ∂(Measure.count.tilted fun c => X ω c + t * b ω c) ∂P) (hy : 0 < y)
    (hv : ∀ s ∈ ({t - y, t, t + y} : Set ℝ), ∫ ω, |φ s ω - ∫ ω', φ s ω' ∂P| ∂P ≤ v) :
    y * ∫ ω, ∫ a, |b ω a - m| ∂(Measure.count.tilted fun c => X ω c + t * b ω c) ∂P ≤
      Real.log 2 + (∫ ω, φ (t + y) ω ∂P + ∫ ω, φ (t - y) ω ∂P - 2 * ∫ ω, φ t ω ∂P) + 3 * v := by
  -- the cumulant generating functions are increments of the free energy
  have hcgf : ∀ ω z, cgf (fun a => b ω a - m) (Measure.count.tilted fun c => X ω c + t * b ω c) z =
      φ (t + z) ω - φ t ω - z * m := fun ω z => by
    have h := cgf_add_const (μ := Measure.count.tilted fun c => X ω c + t * b ω c) (X := b ω)
      (t := z) .of_finite (-m)
    simp only [← sub_eq_add_neg, mul_neg] at h
    rw [h, cgf_tilted .of_finite _ _ .of_finite, hφ, hφ]
    simp only [integral_count, add_assoc, add_mul]
  obtain ⟨F, hF⟩ : ∃ F : ℝ → ℝ, ∀ s, F s = ∫ ω, φ s ω ∂P := ⟨_, fun _ => rfl⟩
  have hd := hasDerivAt_integral_log_sum_exp_add_mul_random hX hb hZ
  have hconv := convexOn_integral_log_sum_exp_add_mul hX hb hZ
  simp only [← hφ, ← hF] at hd hconv
  have hFt : HasDerivAt F m t := hm ▸ (hd t).2
  have htan (s : ℝ) := hconv.add_mul_sub_le_of_hasDerivWithinAt (mem_univ t) (mem_univ s)
    hFt.hasDerivWithinAt
  have hp : 0 ≤ F (t + y) - F t - y * m := by linarith [htan (t + y)]
  have hn : 0 ≤ F (t - y) - F t + y * m := by linarith [htan (t - y)]
  simp only [← hF] at hv ⊢
  have hi : ∀ s, Integrable (fun ω => |φ s ω - F s|) P := fun s =>
    ((hd s).1.sub (integrable_const _)).abs
  have hpt : ∀ ω, y * ∫ a, |b ω a - m| ∂(Measure.count.tilted fun c => X ω c + t * b ω c) ≤
      Real.log 2 + (F (t + y) + F (t - y) - 2 * F t) +
        (|φ (t - y) ω - F (t - y)| + |φ t ω - F t| + |φ (t + y) ω - F (t + y)|) := fun ω => by
    have h := mul_integral_abs_le_log_two_add_max_cgf (X := fun a => b ω a - m)
      (μ := Measure.count.tilted fun c => X ω c + t * b ω c) hy.le .of_finite .of_finite
    rw [hcgf, hcgf, ← sub_eq_add_neg t] at h
    refine h.trans ?_
    rw [add_assoc]
    refine add_le_add_right (max_le ?_ ?_) _
    · linarith [le_abs_self (φ (t + y) ω - F (t + y)), neg_abs_le (φ t ω - F t),
        abs_nonneg (φ (t - y) ω - F (t - y))]
    · linarith [le_abs_self (φ (t - y) ω - F (t - y)), neg_abs_le (φ t ω - F t),
        abs_nonneg (φ (t + y) ω - F (t + y))]
  have hsum := ((hi (t - y)).add (hi t)).add (hi (t + y))
  rw [← integral_const_mul]
  refine (integral_mono_of_nonneg (ae_of_all _ fun ω => mul_nonneg hy.le (integral_nonneg fun _ =>
    abs_nonneg _)) ((integrable_const _).add hsum) (ae_of_all _ hpt)).trans ?_
  rw [integral_add' (integrable_const _) hsum, integral_add' ((hi (t - y)).add (hi t)) (hi (t + y)),
    integral_add' (hi (t - y)) (hi t)]
  simp only [integral_const, probReal_univ, one_smul]
  linarith [hv (t - y) (by simp), hv t (by simp), hv (t + y) (by simp)]

omit [IsProbabilityMeasure P] in
/-- The annealed Gibbs average `𝔼⟨f t⟩ₜ` is continuous in the coefficient `t`, if `f t` is
continuous in `t` and is locally dominated by an integrable function of the randomness. -/
theorem continuous_integral_integral_count_tilted_add_mul {α : Type*} [Finite α]
    [MeasurableSpace α] [MeasurableSingletonClass α] {X b : Ω → α → ℝ}
    (hX : ∀ a, AEMeasurable (fun ω => X ω a) P) (hb : ∀ a, AEMeasurable (fun ω => b ω a) P)
    {f : ℝ → Ω → α → ℝ} (hf : ∀ ω a, Continuous fun t => f t ω a)
    (hfm : ∀ t a, AEMeasurable (fun ω => f t ω a) P)
    (hB : ∀ t₀, ∃ B : Ω → ℝ, Integrable B P ∧ ∀ᶠ t in 𝓝 t₀, ∀ ω a, |f t ω a| ≤ B ω) :
    Continuous fun t =>
      ∫ ω, ∫ a, f t ω a ∂(Measure.count.tilted fun c => X ω c + t * b ω c) ∂P := by
  have := Fintype.ofFinite α
  refine continuous_iff_continuousAt.2 fun t₀ => ?_
  obtain ⟨B, hBi, hB⟩ := hB t₀
  refine tendsto_integral_integral_tilted_of_dominated (.of_forall fun t => ?_) hBi
    (hB.mono fun t ht => ae_of_all _ fun ω => ae_of_all _ (ht ω)) (ae_of_all _ fun ω => ?_)
  · simp_rw [integral_count_tilted_smul, smul_eq_mul]
    exact (Finset.aemeasurable_fun_sum _ fun a _ => (aemeasurable_gibbsWeight (fun c =>
      (hX c).add ((hb c).const_mul t)) a).mul (hfm t a)).aestronglyMeasurable
  · exact (continuous_integral_count_tilted (fun a => by fun_prop) (hf ω)).continuousAt

/-- **An observable is concentrated under a random Gibbs measure, on average over its coefficient**
(the argument of Panchenko, Theorem 3.3).  Let `φ t = log ∑ₐ exp (X a + t b a)` and `m t = 𝔼⟨b⟩ₜ`.
If `𝔼|φ t - 𝔼 φ t| ≤ v` and `|m t| ≤ M` for `t ∈ [t₁ - y, t₂ + y]`, then
`∫ 𝔼⟨|b - m t|⟩ₜ dt ≤ (t₂ - t₁) (log 2 + 3 v) / y + 2 y M` over `[t₁, t₂]`. The integrand is a
continuous function of `t`. -/
theorem intervalIntegral_integral_abs_sub_count_tilted_le
    (hX : ∀ a, AEMeasurable (fun ω => X ω a) P) (hb : ∀ a, Integrable (fun ω => b ω a) P)
    (hZ : Integrable (fun ω => Real.log (∑ a, Real.exp (X ω a))) P) {φ : ℝ → Ω → ℝ}
    (hφ : ∀ t ω, φ t ω = Real.log (∑ a, Real.exp (X ω a + t * b ω a))) {m : ℝ → ℝ}
    (hm : ∀ t, m t = ∫ ω, ∫ a, b ω a ∂(Measure.count.tilted fun c => X ω c + t * b ω c) ∂P)
    {t₁ t₂ y v M : ℝ} (ht : t₁ ≤ t₂) (hy : 0 < y)
    (hv : ∀ t ∈ Icc (t₁ - y) (t₂ + y), ∫ ω, |φ t ω - ∫ ω', φ t ω' ∂P| ∂P ≤ v)
    (hM : ∀ t ∈ Icc (t₁ - y) (t₂ + y), |m t| ≤ M) :
    (Continuous fun t => ∫ ω, ∫ a, |b ω a - m t|
      ∂(Measure.count.tilted fun c => X ω c + t * b ω c) ∂P) ∧
    ∫ t in t₁..t₂, ∫ ω, ∫ a, |b ω a - m t|
        ∂(Measure.count.tilted fun c => X ω c + t * b ω c) ∂P ≤
      (t₂ - t₁) * ((Real.log 2 + 3 * v) / y) + 2 * y * M := by
  have hbm := fun a => (hb a).aemeasurable
  have hB : Integrable (fun ω => ∑ a, |b ω a|) P := integrable_finsetSum _ fun a _ => (hb a).abs
  have hle : ∀ ω a, |b ω a| ≤ ∑ a, |b ω a| := fun ω a =>
    single_le_sum (f := fun a => |b ω a|) (fun _ _ => abs_nonneg _) (mem_univ a)
  have hmc : Continuous m := by
    rw [funext hm]
    exact continuous_integral_integral_count_tilted_add_mul hX hbm (fun _ _ => continuous_const)
      (fun _ => hbm) fun _ => ⟨_, hB, .of_forall fun _ => hle⟩
  have hcont : Continuous fun t => ∫ ω, ∫ a, |b ω a - m t|
      ∂(Measure.count.tilted fun c => X ω c + t * b ω c) ∂P :=
    continuous_integral_integral_count_tilted_add_mul hX hbm
      (fun _ _ => (continuous_const.sub hmc).abs) (fun t a => ((hbm a).sub_const _).norm) fun t₀ =>
        ⟨_, hB.add (integrable_const (|m t₀| + 1)), by
          filter_upwards [(hmc.abs.tendsto t₀).eventually_le_const (lt_add_one _)] with t ht ω a
          rw [abs_abs]
          exact (abs_sub _ _).trans (add_le_add (hle ω a) ht)⟩
  refine ⟨hcont, ?_⟩
  obtain ⟨F, hF⟩ : ∃ F : ℝ → ℝ, ∀ s, F s = ∫ ω, φ s ω ∂P := ⟨_, fun _ => rfl⟩
  have hd : ∀ t, HasDerivAt F (m t) t := fun t => by
    have := (hasDerivAt_integral_log_sum_exp_add_mul_random hX hb hZ t).2
    simpa only [← hφ, ← hF, ← hm] using this
  have hFc : Continuous F := continuous_iff_continuousAt.2 fun t => (hd t).continuousAt
  have hsecond : ∫ t in t₁..t₂, (F (t + y) + F (t - y) - 2 * F t) ≤ 2 * y ^ 2 * M := by
    lift M to NNReal using (abs_nonneg _).trans (hM t₁ ⟨by linarith, by linarith⟩)
    exact intervalIntegral_add_sub_two_mul_le_of_lipschitzOnWith ht hy.le
      ((convex_Icc _ _).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
        (fun s _ => (hd s).hasDerivWithinAt) hM)
  refine le_of_mul_le_mul_left ?_ hy
  calc y * ∫ t in t₁..t₂, ∫ ω, ∫ a, |b ω a - m t|
        ∂(Measure.count.tilted fun c => X ω c + t * b ω c) ∂P
      ≤ ∫ t in t₁..t₂, (Real.log 2 + 3 * v + (F (t + y) + F (t - y) - 2 * F t)) := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_mono_on ht ((hcont.const_mul y).intervalIntegrable _ _)
          ((by fun_prop : Continuous fun t => Real.log 2 + 3 * v +
            (F (t + y) + F (t - y) - 2 * F t)).intervalIntegrable _ _) fun t ht' => ?_
        have := mul_integral_integral_abs_sub_count_tilted_le hX hb hZ hφ (hm t) hy (v := v)
          fun s hs => hv s (by
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hs
            obtain rfl | rfl | rfl := hs <;> constructor <;> linarith [ht'.1, ht'.2])
        rw [← hF, ← hF, ← hF] at this
        linarith
    _ = (t₂ - t₁) * (Real.log 2 + 3 * v) + ∫ t in t₁..t₂, (F (t + y) + F (t - y) - 2 * F t) := by
        rw [intervalIntegral.integral_add intervalIntegrable_const
          ((by fun_prop : Continuous fun t => F (t + y) + F (t - y) - 2 * F t).intervalIntegrable
            _ _), intervalIntegral.integral_const, smul_eq_mul]
    _ ≤ (t₂ - t₁) * (Real.log 2 + 3 * v) + 2 * y ^ 2 * M := by gcongr
    _ = _ := by field_simp

end ProbabilityTheory
