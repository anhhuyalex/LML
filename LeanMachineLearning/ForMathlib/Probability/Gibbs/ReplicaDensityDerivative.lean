/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Analysis.Calculus.FactorialDerivBound
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Parametric.DerivUnderIntegralBound
import LeanMachineLearning.ForMathlib.Probability.Gibbs.LogPartitionRemovedTerm
import LeanMachineLearning.ForMathlib.Probability.Moments.Tilted.FluctuationDissipation
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.BoundedTilted
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Probability.Moments.Basic
import Mathlib.Probability.Kernel.MeasurableIntegral

/-!
# Replica averages as functions of the strength of a change of density

Let `η w` be a random probability measure on `X`, let `F w x` be a bounded energy, and let
`Z w t = ∫ exp (t F w x) η w (dx)`, so that `log (Z w t)` is the cumulant generating function
`cgf (F w) (η w) t`.  This file studies averages of `Ψ * exp (t S) / Z ^ n`, where `S` is the sum of
the energies of `n` replicas.  They occur in the proof of Panchenko, Theorem 2.18, Eq. (2.127).

## Main declarations

* `ProbabilityTheory.sub_mul_deriv_cgf_eq_integral`: the derivative of the cumulant generating
  function of a bounded function, as an average under the normalized exponential weight.
* `ProbabilityTheory.hasDerivAt_integral_mul_exp_sub_mul_cgf`: the derivative in `t` is an average
  with one more replica.
* `ProbabilityTheory.integral_mul_exp_sub_mul_cgf_eq_integral`: if all successive derivatives vanish
  at `t = 0` then the average at `t = 1` is equal to the average at `t = 0`.

## References

* [D. Panchenko, *The Sherrington-Kirkpatrick Model*, Springer, 2013], Section 2.5.
-/

@[expose] public section

open MeasureTheory Filter Topology Function

namespace ProbabilityTheory

variable {W X : Type*} [MeasurableSpace W] [MeasurableSpace X]

/-- The cumulant generating function of a family of functions is measurable in the parameter. -/
theorem measurable_cgf_kernel {η : Kernel W X} [IsSFiniteKernel η] {F : W → X → ℝ}
    (hF : Measurable (uncurry F)) (t : ℝ) : Measurable fun w => cgf (F w) (η w) t :=
  (StronglyMeasurable.integral_kernel_prod_right' (κ := η)
    (f := fun p => Real.exp (t * F p.1 p.2))
    (Real.measurable_exp.comp (hF.const_mul t)).stronglyMeasurable).measurable.log

/-- The exponential weight of a number `s` of size at most `D`, divided by the `c`-th power of the
partition function, is at most `exp (|t| (D + |c| B))`. -/
theorem exp_mul_sub_mul_cgf_le_of_abs_le {μ : Measure X} [IsProbabilityMeasure μ] {Y : X → ℝ}
    (hY : AEMeasurable Y μ) {B : ℝ} (hB : ∀ x, |Y x| ≤ B) {s D : ℝ} (hs : |s| ≤ D) (c t : ℝ) :
    Real.exp (t * s - c * cgf Y μ t) ≤ Real.exp (|t| * (D + |c| * B)) := by
  refine Real.exp_le_exp.2 ((le_abs_self _).trans ((abs_sub _ _).trans ?_))
  rw [abs_mul, abs_mul, mul_add, mul_left_comm |t|]
  exact add_le_add (mul_le_mul_of_nonneg_left hs (abs_nonneg t))
    (mul_le_mul_of_nonneg_left (abs_cgf_le_mul_of_abs_le hY (ae_of_all _ hB) t) (abs_nonneg c))

/-- The exponential weight of a sum `s` of size at most `m * B`, divided by the `m`-th power of the
partition function, is at most `exp (2 m B |t|)`. -/
theorem exp_mul_sub_mul_cgf_le {μ : Measure X} [IsProbabilityMeasure μ] {Y : X → ℝ}
    (hY : AEMeasurable Y μ) {B : ℝ} (hB : ∀ x, |Y x| ≤ B) {m s : ℝ} (hm : 0 ≤ m)
    (hs : |s| ≤ m * B) (t : ℝ) :
    Real.exp (t * s - m * cgf Y μ t) ≤ Real.exp (2 * (m * B) * |t|) :=
  (exp_mul_sub_mul_cgf_le_of_abs_le hY hB hs m t).trans_eq
    (congrArg Real.exp (by rw [abs_of_nonneg hm]; ring))

/-- The derivative of the cumulant generating function of a bounded function `Y`, combined with a
constant, is an average of `s - c Y` under the normalized exponential weight. -/
theorem sub_mul_deriv_cgf_eq_integral {μ : Measure X} [IsProbabilityMeasure μ] {Y : X → ℝ}
    (hY : AEMeasurable Y μ) {B : ℝ} (hB : ∀ᵐ x ∂μ, |Y x| ≤ B) (s c t : ℝ) :
    s - c * deriv (cgf Y μ) t = ∫ x, Real.exp (t * Y x - cgf Y μ t) * (s - c * Y x) ∂μ := by
  have hset : integrableExpSet Y μ = Set.univ := integrableExpSet_eq_univ_of_ae_abs_le hY hB
  have hexp : Integrable (fun x => Real.exp (t * Y x)) μ :=
    integrable_of_mem_integrableExpSet (by simp [hset])
  have := isProbabilityMeasure_tilted hexp
  have hi : Integrable Y (μ.tilted (t * Y ·)) :=
    .of_bound (hY.aestronglyMeasurable.mono_ac (tilted_absolutelyContinuous _ _)) B
      (hB.filter_mono (tilted_absolutelyContinuous _ _).ae_le)
  have h := integral_tilted_mul_eq_cgf (fun x => s - c * Y x) hexp
  rw [integral_sub (integrable_const _) (hi.const_mul c), integral_const_mul,
    integral_tilted_mul_self (by simp [hset])] at h
  simpa using h

/-- **Derivative of a weighted replica average.**  Let `η w` be a probability measure on `X` and let
`S w` and `F w x` be bounded energies.  The derivative in `t` of the average of
`Ψ * exp (t S) / Z ^ c`, where `Z = ∫ exp (t F w x) η w (dx)`, is the average over one more point
`x` of `Ψ * (S - c F) * exp (t (S + F)) / Z ^ (c + 1)`. -/
theorem hasDerivAt_integral_mul_exp_sub_mul_cgf {M : Measure W} [IsFiniteMeasure M]
    {η : Kernel W X} [IsMarkovKernel η] {F : W → X → ℝ} (hF : Measurable (uncurry F)) {B : ℝ}
    (hB : ∀ w x, |F w x| ≤ B) {S Ψ : W → ℝ} (hS : Measurable S) {D : ℝ} (hD : ∀ w, |S w| ≤ D)
    (hΨ : Measurable Ψ) {C : ℝ} (hC : ∀ w, |Ψ w| ≤ C) (c t : ℝ) :
    HasDerivAt (fun t => ∫ w, Ψ w * Real.exp (t * S w - c * cgf (F w) (η w) t) ∂M)
      (∫ w, ∫ x, Ψ w * (S w - c * F w x) *
        Real.exp (t * (S w + F w x) - (c + 1) * cgf (F w) (η w) t) ∂η w ∂M) t := by
  have hFm : ∀ w, Measurable (F w) := fun w => hF.comp measurable_prodMk_left
  have hset : ∀ w, integrableExpSet (F w) (η w) = Set.univ := fun w =>
    integrableExpSet_eq_univ_of_ae_abs_le (hFm w).aemeasurable (ae_of_all _ (hB w))
  have hd (w : W) (r : ℝ) : HasDerivAt (fun r => Ψ w * Real.exp (r * S w - c * cgf (F w) (η w) r))
      (Ψ w * (Real.exp (r * S w - c * cgf (F w) (η w) r) *
        (S w - c * deriv (cgf (F w) (η w)) r))) r := by
    have hcgf := (analyticAt_cgf (X := F w) (μ := η w) (v := r)
      (by simp [hset])).differentiableAt.hasDerivAt
    simpa using
      (((hasDerivAt_id r).mul_const (S w)).sub (hcgf.const_mul c)).exp.const_mul (Ψ w)
  have hm : ∀ r, Measurable fun w => Ψ w * Real.exp (r * S w - c * cgf (F w) (η w) r) := fun r => by
    have := measurable_cgf_kernel (η := η) hF r
    fun_prop
  have hdb (w : W) (r : ℝ) : |S w - c * deriv (cgf (F w) (η w)) r| ≤ D + |c| * B := by
    refine (abs_sub _ _).trans (add_le_add (hD w) ((abs_mul _ _).trans_le ?_))
    exact mul_le_mul_of_nonneg_left (abs_deriv_cgf_le_of_abs_le (hFm w).aemeasurable
      (ae_of_all _ (hB w)) r) (abs_nonneg _)
  have hE (w : W) (r : ℝ) (hr : |r| ≤ |t| + 1) : Real.exp (r * S w - c * cgf (F w) (η w) r) ≤
      Real.exp ((|t| + 1) * (D + |c| * B)) :=
    (exp_mul_sub_mul_cgf_le_of_abs_le (hFm w).aemeasurable (hB w) (hD w) c r).trans
      (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hr ((abs_nonneg _).trans (hdb w r))))
  have hder := hasDerivAt_integral_of_norm_deriv_le (P := M)
    (Φ := fun w r => Ψ w * Real.exp (r * S w - c * cgf (F w) (η w) r)) (t := t)
    (s := Metric.ball t 1)
    (K := C * (Real.exp ((|t| + 1) * (D + |c| * B)) * (D + |c| * B)))
    (Metric.ball_mem_nhds t one_pos) (fun r => (hm r).aestronglyMeasurable)
    (.of_bound (hm t).aestronglyMeasurable
      (C * Real.exp ((|t| + 1) * (D + |c| * B))) (ae_of_all _ fun w => by
        rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, Real.abs_exp]
        exact mul_le_mul (hC w) (hE w t (by linarith)) (Real.exp_nonneg _)
          ((abs_nonneg _).trans (hC w))))
    (ae_of_all _ fun w r _ => (hd w r).differentiableAt)
    (ae_of_all _ fun w r hr => by
      have hr' : |r| ≤ |t| + 1 := by
        rw [Metric.mem_ball, Real.dist_eq] at hr
        linarith [abs_sub_abs_le_abs_sub r t]
      rw [(hd w r).deriv, norm_mul, norm_mul]
      simp only [Real.norm_eq_abs, Real.abs_exp]
      exact mul_le_mul (hC w) (mul_le_mul (hE w r hr') (hdb w r) (abs_nonneg _)
        (Real.exp_nonneg _)) (by positivity) ((abs_nonneg _).trans (hC w)))
  refine hder.congr_deriv (integral_congr_ae (ae_of_all _ fun w => ?_))
  -- the derivative of the logarithm is an average over one more point
  beta_reduce
  rw [(hd w t).deriv, sub_mul_deriv_cgf_eq_integral (hFm w).aemeasurable (ae_of_all _ (hB w)),
    ← integral_const_mul, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  beta_reduce
  rw [show t * (S w + F w x) - (c + 1) * cgf (F w) (η w) t =
    (t * S w - c * cgf (F w) (η w) t) + (t * F w x - cgf (F w) (η w) t) by ring, Real.exp_add]
  ring

/-- **An average does not change if all its derivatives vanish at `0`.**  The functions `Ψ k` are
the weights of the successive derivatives of the average of `Ψ 0 * exp (t S₀) / Z ^ n`: by `hnext`
the derivative of the average number `k` is the average number `k + 1`.  If the averages of
`Ψ 1, Ψ 2, …` vanish at `t = 0` and these functions grow at most like `(n + k)!`, then the averages
at `t = 1` and at `t = 0` agree. -/
theorem integral_mul_exp_sub_mul_cgf_eq_integral {M : Measure W} [IsProbabilityMeasure M]
    {η : Kernel W X} [IsMarkovKernel η] {F : W → X → ℝ} (hF : Measurable (uncurry F)) {B : ℝ}
    (hB : ∀ w x, |F w x| ≤ B) {n : ℕ} {S Ψ : ℕ → W → ℝ} (hS : ∀ k, Measurable (S k))
    (hSb : ∀ k w, |S k w| ≤ (n + k : ℕ) * B) (hΨ : ∀ k, Measurable (Ψ k)) {C : ℝ}
    (hΨb : ∀ k w, |Ψ k w| ≤ C * (n + k).factorial * (2 * B) ^ k)
    (hnext : ∀ k t, ∫ w, ∫ x, Ψ k w * (S k w - (n + k : ℕ) * F w x) *
        Real.exp (t * (S k w + F w x) - ((n + k : ℕ) + 1) * cgf (F w) (η w) t) ∂η w ∂M =
      ∫ w, Ψ (k + 1) w *
        Real.exp (t * S (k + 1) w - ((n + k : ℕ) + 1) * cgf (F w) (η w) t) ∂M)
    (h0 : ∀ k, ∫ w, Ψ (k + 1) w ∂M = 0) :
    ∫ w, Ψ 0 w * Real.exp (S 0 w - n * cgf (F w) (η w) 1) ∂M = ∫ w, Ψ 0 w ∂M := by
  let a : ℕ → ℝ → ℝ := fun k t => ∫ w, Ψ k w *
    Real.exp (t * S k w - (n + k : ℕ) * cgf (F w) (η w) t) ∂M
  have ha : ∀ k t, HasDerivAt (a k) (a (k + 1) t) t := fun k t => by
    refine (hasDerivAt_integral_mul_exp_sub_mul_cgf (M := M) (η := η) hF hB (hS k) (hSb k) (hΨ k)
      (hΨb k) (n + k : ℕ) t).congr_deriv ((hnext k t).trans ?_)
    simp only [a, ← add_assoc, Nat.cast_add, Nat.cast_one]
  have ha0 : ∀ k, a (k + 1) 0 = 0 := fun k => by simpa [a] using h0 k
  obtain ⟨w₀⟩ := nonempty_of_isProbabilityMeasure M
  obtain ⟨x₀⟩ := nonempty_of_isProbabilityMeasure (η w₀)
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB w₀ x₀)
  have hb : ∀ k, ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖a k t‖ ≤
      C * Real.exp (2 * (n * B)) * (n + k).factorial * (2 * B * Real.exp (2 * B)) ^ k :=
    fun k t ht => by
    have h1 := norm_integral_le_of_norm_le_const (μ := M)
      (f := fun w => Ψ k w * Real.exp (t * S k w - (n + k : ℕ) * cgf (F w) (η w) t))
      (C := C * (n + k).factorial * (2 * B) ^ k * Real.exp (2 * ((n + k : ℕ) * B)))
      (ae_of_all _ fun w => by
        rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, Real.abs_exp]
        refine mul_le_mul (hΨb k w) ((exp_mul_sub_mul_cgf_le
          (hF.comp measurable_prodMk_left).aemeasurable (hB w) (Nat.cast_nonneg _) (hSb k w)
          t).trans (Real.exp_le_exp.2 ?_)) (Real.exp_nonneg _) ((abs_nonneg _).trans (hΨb k w))
        exact mul_le_of_le_one_right (by positivity) (abs_le.2 ⟨by linarith [ht.1], ht.2⟩))
    rw [probReal_univ, mul_one] at h1
    refine h1.trans_eq ?_
    rw [mul_pow _ (Real.exp _), ← Real.exp_natCast_mul, show 2 * (((n + k : ℕ) : ℝ) * B) =
      2 * (n * B) + k * (2 * B) by push_cast; ring, Real.exp_add]
    ring
  have h01 := eq_of_hasDerivAt_succ_of_norm_le_factorial ha ha0 hb (t := 1) (by simp)
  simpa [a] using h01

end ProbabilityTheory
