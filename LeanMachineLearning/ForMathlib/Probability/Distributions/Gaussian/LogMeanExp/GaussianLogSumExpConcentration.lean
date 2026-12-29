/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Analysis.RpowTsum
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.SinCosEndpoint
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.LogIntegral.JensenLog
import LeanMachineLearning.ForMathlib.Probability.Moments.SecondMoment
import LeanMachineLearning.ForMathlib.Probability.Moments.SubGaussian
import LeanMachineLearning.ForMathlib.Probability.Moments.SubGaussian.LogSumExp
import LeanMachineLearning.ForMathlib.Probability.Moments.SubGaussian.Symmetrization
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.IntegrationByParts.GaussianVector
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.LogMeanExp.GaussianLogSumExpVariance
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.LogSumExp
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.LogSumExpDeriv
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Interpolation.LogPartition
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.LogSumExpMax
public import TauCeti.Probability.Distributions.Gaussian.Pi
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.SqrtSub
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Moment.CauchySchwarz
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.FiniteTilted
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Def
public import Mathlib.Probability.Moments.SubGaussian
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Centering
import LeanMachineLearning.ForMathlib.Probability.Gibbs.FiniteGibbsMeasure

/-!
# Gaussian concentration of log-partition functions

For a Gaussian vector `g` indexed by a finite set `α` and a field `h`, the
log-partition function `log ∑ₐ exp (gₐ + hₐ)` concentrates around its mean with the sub-Gaussian
variance proxy `max_a E gₐ²`. The proof interpolates between two independent copies of `g` along
the path `g₁ cos t + g₂ sin t`, uses Gaussian integration by parts to bound the derivative of the
exponential moment, and closes with a Grönwall-type argument. Nothing here depends on a particular
spin-glass model.

## Main declarations

* `ProbabilityTheory.integral_exp_mul_log_sum_exp_sub_le`: the exponential-moment bound.
* `ProbabilityTheory.integral_prod_exp_mul_log_sum_exp_sub_le_of_variance_le`: its form for two
  independent copies on the product space, under a bound on the variances.
* `ProbabilityTheory.hasSubgaussianMGF_log_sum_exp_of_variance_le`,
  `ProbabilityTheory.hasSubgaussianMGF_log_sum_exp` (second moments),
  `ProbabilityTheory.integral_pow_abs_sub_integral_log_sum_exp_le` (all moments),
  `ProbabilityTheory.measureReal_abs_sub_integral_ge_le_of_log_sum_exp`: the concentration bounds.
  The variance bound is `ProbabilityTheory.variance_log_sum_exp_le_of_hasGaussianLaw`.
* `ProbabilityTheory.exists_integral_log_sum_exp_le_fiber_add`: if the configurations are divided
  into finitely many classes, one class carries the whole expected log-partition function up to the
  fluctuations.

## References

* [D. Panchenko, *The Sherrington-Kirkpatrick Model*, Springer, 2013], §1.3.
-/

@[expose] public section

open MeasureTheory Filter Finset
open scoped Topology Real NNReal

namespace ProbabilityTheory

section Path

variable {α : Type*} [Fintype α] [Nonempty α]

/-- Along the path `u_s = cos s u + sin s v + h`, the partition-function ratio
`exp (t (log Z(u_s) - log Z(v)))` has derivative `exp (…) · t ⟨u_s'⟩_s`, with `u_s' = -sin s u +
cos s v` and `⟨·⟩_s` the Gibbs average of `u_s`. -/
theorem hasDerivAt_exp_mul_log_sum_exp_trig (h u v : α → ℝ) (t s : ℝ) :
    HasDerivAt (fun s => Real.exp (t * (Real.log (∑ a, Real.exp (Real.cos s * u a +
        Real.sin s * v a + h a)) - Real.log (∑ a, Real.exp (v a + h a)))))
      (Real.exp (t * (Real.log (∑ a, Real.exp (Real.cos s * u a + Real.sin s * v a + h a)) -
          Real.log (∑ a, Real.exp (v a + h a)))) *
        (t * ∑ a, Real.exp (Real.cos s * u a + Real.sin s * v a + h a) /
          (∑ b, Real.exp (Real.cos s * u b + Real.sin s * v b + h b)) *
          (-Real.sin s * u a + Real.cos s * v a))) s := by
  let _ : MeasurableSpace α := ⊤
  have _ : MeasurableSingletonClass α := ⟨fun _ => MeasurableSpace.measurableSet_top⟩
  have hf := hasDerivAt_log_sum_exp_path (f := fun s a => Real.cos s * u a + Real.sin s * v a + h a)
    (f' := fun a => -Real.sin s * u a + Real.cos s * v a) (t := s) fun a =>
    Real.hasDerivAt_cos_mul_add_sin_mul (u a) (v a) (h a) s
  have := ((hf.sub_const (Real.log (∑ a, Real.exp (v a + h a)))).const_mul t).exp
  simpa only [integral_count_tilted_smul, smul_eq_mul] using this

omit [Nonempty α] in
/-- The ratio `exp (t (log Z(u_s) - log Z(v)))` is at most `exp (2 |t| (‖u‖₁ + ‖v‖₁))`. -/
theorem exp_mul_log_sum_exp_trig_le (h u v : α → ℝ) (t s : ℝ) :
    Real.exp (t * (Real.log (∑ a, Real.exp (Real.cos s * u a + Real.sin s * v a + h a)) -
        Real.log (∑ a, Real.exp (v a + h a)))) ≤
      Real.exp (2 * |t| * (∑ a, |u a| + ∑ a, |v a|)) := by
  refine Real.exp_le_exp.2 ((le_abs_self _).trans ?_)
  rw [abs_mul]
  have h1 := abs_log_sum_exp_sub_le h (fun a => Real.cos s * u a + Real.sin s * v a) v
  have h2 : ∑ a, |Real.cos s * u a + Real.sin s * v a - v a| ≤ 2 * (∑ a, |u a| + ∑ a, |v a|) := by
    calc _ ≤ ∑ a, (|u a| + 2 * |v a|) := Finset.sum_le_sum fun a _ => by
          calc |Real.cos s * u a + Real.sin s * v a - v a|
              ≤ |Real.cos s * u a| + |Real.sin s * v a| + |v a| := by
                refine (abs_sub _ _).trans ?_
                gcongr
                exact abs_add_le _ _
            _ ≤ |u a| + 2 * |v a| := by
                rw [abs_mul, abs_mul]
                nlinarith [Real.abs_cos_le_one s, Real.abs_sin_le_one s, abs_nonneg (u a),
                  abs_nonneg (v a)]
      _ ≤ 2 * (∑ a, |u a| + ∑ a, |v a|) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]
          nlinarith [Finset.sum_nonneg (fun a (_ : a ∈ Finset.univ) => abs_nonneg (u a)),
            Finset.sum_nonneg (fun a (_ : a ∈ Finset.univ) => abs_nonneg (v a))]
  calc |t| * |Real.log (∑ a, Real.exp (Real.cos s * u a + Real.sin s * v a + h a)) -
        Real.log (∑ a, Real.exp (v a + h a))| ≤ |t| * (2 * (∑ a, |u a| + ∑ a, |v a|)) :=
        mul_le_mul_of_nonneg_left (h1.trans h2) (abs_nonneg t)
    _ = 2 * |t| * (∑ a, |u a| + ∑ a, |v a|) := by ring

/-- The derivative of `s ↦ exp (t (log Z(u_s) - log Z(v)))` is bounded by
`|t| exp ((2 |t| + 1) (‖u‖₁ + ‖v‖₁))`. -/
theorem abs_exp_mul_gibbs_average_le (h u v : α → ℝ) (t s : ℝ) :
    |Real.exp (t * (Real.log (∑ a, Real.exp (Real.cos s * u a + Real.sin s * v a + h a)) -
          Real.log (∑ a, Real.exp (v a + h a)))) *
        (t * ∑ a, Real.exp (Real.cos s * u a + Real.sin s * v a + h a) /
          (∑ b, Real.exp (Real.cos s * u b + Real.sin s * v b + h b)) *
          (-Real.sin s * u a + Real.cos s * v a))| ≤
      |t| * Real.exp ((2 * |t| + 1) * (∑ a, |u a| + ∑ a, |v a|)) := by
  set S : ℝ := ∑ a, |u a| + ∑ a, |v a| with hS
  set Z : ℝ := ∑ b, Real.exp (Real.cos s * u b + Real.sin s * v b + h b) with hZ
  have hZpos : 0 < Z := Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty
  have hw : |∑ a, Real.exp (Real.cos s * u a + Real.sin s * v a + h a) / Z *
      (-Real.sin s * u a + Real.cos s * v a)| ≤ S := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ a, |Real.exp (Real.cos s * u a + Real.sin s * v a + h a) / Z *
            (-Real.sin s * u a + Real.cos s * v a)|
        ≤ ∑ a, (|u a| + |v a|) := Finset.sum_le_sum fun a _ => by
          rw [abs_mul, abs_of_pos (div_pos (Real.exp_pos _) hZpos)]
          have h1 : Real.exp (Real.cos s * u a + Real.sin s * v a + h a) / Z ≤ 1 := by
            rw [div_le_one hZpos]
            exact Finset.single_le_sum (f := fun b => Real.exp (Real.cos s * u b +
              Real.sin s * v b + h b)) (fun _ _ => (Real.exp_pos _).le) (Finset.mem_univ a)
          have h2 := TauCeti.abs_neg_sin_mul_add_cos_mul_le s (u a) (v a)
          calc _ ≤ 1 * (|u a| + |v a|) :=
                mul_le_mul h1 h2 (abs_nonneg _) zero_le_one
            _ = _ := one_mul _
      _ = S := by rw [Finset.sum_add_distrib]
  have hΦ := exp_mul_log_sum_exp_trig_le h u v t s
  have hΦ' : Real.exp (t * (Real.log Z - Real.log (∑ a, Real.exp (v a + h a)))) ≤
      Real.exp (2 * |t| * S) := hΦ
  clear_value S Z
  rw [abs_mul, abs_of_pos (Real.exp_pos _), abs_mul]
  calc _ ≤ Real.exp (2 * |t| * S) * (|t| * S) := by
        refine mul_le_mul hΦ' (mul_le_mul_of_nonneg_left hw (abs_nonneg t)) (by positivity)
          (Real.exp_pos _).le
    _ ≤ Real.exp (2 * |t| * S) * (|t| * Real.exp S) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (abs_nonneg t))
          (Real.exp_pos _).le
        linarith [Real.add_one_le_exp S]
    _ = |t| * Real.exp ((2 * |t| + 1) * S) := by
        rw [show (2 * |t| + 1) * S = 2 * |t| * S + S by ring, Real.exp_add]; ring

section Random

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {g₁ g₂ : α → Ω → ℝ}

/-- **Derivative of the exponential moment along the interpolation path.**  For a centered
Gaussian pair `(g₁, g₂)`, `φ(s) = 𝔼 exp (t (log Z(cos s g₁ + sin s g₂) - log Z(g₂)))` is
differentiable, with `φ'(s) = 𝔼 [exp (…) · t ⟨u_s'⟩_s]`, `u_s' = -sin s g₁ + cos s g₂`.  This is
`hasDerivAt_integral_comp_of_exp_growth` for the pointwise derivative
`hasDerivAt_exp_mul_log_sum_exp_trig`, whose exponential growth is
`abs_exp_mul_gibbs_average_le`. -/
theorem hasDerivAt_integral_exp_mul_log_sum_exp_trig
    (hg : HasGaussianLaw (fun ω s => Sum.elim g₁ g₂ s ω) P) (h : α → ℝ) (t s : ℝ) :
    HasDerivAt (fun s => ∫ ω, Real.exp (t * (Real.log (∑ a, Real.exp (Real.cos s * g₁ a ω +
        Real.sin s * g₂ a ω + h a)) - Real.log (∑ a, Real.exp (g₂ a ω + h a)))) ∂P)
      (∫ ω, Real.exp (t * (Real.log (∑ a, Real.exp (Real.cos s * g₁ a ω +
          Real.sin s * g₂ a ω + h a)) - Real.log (∑ a, Real.exp (g₂ a ω + h a)))) *
        (t * ∑ a, Real.exp (Real.cos s * g₁ a ω + Real.sin s * g₂ a ω + h a) /
          (∑ b, Real.exp (Real.cos s * g₁ b ω + Real.sin s * g₂ b ω + h b)) *
          (-Real.sin s * g₁ a ω + Real.cos s * g₂ a ω)) ∂P) s := by
  have hsum : ∀ y : α ⊕ α → ℝ, ∑ l, |y l| = ∑ a, |y (Sum.inl a)| + ∑ a, |y (Sum.inr a)| :=
    fun y => Fintype.sum_sum_type _
  have := hasDerivAt_integral_comp_of_exp_growth (P := P) (X := Sum.elim g₁ g₂) hg
    (G := fun s y => Real.exp (t * (Real.log (∑ a, Real.exp (Real.cos s * y (Sum.inl a) +
        Real.sin s * y (Sum.inr a) + h a)) - Real.log (∑ a, Real.exp (y (Sum.inr a) + h a)))))
    (G' := fun s y => Real.exp (t * (Real.log (∑ a, Real.exp (Real.cos s * y (Sum.inl a) +
          Real.sin s * y (Sum.inr a) + h a)) - Real.log (∑ a, Real.exp (y (Sum.inr a) + h a)))) *
        (t * ∑ a, Real.exp (Real.cos s * y (Sum.inl a) + Real.sin s * y (Sum.inr a) + h a) /
          (∑ b, Real.exp (Real.cos s * y (Sum.inl b) + Real.sin s * y (Sum.inr b) + h b)) *
          (-Real.sin s * y (Sum.inl a) + Real.cos s * y (Sum.inr a))))
    s (fun s => by fun_prop)
    (fun s y => hasDerivAt_exp_mul_log_sum_exp_trig h (fun a => y (Sum.inl a))
      (fun a => y (Sum.inr a)) t s) (C := |t|) (c := 2 * |t| + 1)
    (fun s y => by
      rw [hsum]
      exact abs_exp_mul_gibbs_average_le h (fun a => y (Sum.inl a)) (fun a => y (Sum.inr a)) t s)
    (C₀ := 1) (c₀ := 2 * |t|) (fun y => by
      rw [hsum, abs_of_pos (Real.exp_pos _), one_mul]
      exact exp_mul_log_sum_exp_trig_le h (fun a => y (Sum.inl a)) (fun a => y (Sum.inr a)) t s)
  simpa using this

end Random

end Path

section Exponent

variable {α : Type*} [Fintype α] [Nonempty α]

/-- **The Gibbs exponent.**  For `y = (u, v)` on `α ⊕ α`, the function
`A_σ(y) = t (log Z(u) - log Z(v)) + (u_σ + h_σ - log Z(u))` satisfies
`exp A_σ(y) = exp (t (log Z(u) - log Z(v))) · (Gibbs weight of σ under u)`: it is the integrand of
the Gaussian integration by parts, and is smooth with `‖∂ A_σ‖ ≤ |t| + 2`. -/
theorem hasFDerivAt_gibbs_exponent (h : α → ℝ) (t : ℝ) (σ : α) (y : α ⊕ α → ℝ) :
    HasFDerivAt (fun y : α ⊕ α → ℝ =>
      t * (Real.log (∑ a, Real.exp (y (Sum.inl a) + h a)) -
        Real.log (∑ a, Real.exp (y (Sum.inr a) + h a))) +
        (y (Sum.inl σ) + h σ - Real.log (∑ a, Real.exp (y (Sum.inl a) + h a))))
      (t • (((∑ b, (Real.exp (y (Sum.inl b) + h b) / ∑ a, Real.exp (y (Sum.inl a) + h a)) •
            (ContinuousLinearMap.proj b : (α → ℝ) →L[ℝ] ℝ)).comp
              (ContinuousLinearMap.pi fun a => ContinuousLinearMap.proj (Sum.inl a))) -
          ((∑ b, (Real.exp (y (Sum.inr b) + h b) / ∑ a, Real.exp (y (Sum.inr a) + h a)) •
            (ContinuousLinearMap.proj b : (α → ℝ) →L[ℝ] ℝ)).comp
              (ContinuousLinearMap.pi fun a => ContinuousLinearMap.proj (Sum.inr a)))) +
        ((ContinuousLinearMap.proj (Sum.inl σ) : (α ⊕ α → ℝ) →L[ℝ] ℝ) -
          ((∑ b, (Real.exp (y (Sum.inl b) + h b) / ∑ a, Real.exp (y (Sum.inl a) + h a)) •
            (ContinuousLinearMap.proj b : (α → ℝ) →L[ℝ] ℝ)).comp
              (ContinuousLinearMap.pi fun a => ContinuousLinearMap.proj (Sum.inl a))))) y := by
  have h1 := (hasFDerivAt_log_sum_exp h fun a => y (Sum.inl a)).comp y
    (ContinuousLinearMap.pi fun a => ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : α ⊕ α => ℝ) (Sum.inl a)).hasFDerivAt
  have h2 := (hasFDerivAt_log_sum_exp h fun a => y (Sum.inr a)).comp y
    (ContinuousLinearMap.pi fun a => ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : α ⊕ α => ℝ) (Sum.inr a)).hasFDerivAt
  have h3 : HasFDerivAt (fun y : α ⊕ α → ℝ => y (Sum.inl σ))
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : α ⊕ α => ℝ) (Sum.inl σ)) y :=
    hasFDerivAt_apply _ _
  exact ((h1.sub h2).const_mul t).add ((h3.add_const (h σ)).sub h1)

variable {A : α → (α ⊕ α → ℝ) → ℝ} {h : α → ℝ} {t : ℝ}
  (hA : ∀ σ y, A σ y = t * (Real.log (∑ a, Real.exp (y (Sum.inl a) + h a)) -
        Real.log (∑ a, Real.exp (y (Sum.inr a) + h a))) +
        (y (Sum.inl σ) + h σ - Real.log (∑ a, Real.exp (y (Sum.inl a) + h a))))

include hA in
theorem differentiable_gibbs_exponent (σ : α) : Differentiable ℝ (A σ) := by
  have : A σ = _ := funext (hA σ)
  rw [this]
  exact fun y => (hasFDerivAt_gibbs_exponent h t σ y).differentiableAt

include hA in
theorem fderiv_gibbs_exponent_apply_single [DecidableEq α] (σ : α) (y : α ⊕ α → ℝ)
    (l : α ⊕ α) :
    fderiv ℝ (A σ) y (Pi.single l 1) =
      Sum.elim (fun b => (t - 1) * (Real.exp (y (Sum.inl b) + h b) /
          ∑ a, Real.exp (y (Sum.inl a) + h a)) + if b = σ then 1 else 0)
        (fun b => -(t * (Real.exp (y (Sum.inr b) + h b) /
          ∑ a, Real.exp (y (Sum.inr a) + h a)))) l := by
  have : A σ = _ := funext (hA σ)
  rw [this, (hasFDerivAt_gibbs_exponent h t σ y).fderiv]
  rcases l with b | b
  · simp [Pi.single_apply, eq_comm (a := σ)]
    ring
  · simp [Pi.single_apply]

omit [Nonempty α] in
include hA in
/-- Linear growth of the Gibbs exponent in `‖y‖₁`. -/
theorem abs_gibbs_exponent_le (σ : α) (y : α ⊕ α → ℝ) :
    |A σ y| ≤ ((2 * |t| + 1) * |Real.log (∑ a, Real.exp (h a))| + |h σ|) +
      (|t| + 2) * ∑ l, |y l| := by
  rw [hA, Fintype.sum_sum_type]
  have h1 := abs_log_sum_exp_le h fun a => y (Sum.inl a)
  have h2 := abs_log_sum_exp_le h fun a => y (Sum.inr a)
  have h3 : |y (Sum.inl σ)| ≤ ∑ a, |y (Sum.inl a)| :=
    Finset.single_le_sum (f := fun a => |y (Sum.inl a)|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ σ)
  set K := |Real.log (∑ a, Real.exp (h a))|
  set Su := ∑ a, |y (Sum.inl a)|
  set Sv := ∑ a, |y (Sum.inr a)|
  set Lu := Real.log (∑ a, Real.exp (y (Sum.inl a) + h a))
  set Lv := Real.log (∑ a, Real.exp (y (Sum.inr a) + h a))
  have hSv : 0 ≤ Sv := Finset.sum_nonneg fun _ _ => abs_nonneg _
  calc |t * (Lu - Lv) + (y (Sum.inl σ) + h σ - Lu)|
      ≤ |t| * (|Lu| + |Lv|) + (|y (Sum.inl σ)| + |h σ| + |Lu|) := by
        refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (abs_sub _ _) (abs_nonneg t)
        · exact (abs_sub _ _).trans (add_le_add_left (abs_add_le _ _) _)
    _ ≤ _ := by nlinarith [abs_nonneg t, abs_nonneg (h σ)]

include hA in
/-- The partial derivatives of the Gibbs exponent are bounded by `|t| + 2`. -/
theorem abs_fderiv_gibbs_exponent_le [DecidableEq α] (σ : α) (y : α ⊕ α → ℝ) (l : α ⊕ α) :
    |fderiv ℝ (A σ) y (Pi.single l 1)| ≤ |t| + 2 := by
  rw [fderiv_gibbs_exponent_apply_single hA]
  rcases l with b | b
  · simp only [Sum.elim_inl]
    obtain ⟨hp0, hp1⟩ := gibbsWeight_mem_Icc (fun a => y (Sum.inl a)) h b
    have hite : |(if b = σ then (1 : ℝ) else 0)| ≤ 1 := by split_ifs <;> simp
    calc _ ≤ |(t - 1) * (Real.exp (y (Sum.inl b) + h b) / ∑ a, Real.exp (y (Sum.inl a) + h a))| +
          |(if b = σ then (1 : ℝ) else 0)| := abs_add_le _ _
      _ ≤ (|t| + 1) * 1 + 1 := by
          refine add_le_add ?_ hite
          rw [abs_mul, abs_of_nonneg hp0]
          exact mul_le_mul ((abs_sub _ _).trans (by simp)) hp1 hp0 (by positivity)
      _ = |t| + 2 := by ring
  · simp only [Sum.elim_inr]
    obtain ⟨hp0, hp1⟩ := gibbsWeight_mem_Icc (fun a => y (Sum.inr a)) h b
    rw [abs_neg, abs_mul, abs_of_nonneg hp0]
    nlinarith [abs_nonneg t]

include hA in
/-- `exp A_σ(y)` is the partition-function ratio times the Gibbs weight of `σ`. -/
theorem exp_gibbs_exponent (σ : α) (y : α ⊕ α → ℝ) :
    Real.exp (A σ y) = Real.exp (t * (Real.log (∑ a, Real.exp (y (Sum.inl a) + h a)) -
      Real.log (∑ a, Real.exp (y (Sum.inr a) + h a)))) *
      (Real.exp (y (Sum.inl σ) + h σ) / ∑ a, Real.exp (y (Sum.inl a) + h a)) := by
  have hZ : 0 < ∑ a, Real.exp (y (Sum.inl a) + h a) :=
    Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty
  rw [hA, Real.exp_add, Real.exp_sub, Real.exp_log hZ]

end Exponent

section IBP

variable {α : Type*} [Fintype α] [Nonempty α] {Ω : Type*}
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} {g₁ g₂ : α → Ω → ℝ}

omit [Fintype α] [Nonempty α] in
/-- The velocity `-sin s g₁ + cos s g₂`, the path `cos s g₁ + sin s g₂` and the endpoint `g₂` are
jointly Gaussian. -/
private theorem hasGaussianLaw_velocity_path_endpoint [Finite α]
    (hg : HasGaussianLaw (fun ω s => Sum.elim g₁ g₂ s ω) P) (s : ℝ) :
    HasGaussianLaw (fun ω k => Sum.elim (fun a ω => -Real.sin s * g₁ a ω + Real.cos s * g₂ a ω)
      (Sum.elim (fun a ω => Real.cos s * g₁ a ω + Real.sin s * g₂ a ω) g₂) k ω) P := by
  have := Fintype.ofFinite α
  let L : (α ⊕ α → ℝ) →L[ℝ] (α ⊕ (α ⊕ α) → ℝ) := ContinuousLinearMap.pi
    (Sum.elim (fun σ => (-Real.sin s) • ContinuousLinearMap.proj (R := ℝ)
        (φ := fun _ : α ⊕ α => ℝ) (Sum.inl σ) + Real.cos s • ContinuousLinearMap.proj
        (Sum.inr σ))
      (Sum.elim (fun a => Real.cos s • ContinuousLinearMap.proj (R := ℝ)
        (φ := fun _ : α ⊕ α => ℝ) (Sum.inl a) + Real.sin s • ContinuousLinearMap.proj
        (Sum.inr a)) (fun a => ContinuousLinearMap.proj (Sum.inr a))))
  convert hg.map_fun L using 1
  ext ω (σ | a | a) <;> simp [L]

/-- Gaussian integration by parts of the velocity `W = -sin s g₁ + cos s g₂` against `exp A_σ`,
evaluated at the path and the endpoint `g₂`. The velocity is uncorrelated with the path and has the
covariance `cos s · C` with `g₂`. -/
private theorem integral_velocity_mul_exp_gibbs_exponent
    (hg : HasGaussianLaw (fun ω s => Sum.elim g₁ g₂ s ω) P)
    (h₁ : ∀ a, ∫ ω, g₁ a ω ∂P = 0) (h₂ : ∀ a, ∫ ω, g₂ a ω ∂P = 0)
    (h12 : ∀ a b, ∫ ω, g₁ a ω * g₂ b ω ∂P = 0) {C : α → α → ℝ}
    (hC₁ : ∀ a b, ∫ ω, g₁ a ω * g₁ b ω ∂P = C a b)
    (hC₂ : ∀ a b, ∫ ω, g₂ a ω * g₂ b ω ∂P = C a b) {A : α → (α ⊕ α → ℝ) → ℝ} {h : α → ℝ} {t : ℝ}
    (hA : ∀ σ y, A σ y = t * (Real.log (∑ a, Real.exp (y (Sum.inl a) + h a)) -
        Real.log (∑ a, Real.exp (y (Sum.inr a) + h a))) +
        (y (Sum.inl σ) + h σ - Real.log (∑ a, Real.exp (y (Sum.inl a) + h a)))) (s : ℝ) (σ : α) :
    ∫ ω, (-Real.sin s * g₁ σ ω + Real.cos s * g₂ σ ω) * Real.exp (A σ fun l =>
        Sum.elim (fun a ω => Real.cos s * g₁ a ω + Real.sin s * g₂ a ω) g₂ l ω) ∂P =
      -(t * Real.cos s) * ∑ b, C σ b * ∫ ω, Real.exp (A σ fun l =>
          Sum.elim (fun a ω => Real.cos s * g₁ a ω + Real.sin s * g₂ a ω) g₂ l ω) *
        (Real.exp (g₂ b ω + h b) / ∑ c, Real.exp (g₂ c ω + h c)) ∂P := by
  classical
  have hL2 := fun i => (hg.eval i).memLp_two
  have hcov_l (b : α) : ∫ ω, (-Real.sin s * g₁ σ ω + Real.cos s * g₂ σ ω) *
      (Real.cos s * g₁ b ω + Real.sin s * g₂ b ω) ∂P = 0 := by
    rw [integral_lincomb_mul_lincomb hL2 h12, hC₁, hC₂]
    ring
  have hcov_r (b : α) : ∫ ω, (-Real.sin s * g₁ σ ω + Real.cos s * g₂ σ ω) * g₂ b ω ∂P =
      Real.cos s * C σ b := by
    have := integral_lincomb_mul_lincomb hL2 h12 (-Real.sin s) (Real.cos s) 0 1 σ b
    simp only [zero_mul, zero_add, one_mul] at this
    rw [this, hC₂]
    ring
  rw [integral_mul_exp_comp_eq_sum_integral_mul_of_sum
    (hasGaussianLaw_velocity_path_endpoint hg s) (i := σ)
    (integral_lincomb_eq_zero h₁ h₂ (fun a => (hg.eval (Sum.inl a)).integrable)
      (fun a => (hg.eval (Sum.inr a)).integrable) _ _ σ)
    (differentiable_gibbs_exponent hA σ) (fun y => abs_gibbs_exponent_le hA σ y)
    (fun l y => abs_fderiv_gibbs_exponent_le hA σ y l), Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, hcov_l, zero_mul, Finset.sum_const_zero, zero_add, hcov_r,
    fderiv_gibbs_exponent_apply_single hA]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← mul_assoc (-(t * Real.cos s)), ← integral_const_mul, ← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun ω => by ring)

/-- The integrands of `integral_exp_mul_gibbs_average_trig` are integrable. Here `Φ p_σ` is the
exponential of the Gibbs exponent `A_σ`. -/
private theorem integrable_exp_gibbs_exponent_mul
    (hg : HasGaussianLaw (fun ω s => Sum.elim g₁ g₂ s ω) P) {A : α → (α ⊕ α → ℝ) → ℝ} {h : α → ℝ}
    {t : ℝ} (hA : ∀ σ y, A σ y = t * (Real.log (∑ a, Real.exp (y (Sum.inl a) + h a)) -
        Real.log (∑ a, Real.exp (y (Sum.inr a) + h a))) +
        (y (Sum.inl σ) + h σ - Real.log (∑ a, Real.exp (y (Sum.inl a) + h a)))) (s : ℝ) (σ : α) :
    Integrable (fun ω => (-Real.sin s * g₁ σ ω + Real.cos s * g₂ σ ω) * Real.exp (A σ fun l =>
        Sum.elim (fun a ω => Real.cos s * g₁ a ω + Real.sin s * g₂ a ω) g₂ l ω)) P ∧
      ∀ b, Integrable (fun ω => Real.exp (A σ fun l =>
          Sum.elim (fun a ω => Real.cos s * g₁ a ω + Real.sin s * g₂ a ω) g₂ l ω) *
        (Real.exp (g₂ b ω + h b) / ∑ c, Real.exp (g₂ c ω + h c))) P := by
  have hWX := hasGaussianLaw_velocity_path_endpoint hg s
  have hAm : Measurable (A σ) :=
    (differentiable_gibbs_exponent hA σ).continuous.measurable
  have hm₂ : ∀ a, AEMeasurable (g₂ a) P := fun a => (hg.eval (Sum.inr a)).aemeasurable
  refine ⟨integrable_mul_exp_comp_of_sum hWX (i := σ) hAm fun y => abs_gibbs_exponent_le hA σ y,
    fun b => (integrable_exp_comp_of_sum hWX hAm fun y => abs_gibbs_exponent_le hA σ y).mul_bdd
      (c := 1) (AEMeasurable.aestronglyMeasurable (by fun_prop)) (Eventually.of_forall fun ω => ?_)⟩
  obtain ⟨hp0, hp1⟩ := gibbsWeight_mem_Icc (fun c => g₂ c ω) h b
  rwa [Real.norm_eq_abs, abs_of_nonneg hp0]

/-- **Integration by parts for the interpolated Gibbs average** (the heart of the concentration
argument).  Let `(g₁, g₂)` be a centered jointly Gaussian pair with `𝔼 g₁ g₂ = 0` and the same
covariance `C = 𝔼 g₁ g₁ = 𝔼 g₂ g₂`.  With `u_s = cos s g₁ + sin s g₂ + h`, `u_s' = -sin s g₁ +
cos s g₂`, `p` the Gibbs weights, and `Φ = exp (t (log Z(u_s) - log Z(g₂ + h)))`,
`𝔼 [Φ t ⟨u_s'⟩_s] = -t² cos s 𝔼 [Φ ∑ₐ ∑_b p_a(u_s) p_b(g₂) C(a, b)]`.
Indeed `u_s'` is uncorrelated with `u_s` and has covariance `cos s · C` with `g₂`; the Gaussian
integration by parts (`integral_mul_exp_comp_eq_sum_integral_mul_of_sum`) applied to
`exp A_σ = Φ p_σ` only sees the dependence of `Φ p_σ` on `g₂`, `∂_{g₂(b)} A_σ = -t p_b(g₂)`. -/
theorem integral_exp_mul_gibbs_average_trig
    (hg : HasGaussianLaw (fun ω s => Sum.elim g₁ g₂ s ω) P)
    (h₁ : ∀ a, ∫ ω, g₁ a ω ∂P = 0) (h₂ : ∀ a, ∫ ω, g₂ a ω ∂P = 0)
    (h12 : ∀ a b, ∫ ω, g₁ a ω * g₂ b ω ∂P = 0) {C : α → α → ℝ}
    (hC₁ : ∀ a b, ∫ ω, g₁ a ω * g₁ b ω ∂P = C a b)
    (hC₂ : ∀ a b, ∫ ω, g₂ a ω * g₂ b ω ∂P = C a b) (h : α → ℝ) (t s : ℝ) :
    ∫ ω, Real.exp (t * (Real.log (∑ a, Real.exp (Real.cos s * g₁ a ω +
          Real.sin s * g₂ a ω + h a)) - Real.log (∑ a, Real.exp (g₂ a ω + h a)))) *
        (t * ∑ a, Real.exp (Real.cos s * g₁ a ω + Real.sin s * g₂ a ω + h a) /
          (∑ b, Real.exp (Real.cos s * g₁ b ω + Real.sin s * g₂ b ω + h b)) *
          (-Real.sin s * g₁ a ω + Real.cos s * g₂ a ω)) ∂P =
      -(t ^ 2 * Real.cos s) * ∫ ω, Real.exp (t * (Real.log (∑ a, Real.exp (Real.cos s * g₁ a ω +
          Real.sin s * g₂ a ω + h a)) - Real.log (∑ a, Real.exp (g₂ a ω + h a)))) *
        ∑ a, ∑ b, Real.exp (Real.cos s * g₁ a ω + Real.sin s * g₂ a ω + h a) /
          (∑ c, Real.exp (Real.cos s * g₁ c ω + Real.sin s * g₂ c ω + h c)) *
          (Real.exp (g₂ b ω + h b) / ∑ c, Real.exp (g₂ c ω + h c)) * C a b ∂P := by
  obtain ⟨A, hA⟩ : ∃ A : α → (α ⊕ α → ℝ) → ℝ, ∀ σ y, A σ y = t *
      (Real.log (∑ a, Real.exp (y (Sum.inl a) + h a)) -
        Real.log (∑ a, Real.exp (y (Sum.inr a) + h a))) +
      (y (Sum.inl σ) + h σ - Real.log (∑ a, Real.exp (y (Sum.inl a) + h a))) :=
    ⟨fun σ y => _, fun _ _ => rfl⟩
  have hi := integrable_exp_gibbs_exponent_mul hg hA s
  have hibp := integral_velocity_mul_exp_gibbs_exponent hg h₁ h₂ h12 hC₁ hC₂ hA s
  simp only [exp_gibbs_exponent hA, Sum.elim_inl, Sum.elim_inr] at hi hibp
  have hL (Φ : ℝ) (p w : α → ℝ) : Φ * (t * ∑ a, p a * w a) = t * ∑ a, w a * (Φ * p a) := by
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by ring
  have hR (Φ : ℝ) (p q : α → ℝ) : Φ * ∑ a, ∑ b, p a * q b * C a b =
      ∑ a, ∑ b, C a b * (Φ * p a * q b) := by
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  simp only [hL, hR]
  rw [integral_const_mul, integral_finsetSum _ fun σ _ => (hi σ).1,
    integral_finsetSum _ fun σ _ => integrable_finsetSum _ fun b _ => ((hi σ).2 b).const_mul _]
  refine (Finset.mul_sum ..).trans ((Finset.sum_congr rfl fun σ _ => ?_).trans
    (Finset.mul_sum ..).symm)
  rw [hibp σ, integral_finsetSum _ fun b _ => ((hi σ).2 b).const_mul _]
  simp only [integral_const_mul]
  ring

end IBP

section Gronwall

variable {α : Type*} [Fintype α] [Nonempty α] {Ω : Type*}
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} {g₁ g₂ : α → Ω → ℝ}

omit [Nonempty α] in
/-- The exponential of `t` times the free-energy difference along the path is integrable. -/
private theorem integrable_exp_mul_log_sum_exp_sub_trig
    (hg : HasGaussianLaw (fun ω s => Sum.elim g₁ g₂ s ω) P) (h : α → ℝ) (t s : ℝ) :
    Integrable (fun ω => Real.exp (t * (Real.log (∑ x, Real.exp (Real.cos s * g₁ x ω +
      Real.sin s * g₂ x ω + h x)) - Real.log (∑ x, Real.exp (g₂ x ω + h x))))) P := by
  have := integrable_comp_of_exp_growth hg
    (F := fun y : α ⊕ α → ℝ => Real.exp (t * (Real.log (∑ x, Real.exp
      (Real.cos s * y (Sum.inl x) + Real.sin s * y (Sum.inr x) + h x)) -
        Real.log (∑ x, Real.exp (y (Sum.inr x) + h x))))) (by fun_prop) (C := 1)
    (c := 2 * |t|) fun y => by
      rw [Fintype.sum_sum_type, abs_of_pos (Real.exp_pos _), one_mul]
      exact exp_mul_log_sum_exp_trig_le h _ _ t s
  simpa using this

/-- If `C ≤ a`, then the double Gibbs average of `C` in the derivative
`integral_exp_mul_gibbs_average_trig` is at most `a`: `𝔼 [Φ_s ∑ₓ,ᵧ pₓ qᵧ C(x, y)] ≤ a 𝔼 Φ_s`. -/
private theorem integral_exp_mul_gibbs_double_average_le
    (hg : HasGaussianLaw (fun ω s => Sum.elim g₁ g₂ s ω) P) {C : α → α → ℝ} {a : ℝ}
    (ha : ∀ x y, C x y ≤ a) (h : α → ℝ) (t s : ℝ) :
    ∫ ω, Real.exp (t * (Real.log (∑ x, Real.exp (Real.cos s * g₁ x ω + Real.sin s * g₂ x ω +
        h x)) - Real.log (∑ x, Real.exp (g₂ x ω + h x)))) *
      ∑ x, ∑ y, Real.exp (Real.cos s * g₁ x ω + Real.sin s * g₂ x ω + h x) /
        (∑ c, Real.exp (Real.cos s * g₁ c ω + Real.sin s * g₂ c ω + h c)) *
        (Real.exp (g₂ y ω + h y) / ∑ c, Real.exp (g₂ c ω + h c)) * C x y ∂P ≤
      a * ∫ ω, Real.exp (t * (Real.log (∑ x, Real.exp (Real.cos s * g₁ x ω +
        Real.sin s * g₂ x ω + h x)) - Real.log (∑ x, Real.exp (g₂ x ω + h x)))) ∂P := by
  have hm₁ : ∀ a, AEMeasurable (g₁ a) P := fun a => (hg.eval (Sum.inl a)).aemeasurable
  have hm₂ : ∀ a, AEMeasurable (g₂ a) P := fun a => (hg.eval (Sum.inr a)).aemeasurable
  have hi := integrable_exp_mul_log_sum_exp_sub_trig hg h t s
  rw [← integral_const_mul]
  refine integral_mono ?_ (hi.const_mul a) fun ω => ?_
  · refine hi.mul_bdd (c := ∑ x, ∑ y, |C x y|) (AEMeasurable.aestronglyMeasurable (by fun_prop))
      (Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs]
    exact abs_sum_sum_gibbsWeight_mul_le (fun x => Real.cos s * g₁ x ω + Real.sin s * g₂ x ω)
      (fun x => g₂ x ω) h C
  · rw [mul_comm a]
    exact mul_le_mul_of_nonneg_left
      (sum_sum_gibbsWeight_mul_le (fun x => Real.cos s * g₁ x ω + Real.sin s * g₂ x ω)
        (fun x => g₂ x ω) h ha) (Real.exp_pos _).le

/-- **Exponential moment of the free-energy difference of two independent copies.**
Let `(g₁, g₂)` be a centered jointly Gaussian pair of fields on a finite set with `𝔼 g₁ g₂ = 0` and
the same covariance `C ≤ a`.  Then for every bias `h` and every `t`,
`𝔼 exp (t (log Z(g₁) - log Z(g₂))) ≤ exp (a t²)`, with `Z(g) = ∑ₓ exp (g x + h x)`.
Along `x_s = cos s g₁ + sin s g₂`, the function `φ(s) = 𝔼 exp (t (log Z(x_s) - log Z(g₂)))`
has derivative `-t² cos s 𝔼[Φ_s ∑ₓ,ᵧ pₓ qᵧ C(x, y)] ≥ -a t² cos s φ(s)`
(`integral_exp_mul_gibbs_average_trig`), so `φ(s) exp (a t² sin s)` is non-decreasing on
`[0, π/2]`, where `φ(π/2) = 1`. -/
theorem integral_exp_mul_log_sum_exp_sub_le
    (hg : HasGaussianLaw (fun ω s => Sum.elim g₁ g₂ s ω) P)
    (h₁ : ∀ a, ∫ ω, g₁ a ω ∂P = 0) (h₂ : ∀ a, ∫ ω, g₂ a ω ∂P = 0)
    (h12 : ∀ a b, ∫ ω, g₁ a ω * g₂ b ω ∂P = 0) {C : α → α → ℝ}
    (hC₁ : ∀ a b, ∫ ω, g₁ a ω * g₁ b ω ∂P = C a b)
    (hC₂ : ∀ a b, ∫ ω, g₂ a ω * g₂ b ω ∂P = C a b) {a : ℝ} (ha : ∀ x y, C x y ≤ a)
    (h : α → ℝ) (t : ℝ) :
    ∫ ω, Real.exp (t * (Real.log (∑ x, Real.exp (g₁ x ω + h x)) -
      Real.log (∑ x, Real.exp (g₂ x ω + h x)))) ∂P ≤ Real.exp (t ^ 2 * a) := by
  have hP := hg.isProbabilityMeasure
  obtain ⟨φ, hφ⟩ : ∃ φ : ℝ → ℝ, ∀ s, φ s = ∫ ω, Real.exp (t * (Real.log (∑ x, Real.exp
      (Real.cos s * g₁ x ω + Real.sin s * g₂ x ω + h x)) -
        Real.log (∑ x, Real.exp (g₂ x ω + h x)))) ∂P := ⟨_, fun _ => rfl⟩
  obtain ⟨R, hR⟩ : ∃ R : ℝ → ℝ, ∀ s, R s = ∫ ω, Real.exp (t * (Real.log (∑ x, Real.exp
      (Real.cos s * g₁ x ω + Real.sin s * g₂ x ω + h x)) -
        Real.log (∑ x, Real.exp (g₂ x ω + h x)))) *
      ∑ x, ∑ y, Real.exp (Real.cos s * g₁ x ω + Real.sin s * g₂ x ω + h x) /
        (∑ c, Real.exp (Real.cos s * g₁ c ω + Real.sin s * g₂ c ω + h c)) *
        (Real.exp (g₂ y ω + h y) / ∑ c, Real.exp (g₂ c ω + h c)) * C x y ∂P :=
    ⟨_, fun _ => rfl⟩
  have hd : ∀ s, HasDerivAt φ (-(t ^ 2 * Real.cos s) * R s) s := fun s => by
    have h1 := hasDerivAt_integral_exp_mul_log_sum_exp_trig hg h t s
    rw [integral_exp_mul_gibbs_average_trig hg h₁ h₂ h12 hC₁ hC₂ h t s] at h1
    have e : φ = fun s => ∫ ω, Real.exp (t * (Real.log (∑ x, Real.exp
      (Real.cos s * g₁ x ω + Real.sin s * g₂ x ω + h x)) -
        Real.log (∑ x, Real.exp (g₂ x ω + h x)))) ∂P := funext hφ
    rw [e, hR]
    exact h1
  have hRle : ∀ s, R s ≤ a * φ s := fun s => by
    rw [hR, hφ]
    exact integral_exp_mul_gibbs_double_average_le hg ha h t s
  have hψ : ∀ s, HasDerivAt (fun s => φ s * Real.exp (t ^ 2 * a * Real.sin s))
      ((-(t ^ 2 * Real.cos s) * R s) * Real.exp (t ^ 2 * a * Real.sin s) +
        φ s * (Real.exp (t ^ 2 * a * Real.sin s) * (t ^ 2 * a * Real.cos s))) s := fun s =>
    (hd s).mul (((Real.hasDerivAt_sin s).const_mul (t ^ 2 * a)).exp)
  have hnn := Real.le_of_deriv_nonneg_of_sin_cos hψ fun s _ hcos => by
    have := mul_nonneg (mul_nonneg (Real.exp_pos (t ^ 2 * a * Real.sin s)).le
      (mul_nonneg (sq_nonneg t) hcos)) (sub_nonneg.2 (hRle s))
    linarith [this]
  have h0 : φ 0 = ∫ ω, Real.exp (t * (Real.log (∑ x, Real.exp (g₁ x ω + h x)) -
      Real.log (∑ x, Real.exp (g₂ x ω + h x)))) ∂P := by
    rw [hφ]
    simp
  have hπ : φ (π / 2) = 1 := by
    rw [hφ]
    simp
  simp only [Real.sin_zero, mul_zero, Real.exp_zero, mul_one, Real.sin_pi_div_two, hπ,
    one_mul] at hnn
  rwa [h0] at hnn

end Gronwall

section Concentration

variable {α : Type*} [Fintype α] [Nonempty α] {Ω : Type*} {mΩ : MeasurableSpace Ω}
  {P : Measure Ω} {g : α → Ω → ℝ}

omit [Nonempty α] in
/-- All exponential moments of the log-partition function of a finite Gaussian family are finite. -/
theorem integrable_exp_mul_log_sum_exp (hg : HasGaussianLaw (fun ω a => g a ω) P) (h : α → ℝ)
    (t : ℝ) : Integrable (fun ω => Real.exp (t * Real.log (∑ a, Real.exp (g a ω + h a)))) P := by
  have := integrable_comp_of_exp_growth hg
    (F := fun y : α → ℝ => Real.exp (t * Real.log (∑ a, Real.exp (y a + h a)))) (by fun_prop)
    (C := Real.exp (|t| * |Real.log (∑ a, Real.exp (h a))|)) (c := |t|) fun y => by
      rw [abs_of_pos (Real.exp_pos _), ← Real.exp_add, ← mul_add]
      refine Real.exp_le_exp.2 ((le_abs_self _).trans ?_)
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (abs_log_sum_exp_le h y) (abs_nonneg t)
  simpa using this

/-- **Symmetrized exponential moment of the free energy:** for an independent copy `F'` of
`F = log ∑ₐ exp (g a + h a)`, `𝔼 exp (t (F - F')) ≤ exp (v t²)` if `Var (g a) ≤ v`.  This is
`integral_exp_mul_log_sum_exp_sub_le` for the two coordinate copies of the centered field on the
product space; the mean of `g` is absorbed into the bias `h`. -/
theorem integral_prod_exp_mul_log_sum_exp_sub_le_of_variance_le
    (hg : HasGaussianLaw (fun ω a => g a ω) P) {v : ℝ} (hv : ∀ a, Var[g a; P] ≤ v) (h : α → ℝ)
    (t : ℝ) :
    ∫ z, Real.exp (t * (Real.log (∑ a, Real.exp (g a z.1 + h a)) -
      Real.log (∑ a, Real.exp (g a z.2 + h a)))) ∂(P.prod P) ≤ Real.exp (t ^ 2 * v) := by
  have hP := hg.isProbabilityMeasure
  obtain ⟨f, m, hf, -, hf0, hfv, hgf⟩ := hg.exists_measurable_centered
  have hfi : ∀ a, MemLp (f a) 2 P := fun a => (hf.eval a).memLp_two
  refine (integral_congr_ae ?_).trans_le (integral_exp_mul_log_sum_exp_sub_le (P := P.prod P)
    (g₁ := fun a z => f a z.1) (g₂ := fun a z => f a z.2)
    ((hf.sumElim_prod_of_independent hf).congr (ae_of_all _ fun z => funext fun s => by
      rcases s with a | a <;> rfl))
    (fun a => by rw [integral_fun_fst (fun ω => f a ω)]; simp [hf0 a])
    (fun a => by rw [integral_fun_snd (fun ω => f a ω)]; simp [hf0 a])
    (fun a b => by rw [integral_prod_mul (fun ω => f a ω) (fun ω => f b ω)]; simp [hf0 a])
    (C := fun a b => ∫ ω, f a ω * f b ω ∂P)
    (fun a b => by rw [integral_fun_fst (fun ω => f a ω * f b ω)]; simp)
    (fun a b => by rw [integral_fun_snd (fun ω => f a ω * f b ω)]; simp) (a := v)
    (fun x y => by linarith [integral_mul_le_half_add (hfi x) (hfi y), (hfv x).trans_le (hv x),
      (hfv y).trans_le (hv y)]) (fun a => m a + h a) t)
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hgf,
    Measure.quasiMeasurePreserving_snd.ae hgf] with z h1 h2
  simp only [h1, h2, add_assoc]

/-- `integral_prod_exp_mul_log_sum_exp_sub_le_of_variance_le` with a bound `𝔼 g(a)² ≤ v` on the
second moments. -/
theorem integral_prod_exp_mul_log_sum_exp_sub_le (hg : HasGaussianLaw (fun ω a => g a ω) P)
    {v : ℝ} (hv : ∀ a, ∫ ω, g a ω ^ 2 ∂P ≤ v) (h : α → ℝ) (t : ℝ) :
    ∫ z, Real.exp (t * (Real.log (∑ a, Real.exp (g a z.1 + h a)) -
      Real.log (∑ a, Real.exp (g a z.2 + h a)))) ∂(P.prod P) ≤ Real.exp (t ^ 2 * v) :=
  integral_prod_exp_mul_log_sum_exp_sub_le_of_variance_le hg
    (hg.variance_le_of_integral_sq_le hv) h t

/-- **The free energy is sub-Gaussian** (Panchenko, Theorem 1.2, in the form of the moment
generating function).  Let `g` be a Gaussian field on a finite set with
`Var (g a) ≤ v`, and `h` a deterministic bias.  Then
`F = log ∑ₐ exp (g a + h a)` satisfies `𝔼 exp (t (F - 𝔼 F)) ≤ exp (v t²)`, i.e.
`F - 𝔼 F` is sub-Gaussian with parameter `2 v`.  By symmetrization this follows from
`integral_exp_mul_log_sum_exp_sub_le` for two independent copies of `g`.  Only the variances
enter, because the mean of `g` can be moved into `h`. -/
theorem hasSubgaussianMGF_log_sum_exp_of_variance_le (hg : HasGaussianLaw (fun ω a => g a ω) P)
    {v : ℝ} (hv : ∀ a, Var[g a; P] ≤ v) (h : α → ℝ) :
    HasSubgaussianMGF (fun ω => Real.log (∑ a, Real.exp (g a ω + h a)) -
      ∫ ω', Real.log (∑ a, Real.exp (g a ω' + h a)) ∂P) (2 * v.toNNReal) P := by
  have hP := hg.isProbabilityMeasure
  have hv0 : 0 ≤ v := (variance_nonneg _ _).trans (hv (Classical.arbitrary α))
  refine hasSubgaussianMGF_sub_integral_of_integral_exp_sub_le
    (integrable_exp_mul_log_sum_exp hg h) fun t => ?_
  refine (integral_prod_exp_mul_log_sum_exp_sub_le_of_variance_le hg hv h t).trans_eq ?_
  rw [show ((2 * v.toNNReal : ℝ≥0) : ℝ) * t ^ 2 / 2 = t ^ 2 * v by
    push_cast; rw [Real.coe_toNNReal _ hv0]; ring]

/-- `hasSubgaussianMGF_log_sum_exp_of_variance_le` with a bound `𝔼 g(a)² ≤ v` on the second
moments. -/
theorem hasSubgaussianMGF_log_sum_exp (hg : HasGaussianLaw (fun ω a => g a ω) P)
    {v : ℝ} (hv : ∀ a, ∫ ω, g a ω ^ 2 ∂P ≤ v) (h : α → ℝ) :
    HasSubgaussianMGF (fun ω => Real.log (∑ a, Real.exp (g a ω + h a)) -
      ∫ ω', Real.log (∑ a, Real.exp (g a ω' + h a)) ∂P) (2 * v.toNNReal) P :=
  hasSubgaussianMGF_log_sum_exp_of_variance_le hg (hg.variance_le_of_integral_sq_le hv) h

/-- **Moments of a Gaussian log-sum-exp free energy.**  For any Gaussian field `g` on a
finite configuration space `α` with variances bounded by `v`, the free energy
`F = log ∑ₐ exp (g a + bias a)` has concentrated moments:
`(√N)^k 𝔼 |N⁻¹ F - N⁻¹ 𝔼 F|^k ≤ 2 k! exp (v / N)` for every `N > 0`. -/
theorem integral_pow_abs_sub_integral_log_sum_exp_le (hg : HasGaussianLaw (fun ω a => g a ω) P)
    {v : ℝ} (hv : ∀ a, Var[g a; P] ≤ v) (bias : α → ℝ) (k : ℕ) {N : ℝ} (hN : 0 < N) :
    Integrable (fun ω => |N⁻¹ * Real.log (∑ a, Real.exp (g a ω + bias a)) -
      N⁻¹ * ∫ ω', Real.log (∑ a, Real.exp (g a ω' + bias a)) ∂P| ^ k) P ∧
    Real.sqrt N ^ k * ∫ ω, |N⁻¹ * Real.log (∑ a, Real.exp (g a ω + bias a)) -
      N⁻¹ * ∫ ω', Real.log (∑ a, Real.exp (g a ω' + bias a)) ∂P| ^ k ∂P ≤
      2 * Nat.factorial k * Real.exp (v / N) := by
  obtain ⟨hint, hexp⟩ :=
    (hasSubgaussianMGF_log_sum_exp_of_variance_le hg hv bias).integral_pow_abs_le k (√N)⁻¹
  have e : ∀ ω, |N⁻¹ * Real.log (∑ a, Real.exp (g a ω + bias a)) -
      N⁻¹ * ∫ ω', Real.log (∑ a, Real.exp (g a ω' + bias a)) ∂P| ^ k =
      ((√N)⁻¹ * (√N)⁻¹) ^ k * |Real.log (∑ a, Real.exp (g a ω + bias a)) -
        ∫ ω', Real.log (∑ a, Real.exp (g a ω' + bias a)) ∂P| ^ k := fun ω => by
    rw [Real.inv_sqrt_mul_self hN.le, ← mul_sub, abs_mul, abs_of_pos (inv_pos.2 hN), mul_pow]
  simp only [e]
  refine ⟨hint.const_mul _, ?_⟩
  have hv0 : 0 ≤ v := (variance_nonneg _ _).trans (hv (Classical.arbitrary α))
  rw [integral_const_mul, ← mul_assoc, mul_pow, ← mul_assoc, ← mul_pow,
    mul_inv_cancel₀ (Real.sqrt_pos.2 hN).ne', one_pow, one_mul]
  refine hexp.trans (le_of_eq ?_)
  push_cast
  rw [Real.coe_toNNReal _ hv0, inv_pow, Real.sq_sqrt hN.le]
  ring_nf

/-- **Gaussian concentration of the free energy** ([Panchenko, 2013, Theorem 1.2, Eq. (1.41)]):
for a Gaussian field `g` on a finite set with `𝔼 g(a)² ≤ v`,
`ℙ(|F - 𝔼 F| ≥ x) ≤ 2 exp (-x² / (4 v))` for `F = log ∑ₐ exp (g a + h a)`.  It is Chernoff's bound
for the sub-Gaussian variable `F - 𝔼 F` (`hasSubgaussianMGF_log_sum_exp`), on both tails. -/
theorem measureReal_abs_sub_integral_ge_le_of_log_sum_exp
    (hg : HasGaussianLaw (fun ω a => g a ω) P) {v : ℝ}
    (hv : ∀ a, ∫ ω, g a ω ^ 2 ∂P ≤ v) (h : α → ℝ) {x : ℝ} (hx : 0 ≤ x) :
    P.real {ω | x ≤ |Real.log (∑ a, Real.exp (g a ω + h a)) -
      ∫ ω', Real.log (∑ a, Real.exp (g a ω' + h a)) ∂P|} ≤ 2 * Real.exp (-x ^ 2 / (4 * v)) := by
  obtain ⟨a₀⟩ := ‹Nonempty α›
  have hv0 : 0 ≤ v := (integral_nonneg fun _ => sq_nonneg _).trans (hv a₀)
  have hsub := hasSubgaussianMGF_log_sum_exp hg hv h
  have hc : 2 * ((2 * v.toNNReal : ℝ≥0) : ℝ) = 4 * v := by
    push_cast
    rw [Real.coe_toNNReal _ hv0]
    ring
  simpa only [hc] using hsub.measureReal_abs_ge_le hx

end Concentration

section FiniteFamily

/-- **The free energy is the largest restricted free energy, up to fluctuations.**  Let `g` be a
Gaussian field on a finite set `α` with `𝔼 g(a)² ≤ v`, let `h` be a bias and let `c : α → κ` be a
surjection onto a finite set, the *type* of a configuration.  Then for every `t ∈ (0, 1]` there is a
type `k` with
`𝔼 log ∑ₐ exp (g a + h a) ≤ 𝔼 log ∑_{a : c a = k} exp (g a + h a) + log |κ| / t + v t`. -/
theorem exists_integral_log_sum_exp_le_fiber_add {α κ Ω : Type*} [Fintype α] [Nonempty α]
    [Fintype κ] [DecidableEq κ] {mΩ : MeasurableSpace Ω} {P : Measure Ω} {g : α → Ω → ℝ}
    (hg : HasGaussianLaw (fun ω a => g a ω) P) {v : ℝ} (hv : ∀ a, ∫ ω, g a ω ^ 2 ∂P ≤ v)
    (h : α → ℝ) {c : α → κ} (hc : Function.Surjective c) {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) :
    ∃ k, ∫ ω, Real.log (∑ a, Real.exp (g a ω + h a)) ∂P ≤
      ∫ ω, Real.log (∑ a : {a // c a = k}, Real.exp (g a ω + h a)) ∂P +
        (Real.log (Fintype.card κ) / t + v * t) := by
  have := hg.isProbabilityMeasure
  have : Nonempty κ := ‹Nonempty α›.map c
  have hne (k : κ) : Nonempty {a // c a = k} := let ⟨a, ha⟩ := hc k; ⟨⟨a, ha⟩⟩
  have hv0 : 0 ≤ v := (integral_nonneg fun _ => sq_nonneg _).trans (hv (Classical.arbitrary α))
  let Z : κ → Ω → ℝ := fun k ω => ∑ a : {a // c a = k}, Real.exp (g a ω + h a)
  have hZpos (k : κ) (ω : Ω) : 0 < Z k ω :=
    Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty
  let Q : κ → ℝ := fun k => ∫ ω, Real.log (Z k ω) ∂P
  obtain ⟨k, hk⟩ := Finite.exists_max Q
  have hsub (l : κ) : HasSubgaussianMGF (fun ω => Real.log (Z l ω) - Q l) (2 * v.toNNReal) P :=
    hasSubgaussianMGF_log_sum_exp (g := fun (a : {a // c a = l}) ω => g a ω)
      (hg.reindex Subtype.val) (fun a => hv a) fun a => h a
  have hsum (ω : Ω) : (∑ a, Real.exp (g a ω + h a)) = ∑ l, Z l ω := by
    rw [← (Equiv.sigmaFiberEquiv c).sum_comp, Fintype.sum_sigma]
    rfl
  have hle := integral_log_sum_exp_le_of_hasSubgaussianMGF_sub_integral hsub hk ht0 ht1
  have hscale : ((2 * v.toNNReal : ℝ≥0) : ℝ) * t / 2 = v * t := by
    push_cast
    rw [Real.coe_toNNReal _ hv0]
    ring
  simp only [hscale, Real.exp_log (hZpos _ _), ← hsum] at hle
  exact ⟨k, hle⟩

end FiniteFamily

section PiGaussian

variable {α κ : Type*} [Fintype α] [Fintype κ]

/-- **Gaussian concentration of a log-sum-exp of linear forms of i.i.d. Gaussians.** -/
theorem hasSubgaussianMGF_log_sum_exp_sum_mul_pi_gaussianReal (c : α → ℝ) (s : α → κ → ℝ)
    {R : ℝ} (hs : ∀ a, ∑ i, s a i ^ 2 ≤ R ^ 2) (v : ℝ≥0) :
    HasSubgaussianMGF (fun y : κ → ℝ => Real.log (∑ a, Real.exp (c a + ∑ i, s a i * y i)) -
      ∫ z, Real.log (∑ a, Real.exp (c a + ∑ i, s a i * z i))
        ∂Measure.pi fun _ : κ => gaussianReal 0 v)
      (2 * (v * R ^ 2).toNNReal) (Measure.pi fun _ : κ => gaussianReal 0 v) := by
  rcases isEmpty_or_nonempty α with _ | _
  · simp
  have hg : HasGaussianLaw (fun (y : κ → ℝ) a => ∑ i, s a i * y i)
      (Measure.pi fun _ : κ => gaussianReal 0 v) := by
    convert (IsGaussian.hasGaussianLaw_id (μ := Measure.pi fun _ : κ => gaussianReal 0 v)).map
      (ContinuousLinearMap.pi fun a =>
        ∑ i, s a i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : κ => ℝ) i) using 1
    ext y a
    simp
  have hvar (a : α) : Var[fun y : κ → ℝ => ∑ i, s a i * y i;
      Measure.pi fun _ : κ => gaussianReal 0 v] ≤ v * R ^ 2 := by
    have h := variance_sum_pi (μ := fun _ : κ => gaussianReal 0 v) (X := fun i x => s a i * x)
      fun i => (memLp_id_gaussianReal 2).const_mul _
    have e (i : κ) : Var[fun x => s a i * x; gaussianReal 0 v] = s a i ^ 2 * v := by
      rw [variance_const_mul (s a i) (fun x => x), variance_fun_id_gaussianReal]
    simp only [e] at h
    rw [← Finset.sum_fn]
    rw [h, ← Finset.sum_mul, mul_comm]
    exact mul_le_mul_of_nonneg_left (hs a) v.val_nonneg
  have h := hasSubgaussianMGF_log_sum_exp_of_variance_le hg hvar c
  simpa only [add_comm] using h

end PiGaussian

end ProbabilityTheory
