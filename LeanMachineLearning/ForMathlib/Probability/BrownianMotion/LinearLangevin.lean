/-
Copyright (c) 2026 Anh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anh Nguyen
-/
module

public import LeanMachineLearning.ForMathlib.Analysis.Normed.Algebra.ExpSylvester
public import LeanMachineLearning.ForMathlib.Probability.BrownianMotion.VectorWienerIntegral
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential

/-!
# Covariance of a linear Langevin process

The solution of `dz = -A z dt + √2 Bm dW`, `z 0 = 0`, is the Wiener integral
`z t = √2 ∫₀ᵗ e^(-(t - s) A) Bm dW s` ((H.81) of Zavatone-Veth, *Statistical mechanics of Bayesian
inference and learning in neural networks* (2024)). Jointly Gaussian and centered by
`IsPreBrownianVector.isGaussianProcess_sum_wienerIntegral`, it has the two time covariance
(H.82). No stability or normality of `A` is assumed. The classical theory is that of
Ornstein-Uhlenbeck processes (C. Gardiner, *Handbook of Stochastic Methods*, 1985).

The integrands enter as arbitrary representatives `f`, `g` of the kernels, which exist by
`Continuous.memLp_timeMeasure`.

## Main results

* `TauCeti.Probability.IsPreBrownianVector.covariance_langevin`: (H.82).
* `TauCeti.Probability.IsPreBrownianVector.covariance_langevin_lyapunov`: if `A C + C Aᵀ` equals
  `2 Bm Bmᵀ` and `t' ≤ t`, the covariance is `e^(-(t - t') A) (C - e^(-t' A) C e^(-t' Aᵀ))`.
* `TauCeti.Probability.IsPreBrownianVector.tendsto_covariance_langevin`: the stationary
  autocovariance `e^(-τ A) C` of (H.83) when `e^(-t A) → 0`.
-/

public section

open MeasureTheory ProbabilityTheory Set NormedSpace Matrix Filter TauCeti.Probability
open scoped NNReal Matrix Topology Matrix.Norms.L2Operator

namespace TauCeti.Probability.IsPreBrownianVector

variable {n m Ω : Type*} [Fintype n] [DecidableEq n] [Fintype m] [MeasurableSpace Ω]
  {P : Measure Ω} {W : m → ℝ≥0 → Ω → ℝ}

/-- **The two time covariance of a linear Langevin process** ((H.82) of the thesis). -/
theorem covariance_langevin (hW : IsPreBrownianVector W P) (A : Matrix n n ℝ)
    (Bm : Matrix n m ℝ) (t t' : ℝ≥0) (i j : n)
    {f : m → Lp ℝ 2 (timeMeasure t)} {g : m → Lp ℝ 2 (timeMeasure t')}
    (hf : ∀ k, f k =ᵐ[timeMeasure t]
      fun s => √2 * (exp (((t : ℝ) - s) • -A) * Bm) i k)
    (hg : ∀ k, g k =ᵐ[timeMeasure t']
      fun s => √2 * (exp (((t' : ℝ) - s) • -A) * Bm) j k) :
    cov[(∑ k, (hW.isPreBrownianReal k).wienerIntegral t (f k) : Lp ℝ 2 P),
      (∑ k, (hW.isPreBrownianReal k).wienerIntegral t' (g k) : Lp ℝ 2 P); P]
      = 2 * ∫ r in (0 : ℝ)..(min t t' : ℝ≥0),
        (exp (((t : ℝ) - r) • -A) * (Bm * Bmᵀ) * exp (((t' : ℝ) - r) • -Aᵀ)) i j := by
  let : NormedAlgebra ℚ (Matrix n n ℝ) := NormedAlgebra.restrictScalars ℚ ℝ _
  have hcont : ∀ (u : ℝ) (i : n) (k : m),
      Continuous fun r : ℝ => (exp ((u - r) • -A) * Bm) i k := fun u i k => by
    have h : Continuous fun r : ℝ => exp ((u - r) • -A) := exp_continuous.comp (by fun_prop)
    exact (h.matrix_mul continuous_const).matrix_elem i k
  rw [hW.covariance_sum_wienerIntegral hf hg, ← integral_finsetSum _ fun k _ => ?_,
    integral_timeMeasure, ← intervalIntegral.integral_const_mul]
  swap
  · have h1 := (hcont t i k).comp NNReal.continuous_coe
    have h2 := (hcont t' j k).comp NNReal.continuous_coe
    exact ((h1.const_mul _).mul (h2.const_mul _)).memLp_timeMeasure 1 _ |>.integrable le_rfl
  refine intervalIntegral.integral_congr fun r hr => ?_
  rw [uIcc_of_le (NNReal.coe_nonneg _)] at hr
  have htr : (((t' : ℝ) - r) • -Aᵀ) = (((t' : ℝ) - r) • -A)ᵀ := by
    rw [transpose_smul, transpose_neg]
  simp only [Real.coe_toNNReal r hr.1]
  rw [htr, Matrix.exp_transpose, ← Matrix.mul_assoc, Matrix.mul_assoc (_ * Bm), ← transpose_mul,
    Matrix.mul_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [transpose_apply, mul_mul_mul_comm, Real.mul_self_sqrt zero_le_two]

/-- **The covariance from a solution of the Lyapunov equation**: for `t' ≤ t`, the lag factors out
of the one time covariance `C - e^(-t' A) C e^(-t' Aᵀ)`. -/
theorem covariance_langevin_lyapunov (hW : IsPreBrownianVector W P) {A C : Matrix n n ℝ}
    {Bm : Matrix n m ℝ} (hC : A * C + C * Aᵀ = (2 : ℝ) • (Bm * Bmᵀ)) {t t' : ℝ≥0} (ht : t' ≤ t)
    (i j : n) {f : m → Lp ℝ 2 (timeMeasure t)} {g : m → Lp ℝ 2 (timeMeasure t')}
    (hf : ∀ k, f k =ᵐ[timeMeasure t]
      fun s => √2 * (exp (((t : ℝ) - s) • -A) * Bm) i k)
    (hg : ∀ k, g k =ᵐ[timeMeasure t']
      fun s => √2 * (exp (((t' : ℝ) - s) • -A) * Bm) j k) :
    cov[(∑ k, (hW.isPreBrownianReal k).wienerIntegral t (f k) : Lp ℝ 2 P),
      (∑ k, (hW.isPreBrownianReal k).wienerIntegral t' (g k) : Lp ℝ 2 P); P]
      = (exp (((t : ℝ) - t') • -A) *
        (C - exp ((t' : ℝ) • -A) * C * exp ((t' : ℝ) • -Aᵀ))) i j := by
  let : NormedAlgebra ℚ (Matrix n n ℝ) := NormedAlgebra.restrictScalars ℚ ℝ _
  have hcont : Continuous fun r : ℝ =>
      exp (((t : ℝ) - r) • -A) * (Bm * Bmᵀ) * exp (((t' : ℝ) - r) • -Aᵀ) := by
    have h : ∀ (u : ℝ) (M : Matrix n n ℝ), Continuous fun r : ℝ => exp ((u - r) • M) :=
      fun _ _ => exp_continuous.comp (by fun_prop)
    exact ((h _ _).matrix_mul continuous_const).matrix_mul (h _ _)
  have hentry := (entryLinearMap ℝ ℝ i j).toContinuousLinearMap.intervalIntegral_comp_comm
    (hcont.intervalIntegrable (μ := volume) 0 (t' : ℝ))
  simp only [LinearMap.coe_toContinuousLinearMap', entryLinearMap_apply] at hentry
  rw [hW.covariance_langevin A Bm t t' i j hf hg, min_eq_right ht, hentry,
    ← two_smul_intervalIntegral_exp_mul_mul_exp_transpose hC, Matrix.smul_apply, smul_eq_mul]

/-- **The stationary autocovariance** ((H.83) of the thesis): at a fixed lag `τ` the covariance
tends to `e^(-τ A) C` when the drift is stable. -/
theorem tendsto_covariance_langevin (hW : IsPreBrownianVector W P) {A C : Matrix n n ℝ}
    {Bm : Matrix n m ℝ} (hC : A * C + C * Aᵀ = (2 : ℝ) • (Bm * Bmᵀ))
    (hA : Tendsto (fun t : ℝ => exp (t • -A)) atTop (𝓝 0)) (τ : ℝ≥0) (i j : n)
    {f : ∀ t : ℝ≥0, m → Lp ℝ 2 (timeMeasure (t + τ))}
    {g : ∀ t : ℝ≥0, m → Lp ℝ 2 (timeMeasure t)}
    (hf : ∀ t k, f t k =ᵐ[timeMeasure (t + τ)]
      fun s => √2 * (exp ((((t + τ : ℝ≥0) : ℝ) - s) • -A) * Bm) i k)
    (hg : ∀ t k, g t k =ᵐ[timeMeasure t]
      fun s => √2 * (exp (((t : ℝ) - s) • -A) * Bm) j k) :
    Tendsto (fun t =>
      cov[(∑ k, (hW.isPreBrownianReal k).wienerIntegral (t + τ) (f t k) : Lp ℝ 2 P),
        (∑ k, (hW.isPreBrownianReal k).wienerIntegral t (g t k) : Lp ℝ 2 P); P])
      atTop (𝓝 ((exp ((τ : ℝ) • -A) * C) i j)) := by
  have h0 : Tendsto (fun t : ℝ≥0 => exp ((t : ℝ) • -A)) atTop (𝓝 0) :=
    hA.comp (NNReal.tendsto_coe_atTop.2 tendsto_id)
  have hT : Tendsto (fun t : ℝ≥0 => exp ((t : ℝ) • -Aᵀ)) atTop (𝓝 0) := by
    have h : Tendsto (fun t : ℝ≥0 => (exp ((t : ℝ) • -A))ᵀ) atTop (𝓝 (0 : Matrix n n ℝ)ᵀ) :=
      ((continuous_id (X := Matrix n n ℝ)).matrix_transpose.tendsto 0).comp h0
    rw [transpose_zero] at h
    refine h.congr fun t => ?_
    rw [← Matrix.exp_transpose, transpose_smul, transpose_neg]
  have hlim := (tendsto_const_nhds (x := exp ((τ : ℝ) • -A))).mul
    ((tendsto_const_nhds (x := C)).sub ((h0.mul_const C).mul hT))
  rw [zero_mul, zero_mul, sub_zero] at hlim
  have hentry := (((continuous_id (X := Matrix n n ℝ)).matrix_elem i j).tendsto _).comp hlim
  refine hentry.congr fun t => ?_
  rw [hW.covariance_langevin_lyapunov hC le_self_add i j (hf t) (hg t), NNReal.coe_add,
    add_sub_cancel_left]
  rfl

end TauCeti.Probability.IsPreBrownianVector
