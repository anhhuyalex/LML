/-
Copyright (c) 2026 Anh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anh Nguyen
-/
module

import LeanMachineLearning.ForMathlib.Analysis.Normed.Algebra.ExpSylvester
import LeanMachineLearning.ForMathlib.Analysis.Normed.Algebra.MatrixPiCLM
import LeanMachineLearning.ForMathlib.Analysis.ODE.AdditiveForcing
import LeanMachineLearning.ForMathlib.Probability.BrownianMotion.VectorWienerIntegral
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import TauCeti.Probability.BrownianMotion.Integral.ByParts
public import TauCeti.Probability.BrownianMotion.Vector.Basic
public import TauCeti.LinearAlgebra.Matrix.Control.Observability
import TauCeti.Analysis.Matrix.Exponential.Hurwitz
import TauCeti.Analysis.Matrix.Exponential.Lyapunov.Criteria
import TauCeti.LinearAlgebra.Matrix.Control.ObservableLyapunov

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

That this integral solves the equation needs no stochastic Fubini theorem: integration by parts
writes it through the continuous `L²(P)` curve of `W`, where it is the variation of constants
formula for a linear equation with additive forcing.

## Main results

* `TauCeti.Probability.IsPreBrownianVector.langevin_eq_sub_integral`: (H.81) solves the integrated
  form of (H.80).
* `TauCeti.Probability.IsPreBrownianVector.covariance_langevin`: (H.82).
* `TauCeti.Probability.IsPreBrownianVector.covariance_langevin_lyapunov`: if `A C + C Aᵀ` equals
  `2 Bm Bmᵀ` and `t' ≤ t`, the covariance is `e^(-(t - t') A) (C - e^(-t' A) C e^(-t' Aᵀ))`.
* `TauCeti.Probability.IsPreBrownianVector.tendsto_covariance_langevin`: the stationary
  autocovariance `e^(-τ A) C` of (H.83) when `e^(-t A) → 0`.
* `Matrix.tendsto_exp_smul_neg_of_isObservable` and
  `Matrix.tendsto_exp_smul_neg_completeRecipe`: when the samplers of the complete recipe forget
    their
  initial condition.
-/

public section

open MeasureTheory ProbabilityTheory Set NormedSpace Matrix Filter TauCeti.Probability
open scoped NNReal Matrix Topology Matrix.Norms.L2Operator

namespace TauCeti.Probability.IsPreBrownianVector

variable {n m Ω : Type*} [Fintype n] [DecidableEq n] [Fintype m] [MeasurableSpace Ω]
  {P : Measure Ω} {W : m → ℝ≥0 → Ω → ℝ}

omit [Fintype m] in
/-- Integration by parts for one entry of the kernel of (H.81). -/
private lemma wienerIntegral_langevin_kernel {B : ℝ≥0 → Ω → ℝ}
    (hB : IsPreBrownianReal B P)
    (A : Matrix n n ℝ) (Bm : Matrix n m ℝ) (t : ℝ≥0) (i : n) (k : m)
    {f : Lp ℝ 2 (timeMeasure t)}
    (hf : f =ᵐ[timeMeasure t] fun s => √2 * (exp (((t : ℝ) - s) • -A) * Bm) i k) :
    hB.wienerIntegral t f = (√2 * Bm i k) • hB.toL2 t
      - ∫ u in (0 : ℝ)..t,
        (√2 * (exp (((t : ℝ) - u) • -A) * A * Bm) i k) • hB.toL2 u.toNNReal := by
  let : NormedAlgebra ℚ (Matrix n n ℝ) := NormedAlgebra.restrictScalars ℚ ℝ _
  let L : Matrix n n ℝ →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    { toFun := fun M => (M * Bm) i k
      map_add' := fun M N => by simp [Matrix.add_mul]
      map_smul' := fun c M => by simp }
  have hexp : ∀ s : ℝ, HasDerivAt (fun s : ℝ => exp (((t : ℝ) - s) • -A))
      (exp (((t : ℝ) - s) • -A) * A) s := fun s => by
    have h := (hasDerivAt_exp_smul_const (𝕂 := ℝ) (-A) ((t : ℝ) - s)).scomp s
      ((hasDerivAt_id s).const_sub (t : ℝ))
    exact h.congr_deriv (by simp)
  have hd : ∀ s : ℝ, HasDerivAt (fun s : ℝ => √2 * (exp (((t : ℝ) - s) • -A) * Bm) i k)
      (√2 * (exp (((t : ℝ) - s) • -A) * A * Bm) i k) s := fun s =>
    (L.hasFDerivAt.comp_hasDerivAt s (hexp s)).const_mul √2
  have hc : Continuous fun s : ℝ => √2 * (exp (((t : ℝ) - s) • -A) * A * Bm) i k := by
    have h : Continuous fun s : ℝ => exp (((t : ℝ) - s) • -A) := exp_continuous.comp (by fun_prop)
    exact (((h.matrix_mul continuous_const).matrix_mul continuous_const).matrix_elem
      i k).const_mul _
  rw [hB.wienerIntegral_eq_smul_toL2_sub_integral
    (continuous_iff_continuousAt.2 fun s => (hd s).continuousAt).continuousOn (fun s _ => hd s)
    (hc.intervalIntegrable _ _) hf]
  simp only [sub_self, zero_smul, exp_zero, Matrix.one_mul]

/-- The Wiener integrals of (H.81) are the variation of constants solution driven by `W`. -/
private lemma eq_add_integral_exp_of_wienerIntegral (hW : IsPreBrownianVector W P)
    (A : Matrix n n ℝ) (Bm : Matrix n m ℝ) {f : ∀ u : ℝ≥0, n → m → Lp ℝ 2 (timeMeasure u)}
    (hf : ∀ u i k, f u i k =ᵐ[timeMeasure u]
      fun s => √2 * (exp (((u : ℝ) - s) • -A) * Bm) i k)
    {x : ℝ≥0 → n → Lp ℝ 2 P}
    (hx : ∀ u i, x u i = ∑ k, (hW.isPreBrownianReal k).wienerIntegral u (f u i k))
    {w : ℝ → n → Lp ℝ 2 P}
    (hw : w = fun u i => ∑ k, (√2 * Bm i k) • (hW.isPreBrownianReal k).toL2 u.toNNReal)
    (hwc : Continuous w) (u : ℝ≥0) :
    x u = w u + ∫ s in (0 : ℝ)..u, exp ((u - s) • piCLMAlgHom (F := Lp ℝ 2 P) (-A))
      (piCLMAlgHom (F := Lp ℝ 2 P) (-A) (w s)) := by
  let : NormedAlgebra ℚ (Matrix n n ℝ) := NormedAlgebra.restrictScalars ℚ ℝ _
  set ρ : Matrix n n ℝ →ₐ[ℝ] ((n → Lp ℝ 2 P) →L[ℝ] (n → Lp ℝ 2 P)) := piCLMAlgHom with hρ
  have hρc : Continuous ρ := ρ.toLinearMap.continuous_of_finiteDimensional
  let : NormedAlgebra ℚ ((n → Lp ℝ 2 P) →L[ℝ] (n → Lp ℝ 2 P)) :=
    NormedAlgebra.restrictScalars ℚ ℝ _
  ext1 j
  have hc : Continuous fun s : ℝ => exp (((u : ℝ) - s) • ρ (-A)) (ρ (-A) (w s)) := by
    have h : Continuous fun s : ℝ => exp (((u : ℝ) - s) • ρ (-A)) :=
      exp_continuous.comp (by fun_prop)
    exact h.clm_apply ((ρ (-A)).continuous.comp hwc)
  have hpt : ∀ s : ℝ, exp (((u : ℝ) - s) • ρ (-A)) (ρ (-A) (w s)) j
      = -∑ k, (√2 * (exp (((u : ℝ) - s) • -A) * A * Bm) j k)
        • (hW.isPreBrownianReal k).toL2 s.toNNReal := fun s => by
    rw [← map_smul, ← map_exp ρ hρc, ← ContinuousLinearMap.comp_apply,
      ← ContinuousLinearMap.mul_def]
    rw [← map_mul, hρ, piCLMAlgHom_apply]
    simp only [hw, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.sum_smul, ← neg_smul]
    congr 1
    calc _ = √2 * (exp (((u : ℝ) - s) • -A) * -A * Bm) j k := by
          rw [Matrix.mul_apply, Finset.mul_sum]
          exact Finset.sum_congr rfl fun l _ => by ring
      _ = _ := by rw [Matrix.mul_neg, Matrix.neg_mul, Matrix.neg_apply, mul_neg]
  have hint : ∀ k, IntervalIntegrable (fun s => (√2 * (exp (((u : ℝ) - s) • -A) * A * Bm) j k)
      • (hW.isPreBrownianReal k).toL2 s.toNNReal) volume 0 u := fun k => by
    have h : Continuous fun s : ℝ => exp (((u : ℝ) - s) • -A) := exp_continuous.comp (by fun_prop)
    exact (((((h.matrix_mul continuous_const).matrix_mul continuous_const).matrix_elem j
      k).const_mul _).smul (hW.isPreBrownianReal k).continuous_toL2_toNNReal).intervalIntegrable
      _ _
  have hcomp := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : n => Lp ℝ 2 P)
    j).intervalIntegral_comp_comm (hc.intervalIntegrable (μ := volume) 0 (u : ℝ))
  simp only [ContinuousLinearMap.proj_apply] at hcomp
  simp only [Pi.add_apply, ← hcomp, intervalIntegral.integral_congr fun s _ => hpt s,
    intervalIntegral.integral_neg, intervalIntegral.integral_finsetSum fun k _ => hint k, hx,
    ← sub_eq_add_neg]
  simp only [hw, Real.toNNReal_coe, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun k _ =>
    wienerIntegral_langevin_kernel (hW.isPreBrownianReal k) A Bm u j k (hf u j k)

/-- **The linear Langevin process solves its equation** ((H.80)-(H.81) of the thesis): the Wiener
integrals `x u i = √2 ∑ k, ∫₀ᵘ (e^(-(u - s) A) Bm) i k dW k s` satisfy, in `L²(P)`,
`x t i = √2 ∑ k, Bm i k W k t - ∫₀ᵗ ∑ j, A i j x u j du`. -/
theorem langevin_eq_sub_integral (hW : IsPreBrownianVector W P) (A : Matrix n n ℝ)
    (Bm : Matrix n m ℝ) {f : ∀ u : ℝ≥0, n → m → Lp ℝ 2 (timeMeasure u)}
    (hf : ∀ u i k, f u i k =ᵐ[timeMeasure u]
      fun s => √2 * (exp (((u : ℝ) - s) • -A) * Bm) i k)
    {x : ℝ≥0 → n → Lp ℝ 2 P}
    (hx : ∀ u i, x u i = ∑ k, (hW.isPreBrownianReal k).wienerIntegral u (f u i k))
    (t : ℝ≥0) (i : n) :
    x t i = (∑ k, (√2 * Bm i k) • (hW.isPreBrownianReal k).toL2 t)
      - ∫ u in (0 : ℝ)..t, ∑ j, A i j • x u.toNNReal j := by
  set w : ℝ → n → Lp ℝ 2 P := fun u i =>
    ∑ k, (√2 * Bm i k) • (hW.isPreBrownianReal k).toL2 u.toNNReal with hw
  have hwc : Continuous w := continuous_pi fun i => continuous_finsetSum _ fun k _ =>
    (continuous_const_smul _).comp (hW.isPreBrownianReal k).continuous_toL2_toNNReal
  set ρ : Matrix n n ℝ →ₐ[ℝ] ((n → Lp ℝ 2 P) →L[ℝ] (n → Lp ℝ 2 P)) := piCLMAlgHom with hρ
  have hker : ∀ u : ℝ≥0, x u = w u + ∫ s in (0 : ℝ)..u, exp ((u - s) • ρ (-A)) (ρ (-A) (w s)) :=
    eq_add_integral_exp_of_wienerIntegral hW A Bm hf hx hw hwc
  let : NormedAlgebra ℚ ((n → Lp ℝ 2 P) →L[ℝ] (n → Lp ℝ 2 P)) :=
    NormedAlgebra.restrictScalars ℚ ℝ _
  have h := (ρ (-A)).add_integral_exp_smul_eq_add_integral hwc (x := fun u => x u.toNNReal)
    t.coe_nonneg fun u hu => by
      rw [hker, Real.coe_toNNReal u hu.1]
  simp only [Real.toNNReal_coe] at h
  have hq : Continuous fun u : ℝ =>
      w u + ∫ s in (0 : ℝ)..u, exp ((u - s) • ρ (-A)) (ρ (-A) (w s)) := by
    refine hwc.add (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      ?_ continuous_id)
    have h : Continuous fun p : ℝ × ℝ => exp ((p.1 - p.2) • ρ (-A)) :=
      exp_continuous.comp (by fun_prop)
    exact h.clm_apply ((ρ (-A)).continuous.comp (hwc.comp continuous_snd))
  have hi : IntervalIntegrable (fun u : ℝ => ρ (-A) (x u.toNNReal)) volume 0 t := by
    refine (((ρ (-A)).continuous.comp hq).intervalIntegrable _ _).congr fun u hu => ?_
    rw [uIoc_of_le t.coe_nonneg] at hu
    rw [Function.comp_apply, hker, Real.coe_toNNReal u hu.1.le]
  have hcomp := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : n => Lp ℝ 2 P)
    i).intervalIntegral_comp_comm hi
  simp only [ContinuousLinearMap.proj_apply] at hcomp
  simp only [h, Pi.add_apply, ← hcomp, sub_eq_add_neg, ← intervalIntegral.integral_neg]
  simp only [hw, hρ, piCLMAlgHom_apply, Matrix.neg_apply, neg_smul, Finset.sum_neg_distrib,
    Real.toNNReal_coe]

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
  rw [htr, Matrix.exp_transpose, ← Matrix.mul_assoc, Matrix.mul_assoc (_ * Bm)]
  rw [← transpose_mul, Matrix.mul_apply, Finset.mul_sum]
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
  simp only [hW.covariance_langevin A Bm t t' i j hf hg, min_eq_right ht, hentry,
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

namespace Matrix

variable {n p : Type*} [Fintype n] [DecidableEq n] [Fintype p]

/-- **A linear sampler forgets its initial condition** when the stationary covariance `C` is
  positive
definite, `A C + C Aᵀ = Cmᵀ Cm`, and the pair `(-Aᵀ, Cm)` is observable: `e^(-t A) → 0`. The noise
`Cm` may be degenerate. -/
theorem tendsto_exp_smul_neg_of_isObservable {A C : Matrix n n ℝ} {Cm : Matrix p n ℝ}
    (hC : C.PosDef) (h : A * C + C * Aᵀ = Cmᵀ * Cm) (hobs : IsObservable (-Aᵀ) Cm) :
    Tendsto (fun t : ℝ => NormedSpace.exp (t • -A)) atTop (𝓝 0) := by
  have hH : (-Aᵀ).IsHurwitz := by
    refine hobs.isHurwitz_of_lyapunov hC.posSemidef ?_
    have h0 : (-Aᵀ)ᵀ * C + C * -Aᵀ + Cmᵀ * Cm = 0 := by
      simp only [transpose_neg, transpose_transpose, neg_mul, mul_neg, ← h]
      abel
    rw [h0, neg_zero]
    exact PosSemidef.zero
  rw [← transpose_neg, isHurwitz_transpose] at hH
  exact hH.tendsto_exp

/-- **The sampler of the complete recipe with constant matrices converges** for a positive definite
diffusion matrix `D`: with drift `-(D + S) Σ⁻¹`, `S` antisymmetric and `Σ` positive definite,
`e^(-t (D + S) Σ⁻¹) → 0`. Positive semidefinite `D` is not enough, for instance `D = S = 0`. -/
theorem tendsto_exp_smul_neg_completeRecipe {Sig D S : Matrix n n ℝ} (hSig : Sig.PosDef)
    (hD : D.PosDef) (hS : Sᵀ = -S) :
    Tendsto (fun t : ℝ => NormedSpace.exp (t • -((D + S) * Sig⁻¹))) atTop (𝓝 0) := by
  set A := (D + S) * Sig⁻¹ with hA
  have hSigT : Sigᵀ = Sig := by simpa using hSig.isHermitian.eq
  have hDT : Dᵀ = D := by simpa using hD.isHermitian.eq
  have hdet : IsUnit Sig.det := (isUnit_iff_isUnit_det _).1 hSig.isUnit
  have h1 : A * Sig = D + S := by rw [hA, mul_assoc, nonsing_inv_mul _ hdet, mul_one]
  have h2 : Sig * Aᵀ = D - S := by
    have := congrArg transpose h1
    simpa only [transpose_mul, transpose_add, hSigT, hDT, hS, ← sub_eq_add_neg] using this
  have hH : (-Aᵀ).IsHurwitz := by
    refine (isHurwitz_iff_exists_posDef_and_neg_lyapunov_posDef _).2 ⟨Sig, hSig, ?_⟩
    have h0 : -((-Aᵀ)ᵀ * Sig + Sig * -Aᵀ) = D + D := by
      simp only [transpose_neg, transpose_transpose, neg_mul, mul_neg, h1, h2]
      abel
    rw [h0]
    exact hD.add hD
  rw [← transpose_neg, isHurwitz_transpose] at hH
  exact hH.tendsto_exp

end Matrix
