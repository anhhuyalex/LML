/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Moment.CauchySchwarz
import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaConfined
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.GaussianPoincare
import LeanMachineLearning.ForMathlib.Probability.Moments.LogConcave.QuadraticObservables
import LeanMachineLearning.ForMathlib.MeasureTheory.Function.AEStronglyMeasurableDeriv
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.MeasurePreservingSymmetry
import TauCeti.Probability.Moments.Variance
public import Mathlib.MeasureTheory.Measure.Tilted
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
import LeanMachineLearning.ForMathlib.Analysis.Calculus.PointwiseLipschitz

/-!
# Concentration of observables for a random log-concave measure

The disorder `ω` is a standard Gaussian vector, and the random measure `G ω` has a density
proportional to `exp (e ω x)` with respect to a Haar measure. The energy has a derivative
`X ω v x` in the disorder in each direction `v`. For an observable `Ψ` of finitely many replicas,
the derivative of `⟨Ψ⟩` in the direction `v` is the covariance of `Ψ` and `∑ i, X ω v (x i)`. Hence
a bound `Var (X ω v) ≤ V ω ‖v‖²` under `G ω` and the Gaussian Poincaré inequality give

`𝔼 ⟨(Ψ - 𝔼 ⟨Ψ⟩)²⟩ ≤ 𝔼 [(1 + n V) Var Ψ]`,

where `n` is the number of replicas and `Var Ψ` is the variance under the Gibbs measure.

If the energy is `2 κ`-strongly concave, then the variances of `‖A x‖²` and `⟪A x, A y⟫` are at most
`2 a² / κ` and `a² / κ` times `⟨‖A x‖²⟩`, where `A` is linear with `‖A x‖ ≤ a ‖x‖`. For
`a² = 1 / N` this is the concentration of the self-overlap and of the overlap at the rate `1 / N`.
If `V` is bounded by a constant, then the only moment in the bound is `𝔼 ⟨‖A x‖²⟩`.

## Main results

* `ProbabilityTheory.memLp_and_variance_stdGaussian_le_of_hasDerivAt_line`: the Gaussian Poincaré
  inequality for a function with derivatives along lines.
* `ProbabilityTheory.abs_covariance_sum_pi_le`: the covariance with a sum over replicas.
* `ProbabilityTheory.integral_integral_pi_tilted_sub_sq_le`: the bound for a general observable.
* `ProbabilityTheory.integral_integral_norm_sq_tilted_sub_sq_le` and
  `ProbabilityTheory.integral_integral_inner_tilted_sub_sq_le`: the two quadratic observables.
-/

public section

open MeasureTheory Filter Set
open scoped RealInnerProductSpace Topology

namespace MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] {R : Type*} [Fintype R]

/-- **Continuity of a replica average in a parameter.** The confinement of the energy may depend
continuously on the parameter. -/
theorem continuous_integral_pi_tilted_of_confining {T W : Type*} [TopologicalSpace T]
    [FirstCountableTopology T] [NormedAddCommGroup W] [NormedSpace ℝ W] {κ : ℝ} (hκ : 0 < κ)
    {e : T → E → ℝ} (he : ∀ t, Measurable (e t)) {A B : T → ℝ} (hA : Continuous A)
    (hB : Continuous B) (hconf : ∀ t x, e t x ≤ A t + B t * ‖x‖ - κ * ‖x‖ ^ 2)
    (hec : ∀ x, Continuous fun t => e t x) {Ψ : (R → E) → W}
    (hΨ : AEStronglyMeasurable Ψ (Measure.pi fun _ : R => μ)) {C : ℝ} {m : ℕ}
    (hΨb : ∀ σ, ‖Ψ σ‖ ≤ C * ∏ i, (1 + ‖σ i‖) ^ m) :
    Continuous fun t => ∫ σ, Ψ σ ∂(Measure.pi fun _ : R => μ.tilted (e t)) := by
  refine continuous_iff_continuousAt.2 fun t => ?_
  have hs : {r | A r < A t + 1} ∩ {r | B r < B t + 1} ∈ 𝓝 t :=
    inter_mem (hA.continuousAt.eventually_lt_const (lt_add_one _))
      (hB.continuousAt.eventually_lt_const (lt_add_one _))
  refine (continuousOn_integral_pi_tilted_of_confining (Ψ := fun _ => Ψ) hκ (A := A t + 1)
    (B := B t + 1) (fun r _ => he r) (fun r hr x => (hconf r x).trans ?_)
    (fun x => (hec x).continuousOn) (fun _ _ => hΨ) (fun _ _ => hΨb)
    fun _ => continuousOn_const).continuousAt hs
  have h1 : A r < A t + 1 := hr.1
  have h2 : B r < B t + 1 := hr.2
  have h2 := mul_le_mul_of_nonneg_right h2.le (norm_nonneg x)
  linarith only [h1, h2]

open ProbabilityTheory in
/-- **Continuity of the variance of a replica observable in a parameter.** -/
theorem continuous_variance_pi_tilted_of_confining {T : Type*} [TopologicalSpace T]
    [FirstCountableTopology T] {R : Type*} [Fintype R] {κ : ℝ} (hκ : 0 < κ)
    {e : T → E → ℝ} (he : ∀ t, Measurable (e t)) {A B : T → ℝ} (hA : Continuous A)
    (hB : Continuous B) (hconf : ∀ t x, e t x ≤ A t + B t * ‖x‖ - κ * ‖x‖ ^ 2)
    (hec : ∀ x, Continuous fun t => e t x) {Ψ : (R → E) → ℝ} (hΨ : Measurable Ψ) {C : ℝ} {m : ℕ}
    (hΨb : ∀ σ, |Ψ σ| ≤ C * ∏ i, (1 + ‖σ i‖) ^ m) :
    Continuous fun t => Var[Ψ; Measure.pi fun _ : R => μ.tilted (e t)] := by
  have hG (t : T) : IsProbabilityMeasure (μ.tilted (e t)) := isProbabilityMeasure_tilted
    (integrable_exp_of_confining hκ (he t).aestronglyMeasurable (hconf t))
  have h0 := continuous_integral_pi_tilted_of_confining (μ := μ) hκ he hA hB hconf hec
    hΨ.aestronglyMeasurable hΨb
  have h1 := continuous_integral_pi_tilted_of_confining (μ := μ) hκ he hA hB hconf hec (C := C ^ 2)
    (m := m * 2) (hΨ.pow_const 2).aestronglyMeasurable fun σ => by
      rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
      refine (pow_le_pow_left₀ (abs_nonneg _) (hΨb σ) 2).trans_eq ?_
      simp only [mul_pow, ← Finset.prod_pow, pow_mul]
  refine (h1.sub (h0.pow 2)).congr fun t => ?_
  exact (variance_eq_sub (memLp_pi_tilted_of_confining hκ (he t).aestronglyMeasurable (hconf t)
    hΨ.aestronglyMeasurable hΨb 2)).symm

/-- **Continuity of a Gibbs average in a parameter:** the case of one replica. -/
theorem continuous_integral_tilted_of_confining {T W : Type*} [TopologicalSpace T]
    [FirstCountableTopology T] [NormedAddCommGroup W] [NormedSpace ℝ W] {κ : ℝ} (hκ : 0 < κ)
    {e : T → E → ℝ} (he : ∀ t, Measurable (e t)) {A B : T → ℝ} (hA : Continuous A)
    (hB : Continuous B) (hconf : ∀ t x, e t x ≤ A t + B t * ‖x‖ - κ * ‖x‖ ^ 2)
    (hec : ∀ x, Continuous fun t => e t x) {f : E → W} (hf : Continuous f) {C : ℝ} {m : ℕ}
    (hfb : ∀ x, ‖f x‖ ≤ C * (1 + ‖x‖) ^ m) :
    Continuous fun t => ∫ x, f x ∂(μ.tilted (e t)) := by
  have h := continuous_integral_pi_tilted_of_confining (R := Fin 1) (μ := μ) hκ he hA hB hconf hec
    (Ψ := fun σ => f (σ 0)) (hf.comp (continuous_apply 0)).aestronglyMeasurable
    (fun σ => by simpa only [Fin.prod_univ_one] using hfb (σ 0))
  refine h.congr fun t => ?_
  have : IsProbabilityMeasure (μ.tilted (e t)) := isProbabilityMeasure_tilted
    (integrable_exp_of_confining hκ (he t).aestronglyMeasurable (hconf t))
  exact (measurePreserving_eval (fun _ : Fin 1 => μ.tilted (e t))
    0).integral_comp_of_aestronglyMeasurable hf.aestronglyMeasurable

/-- The squared norm of a linear image of a confined point is integrable. -/
theorem integrable_norm_sq_tilted_of_confining {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {κ : ℝ} (hκ : 0 < κ) {e : E → ℝ} (he : AEStronglyMeasurable e μ) {A B : ℝ}
    (hconf : ∀ x, e x ≤ A + B * ‖x‖ - κ * ‖x‖ ^ 2) (S : E →L[ℝ] F) :
    Integrable (fun x => ‖S x‖ ^ 2) (μ.tilted e) :=
  (memLp_of_poly_bound_of_confining hκ he hconf S.continuous.aestronglyMeasurable (C := ‖S‖)
    (m := 1) (fun x => by
      rw [pow_one]
      exact S.le_of_opNorm_le_of_le le_rfl (by linarith only)) 2).norm.integrable_sq

end MeasureTheory

namespace ProbabilityTheory

variable {D : Type*} [NormedAddCommGroup D] [InnerProductSpace ℝ D] [FiniteDimensional ℝ D]
  [MeasurableSpace D] [BorelSpace D]

/-- **Gaussian Poincaré inequality for a function with derivatives along lines.** If `f` has a
derivative of absolute value at most `B x ‖v‖` along each line `t ↦ x + t v`, with `B` continuous
and square integrable, then `Var f ≤ 𝔼 B²`. -/
theorem memLp_and_variance_stdGaussian_le_of_hasDerivAt_line {f B : D → ℝ} (hB : Continuous B)
    (hB0 : ∀ x, 0 ≤ B x)
    (h : ∀ x v, ∃ d, HasDerivAt (fun t : ℝ => f (x + t • v)) d 0 ∧ |d| ≤ B x * ‖v‖)
    (hi : Integrable (fun x => B x ^ 2) (stdGaussian D)) :
    MemLp f 2 (stdGaussian D) ∧ Var[f; stdGaussian D] ≤ ∫ x, B x ^ 2 ∂stdGaussian D := by
  obtain ⟨h1, h2⟩ := locallyLipschitz_and_norm_fderiv_le_of_hasDerivAt_line (f := f) hB hB0 h
  have h3 (x : D) : ‖fderiv ℝ f x‖ ^ 2 ≤ B x ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (h2 x) 2
  have h4 : Integrable (fun x => ‖fderiv ℝ f x‖ ^ 2) (stdGaussian D) :=
    hi.mono' ((measurable_fderiv ℝ f).norm.pow_const 2).aestronglyMeasurable
      (.of_forall fun x => (Real.norm_of_nonneg (sq_nonneg _)).trans_le (h3 x))
  exact (memLp_and_variance_le_integral_norm_fderiv_sq_stdGaussian h1 h4).imp_right
    fun h => h.trans (integral_mono h4 hi h3)

/-- **Covariance with a sum over replicas:** `|cov (Ψ, ∑ i, X (σ i))| ≤ √(n Var X Var Ψ)` under
the product of `n` copies of a probability measure. -/
theorem abs_covariance_sum_pi_le {α R : Type*} [MeasurableSpace α] [Fintype R] {ν : Measure α}
    [IsProbabilityMeasure ν] {Ψ : (R → α) → ℝ} (hΨ : MemLp Ψ 2 (Measure.pi fun _ : R => ν))
    {X : α → ℝ} (hX : MemLp X 2 ν) :
    |cov[Ψ, fun σ => ∑ i, X (σ i); Measure.pi fun _ : R => ν]| ≤
      √(Fintype.card R * Var[X; ν] * Var[Ψ; Measure.pi fun _ : R => ν]) := by
  have h3 : MemLp (fun σ : R → α => ∑ i, X (σ i)) 2 (Measure.pi fun _ : R => ν) :=
    memLp_finsetSum _ fun i _ =>
      hX.comp_measurePreserving (measurePreserving_eval (fun _ : R => ν) i)
  have h4 : Var[fun σ : R → α => ∑ i, X (σ i); Measure.pi fun _ : R => ν] =
      Fintype.card R * Var[X; ν] := by
    have h := variance_sum_pi (X := fun _ : R => X) fun _ => hX
    simpa [Finset.sum_fn] using h
  refine (abs_covariance_le_sqrt_variance_mul_sqrt_variance hΨ h3).trans_eq ?_
  rw [← Real.sqrt_mul (variance_nonneg _ _), h4, mul_comm]

/-- The conditional variance `w` and the variance of the conditional mean `f` together. -/
private theorem integral_add_sub_integral_sq_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {f w g W : Ω → ℝ} (hf : MemLp f 2 P) (hv : Var[f; P] ≤ ∫ ω, g ω ∂P)
    (hw : Integrable w P) (hg : Integrable g P) (hW : Integrable W P)
    (hle : ∀ ω, w ω + g ω ≤ W ω) :
    Integrable (fun ω => w ω + (f ω - ∫ x, f x ∂P) ^ 2) P ∧
      ∫ ω, w ω + (f ω - ∫ x, f x ∂P) ^ 2 ∂P ≤ ∫ ω, W ω ∂P := by
  have h1 : Integrable (fun ω => (f ω - ∫ x, f x ∂P) ^ 2) P :=
    (hf.sub (memLp_const _)).integrable_sq
  refine ⟨hw.add h1, ?_⟩
  rw [integral_add hw h1, ← variance_eq_integral hf.aestronglyMeasurable.aemeasurable]
  refine (add_le_add le_rfl hv).trans ?_
  rw [← integral_add hw hg]
  exact integral_mono (hw.add hg) hW hle

section Energy

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] {R : Type*} [Fintype R]
  {κ : ℝ} {e : D → E → ℝ} {X : D → D → E → ℝ} {A B L V W : D → ℝ} {n : ℕ}

omit [FiniteDimensional ℝ D] [MeasurableSpace D] [BorelSpace D] in
/-- The derivative of a replica average along a line of the disorder. -/
theorem hasDerivAt_integral_pi_tilted_line (hκ : 0 < κ) (he : ∀ ω, Measurable (e ω))
    (hA : Continuous A) (hB : Continuous B) (hL : Continuous L)
    (hconf : ∀ ω x, e ω x ≤ A ω + B ω * ‖x‖ - κ * ‖x‖ ^ 2)
    (hd : ∀ ω v x, HasDerivAt (fun t : ℝ => e (ω + t • v) x) (X ω v x) 0)
    (hXb : ∀ ω v x, |X ω v x| ≤ L ω * ‖v‖ * (1 + ‖x‖) ^ n)
    {Ψ : (R → E) → ℝ} (hΨ : Measurable Ψ) {C : ℝ} {m : ℕ}
    (hΨb : ∀ σ, |Ψ σ| ≤ C * ∏ i, (1 + ‖σ i‖) ^ m) (ω v : D) :
    HasDerivAt (fun t : ℝ => ∫ σ, Ψ σ ∂(Measure.pi fun _ : R => μ.tilted (e (ω + t • v))))
      cov[Ψ, fun σ => ∑ i, X ω v (σ i); Measure.pi fun _ : R => μ.tilted (e ω)] 0 := by
  have hc : Continuous fun t : ℝ => ω + t • v := by fun_prop
  have h0 : ω + (0 : ℝ) • v = ω := by simp
  have hev {J : D → ℝ} (hJ : Continuous J) : ∀ᶠ t in 𝓝 (0 : ℝ), J (ω + t • v) < J ω + 1 := by
    refine (hJ.comp hc).continuousAt.eventually_lt_const ?_
    simp only [Function.comp_apply, h0]
    exact lt_add_one _
  have hs := (hev hA).and ((hev hB).and (hev hL))
  have hC : 0 ≤ C := by
    have h := (abs_nonneg _).trans (hΨb 0)
    simpa using h
  have key := hasDerivAt_integral_pi_tilted_of_confining (μ := μ) (R := R) hκ
    (e := fun t => e (ω + t • v)) (e' := fun t => X (ω + t • v) v) hs (fun t _ => he _)
    (A := A ω + 1) (B := B ω + 1) (L := (L ω + 1) * ‖v‖) (n := n)
    (fun t ht x => (hconf _ x).trans ?_) (fun t ht x => (hXb _ v x).trans ?_) (fun x t _ => ?_)
    (Ψ := fun _ => Ψ) (Ψ' := fun _ _ => 0) (fun _ _ => hΨ) (fun _ _ => hΨb)
    (fun _ _ σ => by rw [abs_zero]; positivity) (fun σ t _ => hasDerivAt_const _ _)
  · simp only [h0, integral_zero, zero_add] at key
    have hi := integrable_exp_of_confining hκ (he ω).aestronglyMeasurable (hconf ω) (μ := μ)
    have := isProbabilityMeasure_tilted hi
    have h1 : MemLp Ψ 2 (Measure.pi fun _ : R => μ.tilted (e ω)) := memLp_pi_tilted_of_confining hκ
      (he ω).aestronglyMeasurable (hconf ω) hΨ.aestronglyMeasurable hΨb 2
    have hX : Measurable (X ω v) := measurable_of_hasDerivAt_param_of_eventually
      (G := fun x t => e (ω + t • v) x) (hd ω v) (.of_forall fun _ => he _)
    have h2 : MemLp (X ω v) 2 (μ.tilted (e ω)) := memLp_of_poly_bound_of_confining hκ
      (he ω).aestronglyMeasurable (hconf ω) hX.aestronglyMeasurable (hXb ω v) 2
    have h3 : MemLp (fun σ : R → E => ∑ i, X ω v (σ i)) 2
        (Measure.pi fun _ : R => μ.tilted (e ω)) :=
      memLp_finsetSum _ fun i _ => h2.comp_measurePreserving
        (measurePreserving_eval (fun _ : R => μ.tilted (e ω)) i)
    rwa [covariance_eq_sub h1 h3]
  · have h1 := mul_le_mul_of_nonneg_right ht.2.1.le (norm_nonneg x)
    linarith only [h1, ht.1]
  · exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right ht.2.2.le (norm_nonneg v)) (by positivity)
  · have h1 := hd (ω + t • v) v x
    rw [← sub_self t] at h1
    refine (h1.comp_sub_const t t).congr_of_eventuallyEq (.of_forall fun s => ?_)
    simp only [add_assoc, ← add_smul, add_sub_cancel]

/-- **Fluctuations of an observable for a random Gibbs measure.** The energy is confined and has
derivatives `X ω v` along lines of the Gaussian disorder, with `Var (X ω v) ≤ V ω ‖v‖²` under the
Gibbs measure. If `Ψ` is an observable of `n` replicas with `Var Ψ ≤ W ω` under the Gibbs measure,
then `𝔼 ⟨(Ψ - 𝔼 ⟨Ψ⟩)²⟩ ≤ 𝔼 [(1 + n V) W]`. -/
theorem integral_integral_pi_tilted_sub_sq_le (hκ : 0 < κ) (he : ∀ ω, Measurable (e ω))
    (hA : Continuous A) (hB : Continuous B) (hL : Continuous L) (hV : Continuous V)
    (hL0 : ∀ ω, 0 ≤ L ω) (hV0 : ∀ ω, 0 ≤ V ω)
    (hconf : ∀ ω x, e ω x ≤ A ω + B ω * ‖x‖ - κ * ‖x‖ ^ 2)
    (hd : ∀ ω v x, HasDerivAt (fun t : ℝ => e (ω + t • v) x) (X ω v x) 0)
    (hXb : ∀ ω v x, |X ω v x| ≤ L ω * ‖v‖ * (1 + ‖x‖) ^ n)
    (hXV : ∀ ω v, Var[X ω v; μ.tilted (e ω)] ≤ V ω * ‖v‖ ^ 2)
    {Ψ : (R → E) → ℝ} (hΨ : Measurable Ψ) {C : ℝ} {m : ℕ}
    (hΨb : ∀ σ, |Ψ σ| ≤ C * ∏ i, (1 + ‖σ i‖) ^ m)
    (hW : ∀ ω, Var[Ψ; Measure.pi fun _ : R => μ.tilted (e ω)] ≤ W ω)
    (hi : Integrable (fun ω => (1 + Fintype.card R * V ω) * W ω) (stdGaussian D)) {c : ℝ}
    (hc : c = ∫ ω, ∫ σ, Ψ σ ∂(Measure.pi fun _ : R => μ.tilted (e ω)) ∂stdGaussian D) :
    Integrable (fun ω => ∫ σ, (Ψ σ - c) ^ 2 ∂(Measure.pi fun _ : R => μ.tilted (e ω)))
        (stdGaussian D) ∧
      ∫ ω, ∫ σ, (Ψ σ - c) ^ 2 ∂(Measure.pi fun _ : R => μ.tilted (e ω)) ∂stdGaussian D ≤
        ∫ ω, (1 + Fintype.card R * V ω) * W ω ∂stdGaussian D := by
  set P : D → Measure (R → E) := fun ω => Measure.pi fun _ : R => μ.tilted (e ω)
  have hG (ω : D) : IsProbabilityMeasure (μ.tilted (e ω)) := isProbabilityMeasure_tilted
    (integrable_exp_of_confining hκ (he ω).aestronglyMeasurable (hconf ω))
  have hec (x : E) : Continuous fun ω => e ω x :=
    (locallyLipschitz_and_norm_fderiv_le_of_hasDerivAt_line (B := fun ω => L ω * (1 + ‖x‖) ^ n)
      (by fun_prop) (fun ω => mul_nonneg (hL0 ω) (by positivity)) fun ω v =>
        ⟨_, hd ω v x, (hXb ω v x).trans_eq (by ring)⟩).1.continuous
  have hΨ2 (ω : D) : MemLp Ψ 2 (P ω) := memLp_pi_tilted_of_confining hκ
    (he ω).aestronglyMeasurable (hconf ω) hΨ.aestronglyMeasurable hΨb 2
  have hmean : Continuous fun ω => ∫ σ, Ψ σ ∂P ω :=
    continuous_integral_pi_tilted_of_confining hκ he hA hB hconf hec hΨ.aestronglyMeasurable hΨb
  have hvar : Continuous fun ω => Var[Ψ; P ω] :=
    continuous_variance_pi_tilted_of_confining hκ he hA hB hconf hec hΨ hΨb
  have hV1 (ω : D) : 0 ≤ Fintype.card R * V ω := mul_nonneg (Nat.cast_nonneg _) (hV0 ω)
  have hv0 (ω : D) : 0 ≤ Fintype.card R * V ω * Var[Ψ; P ω] :=
    mul_nonneg (hV1 ω) (variance_nonneg _ _)
  have hW0 (ω : D) := mul_le_mul_of_nonneg_left (hW ω) (hV1 ω)
  have hi1 : Integrable (fun ω => Var[Ψ; P ω]) (stdGaussian D) :=
    hi.mono' hvar.aestronglyMeasurable (.of_forall fun ω => by
      rw [Real.norm_of_nonneg (variance_nonneg _ _)]
      linarith only [hv0 ω, hW ω, hW0 ω])
  have hi2 : Integrable (fun ω => Fintype.card R * V ω * Var[Ψ; P ω]) (stdGaussian D) :=
    hi.mono' (by fun_prop) (.of_forall fun ω => by
      rw [Real.norm_of_nonneg (hv0 ω)]
      linarith only [variance_nonneg Ψ (P ω), hW ω, hW0 ω])
  have hcov (ω v : D) : |cov[Ψ, fun σ => ∑ i, X ω v (σ i); P ω]| ≤
      √(Fintype.card R * V ω * Var[Ψ; P ω]) * ‖v‖ := by
    have hX : Measurable (X ω v) := measurable_of_hasDerivAt_param_of_eventually
      (G := fun x t => e (ω + t • v) x) (hd ω v) (.of_forall fun _ => he _)
    have h2 : MemLp (X ω v) 2 (μ.tilted (e ω)) := memLp_of_poly_bound_of_confining hκ
      (he ω).aestronglyMeasurable (hconf ω) hX.aestronglyMeasurable (hXb ω v) 2
    rw [← Real.sqrt_sq (norm_nonneg v), ← Real.sqrt_mul (hv0 ω)]
    refine (abs_covariance_sum_pi_le (hΨ2 ω) h2).trans (Real.sqrt_le_sqrt ?_)
    have h5 := mul_le_mul_of_nonneg_left (hXV ω v)
      (mul_nonneg (variance_nonneg Ψ (P ω)) (Nat.cast_nonneg (α := ℝ) (Fintype.card R)))
    linarith only [h5]
  obtain ⟨hm, hv⟩ := memLp_and_variance_stdGaussian_le_of_hasDerivAt_line
    (f := fun ω => ∫ σ, Ψ σ ∂P ω) (B := fun ω => √(Fintype.card R * V ω * Var[Ψ; P ω]))
    (by fun_prop) (fun _ => Real.sqrt_nonneg _)
    (fun ω v => ⟨_, hasDerivAt_integral_pi_tilted_line hκ he hA hB hL hconf hd hXb hΨ hΨb ω v,
      hcov ω v⟩) (by simpa only [Real.sq_sqrt (hv0 _)] using hi2)
  simp only [Real.sq_sqrt (hv0 _)] at hv
  have h (ω : D) : ∫ σ, (Ψ σ - c) ^ 2 ∂(Measure.pi fun _ : R => μ.tilted (e ω)) =
      Var[Ψ; P ω] + (∫ σ, Ψ σ ∂P ω - c) ^ 2 := integral_sub_sq_eq_variance_add (hΨ2 ω) c
  simp only [h]
  subst hc
  exact integral_add_sub_integral_sq_le hm hv hi1 hi2 hi fun ω => by
    linarith only [hW ω, hW0 ω]

end Energy

section Quadratic

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {κ κ' : ℝ} {e : D → E → ℝ} {X : D → D → E → ℝ} {A B L V : D → ℝ} {n : ℕ}

/-- **Concentration of a quadratic form for a random strongly log-concave measure:**
`𝔼 ⟨(‖S x‖² - 𝔼 ⟨‖S x‖²⟩)²⟩ ≤ (2 a² / κ) 𝔼 [(1 + V) ⟨‖S x‖²⟩]` if `‖S x‖ ≤ a ‖x‖`. Here `V` bounds
the variances of the derivatives of the energy in the disorder. -/
theorem integral_integral_norm_sq_tilted_sub_sq_le (hκ : 0 < κ) (hκ' : 0 < κ')
    (hconc : ∀ ω, ConcaveOn ℝ univ fun x => e ω x + κ * ‖x‖ ^ 2) (he : ∀ ω, Measurable (e ω))
    (hA : Continuous A) (hB : Continuous B) (hL : Continuous L) (hV : Continuous V)
    (hL0 : ∀ ω, 0 ≤ L ω) (hV0 : ∀ ω, 0 ≤ V ω)
    (hconf : ∀ ω x, e ω x ≤ A ω + B ω * ‖x‖ - κ' * ‖x‖ ^ 2)
    (hd : ∀ ω v x, HasDerivAt (fun t : ℝ => e (ω + t • v) x) (X ω v x) 0)
    (hXb : ∀ ω v x, |X ω v x| ≤ L ω * ‖v‖ * (1 + ‖x‖) ^ n)
    (hXV : ∀ ω v, Var[X ω v; μ.tilted (e ω)] ≤ V ω * ‖v‖ ^ 2)
    (S : E →L[ℝ] F) {a : ℝ} (hS : ∀ x, ‖S x‖ ≤ a * ‖x‖)
    (hi : Integrable (fun ω => (1 + V ω) * ∫ x, ‖S x‖ ^ 2 ∂μ.tilted (e ω)) (stdGaussian D))
    {c : ℝ} (hc : c = ∫ ω, ∫ x, ‖S x‖ ^ 2 ∂μ.tilted (e ω) ∂stdGaussian D) :
    Integrable (fun ω => ∫ x, (‖S x‖ ^ 2 - c) ^ 2 ∂μ.tilted (e ω)) (stdGaussian D) ∧
      ∫ ω, ∫ x, (‖S x‖ ^ 2 - c) ^ 2 ∂μ.tilted (e ω) ∂stdGaussian D ≤
        2 * a ^ 2 / κ * ∫ ω, (1 + V ω) * ∫ x, ‖S x‖ ^ 2 ∂μ.tilted (e ω) ∂stdGaussian D := by
  have hexp (ω : D) := integrable_exp_of_confining (μ := μ) hκ' (he ω).aestronglyMeasurable
    (hconf ω)
  have hG (ω : D) : IsProbabilityMeasure (μ.tilted (e ω)) := isProbabilityMeasure_tilted (hexp ω)
  have hSb (x : E) : ‖S x‖ ≤ ‖S‖ * (1 + ‖x‖) ^ 1 := by
    rw [pow_one]
    exact S.le_of_opNorm_le_of_le le_rfl (by linarith only)
  have hSi (ω : D) := integrable_norm_sq_tilted_of_confining (μ := μ) hκ'
    (he ω).aestronglyMeasurable (hconf ω) S
  have hmp (ω : D) := measurePreserving_eval (fun _ : Fin 1 => μ.tilted (e ω)) 0
  have hint (ω : D) {f : E → ℝ} (hf : Continuous f) :
      ∫ σ, f (σ 0) ∂(Measure.pi fun _ : Fin 1 => μ.tilted (e ω)) = ∫ x, f x ∂μ.tilted (e ω) :=
    (hmp ω).integral_comp_of_aestronglyMeasurable (hf.aestronglyMeasurable)
  have h1 (ω : D) := hint ω (f := fun x => ‖S x‖ ^ 2) (by fun_prop)
  have key := integral_integral_pi_tilted_sub_sq_le (R := Fin 1) (C := ‖S‖ ^ 2) (m := 1 * 2)
    (Ψ := fun σ => ‖S (σ 0)‖ ^ 2) (W := fun ω => 2 * a ^ 2 / κ * ∫ x, ‖S x‖ ^ 2 ∂μ.tilted (e ω))
    hκ' he hA hB hL hV hL0 hV0 hconf hd hXb hXV
    ((S.continuous.norm.pow 2).measurable.comp (measurable_pi_apply 0)) (fun σ => ?_)
    (fun ω => ?_) ?_ (c := c) (by simpa only [h1] using hc)
  · have h2 (ω : D) := hint ω (f := fun x => (‖S x‖ ^ 2 - c) ^ 2) (by fun_prop)
    simp only [h2] at key
    refine ⟨key.1, key.2.trans_eq ?_⟩
    rw [← integral_const_mul]
    exact integral_congr_ae (.of_forall fun ω => by
      simp only [Fintype.card_fin, Nat.cast_one]
      ring)
  · rw [abs_of_nonneg (sq_nonneg _), Fin.prod_univ_one, pow_mul, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hSb _) 2
  · rw [(hmp ω).variance_fun_comp (f := fun x => ‖S x‖ ^ 2)
      (S.continuous.norm.pow 2).measurable.aemeasurable]
    exact ((hconc ω).memLp_and_variance_norm_sq_tilted_le hκ S hS (hSi ω)).2
  · refine (hi.const_mul (2 * a ^ 2 / κ)).congr (.of_forall fun ω => ?_)
    simp only [Fintype.card_fin, Nat.cast_one]
    ring

/-- **Concentration of the inner product of two replicas for a random strongly log-concave
measure:** `𝔼 ⟨(⟪S x, S y⟫ - 𝔼 ⟨⟪S x, S y⟫⟩)²⟩ ≤ (a² / κ) 𝔼 [(1 + 2 V) ⟨‖S x‖²⟩]` if
`‖S x‖ ≤ a ‖x‖`. -/
theorem integral_integral_inner_tilted_sub_sq_le (hκ : 0 < κ) (hκ' : 0 < κ')
    (hconc : ∀ ω, ConcaveOn ℝ univ fun x => e ω x + κ * ‖x‖ ^ 2) (he : ∀ ω, Measurable (e ω))
    (hA : Continuous A) (hB : Continuous B) (hL : Continuous L) (hV : Continuous V)
    (hL0 : ∀ ω, 0 ≤ L ω) (hV0 : ∀ ω, 0 ≤ V ω)
    (hconf : ∀ ω x, e ω x ≤ A ω + B ω * ‖x‖ - κ' * ‖x‖ ^ 2)
    (hd : ∀ ω v x, HasDerivAt (fun t : ℝ => e (ω + t • v) x) (X ω v x) 0)
    (hXb : ∀ ω v x, |X ω v x| ≤ L ω * ‖v‖ * (1 + ‖x‖) ^ n)
    (hXV : ∀ ω v, Var[X ω v; μ.tilted (e ω)] ≤ V ω * ‖v‖ ^ 2)
    (S : E →L[ℝ] F) {a : ℝ} (hS : ∀ x, ‖S x‖ ≤ a * ‖x‖)
    (hi : Integrable (fun ω => (1 + 2 * V ω) * ∫ x, ‖S x‖ ^ 2 ∂μ.tilted (e ω)) (stdGaussian D))
    {G : D → Measure (E × E)} (hGe : ∀ ω, G ω = (μ.tilted (e ω)).prod (μ.tilted (e ω)))
    {c : ℝ} (hc : c = ∫ ω, ∫ p, ⟪S p.1, S p.2⟫ ∂G ω ∂stdGaussian D) :
    Integrable (fun ω => ∫ p, (⟪S p.1, S p.2⟫ - c) ^ 2 ∂G ω) (stdGaussian D) ∧
      ∫ ω, ∫ p, (⟪S p.1, S p.2⟫ - c) ^ 2 ∂G ω ∂stdGaussian D ≤
        a ^ 2 / κ * ∫ ω, (1 + 2 * V ω) * ∫ x, ‖S x‖ ^ 2 ∂μ.tilted (e ω) ∂stdGaussian D := by
  obtain rfl : G = fun ω => (μ.tilted (e ω)).prod (μ.tilted (e ω)) := funext hGe
  have hexp (ω : D) := integrable_exp_of_confining (μ := μ) hκ' (he ω).aestronglyMeasurable
    (hconf ω)
  have hG (ω : D) : IsProbabilityMeasure (μ.tilted (e ω)) := isProbabilityMeasure_tilted (hexp ω)
  have hSb (x : E) : ‖S x‖ ≤ ‖S‖ * (1 + ‖x‖) ^ 1 := by
    rw [pow_one]
    exact S.le_of_opNorm_le_of_le le_rfl (by linarith only)
  have hSi (ω : D) := integrable_norm_sq_tilted_of_confining (μ := μ) hκ'
    (he ω).aestronglyMeasurable (hconf ω) S
  have hmp (ω : D) : MeasurePreserving (fun σ : Fin 2 → E => (σ 0, σ 1))
      (Measure.pi fun _ : Fin 2 => μ.tilted (e ω)) ((μ.tilted (e ω)).prod (μ.tilted (e ω))) :=
    measurePreserving_finTwoArrow (μ.tilted (e ω))
  have hint (ω : D) {f : E × E → ℝ} (hf : Continuous f) :
      ∫ σ, f (σ 0, σ 1) ∂(Measure.pi fun _ : Fin 2 => μ.tilted (e ω)) =
        ∫ p, f p ∂(μ.tilted (e ω)).prod (μ.tilted (e ω)) :=
    (hmp ω).integral_comp_of_aestronglyMeasurable (hf.aestronglyMeasurable)
  have hc2 : Continuous fun p : E × E => ⟪S p.1, S p.2⟫ := by fun_prop
  have h1 (ω : D) := hint ω hc2
  have key := integral_integral_pi_tilted_sub_sq_le (R := Fin 2) (C := ‖S‖ ^ 2) (m := 1)
    (Ψ := fun σ => ⟪S (σ 0), S (σ 1)⟫) (W := fun ω => a ^ 2 / κ * ∫ x, ‖S x‖ ^ 2 ∂μ.tilted (e ω))
    hκ' he hA hB hL hV hL0 hV0 hconf hd hXb hXV
    (hc2.measurable.comp (g := fun p : E × E => ⟪S p.1, S p.2⟫) (f := fun σ : Fin 2 → E =>
      (σ 0, σ 1)) ((measurable_pi_apply 0).prodMk (measurable_pi_apply 1))) (fun σ => ?_)
    (fun ω => ?_) ?_ (c := c) (by simpa only [h1] using hc)
  · have h2 (ω : D) := hint ω (f := fun p => (⟪S p.1, S p.2⟫ - c) ^ 2) (by fun_prop)
    simp only [h2] at key
    refine ⟨key.1, key.2.trans_eq ?_⟩
    rw [← integral_const_mul]
    exact integral_congr_ae (.of_forall fun ω => by
      simp only [Fintype.card_fin, Nat.cast_ofNat]
      ring)
  · refine (abs_real_inner_le_norm _ _).trans
      ((mul_le_mul (hSb _) (hSb _) (norm_nonneg _) (by positivity)).trans_eq ?_)
    rw [Fin.prod_univ_two]
    ring
  · rw [(hmp ω).variance_fun_comp (f := fun p => ⟪S p.1, S p.2⟫) hc2.measurable.aemeasurable]
    exact ((hconc ω).memLp_and_variance_inner_tilted_le hκ S hS (hSi ω)).2
  · refine (hi.const_mul (a ^ 2 / κ)).congr (.of_forall fun ω => ?_)
    simp only [Fintype.card_fin, Nat.cast_ofNat]
    ring

end Quadratic

end ProbabilityTheory
