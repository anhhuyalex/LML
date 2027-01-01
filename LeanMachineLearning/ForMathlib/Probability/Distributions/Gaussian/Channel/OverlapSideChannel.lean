/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Algebra.Order.Ring.AbsMul
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.SeparableMMSE
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.SeparablePosteriorMoments
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.NormIntegralLe
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.SeparableChannel
import LeanMachineLearning.ForMathlib.Probability.Gibbs.IBPLinear
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.IntegrableOfBound
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.StandardVector.PiStdGaussian
import Mathlib.Algebra.Order.Chebyshev
import TauCeti.Probability.Distributions.Gaussian.Pi
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.SignalChannel

/-!
# Overlap fluctuations are controlled by the fluctuations of the side-channel derivative

Let `Y_k = a_k u_k(ξ) + z_k`, `z_k` i.i.d. `N(0, 1)`, be a separable Gaussian channel with a
hidden signal `ξ ∼ ν`, and let `J` be a set of observations with `a_j ≠ 0`. Write `⟨·⟩` for the
posterior and `E` for the expectation over `(ξ, z)`. With the overlap `Q = ∑_{j ∈ J} u_j(ξ) u_j(x)`
and the observable `L = ∑_{j ∈ J} (u_j(x)² / 2 - u_j(x) u_j(ξ) - u_j(x) z_j / (2 a_j))` (minus the
derivative of the log-likelihood in `a_j²`), we prove `E⟨(Q - E⟨Q⟩)²⟩ ≤ 4 E⟨(L - E⟨L⟩)²⟩`.
This is the step of the overlap concentration argument which holds for every prior and every
family of bounded features: it uses only Gaussian integration by parts, the Nishimori identity and
Jensen's inequality.

## Main results

* `ProbabilityTheory.quenchedPosterior_sum_mul_eq`: the mean overlap of square-integrable functions.
* `ProbabilityTheory.quenchedPosterior_sq_sideOverlap_sub_le`.

## References

* J. Barbier, *Overlap matrix concentration in optimal Bayesian inference*, Inf. Inference
  (2020), arXiv:1904.02808.
* F. Krzakala and L. Zdeborová, *Statistical physics of inference*, Chapter 9.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators

namespace ProbabilityTheory

variable {α K : Type*} [MeasurableSpace α] [Fintype K]

/-- The overlap `∑_{j ∈ J} u_j(ξ) u_j(x)` of the features of the hidden signal and of a sample. -/
def sideOverlap (J : Finset K) (u : K → α → ℝ) (ξ x : α) : ℝ := ∑ j ∈ J, u j ξ * u j x

omit [MeasurableSpace α] [Fintype K] in
theorem sideOverlap_def (J : Finset K) (u : K → α → ℝ) (ξ x : α) :
    sideOverlap J u ξ x = ∑ j ∈ J, u j ξ * u j x := (rfl)

/-- The side-channel observable
`∑_{j ∈ J} (u_j(x)² / 2 - u_j(x) u_j(ξ) - u_j(x) z_j / (2 a_j))`. -/
def sideDerivative (J : Finset K) (a : K → ℝ) (u : K → α → ℝ) (ξ : α) (z : K → ℝ) (x : α) : ℝ :=
  ∑ j ∈ J, (u j x ^ 2 / 2 - u j x * u j ξ - u j x * z j / (2 * a j))

omit [MeasurableSpace α] [Fintype K] in
theorem sideDerivative_def (J : Finset K) (a : K → ℝ) (u : K → α → ℝ) (ξ : α) (z : K → ℝ)
    (x : α) : sideDerivative J a u ξ z x =
      ∑ j ∈ J, (u j x ^ 2 / 2 - u j x * u j ξ - u j x * z j / (2 * a j)) := (rfl)

/-- `E⟨G⟩`: the posterior average of `G (ξ, z) x`, averaged over the signal and the noise. -/
def quenchedPosterior (ν : Measure α) (a : K → ℝ) (u : K → α → ℝ) (G : α × (K → ℝ) → α → ℝ) :
    ℝ :=
  ∫ p, ∫ x, G p x ∂separablePosterior ν a u p.1 p.2
    ∂ν.prod (Measure.pi fun _ : K => gaussianReal 0 1)

theorem quenchedPosterior_def (ν : Measure α) (a : K → ℝ) (u : K → α → ℝ)
    (G : α × (K → ℝ) → α → ℝ) : quenchedPosterior ν a u G =
      ∫ p, ∫ x, G p x ∂separablePosterior ν a u p.1 p.2
        ∂ν.prod (Measure.pi fun _ : K => gaussianReal 0 1) := (rfl)

/-! ### Observables growing at most quadratically in the noise -/

/-- Jointly measurable observables with at most quadratic growth in the noise. -/
private def IsTame (G : α × (K → ℝ) → α → ℝ) : Prop :=
  Measurable (Function.uncurry G) ∧ ∃ C, 0 ≤ C ∧ ∀ p x, |G p x| ≤ C * (1 + ∑ k, p.2 k ^ 2)

private theorem integrable_one_add_sum_sq_sq :
    Integrable (fun z : K → ℝ => (1 + ∑ k, z k ^ 2) ^ 2)
      (Measure.pi fun _ : K => gaussianReal 0 1) := by
  have h4 (k : K) : Integrable (fun z : K → ℝ => z k ^ 4)
      (Measure.pi fun _ : K => gaussianReal 0 1) := by
    refine integrable_comp_eval (μ := fun _ : K => gaussianReal 0 1) (i := k)
      (f := fun x : ℝ => x ^ 4) ?_
    have := (memLp_id_gaussianReal (μ := 0) (v := 1) 4).integrable_norm_pow
      (p := 4) (by norm_num)
    refine this.congr (.of_forall fun x => ?_)
    simp only [id_eq, Real.norm_eq_abs, pow_abs]
    exact abs_of_nonneg (by positivity)
  refine (((integrable_const (1 : ℝ)).add (integrable_finsetSum Finset.univ fun k _ => h4 k))
    |>.const_mul ((Fintype.card K : ℝ) + 1)).mono'
    ((measurable_const.add (Finset.measurable_sum _ fun k _ =>
      (measurable_pi_apply k).pow_const 2)).pow_const 2).aestronglyMeasurable
    (.of_forall fun z => ?_)
  rw [Real.norm_eq_abs, abs_sq]
  have h := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Option K)))
    (f := fun o => o.elim 1 fun k => z k ^ 2)
  simp only [Fintype.sum_option, Option.elim_none, Option.elim_some, Finset.card_univ,
    Fintype.card_option, Nat.cast_add, Nat.cast_one, one_pow] at h
  simpa only [Pi.add_apply, ← pow_mul] using h

variable {ν : Measure α} [IsProbabilityMeasure ν] {u : K → α → ℝ} {a : K → ℝ} {B : ℝ}
  (hu : ∀ k, Measurable (u k))

include hu in
private theorem integrable_posterior_of_tame {G : α × (K → ℝ) → α → ℝ} (hG : IsTame G)
    (p : α × (K → ℝ)) : Integrable (G p) (separablePosterior ν a u p.1 p.2) := by
  obtain ⟨hm, C, -, hb⟩ := hG
  exact integrable_separablePosterior (ν := ν) hu a p.1 p.2
    (hm.comp measurable_prodMk_left) (hb p)

include hu in
private theorem integrable_quenched_mul {F G : α × (K → ℝ) → α → ℝ} (hF : IsTame F)
    (hG : IsTame G) :
    Integrable (fun p => ∫ x, F p x * G p x ∂separablePosterior ν a u p.1 p.2)
      (ν.prod (Measure.pi fun _ : K => gaussianReal 0 1)) := by
  obtain ⟨hFm, C, hC, hFb⟩ := hF
  obtain ⟨hGm, D, hD, hGb⟩ := hG
  refine (((integrable_one_add_sum_sq_sq (K := K)).comp_snd ν).const_mul (C * D)).mono'
    (measurable_integral_separablePosterior_joint hu a (G := fun p x => F p x * G p x)
      (hFm.mul hGm)).aestronglyMeasurable (.of_forall fun p => ?_)
  have := isProbabilityMeasure_separablePosterior (ν := ν) hu a p.1 p.2
  refine (norm_integral_le_of_norm_le_const (C := C * D * (1 + ∑ k, p.2 k ^ 2) ^ 2)
    (.of_forall fun x => ?_)).trans (by simp)
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
  refine (mul_le_mul (hFb p x) (hGb p x) (abs_nonneg _) (by positivity)).trans (le_of_eq ?_)
  ring

private theorem isTame_of_bounded {G : α × (K → ℝ) → α → ℝ} (hm : Measurable (Function.uncurry G))
    {C : ℝ} (hC : 0 ≤ C) (hb : ∀ p x, |G p x| ≤ C) : IsTame G :=
  ⟨hm, C, hC, fun p x => (hb p x).trans (le_mul_of_one_le_right hC
    (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _)))⟩

include hu in
private theorem isTame_sideOverlap (J : Finset K) (hB : 0 ≤ B) (hub : ∀ k x, |u k x| ≤ B) :
    IsTame fun (p : α × (K → ℝ)) x => sideOverlap J u p.1 x := by
  refine isTame_of_bounded ?_ (C := J.card * (B * B)) (by positivity) fun p x => ?_
  · simp only [sideOverlap_def, Function.uncurry_def]
    exact Finset.measurable_sum _ fun j _ =>
      ((hu j).comp (measurable_fst.comp measurable_fst)).mul ((hu j).comp measurable_snd)
  · rw [sideOverlap_def]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [← nsmul_eq_mul]
    refine Finset.sum_le_card_nsmul _ _ _ fun j _ => ?_
    exact abs_mul_le_mul_of_abs_le (hub _ _) (hub _ _)

include hu in
private theorem isTame_sideDerivative (J : Finset K) (hB : 0 ≤ B) (hub : ∀ k x, |u k x| ≤ B) :
    IsTame fun (p : α × (K → ℝ)) x => sideDerivative J a u p.1 p.2 x := by
  refine ⟨?_, ∑ j ∈ J, (B ^ 2 / 2 + B * B + B * |(2 * a j)⁻¹|),
    Finset.sum_nonneg fun j _ => by positivity, fun p x => ?_⟩
  · simp only [sideDerivative_def, Function.uncurry_def]
    refine Finset.measurable_sum _ fun j _ => ?_
    have h1 : Measurable fun q : (α × (K → ℝ)) × α => u j q.2 := (hu j).comp measurable_snd
    have h2 : Measurable fun q : (α × (K → ℝ)) × α => u j q.1.1 :=
      (hu j).comp (measurable_fst.comp measurable_fst)
    have h3 : Measurable fun q : (α × (K → ℝ)) × α => q.1.2 j :=
      (measurable_pi_apply j).comp (measurable_snd.comp measurable_fst)
    exact (((h1.pow_const 2).div_const 2).sub (h1.mul h2)).sub ((h1.mul h3).div_const _)
  · dsimp only
    rw [sideDerivative_def, Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    set S := ∑ k, p.2 k ^ 2 with hS
    have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hz : |p.2 j| ≤ 1 + S := by
      have : p.2 j ^ 2 ≤ S :=
        Finset.single_le_sum (f := fun k => p.2 k ^ 2) (fun _ _ => sq_nonneg _)
          (Finset.mem_univ j)
      nlinarith [sq_abs (p.2 j), sq_nonneg (|p.2 j| - 1)]
    have h1 : |u j x ^ 2 / 2| ≤ B ^ 2 / 2 := by
      rw [abs_div, abs_pow, abs_two]
      exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hub _ _) 2) zero_le_two
    have h2 : |u j x * u j p.1| ≤ B * B := abs_mul_le_mul_of_abs_le (hub _ _) (hub _ _)
    have h3 : |u j x * p.2 j / (2 * a j)| ≤ B * |(2 * a j)⁻¹| * (1 + S) := by
      rw [div_eq_mul_inv, abs_mul, abs_mul]
      exact (mul_le_mul_of_nonneg_right (mul_le_mul (hub j x) hz (abs_nonneg _) hB)
        (abs_nonneg _)).trans_eq (by ring)
    refine (abs_sub _ _).trans ((add_le_add (abs_sub _ _) le_rfl).trans ?_)
    nlinarith [mul_nonneg (add_nonneg (div_nonneg (sq_nonneg B) zero_le_two)
      (mul_self_nonneg B)) hS0]

/-! ### Integration by parts in the noise -/

include hu in
private theorem integrable_eval_mul_posterior (ξ : α) (j : K) {f : α → ℝ} (hf : Measurable f)
    {M : ℝ} (hfb : ∀ x, |f x| ≤ M) :
    Integrable (fun z => z j * ∫ x, f x ∂separablePosterior ν a u ξ z)
      (Measure.pi fun _ : K => gaussianReal 0 1) := by
  have hz : Integrable (fun z : K → ℝ => z j) (Measure.pi fun _ : K => gaussianReal 0 1) :=
    integrable_comp_eval (μ := fun _ : K => gaussianReal 0 1) (i := j) (f := fun x : ℝ => x)
      ((memLp_id_gaussianReal 1).integrable le_rfl)
  refine hz.mul_bdd (c := M)
    (measurable_integral_separablePosterior (ν := ν) hu a ξ hf).aestronglyMeasurable
    (.of_forall fun z => ?_)
  have := isProbabilityMeasure_separablePosterior (ν := ν) hu a ξ z
  refine (norm_integral_le_of_norm_le_const (C := M) (.of_forall fun x => ?_)).trans (by simp)
  simpa only [Real.norm_eq_abs] using hfb x

include hu in
/-- Gaussian integration by parts in one noise coordinate of the channel. -/
private theorem integral_eval_mul_posterior (hub : ∀ k x, |u k x| ≤ B) (ξ : α)
    (j : K) {f : α → ℝ} (hf : Measurable f) {M : ℝ} (hfb : ∀ x, |f x| ≤ M) :
    ∫ z, z j * ∫ x, f x ∂separablePosterior ν a u ξ z
        ∂Measure.pi (fun _ : K => gaussianReal 0 1) =
      a j * ∫ z, (∫ x, f x * u j x ∂separablePosterior ν a u ξ z -
          (∫ x, f x ∂separablePosterior ν a u ξ z) *
            ∫ x, u j x ∂separablePosterior ν a u ξ z)
        ∂Measure.pi (fun _ : K => gaussianReal 0 1) := by
  classical
  set D : α → ℝ := fun x => ∑ k, a k ^ 2 * (u k ξ * u k x - u k x ^ 2 / 2) with hD
  set X : K → α → ℝ := fun k x => a k * u k x with hX
  have hν (z : K → ℝ) : ν.tilted (fun x => D x + ∑ k, z k * X k x) =
      separablePosterior ν a u ξ z := by
    rw [separablePosterior_def]
    congr 1
    funext x
    simp only [hD, hX, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  have hDm : Measurable D := Finset.measurable_sum _ fun k _ =>
    (((hu k).const_mul _).sub (((hu k).pow_const 2).div_const 2)).const_mul _
  have hXb (k : K) (x : α) : |X k x| ≤ (∑ k, |a k|) * B := by
    rw [hX, abs_mul]
    exact mul_le_mul (Finset.single_le_sum (f := fun k => |a k|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ k)) (hub k x) (abs_nonneg _) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  have hDb (x : α) : |D x| ≤ ∑ k, a k ^ 2 * (B * B + B ^ 2 / 2) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
    exact mul_le_mul_of_nonneg_left (abs_separableDet_le hub ξ k x) (sq_nonneg _)
  have h := integral_mul_integral_tilted_linear_eq_sum (μ := ν) (D := D) (X := X)
    (Y := f) (P := Measure.pi fun _ : K => gaussianReal 0 1) (Z := fun k ω => ω k)
    IsGaussian.hasGaussianLaw_id (fun k => integral_pi_gaussianReal_coord k) j
    hDm (fun k => (hu k).const_mul _) hf
    (B := (∑ k, |a k|) * B) (M := M) hDb hXb hfb
  simp only [hν, integral_pi_gaussianReal_coord_mul, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true] at h
  rw [h, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun z => ?_)
  have h1 : ∫ x, f x * X j x ∂separablePosterior ν a u ξ z =
      a j * ∫ x, f x * u j x ∂separablePosterior ν a u ξ z := by
    rw [← integral_const_mul]
    exact integral_congr_ae (.of_forall fun x => by simp only [hX]; ring)
  have h2 : ∫ x, X j x ∂separablePosterior ν a u ξ z =
      a j * ∫ x, u j x ∂separablePosterior ν a u ξ z := integral_const_mul _ _
  simp only [h1, h2]
  ring

include hu in
/-- One term of `∫ ⟨f L⟩ dz`, after integration by parts. -/
private theorem integral_posterior_mul_term (hub : ∀ k x, |u k x| ≤ B) (ξ : α)
    {j : K} (hj : a j ≠ 0) {f : α → ℝ} (hf : Measurable f) {M : ℝ}
    (hfb : ∀ x, |f x| ≤ M) :
    Integrable (fun z => ∫ x, f x * (u j x ^ 2 / 2 - u j x * u j ξ - u j x * z j / (2 * a j))
        ∂separablePosterior ν a u ξ z) (Measure.pi fun _ : K => gaussianReal 0 1) ∧
    ∫ z, ∫ x, f x * (u j x ^ 2 / 2 - u j x * u j ξ - u j x * z j / (2 * a j))
        ∂separablePosterior ν a u ξ z ∂Measure.pi (fun _ : K => gaussianReal 0 1) =
      ∫ z, ((∫ x, f x * u j x ∂separablePosterior ν a u ξ z) *
            (∫ x, u j x ∂separablePosterior ν a u ξ z) / 2 -
          u j ξ * ∫ x, f x * u j x ∂separablePosterior ν a u ξ z)
        ∂Measure.pi (fun _ : K => gaussianReal 0 1) := by
  have hfu : Measurable fun x => f x * u j x := hf.mul (hu j)
  have hfub (x : α) : |f x * u j x| ≤ M * B := abs_mul_le_mul_of_abs_le (hfb x) (hub j x)
  have hfuu : Measurable fun x => f x * u j x * u j x := hfu.mul (hu j)
  have hfuub (x : α) : |f x * u j x * u j x| ≤ M * B * B :=
    abs_mul_le_mul_of_abs_le (hfub x) (hub j x)
  have i1 := integrable_integral_separablePosterior (ν := ν) hu a ξ hfuu hfuub
  have i2 := integrable_integral_separablePosterior (ν := ν) hu a ξ hfu hfub
  have i3 := integrable_eval_mul_posterior (ν := ν) (a := a) hu ξ j hfu hfub
  have i4 : Integrable (fun z => (∫ x, f x * u j x ∂separablePosterior ν a u ξ z) *
      (∫ x, u j x ∂separablePosterior ν a u ξ z)) (Measure.pi fun _ : K => gaussianReal 0 1) := by
    refine (i2.mul_bdd (c := B)
      (measurable_integral_separablePosterior (ν := ν) hu a ξ (hu j)).aestronglyMeasurable
      (.of_forall fun z => ?_))
    have := isProbabilityMeasure_separablePosterior (ν := ν) hu a ξ z
    refine (norm_integral_le_of_norm_le_const (C := B) (.of_forall fun x => ?_)).trans (by simp)
    simpa only [Real.norm_eq_abs] using hub j x
  have hsplit (z : K → ℝ) : ∫ x, f x * (u j x ^ 2 / 2 - u j x * u j ξ - u j x * z j / (2 * a j))
        ∂separablePosterior ν a u ξ z =
      (∫ x, f x * u j x * u j x ∂separablePosterior ν a u ξ z) / 2 -
        u j ξ * (∫ x, f x * u j x ∂separablePosterior ν a u ξ z) -
        (2 * a j)⁻¹ * (z j * ∫ x, f x * u j x ∂separablePosterior ν a u ξ z) := by
    have j1 := integrable_separablePosterior (ν := ν) hu a ξ z hfuu hfuub
    have j2 := integrable_separablePosterior (ν := ν) hu a ξ z hfu hfub
    rw [← integral_div, ← integral_const_mul, ← integral_const_mul (z j),
      ← integral_const_mul (2 * a j)⁻¹,
      ← integral_sub (j1.div_const 2) (j2.const_mul _),
      ← integral_sub (by exact (j1.div_const 2).sub (j2.const_mul _))
        ((j2.const_mul _).const_mul _)]
    exact integral_congr_ae (.of_forall fun x => by ring)
  simp_rw [hsplit]
  refine ⟨((i1.div_const 2).sub (i2.const_mul _)).sub (i3.const_mul _), ?_⟩
  rw [integral_sub (by exact (i1.div_const 2).sub (i2.const_mul _)) (i3.const_mul _),
    integral_sub (i1.div_const 2) (i2.const_mul _),
    integral_sub (by exact i4.div_const 2) (i2.const_mul _)]
  simp only [integral_div, integral_const_mul]
  rw [integral_eval_mul_posterior hu hub ξ j hfu hfub, integral_sub i1 i4]
  field_simp
  ring

include hu in
/-- `∫ ⟨f L⟩ dz` at a fixed hidden signal. -/
private theorem integral_posterior_mul_sideDerivative (hub : ∀ k x, |u k x| ≤ B)
    (ξ : α) (J : Finset K) (hJ : ∀ j ∈ J, a j ≠ 0) {f : α → ℝ} (hf : Measurable f) {M : ℝ}
    (hM : 0 ≤ M) (hfb : ∀ x, |f x| ≤ M) :
    ∫ z, ∫ x, f x * sideDerivative J a u ξ z x ∂separablePosterior ν a u ξ z
        ∂Measure.pi (fun _ : K => gaussianReal 0 1) =
      ∫ z, ∑ j ∈ J, ((∫ x, f x * u j x ∂separablePosterior ν a u ξ z) *
            (∫ x, u j x ∂separablePosterior ν a u ξ z) / 2 -
          u j ξ * ∫ x, f x * u j x ∂separablePosterior ν a u ξ z)
        ∂Measure.pi (fun _ : K => gaussianReal 0 1) := by
  have hterm (j : K) (z : K → ℝ) : Integrable
      (fun x => f x * (u j x ^ 2 / 2 - u j x * u j ξ - u j x * z j / (2 * a j)))
      (separablePosterior ν a u ξ z) := by
    have hm : Measurable fun x => f x * (u j x ^ 2 / 2 - u j x * u j ξ - u j x * z j / (2 * a j)) :=
      hf.mul (((((hu j).pow_const 2).div_const 2).sub ((hu j).mul_const _)).sub
        (((hu j).mul_const _).div_const _))
    refine integrable_separablePosterior (ν := ν) hu a ξ z hm
      (M := M * (B ^ 2 / 2 + B * B + B * |z j| * |(2 * a j)⁻¹|)) fun x => ?_
    rw [abs_mul]
    refine mul_le_mul (hfb x) ((abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans
      (add_le_add ?_ ?_)) ?_)) (abs_nonneg _) hM
    · rw [abs_div, abs_pow, abs_two]
      exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hub _ _) 2) zero_le_two
    · exact abs_mul_le_mul_of_abs_le (hub _ _) (hub _ _)
    · rw [div_eq_mul_inv, abs_mul, abs_mul]
      gcongr
      exact hub _ _
  have h := fun j (hj : j ∈ J) =>
    integral_posterior_mul_term (ν := ν) hu hub ξ (hJ j hj) hf hfb
  have hsum (z : K → ℝ) : ∫ x, f x * sideDerivative J a u ξ z x ∂separablePosterior ν a u ξ z =
      ∑ j ∈ J, ∫ x, f x * (u j x ^ 2 / 2 - u j x * u j ξ - u j x * z j / (2 * a j))
        ∂separablePosterior ν a u ξ z := by
    simp_rw [sideDerivative_def, Finset.mul_sum]
    exact integral_finsetSum J fun j _ => hterm j z
  simp_rw [hsum]
  rw [integral_finsetSum J fun j hj => (h j hj).1, integral_finsetSum J fun j hj => ?_]
  · exact Finset.sum_congr rfl fun j hj => (h j hj).2
  have hfu : Measurable fun x => f x * u j x := hf.mul (hu j)
  have i2 := integrable_integral_separablePosterior (ν := ν) hu a ξ hfu (M := M * B) fun x =>
    abs_mul_le_mul_of_abs_le (hfb x) (hub j x)
  refine ((i2.mul_bdd (c := B)
    (measurable_integral_separablePosterior (ν := ν) hu a ξ (hu j)).aestronglyMeasurable
    (.of_forall fun z => ?_)).div_const 2).sub (i2.const_mul _)
  have := isProbabilityMeasure_separablePosterior (ν := ν) hu a ξ z
  refine (norm_integral_le_of_norm_le_const (C := B) (.of_forall fun x => ?_)).trans (by simp)
  simpa only [Real.norm_eq_abs] using hub j x

omit [Fintype K] in
private theorem measurable_sideOverlap (J : Finset K) (hu : ∀ k, Measurable (u k)) :
    Measurable (Function.uncurry (sideOverlap J u)) := by
  have h : Function.uncurry (sideOverlap J u) = fun q : α × α => ∑ j ∈ J, u j q.1 * u j q.2 := by
    funext q; exact sideOverlap_def J u q.1 q.2
  rw [h]
  exact Finset.measurable_sum _ fun j _ =>
    ((hu j).comp measurable_fst).mul ((hu j).comp measurable_snd)

omit [MeasurableSpace α] [Fintype K] in
private theorem abs_sideOverlap_le (J : Finset K) (hub : ∀ k x, |u k x| ≤ B)
    (ξ x : α) : |sideOverlap J u ξ x| ≤ J.card * (B * B) := by
  rw [sideOverlap_def]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [← nsmul_eq_mul]
  refine Finset.sum_le_card_nsmul _ _ _ fun j _ => ?_
  exact abs_mul_le_mul_of_abs_le (hub j ξ) (hub j x)

/-! ### Linearity of `E⟨·⟩` on tame observables -/

include hu in
private theorem quenched_mul_add_const {F G : α × (K → ℝ) → α → ℝ} (hF : IsTame F)
    (hG : IsTame G) (c d : ℝ) :
    quenchedPosterior ν a u (fun p x => (F p x + c) * (G p x + d)) =
      quenchedPosterior ν a u (fun p x => F p x * G p x) +
        d * quenchedPosterior ν a u F + c * quenchedPosterior ν a u G + c * d := by
  have h1 : IsTame fun (_ : α × (K → ℝ)) (_ : α) => (1 : ℝ) :=
    isTame_of_bounded measurable_const zero_le_one fun _ _ => by simp
  have iFG := integrable_quenched_mul (ν := ν) (a := a) hu hF hG
  have iF : Integrable (fun p => ∫ x, F p x ∂separablePosterior ν a u p.1 p.2)
      (ν.prod (Measure.pi fun _ : K => gaussianReal 0 1)) := by
    simpa only [mul_one] using integrable_quenched_mul (ν := ν) (a := a) hu hF h1
  have iG : Integrable (fun p => ∫ x, G p x ∂separablePosterior ν a u p.1 p.2)
      (ν.prod (Measure.pi fun _ : K => gaussianReal 0 1)) := by
    simpa only [mul_one] using integrable_quenched_mul (ν := ν) (a := a) hu hG h1
  have hsplit (p : α × (K → ℝ)) : ∫ x, (F p x + c) * (G p x + d)
        ∂separablePosterior ν a u p.1 p.2 =
      ∫ x, F p x * G p x ∂separablePosterior ν a u p.1 p.2 +
        d * ∫ x, F p x ∂separablePosterior ν a u p.1 p.2 +
        c * ∫ x, G p x ∂separablePosterior ν a u p.1 p.2 + c * d := by
    have := isProbabilityMeasure_separablePosterior (ν := ν) hu a p.1 p.2
    have jF := integrable_posterior_of_tame (ν := ν) (a := a) hu hF p
    have jG := integrable_posterior_of_tame (ν := ν) (a := a) hu hG p
    have jFG : Integrable (fun x => F p x * G p x) (separablePosterior ν a u p.1 p.2) := by
      obtain ⟨hFm, C, hC, hFb⟩ := hF
      exact jG.bdd_mul (c := C * (1 + ∑ k, p.2 k ^ 2))
        (integrable_posterior_of_tame (ν := ν) (a := a) hu ⟨hFm, C, hC, hFb⟩ p).1
        (.of_forall fun x => by simpa only [Real.norm_eq_abs] using hFb p x)
    have i3 : Integrable (fun x => F p x * G p x + d * F p x)
        (separablePosterior ν a u p.1 p.2) := jFG.add (jF.const_mul d)
    have i4 : Integrable (fun x => F p x * G p x + d * F p x + c * G p x)
        (separablePosterior ν a u p.1 p.2) := i3.add (jG.const_mul c)
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add jFG (jF.const_mul d),
      ← integral_add i3 (jG.const_mul c)]
    rw [show c * d = ∫ _, c * d ∂separablePosterior ν a u p.1 p.2 by simp,
      ← integral_add i4 (integrable_const _)]
    exact integral_congr_ae (.of_forall fun x => by ring)
  have j1 : Integrable (fun p => (∫ x, F p x * G p x ∂separablePosterior ν a u p.1 p.2) +
      d * ∫ x, F p x ∂separablePosterior ν a u p.1 p.2)
      (ν.prod (Measure.pi fun _ : K => gaussianReal 0 1)) := iFG.add (iF.const_mul d)
  have j2 : Integrable (fun p => (∫ x, F p x * G p x ∂separablePosterior ν a u p.1 p.2) +
      d * (∫ x, F p x ∂separablePosterior ν a u p.1 p.2) +
      c * ∫ x, G p x ∂separablePosterior ν a u p.1 p.2)
      (ν.prod (Measure.pi fun _ : K => gaussianReal 0 1)) := j1.add (iG.const_mul c)
  simp only [quenchedPosterior_def, hsplit]
  rw [integral_add j2 (integrable_const _), integral_add j1 (iG.const_mul c),
    integral_add iFG (iF.const_mul d), integral_const_mul, integral_const_mul]
  simp

/-! ### The two Nishimori identities and the Jensen step -/

omit [Fintype K] in
/-- `(∑_j u_j(x) ⟨u_j⟩)² ≤ ⟨q(x, x')²⟩`: Jensen's inequality in the second sample. -/
private theorem sq_sum_mean_mul_le {ρ : Measure α} [IsProbabilityMeasure ρ] (J : Finset K)
    (hu : ∀ k, Measurable (u k)) (hub : ∀ k x, |u k x| ≤ B) (x : α) :
    (∑ j ∈ J, (∫ x', u j x' ∂ρ) * u j x) ^ 2 ≤ ∫ x', sideOverlap J u x x' ^ 2 ∂ρ := by
  have hi (j : K) : Integrable (fun x' => u j x * u j x') ρ :=
    (integrable_of_measurable_bound (hu j) (hub j)).const_mul _
  have hPq : ∑ j ∈ J, (∫ x', u j x' ∂ρ) * u j x = ∫ x', sideOverlap J u x x' ∂ρ := by
    simp_rw [sideOverlap_def]
    rw [integral_finsetSum J fun j _ => hi j]
    exact Finset.sum_congr rfl fun j _ => by rw [integral_const_mul, mul_comm]
  have hq : Measurable fun x' => sideOverlap J u x x' :=
    (measurable_sideOverlap J hu).comp measurable_prodMk_left
  have hmem : MemLp (fun x' => sideOverlap J u x x') 2 ρ :=
    .of_bound hq.aestronglyMeasurable _ (.of_forall fun x' => by
      simpa only [Real.norm_eq_abs] using abs_sideOverlap_le J hub x x')
  have h := variance_nonneg (fun x' => sideOverlap J u x x') ρ
  rw [variance_eq_sub hmem, ← hPq] at h
  exact sub_nonneg.1 h

omit [Fintype K] in
private theorem integrable_integral_sideOverlap_sq {ρ : Measure α} [IsProbabilityMeasure ρ]
    (J : Finset K) (hu : ∀ k, Measurable (u k)) (hub : ∀ k x, |u k x| ≤ B) :
    Integrable (fun x => ∫ x', sideOverlap J u x x' ^ 2 ∂ρ) ρ := by
  refine integrable_of_measurable_bound ?_ (M := (J.card * (B * B)) ^ 2) fun x => ?_
  · exact (StronglyMeasurable.integral_prod_right' (ν := ρ)
      (f := fun q : α × α => sideOverlap J u q.1 q.2 ^ 2)
      ((measurable_sideOverlap J hu).pow_const 2).stronglyMeasurable).measurable
  · have h := norm_integral_le_of_ae_norm_le (μ := ρ) (C := (J.card * (B * B)) ^ 2)
      (f := fun x' => sideOverlap J u x x' ^ 2) (.of_forall fun x' => by
        rw [Real.norm_eq_abs, abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) (abs_sideOverlap_le J hub x x') 2)
    simpa only [Real.norm_eq_abs] using h

omit [Fintype K] in
/-- `⟨Q (Σ_j u_j ⟨u_j⟩)⟩ ≤ (⟨Q²⟩ + ⟨⟨q(x, x')²⟩⟩) / 2` for a probability measure `ρ` and the
overlap `q(x, x') = Σ_j u_j(x) u_j(x')`: AM--GM, then Jensen in `x'`. -/
private theorem sum_integral_mul_integral_le {ρ : Measure α} [IsProbabilityMeasure ρ]
    (J : Finset K) (hu : ∀ k, Measurable (u k)) (hub : ∀ k x, |u k x| ≤ B)
    {Q : α → ℝ} (hQ : Measurable Q) {M : ℝ} (hQb : ∀ x, |Q x| ≤ M) :
    ∑ j ∈ J, (∫ x, Q x * u j x ∂ρ) * ∫ x, u j x ∂ρ ≤
      ((∫ x, Q x ^ 2 ∂ρ) + ∫ x, ∫ x', sideOverlap J u x x' ^ 2 ∂ρ ∂ρ) / 2 := by
  set m : K → ℝ := fun j => ∫ x, u j x ∂ρ with hm
  set P : α → ℝ := fun x => ∑ j ∈ J, m j * u j x with hP
  have hPm : Measurable P := Finset.measurable_sum _ fun j _ => (hu j).const_mul _
  have hmb (j : K) : |m j| ≤ B := by
    have h := norm_integral_le_of_ae_norm_le (μ := ρ) (C := B) (f := u j)
      (.of_forall fun x => by simpa only [Real.norm_eq_abs] using hub j x)
    simpa only [Real.norm_eq_abs] using h
  have hPb (x : α) : |P x| ≤ J.card * (B * B) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [← nsmul_eq_mul]
    refine Finset.sum_le_card_nsmul _ _ _ fun j _ => ?_
    exact abs_mul_le_mul_of_abs_le (hmb j) (hub j x)
  have hui (j : K) : Integrable (fun x => Q x * u j x) ρ :=
    integrable_of_measurable_bound (hQ.mul (hu j)) (M := M * B) fun x =>
      abs_mul_le_mul_of_abs_le (hQb x) (hub j x)
  have hQ2 : Integrable (fun x => Q x ^ 2) ρ :=
    integrable_of_measurable_bound (hQ.pow_const 2) (M := M ^ 2) fun x => by
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hQb x) 2
  have hP2 : Integrable (fun x => P x ^ 2) ρ :=
    integrable_of_measurable_bound (hPm.pow_const 2) (M := (J.card * (B * B)) ^ 2) fun x => by
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hPb x) 2
  have hsum : ∑ j ∈ J, (∫ x, Q x * u j x ∂ρ) * m j = ∫ x, Q x * P x ∂ρ := by
    rw [Finset.sum_congr rfl fun j _ =>
        (integral_mul_const (μ := ρ) (m j) fun x => Q x * u j x).symm,
      ← integral_finsetSum J fun j _ => (hui j).mul_const _]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only [hP, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hi2 := integrable_integral_sideOverlap_sq (ρ := ρ) J hu hub
  have hQP : Integrable (fun x => Q x * P x) ρ :=
    integrable_of_measurable_bound (hQ.mul hPm) (M := M * (J.card * (B * B))) fun x =>
      abs_mul_le_mul_of_abs_le (hQb x) (hPb x)
  rw [hsum]
  have hAM : ∫ x, Q x * P x ∂ρ ≤ ∫ x, (Q x ^ 2 + P x ^ 2) / 2 ∂ρ :=
    integral_mono hQP ((hQ2.add hP2).div_const 2) fun x => by
      change _ ≤ (Q x ^ 2 + P x ^ 2) / 2
      nlinarith [sq_nonneg (Q x - P x)]
  refine hAM.trans ?_
  rw [integral_div, integral_add hQ2 hP2]
  linarith only [integral_mono hP2 hi2 (sq_sum_mean_mul_le (ρ := ρ) J hu hub)]

variable [StandardBorelSpace α] [Nonempty α]

omit [IsProbabilityMeasure ν] in
/-- **Nishimori identity** for a square-integrable function `g` of the signal:
`E ⟨g(ξ) g(x)⟩ = E ⟨g⟩²`. -/
theorem quenchedPosterior_mul_self_eq [IsProbabilityMeasure ν] {g : α → ℝ}
    (hu : ∀ k, Measurable (u k)) (hg : Measurable g) (hg2 : MemLp g 2 ν) (a : K → ℝ) :
    quenchedPosterior ν a u (fun p x => g p.1 * g x) =
      ∫ p, (∫ x, g x ∂separablePosterior ν a u p.1 p.2) ^ 2
        ∂ν.prod (Measure.pi fun _ : K => gaussianReal 0 1) := by
  simp only [quenchedPosterior_def, integral_const_mul,
    integral_mul_integral_separablePosterior_eq hu a hg hg2]

omit [IsProbabilityMeasure ν] in
/-- **The mean overlap of square-integrable functions.** For square-integrable functions `g j` of
the signal, `E ⟨∑ j, g_j(ξ) g_j(x)⟩ = ∑ j, E ⟨g_j⟩²`, by the Nishimori identity. The functions need
not be features of the channel. -/
theorem quenchedPosterior_sum_mul_eq [IsProbabilityMeasure ν] {J : Type*} (s : Finset J)
    {g : J → α → ℝ} (hu : ∀ k, Measurable (u k)) (hg : ∀ j, Measurable (g j))
    (hg2 : ∀ j, MemLp (g j) 2 ν) (a : K → ℝ) :
    quenchedPosterior ν a u (fun p x => ∑ j ∈ s, g j p.1 * g j x) =
      ∑ j ∈ s, ∫ p, (∫ x, g j x ∂separablePosterior ν a u p.1 p.2) ^ 2
        ∂ν.prod (Measure.pi fun _ : K => gaussianReal 0 1) := by
  have hi (j : J) := ((hg2 j).comp_fst (Measure.pi fun _ : K => gaussianReal 0 1)).integrable_mul
    (memLp_two_integral_separablePosterior hu (hg j) (hg2 j) a)
  simp only [← integral_mul_integral_separablePosterior_eq hu a (hg _) (hg2 _)]
  rw [quenchedPosterior_def, ← integral_finsetSum _ fun j _ => by exact hi j]
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  dsimp only
  rw [integral_finsetSum _ fun j _ => (integrable_separablePosterior_of_integrable hu
    ((hg2 j).integrable one_le_two) a p.1 p.2).const_mul _]
  simp only [integral_const_mul]

include hu in
/-- `E ⟨Q²⟩ = E ⟨⟨q(x, x')²⟩⟩`. -/
private theorem quenched_sq_sideOverlap_eq (J : Finset K)
    (hub : ∀ k x, |u k x| ≤ B) :
    quenchedPosterior ν a u (fun p x => sideOverlap J u p.1 x ^ 2) =
      ∫ p, ∫ x, ∫ x', sideOverlap J u x x' ^ 2 ∂separablePosterior ν a u p.1 p.2
        ∂separablePosterior ν a u p.1 p.2
        ∂ν.prod (Measure.pi fun _ : K => gaussianReal 0 1) := by
  have hm : Measurable (Function.uncurry fun x₁ x₂ => sideOverlap J u x₁ x₂ ^ 2) := by
    simp only [sideOverlap_def, Function.uncurry_def]
    exact (Finset.measurable_sum _ fun j _ =>
      ((hu j).comp measurable_fst).mul ((hu j).comp measurable_snd)).pow_const 2
  have h := integral_tilted_gaussianSignal_pair_eq (ν := ν) (g := fun x k => a k * u k x)
    (measurable_separableSignal hu a) (f := fun x₁ x₂ => sideOverlap J u x₁ x₂ ^ 2) hm
    (B := (J.card * (B * B)) ^ 2) (fun x₁ x₂ => by
      rw [abs_pow, sideOverlap_def]
      refine pow_le_pow_left₀ (abs_nonneg _) ((Finset.abs_sum_le_sum_abs _ _).trans ?_) 2
      rw [← nsmul_eq_mul]
      refine Finset.sum_le_card_nsmul _ _ _ fun j _ => ?_
      exact abs_mul_le_mul_of_abs_le (hub j x₁) (hub j x₂))
  simpa only [quenchedPosterior_def, separablePosterior_def] using h

/-! ### The inequality -/

omit [StandardBorelSpace α] [Nonempty α] in
include hu in
/-- `E ⟨F L⟩` for an observable `F` of the hidden signal and the sample, after integration by
parts. -/
private theorem quenched_mul_sideDerivative (hB : 0 ≤ B) (hub : ∀ k x, |u k x| ≤ B)
    (J : Finset K) (hJ : ∀ j ∈ J, a j ≠ 0) {F : α → α → ℝ} (hF : Measurable (Function.uncurry F))
    {M : ℝ} (hM : 0 ≤ M) (hFb : ∀ ξ x, |F ξ x| ≤ M) :
    Integrable (fun p : α × (K → ℝ) => ∑ j ∈ J,
        ((∫ x, F p.1 x * u j x ∂separablePosterior ν a u p.1 p.2) *
            (∫ x, u j x ∂separablePosterior ν a u p.1 p.2) / 2 -
          u j p.1 * ∫ x, F p.1 x * u j x ∂separablePosterior ν a u p.1 p.2))
        (ν.prod (Measure.pi fun _ : K => gaussianReal 0 1)) ∧
      quenchedPosterior ν a u (fun p x => F p.1 x * sideDerivative J a u p.1 p.2 x) =
        ∫ p, ∑ j ∈ J,
          ((∫ x, F p.1 x * u j x ∂separablePosterior ν a u p.1 p.2) *
              (∫ x, u j x ∂separablePosterior ν a u p.1 p.2) / 2 -
            u j p.1 * ∫ x, F p.1 x * u j x ∂separablePosterior ν a u p.1 p.2)
          ∂ν.prod (Measure.pi fun _ : K => gaussianReal 0 1) := by
  have hbdd {G : α × (K → ℝ) → α → ℝ} (hG : Measurable (Function.uncurry G)) {C : ℝ}
      (hb : ∀ p x, |G p x| ≤ C) (p : α × (K → ℝ)) :
      |∫ x, G p x ∂separablePosterior ν a u p.1 p.2| ≤ C := by
    have := isProbabilityMeasure_separablePosterior (ν := ν) hu a p.1 p.2
    have h := norm_integral_le_of_ae_norm_le (μ := separablePosterior ν a u p.1 p.2)
      (C := C) (f := G p) (.of_forall fun x => by simpa only [Real.norm_eq_abs] using hb p x)
    simpa only [Real.norm_eq_abs] using h
  have hFu (j : K) : Measurable (Function.uncurry fun (p : α × (K → ℝ)) x => F p.1 x * u j x) :=
    (hF.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).mul
      ((hu j).comp measurable_snd)
  have hFub (j : K) (p : α × (K → ℝ)) (x : α) : |F p.1 x * u j x| ≤ M * B :=
    abs_mul_le_mul_of_abs_le (hFb _ _) (hub j x)
  have huj (j : K) : Measurable (Function.uncurry fun (_ : α × (K → ℝ)) x => u j x) :=
    (hu j).comp measurable_snd
  have hint : Integrable (fun p : α × (K → ℝ) => ∑ j ∈ J,
      ((∫ x, F p.1 x * u j x ∂separablePosterior ν a u p.1 p.2) *
          (∫ x, u j x ∂separablePosterior ν a u p.1 p.2) / 2 -
        u j p.1 * ∫ x, F p.1 x * u j x ∂separablePosterior ν a u p.1 p.2))
      (ν.prod (Measure.pi fun _ : K => gaussianReal 0 1)) := by
    refine integrable_finsetSum J fun j _ => Integrable.sub ?_ ?_
    · refine integrable_of_measurable_bound
        (((measurable_integral_separablePosterior_joint hu a (hFu j)).mul
          (measurable_integral_separablePosterior_joint hu a (huj j))).div_const 2)
        (M := M * B * B / 2) fun p => ?_
      rw [abs_div, abs_mul, abs_two]
      exact div_le_div_of_nonneg_right (mul_le_mul (hbdd (hFu j) (hFub j) p)
        (hbdd (huj j) (fun _ x => hub j x) p) (abs_nonneg _) (mul_nonneg hM hB)) zero_le_two
    · refine integrable_of_measurable_bound
        (((hu j).comp measurable_fst).mul
          (measurable_integral_separablePosterior_joint hu a (hFu j)))
        (M := B * (M * B)) fun p => ?_
      exact abs_mul_le_mul_of_abs_le (hub _ _) (hbdd (hFu j) (hFub j) p)
  refine ⟨hint, ?_⟩
  have hFt : IsTame fun (p : α × (K → ℝ)) x => F p.1 x :=
    isTame_of_bounded (hF.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
      hM fun p x => hFb p.1 x
  have hL := isTame_sideDerivative (a := a) hu J hB hub
  have hFL := integrable_quenched_mul (ν := ν) (a := a) hu hFt hL
  rw [quenchedPosterior_def, integral_prod _ hFL, integral_prod _ hint]
  refine integral_congr_ae (.of_forall fun ξ => ?_)
  exact integral_posterior_mul_sideDerivative hu hub ξ J hJ
    (hF.comp measurable_prodMk_left) hM (hFb ξ)

omit [StandardBorelSpace α] [Nonempty α] in
include hu in
private theorem quenched_sq_mul_add {F G : α × (K → ℝ) → α → ℝ} (hF : IsTame F)
    (hG : IsTame G) (c : ℝ) :
    quenchedPosterior ν a u (fun p x => (c * F p x + G p x) * (c * F p x + G p x)) =
      c ^ 2 * quenchedPosterior ν a u (fun p x => F p x * F p x) +
        2 * c * quenchedPosterior ν a u (fun p x => F p x * G p x) +
        quenchedPosterior ν a u (fun p x => G p x * G p x) := by
  have hsplit (p : α × (K → ℝ)) : ∫ x, (c * F p x + G p x) * (c * F p x + G p x)
        ∂separablePosterior ν a u p.1 p.2 =
      c ^ 2 * ∫ x, F p x * F p x ∂separablePosterior ν a u p.1 p.2 +
        2 * c * ∫ x, F p x * G p x ∂separablePosterior ν a u p.1 p.2 +
        ∫ x, G p x * G p x ∂separablePosterior ν a u p.1 p.2 := by
    have hmul {F G : α × (K → ℝ) → α → ℝ} (hF : IsTame F) (hG : IsTame G) :
        Integrable (fun x => F p x * G p x) (separablePosterior ν a u p.1 p.2) := by
      have jF := integrable_posterior_of_tame (ν := ν) (a := a) hu hF p
      have jG := integrable_posterior_of_tame (ν := ν) (a := a) hu hG p
      obtain ⟨-, C, -, hFb⟩ := hF
      exact jG.bdd_mul (c := C * (1 + ∑ k, p.2 k ^ 2)) jF.1
        (.of_forall fun x => by simpa only [Real.norm_eq_abs] using hFb p x)
    have j1 : Integrable (fun x => c ^ 2 * (F p x * F p x) + 2 * c * (F p x * G p x))
        (separablePosterior ν a u p.1 p.2) :=
      ((hmul hF hF).const_mul _).add ((hmul hF hG).const_mul _)
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add ((hmul hF hF).const_mul _) ((hmul hF hG).const_mul _),
      ← integral_add j1 (hmul hG hG)]
    exact integral_congr_ae (.of_forall fun x => by ring)
  have iFF := integrable_quenched_mul (ν := ν) (a := a) hu hF hF
  have iFG := integrable_quenched_mul (ν := ν) (a := a) hu hF hG
  have iGG := integrable_quenched_mul (ν := ν) (a := a) hu hG hG
  have j1 : Integrable (fun p => c ^ 2 * (∫ x, F p x * F p x ∂separablePosterior ν a u p.1 p.2) +
      2 * c * ∫ x, F p x * G p x ∂separablePosterior ν a u p.1 p.2)
      (ν.prod (Measure.pi fun _ : K => gaussianReal 0 1)) :=
    (iFF.const_mul _).add (iFG.const_mul _)
  simp only [quenchedPosterior_def, hsplit]
  rw [integral_add j1 iGG, integral_add (iFF.const_mul _) (iFG.const_mul _), integral_const_mul,
    integral_const_mul]

omit [StandardBorelSpace α] [Nonempty α] in
private theorem isTame_add_const {F : α × (K → ℝ) → α → ℝ} (hF : IsTame F) (c : ℝ) :
    IsTame fun p x => F p x + c := by
  obtain ⟨hm, C, hC, hb⟩ := hF
  refine ⟨hm.add_const c, C + |c|, add_nonneg hC (abs_nonneg c), fun p x => ?_⟩
  rw [add_mul]
  exact (abs_add_le _ _).trans (add_le_add (hb p x) (le_mul_of_one_le_right (abs_nonneg c)
    (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _))))

/-! ### The inequality -/

omit [Fintype K] [StandardBorelSpace α] [Nonempty α] in
/-- `⟨⟨q(x, x')²⟩⟩` is a finite sum of squared posterior moments. -/
private theorem integral_integral_sideOverlap_sq (J : Finset K) (hu : ∀ k, Measurable (u k))
    (hub : ∀ k x, |u k x| ≤ B) (ρ : Measure α) [IsProbabilityMeasure ρ] :
    ∫ x, ∫ x', sideOverlap J u x x' ^ 2 ∂ρ ∂ρ =
      ∑ i ∈ J, ∑ k ∈ J, (∫ x, u i x * u k x ∂ρ) ^ 2 := by
  have hi (i k : K) : Integrable (fun x => u i x * u k x) ρ :=
    integrable_of_measurable_bound ((hu i).mul (hu k)) (M := B * B) fun x =>
      abs_mul_le_mul_of_abs_le (hub i x) (hub k x)
  have hin (x : α) : ∫ x', sideOverlap J u x x' ^ 2 ∂ρ =
      ∑ i ∈ J, ∑ k ∈ J, u i x * u k x * ∫ x', u i x' * u k x' ∂ρ := by
    have h (x' : α) : sideOverlap J u x x' ^ 2 =
        ∑ i ∈ J, ∑ k ∈ J, u i x * u k x * (u i x' * u k x') := by
      rw [sideOverlap_def, sq, Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring
    simp_rw [h]
    rw [integral_finsetSum J fun i _ => integrable_finsetSum J fun k _ => (hi i k).const_mul _]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum J fun k _ => (hi i k).const_mul _]
    exact Finset.sum_congr rfl fun k _ => integral_const_mul _ _
  simp_rw [hin]
  rw [integral_finsetSum J fun i _ => integrable_finsetSum J fun k _ => (hi i k).mul_const _]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum J fun k _ => (hi i k).mul_const _]
  exact Finset.sum_congr rfl fun k _ => by rw [integral_mul_const, sq]

omit [StandardBorelSpace α] [Nonempty α] in
include hu in
private theorem integrable_sq_mean_mul (hB : 0 ≤ B) (hub : ∀ k x, |u k x| ≤ B) (i k : K) :
    Integrable (fun p : α × (K → ℝ) =>
        (∫ x, u i x * u k x ∂separablePosterior ν a u p.1 p.2) ^ 2)
      (ν.prod (Measure.pi fun _ : K => gaussianReal 0 1)) := by
  refine integrable_of_measurable_bound ((measurable_integral_separablePosterior_joint hu a
    (G := fun _ x => u i x * u k x)
    (((hu i).comp measurable_snd).mul ((hu k).comp measurable_snd))).pow_const 2)
    (M := (B * B) ^ 2) fun p => ?_
  have := isProbabilityMeasure_separablePosterior (ν := ν) hu a p.1 p.2
  have h := norm_integral_le_of_ae_norm_le (μ := separablePosterior ν a u p.1 p.2)
    (C := B * B) (f := fun x => u i x * u k x) (.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hub i x) (hub k x) (abs_nonneg _) hB)
  simp only [Real.norm_eq_abs] at h
  rw [abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) h 2

omit [Fintype K] [StandardBorelSpace α] [Nonempty α] in
/-- The integrated-by-parts form of `⟨Q L⟩` is at most `⟨⟨q²⟩⟩ / 4 - 3 ⟨Q²⟩ / 4`. -/
private theorem sum_sideOverlap_term_le {ρ : Measure α} [IsProbabilityMeasure ρ] (J : Finset K)
    (hu : ∀ k, Measurable (u k)) (hub : ∀ k x, |u k x| ≤ B) (ξ : α) :
    ∑ j ∈ J, ((∫ x, sideOverlap J u ξ x * u j x ∂ρ) * (∫ x, u j x ∂ρ) / 2 -
        u j ξ * ∫ x, sideOverlap J u ξ x * u j x ∂ρ) ≤
      (∫ x, ∫ x', sideOverlap J u x x' ^ 2 ∂ρ ∂ρ) / 4 -
        3 / 4 * ∫ x, sideOverlap J u ξ x * sideOverlap J u ξ x ∂ρ := by
  have hQm : Measurable fun x => sideOverlap J u ξ x :=
    (measurable_sideOverlap J hu).comp measurable_prodMk_left
  have hsq : ∑ j ∈ J, u j ξ * ∫ x, sideOverlap J u ξ x * u j x ∂ρ =
      ∫ x, sideOverlap J u ξ x * sideOverlap J u ξ x ∂ρ := by
    have hi (j : K) : Integrable (fun x => sideOverlap J u ξ x * u j x) ρ :=
      integrable_of_measurable_bound (hQm.mul (hu j)) (M := J.card * (B * B) * B) fun x =>
        abs_mul_le_mul_of_abs_le (abs_sideOverlap_le J hub _ _) (hub j x)
    simp_rw [← integral_const_mul]
    rw [← integral_finsetSum J fun j _ => (hi j).const_mul _]
    refine integral_congr_ae (.of_forall fun x => ?_)
    have e : ∑ j ∈ J, u j ξ * (sideOverlap J u ξ x * u j x) =
        sideOverlap J u ξ x * ∑ j ∈ J, u j ξ * u j x := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    exact e.trans (by rw [← sideOverlap_def])
  have h := sum_integral_mul_integral_le (ρ := ρ) J hu hub hQm (abs_sideOverlap_le J hub ξ)
  simp_rw [sq (sideOverlap J u ξ _)] at h
  rw [Finset.sum_sub_distrib, ← Finset.sum_div, hsq]
  linarith only [h]

include hu in
/-- `E⟨Q L⟩ ≤ -E⟨Q²⟩ / 2`. -/
private theorem quenched_sideOverlap_mul_sideDerivative_le (hB : 0 ≤ B)
    (hub : ∀ k x, |u k x| ≤ B) (J : Finset K) (hJ : ∀ j ∈ J, a j ≠ 0) :
    quenchedPosterior ν a u (fun p x => sideOverlap J u p.1 x *
        sideDerivative J a u p.1 p.2 x) ≤
      -quenchedPosterior ν a u (fun p x => sideOverlap J u p.1 x * sideOverlap J u p.1 x) / 2 := by
  set P := ν.prod (Measure.pi fun _ : K => gaussianReal 0 1) with hP
  have hM : (0 : ℝ) ≤ J.card * (B * B) := by positivity
  obtain ⟨hint, heq⟩ := quenched_mul_sideDerivative (ν := ν) (a := a) hu hB hub J hJ
    (measurable_sideOverlap J hu) hM (abs_sideOverlap_le J hub)
  have hQt := isTame_sideOverlap hu J hB hub
  have iQQ := integrable_quenched_mul (ν := ν) (a := a) hu hQt hQt
  set V : α × (K → ℝ) → ℝ := fun p => ∫ x, ∫ x', sideOverlap J u x x' ^ 2
    ∂separablePosterior ν a u p.1 p.2 ∂separablePosterior ν a u p.1 p.2 with hV
  have hVsum (p : α × (K → ℝ)) : V p = ∑ i ∈ J, ∑ k ∈ J,
      (∫ x, u i x * u k x ∂separablePosterior ν a u p.1 p.2) ^ 2 := by
    have := isProbabilityMeasure_separablePosterior (ν := ν) hu a p.1 p.2
    exact integral_integral_sideOverlap_sq J hu hub _
  have iV : Integrable V P := by
    rw [show V = _ from funext hVsum]
    exact integrable_finsetSum J fun i _ => integrable_finsetSum J fun k _ =>
      integrable_sq_mean_mul (ν := ν) (a := a) hu hB hub i k
  have hpt (p : α × (K → ℝ)) := by
    have := isProbabilityMeasure_separablePosterior (ν := ν) hu a p.1 p.2
    exact sum_sideOverlap_term_le (ρ := separablePosterior ν a u p.1 p.2) J hu hub p.1
  have hVQ : ∫ p, V p ∂P =
      quenchedPosterior ν a u (fun p x => sideOverlap J u p.1 x * sideOverlap J u p.1 x) := by
    rw [hV, hP, ← quenched_sq_sideOverlap_eq hu J hub]
    simp_rw [sq]
  rw [heq]
  have j1 : Integrable (fun p => V p / 4) P := iV.div_const 4
  have j2 := iQQ.const_mul (3 / 4)
  have j3 : Integrable (fun p => V p / 4 - 3 / 4 * ∫ x, sideOverlap J u p.1 x *
      sideOverlap J u p.1 x ∂separablePosterior ν a u p.1 p.2) P := j1.sub j2
  refine (integral_mono hint j3 hpt).trans_eq ?_
  rw [integral_sub j1 j2, integral_div, integral_const_mul, hVQ, quenchedPosterior_def]
  ring

include hu in
/-- `E⟨L⟩ = -E⟨Q⟩ / 2`. -/
private theorem quenched_sideDerivative_eq (hB : 0 ≤ B) (hub : ∀ k x, |u k x| ≤ B)
    (J : Finset K) (hJ : ∀ j ∈ J, a j ≠ 0) :
    quenchedPosterior ν a u (fun p x => sideDerivative J a u p.1 p.2 x) =
      -quenchedPosterior ν a u (fun p x => sideOverlap J u p.1 x) / 2 := by
  set P := ν.prod (Measure.pi fun _ : K => gaussianReal 0 1) with hP
  set m : K → α × (K → ℝ) → ℝ := fun j p => ∫ x, u j x ∂separablePosterior ν a u p.1 p.2 with hm
  have hmm (j : K) : Measurable (m j) := measurable_integral_separablePosterior_joint hu a
    (G := fun _ x => u j x) ((hu j).comp measurable_snd)
  have hmb (j : K) (p : α × (K → ℝ)) : |m j p| ≤ B := by
    have := isProbabilityMeasure_separablePosterior (ν := ν) hu a p.1 p.2
    have h := norm_integral_le_of_ae_norm_le (μ := separablePosterior ν a u p.1 p.2)
      (C := B) (f := u j) (.of_forall fun x => by simpa only [Real.norm_eq_abs] using hub j x)
    simpa only [Real.norm_eq_abs] using h
  have i1 (j : K) : Integrable (fun p => m j p ^ 2) P :=
    integrable_of_measurable_bound ((hmm j).pow_const 2) (M := B ^ 2) fun p => by
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hmb j p) 2
  have i2 (j : K) : Integrable (fun p => u j p.1 * m j p) P :=
    integrable_of_measurable_bound (((hu j).comp measurable_fst).mul (hmm j)) (M := B * B)
      fun p => abs_mul_le_mul_of_abs_le (hub _ _) (hmb j p)
  have hL := (quenched_mul_sideDerivative (ν := ν) (a := a) hu hB hub J hJ
    (F := fun _ _ => 1) measurable_const zero_le_one (fun _ _ => by simp)).2
  simp only [one_mul] at hL
  have hQ : quenchedPosterior ν a u (fun p x => sideOverlap J u p.1 x) =
      ∑ j ∈ J, ∫ p, u j p.1 * m j p ∂P := by
    rw [quenchedPosterior_def, ← integral_finsetSum J fun j _ => i2 j]
    refine integral_congr_ae (.of_forall fun p => ?_)
    have := isProbabilityMeasure_separablePosterior (ν := ν) hu a p.1 p.2
    simp only [sideOverlap_def, hm]
    rw [integral_finsetSum J fun j _ => ?_]
    · exact Finset.sum_congr rfl fun j _ => integral_const_mul _ _
    · exact (integrable_of_measurable_bound (hu j) (hub j)).const_mul _
  have i3 (j : K) : Integrable (fun p => m j p * m j p / 2) P := by
    simpa only [sq] using (i1 j).div_const 2
  rw [hL, hQ, integral_finsetSum J fun j _ => by exact (i3 j).sub (i2 j), neg_div,
    Finset.sum_div, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hN : ∫ p, u j p.1 * m j p ∂P = ∫ p, m j p ^ 2 ∂P :=
    integral_mul_integral_separablePosterior_eq hu a (hu j)
      (.of_bound (hu j).aestronglyMeasurable B (ae_of_all _ (hub j)))
  rw [show (∫ p, (m j p * m j p / 2 - u j p.1 * m j p) ∂P) =
      (∫ p, m j p ^ 2 ∂P) / 2 - ∫ p, u j p.1 * m j p ∂P by
    rw [integral_sub (i3 j) (i2 j), integral_div]; simp_rw [sq], hN]
  ring

include hu in
/-- `E⟨(Q - E⟨Q⟩)(L - E⟨L⟩)⟩ ≤ -E⟨(Q - E⟨Q⟩)²⟩ / 2`. -/
private theorem quenched_cross_le (hB : 0 ≤ B) (hub : ∀ k x, |u k x| ≤ B) (J : Finset K)
    (hJ : ∀ j ∈ J, a j ≠ 0) {Q L : α × (K → ℝ) → α → ℝ}
    (hQ : Q = fun p x => sideOverlap J u p.1 x)
    (hL : L = fun p x => sideDerivative J a u p.1 p.2 x) :
    quenchedPosterior ν a u (fun p x => (Q p x + -quenchedPosterior ν a u Q) *
        (L p x + -quenchedPosterior ν a u L)) ≤
      -quenchedPosterior ν a u (fun p x => (Q p x + -quenchedPosterior ν a u Q) *
        (Q p x + -quenchedPosterior ν a u Q)) / 2 := by
  have hQt : IsTame Q := hQ ▸ isTame_sideOverlap hu J hB hub
  have hLt : IsTame L := hL ▸ isTame_sideDerivative hu J hB hub
  have hqQ : quenchedPosterior ν a u (fun p x => Q p x * L p x) ≤
      -quenchedPosterior ν a u (fun p x => Q p x * Q p x) / 2 := by
    rw [hQ, hL]
    exact quenched_sideOverlap_mul_sideDerivative_le hu hB hub J hJ
  have hL0 : quenchedPosterior ν a u L = -quenchedPosterior ν a u Q / 2 := by
    rw [hQ, hL]
    exact quenched_sideDerivative_eq hu hB hub J hJ
  rw [quenched_mul_add_const hu hQt hLt, quenched_mul_add_const hu hQt hQt, hL0]
  nlinarith only [hqQ]

include hu in
/-- **Overlap fluctuations from side-channel fluctuations:**
`E⟨(Q - E⟨Q⟩)²⟩ ≤ 4 E⟨(L - E⟨L⟩)²⟩`, for every prior and every family of bounded features. -/
theorem quenchedPosterior_sq_sideOverlap_sub_le (hB : 0 ≤ B) (hub : ∀ k x, |u k x| ≤ B)
    (J : Finset K) (hJ : ∀ j ∈ J, a j ≠ 0) :
    quenchedPosterior ν a u (fun p x => (sideOverlap J u p.1 x -
        quenchedPosterior ν a u fun p x => sideOverlap J u p.1 x) ^ 2) ≤
      4 * quenchedPosterior ν a u (fun p x => (sideDerivative J a u p.1 p.2 x -
        quenchedPosterior ν a u fun p x => sideDerivative J a u p.1 p.2 x) ^ 2) := by
  set Q : α × (K → ℝ) → α → ℝ := fun p x => sideOverlap J u p.1 x with hQdef
  set L : α × (K → ℝ) → α → ℝ := fun p x => sideDerivative J a u p.1 p.2 x with hLdef
  have hcross := quenched_cross_le (ν := ν) (a := a) hu hB hub J hJ hQdef hLdef
  have hs (G : α × (K → ℝ) → α → ℝ) (c : ℝ) : quenchedPosterior ν a u (fun p x =>
      (G p x - c) ^ 2) = quenchedPosterior ν a u (fun p x => (G p x + -c) * (G p x + -c)) := by
    simp_rw [sq, sub_eq_add_neg]
  rw [hs, hs]
  have hQ := isTame_add_const (isTame_sideOverlap hu J hB hub)
    (-quenchedPosterior ν a u Q)
  have hL := isTame_add_const (isTame_sideDerivative (a := a) hu J hB hub)
    (-quenchedPosterior ν a u L)
  have h0 : 0 ≤ quenchedPosterior ν a u (fun p x =>
      (1 / 2 * (Q p x + -quenchedPosterior ν a u Q) + (L p x + -quenchedPosterior ν a u L)) *
        (1 / 2 * (Q p x + -quenchedPosterior ν a u Q) +
          (L p x + -quenchedPosterior ν a u L))) :=
    integral_nonneg fun p => integral_nonneg fun x => mul_self_nonneg _
  rw [quenched_sq_mul_add hu hQ hL] at h0
  linarith only [h0, hcross]

end ProbabilityTheory
