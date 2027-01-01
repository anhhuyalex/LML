/-
Copyright (c) 2027 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Moments.Variance
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.TendstoOfConcentration
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.DominatedTestFunctions
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.AffineCompositionInMean
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.ChangeOfVariables
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Moments.ExpSq
import LeanMachineLearning.ForMathlib.Probability.SampleMeanL1
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.StandardVector.InnerPowMoments
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Gaussian.PolynomialMemLp

/-!
# The input of a generalized linear model is asymptotically Gaussian

The input of one observation of a generalized linear model is `s = n^(-1/2) ∑ i, u i * x i`, where
the `n` entries `u i` of a row of the design are standard Gaussian variables and the coordinates
`x i` of the signal are independent with the law `μ`. Given the signal, `s` is a Gaussian variable
with the variance `n⁻¹ ∑ i, x i ^ 2`, which converges to the second moment `ρ` of `μ`. So the mean
of every bounded measurable function of `s` converges to its mean for the variance `ρ`. Only the
second moment of the prior has to be finite, and `ρ = 0` is allowed.

## Main results

* `ProbabilityTheory.integral_comp_sum_mul_pi_gaussianReal`: the law of the input given the signal.
* `ProbabilityTheory.tendsto_integral_comp_sum_mul_gaussianReal`: the convergence of the means.
* `ProbabilityTheory.tendsto_integral_sum_mul_gaussianReal_of_le`: the convergence for
  unbounded functions, if it holds for a function that dominates them.
* `ProbabilityTheory.integrable_and_integral_sum_mul_sq`: the second moment of the input.
* `ProbabilityTheory.integrable_and_integral_sum_mul_pow_four`: the fourth moment of the input.

## References

* No source found for this form of the statement. It is the reason why the output channel of the
  replica-symmetric formula of a generalized linear model has a Gaussian input, see J. Barbier,
  F. Krzakala, N. Macris, L. Miolane and L. Zdeborová, *Optimal errors and phase transitions in
  high-dimensional generalized linear models*, PNAS (2019), arXiv:1708.03395.
-/

public section

open MeasureTheory Real Set Filter
open scoped Topology

namespace ProbabilityTheory

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {F : ℝ → ℝ} {K : ℝ}

/-- **Given the signal `x`, the input of a generalized linear model is a centered Gaussian
variable** with the variance `n⁻¹ ∑ i, x i ^ 2`. -/
theorem integral_comp_sum_mul_pi_gaussianReal {ι : Type*} [Fintype ι] (hF : Measurable F)
    (x : ι → ℝ) : ∫ u : ι → ℝ, F ((√(Fintype.card ι))⁻¹ * ∑ i, u i * x i)
        ∂(Measure.pi fun _ => gaussianReal 0 1) =
      ∫ z, F (√((Fintype.card ι : ℝ)⁻¹ * ∑ i, x i ^ 2) * z) ∂gaussianReal 0 1 := by
  obtain ⟨a, ha⟩ : ∃ a : ι → ℝ, a = fun i => (√(Fintype.card ι))⁻¹ * x i := ⟨_, rfl⟩
  have h1 (u : ι → ℝ) : (√(Fintype.card ι))⁻¹ * ∑ i, u i * x i = a ⬝ᵥ u := by
    rw [ha, dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have h2 : ((a ⬝ᵥ a).toNNReal : ℝ) = (Fintype.card ι : ℝ)⁻¹ * ∑ i, x i ^ 2 := by
    have h : 0 ≤ a ⬝ᵥ a := Finset.sum_nonneg fun i _ => mul_self_nonneg _
    rw [Real.coe_toNNReal _ h, ha, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_mul_mul_comm, ← mul_inv, mul_self_sqrt (Nat.cast_nonneg _), sq]
  have h3 : Measurable fun u : ι → ℝ => a ⬝ᵥ u := by
    simp only [dotProduct]
    fun_prop
  simp only [h1]
  rw [← integral_map h3.aemeasurable hF.aestronglyMeasurable, map_dotProduct_pi_gaussianReal]
  rw [gaussianReal_zero_eq_map_sqrt_mul, h2, integral_map (by fun_prop) hF.aestronglyMeasurable]

/-- **The input of a generalized linear model is asymptotically Gaussian.** Let the coordinates of
the signal be independent with the law `μ`, whose second moment `ρ` is finite, and let the entries
of the design be standard Gaussian. If the number `n` of coordinates tends to infinity, then the
mean of a bounded measurable function of the input `n^(-1/2) ∑ i, u i * x i` tends to its mean for a
centered Gaussian variable of variance `ρ`. -/
theorem tendsto_integral_comp_sum_mul_gaussianReal {T : Type*} {l : Filter T} {ι : T → Type*}
    [∀ i, Fintype (ι i)] (h2 : Integrable (fun x => x ^ 2) μ) (hF : Measurable F)
    (hK : ∀ s, |F s| ≤ K) (hcard : Tendsto (fun i => Fintype.card (ι i)) l atTop) :
    Tendsto (fun i => ∫ u : ι i → ℝ, ∫ x : ι i → ℝ, F ((√(Fintype.card (ι i)))⁻¹ * ∑ j, u j * x j)
        ∂(Measure.pi fun _ => μ) ∂Measure.pi fun _ => gaussianReal 0 1) l
      (𝓝 (∫ z, F (√(∫ x, x ^ 2 ∂μ) * z) ∂gaussianReal 0 1)) := by
  have h3 (i : T) : Measurable fun p : (ι i → ℝ) × (ι i → ℝ) =>
      F ((√(Fintype.card (ι i)))⁻¹ * ∑ j, p.1 j * p.2 j) := by fun_prop
  have h4 (i : T) := integral_integral_swap (μ := Measure.pi fun _ : ι i => gaussianReal 0 1)
    (ν := Measure.pi fun _ : ι i => μ)
    (f := fun u x => F ((√(Fintype.card (ι i)))⁻¹ * ∑ j, u j * x j))
    (.of_bound (h3 i).aestronglyMeasurable K (.of_forall fun p => hK _))
  simp only [h4, integral_comp_sum_mul_pi_gaussianReal hF]
  have hρ : 0 ≤ ∫ x, x ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
  rcases hρ.eq_or_lt with h0 | h0
  · -- the prior is the point mass at zero
    have h5 : ∀ᵐ x ∂μ, x = 0 := ((integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) h2).1
      h0.symm).mono fun x hx => pow_eq_zero_iff two_ne_zero |>.1 hx
    refine tendsto_const_nhds.congr fun i => ?_
    have h6 : ∀ᵐ x : ι i → ℝ ∂Measure.pi fun _ => μ, ∀ j, x j = 0 :=
      ae_all_iff.2 fun j => (measurePreserving_eval (fun _ => μ) j).quasiMeasurePreserving.ae h5
    rw [← h0, integral_congr_ae (h6.mono fun x hx => by simp only [hx]; rfl)]
    simp
  · have hH : ContinuousAt (fun s => ∫ z, F (√s * z) ∂gaussianReal 0 1) (∫ x, x ^ 2 ∂μ) := by
      have h := tendsto_integral_comp_add_mul_gaussianReal (a := fun _ => 0) (a₀ := 0)
        tendsto_const_nhds (continuous_sqrt.tendsto (∫ x, x ^ 2 ∂μ)) (sqrt_pos.2 h0).ne' hF hK
      simp only [zero_add] at h
      exact h
    have hHm : Measurable fun s => ∫ z, F (√s * z) ∂gaussianReal 0 1 :=
      (hF.comp (f := fun p : ℝ × ℝ => √p.1 * p.2) (by fun_prop)).stronglyMeasurable
        |>.integral_prod_right'.measurable
    refine tendsto_integral_comp_of_tendsto_measureReal_le_dist (C := K) _
      (g := fun s => ∫ z, F (√s * z) ∂gaussianReal 0 1) hH (fun i =>
      (hHm.comp (f := fun x : ι i → ℝ => (Fintype.card (ι i) : ℝ)⁻¹ * ∑ j, x j ^ 2)
        (by fun_prop)).aestronglyMeasurable) (.of_forall fun i => .of_forall fun x => ?_)
      fun ε hε => ?_
    · exact (norm_integral_le_of_norm_le_const (.of_forall fun z => hK _)).trans_eq (by simp)
    · have h7 := (tendsto_integral_norm_inv_card_smul_sum_sub (ι := ι) h2 hcard).div_const ε
      rw [zero_div] at h7
      refine squeeze_zero (fun _ => measureReal_nonneg) (fun i => ?_) h7
      rw [le_div_iff₀ hε, mul_comm]
      have h8 : Integrable (fun x : ι i → ℝ => ∑ j, x j ^ 2) (Measure.pi fun _ => μ) :=
        integrable_finsetSum _ fun j _ =>
          (measurePreserving_eval (fun _ => μ) j).integrable_comp_of_integrable h2
      exact mul_meas_ge_le_integral_of_nonneg (.of_forall fun _ => norm_nonneg _)
        ((h8.const_mul _).sub (integrable_const _)).norm ε

/-- **The input of a generalized linear model is asymptotically Gaussian, for unbounded
functions.** Let `η i` be the law of the input, and let `η₀` be the centered Gaussian law of
variance `ρ`. If `∫ w ∂(η i)` converges to `∫ w ∂η₀`, then `∫ F ∂(η i)` converges to `∫ F ∂η₀` for
every measurable function `F` with `|F| ≤ w`. -/
theorem tendsto_integral_sum_mul_gaussianReal_of_le {T : Type*} {l : Filter T}
    {ι : T → Type*} [∀ i, Fintype (ι i)] {η : T → Measure ℝ} {η₀ : Measure ℝ}
    (hη : ∀ i, ((Measure.pi fun _ => gaussianReal 0 1).prod (Measure.pi fun _ => μ)).map
      (fun p : (ι i → ℝ) × (ι i → ℝ) => (√(Fintype.card (ι i)))⁻¹ * ∑ j, p.1 j * p.2 j) = η i)
    (hη₀ : (gaussianReal 0 1).map (√(∫ x, x ^ 2 ∂μ) * ·) = η₀)
    (h2 : Integrable (fun x => x ^ 2) μ)
    (hcard : Tendsto (fun i => Fintype.card (ι i)) l atTop) {w : ℝ → ℝ} (hwm : Measurable w)
    (hw : ∀ i, Integrable w (η i)) (hw₀ : Integrable w η₀)
    (hlim : Tendsto (fun i => ∫ s, w s ∂η i) l (𝓝 (∫ s, w s ∂η₀)))
    (hF : Measurable F) (hFw : ∀ s, |F s| ≤ w s) :
    Tendsto (fun i => ∫ s, F s ∂η i) l (𝓝 (∫ s, F s ∂η₀)) := by
  refine tendsto_integral_of_norm_le_of_forall_bounded (fun H hH ⟨C, hC⟩ => ?_) hwm hw hw₀ hlim hF
    hFw
  have hS (i : T) : Measurable fun p : (ι i → ℝ) × (ι i → ℝ) =>
    (√(Fintype.card (ι i)))⁻¹ * ∑ j, p.1 j * p.2 j := by fun_prop
  rw [← hη₀, integral_map (by fun_prop) hH.aestronglyMeasurable]
  refine (tendsto_integral_comp_sum_mul_gaussianReal h2 hH hC hcard).congr fun i => ?_
  rw [← hη i, integral_map (hS i).aemeasurable hH.aestronglyMeasurable]
  exact (integral_prod (fun p : (ι i → ℝ) × (ι i → ℝ) =>
    H ((√(Fintype.card (ι i)))⁻¹ * ∑ j, p.1 j * p.2 j))
      (.of_bound (hH.comp (hS i)).aestronglyMeasurable C (.of_forall fun p => hC _))).symm

/-- **The second moment of the input of a generalized linear model** is the second moment of the
prior. -/
theorem integrable_and_integral_sum_mul_sq {ι : Type*} [Fintype ι] [Nonempty ι]
    {η : Measure ℝ}
    (hη : ((Measure.pi fun _ => gaussianReal 0 1).prod (Measure.pi fun _ => μ)).map
      (fun p : (ι → ℝ) × (ι → ℝ) => (√(Fintype.card ι))⁻¹ * ∑ j, p.1 j * p.2 j) = η)
    (h2 : Integrable (fun x => x ^ 2) μ) :
    Integrable (fun s => s ^ 2) η ∧ ∫ s, s ^ 2 ∂η = ∫ x, x ^ 2 ∂μ := by
  have h3 (j : ι) : MemLp (fun p : (ι → ℝ) × (ι → ℝ) => p.1 j * p.2 j) 2
      ((Measure.pi fun _ => gaussianReal 0 1).prod (Measure.pi fun _ => μ)) := by
    refine (memLp_two_iff_integrable_sq (by fun_prop)).2 ?_
    simp only [mul_pow]
    exact Integrable.mul_prod (f := fun u : ι → ℝ => u j ^ 2) (g := fun x : ι → ℝ => x j ^ 2)
      (integrable_comp_eval (μ := fun _ : ι => gaussianReal 0 1)
        (TauCeti.integrable_pow_gaussianReal 0 1 2)) (integrable_comp_eval (μ := fun _ : ι => μ) h2)
  have h4 := ((memLp_finsetSum Finset.univ fun j _ => h3 j).const_mul
    (√(Fintype.card ι))⁻¹).integrable_sq
  rw [← hη, integrable_map_measure (by fun_prop) (by fun_prop),
    integral_map (by fun_prop) (by fun_prop)]
  refine ⟨h4, ?_⟩
  rw [integral_prod_symm _ h4]
  simp only [integral_comp_sum_mul_pi_gaussianReal (F := fun s => s ^ 2) (by fun_prop)]
  have h5 (x : ι → ℝ) : ∫ z, (√((Fintype.card ι : ℝ)⁻¹ * ∑ i, x i ^ 2) * z) ^ 2 ∂gaussianReal 0 1 =
      (Fintype.card ι : ℝ)⁻¹ • ∑ i, x i ^ 2 := by
    simp only [mul_pow, sq_sqrt (show 0 ≤ (Fintype.card ι : ℝ)⁻¹ * ∑ i, x i ^ 2 by positivity)]
    rw [integral_const_mul, TauCeti.Probability.integral_sq_gaussianReal]
    simp
  simp only [h5]
  exact integral_inv_card_smul_sum_comp_eval h2

/-- The fourth power of the input is integrable, and its mean given the signal `x` is
`3 * (n⁻¹ * ∑ i, x i ^ 2) ^ 2`. -/
private theorem integrable_sum_mul_pow_four {ι : Type*} [Fintype ι]
    (hsq : MemLp (fun x : ℝ => x ^ 2) 2 μ) :
    (∀ x : ι → ℝ, ∫ u : ι → ℝ, ((√(Fintype.card ι))⁻¹ * ∑ i, u i * x i) ^ 4
      ∂(Measure.pi fun _ => gaussianReal 0 1) = 3 * ((Fintype.card ι : ℝ)⁻¹ * ∑ i, x i ^ 2) ^ 2) ∧
    MemLp (fun x : ι → ℝ => (Fintype.card ι : ℝ)⁻¹ * ∑ i, x i ^ 2) 2 (Measure.pi fun _ => μ) ∧
    Integrable (fun p : (ι → ℝ) × (ι → ℝ) => ((√(Fintype.card ι))⁻¹ * ∑ j, p.1 j * p.2 j) ^ 4)
      ((Measure.pi fun _ => gaussianReal 0 1).prod (Measure.pi fun _ => μ)) := by
  have hx (x : ι → ℝ) : 0 ≤ (Fintype.card ι : ℝ)⁻¹ * ∑ i, x i ^ 2 := by positivity
  have h3 (x : ι → ℝ) : ∫ u : ι → ℝ, ((√(Fintype.card ι))⁻¹ * ∑ i, u i * x i) ^ 4
      ∂(Measure.pi fun _ => gaussianReal 0 1) =
        3 * ((Fintype.card ι : ℝ)⁻¹ * ∑ i, x i ^ 2) ^ 2 := by
    rw [integral_comp_sum_mul_pi_gaussianReal (F := fun s => s ^ 4) (by fun_prop)]
    simp only [mul_pow _ _ 4, show (4 : ℕ) = 2 * 2 from rfl, pow_mul, sq_sqrt (hx x)]
    rw [integral_const_mul]
    simp only [← pow_mul, Nat.reduceMul, integral_pow_four_gaussianReal_zero_one, mul_comm]
  have hmean : MemLp (fun x : ι → ℝ => (Fintype.card ι : ℝ)⁻¹ * ∑ i, x i ^ 2) 2
      (Measure.pi fun _ => μ) :=
    (memLp_finsetSum Finset.univ fun i _ =>
      hsq.comp_measurePreserving (measurePreserving_eval (fun _ : ι => μ) i)).const_mul _
  refine ⟨h3, hmean, ?_⟩
  refine (integrable_prod_iff' (by fun_prop)).2 ⟨.of_forall fun x => ?_, ?_⟩
  · have h5 : Integrable (fun z : ℝ => z ^ 4) ((Measure.pi fun _ : ι => gaussianReal 0 1).map
        fun u => (fun i => (√(Fintype.card ι))⁻¹ * x i) ⬝ᵥ u) := by
      rw [map_dotProduct_pi_gaussianReal]
      exact TauCeti.integrable_pow_gaussianReal _ _ 4
    have h6 : Measurable fun u : ι → ℝ => (fun i => (√(Fintype.card ι))⁻¹ * x i) ⬝ᵥ u := by
      simp only [dotProduct]
      fun_prop
    refine ((integrable_map_measure (by fun_prop) h6.aemeasurable).1 h5).congr
      (.of_forall fun u => ?_)
    simp only [Function.comp_apply, dotProduct, Finset.mul_sum]
    exact congrArg (· ^ 4) (Finset.sum_congr rfl fun i _ => by ring)
  · simp only [norm_of_nonneg (Even.pow_nonneg (by decide : Even 4) _), h3]
    exact hmean.integrable_sq.const_mul 3

/-- **The fourth moment of the input of a generalized linear model**, for a prior with the second
moment `ρ` and a finite fourth moment `m₄`. It is `3 * (ρ ^ 2 + (m₄ - ρ ^ 2) / n)`, where `n` is the
number of coordinates of the signal. -/
theorem integrable_and_integral_sum_mul_pow_four {ι : Type*} [Fintype ι] [Nonempty ι]
    {η : Measure ℝ}
    (hη : ((Measure.pi fun _ => gaussianReal 0 1).prod (Measure.pi fun _ => μ)).map
      (fun p : (ι → ℝ) × (ι → ℝ) => (√(Fintype.card ι))⁻¹ * ∑ j, p.1 j * p.2 j) = η)
    (h4 : Integrable (fun x => x ^ 4) μ) :
    Integrable (fun s => s ^ 4) η ∧ ∫ s, s ^ 4 ∂η =
      3 * ((∫ x, x ^ 2 ∂μ) ^ 2 + (Fintype.card ι : ℝ)⁻¹ * Var[fun x => x ^ 2; μ]) := by
  have hsq : MemLp (fun x : ℝ => x ^ 2) 2 μ :=
    (memLp_two_iff_integrable_sq (by fun_prop)).2 (by simpa only [← pow_mul] using h4)
  obtain ⟨h3, hmean, hi⟩ := integrable_sum_mul_pow_four (ι := ι) hsq
  have hS : Measurable fun p : (ι → ℝ) × (ι → ℝ) => (√(Fintype.card ι))⁻¹ * ∑ j, p.1 j * p.2 j := by
    fun_prop
  rw [← hη, integrable_map_measure (by fun_prop) hS.aemeasurable,
    integral_map hS.aemeasurable (by fun_prop)]
  refine ⟨hi, ?_⟩
  rw [integral_prod_symm _ hi]
  simp only [h3]
  rw [integral_const_mul]
  have h7 := variance_eq_sub hmean
  have h8 : Var[fun x : ι → ℝ => (Fintype.card ι : ℝ)⁻¹ * ∑ i, x i ^ 2; Measure.pi fun _ => μ] =
      (Fintype.card ι : ℝ)⁻¹ * Var[fun x => x ^ 2; μ] := by
    have h := variance_sum_pi (μ := fun _ : ι => μ) (X := fun _ x => x ^ 2) fun _ => hsq
    rw [Finset.sum_fn, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
    have h0 : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
    rw [variance_const_mul, h]
    field_simp
  have h9 : ∫ x : ι → ℝ, (Fintype.card ι : ℝ)⁻¹ * ∑ i, x i ^ 2 ∂(Measure.pi fun _ => μ) =
      ∫ x, x ^ 2 ∂μ := integral_inv_card_smul_sum_comp_eval (hsq.integrable one_le_two)
  rw [h8, h9] at h7
  simp only [Pi.pow_apply] at h7
  rw [h7]
  ring

end ProbabilityTheory
