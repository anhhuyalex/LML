/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import Mathlib.Analysis.InnerProductSpace.Calculus
import LeanMachineLearning.ForMathlib.Probability.Gibbs.LogPartitionConfined
import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaConfined
import LeanMachineLearning.ForMathlib.Probability.Moments.Tilted.TiltedIntegrationByParts

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.LineDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Tilted

/-!
# Integration by parts for quadratically confined sums of ridge functions

Let `G` be the probability measure on a finite-dimensional Euclidean space with density
proportional to `exp (∑ k, u k ⟪v k, x⟫ - κ ‖x‖² + ⟪a, x⟫)`, where the functions `u k` are bounded
above and have bounded derivatives.

## Main results

* `MeasureTheory.integral_tilted_ridge_lineDeriv_eq`: integration by parts in one direction.
* `MeasureTheory.two_mul_integral_inner_tilted_ridge_eq`: the mean of `G`.
* `MeasureTheory.two_mul_integral_sq_norm_tilted_ridge_eq`: the second moment of `G`.
-/

public section

open MeasureTheory Module
open scoped RealInnerProductSpace

namespace MeasureTheory

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Fintype ι]

/-- Functions of polynomial growth are square integrable. -/
theorem memLp_two_tilted_ridge {κ : ℝ} (hκ : 0 < κ) {u : ι → ℝ → ℝ} (hu : ∀ k, Measurable (u k))
    {B : ℝ} (hB : ∀ k x, u k x ≤ B) (v : ι → E) (a : E) {g : E → ℝ} (hg : Measurable g) {C : ℝ}
    {n : ℕ} (hb : ∀ x, |g x| ≤ C * (1 + ‖x‖) ^ n) :
    MemLp g 2 (volume.tilted fun x => (∑ k, u k ⟪v k, x⟫) - κ * ‖x‖ ^ 2 + ⟪a, x⟫) := by
  have (k : ι) : Measurable fun x => u k ⟪v k, x⟫ := (hu k).comp (by fun_prop)
  refine memLp_of_poly_bound_of_confining hκ (A := Fintype.card ι * B) (B := ‖a‖)
    (by fun_prop : Measurable _).aestronglyMeasurable (fun x => ?_) hg.aestronglyMeasurable hb 2
  have h1 : ∑ k, u k ⟪v k, x⟫ ≤ (Fintype.card ι : ℝ) * B := by
    simpa using Finset.sum_le_sum (s := Finset.univ) fun (k : ι) _ => hB k ⟪v k, x⟫
  linarith only [h1, real_inner_le_norm a x]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The derivative of the energy `κ ‖x‖² - ∑ k, u k ⟪v k, x⟫ - ⟪a, x⟫` in the direction `w`. -/
private theorem hasLineDerivAt_ridge_energy {u : ι → ℝ → ℝ} (hu : ∀ k, Differentiable ℝ (u k))
    (κ : ℝ) (v : ι → E) (a x w : E) :
    HasLineDerivAt ℝ (fun x => κ * ‖x‖ ^ 2 - (∑ k, u k ⟪v k, x⟫) - ⟪a, x⟫)
      (2 * κ * ⟪x, w⟫ - (∑ k, ⟪v k, w⟫ * deriv (u k) ⟪v k, x⟫) - ⟪a, w⟫) x w := by
  have h0 : HasLineDerivAt ℝ (fun y : E => ‖y‖ ^ 2) (2 * ⟪x, w⟫) x w := by
    simpa using ((hasStrictFDerivAt_norm_sq x).hasFDerivAt).hasLineDerivAt w
  have h1 : HasDerivAt (fun t : ℝ => ‖x + t • w‖ ^ 2) (2 * ⟪x, w⟫) 0 := h0
  have h2 (b : E) : HasDerivAt (fun t : ℝ => ⟪b, x + t • w⟫) ⟪b, w⟫ 0 :=
    ((innerSL ℝ b).hasFDerivAt (x := x)).hasLineDerivAt w
  have h3 (k : ι) : HasDerivAt (fun t : ℝ => u k ⟪v k, x + t • w⟫)
      (⟪v k, w⟫ * deriv (u k) ⟪v k, x⟫) 0 :=
    (HasDerivAt.comp_of_eq (0 : ℝ) ((hu k) ⟪v k, x⟫).hasDerivAt (h2 (v k)) (by simp)).congr_deriv
      (mul_comm _ _)
  exact (((h1.const_mul κ).sub (HasDerivAt.fun_sum fun k (_ : k ∈ Finset.univ) => h3 k)).sub
    (h2 a)).congr_deriv (by ring)

/-- **Integration by parts in the direction `w`** for the density
`exp (∑ k, u k ⟪v k, x⟫ - κ ‖x‖² + ⟪a, x⟫)` and an observable of polynomial growth. -/
theorem integral_tilted_ridge_lineDeriv_eq {κ : ℝ} (hκ : 0 < κ) {u : ι → ℝ → ℝ}
    (hu : ∀ k, Differentiable ℝ (u k)) {B D : ℝ} (hB : ∀ k x, u k x ≤ B)
    (hD : ∀ k x, |deriv (u k) x| ≤ D) (v : ι → E) (a w : E) {f f' : E → ℝ} (hf : Measurable f)
    (hf' : Measurable f') (hd : ∀ x, HasLineDerivAt ℝ f (f' x) x w) {C : ℝ} {m : ℕ}
    (hfb : ∀ x, |f x| ≤ C * (1 + ‖x‖) ^ m) (hfb' : ∀ x, |f' x| ≤ C * (1 + ‖x‖) ^ m)
    {G : Measure E}
    (hG : G = volume.tilted fun x => (∑ k, u k ⟪v k, x⟫) - κ * ‖x‖ ^ 2 + ⟪a, x⟫) :
    2 * κ * ∫ x, ⟪x, w⟫ * f x ∂G =
      (∫ x, f' x ∂G) + (∑ k, ⟪v k, w⟫ * ∫ x, deriv (u k) ⟪v k, x⟫ * f x ∂G) +
        ⟪a, w⟫ * ∫ x, f x ∂G := by
  let H (x : E) : ℝ := κ * ‖x‖ ^ 2 - (∑ k, u k ⟪v k, x⟫) - ⟪a, x⟫
  let S (x : E) : ℝ := 2 * κ * ⟪x, w⟫ - (∑ k, ⟪v k, w⟫ * deriv (u k) ⟪v k, x⟫) - ⟪a, w⟫
  obtain rfl : G = volume.tilted (-H) := by
    rw [hG]
    congr 1
    funext x
    simp only [H, Pi.neg_apply]
    ring
  have hum (k : ι) := (hu k).continuous.measurable
  have hH (x : E) : (-H) x = (∑ k, u k ⟪v k, x⟫) - κ * ‖x‖ ^ 2 + ⟪a, x⟫ := by
    simp only [H, Pi.neg_apply]; ring
  have hLp {g : E → ℝ} (hg : Measurable g) {n : ℕ} {C' : ℝ}
      (hb : ∀ x, |g x| ≤ C' * (1 + ‖x‖) ^ n) : MemLp g 2 (volume.tilted (-H)) := by
    rw [funext hH]
    exact memLp_two_tilted_ridge hκ hum hB v a hg hb
  have hZ : Integrable (fun x => Real.exp (-H x)) := by
    have (k : ι) : Measurable fun x => u k ⟪v k, x⟫ := (hum k).comp (by fun_prop)
    refine integrable_exp_of_confining (μ := (volume : Measure E)) hκ (A := Fintype.card ι * B)
      (B := ‖a‖) (by fun_prop : Measurable fun x => -H x).aestronglyMeasurable fun x => ?_
    have h1 : ∑ k, u k ⟪v k, x⟫ ≤ (Fintype.card ι : ℝ) * B := by
      simpa using Finset.sum_le_sum (s := Finset.univ) fun (k : ι) _ => hB k ⟪v k, x⟫
    linarith only [h1, real_inner_le_norm a x, hH x, (Pi.neg_apply H x)]
  have hfL := hLp hf hfb
  have hwL := hLp (g := fun x => ⟪x, w⟫) (by fun_prop) (n := 1) (C' := ‖w‖) fun x => by
    rw [pow_one]
    nlinarith only [abs_real_inner_le_norm x w, norm_nonneg w]
  have huL (k : ι) := hLp (g := fun x => deriv (u k) ⟪v k, x⟫)
    ((measurable_deriv (u k)).comp (by fun_prop)) (n := 0) (C' := D) fun x => by
      simpa only [pow_zero, mul_one] using hD k _
  have hi₁ := (hwL.integrable_mul hfL).const_mul (2 * κ)
  have hi₂ (k : ι) := ((huL k).integrable_mul hfL).const_mul ⟪v k, w⟫
  have hi₃ := (hfL.integrable one_le_two).const_mul ⟪a, w⟫
  have key := integral_lineDeriv_tilted_neg_eq_integral_smul (H := H) (S := S)
    (fun x _ => hasLineDerivAt_ridge_energy hu κ v a x w) hd hZ
    (hfL.integrable one_le_two) ((hLp hf' hfb').integrable one_le_two) (by
      refine ((hi₁.sub (integrable_finsetSum Finset.univ fun k _ => hi₂ k)).sub hi₃).congr
        (ae_of_all _ fun x => ?_)
      simp only [S, Pi.sub_apply, Pi.mul_apply, smul_eq_mul, sub_mul, Finset.sum_mul]
      ring_nf)
  have e (x : E) : S x • f x = 2 * κ * (⟪x, w⟫ * f x) -
      (∑ k, ⟪v k, w⟫ * (deriv (u k) ⟪v k, x⟫ * f x)) - ⟪a, w⟫ * f x := by
    simp only [S, smul_eq_mul, sub_mul, Finset.sum_mul, mul_assoc]
  simp only [e] at key
  have hs := integrable_finsetSum Finset.univ fun k _ => hi₂ k
  simp only [Pi.mul_apply] at hi₁ hs hi₂
  have hi₄ : Integrable (fun x => 2 * κ * (⟪x, w⟫ * f x) -
      ∑ k, ⟪v k, w⟫ * (deriv (u k) ⟪v k, x⟫ * f x)) (volume.tilted (-H)) := hi₁.sub hs
  rw [key, integral_sub hi₄ hi₃, integral_sub hi₁ hs, integral_finsetSum _ fun k _ => hi₂ k]
  simp only [integral_const_mul]
  ring

/-- **The mean of the measure.** -/
theorem two_mul_integral_inner_tilted_ridge_eq {κ : ℝ} (hκ : 0 < κ) {u : ι → ℝ → ℝ}
    (hu : ∀ k, Differentiable ℝ (u k)) {B D : ℝ} (hB : ∀ k x, u k x ≤ B)
    (hD : ∀ k x, |deriv (u k) x| ≤ D) (v : ι → E) (a w : E) {G : Measure E}
    [IsProbabilityMeasure G]
    (hG : G = volume.tilted fun x => (∑ k, u k ⟪v k, x⟫) - κ * ‖x‖ ^ 2 + ⟪a, x⟫) :
    2 * κ * ∫ x, ⟪x, w⟫ ∂G = (∑ k, ⟪v k, w⟫ * ∫ x, deriv (u k) ⟪v k, x⟫ ∂G) + ⟪a, w⟫ := by
  have h := integral_tilted_ridge_lineDeriv_eq hκ hu hB hD v a w (f := fun _ => 1)
    (f' := fun _ => 0) measurable_const measurable_const
    (fun x => (hasFDerivAt_const (1 : ℝ) x).hasLineDerivAt w) (C := 1) (m := 0) (by simp) (by simp)
    hG
  simpa using h

/-- **The second moment of the measure.** -/
theorem two_mul_integral_sq_norm_tilted_ridge_eq {κ : ℝ} (hκ : 0 < κ) {u : ι → ℝ → ℝ}
    (hu : ∀ k, Differentiable ℝ (u k)) {B D : ℝ} (hB : ∀ k x, u k x ≤ B)
    (hD : ∀ k x, |deriv (u k) x| ≤ D) (v : ι → E) (a : E) {G : Measure E} [IsProbabilityMeasure G]
    (hG : G = volume.tilted fun x => (∑ k, u k ⟪v k, x⟫) - κ * ‖x‖ ^ 2 + ⟪a, x⟫) :
    2 * κ * ∫ x, ‖x‖ ^ 2 ∂G =
      finrank ℝ E + (∑ k, ∫ x, deriv (u k) ⟪v k, x⟫ * ⟪v k, x⟫ ∂G) + ∫ x, ⟪a, x⟫ ∂G := by
  have hum (k : ι) := (hu k).continuous.measurable
  let b := stdOrthonormalBasis ℝ E
  have hb (i : Fin (finrank ℝ E)) (x : E) : |⟪x, b i⟫| ≤ 1 * (1 + ‖x‖) ^ 1 := by
    have h := abs_real_inner_le_norm x (b i)
    rw [b.norm_eq_one, mul_one] at h
    rw [one_mul, pow_one]
    exact h.trans (le_add_of_nonneg_left zero_le_one)
  have hbL (i : Fin (finrank ℝ E)) : MemLp (fun x => ⟪x, b i⟫) 2 G := by
    rw [hG]
    exact memLp_two_tilted_ridge hκ hum hB v a (by fun_prop) (hb i)
  have huL (k : ι) : MemLp (fun x => deriv (u k) ⟪v k, x⟫) 2 G := by
    rw [hG]
    exact memLp_two_tilted_ridge hκ hum hB v a ((measurable_deriv (u k)).comp (by fun_prop))
      (n := 0) (C := D) fun x => by simpa only [pow_zero, mul_one] using hD k _
  have h (i : Fin (finrank ℝ E)) := integral_tilted_ridge_lineDeriv_eq hκ hu hB hD v a (b i)
    (f := fun x => ⟪x, b i⟫) (f' := fun _ => 1) (by fun_prop) measurable_const (fun x => by
      simpa [real_inner_comm, b.norm_eq_one] using
        ((innerSL ℝ (b i)).hasFDerivAt (x := x)).hasLineDerivAt (b i)) (hb i) (fun x => by
      rw [abs_one, one_mul, pow_one]
      exact le_add_of_nonneg_right (norm_nonneg x)) hG
  have hs (y x : E) : ∑ i, ⟪y, b i⟫ * ⟪x, b i⟫ = ⟪y, x⟫ := by
    simpa only [real_inner_comm x] using b.sum_inner_mul_inner y x
  have h' := Finset.sum_congr rfl fun i (_ : i ∈ Finset.univ) => h i
  simp only [Finset.sum_add_distrib, integral_const, probReal_univ, one_smul, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, ← integral_const_mul] at h'
  rw [Finset.sum_comm] at h'
  have hi₁ (i : Fin (finrank ℝ E)) := ((hbL i).integrable_mul (hbL i)).const_mul (2 * κ)
  have hi₂ (k : ι) (i : Fin (finrank ℝ E)) := ((huL k).integrable_mul (hbL i)).const_mul ⟪v k, b i⟫
  have hi₃ (i : Fin (finrank ℝ E)) := ((hbL i).integrable one_le_two).const_mul ⟪a, b i⟫
  simp only [Pi.mul_apply] at hi₁ hi₂
  rw [← integral_finsetSum _ fun i _ => hi₁ i, ← integral_finsetSum _ fun i _ => hi₃ i] at h'
  have hk (k : ι) : ∑ i, ∫ x, ⟪v k, b i⟫ * (deriv (u k) ⟪v k, x⟫ * ⟪x, b i⟫) ∂G =
      ∫ x, deriv (u k) ⟪v k, x⟫ * ⟪v k, x⟫ ∂G := by
    rw [← integral_finsetSum _ fun i _ => hi₂ k i]
    simp only [mul_left_comm ⟪v k, b _⟫, ← Finset.mul_sum, hs]
  simp only [hk, ← Finset.mul_sum, hs, real_inner_self_eq_norm_sq] at h'
  rw [← integral_const_mul]
  exact h'

end MeasureTheory
