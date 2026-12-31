/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Gibbs.TiltedChainMean
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.BoundedTilted
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Tilted.TiltedChainResponse
import LeanMachineLearning.ForMathlib.Probability.Gibbs.TiltedChainHessian
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.TiltedMeasurable
import LeanMachineLearning.ForMathlib.Probability.Moments.LogMeanExp.LinearEnergy

/-!
# Responses and conditional covariances along a tilted chain

Let `V 0, …, V n` be a recursion of Parisi type with Gaussian steps, which starts from the
log-partition function `V n x = log ∫ exp (v σ x) dρ(σ)` of bounded linear forms `v σ`. At each
level `j`, the second derivative of `V j` is compared with the conditional covariances of the
numbers `v σ u` under the Gibbs measure.

This is the comparison `ζ C ≤ B ≤ C` of the response matrix `B` and the covariance matrix `C` in
Section 3 of Marinari, Mourrat and Parisi, "The Edwards–Anderson model in large dimension".

## Main results

* `ProbabilityTheory.fderiv_fderiv_recursion_mem_Icc`: the comparison for one direction `u`.
* `ProbabilityTheory.posSemidef_covariance_and_response`: the comparison of the matrices.
-/

public section

open MeasureTheory Function
open scoped NNReal

namespace ProbabilityTheory

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] {n : ℕ}
  {L : Fin n → F →L[ℝ] E} {ζ : ℕ → ℝ} {V : ℕ → E → ℝ} {D : ℝ≥0}
  {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure Ω}
  [IsProbabilityMeasure ρ] {v : Ω → E →L[ℝ] ℝ}
  (hV : ∀ (i : Fin n) x,
    V i x = logMeanExp (fun z => V (i + 1) (x + L i z)) (stdGaussian F) (ζ i))
  (hVn : ∀ x, V n x = Real.log (∫ σ, Real.exp (v σ x) ∂ρ))
  (hvm : StronglyMeasurable v) (hvD : ∀ σ, ‖v σ‖ ≤ D)

/-- The conditional mean at the level `j` of the Gibbs mean of `f`. -/
local notation "⟪" f "⟫[" j "]" => tiltedChainMean (fun i => L i)
  (fun _ : Fin n => stdGaussian F) ζ V (fun x => ∫ σ, f σ ∂Measure.tilted ρ fun σ => v σ x) j

omit [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] in
include hvm hvD in
/-- The Gibbs mean of a bounded function is a bounded measurable function of the position. -/
private theorem measurable_gibbsMean_and_abs_le {f : Ω → ℝ} (hf : Measurable f) {C : ℝ}
    (hC : ∀ σ, ‖f σ‖ ≤ C) : (Measurable fun x => ∫ σ, f σ ∂ρ.tilted fun σ => v σ x) ∧
      ∀ x, |∫ σ, f σ ∂ρ.tilted fun σ => v σ x| ≤ C :=
  ⟨(stronglyMeasurable_integral_tilted_dep (e := fun x σ => v σ x) (Y := fun _ σ => f σ)
    (isBoundedBilinearMap_apply.continuous.comp_stronglyMeasurable ((hvm.comp_measurable
      measurable_snd).prodMk measurable_fst.stronglyMeasurable)).measurable
        (hf.comp measurable_snd).stronglyMeasurable).measurable, fun x =>
    norm_integral_tilted_le_of_ae_norm_le (Y := f)
      (integrable_exp_clm_apply hvm.aestronglyMeasurable hvD x) (ae_of_all _ hC)⟩

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
include hvm in
private theorem measurable_energy_apply (u : E) : Measurable fun σ => v σ u :=
  ((ContinuousLinearMap.apply ℝ ℝ u).continuous.comp_stronglyMeasurable hvm).measurable

include hV hVn hvm hvD in
/-- The regularity of all levels for a partition function with linear energies. -/
private theorem recursion_facts : (∃ D₂ K, HasLipschitzHessian D D₂ K (V n)) ∧
    (∀ j ≤ n, Measurable (V j)) ∧ ∀ (i : Fin n) x,
      Integrable (fun z => Real.exp (ζ i * V (i + 1) (x + L i z))) (stdGaussian F) := by
  have hn : ∃ D₂ K, HasLipschitzHessian D D₂ K (V n) := by
    rw [funext hVn]
    exact exists_hasLipschitzHessian_log_integral_exp_clm hvm.aestronglyMeasurable hvD
  have hA (i : Fin n) : Measurable (L i) := (L i).continuous.measurable
  have hexp (i : Fin n) := integrable_exp_mul_norm_clm_stdGaussian (L i)
  refine ⟨hn, fun j hj => ?_, integrable_exp_mul_recursion hA hexp hV hn⟩
  obtain ⟨D₂, K, h⟩ := exists_hasLipschitzHessian_of_recursion hA hexp hV hn hj
  exact h.differentiable.continuous.measurable

include hV hVn hvm hvD

/-- **Response and conditional variance** of a linear statistic `v σ u` of the configuration. For
increasing weights with `ζ n = 1`, the response `V j''(x)(u, u)` is at most the conditional variance
of `v σ u` at the level `j`, and it is at least `ζ j` times this variance. -/
theorem fderiv_fderiv_recursion_mem_Icc (hζ : ∀ i < n, ζ i ≤ ζ (i + 1)) (hζn : ζ n = 1)
    {j : ℕ} (hj : j ≤ n) (x u : E) :
    fderiv ℝ (V j) x u ^ 2 ≤ ⟪(fun σ => v σ u ^ 2)⟫[j] x ∧
      fderiv ℝ (fderiv ℝ (V j)) x u u ∈ Set.Icc
        (ζ j * (⟪(fun σ => v σ u ^ 2)⟫[j] x - fderiv ℝ (V j) x u ^ 2))
        (⟪(fun σ => v σ u ^ 2)⟫[j] x - fderiv ℝ (V j) x u ^ 2) := by
  obtain ⟨hn, hVm, hi⟩ := recursion_facts hV hVn hvm hvD
  have hA (i : Fin n) : Measurable (L i) := (L i).continuous.measurable
  have hexp (i : Fin n) := integrable_exp_mul_norm_clm_stdGaussian (L i)
  obtain ⟨hm, hb⟩ := measurable_gibbsMean_and_abs_le (ρ := ρ) hvm hvD
    ((measurable_energy_apply hvm u).pow_const 2) (C := (D * ‖u‖) ^ 2) fun σ => by
      rw [norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (ContinuousLinearMap.le_of_opNorm_le _ (hvD σ) u) 2
  have hlast (x : E) : fderiv ℝ (fderiv ℝ (V n)) x u u =
      ⟪(fun σ => v σ u ^ 2)⟫[n] x - fderiv ℝ (V n) x u ^ 2 := by
    simp only [funext hVn, fderiv_fderiv_log_integral_exp_clm hvm.aestronglyMeasurable hvD,
      tiltedChainMean_self, fderiv_log_integral_exp_clm hvm.aestronglyMeasurable hvD, pow_two]
  have hpos (x : E) : 0 ≤ fderiv ℝ (fderiv ℝ (V n)) x u u := by
    rw [funext hVn]
    exact fderiv_fderiv_log_integral_exp_clm_self_nonneg hvm.aestronglyMeasurable hvD x u
  have hζ1 (i : ℕ) (hi : i ≤ n) : ζ i ≤ 1 := by
    induction hi using Nat.decreasingInduction with
    | self => exact hζn.le
    | of_succ k hk ih => exact (hζ k hk).trans ih
  have hSm (j : ℕ) (hj : j ≤ n) : Measurable (⟪(fun σ => v σ u ^ 2)⟫[j]) :=
    measurable_tiltedChainMean hA hVm hm hj
  have hSC (j : ℕ) (hj : j ≤ n) := abs_tiltedChainMean_le hi hb hj
  have h1 := mul_sub_sq_le_fderiv_fderiv_recursion hA hexp hV hn hSm hSC
    (fun i => tiltedChainMean_apply i) hζ (fun x => sub_nonneg.1 ((hpos x).trans_eq (hlast x)))
    (fun x => by rw [hζn, one_mul, hlast]) hj x
  exact ⟨h1.1, h1.2, fderiv_fderiv_recursion_le_sub_sq hA hexp hV hn hSm hSC
    (fun i => tiltedChainMean_apply i) (fun i hi => hζ1 i hi.le) (fun x => (hlast x).le) hj x⟩

/-- The conditional mean of `v σ (∑ k, w k • e k) ^ 2` as a quadratic form in `w`. -/
private theorem levelMean_sq_sum_smul_eq {κ : Type*} [Fintype κ] {j : ℕ} (hj : j ≤ n)
    (w : κ → ℝ) (e : κ → E) (x : E) : ⟪(fun σ => v σ (∑ k, w k • e k) ^ 2)⟫[j] x =
      ∑ p : κ × κ, w p.1 * w p.2 * ⟪(fun σ => v σ (e p.1) * v σ (e p.2))⟫[j] x := by
  obtain ⟨-, hVm, hi⟩ := recursion_facts hV hVn hvm hvD
  have hA (i : Fin n) : Measurable (L i) := (L i).continuous.measurable
  have h1 (u : E) (σ : Ω) : ‖v σ u‖ ≤ D * ‖u‖ := ContinuousLinearMap.le_of_opNorm_le _ (hvD σ) u
  have h2 (p : κ × κ) := measurable_gibbsMean_and_abs_le (ρ := ρ) hvm hvD
    (f := fun σ => v σ (e p.1) * v σ (e p.2))
    ((measurable_energy_apply hvm (e p.1)).mul (measurable_energy_apply hvm (e p.2)))
    fun σ => norm_mul_le_of_le (h1 (e p.1) σ) (h1 (e p.2) σ)
  rw [← tiltedChainMean_sum hA hVm hi _ _ (f := fun p y =>
    ∫ σ, v σ (e p.1) * v σ (e p.2) ∂ρ.tilted fun σ => v σ y) (fun p _ => (h2 p).1)
    (fun p _ => ⟨_, (h2 p).2⟩) hj]
  congr 1 with y
  have := isProbabilityMeasure_tilted
    (integrable_exp_clm_apply (hvm.aestronglyMeasurable (μ := ρ)) hvD y)
  simp only [← integral_const_mul]
  rw [← integral_finsetSum _ fun p _ => (Integrable.of_bound ((measurable_energy_apply hvm
    (e p.1)).mul (measurable_energy_apply hvm (e p.2))).aestronglyMeasurable _ (ae_of_all _
      fun σ => norm_mul_le_of_le (h1 (e p.1) σ) (h1 (e p.2) σ))).const_mul _]
  refine integral_congr_ae (ae_of_all _ fun σ => ?_)
  simp only [map_sum, map_smul, smul_eq_mul, pow_two, Finset.sum_mul_sum, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring

/-- **The response matrix and the conditional covariance matrix.** Let `C` be the matrix of the
conditional covariances of `v σ (e k)` at the level `j`, and let `B` be the matrix of the second
derivatives `V j''(x)(e k, e l)`. For increasing weights with `ζ n = 1`, `0 ≤ C` and
`ζ j • C ≤ B ≤ C`. -/
theorem posSemidef_covariance_and_response {κ : Type*} [Finite κ]
    (hζ : ∀ i < n, ζ i ≤ ζ (i + 1)) (hζn : ζ n = 1) {j : ℕ} (hj : j ≤ n) (e : κ → E) (x : E)
    {B C : Matrix κ κ ℝ} (hB : ∀ k l, B k l = fderiv ℝ (fderiv ℝ (V j)) x (e k) (e l))
    (hC : ∀ k l, C k l = ⟪(fun σ => v σ (e k) * v σ (e l))⟫[j] x -
      fderiv ℝ (V j) x (e k) * fderiv ℝ (V j) x (e l)) :
    C.PosSemidef ∧ (B - ζ j • C).PosSemidef ∧ (C - B).PosSemidef := by
  have := Fintype.ofFinite κ
  obtain ⟨hn, -, -⟩ := recursion_facts hV hVn hvm hvD
  have hA (i : Fin n) : Measurable (L i) := (L i).continuous.measurable
  have hBw (w : κ → ℝ) : w ⬝ᵥ B.mulVec w =
      fderiv ℝ (fderiv ℝ (V j)) x (∑ k, w k • e k) (∑ k, w k • e k) := by
    simp only [dotProduct, Matrix.mulVec, hB, map_sum, map_smul, _root_.sum_apply,
      _root_.smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
  have hS (w : κ → ℝ) := levelMean_sq_sum_smul_eq hV hVn hvm hvD hj w e x
  have hCw (w : κ → ℝ) : w ⬝ᵥ C.mulVec w = ⟪(fun σ => v σ (∑ k, w k • e k) ^ 2)⟫[j] x -
      fderiv ℝ (V j) x (∑ k, w k • e k) ^ 2 := by
    rw [hS]
    simp only [dotProduct, Matrix.mulVec, hC, map_sum, map_smul, smul_eq_mul, pow_two,
      Finset.sum_mul_sum, Fintype.sum_prod_type]
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
  have hBs : B.IsHermitian := by
    obtain ⟨D₂, K, h⟩ := exists_hasLipschitzHessian_of_recursion hA
      (fun i => integrable_exp_mul_norm_clm_stdGaussian (L i)) hV hn hj
    ext k l
    simp only [Matrix.conjTranspose_apply, hB, star_trivial, h.fderiv_fderiv_comm x (e l)]
  have hCs : C.IsHermitian := by
    ext k l
    simp only [Matrix.conjTranspose_apply, hC, star_trivial, mul_comm]
  have key (w : κ → ℝ) := fderiv_fderiv_recursion_mem_Icc hV hVn hvm hvD hζ hζn hj x
    (∑ k, w k • e k)
  simp only [← hBw, ← sub_nonneg (b := fderiv ℝ (V j) x _ ^ 2), ← hCw, Set.mem_Icc] at key
  refine ⟨.of_dotProduct_mulVec_nonneg hCs fun w => ?_,
    .of_dotProduct_mulVec_nonneg (hBs.sub (hCs.smul (star_trivial _))) fun w => ?_,
    .of_dotProduct_mulVec_nonneg (hCs.sub hBs) fun w => ?_⟩
  · simpa using (key w).1
  · simpa [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, dotProduct_smul] using (key w).2.1
  · simpa [Matrix.sub_mulVec, dotProduct_sub] using (key w).2.2

end ProbabilityTheory
