/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Gibbs.TiltedChain
public import LeanMachineLearning.ForMathlib.Probability.Moments.LogMeanExp.LipschitzHessian
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Moments.Variance
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Tilted.QuadraticTilt
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Tilted.TiltedChainResponse
import LeanMachineLearning.ForMathlib.Probability.Gibbs.TiltedChainHessian
import LeanMachineLearning.ForMathlib.Probability.Moments.LogConcave.ConvexFieldVariance
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.MeasureTheory.Measure.Tilted

/-!
# Concentration for a tilted chain with Gaussian steps

Let `V 0, …, V n` be a recursion of Parisi type with Gaussian steps and increasing weights
`ζ 0 < … < ζ n = 1`. In the Parisi formula the last function is `V n x = log ∑ σ, exp (v σ x)` for
linear forms `v σ`, and a configuration `σ` is sampled with the probability
`exp (v σ (X n) - V n (X n))`. Given `σ`, the law of the steps has, up to a constant, the
log-density `v σ (X n) - ∑ i < n, (ζ (i + 1) - ζ i) V (i + 1) (X (i + 1))` with respect to the
Gaussian measure. This function is concave, so the Brascamp--Lieb inequality applies.

## Main results

* `ProbabilityTheory.tiltedChainLogDensity_eq_sub_sum`: summation by parts for the log-density.
* `ProbabilityTheory.pi_stdGaussian_eq_tilted_volume`: the density of independent standard Gaussian
  vectors.
* `ProbabilityTheory.memLp_and_variance_tilted_tiltedChain_le`: the bound for the variance.
* `ProbabilityTheory.memLp_and_variance_sum_sq_residual_le`: the bound for weighted sums of the
  squares `(c k - V i'(X i)(e k)) ^ 2`.
-/

public section

open MeasureTheory
open scoped NNReal

namespace ProbabilityTheory

/-- **Summation by parts for the density of a tilted chain:**
`∑ i < j, ζ i (V (i + 1) (X (i + 1)) - V i (X i))` equals
`ζ j V j (X j) - ζ 0 V 0 0 - ∑ i < j, (ζ (i + 1) - ζ i) V (i + 1) (X (i + 1))`. -/
theorem tiltedChainLogDensity_eq_sub_sum {n : ℕ} {T : Fin n → Type*} {E : Type*} [AddCommMonoid E]
    (A : ∀ i, T i → E) (ζ : ℕ → ℝ) (V : ℕ → E → ℝ) (y : ∀ i, T i) :
    tiltedChainLogDensity A ζ V n y = ζ n * V n (tiltedChainPosition A n y) - ζ 0 * V 0 0 -
      ∑ i : Fin n, (ζ (i + 1) - ζ i) * V (i + 1) (tiltedChainPosition A (i + 1) y) := by
  have h1 : tiltedChainLogDensity A ζ V n y = ∑ i : Fin n, ζ i *
      (V (i + 1) (tiltedChainPosition A (i + 1) y) - V i (tiltedChainPosition A i y)) := by
    simp [tiltedChainLogDensity_def]
  have h2 := Finset.sum_range_sub (fun i => ζ i * V i (tiltedChainPosition A i y)) n
  rw [tiltedChainPosition_zero, ← Fin.sum_univ_eq_sum_range (fun i =>
    ζ (i + 1) * V (i + 1) (tiltedChainPosition A (i + 1) y) -
      ζ i * V i (tiltedChainPosition A i y)) n] at h2
  rw [h1, ← h2, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F]

/-- The density of independent standard Gaussian vectors with respect to Lebesgue measure. -/
theorem pi_stdGaussian_eq_tilted_volume (ι : Type*) [Fintype ι] :
    (Measure.pi fun _ : ι => stdGaussian F) =
      volume.tilted fun y : ι → F => -(∑ i, ‖y i‖ ^ 2 / 2) := by
  rw [stdGaussian_eq_tilted_volume, MeasureTheory.Measure.pi_tilted, ← volume_pi]
  simp only [Finset.sum_neg_distrib]

omit [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] in
/-- The derivatives of half the squared Euclidean norm on a finite power. -/
private theorem exists_hasFDerivAt_half_sum_sq_norm (ι : Type*) [Fintype ι] :
    ∃ (H' : (ι → F) →L[ℝ] (ι → F) →L[ℝ] ℝ), (∀ y : ι → F,
      HasFDerivAt (fun y : ι → F => ∑ i, ‖y i‖ ^ 2 / 2) (H' y) y) ∧
        ∀ v : ι → F, 1 * ‖v‖ ^ 2 ≤ H' v v := by
  obtain ⟨I, hI⟩ : ∃ I : F →L[ℝ] F →L[ℝ] ℝ, ∀ x v, I x v = inner ℝ x v :=
    ⟨innerSL ℝ, fun _ _ => rfl⟩
  refine ⟨∑ i, I.bilinearComp (.proj i) (.proj i), fun y => ?_, fun v => ?_⟩
  · have h (i : ι) : HasFDerivAt (fun y : ι → F => ‖y i‖ ^ 2 / 2)
        (I.bilinearComp (.proj i) (.proj i) y) y := by
      refine ((hasFDerivAt_apply i y).norm_sq.mul_const (2⁻¹ : ℝ)).congr_fderiv ?_
      ext v
      simp [hI]
    rw [_root_.sum_apply]
    exact HasFDerivAt.fun_sum fun i _ => h i
  · have h : (∑ i, I.bilinearComp (.proj i) (.proj i)) v v = ∑ i, ‖v i‖ ^ 2 := by
      simp [hI]
    rw [h, one_mul]
    refine (Real.le_sqrt (norm_nonneg v) (by positivity)).1
      ((pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i => Real.le_sqrt_of_sq_le ?_)
    exact Finset.single_le_sum (f := fun i => ‖v i‖ ^ 2) (fun i _ => sq_nonneg _)
      (Finset.mem_univ i)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] in
/-- For linear steps the position after `j` steps is a continuous linear map of the steps. -/
theorem exists_clm_eq_tiltedChainPosition {n : ℕ} (L : Fin n → F →L[ℝ] E) :
    ∃ X : ℕ → (Fin n → F) →L[ℝ] E, ∀ j y, X j y = tiltedChainPosition (fun i => L i) j y :=
  ⟨fun j => ∑ i : Fin n with i.val < j, (L i).comp (.proj i), fun j y => by
    simp [tiltedChainPosition_def]⟩

variable [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] {n : ℕ}
  {L : Fin n → F →L[ℝ] E} {ζ : ℕ → ℝ} {V : ℕ → E → ℝ} {D : ℝ≥0}
  (hV : ∀ (i : Fin n) x,
    V i x = logMeanExp (fun z => V (i + 1) (x + L i z)) (stdGaussian F) (ζ i))
  (hn : ∃ D₂ K, HasLipschitzHessian D D₂ K (V n))

include hV hn in
/-- The law of the steps of a chain with Gaussian steps, tilted by `l (X n) - V n (X n)`, as a
density with respect to Lebesgue measure. -/
theorem tilted_tiltedChain_eq_tilted_volume (hζ : ζ n = 1) (l : E → ℝ) :
    ((Measure.pi fun _ : Fin n => stdGaussian F).tilted
        (tiltedChainLogDensity (fun i => L i) ζ V n)).tilted
        (fun y => l (tiltedChainPosition (fun i => L i) n y) -
          V n (tiltedChainPosition (fun i => L i) n y)) =
      volume.tilted fun y : Fin n → F => -((∑ i, ‖y i‖ ^ 2 / 2) -
        l (tiltedChainPosition (fun i => L i) n y) + ∑ i : Fin n, (ζ (i + 1) - ζ i) *
          V (i + 1) (tiltedChainPosition (fun i => L i) (i + 1) y)) := by
  have hA (i : Fin n) : Measurable (L i) := (L i).continuous.measurable
  have hexp (i : Fin n) := integrable_exp_mul_norm_clm_stdGaussian (L i)
  have hVm (j : ℕ) (hj : j ≤ n) : Measurable (V j) := by
    obtain ⟨D₂, K, h⟩ := exists_hasLipschitzHessian_of_recursion hA hexp hV hn hj
    exact h.differentiable.continuous.measurable
  have h1 := (integrable_and_integral_exp_tiltedChainLogDensity hA hVm
    (integrable_exp_mul_recursion hA hexp hV hn) hV le_rfl).1
  have h2 : Integrable (fun y : Fin n → F => Real.exp (-(∑ i, ‖y i‖ ^ 2 / 2))) := by
    by_contra h
    refine IsProbabilityMeasure.ne_zero (Measure.pi fun _ : Fin n => stdGaussian F) ?_
    rw [pi_stdGaussian_eq_tilted_volume]
    exact tilted_of_not_integrable h
  rw [tilted_tilted h1, pi_stdGaussian_eq_tilted_volume, tilted_tilted h2]
  refine Eq.trans ?_ (Measure.tilted_add_const _ _ (-(ζ 0 * V 0 0)))
  congr 1
  ext y
  simp only [Pi.add_apply, tiltedChainLogDensity_eq_sub_sum, hζ]
  ring

include hV hn in
/-- **Concentration given the sampled configuration.** Let `V 0, …, V n` be a recursion of Parisi
type with Gaussian steps `L i z` and weights `0 ≤ ζ 0 < … < ζ n = 1`, where `V n` is convex with a
bounded first and a bounded and Lipschitz second derivative. Let `X j` be the position after `j`
steps, let `l` be a linear form, and tilt the law of the chain by `l (X n) - V n (X n)`. Let `g` be
a function of the steps with the derivative `v ↦ ∑ i, V (i + 1)''(X (i + 1) y)(u i y, X (i + 1) v)`,
where the vectors `u i y` are bounded and Lipschitz in `y`. Then the variance of `g` is at most the
mean of `∑ i, (ζ (i + 1) - ζ i)⁻¹ V (i + 1)''(X (i + 1) y)(u i y, u i y)`. -/
theorem memLp_and_variance_tilted_tiltedChain_le (hζ0 : 0 ≤ ζ 0) (hζ : ∀ i < n, ζ i < ζ (i + 1))
    (hζn : ζ n = 1) (hpos : ∀ x v, 0 ≤ fderiv ℝ (fderiv ℝ (V n)) x v v) (l : E →L[ℝ] ℝ)
    {X : ℕ → (Fin n → F) →L[ℝ] E} (hX : ∀ j y, X j y = tiltedChainPosition (fun i => L i) j y)
    {u : Fin n → (Fin n → F) → E}
    (hu : ∀ i, ∃ B Λ : ℝ≥0, LipschitzWith Λ (u i) ∧ ∀ y, ‖u i y‖ ≤ B) {g : (Fin n → F) → ℝ}
    (hg : ∀ y, HasFDerivAt g (∑ i : Fin n,
      (fderiv ℝ (fderiv ℝ (V (i + 1))) (X (i + 1) y) (u i y)).comp (X (i + 1))) y) :
    MemLp g 2 (((Measure.pi fun _ : Fin n => stdGaussian F).tilted
        (tiltedChainLogDensity (fun i => L i) ζ V n)).tilted fun y => l (X n y) - V n (X n y)) ∧
      Var[g; ((Measure.pi fun _ : Fin n => stdGaussian F).tilted
          (tiltedChainLogDensity (fun i => L i) ζ V n)).tilted fun y => l (X n y) - V n (X n y)] ≤
        ∫ y, ∑ i : Fin n, (ζ (i + 1) - ζ i)⁻¹ *
            fderiv ℝ (fderiv ℝ (V (i + 1))) (X (i + 1) y) (u i y) (u i y)
          ∂((Measure.pi fun _ : Fin n => stdGaussian F).tilted
            (tiltedChainLogDensity (fun i => L i) ζ V n)).tilted
              fun y => l (X n y) - V n (X n y) := by
  have hA (i : Fin n) : Measurable (L i) := (L i).continuous.measurable
  have hexp (i : Fin n) := integrable_exp_mul_norm_clm_stdGaussian (L i)
  have hζ0' (i : ℕ) (hi : i ≤ n) : 0 ≤ ζ i := by
    induction i with
    | zero => exact hζ0
    | succ i ih => exact (ih (by omega)).trans (hζ i hi).le
  obtain ⟨H', h1, h2⟩ := exists_hasFDerivAt_half_sum_sq_norm (F := F) (Fin n)
  have e := tilted_tiltedChain_eq_tilted_volume hV hn hζn l
  simp only [← hX] at e
  rw [e]
  exact memLp_and_variance_le_of_fderiv_eq_sum_hessian (κ := Fin n) (s := Finset.univ)
    (H₀ := fun y => (∑ i, ‖y i‖ ^ 2 / 2) - l (X n y)) (H₀' := fun y => H' y - l.comp (X n))
    (H₀'' := fun _ => H') (U := fun i => V (i + 1)) (c := fun i => ζ (i + 1) - ζ i) (u := u)
    (fun y => (h1 y).sub (l.comp (X n)).hasFDerivAt) (fun y => H'.hasFDerivAt.sub_const _)
    uniformContinuous_const one_pos (fun _ => h2)
    (fun i _ => ⟨D, exists_hasLipschitzHessian_of_recursion hA hexp hV hn i.isLt⟩)
    (fun i _ => fderiv_fderiv_recursion_nonneg hA hexp hV hn (fun j hj => hζ0' j hj.le) hpos i.isLt)
    (fun i => X (i + 1)) (fun i _ => sub_pos.2 (hζ i i.isLt)) (fun i _ => hu i) hg

include hV hn in
/-- **Concentration of the squared residuals along a chain.** Consider the residuals
`c k - V (i + 1)'(X (i + 1))(e k)` for numbers `c k` and vectors `e k`, and the vectors
`r i = ∑ k ∈ s, w k (c k - V (i + 1)'(X (i + 1))(e k)) e k`. In the setting of
`memLp_and_variance_tilted_tiltedChain_le`, the variance of
`∑ i, a i * ∑ k ∈ s, w k * (c k - V (i + 1)'(X (i + 1))(e k)) ^ 2` is at most `4` times the mean of
`∑ i, a i ^ 2 / (ζ (i + 1) - ζ i) * V (i + 1)''(X (i + 1))(r i, r i)`. The weights `a i` and `w k`
may have any sign. -/
theorem memLp_and_variance_sum_sq_residual_le (hζ0 : 0 ≤ ζ 0) (hζ : ∀ i < n, ζ i < ζ (i + 1))
    (hζn : ζ n = 1) (hpos : ∀ x v, 0 ≤ fderiv ℝ (fderiv ℝ (V n)) x v v) (l : E →L[ℝ] ℝ)
    {X : ℕ → (Fin n → F) →L[ℝ] E} (hX : ∀ j y, X j y = tiltedChainPosition (fun i => L i) j y)
    {κ : Type*} (s : Finset κ) (e : κ → E) (c w : κ → ℝ) (a : Fin n → ℝ)
    {r : Fin n → (Fin n → F) → E} (hr : ∀ i y,
      r i y = ∑ k ∈ s, (w k * (c k - fderiv ℝ (V (i + 1)) (X (i + 1) y) (e k))) • e k) :
    MemLp (fun y => ∑ i, a i * ∑ k ∈ s, w k * (c k - fderiv ℝ (V (i + 1)) (X (i + 1) y) (e k)) ^ 2)
        2 (((Measure.pi fun _ : Fin n => stdGaussian F).tilted
        (tiltedChainLogDensity (fun i => L i) ζ V n)).tilted fun y => l (X n y) - V n (X n y)) ∧
      Var[fun y => ∑ i, a i * ∑ k ∈ s, w k * (c k - fderiv ℝ (V (i + 1)) (X (i + 1) y) (e k)) ^ 2;
          ((Measure.pi fun _ : Fin n => stdGaussian F).tilted
            (tiltedChainLogDensity (fun i => L i) ζ V n)).tilted
              fun y => l (X n y) - V n (X n y)] ≤
        4 * ∫ y, ∑ i : Fin n, a i ^ 2 / (ζ (i + 1) - ζ i) *
            fderiv ℝ (fderiv ℝ (V (i + 1))) (X (i + 1) y) (r i y) (r i y)
          ∂((Measure.pi fun _ : Fin n => stdGaussian F).tilted
            (tiltedChainLogDensity (fun i => L i) ζ V n)).tilted
              fun y => l (X n y) - V n (X n y) := by
  have hreg (i : Fin n) := exists_hasLipschitzHessian_of_recursion
    (fun i => (L i).continuous.measurable) (fun i => integrable_exp_mul_norm_clm_stdGaussian (L i))
    hV hn i.isLt
  have h := memLp_and_variance_tilted_tiltedChain_le hV hn hζ0 hζ hζn hpos l hX
    (u := fun i y => (-2 * a i) • r i y) (g := fun y => ∑ i, a i * ∑ k ∈ s, w k *
      (c k - fderiv ℝ (V (i + 1)) (X (i + 1) y) (e k)) ^ 2) (fun i => ?_) fun y => ?_
  · refine ⟨h.1, h.2.trans_eq ?_⟩
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    simp only [Finset.mul_sum, map_smul, _root_.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  · obtain ⟨D₂, K, h⟩ := hreg i
    obtain ⟨B, Λ, h1, h2⟩ := h.exists_lipschitzWith_sum_sub_fderiv_smul s e c w (X (i + 1))
    simp only [← hr] at h1 h2
    refine ⟨‖-2 * a i‖₊ * B, _, (lipschitzWith_smul (-2 * a i)).comp h1, fun y => ?_⟩
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (h2 y) (norm_nonneg _)
  · have h1 (i : Fin n) : HasFDerivAt (fun y => a i * ∑ k ∈ s, w k *
        (c k - fderiv ℝ (V (i + 1)) (X (i + 1) y) (e k)) ^ 2)
          ((fderiv ℝ (fderiv ℝ (V (i + 1))) (X (i + 1) y) ((-2 * a i) • r i y)).comp
            (X (i + 1))) y := by
      obtain ⟨D₂, K, h⟩ := hreg i
      refine ((h.hasFDerivAt_sum_sq_sub_fderiv s e c w (X (i + 1)) y).const_mul (a i)).congr_fderiv
        ?_
      ext v
      simp only [← hr, map_smul, _root_.smul_apply, ContinuousLinearMap.comp_apply, smul_eq_mul]
      ring
    exact HasFDerivAt.fun_sum fun i _ => h1 i

end ProbabilityTheory
