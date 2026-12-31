/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Moments.LogMeanExp.LipschitzHessian
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.Probability.Moments.Variance
import LeanMachineLearning.ForMathlib.Analysis.Normed.LipschitzGrowth
import LeanMachineLearning.ForMathlib.Probability.Moments.LogConcave.BrascampLieb

/-!
# Concentration under a density with a convex energy along several linear maps

Consider a probability measure with density proportional to `exp (-H₀(y) - ∑ j, c j U j(X j y))`,
where `H₀` is uniformly convex, the functions `U j` are convex, the weights `c j` are positive and
the maps `X j` are linear. An observable whose derivative is a combination of the second derivatives
of the `U j` has a small variance: by the Brascamp--Lieb inequality the inverse of the second
derivative of the energy cancels one of the factors `U j''`.

In the Parisi formula, `X j y` is the position after `j` steps, and the observable is a level
average of the squared error with which the conditional mean predicts a spin.

## Main results

* `MeasureTheory.memLp_and_variance_le_of_fderiv_eq_sum_hessian`: the bound for the variance.

## References

* E. Marinari, J.-C. Mourrat, G. Parisi, *The Edwards–Anderson model in large dimension*, Lemmas 3.5
  and 3.6. There the sum over `j` is an integral over a continuum of levels.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace MeasureTheory

variable {Y E κ : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup E]
  [NormedSpace ℝ E]

/-- The linear form `v ↦ U''(X y)(u y, X v)` is a bounded and Lipschitz function of `y` if `u` is
one. -/
private theorem exists_lipschitzWith_hessian_comp {D D₂ K : ℝ≥0} {U : E → ℝ}
    (hU : HasLipschitzHessian D D₂ K U) (X : Y →L[ℝ] E) {u : Y → E} {B Λ : ℝ≥0}
    (hu : LipschitzWith Λ u) (hB : ∀ y, ‖u y‖ ≤ B) :
    (∃ Λ', LipschitzWith Λ' fun y => fderiv ℝ (fderiv ℝ U) (X y) (u y)) ∧
      ∀ y, ‖(fderiv ℝ (fderiv ℝ U) (X y) (u y)).comp X‖ ≤ D₂ * B * ‖X‖ := by
  refine ⟨⟨_, (hU.lipschitzWith.comp X.lipschitzWith).bilinear_of_norm_le (.id ℝ _) hu
    (fun y => hU.norm_fderiv_fderiv_le _) hB⟩, fun y => ?_⟩
  refine (ContinuousLinearMap.opNorm_comp_le _ X).trans (mul_le_mul_of_nonneg_right ?_
    (norm_nonneg X))
  exact ContinuousLinearMap.le_of_opNorm_le_of_le _ (hU.norm_fderiv_fderiv_le _) (hB y)

/-- The second derivative of `c * U (X y)`. -/
private theorem hessian_mul_comp_apply {D D₂ K : ℝ≥0} {U : E → ℝ}
    (hU : HasLipschitzHessian D D₂ K U) (X : Y →L[ℝ] E) (c : ℝ) (y v : Y) :
    fderiv ℝ (fderiv ℝ fun y => c * U (X y)) y v v =
      c * fderiv ℝ (fderiv ℝ U) (X y) (X v) (X v) := by
  have h1 := hU.comp_add_clm 0 X
  have h2 := hU.fderiv_fderiv_comp_add_clm 0 X y
  simp only [zero_add] at h1 h2
  rw [h1.fderiv_fderiv_const_mul c y, h2]
  simp

/-- The derivative of the observable is bounded and uniformly continuous. -/
private theorem bounded_and_uniformContinuous_sum_hessian_comp {s : Finset κ} {U : κ → E → ℝ}
    (hU : ∀ j ∈ s, ∃ D D₂ K, HasLipschitzHessian D D₂ K (U j)) (X : κ → Y →L[ℝ] E) {u : κ → Y → E}
    (hu : ∀ j ∈ s, ∃ B Λ : ℝ≥0, LipschitzWith Λ (u j) ∧ ∀ y, ‖u j y‖ ≤ B) :
    (∃ A : ℝ, ∀ y, ‖∑ j ∈ s, (fderiv ℝ (fderiv ℝ (U j)) (X j y) (u j y)).comp (X j)‖ ≤ A) ∧
      UniformContinuous fun y =>
        ∑ j ∈ s, (fderiv ℝ (fderiv ℝ (U j)) (X j y) (u j y)).comp (X j) := by
  constructor
  · have h (j) (hj : j ∈ s) : ∃ A : ℝ, ∀ y,
        ‖(fderiv ℝ (fderiv ℝ (U j)) (X j y) (u j y)).comp (X j)‖ ≤ A := by
      obtain ⟨D, D₂, K, h⟩ := hU j hj
      obtain ⟨B, Λ, h1, h2⟩ := hu j hj
      exact ⟨_, (exists_lipschitzWith_hessian_comp h (X j) h1 h2).2⟩
    choose! A hA using h
    exact ⟨∑ j ∈ s, A j, fun y => norm_sum_le_of_le _ fun j hj => hA j hj y⟩
  · have h0 := Finset.sum_induction (s := s)
      (fun j y => (fderiv ℝ (fderiv ℝ (U j)) (X j y) (u j y)).comp (X j)) UniformContinuous
      (fun _ _ => UniformContinuous.add) uniformContinuous_const fun j hj => ?_
    · simpa only [Finset.sum_fn] using h0
    obtain ⟨D, D₂, K, h⟩ := hU j hj
    obtain ⟨B, Λ, h1, h2⟩ := hu j hj
    obtain ⟨Λ', h3⟩ := (exists_lipschitzWith_hessian_comp h (X j) h1 h2).1
    exact ((ContinuousLinearMap.compL ℝ Y E ℝ).flip (X j)).uniformContinuous.comp
      h3.uniformContinuous

/-- The bound for the variance is integrable for every finite measure. -/
private theorem integrable_sum_hessian [MeasurableSpace Y] [BorelSpace Y]
    [SecondCountableTopology Y] {G : Measure Y} [IsFiniteMeasure G] {s : Finset κ} {U : κ → E → ℝ}
    (hU : ∀ j ∈ s, ∃ D D₂ K, HasLipschitzHessian D D₂ K (U j)) (X : κ → Y →L[ℝ] E) {u : κ → Y → E}
    (hu : ∀ j ∈ s, ∃ B Λ : ℝ≥0, LipschitzWith Λ (u j) ∧ ∀ y, ‖u j y‖ ≤ B) (a : κ → ℝ) :
    Integrable (fun y => ∑ j ∈ s,
      a j * fderiv ℝ (fderiv ℝ (U j)) (X j y) (u j y) (u j y)) G := by
  refine integrable_finsetSum _ fun j hj => ?_
  obtain ⟨D, D₂, K, h⟩ := hU j hj
  obtain ⟨B, Λ, h1, h2⟩ := hu j hj
  obtain ⟨Λ', h3⟩ := (exists_lipschitzWith_hessian_comp h (X j) h1 h2).1
  refine Integrable.const_mul (.of_bound (h3.continuous.clm_apply
    h1.continuous).aestronglyMeasurable (D₂ * B * B) (ae_of_all _ fun y => ?_)) _
  refine (h.norm_fderiv_fderiv_apply_le _ _ _).trans ?_
  gcongr <;> exact h2 y

variable [FiniteDimensional ℝ Y] [MeasurableSpace Y] [BorelSpace Y] {μ₀ : Measure Y}
  [μ₀.IsAddHaarMeasure] {s : Finset κ}

/-- **Concentration under a convex energy along several linear maps.** Let `H₀` have a uniformly
continuous second derivative that is at least `l > 0`. Let the functions `U j` have a bounded first
and a bounded and Lipschitz second derivative with `U j'' ≥ 0`, let `X j` be linear and `c j > 0`.
Let `g` be a function whose derivative at `y` is `v ↦ ∑ j, U j''(X j y)(u j y, X j v)`, where the
vectors `u j y` are bounded and Lipschitz in `y`. For the probability measure with density
proportional to `exp (-H₀(y) - ∑ j, c j U j(X j y))`, the variance of `g` is at most the mean of
`∑ j, (c j)⁻¹ U j''(X j y)(u j y, u j y)`. The bound does not depend on `H₀` or on `X j`. -/
theorem memLp_and_variance_le_of_fderiv_eq_sum_hessian {H₀ : Y → ℝ} {H₀' : Y → Y →L[ℝ] ℝ}
    {H₀'' : Y → Y →L[ℝ] Y →L[ℝ] ℝ} (hH : ∀ y, HasFDerivAt H₀ (H₀' y) y)
    (hH' : ∀ y, HasFDerivAt H₀' (H₀'' y) y) (hH'' : UniformContinuous H₀'') {l : ℝ} (hl : 0 < l)
    (hlH : ∀ y v, l * ‖v‖ ^ 2 ≤ H₀'' y v v) {U : κ → E → ℝ}
    (hU : ∀ j ∈ s, ∃ D D₂ K, HasLipschitzHessian D D₂ K (U j))
    (hpos : ∀ j ∈ s, ∀ x v, 0 ≤ fderiv ℝ (fderiv ℝ (U j)) x v v) (X : κ → Y →L[ℝ] E) {c : κ → ℝ}
    (hc : ∀ j ∈ s, 0 < c j) {u : κ → Y → E}
    (hu : ∀ j ∈ s, ∃ B Λ : ℝ≥0, LipschitzWith Λ (u j) ∧ ∀ y, ‖u j y‖ ≤ B) {g : Y → ℝ}
    (hg : ∀ y, HasFDerivAt g
      (∑ j ∈ s, (fderiv ℝ (fderiv ℝ (U j)) (X j y) (u j y)).comp (X j)) y) :
    MemLp g 2 (μ₀.tilted fun y => -(H₀ y + ∑ j ∈ s, c j * U j (X j y))) ∧
      Var[g; μ₀.tilted fun y => -(H₀ y + ∑ j ∈ s, c j * U j (X j y))] ≤
        ∫ y, ∑ j ∈ s, (c j)⁻¹ * fderiv ℝ (fderiv ℝ (U j)) (X j y) (u j y) (u j y)
          ∂(μ₀.tilted fun y => -(H₀ y + ∑ j ∈ s, c j * U j (X j y))) := by
  have hUX (j) (hj : j ∈ s) : ∃ D D₂ K, HasLipschitzHessian D D₂ K fun y => c j * U j (X j y) := by
    obtain ⟨D, D₂, K, h⟩ := hU j hj
    exact ⟨_, _, _, by simpa using (h.comp_add_clm 0 (X j)).const_mul (c j)⟩
  obtain ⟨⟨D, D₂, K, hW⟩, hW2⟩ := exists_hasLipschitzHessian_sum s hUX
  have hW2' (y v : Y) : fderiv ℝ (fderiv ℝ fun y => ∑ j ∈ s, c j * U j (X j y)) y v v =
      ∑ j ∈ s, c j * fderiv ℝ (fderiv ℝ (U j)) (X j y) (X j v) (X j v) := by
    rw [hW2, _root_.sum_apply, _root_.sum_apply]
    refine Finset.sum_congr rfl fun j hj => ?_
    obtain ⟨D, D₂, K, h⟩ := hU j hj
    exact hessian_mul_comp_apply h (X j) (c j) y v
  have hQ0 (j) (hj : j ∈ s) (y v : Y) :
      0 ≤ c j * fderiv ℝ (fderiv ℝ (U j)) (X j y) (X j v) (X j v) :=
    mul_nonneg (hc j hj).le (hpos j hj _ _)
  have hk0 (j) (hj : j ∈ s) (y : Y) :
      0 ≤ (c j)⁻¹ * fderiv ℝ (fderiv ℝ (U j)) (X j y) (u j y) (u j y) :=
    mul_nonneg (inv_nonneg.2 (hc j hj).le) (hpos j hj _ _)
  obtain ⟨⟨A, hA⟩, hgu⟩ := bounded_and_uniformContinuous_sum_hessian_comp hU X hu
  have hk := integrable_sum_hessian (G := μ₀.tilted fun y => -(H₀ y + ∑ j ∈ s, c j * U j (X j y)))
    hU X hu fun j => (c j)⁻¹
  refine memLp_and_variance_le_integral_of_sq_fderiv_le_mul_hessian
    (H' := fun y => H₀' y + fderiv ℝ (fun y => ∑ j ∈ s, c j * U j (X j y)) y)
    (H'' := fun y => H₀'' y + fderiv ℝ (fderiv ℝ fun y => ∑ j ∈ s, c j * U j (X j y)) y)
    (fun y => (hH y).add (hW.differentiable y).hasFDerivAt)
    (fun y => (hH' y).add (hW.differentiable_fderiv y).hasFDerivAt)
    ?_ hl (fun y v => ?_) hg hgu hA hk (fun y => Finset.sum_nonneg fun j hj => hk0 j hj y)
    fun y v => ?_
  · exact hH''.add hW.lipschitzWith.uniformContinuous
  · rw [_root_.add_apply, _root_.add_apply, hW2']
    exact (hlH y v).trans (le_add_of_nonneg_right (Finset.sum_nonneg fun j hj => hQ0 j hj y v))
  · rw [_root_.add_apply, _root_.add_apply, hW2', _root_.sum_apply]
    refine (Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul s (fun j hj => hk0 j hj y)
      (fun j hj => hQ0 j hj y v) fun j hj => ?_).trans (mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_left ((mul_nonneg hl.le (sq_nonneg _)).trans (hlH y v)))
        (Finset.sum_nonneg fun j hj => hk0 j hj y))
    obtain ⟨D, D₂, K, h⟩ := hU j hj
    have hcs := LinearMap.BilinForm.apply_sq_le_of_symm
      (B := (fderiv ℝ (fderiv ℝ (U j)) (X j y)).toLinearMap₁₂) (hpos j hj _)
      ⟨h.fderiv_fderiv_comm _⟩ (u j y) (X j v)
    refine hcs.trans_eq ?_
    rw [mul_mul_mul_comm, inv_mul_cancel₀ (hc j hj).ne', one_mul]
    rfl

end MeasureTheory
