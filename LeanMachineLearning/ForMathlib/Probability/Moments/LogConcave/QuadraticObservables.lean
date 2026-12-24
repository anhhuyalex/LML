/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Analysis.Calculus.PointwiseLipschitz
public import LeanMachineLearning.ForMathlib.Probability.Moments.LogConcave.ConcaveTilt
public import LeanMachineLearning.ForMathlib.Probability.Moments.Variance

/-!
# Variance of quadratic observables under a strongly log-concave measure

Let `G` have the density `exp g` with respect to a Haar measure, up to normalization, where
`g + κ ‖·‖²` is concave and `κ > 0`. The Poincaré inequality gives the following bounds for a
continuous linear map `A` with `‖A x‖ ≤ a ‖x‖`.

* `ConcaveOn.memLp_and_variance_tilted_le_integral_sq`: the inequality for a function with
  `|f x - f y| ≤ L (x, y) ‖x - y‖`, in the form `Var f ≤ (2 κ)⁻¹ ∫ L (x, x)² dG`.
* `ConcaveOn.memLp_and_variance_norm_sq_tilted_le`: `Var ‖A x‖² ≤ (2 a² / κ) ∫ ‖A x‖² dG`.
* `ConcaveOn.memLp_and_variance_inner_tilted_le`: `Var ⟪A x, A y⟫ ≤ (a² / κ) ∫ ‖A x‖² dG` for two
  independent points `x`, `y`.

With `A x = x / √N` these are the variances of the self-overlap and of the overlap in a spin glass
with continuous spins.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped NNReal RealInnerProductSpace

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ₀ : Measure E} [μ₀.IsAddHaarMeasure] {g : E → ℝ} {κ : ℝ}
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- **Poincaré inequality with a variable Lipschitz constant** for a strongly log-concave measure:
if `|f x - f y| ≤ L (x, y) ‖x - y‖` with `L` continuous, then
`Var f ≤ (2 κ)⁻¹ ∫ L (x, x)² dG`. -/
theorem ConcaveOn.memLp_and_variance_tilted_le_integral_sq (hκ : 0 < κ)
    (hconc : ConcaveOn ℝ Set.univ fun z => g z + κ * ‖z‖ ^ 2)
    (hg : Integrable (fun x => Real.exp (g x)) μ₀) {f : E → ℝ} {L : E × E → ℝ} (hL : Continuous L)
    (hL0 : ∀ p, 0 ≤ L p) (hf : ∀ x y, |f x - f y| ≤ L (x, y) * ‖x - y‖)
    (hi : Integrable (fun x => L (x, x) ^ 2) (μ₀.tilted g)) :
    MemLp f 2 (μ₀.tilted g) ∧
      Var[f; μ₀.tilted g] ≤ (2 * κ)⁻¹ * ∫ x, L (x, x) ^ 2 ∂μ₀.tilted g := by
  obtain ⟨h1, h2⟩ := locallyLipschitz_and_norm_fderiv_le_of_norm_sub_le (f := f) hL hL0 hf
  have h3 (x : E) : ‖fderiv ℝ f x‖ ^ 2 ≤ L (x, x) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (h2 x) 2
  have h4 : Integrable (fun x => ‖fderiv ℝ f x‖ ^ 2) (μ₀.tilted g) :=
    hi.mono' ((measurable_fderiv ℝ f).norm.pow_const 2).aestronglyMeasurable
      (.of_forall fun x => by
        simpa only [Real.norm_of_nonneg (sq_nonneg ‖fderiv ℝ f x‖)] using h3 x)
  have h5 := memLp_and_variance_le_integral_norm_fderiv_sq_of_locallyLipschitz_of_midpoint_gap
    (μ₀ := μ₀) (C := Set.univ) (H := fun x => -g x) convex_univ
    (by simpa only [neg_neg, integrableOn_univ] using hg)
    (Measure.measure_univ_ne_zero.2 (NeZero.ne _))
    (fun x _ y _ => hconc.midpoint_gap_le_neg (Set.mem_univ _) (Set.mem_univ _)) hκ h1
    (by simpa only [Measure.restrict_univ, neg_neg] using h4)
  simp only [Measure.restrict_univ, neg_neg] at h5
  exact ⟨h5.1, h5.2.trans (mul_le_mul_of_nonneg_left (integral_mono h4 hi h3) (by positivity))⟩

/-- **Variance of a quadratic form:** `Var ‖A x‖² ≤ (2 a² / κ) ∫ ‖A x‖² dG`. -/
theorem ConcaveOn.memLp_and_variance_norm_sq_tilted_le (hκ : 0 < κ)
    (hconc : ConcaveOn ℝ Set.univ fun z => g z + κ * ‖z‖ ^ 2)
    (hg : Integrable (fun x => Real.exp (g x)) μ₀) (A : E →L[ℝ] F) {a : ℝ}
    (hA : ∀ x, ‖A x‖ ≤ a * ‖x‖) (hi : Integrable (fun x => ‖A x‖ ^ 2) (μ₀.tilted g)) :
    MemLp (fun x => ‖A x‖ ^ 2) 2 (μ₀.tilted g) ∧
      Var[fun x => ‖A x‖ ^ 2; μ₀.tilted g] ≤ 2 * a ^ 2 / κ * ∫ x, ‖A x‖ ^ 2 ∂μ₀.tilted g := by
  have h := hconc.memLp_and_variance_tilted_le_integral_sq (μ₀ := μ₀) hκ hg
    (f := fun x => ‖A x‖ ^ 2) (L := fun p => |a| * (‖A p.1‖ + ‖A p.2‖)) (by fun_prop)
    (fun p => by positivity) (fun x y => ?_) ?_
  · refine ⟨h.1, h.2.trans_eq ?_⟩
    have e (x : E) : (|a| * (‖A x‖ + ‖A x‖)) ^ 2 = 4 * a ^ 2 * ‖A x‖ ^ 2 := by
      rw [mul_pow, sq_abs]
      ring
    simp only [e, integral_const_mul]
    field_simp
    ring
  · have h1 : |‖A x‖ - ‖A y‖| ≤ |a| * ‖x - y‖ := (abs_norm_sub_norm_le _ _).trans <| by
      rw [← map_sub]
      exact (hA _).trans (mul_le_mul_of_nonneg_right (le_abs_self a) (norm_nonneg _))
    have e : ‖A x‖ ^ 2 - ‖A y‖ ^ 2 = (‖A x‖ + ‖A y‖) * (‖A x‖ - ‖A y‖) := by ring
    rw [e, abs_mul, abs_of_nonneg (by positivity : 0 ≤ ‖A x‖ + ‖A y‖)]
    exact (mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq (by ring)
  · have e (x : E) : (|a| * (‖A x‖ + ‖A x‖)) ^ 2 = 4 * a ^ 2 * ‖A x‖ ^ 2 := by
      rw [mul_pow, sq_abs]
      ring
    simpa only [e] using hi.const_mul (4 * a ^ 2)

/-- **Variance of the inner product of two independent points:**
`Var ⟪A x, A y⟫ ≤ (a² / κ) ∫ ‖A x‖² dG`. -/
theorem ConcaveOn.memLp_and_variance_inner_tilted_le (hκ : 0 < κ)
    (hconc : ConcaveOn ℝ Set.univ fun z => g z + κ * ‖z‖ ^ 2)
    (hg : Integrable (fun x => Real.exp (g x)) μ₀) (A : E →L[ℝ] F) {a : ℝ}
    (hA : ∀ x, ‖A x‖ ≤ a * ‖x‖) (hi : Integrable (fun x => ‖A x‖ ^ 2) (μ₀.tilted g)) :
    MemLp (fun p : E × E => ⟪A p.1, A p.2⟫) 2 ((μ₀.tilted g).prod (μ₀.tilted g)) ∧
      Var[fun p : E × E => ⟪A p.1, A p.2⟫; (μ₀.tilted g).prod (μ₀.tilted g)] ≤
        a ^ 2 / κ * ∫ x, ‖A x‖ ^ 2 ∂μ₀.tilted g := by
  have hG : IsProbabilityMeasure (μ₀.tilted g) := isProbabilityMeasure_tilted hg
  set G := μ₀.tilted g
  have hm : MemLp (fun p : E × E => ⟪A p.1, A p.2⟫) 2 (G.prod G) := by
    refine (memLp_two_iff_integrable_sq (by fun_prop)).2
      ((hi.mul_prod hi).mono' (by fun_prop) (.of_forall fun p => ?_))
    rw [Real.norm_of_nonneg (sq_nonneg _), ← mul_pow, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) 2
  have hv (x : E) : Var[fun y => ⟪A x, A y⟫; G] ≤ a ^ 2 / (2 * κ) * ‖A x‖ ^ 2 := by
    have h1 := (hconc.memLp_and_variance_tilted_le (μ₀ := μ₀) hκ (A := (‖A x‖ * |a|).toNNReal)
      (f := fun y => ⟪A x, A y⟫) (LipschitzWith.of_dist_le_mul fun y z => ?_)).2
    · rw [Real.coe_toNNReal _ (by positivity), mul_pow, sq_abs] at h1
      exact h1.trans_eq (by ring)
    · rw [Real.dist_eq, ← inner_sub_right, ← map_sub, dist_eq_norm,
        Real.coe_toNNReal _ (by positivity), mul_assoc]
      refine (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
      exact (hA _).trans (mul_le_mul_of_nonneg_right (le_abs_self a) (norm_nonneg _))
  refine ⟨hm, (variance_prod_le_add_integral_variance hm).trans ?_⟩
  have h2 : ∫ x, Var[fun y => ⟪A x, A y⟫; G] ∂G ≤ a ^ 2 / (2 * κ) * ∫ x, ‖A x‖ ^ 2 ∂G := by
    rw [← integral_const_mul]
    exact integral_mono_of_nonneg (.of_forall fun _ => variance_nonneg _ _) (hi.const_mul _)
      (.of_forall hv)
  have e (y : E) : (fun x => ⟪A x, A y⟫) = fun x => ⟪A y, A x⟫ :=
    funext fun x => real_inner_comm _ _
  simp only [e]
  refine (add_le_add h2 h2).trans_eq ?_
  field_simp
  ring
