/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import TauCeti.Probability.Quantile.Median
public import TauCeti.Probability.RandomField.GaussianField.BorellTIS
import LeanMachineLearning.ForMathlib.Probability.Moments.MaximalVariance
import LeanMachineLearning.ForMathlib.Probability.Moments.SubGaussian.Quantile
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import TauCeti.Analysis.Normed.Module.Dual.Norming
import TauCeti.Probability.Distributions.Gaussian.ChiSquared
import TauCeti.Probability.Distributions.Gaussian.SmallBall
import TauCeti.Probability.Moments.SubGaussian.Basic

/-!
# Concentration of the norm of a Gaussian vector

Let `μ` be a Gaussian measure on a separable Banach space `E`, centred or not, and let `σ²` be the
largest variance of a continuous linear functional of norm at most `1`. The norm is the supremum of
countably many functionals `|φ|`. So the Borell-TIS inequality shows that `‖x‖ - ∫ ‖y‖ ∂μ` is
sub-Gaussian with variance proxy `σ²`. The Landau-Shepp-Marcus-Fernique theorem gives the exact
range of the quadratic exponential moments: `∫ exp (α ‖x‖²) ∂μ < ∞` if and only if `2 σ² α < 1`.

## Main results

* `ProbabilityTheory.IsGaussianProcess.hasSubgaussianMGF_iSup_abs_sub_integral`: the Borell-TIS
  inequality for `sup |f|`.
* `ProbabilityTheory.IsGaussianProcess.abs_integral_iSup_sub_le_of_isMedian`: the mean and the
  medians of the supremum of a Gaussian field.
* `ProbabilityTheory.IsGaussian.hasSubgaussianMGF_norm_sub_integral`: concentration of the norm.
* `ProbabilityTheory.IsGaussian.integrable_exp_mul_sq_norm_iff`: the
  Landau-Shepp-Marcus-Fernique theorem.

## References

* R. van Handel, *Probability in High Dimension*, Problem 3.18.
-/

open MeasureTheory Metric Real Set TopologicalSpace
open scoped NNReal

public section

namespace ProbabilityTheory

section Field

variable {Ω T : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [Countable T] {f : T → Ω → ℝ}

/-- **The Borell-TIS inequality for `sup |f|`.** For a Gaussian field on a countable set with
almost surely bounded paths, `sup |f|` minus its mean is sub-Gaussian. The variance proxy is the
largest variance. -/
theorem IsGaussianProcess.hasSubgaussianMGF_iSup_abs_sub_integral (hf : IsGaussianProcess f P)
    (hbdd : ∀ᵐ ω ∂P, BddAbove (range fun t ↦ |f t ω|)) :
    HasSubgaussianMGF (fun ω ↦ (⨆ t, |f t ω|) - ∫ ω', ⨆ t, |f t ω'| ∂P)
      (⨆ t, Var[f t; P]).toNNReal P := by
  have := hf.isProbabilityMeasure
  cases isEmpty_or_nonempty T
  · simp
  have hV := bddAbove_range_variance_of_bddAbove_abs hf.hasGaussianLaw_eval hbdd
  -- `|f|` is the maximum of `f` and `-f`, so index the field by `T` and a sign.
  set g : T × Bool → Ω → ℝ := fun p ω ↦ (if p.2 then 1 else -1 : ℝ) • f p.1 ω with hg
  have hgG : IsGaussianProcess g P :=
    (hf.comp_right Prod.fst).smul fun p : T × Bool ↦ if p.2 then 1 else -1
  have hle (p : T × Bool) (ω : Ω) : g p ω ≤ |f p.1 ω| := by
    rcases p with ⟨t, _ | _⟩ <;> simp [hg, neg_le_abs, le_abs_self]
  have hvar (p : T × Bool) : Var[g p; P] = Var[f p.1; P] := by
    rcases p with ⟨t, _ | _⟩ <;> simp [hg, variance_fun_neg]
  have hgb : ∀ᵐ ω ∂P, BddAbove (range fun p ↦ g p ω) := hbdd.mono fun ω ⟨C, hC⟩ ↦
    ⟨C, forall_mem_range.2 fun p ↦ (hle p ω).trans (hC (mem_range_self p.1))⟩
  have hsup : (fun ω ↦ ⨆ p, g p ω) =ᵐ[P] fun ω ↦ ⨆ t, |f t ω| := by
    filter_upwards [hbdd, hgb] with ω h1 h2
    refine (ciSup_le fun p ↦ (hle p ω).trans (le_ciSup h1 p.1)).antisymm (ciSup_le fun t ↦ ?_)
    exact abs_le'.2 ⟨by simpa [hg] using le_ciSup h2 (t, true),
      by simpa [hg] using le_ciSup h2 (t, false)⟩
  have hsupV : ⨆ p, Var[g p; P] = ⨆ t, Var[f t; P] := by
    simp only [hvar]
    exact Prod.fst_surjective.iSup_comp fun t ↦ Var[f t; P]
  have hgV : BddAbove (range fun p ↦ Var[g p; P]) := by
    simp only [hvar]
    exact hV.mono (range_comp_subset_range Prod.fst fun t ↦ Var[f t; P])
  have h := hgG.hasSubgaussianMGF_iSup_sub_integral hgb hgV
  rw [hsupV, integral_congr_ae hsup] at h
  exact h.congr (hsup.mono fun ω hω ↦ congrArg (· - _) hω)

/-- **Mean and median of the supremum of a Gaussian field:** they differ by at most
`√(2 σ² log 2)`, where `σ²` is the largest variance. -/
theorem IsGaussianProcess.abs_integral_iSup_sub_le_of_isMedian (hf : IsGaussianProcess f P)
    (hbdd : ∀ᵐ ω ∂P, BddAbove (range fun t ↦ f t ω))
    (hV : BddAbove (range fun t ↦ Var[f t; P])) {m : ℝ}
    (hm : (P.map fun ω ↦ ⨆ t, f t ω).IsMedian m) :
    |∫ ω, ⨆ t, f t ω ∂P - m| ≤ √(2 * (⨆ t, Var[f t; P]) * log 2) := by
  have h := (hf.hasSubgaussianMGF_iSup_sub_integral hbdd hV).abs_sub_le_of_isMedian hm
  rwa [Real.coe_toNNReal _ (Real.iSup_nonneg fun t ↦ variance_nonneg _ _)] at h

end Field

/-- If `exp (t Y²)` is integrable for a Gaussian variable `Y`, centred or not, then
`2 Var[Y] t < 1`. The centred case follows since `y² ≤ max ((y + m)²) ((-y + m)²)`. -/
theorem HasGaussianLaw.two_mul_variance_mul_lt_one {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {Y : Ω → ℝ} (hY : HasGaussianLaw Y P) {t : ℝ}
    (h : Integrable (fun ω ↦ exp (t * Y ω ^ 2)) P) : 2 * Var[Y; P] * t < 1 := by
  rcases le_or_gt t 0 with ht | ht
  · have := mul_nonpos_of_nonneg_of_nonpos (variance_nonneg Y P) ht
    linarith
  set v := Var[Y; P].toNNReal with hv
  set m := P[Y]
  have hc (a : ℝ) : Continuous fun y : ℝ ↦ exp (t * (y + a) ^ 2) := by fun_prop
  have h1 : Integrable (fun y ↦ exp (t * (y + m) ^ 2)) (gaussianReal 0 v) := by
    have h2 : Integrable (fun y ↦ exp (t * y ^ 2)) (gaussianReal m v) := by
      rw [← hY.map_eq_gaussianReal, integrable_map_measure (by fun_prop) hY.aemeasurable]
      exact h
    rwa [← zero_add m, ← gaussianReal_map_add_const, integrable_map_measure (by fun_prop)
      (by fun_prop)] at h2
  have h2 : Integrable (fun y ↦ exp (t * (-y + m) ^ 2)) (gaussianReal 0 v) := by
    have h3 := h1
    rwa [← neg_zero, ← gaussianReal_map_neg, integrable_map_measure (hc m).aestronglyMeasurable
      (by fun_prop)] at h3
  have h3 : Integrable (fun y ↦ exp (t * y ^ 2)) (gaussianReal 0 v) := by
    refine (h1.add h2).mono' (by fun_prop) (ae_of_all _ fun y ↦ ?_)
    rw [Real.norm_of_nonneg (exp_pos _).le, Pi.add_apply]
    rcases le_total 0 (y * m) with hym | hym
    · refine (exp_le_exp.2 ?_).trans (le_add_of_nonneg_right (exp_pos _).le)
      gcongr t * ?_
      nlinarith [sq_nonneg m]
    · refine (exp_le_exp.2 ?_).trans (le_add_of_nonneg_left (exp_pos _).le)
      gcongr t * ?_
      nlinarith [sq_nonneg m]
  have h4 := ((HasLaw.id (μ := gaussianReal 0 v)).integrable_exp_mul_sq_gaussianReal_iff t).1 h3
  rw [hv, Real.coe_toNNReal _ (variance_nonneg _ _)] at h4
  linarith

namespace IsGaussian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [IsGaussian μ]

/-- The variances of the functionals in the unit ball of the dual space are bounded. -/
theorem bddAbove_range_variance_closedBall :
    BddAbove (range fun φ : closedBall (0 : StrongDual ℝ E) 1 ↦ Var[φ.val; μ]) := by
  obtain ⟨φ, -, hφ⟩ := exists_forall_variance_strongDual_le (memLp_two_id (μ := μ))
  exact ⟨_, forall_mem_range.2 fun ψ ↦ hφ ψ (mem_closedBall_zero_iff.1 ψ.property)⟩

omit [CompleteSpace E] in
/-- On a separable normed space with a Gaussian measure, the norm is the supremum of the absolute
value of a countable Gaussian field of functionals of norm at most `1`. -/
theorem exists_countable_iSup_abs_eq_norm :
    ∃ D : Set (StrongDual ℝ E), D.Countable ∧ D.Nonempty ∧ D ⊆ closedBall 0 1 ∧
      IsGaussianProcess (fun (φ : D) x ↦ φ.val x) μ ∧
      ∀ x, BddAbove (range fun φ : D ↦ |φ.val x|) ∧ ⨆ φ : D, |φ.val x| = ‖x‖ := by
  obtain ⟨D, hDc, hD, hlub⟩ :=
    (IsSeparable.of_separableSpace (univ : Set E)).exists_countable_dual_norming (𝕜 := ℝ)
  have hne : D.Nonempty := (hlub 0 (mem_univ _)).nonempty.of_image
  refine ⟨D, hDc, hne, fun φ hφ ↦ mem_closedBall_zero_iff.2 (hD φ hφ), ⟨fun I ↦ ?_⟩, fun x ↦ ?_⟩
  · exact (IsGaussian.hasGaussianLaw_id (μ := μ)).map (ContinuousLinearMap.pi fun φ : I ↦ φ.val.val)
  · have h := hlub x (mem_univ _)
    rw [image_eq_range] at h
    have := hne.to_subtype
    exact ⟨h.bddAbove, h.iSup_eq⟩

/-- **Concentration of the norm of a Gaussian vector:** on a separable Banach space, the norm minus
its mean is sub-Gaussian. The variance proxy is the largest variance of a functional of norm at
most `1`. -/
theorem hasSubgaussianMGF_norm_sub_integral :
    HasSubgaussianMGF (fun x ↦ ‖x‖ - ∫ y, ‖y‖ ∂μ)
      (⨆ φ : closedBall (0 : StrongDual ℝ E) 1, Var[φ.val; μ]).toNNReal μ := by
  obtain ⟨D, hDc, hne, hD, hG, hsup⟩ := exists_countable_iSup_abs_eq_norm μ
  have := hDc.to_subtype
  have := hne.to_subtype
  have h := hG.hasSubgaussianMGF_iSup_abs_sub_integral (ae_of_all _ fun x ↦ (hsup x).1)
  simp only [(hsup _).2] at h
  exact h.mono <| Real.toNNReal_le_toNNReal <| ciSup_le fun φ ↦
    le_ciSup (bddAbove_range_variance_closedBall μ) ⟨φ, hD φ.property⟩

/-- **The Landau-Shepp-Marcus-Fernique theorem:** for a Gaussian measure on a separable Banach
space, centred or not, `exp (α ‖x‖²)` is integrable if and only if `2 σ² α < 1`, where `σ²` is the
largest variance of a functional of norm at most `1`. -/
theorem integrable_exp_mul_sq_norm_iff (α : ℝ) :
    Integrable (fun x ↦ exp (α * ‖x‖ ^ 2)) μ ↔
      2 * (⨆ φ : closedBall (0 : StrongDual ℝ E) 1, Var[φ.val; μ]) * α < 1 := by
  have hbdd := bddAbove_range_variance_closedBall μ
  have h0 : 0 ≤ ⨆ φ : closedBall (0 : StrongDual ℝ E) 1, Var[φ.val; μ] :=
    Real.iSup_nonneg fun φ ↦ variance_nonneg _ _
  rcases le_or_gt α 0 with hα | hα
  · refine iff_of_true (.of_bound (by fun_prop) 1 (ae_of_all _ fun x ↦ ?_))
      (by linarith [mul_nonpos_of_nonneg_of_nonpos h0 hα])
    rw [Real.norm_of_nonneg (exp_pos _).le, exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg hα (sq_nonneg _)
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨φ, hφ, hmax⟩ := exists_forall_variance_strongDual_le (memLp_two_id (μ := μ))
    have h1 : Integrable (fun x ↦ exp (α * φ x ^ 2)) μ := by
      refine h.mono' (by fun_prop) (ae_of_all _ fun x ↦ ?_)
      rw [Real.norm_of_nonneg (exp_pos _).le, ← sq_abs (φ x)]
      gcongr
      simpa using φ.le_of_opNorm_le hφ x
    have h2 := HasGaussianLaw.two_mul_variance_mul_lt_one
      ((IsGaussian.hasGaussianLaw_id (μ := μ)).map φ) h1
    refine lt_of_le_of_lt ?_ h2
    gcongr
    exact Real.iSup_le (fun ψ ↦ hmax ψ (mem_closedBall_zero_iff.1 ψ.property)) (variance_nonneg _ _)
  · obtain ⟨D, hDc, hne, hD, hG, hsup⟩ := exists_countable_iSup_abs_eq_norm μ
    have := hDc.to_subtype
    have := hne.to_subtype
    have h1 := hG.integrable_exp_mul_sq_iSup_abs (α := α) (ae_of_all _ fun x ↦ (hsup x).1)
      (lt_of_le_of_lt (by
        gcongr
        exact ciSup_le fun φ ↦ le_ciSup hbdd ⟨φ, hD φ.property⟩) h)
    simpa only [(hsup _).2] using h1

end IsGaussian

end ProbabilityTheory
