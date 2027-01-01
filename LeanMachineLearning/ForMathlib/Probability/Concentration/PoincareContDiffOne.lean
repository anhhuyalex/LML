/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import TauCeti.Probability.Concentration.Poincare.LogSobolev
import LeanMachineLearning.ForMathlib.Probability.LogSobolevMoments
import TauCeti.Analysis.Distribution.TestFunction.Approximation
import TauCeti.Analysis.Sobolev.SmoothCutoff
import TauCeti.Probability.Concentration.Poincare.CompactSupport
import TauCeti.Probability.Moments.Variance

/-!
# The Poincaré inequality for continuously differentiable functions

The Poincaré inequality of a probability measure is required of smooth square-integrable functions.
On a finite-dimensional space it then holds for every `C¹` function with a square-integrable
gradient, and such a function is always square-integrable.

## Main results

* `MeasureTheory.Measure.PoincareInequality.memLp_two_and_variance_le_of_contDiff_one`.

## References

* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities*, Oxford University Press
  (2013), Exercise 5.13.
-/

public section

open Filter MeasureTheory ProbabilityTheory Topology
open scoped ContDiff

namespace MeasureTheory.Measure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [IsProbabilityMeasure μ] {C : ℝ} {f : E → ℝ}

/-- The Poincaré inequality for `C¹` functions with compact support, by uniform approximation of the
function and its derivative with smooth functions. -/
private theorem PoincareInequality.variance_le_of_hasCompactSupport (h : PoincareInequality μ C)
    (hf : ContDiff ℝ 1 f) (hfc : HasCompactSupport f) :
    Var[f; μ] ≤ C * ∫ x, ‖fderiv ℝ f x‖ ^ 2 ∂μ := by
  choose φ hφ using fun n : ℕ ↦ (hf.exists_testFunction_dist_le_and_dist_fderiv_le (Ω := ⊤)
    hfc.isCompact subset_rfl one_pos (by simp) (Nat.one_div_pos_of_nat (n := n))).imp fun _ h ↦ h.2
  obtain ⟨M, hM⟩ := hf.continuous.bounded_above_of_compact_support hfc
  obtain ⟨M', hM'⟩ := (hf.continuous_fderiv one_ne_zero).bounded_above_of_compact_support
    (hfc.fderiv ℝ)
  have hε : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hle (n : ℕ) : 1 / ((n : ℝ) + 1) ≤ 1 :=
    div_le_one_of_le₀ (by linarith [n.cast_nonneg (α := ℝ)]) (by positivity)
  have hφf (x : E) : Tendsto (fun n ↦ φ n x) atTop (𝓝 (f x)) :=
    tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ (hφ n x).1) hε)
  have hDφf (x : E) : Tendsto (fun n ↦ ‖fderiv ℝ (φ n) x‖) atTop (𝓝 ‖fderiv ℝ f x‖) :=
    (tendsto_iff_dist_tendsto_zero.2
      (squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ (hφ n x).2) hε)).norm
  have hφb (n : ℕ) (x : E) : ‖φ n x‖ ≤ M + 1 :=
    (norm_le_norm_add_const_of_dist_le ((hφ n x).1.trans (hle n))).trans (by linarith [hM x])
  have hDφb (n : ℕ) (x : E) : ‖fderiv ℝ (φ n) x‖ ≤ M' + 1 :=
    (norm_le_norm_add_const_of_dist_le ((hφ n x).2.trans (hle n))).trans (by linarith [hM' x])
  have hDφc (n : ℕ) : Continuous fun x ↦ ‖fderiv ℝ (φ n) x‖ :=
    ((φ n).contDiff.continuous_fderiv (by simp)).norm
  -- The variance and the energy of the approximations converge by bounded convergence.
  have hvar : Tendsto (fun n ↦ Var[φ n; μ]) atTop (𝓝 Var[f; μ]) := by
    have h1 := tendsto_integral_filter_of_norm_le_const (μ := μ) (F := fun n x ↦ φ n x)
      (.of_forall fun n ↦ (φ n).continuous.aestronglyMeasurable)
      ⟨M + 1, .of_forall fun n ↦ .of_forall (hφb n)⟩ (.of_forall hφf)
    have h2 := tendsto_integral_filter_of_norm_le_const (μ := μ) (F := fun n x ↦ φ n x ^ 2)
      (.of_forall fun n ↦ ((φ n).continuous.pow 2).aestronglyMeasurable)
      ⟨(M + 1) ^ 2, .of_forall fun n ↦ .of_forall fun x ↦ by
        rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hφb n x) 2⟩
      (.of_forall fun x ↦ (hφf x).pow 2)
    rw [variance_eq_sub (hf.continuous.memLp_of_hasCompactSupport hfc)]
    refine (h2.sub (h1.pow 2)).congr fun n ↦ ?_
    rw [variance_eq_sub ((φ n).continuous.memLp_of_hasCompactSupport (φ n).hasCompactSupport)]
    rfl
  have henergy := tendsto_integral_filter_of_norm_le_const (μ := μ)
    (F := fun n x ↦ ‖fderiv ℝ (φ n) x‖ ^ 2)
    (.of_forall fun n ↦ ((hDφc n).pow 2).aestronglyMeasurable)
    ⟨(M' + 1) ^ 2, .of_forall fun n ↦ .of_forall fun x ↦ by
      rw [norm_pow, norm_norm]
      exact pow_le_pow_left₀ (norm_nonneg _) (hDφb n x) 2⟩
    (.of_forall fun x ↦ (hDφf x).pow 2)
  exact le_of_tendsto_of_tendsto' hvar (henergy.const_mul C) fun n ↦
    poincareInequality_iff_forall_hasCompactSupport.1 h _ (φ n).contDiff (φ n).hasCompactSupport

/-- The Poincaré inequality for square-integrable `C¹` functions. -/
private theorem PoincareInequality.variance_le_of_memLp (h : PoincareInequality μ C)
    (hf : ContDiff ℝ 1 f) (hfL : MemLp f 2 μ) (hdf : MemLp (fun x ↦ ‖fderiv ℝ f x‖) 2 μ) :
    Var[f; μ] ≤ C * ∫ x, ‖fderiv ℝ f x‖ ^ 2 ∂μ := by
  have hdf' := (memLp_norm_iff (hf.continuous_fderiv one_ne_zero).aestronglyMeasurable).1 hdf
  obtain ⟨g, hg, hvalue, hgrad⟩ :=
    TauCeti.exists_contDiff_hasCompactSupport_tendsto_eLpNorm_sub_fderiv_sub (μ := μ)
      ENNReal.ofNat_ne_top (m := 1) hf le_rfl hfL hdf'
  have hvar := tendsto_variance_of_tendsto_eLpNorm_sub hfL
    (fun n ↦ (hg n).1.continuous.memLp_of_hasCompactSupport (hg n).2) hvalue
  have henergy := tendsto_integral_norm_sq_of_tendsto_eLpNorm_sub hdf'
    (fun n ↦ ((hg n).1.continuous_fderiv one_ne_zero).memLp_of_hasCompactSupport
      ((hg n).2.fderiv ℝ)) hgrad
  exact le_of_tendsto_of_tendsto' hvar (henergy.const_mul C)
    fun n ↦ h.variance_le_of_hasCompactSupport (hg n).1 (hg n).2

/-- **The Poincaré inequality for `C¹` functions**, `Var f ≤ C ∫ ‖∇f‖² dμ`. Only the gradient has to
be square-integrable; that `f` is square-integrable is a conclusion. -/
theorem PoincareInequality.memLp_two_and_variance_le_of_contDiff_one (h : PoincareInequality μ C)
    (hf : ContDiff ℝ 1 f) (hdf : MemLp (fun x ↦ ‖fderiv ℝ f x‖) 2 μ) :
    MemLp f 2 μ ∧ Var[f; μ] ≤ C * ∫ x, ‖fderiv ℝ f x‖ ^ 2 ∂μ := by
  have hL : MemLp f 2 μ :=
    (memLp_two_and_variance_le_of_forall_bounded (n := 1) one_ne_zero (fun g hg ⟨B, hB⟩ hgd ↦
      (h.mono (le_abs_self C)).variance_le_of_memLp hg
        (.of_bound hg.continuous.aestronglyMeasurable B (.of_forall hB)) hgd)
      (abs_nonneg C) hf hdf).1
  exact ⟨hL, h.variance_le_of_memLp hf hL hdf⟩

end MeasureTheory.Measure
