/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.SeparableMeasure
import LeanMachineLearning.ForMathlib.Analysis.Normed.Module.CountableNormingSupremum
import Mathlib.Analysis.InnerProductSpace.Dual

/-!
# The `L²` norm as a supremum of countably many integrals

For a separable measure there are countably many functions `s` with `∫ s² ≤ 1` such that
`√(∫ f²)` is the supremum of `∫ s f` over these `s`, for every square-integrable `f`. So the square
root of a quadratic statistic is the supremum of a countable family of linear statistics.
-/

public section

open MeasureTheory Set
open scoped ENNReal

/-- **The `L²` norm as a countable supremum of linear functionals.** -/
theorem MeasureTheory.exists_countable_isLUB_integral_mul_eq_sqrt {T : Type*} [MeasurableSpace T]
    (ν : Measure T) [IsSeparable ν] :
    ∃ D : Set (Lp ℝ 2 ν), D.Countable ∧ D.Nonempty ∧ (∀ s ∈ D, ∫ t, s t ^ 2 ∂ν ≤ 1) ∧
      ∀ f : T → ℝ, MemLp f 2 ν →
        IsLUB (range fun s : D ↦ ∫ t, s.val t * f t ∂ν) √(∫ t, f t ^ 2 ∂ν) := by
  have hnorm (f : Lp ℝ 2 ν) : ‖f‖ ^ 2 = ∫ t, f t ^ 2 ∂ν := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    simp only [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
  have : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨ENNReal.ofNat_ne_top⟩
  obtain ⟨D, hDc, hDn, hD, hlub⟩ := NormedSpace.exists_countable_isLUB_apply_eq_norm (Lp ℝ 2 ν)
  refine ⟨(InnerProductSpace.toDual ℝ _).symm '' D, hDc.image _, hDn.image _, ?_, fun f hf ↦ ?_⟩
  · rintro _ ⟨φ, hφ, rfl⟩
    rw [← hnorm, LinearIsometryEquiv.norm_map]
    exact pow_le_one₀ (norm_nonneg _) (hD φ hφ)
  · have h1 : √(∫ t, f t ^ 2 ∂ν) = ‖hf.toLp f‖ := by
      rw [← Real.sqrt_sq (norm_nonneg (hf.toLp f)), hnorm]
      exact congrArg _ (integral_congr_ae (hf.coeFn_toLp.mono fun t ht ↦ by simp only [ht]))
    have h2 (φ : StrongDual ℝ (Lp ℝ 2 ν)) :
        ∫ t, (InnerProductSpace.toDual ℝ _).symm φ t * f t ∂ν = φ (hf.toLp f) := by
      rw [← InnerProductSpace.toDual_symm_apply, L2.inner_def]
      refine integral_congr_ae (hf.coeFn_toLp.mono fun t ht ↦ ?_)
      simp only [ht, RCLike.inner_apply, conj_trivial, mul_comm]
    rw [h1]
    convert hlub (hf.toLp f) using 1
    ext r
    simp [h2]
