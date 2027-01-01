/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.Topology.Algebra.Support
public import Mathlib.Topology.MetricSpace.Lipschitz
import LeanMachineLearning.ForMathlib.Topology.MetricSpace.LipschitzCutoff
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.Rademacher
import TauCeti.Analysis.Calculus.Rademacher

/-!
# Approximation of locally Lipschitz functions by Lipschitz functions

A locally Lipschitz function `f` on a finite-dimensional space is the limit of Lipschitz functions
`g n` with compact support, such that `g n` agrees with `f` near every point for all large `n`. We
have `|g n| ≤ |f|` and, almost everywhere, `‖(g n)'‖ ≤ ‖f'‖ + |f|`. These bounds allow dominated
convergence, so an integral inequality between `f` and its derivative passes from Lipschitz
functions to locally Lipschitz functions.

## Main results

* `LocallyLipschitz.exists_seq_lipschitzWith_eventuallyEq`: the approximation.
-/

public section

open Filter MeasureTheory Set
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {f : E → ℝ}

/-- **Lipschitz approximation by cutoff functions.** For a locally Lipschitz function `f` there are
Lipschitz functions `g n` with compact support such that `g n x` is a multiple of `f x` with a
factor in `[0, 1]`, near every point `g n` agrees with `f` for all large `n`, and
`‖(g n)'‖ ≤ ‖f'‖ + |f|` almost everywhere, for all `n`. -/
theorem LocallyLipschitz.exists_seq_lipschitzWith_eventuallyEq (hf : LocallyLipschitz f)
    (μ : Measure E) [μ.IsAddHaarMeasure] :
    ∃ g : ℕ → E → ℝ, (∀ n, ∃ K, LipschitzWith K (g n)) ∧ (∀ n, HasCompactSupport (g n)) ∧
      (∀ n x, ∃ c ∈ Icc (0 : ℝ) 1, g n x = c * f x) ∧ (∀ x, ∀ᶠ n in atTop, g n =ᶠ[𝓝 x] f) ∧
      ∀ᵐ x ∂μ, ∀ n, ‖fderiv ℝ (g n) x‖ ≤ ‖fderiv ℝ f x‖ + |f x| := by
  have : ProperSpace E := FiniteDimensional.proper_real E
  obtain ⟨φ, hφ, hφc, hφ1, hφe⟩ := exists_seq_lipschitzWith_hasCompactSupport_eventuallyEq_one E
  refine ⟨fun n x ↦ φ n x * f x,
    fun n ↦ hf.exists_lipschitzWith_smul (hφ n).locallyLipschitz (hφc n),
    fun n ↦ (hφc n).mul_right, fun n x ↦ ⟨φ n x, hφ1 n x, rfl⟩,
    fun x ↦ (hφe x).mono fun n h ↦ h.mono fun y hy ↦ by simp [hy], ?_⟩
  have hD := (hf.locallyLipschitzOn (s := univ)).ae_differentiableAt_of_mem (μ := μ) isOpen_univ
  filter_upwards [hD, ae_all_iff.2 fun n ↦ (hφ n).ae_differentiableAt (μ := μ)] with x hx h n
  rw [fderiv_fun_mul (h n) (hx (mem_univ x))]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_smul, Real.norm_of_nonneg (hφ1 n x).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (hφ1 n x).2
  · rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg _) 
      (by simpa using norm_fderiv_le_of_lipschitz ℝ (hφ n))
