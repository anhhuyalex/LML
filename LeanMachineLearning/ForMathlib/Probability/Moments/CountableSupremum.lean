/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Probability.Moments.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Suprema of sequences of functions as limits of finite maxima

An inequality for the maximum of finitely many random variables passes to the supremum of a
countable family if the mean and the exponential moments converge. For this it is enough that the
functions have a common integrable upper bound and that one of them is integrable.

## Main results

* `tendsto_iSup_fin_succ`: the finite maxima of a sequence converge to its supremum.
* `MeasureTheory.tendsto_integral_iSup_fin_succ`: convergence of the means.
* `ProbabilityTheory.tendsto_mgf_iSup_fin_succ_sub_integral`: convergence of the exponential
  moments of the centered maxima.
-/

public section

open MeasureTheory Set Filter Topology Real

/-- The largest of the first `k + 1` terms of a sequence that is bounded above converges to the
supremum of the sequence. -/
theorem tendsto_iSup_fin_succ {u : ℕ → ℝ} (h : BddAbove (range u)) :
    Tendsto (fun k ↦ ⨆ j : Fin (k + 1), u j) atTop (𝓝 (⨆ n, u n)) := by
  have hfin (k : ℕ) : BddAbove (range fun j : Fin (k + 1) ↦ u j) := finite_range _ |>.bddAbove
  have hmono : Monotone fun k ↦ ⨆ j : Fin (k + 1), u j := fun k l hkl ↦
    ciSup_le fun j ↦ le_ciSup (hfin l) ⟨j, j.isLt.trans_le (Nat.succ_le_succ hkl)⟩
  have hle (k : ℕ) : ⨆ j : Fin (k + 1), u j ≤ ⨆ n, u n := ciSup_le fun j ↦ le_ciSup h _
  have heq : ⨆ k, ⨆ j : Fin (k + 1), u j = ⨆ n, u n :=
    le_antisymm (ciSup_le hle) (ciSup_le fun n ↦ (le_ciSup (hfin n) (Fin.last n)).trans
      (le_ciSup (f := fun k ↦ ⨆ j : Fin (k + 1), u j) ⟨_, forall_mem_range.2 hle⟩ n))
  exact heq ▸ tendsto_atTop_ciSup hmono ⟨_, forall_mem_range.2 hle⟩

namespace MeasureTheory

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {F : ℕ → Ω → ℝ} {B : Ω → ℝ}

/-- The mean of the largest of the first `k + 1` functions converges to the mean of the supremum,
if the functions have an integrable upper bound and the first one is integrable. -/
theorem tendsto_integral_iSup_fin_succ (hF : ∀ n, AEMeasurable (F n) μ) (h0 : Integrable (F 0) μ)
    (hB : Integrable B μ) (hle : ∀ᵐ ω ∂μ, ∀ n, F n ω ≤ B ω) :
    Tendsto (fun k ↦ ∫ ω, ⨆ j : Fin (k + 1), F j ω ∂μ) atTop (𝓝 (∫ ω, ⨆ n, F n ω ∂μ)) := by
  refine tendsto_integral_of_dominated_convergence (fun ω ↦ |F 0 ω| + |B ω|)
    (fun k ↦ (AEMeasurable.iSup fun j ↦ hF _).aestronglyMeasurable) (h0.abs.add hB.abs)
    (fun k ↦ ?_) ?_
  · filter_upwards [hle] with ω hω
    have h1 : F 0 ω ≤ ⨆ j : Fin (k + 1), F j ω :=
      le_ciSup (f := fun j : Fin (k + 1) ↦ F j ω) (finite_range _).bddAbove 0
    have h2 : ⨆ j : Fin (k + 1), F j ω ≤ B ω := ciSup_le fun j ↦ hω j
    refine abs_le.2 ⟨?_, ?_⟩
    · linarith only [h1, neg_abs_le (F 0 ω), abs_nonneg (B ω)]
    · linarith only [h2, le_abs_self (B ω), abs_nonneg (F 0 ω)]
  · filter_upwards [hle] with ω hω
    exact tendsto_iSup_fin_succ ⟨B ω, forall_mem_range.2 hω⟩

end MeasureTheory

namespace ProbabilityTheory

section Limit

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ] {F : ℕ → Ω → ℝ}
  {C : ℝ}

/-- The exponential moments of the centered maxima of the first `k + 1` functions converge to
those of the centered supremum, for functions with a common upper bound. For a negative parameter,
the first function has to have an exponential moment. -/
theorem tendsto_mgf_iSup_fin_succ_sub_integral (hF : ∀ n, AEMeasurable (F n) μ)
    (h0 : Integrable (F 0) μ) (hle : ∀ᵐ ω ∂μ, ∀ n, F n ω ≤ C) {t : ℝ}
    (ht : t < 0 → Integrable (fun ω ↦ exp (t * F 0 ω)) μ) :
    Tendsto (fun k ↦ mgf (fun ω ↦ (⨆ j : Fin (k + 1), F j ω) -
        ∫ ω, ⨆ j : Fin (k + 1), F j ω ∂μ) μ t) atTop
      (𝓝 (mgf (fun ω ↦ (⨆ n, F n ω) - ∫ ω, ⨆ n, F n ω ∂μ) μ t)) := by
  have h1 := tendsto_integral_iSup_fin_succ hF h0 (integrable_const C) hle
  have h2 : Tendsto (fun k ↦ mgf (fun ω ↦ ⨆ j : Fin (k + 1), F j ω) μ t) atTop
      (𝓝 (mgf (fun ω ↦ ⨆ n, F n ω) μ t)) := by
    have hm (k : ℕ) : AEStronglyMeasurable (fun ω ↦ exp (t * ⨆ j : Fin (k + 1), F j ω)) μ :=
      ((AEMeasurable.iSup fun j : Fin (k + 1) ↦ hF j).const_mul t).exp.aestronglyMeasurable
    obtain ⟨b, hb, hbd⟩ : ∃ b : Ω → ℝ, Integrable b μ ∧ ∀ k : ℕ, ∀ᵐ ω ∂μ,
        ‖exp (t * ⨆ j : Fin (k + 1), F j ω)‖ ≤ b ω := by
      rcases le_or_gt 0 t with h | h
      · refine ⟨fun _ ↦ exp (t * C), integrable_const _, fun k ↦ hle.mono fun ω hω ↦ ?_⟩
        rw [norm_of_nonneg (exp_pos _).le]
        exact exp_le_exp.2 (mul_le_mul_of_nonneg_left (ciSup_le fun j ↦ hω j) h)
      · refine ⟨_, ht h, fun k ↦ .of_forall fun ω ↦ ?_⟩
        rw [norm_of_nonneg (exp_pos _).le]
        exact exp_le_exp.2 (mul_le_mul_of_nonpos_left
          (le_ciSup (f := fun j : Fin (k + 1) ↦ F j ω) (finite_range _).bddAbove 0) h.le)
    refine tendsto_integral_of_dominated_convergence b hm hb hbd ?_
    · filter_upwards [hle] with ω hω
      exact ((tendsto_iSup_fin_succ ⟨C, forall_mem_range.2 hω⟩).const_mul t).rexp
  simp only [sub_eq_add_neg, mgf_add_const]
  exact h2.mul (h1.neg.const_mul t).rexp

end Limit

end ProbabilityTheory
