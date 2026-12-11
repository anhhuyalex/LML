/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Iterated integrals of a finite combination of bounded functions

If a finite linear combination of bounded functions `F k n τ` (measurable in `τ`, `n` in a
countable discrete space) is bounded by `C` pointwise, the same combination of the iterated
integrals `∫ n, ∫ τ, F k n τ` is bounded by `C` (probability measures). This lets a pointwise
inequality in the configuration `(n, τ)` be integrated term by term, with no integrability
bookkeeping.
-/

@[expose] public section

open MeasureTheory Finset

namespace MeasureTheory

variable {κ Ωn Ωτ : Type*} [Fintype κ] [MeasurableSpace Ωn] [MeasurableSpace Ωτ]

/-- **Integrating a pointwise bound on a finite combination of bounded functions twice.** -/
theorem sum_mul_integral_integral_le [Countable Ωn] [MeasurableSingletonClass Ωn]
    (μn : Measure Ωn) [IsProbabilityMeasure μn] (μτ : Measure Ωτ) [IsProbabilityMeasure μτ]
    (F : κ → Ωn → Ωτ → ℝ) (c : κ → ℝ) {K C : ℝ} (hm : ∀ k n, Measurable (F k n))
    (hb : ∀ k n τ, |F k n τ| ≤ K) (hle : ∀ n τ, ∑ k, c k * F k n τ ≤ C) :
    ∑ k, c k * ∫ n, ∫ τ, F k n τ ∂μτ ∂μn ≤ C := by
  have hi1 : ∀ k n, Integrable (F k n) μτ := fun k n =>
    Integrable.mono' (integrable_const K) (hm k n).aestronglyMeasurable (ae_of_all _ fun τ => by
      rw [Real.norm_eq_abs]; exact hb k n τ)
  have hb2 : ∀ k n, |∫ τ, F k n τ ∂μτ| ≤ K := fun k n => by
    have := norm_integral_le_of_norm_le_const (μ := μτ) (C := K) (f := F k n)
      (ae_of_all _ fun τ => by rw [Real.norm_eq_abs]; exact hb k n τ)
    simpa [Real.norm_eq_abs] using this
  have hi2 : ∀ k, Integrable (fun n => ∫ τ, F k n τ ∂μτ) μn := fun k =>
    Integrable.mono' (integrable_const K) Measurable.of_discrete.aestronglyMeasurable
      (ae_of_all _ fun n => by
      rw [Real.norm_eq_abs]; exact hb2 k n)
  have e : ∀ n, ∑ k, c k * ∫ τ, F k n τ ∂μτ = ∫ τ, ∑ k, c k * F k n τ ∂μτ := fun n => by
    rw [integral_finsetSum _ fun k _ => (hi1 k n).const_mul _]
    exact sum_congr rfl fun k _ => (integral_const_mul _ _).symm
  have hs : Integrable (fun n => ∑ k, c k * ∫ τ, F k n τ ∂μτ) μn :=
    integrable_finsetSum _ fun k _ => (hi2 k).const_mul _
  calc ∑ k, c k * ∫ n, ∫ τ, F k n τ ∂μτ ∂μn
      = ∫ n, ∑ k, c k * ∫ τ, F k n τ ∂μτ ∂μn := by
        rw [integral_finsetSum _ fun k _ => (hi2 k).const_mul _]
        exact sum_congr rfl fun k _ => (integral_const_mul _ _).symm
    _ ≤ ∫ _n, C ∂μn := integral_mono hs (integrable_const C) fun n => by
        rw [e n]
        calc ∫ τ, ∑ k, c k * F k n τ ∂μτ ≤ ∫ _τ, C ∂μτ :=
              integral_mono (integrable_finsetSum _ fun k _ => (hi1 k n).const_mul _)
                (integrable_const C) (hle n)
          _ = C := by simp
    _ = C := by simp

end MeasureTheory
