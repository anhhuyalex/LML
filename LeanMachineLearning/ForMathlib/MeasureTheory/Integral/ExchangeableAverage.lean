/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Dynamics.Ergodic.MeasurePreserving
import LeanMachineLearning.ForMathlib.Data.Finset.MapSwap

/-!
# The mean square of an average of exchangeable variables

Let `(X j)` be a finite family of random variables and `B` a random variable such that every
permutation of the indices is realized by a measure-preserving map that fixes `B`. Expanding the
square, the mean square of `(average of X) - B` is a combination of one diagonal term
`E (X j₁ - B)²` and one off-diagonal term `E (X j₁ - B)(X j₂ - B)`.

## Main statements

* `MeasureTheory.integral_sq_average_sub_eq`: the identity when the diagonal terms are equal and
  the off-diagonal terms are equal.
* `MeasureTheory.integral_sq_average_sub_eq_of_exchangeable`: the identity from the invariance under
  permutations.
-/

@[expose] public section

open Finset MeasureTheory

namespace MeasureTheory

variable {Ω α : Type*} [MeasurableSpace Ω] {P : Measure Ω} {T : Finset α} {j₁ j₂ : α}
  {X : α → Ω → ℝ} {B : Ω → ℝ}

/-- **Mean square of an average, with equal diagonal and off-diagonal terms.** If all `E (X j - B)²`
are equal and all `E (X j - B)(X j' - B)` with `j ≠ j'` are equal, then
`E (|T|⁻¹ ∑_{j ∈ T} X j - B)² = |T|⁻¹ E (X j₁ - B)² + (1 - |T|⁻¹) E (X j₁ - B)(X j₂ - B)`. -/
theorem integral_sq_average_sub_eq (hj₁ : j₁ ∈ T)
    (hint : ∀ j ∈ T, ∀ j' ∈ T, Integrable (fun ω => (X j ω - B ω) * (X j' ω - B ω)) P)
    (hdiag : ∀ j ∈ T, ∫ ω, (X j ω - B ω) ^ 2 ∂P = ∫ ω, (X j₁ ω - B ω) ^ 2 ∂P)
    (hoff : ∀ j ∈ T, ∀ j' ∈ T, j ≠ j' →
      ∫ ω, (X j ω - B ω) * (X j' ω - B ω) ∂P =
        ∫ ω, (X j₁ ω - B ω) * (X j₂ ω - B ω) ∂P) :
    ∫ ω, ((#T : ℝ)⁻¹ * ∑ j ∈ T, X j ω - B ω) ^ 2 ∂P =
      (#T : ℝ)⁻¹ * ∫ ω, (X j₁ ω - B ω) ^ 2 ∂P +
        ((#T : ℝ) - 1) / (#T : ℝ) * ∫ ω, (X j₁ ω - B ω) * (X j₂ ω - B ω) ∂P := by
  classical
  have hTpos : (0 : ℝ) < #T := Nat.cast_pos.2 (card_pos.2 ⟨j₁, hj₁⟩)
  have hrewrite : ∀ ω, ((#T : ℝ)⁻¹ * ∑ j ∈ T, X j ω - B ω) ^ 2 =
      (#T : ℝ)⁻¹ ^ 2 * ∑ j ∈ T, ∑ j' ∈ T, (X j ω - B ω) * (X j' ω - B ω) := fun ω => by
    have havg : (#T : ℝ)⁻¹ * ∑ j ∈ T, X j ω - B ω = (#T : ℝ)⁻¹ * ∑ j ∈ T, (X j ω - B ω) := by
      rw [sum_sub_distrib, sum_const, nsmul_eq_mul, mul_sub, ← mul_assoc,
        inv_mul_cancel₀ hTpos.ne', one_mul]
    rw [havg, mul_pow, sq (∑ j ∈ T, (X j ω - B ω)), sum_mul_sum]
  simp_rw [hrewrite]
  rw [integral_const_mul, integral_finsetSum T fun j hj =>
    integrable_finsetSum T fun j' hj' => hint j hj j' hj']
  have hinner : ∀ j ∈ T, ∫ ω, ∑ j' ∈ T, (X j ω - B ω) * (X j' ω - B ω) ∂P =
      ∫ ω, (X j₁ ω - B ω) ^ 2 ∂P +
        ((#T : ℝ) - 1) * ∫ ω, (X j₁ ω - B ω) * (X j₂ ω - B ω) ∂P := fun j hj => by
    rw [integral_finsetSum T fun j' hj' => hint j hj j' hj', ← add_sum_erase _ _ hj]
    have hd : ∫ ω, (X j ω - B ω) * (X j ω - B ω) ∂P = ∫ ω, (X j₁ ω - B ω) ^ 2 ∂P := by
      simp_rw [← sq]; exact hdiag j hj
    have ho : ∑ j' ∈ T.erase j, ∫ ω, (X j ω - B ω) * (X j' ω - B ω) ∂P =
        ((#T : ℝ) - 1) * ∫ ω, (X j₁ ω - B ω) * (X j₂ ω - B ω) ∂P := by
      rw [sum_congr rfl fun j' hj' =>
        hoff j hj j' (mem_of_mem_erase hj') (ne_of_mem_erase hj').symm,
        sum_const, nsmul_eq_mul, card_erase_of_mem hj,
        Nat.cast_sub (card_pos.2 ⟨j, hj⟩), Nat.cast_one]
    rw [hd, ho]
  rw [sum_congr rfl hinner, sum_const, nsmul_eq_mul]
  field_simp

/-- **Mean square of an average of exchangeable variables.** Suppose that every permutation `σ` of
the indices that maps `T` to itself is realized by a measure-preserving map `Φ` with
`X j ∘ Φ = X (σ j)` for `j ∈ T` and `B ∘ Φ = B`. Then for two distinct indices `j₁, j₂ ∈ T`
`E (|T|⁻¹ ∑_{j ∈ T} X j - B)² = |T|⁻¹ E (X j₁ - B)² + (1 - |T|⁻¹) E (X j₁ - B)(X j₂ - B)`. -/
theorem integral_sq_average_sub_eq_of_exchangeable (hj₁ : j₁ ∈ T) (hj₂ : j₂ ∈ T) (hne : j₁ ≠ j₂)
    (hint : ∀ j ∈ T, ∀ j' ∈ T, Integrable (fun ω => (X j ω - B ω) * (X j' ω - B ω)) P)
    (hsymm : ∀ σ : Equiv.Perm α, T.map σ.toEmbedding = T → ∃ Φ : Ω → Ω, MeasurePreserving Φ P P ∧
      ∀ ω, B (Φ ω) = B ω ∧ ∀ j ∈ T, X j (Φ ω) = X (σ j) ω) :
    ∫ ω, ((#T : ℝ)⁻¹ * ∑ j ∈ T, X j ω - B ω) ^ 2 ∂P =
      (#T : ℝ)⁻¹ * ∫ ω, (X j₁ ω - B ω) ^ 2 ∂P +
        ((#T : ℝ) - 1) / (#T : ℝ) * ∫ ω, (X j₁ ω - B ω) * (X j₂ ω - B ω) ∂P := by
  classical
  -- a permutation of the indices does not change the mean of a product
  have hperm : ∀ σ : Equiv.Perm α, T.map σ.toEmbedding = T → ∀ j ∈ T, ∀ j' ∈ T,
      ∫ ω, (X j ω - B ω) * (X j' ω - B ω) ∂P =
        ∫ ω, (X (σ j) ω - B ω) * (X (σ j') ω - B ω) ∂P := fun σ hσ j hj j' hj' => by
    obtain ⟨Φ, hΦ, h⟩ := hsymm σ hσ
    have hmap := integral_map (μ := P) hΦ.measurable.aemeasurable
      (f := fun ω => (X j ω - B ω) * (X j' ω - B ω))
      (by rw [hΦ.map_eq]; exact (hint j hj j' hj').aestronglyMeasurable)
    rw [hΦ.map_eq] at hmap
    rw [hmap]
    simp only [(h _).1, (h _).2 j hj, (h _).2 j' hj']
  refine integral_sq_average_sub_eq hj₁ hint (fun j hj => ?_) fun j hj j' hj' hjj' => ?_
  · have h := hperm (Equiv.swap j j₁) (map_swap_of_mem hj hj₁) j hj j hj
    simpa only [Equiv.swap_apply_left, ← sq] using h
  · -- first move `j` to `j₁`, then the image of `j'` to `j₂`
    have hσ := map_swap_of_mem hj hj₁
    rw [hperm _ hσ j hj j' hj', Equiv.swap_apply_left]
    set l := Equiv.swap j j₁ j' with hl
    have hlT : l ∈ T := by rw [← hσ]; exact mem_map.2 ⟨j', hj', rfl⟩
    have hl₁ : l ≠ j₁ := fun h => hjj' ((Equiv.swap j j₁).injective
      ((Equiv.swap_apply_left j j₁).trans h.symm))
    rw [hperm _ (map_swap_of_mem hlT hj₂) j₁ hj₁ l hlT, Equiv.swap_apply_left,
      Equiv.swap_apply_of_ne_of_ne hl₁.symm hne]

end MeasureTheory
