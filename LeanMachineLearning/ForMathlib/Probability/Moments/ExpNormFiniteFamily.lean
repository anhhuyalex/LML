/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import LeanMachineLearning.ForMathlib.Analysis.Normed.UnitBallNet

/-!
# Exponential moments of the largest norm of a finite family of random vectors

Let `ξ t`, for `t` in a finite set, be random vectors in a Euclidean space of dimension `d`. If
`𝔼 exp (l ⟪y, ξ t⟫) ≤ B` for all `t` and all `y` with `‖y‖ ≤ 1`, then the exponential moment of
the largest norm, `𝔼 exp (l / 2 * maxₜ ‖ξ t‖)`, is at most `5 ^ d B` times the number of vectors.
The proof replaces the unit ball by a finite net. Nothing is assumed about the dependence between
the vectors, and the exponential moments are needed only for one number `l`.

## Main results

* `ProbabilityTheory.integral_exp_mul_sup'_norm_le`: the bound for the exponential moment.

## References

* [R. Vershynin, *High-Dimensional Probability*, 2018], Section 4.4, for the method of nets.
-/

public section

open MeasureTheory Module
open scoped RealInnerProductSpace

namespace ProbabilityTheory

variable {Ω F T : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [NormedAddCommGroup F]
  [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] {ξ : T → Ω → F} {s : Finset T} {l B : ℝ}

omit [FiniteDimensional ℝ F] in
/-- The norm of a vector is at most twice its largest inner product with the points of a net. -/
private theorem exists_mem_norm_le_two_mul_inner {A : Finset F}
    (hA : ∀ x : F, ‖x‖ ≤ 1 → ∃ a ∈ A, ‖x - a‖ ≤ 1 / 2) (v : F) :
    ∃ a ∈ A, ‖v‖ ≤ 2 * ⟪a, v⟫ := by
  rcases eq_or_ne v 0 with rfl | hv
  · obtain ⟨a, ha, -⟩ := hA 0 (by simp)
    exact ⟨a, ha, by simp⟩
  have hv0 : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 hv
  obtain ⟨a, ha, h⟩ := hA (‖v‖⁻¹ • v) (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hv0])
  refine ⟨a, ha, ?_⟩
  have h1 := (real_inner_le_norm (‖v‖⁻¹ • v - a) v).trans
    (mul_le_mul_of_nonneg_right h (norm_nonneg v))
  rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq] at h1
  rw [sq, inv_mul_cancel_left₀ hv0] at h1
  linarith

/-- **Exponential moments of the largest norm of a finite family of random vectors.** Let `ξ t` be
random vectors in a Euclidean space of dimension `d`, and let `𝔼 exp (l ⟪y, ξ t⟫) ≤ B` for all
`t ∈ s` and all `y` with `‖y‖ ≤ 1`. Then `𝔼 exp (l / 2 * maxₜ ‖ξ t‖) ≤ |s| 5 ^ d B`. -/
theorem integral_exp_mul_sup'_norm_le (hs : s.Nonempty) (hl : 0 ≤ l)
    (hξ : ∀ t ∈ s, AEStronglyMeasurable (ξ t) P)
    (hi : ∀ t ∈ s, ∀ y : F, ‖y‖ ≤ 1 → Integrable (fun ω => Real.exp (l * ⟪y, ξ t ω⟫)) P)
    (hB : ∀ t ∈ s, ∀ y : F, ‖y‖ ≤ 1 → ∫ ω, Real.exp (l * ⟪y, ξ t ω⟫) ∂P ≤ B) :
    Integrable (fun ω => Real.exp (l / 2 * s.sup' hs fun t => ‖ξ t ω‖)) P ∧
      ∫ ω, Real.exp (l / 2 * s.sup' hs fun t => ‖ξ t ω‖) ∂P ≤ s.card * 5 ^ finrank ℝ F * B := by
  obtain ⟨A, hA1, hAc, hAn⟩ := exists_finset_unitBall_net F
  have hle (ω : Ω) : Real.exp (l / 2 * s.sup' hs fun t => ‖ξ t ω‖) ≤
      ∑ p ∈ s ×ˢ A, Real.exp (l * ⟪p.2, ξ p.1 ω⟫) := by
    obtain ⟨t, ht, he⟩ := Finset.exists_mem_eq_sup' hs fun t => ‖ξ t ω‖
    obtain ⟨a, ha, h⟩ := exists_mem_norm_le_two_mul_inner hAn (ξ t ω)
    rw [he]
    refine (Real.exp_le_exp.2 ?_).trans (Finset.single_le_sum
      (f := fun p : T × F => Real.exp (l * ⟪p.2, ξ p.1 ω⟫)) (fun _ _ => (Real.exp_pos _).le)
      (Finset.mk_mem_product ht ha))
    nlinarith [mul_le_mul_of_nonneg_left h hl]
  have hsum : Integrable (fun ω => ∑ p ∈ s ×ˢ A, Real.exp (l * ⟪p.2, ξ p.1 ω⟫)) P :=
    integrable_finsetSum _ fun p hp =>
      hi _ (Finset.mem_product.1 hp).1 _ (hA1 _ (Finset.mem_product.1 hp).2)
  have hm : AEStronglyMeasurable (fun ω => Real.exp (l / 2 * s.sup' hs fun t => ‖ξ t ω‖)) P := by
    have hsup : AEStronglyMeasurable (s.sup' hs fun t ω => ‖ξ t ω‖) P :=
      Finset.sup'_induction hs _ (p := fun f => AEStronglyMeasurable f P)
        (fun _ hf _ hg => hf.sup hg) fun t ht => (hξ t ht).norm
    simp only [← Finset.sup'_apply hs fun t ω => ‖ξ t ω‖]
    exact Real.continuous_exp.comp_aestronglyMeasurable (hsup.const_mul _)
  have hint := hsum.mono' hm (.of_forall fun ω => by
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact hle ω)
  refine ⟨hint, (integral_mono hint hsum hle).trans ?_⟩
  rw [integral_finsetSum _ fun p hp =>
    hi _ (Finset.mem_product.1 hp).1 _ (hA1 _ (Finset.mem_product.1 hp).2)]
  have hB0 : 0 ≤ B := by
    obtain ⟨t, ht⟩ := hs
    exact (integral_nonneg fun _ => (Real.exp_pos _).le).trans (hB t ht 0 (by simp))
  refine (Finset.sum_le_card_nsmul _ _ B fun p hp =>
    hB _ (Finset.mem_product.1 hp).1 _ (hA1 _ (Finset.mem_product.1 hp).2)).trans ?_
  rw [Finset.card_product, nsmul_eq_mul, Nat.cast_mul]
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ s.card.cast_nonneg) hB0
  exact_mod_cast hAc

end ProbabilityTheory
