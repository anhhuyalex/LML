/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.CoordinateAverageBound
public import LeanMachineLearning.SpinGlasses.Talagrand.Assignment.CavityRatioMonotonicity
public import LeanMachineLearning.SpinGlasses.Talagrand.Assignment.MatrixExchangeability

/-!
# Decoupling without weight-law assumptions (Talagrand, Section 7.4)

The weights `g k l` of the assignment problem are i.i.d. with a law `ρ` on `ℝ`; the expectation
is over `Measure.pi fun _ : ι => Measure.pi fun _ : κ => ρ`. Talagrand's uniform costs are the
case `ρ = (uniform [0, 1]).map (fun x => exp (-βN x))`, but three of the bounds of Section 7.4
need nothing about `ρ` except that the weights are nonnegative (or positive): the negative
correlation of embedding sums (`CavityRatioMonotonicity.lean`) and the exchangeability of the
cost matrix give them directly, for every `β` and every system `(S, T)`.

* `integral_sq_cavityR_le` (Talagrand (7.38)): `E R(j)² ≤ 1 / (16 (card T - 1))`.
* `integral_sq_sub_cavityU_erase_le` (Talagrand (7.46)):
  `E (u_{S,T}(j) - u_{S,T-j₀}(j))² ≤ 1 / (card T - 1)`.
* `integral_sq_sub_cavityU_erase_row_le` (Talagrand (7.47)):
  `E (u_{S,T}(j) - u_{S-i,T}(j))² ≤ 1 / card T`.

The book proves (7.38) through the recursion of Theorem 7.4.1 with a bound `K(α)/N` under
`β ≤ β(α)`; (7.46) and (7.47) are then deduced from (7.37) and (7.40). The bounds here are
sharper (no dependence on `β` or on the weight law) and their proofs are a few lines.

## References

* [M. Talagrand, *Mean Field Models for Spin Glasses*, Vol. I, 2011], Section 7.4.
-/

@[expose] public section

open Finset MeasureTheory
open scoped EmbeddingSum SpinGlasses.Assignment

namespace SpinGlasses

variable {ι κ : Type*}

/-- The embedding sum is a measurable function of the weight matrix. -/
@[fun_prop]
theorem measurable_embeddingSum (S : Finset ι) (T : Finset κ) :
    Measurable fun g : ι → κ → ℝ => Z[g](S, T) := by
  fun_prop

variable [Fintype ι] [Fintype κ] [DecidableEq κ] {ρ : Measure ℝ} [IsProbabilityMeasure ρ]
  {S : Finset ι} {T : Finset κ}

/-- **Talagrand (7.38), for every weight law.** If the weights are nonnegative, then for
`j ≠ j₀` in `T`, `E R(j)² ≤ 1 / (16 (card T - 1))`. -/
theorem integral_sq_cavityR_le (h0 : ∀ᵐ t ∂ρ, 0 ≤ t) {j₀ j : κ} (hj₀ : j₀ ∈ T)
    (hj : j ∈ T.erase j₀) :
    ∫ g, R[g](S, T, j₀, j) ^ 2 ∂(Measure.pi fun _ : ι => Measure.pi fun _ : κ => ρ) ≤
      1 / (16 * (#T - 1)) := by
  have hae := ae_forall_forall_pi_pi (ι := ι) (κ := κ) h0
  have hint : ∀ j' ∈ T.erase j₀, Integrable (fun g : ι → κ → ℝ => R[g](S, T, j₀, j') ^ 2)
      (Measure.pi fun _ : ι => Measure.pi fun _ : κ => ρ) := fun j' _ =>
    Integrable.of_bound (Measurable.aestronglyMeasurable (by fun_prop)) 1 (hae.mono fun g hg => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact (sq_le_one_iff_abs_le_one _).2 (abs_cavityR_le_one fun x _ y _ => hg x y))
  have h := integral_le_div_card_of_sum_le hint hj (fun j' hj' =>
    integral_cavityR_eq ρ id hj' hj fun x : ℝ => x ^ 2)
    (hae.mono fun g hg => sum_sq_cavityR_le (fun x _ y _ => hg x y) hj₀)
  have hT : ((#(T.erase j₀) : ℕ) : ℝ) = #T - 1 := by
    rw [card_erase_of_mem hj₀, Nat.cast_sub (card_pos.2 ⟨j₀, hj₀⟩), Nat.cast_one]
  rw [hT] at h
  rwa [div_div] at h

/-- **Talagrand (7.46), for every law of positive weights.** For `j ≠ j₀` in `T`, the column
ratio of `j` changes by `E (u_{S,T}(j) - u_{S,T-j₀}(j))² ≤ 1 / (card T - 1)` when the column `j₀`
is removed. -/
theorem integral_sq_sub_cavityU_erase_le (hpos : ∀ᵐ t ∂ρ, 0 < t) {j₀ j : κ} (hj₀ : j₀ ∈ T)
    (hj : j ∈ T.erase j₀) :
    ∫ g, (Z[g](S, T.erase j) / Z[g](S, T) - Z[g](S, (T.erase j₀).erase j) / Z[g](S, T.erase j₀))
        ^ 2 ∂(Measure.pi fun _ : ι => Measure.pi fun _ : κ => ρ) ≤ 1 / (#T - 1) := by
  have hae := ae_forall_forall_pi_pi (ι := ι) (κ := κ) hpos
  have hint : ∀ j' ∈ T.erase j₀, Integrable (fun g : ι → κ → ℝ =>
      (Z[g](S, T.erase j') / Z[g](S, T) - Z[g](S, (T.erase j₀).erase j') / Z[g](S, T.erase j₀))
        ^ 2) (Measure.pi fun _ : ι => Measure.pi fun _ : κ => ρ) := fun j' _ =>
    Integrable.of_bound (Measurable.aestronglyMeasurable (by fun_prop)) 1 (hae.mono fun g hg => by
      have ha : ∀ x ∈ S, ∀ y ∈ T, 0 ≤ g x y := fun x _ y _ => (hg x y).le
      have h1 := embeddingSum_erase_div_nonneg (j := j') ha
      have h2 := embeddingSum_erase_div_le_one (j := j') ha
      have h3 := embeddingSum_erase_div_nonneg (S := S) (T := T.erase j₀) (j := j') fun x hx y hy =>
        ha x hx y (mem_of_mem_erase hy)
      have h4 := embeddingSum_erase_div_le_one (S := S) (T := T.erase j₀) (j := j') fun x hx y hy =>
        ha x hx y (mem_of_mem_erase hy)
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      nlinarith)
  have hsum : ∀ᵐ g ∂(Measure.pi fun _ : ι => Measure.pi fun _ : κ => ρ),
      ∑ j' ∈ T.erase j₀, (Z[g](S, T.erase j') / Z[g](S, T) -
        Z[g](S, (T.erase j₀).erase j') / Z[g](S, T.erase j₀)) ^ 2 ≤ 1 := by
    filter_upwards [hae] with g hg
    have ha : ∀ x ∈ S, ∀ y ∈ T, 0 ≤ g x y := fun x _ y _ => (hg x y).le
    by_cases hZ' : Z[g](S, T.erase j₀) = 0
    · -- Too few columns: every ratio vanishes.
      have hcard : #(T.erase j₀) < #S := by
        by_contra h
        exact (Finset.embeddingSum_pos (fun x _ y _ => hg x y) (not_lt.1 h)).ne' hZ'
      refine le_of_eq_of_le (sum_eq_zero fun j' hj' => ?_) zero_le_one
      rw [Finset.embeddingSum_eq_zero_of_card_lt g (S := S) (T := T.erase j')
        (by rwa [card_erase_of_mem (mem_of_mem_erase hj'), ← card_erase_of_mem hj₀]), hZ']
      simp
    · exact sum_sq_sub_embeddingSum_erase_erase_div_le ha hj₀ hZ'
  have h := integral_le_div_card_of_sum_le hint hj (fun j' hj' =>
    integral_cavityU_sub_erase_eq ρ id hj' hj fun x : ℝ => x ^ 2) hsum
  have hT : ((#(T.erase j₀) : ℕ) : ℝ) = #T - 1 := by
    rw [card_erase_of_mem hj₀, Nat.cast_sub (card_pos.2 ⟨j₀, hj₀⟩), Nat.cast_one]
  rwa [hT] at h

/-- **Talagrand (7.47), for every law of positive weights.** For a row `i ∈ S` and a column
`j ∈ T`, the column ratio of `j` changes by `E (u_{S,T}(j) - u_{S-i,T}(j))² ≤ 1 / card T` when
the row `i` is removed. -/
theorem integral_sq_sub_cavityU_erase_row_le [DecidableEq ι] (hpos : ∀ᵐ t ∂ρ, 0 < t) {i : ι}
    (hi : i ∈ S) {j : κ} (hj : j ∈ T) :
    ∫ g, (Z[g](S, T.erase j) / Z[g](S, T) - Z[g](S.erase i, T.erase j) / Z[g](S.erase i, T))
        ^ 2 ∂(Measure.pi fun _ : ι => Measure.pi fun _ : κ => ρ) ≤ 1 / #T := by
  have hae := ae_forall_forall_pi_pi (ι := ι) (κ := κ) hpos
  have hint : ∀ j' ∈ T, Integrable (fun g : ι → κ → ℝ =>
      (Z[g](S.erase i, T.erase j') / Z[g](S.erase i, T) - Z[g](S, T.erase j') / Z[g](S, T)) ^ 2)
      (Measure.pi fun _ : ι => Measure.pi fun _ : κ => ρ) := fun j' _ =>
    Integrable.of_bound (Measurable.aestronglyMeasurable (by fun_prop)) 1 (hae.mono fun g hg => by
      have ha : ∀ x ∈ S, ∀ y ∈ T, 0 ≤ g x y := fun x _ y _ => (hg x y).le
      have h1 := embeddingSum_erase_div_nonneg (j := j') ha
      have h2 := embeddingSum_erase_div_le_one (j := j') ha
      have h3 := embeddingSum_erase_div_nonneg (S := S.erase i) (T := T) (j := j')
        fun x hx y hy => ha x (mem_of_mem_erase hx) y hy
      have h4 := embeddingSum_erase_div_le_one (S := S.erase i) (T := T) (j := j')
        fun x hx y hy => ha x (mem_of_mem_erase hx) y hy
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      nlinarith)
  have hsum : ∀ᵐ g ∂(Measure.pi fun _ : ι => Measure.pi fun _ : κ => ρ),
      ∑ j' ∈ T, (Z[g](S.erase i, T.erase j') / Z[g](S.erase i, T) -
        Z[g](S, T.erase j') / Z[g](S, T)) ^ 2 ≤ 1 := by
    filter_upwards [hae] with g hg
    have ha : ∀ x ∈ S, ∀ y ∈ T, 0 ≤ g x y := fun x _ y _ => (hg x y).le
    by_cases hZ : Z[g](S, T) = 0
    · -- More rows than columns: every ratio vanishes.
      have hcard : #T < #S := by
        by_contra h
        exact (Finset.embeddingSum_pos (fun x _ y _ => hg x y) (not_lt.1 h)).ne' hZ
      refine le_of_eq_of_le (sum_eq_zero fun j' hj' => ?_) zero_le_one
      rw [Finset.embeddingSum_eq_zero_of_card_lt g (S := S.erase i) (T := T.erase j')
        (by have := card_pos.2 ⟨j', hj'⟩; rw [card_erase_of_mem hi, card_erase_of_mem hj']; omega),
        hZ]
      simp
    · exact sum_sq_sub_embeddingSum_erase_row_div_le ha hi hZ
  have h := integral_le_div_card_of_sum_le hint hj (fun j' hj' =>
    integral_cavityU_sub_erase_row_eq ρ id hj' hj fun x : ℝ => x ^ 2) hsum
  refine le_of_eq_of_le (integral_congr_ae (ae_of_all _ fun g => ?_)) h
  ring

end SpinGlasses
