/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Data.Finset.Lattice.Fold
public import TauCeti.Probability.Moments.SubGamma
import Mathlib.Probability.Independence.Integration
import TauCeti.MeasureTheory.Function.L1Space.Integrable

/-!
# The maximum of the absolute values of sub-gamma variables

Let `Y j`, `j ∈ s`, be variables such that `Y j` and `-Y j` are sub-gamma with the variance factor
`v` and the scale `c`. Then `𝔼 max_j |Y j| ≤ √(2 v log (2 |s|)) + c log (2 |s|)`. No independence is
assumed. The one-sided bound is `TauCeti.HasSubgammaMGF.integral_sup'_le`. The case `c = 0` is the
bound for sub-Gaussian variables, `TauCeti.integral_sup'_abs_le_of_hasSubgaussianMGF`.

## Main results

* `TauCeti.HasSubgammaMGF.integrable`: a variable that is sub-gamma on both sides is integrable.
* `TauCeti.HasSubgammaMGF.integral_sup'_abs_le`: the maximal inequality.
* `TauCeti.integral_sup'_abs_sum_le_of_abs_le`: sums of independent centered bounded variables.
* `TauCeti.integral_sup'_abs_sum_mul_le_of_abs_le`: the same for sums with random signs.

## References

* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities*, Oxford University Press
  (2013), Corollary 2.6 and Exercise 13.2.
-/

public section

open MeasureTheory ProbabilityTheory Real
open scoped NNReal

namespace TauCeti

variable {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {v w c : ℝ≥0}

/-- **A variable that is sub-gamma on both sides is integrable.** -/
theorem HasSubgammaMGF.integrable {X : Ω → ℝ} (h : HasSubgammaMGF X v c μ)
    (h' : HasSubgammaMGF (fun ω ↦ -X ω) w c μ) : Integrable X μ := by
  have ht0 : (0 : ℝ) < 1 / (c + 1) := by positivity
  have ht : (c : ℝ) * (1 / (c + 1)) < 1 := by
    rw [mul_one_div, div_lt_one (by positivity)]
    exact lt_add_one _
  simpa using integrable_pow_of_integrable_exp_mul ht0.ne' (h.integrable_exp_mul ht0.le ht)
    (by simpa using h'.integrable_exp_mul ht0.le ht) 1

/-- **Maximal inequality** for the absolute values of finitely many variables `Y j`, `j ∈ s`, that
are sub-gamma on both sides: `𝔼 max_j |Y j| ≤ √(2 v log (2 |s|)) + c log (2 |s|)`. No independence
is assumed. -/
theorem HasSubgammaMGF.integral_sup'_abs_le [IsZeroOrProbabilityMeasure μ] {s : Finset ι}
    (hs : s.Nonempty) {Y : ι → Ω → ℝ} (h : ∀ j ∈ s, HasSubgammaMGF (Y j) v c μ)
    (h' : ∀ j ∈ s, HasSubgammaMGF (fun ω ↦ -Y j ω) v c μ) :
    ∫ ω, (s.sup' hs fun j ↦ |Y j ω|) ∂μ ≤ √(2 * v * log (2 * s.card)) + c * log (2 * s.card) := by
  -- Apply the one-sided inequality to the variables `Y j` and `-Y j`.
  have hs₂ : (s.disjSum s).Nonempty := ⟨.inl hs.choose, Finset.inl_mem_disjSum.2 hs.choose_spec⟩
  have hY₂ : ∀ k ∈ s.disjSum s, HasSubgammaMGF (Sum.elim Y (fun j ω ↦ -Y j ω) k) v c μ := by
    rintro (j | j) hj <;> simp only [Finset.inl_mem_disjSum, Finset.inr_mem_disjSum] at hj
    · exact h j hj
    · exact h' j hj
  have hcard : ((s.disjSum s).card : ℝ) = 2 * s.card := by
    rw [Finset.card_disjSum, Nat.cast_add, two_mul]
  rw [← hcard]
  refine (integral_congr_ae (.of_forall fun ω ↦ ?_)).trans_le (integral_sup'_le hs₂ hY₂)
  refine le_antisymm (Finset.sup'_le _ _ fun j hj ↦ abs_le'.2 ⟨?_, ?_⟩)
    (Finset.sup'_le _ _ fun k hk ↦ ?_)
  · exact Finset.le_sup' (fun k ↦ Sum.elim Y (fun j ω ↦ -Y j ω) k ω)
      (Finset.inl_mem_disjSum.2 hj)
  · exact Finset.le_sup' (fun k ↦ Sum.elim Y (fun j ω ↦ -Y j ω) k ω)
      (Finset.inr_mem_disjSum.2 hj)
  · rcases k with j | j <;> simp only [Finset.inl_mem_disjSum, Finset.inr_mem_disjSum] at hk
    · exact (le_abs_self _).trans (Finset.le_sup' (fun j ↦ |Y j ω|) hk)
    · exact (neg_le_abs _).trans (Finset.le_sup' (fun j ↦ |Y j ω|) hk)

variable {κ : Type*} {b V : ℝ≥0}

/-- **The expected maximum of sums of bounded variables**: let `Y i j` be centered with
`|Y i j| ≤ b`, and independent in `i` for every `j`. If `∑ i, 𝔼 (Y i j)² ≤ V` for all `j ∈ s`, then
`𝔼 max_j |∑ i, Y i j| ≤ √(2 V log (2 |s|)) + b / 3 * log (2 |s|)`. -/
theorem integral_sup'_abs_sum_le_of_abs_le [IsProbabilityMeasure μ] {s : Finset ι}
    (hs : s.Nonempty) (I : Finset κ) {Y : κ → ι → Ω → ℝ}
    (hY : ∀ i ∈ I, ∀ j ∈ s, AEMeasurable (Y i j) μ)
    (hind : ∀ j ∈ s, iIndepFun (fun i ↦ Y i j) μ)
    (hb : ∀ i ∈ I, ∀ j ∈ s, ∀ᵐ ω ∂μ, |Y i j ω| ≤ b) (hmean : ∀ i ∈ I, ∀ j ∈ s, μ[Y i j] = 0)
    (hV : ∀ j ∈ s, ∑ i ∈ I, ∫ ω, Y i j ω ^ 2 ∂μ ≤ V) :
    ∫ ω, (s.sup' hs fun j ↦ |∑ i ∈ I, Y i j ω|) ∂μ ≤
      √(2 * V * log (2 * s.card)) + b / 3 * log (2 * s.card) := by
  have hL (i) (hi : i ∈ I) (j) (hj : j ∈ s) : MemLp (Y i j) 2 μ :=
    .of_bound (hY i hi j hj).aestronglyMeasurable b (hb i hi j hj)
  have hnn (i : κ) (j : ι) : 0 ≤ ∫ ω, Y i j ω ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
  have hle (j) (hj : j ∈ s) : ∑ i ∈ I, (∫ ω, Y i j ω ^ 2 ∂μ).toNNReal ≤ V := by
    rw [← NNReal.coe_le_coe]
    push_cast
    exact (Finset.sum_congr rfl fun i _ ↦ coe_toNNReal _ (hnn i j)).trans_le (hV j hj)
  have h1 (j) (hj : j ∈ s) : HasSubgammaMGF (fun ω ↦ ∑ i ∈ I, Y i j ω) V (b / 3) μ :=
    (HasSubgammaMGF.sum_of_iIndepFun (hind j hj) (fun i hi ↦
      (hL i hi j hj).hasSubgammaMGF_of_ae_le (hmean i hi j hj)
        ((hb i hi j hj).mono fun ω hω ↦ (le_abs_self _).trans hω) (le_coe_toNNReal _))
      fun _ _ ↦ le_rfl).mono (hle j hj) le_rfl
  have h2 (j) (hj : j ∈ s) : HasSubgammaMGF (fun ω ↦ -∑ i ∈ I, Y i j ω) V (b / 3) μ := by
    have hneg : iIndepFun (fun i ω ↦ -Y i j ω) μ :=
      (hind j hj).comp (fun _ x ↦ -x) fun _ ↦ measurable_neg
    simpa only [Finset.sum_neg_distrib] using
      (HasSubgammaMGF.sum_of_iIndepFun hneg (fun i hi ↦
        (hL i hi j hj).neg.hasSubgammaMGF_of_ae_le
          (by simpa only [Pi.neg_apply, integral_neg, neg_eq_zero] using hmean i hi j hj)
          ((hb i hi j hj).mono fun ω hω ↦ (neg_le_abs _).trans hω)
          (by simpa only [Pi.neg_apply, neg_sq] using le_coe_toNNReal _))
        fun _ _ ↦ le_rfl).mono (hle j hj) le_rfl
  simpa using HasSubgammaMGF.integral_sup'_abs_le hs h1 h2

/-- **The expected maximum of randomized sums**: the bound of `integral_sup'_abs_sum_le_of_abs_le`
for `∑ i, ε i * X i j`, where `ε i` is centered, independent of `X i j`, and `|ε i| ≤ 1`, for
example a random sign. The variables `X i j` need not be centered. -/
theorem integral_sup'_abs_sum_mul_le_of_abs_le [IsProbabilityMeasure μ] {s : Finset ι}
    (hs : s.Nonempty) (I : Finset κ) {ε : κ → Ω → ℝ} {X : κ → ι → Ω → ℝ}
    (hε : ∀ i ∈ I, AEMeasurable (ε i) μ) (hX : ∀ i ∈ I, ∀ j ∈ s, AEMeasurable (X i j) μ)
    (hind : ∀ j ∈ s, iIndepFun (fun i ω ↦ ε i ω * X i j ω) μ)
    (hεX : ∀ i ∈ I, ∀ j ∈ s, ε i ⟂ᵢ[μ] X i j) (hε1 : ∀ i ∈ I, ∀ᵐ ω ∂μ, |ε i ω| ≤ 1)
    (hε0 : ∀ i ∈ I, μ[ε i] = 0) (hb : ∀ i ∈ I, ∀ j ∈ s, ∀ᵐ ω ∂μ, |X i j ω| ≤ b)
    (hV : ∀ j ∈ s, ∑ i ∈ I, ∫ ω, X i j ω ^ 2 ∂μ ≤ V) :
    ∫ ω, (s.sup' hs fun j ↦ |∑ i ∈ I, ε i ω * X i j ω|) ∂μ ≤
      √(2 * V * log (2 * s.card)) + b / 3 * log (2 * s.card) := by
  have hle (i) (hi : i ∈ I) (j : ι) : ∀ᵐ ω ∂μ, |ε i ω * X i j ω| ≤ |X i j ω| :=
    (hε1 i hi).mono fun ω hω ↦ by
      simpa only [abs_mul, one_mul] using mul_le_mul_of_nonneg_right hω (abs_nonneg (X i j ω))
  refine integral_sup'_abs_sum_le_of_abs_le hs I (fun i hi j hj ↦ (hε i hi).mul (hX i hi j hj)) hind
    (fun i hi j hj ↦ ?_) (fun i hi j hj ↦ ?_) fun j hj ↦ (Finset.sum_le_sum fun i hi ↦ ?_).trans
      (hV j hj)
  · filter_upwards [hle i hi j, hb i hi j hj] with ω h1 h2 using h1.trans h2
  · rw [(hεX i hi j hj).integral_fun_mul_eq_mul_integral (hε i hi).aestronglyMeasurable
      (hX i hi j hj).aestronglyMeasurable, hε0 i hi, zero_mul]
  · have hL : MemLp (X i j) 2 μ := .of_bound (hX i hi j hj).aestronglyMeasurable b (hb i hi j hj)
    exact integral_mono_of_nonneg (.of_forall fun _ ↦ sq_nonneg _) hL.integrable_sq
      ((hle i hi j).mono fun ω hω ↦ sq_le_sq.2 hω)

end TauCeti
