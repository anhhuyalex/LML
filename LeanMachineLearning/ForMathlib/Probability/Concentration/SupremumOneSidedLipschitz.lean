/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Moments.SubGaussian
import LeanMachineLearning.ForMathlib.Probability.Concentration.OneSidedLipschitz
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Suprema of one-sided Lipschitz functions

Let `F t x - F t y ≤ ∑ i, w t i x * 1_{x i ≠ y i}` with `∑ i, w t i x ^ 2 ≤ v`. Then `⨆ t, F t` has
the same property, with weights that depend on `x`. If the supremum at `x` is attained at `t`, then
the weights are `w t i x`; in general they are a limit of such weights. Hence the supremum is
sub-Gaussian with the variance proxy `v` under every product probability measure. The supremum over
`t` is outside the sum of the squares, in contrast to McDiarmid's inequality.

## Main results

* `exists_weights_iSup_sub_iSup_le`: the weights of the supremum.
* `ProbabilityTheory.hasSubgaussianMGF_iSup_of_sub_le_sum_indicator`: the sub-Gaussian bound.
* `ProbabilityTheory.hasSubgaussianMGF_iSup_sum_of_mem_Icc`: the supremum of an empirical process
  whose increments lie in intervals that depend on the index.

## References

* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities*, Oxford University Press
  (2013), Theorem 12.1.
-/

public section

open MeasureTheory Set Filter Topology
open scoped NNReal

variable {ι T : Type*} [Fintype ι]

/-- **The weights of a supremum of one-sided Lipschitz functions.** If every `F t` satisfies
`F t x - F t y ≤ ∑ i, w t i x * 1_{x i ≠ y i}` with `∑ i, w t i x ^ 2 ≤ v`, then so does the
supremum, with weights `c i` for each `x`. -/
theorem exists_weights_iSup_sub_iSup_le {α : ι → Type*} {F : T → (∀ i, α i) → ℝ}
    {w : T → ι → (∀ i, α i) → ℝ} {v : ℝ} (hv : 0 ≤ v)
    (h : ∀ t x y, F t x - F t y ≤ ∑ i, {i | x i ≠ y i}.indicator (fun i ↦ w t i x) i)
    (hw : ∀ t x, ∑ i, w t i x ^ 2 ≤ v) (x : ∀ i, α i) :
    ∃ c : ι → ℝ, ∑ i, c i ^ 2 ≤ v ∧ ∀ y, (⨆ t, F t x) - ⨆ t, F t y ≤
      ∑ i, {i | x i ≠ y i}.indicator c i := by
  rcases isEmpty_or_nonempty T with hT | hT
  · exact ⟨0, by simpa using hv, fun y ↦ by simp⟩
  have hbdd (x y : ∀ i, α i) (hy : BddAbove (range fun t ↦ F t y)) :
      BddAbove (range fun t ↦ F t x) := by
    obtain ⟨C, hC⟩ := hy
    refine ⟨C + ∑ _i : ι, √v, forall_mem_range.2 fun t ↦ ?_⟩
    have h1 : ∑ i, {i | x i ≠ y i}.indicator (fun i ↦ w t i x) i ≤ ∑ _i : ι, √v :=
      Finset.sum_le_sum fun i _ ↦ indicator_apply_le' (fun _ ↦ Real.le_sqrt_of_sq_le
        ((Finset.single_le_sum (f := fun i ↦ w t i x ^ 2) (fun i _ ↦ sq_nonneg _)
          (Finset.mem_univ i)).trans (hw t x))) fun _ ↦ Real.sqrt_nonneg v
    linarith only [h t x y, h1, hC ⟨t, rfl⟩]
  by_cases hx : BddAbove (range fun t ↦ F t x)
  swap
  · refine ⟨0, by simpa using hv, fun y ↦ ?_⟩
    rw [Real.iSup_of_not_bddAbove hx, Real.iSup_of_not_bddAbove fun hy ↦ hx (hbdd x y hy)]
    simp
  -- Choose almost maximizers `t n`. Their weights stay in a compact set.
  have hex (n : ℕ) : ∃ t, (⨆ t, F t x) - 1 / ((n : ℝ) + 1) < F t x :=
    exists_lt_of_lt_ciSup (sub_lt_self _ Nat.one_div_pos_of_nat)
  choose t ht using hex
  have hK : IsCompact {c : ι → ℝ | ∑ i, c i ^ 2 ≤ v} := by
    refine (isCompact_Icc (a := fun _ : ι ↦ -√v) (b := fun _ ↦ √v)).of_isClosed_subset
      (isClosed_le (by fun_prop) continuous_const) fun c (hc : ∑ i, c i ^ 2 ≤ v) ↦ ?_
    have h1 (i : ι) : |c i| ≤ √v := Real.abs_le_sqrt ((Finset.single_le_sum
      (f := fun i ↦ c i ^ 2) (fun i _ ↦ sq_nonneg _) (Finset.mem_univ i)).trans hc)
    exact ⟨fun i ↦ (abs_le.1 (h1 i)).1, fun i ↦ (abs_le.1 (h1 i)).2⟩
  obtain ⟨c, hc, φ, hφ, hlim⟩ := hK.tendsto_subseq (x := fun n i ↦ w (t n) i x) fun n ↦ hw (t n) x
  refine ⟨c, hc, fun y ↦ ?_⟩
  have h1 (n : ℕ) : (⨆ t, F t x) - (⨆ t, F t y) - 1 / (((φ n : ℕ) : ℝ) + 1) ≤
      ∑ i, {i | x i ≠ y i}.indicator (fun i ↦ w (t (φ n)) i x) i := by
    linarith only [ht (φ n), h (t (φ n)) x y, le_ciSup (hbdd y x hx) (t (φ n))]
  have h2 : Tendsto (fun n ↦ (⨆ t, F t x) - (⨆ t, F t y) - 1 / (((φ n : ℕ) : ℝ) + 1)) atTop
      (𝓝 ((⨆ t, F t x) - (⨆ t, F t y) - 0)) :=
    tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop)
  rw [sub_zero] at h2
  refine le_of_tendsto_of_tendsto' h2 (tendsto_finsetSum _ fun i _ ↦ ?_) h1
  by_cases hi : x i ≠ y i
  · simpa [hi] using tendsto_pi_nhds.1 hlim i
  · simp [hi]

namespace ProbabilityTheory

variable [Countable T]

/-- **Suprema of one-sided Lipschitz functions are sub-Gaussian**, with the variance proxy of the
single functions: the largest value over `t` and `x` of the sum of the squared weights. -/
theorem hasSubgaussianMGF_iSup_of_sub_le_sum_indicator {α : ι → Type*} [∀ i, MeasurableSpace (α i)]
    [∀ i, StandardBorelSpace (α i)] {P : ∀ i, Measure (α i)} [∀ i, IsProbabilityMeasure (P i)]
    {F : T → (∀ i, α i) → ℝ} (hF : ∀ t, Measurable (F t)) {w : T → ι → (∀ i, α i) → ℝ} {v : ℝ≥0}
    (h : ∀ t x y, F t x - F t y ≤ ∑ i, {i | x i ≠ y i}.indicator (fun i ↦ w t i x) i)
    (hw : ∀ t x, ∑ i, w t i x ^ 2 ≤ (v : ℝ)) :
    HasSubgaussianMGF (fun x ↦ (⨆ t, F t x) - ∫ y, ⨆ t, F t y ∂Measure.pi P) v (Measure.pi P) := by
  choose c hc hcF using exists_weights_iSup_sub_iSup_le v.coe_nonneg h hw
  exact hasSubgaussianMGF_sub_integral_pi (c := fun i x ↦ c x i) (Measurable.iSup hF).aemeasurable
    (ae_of_all _ hcF) (ae_of_all _ hc)

/-- The case of the coordinates of random vectors, with bounds that hold at every point. -/
private theorem hasSubgaussianMGF_iSup_sum_eval {P : ι → Measure (T → ℝ)}
    [∀ i, IsProbabilityMeasure (P i)] {a b : T → ι → ℝ}
    (hP : ∀ i, ∀ᵐ y ∂P i, ∀ t, y t ∈ Icc (a t i) (b t i)) {v : ℝ≥0}
    (hv : ∀ t, ∑ i, (b t i - a t i) ^ 2 ≤ (v : ℝ)) :
    HasSubgaussianMGF (fun x : ι → T → ℝ ↦ (⨆ t, ∑ i, x i t) -
      ∫ y : ι → T → ℝ, ⨆ t, ∑ i, y i t ∂Measure.pi P) v (Measure.pi P) := by
  have hab (t : T) (i : ι) : a t i ≤ b t i :=
    let ⟨_, hy⟩ := (hP i).exists
    (hy t).1.trans (hy t).2
  -- Replace the coordinates by their projections to the intervals.
  set g : T → ι → (T → ℝ) → ℝ := fun t i y ↦ max (a t i) (min (b t i) (y t)) with hg
  have hgI (t : T) (i : ι) (y : T → ℝ) : g t i y ∈ Icc (a t i) (b t i) :=
    ⟨le_max_left _ _, max_le (hab t i) (min_le_left _ _)⟩
  have h := hasSubgaussianMGF_iSup_of_sub_le_sum_indicator (P := P)
    (F := fun t (x : ι → T → ℝ) ↦ ∑ i, g t i (x i)) (w := fun t i _ ↦ b t i - a t i) (v := v)
    (fun t ↦ by fun_prop) (fun t x y ↦ ?_) fun t _ ↦ hv t
  · have hae : (fun x : ι → T → ℝ ↦ ⨆ t, ∑ i, g t i (x i)) =ᵐ[Measure.pi P]
        fun x ↦ ⨆ t, ∑ i, x i t := by
      filter_upwards [Measure.ae_pi_of_ae hP] with x hx
      refine iSup_congr fun t ↦ Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [hg]
      rw [min_eq_right (hx i t).2, max_eq_right (hx i t).1]
    rw [integral_congr_ae hae] at h
    exact h.congr (hae.mono fun x hx ↦ congrArg (· - _) hx)
  · rw [← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    by_cases hi : x i ≠ y i
    · rw [indicator_of_mem (by exact hi)]
      linarith only [(hgI t i (x i)).2, (hgI t i (y i)).1]
    · rw [indicator_of_notMem (by exact hi), not_ne_iff.1 hi, sub_self]

/-- **A Hoeffding inequality for the supremum of an empirical process** (Boucheron, Lugosi and
Massart, Theorem 12.1, first bound): if `a t i ≤ f t i ≤ b t i` almost surely, then
`⨆ t, ∑ i, f t i (x i)` is sub-Gaussian about its mean, and any bound for the sums
`∑ i, (b t i - a t i) ^ 2` is a variance proxy. -/
theorem hasSubgaussianMGF_iSup_sum_of_mem_Icc {β : ι → Type*} [∀ i, MeasurableSpace (β i)]
    {P : ∀ i, Measure (β i)} [∀ i, IsProbabilityMeasure (P i)] {f : T → ∀ i, β i → ℝ}
    (hfm : ∀ t i, Measurable (f t i)) {a b : T → ι → ℝ}
    (hf : ∀ i, ∀ᵐ x ∂P i, ∀ t, f t i x ∈ Icc (a t i) (b t i)) {v : ℝ≥0}
    (hv : ∀ t, ∑ i, (b t i - a t i) ^ 2 ≤ (v : ℝ)) :
    HasSubgaussianMGF (fun x ↦ (⨆ t, ∑ i, f t i (x i)) -
      ∫ y, ⨆ t, ∑ i, f t i (y i) ∂Measure.pi P) v (Measure.pi P) := by
  have hm (i : ι) : Measurable fun x t ↦ f t i x := Measurable.of_eval fun t ↦ hfm t i
  have hsup : Measurable fun x : ι → T → ℝ ↦ ⨆ t, ∑ i, x i t := by fun_prop
  have h := hasSubgaussianMGF_iSup_sum_eval (P := fun i ↦ (P i).map fun x t ↦ f t i x)
    (a := a) (b := b) (v := v) (fun i ↦ ?_) hv
  · have hmap := Measure.pi_map_pi (μ := P) fun i ↦ (hm i).aemeasurable
    have hmm : Measurable fun (x : ∀ i, β i) i t ↦ f t i (x i) :=
      Measurable.of_eval fun i ↦ (hm i).comp (measurable_pi_apply i)
    rw [← hmap, integral_map hmm.aemeasurable hsup.aestronglyMeasurable] at h
    exact HasSubgaussianMGF.of_map hmm.aemeasurable h
  · have hs : MeasurableSet {y : T → ℝ | ∀ t, y t ∈ Icc (a t i) (b t i)} := by
      simp only [ofPred_forall]
      exact MeasurableSet.iInter fun t ↦ measurable_pi_apply t measurableSet_Icc
    exact (ae_map_iff (hm i).aemeasurable hs).2 (hf i)

end ProbabilityTheory
