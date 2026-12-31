/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Probability.Moments.CombinatorialUniformLaw
import LeanMachineLearning.ForMathlib.Probability.UniformLawLowerBound
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.Combinatorics.SetFamily.VCDimSet

/-!
# Uniform Glivenko–Cantelli classes of sets

A countable class `C` of measurable sets satisfies the law of large numbers uniformly over the sets
of the class and over all laws if and only if its VC dimension is finite. There is nothing between
the two cases: for a finite dimension `d` the uniform deviation is at most of order `√((d + 1) / n)`
for every law, and for an infinite dimension the supremum over all laws of the mean deviation is
`1`, the trivial upper bound, for every `n`. The rate is attained if `d ≥ 2`.

## Main results

* `ProbabilityTheory.vcDimSet_ne_top_tfae`: the characterization.
* `ProbabilityTheory.exists_isProbabilityMeasure_sqrt_le_integral_iSup_abs_average`: the rate is
  attained.
* `ProbabilityTheory.vcDimSet_pair_and_iSup_abs_average_eq_zero`: a class of dimension `1` without
  any deviation.

## References

* R. van Handel, *Probability in High Dimension*, version of December 2016, Problem 7.9.
-/

public section

open Finset FunctionClass MeasureTheory Real Filter
open scoped ENNReal Topology

namespace ProbabilityTheory

variable {Z : Type*} [MeasurableSpace Z] {C : Set (Set Z)}

/-- **A shattered set gives a law with a large uniform deviation.** -/
theorem exists_isProbabilityMeasure_le_integral_iSup_abs_average (hC : C.Countable)
    (hm : ∀ A ∈ C, MeasurableSet A) {I : Finset Z} (hI : I.Nonempty)
    (hs : ∀ u ⊆ I, ∃ A ∈ C, ∀ x ∈ I, x ∈ A ↔ x ∈ u) :
    ∃ μ : Measure Z, IsProbabilityMeasure μ ∧ ∀ n : ℕ, 0 < n →
      (1 - (#I : ℝ)⁻¹) ^ n ≤
          ∫ z : Fin n → Z, (⨆ A : C, |(∑ i, A.val.indicator 1 (z i)) / n - μ.real A.val|)
            ∂Measure.pi (fun _ => μ) ∧
        (2 ≤ #I → #I ≤ n → √(#I / (40 * n)) ≤
          ∫ z : Fin n → Z, (⨆ A : C, |(∑ i, A.val.indicator 1 (z i)) / n - μ.real A.val|)
            ∂Measure.pi (fun _ => μ)) := by
  have : Countable C := hC.to_subtype
  obtain ⟨μ, hμ, h⟩ := exists_isProbabilityMeasure_le_expectedSup (γ := 1)
    (Set.forall_mem_image.2 fun A hA => measurable_one.indicator (hm A hA)) zero_le_one hI
    ((shatters_image_indicator_iff one_pos le_rfl).2 hs)
  refine ⟨μ, hμ, fun n hn => ?_⟩
  have hX (A : C) (z : Fin n → Z) :
      |(∑ i, A.val.indicator (1 : Z → ℝ) (z i)) / n - μ.real A.val| ≤ 1 := by
    have h1 : (∑ i, A.val.indicator (1 : Z → ℝ) (z i)) / n ≤ 1 := by
      rw [div_le_one (by exact_mod_cast hn)]
      calc ∑ i, A.val.indicator (1 : Z → ℝ) (z i) ≤ ∑ _i : Fin n, (1 : ℝ) :=
            sum_le_sum fun i _ => Set.indicator_le_self' (fun _ _ => zero_le_one) _
        _ = n := by simp
    have h2 : 0 ≤ (∑ i, A.val.indicator (1 : Z → ℝ) (z i)) / n :=
      div_nonneg (sum_nonneg fun i _ => Set.indicator_nonneg (fun _ _ => zero_le_one) _)
        n.cast_nonneg
    exact abs_sub_le_iff.2 ⟨by linarith only [h1, measureReal_nonneg (μ := μ) (s := A.val)],
      by linarith only [h2, measureReal_le_one (μ := μ) (s := A.val)]⟩
  have hle : expectedSup (fun (f : Z → ℝ) (z : Fin n → Z) =>
      (n : ℝ)⁻¹ * ∑ i, f (z i) - ∫ x, f x ∂μ) (Measure.pi fun _ => μ)
        ((fun s => s.indicator (1 : Z → ℝ)) '' C) ≤
      ENNReal.ofReal (∫ z : Fin n → Z, (⨆ A : C, |(∑ i, A.val.indicator 1 (z i)) / n -
        μ.real A.val|) ∂Measure.pi (fun _ => μ)) := by
    rw [expectedSup_image, expectedSup_congr (Y := fun (A : Set Z) (z : Fin n → Z) =>
      (∑ i, A.indicator 1 (z i)) / n - μ.real A) fun A hA => .of_forall fun z => by
        rw [integral_indicator_one (hm A hA), inv_mul_eq_div]]
    refine expectedSup_le_ofReal_integral_iSup_abs
      (fun z => ⟨1, Set.forall_mem_range.2 fun A => hX A z⟩)
      (.of_bound (Measurable.aestronglyMeasurable (.iSup fun A => ?_)) 1 (.of_forall fun z => ?_))
    · have := (measurable_one (α := ℝ) (β := Z)).indicator (hm _ A.property)
      fun_prop
    · rw [Real.norm_of_nonneg (Real.iSup_nonneg fun A => abs_nonneg _)]
      exact Real.iSup_le (fun A => hX A z) zero_le_one
  have h0 : 0 ≤ ∫ z : Fin n → Z, (⨆ A : C, |(∑ i, A.val.indicator 1 (z i)) / n - μ.real A.val|)
      ∂Measure.pi (fun _ => μ) := integral_nonneg fun z => Real.iSup_nonneg fun A => abs_nonneg _
  simp only [one_mul] at h
  exact ⟨(ENNReal.ofReal_le_ofReal_iff h0).1 ((h n hn).1.trans hle), fun h2 h3 =>
    (ENNReal.ofReal_le_ofReal_iff h0).1 (((h n hn).2 h2 h3).trans hle)⟩

/-- **The rate `√(vc / n)` is attained**: if `C` has VC dimension at least `d ≥ 2`, then for every
`n ≥ d` some law has uniform deviation at least `√(d / (40 n))`. -/
theorem exists_isProbabilityMeasure_sqrt_le_integral_iSup_abs_average (hC : C.Countable)
    (hm : ∀ A ∈ C, MeasurableSet A) {d n : ℕ} (hd : 2 ≤ d) (hdC : d ≤ C.vcDimSet) (hdn : d ≤ n) :
    ∃ μ : Measure Z, IsProbabilityMeasure μ ∧ √(d / (40 * n)) ≤
      ∫ z : Fin n → Z, (⨆ A : C, |(∑ i, A.val.indicator 1 (z i)) / n - μ.real A.val|)
        ∂Measure.pi (fun _ => μ) := by
  obtain ⟨I, hId, hs⟩ := (Set.natCast_lt_vcDimSet_iff (n := d - 1)).1
    (lt_of_lt_of_le (by exact_mod_cast Nat.sub_lt (by omega) one_pos) hdC)
  replace hId : #I = d := by omega
  obtain ⟨μ, hμ, h⟩ := exists_isProbabilityMeasure_le_integral_iSup_abs_average hC hm
    (card_pos.1 (by omega)) hs
  exact ⟨μ, hμ, hId ▸ (h n (by omega)).2 (by omega) (by omega)⟩

/-- **Uniform Glivenko–Cantelli classes are the classes of finite VC dimension.** For a countable
nonempty class of measurable sets the following are equivalent: the VC dimension is finite; the
uniform deviation is `O(n^(-1/2))`, uniformly in the law; it tends to zero uniformly in the law; for
one sample size it is bounded away from its trivial bound `1`, uniformly in the law. -/
theorem vcDimSet_ne_top_tfae (hC : C.Countable) (hne : C.Nonempty)
    (hm : ∀ A ∈ C, MeasurableSet A) :
    [C.vcDimSet ≠ ⊤,
      ∃ K : ℝ, ∀ n : ℕ, 0 < n → ∀ μ : Measure Z, IsProbabilityMeasure μ →
        ∫ z : Fin n → Z, (⨆ A : C, |(∑ i, A.val.indicator 1 (z i)) / n - μ.real A.val|)
          ∂Measure.pi (fun _ => μ) ≤ K / √n,
      ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop, ∀ μ : Measure Z, IsProbabilityMeasure μ →
        ∫ z : Fin n → Z, (⨆ A : C, |(∑ i, A.val.indicator 1 (z i)) / n - μ.real A.val|)
          ∂Measure.pi (fun _ => μ) ≤ ε,
      ∃ n : ℕ, 0 < n ∧ ∃ c < (1 : ℝ), ∀ μ : Measure Z, IsProbabilityMeasure μ →
        ∫ z : Fin n → Z, (⨆ A : C, |(∑ i, A.val.indicator 1 (z i)) / n - μ.real A.val|)
          ∂Measure.pi (fun _ => μ) ≤ c].TFAE := by
  tfae_have 1 → 2 := fun h => by
    obtain ⟨d, hd⟩ := ENat.ne_top_iff_exists.1 h
    refine ⟨216 * √(d + 1), fun n hn μ hμ => ?_⟩
    have : Nonempty (Fin n) := Fin.pos_iff_nonempty.1 hn
    have h := integral_iSup_abs_average_indicator_sub_le (ι := Fin n) μ hC hne hm hd.ge
    rwa [Fintype.card_fin, sqrt_div (by positivity), ← mul_div_assoc] at h
  tfae_have 2 → 3 := fun ⟨K, hK⟩ ε hε => by
    have h : Tendsto (fun n : ℕ => K / √n) atTop (𝓝 0) :=
      (tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_div_atTop K
    filter_upwards [h.eventually_le_const hε, eventually_gt_atTop 0] with n h1 hn μ hμ
    exact (hK n hn μ hμ).trans h1
  tfae_have 3 → 4 := fun h => by
    obtain ⟨n, h1, hn⟩ := ((h (1 / 2) (by norm_num)).and (eventually_gt_atTop 0)).exists
    exact ⟨n, hn, 1 / 2, by norm_num, h1⟩
  tfae_have 4 → 1 := fun ⟨n, hn, c, hc, h⟩ htop => by
    have hlim : Tendsto (fun N : ℕ => (1 - (N : ℝ)⁻¹) ^ n) atTop (𝓝 1) := by
      simpa using (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).const_sub 1 |>.pow n
    obtain ⟨N, h1, hN⟩ := ((hlim.eventually_const_lt hc).and (eventually_gt_atTop 0)).exists
    obtain ⟨I, hI, hs⟩ := (Set.natCast_lt_vcDimSet_iff (n := N - 1) (C := C)).1
      (htop ▸ ENat.natCast_lt_top _)
    replace hI : #I = N := by omega
    obtain ⟨μ, hμ, h2⟩ := exists_isProbabilityMeasure_le_integral_iSup_abs_average hC hm
      (card_pos.1 (by omega)) hs
    exact (h1.trans_le ((hI ▸ (h2 n hn).1).trans (h μ hμ))).false
  tfae_finish

/-- **The class `{∅, Z}` has VC dimension `1` and no deviation at all.** So the lower bound of
[van Handel], Problem 7.9(e), (f), of order `√vc`, holds only for `vc ≥ 2`. -/
theorem vcDimSet_pair_and_iSup_abs_average_eq_zero [Nonempty Z] :
    ({∅, Set.univ} : Set (Set Z)).vcDimSet = 1 ∧
      ∀ (μ : Measure Z) [IsProbabilityMeasure μ] (n : ℕ), 0 < n → ∀ z : Fin n → Z,
        (⨆ A : ({∅, Set.univ} : Set (Set Z)),
          |(∑ i, A.val.indicator (1 : Z → ℝ) (z i)) / n - μ.real A.val|) = 0 := by
  constructor
  · refine Set.vcDimSet_eq_one_of_isChain ?_ ?_
    · exact IsChain.pair (Set.empty_subset _)
    · exact Set.nontrivial_pair Set.empty_ne_univ
  · intro μ _ n hn z
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    refine (iSup_congr fun A => ?_).trans Real.iSup_const_zero
    obtain ⟨A, rfl | rfl⟩ := A
    · simp
    · simp [hn']

end ProbabilityTheory
