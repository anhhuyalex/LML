/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import TauCeti.MeasureTheory.OptimalTransport.Cost.Basic
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.Probability.Moments.SubGaussian
public import Mathlib.MeasureTheory.Constructions.Polish.Basic

import TauCeti.Algebra.Order.BigOperators.BoundedDifferences
import TauCeti.MeasureTheory.OptimalTransport.Duality.LowerSemicontinuous
import TauCeti.Probability.Concentration.EntropyMethod.Transportation
import TauCeti.Probability.Concentration.EntropyMethod.BobkovGotze

/-!
# Transport for the Hamming cost and functions with bounded differences

On a finite product of spaces, the weighted Hamming cost of `x` and `y` is the sum of the weights
`w i` of the coordinates with `x i ≠ y i`. The functions which are `1`-Lipschitz for this cost are
those with bounded differences: they change by at most `w i` when the coordinate `i` changes. This
file proves the Kantorovich duality between the two on standard Borel spaces, and the Bobkov–Götze
theorem which follows from it: a law `μ` on the product satisfies the bounded differences inequality
with the variance proxy `v` if and only if `inf ∑ i, w i * P(X i ≠ Y i) ≤ √(2 v D(ν ‖ μ))` for every
law `ν`, where the infimum is over the couplings of `X ~ ν` and `Y ~ μ`. The coordinates may depend
on each other.

## Main results

* `abs_sub_le_sum_indicator_of_bounded_differences`: bounded differences as a Lipschitz property.
* `Measurable.integrable_of_bounded_differences`: such a function is integrable.
* `MeasureTheory.isLUB_ofReal_integral_sub_integral_of_bounded_differences`: the duality.
* `ProbabilityTheory.forall_hasSubgaussianMGF_iff_forall_transportCost_le`: the Bobkov–Götze
  theorem.

## Implementation notes

The Bobkov–Götze theorem of Tau Ceti, `TauCeti.satisfiesT1_iff`, is for a separable metric. The
Hamming distance is separable for countable spaces only. Its cost is lower semicontinuous for every
Polish topology, so the duality with bounded continuous potentials applies. The usual improvement of
a potential to a Lipschitz function is a supremum over the space, which need not be measurable for a
general cost. For the Hamming cost the points `y` are given by the set of the coordinates on which
they agree with `x` and by the other coordinates. This makes it a supremum of continuous functions.

## References

* R. van Handel, *Probability in High Dimension*, version of December 2016, Theorem 4.8, Section 4.2
  and Problem 4.5.
* S. G. Bobkov and F. Götze, *Exponential integrability and transportation cost related to
  logarithmic Sobolev inequalities*, J. Funct. Anal. 163 (1999), 1–28.
-/

public section

open Finset InformationTheory MeasureTheory ProbabilityTheory Real Set TauCeti
open scoped ENNReal NNReal

variable {ι : Type*} [Fintype ι] {X : ι → Type*}

/-- A function which changes by at most `w i` when the coordinate `i` changes is `1`-Lipschitz for
the weighted Hamming distance: `|f x - f y|` is at most the sum of the weights of the coordinates in
which `x` and `y` differ. -/
theorem abs_sub_le_sum_indicator_of_bounded_differences {w : ι → ℝ} {f : (∀ i, X i) → ℝ}
    (hf : ∀ i (x y : ∀ i, X i), (∀ j, j ≠ i → x j = y j) → |f x - f y| ≤ w i) (x y : ∀ i, X i) :
    |f x - f y| ≤ ∑ i, {i | x i ≠ y i}.indicator w i := by
  classical
  have h := TauCeti.abs_sub_le_of_bounded_differences ({i | x i ≠ y i}.indicator w)
    (fun b : ι → Bool ↦ f fun i ↦ if b i then x i else y i) (fun i b b' hb ↦ ?_)
    (fun _ ↦ true) (fun _ ↦ false)
  · simpa using h
  by_cases hi : x i = y i
  · have : (fun j ↦ if b j then x j else y j) = fun j ↦ if b' j then x j else y j := by
      ext j
      rcases eq_or_ne j i with rfl | hj
      · simp [hi]
      · rw [hb j hj]
    simp [this, hi]
  · rw [indicator_of_mem (by exact hi)]
    exact hf i _ _ fun j hj ↦ by simp only [hb j hj]

variable [∀ i, MeasurableSpace (X i)]

/-- A measurable function with bounded differences is bounded, so it is integrable for every finite
measure. -/
theorem Measurable.integrable_of_bounded_differences {ι : Type*} [Finite ι] {X : ι → Type*}
    [∀ i, MeasurableSpace (X i)] {w : ι → ℝ} {f : (∀ i, X i) → ℝ}
    (hf : Measurable f) (hfw : ∀ i x y, (∀ j, j ≠ i → x j = y j) → |f x - f y| ≤ w i)
    (μ : Measure (∀ i, X i)) [IsFiniteMeasure μ] : Integrable f μ := by
  have := Fintype.ofFinite ι
  rcases isEmpty_or_nonempty (∀ i, X i) with _ | ⟨⟨x₀⟩⟩
  · simp [Subsingleton.elim μ 0]
  refine .of_bound hf.aestronglyMeasurable (|f x₀| + ∑ i, w i) <| ae_of_all _ fun x ↦ ?_
  have := TauCeti.abs_sub_le_of_bounded_differences _ f hfw x x₀
  rw [Real.norm_eq_abs]
  linarith [abs_sub_abs_le_abs_sub (f x) (f x₀)]

variable [∀ i, StandardBorelSpace (X i)]
  {μ ν : Measure (∀ i, X i)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

namespace MeasureTheory

omit [∀ i, StandardBorelSpace (X i)] in
/-- Between two dual potentials `φ` and `-ψ` there is a measurable function with bounded
differences: the supremum of `φ` over all changes of some coordinates, at the price `w i` for each
changed coordinate. As a supremum of continuous functions it is lower semicontinuous. -/
private lemma exists_measurable_bounded_differences_between {w : ι → ℝ≥0} {φ ψ : (∀ i, X i) → ℝ}
    [∀ i, TopologicalSpace (X i)] [∀ i, SecondCountableTopology (X i)] [∀ i, BorelSpace (X i)]
    (hφ : Continuous φ) {M : ℝ} (hM : ∀ x, φ x ≤ M)
    (h : ∀ x y, φ x + ψ y ≤ ∑ i, {i | x i ≠ y i}.indicator (fun i ↦ (w i : ℝ)) i) :
    ∃ f : (∀ i, X i) → ℝ, Measurable f ∧
      (∀ i x y, (∀ j, j ≠ i → x j = y j) → |f x - f y| ≤ w i) ∧
      (∀ x, φ x ≤ f x) ∧ ∀ x, f x ≤ -ψ x := by
  classical
  let g (p : Finset ι × (∀ i, X i)) (x : ∀ i, X i) : ℝ :=
    φ (p.1.piecewise x p.2) - ∑ i ∈ p.1ᶜ, (w i : ℝ)
  have hgc (p) : Continuous (g p) := by
    refine (hφ.comp (continuous_pi fun i ↦ ?_)).sub continuous_const
    by_cases hi : i ∈ p.1 <;> simp only [Finset.piecewise, hi, ite_true, ite_false] <;> fun_prop
  have hb (x) : BddAbove (Set.range fun p ↦ g p x) :=
    ⟨M, Set.forall_mem_range.2 fun p ↦ (sub_le_self _ (by positivity)).trans (hM _)⟩
  have hstep (i : ι) (x y : ∀ i, X i) (hxy : ∀ j, j ≠ i → x j = y j) :
      ⨆ p, g p x ≤ (⨆ p, g p y) + w i := by
    have : Nonempty (∀ i, X i) := ⟨x⟩
    refine ciSup_le fun p ↦ ?_
    have hx : p.1.piecewise x p.2 = (p.1.erase i).piecewise y (p.1.piecewise x p.2) := by
      ext j
      by_cases hj : j ∈ p.1 <;> by_cases hji : j = i <;> simp_all [Finset.piecewise]
    have hs : ∑ j ∈ (p.1.erase i)ᶜ, (w j : ℝ) ≤ ∑ j ∈ p.1ᶜ, (w j : ℝ) + w i := by
      rw [Finset.compl_erase]
      by_cases hi : i ∈ p.1ᶜ
      · rw [Finset.insert_eq_of_mem hi]
        exact le_add_of_nonneg_right (w i).coe_nonneg
      · rw [Finset.sum_insert hi, add_comm]
    have := le_ciSup (hb y) (p.1.erase i, p.1.piecewise x p.2)
    simp only [g, ← hx] at this ⊢
    linarith
  refine ⟨fun x ↦ ⨆ p, g p x, (lowerSemicontinuous_ciSup hb fun p ↦
    (hgc p).lowerSemicontinuous).measurable, fun i x y hxy ↦ abs_sub_le_iff.2
      ⟨by linarith [hstep i x y hxy], by linarith [hstep i y x fun j hj ↦ (hxy j hj).symm]⟩,
    fun x ↦ ?_, fun x ↦ ?_⟩
  · simpa [g] using le_ciSup (hb x) (Finset.univ, x)
  · have : Nonempty (∀ i, X i) := ⟨x⟩
    refine ciSup_le fun p ↦ ?_
    have h2 : ∑ i, {i | p.1.piecewise x p.2 i ≠ x i}.indicator (fun i ↦ (w i : ℝ)) i ≤
        ∑ i ∈ p.1ᶜ, (w i : ℝ) := by
      rw [← Finset.sum_subset (Finset.subset_univ p.1ᶜ) fun i _ hi ↦ by simp_all]
      exact Finset.sum_le_sum fun i _ ↦ Set.indicator_le_self' (fun _ _ ↦ by positivity) i
    simp only [g]
    linarith [h (p.1.piecewise x p.2) x]

/-- **Kantorovich duality for the weighted Hamming cost.** On a finite product of standard Borel
spaces, the infimum of `∑ i, w i * P(X i ≠ Y i)` over the couplings of `X ~ μ` and `Y ~ ν` is the
supremum of `∫ f ∂μ - ∫ f ∂ν` over the measurable functions `f` which change by at most `w i` when
the coordinate `i` changes. -/
theorem isLUB_ofReal_integral_sub_integral_of_bounded_differences (w : ι → ℝ≥0) :
    IsLUB {r | ∃ f : (∀ i, X i) → ℝ, Measurable f ∧
        (∀ i x y, (∀ j, j ≠ i → x j = y j) → |f x - f y| ≤ w i) ∧
        ENNReal.ofReal (∫ x, f x ∂μ - ∫ x, f x ∂ν) = r}
      (transportCost (fun z ↦ ∑ i, {z : (∀ i, X i) × (∀ i, X i) | z.1 i ≠ z.2 i}.indicator
        (fun _ ↦ (w i : ℝ≥0∞)) z) μ ν) := by
  classical
  let := fun i ↦ upgradeStandardBorel (X i)
  have hcast (x y : ∀ i, X i) : ((∑ i, {z : (∀ i, X i) × (∀ i, X i) | z.1 i ≠ z.2 i}.indicator
      (fun _ ↦ (w i : ℝ≥0∞)) (x, y) : ℝ≥0∞) : EReal) =
        ((∑ i, {i | x i ≠ y i}.indicator (fun i ↦ (w i : ℝ)) i : ℝ) : EReal) := by
    have h0 (i) : 0 ≤ {i | x i ≠ y i}.indicator (fun i ↦ (w i : ℝ)) i :=
      Set.indicator_nonneg (fun _ _ ↦ NNReal.coe_nonneg _) i
    rw [← max_eq_left (Finset.sum_nonneg fun i _ ↦ h0 i), ← EReal.coe_ennreal_ofReal,
      ENNReal.ofReal_sum_of_nonneg fun i _ ↦ h0 i]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hi : x i = y i <;> simp [hi]
  constructor
  · rintro _ ⟨f, hf, hfw, rfl⟩
    have h : DualFeasible (fun z ↦ ((∑ i, {z : (∀ i, X i) × (∀ i, X i) | z.1 i ≠ z.2 i}.indicator
        (fun _ ↦ (w i : ℝ≥0∞)) z : ℝ≥0∞) : EReal)) f (fun x ↦ -f x) := by
      refine dualFeasible_iff.2 fun x y ↦ ?_
      rw [hcast, ← EReal.coe_add, EReal.coe_le_coe_iff, ← sub_eq_add_neg]
      exact (le_abs_self _).trans (abs_sub_le_sum_indicator_of_bounded_differences hfw x y)
    simpa only [kantorovichDualValue_def, integral_neg, ← sub_eq_add_neg] using
      h.ofReal_kantorovichDualValue_le_transportCost (hf.integrable_of_bounded_differences hfw μ)
        (hf.integrable_of_bounded_differences hfw ν).neg
  · intro b hb
    refine (isLUB_ofReal_kantorovichDualValue_boundedContinuous_of_lowerSemicontinuous ?_).2 ?_
    · refine lowerSemicontinuous_sum fun i _ ↦ IsOpen.lowerSemicontinuous_indicator ?_ zero_le
      exact isOpen_ne_fun (by fun_prop) (by fun_prop)
    rintro _ ⟨φ, ψ, h, rfl⟩
    obtain ⟨f, hf, hfw, hφ, hψ⟩ := exists_measurable_bounded_differences_between (w := w) (ψ := ψ)
      φ.continuous (fun x ↦ (le_abs_self _).trans (φ.norm_coe_le_norm x)) fun x y ↦ by
        have := dualFeasible_iff.1 h x y
        rwa [hcast, ← EReal.coe_add, EReal.coe_le_coe_iff] at this
    refine (ENNReal.ofReal_le_ofReal ?_).trans (hb ⟨f, hf, hfw, rfl⟩)
    have h1 := integral_mono (φ.integrable μ) (hf.integrable_of_bounded_differences hfw μ) hφ
    have h2 := integral_mono (hf.integrable_of_bounded_differences hfw ν) (ψ.integrable ν).neg hψ
    simp only [Pi.neg_apply, integral_neg] at h2
    rw [kantorovichDualValue_def]
    linarith

end MeasureTheory

namespace ProbabilityTheory

/-- **The Bobkov–Götze theorem for bounded differences.** Let `μ` be a probability measure on a
finite product of standard Borel spaces, which need not be a product measure. Every measurable
function which changes by at most `w i` when the coordinate `i` changes is sub-Gaussian about its
mean, with the variance proxy `v`, if and only if the transport cost of the weighted Hamming cost
satisfies `T(ν, μ) ≤ √(2 v D(ν ‖ μ))` for every probability measure `ν` of finite relative
entropy. -/
theorem forall_hasSubgaussianMGF_iff_forall_transportCost_le (w : ι → ℝ≥0) (v : ℝ≥0) :
    (∀ f : (∀ i, X i) → ℝ, Measurable f →
      (∀ i x y, (∀ j, j ≠ i → x j = y j) → |f x - f y| ≤ w i) →
        HasSubgaussianMGF (fun x ↦ f x - ∫ y, f y ∂μ) v μ) ↔
    ∀ ν : Measure (∀ i, X i), IsProbabilityMeasure ν → klDiv ν μ ≠ ∞ →
      transportCost (fun z ↦ ∑ i, {z : (∀ i, X i) × (∀ i, X i) | z.1 i ≠ z.2 i}.indicator
        (fun _ ↦ (w i : ℝ≥0∞)) z) ν μ ≤ ENNReal.ofReal √(2 * v * (klDiv ν μ).toReal) := by
  refine ⟨fun h ν _ hν ↦ (isLUB_ofReal_integral_sub_integral_of_bounded_differences w).2 ?_,
    fun h f hf hfw ↦ ?_⟩
  · rintro _ ⟨f, hf, hfw, rfl⟩
    exact ENNReal.ofReal_le_ofReal
      ((h f hf hfw).hasSubgammaMGF.integral_sub_le_sqrt_klDiv
        (hf.integrable_of_bounded_differences hfw ν) hν)
  · have key {f : (∀ i, X i) → ℝ} (hf : Measurable f)
        (hfw : ∀ i x y, (∀ j, j ≠ i → x j = y j) → |f x - f y| ≤ w i) :
        HasSubgammaMGF (fun x ↦ f x - ∫ y, f y ∂μ) v 0 μ :=
      (hasSubgammaMGF_zero_iff_forall_klDiv
        (hf.integrable_of_bounded_differences hfw μ)).2 fun ν _ hν _ ↦
        (ENNReal.ofReal_le_ofReal_iff (sqrt_nonneg _)).1 <|
          ((isLUB_ofReal_integral_sub_integral_of_bounded_differences w).1
            ⟨f, hf, hfw, rfl⟩).trans (h ν ‹_› hν)
    refine hasSubgaussianMGF_iff_hasSubgammaMGF.2 ⟨key hf hfw, (key hf.neg fun i x y hxy ↦ ?_).congr
      (ae_of_all _ fun x ↦ ?_)⟩
    · simpa only [Pi.neg_apply, neg_sub_neg, abs_sub_comm] using hfw i x y hxy
    · simp only [integral_neg, Pi.neg_apply]
      ring

end ProbabilityTheory
