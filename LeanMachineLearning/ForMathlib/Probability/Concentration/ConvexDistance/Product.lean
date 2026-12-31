/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.Pi
public import TauCeti.Probability.Concentration.ConvexDistance.Inequality
public import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable
import Mathlib.MeasureTheory.Group.Arithmetic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

/-!
# Consequences of Talagrand's convex distance inequality

Let `P` be a product of finitely many probability spaces, which can all be different, and let `A` be
a null measurable set. Tau Ceti proves Talagrand's inequality
`P (A) * ∫ exp (d (A, x) ^ 2 / 4) ∂P ≤ 1` for the convex distance `TauCeti.convexDistance`
(`TauCeti.measure_mul_lintegral_exp_convexDistance_sq_le`), and the tail bound
`P (A) * P (d (A, x) ≥ t) ≤ exp (-t ^ 2 / 4)`. This file derives the forms for two sets and for the
two tails of a function.

## Main results

* `ConvexDistance.convexDistance_comp_le`: maps of the factors decrease the convex distance.
* `ConvexDistance.measureReal_mul_measureReal_le`: two sets `A` and `B` satisfy
  `P (A) * P (B) ≤ exp (-s ^ 2 / (4 * v))` if every point of `B` has weights with sum of squares at
  most `v`, for which its weighted Hamming distance to every point of `A` is at least `s`.
* `ConvexDistance.measureReal_mul_measureReal_le_add`: the resulting bound for the lower and upper
  tails of a function with `f x ≤ f y + ∑ i with x i ≠ y i, c x i + b`.

## References

* M. Talagrand, *Concentration of measure and isoperimetric inequalities in product spaces*,
  Publ. Math. IHÉS 81 (1995), Theorem 4.1.1.
* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities*, Oxford University Press
  (2013), Theorem 7.9 and Section 7.6.
-/

public section

open MeasureTheory Set Filter TauCeti
open scoped ENNReal NNReal Topology

namespace ConvexDistance

/-- **The convex distance decreases under maps of the factors.** Points that agree in a
coordinate still agree in it after the map. -/
theorem convexDistance_comp_le {ι : Type*} [Fintype ι] {α β : ι → Type*}
    (f : ∀ i, β i → α i) {A : Set (∀ i, α i)} (x : ∀ i, β i) :
    convexDistance A (fun i ↦ f i (x i)) ≤
      convexDistance ((fun y i ↦ f i (y i)) ⁻¹' A) x := by
  classical
  rw [convexDistance_def, convexDistance_def]
  gcongr with a ha
  refine le_iInf₂ fun y hy ↦ (iInf₂_le (fun i ↦ f i (y i)) hy).trans ?_
  gcongr with i
  split_ifs <;> simp_all

/-- **Talagrand's inequality for two sets.** Suppose that every point `x` of `B` has weights `c x i`
with `∑ i, c x i ^ 2 ≤ v`, and that for every point `y` of `A` the weights of the coordinates in
which `x` differs from `y` add up to at least `s`. Then `P (A) * P (B) ≤ exp (-s ^ 2 / (4 * v))`. -/
theorem measureReal_mul_measureReal_le {ι : Type*} [Fintype ι] {α : ι → Type*}
    [∀ i, MeasurableSpace (α i)] [∀ i, DecidableEq (α i)] (μ : ∀ i, Measure (α i))
    [∀ i, IsProbabilityMeasure (μ i)] {A B : Set (∀ i, α i)}
    (hA : NullMeasurableSet A (Measure.pi μ))
    {c : (∀ i, α i) → ι → ℝ} {s v : ℝ} (hs : 0 ≤ s) (hv : 0 < v)
    (hcv : ∀ x ∈ B, ∑ i, c x i ^ 2 ≤ v)
    (hcs : ∀ x ∈ B, ∀ y ∈ A, s ≤ ∑ i with x i ≠ y i, c x i) :
    (Measure.pi μ).real A * (Measure.pi μ).real B ≤ Real.exp (-s ^ 2 / (4 * v)) := by
  rcases A.eq_empty_or_nonempty with rfl | hAne
  · simpa using (Real.exp_pos _).le
  have hd (x) (hx : x ∈ B) : s / √v ≤ (convexDistance A x).toReal := by
    refine (ENNReal.ofReal_le_iff_le_toReal
      ((convexDistance_eq_top_iff.not).2 hAne.ne_empty)).1 ?_
    refine le_trans (le_iInf₂ fun y hy ↦ ?_)
      (iInf_sum_le_convexDistance A x (a := fun i ↦ (c x i / √v).toNNReal) ?_)
    · calc ENNReal.ofReal (s / √v) ≤ ENNReal.ofReal (∑ i with x i ≠ y i, c x i / √v) := by
            rw [← Finset.sum_div]
            gcongr
            exact hcs x hx y hy
        _ ≤ ∑ i with x i ≠ y i, ENNReal.ofReal (c x i / √v) :=
            Finset.le_sum_of_subadditive _ ENNReal.ofReal_zero.le
              (fun _ _ ↦ ENNReal.ofReal_add_le) _ _
        _ = _ := by simp [Finset.sum_filter, ENNReal.ofReal, ite_not]
    · rw [← NNReal.coe_le_coe]
      push_cast
      calc ∑ i, ((c x i / √v).toNNReal : ℝ) ^ 2 ≤ ∑ i, c x i ^ 2 / v := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            rw [Real.coe_toNNReal', show c x i ^ 2 / v = (c x i / √v) ^ 2 by
              rw [div_pow, Real.sq_sqrt hv.le]]
            exact sq_le_sq.2 (by simpa using abs_max_le_max_abs_abs (a := c x i / √v) (b := 0))
        _ ≤ 1 := by
            rw [← Finset.sum_div]
            exact (div_le_one hv).2 (hcv x hx)
  have key := (mul_le_mul_right (measure_mono fun x hx ↦
    (ENNReal.ofReal_le_iff_le_toReal ((convexDistance_eq_top_iff.not).2 hAne.ne_empty)).2
      (hd x hx)) _).trans
        (measure_mul_measure_le_convexDistance_le μ hA (div_nonneg hs v.sqrt_nonneg))
  rw [div_pow, Real.sq_sqrt hv.le, div_div, mul_comm v] at key
  simpa [Measure.real, ← ENNReal.toReal_mul, neg_div] using
    ENNReal.toReal_le_of_le_ofReal (Real.exp_pos _).le key

/-- **Tails of a function with one-sided weights.** Let `f x ≤ f y + ∑ i with x i ≠ y i, c x i + b`
for all `x` and `y` in a set `K` of full measure. Then
`P (f ≤ a) * P (a + b + s ≤ f) ≤ exp (-s ^ 2 / (4 * v)) + P (v < ∑ i, c x i ^ 2)`. With `a` a median
this bounds the upper tail, and with `a + b + s` a median it bounds the lower tail. -/
theorem measureReal_mul_measureReal_le_add {ι : Type*} [Fintype ι] {α : ι → Type*}
    [∀ i, MeasurableSpace (α i)] [∀ i, DecidableEq (α i)] (μ : ∀ i, Measure (α i))
    [∀ i, IsProbabilityMeasure (μ i)] {f : (∀ i, α i) → ℝ} (hf : AEMeasurable f (Measure.pi μ))
    {c : (∀ i, α i) → ι → ℝ}
    {K : Set (∀ i, α i)} (hK : ∀ᵐ x ∂Measure.pi μ, x ∈ K) {b : ℝ}
    (hle : ∀ x ∈ K, ∀ y ∈ K, f x ≤ f y + ∑ i with x i ≠ y i, c x i + b) (a : ℝ) {s v : ℝ}
    (hs : 0 ≤ s) (hv : 0 < v) :
    (Measure.pi μ).real {x | f x ≤ a} * (Measure.pi μ).real {x | a + b + s ≤ f x} ≤
      Real.exp (-s ^ 2 / (4 * v)) + (Measure.pi μ).real {x | v < ∑ i, c x i ^ 2} := by
  set P := Measure.pi μ
  have hKm : NullMeasurableSet K P := NullMeasurableSet.of_compl (NullMeasurableSet.of_null hK)
  have hA : P.real {x | f x ≤ a} = P.real ({x | f x ≤ a} ∩ K) :=
    measureReal_congr (by filter_upwards [hK] with x hx; simp [hx])
  set B := ({x | a + b + s ≤ f x} ∩ {x | ∑ i, c x i ^ 2 ≤ v}) ∩ K
  have hB : P.real {x | a + b + s ≤ f x} ≤ P.real B + P.real {x | v < ∑ i, c x i ^ 2} := by
    refine le_trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_))
      (measureReal_union_le B {x | v < ∑ i, c x i ^ 2})
    filter_upwards [hK] with x hx hfx
    rcases le_or_gt (∑ i, c x i ^ 2) v with h | h
    · exact .inl ⟨⟨hfx, h⟩, hx⟩
    · exact .inr h
  have key := measureReal_mul_measureReal_le μ (A := {x | f x ≤ a} ∩ K) (B := B) (c := c)
    ((nullMeasurableSet_le hf aemeasurable_const).inter hKm)
    hs hv (fun x hx ↦ hx.1.2) fun x hx y hy ↦ by
      linarith [hle x hx.2 y hy.2, show a + b + s ≤ f x from hx.1.1, show f y ≤ a from hy.1]
  calc _ ≤ P.real ({x | f x ≤ a} ∩ K) * (P.real B + P.real {x | v < ∑ i, c x i ^ 2}) := by
        rw [hA]
        gcongr
    _ ≤ _ := by
        rw [mul_add]
        exact add_le_add key (mul_le_of_le_one_left measureReal_nonneg measureReal_le_one)

end ConvexDistance
