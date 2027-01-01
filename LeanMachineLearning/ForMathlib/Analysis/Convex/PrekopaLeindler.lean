/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import TauCeti.MeasureTheory.Integral.PrekopaLeindler.Basic

/-!
# The Prékopa--Leindler and Brunn--Minkowski inequalities

For `0 ≤ s ≤ 1` and functions `U, V, W ≥ 0`, `W` a.e.-measurable, with
`U x ^ s * V y ^ (1 - s) ≤ W (s • x + (1 - s) • y)` for all `x, y`, one has
`(∫ U) ^ s * (∫ V) ^ (1 - s) ≤ ∫ W` (Talagrand, *Spin Glasses*, Vol. I, Theorem 3.1.3).
The integrals are lower Lebesgue integrals, so no integrability is assumed.

Tau Ceti proves the inequality for Lebesgue measure on `ι → ℝ`
(`TauCeti.hasPrekopaLeindler_volume_pi`). Its version for Haar measures assumes a normed space;
here a basis and the uniqueness of Haar measures give it on every finite-dimensional real
topological vector space.

## Main declarations

* `MeasureTheory.lintegral_prekopa_leindler_addHaar`: the inequality for any additive Haar
  measure on any finite-dimensional real topological vector space.
* `MeasureTheory.measure_rpow_mul_measure_rpow_le`: the multiplicative Brunn--Minkowski
  inequality, `μ A ^ s * μ B ^ (1 - s) ≤ μ C` whenever `s • A + (1 - s) • B ⊆ C`.
-/

@[expose] public section

open Set
open scoped ENNReal

namespace MeasureTheory

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [ContinuousSMul ℝ E] [T2Space E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [μ.IsAddHaarMeasure]

/-- **Prékopa--Leindler inequality** for an additive Haar measure on a finite-dimensional real
topological vector space (Talagrand, Theorem 3.1.3, Eqs. (3.11)--(3.12)). In Lean the endpoints
`s = 0, 1` are allowed (where the claim is the monotonicity of the integral), and only `W` needs
to be a.e.-measurable: `U` and `V` are replaced by measurable minorants with the same lower
integral. -/
theorem lintegral_prekopa_leindler_addHaar {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    {U V W : E → ℝ≥0∞} (hW : AEMeasurable W μ)
    (h : ∀ x y, U x ^ s * V y ^ (1 - s) ≤ W (s • x + (1 - s) • y)) :
    (∫⁻ x, U x ∂μ) ^ s * (∫⁻ y, V y ∂μ) ^ (1 - s) ≤ ∫⁻ z, W z ∂μ := by
  have h0 : 0 ≤ 1 - s := sub_nonneg.2 hs1
  have h1 : 1 - s ≤ 1 := sub_le_self 1 hs0
  let L := (Module.finBasis ℝ E).equivFunL
  have : LocallyCompactSpace E := L.toHomeomorph.isClosedEmbedding.locallyCompactSpace
  have : SecondCountableTopology E := L.toHomeomorph.secondCountableTopology
  have : (Measure.map L.symm volume).IsAddHaarMeasure :=
    L.symm.toAddEquiv.isAddHaarMeasure_map volume L.symm.continuous L.continuous
  have hμ : μ.HasPrekopaLeindler (1 - s) := by
    rw [Measure.isAddLeftInvariant_eq_smul μ (Measure.map L.symm volume)]
    exact ((TauCeti.hasPrekopaLeindler_volume_pi _ h0 h1).map L.symm
      (L.symm.continuous.measurable.measurePreserving _) fun x y => by
        rw [map_add, map_smul, map_smul]).smul h0 h1 _
  simpa only [sub_sub_cancel] using
    hμ.lintegral h0 h1 hW (f := U) (g := V) (by simpa only [sub_sub_cancel] using h)

/-- **Multiplicative Brunn--Minkowski inequality** (Talagrand, Eq. (3.13)):
`μ A ^ s * μ B ^ (1 - s) ≤ μ C` whenever `s • a + (1 - s) • b ∈ C` for `a ∈ A`, `b ∈ B`.
The set `C` need not be measurable. -/
theorem measure_rpow_mul_measure_rpow_le {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) {A B C : Set E}
    (hA : MeasurableSet A) (hB : MeasurableSet B)
    (h : ∀ a ∈ A, ∀ b ∈ B, s • a + (1 - s) • b ∈ C) :
    μ A ^ s * μ B ^ (1 - s) ≤ μ C := by
  have h1s : 0 < 1 - s := sub_pos.2 hs1
  have hC := measurableSet_toMeasurable μ C
  have key := lintegral_prekopa_leindler_addHaar μ hs0.le hs1.le (U := A.indicator 1)
    (V := B.indicator 1) (W := (toMeasurable μ C).indicator 1)
    (measurable_one.indicator hC).aemeasurable fun x y => by
      by_cases hx : x ∈ A
      · by_cases hy : y ∈ B
        · simp [hx, hy, indicator_of_mem (subset_toMeasurable μ C (h x hx y hy))]
        · simp [hy, ENNReal.zero_rpow_of_pos h1s]
      · simp [hx, ENNReal.zero_rpow_of_pos hs0]
  rwa [lintegral_indicator_one hA, lintegral_indicator_one hB, lintegral_indicator_one hC,
    measure_toMeasurable] at key

/-- **The Brunn--Minkowski inequality for midpoints**: if `C` contains all midpoints of a point of
`A` and a point of `B`, then `μ A * μ B ≤ μ C ^ 2`. The set `C` need not be measurable. -/
theorem measure_mul_measure_le_sq_of_half_smul_add_mem {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [T2Space E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (μ : Measure E)
    [μ.IsAddHaarMeasure] {A B C : Set E} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (h : ∀ a ∈ A, ∀ b ∈ B, (1 / 2 : ℝ) • (a + b) ∈ C) : μ A * μ B ≤ μ C ^ 2 := by
  have h1 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  have h2 := measure_rpow_mul_measure_rpow_le μ (s := 1 / 2) (C := C) (by norm_num) (by norm_num)
    hA hB fun a ha b hb ↦ by rw [h1, ← smul_add]; exact h a ha b hb
  rw [h1, ← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)] at h2
  refine Eq.trans_le ?_ (pow_le_pow_left h2 2)
  rw [← ENNReal.rpow_mul_natCast]
  norm_num

end MeasureTheory
