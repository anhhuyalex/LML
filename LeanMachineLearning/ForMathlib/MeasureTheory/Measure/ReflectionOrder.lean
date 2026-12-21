/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Algebra.Order.Group.EvenFunction
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Support
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Group.LIntegral
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Sub

/-!
# Measures on the line and the reflection at the origin

For a measure `ν` on `ℝ` the condition `ν.neg.restrict (Ioi 0) ≤ ν.restrict (Ioi 0)` says that every
set on the positive side has at least the mass of its mirror image.

* `MeasureTheory.integral_pos_of_odd`: then the mean of an odd function that is positive on
  `(0, ∞)` is positive, if the mass of the two sides is different.
* `MeasureTheory.Measure.neg_map_add_restrict_le_of_antitoneOn`: the condition holds for a symmetric
  unimodal law that is moved to the right.
* `MeasureTheory.Measure.map_add_Iio_lt_map_add_Ioi`: a symmetric law with `0` in its support, moved
  to the right, has different masses on the two sides.
* `MeasureTheory.measure_Ici_zero_eq_inv_two`: the mass of `[0, ∞)` for a symmetric law.
-/

@[expose] public section

open Set Topology
open scoped ENNReal

namespace MeasureTheory

/-- **The mean of an odd function has the sign of the side with more mass.** Let `ψ` be odd and
positive on `(0, ∞)`. If `ν` gives to every set on the positive side at least the mass of its mirror
image, and strictly more mass to `(0, ∞)` than to `(-∞, 0)`, then `∫ ψ dν > 0`. -/
theorem integral_pos_of_odd {ν : Measure ℝ} [IsFiniteMeasure ν] {ψ : ℝ → ℝ}
    (hodd : ∀ x, ψ (-x) = -ψ x) (hpos : ∀ x, 0 < x → 0 < ψ x) (hint : Integrable ψ ν)
    (hle : ν.neg.restrict (Ioi 0) ≤ ν.restrict (Ioi 0)) (hlt : ν (Iio 0) < ν (Ioi 0)) :
    0 < ∫ x, ψ x ∂ν := by
  have h0 : ψ 0 = 0 := by simpa [self_eq_neg] using hodd 0
  have hneg : ∫ x in Iio 0, ψ x ∂ν = -∫ x in Ioi 0, ψ x ∂ν.neg := by
    rw [Measure.neg_def, measurableEmbedding_neg.setIntegral_map,
      ← integral_neg]
    simp [hodd]
  have hsplit : ∫ x, ψ x ∂ν = ∫ x in Ioi 0, ψ x ∂ν - ∫ x in Ioi 0, ψ x ∂ν.neg := by
    rw [← integral_add_compl measurableSet_Ioi hint, compl_Ioi, ← Iio_union_right,
      setIntegral_union (by simp) (measurableSet_singleton 0) hint.integrableOn hint.integrableOn,
      hneg]
    simp [h0, sub_eq_add_neg]
  have := isFiniteMeasure_of_le _ hle
  -- the surplus of the mass on the positive side
  set d := ν.restrict (Ioi 0) - ν.neg.restrict (Ioi 0) with hd
  have hadd : ν.neg.restrict (Ioi 0) + d = ν.restrict (Ioi 0) := by
    rw [add_comm, Measure.sub_add_cancel_of_le hle]
  have hi : Integrable ψ (ν.neg.restrict (Ioi 0) + d) := hadd ▸ hint.integrableOn
  rw [hsplit, ← hadd, integral_add_measure hi.left_of_add_measure hi.right_of_add_measure,
    add_sub_cancel_left]
  have hd0 : ∀ᵐ x ∂d, x ∈ Ioi (0 : ℝ) :=
    (Measure.absolutelyContinuous_of_le Measure.sub_le).ae_le (ae_restrict_mem measurableSet_Ioi)
  rw [integral_pos_iff_support_of_nonneg_ae (hd0.mono fun x hx => (hpos x hx).le)
    hi.right_of_add_measure]
  refine lt_of_lt_of_le ?_ (measure_mono fun x (hx : x ∈ Ioi (0 : ℝ)) => (hpos x hx).ne')
  rw [hd, Measure.sub_apply measurableSet_Ioi hle]
  simpa [Measure.neg_def, measurableEmbedding_neg.map_apply] using hlt

/-- **Translates of a symmetric unimodal law.** Let `p` be even and nonincreasing on `[0, ∞)`. Then
the law with the density `p`, moved to the right, gives to every set on the positive side at least
the mass of its mirror image. -/
theorem Measure.neg_map_add_restrict_le_of_antitoneOn {p : ℝ → ℝ≥0∞} (hp : Measurable p)
    (heven : p.Even) (hanti : AntitoneOn p (Ici 0)) {m : ℝ} (hm : 0 ≤ m) :
    (((volume.withDensity p).map (· + m)).neg).restrict (Ioi 0) ≤
      ((volume.withDensity p).map (· + m)).restrict (Ioi 0) := by
  refine Measure.le_iff.2 fun A hA => ?_
  have hB : MeasurableSet (A ∩ Ioi 0) := hA.inter measurableSet_Ioi
  have h1 : (volume.withDensity p).map (· + m) (A ∩ Ioi 0) = ∫⁻ x in A ∩ Ioi 0, p (x - m) := by
    rw [(measurableEmbedding_addRight m).map_apply, withDensity_apply _ (hB.preimage (by fun_prop)),
      ← lintegral_indicator hB, ← lintegral_indicator (hB.preimage (by fun_prop)),
      ← lintegral_add_right_eq_self ((A ∩ Ioi 0).indicator fun x => p (x - m)) m]
    refine lintegral_congr fun x => ?_
    simp only [indicator, add_sub_cancel_right]
    rfl
  have h2 : ((volume.withDensity p).map (· + m)).neg (A ∩ Ioi 0) =
      ∫⁻ x in A ∩ Ioi 0, p (x + m) := by
    rw [Measure.neg_def, Measure.map_map measurable_neg (by fun_prop),
      Measure.map_apply (by fun_prop) hB, withDensity_apply _ (hB.preimage (by fun_prop)),
      ← lintegral_indicator hB, ← lintegral_indicator (hB.preimage (by fun_prop)),
      ← lintegral_neg_eq_self ((A ∩ Ioi 0).indicator fun x => p (x + m)),
      ← lintegral_add_right_eq_self
        (fun x => (A ∩ Ioi 0).indicator (fun x => p (x + m)) (-x)) m]
    refine lintegral_congr fun x => ?_
    simp only [indicator, neg_add_rev, neg_add_cancel_comm, heven.eq]
    rfl
  rw [Measure.restrict_apply hA, Measure.restrict_apply hA, h1, h2]
  refine setLIntegral_mono (by fun_prop) fun x hx => ?_
  have hx0 : 0 < x := hx.2
  rw [← abs_eq_self.2 (by positivity : 0 ≤ x + m)]
  rw [← heven.apply_abs (x - m)]
  exact hanti (mem_Ici.2 (abs_nonneg _)) (mem_Ici.2 (abs_nonneg _))
    (abs_le_abs (by linarith) (by linarith))

/-- A symmetric law with `0` in its support, moved to the right, gives more mass to `(0, ∞)` than to
`(-∞, 0)`. -/
theorem Measure.map_add_Iio_lt_map_add_Ioi {μ : Measure ℝ} [IsFiniteMeasure μ] [μ.IsNegInvariant]
    (h0 : 0 ∈ μ.support) {m : ℝ} (hm : 0 < m) :
    μ.map (· + m) (Iio 0) < μ.map (· + m) (Ioi 0) := by
  have hpos : 0 < μ (Ioo (-m) m) :=
    (Measure.mem_support_iff_forall 0).1 h0 _ (Ioo_mem_nhds (by linarith) hm)
  have hdisj : Disjoint (Ioi m) (Ioo (-m) m) :=
    Set.disjoint_left.2 fun x h h' => lt_asymm (mem_Ioi.1 h) h'.2
  rw [Measure.map_apply (by fun_prop) measurableSet_Iio,
    Measure.map_apply (by fun_prop) measurableSet_Ioi]
  calc μ ((· + m) ⁻¹' Iio 0) = μ (Ioi m) := by
        rw [← Measure.measure_neg μ (Ioi m)]
        congr 1
        ext x
        simp only [mem_preimage, mem_Iio, Set.mem_neg, mem_Ioi]
        constructor <;> intro h <;> linarith
    _ < μ (Ioi m) + μ (Ioo (-m) m) := ENNReal.lt_add_right (measure_ne_top _ _) hpos.ne'
    _ = μ (Ioi m ∪ Ioo (-m) m) := (measure_union hdisj measurableSet_Ioo).symm
    _ ≤ μ ((· + m) ⁻¹' Ioi 0) := measure_mono fun x hx => by
        simp only [mem_preimage, mem_Ioi]
        rcases hx with hx | hx
        · linarith [mem_Ioi.1 hx]
        · linarith [hx.1]

/-- **The tails of a symmetric law agree**: a negation-invariant measure on an ordered additive
group gives `(-∞, -c]` the mass of `[c, ∞)`. -/
theorem Measure.measure_Iic_neg {G : Type*} [MeasurableSpace G] [AddCommGroup G] [PartialOrder G]
    [IsOrderedAddMonoid G] [MeasurableNeg G] (μ : Measure G) [μ.IsNegInvariant] (c : G) :
    μ (Iic (-c)) = μ (Ici c) := by
  rw [← neg_Ici, Measure.measure_neg]

/-- The real-valued form of `Measure.measure_Iic_neg`. -/
theorem Measure.measureReal_Iic_neg {G : Type*} [MeasurableSpace G] [AddCommGroup G]
    [PartialOrder G] [IsOrderedAddMonoid G] [MeasurableNeg G] (μ : Measure G)
    [μ.IsNegInvariant] (c : G) : μ.real (Iic (-c)) = μ.real (Ici c) := by
  rw [measureReal_def, measureReal_def, Measure.measure_Iic_neg]

/-- A symmetric law without an atom at `0` gives the mass `1 / 2` to `[0, ∞)`. -/
theorem measure_Ici_zero_eq_inv_two {μ : Measure ℝ} [IsProbabilityMeasure μ] [μ.IsNegInvariant]
    (h0 : μ {0} = 0) : μ (Ici 0) = 2⁻¹ := by
  have h1 : μ (Iio 0) = μ (Ici 0) := by
    rw [← Ioi_union_left, measure_congr (union_ae_eq_left_of_ae_eq_empty (ae_eq_empty.2 h0)),
      ← Measure.measure_neg μ (Ioi 0)]
    simp
  have h2 := measure_add_measure_compl (μ := μ) (measurableSet_Ici (a := (0 : ℝ)))
  rw [compl_Ici, h1, ← two_mul, measure_univ] at h2
  exact ENNReal.eq_inv_of_mul_eq_one_left (by rwa [mul_comm])

end MeasureTheory
