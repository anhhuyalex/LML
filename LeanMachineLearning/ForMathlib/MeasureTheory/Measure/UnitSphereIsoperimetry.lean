/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.HaarToSphere
import LeanMachineLearning.ForMathlib.Analysis.Convex.PrekopaLeindler

/-!
# Isoperimetry on the unit sphere of a uniformly convex space

Let `E` be a real normed space of dimension `n`. The measure `μ.toSphere` of a set `A` of the unit
sphere is proportional to the volume of the cone over `A` with its apex at the origin. If two sets
of the sphere have a large distance, then the midpoints of the two cones are in a smaller ball, and
the Brunn--Minkowski inequality bounds the product of the two measures.

## Main results

* `MeasureTheory.norm_half_smul_add_le`: midpoints of points in two cones.
* `MeasureTheory.measure_mul_measure_le_sq_measure_half_smul_add`: the Brunn--Minkowski inequality
  for midpoints.
* `MeasureTheory.toSphere_real_mul_toSphere_real_le`: two sets with a large distance.
* `MeasureTheory.toSphere_real_mul_toSphere_real_compl_thickening_le`: concentration.

## References

* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities*, Oxford University Press
  (2013), Section 7.2 and Exercise 7.10.
* G. Schechtman, *Concentration, results and applications*, Handbook of the Geometry of Banach
  Spaces 2 (2003).
-/

open Metric Module Real Set
open scoped Pointwise

public section

namespace MeasureTheory
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- If two points of the unit sphere have distance at least `ε`, then the midpoint of two
points on the segments from the origin to them has norm at most `1 - d`. -/
theorem norm_half_smul_add_le {ε d : ℝ}
    (hd : ∀ x y : E, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → ε / 2 ≤ ‖x - y‖ → ‖(1 / 2 : ℝ) • (x + y)‖ ≤ 1 - d)
    {u v : E} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : ε ≤ ‖u - v‖) {a b : ℝ} (ha : a ∈ Ioo 0 1)
    (hb : b ∈ Ioo 0 1) : ‖(1 / 2 : ℝ) • (a • u + b • v)‖ ≤ 1 - d := by
  wlog hab : b ≤ a generalizing a b u v
  · rw [add_comm]
    exact this hv hu (by rwa [norm_sub_rev]) hb ha (le_of_not_ge hab)
  have hc0 : 0 ≤ b / a := div_nonneg hb.1.le ha.1.le
  have hc1 : b / a ≤ 1 := (div_le_one ha.1).2 hab
  have h1 : ‖(b / a) • v‖ = b / a := by rw [norm_smul, hv, mul_one, norm_eq_abs, abs_of_nonneg hc0]
  have h2 : ε / 2 ≤ ‖u - (b / a) • v‖ := by
    have h3 : ‖u - v‖ ≤ ‖u - (b / a) • v‖ + ‖(b / a) • v - v‖ :=
      norm_sub_le_norm_sub_add_norm_sub ..
    have h4 : ‖(b / a) • v - v‖ = 1 - b / a := by
      have : (b / a) • v - v = (b / a - 1) • v := by rw [sub_smul, one_smul]
      rw [this, norm_smul, hv, mul_one]
      rw [norm_eq_abs, abs_sub_comm, abs_of_nonneg (by linarith)]
    have h5 := norm_sub_norm_le u ((b / a) • v)
    rw [hu, h1] at h5
    linarith
  have h3 := hd u ((b / a) • v) hu.le (h1.trans_le hc1) h2
  have h4 : (1 / 2 : ℝ) • (a • u + b • v) = a • (1 / 2 : ℝ) • (u + (b / a) • v) := by
    rw [smul_comm a, smul_add a, smul_smul a, mul_div_cancel₀ _ ha.1.ne']
  rw [h4, norm_smul, norm_eq_abs, abs_of_pos ha.1]
  exact (mul_le_of_le_one_left (norm_nonneg _) ha.2.le).trans h3

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (μ : Measure E)
  [μ.IsAddHaarMeasure]

omit [FiniteDimensional ℝ E] in
/-- The open cone over a measurable set of the unit sphere is measurable. -/
theorem measurableSet_Ioo_smul_image_sphere {C : Set (sphere (0 : E) 1)} (hC : MeasurableSet C) :
    MeasurableSet (Ioo (0 : ℝ) 1 • ((↑) '' C : Set E)) := by
  have h3 : (Ioo (0 : ℝ) 1 • ((↑) '' C : Set E)) =
      (Subtype.val ∘ (homeomorphUnitSphereProd E).symm) '' (C ×ˢ Iio ⟨1, mem_Ioi.2 one_pos⟩) := by
    have h4 : Ioo (0 : ℝ) 1 = ((↑) : Ioi (0 : ℝ) → ℝ) '' Iio ⟨1, mem_Ioi.2 one_pos⟩ :=
      (image_subtype_val_Ioi_Iio (⟨1, mem_Ioi.2 one_pos⟩ : Ioi (0 : ℝ))).symm
    simp only [← image2_smul, h4, image2_image_left, image2_image_right]
    rw [image2_swap, ← image_prod]
    rfl
  rw [h3]
  exact ((MeasurableEmbedding.subtypeVal (measurableSet_singleton _).compl).comp
    (Homeomorph.measurableEmbedding _)).measurableSet_image.2 (hC.prod measurableSet_Iio)

/-- **Isoperimetry on the unit sphere of a normed space.** Let the midpoint of two points of the
unit ball with a distance of at least `ε / 2` have norm at most `1 - d`. For sets `A` and `B` of the
unit sphere with a distance of at least `ε`, the product of their probabilities for the cone measure
is at most `(1 - d) ^ (2 n)`, where `n` is the dimension. -/
theorem toSphere_real_mul_toSphere_real_le {ε d : ℝ}
    (hd : ∀ x y : E, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → ε / 2 ≤ ‖x - y‖ → ‖(1 / 2 : ℝ) • (x + y)‖ ≤ 1 - d)
    {A B : Set (sphere (0 : E) 1)} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hAB : ∀ u ∈ A, ∀ v ∈ B, ε ≤ dist u v) :
    μ.toSphere.real A * μ.toSphere.real B ≤
      (1 - d) ^ (2 * finrank ℝ E) * μ.toSphere.real univ ^ 2 := by
  rcases A.eq_empty_or_nonempty with rfl | ⟨u₀, hu₀⟩
  · simp only [measureReal_empty, zero_mul]
    exact mul_nonneg ((even_two_mul _).pow_nonneg _) (sq_nonneg _)
  rcases B.eq_empty_or_nonempty with rfl | ⟨v₀, hv₀⟩
  · simp only [measureReal_empty, mul_zero]
    exact mul_nonneg ((even_two_mul _).pow_nonneg _) (sq_nonneg _)
  have hmid : ∀ u ∈ A, ∀ v ∈ B, ∀ a ∈ Ioo (0 : ℝ) 1, ∀ b ∈ Ioo (0 : ℝ) 1,
      ‖(1 / 2 : ℝ) • (a • (u : E) + b • (v : E))‖ ≤ 1 - d := fun u hu v hv a ha b hb ↦
    norm_half_smul_add_le hd (norm_eq_of_mem_sphere u) (norm_eq_of_mem_sphere v)
      (by simpa [Subtype.dist_eq, dist_eq_norm] using hAB u hu v hv) ha hb
  have h2 : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  have h1d : 0 ≤ 1 - d := (norm_nonneg _).trans (hmid u₀ hu₀ v₀ hv₀ _ h2 _ h2)
  have h5 := measure_mul_measure_le_sq_of_half_smul_add_mem μ (C := closedBall 0 (1 - d))
    (measurableSet_Ioo_smul_image_sphere hA) (measurableSet_Ioo_smul_image_sphere hB) ?_
  swap
  · rintro _ ⟨a, ha, _, ⟨u, hu, rfl⟩, rfl⟩ _ ⟨b, hb, _, ⟨v, hv, rfl⟩, rfl⟩
    exact mem_closedBall_zero_iff.2 (hmid u hu v hv a ha b hb)
  rw [Measure.addHaar_closedBall μ 0 h1d] at h5
  have h6 : μ.real (Ioo (0 : ℝ) 1 • ((↑) '' A : Set E)) *
      μ.real (Ioo (0 : ℝ) 1 • ((↑) '' B : Set E)) ≤
      ((1 - d) ^ finrank ℝ E * μ.real (ball 0 1)) ^ 2 := by
    have hb0 : μ (ball (0 : E) 1) ≠ ⊤ := measure_ball_lt_top.ne
    have h := ENNReal.toReal_mono (by finiteness) h5
    simpa [measureReal_def, ENNReal.toReal_mul, h1d] using h
  have h7 (C : Set (sphere (0 : E) 1)) (hC : MeasurableSet C) :
      μ.toSphere.real C = finrank ℝ E * μ.real (Ioo (0 : ℝ) 1 • ((↑) '' C : Set E)) := by
    simp only [measureReal_def, Measure.toSphere_apply' μ hC, ENNReal.toReal_mul,
      ENNReal.toReal_natCast]
  rw [h7 A hA, h7 B hB, Measure.toSphere_real_apply_univ, mul_mul_mul_comm]
  refine (mul_le_mul_of_nonneg_left h6 (by positivity)).trans_eq ?_
  ring

/-- **Concentration on the unit sphere of a normed space.** Let the midpoint of two points of the
unit ball with a distance of at least `t / 2` have norm at most `1 - d`; the largest such number `d`
is the modulus of convexity at `t / 2`. For the cone measure on the sphere, normalized to a
probability measure, `P (A) P ({x | dist (x, A) ≥ t}) ≤ exp (-2 n d)`, where `n` is the dimension.
-/
theorem toSphere_real_mul_toSphere_real_compl_thickening_le {t d : ℝ}
    (hd : ∀ x y : E, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → t / 2 ≤ ‖x - y‖ → ‖(1 / 2 : ℝ) • (x + y)‖ ≤ 1 - d)
    {A : Set (sphere (0 : E) 1)} (hA : MeasurableSet A) :
    μ.toSphere.real A * μ.toSphere.real (thickening t A)ᶜ ≤
      exp (-(2 * finrank ℝ E * d)) * μ.toSphere.real univ ^ 2 := by
  have hdist : ∀ u ∈ A, ∀ v ∈ (thickening t A)ᶜ, t ≤ dist u v := fun u hu v hv ↦
    not_lt.1 fun h ↦ hv (mem_thickening_iff.2 ⟨u, hu, by rwa [dist_comm]⟩)
  rcases A.eq_empty_or_nonempty with rfl | ⟨u, hu⟩
  · simp only [measureReal_empty, zero_mul]
    positivity
  rcases (thickening t A)ᶜ.eq_empty_or_nonempty with h0 | ⟨v, hv⟩
  · simp only [h0, measureReal_empty, mul_zero]
    positivity
  have h2 : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  have h1 : 0 ≤ 1 - d := (norm_nonneg _).trans (norm_half_smul_add_le hd (norm_eq_of_mem_sphere u)
    (norm_eq_of_mem_sphere v) (by simpa [Subtype.dist_eq, dist_eq_norm] using hdist u hu v hv)
    h2 h2)
  refine (toSphere_real_mul_toSphere_real_le μ hd hA isOpen_thickening.measurableSet.compl
    hdist).trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
  calc (1 - d) ^ (2 * finrank ℝ E) ≤ exp (-d) ^ (2 * finrank ℝ E) := by
        gcongr
        exact one_sub_le_exp_neg d
    _ = _ := by
        rw [← exp_natCast_mul]
        push_cast
        ring_nf
end MeasureTheory
