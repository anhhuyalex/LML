/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.TiltedBound
import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaFieldSteinFirstMoment
import LeanMachineLearning.ForMathlib.Algebra.Order.Ring.AbsMul
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.BoundedTilted
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.StandardVector.GaussianCoord
public import Mathlib.MeasureTheory.Measure.Tilted

/-!
# Gaussian integration by parts for a field linear in Gaussian coordinates

Let `c i`, for `i` in a finite set, be standard Gaussian coordinates of a disorder law `P`, and let
`S = ∑ i, c i w i` be a field on a configuration space that is linear in them. If the energy of a
Gibbs measure moves with slope `w i u'(S)` along the coordinate `c i`, as for an energy term
`u(S)`, then Stein's identity in each coordinate gives
`𝔼⟨S u'(S)⟩ = 𝔼[⟨|w|² (u''(S) + u'(S)²)⟩ - ∑ i, ⟨w i u'(S)⟩²]`.

For the Ising perceptron, `S` is the field `b_a(σ) = N^{-1/2} ∑ i g_{a i} σ_i` of one pattern and
`w i σ = N^{-1/2} σ_i`. Then `|w|² = 1` and `∑ i, ⟨w i u'(S)⟩²` is the two-replica average of
`R₁₂ u'(S(σ¹)) u'(S(σ²))`, which is the identity behind (6.14) of OpenAI's paper.

## Main declarations

* `ProbabilityTheory.integral_integral_tilted_field_mul_deriv_eq`: the identity, for any finite
  base measure and any disorder law with standard Gaussian coordinates.
* `ProbabilityTheory.integrable_integral_tilted_field_mul`: the left side is integrable.
* `ProbabilityTheory.integral_sum_mul_mul_eq_sum_mul_integral`: averaging is linear in the
  coefficients of the field.

## References

* OpenAI, *The free energy of the Ising random perceptron*, 2026, proof of Proposition 6.2.
-/

@[expose] public section

open MeasureTheory Function Finset

namespace ProbabilityTheory

variable {Ω α ι : Type*} [MeasurableSpace Ω] [MeasurableSpace α] [Fintype ι]

/-- The Gibbs average of a bounded jointly measurable observable is measurable in the disorder and
bounded by the same constant. -/
private theorem aestronglyMeasurable_integral_tilted_and_norm_le {μ : Measure α} {P : Measure Ω}
    {E Y : Ω → α → ℝ} (hE : Measurable (uncurry E)) (hY : Measurable (uncurry Y)) {C : ℝ}
    (hYb : ∀ ω a, |Y ω a| ≤ C) :
    AEStronglyMeasurable (fun ω => ∫ a, Y ω a ∂μ.tilted (E ω)) P ∧
      ∀ ω, ‖∫ a, Y ω a ∂μ.tilted (E ω)‖ ≤ |C| :=
  ⟨(measurable_integral_tilted_dep hE hY).aestronglyMeasurable, fun ω =>
    (Real.norm_eq_abs _).trans_le (abs_integral_tilted_le_of_forall_abs_le (abs_nonneg C)
      fun a => (hYb ω a).trans (le_abs_self C))⟩

/-- Against a bounded observable `Y`, the average of a field `∑ i, c i * w i` with bounded
measurable `w i` is `∑ i, c i * ∫ w i * Y`. -/
theorem integral_sum_mul_mul_eq_sum_mul_integral {ν : Measure α} [IsFiniteMeasure ν]
    (c : ι → ℝ) {w : ι → α → ℝ} (hw : ∀ i, Measurable (w i)) {W : ℝ} (hwb : ∀ i a, |w i a| ≤ W)
    {Y : α → ℝ} (hY : AEStronglyMeasurable Y ν) {C : ℝ} (hYb : ∀ a, |Y a| ≤ C) :
    ∫ a, (∑ i, c i * w i a) * Y a ∂ν = ∑ i, c i * ∫ a, w i a * Y a ∂ν := by
  simp_rw [Finset.sum_mul, mul_assoc]
  rw [integral_finsetSum (μ := ν) (f := fun i a => c i * (w i a * Y a)) _ fun i _ =>
    (Integrable.of_bound ((hw i).aestronglyMeasurable.mul hY) _ (ae_of_all _ fun a =>
      (Real.norm_eq_abs _).trans_le (abs_mul_le_mul_of_abs_le (hwb i a) (hYb a)))).const_mul _]
  exact Finset.sum_congr rfl fun i _ => integral_const_mul _ _

/-- The Gibbs average `⟨S Y⟩` of a field `S = ∑ i, c i w i` with integrable coefficients and
bounded `w i`, against a bounded jointly measurable observable `Y`, is integrable in the
disorder. No finiteness of `μ` or `P` is needed. -/
theorem integrable_integral_tilted_field_mul {μ : Measure α} {P : Measure Ω} {c : ι → Ω → ℝ}
    (hc : ∀ i, Integrable (c i) P)
    {E S Y : Ω → α → ℝ} (hE : Measurable (uncurry E)) (hY : Measurable (uncurry Y)) {C : ℝ}
    (hYb : ∀ ω a, |Y ω a| ≤ C) {w : ι → α → ℝ} (hw : ∀ i, Measurable (w i)) {W : ℝ}
    (hwb : ∀ i a, |w i a| ≤ W) (hSw : ∀ ω a, S ω a = ∑ i, c i ω * w i a) :
    Integrable (fun ω => ∫ a, S ω a * Y ω a ∂μ.tilted (E ω)) P := by
  simp_rw [hSw]
  refine (integrable_finsetSum _ fun i _ => ?_).congr (ae_of_all _ fun ω =>
    (integral_sum_mul_mul_eq_sum_mul_integral (fun i => c i ω) hw hwb
      hY.of_uncurry_left.aestronglyMeasurable (hYb ω)).symm)
  have h := aestronglyMeasurable_integral_tilted_and_norm_le (μ := μ) (P := P) hE
    (Y := fun ω a => w i a * Y ω a)
    (((hw i).comp measurable_snd).mul hY) fun ω a => abs_mul_le_mul_of_abs_le (hwb i a) (hYb ω a)
  exact (hc i).mul_bdd h.1 (ae_of_all _ h.2)

/-- **Stein's identity for a field linear in Gaussian coordinates.** Let `c i` be standard Gaussian
coordinates of `P` along the lines `upd i ω ·`, let `S ω a = ∑ i, c i ω * w i a` with bounded
`w i`, and let the energy `E` move with slope `w i a * u'(S)` along `c i`, where `u'` has a bounded
derivative `u''`. If the partition function is finite, then
`𝔼⟨S u'(S)⟩ = 𝔼[⟨(∑ i, (w i)²) (u''(S) + u'(S)²)⟩ - ∑ i, ⟨w i u'(S)⟩²]`. -/
theorem integral_integral_tilted_field_mul_deriv_eq {μ : Measure α} [NeZero μ]
    {P : Measure Ω} [IsFiniteMeasure P] {c : ι → Ω → ℝ} {upd : ι → Ω → ℝ → Ω}
    (hP : ∀ i, IsStdGaussianCoord P (c i) (upd i)) (hc : ∀ i, Integrable (c i) P)
    (hupd : ∀ i ω, upd i ω (c i ω) = ω) {E S : Ω → α → ℝ} (hE : Measurable (uncurry E))
    (hS : Measurable (uncurry S)) (hexp : ∀ ω, Integrable (fun a => Real.exp (E ω a)) μ)
    {w : ι → α → ℝ} (hw : ∀ i, Measurable (w i)) {W : ℝ} (hwb : ∀ i a, |w i a| ≤ W)
    (hSw : ∀ ω a, S ω a = ∑ i, c i ω * w i a) {u' u'' : ℝ → ℝ} (hu' : Measurable u')
    (hu'' : Measurable u'') {D₁ D₂ : ℝ} (hu'b : ∀ x, |u' x| ≤ D₁) (hu''b : ∀ x, |u'' x| ≤ D₂)
    (hu : ∀ x, HasDerivAt u' (u'' x) x)
    (hSd : ∀ i ω a r, HasDerivAt (fun q => S (upd i ω q) a) (w i a) r)
    (hEd : ∀ i ω a r, HasDerivAt (fun q => E (upd i ω q) a) (w i a * u' (S (upd i ω r) a)) r) :
    ∫ ω, ∫ a, S ω a * u' (S ω a) ∂μ.tilted (E ω) ∂P =
      ∫ ω, ((∫ a, (∑ i, w i a ^ 2) * (u'' (S ω a) + u' (S ω a) ^ 2) ∂μ.tilted (E ω)) -
        ∑ i, (∫ a, w i a * u' (S ω a) ∂μ.tilted (E ω)) ^ 2) ∂P := by
  -- one Gaussian coordinate at a time
  have hstein (i : ι) := (hP i).integral_mul_integral_tilted_mul (μ := μ) (hc i) (hupd i) hE
    (v₁ := fun ω a => u' (S ω a)) (v₂ := fun ω a => u'' (S ω a)) (b := w i) (β := w i)
    (hu'.comp hS) (hu''.comp hS) (hw i) (hw i) hexp (fun _ _ => hu'b _) (fun _ _ => hu''b _)
    (hwb i) (hwb i) (hEd i)
    (fun ω a r => by
      have h := (hu (S (upd i ω r) a)).comp r (hSd i ω a r)
      rw [mul_comm] at h
      exact h)
  have hA (i : ι) := aestronglyMeasurable_integral_tilted_and_norm_le (μ := μ) (P := P) hE
    (Y := fun ω a => w i a * u' (S ω a))
    (((hw i).comp measurable_snd).mul (hu'.comp hS)) (C := W * D₁)
    fun ω a => abs_mul_le_mul_of_abs_le (hwb i a) (hu'b _)
  have hB (i : ι) := aestronglyMeasurable_integral_tilted_and_norm_le (μ := μ) (P := P) hE
    (Y := fun ω a => w i a * w i a * (u'' (S ω a) + u' (S ω a) * u' (S ω a)))
    ((((hw i).comp measurable_snd).mul ((hw i).comp measurable_snd)).mul
      ((hu''.comp hS).add ((hu'.comp hS).mul (hu'.comp hS)))) (C := W * W * (D₂ + D₁ * D₁))
    fun ω a => abs_mul_le_mul_of_abs_le (abs_mul_le_mul_of_abs_le (hwb i a) (hwb i a))
      ((abs_add_le _ _).trans (add_le_add (hu''b _) (abs_mul_le_mul_of_abs_le (hu'b _) (hu'b _))))
  -- the field is linear in the coordinates
  have hL (ω : Ω) : ∫ a, S ω a * u' (S ω a) ∂μ.tilted (E ω) =
      ∑ i, c i ω * ∫ a, w i a * u' (S ω a) ∂μ.tilted (E ω) := by
    have h := integral_sum_mul_mul_eq_sum_mul_integral (ν := μ.tilted (E ω)) (fun i => c i ω) hw
      hwb (hu'.comp (hS.of_uncurry_left (x := ω))).aestronglyMeasurable fun _ => hu'b _
    simp_rw [← hSw] at h
    exact h
  rw [integral_congr_ae (ae_of_all _ hL), integral_finsetSum _ fun i _ =>
    (hc i).mul_bdd (hA i).1 (ae_of_all _ (hA i).2)]
  simp_rw [hstein]
  have hint (i : ι) : Integrable (fun ω => (∫ a, w i a * w i a * (u'' (S ω a) +
      u' (S ω a) * u' (S ω a)) ∂μ.tilted (E ω)) - (∫ a, w i a * u' (S ω a) ∂μ.tilted (E ω)) *
      ∫ a, w i a * u' (S ω a) ∂μ.tilted (E ω)) P :=
    Integrable.of_bound ((hB i).1.sub ((hA i).1.mul (hA i).1)) _ (ae_of_all _ fun ω =>
      (norm_sub_le _ _).trans (add_le_add ((hB i).2 ω) ((norm_mul_le _ _).trans
        (mul_le_mul ((hA i).2 ω) ((hA i).2 ω) (norm_nonneg _) (abs_nonneg _)))))
  rw [← integral_finsetSum _ fun i _ => hint i]
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  dsimp only
  rw [Finset.sum_sub_distrib, ← integral_finsetSum (μ := μ.tilted (E ω))
    (f := fun i a => w i a * w i a * (u'' (S ω a) + u' (S ω a) * u' (S ω a))) _ fun i _ =>
      Integrable.of_bound (((hw i).mul (hw i)).mul ((hu''.comp hS.of_uncurry_left).add
        ((hu'.comp hS.of_uncurry_left).mul (hu'.comp hS.of_uncurry_left)))).aestronglyMeasurable
        _ (ae_of_all _ fun a => (Real.norm_eq_abs _).trans_le (abs_mul_le_mul_of_abs_le
          (abs_mul_le_mul_of_abs_le (hwb i a) (hwb i a)) ((abs_add_le _ _).trans
            (add_le_add (hu''b _) (abs_mul_le_mul_of_abs_le (hu'b _) (hu'b _))))))]
  simp_rw [sq, Finset.sum_mul]

end ProbabilityTheory
