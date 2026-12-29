/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Probability.Moments.LogConcave.ConcaveTilt
import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaEquivariance
import LeanMachineLearning.ForMathlib.Analysis.Convex.LogConcaveMarginal
public import Mathlib.Analysis.Convex.Continuous
import LeanMachineLearning.ForMathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Tilted
public import Mathlib.Probability.Distributions.Gaussian.Real
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.TiltedPi

/-!
# A Gaussian tilted by a concave function has variance of the Gaussian order

For `U` concave and `F` Lipschitz for the Euclidean norm, the product of centered Gaussians of
variance `w` tilted by `exp U` satisfies `Var F ≤ w A²`
(`integral_sub_integral_sq_tilted_pi_gaussianReal_le_mul`; for an iterated product over sites and
replicas, `integral_sub_integral_sq_tilted_pi_pi_gaussianReal_le_mul`), and hence
`Var F ≤ 64 w A²` (`integral_sub_integral_sq_tilted_pi_gaussianReal_le`, the weaker form that
Maurey's inequality (3.17) gives). The proof identifies the Gaussian product with Lebesgue measure
tilted by `-‖x‖² / (2 w)` (`pi_gaussianReal_zero_eq_volume_tilted`), moves to `EuclideanSpace` and
applies the Brascamp--Lieb (Poincaré) inequality for strongly log-concave tilts of Haar measure
(`ConcaveOn.memLp_and_variance_tilted_le`, in `ConcaveTilt.lean`) with `κ = 1 / (2 w)`. No
integrability of `exp U` is assumed: if it fails, the tilted measure is zero.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace MeasureTheory

variable {J : Type*} [Fintype J]

/-- **A product of centered Gaussians is Lebesgue measure tilted by a quadratic.** -/
theorem pi_gaussianReal_zero_eq_volume_tilted {w : ℝ≥0} (hw : w ≠ 0) :
    (Measure.pi fun _ : J => gaussianReal 0 w) =
      (volume : Measure (J → ℝ)).tilted fun x => -(∑ j, x j ^ 2) / (2 * w) := by
  have hw' : (0 : ℝ) < w := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hw)
  have h1 : (volume : Measure ℝ).tilted (fun x => 0 * x - (w : ℝ)⁻¹ * x ^ 2 / 2) =
      gaussianReal 0 w := by
    rw [volume_tilted_mul_sub_mul_sq_eq_gaussianReal (inv_pos.2 hw')]
    simp [Real.toNNReal_coe]
  have h2 := pi_tilted_eq_tilted_pi (ι := J) (μ := (volume : Measure ℝ))
    (E := fun x => 0 * x - (w : ℝ)⁻¹ * x ^ 2 / 2)
  simp only [h1] at h2
  rw [h2, volume_pi]
  congr 1
  funext x
  simp only [zero_mul, zero_sub, Finset.sum_neg_distrib, ← Finset.sum_div, ← Finset.mul_sum]
  field_simp

/-- **A Gaussian tilted by a concave function has variance at most that of the Gaussian
(Brascamp--Lieb).** If `U` is concave, `F` is `A`-Lipschitz for the Euclidean norm, and `G` is the
product of centered Gaussians of variance `w` tilted by `exp U`, then `Var_G F ≤ w A²`. -/
theorem integral_sub_integral_sq_tilted_pi_gaussianReal_le_mul {w : ℝ≥0} (hw : w ≠ 0)
    {U : (J → ℝ) → ℝ} (hU : ConcaveOn ℝ Set.univ U) {F : (J → ℝ) → ℝ} {A : ℝ} (hA : 0 ≤ A)
    (hF : ∀ x y, |F x - F y| ≤ A * Real.sqrt (∑ j, (x j - y j) ^ 2)) :
    Integrable (fun x => (F x - ∫ y, F y ∂(Measure.pi fun _ : J => gaussianReal 0 w).tilted U) ^ 2)
        ((Measure.pi fun _ : J => gaussianReal 0 w).tilted U) ∧
      ∫ x, (F x - ∫ y, F y ∂(Measure.pi fun _ : J => gaussianReal 0 w).tilted U) ^ 2
          ∂(Measure.pi fun _ : J => gaussianReal 0 w).tilted U ≤ w * A ^ 2 := by
  set P : Measure (J → ℝ) := Measure.pi fun _ : J => gaussianReal 0 w with hPdef
  set q : (J → ℝ) → ℝ := fun x => -(∑ j, x j ^ 2) / (2 * w) with hq
  have hP : P = (volume : Measure (J → ℝ)).tilted q := pi_gaussianReal_zero_eq_volume_tilted hw
  have hqi : Integrable (fun x => Real.exp (q x)) (volume : Measure (J → ℝ)) := by
    by_contra h
    have := hP.trans (tilted_of_not_integrable h)
    have h1 : P Set.univ = 1 := measure_univ
    rw [this] at h1
    simp at h1
  set ψ : (J → ℝ) ≃ᵐ EuclideanSpace ℝ J := MeasurableEquiv.toLp 2 (J → ℝ) with hψdef
  have hψ : MeasurePreserving ψ volume volume := PiLp.volume_preserving_toLp J
  have hGU : P.tilted U = (volume : Measure (J → ℝ)).tilted (q + U) := by
    rw [hP]; exact tilted_tilted hqi U
  set g : EuclideanSpace ℝ J → ℝ := (q + U) ∘ ψ.symm with hg
  have hmap : (P.tilted U).map ψ = (volume : Measure (EuclideanSpace ℝ J)).tilted g := by
    rw [hGU]; exact map_tilted_measurableEquiv ψ hψ
  have hgz : ∀ z : EuclideanSpace ℝ J, g z + (1 / (2 * (w : ℝ))) * ‖z‖ ^ 2 = U z.ofLp := fun z => by
    simp only [hg, hq, Function.comp_apply, Pi.add_apply]
    rw [EuclideanSpace.norm_sq_eq, show ψ.symm z = z.ofLp from rfl]
    simp only [Real.norm_eq_abs, sq_abs]
    field_simp
    ring
  have hconc : ConcaveOn ℝ Set.univ fun z : EuclideanSpace ℝ J =>
      g z + (1 / (2 * (w : ℝ))) * ‖z‖ ^ 2 := by
    have := hU.comp_linearMap (WithLp.linearEquiv 2 ℝ (J → ℝ) : EuclideanSpace ℝ J →ₗ[ℝ] (J → ℝ))
    rw [Set.preimage_univ] at this
    convert this using 1
    funext z
    exact hgz z
  set f : EuclideanSpace ℝ J → ℝ := fun z => F z.ofLp with hf
  have hlip : LipschitzWith A.toNNReal f := LipschitzWith.of_dist_le_mul fun x y => by
    rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal _ hA]
    refine (hF x.ofLp y.ofLp).trans_eq ?_
    rw [EuclideanSpace.norm_eq]
    simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
  obtain ⟨hL, hv⟩ := ConcaveOn.memLp_and_variance_tilted_le (μ₀ := volume)
    (one_div_pos.2 (by positivity)) hconc hlip
  rw [← hmap] at hL hv
  have hFm : MemLp F 2 (P.tilted U) :=
    (memLp_map_measure_iff hlip.continuous.aestronglyMeasurable ψ.measurable.aemeasurable).1 hL
  have hFv : Var[F; P.tilted U] ≤ w * A ^ 2 := by
    rw [variance_map hlip.continuous.aestronglyMeasurable.aemeasurable
      ψ.measurable.aemeasurable] at hv
    refine hv.trans_eq ?_
    rw [Real.coe_toNNReal _ hA]
    field_simp
  rw [variance_eq_integral hFm.aestronglyMeasurable.aemeasurable] at hFv
  exact ⟨(hFm.sub (memLp_const _)).integrable_sq, hFv⟩

/-- **A Gaussian tilted by a concave function is still sub-Gaussian (Maurey).** The same bound
with the constant `64 w A²` that Maurey's inequality (3.17) gives; see
`integral_sub_integral_sq_tilted_pi_gaussianReal_le_mul` for the sharp constant `w A²`. -/
theorem integral_sub_integral_sq_tilted_pi_gaussianReal_le {w : ℝ≥0} (hw : w ≠ 0)
    {U : (J → ℝ) → ℝ} (hU : ConcaveOn ℝ Set.univ U) {F : (J → ℝ) → ℝ} {A : ℝ} (hA : 0 ≤ A)
    (hF : ∀ x y, |F x - F y| ≤ A * Real.sqrt (∑ j, (x j - y j) ^ 2)) :
    Integrable (fun x => (F x - ∫ y, F y ∂(Measure.pi fun _ : J => gaussianReal 0 w).tilted U) ^ 2)
        ((Measure.pi fun _ : J => gaussianReal 0 w).tilted U) ∧
      ∫ x, (F x - ∫ y, F y ∂(Measure.pi fun _ : J => gaussianReal 0 w).tilted U) ^ 2
          ∂(Measure.pi fun _ : J => gaussianReal 0 w).tilted U ≤ 64 * w * A ^ 2 := by
  obtain ⟨hi, hb⟩ := integral_sub_integral_sq_tilted_pi_gaussianReal_le_mul hw hU hA hF
  exact ⟨hi, hb.trans (by nlinarith [mul_nonneg w.coe_nonneg (sq_nonneg A)])⟩

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- **The same bound for an iterated product** `ι → κ → ℝ` (sites and replicas): the Gaussian
reference measure `⨂_i ⨂_l 𝒩(0, w)` tilted by a concave `U`, and `F` Lipschitz for the Euclidean
norm of the `ι × κ` array, has `Var F ≤ w A²`. -/
theorem integral_sub_integral_sq_tilted_pi_pi_gaussianReal_le_mul {w : ℝ≥0} (hw : w ≠ 0)
    {U : (ι → κ → ℝ) → ℝ} (hU : ConcaveOn ℝ Set.univ U) {F : (ι → κ → ℝ) → ℝ} {A : ℝ}
    (hA : 0 ≤ A) (hF : ∀ x y, |F x - F y| ≤ A * Real.sqrt (∑ i, ∑ l, (x i l - y i l) ^ 2)) :
    Integrable (fun x => (F x - ∫ y, F y ∂(Measure.pi fun _ : ι =>
          Measure.pi fun _ : κ => gaussianReal 0 w).tilted U) ^ 2)
        ((Measure.pi fun _ : ι => Measure.pi fun _ : κ => gaussianReal 0 w).tilted U) ∧
      ∫ x, (F x - ∫ y, F y ∂(Measure.pi fun _ : ι =>
          Measure.pi fun _ : κ => gaussianReal 0 w).tilted U) ^ 2
        ∂(Measure.pi fun _ : ι => Measure.pi fun _ : κ => gaussianReal 0 w).tilted U ≤
        w * A ^ 2 := by
  set e := MeasurableEquiv.curry ι κ ℝ with he
  have hmp := measurePreserving_curry_symm (fun (_ : ι) (_ : κ) => gaussianReal 0 (w : ℝ≥0))
  set N := (Measure.pi fun _ : ι => Measure.pi fun _ : κ => gaussianReal 0 w).tilted U with hN
  have hmap : N.map e.symm =
      (Measure.pi fun _ : ι × κ => gaussianReal 0 w).tilted (U ∘ e) := by
    rw [hN]
    have := map_tilted_measurableEquiv e.symm hmp (e := U)
    simpa using this
  let L : (ι × κ → ℝ) →ₗ[ℝ] (ι → κ → ℝ) :=
    { toFun := e, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have hUc : ConcaveOn ℝ Set.univ (U ∘ e) := by
    have := hU.comp_linearMap L
    rwa [Set.preimage_univ] at this
  have hFl : ∀ x y : ι × κ → ℝ, |(F ∘ e) x - (F ∘ e) y| ≤
      A * Real.sqrt (∑ j, (x j - y j) ^ 2) := fun x y => by
    refine (hF (e x) (e y)).trans_eq ?_
    rw [Fintype.sum_prod_type]
    rfl
  obtain ⟨hi, hb⟩ := integral_sub_integral_sq_tilted_pi_gaussianReal_le_mul hw hUc hA hFl
  rw [← hmap] at hi hb
  have hc : ∫ y, (F ∘ e) y ∂N.map e.symm = ∫ y, F y ∂N := by
    rw [integral_map_equiv]; simp [e]
  rw [hc] at hi hb
  refine ⟨?_, ?_⟩
  · rw [integrable_map_equiv] at hi
    simpa [Function.comp_def, e] using hi
  · rw [integral_map_equiv] at hb
    simpa [Function.comp_def, e] using hb

/-- **The iterated-product bound with Maurey's constant** `64 w A²`; see
`integral_sub_integral_sq_tilted_pi_pi_gaussianReal_le_mul` for the sharp constant. -/
theorem integral_sub_integral_sq_tilted_pi_pi_gaussianReal_le {w : ℝ≥0} (hw : w ≠ 0)
    {U : (ι → κ → ℝ) → ℝ} (hU : ConcaveOn ℝ Set.univ U) {F : (ι → κ → ℝ) → ℝ} {A : ℝ}
    (hA : 0 ≤ A) (hF : ∀ x y, |F x - F y| ≤ A * Real.sqrt (∑ i, ∑ l, (x i l - y i l) ^ 2)) :
    Integrable (fun x => (F x - ∫ y, F y ∂(Measure.pi fun _ : ι =>
          Measure.pi fun _ : κ => gaussianReal 0 w).tilted U) ^ 2)
        ((Measure.pi fun _ : ι => Measure.pi fun _ : κ => gaussianReal 0 w).tilted U) ∧
      ∫ x, (F x - ∫ y, F y ∂(Measure.pi fun _ : ι =>
          Measure.pi fun _ : κ => gaussianReal 0 w).tilted U) ^ 2
        ∂(Measure.pi fun _ : ι => Measure.pi fun _ : κ => gaussianReal 0 w).tilted U ≤
        64 * w * A ^ 2 := by
  obtain ⟨hi, hb⟩ := integral_sub_integral_sq_tilted_pi_pi_gaussianReal_le_mul hw hU hA hF
  exact ⟨hi, hb.trans (by nlinarith [mul_nonneg w.coe_nonneg (sq_nonneg A)])⟩

end MeasureTheory
