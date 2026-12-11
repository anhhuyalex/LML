/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Moments.LogConcave.Concentration
public import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaEquivariance
public import LeanMachineLearning.ForMathlib.Analysis.Convex.LogConcaveMarginal
public import Mathlib.Analysis.Convex.Continuous
public import LeanMachineLearning.ForMathlib.MeasureTheory.Constructions.Pi

/-!
# A Gaussian tilted by a concave function has variance of the Gaussian order

For `U` concave and `F` Lipschitz for the Euclidean norm, the product of centered Gaussians of
variance `w` tilted by `exp U` satisfies `Var F ≤ 64 w A²`
(`integral_sub_integral_sq_tilted_pi_gaussianReal_le`; for an iterated product over sites and
replicas, `integral_sub_integral_sq_tilted_pi_pi_gaussianReal_le`). The proof identifies the
Gaussian product with Lebesgue measure tilted by `-‖x‖² / (2 w)`
(`pi_gaussianReal_zero_eq_volume_tilted`), moves to `EuclideanSpace` and applies Maurey's
inequality (Talagrand (3.17), `ConcaveOn.integral_sub_integral_pow_le_of_lipschitz`) with
`κ = 1 / (2 w)`. No integrability of `exp U` is assumed: if it fails, the tilted measure is zero.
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

/-- **A Gaussian tilted by a concave function is still sub-Gaussian (Maurey).** If `U` is
concave, `F` is `A`-Lipschitz for the Euclidean norm, and `G` is the product of centered
Gaussians of variance `w` tilted by `exp U`, then `Var_G F ≤ 64 w A²`. -/
theorem integral_sub_integral_sq_tilted_pi_gaussianReal_le {w : ℝ≥0} (hw : w ≠ 0)
    {U : (J → ℝ) → ℝ} (hU : ConcaveOn ℝ Set.univ U) {F : (J → ℝ) → ℝ} {A : ℝ} (hA : 0 ≤ A)
    (hF : ∀ x y, |F x - F y| ≤ A * Real.sqrt (∑ j, (x j - y j) ^ 2)) :
    Integrable (fun x => (F x - ∫ y, F y ∂(Measure.pi fun _ : J => gaussianReal 0 w).tilted U) ^ 2)
        ((Measure.pi fun _ : J => gaussianReal 0 w).tilted U) ∧
      ∫ x, (F x - ∫ y, F y ∂(Measure.pi fun _ : J => gaussianReal 0 w).tilted U) ^ 2
          ∂(Measure.pi fun _ : J => gaussianReal 0 w).tilted U ≤ 64 * w * A ^ 2 := by
  have hw' : (0 : ℝ) < w := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hw)
  set P : Measure (J → ℝ) := Measure.pi fun _ : J => gaussianReal 0 w with hPdef
  set q : (J → ℝ) → ℝ := fun x => -(∑ j, x j ^ 2) / (2 * w) with hq
  have hP : P = (volume : Measure (J → ℝ)).tilted q := pi_gaussianReal_zero_eq_volume_tilted hw
  have hqi : Integrable (fun x => Real.exp (q x)) (volume : Measure (J → ℝ)) := by
    by_contra h
    have := hP.trans (tilted_of_not_integrable h)
    have h1 : P Set.univ = 1 := measure_univ
    rw [this] at h1
    simp at h1
  by_cases hUi : Integrable (fun x => Real.exp (U x)) P
  swap
  · have : P.tilted U = 0 := tilted_of_not_integrable hUi
    rw [this]
    simp only [integral_zero_measure, integrable_zero_measure, true_and]
    positivity
  set ψ : (J → ℝ) ≃ᵐ EuclideanSpace ℝ J := MeasurableEquiv.toLp 2 (J → ℝ) with hψdef
  have hψ : MeasurePreserving ψ volume volume := PiLp.volume_preserving_toLp J
  have hGU : P.tilted U = (volume : Measure (J → ℝ)).tilted (q + U) := by
    rw [hP]; exact tilted_tilted hqi U
  have hexp : Integrable (fun x => Real.exp ((q + U) x)) (volume : Measure (J → ℝ)) := by
    have := (integrable_tilted_iff hqi (fun x => Real.exp (U x))).1 (hP ▸ hUi)
    refine this.congr (ae_of_all _ fun x => ?_)
    simp [Real.exp_add]
  set g : EuclideanSpace ℝ J → ℝ := (q + U) ∘ ψ.symm with hg
  have hmap : (P.tilted U).map ψ = (volume : Measure (EuclideanSpace ℝ J)).tilted g := by
    rw [hGU]; exact map_tilted_measurableEquiv ψ hψ
  have hgz : ∀ z : EuclideanSpace ℝ J, g z + (1 / (2 * (w : ℝ))) * ‖z‖ ^ 2 = U z.ofLp := by
    intro z
    simp only [hg, hq, Function.comp_apply, Pi.add_apply]
    rw [EuclideanSpace.norm_sq_eq]
    have : ψ.symm z = z.ofLp := rfl
    rw [this]
    simp only [Real.norm_eq_abs, sq_abs]
    field_simp
    ring
  have hUc : Continuous U := by
    refine continuousOn_univ.1 ((hU.locallyLipschitzOn isOpen_univ).continuousOn)
  have hgm : Measurable g := by
    have : g = fun z => U z.ofLp - (1 / (2 * (w : ℝ))) * ‖z‖ ^ 2 := by
      funext z; rw [← hgz z]; ring
    rw [this]
    exact (hUc.comp (PiLp.continuous_ofLp 2 _)).measurable.sub (by fun_prop)
  have hgint : IntegrableOn (fun z => Real.exp (g z)) Set.univ volume := by
    rw [integrableOn_univ]
    exact (hψ.symm.integrable_comp_emb ψ.symm.measurableEmbedding).2 hexp
  have hconc : ConcaveOn ℝ Set.univ fun z : EuclideanSpace ℝ J =>
      g z + (1 / (2 * (w : ℝ))) * ‖z‖ ^ 2 := by
    have := hU.comp_linearMap (WithLp.linearEquiv 2 ℝ (J → ℝ) : EuclideanSpace ℝ J →ₗ[ℝ] (J → ℝ))
    rw [Set.preimage_univ] at this
    convert this using 1
    funext z
    exact hgz z
  set f : EuclideanSpace ℝ J → ℝ := fun z => F z.ofLp with hf
  have hlip : ∀ x ∈ (Set.univ : Set (EuclideanSpace ℝ J)), ∀ y ∈ (Set.univ : Set _),
      |f x - f y| ≤ A * ‖x - y‖ := fun x _ y _ => by
    refine (hF x.ofLp y.ofLp).trans_eq ?_
    rw [EuclideanSpace.norm_eq]
    simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
  have hmaurey := ConcaveOn.integral_sub_integral_pow_le_of_lipschitz (μ₀ := volume)
    MeasurableSet.univ (isOpen_univ.measure_pos _ Set.univ_nonempty).ne' hgm hgint
    (one_div_pos.2 (by positivity)) hconc hA hlip 1
  rw [Measure.restrict_univ, ← hmap] at hmaurey
  have hc : ∫ y, f y ∂(P.tilted U).map ψ = ∫ y, F y ∂P.tilted U := by
    rw [integral_map_equiv]; rfl
  rw [hc] at hmaurey
  obtain ⟨hi, hb⟩ := hmaurey
  have hfi : ∀ φ : ℝ → ℝ, ∀ x, φ (f (ψ x)) = φ (F x) := fun φ x => rfl
  refine ⟨?_, ?_⟩
  · rw [integrable_map_equiv ψ] at hi
    simp only [Function.comp_def, mul_one] at hi
    exact hi
  · rw [integral_map_equiv] at hb
    simp only [mul_one, pow_one, Nat.cast_one] at hb
    refine hb.trans_eq ?_
    field_simp
    ring

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- **The same bound for an iterated product** `ι → κ → ℝ` (sites and replicas): the Gaussian
reference measure `⨂_i ⨂_l 𝒩(0, w)` tilted by a concave `U`, and `F` Lipschitz for the Euclidean
norm of the `ι × κ` array. -/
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
  obtain ⟨hi, hb⟩ := integral_sub_integral_sq_tilted_pi_gaussianReal_le hw hUc hA hFl
  rw [← hmap] at hi hb
  have hc : ∫ y, (F ∘ e) y ∂N.map e.symm = ∫ y, F y ∂N := by
    rw [integral_map_equiv]; simp [e]
  rw [hc] at hi hb
  refine ⟨?_, ?_⟩
  · rw [integrable_map_equiv] at hi
    simpa [Function.comp_def, e] using hi
  · rw [integral_map_equiv] at hb
    simpa [Function.comp_def, e] using hb

end MeasureTheory
