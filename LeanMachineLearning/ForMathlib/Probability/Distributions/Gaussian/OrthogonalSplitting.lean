/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, LML Contributors
-/
module

public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

/-!
# Orthogonal splitting of the standard Gaussian measure

Adapted from TauCeti's `TauCeti/Probability/Distributions/Gaussian/Projection.lean` and
`OrthogonalSplitting.lean`:

* `Submodule.map_orthogonalProjectionOnto_stdGaussian`: orthogonal projection of a standard
  Gaussian is standard Gaussian on the subspace.
* `ProbabilityTheory.iIndepFun_orthogonalProjectionOnto_stdGaussian`: projections onto mutually
  orthogonal subspaces are jointly independent.
* `Submodule.map_orthogonalProjectionOnto_prod_stdGaussian` and
  `Submodule.map_add_prod_stdGaussian`: decomposition
  `stdGaussian E = map (+) (stdGaussian F ⊗ stdGaussian Fᗮ)`.
* `Submodule.stdGaussian_preimage_orthogonalProjectionOnto`: Gaussian measure of a cylinder.
* `ProbabilityTheory.map_inner_stdGaussian`, `Orthonormal.map_inner_stdGaussian`,
  `ProbabilityTheory.stdGaussian_setOf_inner_eq`,
  `ProbabilityTheory.measureReal_stdGaussian_setOf_inner_le`,
  `ProbabilityTheory.measureReal_stdGaussian_setOf_inner_lt`: 1D and orthonormal marginals, null
  hyperplanes, and Gaussian half-space measures.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped RealInnerProductSpace NNReal Matrix

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

namespace Submodule

/-- Orthogonal projection of a standard Gaussian is standard Gaussian on the target subspace.
Adapted from TauCeti's `Submodule.map_orthogonalProjectionOnto_stdGaussian`. -/
@[simp]
theorem map_orthogonalProjectionOnto_stdGaussian (K : Submodule ℝ E) :
    (stdGaussian E).map K.orthogonalProjectionOnto = stdGaussian K := by
  apply Measure.ext_of_charFun
  funext t
  calc
    charFun ((stdGaussian E).map K.orthogonalProjectionOnto) t =
        charFun (stdGaussian E) (t : E) := by
      rw [charFun_apply, charFun_apply, integral_map (by fun_prop) (by fun_prop)]
      simp
    _ = charFun (stdGaussian K) t := by
      rw [charFun_stdGaussian, charFun_stdGaussian]
      simp only [Submodule.norm_coe]

end Submodule

namespace ProbabilityTheory

/-- A standard Gaussian's projections onto mutually orthogonal subspaces are jointly
independent, without requiring these subspaces to span the ambient space. Adapted from TauCeti's
`TauCeti.Probability.iIndepFun_orthogonalProjectionOnto_stdGaussian`. -/
theorem iIndepFun_orthogonalProjectionOnto_stdGaussian {ι : Type*} (K : ι → Submodule ℝ E)
    (hK : Pairwise fun i j => K i ⟂ K j) :
    iIndepFun (fun i x => (K i).orthogonalProjectionOnto x) (stdGaussian E) := by
  refine iIndepFun_iff_finset.2 fun s => ?_
  let L := ContinuousLinearMap.pi fun i : s => (K i).orthogonalProjectionOnto
  have hG := IsGaussian.hasGaussianLaw_id (μ := stdGaussian E) |>.map_fun L
  apply hG.iIndepFun_of_covariance_inner
  intro i j hij x y
  simp only [L, ContinuousLinearMap.pi_apply, id_eq]
  simp_rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left]
  rw [← covarianceBilin_apply_eq_cov IsGaussian.hasGaussianLaw_id.memLp_two,
    covarianceBilin_stdGaussian, innerSL_apply_apply]
  exact (hK (Subtype.val_injective.ne hij)).inner_eq x.property y.property

/-- The joint projection law is the product of the standard Gaussians on the subspaces. Adapted
from TauCeti's `TauCeti.Probability.map_orthogonalProjectionOnto_stdGaussian_pi`. -/
theorem map_orthogonalProjectionOnto_stdGaussian_pi {ι : Type*} [Fintype ι] (K : ι → Submodule ℝ E)
    (hK : Pairwise fun i j => K i ⟂ K j) :
    (stdGaussian E).map (fun x i => (K i).orthogonalProjectionOnto x) =
      Measure.pi (fun i => stdGaussian (K i)) :=
  ((iIndepFun_orthogonalProjectionOnto_stdGaussian K hK).hasLaw_pi
    (fun i => ⟨by fun_prop, (K i).map_orthogonalProjectionOnto_stdGaussian⟩)).map_eq

/-- A centred Gaussian law whose covariance quadratic form is `‖P x‖²`, for the orthogonal
projection `P` onto a subspace `K`, is the image of the standard Gaussian under `P`. Adapted from
TauCeti's `TauCeti.Probability.multivariateGaussian_zero_eq_map_starProjection_stdGaussian`. -/
theorem multivariateGaussian_zero_eq_map_starProjection_stdGaussian {ι : Type*} [Fintype ι]
    [DecidableEq ι] {S : Matrix ι ι ℝ} (hS : S.PosSemidef)
    (K : Submodule ℝ (EuclideanSpace ℝ ι))
    (hSK : ∀ x, WithLp.ofLp x ⬝ᵥ (S *ᵥ WithLp.ofLp x) = ‖K.starProjection x‖ ^ 2) :
    multivariateGaussian 0 S = (stdGaussian (EuclideanSpace ℝ ι)).map K.starProjection := by
  apply Measure.ext_of_charFun
  funext x
  rw [charFun_multivariateGaussian hS, charFun_apply, integral_map (by fun_prop) (by fun_prop)]
  simp_rw [Submodule.inner_starProjection_left_eq_right]
  rw [← charFun_apply, charFun_stdGaussian, hSK]
  simp [neg_div]

end ProbabilityTheory

namespace Submodule

/-- The orthogonal projections of a standard Gaussian onto a subspace `F` and onto its
orthogonal complement have the product law `stdGaussian F ⊗ stdGaussian Fᗮ`. Adapted from
TauCeti's `Submodule.map_orthogonalProjectionOnto_prod_stdGaussian`. -/
@[simp]
theorem map_orthogonalProjectionOnto_prod_stdGaussian (F : Submodule ℝ E) :
    (stdGaussian E).map (fun x => (F.orthogonalProjectionOnto x, Fᗮ.orthogonalProjectionOnto x)) =
      (stdGaussian F).prod (stdGaussian Fᗮ) := by
  let K : Fin 2 → Submodule ℝ E := ![F, Fᗮ]
  have hK : Pairwise fun i j => K i ⟂ K j := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact F.isOrtho_orthogonal_right
    · exact F.isOrtho_orthogonal_left
    · exact absurd rfl hij
  have hind : IndepFun (fun x => F.orthogonalProjectionOnto x)
      (fun x => Fᗮ.orthogonalProjectionOnto x) (stdGaussian E) :=
    (ProbabilityTheory.iIndepFun_orthogonalProjectionOnto_stdGaussian K hK).indepFun
      (i := 0) (j := 1) (by decide)
  rw [(indepFun_iff_map_prod_eq_prod_map_map (by fun_prop) (by fun_prop)).1 hind,
    F.map_orthogonalProjectionOnto_stdGaussian, Fᗮ.map_orthogonalProjectionOnto_stdGaussian]

/-- Orthogonal splitting of the standard Gaussian: `(y, z) ↦ y + z` carries
`stdGaussian F ⊗ stdGaussian Fᗮ` to `stdGaussian E`. Adapted from TauCeti's
`Submodule.map_add_prod_stdGaussian`. -/
@[simp]
theorem map_add_prod_stdGaussian (F : Submodule ℝ E) :
    ((stdGaussian F).prod (stdGaussian Fᗮ)).map (fun p => (p.1 : E) + p.2) = stdGaussian E := by
  rw [← F.map_orthogonalProjectionOnto_prod_stdGaussian,
    Measure.map_map (by fun_prop) (by fun_prop)]
  convert Measure.map_id
  funext x
  exact F.starProjection_add_starProjection_orthogonal x

/-- For any `U ⊆ F`, the cylinder `U ⊕ Fᗮ` has standard Gaussian measure `γ_F(U)`. Adapted from
TauCeti's `Submodule.stdGaussian_preimage_orthogonalProjectionOnto`. -/
theorem stdGaussian_preimage_orthogonalProjectionOnto (F : Submodule ℝ E) (U : Set F) :
    stdGaussian E (F.orthogonalProjectionOnto ⁻¹' U) = stdGaussian F U := by
  have he : MeasurableEmbedding (fun p : F × Fᗮ => (p.1 : E) + p.2) := by
    convert (F.prodEquivOfIsCompl Fᗮ F.isCompl_orthogonal).toContinuousLinearEquiv.toHomeomorph
      |>.measurableEmbedding using 1
    funext p
    simp [Submodule.coe_prodEquivOfIsCompl']
  have hpre : (fun p : F × Fᗮ => (p.1 : E) + p.2) ⁻¹' (F.orthogonalProjectionOnto ⁻¹' U) =
      U ×ˢ univ := by
    ext ⟨y, z⟩
    simp [F.orthogonalProjectionOnto_eq_zero_iff.2 z.property]
  rw [← F.map_add_prod_stdGaussian, he.map_apply, hpre, Measure.prod_prod, measure_univ, mul_one]

end Submodule

namespace ProbabilityTheory

/-- Under the standard Gaussian, the coordinate `⟪x, ν⟫` along a vector `ν` has law
`gaussianReal 0 ‖ν‖²`. Adapted from TauCeti's `TauCeti.Probability.map_inner_stdGaussian`. -/
@[simp]
theorem map_inner_stdGaussian (ν : E) :
    (stdGaussian E).map (fun x => ⟪x, ν⟫) = gaussianReal 0 (‖ν‖₊ ^ 2) := by
  have h := IsGaussian.map_eq_gaussianReal (μ := stdGaussian E) (innerSL ℝ ν)
  rw [integral_strongDual_stdGaussian, variance_dual_stdGaussian, innerSL_apply_norm] at h
  have hfun : (fun x => ⟪x, ν⟫) = innerSL ℝ ν := by
    funext x
    simp [real_inner_comm]
  rw [hfun, h]
  congr 1
  ext
  simp

/-- Under the standard Gaussian, the coordinate `⟪x, ν⟫` along a unit vector `ν` has the
standard normal law. Adapted from TauCeti's
`TauCeti.Probability.map_inner_stdGaussian_of_norm_eq_one`. -/
theorem map_inner_stdGaussian_of_norm_eq_one {ν : E} (hν : ‖ν‖ = 1) :
    (stdGaussian E).map (fun x => ⟪x, ν⟫) = gaussianReal 0 1 := by
  have hν' : ‖ν‖₊ ^ 2 = 1 := by simp [← NNReal.coe_inj, hν]
  rw [map_inner_stdGaussian, hν']

/-- Under the standard Gaussian, an affine hyperplane `{x | ⟪x, ν⟫ = a}` orthogonal to a nonzero
vector `ν` is a null set. Adapted from TauCeti's
`TauCeti.Probability.stdGaussian_setOf_inner_eq`. -/
theorem stdGaussian_setOf_inner_eq {ν : E} (hν : ν ≠ 0) (a : ℝ) :
    stdGaussian E {x | ⟪x, ν⟫ = a} = 0 := by
  have : NullSingletonClass (gaussianReal 0 (‖ν‖₊ ^ 2)) :=
    nullSingletonClass_gaussianReal (pow_ne_zero 2 (nnnorm_ne_zero_iff.2 hν))
  have hset : {x : E | ⟪x, ν⟫ = a} = (fun x => ⟪x, ν⟫) ⁻¹' {a} := by
    ext
    simp
  rw [hset, ← Measure.map_apply (by fun_prop) (measurableSet_singleton a), map_inner_stdGaussian,
    measure_singleton]

/-- Under the standard Gaussian, the coordinates `⟪x, e i⟫` along an orthonormal family
`e` have the standard Gaussian law on `EuclideanSpace ℝ ι`. Adapted from TauCeti's
`Orthonormal.map_inner_stdGaussian`. -/
theorem _root_.Orthonormal.map_inner_stdGaussian {ι : Type*} [Fintype ι] {e : ι → E}
    (he : Orthonormal ℝ e) :
    (stdGaussian E).map (fun x => WithLp.toLp 2 fun i => ⟪x, e i⟫) =
      stdGaussian (EuclideanSpace ℝ ι) := by
  have hinner (x : E) (t : EuclideanSpace ℝ ι) :
      ⟪WithLp.toLp 2 (fun i => ⟪x, e i⟫), t⟫ = ⟪x, ∑ i, t i • e i⟫ := by
    simp [PiLp.inner_apply, inner_sum, real_inner_smul_right, mul_comm]
  have hnorm (t : EuclideanSpace ℝ ι) : ‖∑ i, t i • e i‖ = ‖t‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
      he.inner_sum, EuclideanSpace.norm_sq_eq]
    simp [sq]
  apply Measure.ext_of_charFun
  funext t
  rw [charFun_apply, integral_map (by fun_prop) (by fun_prop), charFun_stdGaussian]
  simp_rw [hinner, ← charFun_apply, charFun_stdGaussian, hnorm]

/-- For a unit vector `ν`, the standard Gaussian measure of `{x | ⟪x, ν⟫ ≤ s}` is `Φ(s)`.
Adapted from TauCeti's `TauCeti.Probability.measureReal_stdGaussian_setOf_inner_le`. -/
theorem measureReal_stdGaussian_setOf_inner_le {ν : E} (hν : ‖ν‖ = 1) (s : ℝ) :
    (stdGaussian E).real {x | ⟪x, ν⟫ ≤ s} = cdf (gaussianReal 0 1) s := by
  rw [← preimage_ofPred_eq (p := (· ≤ s)) (f := fun x => ⟪x, ν⟫), Iic_def,
    ← map_measureReal_apply (by fun_prop) measurableSet_Iic,
    map_inner_stdGaussian_of_norm_eq_one hν, cdf_eq_real]

/-- For a unit vector `ν`, the standard Gaussian measure of `{x | ⟪x, ν⟫ < s}` is `Φ(s)`.
Adapted from TauCeti's `TauCeti.Probability.measureReal_stdGaussian_setOf_inner_lt`. -/
theorem measureReal_stdGaussian_setOf_inner_lt {ν : E} (hν : ‖ν‖ = 1) (s : ℝ) :
    (stdGaussian E).real {x | ⟪x, ν⟫ < s} = cdf (gaussianReal 0 1) s := by
  have : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  rw [← preimage_ofPred_eq (p := (· < s)) (f := fun x => ⟪x, ν⟫), Iio_def,
    ← map_measureReal_apply (by fun_prop) measurableSet_Iio,
    map_inner_stdGaussian_of_norm_eq_one hν, cdf_eq_real]
  exact measureReal_congr Iio_ae_eq_Iic

end ProbabilityTheory
