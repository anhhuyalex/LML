/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
public import Mathlib.Probability.Distributions.Gaussian.Fernique
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

/-!
# Continuity of the centered multivariate Gaussian in its covariance matrix

The map `S ↦ multivariateGaussian 0 S` is weakly continuous on the cone of positive semidefinite
matrices (`continuousOn_integral_multivariateGaussian`): if `g` is bounded and continuous with
values in a real normed space, then `S ↦ ∫ g d(multivariateGaussian 0 S)` is continuous on
`{S | S.PosSemidef}`. More generally `g` may depend continuously on a parameter, and the integral is
jointly continuous (`continuousOn_integral_multivariateGaussian_prod`). The law is the image of the
standard Gaussian under `√S`, the square root is continuous on the cone, and one applies dominated
convergence.

For a product `ν ⊗ multivariateGaussian 0 Q` with an arbitrary first factor,
`tendsto_integral_prod_multivariateGaussian` gives convergence along a sequence of covariances of
integrands of polynomial growth.

(Off the cone `multivariateGaussian 0 S` is the Dirac mass at `0`, so no global statement holds.)
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped BoundedContinuousFunction Matrix Matrix.Norms.L2Operator MatrixOrder

namespace ProbabilityTheory

variable {κ E : Type*} [Fintype κ] [DecidableEq κ] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Joint continuity in a parameter and the covariance.** If `g : P × EuclideanSpace ℝ κ → E` is
continuous and bounded by `M`, then `(p, S) ↦ ∫ g (p, x) d(multivariateGaussian 0 S)` is continuous
on the set of pairs with `S` positive semidefinite. -/
theorem continuousOn_integral_multivariateGaussian_prod {P : Type*} [TopologicalSpace P]
    [FirstCountableTopology P] {g : P × EuclideanSpace ℝ κ → E} (hg : Continuous g) {M : ℝ}
    (hM : ∀ z, ‖g z‖ ≤ M) :
    ContinuousOn (fun q : P × Matrix κ κ ℝ => ∫ x, g (q.1, x) ∂(multivariateGaussian 0 q.2))
      (Set.univ ×ˢ {S | S.PosSemidef}) := by
  have hsqrt : ContinuousOn (fun S : Matrix κ κ ℝ => CFC.sqrt S) {S | S.PosSemidef} :=
    CFC.continuousOn_sqrt.mono fun S hS => Matrix.nonneg_iff_posSemidef.2 hS
  have hrep : ∀ q : P × Matrix κ κ ℝ, ∫ x, g (q.1, x) ∂(multivariateGaussian 0 q.2) =
      ∫ y, g (q.1, Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt q.2) y)
        ∂(stdGaussian (EuclideanSpace ℝ κ)) := fun q => by
    rw [multivariateGaussian, integral_map (f := fun x : EuclideanSpace ℝ κ => g (q.1, x))
      (by fun_prop) (hg.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable]
    simp only [zero_add]
  have happ : ∀ y : EuclideanSpace ℝ κ,
      Continuous fun A : Matrix κ κ ℝ => Matrix.toEuclideanCLM (𝕜 := ℝ) A y := fun y => by
    let L : Matrix κ κ ℝ →ₗ[ℝ] EuclideanSpace ℝ κ :=
      { toFun := fun A => Matrix.toEuclideanCLM (𝕜 := ℝ) A y
        map_add' := fun A B => by rw [map_add]; rfl
        map_smul' := fun c A => by rw [map_smul]; rfl }
    exact L.continuous_of_finiteDimensional
  simp_rw [hrep]
  refine continuousOn_of_dominated (bound := fun _ => M)
    (fun q _ => (hg.comp (continuous_const.prodMk
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt q.2)).continuous)).aestronglyMeasurable)
    (fun q _ => ae_of_all _ fun y => hM _) (integrable_const _) (ae_of_all _ fun y => ?_)
  exact hg.comp_continuousOn (continuousOn_fst.prodMk
    ((happ y).comp_continuousOn (hsqrt.comp continuousOn_snd fun q hq => hq.2)))

/-- **Weak continuity of `S ↦ multivariateGaussian 0 S` on positive semidefinite matrices**, for
a continuous function `g` bounded by `M`. -/
theorem continuousOn_integral_multivariateGaussian {g : EuclideanSpace ℝ κ → E}
    (hg : Continuous g) {M : ℝ} (hM : ∀ x, ‖g x‖ ≤ M) :
    ContinuousOn (fun S : Matrix κ κ ℝ => ∫ x, g x ∂(multivariateGaussian 0 S))
      {S | S.PosSemidef} :=
  (continuousOn_integral_multivariateGaussian_prod (P := Unit) (g := fun z => g z.2)
    (hg.comp continuous_snd) fun z => hM z.2).comp (f := fun S : Matrix κ κ ℝ => ((), S))
      (continuous_const.prodMk continuous_id).continuousOn fun _ hS => ⟨Set.mem_univ _, hS⟩

/-- **Weak continuity of `S ↦ multivariateGaussian 0 S` on positive semidefinite matrices**, for a
bounded continuous test function `g` with values in a normed space. -/
theorem continuousOn_integral_multivariateGaussian_of_bcf (g : EuclideanSpace ℝ κ →ᵇ E) :
    ContinuousOn (fun S : Matrix κ κ ℝ => ∫ x, g x ∂(multivariateGaussian 0 S))
      {S | S.PosSemidef} :=
  continuousOn_integral_multivariateGaussian g.continuous g.norm_coe_le_norm

section Product

variable {S : Type*} [MeasurableSpace S]

/-- A Gaussian integral written with the square root of the covariance. -/
theorem integral_prod_multivariateGaussian_eq_sqrt (ν : Measure S) [SFinite ν] (Q : Matrix κ κ ℝ)
    {F : S × EuclideanSpace ℝ κ → E} (hF : StronglyMeasurable F) :
    ∫ p, F p ∂ν.prod (multivariateGaussian 0 Q) =
      ∫ p, F (p.1, Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt Q) p.2)
        ∂ν.prod (stdGaussian (EuclideanSpace ℝ κ)) := by
  have hA : Measurable fun x : EuclideanSpace ℝ κ => Matrix.toEuclideanCLM (𝕜 := ℝ)
      (CFC.sqrt Q) x := (Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt Q)).continuous.measurable
  have h : ν.prod (multivariateGaussian 0 Q) = (ν.prod (stdGaussian (EuclideanSpace ℝ κ))).map
      (Prod.map id fun x => Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt Q) x) := by
    rw [← Measure.map_prod_map _ _ measurable_id hA, Measure.map_id, multivariateGaussian]
    simp only [zero_add]
  rw [h, integral_map (measurable_id.prodMap hA).aemeasurable hF.aestronglyMeasurable]
  rfl

/-- **Convergence of Gaussian integrals in the covariance**: if the covariances converge to a
positive semidefinite matrix and the integrands, of at most polynomial growth, converge along
convergent arguments, then the integrals converge. -/
theorem tendsto_integral_prod_multivariateGaussian
    {ν : Measure S} [IsFiniteMeasure ν] {Q : ℕ → Matrix κ κ ℝ} {Q₀ : Matrix κ κ ℝ}
    (hQ : ∀ n, (Q n).PosSemidef) (hQ₀ : Q₀.PosSemidef) (hlim : Tendsto Q atTop (𝓝 Q₀))
    {F : ℕ → S × EuclideanSpace ℝ κ → E} {F₀ : S × EuclideanSpace ℝ κ → E}
    (hFm : ∀ n, StronglyMeasurable (F n)) (hF₀ : StronglyMeasurable F₀) {D : ℝ} {p : ℕ}
    (hFD : ∀ᵐ s ∂ν, ∀ n z, ‖F n (s, z)‖ ≤ D * (1 + ‖z‖ ^ p))
    (hF : ∀ (s : S) (z : ℕ → EuclideanSpace ℝ κ) z₀, Tendsto z atTop (𝓝 z₀) →
      Tendsto (fun n => F n (s, z n)) atTop (𝓝 (F₀ (s, z₀)))) :
    Tendsto (fun n => ∫ p, F n p ∂ν.prod (multivariateGaussian 0 (Q n))) atTop
      (𝓝 (∫ p, F₀ p ∂ν.prod (multivariateGaussian 0 Q₀))) := by
  set A := fun Q : Matrix κ κ ℝ => Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt Q) with hA
  have hsqrt : Tendsto (fun n => A (Q n)) atTop (𝓝 (A Q₀)) := by
    have h : ContinuousOn (fun S : Matrix κ κ ℝ => CFC.sqrt S) {S | S.PosSemidef} :=
      CFC.continuousOn_sqrt.mono fun S hS => Matrix.nonneg_iff_posSemidef.2 hS
    have h1 := (h Q₀ hQ₀).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hlim, .of_forall hQ⟩)
    exact ((Matrix.toEuclideanCLM (n := κ) (𝕜 := ℝ)).toAlgEquiv.toLinearEquiv.toLinearMap
      |>.continuous_of_finiteDimensional.tendsto _).comp h1
  obtain ⟨c, hc⟩ := hsqrt.norm.bddAbove_range
  have hc' (n) : ‖A (Q n)‖ ≤ c := hc ⟨n, rfl⟩
  have hc0 : 0 ≤ c := (norm_nonneg _).trans (hc' 0)
  simp only [integral_prod_multivariateGaussian_eq_sqrt ν _ (hFm _),
    integral_prod_multivariateGaussian_eq_sqrt ν _ hF₀]
  have hint : Integrable (fun q : S × EuclideanSpace ℝ κ => |D| * (1 + c ^ p * ‖q.2‖ ^ p))
      (ν.prod (stdGaussian (EuclideanSpace ℝ κ))) :=
    (((integrable_const 1).add ((IsGaussian.memLp_id (stdGaussian (EuclideanSpace ℝ κ)) p
      (ENNReal.natCast_ne_top p)).integrable_norm_pow'.const_mul (c ^ p))).const_mul |D|).comp_snd ν
  refine tendsto_integral_of_dominated_convergence _ (fun n => ?_) hint (fun n => ?_)
    (ae_of_all _ fun q => hF _ _ _ ?_)
  · exact ((hFm n).comp_measurable (measurable_fst.prodMk
      ((A (Q n)).continuous.measurable.comp measurable_snd))).aestronglyMeasurable
  · filter_upwards [Measure.quasiMeasurePreserving_fst.ae hFD] with q hq
    refine (hq n _).trans ((mul_le_mul_of_nonneg_right (le_abs_self D) (by positivity)).trans
      (mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) (abs_nonneg D)))
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (((A (Q n)).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (hc' n) (norm_nonneg _))) p
  · exact ((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ κ) q.2).continuous.tendsto _).comp hsqrt

end Product

end ProbabilityTheory
