/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.BoundedContinuousComp
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
public import Mathlib.Probability.Distributions.Gaussian.Fernique
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
import LeanMachineLearning.ForMathlib.LinearAlgebra.Matrix.Elliptope
import LeanMachineLearning.ForMathlib.Topology.UniformBoundOnCompact
import TauCeti.Analysis.Matrix.PosSemidef.FinTwo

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

For two variables, `exists_pos_forall_abs_integral_multivariateGaussian_fin_two_sub_lt` is a uniform
version near equal variances.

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
theorem integral_prod_multivariateGaussian_eq_sqrt (ν : Measure S) (Q : Matrix κ κ ℝ)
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
  simp only [integral_prod_multivariateGaussian_eq_sqrt ν _ (hFm _),
    integral_prod_multivariateGaussian_eq_sqrt ν _ hF₀]
  have hint : Integrable (fun q : S × EuclideanSpace ℝ κ => ‖q.2‖ ^ p)
      (ν.prod (stdGaussian (EuclideanSpace ℝ κ))) :=
    ((IsGaussian.memLp_id (stdGaussian (EuclideanSpace ℝ κ)) p
      (ENNReal.natCast_ne_top p)).integrable_norm_pow').comp_snd ν
  refine tendsto_integral_comp_clm_of_polynomial_growth hsqrt hint
    (F := fun n q z => F n (q.1, z)) (F₀ := fun q z => F₀ (q.1, z))
    (B := fun _ => |D|) (integrable_const _) (D := |D|) ?_ ?_ ?_
  · exact .of_forall fun n => ((hFm n).comp_measurable (measurable_fst.prodMk
      ((A (Q n)).continuous.measurable.comp measurable_snd))).aestronglyMeasurable
  · refine .of_forall fun n => ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hFD] with q hq
    intro z
    calc
      ‖F n (q.1, z)‖ ≤ D * (1 + ‖z‖ ^ p) := hq n z
      _ ≤ |D| * (1 + ‖z‖ ^ p) := mul_le_mul_of_nonneg_right (le_abs_self D) (by positivity)
      _ = |D| + |D| * ‖z‖ ^ p := by ring
  · exact ae_of_all _ fun q => hF q.1

end Product

open Matrix in
/-- A positive semidefinite matrix with both diagonal entries equal to `ρ` does not change when the
other entry is truncated to `[-ρ, ρ]`. -/
private theorem of_truncated_eq_self {S : Matrix (Fin 2) (Fin 2) ℝ} (hS : S.PosSemidef) {ρ : ℝ}
    (hρ : 0 ≤ ρ) (h00 : S 0 0 = ρ) (h11 : S 1 1 = ρ) :
    !![ρ, max (-ρ) (min (S 0 1) ρ); max (-ρ) (min (S 0 1) ρ), ρ] = S := by
  have h10 : S 1 0 = S 0 1 := by simpa using hS.isHermitian.apply 0 1
  have hdet := hS.det_nonneg
  rw [det_fin_two, h00, h11, h10] at hdet
  have h01 := abs_le.1 (abs_le_of_sq_le_sq (by linarith [sq (S 0 1), sq ρ]) hρ)
  rw [min_eq_left h01.2, max_eq_right h01.1]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [h00, h11, h10]

open Matrix in
/-- The covariance matrix with the variances `ρ` and a covariance truncated to `[-ρ, ρ]` is positive
semidefinite. -/
theorem posSemidef_of_truncated {ρ : ℝ} (hρ : 0 ≤ ρ) (t : ℝ) :
    (!![ρ, max (-ρ) (min t ρ); max (-ρ) (min t ρ), ρ] :
      Matrix (Fin 2) (Fin 2) ℝ).PosSemidef := by
  refine (posSemidef_fin_two_ofReal_iff (𝕜 := ℝ) _ _ _).2 ⟨hρ, hρ, ?_⟩
  rw [← sq]
  exact sq_le_sq' (le_max_left _ _) (max_le (by linarith) (min_le_right _ _))

open Matrix in
/-- The mean of a bounded continuous function of two centred Gaussian variables of variance `ρ` is
a continuous function of their covariance, which is truncated to `[-ρ, ρ]`. -/
theorem continuous_integral_multivariateGaussian_truncated {F : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hF : Continuous F) {M : ℝ} (hM : ∀ x, ‖F x‖ ≤ M) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    Continuous fun t : ℝ => ∫ x, F x ∂multivariateGaussian 0
      !![ρ, max (-ρ) (min t ρ); max (-ρ) (min t ρ), ρ] := by
  refine (continuousOn_integral_multivariateGaussian hF hM).comp_continuous
    (continuous_matrix fun i j => ?_) (posSemidef_of_truncated hρ)
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, of_apply, cons_val', cons_val_zero,
      cons_val_one, cons_val_fin_one] <;> fun_prop

open Matrix Set in
/-- **Gaussian pairs whose variances are almost `ρ`.** For a bounded continuous function `F` of two
centred Gaussian variables with covariance matrix `S`, the mean of `F` is close to the mean for the
variances `ρ` and the same covariance, truncated to `[-ρ, ρ]`. The distance is small uniformly in
`S`, if both variances are close to `ρ`. -/
theorem exists_pos_forall_abs_integral_multivariateGaussian_fin_two_sub_lt
    {F : EuclideanSpace ℝ (Fin 2) → ℝ} (hF : Continuous F) {M : ℝ} (hM : ∀ x, ‖F x‖ ≤ M)
    {ρ ε : ℝ} (hρ : 0 ≤ ρ) (hε : 0 < ε) :
    ∃ δ > 0, ∀ S : Matrix (Fin 2) (Fin 2) ℝ, S.PosSemidef → |S 0 0 - ρ| + |S 1 1 - ρ| < δ →
      |∫ x, F x ∂multivariateGaussian 0 S - ∫ x, F x ∂multivariateGaussian 0
        !![ρ, max (-ρ) (min (S 0 1) ρ); max (-ρ) (min (S 0 1) ρ), ρ]| < ε := by
  have hG := continuousOn_integral_multivariateGaussian hF hM
  have hPc : Continuous fun S : Matrix (Fin 2) (Fin 2) ℝ =>
      (!![ρ, max (-ρ) (min (S 0 1) ρ); max (-ρ) (min (S 0 1) ρ), ρ] :
        Matrix (Fin 2) (Fin 2) ℝ) := by
    refine continuous_matrix fun i j => ?_
    have := continuous_apply_apply (ρ := fun _ _ => ℝ) (0 : Fin 2) (1 : Fin 2)
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, of_apply, cons_val', cons_val_zero,
        cons_val_one, cons_val_fin_one] <;> fun_prop
  have hK := isCompact_setOf_posSemidef_diag_mem (𝕜 := ℝ) (ι := Fin 2)
    (B := fun _ => Icc 0 (ρ + 1)) fun _ => isCompact_Icc
  have hsub : {S : Matrix (Fin 2) (Fin 2) ℝ | S.PosSemidef ∧ ∀ i, S i i ∈ Icc 0 (ρ + 1)} ⊆
      {S | S.PosSemidef} := fun S hS => hS.1
  have hzero (S) (hS : S ∈ {S : Matrix (Fin 2) (Fin 2) ℝ | S.PosSemidef ∧
      ∀ i, S i i ∈ Icc 0 (ρ + 1)}) (h0 : |S 0 0 - ρ| + |S 1 1 - ρ| ≤ 0) :
      ‖∫ x, F x ∂multivariateGaussian 0 S - ∫ x, F x ∂multivariateGaussian 0
        !![ρ, max (-ρ) (min (S 0 1) ρ); max (-ρ) (min (S 0 1) ρ), ρ]‖ = 0 := by
    have h00 : S 0 0 = ρ := by
      linarith [abs_nonpos_iff.1 (by linarith [abs_nonneg (S 1 1 - ρ)] : |S 0 0 - ρ| ≤ 0)]
    have h11 : S 1 1 = ρ := by
      linarith [abs_nonpos_iff.1 (by linarith [abs_nonneg (S 0 0 - ρ)] : |S 1 1 - ρ| ≤ 0)]
    rw [of_truncated_eq_self hS.1 hρ h00 h11, sub_self, norm_zero]
  obtain ⟨δ, hδ, h⟩ := hK.exists_pos_forall_lt_imp_norm_lt
    (g := fun S => |S 0 0 - ρ| + |S 1 1 - ρ|)
    (f := fun S => ∫ x, F x ∂multivariateGaussian 0 S - ∫ x, F x ∂multivariateGaussian 0
        !![ρ, max (-ρ) (min (S 0 1) ρ); max (-ρ) (min (S 0 1) ρ), ρ])
    (by fun_prop)
    ((hG.mono hsub).sub (hG.comp hPc.continuousOn fun S _ =>
      posSemidef_of_truncated hρ _))
    hzero hε
  refine ⟨min δ 1, lt_min hδ one_pos, fun S hS hSδ => h S ⟨hS, fun i => ?_⟩
    (hSδ.trans_le (min_le_left _ _))⟩
  have h1 := hSδ.trans_le (min_le_right _ _)
  have h2 := le_abs_self (S 0 0 - ρ)
  have h3 := le_abs_self (S 1 1 - ρ)
  refine ⟨hS.diag_nonneg, ?_⟩
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one] <;>
    linarith [abs_nonneg (S 0 0 - ρ), abs_nonneg (S 1 1 - ρ)]

end ProbabilityTheory
