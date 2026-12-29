/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Talagrand.FieldInterpolation.InterpolatingFieldStein
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.IntegrableOfBound
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Iterated.IteratedBound
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Units
import LeanMachineLearning.ForMathlib.Data.Int.Order.Units
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.StandardVector.GaussianPiExp
import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaProduct
import LeanMachineLearning.SpinGlasses.Basic
import LeanMachineLearning.SpinGlasses.Talagrand.FieldInterpolation.InterpolatingExternalFieldStein

/-!
# The derivative of the interpolating pressure for a general field energy (Theorem 5.5.8)

Talagrand, *Spin Glasses* Vol. I, Section 5.5, the first paragraph of the proof of
Theorem 5.5.8, and Chapter 2, Section 2.4, (2.83): for `0 < s < 1` and `r ≥ 0`,
`∂p_{N,M,s}/∂s = I + II = -(r/2)(1 - q) - (1/2) ν_s((R₁₂ - q)(T - r))`,
with `I = -(1/2) ν_s((R₁₂ - q) T)` (Gaussian integration by parts in the field,
`InterpolatingFieldStein.lean`), `II = -(r/2)(1 - ν_s(R₁₂))` (Gaussian integration by parts in the
external field, `InterpolatingExternalFieldStein.lean`). The derivative formula itself is
`hasDerivAt_interpPressure_eq` (`InterpolatingPressureDerivative.lean`). This file depends on no
cavity or fixed-point file, so it serves both Chapter 2 and Chapter 5.

## Main declarations

* `SpinGlasses.integrable_integral_interp_pair_of_bound`: the Gibbs average over two replicas of a
  bounded measurable function is integrable in the disorder;
* `SpinGlasses.integrable_integral_interp_regrouped_pair_mul`: the integrability of the right-hand
  side of the next identity;
* `SpinGlasses.integral_interpEnergyDeriv_mul_comp_log_ibp`: the integration by parts of the whole
  energy derivative, multiplied by `g(log Z)`, where `Z` is the partition function;
* `SpinGlasses.hasDerivAt_interpPressure_of_field`: the formula for a general field energy
  satisfying `SmartPathFieldPotential`, with `T` replaced by `(N+1)⁻¹ ∑_k ∂_kV(S¹) ∂_kV(S²)`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Function Finset
open scoped NNReal SpinGlasses.FreeEnergyNotation

namespace SpinGlasses

variable {N M : ℕ}

/-- The Gibbs average over two replicas of a bounded jointly measurable function of the disorder
and the two replicas, multiplied by an integrable function of the disorder, is integrable. -/
theorem integrable_integral_interp_pair_mul {V : (Fin M → ℝ) → ℝ} (hV : Measurable V)
    {B : ℝ} (hB : ∀ S, V S ≤ B) (q r s : ℝ)
    {f : InterpDisorder N M → (Fin 2 → InterpState N M) → ℝ}
    (hf : Measurable fun p : InterpDisorder N M × (Fin 2 → InterpState N M) => f p.1 p.2)
    {C : ℝ} (hC : ∀ ω τ, |f ω τ| ≤ C) {F : InterpDisorder N M → ℝ}
    (hF : Integrable F (interpDisorderLaw N M)) :
    Integrable (fun ω => (∫ τ : Fin 2 → InterpState N M, f ω τ
      ∂(Measure.pi fun _ : Fin 2 => (interpBase N M).tilted (interpEnergy N M V q r s ω))) * F ω)
      (interpDisorderLaw N M) :=
  hF.bdd_mul (c := C)
    (measurable_integral_pi_tilted (μ := interpBase N M)
      (E := fun ω x => interpEnergy N M V q r s ω x)
      (measurable_interpEnergy_uncurry N M hV q r s) hf).aestronglyMeasurable
    (ae_of_all _ fun ω => by
      have := isProbabilityMeasure_tilted_interpEnergy_of_le N M hV hB q r s ω
      rw [Real.norm_eq_abs]
      exact abs_integral_le_of_forall_abs_le _ (hC ω))

/-- The Gibbs average over two replicas of a bounded jointly measurable function of the disorder
and the two replicas is integrable in the disorder. -/
theorem integrable_integral_interp_pair_of_bound {V : (Fin M → ℝ) → ℝ} (hV : Measurable V)
    {B : ℝ} (hB : ∀ S, |V S| ≤ B) (q r s : ℝ)
    {f : InterpDisorder N M → (Fin 2 → InterpState N M) → ℝ}
    (hf : Measurable fun p : InterpDisorder N M × (Fin 2 → InterpState N M) => f p.1 p.2)
    {C : ℝ} (hC : ∀ ω τ, |f ω τ| ≤ C) :
    Integrable (fun ω => ∫ τ : Fin 2 → InterpState N M, f ω τ
      ∂(Measure.pi fun _ : Fin 2 => (interpBase N M).tilted (interpEnergy N M V q r s ω)))
      (interpDisorderLaw N M) := by
  simpa only [mul_one] using integrable_integral_interp_pair_mul hV
    (fun S => le_of_abs_le (hB S)) q r s hf hC (integrable_const 1)

/-- The overlap of two configurations is at most one in absolute value. -/
private lemma abs_overlap_le_one (τ : Fin 2 → InterpState N M) :
    |(∑ i, (((τ 0).1 i : ℤ) : ℝ) * (((τ 1).1 i : ℤ) : ℝ)) / ((N : ℝ) + 1)| ≤ 1 := by
  simpa [dotProduct, div_eq_inv_mul] using abs_card_inv_mul_dotProduct_le_one
    (fun i => (((τ 0).1 i : ℤ) : ℝ)) (fun i => (((τ 1).1 i : ℤ) : ℝ))
    (fun i => Int.abs_units_cast_le_one _) (fun i => Int.abs_units_cast_le_one _)

variable {V : (Fin M → ℝ) → ℝ} {V' V'' : Fin M → (Fin M → ℝ) → ℝ} {B D D₂ : ℝ}

/-- The Gibbs average of the energy derivative, times a number, as the sum over the constraints
minus the term of the external field. -/
private lemma integral_interpEnergyDeriv_mul_eq (hV : SmartPathFieldPotential V V' V'' B D D₂)
    (q r s : ℝ) (ω : InterpDisorder N M) (G : ℝ) :
    (∫ x, interpEnergyDeriv N M V' q r s ω x
        ∂(interpBase N M).tilted (interpEnergy N M V q r s ω)) * G =
      ∑ k, (∫ x, interpFieldDeriv N M q s ω x k * V' k (interpField N M q s ω x)
        ∂(interpBase N M).tilted (interpEnergy N M V q r s ω)) * G -
      (∫ x, (2 * √(1 - s))⁻¹ * ∑ i, ((x.1 i : ℤ) : ℝ) * ω.2 i * √r
        ∂(interpBase N M).tilted (interpEnergy N M V q r s ω)) * G := by
  have := isProbabilityMeasure_tilted_interpEnergy_of_le N M hV.measurable hV.le q r s ω
  have hi (i : Fin (N + 1)) : Integrable (fun x : InterpState N M => ((x.1 i : ℤ) : ℝ))
      ((interpBase N M).tilted (interpEnergy N M V q r s ω)) :=
    integrable_of_measurable_bound (by fun_prop) fun x => (abs_unit_intCast (x.1 i)).le
  simp_rw [interpEnergyDeriv_def]
  rw [integral_sub
      (integrable_finsetSum _ fun k _ => integrable_interpFieldDeriv_mul_tilted hV q r s k ω)
      ((integrable_finsetSum _ fun i _ => ((hi i).mul_const _).mul_const _).const_mul _),
    integral_interp_fieldSum_eq_sum hV q r s ω, sub_mul, Finset.sum_mul]

/-- The Gibbs average of the regrouped two-replica kernel, in terms of the averages of the
single-constraint kernels and of the overlap. -/
private lemma integral_interp_regrouped_pair_eq (hV : SmartPathFieldPotential V V' V'' B D D₂)
    (q r s : ℝ) (ω : InterpDisorder N M) :
    ∫ τ : Fin 2 → InterpState N M,
        ((∑ i, (((τ 0).1 i : ℤ) : ℝ) * (((τ 1).1 i : ℤ) : ℝ)) / ((N : ℝ) + 1) - q) *
          (1 / ((N : ℝ) + 1) * ∑ k, V' k (interpField N M q s ω (τ 0)) *
            V' k (interpField N M q s ω (τ 1)) - r)
        ∂(Measure.pi fun _ : Fin 2 => (interpBase N M).tilted (interpEnergy N M V q r s ω)) =
      1 / ((N : ℝ) + 1) * (∑ k, ∫ τ : Fin 2 → InterpState N M,
        ((∑ i, (((τ 0).1 i : ℤ) : ℝ) * (((τ 1).1 i : ℤ) : ℝ)) / ((N : ℝ) + 1) - q) *
          V' k (interpField N M q s ω (τ 0)) * V' k (interpField N M q s ω (τ 1))
        ∂(Measure.pi fun _ : Fin 2 => (interpBase N M).tilted (interpEnergy N M V q r s ω))) -
      r * ((∫ τ : Fin 2 → InterpState N M,
        (∑ i, (((τ 0).1 i : ℤ) : ℝ) * (((τ 1).1 i : ℤ) : ℝ)) / ((N : ℝ) + 1)
        ∂(Measure.pi fun _ : Fin 2 =>
          (interpBase N M).tilted (interpEnergy N M V q r s ω))) - q) := by
  have := isProbabilityMeasure_tilted_interpEnergy_of_le N M hV.measurable hV.le q r s ω
  have hR : Integrable (fun τ : Fin 2 → InterpState N M =>
      (∑ i, (((τ 0).1 i : ℤ) : ℝ) * (((τ 1).1 i : ℤ) : ℝ)) / ((N : ℝ) + 1))
      (Measure.pi fun _ : Fin 2 => (interpBase N M).tilted (interpEnergy N M V q r s ω)) :=
    integrable_of_measurable_bound (by fun_prop) abs_overlap_le_one
  have hS : Integrable (fun τ : Fin 2 → InterpState N M => ∑ k,
      ((∑ i, (((τ 0).1 i : ℤ) : ℝ) * (((τ 1).1 i : ℤ) : ℝ)) / ((N : ℝ) + 1) - q) *
        V' k (interpField N M q s ω (τ 0)) * V' k (interpField N M q s ω (τ 1)))
      (Measure.pi fun _ : Fin 2 => (interpBase N M).tilted (interpEnergy N M V q r s ω)) :=
    integrable_finsetSum _ fun k _ => integrable_overlapPair hV q r s k ω
  have hRq : ∫ τ : Fin 2 → InterpState N M,
      ((∑ i, (((τ 0).1 i : ℤ) : ℝ) * (((τ 1).1 i : ℤ) : ℝ)) / ((N : ℝ) + 1) - q)
      ∂(Measure.pi fun _ : Fin 2 => (interpBase N M).tilted (interpEnergy N M V q r s ω)) =
      (∫ τ : Fin 2 → InterpState N M,
        (∑ i, (((τ 0).1 i : ℤ) : ℝ) * (((τ 1).1 i : ℤ) : ℝ)) / ((N : ℝ) + 1)
        ∂(Measure.pi fun _ : Fin 2 =>
          (interpBase N M).tilted (interpEnergy N M V q r s ω))) - q := by
    rw [integral_sub hR (integrable_const q)]
    simp
  rw [← integral_finsetSum _ fun k _ => integrable_overlapPair hV q r s k ω, ← hRq,
    ← integral_const_mul, ← integral_const_mul]
  refine (integral_congr_ae (ae_of_all _ fun τ => ?_)).trans
    (integral_sub (hS.const_mul _) ((hR.sub (integrable_const q)).const_mul r))
  simp only [mul_assoc, ← Finset.mul_sum]
  ring

/-- The Gibbs average of the regrouped two-replica kernel, multiplied by an integrable function of
the disorder, is integrable. -/
theorem integrable_integral_interp_regrouped_pair_mul
    (hV : SmartPathFieldPotential V V' V'' B D D₂) (q r s : ℝ) {F : InterpDisorder N M → ℝ}
    (hF : Integrable F (interpDisorderLaw N M)) :
    Integrable (fun ω => (∫ τ : Fin 2 → InterpState N M,
        ((∑ i, (((τ 0).1 i : ℤ) : ℝ) * (((τ 1).1 i : ℤ) : ℝ)) / ((N : ℝ) + 1) - q) *
          (1 / ((N : ℝ) + 1) * ∑ k, V' k (interpField N M q s ω (τ 0)) *
            V' k (interpField N M q s ω (τ 1)) - r)
        ∂(Measure.pi fun _ : Fin 2 => (interpBase N M).tilted (interpEnergy N M V q r s ω))) * F ω)
      (interpDisorderLaw N M) := by
  have hP (k : Fin M) := integrable_integral_interp_pair_mul hV.measurable hV.le q r s
    (measurable_overlapPair hV q s k) (abs_overlapPair_le hV q s k) hF
  have hR := integrable_integral_interp_pair_mul (N := N) hV.measurable hV.le q r s
    (f := fun _ τ => (∑ i, (((τ 0).1 i : ℤ) : ℝ) * (((τ 1).1 i : ℤ) : ℝ)) / ((N : ℝ) + 1))
    (by fun_prop) (fun _ => abs_overlap_le_one) hF
  simp only [integral_interp_regrouped_pair_eq hV q r s]
  refine (((integrable_finsetSum Finset.univ fun k _ => hP k).const_mul (1 / ((N : ℝ) + 1))).sub
    ((hR.sub (hF.const_mul q)).const_mul r)).congr (ae_of_all _ fun ω => ?_)
  simp only [Pi.sub_apply, ← Finset.sum_mul]
  ring

/-- The average of `(c S - r (R - q)) (D - G)`, split into its four terms. -/
private lemma integral_affine_sub_mul_sub {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {S R D G : Ω → ℝ} (c r q : ℝ) (hS : Integrable (fun ω => S ω * (D ω - G ω)) P)
    (hR : Integrable (fun ω => R ω * (D ω - G ω)) P) (hD : Integrable D P) (hG : Integrable G P) :
    ∫ ω, (c * S ω - r * (R ω - q)) * (D ω - G ω) ∂P =
      c * ∫ ω, S ω * (D ω - G ω) ∂P - r * ∫ ω, R ω * (D ω - G ω) ∂P +
        r * q * (∫ ω, D ω ∂P - ∫ ω, G ω ∂P) := by
  have h1 : Integrable (fun ω => c * (S ω * (D ω - G ω)) - r * (R ω * (D ω - G ω))) P :=
    (hS.const_mul c).sub (hR.const_mul r)
  have h2 : Integrable (fun ω => r * q * (D ω - G ω)) P := (hD.sub hG).const_mul _
  calc _ = ∫ ω, (c * (S ω * (D ω - G ω)) - r * (R ω * (D ω - G ω)) + r * q * (D ω - G ω)) ∂P :=
        integral_congr_ae (ae_of_all _ fun ω => by ring)
    _ = ∫ ω, (c * (S ω * (D ω - G ω)) - r * (R ω * (D ω - G ω))) ∂P +
          ∫ ω, r * q * (D ω - G ω) ∂P := integral_add h1 h2
    _ = _ := by
        rw [integral_sub (hS.const_mul c) (hR.const_mul r)]
        simp only [integral_const_mul, integral_sub hD hG]

/-- **Gaussian integration by parts on the energy derivative, with a function of the free energy**
(Theorem 5.5.8, `I + II`, and Chapter 2, (2.107)--(2.108)). For `0 < s < 1`, `q ∈ [0, 1]`, `r ≥ 0`
and a field energy `V` satisfying `SmartPathFieldPotential`, with `Z` the partition function and
`T = (N+1)⁻¹ ∑_k ∂_kV(S¹) ∂_kV(S²)`, `R₁₂ = (N+1)⁻¹ ∑_i σ¹_i σ²_i`,
`(N+1)⁻¹ 𝔼[⟨∂_sE⟩ g(log Z)]` is
`(1/2) 𝔼[⟨(R₁₂ - q)(T - r)⟩ (g' - g)(log Z)] - (rq/2) 𝔼[g'(log Z)] - (r(1-q)/2) 𝔼[g(log Z)]`,
if `g(log Z)`, `g'(log Z)` and the products of `g(log Z)` with the Gaussians of the disorder are
integrable. -/
theorem integral_interpEnergyDeriv_mul_comp_log_ibp
    (hV : SmartPathFieldPotential V V' V'' B D D₂) {q : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) 1)
    {r : ℝ} (hr : 0 ≤ r) {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) {g : ℝ → ℝ}
    (hg : Differentiable ℝ g)
    (hcg : ∀ k j, Integrable (fun ω => interpQuenchedCoord N M k j ω *
      g (Real.log (∫ x, Real.exp (interpEnergy N M V q r s ω x) ∂interpBase N M)))
      (interpDisorderLaw N M))
    (hzg : ∀ i, Integrable (fun ω => ω.2 i *
      g (Real.log (∫ x, Real.exp (interpEnergy N M V q r s ω x) ∂interpBase N M)))
      (interpDisorderLaw N M))
    (hgi : Integrable (fun ω =>
      g (Real.log (∫ x, Real.exp (interpEnergy N M V q r s ω x) ∂interpBase N M)))
      (interpDisorderLaw N M))
    (hg' : Integrable (fun ω =>
      deriv g (Real.log (∫ x, Real.exp (interpEnergy N M V q r s ω x) ∂interpBase N M)))
      (interpDisorderLaw N M)) :
    1 / ((N : ℝ) + 1) * ∫ ω, (∫ x, interpEnergyDeriv N M V' q r s ω x
        ∂(interpBase N M).tilted (interpEnergy N M V q r s ω)) *
      g (Real.log (∫ x, Real.exp (interpEnergy N M V q r s ω x) ∂interpBase N M))
        ∂interpDisorderLaw N M =
      1 / 2 * ∫ ω, (∫ τ : Fin 2 → InterpState N M,
          ((∑ i, (((τ 0).1 i : ℤ) : ℝ) * (((τ 1).1 i : ℤ) : ℝ)) / ((N : ℝ) + 1) - q) *
          (1 / ((N : ℝ) + 1) * ∑ k, V' k (interpField N M q s ω (τ 0)) *
            V' k (interpField N M q s ω (τ 1)) - r)
          ∂(Measure.pi fun _ : Fin 2 => (interpBase N M).tilted (interpEnergy N M V q r s ω))) *
        (deriv g (Real.log (∫ x, Real.exp (interpEnergy N M V q r s ω x) ∂interpBase N M)) -
          g (Real.log (∫ x, Real.exp (interpEnergy N M V q r s ω x) ∂interpBase N M)))
        ∂interpDisorderLaw N M -
      r * q / 2 * ∫ ω,
        deriv g (Real.log (∫ x, Real.exp (interpEnergy N M V q r s ω x) ∂interpBase N M))
        ∂interpDisorderLaw N M -
      r * (1 - q) / 2 * ∫ ω,
        g (Real.log (∫ x, Real.exp (interpEnergy N M V q r s ω x) ∂interpBase N M))
        ∂interpDisorderLaw N M := by
  have hf (k : Fin M) :=
    integrable_and_integral_interp_fieldDeriv_mul_comp_log_ibp hV hq r hs k hg (hcg k) hgi hg'
  have he := integrable_and_integral_interp_external_field_mul_comp_log_ibp hV.measurable hV.le q hr
    hs.2 hg hzg hgi hg'
  have hP (k : Fin M) := integrable_integral_interp_pair_mul hV.measurable hV.le q r s
    (measurable_overlapPair hV q s k) (abs_overlapPair_le hV q s k) (hg'.sub hgi)
  have hR := integrable_integral_interp_pair_mul (N := N) hV.measurable hV.le q r s
    (f := fun _ τ => (∑ i, (((τ 0).1 i : ℤ) : ℝ) * (((τ 1).1 i : ℤ) : ℝ)) / ((N : ℝ) + 1))
    (by fun_prop) (fun _ => abs_overlap_le_one) (hg'.sub hgi)
  simp only [Pi.sub_apply] at hP hR
  simp only [integral_interpEnergyDeriv_mul_eq hV q r s, integral_interp_regrouped_pair_eq hV q r s]
  have hfield := (integral_finsetSum Finset.univ fun k _ => (hf k).1).trans
    ((Finset.sum_congr rfl fun k _ => (hf k).2).trans ((Finset.mul_sum _ _ _).symm.trans
      (congrArg _ (integral_finsetSum Finset.univ fun k _ => hP k).symm)))
  have hext := he.2.trans (congrArg _ (integral_add hgi hR))
  rw [integral_sub (integrable_finsetSum _ fun k _ => (hf k).1) he.1, mul_sub, hfield, hext]
  have hS := integrable_finsetSum Finset.univ fun k _ => hP k
  simp only [← Finset.sum_mul] at hS ⊢
  rw [integral_affine_sub_mul_sub _ r q hS hR hg' hgi]
  ring

/-- **The derivative of the interpolating pressure for a general field energy**
(Theorem 5.5.8, `∂p_{N,M,s}/∂s = I + II`, after Gaussian integration by parts). For `0 < s < 1`,
`q ∈ [0, 1]`, `r ≥ 0` and a field energy `V` satisfying `SmartPathFieldPotential`,
`∂p_s/∂s = -(r/2)(1 - q) - (1/2) ν_s((R₁₂ - q)(T - r))`,
`T = (N+1)⁻¹ ∑_k ∂_kV(S¹) ∂_kV(S²)`, `R₁₂ = (N+1)⁻¹ ∑_i σ¹_i σ²_i`. -/
theorem hasDerivAt_interpPressure_of_field
    (hV : SmartPathFieldPotential V V' V'' B D D₂) {q : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) 1)
    {r : ℝ} (hr : 0 ≤ r) {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (interpPressure N M V q r)
      (-(r / 2) * (1 - q) - 1 / 2 *
        𝔼ᵢ⟨((∑ i, (((τ 0).1 i : ℤ) : ℝ) * (((τ 1).1 i : ℤ) : ℝ)) / ((N : ℝ) + 1) - q) *
            (1 / ((N : ℝ) + 1) * ∑ k, V' k (interpField N M q s ω (τ 0)) *
              V' k (interpField N M q s ω (τ 1)) - r)⟩[N, M, ω, τ; V, q, r, s]) s := by
  refine (hasDerivAt_interpPressure_eq N M hV.hasFDerivAt hV.abs_le hV.abs_partial_le q r hs
    ).congr_deriv ?_
  have hz (i : Fin (N + 1)) :
      Integrable (fun ω : InterpDisorder N M => ω.2 i * 1) (interpDisorderLaw N M) := by
    rw [interpDisorderLaw_def]
    exact (memLp_one_iff_integrable.1
      ((memLp_coord_pi_gaussianReal i 1).comp_snd _)).mul_const 1
  have h := integral_interpEnergyDeriv_mul_comp_log_ibp (N := N) hV hq hr hs (g := fun _ => 1)
    (differentiable_const 1) (fun k j => (integrable_interpQuenchedCoord N M k j).mul_const 1) hz
    (integrable_const 1) (by simp)
  simp only [mul_one, deriv_const, zero_sub, mul_neg, integral_neg, integral_zero, mul_zero,
    sub_zero, integral_const, probReal_univ, smul_eq_mul] at h
  rw [h]
  ring

end SpinGlasses
