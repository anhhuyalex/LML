/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.InterpFieldStein
public import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.CavityModel
public import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.SmartPathDerivative

/-!
# The derivative of the interpolating pressure (Theorem 5.5.8)

Talagrand, *Spin Glasses* Vol. I, Section 5.5, the first paragraph of the proof of
Theorem 5.5.8: for `0 < s < 1` and `r ≥ 0`,
`∂p_{N,M,s}/∂s = I + II = -(r/2)(1 - q) - (1/2) ν_s((R₁₂ - q)(T - r))`,
with `I = -(1/2) ν_s((R₁₂ - q) T)` (Gaussian integration by parts in the field,
`InterpFieldStein.lean`), `II = -(r/2)(1 - ν_s(R₁₂))` (Gaussian integration by parts in the
external field, `InterpExternalField.lean`) and `T` the two-replica product `interpPairProduct`.
The derivative formula itself is `hasDerivAt_interpPressure_eq` (`InterpPressureDerivative.lean`).

## Main declarations

* `SpinGlasses.hasDerivAt_interpPressure_of_field`: the formula for a general field energy
  satisfying `SmartPathFieldPotential`, with `T` replaced by `(N+1)⁻¹ ∑_k ∂_kV(S¹) ∂_kV(S²)`;
* `SpinGlasses.interpPairProduct_eq`: for `V = pairFieldEnergy ((N+1)⁻¹) u` this is
  `interpPairProduct`;
* `SpinGlasses.hasDerivAt_interpPressure`: **the derivative of `s ↦ p_{N,M,s}`** for the
  two-body energy of (5.11), the regrouped form used in (5.105).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Function Finset
open scoped NNReal SpinGlasses.FreeEnergyNotation

namespace SpinGlasses

variable {N M : ℕ}

/-- For the two-body energy `pairFieldEnergy ((N+1)⁻¹) u`, the sum
`(N+1)⁻¹ ∑_k ∂_kV(S¹) ∂_kV(S²)` of the products of partial derivatives of the two replicas is the
three-index sum `interpPairProduct` of (5.105). -/
theorem interpPairProduct_eq (w : ℝ → ℝ → ℝ) (q s : ℝ) (ω : InterpDisorder N M)
    (τ : Fin 2 → InterpState N M) :
    interpPairProduct N M w q s ω τ = 1 / ((N : ℝ) + 1) * ∑ k : Fin M,
      pairFieldPartial (1 / ((N : ℝ) + 1)) w k (interpField N M q s ω (τ 0)) *
        pairFieldPartial (1 / ((N : ℝ) + 1)) w k (interpField N M q s ω (τ 1)) := by
  simp only [interpPairProduct, pairFieldPartial_def]
  rw [show (1 / ((N : ℝ) + 1)) ^ 3 = (1 / ((N : ℝ) + 1)) * (1 / ((N : ℝ) + 1)) ^ 2 by ring,
    mul_assoc]
  refine congrArg _ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mul_mul_mul_comm, Finset.sum_mul_sum]
  ring

/-- The Gibbs average over two replicas of a bounded jointly measurable function of the disorder
and the two replicas is integrable in the disorder. -/
theorem integrable_integral_interp_pair_of_bound {V : (Fin M → ℝ) → ℝ} (hV : Measurable V)
    {B : ℝ} (hB : ∀ S, |V S| ≤ B) (q r s : ℝ)
    {f : InterpDisorder N M → (Fin 2 → InterpState N M) → ℝ}
    (hf : Measurable fun p : InterpDisorder N M × (Fin 2 → InterpState N M) => f p.1 p.2)
    {C : ℝ} (hC : ∀ ω τ, |f ω τ| ≤ C) :
    Integrable (fun ω => ∫ τ : Fin 2 → InterpState N M, f ω τ
      ∂(Measure.pi fun _ : Fin 2 => (interpBase N M).tilted (interpEnergy N M V q r s ω)))
      (interpDisorderLaw N M) :=
  Integrable.of_bound (C := C)
    (measurable_integral_pi_tilted (μ := interpBase N M)
      (E := fun ω x => interpEnergy N M V q r s ω x)
      (measurable_interpEnergy_uncurry N M hV q r s) hf).aestronglyMeasurable
    (ae_of_all _ fun ω => by
      have := isProbabilityMeasure_tilted_interpEnergy_of_le N M hV
        (fun S => le_of_abs_le (hB S)) q r s ω
      rw [Real.norm_eq_abs]
      exact abs_integral_le_of_forall_abs_le _ (hC ω))

/-- **The derivative of the interpolating pressure for a general field energy**
(Theorem 5.5.8, `∂p_{N,M,s}/∂s = I + II`, after Gaussian integration by parts). For `0 < s < 1`,
`q ∈ [0, 1]`, `r ≥ 0` and a field energy `V` satisfying `SmartPathFieldPotential`,
`∂p_s/∂s = -(r/2)(1 - q) - (1/2) ν_s((R₁₂ - q)(T - r))`,
`T = (N+1)⁻¹ ∑_k ∂_kV(S¹) ∂_kV(S²)`, `R₁₂ = (N+1)⁻¹ ∑_i σ¹_i σ²_i`. -/
theorem hasDerivAt_interpPressure_of_field {V : (Fin M → ℝ) → ℝ}
    {V' V'' : Fin M → (Fin M → ℝ) → ℝ} {B D D₂ : ℝ}
    (hV : SmartPathFieldPotential V V' V'' B D D₂) {q : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) 1)
    {r : ℝ} (hr : 0 ≤ r) {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (interpPressure N M V q r)
      (-(r / 2) * (1 - q) - 1 / 2 *
        𝔼ᵢ⟨((∑ i, (((τ 0).1 i : ℤ) : ℝ) * (((τ 1).1 i : ℤ) : ℝ)) / ((N : ℝ) + 1) - q) *
            (1 / ((N : ℝ) + 1) * ∑ k, V' k (interpField N M q s ω (τ 0)) *
              V' k (interpField N M q s ω (τ 1)) - r)⟩[N, M, ω, τ; V, q, r, s]) s := by
  have hVm := hV.measurable
  have hprob := fun ω => isProbabilityMeasure_tilted_interpEnergy_of_le N M hVm hV.le q r s ω
  refine (hasDerivAt_interpPressure_eq N M hV.hasFDerivAt hV.abs_le hV.abs_partial_le q r hs
    ).congr_deriv ?_
  have hI2 := integral_interp_fieldSum_ibp (N := N) hV hq r hs
  have hI3 := integral_interp_external_field_ibp N M hVm hV.abs_le q hr hs.2
  have hAi (ω : InterpDisorder N M) : Integrable (fun x : InterpState N M =>
      ∑ k, V' k (interpField N M q s ω x) * interpFieldDeriv N M q s ω x k)
      ((interpBase N M).tilted (interpEnergy N M V q r s ω)) :=
    integrable_finsetSum _ fun k _ => integrable_interpFieldDeriv_mul_tilted hV q r s k ω
  have hBm : Measurable fun p : InterpDisorder N M × InterpState N M =>
      (2 * √(1 - s))⁻¹ * ∑ i, ((p.2.1 i : ℤ) : ℝ) * p.1.2 i * √r := by fun_prop
  have hBb (ω : InterpDisorder N M) (x : InterpState N M) :
      |(2 * √(1 - s))⁻¹ * ∑ i, ((x.1 i : ℤ) : ℝ) * ω.2 i * √r| ≤
        (2 * √(1 - s))⁻¹ * ∑ i, |ω.2 i| * √r := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (2 * √(1 - s))⁻¹)]
    refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun i _ => le_of_eq ?_)) (by positivity)
    rw [abs_mul, abs_mul, abs_units_cast_eq_one, one_mul, abs_of_nonneg (Real.sqrt_nonneg r)]
  have hBi (ω : InterpDisorder N M) : Integrable (fun x : InterpState N M =>
      (2 * √(1 - s))⁻¹ * ∑ i, ((x.1 i : ℤ) : ℝ) * ω.2 i * √r)
      ((interpBase N M).tilted (interpEnergy N M V q r s ω)) := by
    have := hprob ω
    exact Integrable.of_bound (Measurable.of_uncurry_left (x := ω)
      (f := fun (ω : InterpDisorder N M) (x : InterpState N M) =>
        (2 * √(1 - s))⁻¹ * ∑ i, ((x.1 i : ℤ) : ℝ) * ω.2 i * √r) hBm).aestronglyMeasurable _
      (ae_of_all _ fun x => by
        rw [Real.norm_eq_abs]; exact hBb ω x)
  have hBo : Integrable (fun ω : InterpDisorder N M => ∫ x, (2 * √(1 - s))⁻¹ *
      ∑ i, ((x.1 i : ℤ) : ℝ) * ω.2 i * √r
      ∂(interpBase N M).tilted (interpEnergy N M V q r s ω)) (interpDisorderLaw N M) := by
    refine ((integrable_finsetSum (Finset.univ : Finset (Fin (N + 1))) fun i _ =>
      (integrable_abs_interpDisorder_z' N M i).mul_const √r).const_mul (2 * √(1 - s))⁻¹).mono'
      (measurable_integral_tilted_dep (μ := interpBase N M)
        (e := fun ω x => interpEnergy N M V q r s ω x)
        (Y := fun ω x => (2 * √(1 - s))⁻¹ * ∑ i, ((x.1 i : ℤ) : ℝ) * ω.2 i * √r)
        (measurable_interpEnergy_uncurry N M hVm q r s) hBm).aestronglyMeasurable
      (ae_of_all _ fun ω => ?_)
    have := hprob ω
    rw [Real.norm_eq_abs]
    exact abs_integral_le_of_forall_abs_le _ (hBb ω)
  have hsplit : ∫ ω, ∫ x, interpEnergyDeriv N M V' q r s ω x
      ∂(interpBase N M).tilted (interpEnergy N M V q r s ω) ∂interpDisorderLaw N M =
      (∫ ω, ∫ x, ∑ k, V' k (interpField N M q s ω x) * interpFieldDeriv N M q s ω x k
        ∂(interpBase N M).tilted (interpEnergy N M V q r s ω) ∂interpDisorderLaw N M) -
      ∫ ω, ∫ x, (2 * √(1 - s))⁻¹ * ∑ i, ((x.1 i : ℤ) : ℝ) * ω.2 i * √r
        ∂(interpBase N M).tilted (interpEnergy N M V q r s ω) ∂interpDisorderLaw N M := by
    simp_rw [interpEnergyDeriv_def]
    simp_rw [integral_sub (hAi _) (hBi _)]
    exact integral_sub (integrable_integral_interp_fieldSum hV hq r hs) hBo
  have hRm : Measurable fun p : InterpDisorder N M × (Fin 2 → InterpState N M) =>
      (∑ i, (((p.2 0).1 i : ℤ) : ℝ) * (((p.2 1).1 i : ℤ) : ℝ)) / ((N : ℝ) + 1) := by
    fun_prop
  have hRb (τ : Fin 2 → InterpState N M) :
      |(∑ i, (((τ 0).1 i : ℤ) : ℝ) * (((τ 1).1 i : ℤ) : ℝ)) / ((N : ℝ) + 1)| ≤ 1 := by
    simpa [dotProduct, div_eq_inv_mul] using abs_card_inv_mul_dotProduct_le_one
      (fun i => (((τ 0).1 i : ℤ) : ℝ)) (fun i => (((τ 1).1 i : ℤ) : ℝ))
      (fun i => abs_units_cast_le_one _) (fun i => abs_units_cast_le_one _)
  have hSi (ω : InterpDisorder N M) : Integrable (fun τ : Fin 2 → InterpState N M =>
      ((∑ i, (((τ 0).1 i : ℤ) : ℝ) * (((τ 1).1 i : ℤ) : ℝ)) / ((N : ℝ) + 1) - q) *
        ∑ k, V' k (interpField N M q s ω (τ 0)) * V' k (interpField N M q s ω (τ 1)))
      (Measure.pi fun _ : Fin 2 => (interpBase N M).tilted (interpEnergy N M V q r s ω)) := by
    refine (integrable_finsetSum (Finset.univ : Finset (Fin M)) fun k _ =>
      integrable_overlapPair hV q r s k ω).congr (ae_of_all _ fun τ => ?_)
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  have hRi (ω : InterpDisorder N M) : Integrable (fun τ : Fin 2 → InterpState N M =>
      (∑ i, (((τ 0).1 i : ℤ) : ℝ) * (((τ 1).1 i : ℤ) : ℝ)) / ((N : ℝ) + 1))
      (Measure.pi fun _ : Fin 2 => (interpBase N M).tilted (interpEnergy N M V q r s ω)) := by
    have := hprob ω
    exact Integrable.of_bound (Measurable.of_uncurry_left (x := ω)
      (f := fun (_ : InterpDisorder N M) (τ : Fin 2 → InterpState N M) =>
        (∑ i, (((τ 0).1 i : ℤ) : ℝ) * (((τ 1).1 i : ℤ) : ℝ)) / ((N : ℝ) + 1)) hRm
        ).aestronglyMeasurable _ (ae_of_all _ fun τ => by rw [Real.norm_eq_abs]; exact hRb τ)
  have hpt (ω : InterpDisorder N M) : ∫ τ : Fin 2 → InterpState N M,
      ((∑ i, (((τ 0).1 i : ℤ) : ℝ) * (((τ 1).1 i : ℤ) : ℝ)) / ((N : ℝ) + 1) - q) *
        (1 / ((N : ℝ) + 1) * ∑ k, V' k (interpField N M q s ω (τ 0)) *
          V' k (interpField N M q s ω (τ 1)) - r)
      ∂(Measure.pi fun _ : Fin 2 => (interpBase N M).tilted (interpEnergy N M V q r s ω)) =
      1 / ((N : ℝ) + 1) * (∫ τ : Fin 2 → InterpState N M,
        ((∑ i, (((τ 0).1 i : ℤ) : ℝ) * (((τ 1).1 i : ℤ) : ℝ)) / ((N : ℝ) + 1) - q) *
          ∑ k, V' k (interpField N M q s ω (τ 0)) * V' k (interpField N M q s ω (τ 1))
        ∂(Measure.pi fun _ : Fin 2 => (interpBase N M).tilted (interpEnergy N M V q r s ω))) -
      r * ((∫ τ : Fin 2 → InterpState N M,
        (∑ i, (((τ 0).1 i : ℤ) : ℝ) * (((τ 1).1 i : ℤ) : ℝ)) / ((N : ℝ) + 1)
        ∂(Measure.pi fun _ : Fin 2 => (interpBase N M).tilted (interpEnergy N M V q r s ω))) -
        q) := by
    have := hprob ω
    have e : ∀ τ : Fin 2 → InterpState N M,
        ((∑ i, (((τ 0).1 i : ℤ) : ℝ) * (((τ 1).1 i : ℤ) : ℝ)) / ((N : ℝ) + 1) - q) *
          (1 / ((N : ℝ) + 1) * ∑ k, V' k (interpField N M q s ω (τ 0)) *
            V' k (interpField N M q s ω (τ 1)) - r) =
        1 / ((N : ℝ) + 1) * (((∑ i, (((τ 0).1 i : ℤ) : ℝ) * (((τ 1).1 i : ℤ) : ℝ)) /
          ((N : ℝ) + 1) - q) * ∑ k, V' k (interpField N M q s ω (τ 0)) *
            V' k (interpField N M q s ω (τ 1))) -
        r * ((∑ i, (((τ 0).1 i : ℤ) : ℝ) * (((τ 1).1 i : ℤ) : ℝ)) / ((N : ℝ) + 1) - q) :=
      fun τ => by ring
    have hRq : Integrable (fun τ : Fin 2 → InterpState N M =>
        (∑ i, (((τ 0).1 i : ℤ) : ℝ) * (((τ 1).1 i : ℤ) : ℝ)) / ((N : ℝ) + 1) - q)
        (Measure.pi fun _ : Fin 2 => (interpBase N M).tilted (interpEnergy N M V q r s ω)) :=
      (hRi ω).sub (integrable_const q)
    simp_rw [e]
    rw [integral_sub ((hSi ω).const_mul _) (hRq.const_mul r), integral_const_mul,
      integral_const_mul, integral_sub (hRi ω) (integrable_const q)]
    simp
  have hFo : Integrable (fun ω : InterpDisorder N M => ∫ τ : Fin 2 → InterpState N M,
      ((∑ i, (((τ 0).1 i : ℤ) : ℝ) * (((τ 1).1 i : ℤ) : ℝ)) / ((N : ℝ) + 1) - q) *
        ∑ k, V' k (interpField N M q s ω (τ 0)) * V' k (interpField N M q s ω (τ 1))
      ∂(Measure.pi fun _ : Fin 2 => (interpBase N M).tilted (interpEnergy N M V q r s ω)))
      (interpDisorderLaw N M) := by
    simp_rw [integral_overlapPair_sum_eq_sum hV q r s]
    exact integrable_finsetSum _ fun k _ => integrable_integral_overlapPair hV q r s k
  have hGo : Integrable (fun ω : InterpDisorder N M => ∫ τ : Fin 2 → InterpState N M,
      (∑ i, (((τ 0).1 i : ℤ) : ℝ) * (((τ 1).1 i : ℤ) : ℝ)) / ((N : ℝ) + 1)
      ∂(Measure.pi fun _ : Fin 2 => (interpBase N M).tilted (interpEnergy N M V q r s ω)))
      (interpDisorderLaw N M) :=
    integrable_integral_interp_pair_of_bound hVm hV.abs_le q r s
      (f := fun _ τ => (∑ i, (((τ 0).1 i : ℤ) : ℝ) * (((τ 1).1 i : ℤ) : ℝ)) / ((N : ℝ) + 1))
      hRm (fun _ τ => hRb τ)
  have hGq : Integrable (fun ω : InterpDisorder N M => (∫ τ : Fin 2 → InterpState N M,
      (∑ i, (((τ 0).1 i : ℤ) : ℝ) * (((τ 1).1 i : ℤ) : ℝ)) / ((N : ℝ) + 1)
      ∂(Measure.pi fun _ : Fin 2 => (interpBase N M).tilted (interpEnergy N M V q r s ω))) - q)
      (interpDisorderLaw N M) := hGo.sub (integrable_const q)
  have hT : ∫ ω, ∫ τ : Fin 2 → InterpState N M,
      ((∑ i, (((τ 0).1 i : ℤ) : ℝ) * (((τ 1).1 i : ℤ) : ℝ)) / ((N : ℝ) + 1) - q) *
        (1 / ((N : ℝ) + 1) * ∑ k, V' k (interpField N M q s ω (τ 0)) *
          V' k (interpField N M q s ω (τ 1)) - r)
      ∂(Measure.pi fun _ : Fin 2 => (interpBase N M).tilted (interpEnergy N M V q r s ω))
      ∂interpDisorderLaw N M =
      1 / ((N : ℝ) + 1) * (∫ ω, ∫ τ : Fin 2 → InterpState N M,
        ((∑ i, (((τ 0).1 i : ℤ) : ℝ) * (((τ 1).1 i : ℤ) : ℝ)) / ((N : ℝ) + 1) - q) *
          ∑ k, V' k (interpField N M q s ω (τ 0)) * V' k (interpField N M q s ω (τ 1))
        ∂(Measure.pi fun _ : Fin 2 => (interpBase N M).tilted (interpEnergy N M V q r s ω))
        ∂interpDisorderLaw N M) -
      r * ((∫ ω, ∫ τ : Fin 2 → InterpState N M,
        (∑ i, (((τ 0).1 i : ℤ) : ℝ) * (((τ 1).1 i : ℤ) : ℝ)) / ((N : ℝ) + 1)
        ∂(Measure.pi fun _ : Fin 2 => (interpBase N M).tilted (interpEnergy N M V q r s ω))
        ∂interpDisorderLaw N M) - q) := by
    simp_rw [hpt]
    rw [integral_sub (hFo.const_mul _) (hGq.const_mul r), integral_const_mul,
      integral_const_mul, integral_sub hGo (integrable_const q)]
    simp
  rw [hsplit, mul_sub, hI3, hI2, hT]
  ring

/-- **The derivative of the interpolating pressure** (Theorem 5.5.8, end of the first paragraph of
the proof). For the two-body energy `pairFieldEnergy ((N+1)⁻¹) u` of (5.11), `0 < s < 1`,
`q ∈ [0, 1]` and `r ≥ 0`,
`∂p_{N,M,s}/∂s = -(r/2)(1 - q) - (1/2) ν_s((R₁₂ - q)(T - r))`, where `ν_s` is the average
`𝔼ᵢ⟨·⟩` of two replicas and `T = interpPairProduct` is the three-index sum of (5.105). Here
`-(1/2) ν_s((R₁₂ - q) T)` comes from Gaussian integration by parts in the field and
`-(r/2)(1 - ν_s(R₁₂))` from that in the external field. No symmetry of `u` is needed: the
second partial of `u` is `w(y, x)` by `PairPotential.hasFDerivAt`. -/
theorem hasDerivAt_interpPressure {u w w₁ w₂ w₁₁ w₁₂ w₂₂ : ℝ → ℝ → ℝ} {D : ℝ}
    (hu : PairPotentialTwo u w w₁ w₂ w₁₁ w₁₂ w₂₂ D) (N M : ℕ) {q : ℝ}
    (hq : q ∈ Set.Icc (0 : ℝ) 1) {r : ℝ} (hr : 0 ≤ r) {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (fun s' : ℝ => interpPressure N M (pairFieldEnergy (1 / ((N : ℝ) + 1)) u) q r s')
      (-(r / 2) * (1 - q) - 1 / 2 *
        𝔼ᵢ⟨((∑ i, (((τ 0).1 i : ℤ) : ℝ) * (((τ 1).1 i : ℤ) : ℝ)) / ((N : ℝ) + 1) - q) *
            (interpPairProduct N M w q s ω τ - r)⟩[N, M, ω, τ;
          pairFieldEnergy (1 / ((N : ℝ) + 1)) u, q, r, s]) s := by
  have h := hasDerivAt_interpPressure_of_field (N := N)
    (hu.toPairPotential.toField (M := M) (1 / ((N : ℝ) + 1))) hq hr hs
  simp_rw [← interpPairProduct_eq] at h
  exact h

end SpinGlasses
