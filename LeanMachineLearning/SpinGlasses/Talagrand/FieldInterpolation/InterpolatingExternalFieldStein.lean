/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Talagrand.FieldInterpolation.InterpolatingPressureDerivative
public import LeanMachineLearning.ForMathlib.Probability.Gibbs.IBPLinear
public import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaProduct
public import LeanMachineLearning.ForMathlib.Probability.Moments.GaussianGram
public import LeanMachineLearning.ForMathlib.Probability.Moments.GaussianPiLinearForm
public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.PiFinMul

/-!
# The external-field term of the interpolating pressure derivative (Talagrand Section 5.5)

In the derivative of `s ↦ p_{N,M,s}` (`hasDerivAt_interpPressure_eq`) the external-field part of
`interpEnergyDeriv` is `-(2 √(1-s))⁻¹ ∑_i σ_i z'_i √r`. Since the interpolating energy is linear
in the Gaussian vector `z' = (z'_i)` for fixed `(g, z)`, Gaussian integration by parts in `z'_i`
evaluates its Gibbs average, with no heuristic principle.

## Main declarations

* `SpinGlasses.integral_interp_external_field_ibp_coord`: the coordinate identity
  `E z'_i ⟨σ_i⟩ = √(1-s) √r E (1 - ⟨σ¹_i σ²_i⟩)` at fixed `(g, z)`;
* `SpinGlasses.integral_interp_external_field_ibp`: after summation over `i`,
  `(N+1)⁻¹ ν_s((2 √(1-s))⁻¹ ∑_i σ_i z'_i √r) = (r/2) (1 - ν_s(R₁₂))`, for any measurable field
  energy `V` with `|V| ≤ B`, `r ≥ 0` and `s < 1`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Function Finset
open scoped NNReal SpinGlasses.FreeEnergyNotation

namespace SpinGlasses

/-- **Gaussian integration by parts in one coordinate `z'_i` of the external field**, at fixed
`(g, z)`. The interpolating energy is `D(x) + ∑_j z'_j c σ_j` with `c = √(1-s) √r`, so
`E z'_i ⟨σ_i⟩ = c E (1 - ⟨σ¹_i σ²_i⟩)`, the replicas being independent copies of the Gibbs law. -/
theorem integral_interp_external_field_ibp_coord (N M : ℕ) {V : (Fin M → ℝ) → ℝ}
    (hV : Measurable V) {B : ℝ} (hB : ∀ S, |V S| ≤ B) (q r s : ℝ)
    (gz : (Fin M → Fin (N + 1) → ℝ) × (Fin M → ℝ)) (i : Fin (N + 1)) :
    ∫ z' : Fin (N + 1) → ℝ, z' i * ∫ x, ((x.1 i : ℤ) : ℝ)
        ∂(interpBase N M).tilted (interpEnergy N M V q r s (gz, z'))
      ∂(Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1) =
    (√(1 - s) * √r) * ∫ z' : Fin (N + 1) → ℝ,
      (1 - ∫ τ : Fin 2 → InterpState N M, (((τ 0).1 i : ℤ) : ℝ) * (((τ 1).1 i : ℤ) : ℝ)
        ∂(Measure.pi fun _ : Fin 2 => (interpBase N M).tilted
          (interpEnergy N M V q r s (gz, z'))))
      ∂(Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1) := by
  let c : ℝ := √(1 - s) * √r
  let P : Measure (Fin (N + 1) → ℝ) := Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1
  let D : InterpState N M → ℝ := fun x => V (interpField N M q s (gz, 0) x)
  let X : Fin (N + 1) → InterpState N M → ℝ := fun j x => c * ((x.1 j : ℤ) : ℝ)
  have hc0 : 0 ≤ c := by positivity
  have hDm : Measurable D := hV.comp (measurable_pi_iff.2 fun k =>
    (measurable_interpField_uncurry N M q s k).comp (measurable_const.prodMk measurable_id))
  have hXm (j : Fin (N + 1)) : Measurable (X j) := by fun_prop
  have hXb (j : Fin (N + 1)) (x : InterpState N M) : |X j x| ≤ c := by
    simp only [X, abs_mul, abs_of_nonneg hc0, abs_units_cast_eq_one, mul_one]
    exact le_rfl
  have hE_eq (z' : Fin (N + 1) → ℝ) (x : InterpState N M) :
      interpEnergy N M V q r s (gz, z') x = D x + ∑ j, z' j * X j x := by
    simp only [interpEnergy_def, D, X, c]
    congr 1
    exact Finset.sum_congr rfl fun _ _ => by ring
  have hZ_gauss : HasGaussianLaw (fun (z' : Fin (N + 1) → ℝ) (j : Fin (N + 1)) => z' j) P := by
    let cId : Fin (N + 1) → Fin (N + 1) → ℝ := fun j l => if l = j then 1 else 0
    convert hasGaussianLaw_dotProduct_family cId using 1
    ext z' j
    simp [cId, dotProduct]
  have hZ_mean (j : Fin (N + 1)) : ∫ z' : Fin (N + 1) → ℝ, z' j ∂P = 0 := by
    refine (integral_congr_ae (ae_of_all _ fun z' => ?_)).trans
      (integral_dotProduct_pi_gaussianReal (Pi.single j (1 : ℝ)))
    simp [dotProduct, Pi.single_apply]
  have hZ_cov (j l : Fin (N + 1)) :
      ∫ z' : Fin (N + 1) → ℝ, z' j * z' l ∂P = if j = l then 1 else 0 := by
    let ej : Fin (N + 1) → ℝ := Pi.single j 1
    let el : Fin (N + 1) → ℝ := Pi.single l 1
    have hpt (z' : Fin (N + 1) → ℝ) : z' j * z' l = (ej ⬝ᵥ z') * (el ⬝ᵥ z') := by
      simp [ej, el, dotProduct, Pi.single_apply]
    simp_rw [hpt]
    rw [integral_dotProduct_mul_dotProduct_pi_gaussianReal]
    simp [ej, el, dotProduct, Pi.single_apply, eq_comm]
  let R (Y : InterpState N M → ℝ) (z' : Fin (N + 1) → ℝ) : ℝ :=
    (∫ x, Y x * Real.exp (D x + ∑ k, z' k * X k x) ∂interpBase N M) /
      ∫ x, Real.exp (D x + ∑ k, z' k * X k x) ∂interpBase N M
  have hR_tilted (Y : InterpState N M → ℝ) (z' : Fin (N + 1) → ℝ) :
      R Y z' = ∫ x, Y x ∂(interpBase N M).tilted (interpEnergy N M V q r s (gz, z')) := by
    rw [integral_tilted_eq_div]
    simp_rw [hE_eq z']
    rfl
  have hstein := integral_mul_gibbs_ratio_eq_sum (μ := interpBase N M) (P := P)
    (D := D) (X := X) (Z := fun j z' => z' j) (Eb := B) (B := c) R (fun _ _ => rfl) hZ_gauss
    hZ_mean i hDm hXm (Y := fun x => ((x.1 i : ℤ) : ℝ)) (by fun_prop) hc0 zero_le_one
    (fun x => hB _) hXb (fun _ => (abs_units_cast_eq_one _).le)
  simp only [hZ_cov i, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
    ↓reduceIte, hR_tilted] at hstein
  rw [hstein, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun z' => ?_)
  dsimp only
  have hEm := measurable_interpEnergy N M hV q r s (gz, z')
  have hprob := isProbabilityMeasure_tilted_interpEnergy_of_le N M hV
    (fun S => le_of_abs_le (hB S)) q r s (gz, z')
  have hsq_x : ∫ x : InterpState N M, ((x.1 i : ℤ) : ℝ) * X i x
      ∂(interpBase N M).tilted (interpEnergy N M V q r s (gz, z')) = c := by
    have hpt (x : InterpState N M) : ((x.1 i : ℤ) : ℝ) * X i x = c := by
      have h1 : ((x.1 i : ℤ) : ℝ) ^ 2 = 1 := units_cast_sq _
      simp only [X]
      linear_combination c * h1
    simp_rw [hpt]
    simp
  have hlin_x : ∫ x : InterpState N M, X i x
      ∂(interpBase N M).tilted (interpEnergy N M V q r s (gz, z')) =
      c * ∫ x, ((x.1 i : ℤ) : ℝ) ∂(interpBase N M).tilted (interpEnergy N M V q r s (gz, z')) :=
    integral_const_mul c _
  have htwo : (∫ x : InterpState N M, ((x.1 i : ℤ) : ℝ)
      ∂(interpBase N M).tilted (interpEnergy N M V q r s (gz, z'))) ^ 2 =
      ∫ τ : Fin 2 → InterpState N M, (((τ 0).1 i : ℤ) : ℝ) * (((τ 1).1 i : ℤ) : ℝ)
        ∂(Measure.pi fun _ : Fin 2 =>
          (interpBase N M).tilted (interpEnergy N M V q r s (gz, z'))) := by
    rw [sq]
    exact (integral_pi_fin_two_mul_fun ((interpBase N M).tilted
      (interpEnergy N M V q r s (gz, z'))) (fun x => ((x.1 i : ℤ) : ℝ))
      (fun x => ((x.1 i : ℤ) : ℝ))).symm
  rw [hsq_x, hlin_x, ← htwo]
  ring

/-- **Gaussian integration by parts on the external field** (the term II of (5.105)):
for a measurable field energy `V` with `|V| ≤ B`, `r ≥ 0` and `s < 1`,
`(N+1)⁻¹ ν_s((2 √(1-s))⁻¹ ∑_i σ_i z'_i √r) = (r/2) (1 - ν_s(R₁₂))`,
`R₁₂ = (N+1)⁻¹ ∑_i σ¹_i σ²_i`. -/
theorem integral_interp_external_field_ibp (N M : ℕ) {V : (Fin M → ℝ) → ℝ} (hV : Measurable V)
    {B : ℝ} (hB : ∀ S, |V S| ≤ B) (q : ℝ) {r : ℝ} (hr : 0 ≤ r) {s : ℝ} (hs : s < 1) :
    1 / ((N : ℝ) + 1) * ∫ ω, ∫ x, (2 * √(1 - s))⁻¹ * ∑ i, ((x.1 i : ℤ) : ℝ) * ω.2 i * √r
        ∂(interpBase N M).tilted (interpEnergy N M V q r s ω) ∂interpDisorderLaw N M =
      r / 2 * (1 - 𝔼ᵢ⟨(∑ i, (((τ 0).1 i : ℤ) : ℝ) * (((τ 1).1 i : ℤ) : ℝ)) / ((N : ℝ) + 1)⟩[
        N, M, ω, τ; V, q, r, s]) := by
  let c : ℝ := √(1 - s) * √r
  have hEm := measurable_interpEnergy_uncurry N M hV q r s
  have hprob := fun ω => isProbabilityMeasure_tilted_interpEnergy_of_le N M hV
    (fun S => le_of_abs_le (hB S)) q r s ω
  let L (i : Fin (N + 1)) (ω : InterpDisorder N M) : ℝ :=
    ω.2 i * ∫ x, ((x.1 i : ℤ) : ℝ) ∂(interpBase N M).tilted (interpEnergy N M V q r s ω)
  let Q (i : Fin (N + 1)) (ω : InterpDisorder N M) : ℝ :=
    ∫ τ : Fin 2 → InterpState N M, (((τ 0).1 i : ℤ) : ℝ) * (((τ 1).1 i : ℤ) : ℝ)
      ∂(Measure.pi fun _ : Fin 2 => (interpBase N M).tilted (interpEnergy N M V q r s ω))
  have hLi_int (i : Fin (N + 1)) : Integrable (L i) (interpDisorderLaw N M) := by
    have hspin : Measurable fun p : InterpDisorder N M × InterpState N M =>
        ((p.2.1 i : ℤ) : ℝ) := by fun_prop
    have hLm : Measurable (L i) :=
      (by fun_prop : Measurable fun ω : InterpDisorder N M => ω.2 i).mul
        (measurable_integral_tilted_dep (e := fun ω x => interpEnergy N M V q r s ω x)
          (Y := fun _ x => ((x.1 i : ℤ) : ℝ)) hEm hspin)
    refine (integrable_abs_interpDisorder_z' N M i).mono' hLm.aestronglyMeasurable
      (ae_of_all _ fun ω => ?_)
    have := hprob ω
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _)
      (abs_integral_le_of_forall_abs_le _ fun _ => (abs_units_cast_eq_one _).le)
  have hQi_int (i : Fin (N + 1)) : Integrable (Q i) (interpDisorderLaw N M) := by
    have hGm : Measurable fun p : InterpDisorder N M × (Fin 2 → InterpState N M) =>
        (((p.2 0).1 i : ℤ) : ℝ) * (((p.2 1).1 i : ℤ) : ℝ) := by fun_prop
    refine Integrable.of_bound
      (measurable_integral_pi_tilted (μ := interpBase N M)
        (E := fun ω x => interpEnergy N M V q r s ω x) hEm
        (G := fun _ τ => (((τ 0).1 i : ℤ) : ℝ) * (((τ 1).1 i : ℤ) : ℝ)) hGm).aestronglyMeasurable
      1 (ae_of_all _ fun ω => ?_)
    have := hprob ω
    rw [Real.norm_eq_abs]
    exact abs_integral_le_of_forall_abs_le _ fun _ => by
      rw [abs_mul, abs_units_cast_eq_one, abs_units_cast_eq_one, mul_one]
  have hibp (i : Fin (N + 1)) :
      ∫ ω, L i ω ∂interpDisorderLaw N M = c * (1 - ∫ ω, Q i ω ∂interpDisorderLaw N M) := by
    rw [interpDisorderLaw_def]
    have hR_int : Integrable (fun ω : InterpDisorder N M => 1 - Q i ω) (interpDisorderLaw N M) :=
      (integrable_const 1).sub (hQi_int i)
    rw [interpDisorderLaw_def] at hR_int hLi_int hQi_int
    rw [integral_prod _ (hLi_int i)]
    have hfub : ∀ gz : (Fin M → Fin (N + 1) → ℝ) × (Fin M → ℝ),
        ∫ z', L i (gz, z') ∂(Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1) =
          c * ∫ z', (1 - Q i (gz, z')) ∂(Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1) :=
      fun gz => integral_interp_external_field_ibp_coord N M hV hB q r s gz i
    simp_rw [hfub, integral_const_mul]
    rw [← integral_prod (fun ω : InterpDisorder N M => 1 - Q i ω) hR_int,
      integral_sub (integrable_const 1) (by rw [← interpDisorderLaw_def]; exact hQi_int i)]
    simp
  have hlhs : ∫ ω, ∫ x, (2 * √(1 - s))⁻¹ * ∑ i, ((x.1 i : ℤ) : ℝ) * ω.2 i * √r
      ∂(interpBase N M).tilted (interpEnergy N M V q r s ω) ∂interpDisorderLaw N M =
      (2 * √(1 - s))⁻¹ * √r * ∑ i, ∫ ω, L i ω ∂interpDisorderLaw N M := by
    have hpt (ω : InterpDisorder N M) :
        ∫ x, (2 * √(1 - s))⁻¹ * ∑ i, ((x.1 i : ℤ) : ℝ) * ω.2 i * √r
          ∂(interpBase N M).tilted (interpEnergy N M V q r s ω) =
        (2 * √(1 - s))⁻¹ * √r * ∑ i, L i ω := by
      have := hprob ω
      have hin (i : Fin (N + 1)) : Integrable (fun x : InterpState N M =>
          ((x.1 i : ℤ) : ℝ) * ω.2 i * √r)
          ((interpBase N M).tilted (interpEnergy N M V q r s ω)) :=
        Integrable.of_bound (by fun_prop) (|ω.2 i| * √r) (ae_of_all _ fun x => by
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_units_cast_eq_one, one_mul,
            abs_of_nonneg (Real.sqrt_nonneg _)])
      rw [integral_const_mul, integral_finsetSum _ fun i _ => hin i, mul_assoc]
      refine congrArg (fun t => (2 * √(1 - s))⁻¹ * t) ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hpt_x (x : InterpState N M) : ((x.1 i : ℤ) : ℝ) * ω.2 i * √r =
          (√r * ω.2 i) * ((x.1 i : ℤ) : ℝ) := by ring
      simp_rw [hpt_x]
      rw [integral_const_mul]
      simp only [L]
      ring
    simp_rw [hpt]
    rw [integral_const_mul, integral_finsetSum _ fun i _ => hLi_int i]
  have hrhs : 𝔼ᵢ⟨(∑ i, (((τ 0).1 i : ℤ) : ℝ) * (((τ 1).1 i : ℤ) : ℝ)) / ((N : ℝ) + 1)⟩[
        N, M, ω, τ; V, q, r, s] = ((N : ℝ) + 1)⁻¹ * ∑ i, ∫ ω, Q i ω ∂interpDisorderLaw N M := by
    have hpt (ω : InterpDisorder N M) :
        ∫ τ : Fin 2 → InterpState N M, (∑ i, (((τ 0).1 i : ℤ) : ℝ) * (((τ 1).1 i : ℤ) : ℝ)) /
          ((N : ℝ) + 1) ∂(Measure.pi fun _ : Fin 2 =>
            (interpBase N M).tilted (interpEnergy N M V q r s ω)) =
        ((N : ℝ) + 1)⁻¹ * ∑ i, Q i ω := by
      have := hprob ω
      have hin (i : Fin (N + 1)) : Integrable (fun τ : Fin 2 → InterpState N M =>
          (((τ 0).1 i : ℤ) : ℝ) * (((τ 1).1 i : ℤ) : ℝ))
          (Measure.pi fun _ : Fin 2 => (interpBase N M).tilted (interpEnergy N M V q r s ω)) :=
        Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun _ => by
          rw [Real.norm_eq_abs, abs_mul, abs_units_cast_eq_one, abs_units_cast_eq_one, mul_one])
      simp_rw [div_eq_inv_mul]
      rw [integral_const_mul, integral_finsetSum _ fun i _ => hin i]
    simp_rw [hpt]
    rw [integral_const_mul, integral_finsetSum _ fun i _ => hQi_int i]
  rw [hlhs, hrhs]
  simp_rw [hibp, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  simp only [c]
  have h1s : √(1 - s) ≠ 0 := (Real.sqrt_pos.2 (sub_pos.2 hs)).ne'
  have hsr : √r * √r = r := Real.mul_self_sqrt hr
  have hL : ((N : ℝ) + 1) ≠ 0 := by positivity
  push_cast
  generalize (∑ x : Fin (N + 1), ∫ ω, Q x ω ∂interpDisorderLaw N M) = S_Q
  field_simp
  linear_combination ((N : ℝ) + 1 - S_Q) * hsr

end SpinGlasses
