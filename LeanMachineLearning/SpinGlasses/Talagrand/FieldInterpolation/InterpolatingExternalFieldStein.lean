/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.SpinGlasses.Talagrand.FieldInterpolation.InterpolatingPressureDerivative
import LeanMachineLearning.ForMathlib.Analysis.Calculus.DerivUpdate
import LeanMachineLearning.ForMathlib.Probability.Gibbs.LogPartitionStein
import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaProduct
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.GaussianGram
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.StandardVector.GaussianPiLinearForm
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Pi.PiFinMul
import LeanMachineLearning.ForMathlib.Algebra.Order.Ring.AbsMul
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.IntegrableOfBound
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Iterated.IteratedBound
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.BoundedTilted
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Units
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.StandardVector.GaussianCoord
public import LeanMachineLearning.SpinGlasses.Talagrand.FieldInterpolation.InterpolatingSystem
public import Mathlib.MeasureTheory.Measure.Tilted
import LeanMachineLearning.ForMathlib.Data.Int.Order.Units

/-!
# The external-field term of the interpolating pressure derivative (Talagrand Section 5.5)

In the derivative of `s ↦ p_{N,M,s}` (`hasDerivAt_interpPressure_eq`) the external-field part of
`interpEnergyDeriv` is `-(2 √(1-s))⁻¹ ∑_i σ_i z'_i √r`. Since the interpolating energy is linear
in the Gaussian vector `z' = (z'_i)` for fixed `(g, z)`, Gaussian integration by parts in `z'_i`
evaluates its Gibbs average, with no heuristic principle.

## Main declarations

* `SpinGlasses.integral_interp_external_field_ibp_coord`: the coordinate identity
  `E z'_i ⟨σ_i⟩ = √(1-s) √r E (1 - ⟨σ¹_i σ²_i⟩)` at fixed `(g, z)`;
* `SpinGlasses.integral_interp_external_coord_mul_comp_log_ibp`: the same with a factor
  `g(log Z)`, where `Z` is the partition function;
* `SpinGlasses.integral_interp_external_field_ibp`: after summation over `i`,
  `(N+1)⁻¹ ν_s((2 √(1-s))⁻¹ ∑_i σ_i z'_i √r) = (r/2) (1 - ν_s(R₁₂))`, for any measurable field
  energy `V` with `V ≤ B`, `r ≥ 0` and `s < 1`;
* `SpinGlasses.integrable_and_integral_interp_external_field_mul_comp_log_ibp`: the same with a
  factor `g(log Z)`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Function Finset
open scoped NNReal SpinGlasses.FreeEnergyNotation

namespace SpinGlasses

/-- The external Gaussian `z'_i` is a standard Gaussian coordinate of the disorder law. -/
theorem isStdGaussianCoord_interpDisorderLaw_snd (N M : ℕ) (i : Fin (N + 1)) :
    IsStdGaussianCoord (interpDisorderLaw N M) (fun ω => ω.2 i)
      (fun ω τ => (ω.1, update ω.2 i τ)) := by
  rw [interpDisorderLaw_def]
  exact ((IsStdGaussianCoord.pi (μ := fun _ : Fin (N + 1) => gaussianReal 0 1) (j := i)
    isStdGaussianCoord_gaussianReal).prod_right
    (P := (Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1).prod
      (Measure.pi fun _ : Fin M => gaussianReal 0 1)) :)

/-- Along `z'_i` the interpolating energy has the slope `√(1-s) √r σ_i`. -/
private theorem hasDerivAt_interpEnergy_external {N M : ℕ} {V : (Fin M → ℝ) → ℝ} {q r s : ℝ}
    (ω : InterpDisorder N M) (x : InterpState N M) (i : Fin (N + 1)) (τ : ℝ) :
    HasDerivAt (fun τ => interpEnergy N M V q r s (ω.1, update ω.2 i τ) x)
      (√(1 - s) * √r * ((x.1 i : ℤ) : ℝ)) τ := by
  have h := (((hasDerivAt_dotProduct_update (fun j => ((x.1 j : ℤ) : ℝ)) ω.2 i τ).const_mul
    (√(1 - s) * √r)).const_add (V (fun k => interpField N M q s ω x k)))
  refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun τ' => ?_)
  simp only [interpEnergy_def, dotProduct, Finset.mul_sum]
  exact congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun _ _ => by ring)

/-- The two one-replica averages of the integration by parts in `z'_i`, as an average of
`σ¹_i σ²_i`. -/
private theorem integral_interp_external_coord_eq {N M : ℕ} {V : (Fin M → ℝ) → ℝ}
    (hV : Measurable V) {B : ℝ} (hB : ∀ S, V S ≤ B) (q r s : ℝ) (ω : InterpDisorder N M)
    (i : Fin (N + 1)) (G G' : ℝ) :
    (∫ x : InterpState N M, (0 + ((x.1 i : ℤ) : ℝ) * (√(1 - s) * √r * ((x.1 i : ℤ) : ℝ)))
        ∂(interpBase N M).tilted (interpEnergy N M V q r s ω)) * G +
      (∫ x, ((x.1 i : ℤ) : ℝ) ∂(interpBase N M).tilted (interpEnergy N M V q r s ω)) *
        (∫ x : InterpState N M, √(1 - s) * √r * ((x.1 i : ℤ) : ℝ)
          ∂(interpBase N M).tilted (interpEnergy N M V q r s ω)) * (G' - G) =
      √(1 - s) * √r * (G + (∫ τ : Fin 2 → InterpState N M,
        (((τ 0).1 i : ℤ) : ℝ) * (((τ 1).1 i : ℤ) : ℝ) ∂(Measure.pi fun _ : Fin 2 =>
          (interpBase N M).tilted (interpEnergy N M V q r s ω))) * (G' - G)) := by
  have := isProbabilityMeasure_tilted_interpEnergy_of_le N M hV hB q r s ω
  have h1 (x : InterpState N M) :
      0 + ((x.1 i : ℤ) : ℝ) * (√(1 - s) * √r * ((x.1 i : ℤ) : ℝ)) = √(1 - s) * √r := by
    have h2 : ((x.1 i : ℤ) : ℝ) ^ 2 = 1 := Int.cast_units_sq _
    linear_combination (√(1 - s) * √r) * h2
  simp only [h1, integral_const, probReal_univ, one_smul, integral_const_mul]
  rw [integral_pi_fin_two_mul_fun _ (fun x : InterpState N M => ((x.1 i : ℤ) : ℝ))
    (fun x => ((x.1 i : ℤ) : ℝ))]
  ring

/-- **Gaussian integration by parts in one coordinate `z'_i` of the external field, with a function
of the free energy.** The disorder is `T ω` for a variable `ω` of any law `P` that has `z'_i` as a
standard Gaussian coordinate. With the partition function `Z` and `c = √(1-s) √r`,
`𝔼[z'_i ⟨σ_i⟩ g(log Z)] = c 𝔼[g(log Z) + ⟨σ¹_i σ²_i⟩ (g' - g)(log Z)]`, and both sides are
integrable. -/
theorem integral_interp_external_coord_mul_comp_log_ibp {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N M : ℕ} {T : Ω → InterpDisorder N M} (hT : Measurable T) {i : Fin (N + 1)}
    {upd : Ω → ℝ → Ω} (hP : IsStdGaussianCoord P (fun ω => (T ω).2 i) upd)
    (hupd : ∀ ω, upd ω ((T ω).2 i) = ω)
    (hTu : ∀ ω τ, T (upd ω τ) = ((T ω).1, update (T ω).2 i τ)) {V : (Fin M → ℝ) → ℝ}
    (hV : Measurable V) {B : ℝ} (hB : ∀ S, V S ≤ B) (q r s : ℝ) {g : ℝ → ℝ}
    (hg : Differentiable ℝ g)
    (hcg : Integrable (fun ω => (T ω).2 i *
      g (Real.log (∫ x, Real.exp (interpEnergy N M V q r s (T ω) x) ∂interpBase N M))) P)
    (hgi : Integrable (fun ω =>
      g (Real.log (∫ x, Real.exp (interpEnergy N M V q r s (T ω) x) ∂interpBase N M))) P)
    (hg' : Integrable (fun ω =>
      deriv g (Real.log (∫ x, Real.exp (interpEnergy N M V q r s (T ω) x) ∂interpBase N M))) P) :
    Integrable (fun ω => (T ω).2 i * ((∫ x, ((x.1 i : ℤ) : ℝ)
        ∂(interpBase N M).tilted (interpEnergy N M V q r s (T ω))) *
      g (Real.log (∫ x, Real.exp (interpEnergy N M V q r s (T ω) x) ∂interpBase N M)))) P ∧
    Integrable (fun ω => √(1 - s) * √r *
      (g (Real.log (∫ x, Real.exp (interpEnergy N M V q r s (T ω) x) ∂interpBase N M)) +
        (∫ τ : Fin 2 → InterpState N M, (((τ 0).1 i : ℤ) : ℝ) * (((τ 1).1 i : ℤ) : ℝ)
          ∂(Measure.pi fun _ : Fin 2 =>
            (interpBase N M).tilted (interpEnergy N M V q r s (T ω)))) *
        (deriv g (Real.log (∫ x, Real.exp (interpEnergy N M V q r s (T ω) x) ∂interpBase N M)) -
          g (Real.log (∫ x, Real.exp (interpEnergy N M V q r s (T ω) x) ∂interpBase N M))))) P ∧
    ∫ ω, (T ω).2 i * ((∫ x, ((x.1 i : ℤ) : ℝ)
        ∂(interpBase N M).tilted (interpEnergy N M V q r s (T ω))) *
      g (Real.log (∫ x, Real.exp (interpEnergy N M V q r s (T ω) x) ∂interpBase N M))) ∂P =
    ∫ ω, √(1 - s) * √r *
      (g (Real.log (∫ x, Real.exp (interpEnergy N M V q r s (T ω) x) ∂interpBase N M)) +
        (∫ τ : Fin 2 → InterpState N M, (((τ 0).1 i : ℤ) : ℝ) * (((τ 1).1 i : ℤ) : ℝ)
          ∂(Measure.pi fun _ : Fin 2 =>
            (interpBase N M).tilted (interpEnergy N M V q r s (T ω)))) *
        (deriv g (Real.log (∫ x, Real.exp (interpEnergy N M V q r s (T ω) x) ∂interpBase N M)) -
          g (Real.log (∫ x, Real.exp (interpEnergy N M V q r s (T ω) x) ∂interpBase N M)))) ∂P := by
  have hσ (x : InterpState N M) : |((x.1 i : ℤ) : ℝ)| ≤ 1 := (abs_unit_intCast _).le
  have hE := (measurable_interpEnergy_uncurry N M hV q r s).comp
    (hT.prodMap (measurable_id (α := InterpState N M)))
  have hexp (ω : Ω) : Integrable (fun x => Real.exp (interpEnergy N M V q r s (T ω) x))
      (interpBase N M) :=
    integrable_exp_of_ae_le (measurable_interpEnergy N M hV q r s (T ω)).aemeasurable
      (ae_of_all _ (interpEnergy_le_add_sum_abs N M hB q r s (T ω)))
  have hd (ω : Ω) (x : InterpState N M) (τ : ℝ) :
      HasDerivAt (fun τ => interpEnergy N M V q r s (T (upd ω τ)) x)
        (√(1 - s) * √r * ((x.1 i : ℤ) : ℝ)) τ := by
    simpa only [hTu] using hasDerivAt_interpEnergy_external (T ω) x i τ
  have h := hP.integral_mul_integral_tilted_mul_comp_log (μ := interpBase N M) hupd
    (E := fun ω => interpEnergy N M V q r s (T ω))
    (E' := fun _ x => √(1 - s) * √r * ((x.1 i : ℤ) : ℝ)) (h := fun _ x => ((x.1 i : ℤ) : ℝ))
    (h' := fun _ _ => 0) hE (by fun_prop) (by fun_prop) (by fun_prop) hexp
    (fun _ x => abs_mul_le_mul_of_abs_le le_rfl (hσ x)) (fun _ x => hσ x)
    (fun _ _ => abs_zero.le) hd (fun _ _ τ => hasDerivAt_const τ _) hg hcg hgi hg'
  have e (ω : Ω) := integral_interp_external_coord_eq hV hB q r s (T ω) i
    (g (Real.log (∫ x, Real.exp (interpEnergy N M V q r s (T ω) x) ∂interpBase N M)))
    (deriv g (Real.log (∫ x, Real.exp (interpEnergy N M V q r s (T ω) x) ∂interpBase N M)))
  exact ⟨h.1, h.2.1.congr (ae_of_all _ e), h.2.2.trans (integral_congr_ae (ae_of_all _ e))⟩

/-- **Gaussian integration by parts in one coordinate `z'_i` of the external field**, at fixed
`(g, z)`. The interpolating energy is `D(x) + ∑_j z'_j c σ_j` with `c = √(1-s) √r`, so
`E z'_i ⟨σ_i⟩ = c E (1 - ⟨σ¹_i σ²_i⟩)`, the replicas being independent copies of the Gibbs law. -/
theorem integral_interp_external_field_ibp_coord (N M : ℕ) {V : (Fin M → ℝ) → ℝ}
    (hV : Measurable V) {B : ℝ} (hB : ∀ S, V S ≤ B) (q r s : ℝ)
    (gz : (Fin M → Fin (N + 1) → ℝ) × (Fin M → ℝ)) (i : Fin (N + 1)) :
    ∫ z' : Fin (N + 1) → ℝ, z' i * ∫ x, ((x.1 i : ℤ) : ℝ)
        ∂(interpBase N M).tilted (interpEnergy N M V q r s (gz, z'))
      ∂(Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1) =
    (√(1 - s) * √r) * ∫ z' : Fin (N + 1) → ℝ,
      (1 - ∫ τ : Fin 2 → InterpState N M, (((τ 0).1 i : ℤ) : ℝ) * (((τ 1).1 i : ℤ) : ℝ)
        ∂(Measure.pi fun _ : Fin 2 => (interpBase N M).tilted
          (interpEnergy N M V q r s (gz, z'))))
      ∂(Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1) := by
  have h := (integral_interp_external_coord_mul_comp_log_ibp (T := fun z' => (gz, z'))
    (P := Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1) (by fun_prop)
    (IsStdGaussianCoord.pi (μ := fun _ : Fin (N + 1) => gaussianReal 0 1) (j := i)
      isStdGaussianCoord_gaussianReal) (fun z' => update_eq_self i z') (fun _ _ => rfl) hV hB q r s
    (g := fun _ => 1) (differentiable_const 1)
    ((integrable_eval (μ := fun _ : Fin (N + 1) => gaussianReal 0 1) (i := i)
      IsGaussian.integrable_id).mul_const 1) (integrable_const 1) (by simp)).2.2
  simpa [integral_const_mul, ← sub_eq_add_neg] using h

/-- The Gibbs average of the external-field term, as a sum over the spins. -/
private theorem integral_interp_external_field_eq_sum {N M : ℕ} {V : (Fin M → ℝ) → ℝ}
    (hV : Measurable V) {B : ℝ} (hB : ∀ S, V S ≤ B) (q r s : ℝ) (ω : InterpDisorder N M) (G : ℝ) :
    (∫ x, (2 * √(1 - s))⁻¹ * ∑ i, ((x.1 i : ℤ) : ℝ) * ω.2 i * √r
        ∂(interpBase N M).tilted (interpEnergy N M V q r s ω)) * G =
      (2 * √(1 - s))⁻¹ * √r * ∑ i, ω.2 i * ((∫ x, ((x.1 i : ℤ) : ℝ)
        ∂(interpBase N M).tilted (interpEnergy N M V q r s ω)) * G) := by
  have := isProbabilityMeasure_tilted_interpEnergy_of_le N M hV hB q r s ω
  have hi (i : Fin (N + 1)) : Integrable (fun x : InterpState N M => ((x.1 i : ℤ) : ℝ))
      ((interpBase N M).tilted (interpEnergy N M V q r s ω)) :=
    integrable_of_measurable_bound (by fun_prop) fun x => (abs_unit_intCast (x.1 i)).le
  rw [integral_const_mul, integral_finsetSum _ fun i _ => ((hi i).mul_const _).mul_const _,
    mul_assoc, mul_assoc]
  refine congrArg _ ?_
  rw [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_mul_const, integral_mul_const]
  ring

/-- The sum over the spins of the averages of `σ¹_i σ²_i`, as an average of the overlap. -/
private theorem sum_add_integral_interp_spin_pair_mul_eq {N M : ℕ} {V : (Fin M → ℝ) → ℝ}
    (hV : Measurable V) {B : ℝ} (hB : ∀ S, V S ≤ B) (q r s : ℝ) (ω : InterpDisorder N M)
    (c G D : ℝ) :
    ∑ i, c * (G + (∫ τ : Fin 2 → InterpState N M, (((τ 0).1 i : ℤ) : ℝ) * (((τ 1).1 i : ℤ) : ℝ)
        ∂(Measure.pi fun _ : Fin 2 => (interpBase N M).tilted (interpEnergy N M V q r s ω))) * D) =
      c * ((N : ℝ) + 1) * (G + (∫ τ : Fin 2 → InterpState N M,
        (∑ i, (((τ 0).1 i : ℤ) : ℝ) * (((τ 1).1 i : ℤ) : ℝ)) / ((N : ℝ) + 1)
        ∂(Measure.pi fun _ : Fin 2 =>
          (interpBase N M).tilted (interpEnergy N M V q r s ω))) * D) := by
  have := isProbabilityMeasure_tilted_interpEnergy_of_le N M hV hB q r s ω
  have hi (i : Fin (N + 1)) : Integrable (fun τ : Fin 2 → InterpState N M =>
      (((τ 0).1 i : ℤ) : ℝ) * (((τ 1).1 i : ℤ) : ℝ))
      (Measure.pi fun _ : Fin 2 => (interpBase N M).tilted (interpEnergy N M V q r s ω)) :=
    integrable_of_measurable_bound (by fun_prop) fun τ =>
      abs_mul_le_mul_of_abs_le (abs_unit_intCast ((τ 0).1 i)).le (abs_unit_intCast ((τ 1).1 i)).le
  have hN : ((N : ℝ) + 1) ≠ 0 := by positivity
  have hsum (I : Fin (N + 1) → ℝ) :
      ∑ i, c * (G + I i * D) = c * (((N : ℝ) + 1) * G + (∑ i, I i) * D) := by
    simp [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_mul]
  rw [integral_div, integral_finsetSum _ fun i _ => hi i, hsum]
  field_simp

/-- **Gaussian integration by parts on the external field, with a function of the free energy.**
Let `Z` be the partition function of the interpolating energy, `V ≤ B`, `r ≥ 0` and `s < 1`. If
`g(log Z)`, `g'(log Z)` and `z'_i g(log Z)` are integrable, then
`(N+1)⁻¹ 𝔼[⟨(2 √(1-s))⁻¹ ∑_i σ_i z'_i √r⟩ g(log Z)]` is
`(r/2) 𝔼[g(log Z) + ⟨R₁₂⟩ (g' - g)(log Z)]`. The left-hand side is integrable. -/
theorem integrable_and_integral_interp_external_field_mul_comp_log_ibp {N M : ℕ}
    {V : (Fin M → ℝ) → ℝ} (hV : Measurable V) {B : ℝ} (hB : ∀ S, V S ≤ B) (q : ℝ)
    {r : ℝ} (hr : 0 ≤ r) {s : ℝ} (hs : s < 1) {g : ℝ → ℝ} (hg : Differentiable ℝ g)
    (hcg : ∀ i, Integrable (fun ω => ω.2 i *
      g (Real.log (∫ x, Real.exp (interpEnergy N M V q r s ω x) ∂interpBase N M)))
      (interpDisorderLaw N M))
    (hgi : Integrable (fun ω =>
      g (Real.log (∫ x, Real.exp (interpEnergy N M V q r s ω x) ∂interpBase N M)))
      (interpDisorderLaw N M))
    (hg' : Integrable (fun ω =>
      deriv g (Real.log (∫ x, Real.exp (interpEnergy N M V q r s ω x) ∂interpBase N M)))
      (interpDisorderLaw N M)) :
    Integrable (fun ω => (∫ x, (2 * √(1 - s))⁻¹ * ∑ i, ((x.1 i : ℤ) : ℝ) * ω.2 i * √r
        ∂(interpBase N M).tilted (interpEnergy N M V q r s ω)) *
      g (Real.log (∫ x, Real.exp (interpEnergy N M V q r s ω x) ∂interpBase N M)))
      (interpDisorderLaw N M) ∧
    1 / ((N : ℝ) + 1) * ∫ ω, (∫ x, (2 * √(1 - s))⁻¹ * ∑ i, ((x.1 i : ℤ) : ℝ) * ω.2 i * √r
        ∂(interpBase N M).tilted (interpEnergy N M V q r s ω)) *
      g (Real.log (∫ x, Real.exp (interpEnergy N M V q r s ω x) ∂interpBase N M))
        ∂interpDisorderLaw N M =
      r / 2 * ∫ ω,
        (g (Real.log (∫ x, Real.exp (interpEnergy N M V q r s ω x) ∂interpBase N M)) +
          (∫ τ : Fin 2 → InterpState N M,
            (∑ i, (((τ 0).1 i : ℤ) : ℝ) * (((τ 1).1 i : ℤ) : ℝ)) / ((N : ℝ) + 1)
            ∂(Measure.pi fun _ : Fin 2 =>
              (interpBase N M).tilted (interpEnergy N M V q r s ω))) *
          (deriv g (Real.log (∫ x, Real.exp (interpEnergy N M V q r s ω x) ∂interpBase N M)) -
            g (Real.log (∫ x, Real.exp (interpEnergy N M V q r s ω x) ∂interpBase N M))))
        ∂interpDisorderLaw N M := by
  have h (i : Fin (N + 1)) := integral_interp_external_coord_mul_comp_log_ibp (T := id)
    measurable_id (isStdGaussianCoord_interpDisorderLaw_snd N M i)
    (fun ω => by simp) (fun _ _ => rfl) hV hB q r s hg (hcg i) hgi hg'
  simp only [id_eq] at h
  simp only [integral_interp_external_field_eq_sum hV hB q r s]
  refine ⟨(integrable_finsetSum _ fun i _ => (h i).1).const_mul _, ?_⟩
  rw [integral_const_mul, integral_finsetSum _ fun i _ => (h i).1,
    Finset.sum_congr rfl fun i _ => (h i).2.2, ← integral_finsetSum _ fun i _ => (h i).2.1]
  simp only [sum_add_integral_interp_spin_pair_mul_eq hV hB q r s, integral_const_mul]
  have h1 : (2 * √(1 - s))⁻¹ * √(1 - s) = 1 / 2 := by
    have := (Real.sqrt_pos.2 (sub_pos.2 hs)).ne'
    field_simp
  have h2 : √r * √r = r := Real.mul_self_sqrt hr
  have h3 : 1 / ((N : ℝ) + 1) * ((N : ℝ) + 1) = 1 := one_div_mul_cancel (by positivity)
  generalize ∫ ω, (_ : ℝ) ∂interpDisorderLaw N M = I
  linear_combination (I * r * (2 * √(1 - s))⁻¹ * √(1 - s)) * h3 + I * r * h1 +
    (1 / ((N : ℝ) + 1) * ((N : ℝ) + 1) * I * (2 * √(1 - s))⁻¹ * √(1 - s)) * h2

/-- **Gaussian integration by parts on the external field** (the term II of (5.105)):
for a measurable field energy `V` with `V ≤ B`, `r ≥ 0` and `s < 1`,
`(N+1)⁻¹ ν_s((2 √(1-s))⁻¹ ∑_i σ_i z'_i √r) = (r/2) (1 - ν_s(R₁₂))`,
`R₁₂ = (N+1)⁻¹ ∑_i σ¹_i σ²_i`. -/
theorem integral_interp_external_field_ibp (N M : ℕ) {V : (Fin M → ℝ) → ℝ} (hV : Measurable V)
    {B : ℝ} (hB : ∀ S, V S ≤ B) (q : ℝ) {r : ℝ} (hr : 0 ≤ r) {s : ℝ} (hs : s < 1) :
    1 / ((N : ℝ) + 1) * ∫ ω, ∫ x, (2 * √(1 - s))⁻¹ * ∑ i, ((x.1 i : ℤ) : ℝ) * ω.2 i * √r
        ∂(interpBase N M).tilted (interpEnergy N M V q r s ω) ∂interpDisorderLaw N M =
      r / 2 * (1 - 𝔼ᵢ⟨(∑ i, (((τ 0).1 i : ℤ) : ℝ) * (((τ 1).1 i : ℤ) : ℝ)) / ((N : ℝ) + 1)⟩[
        N, M, ω, τ; V, q, r, s]) := by
  have hz (i : Fin (N + 1)) :
      Integrable (fun ω : InterpDisorder N M => ω.2 i * 1) (interpDisorderLaw N M) := by
    rw [interpDisorderLaw_def]
    exact ((integrable_eval (μ := fun _ : Fin (N + 1) => gaussianReal 0 1) (i := i)
      IsGaussian.integrable_id).comp_snd _).mul_const 1
  have h := (integrable_and_integral_interp_external_field_mul_comp_log_ibp (N := N) hV hB q hr hs
    (g := fun _ => 1) (differentiable_const 1) hz (integrable_const 1) (by simp)).2
  simp only [mul_one, deriv_const, zero_sub, mul_neg, ← sub_eq_add_neg] at h
  have hone : ∫ _ω, (1 : ℝ) ∂interpDisorderLaw N M = 1 := by simp
  rw [h, integral_sub (integrable_const 1), hone]
  have := fun ω => isProbabilityMeasure_tilted_interpEnergy_of_le N M hV hB q r s ω
  refine integrable_of_measurable_bound (M := 1) (measurable_integral_pi_tilted
    (μ := interpBase N M) (E := fun ω => interpEnergy N M V q r s ω)
    (measurable_interpEnergy_uncurry N M hV q r s) (G := fun _ τ =>
      (∑ i, (((τ 0).1 i : ℤ) : ℝ) * (((τ 1).1 i : ℤ) : ℝ)) / ((N : ℝ) + 1)) (by fun_prop))
    fun ω => abs_integral_le_of_forall_abs_le _ fun τ => ?_
  rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < N + 1), div_le_one (by positivity)]
  refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
  simp [abs_mul, abs_unit_intCast]

end SpinGlasses
