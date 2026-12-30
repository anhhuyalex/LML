/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.SqrtSub
import LeanMachineLearning.SpinGlasses.Talagrand.FieldInterpolation.InterpolatingExternalFieldStein
import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaFieldSteinFirstMoment
import LeanMachineLearning.ForMathlib.Analysis.Calculus.DerivUpdate
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.StandardVector.GaussianPiExp
import LeanMachineLearning.ForMathlib.Algebra.Order.Ring.AbsMul
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.IntegrableOfBound
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Iterated.IteratedBound
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.BoundedTilted
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Units
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.StandardVector.GaussianCoord
public import LeanMachineLearning.SpinGlasses.Talagrand.FieldInterpolation.InterpolatingPressureDerivative
public import LeanMachineLearning.SpinGlasses.Talagrand.Perceptron.SmartPathModel
import LeanMachineLearning.ForMathlib.Data.Int.Order.Units
import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaProduct
import LeanMachineLearning.SpinGlasses.Basic

/-!
# Gaussian integration by parts for the field part of the interpolating pressure derivative

Talagrand, *Spin Glasses* Vol. I, Section 5.5, proof of Theorem 5.5.8 (the term `I` after (5.105)),
and Chapter 2, Section 2.4, (2.82) for the one-body energy. In the derivative of
`s ↦ p_{N,M,s}` (`hasDerivAt_interpPressure_eq`) the field part of `interpEnergyDeriv` is
`∑_k ∂_kV(S_{·,s}) S'_{k,s}`, with `S'_{k,s} = (2 √s)⁻¹ S_k - (2 √(1-s))⁻¹ θ_k` linear in the
Gaussian coordinates `(g_{k i})_i`, `z_k` of the disorder and `ξ_k` of the state. Gaussian
integration by parts in each of them
(`ProbabilityTheory.integral_integral_coord_sum_tilted_mul_comp_log_eq`) cancels the same-replica
terms exactly, because `E S'_k S_k = 0` for one configuration
(`sum_interpFieldSlope_mul_interpSpeedCoef`), and leaves the cross-replica term with the covariance
`E S'_k(τ¹) S_k(τ²) = (R₁₂ - q) / 2` (`sum_interpSpeedCoef_mul_interpFieldSlope`). No heuristic
principle is used. Only the field `k` moves with the coordinates `(g_{k ·}, z_k, ξ_k)`; the
external field `z'` does not move, and the hypotheses on `V` are those of
`SmartPathFieldPotential` (a second partial `V''` bounded by `D₂` is needed to differentiate the
speed `∂_kV(S)` along the coordinate lines).

## Main declarations

* `SpinGlasses.integral_interp_fieldDeriv_ibp`: for `0 < s < 1`, `q ∈ [0, 1]`,
  `ν_s(S'_{k,s} ∂_kV(S_{·,s})) = -(1/2) ν_s((R₁₂ - q) ∂_kV(S¹) ∂_kV(S²))`;
* `SpinGlasses.integrable_and_integral_interp_fieldDeriv_mul_comp_log_ibp`: the same with a factor
  `g(log Z)`, where `Z` is the partition function;
* `SpinGlasses.integral_interp_fieldSum_ibp`: the first identity summed over `k`, the
  Gibbs average of the field part of `interpEnergyDeriv`;
* `SpinGlasses.integrable_integral_interp_fieldDeriv`, `integrable_integral_interp_fieldSum`:
  the integrability in the disorder needed to combine them with the other terms;
* `SpinGlasses.sum_interpSpeedCoef_mul_interpFieldSlope`,
  `sum_interpFieldSlope_mul_interpSpeedCoef`:
  the covariance computations.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Function Finset
open scoped NNReal SpinGlasses.FreeEnergyNotation

namespace SpinGlasses

/-! ### The Gaussian coordinates of the field `S_k` -/

/-- The quenched Gaussian coordinates of the interpolated field `S_{k,s}`, indexed by
`Fin (N + 1) ⊕ Unit`: the row entries `g_{k i}` and the shared Gaussian `z_k`. -/
def interpQuenchedCoord (N M : ℕ) (k : Fin M) (j : Fin (N + 1) ⊕ Unit)
    (ω : InterpDisorder N M) : ℝ :=
  Sum.elim (fun i => ω.1.1 k i) (fun _ => ω.1.2 k) j

/-- The line through `ω` along the coordinate `interpQuenchedCoord N M k j`. -/
def interpQuenchedUpdate (N M : ℕ) (k : Fin M) (j : Fin (N + 1) ⊕ Unit)
    (ω : InterpDisorder N M) (τ : ℝ) : InterpDisorder N M :=
  Sum.elim (fun i => ((Function.update ω.1.1 k (Function.update (ω.1.1 k) i τ), ω.1.2), ω.2))
    (fun _ => ((ω.1.1, Function.update ω.1.2 k τ), ω.2)) j

/-- The slope of the field `S_{k,s}` along the quenched coordinate `j`:
`√s (N+1)^{-1/2} σ_i` along `g_{k i}` and `√(1-s) √q` along `z_k`. -/
noncomputable def interpFieldSlope (N : ℕ) {M : ℕ} (q s : ℝ) (j : Fin (N + 1) ⊕ Unit)
    (x : InterpState N M) : ℝ :=
  Sum.elim (fun i => √s * ((Real.sqrt (N + 1 : ℕ))⁻¹ * ((x.1 i : ℤ) : ℝ)))
    (fun _ => √(1 - s) * √q) j

/-- The coefficient of the quenched coordinate `j` in the speed `S'_{k,s}`:
`(2 √s)⁻¹ (N+1)^{-1/2} σ_i` for `g_{k i}` and `-(2 √(1-s))⁻¹ √q` for `z_k`. -/
noncomputable def interpSpeedCoef (N : ℕ) {M : ℕ} (q s : ℝ) (j : Fin (N + 1) ⊕ Unit)
    (x : InterpState N M) : ℝ :=
  Sum.elim (fun i => (2 * √s)⁻¹ * ((Real.sqrt (N + 1 : ℕ))⁻¹ * ((x.1 i : ℤ) : ℝ)))
    (fun _ => -((2 * √(1 - s))⁻¹ * √q)) j

/-- The second component of the disorder is not moved by a quenched coordinate of `S_k`. -/
theorem interpQuenchedUpdate_snd (N M : ℕ) (k : Fin M) (j : Fin (N + 1) ⊕ Unit)
    (ω : InterpDisorder N M) (τ : ℝ) : (interpQuenchedUpdate N M k j ω τ).2 = ω.2 := by
  rcases j with i | u <;> rfl

/-- The line returns to the starting point at the value of the coordinate. -/
theorem interpQuenchedUpdate_self (N M : ℕ) (k : Fin M) (j : Fin (N + 1) ⊕ Unit)
    (ω : InterpDisorder N M) :
    interpQuenchedUpdate N M k j ω (interpQuenchedCoord N M k j ω) = ω := by
  rcases j with i | u <;> simp [interpQuenchedUpdate, interpQuenchedCoord]

/-- Along a quenched coordinate of `S_k` the field vector moves in the coordinate `k` only, at
the speed `interpFieldSlope`. -/
theorem interpField_quenchedUpdate (N M : ℕ) (q s : ℝ) (k : Fin M) (j : Fin (N + 1) ⊕ Unit)
    (ω : InterpDisorder N M) (x : InterpState N M) (τ : ℝ) :
    (fun k' => interpField N M q s (interpQuenchedUpdate N M k j ω τ) x k') =
      Function.update (fun k' => interpField N M q s ω x k') k
        (interpField N M q s (interpQuenchedUpdate N M k j ω 0) x k +
          interpFieldSlope N q s j x * τ) := by
  funext k'
  rcases eq_or_ne k' k with rfl | hk
  · rw [Function.update_self]
    rcases j with i | u
    · simp only [interpField_def, interpQuenchedUpdate, Sum.elim_inl, interpFieldSlope,
        Function.update_self]
      have hu : ∀ i', Function.update (ω.1.1 k') i τ i' =
          Function.update (ω.1.1 k') i 0 i' + if i' = i then τ else 0 :=
        fun i' => by by_cases h : i' = i <;> simp [h]
      simp only [hu, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      ring
    · simp only [interpField_def, interpQuenchedUpdate, Sum.elim_inr, interpFieldSlope,
        Function.update_self]
      ring
  · rw [Function.update_of_ne hk]
    rcases j with i | u <;>
      simp only [interpField_def, interpQuenchedUpdate, Sum.elim_inl, Sum.elim_inr,
        Function.update_of_ne hk]

/-- Along the coordinate `ξ_k` of the state the field vector moves in the coordinate `k` only, at
the speed `√(1-s) √(1-q)`. -/
theorem interpField_update_xi (N M : ℕ) (q s : ℝ) (k : Fin M) (ω : InterpDisorder N M)
    (σ : Fin (N + 1) → ℤˣ) (ξ : Fin M → ℝ) (τ : ℝ) :
    (fun k' => interpField N M q s ω (σ, Function.update ξ k τ) k') =
      Function.update (fun k' => interpField N M q s ω (σ, ξ) k') k
        (interpField N M q s ω (σ, Function.update ξ k 0) k + √(1 - s) * √(1 - q) * τ) := by
  funext k'
  rcases eq_or_ne k' k with rfl | hk
  · simp only [interpField_def, Function.update_self]
    ring
  · simp only [interpField_def, Function.update_of_ne hk]

/-- The quenched coordinates of `S_k` are standard Gaussian coordinates of the disorder law. -/
theorem isStdGaussianCoord_interpQuenchedCoord (N M : ℕ) (k : Fin M) (j : Fin (N + 1) ⊕ Unit) :
    IsStdGaussianCoord (interpDisorderLaw N M) (interpQuenchedCoord N M k j)
      (interpQuenchedUpdate N M k j) := by
  rw [interpDisorderLaw_def]
  rcases j with i | u
  · exact ((((IsStdGaussianCoord.pi (μ := fun _ : Fin (N + 1) => gaussianReal 0 1) (j := i)
      isStdGaussianCoord_gaussianReal).pi
      (μ := fun _ : Fin M => Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1) (j := k)
      ).prod_left (Q := Measure.pi fun _ : Fin M => gaussianReal 0 1)).prod_left
      (Q := Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1) :)
  · exact ((((IsStdGaussianCoord.pi (μ := fun _ : Fin M => gaussianReal 0 1) (j := k)
      isStdGaussianCoord_gaussianReal).prod_right
      (P := Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1)
      ).prod_left (Q := Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1)) :)

/-- The coordinate `ξ_k` is a standard Gaussian coordinate of the base law of the state. -/
theorem isStdGaussianCoord_interpBase_xi (N M : ℕ) (k : Fin M) :
    IsStdGaussianCoord (interpBase N M) (fun x : InterpState N M => x.2 k)
      (fun x τ => (x.1, Function.update x.2 k τ)) := by
  rw [interpBase_def]
  exact ((IsStdGaussianCoord.pi (μ := fun _ : Fin M => gaussianReal 0 1) (j := k)
    isStdGaussianCoord_gaussianReal).prod_right
    (P := (Measure.count : Measure (Fin (N + 1) → ℤˣ))) :)

/-! ### Covariance structure -/

/-- **Covariance of the speed with the field of another replica:** the quenched part of
`E S'_k(τ¹) S_k(τ²)` is `(R₁₂ - q) / 2`. -/
theorem sum_interpSpeedCoef_mul_interpFieldSlope (N : ℕ) {M : ℕ} {q s : ℝ}
    (hs : s ∈ Set.Ioo (0 : ℝ) 1) (hq : 0 ≤ q) (x y : InterpState N M) :
    ∑ j, interpSpeedCoef N q s j x * interpFieldSlope N q s j y =
      (1 / 2) * ((((N : ℝ) + 1)⁻¹ * ∑ i, ((x.1 i : ℤ) : ℝ) * ((y.1 i : ℤ) : ℝ)) - q) := by
  have hs0 : √s ≠ 0 := (Real.sqrt_pos.2 hs.1).ne'
  have h1s : √(1 - s) ≠ 0 := (Real.sqrt_pos.2 (sub_pos.2 hs.2)).ne'
  have hsq_L : (Real.sqrt (N + 1 : ℕ))⁻¹ * (Real.sqrt (N + 1 : ℕ))⁻¹ = ((N : ℝ) + 1)⁻¹ := by
    rw [Real.inv_sqrt_mul_self (Nat.cast_nonneg _)]; push_cast; rfl
  have hq' : √q * √q = q := Real.mul_self_sqrt hq
  rw [Fintype.sum_sum_type]
  simp only [interpSpeedCoef, interpFieldSlope, Sum.elim_inl, Sum.elim_inr, Finset.univ_unique,
    Finset.sum_singleton]
  have e1 : ∀ i, (2 * √s)⁻¹ * ((Real.sqrt (N + 1 : ℕ))⁻¹ * ((x.1 i : ℤ) : ℝ)) *
      (√s * ((Real.sqrt (N + 1 : ℕ))⁻¹ * ((y.1 i : ℤ) : ℝ))) =
      (1 / 2) * (((N : ℝ) + 1)⁻¹ * (((x.1 i : ℤ) : ℝ) * ((y.1 i : ℤ) : ℝ))) := fun i => by
    rw [← hsq_L]; field_simp
  have e2 : -((2 * √(1 - s))⁻¹ * √q) * (√(1 - s) * √q) = -(1 / 2) * q := by
    have hc : (2 * √(1 - s))⁻¹ * √(1 - s) = 1 / 2 := by field_simp
    linear_combination (-(√q * √q)) * hc - (1 / 2) * hq'
  rw [Finset.sum_congr rfl fun i _ => e1 i, ← Finset.mul_sum, ← Finset.mul_sum, e2]
  ring

/-- **The field and its speed are uncorrelated:** the covariance of `S'_k` with `S_k` of the same
configuration vanishes, the contribution of `ξ_k` cancelling that of `(g_k, z_k)`. -/
theorem sum_interpFieldSlope_mul_interpSpeedCoef (N : ℕ) {M : ℕ} {q s : ℝ}
    (hs : s ∈ Set.Ioo (0 : ℝ) 1) (hq : q ∈ Set.Icc (0 : ℝ) 1) (x : InterpState N M) :
    ∑ j, interpFieldSlope N q s j x * interpSpeedCoef N q s j x +
      (√(1 - s) * √(1 - q)) * (-((2 * √(1 - s))⁻¹ * √(1 - q))) = 0 := by
  have h1s : √(1 - s) ≠ 0 := (Real.sqrt_pos.2 (sub_pos.2 hs.2)).ne'
  have hq' : √(1 - q) * √(1 - q) = 1 - q := Real.mul_self_sqrt (sub_nonneg.2 hq.2)
  have h := sum_interpSpeedCoef_mul_interpFieldSlope N hs hq.1 x x
  have hself : ((N : ℝ) + 1)⁻¹ * ∑ i, ((x.1 i : ℤ) : ℝ) * ((x.1 i : ℤ) : ℝ) = 1 := by
    simp only [← sq, Int.units_cast_sq, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one]
    push_cast
    field_simp
  rw [hself] at h
  have e : (√(1 - s) * √(1 - q)) * (-((2 * √(1 - s))⁻¹ * √(1 - q))) = -(1 / 2) * (1 - q) := by
    have hc : (2 * √(1 - s))⁻¹ * √(1 - s) = 1 / 2 := by field_simp
    linear_combination (-(√(1 - q) * √(1 - q))) * hc - (1 / 2) * hq'
  rw [e]
  simp only [mul_comm (interpFieldSlope N q s _ x)] at *
  linarith

/-! ### Bounds, measurability and the speed -/

/-- The slopes of the field are bounded. -/
theorem abs_interpFieldSlope_le (N : ℕ) {M : ℕ} (q s : ℝ) (j : Fin (N + 1) ⊕ Unit)
    (x : InterpState N M) :
    |interpFieldSlope N q s j x| ≤ √s * (Real.sqrt (N + 1 : ℕ))⁻¹ + √(1 - s) * √q := by
  have h2 : 0 ≤ √(1 - s) * √q := by positivity
  have h1 : 0 ≤ √s * (Real.sqrt (N + 1 : ℕ))⁻¹ := by positivity
  rcases j with i | u
  · simp only [interpFieldSlope, Sum.elim_inl, ← mul_assoc]
    rw [abs_mul, abs_unit_intCast, mul_one, abs_of_nonneg h1]
    linarith
  · simp only [interpFieldSlope, Sum.elim_inr]
    rw [abs_of_nonneg h2]
    linarith

/-- The coefficients of the speed are bounded. -/
theorem abs_interpSpeedCoef_le (N : ℕ) {M : ℕ} (q s : ℝ) (j : Fin (N + 1) ⊕ Unit)
    (x : InterpState N M) :
    |interpSpeedCoef N q s j x| ≤
      (2 * √s)⁻¹ * (Real.sqrt (N + 1 : ℕ))⁻¹ + (2 * √(1 - s))⁻¹ * √q := by
  have h2 : 0 ≤ (2 * √(1 - s))⁻¹ * √q := by positivity
  have h1 : 0 ≤ (2 * √s)⁻¹ * (Real.sqrt (N + 1 : ℕ))⁻¹ := by positivity
  rcases j with i | u
  · simp only [interpSpeedCoef, Sum.elim_inl, ← mul_assoc]
    rw [abs_mul, abs_unit_intCast, mul_one, abs_of_nonneg h1]
    linarith
  · simp only [interpSpeedCoef, Sum.elim_inr]
    rw [abs_neg, abs_of_nonneg h2]
    linarith

/-- The slope of the field is measurable in the state. -/
theorem measurable_interpFieldSlope (N : ℕ) {M : ℕ} (q s : ℝ) (j : Fin (N + 1) ⊕ Unit) :
    Measurable fun x : InterpState N M => interpFieldSlope N q s j x := by
  rcases j with i | u <;> simp only [interpFieldSlope, Sum.elim_inl, Sum.elim_inr] <;> fun_prop

/-- The coefficient of the speed is measurable in the state. -/
theorem measurable_interpSpeedCoef (N : ℕ) {M : ℕ} (q s : ℝ) (j : Fin (N + 1) ⊕ Unit) :
    Measurable fun x : InterpState N M => interpSpeedCoef N q s j x := by
  rcases j with i | u <;> simp only [interpSpeedCoef, Sum.elim_inl, Sum.elim_inr] <;> fun_prop

/-- **The speed `S'_{k,s}` in Gaussian coordinates:** it is linear in the quenched coordinates
`(g_k, z_k)` and in `ξ_k`. -/
theorem interpFieldDeriv_eq_sum (N M : ℕ) (q s : ℝ) (k : Fin M) (ω : InterpDisorder N M)
    (x : InterpState N M) :
    interpFieldDeriv N M q s ω x k =
      ∑ j, interpSpeedCoef N q s j x * interpQuenchedCoord N M k j ω +
        (-((2 * √(1 - s))⁻¹ * √(1 - q))) * x.2 k := by
  rw [Fintype.sum_sum_type, interpFieldDeriv_def]
  simp only [interpSpeedCoef, interpQuenchedCoord, Sum.elim_inl, Sum.elim_inr, Finset.univ_unique,
    Finset.sum_singleton, Finset.mul_sum]
  have e : ∀ i, (2 * √s)⁻¹ * ((Real.sqrt (N + 1 : ℕ))⁻¹ * ((x.1 i : ℤ) : ℝ)) * ω.1.1 k i =
      (2 * √s)⁻¹ * ((Real.sqrt (N + 1 : ℕ))⁻¹ * (ω.1.1 k i * ((x.1 i : ℤ) : ℝ))) :=
    fun i => by ring
  rw [Finset.sum_congr rfl fun i _ => e i]
  ring

/-! ### Gaussian integration by parts for the field of one constraint -/

/-- The quenched coordinates have moments of all orders in the disorder. -/
theorem memLp_interpQuenchedCoord (N M : ℕ) (k : Fin M) (j : Fin (N + 1) ⊕ Unit) (p : ℝ≥0) :
    MemLp (interpQuenchedCoord N M k j) p (interpDisorderLaw N M) := by
  rcases j with i | u
  · exact (((memLp_coord_pi_gaussianReal i p).comp_measurePreserving (measurePreserving_eval
      (fun _ : Fin M => Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1) k)).comp_fst _).comp_fst
      _
  · exact ((memLp_coord_pi_gaussianReal k p).comp_snd _).comp_fst _

/-- The quenched coordinates are integrable in the disorder. -/
theorem integrable_interpQuenchedCoord (N M : ℕ) (k : Fin M) (j : Fin (N + 1) ⊕ Unit) :
    Integrable (interpQuenchedCoord N M k j) (interpDisorderLaw N M) :=
  memLp_one_iff_integrable.1 (memLp_interpQuenchedCoord N M k j 1)

/-- The coordinate `ξ_k` is integrable under the base law. -/
theorem integrable_interpBase_xi (N M : ℕ) (k : Fin M) :
    Integrable (fun x : InterpState N M => x.2 k) (interpBase N M) :=
  (integrable_eval (μ := fun _ : Fin M => gaussianReal 0 1) (i := k)
    IsGaussian.integrable_id).comp_snd _

section Stein

variable {N M : ℕ} {V : (Fin M → ℝ) → ℝ} {V' V'' : Fin M → (Fin M → ℝ) → ℝ} {B D D₂ : ℝ}

/-- Along a quenched coordinate of `S_k` a function of the field vector moves with the slope
`interpFieldSlope` times its partial derivative in the coordinate `k`. -/
theorem hasDerivAt_comp_interpField_quenchedUpdate {W W' : (Fin M → ℝ) → ℝ} {k : Fin M}
    (hW : ∀ S r, HasDerivAt (fun r => W (update S k r)) (W' (update S k r)) r) (q s : ℝ)
    (j : Fin (N + 1) ⊕ Unit) (ω : InterpDisorder N M) (x : InterpState N M) (r : ℝ) :
    HasDerivAt (fun τ => W (interpField N M q s (interpQuenchedUpdate N M k j ω τ) x))
      (interpFieldSlope N q s j x *
        W' (interpField N M q s (interpQuenchedUpdate N M k j ω r) x)) r :=
  hasDerivAt_comp_of_eq_update hW (fun τ => interpField_quenchedUpdate N M q s k j ω x τ) r

/-- Along the coordinate `ξ_k` of the state a function of the field vector moves with the slope
`√(1-s) √(1-q)` times its partial derivative in the coordinate `k`. -/
theorem hasDerivAt_comp_interpField_update_xi {W W' : (Fin M → ℝ) → ℝ} {k : Fin M}
    (hW : ∀ S r, HasDerivAt (fun r => W (update S k r)) (W' (update S k r)) r) (q s : ℝ)
    (ω : InterpDisorder N M) (x : InterpState N M) :
    HasDerivAt (fun τ => W (interpField N M q s ω (x.1, update x.2 k τ)))
      (√(1 - s) * √(1 - q) * W' (interpField N M q s ω x)) (x.2 k) := by
  have h := hasDerivAt_comp_of_eq_update hW
    (fun τ => interpField_update_xi N M q s k ω x.1 x.2 τ) (x.2 k)
  simpa only [update_eq_self] using h

/-- **Gaussian integration by parts for the field of one constraint, with a function of the free
energy.** Let `Z` be the partition function of the interpolating energy. If `g(log Z)`,
`g'(log Z)` and the products of `g(log Z)` with the Gaussians `g_{k i}`, `z_k` are integrable, then
`𝔼[⟨S'_{k,s} ∂_kV(S)⟩ g(log Z)] = (1/2) 𝔼[⟨(R₁₂ - q) ∂_kV(S¹) ∂_kV(S²)⟩ (g' - g)(log Z)]`, and the
left-hand side is integrable. -/
theorem integrable_and_integral_interp_fieldDeriv_mul_comp_log_ibp
    (hV : SmartPathFieldPotential V V' V'' B D D₂) {q : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) 1)
    (r : ℝ) {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) (k : Fin M) {g : ℝ → ℝ} (hg : Differentiable ℝ g)
    (hcg : ∀ j, Integrable (fun ω => interpQuenchedCoord N M k j ω *
      g (Real.log (∫ x, Real.exp (interpEnergy N M V q r s ω x) ∂interpBase N M)))
      (interpDisorderLaw N M))
    (hgi : Integrable (fun ω =>
      g (Real.log (∫ x, Real.exp (interpEnergy N M V q r s ω x) ∂interpBase N M)))
      (interpDisorderLaw N M))
    (hg' : Integrable (fun ω =>
      deriv g (Real.log (∫ x, Real.exp (interpEnergy N M V q r s ω x) ∂interpBase N M)))
      (interpDisorderLaw N M)) :
    Integrable (fun ω => (∫ x, interpFieldDeriv N M q s ω x k * V' k (interpField N M q s ω x)
        ∂(interpBase N M).tilted (interpEnergy N M V q r s ω)) *
      g (Real.log (∫ x, Real.exp (interpEnergy N M V q r s ω x) ∂interpBase N M)))
      (interpDisorderLaw N M) ∧
    ∫ ω, (∫ x, interpFieldDeriv N M q s ω x k * V' k (interpField N M q s ω x)
        ∂(interpBase N M).tilted (interpEnergy N M V q r s ω)) *
      g (Real.log (∫ x, Real.exp (interpEnergy N M V q r s ω x) ∂interpBase N M))
        ∂interpDisorderLaw N M =
      1 / 2 * ∫ ω, (∫ τ : Fin 2 → InterpState N M,
        ((∑ i, (((τ 0).1 i : ℤ) : ℝ) * (((τ 1).1 i : ℤ) : ℝ)) / ((N : ℝ) + 1) - q) *
          V' k (interpField N M q s ω (τ 0)) * V' k (interpField N M q s ω (τ 1))
        ∂(Measure.pi fun _ : Fin 2 => (interpBase N M).tilted (interpEnergy N M V q r s ω))) *
        (deriv g (Real.log (∫ x, Real.exp (interpEnergy N M V q r s ω x) ∂interpBase N M)) -
          g (Real.log (∫ x, Real.exp (interpEnergy N M V q r s ω x) ∂interpBase N M)))
        ∂interpDisorderLaw N M := by
  have hfield : Measurable fun p : InterpDisorder N M × InterpState N M =>
      fun k' => interpField N M q s p.1 p.2 k' :=
    measurable_pi_iff.2 fun k' => measurable_interpField_uncurry N M q s k'
  have key := integral_integral_coord_sum_tilted_mul_comp_log_eq (μ := interpBase N M)
    (isStdGaussianCoord_interpQuenchedCoord N M k) (interpQuenchedUpdate_self N M k)
    (isStdGaussianCoord_interpBase_xi N M k) (integrable_interpBase_xi N M k) (fun x => by simp)
    (E := interpEnergy N M V q r s) (v₁ := fun ω x => V' k (interpField N M q s ω x))
    (v₂ := fun ω x => V'' k (interpField N M q s ω x)) (b := interpFieldSlope N q s)
    (β := interpSpeedCoef N q s) (bd := fun _ => √(1 - s) * √(1 - q))
    (βd := fun _ => -((2 * √(1 - s))⁻¹ * √(1 - q)))
    (measurable_interpEnergy_uncurry N M hV.measurable q r s)
    ((hV.measurable_partial k).comp hfield) ((hV.measurable_partial₂ k).comp hfield)
    (measurable_interpFieldSlope N q s) (measurable_interpSpeedCoef N q s)
    measurable_const measurable_const
    (fun ω => ⟨_, interpEnergy_le_add_sum_abs N M hV.le q r s ω⟩)
    (fun ω a => hV.abs_partial_le k _) (fun ω a => hV.abs_partial₂_le k _)
    (fun j a => (abs_interpFieldSlope_le N q s j a).trans (le_add_of_nonneg_right (by positivity)))
    (fun j a => (abs_interpSpeedCoef_le N q s j a).trans (le_add_of_nonneg_right (abs_nonneg _)))
    (fun a => (abs_of_nonneg (by positivity)).trans_le (le_add_of_nonneg_left (by positivity)))
    (fun a => le_add_of_nonneg_left (by positivity))
    (fun j ω a r' => by
      simpa only [interpEnergy_def, interpQuenchedUpdate_snd] using
        (hasDerivAt_comp_interpField_quenchedUpdate (fun S t => hV.hasDerivAt_comp_update S k t)
          q s j ω a r').add_const (∑ i, ((a.1 i : ℤ) : ℝ) * √(1 - s) * ω.2 i * √r))
    (fun j ω a r' => hasDerivAt_comp_interpField_quenchedUpdate
      (fun S t => hV.hasDerivAt_partial_comp_update S k t) q s j ω a r')
    (fun ω a => by
      simpa only [interpEnergy_def] using
        (hasDerivAt_comp_interpField_update_xi (fun S t => hV.hasDerivAt_comp_update S k t)
          q s ω a).add_const (∑ i, ((a.1 i : ℤ) : ℝ) * √(1 - s) * ω.2 i * √r))
    (fun ω a => hasDerivAt_comp_interpField_update_xi
      (fun S t => hV.hasDerivAt_partial_comp_update S k t) q s ω a)
    (fun _ _ => rfl) (sum_interpFieldSlope_mul_interpSpeedCoef N hs hq) hg hcg hgi hg'
  simp only [← interpFieldDeriv_eq_sum] at key
  refine ⟨key.1, key.2.trans ?_⟩
  rw [← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  beta_reduce
  rw [← mul_assoc, ← integral_const_mul]
  refine congrArg (· * _) (integral_congr_ae (ae_of_all _ fun τ => ?_))
  beta_reduce
  rw [sum_interpSpeedCoef_mul_interpFieldSlope N hs hq.1, div_eq_inv_mul]
  ring

/-- **Integrability and the Gaussian integration by parts for the field of one constraint**
(both halves of `integral_interp_fieldDeriv_ibp`). -/
theorem integrable_and_integral_interp_fieldDeriv_ibp
    (hV : SmartPathFieldPotential V V' V'' B D D₂) {q : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) 1)
    (r : ℝ) {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) (k : Fin M) :
    Integrable (fun ω => ∫ x, interpFieldDeriv N M q s ω x k * V' k (interpField N M q s ω x)
        ∂(interpBase N M).tilted (interpEnergy N M V q r s ω)) (interpDisorderLaw N M) ∧
    ∫ ω, ∫ x, interpFieldDeriv N M q s ω x k * V' k (interpField N M q s ω x)
        ∂(interpBase N M).tilted (interpEnergy N M V q r s ω) ∂interpDisorderLaw N M =
      -(1 / 2) * ∫ ω, ∫ τ : Fin 2 → InterpState N M,
        ((∑ i, (((τ 0).1 i : ℤ) : ℝ) * (((τ 1).1 i : ℤ) : ℝ)) / ((N : ℝ) + 1) - q) *
          V' k (interpField N M q s ω (τ 0)) * V' k (interpField N M q s ω (τ 1))
        ∂(Measure.pi fun _ : Fin 2 => (interpBase N M).tilted (interpEnergy N M V q r s ω))
        ∂interpDisorderLaw N M := by
  have h := integrable_and_integral_interp_fieldDeriv_mul_comp_log_ibp (N := N) hV hq r hs k
    (g := fun _ => 1) (differentiable_const 1)
    (fun j => by simpa using integrable_interpQuenchedCoord N M k j) (integrable_const 1) (by simp)
  simpa [integral_neg] using h

/-- **Gaussian integration by parts on the field of one constraint** (the term `S'_{k,s}` of the
derivative of the interpolating pressure, Chapter 2 (2.82), without the heuristic principle):
`ν_s(S'_{k,s} ∂_kV(S_{·,s})) = -(1/2) ν_s((R₁₂ - q) ∂_kV(S¹) ∂_kV(S²))`,
`R₁₂ = (N+1)⁻¹ ∑_i σ¹_i σ²_i`, for `0 < s < 1`, `q ∈ [0, 1]`; here `ν_s` is the average over the
disorder `ω = ((g, z), z')` of the Gibbs average of the interpolating energy. -/
theorem integral_interp_fieldDeriv_ibp (hV : SmartPathFieldPotential V V' V'' B D D₂) {q : ℝ}
    (hq : q ∈ Set.Icc (0 : ℝ) 1) (r : ℝ) {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) (k : Fin M) :
    ∫ ω, ∫ x, interpFieldDeriv N M q s ω x k * V' k (interpField N M q s ω x)
        ∂(interpBase N M).tilted (interpEnergy N M V q r s ω) ∂interpDisorderLaw N M =
      -(1 / 2) * ∫ ω, ∫ τ : Fin 2 → InterpState N M,
        ((∑ i, (((τ 0).1 i : ℤ) : ℝ) * (((τ 1).1 i : ℤ) : ℝ)) / ((N : ℝ) + 1) - q) *
          V' k (interpField N M q s ω (τ 0)) * V' k (interpField N M q s ω (τ 1))
        ∂(Measure.pi fun _ : Fin 2 => (interpBase N M).tilted (interpEnergy N M V q r s ω))
        ∂interpDisorderLaw N M :=
  (integrable_and_integral_interp_fieldDeriv_ibp hV hq r hs k).2

/-- The Gibbs average of `S'_{k,s} ∂_kV(S_{·,s})` is integrable in the disorder. -/
theorem integrable_integral_interp_fieldDeriv (hV : SmartPathFieldPotential V V' V'' B D D₂)
    {q : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) 1) (r : ℝ) {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1)
    (k : Fin M) :
    Integrable (fun ω => ∫ x, interpFieldDeriv N M q s ω x k * V' k (interpField N M q s ω x)
        ∂(interpBase N M).tilted (interpEnergy N M V q r s ω)) (interpDisorderLaw N M) :=
  (integrable_and_integral_interp_fieldDeriv_ibp hV hq r hs k).1

/-- Under the Gibbs average of the interpolating energy, `S'_{k,s} ∂_kV(S_{·,s})` is integrable
in the state: the speed is dominated by the disorder plus a multiple of `|ξ_k|`. -/
theorem integrable_interpFieldDeriv_mul_tilted (hV : SmartPathFieldPotential V V' V'' B D D₂)
    (q r s : ℝ) (k : Fin M) (ω : InterpDisorder N M) :
    Integrable (fun x : InterpState N M =>
      V' k (interpField N M q s ω x) * interpFieldDeriv N M q s ω x k)
      ((interpBase N M).tilted (interpEnergy N M V q r s ω)) := by
  -- elaborated before it is unified with the goal, which is much cheaper
  have hfield_k (k' : Fin M) :=
    (measurable_interpField_uncurry N M q s k').comp (measurable_prodMk_left (x := ω))
  have hfield : Measurable fun x : InterpState N M => fun k' => interpField N M q s ω x k' :=
    measurable_pi_iff.2 hfield_k
  have hmeas : Measurable fun x : InterpState N M =>
      V' k (interpField N M q s ω x) * interpFieldDeriv N M q s ω x k := by
    refine ((hV.measurable_partial k).comp hfield).mul ?_
    simp only [interpFieldDeriv_def]
    fun_prop
  set c₁ : ℝ := (2 * √s)⁻¹ * ((Real.sqrt (N + 1 : ℕ))⁻¹ * ∑ i, |ω.1.1 k i|) +
    (2 * √(1 - s))⁻¹ * (√q * |ω.1.2 k|) with hc₁
  set c₂ : ℝ := (2 * √(1 - s))⁻¹ * √(1 - q) with hc₂
  refine integrable_tilted_of_abs_le_envelope (b := fun x => D * (c₁ + c₂ * |x.2 k|))
    (measurable_interpEnergy N M hV.measurable q r s ω).aemeasurable
    hmeas.aestronglyMeasurable ?_
    (ae_of_all _ fun x => interpEnergy_le_add_sum_abs N M hV.le q r s ω x)
    (ae_of_all _ fun x => ?_)
  · rw [interpBase_def]
    exact ((integrable_const c₁).add ((integrable_abs_interpState_xi N M k).const_mul c₂)
      ).const_mul D
  · rw [abs_mul]
    have hD0 : 0 ≤ D := (abs_nonneg _).trans (hV.abs_partial_le k 0)
    have hS : |interpFieldDeriv N M q s ω x k| ≤ c₁ + c₂ * |x.2 k| := by
      rw [interpFieldDeriv_def]
      have h1 : |(2 * √s)⁻¹ * ((Real.sqrt (N + 1 : ℕ))⁻¹ * ∑ i, ω.1.1 k i * ((x.1 i : ℤ) : ℝ))| ≤
          (2 * √s)⁻¹ * ((Real.sqrt (N + 1 : ℕ))⁻¹ * ∑ i, |ω.1.1 k i|) := by
        rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (2 * √s)⁻¹),
          abs_of_nonneg (by positivity : 0 ≤ (Real.sqrt (N + 1 : ℕ))⁻¹)]
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity))
          (by positivity)
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
        rw [abs_mul, abs_unit_intCast, mul_one]
      have h2 : |(2 * √(1 - s))⁻¹ * (√q * ω.1.2 k + √(1 - q) * x.2 k)| ≤
          (2 * √(1 - s))⁻¹ * (√q * |ω.1.2 k|) + c₂ * |x.2 k| := by
        rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (2 * √(1 - s))⁻¹), hc₂]
        refine (mul_le_mul_of_nonneg_left (abs_add_le _ _) (by positivity)).trans (le_of_eq ?_)
        rw [abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg q),
          abs_of_nonneg (Real.sqrt_nonneg (1 - q))]
        ring
      calc _ ≤ _ := abs_sub _ _
        _ ≤ _ := add_le_add h1 h2
        _ = _ := by rw [hc₁]; ring
    calc |V' k (interpField N M q s ω x)| * |interpFieldDeriv N M q s ω x k|
        ≤ D * (c₁ + c₂ * |x.2 k|) :=
          mul_le_mul (hV.abs_partial_le k _) hS (abs_nonneg _) hD0
      _ = _ := rfl

/-- Pointwise in the disorder, the Gibbs average of the whole field part of the energy derivative
is the sum of the single-constraint averages. -/
theorem integral_interp_fieldSum_eq_sum (hV : SmartPathFieldPotential V V' V'' B D D₂)
    (q r s : ℝ) (ω : InterpDisorder N M) :
    ∫ x, ∑ k, V' k (interpField N M q s ω x) * interpFieldDeriv N M q s ω x k
        ∂(interpBase N M).tilted (interpEnergy N M V q r s ω) =
      ∑ k, ∫ x, interpFieldDeriv N M q s ω x k * V' k (interpField N M q s ω x)
        ∂(interpBase N M).tilted (interpEnergy N M V q r s ω) := by
  rw [integral_finsetSum _ fun k _ => integrable_interpFieldDeriv_mul_tilted hV q r s k ω]
  exact Finset.sum_congr rfl fun k _ => integral_congr_ae (ae_of_all _ fun x => mul_comm _ _)

/-- The Gibbs average of the field part `∑_k ∂_kV(S_{·,s}) S'_{k,s}` of the energy derivative is
integrable in the disorder. -/
theorem integrable_integral_interp_fieldSum (hV : SmartPathFieldPotential V V' V'' B D D₂)
    {q : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) 1) (r : ℝ) {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    Integrable (fun ω => ∫ x, ∑ k, V' k (interpField N M q s ω x) * interpFieldDeriv N M q s ω x k
        ∂(interpBase N M).tilted (interpEnergy N M V q r s ω)) (interpDisorderLaw N M) := by
  simp_rw [integral_interp_fieldSum_eq_sum hV q r s]
  exact integrable_finsetSum _ fun k _ => integrable_integral_interp_fieldDeriv hV hq r hs k

/-- The two-replica kernel `(R₁₂ - q) ∂_kV(S¹) ∂_kV(S²)` is jointly measurable. -/
theorem measurable_overlapPair (hV : SmartPathFieldPotential V V' V'' B D D₂) (q s : ℝ)
    (k : Fin M) :
    Measurable fun p : InterpDisorder N M × (Fin 2 → InterpState N M) =>
      ((∑ i, (((p.2 0).1 i : ℤ) : ℝ) * (((p.2 1).1 i : ℤ) : ℝ)) / ((N : ℝ) + 1) - q) *
        V' k (interpField N M q s p.1 (p.2 0)) * V' k (interpField N M q s p.1 (p.2 1)) := by
  have hfieldp (i : Fin 2) : Measurable fun p : InterpDisorder N M × (Fin 2 → InterpState N M) =>
      fun k' => interpField N M q s p.1 (p.2 i) k' :=
    measurable_pi_iff.2 fun k' => (measurable_interpField_uncurry N M q s k').comp
      (f := fun p : InterpDisorder N M × (Fin 2 → InterpState N M) => (p.1, p.2 i))
      (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd))
  have h0 := (hV.measurable_partial k).comp (hfieldp 0)
  have h1 := (hV.measurable_partial k).comp (hfieldp 1)
  have hR : Measurable fun p : InterpDisorder N M × (Fin 2 → InterpState N M) =>
      ((∑ i, (((p.2 0).1 i : ℤ) : ℝ) * (((p.2 1).1 i : ℤ) : ℝ)) / ((N : ℝ) + 1) - q) := by
    fun_prop
  exact (hR.mul h0).mul h1

/-- The two-replica kernel is bounded by `(1 + |q|) D²`. -/
theorem abs_overlapPair_le (hV : SmartPathFieldPotential V V' V'' B D D₂) (q s : ℝ) (k : Fin M)
    (ω : InterpDisorder N M) (τ : Fin 2 → InterpState N M) :
    |((∑ i, (((τ 0).1 i : ℤ) : ℝ) * (((τ 1).1 i : ℤ) : ℝ)) / ((N : ℝ) + 1) - q) *
      V' k (interpField N M q s ω (τ 0)) * V' k (interpField N M q s ω (τ 1))| ≤
    (1 + |q|) * D * D := by
  have hmul {x y X Y : ℝ} (hx : |x| ≤ X) (hy : |y| ≤ Y) : |x * y| ≤ X * Y :=
    abs_mul_le_mul_of_abs_le hx hy
  have hR : |(∑ i, (((τ 0).1 i : ℤ) : ℝ) * (((τ 1).1 i : ℤ) : ℝ)) / ((N : ℝ) + 1)| ≤ 1 := by
    simpa [dotProduct, div_eq_inv_mul] using abs_card_inv_mul_dotProduct_le_one
      (fun i => (((τ 0).1 i : ℤ) : ℝ)) (fun i => (((τ 1).1 i : ℤ) : ℝ))
      (fun i => Int.abs_units_cast_le_one _) (fun i => Int.abs_units_cast_le_one _)
  exact hmul (hmul ((abs_sub _ _).trans (add_le_add hR le_rfl))
    (hV.abs_partial_le k _)) (hV.abs_partial_le k _)

/-- The two-replica kernel is integrable under the product of the Gibbs laws. -/
theorem integrable_overlapPair (hV : SmartPathFieldPotential V V' V'' B D D₂) (q r s : ℝ)
    (k : Fin M) (ω : InterpDisorder N M) :
    Integrable (fun τ : Fin 2 → InterpState N M =>
      ((∑ i, (((τ 0).1 i : ℤ) : ℝ) * (((τ 1).1 i : ℤ) : ℝ)) / ((N : ℝ) + 1) - q) *
        V' k (interpField N M q s ω (τ 0)) * V' k (interpField N M q s ω (τ 1)))
      (Measure.pi fun _ : Fin 2 => (interpBase N M).tilted (interpEnergy N M V q r s ω)) := by
  have := isProbabilityMeasure_tilted_interpEnergy_of_le N M hV.measurable hV.le q r s ω
  have hm := Measurable.of_uncurry_left (x := ω) (f := fun (ω : InterpDisorder N M)
    (τ : Fin 2 → InterpState N M) =>
      ((∑ i, (((τ 0).1 i : ℤ) : ℝ) * (((τ 1).1 i : ℤ) : ℝ)) / ((N : ℝ) + 1) - q) *
        V' k (interpField N M q s ω (τ 0)) * V' k (interpField N M q s ω (τ 1)))
    (measurable_overlapPair hV q s k)
  exact integrable_of_measurable_bound hm (abs_overlapPair_le hV q s k ω)

/-- The Gibbs average of the two-replica kernel is integrable in the disorder. -/
theorem integrable_integral_overlapPair (hV : SmartPathFieldPotential V V' V'' B D D₂)
    (q r s : ℝ) (k : Fin M) :
    Integrable (fun ω => ∫ τ : Fin 2 → InterpState N M,
      ((∑ i, (((τ 0).1 i : ℤ) : ℝ) * (((τ 1).1 i : ℤ) : ℝ)) / ((N : ℝ) + 1) - q) *
        V' k (interpField N M q s ω (τ 0)) * V' k (interpField N M q s ω (τ 1))
      ∂(Measure.pi fun _ : Fin 2 => (interpBase N M).tilted (interpEnergy N M V q r s ω)))
      (interpDisorderLaw N M) :=
  Integrable.of_bound (C := (1 + |q|) * D * D)
    (measurable_integral_pi_tilted (μ := interpBase N M)
      (E := fun ω x => interpEnergy N M V q r s ω x)
      (measurable_interpEnergy_uncurry N M hV.measurable q r s)
      (measurable_overlapPair hV q s k)).aestronglyMeasurable
    (ae_of_all _ fun ω => by
      have := isProbabilityMeasure_tilted_interpEnergy_of_le N M hV.measurable hV.le q r s ω
      rw [Real.norm_eq_abs]
      exact abs_integral_le_of_forall_abs_le _ (abs_overlapPair_le hV q s k ω))

/-- Pointwise in the disorder, the two-replica average of `(R₁₂ - q) ∑_k ∂_kV(S¹) ∂_kV(S²)` is the
sum of the single-constraint averages. -/
theorem integral_overlapPair_sum_eq_sum (hV : SmartPathFieldPotential V V' V'' B D D₂)
    (q r s : ℝ) (ω : InterpDisorder N M) :
    ∫ τ : Fin 2 → InterpState N M,
      ((∑ i, (((τ 0).1 i : ℤ) : ℝ) * (((τ 1).1 i : ℤ) : ℝ)) / ((N : ℝ) + 1) - q) *
        ∑ k, V' k (interpField N M q s ω (τ 0)) * V' k (interpField N M q s ω (τ 1))
      ∂(Measure.pi fun _ : Fin 2 => (interpBase N M).tilted (interpEnergy N M V q r s ω)) =
      ∑ k, ∫ τ : Fin 2 → InterpState N M,
        ((∑ i, (((τ 0).1 i : ℤ) : ℝ) * (((τ 1).1 i : ℤ) : ℝ)) / ((N : ℝ) + 1) - q) *
          V' k (interpField N M q s ω (τ 0)) * V' k (interpField N M q s ω (τ 1))
      ∂(Measure.pi fun _ : Fin 2 => (interpBase N M).tilted (interpEnergy N M V q r s ω)) := by
  refine Eq.trans (integral_congr_ae (ae_of_all _ fun τ => ?_))
    (integral_finsetSum _ fun k _ => integrable_overlapPair hV q r s k ω)
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by ring

/-- **Gaussian integration by parts on the whole field part of the energy derivative**
(the term `I` of the derivative of the interpolating pressure, after (5.105)):
`ν_s(∑_k ∂_kV(S_{·,s}) S'_{k,s}) = -(1/2) ν_s((R₁₂ - q) ∑_k ∂_kV(S¹) ∂_kV(S²))`, for `0 < s < 1`
and `q ∈ [0, 1]`, `R₁₂ = (N+1)⁻¹ ∑_i σ¹_i σ²_i`. -/
theorem integral_interp_fieldSum_ibp (hV : SmartPathFieldPotential V V' V'' B D D₂) {q : ℝ}
    (hq : q ∈ Set.Icc (0 : ℝ) 1) (r : ℝ) {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    ∫ ω, ∫ x, ∑ k, V' k (interpField N M q s ω x) * interpFieldDeriv N M q s ω x k
        ∂(interpBase N M).tilted (interpEnergy N M V q r s ω) ∂interpDisorderLaw N M =
      -(1 / 2) * ∫ ω, ∫ τ : Fin 2 → InterpState N M,
        ((∑ i, (((τ 0).1 i : ℤ) : ℝ) * (((τ 1).1 i : ℤ) : ℝ)) / ((N : ℝ) + 1) - q) *
          ∑ k, V' k (interpField N M q s ω (τ 0)) * V' k (interpField N M q s ω (τ 1))
        ∂(Measure.pi fun _ : Fin 2 => (interpBase N M).tilted (interpEnergy N M V q r s ω))
        ∂interpDisorderLaw N M := by
  simp_rw [integral_interp_fieldSum_eq_sum hV q r s, integral_overlapPair_sum_eq_sum hV q r s]
  rw [integral_finsetSum _ fun k _ => integrable_integral_interp_fieldDeriv hV hq r hs k,
    integral_finsetSum _ fun k _ => integrable_integral_overlapPair hV q r s k, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => integral_interp_fieldDeriv_ibp hV hq r hs k

end Stein

end SpinGlasses
