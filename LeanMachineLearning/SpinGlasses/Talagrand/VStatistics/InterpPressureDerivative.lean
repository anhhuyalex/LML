/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.FreeEnergyBase
public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.BoundedTilted
public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.ProductTiltedMarginal
public import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.SqrtSub
public import LeanMachineLearning.ForMathlib.Order.Interval.UnitIoo
public import LeanMachineLearning.ForMathlib.Probability.Gibbs.LogPartition
public import LeanMachineLearning.SpinGlasses.Talagrand.Perceptron.SmartPathModel

/-!
# The `s`-derivative of the interpolating pressure (Talagrand Section 5.5, after (5.105))

The interpolating system of (5.86)-(5.87) is `interpField`, `interpEnergy`, `interpPressure` of
`VStatistics/FreeEnergyBase.lean`. This file differentiates the interpolating pressure
`p_{N,M,s} = (N+1)⁻¹ E log ∫ exp(-H_{N,M,s})` under the integral sign, for a general field energy
`V : ℝ^M → ℝ` with Fréchet derivative `∑_k V'_k dS_k`, `|V| ≤ B`, `|V'_k| ≤ D`.

## Main declarations

* `SpinGlasses.interpFieldDeriv`: `S'_{k,s} = (2 √s)⁻¹ S_k - (2 √(1-s))⁻¹ θ_k`, the
  `s`-derivative of the interpolated field `interpField`;
* `SpinGlasses.interpEnergyDeriv`: the `s`-derivative of `interpEnergy`,
  `∑_k V'_k(S_{·,s}) S'_{k,s} - (2 √(1-s))⁻¹ ∑_i σ_i z'_i √r`;
* `SpinGlasses.hasDerivAt_interpField`, `hasDerivAt_interpEnergy`: the pointwise derivatives;
* `SpinGlasses.hasDerivAt_log_integral_exp_interpEnergy`: derivative of the log partition function
  at fixed disorder, equal to the Gibbs average of `interpEnergyDeriv`;
* `SpinGlasses.hasDerivAt_interpPressure_eq`: **the derivative of `s ↦ p_{N,M,s}` on `(0, 1)`** is
  `(N+1)⁻¹ E ⟨interpEnergyDeriv⟩`;
* envelope tools `interpDerivDisorderBound`, `interpDerivStateBound`,
  `abs_interpEnergyDeriv_le`, `abs_integral_interpEnergyDeriv_tilted_le`: the Gibbs average of
  `|ξ_k|` is at most `e^{2B}` times its Gaussian average
  (`integral_abs_interpState_xi_tilted_le`), uniformly in the disorder.

The two Gaussian integrations by parts that turn this derivative into the formula of the book
(Statement A of the plan, `-(r/2)(1-q) - (1/2) ν_s((R₁₂-q)(T-r))`) are separate packages.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Function Finset Filter Topology
open scoped NNReal SpinGlasses.FieldEnergyNotation

namespace SpinGlasses

/-! ### Definitions -/

/-- Definitional unfolding of `interpField` (`S_{k,s} = √s S_k + √(1-s) θ_k`). -/
theorem interpField_def (N M : ℕ) (q s : ℝ) (ω : InterpDisorder N M) (x : InterpState N M)
    (k : Fin M) : interpField N M q s ω x k =
    √s * ((Real.sqrt (N + 1 : ℕ))⁻¹ * ∑ i, ω.1.1 k i * ((x.1 i : ℤ) : ℝ)) +
      √(1 - s) * (√q * ω.1.2 k + √(1 - q) * x.2 k) := rfl

/-- Definitional unfolding of `interpEnergy`. -/
theorem interpEnergy_def (N M : ℕ) (V : (Fin M → ℝ) → ℝ) (q r s : ℝ) (ω : InterpDisorder N M)
    (x : InterpState N M) : interpEnergy N M V q r s ω x =
    V (interpField N M q s ω x) + ∑ i, ((x.1 i : ℤ) : ℝ) * √(1 - s) * ω.2 i * √r := rfl

/-- The `s`-derivative of the interpolated field `S_{k,s}`:
`S'_{k,s} = (2 √s)⁻¹ S_k - (2 √(1-s))⁻¹ θ_k`, `θ_k = √q z_k + √(1-q) ξ_k`. -/
noncomputable def interpFieldDeriv (N M : ℕ) (q s : ℝ) (ω : InterpDisorder N M)
    (x : InterpState N M) (k : Fin M) : ℝ :=
  (2 * √s)⁻¹ * ((Real.sqrt (N + 1 : ℕ))⁻¹ * ∑ i, ω.1.1 k i * ((x.1 i : ℤ) : ℝ)) -
    (2 * √(1 - s))⁻¹ * (√q * ω.1.2 k + √(1 - q) * x.2 k)

/-- Definitional unfolding of `interpFieldDeriv`. -/
theorem interpFieldDeriv_def (N M : ℕ) (q s : ℝ) (ω : InterpDisorder N M)
    (x : InterpState N M) (k : Fin M) : interpFieldDeriv N M q s ω x k =
  (2 * √s)⁻¹ * ((Real.sqrt (N + 1 : ℕ))⁻¹ * ∑ i, ω.1.1 k i * ((x.1 i : ℤ) : ℝ)) -
    (2 * √(1 - s))⁻¹ * (√q * ω.1.2 k + √(1 - q) * x.2 k) := rfl

/-- The `s`-derivative of the interpolating energy `interpEnergy`:
`∑_k V'_k(S_{·,s}) S'_{k,s} - (2 √(1-s))⁻¹ ∑_i σ_i z'_i √r`. -/
noncomputable def interpEnergyDeriv (N M : ℕ) (V' : Fin M → (Fin M → ℝ) → ℝ) (q r s : ℝ)
    (ω : InterpDisorder N M) (x : InterpState N M) : ℝ :=
  ∑ k, V' k (interpField N M q s ω x) * interpFieldDeriv N M q s ω x k -
    (2 * √(1 - s))⁻¹ * ∑ i, ((x.1 i : ℤ) : ℝ) * ω.2 i * √r

/-- Definitional unfolding of `interpEnergyDeriv`. -/
theorem interpEnergyDeriv_def (N M : ℕ) (V' : Fin M → (Fin M → ℝ) → ℝ) (q r s : ℝ)
    (ω : InterpDisorder N M) (x : InterpState N M) : interpEnergyDeriv N M V' q r s ω x =
  ∑ k, V' k (interpField N M q s ω x) * interpFieldDeriv N M q s ω x k -
    (2 * √(1 - s))⁻¹ * ∑ i, ((x.1 i : ℤ) : ℝ) * ω.2 i * √r := rfl

/-! ### Pointwise derivative -/

/-- The `s`-derivative of the interpolated field, for `0 < s < 1`. -/
theorem hasDerivAt_interpField (N M : ℕ) (q : ℝ) {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1)
    (ω : InterpDisorder N M) (x : InterpState N M) (k : Fin M) :
    HasDerivAt (fun s' => interpField N M q s' ω x k) (interpFieldDeriv N M q s ω x k) s := by
  have h := hasDerivAt_sqrt_mul_add_sqrt_one_sub_mul hs.1.ne' hs.2.ne
    ((Real.sqrt (N + 1 : ℕ))⁻¹ * ∑ i, ω.1.1 k i * ((x.1 i : ℤ) : ℝ))
    (√q * ω.1.2 k + √(1 - q) * x.2 k)
  exact h.congr_deriv (by simp only [interpFieldDeriv_def, div_eq_inv_mul])

/-- The `s`-derivative of the interpolating energy at a fixed state and disorder, for `0 < s < 1`;
only the Fréchet derivative of `V` is used. -/
theorem hasDerivAt_interpEnergy (N M : ℕ) {V : (Fin M → ℝ) → ℝ} {V' : Fin M → (Fin M → ℝ) → ℝ}
    (hV : ∀ S, HasFDerivAt V
      (∑ k, V' k S • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin M => ℝ) k) S)
    (q r : ℝ) {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) (ω : InterpDisorder N M)
    (x : InterpState N M) :
    HasDerivAt (fun s' => interpEnergy N M V q r s' ω x)
      (interpEnergyDeriv N M V' q r s ω x) s := by
  have hF : HasDerivAt (fun s' k => interpField N M q s' ω x k)
      (fun k => interpFieldDeriv N M q s ω x k) s :=
    hasDerivAt_pi.2 fun k => hasDerivAt_interpField N M q hs ω x k
  have hU := (hV (interpField N M q s ω x)).comp_hasDerivAt s hF
  have hY : HasDerivAt (fun τ : ℝ => √(1 - τ)) (-1 / (2 * √(1 - s))) s :=
    ((hasDerivAt_id s).const_sub 1).sqrt (sub_pos.2 hs.2).ne'
  have hE := HasDerivAt.fun_sum (u := Finset.univ) fun i (_ : i ∈ Finset.univ) =>
    ((hY.const_mul ((x.1 i : ℤ) : ℝ)).mul_const (ω.2 i)).mul_const (√r)
  refine (hU.add hE).congr_deriv ?_
  simp only [interpEnergyDeriv_def, _root_.sum_apply, _root_.smul_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul, Finset.mul_sum]
  have h : ∑ i, ((x.1 i : ℤ) : ℝ) * (-1 / (2 * √(1 - s))) * ω.2 i * √r =
      -∑ i, (2 * √(1 - s))⁻¹ * (((x.1 i : ℤ) : ℝ) * ω.2 i * √r) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [h, ← sub_eq_add_neg]

/-- Definitional unfolding of `interpDisorderLaw`. -/
theorem interpDisorderLaw_def (N M : ℕ) : interpDisorderLaw N M =
    (((Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1).prod
      (Measure.pi fun _ : Fin M => gaussianReal 0 1)).prod
      (Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1)) := rfl

/-- Definitional unfolding of `interpBase`. -/
theorem interpBase_def (N M : ℕ) : interpBase N M =
    (Measure.count : Measure (Fin (N + 1) → ℤˣ)).prod
      (Measure.pi fun _ : Fin M => gaussianReal 0 1) := rfl

/-! ### Measurability -/

/-- The interpolated field is jointly measurable in the disorder and the state. -/
theorem measurable_interpField_uncurry (N M : ℕ) (q s : ℝ) (k : Fin M) :
    Measurable fun p : InterpDisorder N M × InterpState N M => interpField N M q s p.1 p.2 k := by
  simp only [interpField_def]
  fun_prop

/-- The `s`-derivative of the field is jointly measurable in the disorder and the state. -/
theorem measurable_interpFieldDeriv_uncurry (N M : ℕ) (q s : ℝ) (k : Fin M) :
    Measurable fun p : InterpDisorder N M × InterpState N M =>
      interpFieldDeriv N M q s p.1 p.2 k := by
  simp only [interpFieldDeriv_def]
  fun_prop

/-- The interpolating energy is jointly measurable in the disorder and the state. -/
theorem measurable_interpEnergy_uncurry (N M : ℕ) {V : (Fin M → ℝ) → ℝ} (hV : Measurable V)
    (q r s : ℝ) :
    Measurable fun p : InterpDisorder N M × InterpState N M =>
      interpEnergy N M V q r s p.1 p.2 := by
  simp only [interpEnergy_def]
  exact (hV.comp (measurable_pi_iff.2 fun k => measurable_interpField_uncurry N M q s k)).add
    (by fun_prop)

/-- The energy derivative is jointly measurable in the disorder and the state. -/
theorem measurable_interpEnergyDeriv_uncurry (N M : ℕ) {V' : Fin M → (Fin M → ℝ) → ℝ}
    (hV' : ∀ k, Measurable (V' k)) (q r s : ℝ) :
    Measurable fun p : InterpDisorder N M × InterpState N M =>
      interpEnergyDeriv N M V' q r s p.1 p.2 := by
  simp only [interpEnergyDeriv_def]
  refine (Finset.measurable_sum _ fun k _ => ((hV' k).comp
    (measurable_pi_iff.2 fun j => measurable_interpField_uncurry N M q s j)).mul
    (measurable_interpFieldDeriv_uncurry N M q s k)).sub ?_
  fun_prop

/-- The partial derivatives `V' k` of a function with Fréchet derivative `∑ V' k · dS_k` are
measurable: `V' k S = fderiv ℝ V S (Pi.single k 1)`. -/
theorem measurable_partial_of_hasFDerivAt {M : ℕ} {V : (Fin M → ℝ) → ℝ}
    {V' : Fin M → (Fin M → ℝ) → ℝ}
    (hV : ∀ S, HasFDerivAt V
      (∑ k, V' k S • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin M => ℝ) k) S)
    (k : Fin M) : Measurable (V' k) := by
  have h : V' k = fun S => fderiv ℝ V S (Pi.single k 1) := by
    funext S
    rw [(hV S).fderiv]
    simp [Pi.single_apply]
  rw [h]
  exact measurable_fderiv_apply_const ℝ V _

/-! ### Bounds -/

private lemma inv_two_mul_sqrt_le {δ v : ℝ} (hδ : 0 < δ) (h : δ ≤ v) :
    (2 * √v)⁻¹ ≤ (2 * √δ)⁻¹ :=
  inv_anti₀ (by positivity) (by gcongr)

/-- Bound on `S'_{k,s}` for `δ ≤ s ≤ 1 - δ`, by a linear function of the disorder and `ξ_k`. -/
theorem abs_interpFieldDeriv_le (N M : ℕ) (q : ℝ) {δ s : ℝ} (hδ : 0 < δ) (h1 : δ ≤ s)
    (h2 : δ ≤ 1 - s) (ω : InterpDisorder N M) (x : InterpState N M) (k : Fin M) :
    |interpFieldDeriv N M q s ω x k| ≤
      (2 * √δ)⁻¹ * (∑ i, |ω.1.1 k i| + √q * |ω.1.2 k| + √(1 - q) * |x.2 k|) := by
  have hc1 : (2 * √s)⁻¹ ≤ (2 * √δ)⁻¹ := inv_two_mul_sqrt_le hδ h1
  have hc2 : (2 * √(1 - s))⁻¹ ≤ (2 * √δ)⁻¹ := inv_two_mul_sqrt_le hδ h2
  have hsum : |∑ i, ω.1.1 k i * ((x.1 i : ℤ) : ℝ)| ≤ ∑ i, |ω.1.1 k i| :=
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => by
      rw [abs_mul, abs_units_cast_eq_one, mul_one])
  have hN : (Real.sqrt (N + 1 : ℕ))⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (Real.one_le_sqrt.2 (by exact_mod_cast Nat.succ_pos N))
  have hθ : |√q * ω.1.2 k + √(1 - q) * x.2 k| ≤ √q * |ω.1.2 k| + √(1 - q) * |x.2 k| := by
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    · rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  rw [interpFieldDeriv_def]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (2 * √s)⁻¹),
    abs_of_nonneg (by positivity : 0 ≤ (2 * √(1 - s))⁻¹),
    abs_of_nonneg (by positivity : 0 ≤ (Real.sqrt (N + 1 : ℕ))⁻¹)]
  have hcpos : 0 ≤ (2 * √δ)⁻¹ := by positivity
  have e1 : (2 * √s)⁻¹ * ((Real.sqrt (N + 1 : ℕ))⁻¹ * |∑ i, ω.1.1 k i * ((x.1 i : ℤ) : ℝ)|) ≤
      (2 * √δ)⁻¹ * (1 * ∑ i, |ω.1.1 k i|) :=
    mul_le_mul hc1 (mul_le_mul hN hsum (abs_nonneg _) zero_le_one) (by positivity) hcpos
  have e2 : (2 * √(1 - s))⁻¹ * |√q * ω.1.2 k + √(1 - q) * x.2 k| ≤
      (2 * √δ)⁻¹ * (√q * |ω.1.2 k| + √(1 - q) * |x.2 k|) :=
    mul_le_mul hc2 hθ (abs_nonneg _) hcpos
  calc _ ≤ (2 * √δ)⁻¹ * (1 * ∑ i, |ω.1.1 k i|) +
        (2 * √δ)⁻¹ * (√q * |ω.1.2 k| + √(1 - q) * |x.2 k|) := add_le_add e1 e2
    _ = _ := by ring

/-- The part of the envelope of the energy derivative that depends on the disorder only. -/
noncomputable def interpDerivDisorderBound (N M : ℕ) (D δ q r : ℝ) (ω : InterpDisorder N M) : ℝ :=
  D * (2 * √δ)⁻¹ * ∑ k, (∑ i, |ω.1.1 k i| + √q * |ω.1.2 k|) +
    (2 * √δ)⁻¹ * ∑ i, |ω.2 i| * √r

/-- The part of the envelope of the energy derivative that depends on the auxiliary Gaussian
state `ξ`. -/
noncomputable def interpDerivStateBound (N M : ℕ) (D δ q : ℝ) (x : InterpState N M) : ℝ :=
  D * (2 * √δ)⁻¹ * ∑ k, √(1 - q) * |x.2 k|

/-- **Envelope of the energy derivative** for `δ ≤ s ≤ 1 - δ`: it is at most
`interpDerivDisorderBound + interpDerivStateBound`, the first a function of the disorder alone and
the second of the auxiliary Gaussian state alone. -/
theorem abs_interpEnergyDeriv_le (N M : ℕ) {V' : Fin M → (Fin M → ℝ) → ℝ} {D : ℝ}
    (hD : ∀ k S, |V' k S| ≤ D) (q r : ℝ) {δ s : ℝ} (hδ : 0 < δ) (h1 : δ ≤ s)
    (h2 : δ ≤ 1 - s) (ω : InterpDisorder N M) (x : InterpState N M) :
    |interpEnergyDeriv N M V' q r s ω x| ≤
      interpDerivDisorderBound N M D δ q r ω + interpDerivStateBound N M D δ q x := by
  have hc2 : (2 * √(1 - s))⁻¹ ≤ (2 * √δ)⁻¹ := inv_two_mul_sqrt_le hδ h2
  have hcpos : 0 ≤ (2 * √δ)⁻¹ := by positivity
  have hA : |∑ k, V' k (interpField N M q s ω x) * interpFieldDeriv N M q s ω x k| ≤
      D * (2 * √δ)⁻¹ * ∑ k, (∑ i, |ω.1.1 k i| + √q * |ω.1.2 k|) +
        D * (2 * √δ)⁻¹ * ∑ k, √(1 - q) * |x.2 k| := by
    calc _ ≤ ∑ k, |V' k (interpField N M q s ω x) * interpFieldDeriv N M q s ω x k| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k, D * ((2 * √δ)⁻¹ *
            (∑ i, |ω.1.1 k i| + √q * |ω.1.2 k| + √(1 - q) * |x.2 k|)) :=
          Finset.sum_le_sum fun k _ => by
            rw [abs_mul]
            exact mul_le_mul (hD k _) (abs_interpFieldDeriv_le N M q hδ h1 h2 ω x k)
              (abs_nonneg _) ((abs_nonneg _).trans (hD k 0))
      _ = _ := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun k _ => by ring
  have hB : |(2 * √(1 - s))⁻¹ * ∑ i, ((x.1 i : ℤ) : ℝ) * ω.2 i * √r| ≤
      (2 * √δ)⁻¹ * ∑ i, |ω.2 i| * √r := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (2 * √(1 - s))⁻¹)]
    refine mul_le_mul hc2 ?_ (abs_nonneg _) hcpos
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [abs_mul, abs_mul, abs_units_cast_eq_one, one_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  rw [interpEnergyDeriv_def]
  refine (abs_sub _ _).trans ?_
  rw [interpDerivDisorderBound, interpDerivStateBound]
  linarith

/-- The interpolating energy is bounded by `B + ∑_i |z'_i| √r` for `s ≥ 0`. -/
theorem abs_interpEnergy_le (N M : ℕ) {V : (Fin M → ℝ) → ℝ} {B : ℝ} (hB : ∀ S, |V S| ≤ B)
    (q r : ℝ) {s : ℝ} (hs0 : 0 ≤ s) (ω : InterpDisorder N M)
    (x : InterpState N M) :
    |interpEnergy N M V q r s ω x| ≤ B + ∑ i, |ω.2 i| * √r := by
  have hsq1 : √(1 - s) ≤ 1 := Real.sqrt_le_one.2 (by linarith)
  rw [interpEnergy_def]
  refine (abs_add_le _ _).trans (add_le_add (hB _) ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [abs_mul, abs_mul, abs_mul, abs_units_cast_eq_one, one_mul,
    abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg (Real.sqrt_nonneg _)]
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (abs_nonneg _) hsq1) (Real.sqrt_nonneg _)

/-! ### Integrability of the envelopes -/

/-- `|g_{k i}|` is integrable under the disorder law. -/
theorem integrable_abs_interpDisorder_g (N M : ℕ) (k : Fin M) (i : Fin (N + 1)) :
    Integrable (fun ω : InterpDisorder N M => |ω.1.1 k i|) (interpDisorderLaw N M) := by
  have h1 : Integrable (fun v : Fin (N + 1) → ℝ => |v i|)
      (Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1) :=
    integrable_comp_eval (μ := fun _ : Fin (N + 1) => gaussianReal 0 1) (i := i)
      (f := fun y : ℝ => |y|) IsGaussian.integrable_id.abs
  have h2 : Integrable (fun g : Fin M → Fin (N + 1) → ℝ => |g k i|)
      (Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1) :=
    integrable_comp_eval (μ := fun _ : Fin M => Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1)
      (i := k) (f := fun v : Fin (N + 1) → ℝ => |v i|) h1
  exact (h2.comp_fst _).comp_fst _

/-- `|z_k|` is integrable under the disorder law. -/
theorem integrable_abs_interpDisorder_z (N M : ℕ) (k : Fin M) :
    Integrable (fun ω : InterpDisorder N M => |ω.1.2 k|) (interpDisorderLaw N M) := by
  have h1 : Integrable (fun v : Fin M → ℝ => |v k|)
      (Measure.pi fun _ : Fin M => gaussianReal 0 1) :=
    integrable_comp_eval (μ := fun _ : Fin M => gaussianReal 0 1) (i := k)
      (f := fun y : ℝ => |y|) IsGaussian.integrable_id.abs
  exact (h1.comp_snd _).comp_fst _

/-- `|z'_i|` is integrable under the disorder law. -/
theorem integrable_abs_interpDisorder_z' (N M : ℕ) (i : Fin (N + 1)) :
    Integrable (fun ω : InterpDisorder N M => |ω.2 i|) (interpDisorderLaw N M) := by
  have h1 : Integrable (fun v : Fin (N + 1) → ℝ => |v i|)
      (Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1) :=
    integrable_comp_eval (μ := fun _ : Fin (N + 1) => gaussianReal 0 1) (i := i)
      (f := fun y : ℝ => |y|) IsGaussian.integrable_id.abs
  exact h1.comp_snd _

/-- The disorder part of the envelope is integrable. -/
theorem integrable_interpDerivDisorderBound (N M : ℕ) (D δ q r : ℝ) :
    Integrable (interpDerivDisorderBound N M D δ q r) (interpDisorderLaw N M) := by
  change Integrable (fun ω : InterpDisorder N M => D * (2 * √δ)⁻¹ *
    ∑ k, (∑ i, |ω.1.1 k i| + √q * |ω.1.2 k|) + (2 * √δ)⁻¹ * ∑ i, |ω.2 i| * √r) _
  refine ((integrable_finsetSum _ fun k _ => ?_).const_mul _).add
    ((integrable_finsetSum _ fun i _ =>
      (integrable_abs_interpDisorder_z' N M i).mul_const _).const_mul _)
  exact (integrable_finsetSum _ fun i _ => integrable_abs_interpDisorder_g N M k i).add
    ((integrable_abs_interpDisorder_z N M k).const_mul _)

/-- `|ξ_k|` is integrable under any finite spin law times the Gaussian law of `ξ`. -/
theorem integrable_abs_interpState_xi (N M : ℕ) (k : Fin M) {μ : Measure (Fin (N + 1) → ℤˣ)}
    [IsFiniteMeasure μ] :
    Integrable (fun x : InterpState N M => |x.2 k|)
      (μ.prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)) := by
  have h1 : Integrable (fun v : Fin M → ℝ => |v k|)
      (Measure.pi fun _ : Fin M => gaussianReal 0 1) :=
    integrable_comp_eval (μ := fun _ : Fin M => gaussianReal 0 1) (i := k)
      (f := fun y : ℝ => |y|) IsGaussian.integrable_id.abs
  exact h1.comp_snd _

/-- The state part of the envelope is integrable under the base law. -/
theorem integrable_interpDerivStateBound (N M : ℕ) (D δ q : ℝ) :
    Integrable (interpDerivStateBound N M D δ q) (interpBase N M) := by
  change Integrable (fun x : InterpState N M => D * (2 * √δ)⁻¹ * ∑ k, √(1 - q) * |x.2 k|) _
  rw [interpBase_def]
  exact (integrable_finsetSum _ fun k _ =>
    (integrable_abs_interpState_xi N M k).const_mul _).const_mul _

/-! ### Gibbs-measure estimates -/

/-- The disorder law is a probability measure. -/
instance (N M : ℕ) : IsProbabilityMeasure (interpDisorderLaw N M) := by
  rw [interpDisorderLaw_def]; infer_instance

/-- The base law of the state is finite. -/
instance (N M : ℕ) : IsFiniteMeasure (interpBase N M) := by
  rw [interpBase_def]; infer_instance

/-- The base law of the state is nonzero. -/
instance (N M : ℕ) : NeZero (interpBase N M) := by
  rw [interpBase_def]; infer_instance

/-- At fixed disorder the interpolating energy is measurable in the state. -/
theorem measurable_interpEnergy_slice (N M : ℕ) {V : (Fin M → ℝ) → ℝ} (hV : Measurable V)
    (q r s : ℝ) (ω : InterpDisorder N M) :
    Measurable fun x : InterpState N M => interpEnergy N M V q r s ω x := by
  simp only [interpEnergy_def]
  have : Measurable fun x : InterpState N M => fun k : Fin M => √s *
      ((Real.sqrt (N + 1 : ℕ))⁻¹ * ∑ i, ω.1.1 k i * ((x.1 i : ℤ) : ℝ)) +
        √(1 - s) * (√q * ω.1.2 k + √(1 - q) * x.2 k) := by
    refine measurable_pi_iff.2 fun k => ?_
    fun_prop
  exact (hV.comp this).add (by fun_prop)

/-- At fixed disorder the energy derivative is measurable in the state. -/
theorem measurable_interpEnergyDeriv_slice (N M : ℕ) {V' : Fin M → (Fin M → ℝ) → ℝ}
    (hV' : ∀ k, Measurable (V' k)) (q r s : ℝ) (ω : InterpDisorder N M) :
    Measurable fun x : InterpState N M => interpEnergyDeriv N M V' q r s ω x := by
  simp only [interpEnergyDeriv_def, interpFieldDeriv_def]
  have : Measurable fun x : InterpState N M => fun k : Fin M => √s *
      ((Real.sqrt (N + 1 : ℕ))⁻¹ * ∑ i, ω.1.1 k i * ((x.1 i : ℤ) : ℝ)) +
        √(1 - s) * (√q * ω.1.2 k + √(1 - q) * x.2 k) := by
    refine measurable_pi_iff.2 fun k => ?_
    fun_prop
  refine (Finset.measurable_sum _ fun k _ => ((hV' k).comp this).mul ?_).sub ?_
  · fun_prop
  · fun_prop

/-- The interpolating energy is bounded above by `B + ∑_i |√(1-s) z'_i √r|`, for every `s`. -/
theorem interpEnergy_le (N M : ℕ) {V : (Fin M → ℝ) → ℝ} {B : ℝ} (hB : ∀ S, |V S| ≤ B)
    (q r s : ℝ) (ω : InterpDisorder N M) (x : InterpState N M) :
    interpEnergy N M V q r s ω x ≤ B + ∑ i, |√(1 - s) * ω.2 i * √r| := by
  rw [interpEnergy_def]
  refine add_le_add ((le_abs_self _).trans (hB _)) (Finset.sum_le_sum fun j _ =>
    (le_abs_self _).trans (le_of_eq ?_))
  simp only [abs_mul, abs_units_cast_eq_one, one_mul]

/-- The Gibbs law `ν_s` of the interpolating energy is a probability measure. -/
theorem isProbabilityMeasure_tilted_interpEnergy (N M : ℕ) {V : (Fin M → ℝ) → ℝ}
    (hV : Measurable V) {B : ℝ} (hB : ∀ S, |V S| ≤ B) (q r s : ℝ) (ω : InterpDisorder N M) :
    IsProbabilityMeasure ((interpBase N M).tilted (interpEnergy N M V q r s ω)) :=
  isProbabilityMeasure_tilted_of_ae_le (measurable_interpEnergy_slice N M hV q r s ω).aemeasurable
    (ae_of_all _ fun x => interpEnergy_le N M hB q r s ω x)

/-- The Gibbs average of `|ξ_k|` is at most `exp (2 B)` times its Gaussian average, uniformly in
the disorder: the field energy is bounded by `B`, the spin part of the energy does not depend on
`ξ`, and so the tilt by the field energy changes the `ξ`-marginal by a factor at most `e^{2B}`. -/
theorem integral_abs_interpState_xi_tilted_le (N M : ℕ) {V : (Fin M → ℝ) → ℝ}
    (hV : Measurable V) {B : ℝ} (hB : ∀ S, |V S| ≤ B) (q r s : ℝ) (ω : InterpDisorder N M)
    (k : Fin M) :
    ∫ x, |x.2 k| ∂(interpBase N M).tilted (interpEnergy N M V q r s ω) ≤
      Real.exp (2 * B) * ∫ y : ℝ, |y| ∂gaussianReal 0 1 := by
  let h₀ : (Fin (N + 1) → ℤˣ) → ℝ := fun σ => ∑ i, ((σ i : ℤ) : ℝ) * √(1 - s) * ω.2 i * √r
  let γπ : Measure (Fin M → ℝ) := Measure.pi fun _ : Fin M => gaussianReal 0 1
  have hh₀ : Integrable (fun σ => Real.exp (h₀ σ))
      (Measure.count : Measure (Fin (N + 1) → ℤˣ)) := Integrable.of_finite
  have : IsProbabilityMeasure ((Measure.count : Measure (Fin (N + 1) → ℤˣ)).tilted h₀) :=
    isProbabilityMeasure_tilted hh₀
  have hint : Integrable (fun x : InterpState N M => Real.exp (h₀ x.1)) (interpBase N M) := by
    rw [interpBase_def]
    exact hh₀.comp_fst _
  have hν : (interpBase N M).tilted (fun x => h₀ x.1) =
      ((Measure.count : Measure (Fin (N + 1) → ℤˣ)).tilted h₀).prod γπ := by
    rw [interpBase_def]
    exact tilted_prod_comp_fst _ _ _
  have : IsProbabilityMeasure ((interpBase N M).tilted (fun x => h₀ x.1)) := by
    rw [hν]; infer_instance
  have heq : (interpBase N M).tilted (interpEnergy N M V q r s ω) =
      ((interpBase N M).tilted (fun x => h₀ x.1)).tilted
        (fun x => V (interpField N M q s ω x)) := by
    rw [tilted_tilted hint]
    congr 1
    funext x
    simp only [Pi.add_apply, interpEnergy_def, h₀]
    ring
  have hVm : Measurable fun x : InterpState N M => V (interpField N M q s ω x) :=
    hV.comp (measurable_pi_iff.2 fun j =>
      (measurable_interpField_uncurry N M q s j).comp (measurable_const.prodMk measurable_id))
  have hY : Integrable (fun x : InterpState N M => |x.2 k|)
      ((interpBase N M).tilted (fun x => h₀ x.1)) := by
    rw [hν]
    exact integrable_abs_interpState_xi N M k
  have h := abs_integral_tilted_le_exp_mul_integral_abs
    (μ := (interpBase N M).tilted (fun x => h₀ x.1)) hVm.aemeasurable
    (ae_of_all _ fun x => hB _) hY
  rw [probReal_univ, div_one] at h
  rw [heq]
  refine (le_abs_self _).trans (h.trans ?_)
  refine mul_le_mul_of_nonneg_left (le_of_eq ?_) (Real.exp_pos _).le
  simp only [abs_abs]
  rw [hν, integral_prod_fun_snd_of_isProbabilityMeasure _ _ (fun v : Fin M → ℝ => |v k|)]
  exact (measurePreserving_eval (fun _ : Fin M => gaussianReal 0 1)
    k).integral_comp_of_aestronglyMeasurable continuous_abs.aestronglyMeasurable

/-- The Gibbs average of the state part of the envelope of the energy derivative, bounded using
`integral_abs_interpState_xi_tilted_le`: `D (2 √δ)⁻¹ ∑_k √(1-q) e^{2B} E|ξ|`. -/
noncomputable def interpDerivTiltedStateBound (M : ℕ) (D B δ q : ℝ) : ℝ :=
  ∑ _k : Fin M, D * (2 * √δ)⁻¹ * (√(1 - q) * (Real.exp (2 * B) * ∫ y : ℝ, |y| ∂gaussianReal 0 1))

/-- **The Gibbs average of the energy derivative is bounded uniformly in `s ∈ [δ, 1 - δ]`** by an
integrable function of the disorder. -/
theorem abs_integral_interpEnergyDeriv_tilted_le (N M : ℕ) {V : (Fin M → ℝ) → ℝ}
    {V' : Fin M → (Fin M → ℝ) → ℝ} (hV : Measurable V) (hV' : ∀ k, Measurable (V' k)) {B D : ℝ}
    (hB : ∀ S, |V S| ≤ B) (hD : ∀ k S, |V' k S| ≤ D) (q r : ℝ) {δ s : ℝ} (hδ : 0 < δ)
    (h1 : δ ≤ s) (h2 : δ ≤ 1 - s) (ω : InterpDisorder N M) :
    |∫ x, interpEnergyDeriv N M V' q r s ω x ∂(interpBase N M).tilted
        (interpEnergy N M V q r s ω)| ≤
      interpDerivDisorderBound N M D δ q r ω + interpDerivTiltedStateBound M D B δ q := by
  have hs0 : 0 ≤ s := (hδ.trans_le h1).le
  have hcpos : 0 ≤ (2 * √δ)⁻¹ := by positivity
  have hEm := measurable_interpEnergy_slice N M hV q r s ω
  have hE'm := measurable_interpEnergyDeriv_slice N M hV' q r s ω
  have hEle : ∀ x, interpEnergy N M V q r s ω x ≤ B + ∑ i, |ω.2 i| * √r := fun x =>
    (le_abs_self _).trans (abs_interpEnergy_le N M hB q r hs0 ω x)
  have hP : IsProbabilityMeasure ((interpBase N M).tilted (interpEnergy N M V q r s ω)) :=
    isProbabilityMeasure_tilted_of_ae_le hEm.aemeasurable (ae_of_all _ hEle)
  have hbξ : Integrable (interpDerivStateBound N M D δ q) (interpBase N M) :=
    integrable_interpDerivStateBound N M D δ q
  have hbξm : Measurable (interpDerivStateBound N M D δ q) := by
    change Measurable fun x : InterpState N M => D * (2 * √δ)⁻¹ * ∑ k, √(1 - q) * |x.2 k|
    fun_prop
  have hint : Integrable (fun x => interpEnergyDeriv N M V' q r s ω x)
      ((interpBase N M).tilted (interpEnergy N M V q r s ω)) :=
    integrable_tilted_of_abs_le_envelope hEm.aemeasurable hE'm.aestronglyMeasurable
      ((integrable_const (interpDerivDisorderBound N M D δ q r ω)).add hbξ) (ae_of_all _ hEle)
      (ae_of_all _ fun x => abs_interpEnergyDeriv_le N M hD q r hδ h1 h2 ω x)
  have hbξP : Integrable (interpDerivStateBound N M D δ q)
      ((interpBase N M).tilted (interpEnergy N M V q r s ω)) :=
    integrable_tilted_of_abs_le_envelope hEm.aemeasurable hbξm.aestronglyMeasurable hbξ.abs
      (ae_of_all _ hEle) (ae_of_all _ fun x => le_rfl)
  have hxiP (k : Fin M) : Integrable (fun x : InterpState N M => |x.2 k|)
      ((interpBase N M).tilted (interpEnergy N M V q r s ω)) :=
    integrable_tilted_of_abs_le_envelope hEm.aemeasurable (by fun_prop)
      (by rw [interpBase_def]; exact (integrable_abs_interpState_xi N M k).abs) (ae_of_all _ hEle)
      (ae_of_all _ fun x => by simp)
  have hsplit (x : InterpState N M) : interpDerivStateBound N M D δ q x =
      ∑ k, D * (2 * √δ)⁻¹ * (√(1 - q) * |x.2 k|) := by
    simp only [interpDerivStateBound, Finset.mul_sum]
  have hξ : ∫ x, interpDerivStateBound N M D δ q x
      ∂(interpBase N M).tilted (interpEnergy N M V q r s ω) ≤
      interpDerivTiltedStateBound M D B δ q := by
    simp_rw [hsplit]
    rw [integral_finsetSum _ fun k _ => (((hxiP k).const_mul _).const_mul _)]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [integral_const_mul, integral_const_mul]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (integral_abs_interpState_xi_tilted_le N M hV hB q r s ω k) (Real.sqrt_nonneg _))
      (mul_nonneg ((abs_nonneg _).trans (hD k 0)) hcpos)
  calc _ ≤ ∫ x, |interpEnergyDeriv N M V' q r s ω x|
        ∂(interpBase N M).tilted (interpEnergy N M V q r s ω) := abs_integral_le_integral_abs
    _ ≤ ∫ x, (interpDerivDisorderBound N M D δ q r ω + interpDerivStateBound N M D δ q x)
        ∂(interpBase N M).tilted (interpEnergy N M V q r s ω) :=
        integral_mono hint.abs ((integrable_const _).add hbξP)
          fun x => abs_interpEnergyDeriv_le N M hD q r hδ h1 h2 ω x
    _ = interpDerivDisorderBound N M D δ q r ω + ∫ x, interpDerivStateBound N M D δ q x
        ∂(interpBase N M).tilted (interpEnergy N M V q r s ω) := by
        rw [integral_add (integrable_const _) hbξP, integral_const, probReal_univ, one_smul]
    _ ≤ _ := add_le_add le_rfl hξ

/-- **Derivative of the log partition function in `s`, at fixed disorder.** For `0 < s < 1` the
function `s' ↦ log ∫ exp (interpEnergy s' ω x) dx` has the Gibbs average of `interpEnergyDeriv`
as derivative. -/
theorem hasDerivAt_log_integral_exp_interpEnergy (N M : ℕ) {V : (Fin M → ℝ) → ℝ}
    {V' : Fin M → (Fin M → ℝ) → ℝ}
    (hV : ∀ S, HasFDerivAt V
      (∑ k, V' k S • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin M => ℝ) k) S)
    {B D : ℝ} (hB : ∀ S, |V S| ≤ B) (hD : ∀ k S, |V' k S| ≤ D) (q r : ℝ) {s : ℝ}
    (hs : s ∈ Set.Ioo (0 : ℝ) 1) (ω : InterpDisorder N M) :
    HasDerivAt (fun s' => Real.log (∫ x, Real.exp (interpEnergy N M V q r s' ω x)
        ∂interpBase N M))
      (∫ x, interpEnergyDeriv N M V' q r s ω x
        ∂(interpBase N M).tilted (interpEnergy N M V q r s ω)) s := by
  have hVm : Measurable V := (continuous_iff_continuousAt.2 fun S => (hV S).continuousAt).measurable
  have hV'm := measurable_partial_of_hasFDerivAt hV
  obtain ⟨δ, hδ, hδb⟩ := exists_Ioo_nhds_bound hs
  have hbξ : Integrable (interpDerivStateBound N M D δ q) (interpBase N M) :=
    integrable_interpDerivStateBound N M D δ q
  have hEm (s' : ℝ) := measurable_interpEnergy_slice N M hVm q r s' ω
  have hE'm (s' : ℝ) := measurable_interpEnergyDeriv_slice N M hV'm q r s' ω
  refine hasDerivAt_log_integral_exp_of_dominated (μ := interpBase N M)
    (E := fun s' x => interpEnergy N M V q r s' ω x)
    (E' := fun s' x => interpEnergyDeriv N M V' q r s' ω x)
    (s := Set.Ioo (s - δ) (s + δ)) (Ioo_mem_nhds (by linarith) (by linarith))
    (Eventually.of_forall fun s' => (Real.measurable_exp.comp (hEm s')).aestronglyMeasurable)
    (integrable_exp_of_ae_le (hEm s).aemeasurable
      (ae_of_all _ fun x => (le_abs_self _).trans (abs_interpEnergy_le N M hB q r hs.1.le ω x)))
    (((hE'm s).mul (Real.measurable_exp.comp (hEm s))).aestronglyMeasurable)
    (b := fun x => (interpDerivDisorderBound N M D δ q r ω + interpDerivStateBound N M D δ q x) *
      Real.exp (B + ∑ i, |ω.2 i| * √r))
    (((integrable_const _).add hbξ).mul_const _) ?_ ?_
  · refine ae_of_all _ fun x s' hs' => ?_
    obtain ⟨h1, h2⟩ := hδb s' hs'
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul (abs_interpEnergyDeriv_le N M hD q r hδ h1 h2 ω x)
      (Real.exp_le_exp.2 ((le_abs_self _).trans
        (abs_interpEnergy_le N M hB q r (hδ.trans_le h1).le ω x))) (Real.exp_pos _).le
      ((abs_nonneg _).trans (abs_interpEnergyDeriv_le N M hD q r hδ h1 h2 ω x))
  · refine ae_of_all _ fun x s' hs' => ?_
    obtain ⟨h1, h2⟩ := hδb s' hs'
    exact hasDerivAt_interpEnergy N M hV q r ⟨hδ.trans_le h1, by linarith⟩ ω x

/-- Bound on the log partition function, uniformly for `s ≥ 0`. -/
theorem abs_log_integral_exp_interpEnergy_le (N M : ℕ) {V : (Fin M → ℝ) → ℝ}
    (hV : Measurable V) {B : ℝ} (hB : ∀ S, |V S| ≤ B) (q r : ℝ) {s : ℝ} (hs0 : 0 ≤ s)
    (ω : InterpDisorder N M) :
    |Real.log (∫ x, Real.exp (interpEnergy N M V q r s ω x) ∂interpBase N M)| ≤
      |Real.log ((interpBase N M).real Set.univ)| + (B + ∑ i, |ω.2 i| * √r) := by
  have h := abs_log_partition_le (K := Fin 0) (μ := interpBase N M)
    (D := fun x => interpEnergy N M V q r s ω x) (X := fun k => k.elim0)
    (Eb := B + ∑ i, |ω.2 i| * √r) (B := 0) (measurable_interpEnergy_slice N M hV q r s ω)
    (fun k => k.elim0) (fun x => abs_interpEnergy_le N M hB q r hs0 ω x) (fun k => k.elim0)
    (fun k => k.elim0)
  simpa using h

/-- **Derivative of the interpolating pressure in `s`** (differentiation under the integral sign
for the book's formula after (5.105)): for `0 < s < 1`, the derivative of
`s' ↦ p_{N,M,s'} = (N+1)⁻¹ E log ∫ exp(-H_{N,M,s'})` is
`(N+1)⁻¹ E ⟨∑_k V'_k(S_{·,s}) S'_{k,s} - (2 √(1-s))⁻¹ ∑_i σ_i z'_i √r⟩`, the Gibbs average
of `interpEnergyDeriv` against `ν_s`. The field energy `V` needs only a Fréchet derivative with
partial derivatives `V' k` bounded by `D`, and `|V| ≤ B`; neither second derivatives nor `r ≥ 0`
are used. -/
theorem hasDerivAt_interpPressure_eq (N M : ℕ) {V : (Fin M → ℝ) → ℝ}
    {V' : Fin M → (Fin M → ℝ) → ℝ}
    (hV : ∀ S, HasFDerivAt V
      (∑ k, V' k S • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin M => ℝ) k) S)
    {B D : ℝ} (hB : ∀ S, |V S| ≤ B) (hD : ∀ k S, |V' k S| ≤ D) (q r : ℝ) {s : ℝ}
    (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (interpPressure N M V q r)
      (1 / ((N : ℝ) + 1) * ∫ ω, ∫ x, interpEnergyDeriv N M V' q r s ω x
        ∂(interpBase N M).tilted (interpEnergy N M V q r s ω) ∂interpDisorderLaw N M) s := by
  have hVm : Measurable V := (continuous_iff_continuousAt.2 fun S => (hV S).continuousAt).measurable
  have hV'm := measurable_partial_of_hasFDerivAt hV
  obtain ⟨δ, hδ, hδb⟩ := exists_Ioo_nhds_bound hs
  have hZm (s' : ℝ) : Measurable fun ω : InterpDisorder N M =>
      ∫ x, Real.exp (interpEnergy N M V q r s' ω x) ∂interpBase N M :=
    (Real.measurable_exp.comp (measurable_interpEnergy_uncurry N M hVm q r s')
      ).stronglyMeasurable.integral_prod_right'.measurable
  have hlogm (s' : ℝ) : Measurable fun ω : InterpDisorder N M =>
      Real.log (∫ x, Real.exp (interpEnergy N M V q r s' ω x) ∂interpBase N M) :=
    Real.measurable_log.comp (hZm s')
  have hlogi : Integrable (fun ω : InterpDisorder N M =>
      Real.log (∫ x, Real.exp (interpEnergy N M V q r s ω x) ∂interpBase N M))
      (interpDisorderLaw N M) := by
    have hbd : Integrable (fun ω : InterpDisorder N M =>
        |Real.log ((interpBase N M).real Set.univ)| + (B + ∑ i, |ω.2 i| * √r))
        (interpDisorderLaw N M) :=
      (integrable_const _).add ((integrable_const B).add
        (integrable_finsetSum _ fun i _ => (integrable_abs_interpDisorder_z' N M i).mul_const _))
    refine hbd.mono' (hlogm s).aestronglyMeasurable (ae_of_all _ fun ω => ?_)
    rw [Real.norm_eq_abs]
    exact abs_log_integral_exp_interpEnergy_le N M hVm hB q r hs.1.le ω
  have hF'm : Measurable fun ω : InterpDisorder N M => ∫ x, interpEnergyDeriv N M V' q r s ω x
      ∂(interpBase N M).tilted (interpEnergy N M V q r s ω) :=
    measurable_integral_tilted_dep (e := fun ω x => interpEnergy N M V q r s ω x)
      (Y := fun ω x => interpEnergyDeriv N M V' q r s ω x)
      (measurable_interpEnergy_uncurry N M hVm q r s)
      (measurable_interpEnergyDeriv_uncurry N M hV'm q r s)
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := interpDisorderLaw N M) (x₀ := s) (s := Set.Ioo (s - δ) (s + δ))
    (F := fun s' ω => Real.log (∫ x, Real.exp (interpEnergy N M V q r s' ω x) ∂interpBase N M))
    (F' := fun s' ω => ∫ x, interpEnergyDeriv N M V' q r s' ω x
      ∂(interpBase N M).tilted (interpEnergy N M V q r s' ω))
    (bound := fun ω => interpDerivDisorderBound N M D δ q r ω +
      interpDerivTiltedStateBound M D B δ q)
    (Ioo_mem_nhds (by linarith) (by linarith))
    (Eventually.of_forall fun s' => (hlogm s').aestronglyMeasurable) hlogi
    hF'm.aestronglyMeasurable
    (ae_of_all _ fun ω s' hs' => by
      obtain ⟨h1, h2⟩ := hδb s' hs'
      rw [Real.norm_eq_abs]
      exact abs_integral_interpEnergyDeriv_tilted_le N M hVm hV'm hB hD q r hδ h1 h2 ω)
    ((integrable_interpDerivDisorderBound N M D δ q r).add (integrable_const _))
    (ae_of_all _ fun ω s' hs' => by
      obtain ⟨h1, h2⟩ := hδb s' hs'
      exact hasDerivAt_log_integral_exp_interpEnergy N M hV hB hD q r
        ⟨hδ.trans_le h1, by linarith⟩ ω)
  exact key.2.const_mul _

end SpinGlasses
