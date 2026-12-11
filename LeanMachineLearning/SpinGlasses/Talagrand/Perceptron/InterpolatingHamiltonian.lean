/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.SqrtSub
public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.PiLogIntegralExpSum
public import LeanMachineLearning.SpinGlasses.Talagrand.FieldInterpolation.InterpolatingExternalFieldStein
public import LeanMachineLearning.SpinGlasses.Talagrand.FieldInterpolation.InterpolatingPressureContinuity
public import LeanMachineLearning.SpinGlasses.Talagrand.FieldInterpolation.InterpolatingPressureOfField
public import LeanMachineLearning.SpinGlasses.Talagrand.FieldInterpolation.InterpolatingPressureZero
public import LeanMachineLearning.SpinGlasses.Talagrand.Perceptron.InterpolatingOverlap
public import LeanMachineLearning.SpinGlasses.Gibbs.GibbsMeasure
public import LeanMachineLearning.SpinGlasses.Talagrand.DecoupledSystems.SKDecoupled
public import LeanMachineLearning.ForMathlib.Probability.Gibbs.IBPLinear

/-!
# The `s`-interpolating free energy and derivative identity (Talagrand Section 2.4)

Talagrand, *Spin Glasses: A Challenge for Mathematicians*, Vol. I, Section 2.4, Eqs. (2.76),
(2.81)--(2.83) and endpoint evaluations at `s = 0` and `s = 1`.

For `N + 1` spins and `M` constraints, the `s`-interpolating Hamiltonian (`s ∈ [0, 1]`) is
$$-H_{M, N+1, s}(\sigma, \xi) =
  \sum_{k < M} u\!\left(\sqrt{s}\,S_k(\sigma) +
    \sqrt{1 - s}\,(\sqrt{q}\,z_k + \sqrt{1 - q}\,\xi_k)\right) +
  \sum_{i < N + 1} \sigma_i \sqrt{1 - s}\,z'_i \sqrt{r},$$
with normalized expected log-partition function (pressure)
$$p_{N+1, M, s}(u) = \frac{1}{N + 1}\,\mathbb{E}\log\int_{\mathbb{R}^M}\sum_\sigma
  \exp(-H_{M, N+1, s}(\sigma, \xi))\,\mathrm{d}\gamma(\xi).$$

The pressure, its continuity, its derivative (2.81), the Gaussian integrations by parts (2.82), the
regrouped derivative (2.83) and the endpoint `s = 0` are corollaries of the model-neutral
interpolating system of `FieldInterpolation/` (for `s = 0`, of
`FieldInterpolation/InterpolatingPressureZero.lean`) for the field energy `V(S) = ∑_k u(S_k)`
(Talagrand Section 5.5, which treats a general field energy `V`).
The two-sided bound `|u| ≤ B` gives `|V| ≤ M B`, and `V' k S = u'(S_k)`.

## Main declarations

* `SpinGlasses.continuousOn_interpolating_pressure`: continuity of `s ↦ p_{N+1, M, s}(u)` on
  `[0, 1]`.
* `SpinGlasses.interpolating_pressure_one_eq`: at `s = 1`, `p_{N+1, M, 1}(u)` equals the Section 2.1
  perceptron pressure `p_{N+1, M}(u)`.
* `SpinGlasses.interpolating_pressure_zero_eq`: at `s = 0` (when `r ≥ 0`), `p_{N+1, M, 0}(u)` equals
  `log 2 + 𝔼 log cosh(z √r) + (M / (N + 1)) 𝔼 log 𝔼_ξ exp u(√q z + √(1 - q) ξ)`.
* `SpinGlasses.hasDerivAt_interpolating_pressure_regrouped`: Eq. (2.83), on `s ∈ (0, 1)`,
  $$\frac{\mathrm{d}}{\mathrm{d}s} p_{N+1, M, s}(u) = -\frac{r}{2}(1 - q) -
    \frac{1}{2}\,\nu_s\!\left((R_{1,2} - q)\left(\frac{1}{N + 1}
      \sum_{k < M} u'(S_{k, s}^1) u'(S_{k, s}^2) - r\right)\right).$$
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators NNReal ENNReal Topology

namespace SpinGlasses

section PressureAndEndpoints

/-- Marginalization of the auxiliary Gaussian vector `ξ : Fin M → ℝ` inside the partition function:
`∫ ξ, ∑ σ, exp (E_s ω (σ, ξ)) dγ_M = ∑ σ, exp (E_eff ω σ)`. -/
lemma integral_sum_exp_interpolating_eq
    {L M : ℕ} {u : ℝ → ℝ} (hu : Measurable u) {B : ℝ} (hB : ∀ x, u x ≤ B)
    (s q r : ℝ) (ω : ((Fin M → Fin L → ℝ) × (Fin M → ℝ)) × (Fin L → ℝ)) :
    let γ_M := Measure.pi fun _ : Fin M => gaussianReal 0 1
    let μ_s := (Measure.count : Measure (Fin L → ℤˣ)).prod γ_M
    let E_s (x : (Fin L → ℤˣ) × (Fin M → ℝ)) : ℝ :=
      (∑ k : Fin M, u (Real.sqrt s *
          ((Real.sqrt (L : ℕ))⁻¹ * ∑ i, ω.1.1 k i * ((x.1 i : ℤ) : ℝ)) +
        Real.sqrt (1 - s) * (Real.sqrt q * ω.1.2 k + Real.sqrt (1 - q) * x.2 k))) +
      ∑ i : Fin L, ((x.1 i : ℤ) : ℝ) * Real.sqrt (1 - s) * ω.2 i * Real.sqrt r
    ∫ x, Real.exp (E_s x) ∂μ_s =
      ∑ τ : Fin L → ℤˣ, Real.exp
        ((∑ i : Fin L, ((τ i : ℤ) : ℝ) * Real.sqrt (1 - s) * ω.2 i * Real.sqrt r) +
          ∑ k : Fin M, Real.log (∫ ξ, Real.exp (u (Real.sqrt s *
              ((Real.sqrt (L : ℕ))⁻¹ * ∑ i, ω.1.1 k i * ((τ i : ℤ) : ℝ)) +
            Real.sqrt (1 - s) * (Real.sqrt q * ω.1.2 k + Real.sqrt (1 - q) * ξ)))
            ∂gaussianReal 0 1)) := by
  intro γ_M μ_s E_s
  have hEm : Measurable E_s := by
    refine (Finset.measurable_sum _ fun k _ => hu.comp (by fun_prop)).add ?_
    fun_prop
  have hEb (x : (Fin L → ℤˣ) × (Fin M → ℝ)) :
      E_s x ≤ M * B + ∑ i : Fin L, |Real.sqrt (1 - s) * ω.2 i * Real.sqrt r| := by
    dsimp only [E_s]
    refine add_le_add ((Finset.sum_le_sum fun _ _ => hB _).trans_eq (by simp))
      (Finset.sum_le_sum fun i _ => (le_abs_self _).trans ?_)
    rw [abs_mul, abs_mul, abs_mul, abs_units_cast_eq_one, one_mul, abs_mul, abs_mul]
  have hi : Integrable (fun x => Real.exp (E_s x)) μ_s :=
    integrable_exp_of_ae_le hEm.aemeasurable (ae_of_all _ hEb)
  dsimp only [μ_s]
  rw [integral_prod _ hi, integral_fintype Integrable.of_finite]
  simp only [Measure.real, Measure.count_singleton, ENNReal.toReal_one, one_smul]
  refine Finset.sum_congr rfl fun τ _ => ?_
  have hsplit (ξ : Fin M → ℝ) :
      Real.exp (E_s (τ, ξ)) =
        Real.exp (∑ i : Fin L, ((τ i : ℤ) : ℝ) * Real.sqrt (1 - s) * ω.2 i * Real.sqrt r) *
          ∏ k : Fin M, Real.exp (u (Real.sqrt s *
              ((Real.sqrt (L : ℕ))⁻¹ * ∑ i, ω.1.1 k i * ((τ i : ℤ) : ℝ)) +
            Real.sqrt (1 - s) * (Real.sqrt q * ω.1.2 k + Real.sqrt (1 - q) * ξ k))) := by
    dsimp only [E_s]
    rw [add_comm, Real.exp_add]
    congr 1
    exact Real.exp_sum _ _
  simp_rw [hsplit]
  rw [integral_const_mul,
    integral_fintype_prod_eq_prod (μ := fun _ : Fin M => gaussianReal 0 1)
      (fun k ξ => Real.exp (u (Real.sqrt s *
          ((Real.sqrt (L : ℕ))⁻¹ * ∑ i, ω.1.1 k i * ((τ i : ℤ) : ℝ)) +
        Real.sqrt (1 - s) * (Real.sqrt q * ω.1.2 k + Real.sqrt (1 - q) * ξ))))]
  rw [Real.exp_add]
  congr 1
  rw [Real.exp_sum]
  refine Finset.prod_congr rfl fun k _ => (Real.exp_log ?_).symm
  exact integral_exp_pos_of_ae_le (hu.comp (by fun_prop)).aemeasurable
    (ae_of_all _ fun _ => hB _)

/-- **Continuity of the `s`-interpolating pressure `p_{N+1, M, s}(u)` on `[0, 1]`.** -/
theorem continuousOn_interpolating_pressure
    {N M : ℕ} {u : ℝ → ℝ} (hu : Continuous u) {B : ℝ} (hB : ∀ x, |u x| ≤ B) (q r : ℝ) :
    let P_g := Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1
    let P_z := Measure.pi fun _ : Fin M => gaussianReal 0 1
    let P_z' := Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1
    let P := (P_g.prod P_z).prod P_z'
    let μ_s := (Measure.count : Measure (Fin (N + 1) → ℤˣ)).prod
      (Measure.pi fun _ : Fin M => gaussianReal 0 1)
    let E_s (s : ℝ) (ω : ((Fin M → Fin (N + 1) → ℝ) × (Fin M → ℝ)) × (Fin (N + 1) → ℝ))
        (x : (Fin (N + 1) → ℤˣ) × (Fin M → ℝ)) : ℝ :=
      (∑ k : Fin M, u (Real.sqrt s *
          ((Real.sqrt (N + 1 : ℕ))⁻¹ * ∑ i, ω.1.1 k i * ((x.1 i : ℤ) : ℝ)) +
        Real.sqrt (1 - s) * (Real.sqrt q * ω.1.2 k + Real.sqrt (1 - q) * x.2 k))) +
      ∑ i : Fin (N + 1), ((x.1 i : ℤ) : ℝ) * Real.sqrt (1 - s) * ω.2 i * Real.sqrt r
    ContinuousOn
      (fun s => ((N : ℝ) + 1)⁻¹ * ∫ ω, Real.log (∫ x, Real.exp (E_s s ω x) ∂μ_s) ∂P)
      (Icc (0 : ℝ) 1) := by
  intro P_g P_z P_z' P μ_s E_s
  have h := continuousOn_interpPressure N M (V := fun S : Fin M → ℝ => ∑ k, u (S k))
    (by fun_prop) (abs_sum_comp_apply_le hB) q r
  have hf : (fun s => ((N : ℝ) + 1)⁻¹ * ∫ ω, Real.log (∫ x, Real.exp (E_s s ω x) ∂μ_s) ∂P) =
      interpPressure N M (fun S : Fin M → ℝ => ∑ k, u (S k)) q r := by
    funext s'
    simp only [interpPressure, one_div]
    rfl
  rw [hf]
  exact h

/-- At the right endpoint the log partition depends only on the original Gaussian disorder. -/
lemma log_interpPartition_one_eq
    {N M : ℕ} {u : ℝ → ℝ} (hu : Measurable u) {B : ℝ} (hB : ∀ x, u x ≤ B)
    (q r : ℝ) (ω : ((Fin M → Fin (N + 1) → ℝ) × (Fin M → ℝ)) × (Fin (N + 1) → ℝ)) :
    let μ_s := (Measure.count : Measure (Fin (N + 1) → ℤˣ)).prod
      (Measure.pi fun _ : Fin M => gaussianReal 0 1)
    let E_1 (ω : ((Fin M → Fin (N + 1) → ℝ) × (Fin M → ℝ)) × (Fin (N + 1) → ℝ))
        (x : (Fin (N + 1) → ℤˣ) × (Fin M → ℝ)) : ℝ :=
      (∑ k : Fin M, u (Real.sqrt 1 *
          ((Real.sqrt (N + 1 : ℕ))⁻¹ * ∑ i, ω.1.1 k i * ((x.1 i : ℤ) : ℝ)) +
        Real.sqrt (1 - 1) * (Real.sqrt q * ω.1.2 k + Real.sqrt (1 - q) * x.2 k))) +
      ∑ i : Fin (N + 1), ((x.1 i : ℤ) : ℝ) * Real.sqrt (1 - 1) * ω.2 i * Real.sqrt r
    Real.log (∫ x, Real.exp (E_1 ω x) ∂μ_s) =
    Real.log (∑ τ : Fin (N + 1) → ℤˣ,
      Real.exp (∑ k : Fin M,
        u ((Real.sqrt (N + 1 : ℕ))⁻¹ * ∑ i, ω.1.1 k i * ((τ i : ℤ) : ℝ)))) := by
  intro μ_s E_1
  rw [integral_sum_exp_interpolating_eq hu hB 1 q r ω]
  congr 1; refine Finset.sum_congr rfl fun τ _ => congrArg Real.exp ?_
  simp only [sub_self, Real.sqrt_zero, Real.sqrt_one, one_mul, mul_zero, zero_mul, add_zero,
    Finset.sum_const_zero, zero_add, integral_const, probReal_univ, one_smul, Real.log_exp]

/-- **Endpoint `s = 1`:** `p_{N+1, M, 1}(u)` equals the Section 2.1 perceptron pressure
`p_{N+1, M}(u)`. -/
theorem interpolating_pressure_one_eq
    {N M : ℕ} {u : ℝ → ℝ} (hu : Measurable u) {B : ℝ} (hB : ∀ x, |u x| ≤ B) (q r : ℝ) :
    let P_g := Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1
    let P_z := Measure.pi fun _ : Fin M => gaussianReal 0 1
    let P_z' := Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1
    let P := (P_g.prod P_z).prod P_z'
    let μ_s := (Measure.count : Measure (Fin (N + 1) → ℤˣ)).prod
      (Measure.pi fun _ : Fin M => gaussianReal 0 1)
    let E_1 (ω : ((Fin M → Fin (N + 1) → ℝ) × (Fin M → ℝ)) × (Fin (N + 1) → ℝ))
        (x : (Fin (N + 1) → ℤˣ) × (Fin M → ℝ)) : ℝ :=
      (∑ k : Fin M, u (Real.sqrt 1 *
          ((Real.sqrt (N + 1 : ℕ))⁻¹ * ∑ i, ω.1.1 k i * ((x.1 i : ℤ) : ℝ)) +
        Real.sqrt (1 - 1) * (Real.sqrt q * ω.1.2 k + Real.sqrt (1 - q) * x.2 k))) +
      ∑ i : Fin (N + 1), ((x.1 i : ℤ) : ℝ) * Real.sqrt (1 - 1) * ω.2 i * Real.sqrt r
    ((N : ℝ) + 1)⁻¹ * ∫ ω, Real.log (∫ x, Real.exp (E_1 ω x) ∂μ_s) ∂P =
      ((N : ℝ) + 1)⁻¹ * ∫ g : Fin M → Fin (N + 1) → ℝ,
        Real.log (∑ τ : Fin (N + 1) → ℤˣ,
          Real.exp (∑ k : Fin M, u ((Real.sqrt (N + 1 : ℕ))⁻¹ * ∑ i, g k i * ((τ i : ℤ) : ℝ))))
        ∂P_g := by
  intro P_g P_z P_z' P μ_s E_1
  congr 1
  have hB_le : ∀ x, u x ≤ B := fun x => le_of_abs_le (hB x)
  have hpt (ω : ((Fin M → Fin (N + 1) → ℝ) × (Fin M → ℝ)) × (Fin (N + 1) → ℝ)) :
      Real.log (∫ x, Real.exp (E_1 ω x) ∂μ_s) =
      Real.log (∑ τ : Fin (N + 1) → ℤˣ,
        Real.exp (∑ k : Fin M,
          u ((Real.sqrt (N + 1 : ℕ))⁻¹ * ∑ i, ω.1.1 k i * ((τ i : ℤ) : ℝ)))) :=
    log_interpPartition_one_eq hu hB_le q r ω
  simp_rw [hpt]
  have h1 := integral_prod_fun_fst_of_isProbabilityMeasure (μ := P_g.prod P_z) (ν := P_z')
    (fun gz : (Fin M → Fin (N + 1) → ℝ) × (Fin M → ℝ) =>
      Real.log (∑ τ : Fin (N + 1) → ℤˣ,
        Real.exp (∑ k : Fin M, u ((Real.sqrt (N + 1 : ℕ))⁻¹ * ∑ i, gz.1 k i * ((τ i : ℤ) : ℝ)))))
  have h2 := integral_prod_fun_fst_of_isProbabilityMeasure (μ := P_g) (ν := P_z)
    (fun g : Fin M → Fin (N + 1) → ℝ =>
      Real.log (∑ τ : Fin (N + 1) → ℤˣ,
        Real.exp (∑ k : Fin M, u ((Real.sqrt (N + 1 : ℕ))⁻¹ * ∑ i, g k i * ((τ i : ℤ) : ℝ)))))
  exact h1.trans h2

/-- At zero interpolation time, the log partition is the sum of the spin-field
and constraint contributions. -/
lemma log_interpPartition_zero_eq
    {N M : ℕ} {u : ℝ → ℝ} (hu : Measurable u) {B : ℝ} (hB : ∀ x, u x ≤ B)
    (q r : ℝ) (ω : ((Fin M → Fin (N + 1) → ℝ) × (Fin M → ℝ)) × (Fin (N + 1) → ℝ)) :
    let μ_s := (Measure.count : Measure (Fin (N + 1) → ℤˣ)).prod
      (Measure.pi fun _ : Fin M => gaussianReal 0 1)
    let E_0 (ω : ((Fin M → Fin (N + 1) → ℝ) × (Fin M → ℝ)) × (Fin (N + 1) → ℝ))
        (x : (Fin (N + 1) → ℤˣ) × (Fin M → ℝ)) : ℝ :=
      (∑ k : Fin M, u (Real.sqrt 0 *
          ((Real.sqrt (N + 1 : ℕ))⁻¹ * ∑ i, ω.1.1 k i * ((x.1 i : ℤ) : ℝ)) +
        Real.sqrt (1 - 0) * (Real.sqrt q * ω.1.2 k + Real.sqrt (1 - q) * x.2 k))) +
      ∑ i : Fin (N + 1), ((x.1 i : ℤ) : ℝ) * Real.sqrt (1 - 0) * ω.2 i * Real.sqrt r
    let ψ_z (z : ℝ) : ℝ :=
      Real.log (∫ ξ : ℝ, Real.exp (u (Real.sqrt q * z + Real.sqrt (1 - q) * ξ)) ∂gaussianReal 0 1)
    Real.log (∫ x, Real.exp (E_0 ω x) ∂μ_s) =
    (((N : ℝ) + 1) * Real.log 2 + ∑ i : Fin (N + 1), Real.log (Real.cosh (ω.2 i * Real.sqrt r))) +
      ∑ k : Fin M, ψ_z (ω.1.2 k) := by
  intro μ_s E_0 ψ_z
  rw [integral_sum_exp_interpolating_eq hu hB 0 q r ω]
  have hsimp (τ : Fin (N + 1) → ℤˣ) :
      Real.exp ((∑ i : Fin (N + 1), ((τ i : ℤ) : ℝ) * Real.sqrt (1 - 0) * ω.2 i * Real.sqrt r) +
        ∑ k : Fin M, Real.log (∫ ξ, Real.exp (u (Real.sqrt 0 *
            ((Real.sqrt (N + 1 : ℕ))⁻¹ * ∑ i, ω.1.1 k i * ((τ i : ℤ) : ℝ)) +
          Real.sqrt (1 - 0) * (Real.sqrt q * ω.1.2 k + Real.sqrt (1 - q) * ξ)))
          ∂gaussianReal 0 1)) =
      Real.exp (∑ i : Fin (N + 1), ((τ i : ℤ) : ℝ) * (ω.2 i * Real.sqrt r)) *
        Real.exp (∑ k : Fin M, ψ_z (ω.1.2 k)) := by
    rw [← Real.exp_add]
    congr 1
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ => ?_)
      (Finset.sum_congr rfl fun k _ => ?_)
    · rw [sub_zero, Real.sqrt_one]; ring
    · dsimp only [ψ_z]
      congr 1; refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
      dsimp only
      rw [Real.sqrt_zero, zero_mul, zero_add, sub_zero, Real.sqrt_one, one_mul]
  rw [Finset.sum_congr rfl fun τ _ => hsimp τ, ← Finset.sum_mul]
  have hsum_pos : 0 < ∑ τ : Fin (N + 1) → ℤˣ,
      Real.exp (∑ i : Fin (N + 1), ((τ i : ℤ) : ℝ) * (ω.2 i * Real.sqrt r)) :=
    Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty
  rw [Real.log_mul hsum_pos.ne' (Real.exp_pos _).ne', Real.log_exp,
    log_decoupled_partition_function_eq (fun i : Fin (N + 1) => ω.2 i * Real.sqrt r),
    Fintype.card_fin]
  push_cast; rfl

/-- **Endpoint `s = 0`:** the spins decouple into i.i.d. local fields `z'_i √r` and the
constraints decouple into `M` i.i.d. copies of `log 𝔼_ξ exp u(√q z + √(1 - q) ξ)`, giving
`p_{N+1, M, 0}(u) = log 2 + 𝔼 log cosh(z √r) + (M / (N + 1)) 𝔼 log 𝔼_ξ exp u(θ)`. -/
theorem interpolating_pressure_zero_eq
    {N M : ℕ} {u : ℝ → ℝ} (hu : Measurable u) {B : ℝ} (hB : ∀ x, |u x| ≤ B)
    (q r : ℝ) :
    let P_g := Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1
    let P_z := Measure.pi fun _ : Fin M => gaussianReal 0 1
    let P_z' := Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1
    let P := (P_g.prod P_z).prod P_z'
    let μ_s := (Measure.count : Measure (Fin (N + 1) → ℤˣ)).prod
      (Measure.pi fun _ : Fin M => gaussianReal 0 1)
    let E_0 (ω : ((Fin M → Fin (N + 1) → ℝ) × (Fin M → ℝ)) × (Fin (N + 1) → ℝ))
        (x : (Fin (N + 1) → ℤˣ) × (Fin M → ℝ)) : ℝ :=
      (∑ k : Fin M, u (Real.sqrt 0 *
          ((Real.sqrt (N + 1 : ℕ))⁻¹ * ∑ i, ω.1.1 k i * ((x.1 i : ℤ) : ℝ)) +
        Real.sqrt (1 - 0) * (Real.sqrt q * ω.1.2 k + Real.sqrt (1 - q) * x.2 k))) +
      ∑ i : Fin (N + 1), ((x.1 i : ℤ) : ℝ) * Real.sqrt (1 - 0) * ω.2 i * Real.sqrt r
    ((N : ℝ) + 1)⁻¹ * ∫ ω, Real.log (∫ x, Real.exp (E_0 ω x) ∂μ_s) ∂P =
      Real.log 2 + (∫ z : ℝ, Real.log (Real.cosh (z * Real.sqrt r)) ∂gaussianReal 0 1) +
        ((M : ℝ) / ((N : ℝ) + 1)) *
          ∫ z : ℝ, Real.log (∫ ξ : ℝ,
            Real.exp (u (Real.sqrt q * z + Real.sqrt (1 - q) * ξ)) ∂gaussianReal 0 1)
          ∂gaussianReal 0 1 := by
  intro P_g P_z P_z' P μ_s E_0
  have hV : Measurable fun S : Fin M → ℝ => ∑ k, u (S k) :=
    Finset.measurable_sum _ fun k _ => hu.comp (measurable_pi_apply k)
  have h := interpPressure_zero (N := N) (M := M) hV (abs_sum_comp_apply_le hB) q r
  have hfac := integral_log_integral_exp_sum_pi (ι := Fin M) (gaussianReal 0 1) (gaussianReal 0 1)
    (f := fun a b => u (Real.sqrt q * a + Real.sqrt (1 - q) * b)) (B := B)
    (hu.comp (by fun_prop)) (fun a b => hB _)
  rw [Fintype.card_fin] at hfac
  have hf : ((N : ℝ) + 1)⁻¹ * ∫ ω, Real.log (∫ x, Real.exp (E_0 ω x) ∂μ_s) ∂P =
      interpPressure N M (fun S : Fin M → ℝ => ∑ k, u (S k)) q r 0 := by
    simp only [interpPressure, one_div]
    rfl
  rw [hf, h, hfac]
  ring

end PressureAndEndpoints

section DerivativeAndIBP

/-- Measurability and disorder-envelope bound for the `s`-interpolating log-partition function
`log ∫ exp (E_s s ω x) dμ_s` when `0 ≤ s`. -/
lemma measurable_and_abs_log_interpPartition_le
    {N M : ℕ} {u : ℝ → ℝ} (hu : Measurable u) {B : ℝ} (hB : ∀ x, |u x| ≤ B)
    (q r : ℝ) {s : ℝ} (hs0 : 0 ≤ s) :
    let μ_s := (Measure.count : Measure (Fin (N + 1) → ℤˣ)).prod
      (Measure.pi fun _ : Fin M => gaussianReal 0 1)
    let E_s (ω : ((Fin M → Fin (N + 1) → ℝ) × (Fin M → ℝ)) × (Fin (N + 1) → ℝ))
        (x : (Fin (N + 1) → ℤˣ) × (Fin M → ℝ)) : ℝ :=
      (∑ k : Fin M, u (Real.sqrt s *
          ((Real.sqrt (N + 1 : ℕ))⁻¹ * ∑ i, ω.1.1 k i * ((x.1 i : ℤ) : ℝ)) +
        Real.sqrt (1 - s) * (Real.sqrt q * ω.1.2 k + Real.sqrt (1 - q) * x.2 k))) +
      ∑ i : Fin (N + 1), ((x.1 i : ℤ) : ℝ) * Real.sqrt (1 - s) * ω.2 i * Real.sqrt r
    (Measurable fun ω => Real.log (∫ x, Real.exp (E_s ω x) ∂μ_s)) ∧
    ∀ ω, |Real.log (∫ x, Real.exp (E_s ω x) ∂μ_s)| ≤
      ((N : ℝ) + 1) * Real.log 2 + M * B + ∑ i : Fin (N + 1), |ω.2 i| * Real.sqrt r := by
  intro μ_s E_s
  have hV : Measurable fun S : Fin M → ℝ => ∑ k, u (S k) :=
    Finset.measurable_sum _ fun k _ => hu.comp (measurable_pi_apply k)
  refine ⟨?_, fun ω => ?_⟩
  · exact Real.measurable_log.comp (Real.measurable_exp.comp
      (measurable_interpEnergy_uncurry N M hV q r s)
      ).stronglyMeasurable.integral_prod_right'.measurable
  · have h := abs_log_integral_exp_interpEnergy_le N M hV (abs_sum_comp_apply_le hB) q r hs0 ω
    have hcard : (interpBase N M).real Set.univ = 2 ^ (N + 1) := by
      rw [measureReal_def, interpBase_def, ← Set.univ_prod_univ, Measure.prod_prod]
      simp
    rw [hcard, abs_of_nonneg (Real.log_nonneg (one_le_pow₀ one_le_two)), Real.log_pow] at h
    push_cast at h
    rw [add_assoc]
    exact h

/-- **Pointwise `s`-derivative and disorder-envelope bound for `log ∫ exp (E_s s' ω x) dμ_s`** on
any subinterval `[δ, 1 - δ]` (`δ > 0`). Reusable for `hasDerivAt_interpolating_pressure` and for
higher centered moments (`hasDerivAt_interpolating_centered_moment_pow`). -/
lemma hasDerivAt_and_abs_le_log_interpPartition
    {N M : ℕ} {u : ℝ → ℝ} (hu : Differentiable ℝ u)
    {B D₁ : ℝ} (hB : ∀ x, |u x| ≤ B) (hD₁ : ∀ x, |deriv u x| ≤ D₁)
    (q r : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    let γ₁ : Measure ℝ := gaussianReal 0 1
    let γ_M := Measure.pi fun _ : Fin M => γ₁
    let μ_s := (Measure.count : Measure (Fin (N + 1) → ℤˣ)).prod γ_M
    let S_fn (s' : ℝ) (ω : ((Fin M → Fin (N + 1) → ℝ) × (Fin M → ℝ)) × (Fin (N + 1) → ℝ))
        (x : (Fin (N + 1) → ℤˣ) × (Fin M → ℝ)) (k : Fin M) : ℝ :=
      Real.sqrt s' * ((Real.sqrt (N + 1 : ℕ))⁻¹ * ∑ i, ω.1.1 k i * ((x.1 i : ℤ) : ℝ)) +
        Real.sqrt (1 - s') * (Real.sqrt q * ω.1.2 k + Real.sqrt (1 - q) * x.2 k)
    let S'_fn (s' : ℝ) (ω : ((Fin M → Fin (N + 1) → ℝ) × (Fin M → ℝ)) × (Fin (N + 1) → ℝ))
        (x : (Fin (N + 1) → ℤˣ) × (Fin M → ℝ)) (k : Fin M) : ℝ :=
      (1 / (2 * Real.sqrt s')) *
          ((Real.sqrt (N + 1 : ℕ))⁻¹ * ∑ i, ω.1.1 k i * ((x.1 i : ℤ) : ℝ)) -
        (1 / (2 * Real.sqrt (1 - s'))) * (Real.sqrt q * ω.1.2 k + Real.sqrt (1 - q) * x.2 k)
    let E_s (s' : ℝ) (ω : ((Fin M → Fin (N + 1) → ℝ) × (Fin M → ℝ)) × (Fin (N + 1) → ℝ))
        (x : (Fin (N + 1) → ℤˣ) × (Fin M → ℝ)) : ℝ :=
      (∑ k : Fin M, u (S_fn s' ω x k)) +
        ∑ i : Fin (N + 1), ((x.1 i : ℤ) : ℝ) * Real.sqrt (1 - s') * ω.2 i * Real.sqrt r
    let E'_s (s' : ℝ) (ω : ((Fin M → Fin (N + 1) → ℝ) × (Fin M → ℝ)) × (Fin (N + 1) → ℝ))
        (x : (Fin (N + 1) → ℤˣ) × (Fin M → ℝ)) : ℝ :=
      (∑ k : Fin M, S'_fn s' ω x k * deriv u (S_fn s' ω x k)) -
        (1 / (2 * Real.sqrt (1 - s'))) *
          ∑ i : Fin (N + 1), ((x.1 i : ℤ) : ℝ) * ω.2 i * Real.sqrt r
    let b_ω (ω : ((Fin M → Fin (N + 1) → ℝ) × (Fin M → ℝ)) × (Fin (N + 1) → ℝ)) : ℝ :=
      |D₁| * (1 / (2 * Real.sqrt δ)) *
        (∑ k : Fin M, ((Real.sqrt (N + 1 : ℕ))⁻¹ * (∑ i : Fin (N + 1), |ω.1.1 k i|) +
          Real.sqrt q * |ω.1.2 k|)) +
        (1 / (2 * Real.sqrt δ)) * ∑ i : Fin (N + 1), |ω.2 i| * Real.sqrt r
    let b_ξ (ξ : Fin M → ℝ) : ℝ :=
      |D₁| * (1 / (2 * Real.sqrt δ)) * ∑ k : Fin M, Real.sqrt (1 - q) * |ξ k|
    (∀ s', Measurable fun ω => ∫ x, E'_s s' ω x ∂(μ_s.tilted (E_s s' ω))) ∧
    (∀ ω {s'}, δ ≤ s' → δ ≤ 1 - s' →
      HasDerivAt (fun t => Real.log (∫ x, Real.exp (E_s t ω x) ∂μ_s))
        (∫ x, E'_s s' ω x ∂(μ_s.tilted (E_s s' ω))) s' ∧
      |∫ x, E'_s s' ω x ∂(μ_s.tilted (E_s s' ω))| ≤
        b_ω ω + Real.exp (2 * M * B) * ∫ ξ, b_ξ ξ ∂γ_M) := by
  intro γ₁ γ_M μ_s S_fn S'_fn E_s E'_s b_ω b_ξ
  have hD0 : 0 ≤ D₁ := (abs_nonneg _).trans (hD₁ 0)
  have hV : Measurable fun S : Fin M → ℝ => ∑ k, u (S k) :=
    Finset.measurable_sum _ fun k _ => hu.continuous.measurable.comp (measurable_pi_apply k)
  have hV' : ∀ k : Fin M, Measurable fun S : Fin M → ℝ => deriv u (S k) := fun k =>
    (measurable_deriv u).comp (measurable_pi_apply k)
  have hBV := abs_sum_comp_apply_le (M := M) hB
  have hDV : ∀ (k : Fin M) (S : Fin M → ℝ), |deriv u (S k)| ≤ D₁ := fun k S => hD₁ (S k)
  have hE' (s' : ℝ) (ω : InterpDisorder N M) (x : InterpState N M) :
      E'_s s' ω x = interpEnergyDeriv N M (fun k S => deriv u (S k)) q r s' ω x := by
    simp only [interpEnergyDeriv_def, interpFieldDeriv_def, E'_s, S'_fn, S_fn, one_div]
    exact congrArg (· - _) (Finset.sum_congr rfl fun k _ => mul_comm _ _)
  have hfun (s' : ℝ) (ω : InterpDisorder N M) :
      (fun x => E'_s s' ω x) =
        fun x => interpEnergyDeriv N M (fun k S => deriv u (S k)) q r s' ω x :=
    funext (hE' s' ω)
  refine ⟨fun s' => ?_, fun ω s' h1 h2 => ⟨?_, ?_⟩⟩
  · exact measurable_integral_tilted_dep (e := fun ω x => E_s s' ω x)
      (Y := fun ω x => E'_s s' ω x) (measurable_interpEnergy_uncurry N M hV q r s')
      (by simp_rw [hE']; exact measurable_interpEnergyDeriv_uncurry N M hV' q r s')
  · rw [hfun]
    exact hasDerivAt_log_integral_exp_interpEnergy N M (V := fun S : Fin M → ℝ => ∑ k, u (S k))
      (V' := fun k S => deriv u (S k)) (hasFDerivAt_sum_comp_apply hu) hBV hDV q r
      ⟨hδ.trans_le h1, by linarith⟩ ω
  · rw [hfun]
    refine (abs_integral_interpEnergyDeriv_tilted_le N M hV hV' hBV hDV q r hδ h1 h2 ω).trans
      (le_of_eq ?_)
    have hξ : ∫ ξ, b_ξ ξ ∂γ_M =
        ∑ _k : Fin M, D₁ * (2 * √δ)⁻¹ * (√(1 - q) * ∫ y : ℝ, |y| ∂gaussianReal 0 1) := by
      have hb : (fun ξ => b_ξ ξ) = fun ξ => ∑ k : Fin M,
          D₁ * (2 * √δ)⁻¹ * (√(1 - q) * |ξ k|) := by
        funext ξ
        simp only [b_ξ, abs_of_nonneg hD0, one_div, Finset.mul_sum]
      rw [hb, integral_finsetSum _ fun k _ => ((integrable_abs_eval_pi_gaussianReal 0 1 k).const_mul
        _).const_mul _]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [integral_const_mul, integral_const_mul]
      have h := (measurePreserving_eval (fun _ : Fin M => gaussianReal 0 1)
        k).integral_comp_of_aestronglyMeasurable continuous_abs.aestronglyMeasurable
      rw [show (∫ ξ : Fin M → ℝ, |ξ k| ∂γ_M) = ∫ y : ℝ, |y| ∂gaussianReal 0 1 from h]
    rw [hξ, interpDerivTiltedStateBound, interpDerivDisorderBound]
    dsimp only [b_ω]
    simp only [abs_of_nonneg hD0, one_div, mul_assoc, Finset.mul_sum, mul_left_comm _ (Real.exp _)]

/-- **Differentiation of the `s`-interpolating pressure (Eq. (2.81)):**
for `s ∈ (0, 1)`, `d/ds p_{N+1, M, s}(u) = (N + 1)⁻¹ * ν_s(∂_s(-H_{M, N+1, s}))`. -/
theorem hasDerivAt_interpolating_pressure
    {N M : ℕ} {u : ℝ → ℝ} (hu : Differentiable ℝ u)
    {B D₁ : ℝ} (hB : ∀ x, |u x| ≤ B) (hD₁ : ∀ x, |deriv u x| ≤ D₁)
    (q r : ℝ) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    let P_g := Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1
    let P_z := Measure.pi fun _ : Fin M => gaussianReal 0 1
    let P_z' := Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1
    let P := (P_g.prod P_z).prod P_z'
    let μ_s := (Measure.count : Measure (Fin (N + 1) → ℤˣ)).prod
      (Measure.pi fun _ : Fin M => gaussianReal 0 1)
    let S_fn (s' : ℝ) (ω : ((Fin M → Fin (N + 1) → ℝ) × (Fin M → ℝ)) × (Fin (N + 1) → ℝ))
        (x : (Fin (N + 1) → ℤˣ) × (Fin M → ℝ)) (k : Fin M) : ℝ :=
      Real.sqrt s' * ((Real.sqrt (N + 1 : ℕ))⁻¹ * ∑ i, ω.1.1 k i * ((x.1 i : ℤ) : ℝ)) +
        Real.sqrt (1 - s') * (Real.sqrt q * ω.1.2 k + Real.sqrt (1 - q) * x.2 k)
    let S'_fn (s' : ℝ) (ω : ((Fin M → Fin (N + 1) → ℝ) × (Fin M → ℝ)) × (Fin (N + 1) → ℝ))
        (x : (Fin (N + 1) → ℤˣ) × (Fin M → ℝ)) (k : Fin M) : ℝ :=
      (1 / (2 * Real.sqrt s')) *
          ((Real.sqrt (N + 1 : ℕ))⁻¹ * ∑ i, ω.1.1 k i * ((x.1 i : ℤ) : ℝ)) -
        (1 / (2 * Real.sqrt (1 - s'))) * (Real.sqrt q * ω.1.2 k + Real.sqrt (1 - q) * x.2 k)
    let E_s (s' : ℝ) (ω : ((Fin M → Fin (N + 1) → ℝ) × (Fin M → ℝ)) × (Fin (N + 1) → ℝ))
        (x : (Fin (N + 1) → ℤˣ) × (Fin M → ℝ)) : ℝ :=
      (∑ k : Fin M, u (S_fn s' ω x k)) +
        ∑ i : Fin (N + 1), ((x.1 i : ℤ) : ℝ) * Real.sqrt (1 - s') * ω.2 i * Real.sqrt r
    HasDerivAt
      (fun s' => ((N : ℝ) + 1)⁻¹ * ∫ ω, Real.log (∫ x, Real.exp (E_s s' ω x) ∂μ_s) ∂P)
      (((N : ℝ) + 1)⁻¹ * ∫ ω, ∫ x : (Fin (N + 1) → ℤˣ) × (Fin M → ℝ),
        ((∑ k : Fin M, S'_fn s ω x k * deriv u (S_fn s ω x k)) -
          (1 / (2 * Real.sqrt (1 - s))) *
            ∑ i : Fin (N + 1), ((x.1 i : ℤ) : ℝ) * ω.2 i * Real.sqrt r)
        ∂(μ_s.tilted (E_s s ω)) ∂P) s := by
  intro P_g P_z P_z' P μ_s S_fn S'_fn E_s
  have h := hasDerivAt_interpPressure_eq N M (V := fun S : Fin M → ℝ => ∑ k, u (S k))
    (V' := fun k S => deriv u (S k)) (hasFDerivAt_sum_comp_apply hu)
    (abs_sum_comp_apply_le hB) (fun k S => hD₁ (S k)) q r hs
  have hf : (fun s' => ((N : ℝ) + 1)⁻¹ *
      ∫ ω, Real.log (∫ x, Real.exp (E_s s' ω x) ∂μ_s) ∂P) =
      interpPressure N M (fun S : Fin M → ℝ => ∑ k, u (S k)) q r := by
    funext s'
    simp only [interpPressure, one_div]
    rfl
  rw [hf]
  rw [one_div] at h
  refine h.congr_deriv ?_
  refine congrArg _ (integral_congr_ae (ae_of_all _ fun ω => integral_congr_ae
    (ae_of_all _ fun x => ?_)))
  simp only [interpEnergyDeriv_def, interpFieldDeriv_def, S'_fn, S_fn, one_div]
  exact congrArg (· - _) (Finset.sum_congr rfl fun k _ => mul_comm _ _)

/-- The `k`-th interpolating field is jointly measurable in the disorder and the state. -/
lemma measurable_interpField_joint {L M : ℕ} (s q : ℝ) (k : Fin M) :
    Measurable fun p : (((Fin M → Fin L → ℝ) × (Fin M → ℝ)) × (Fin L → ℝ)) ×
        ((Fin L → ℤˣ) × (Fin M → ℝ)) =>
      Real.sqrt s * ((Real.sqrt (L : ℕ))⁻¹ * ∑ i, p.1.1.1 k i * ((p.2.1 i : ℤ) : ℝ)) +
        Real.sqrt (1 - s) * (Real.sqrt q * p.1.1.2 k + Real.sqrt (1 - q) * p.2.2 k) := by
  have hg_sum : Measurable fun p : (((Fin M → Fin L → ℝ) × (Fin M → ℝ)) × (Fin L → ℝ)) ×
      ((Fin L → ℤˣ) × (Fin M → ℝ)) => ∑ i : Fin L, p.1.1.1 k i * ((p.2.1 i : ℤ) : ℝ) := by
    refine Finset.measurable_sum _ fun i _ => ?_
    have hgi : Measurable fun p : (((Fin M → Fin L → ℝ) × (Fin M → ℝ)) × (Fin L → ℝ)) ×
        ((Fin L → ℤˣ) × (Fin M → ℝ)) => p.1.1.1 k i :=
      (measurable_pi_apply i).comp ((measurable_pi_apply k).comp
        (measurable_fst.comp (measurable_fst.comp measurable_fst)))
    have hσi : Measurable fun p : (((Fin M → Fin L → ℝ) × (Fin M → ℝ)) × (Fin L → ℝ)) ×
        ((Fin L → ℤˣ) × (Fin M → ℝ)) => ((p.2.1 i : ℤ) : ℝ) :=
      measurable_units_cast.comp ((measurable_pi_apply i).comp
        (measurable_fst.comp measurable_snd))
    exact hgi.mul hσi
  have hzk : Measurable fun p : (((Fin M → Fin L → ℝ) × (Fin M → ℝ)) × (Fin L → ℝ)) ×
      ((Fin L → ℤˣ) × (Fin M → ℝ)) => p.1.1.2 k :=
    (measurable_pi_apply k).comp (measurable_snd.comp (measurable_fst.comp measurable_fst))
  have hξk : Measurable fun p : (((Fin M → Fin L → ℝ) × (Fin M → ℝ)) × (Fin L → ℝ)) ×
      ((Fin L → ℤˣ) × (Fin M → ℝ)) => p.2.2 k :=
    (measurable_pi_apply k).comp (measurable_snd.comp measurable_snd)
  exact ((hg_sum.const_mul _).const_mul _).add
    (((hzk.const_mul _).add (hξk.const_mul _)).const_mul _)

lemma measurable_interpFieldDeriv_joint {L M : ℕ} (s q : ℝ) (k : Fin M) :
    Measurable fun p : (((Fin M → Fin L → ℝ) × (Fin M → ℝ)) × (Fin L → ℝ)) ×
        ((Fin L → ℤˣ) × (Fin M → ℝ)) =>
      (1 / (2 * Real.sqrt s)) *
          ((Real.sqrt (L : ℕ))⁻¹ * ∑ i, p.1.1.1 k i * ((p.2.1 i : ℤ) : ℝ)) -
        (1 / (2 * Real.sqrt (1 - s))) *
          (Real.sqrt q * p.1.1.2 k + Real.sqrt (1 - q) * p.2.2 k) := by
  have hg_sum : Measurable fun p : (((Fin M → Fin L → ℝ) × (Fin M → ℝ)) × (Fin L → ℝ)) ×
      ((Fin L → ℤˣ) × (Fin M → ℝ)) => ∑ i : Fin L, p.1.1.1 k i * ((p.2.1 i : ℤ) : ℝ) := by
    refine Finset.measurable_sum _ fun i _ => ?_
    have hgi : Measurable fun p : (((Fin M → Fin L → ℝ) × (Fin M → ℝ)) × (Fin L → ℝ)) ×
        ((Fin L → ℤˣ) × (Fin M → ℝ)) => p.1.1.1 k i :=
      (measurable_pi_apply i).comp ((measurable_pi_apply k).comp
        (measurable_fst.comp (measurable_fst.comp measurable_fst)))
    have hσi : Measurable fun p : (((Fin M → Fin L → ℝ) × (Fin M → ℝ)) × (Fin L → ℝ)) ×
        ((Fin L → ℤˣ) × (Fin M → ℝ)) => ((p.2.1 i : ℤ) : ℝ) :=
      measurable_units_cast.comp ((measurable_pi_apply i).comp
        (measurable_fst.comp measurable_snd))
    exact hgi.mul hσi
  have hzk : Measurable fun p : (((Fin M → Fin L → ℝ) × (Fin M → ℝ)) × (Fin L → ℝ)) ×
      ((Fin L → ℤˣ) × (Fin M → ℝ)) => p.1.1.2 k :=
    (measurable_pi_apply k).comp (measurable_snd.comp (measurable_fst.comp measurable_fst))
  have hξk : Measurable fun p : (((Fin M → Fin L → ℝ) × (Fin M → ℝ)) × (Fin L → ℝ)) ×
      ((Fin L → ℤˣ) × (Fin M → ℝ)) => p.2.2 k :=
    (measurable_pi_apply k).comp (measurable_snd.comp measurable_snd)
  exact ((hg_sum.const_mul _).const_mul _).sub
    (((hzk.const_mul _).add (hξk.const_mul _)).const_mul _)

/-- For a fixed disorder `ω`, the `k`-th interpolating field is measurable in the state. -/
lemma measurable_interpField_slice {L M : ℕ} (s q : ℝ) (ω : ((Fin M → Fin L → ℝ) × (Fin M → ℝ)) ×
    (Fin L → ℝ)) (k : Fin M) :
    Measurable fun x : (Fin L → ℤˣ) × (Fin M → ℝ) =>
      Real.sqrt s * ((Real.sqrt (L : ℕ))⁻¹ * ∑ i, ω.1.1 k i * ((x.1 i : ℤ) : ℝ)) +
        Real.sqrt (1 - s) * (Real.sqrt q * ω.1.2 k + Real.sqrt (1 - q) * x.2 k) :=
  (measurable_interpField_joint (L := L) (M := M) s q k).comp
    (measurable_const (a := ω) |>.prodMk measurable_id)

/-- The `k`-th interpolating field of replica `l` is jointly measurable in the disorder and the
replica tuple. -/
lemma measurable_interpField_replica_joint {L M : ℕ} (s q : ℝ) (k : Fin M) (l : Fin 2) :
    Measurable fun p : (((Fin M → Fin L → ℝ) × (Fin M → ℝ)) × (Fin L → ℝ)) ×
        (Fin 2 → (Fin L → ℤˣ) × (Fin M → ℝ)) =>
      Real.sqrt s * ((Real.sqrt (L : ℕ))⁻¹ * ∑ i, p.1.1.1 k i * (((p.2 l).1 i : ℤ) : ℝ)) +
        Real.sqrt (1 - s) * (Real.sqrt q * p.1.1.2 k + Real.sqrt (1 - q) * (p.2 l).2 k) :=
  (measurable_interpField_joint s q k).comp
    (measurable_fst.prodMk ((measurable_pi_apply l).comp measurable_snd))

/-- The interpolating energy is jointly measurable in the disorder and the state. -/
lemma measurable_interpEnergy_joint {L M : ℕ} {u : ℝ → ℝ} (hu : Measurable u)
    (s q r : ℝ) :
    Measurable fun p : (((Fin M → Fin L → ℝ) × (Fin M → ℝ)) × (Fin L → ℝ)) ×
        ((Fin L → ℤˣ) × (Fin M → ℝ)) =>
      (∑ k : Fin M, u (Real.sqrt s *
          ((Real.sqrt (L : ℕ))⁻¹ * ∑ i, p.1.1.1 k i * ((p.2.1 i : ℤ) : ℝ)) +
        Real.sqrt (1 - s) * (Real.sqrt q * p.1.1.2 k + Real.sqrt (1 - q) * p.2.2 k))) +
      ∑ i : Fin L, ((p.2.1 i : ℤ) : ℝ) * Real.sqrt (1 - s) * p.1.2 i * Real.sqrt r := by
  refine (Finset.measurable_sum _ fun k _ => hu.comp (measurable_interpField_joint s q k)).add ?_
  refine Finset.measurable_sum _ fun i _ => ?_
  have hσi : Measurable fun p : (((Fin M → Fin L → ℝ) × (Fin M → ℝ)) × (Fin L → ℝ)) ×
      ((Fin L → ℤˣ) × (Fin M → ℝ)) => ((p.2.1 i : ℤ) : ℝ) :=
    measurable_units_cast.comp ((measurable_pi_apply i).comp
      (measurable_fst.comp measurable_snd))
  have hz'i : Measurable fun p : (((Fin M → Fin L → ℝ) × (Fin M → ℝ)) × (Fin L → ℝ)) ×
      ((Fin L → ℤˣ) × (Fin M → ℝ)) => p.1.2 i :=
    (measurable_pi_apply i).comp (measurable_snd.comp measurable_fst)
  exact ((hσi.mul_const _).mul hz'i).mul_const _

/-- For a fixed disorder `ω`, the interpolating energy is measurable in the state. -/
lemma measurable_interpEnergy_slice {L M : ℕ} {u : ℝ → ℝ} (hu : Measurable u) (s q r : ℝ)
    (ω : ((Fin M → Fin L → ℝ) × (Fin M → ℝ)) × (Fin L → ℝ)) :
    Measurable fun x : (Fin L → ℤˣ) × (Fin M → ℝ) =>
      (∑ k : Fin M, u (Real.sqrt s *
          ((Real.sqrt (L : ℕ))⁻¹ * ∑ i, ω.1.1 k i * ((x.1 i : ℤ) : ℝ)) +
        Real.sqrt (1 - s) * (Real.sqrt q * ω.1.2 k + Real.sqrt (1 - q) * x.2 k))) +
      ∑ i : Fin L, ((x.1 i : ℤ) : ℝ) * Real.sqrt (1 - s) * ω.2 i * Real.sqrt r :=
  (Finset.measurable_sum _ fun k _ => hu.comp (measurable_interpField_slice s q ω k)).add
    (Finset.measurable_sum _ fun i _ =>
      (((measurable_units_cast.comp
        ((measurable_pi_apply i).comp measurable_fst)).mul_const _).mul_const _).mul_const _)

/-- Upper bound on the `s`-interpolating energy: `(M · B + ∑ᵢ |√(1 - s) z'ᵢ √r|)` when `u ≤ B`. -/
lemma interpEnergy_le {L M : ℕ} {u : ℝ → ℝ} {B : ℝ} (hB : ∀ x, u x ≤ B)
    (s q r : ℝ)
    (ω : ((Fin M → Fin L → ℝ) × (Fin M → ℝ)) × (Fin L → ℝ))
    (x : (Fin L → ℤˣ) × (Fin M → ℝ)) :
    (∑ k : Fin M, u (Real.sqrt s *
        ((Real.sqrt (L : ℕ))⁻¹ * ∑ i, ω.1.1 k i * ((x.1 i : ℤ) : ℝ)) +
      Real.sqrt (1 - s) * (Real.sqrt q * ω.1.2 k + Real.sqrt (1 - q) * x.2 k))) +
    (∑ i : Fin L, ((x.1 i : ℤ) : ℝ) * Real.sqrt (1 - s) * ω.2 i * Real.sqrt r) ≤
    M * B + ∑ i : Fin L, |Real.sqrt (1 - s) * ω.2 i * Real.sqrt r| := by
  refine add_le_add ((Finset.sum_le_sum fun _ _ => hB _).trans_eq (by simp))
    (Finset.sum_le_sum fun i _ => (le_abs_self _).trans ?_)
  rw [abs_mul, abs_mul, abs_mul, abs_units_cast_eq_one, one_mul, abs_mul, abs_mul]

/-- The Gibbs measure of the `s`-interpolating energy is a probability measure when `u` is
measurable and bounded above. -/
lemma isProbabilityMeasure_tilted_interpEnergy {L M : ℕ} {u : ℝ → ℝ} (hu : Measurable u) {B : ℝ}
    (hB : ∀ x, u x ≤ B) (s q r : ℝ) (ω : ((Fin M → Fin L → ℝ) × (Fin M → ℝ)) × (Fin L → ℝ)) :
    IsProbabilityMeasure (((Measure.count : Measure (Fin L → ℤˣ)).prod
      (Measure.pi fun _ : Fin M => gaussianReal 0 1)).tilted
      fun x : (Fin L → ℤˣ) × (Fin M → ℝ) =>
        (∑ k : Fin M, u (Real.sqrt s *
            ((Real.sqrt (L : ℕ))⁻¹ * ∑ i, ω.1.1 k i * ((x.1 i : ℤ) : ℝ)) +
          Real.sqrt (1 - s) * (Real.sqrt q * ω.1.2 k + Real.sqrt (1 - q) * x.2 k))) +
        ∑ i : Fin L, ((x.1 i : ℤ) : ℝ) * Real.sqrt (1 - s) * ω.2 i * Real.sqrt r) :=
  isProbabilityMeasure_tilted_of_ae_le
    (measurable_interpEnergy_slice hu s q r ω).aemeasurable
    (ae_of_all _ fun x => interpEnergy_le hB s q r ω x)

/-- **Gaussian IBP on the external field `z'_i` (`r ≥ 0`, `s < 1`):**
`(N + 1)⁻¹ ν_s((2 √(1 - s))⁻¹ ∑ᵢ σᵢ z'ᵢ √r) = (r / 2)(1 - ν_s(R_{1,2}))`. -/
theorem integral_interpolating_external_field_ibp
    {N M : ℕ} {u : ℝ → ℝ} (hu : Measurable u) {B : ℝ} (hB : ∀ x, |u x| ≤ B)
    (q : ℝ) {r : ℝ} (hr0 : 0 ≤ r) {s : ℝ} (hs1 : s < 1) :
    let P_g := Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1
    let P_z := Measure.pi fun _ : Fin M => gaussianReal 0 1
    let P_z' := Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1
    let P := (P_g.prod P_z).prod P_z'
    let μ_s := (Measure.count : Measure (Fin (N + 1) → ℤˣ)).prod
      (Measure.pi fun _ : Fin M => gaussianReal 0 1)
    let E_s (ω : ((Fin M → Fin (N + 1) → ℝ) × (Fin M → ℝ)) × (Fin (N + 1) → ℝ))
        (x : (Fin (N + 1) → ℤˣ) × (Fin M → ℝ)) : ℝ :=
      (∑ k : Fin M, u (Real.sqrt s *
          ((Real.sqrt (N + 1 : ℕ))⁻¹ * ∑ i, ω.1.1 k i * ((x.1 i : ℤ) : ℝ)) +
        Real.sqrt (1 - s) * (Real.sqrt q * ω.1.2 k + Real.sqrt (1 - q) * x.2 k))) +
      ∑ i : Fin (N + 1), ((x.1 i : ℤ) : ℝ) * Real.sqrt (1 - s) * ω.2 i * Real.sqrt r
    ((N : ℝ) + 1)⁻¹ *
        ∫ ω, ∫ x : (Fin (N + 1) → ℤˣ) × (Fin M → ℝ),
          (1 / (2 * Real.sqrt (1 - s))) *
            (∑ i : Fin (N + 1), ((x.1 i : ℤ) : ℝ) * ω.2 i * Real.sqrt r)
          ∂(μ_s.tilted (E_s ω)) ∂P =
      (r / 2) * (1 - ∫ ω, ∫ σ : Fin 2 → (Fin (N + 1) → ℤˣ) × (Fin M → ℝ),
        (((N : ℝ) + 1)⁻¹ * ∑ i, (((σ 0).1 i : ℤ) : ℝ) * (((σ 1).1 i : ℤ) : ℝ))
        ∂(Measure.pi fun _ : Fin 2 => μ_s.tilted (E_s ω)) ∂P) := by
  intro P_g P_z P_z' P μ_s E_s
  have h := integral_interp_external_field_ibp N M (V := fun S : Fin M → ℝ => ∑ k, u (S k))
    (Finset.measurable_sum _ fun k _ => hu.comp (measurable_pi_apply k))
    (abs_sum_comp_apply_le hB) q hr0 hs1
  simp only [div_eq_inv_mul, mul_one] at h ⊢
  exact h

/-- Swapping the constraints `k₁` and `k₂` in a state `(σ, ξ)` of the interpolating system:
the spins are unchanged and the auxiliary coordinates `ξ_{k₁}`, `ξ_{k₂}` are exchanged. -/
def interpConstraintStateSwap {L M : ℕ} (k₁ k₂ : Fin M) :
    ((Fin L → ℤˣ) × (Fin M → ℝ)) ≃ᵐ ((Fin L → ℤˣ) × (Fin M → ℝ)) where
  toFun x := (x.1, fun k => x.2 (Equiv.swap k₁ k₂ k))
  invFun x := (x.1, fun k => x.2 (Equiv.swap k₁ k₂ k))
  left_inv x := Prod.ext rfl (funext fun k => by simp)
  right_inv x := Prod.ext rfl (funext fun k => by simp)
  measurable_toFun := measurable_fst.prodMk (measurable_pi_iff.2 fun k =>
    (measurable_pi_apply (Equiv.swap k₁ k₂ k)).comp measurable_snd)
  measurable_invFun := measurable_fst.prodMk (measurable_pi_iff.2 fun k =>
    (measurable_pi_apply (Equiv.swap k₁ k₂ k)).comp measurable_snd)

/-- Swapping the constraints `k₁` and `k₂` in the disorder `((g, z), z')` of the interpolating
system. The disorder of constraint `k` is its row `g k` and its shared Gaussian `z k`, and both
are exchanged between `k₁` and `k₂`; the external field `z'` is unchanged. -/
def interpConstraintDisorderSwap {L M : ℕ} (k₁ k₂ : Fin M)
    (ω : ((Fin M → Fin L → ℝ) × (Fin M → ℝ)) × (Fin L → ℝ)) :
    ((Fin M → Fin L → ℝ) × (Fin M → ℝ)) × (Fin L → ℝ) :=
  ((fun k => ω.1.1 (Equiv.swap k₁ k₂ k), fun k => ω.1.2 (Equiv.swap k₁ k₂ k)), ω.2)

lemma measurePreserving_interpConstraintDisorderSwap {L M : ℕ} (k₁ k₂ : Fin M) :
    let P_g := Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin L => gaussianReal 0 1
    let P_z := Measure.pi fun _ : Fin M => gaussianReal 0 1
    let P_z' := Measure.pi fun _ : Fin L => gaussianReal 0 1
    let P := (P_g.prod P_z).prod P_z'
    MeasurePreserving (interpConstraintDisorderSwap (L := L) k₁ k₂) P P := by
  intro P_g P_z P_z' P
  have hg : MeasurePreserving
      (fun g : Fin M → Fin L → ℝ => fun k => g (Equiv.swap k₁ k₂ k)) P_g P_g :=
    measurePreserving_pi_comp_injective _ (Equiv.injective _)
  have hz : MeasurePreserving
      (fun z : Fin M → ℝ => fun k => z (Equiv.swap k₁ k₂ k)) P_z P_z :=
    measurePreserving_pi_comp_injective _ (Equiv.injective _)
  exact (hg.prod hz).prod (MeasurePreserving.id P_z')

lemma measurePreserving_interpConstraintStateSwap {L M : ℕ} (k₁ k₂ : Fin M) :
    let μ_s := (Measure.count : Measure (Fin L → ℤˣ)).prod
      (Measure.pi fun _ : Fin M => gaussianReal 0 1)
    MeasurePreserving ⇑(interpConstraintStateSwap (L := L) k₁ k₂) μ_s μ_s := by
  intro μ_s
  have h : MeasurePreserving (fun ξ : Fin M → ℝ => fun k => ξ (Equiv.swap k₁ k₂ k))
      (Measure.pi fun _ : Fin M => gaussianReal 0 1)
      (Measure.pi fun _ : Fin M => gaussianReal 0 1) :=
    measurePreserving_pi_comp_injective _ (Equiv.injective _)
  exact (MeasurePreserving.id _).prod h

@[simp]
lemma interpConstraintStateSwap_apply {L M : ℕ} (k₁ k₂ : Fin M)
    (x : (Fin L → ℤˣ) × (Fin M → ℝ)) :
    interpConstraintStateSwap k₁ k₂ x = (x.1, fun k => x.2 (Equiv.swap k₁ k₂ k)) := rfl

@[simp]
lemma interpConstraintStateSwap_symm_apply {L M : ℕ} (k₁ k₂ : Fin M)
    (x : (Fin L → ℤˣ) × (Fin M → ℝ)) :
    (interpConstraintStateSwap k₁ k₂).symm x = (x.1, fun k => x.2 (Equiv.swap k₁ k₂ k)) := rfl

/-- **Splitting the `(M + 1)`-constraint `s`-interpolating disorder into the `M`-constraint
disorder and the last constraint's shared Gaussian vector `(g_M, z_M) : (Fin L ⊕ Unit) → ℝ`.** -/
lemma measurePreserving_interpConstraintDisorder_lastSplit (L M : ℕ) :
    let γ := gaussianReal (0 : ℝ) 1
    let P_M := ((Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin L => γ).prod
      (Measure.pi fun _ : Fin M => γ)).prod (Measure.pi fun _ : Fin L => γ)
    let P_M1 := ((Measure.pi fun _ : Fin (M + 1) => Measure.pi fun _ : Fin L => γ).prod
      (Measure.pi fun _ : Fin (M + 1) => γ)).prod (Measure.pi fun _ : Fin L => γ)
    MeasurePreserving
      (fun ω : ((Fin (M + 1) → Fin L → ℝ) × (Fin (M + 1) → ℝ)) × (Fin L → ℝ) =>
        (((Fin.init ω.1.1, Fin.init ω.1.2), ω.2),
          (Sum.elim (ω.1.1 (Fin.last M)) (fun _ : Unit => ω.1.2 (Fin.last M)) :
            (Fin L ⊕ Unit) → ℝ)))
      P_M1 (P_M.prod (Measure.pi fun _ : Fin L ⊕ Unit => γ)) :=
  measurePreserving_lastRow_sumPi_split (ι := Fin L) (gaussianReal 0 1)
    (Measure.pi fun _ : Fin L => gaussianReal 0 1) M

/-- Splitting the `(M + 1)`-constraint state `(σ, ξ)` of the `s`-interpolating system into the
`M`-constraint state `(σ, Fin.init ξ)` and the last auxiliary coordinate `ξ_M`. -/
def interpStateLastSplit (L M : ℕ) :
    ((Fin L → ℤˣ) × (Fin (M + 1) → ℝ)) ≃ᵐ (((Fin L → ℤˣ) × (Fin M → ℝ)) × ℝ) :=
  (MeasurableEquiv.prodCongr (MeasurableEquiv.refl _) (MeasurableEquiv.finSuccProd ℝ M)).trans
    MeasurableEquiv.prodAssoc.symm

@[simp]
lemma interpStateLastSplit_apply {L M : ℕ} (x : (Fin L → ℤˣ) × (Fin (M + 1) → ℝ)) :
    interpStateLastSplit L M x = ((x.1, Fin.init x.2), x.2 (Fin.last M)) := by
  simp [interpStateLastSplit, MeasurableEquiv.prodAssoc, MeasurableEquiv.coe_prodCongr,
    MeasurableEquiv.coe_refl, Fin.init_def]

lemma measurePreserving_interpStateLastSplit (L M : ℕ) :
    MeasurePreserving ⇑(interpStateLastSplit L M)
      ((Measure.count : Measure (Fin L → ℤˣ)).prod
        (Measure.pi fun _ : Fin (M + 1) => gaussianReal 0 1))
      (((Measure.count : Measure (Fin L → ℤˣ)).prod
        (Measure.pi fun _ : Fin M => gaussianReal 0 1)).prod (gaussianReal 0 1)) :=
  (measurePreserving_prodAssoc _ _ _).symm.comp
    ((MeasurePreserving.id _).prod (measurePreserving_finSuccProd _ M))

/-- **Covariance of the shared Gaussian block in the Stein step** (Talagrand (2.82), (2.91)):
for the coefficient vectors of `S_s'` and `S_s` over the shared Gaussians `(g, z)`, the covariance
of the derivative of the field of `τ₁` with the field of `τ₂` is `(R(τ₁, τ₂) - q) / 2`. -/
theorem interp_stein_cov_shared {N : ℕ} {s q : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (hq : 0 ≤ q)
    (τ₁ τ₂ : Fin (N + 1) → ℤˣ) :
    Sum.elim (fun i : Fin (N + 1) =>
        (1 / (2 * Real.sqrt s)) * (Real.sqrt (N + 1 : ℕ))⁻¹ * ((τ₁ i : ℤ) : ℝ))
      (fun _ : Unit => -(1 / (2 * Real.sqrt (1 - s))) * Real.sqrt q) ⬝ᵥ
    Sum.elim (fun i : Fin (N + 1) =>
        Real.sqrt s * (Real.sqrt (N + 1 : ℕ))⁻¹ * ((τ₂ i : ℤ) : ℝ))
      (fun _ : Unit => Real.sqrt (1 - s) * Real.sqrt q) =
      (1 / 2) * ((((N : ℝ) + 1)⁻¹ * ∑ i, ((τ₁ i : ℤ) : ℝ) * ((τ₂ i : ℤ) : ℝ)) - q) := by
    rw [sumElim_dotProduct_sumElim]
    have hs_ne : Real.sqrt s ≠ 0 := (Real.sqrt_pos.2 hs.1).ne'
    have h1s_ne : Real.sqrt (1 - s) ≠ 0 := (Real.sqrt_pos.2 (sub_pos.2 hs.2)).ne'
    have hL_pos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    have hsq_L : (Real.sqrt (N + 1 : ℕ))⁻¹ * (Real.sqrt (N + 1 : ℕ))⁻¹ = ((N : ℝ) + 1)⁻¹ := by
      rw [← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg _)]; push_cast; rfl
    have hsq_q : Real.sqrt q * Real.sqrt q = q := Real.mul_self_sqrt hq
    have h1 : (fun i : Fin (N + 1) =>
        (1 / (2 * Real.sqrt s)) * (Real.sqrt (N + 1 : ℕ))⁻¹ * ((τ₁ i : ℤ) : ℝ)) ⬝ᵥ
      (fun i : Fin (N + 1) =>
        Real.sqrt s * (Real.sqrt (N + 1 : ℕ))⁻¹ * ((τ₂ i : ℤ) : ℝ)) =
      (1 / 2) * (((N : ℝ) + 1)⁻¹ * ∑ i, ((τ₁ i : ℤ) : ℝ) * ((τ₂ i : ℤ) : ℝ)) := by
      simp only [dotProduct]
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hc : (1 / (2 * Real.sqrt s)) * Real.sqrt s = 1 / 2 := by field_simp
      calc (1 / (2 * Real.sqrt s)) * (Real.sqrt (N + 1 : ℕ))⁻¹ * ((τ₁ i : ℤ) : ℝ) *
            (Real.sqrt s * (Real.sqrt (N + 1 : ℕ))⁻¹ * ((τ₂ i : ℤ) : ℝ))
          = ((1 / (2 * Real.sqrt s)) * Real.sqrt s) *
              ((Real.sqrt (N + 1 : ℕ))⁻¹ * (Real.sqrt (N + 1 : ℕ))⁻¹) *
              (((τ₁ i : ℤ) : ℝ) * ((τ₂ i : ℤ) : ℝ)) := by ring
        _ = (1 / 2) * (((N : ℝ) + 1)⁻¹ * (((τ₁ i : ℤ) : ℝ) * ((τ₂ i : ℤ) : ℝ))) := by
            rw [hc, hsq_L]; ring
    have h2 : (fun _ : Unit => -(1 / (2 * Real.sqrt (1 - s))) * Real.sqrt q) ⬝ᵥ
        (fun _ : Unit => Real.sqrt (1 - s) * Real.sqrt q) = -(1 / 2) * q := by
      simp only [dotProduct, Finset.univ_unique, Finset.sum_singleton]
      have hc : (1 / (2 * Real.sqrt (1 - s))) * Real.sqrt (1 - s) = 1 / 2 := by field_simp
      calc -(1 / (2 * Real.sqrt (1 - s))) * Real.sqrt q * (Real.sqrt (1 - s) * Real.sqrt q)
          = -((1 / (2 * Real.sqrt (1 - s))) * Real.sqrt (1 - s)) * (Real.sqrt q * Real.sqrt q) := by
            ring
        _ = -(1 / 2) * q := by rw [hc, hsq_q]
    rw [h1, h2]; ring

/-- **The diagonal covariance vanishes in the Stein step:** the shared and the auxiliary Gaussian
contributions to `⟨S_s', S_s⟩` of one spin configuration cancel, which kills the diagonal term. -/
theorem interp_stein_cov_diag {N : ℕ} {s q : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (hq : q ∈ Icc (0 : ℝ) 1)
    (τ : Fin (N + 1) → ℤˣ) :
    Sum.elim (fun i : Fin (N + 1) =>
        (1 / (2 * Real.sqrt s)) * (Real.sqrt (N + 1 : ℕ))⁻¹ * ((τ i : ℤ) : ℝ))
      (fun _ : Unit => -(1 / (2 * Real.sqrt (1 - s))) * Real.sqrt q) ⬝ᵥ
    Sum.elim (fun i : Fin (N + 1) =>
        Real.sqrt s * (Real.sqrt (N + 1 : ℕ))⁻¹ * ((τ i : ℤ) : ℝ))
      (fun _ : Unit => Real.sqrt (1 - s) * Real.sqrt q) +
    (fun _ : Unit => -(1 / (2 * Real.sqrt (1 - s))) * Real.sqrt (1 - q)) ⬝ᵥ
      (fun _ : Unit => Real.sqrt (1 - s) * Real.sqrt (1 - q)) = 0 := by
    rw [interp_stein_cov_shared hs hq.1 τ τ]
    have hself : (((N : ℝ) + 1)⁻¹ * ∑ i : Fin (N + 1), ((τ i : ℤ) : ℝ) * ((τ i : ℤ) : ℝ)) = 1 := by
      simpa only [dotProduct, Fintype.card_fin, Nat.cast_add, Nat.cast_one] using
        card_inv_mul_dotProduct_self_eq_one (fun i : Fin (N + 1) => ((τ i : ℤ) : ℝ))
          (fun i => units_cast_sq (τ i))
    have haux_dot : (fun _ : Unit => -(1 / (2 * Real.sqrt (1 - s))) * Real.sqrt (1 - q)) ⬝ᵥ
        (fun _ : Unit => Real.sqrt (1 - s) * Real.sqrt (1 - q)) = -(1 / 2) * (1 - q) := by
      simp only [dotProduct, Finset.univ_unique, Finset.sum_singleton]
      have h1s_ne : Real.sqrt (1 - s) ≠ 0 := (Real.sqrt_pos.2 (sub_pos.2 hs.2)).ne'
      have hc : (1 / (2 * Real.sqrt (1 - s))) * Real.sqrt (1 - s) = 1 / 2 := by field_simp
      have hsq_1q : Real.sqrt (1 - q) * Real.sqrt (1 - q) = 1 - q :=
        Real.mul_self_sqrt (sub_nonneg.2 hq.2)
      calc -(1 / (2 * Real.sqrt (1 - s))) * Real.sqrt (1 - q) *
            (Real.sqrt (1 - s) * Real.sqrt (1 - q))
          = -((1 / (2 * Real.sqrt (1 - s))) * Real.sqrt (1 - s)) *
              (Real.sqrt (1 - q) * Real.sqrt (1 - q)) := by ring
        _ = -(1 / 2) * (1 - q) := by rw [hc, hsq_1q]
    rw [hself, haux_dot]; ring

/-- **Single-replica Gaussian integration by parts with factor `deriv u` and zero diagonal
covariance.** For `R = Unit` and observable `1`, when `W_sh τ ⬝ᵥ α_sh τ + W_aux τ ⬝ᵥ α_aux τ = 0`
and `W_sh τ₁ ⬝ᵥ α_sh τ₂ = (1 / 2) * c τ₁ τ₂`, `stein_tilted_replica_ratio` kills the diagonal term
and leaves `-(1 / 2)` times the `Option Unit` two-replica expectation of `c * u' * u'`. -/
theorem stein_tilted_unit_replica_deriv
    {α L K_sh K_aux : Type*} [MeasurableSpace α]
    [Finite L] [MeasurableSpace L] [MeasurableSingletonClass L]
    [Fintype K_sh] [Fintype K_aux]
    (μ₀ : Measure α) [IsProbabilityMeasure μ₀]
    (π : α → L) (hπ : Measurable π)
    (α_sh W_sh : L → K_sh → ℝ) (α_aux W_aux : L → K_aux → ℝ)
    {u : ℝ → ℝ} {B D₁ D₂ : ℝ} (hu : SmartPathPotential₂ u B D₁ D₂)
    (c : L → L → ℝ)
    (hcov_sh : ∀ τ₁ τ₂, W_sh τ₁ ⬝ᵥ α_sh τ₂ = (1 / 2) * c τ₁ τ₂)
    (hcov_diag : ∀ τ, W_sh τ ⬝ᵥ α_sh τ + W_aux τ ⬝ᵥ α_aux τ = 0) :
    let γ_sh := Measure.pi fun _ : K_sh => gaussianReal 0 1
    let γ_aux := Measure.pi fun _ : K_aux => gaussianReal 0 1
    ∫ w, ∫ σ : Unit → α × (K_aux → ℝ),
        1 * (W_sh (π (σ ()).1) ⬝ᵥ w + W_aux (π (σ ()).1) ⬝ᵥ (σ ()).2) *
          (∏ r_u : Unit, deriv u (α_sh (π (σ r_u).1) ⬝ᵥ w + α_aux (π (σ r_u).1) ⬝ᵥ (σ r_u).2))
        ∂(Measure.pi fun _ : Unit => (μ₀.prod γ_aux).tilted
          (fun y => u (α_sh (π y.1) ⬝ᵥ w + α_aux (π y.1) ⬝ᵥ y.2))) ∂γ_sh =
      -(1 / 2) * ∫ w, ∫ σ : Option Unit → α × (K_aux → ℝ),
        c (π (σ (some ())).1) (π (σ none).1) *
          deriv u (α_sh (π (σ (some ())).1) ⬝ᵥ w + α_aux (π (σ (some ())).1) ⬝ᵥ (σ (some ())).2) *
          deriv u (α_sh (π (σ none).1) ⬝ᵥ w + α_aux (π (σ none).1) ⬝ᵥ (σ none).2)
        ∂(Measure.pi fun _ : Option Unit => (μ₀.prod γ_aux).tilted
          (fun y => u (α_sh (π y.1) ⬝ᵥ w + α_aux (π y.1) ⬝ᵥ y.2))) ∂γ_sh := by
  intro γ_sh γ_aux
  have hψ_deriv := hu.hasDerivAt_deriv_mul_exp
  have hst := stein_tilted_replica_ratio (R := Unit) (μ₀ := μ₀)
    (π := π) hπ α_sh W_sh α_aux W_aux
    hu.differentiable hu.abs_le hu.abs_deriv_le
    (fun _ => deriv u)
    (fun _ x => (hψ_deriv x).differentiableAt)
    (M₀ := fun _ => |D₁|) (M' := fun _ => (|D₂| + |D₁| ^ 2) * Real.exp |B|)
    (fun _ x => hu.abs_deriv_le_abs x)
    (fun _ x => by
      rw [(hψ_deriv x).deriv, abs_mul, abs_of_pos (Real.exp_pos _)]
      refine mul_le_mul ?_ (Real.exp_le_exp.2 (hu.le_abs x)) (Real.exp_pos _).le (by positivity)
      refine (abs_add_le _ _).trans (add_le_add
        ((hu.abs_deriv₂_le x).trans (le_abs_self D₂)) ?_)
      rw [abs_mul, sq]
      exact mul_le_mul (hu.abs_deriv_le_abs x) (hu.abs_deriv_le_abs x)
        (abs_nonneg _) (abs_nonneg _))
    (fun _ x => deriv (deriv u) x + deriv u x * deriv u x)
    (fun _ x => (hψ_deriv x).deriv)
    () (f := fun _ => (1 : ℝ)) (integrable_const 1)
  dsimp only at hst
  rw [hst]
  have hdiag_zero :
      (∑ j : Unit, ∫ w, ∫ σ : Unit → α × (K_aux → ℝ),
        1 * (W_sh (π (σ ()).1) ⬝ᵥ α_sh (π (σ j).1) +
            if () = j then W_aux (π (σ ()).1) ⬝ᵥ α_aux (π (σ j).1) else 0) *
          ((deriv (deriv u) (α_sh (π (σ j).1) ⬝ᵥ w + α_aux (π (σ j).1) ⬝ᵥ (σ j).2) +
              deriv u (α_sh (π (σ j).1) ⬝ᵥ w + α_aux (π (σ j).1) ⬝ᵥ (σ j).2) *
                deriv u (α_sh (π (σ j).1) ⬝ᵥ w + α_aux (π (σ j).1) ⬝ᵥ (σ j).2)) *
            ∏ r_u ∈ Finset.univ.erase j,
              deriv u (α_sh (π (σ r_u).1) ⬝ᵥ w + α_aux (π (σ r_u).1) ⬝ᵥ (σ r_u).2))
        ∂(Measure.pi fun _ : Unit => (μ₀.prod γ_aux).tilted
          (fun q_1 => u (α_sh (π q_1.1) ⬝ᵥ w + α_aux (π q_1.1) ⬝ᵥ q_1.2))) ∂γ_sh) = 0 := by
    rw [show (Finset.univ : Finset Unit) = {()} from rfl, Finset.sum_singleton]
    refine (integral_congr_ae (g := fun _ => (0 : ℝ)) (ae_of_all _ fun w => ?_)).trans
      (integral_zero _ ℝ)
    refine (integral_congr_ae (g := fun _ => (0 : ℝ)) (ae_of_all _ fun σ => ?_)).trans
      (integral_zero _ ℝ)
    dsimp only
    simp only [↓reduceIte, hcov_diag (π (σ ()).1)]
    ring
  rw [hdiag_zero, zero_sub, Fintype.card_unique, Nat.cast_one, one_mul]
  symm
  rw [neg_mul, ← integral_const_mul, neg_inj]
  refine integral_congr_ae (ae_of_all _ fun w => ?_)
  dsimp only
  rw [← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun σ => ?_)
  dsimp only
  simp only [Finset.univ_unique, Finset.prod_singleton, hcov_sh]
  ring

/-- **Measurability of the split Stein integrands for (2.82).** -/
lemma measurable_interp_stein_split
    {N M : ℕ} {u : ℝ → ℝ} (hu : Measurable u) {B : ℝ} (hB : ∀ x, u x ≤ B)
    (q r s : ℝ) :
    let μ₀_base := (Measure.count : Measure (Fin (N + 1) → ℤˣ)).prod
      (Measure.pi fun _ : Fin M => gaussianReal 0 1)
    let E₀ (ω₀ : ((Fin M → Fin (N + 1) → ℝ) × (Fin M → ℝ)) × (Fin (N + 1) → ℝ))
        (x₀ : (Fin (N + 1) → ℤˣ) × (Fin M → ℝ)) : ℝ :=
      (∑ k' : Fin M, u (Real.sqrt s *
          ((Real.sqrt (N + 1 : ℕ))⁻¹ * ∑ i, ω₀.1.1 k' i * ((x₀.1 i : ℤ) : ℝ)) +
        Real.sqrt (1 - s) * (Real.sqrt q * ω₀.1.2 k' + Real.sqrt (1 - q) * x₀.2 k'))) +
      ∑ i : Fin (N + 1), ((x₀.1 i : ℤ) : ℝ) * Real.sqrt (1 - s) * ω₀.2 i * Real.sqrt r
    let μ₀ (ω₀ : ((Fin M → Fin (N + 1) → ℝ) × (Fin M → ℝ)) × (Fin (N + 1) → ℝ)) :=
      μ₀_base.tilted (E₀ ω₀)
    let γ_aux := Measure.pi fun _ : Unit => gaussianReal 0 1
    let α_sh (τ : Fin (N + 1) → ℤˣ) : (Fin (N + 1) ⊕ Unit) → ℝ :=
      Sum.elim (fun i => Real.sqrt s * (Real.sqrt (N + 1 : ℕ))⁻¹ * ((τ i : ℤ) : ℝ))
        (fun _ => Real.sqrt (1 - s) * Real.sqrt q)
    let W_sh (τ : Fin (N + 1) → ℤˣ) : (Fin (N + 1) ⊕ Unit) → ℝ :=
      Sum.elim (fun i => (1 / (2 * Real.sqrt s)) * (Real.sqrt (N + 1 : ℕ))⁻¹ * ((τ i : ℤ) : ℝ))
        (fun _ => -(1 / (2 * Real.sqrt (1 - s))) * Real.sqrt q)
    let α_aux (_ : Fin (N + 1) → ℤˣ) : Unit → ℝ := fun _ => Real.sqrt (1 - s) * Real.sqrt (1 - q)
    let W_aux (_ : Fin (N + 1) → ℤˣ) : Unit → ℝ :=
      fun _ => -(1 / (2 * Real.sqrt (1 - s))) * Real.sqrt (1 - q)
    let I_L (p : (((Fin M → Fin (N + 1) → ℝ) × (Fin M → ℝ)) × (Fin (N + 1) → ℝ)) ×
        ((Fin (N + 1) ⊕ Unit) → ℝ)) : ℝ :=
      ∫ σ : Unit → ((Fin (N + 1) → ℤˣ) × (Fin M → ℝ)) × (Unit → ℝ),
        1 * (W_sh (σ ()).1.1 ⬝ᵥ p.2 + W_aux (σ ()).1.1 ⬝ᵥ (σ ()).2) *
          (∏ r_u : Unit, deriv u (α_sh (σ r_u).1.1 ⬝ᵥ p.2 + α_aux (σ r_u).1.1 ⬝ᵥ (σ r_u).2))
        ∂(Measure.pi fun _ : Unit => ((μ₀ p.1).prod γ_aux).tilted
          (fun y => u (α_sh y.1.1 ⬝ᵥ p.2 + α_aux y.1.1 ⬝ᵥ y.2)))
    let I_R (p : (((Fin M → Fin (N + 1) → ℝ) × (Fin M → ℝ)) × (Fin (N + 1) → ℝ)) ×
        ((Fin (N + 1) ⊕ Unit) → ℝ)) : ℝ :=
      ∫ σ : Option Unit → ((Fin (N + 1) → ℤˣ) × (Fin M → ℝ)) × (Unit → ℝ),
        ((((N : ℝ) + 1)⁻¹ * ∑ i,
            (((σ (some ())).1.1 i : ℤ) : ℝ) * (((σ none).1.1 i : ℤ) : ℝ)) - q) *
          deriv u (α_sh (σ (some ())).1.1 ⬝ᵥ p.2 + α_aux (σ (some ())).1.1 ⬝ᵥ (σ (some ())).2) *
          deriv u (α_sh (σ none).1.1 ⬝ᵥ p.2 + α_aux (σ none).1.1 ⬝ᵥ (σ none).2)
        ∂(Measure.pi fun _ : Option Unit => ((μ₀ p.1).prod γ_aux).tilted
          (fun y => u (α_sh y.1.1 ⬝ᵥ p.2 + α_aux y.1.1 ⬝ᵥ y.2)))
    Measurable I_L ∧ Measurable I_R := by
  intro μ₀_base E₀ μ₀ γ_aux α_sh W_sh α_aux W_aux I_L I_R
  have hEm_joint := measurable_interpEnergy_joint (L := N + 1) (M := M) hu s q r
  have hE₀i_all (ω₀ : ((Fin M → Fin (N + 1) → ℝ) × (Fin M → ℝ)) × (Fin (N + 1) → ℝ)) :
      Integrable (fun x₀ => Real.exp (E₀ ω₀ x₀)) μ₀_base :=
    integrable_exp_of_ae_le
      (Measurable.of_uncurry_left hEm_joint).aemeasurable
      (ae_of_all _ (interpEnergy_le hB s q r ω₀))
  let V_split (p : (((Fin M → Fin (N + 1) → ℝ) × (Fin M → ℝ)) × (Fin (N + 1) → ℝ)) ×
      ((Fin (N + 1) ⊕ Unit) → ℝ))
      (y : ((Fin (N + 1) → ℤˣ) × (Fin M → ℝ)) × (Unit → ℝ)) : ℝ :=
    u (α_sh y.1.1 ⬝ᵥ p.2 + α_aux y.1.1 ⬝ᵥ y.2)
  have hV_split_m : Measurable fun q_p :
      ((((Fin M → Fin (N + 1) → ℝ) × (Fin M → ℝ)) × (Fin (N + 1) → ℝ)) ×
        ((Fin (N + 1) ⊕ Unit) → ℝ)) ×
      (((Fin (N + 1) → ℤˣ) × (Fin M → ℝ)) × (Unit → ℝ)) => V_split q_p.1 q_p.2 := by
    have hd1 : Measurable fun q_p :
        ((((Fin M → Fin (N + 1) → ℝ) × (Fin M → ℝ)) × (Fin (N + 1) → ℝ)) ×
          ((Fin (N + 1) ⊕ Unit) → ℝ)) ×
        (((Fin (N + 1) → ℤˣ) × (Fin M → ℝ)) × (Unit → ℝ)) =>
        α_sh q_p.2.1.1 ⬝ᵥ q_p.1.2 := by
      simp only [dotProduct]
      refine Finset.measurable_sum _ fun idx _ => ?_
      have ha : Measurable fun q_p :
          ((((Fin M → Fin (N + 1) → ℝ) × (Fin M → ℝ)) × (Fin (N + 1) → ℝ)) ×
            ((Fin (N + 1) ⊕ Unit) → ℝ)) ×
          (((Fin (N + 1) → ℤˣ) × (Fin M → ℝ)) × (Unit → ℝ)) => α_sh q_p.2.1.1 idx :=
        (measurable_of_finite fun τ => α_sh τ idx).comp
          (measurable_fst.comp (measurable_fst.comp measurable_snd))
      exact ha.mul ((measurable_pi_apply idx).comp (measurable_snd.comp measurable_fst))
    have hd2 : Measurable fun q_p :
        ((((Fin M → Fin (N + 1) → ℝ) × (Fin M → ℝ)) × (Fin (N + 1) → ℝ)) ×
          ((Fin (N + 1) ⊕ Unit) → ℝ)) ×
        (((Fin (N + 1) → ℤˣ) × (Fin M → ℝ)) × (Unit → ℝ)) =>
        α_aux q_p.2.1.1 ⬝ᵥ q_p.2.2 := by
      simp only [dotProduct, Finset.univ_unique, Finset.sum_singleton]
      exact measurable_const.mul
        ((measurable_pi_apply ()).comp (measurable_snd.comp measurable_snd))
    exact hu.comp (hd1.add hd2)
  refine ⟨?_, ?_⟩
  · let F_L (p : (((Fin M → Fin (N + 1) → ℝ) × (Fin M → ℝ)) × (Fin (N + 1) → ℝ)) ×
        ((Fin (N + 1) ⊕ Unit) → ℝ))
        (σ : Unit → ((Fin (N + 1) → ℤˣ) × (Fin M → ℝ)) × (Unit → ℝ)) : ℝ :=
      1 * (W_sh (σ ()).1.1 ⬝ᵥ p.2 + W_aux (σ ()).1.1 ⬝ᵥ (σ ()).2) *
        (∏ r_u : Unit, deriv u (α_sh (σ r_u).1.1 ⬝ᵥ p.2 + α_aux (σ r_u).1.1 ⬝ᵥ (σ r_u).2))
    have hG_m : Measurable fun q_p :
        ((((Fin M → Fin (N + 1) → ℝ) × (Fin M → ℝ)) × (Fin (N + 1) → ℝ)) ×
          ((Fin (N + 1) ⊕ Unit) → ℝ)) ×
        (Unit → ((Fin (N + 1) → ℤˣ) × (Fin M → ℝ)) × (Unit → ℝ)) => F_L q_p.1 q_p.2 := by
      dsimp only [F_L]
      simp only [Finset.univ_unique, Finset.prod_singleton, one_mul]
      have h_ev : Measurable fun q_p :
          ((((Fin M → Fin (N + 1) → ℝ) × (Fin M → ℝ)) × (Fin (N + 1) → ℝ)) ×
            ((Fin (N + 1) ⊕ Unit) → ℝ)) ×
          (Unit → ((Fin (N + 1) → ℤˣ) × (Fin M → ℝ)) × (Unit → ℝ)) => q_p.2 () :=
        (measurable_pi_apply ()).comp measurable_snd
      have hw1 : Measurable fun q_p :
          ((((Fin M → Fin (N + 1) → ℝ) × (Fin M → ℝ)) × (Fin (N + 1) → ℝ)) ×
            ((Fin (N + 1) ⊕ Unit) → ℝ)) ×
          (Unit → ((Fin (N + 1) → ℤˣ) × (Fin M → ℝ)) × (Unit → ℝ)) =>
          W_sh (q_p.2 ()).1.1 ⬝ᵥ q_p.1.2 := by
        simp only [dotProduct]
        refine Finset.measurable_sum _ fun idx _ => ?_
        have hw_idx := (measurable_of_finite fun τ => W_sh τ idx).comp
          (measurable_fst.comp (measurable_fst.comp h_ev))
        exact hw_idx.mul ((measurable_pi_apply idx).comp (measurable_snd.comp measurable_fst))
      have hw2 : Measurable fun q_p :
          ((((Fin M → Fin (N + 1) → ℝ) × (Fin M → ℝ)) × (Fin (N + 1) → ℝ)) ×
            ((Fin (N + 1) ⊕ Unit) → ℝ)) ×
          (Unit → ((Fin (N + 1) → ℤˣ) × (Fin M → ℝ)) × (Unit → ℝ)) =>
          W_aux (q_p.2 ()).1.1 ⬝ᵥ (q_p.2 ()).2 := by
        simp only [dotProduct, Finset.univ_unique, Finset.sum_singleton]
        exact measurable_const.mul ((measurable_pi_apply ()).comp (measurable_snd.comp h_ev))
      have ha1 : Measurable fun q_p :
          ((((Fin M → Fin (N + 1) → ℝ) × (Fin M → ℝ)) × (Fin (N + 1) → ℝ)) ×
            ((Fin (N + 1) ⊕ Unit) → ℝ)) ×
          (Unit → ((Fin (N + 1) → ℤˣ) × (Fin M → ℝ)) × (Unit → ℝ)) =>
          α_sh (q_p.2 ()).1.1 ⬝ᵥ q_p.1.2 := by
        simp only [dotProduct]
        refine Finset.measurable_sum _ fun idx _ => ?_
        have ha_idx := (measurable_of_finite fun τ => α_sh τ idx).comp
          (measurable_fst.comp (measurable_fst.comp h_ev))
        exact ha_idx.mul ((measurable_pi_apply idx).comp (measurable_snd.comp measurable_fst))
      have ha2 : Measurable fun q_p :
          ((((Fin M → Fin (N + 1) → ℝ) × (Fin M → ℝ)) × (Fin (N + 1) → ℝ)) ×
            ((Fin (N + 1) ⊕ Unit) → ℝ)) ×
          (Unit → ((Fin (N + 1) → ℤˣ) × (Fin M → ℝ)) × (Unit → ℝ)) =>
          α_aux (q_p.2 ()).1.1 ⬝ᵥ (q_p.2 ()).2 := by
        simp only [dotProduct, Finset.univ_unique, Finset.sum_singleton]
        exact measurable_const.mul ((measurable_pi_apply ()).comp (measurable_snd.comp h_ev))
      exact (hw1.add hw2).mul ((measurable_deriv u).comp (ha1.add ha2))
    exact measurable_integral_pi_tilted_prod_tilted μ₀_base γ_aux hEm_joint hE₀i_all hV_split_m hG_m
  · have hfl_o (o : Option Unit) : Measurable fun q_p :
        ((((Fin M → Fin (N + 1) → ℝ) × (Fin M → ℝ)) × (Fin (N + 1) → ℝ)) ×
          ((Fin (N + 1) ⊕ Unit) → ℝ)) ×
        (Option Unit → ((Fin (N + 1) → ℤˣ) × (Fin M → ℝ)) × (Unit → ℝ)) =>
        deriv u (α_sh (q_p.2 o).1.1 ⬝ᵥ q_p.1.2 + α_aux (q_p.2 o).1.1 ⬝ᵥ (q_p.2 o).2) := by
      have h_ev : Measurable fun q_p :
          ((((Fin M → Fin (N + 1) → ℝ) × (Fin M → ℝ)) × (Fin (N + 1) → ℝ)) ×
            ((Fin (N + 1) ⊕ Unit) → ℝ)) ×
          (Option Unit → ((Fin (N + 1) → ℤˣ) × (Fin M → ℝ)) × (Unit → ℝ)) => q_p.2 o :=
        (measurable_pi_apply o).comp measurable_snd
      have ha1 : Measurable fun q_p :
          ((((Fin M → Fin (N + 1) → ℝ) × (Fin M → ℝ)) × (Fin (N + 1) → ℝ)) ×
            ((Fin (N + 1) ⊕ Unit) → ℝ)) ×
          (Option Unit → ((Fin (N + 1) → ℤˣ) × (Fin M → ℝ)) × (Unit → ℝ)) =>
          α_sh (q_p.2 o).1.1 ⬝ᵥ q_p.1.2 := by
        simp only [dotProduct]
        refine Finset.measurable_sum _ fun idx _ => ?_
        have ha_idx := (measurable_of_finite fun τ => α_sh τ idx).comp
          (measurable_fst.comp (measurable_fst.comp h_ev))
        exact ha_idx.mul ((measurable_pi_apply idx).comp (measurable_snd.comp measurable_fst))
      have ha2 : Measurable fun q_p :
          ((((Fin M → Fin (N + 1) → ℝ) × (Fin M → ℝ)) × (Fin (N + 1) → ℝ)) ×
            ((Fin (N + 1) ⊕ Unit) → ℝ)) ×
          (Option Unit → ((Fin (N + 1) → ℤˣ) × (Fin M → ℝ)) × (Unit → ℝ)) =>
          α_aux (q_p.2 o).1.1 ⬝ᵥ (q_p.2 o).2 := by
        simp only [dotProduct, Finset.univ_unique, Finset.sum_singleton]
        exact measurable_const.mul ((measurable_pi_apply ()).comp (measurable_snd.comp h_ev))
      exact (measurable_deriv u).comp (ha1.add ha2)
    have hR_o : Measurable fun q_p :
        ((((Fin M → Fin (N + 1) → ℝ) × (Fin M → ℝ)) × (Fin (N + 1) → ℝ)) ×
          ((Fin (N + 1) ⊕ Unit) → ℝ)) ×
        (Option Unit → ((Fin (N + 1) → ℤˣ) × (Fin M → ℝ)) × (Unit → ℝ)) =>
        ((((N : ℝ) + 1)⁻¹ * ∑ i,
          ((((q_p.2 (some ())).1.1 i : ℤ) : ℝ) * (((q_p.2 none).1.1 i : ℤ) : ℝ))) - q) := by
      have h_some : Measurable fun q_p :
          ((((Fin M → Fin (N + 1) → ℝ) × (Fin M → ℝ)) × (Fin (N + 1) → ℝ)) ×
            ((Fin (N + 1) ⊕ Unit) → ℝ)) ×
          (Option Unit → ((Fin (N + 1) → ℤˣ) × (Fin M → ℝ)) × (Unit → ℝ)) =>
          (q_p.2 (some ())).1.1 :=
        measurable_fst.comp (measurable_fst.comp
          ((measurable_pi_apply (some ())).comp measurable_snd))
      have h_none : Measurable fun q_p :
          ((((Fin M → Fin (N + 1) → ℝ) × (Fin M → ℝ)) × (Fin (N + 1) → ℝ)) ×
            ((Fin (N + 1) ⊕ Unit) → ℝ)) ×
          (Option Unit → ((Fin (N + 1) → ℤˣ) × (Fin M → ℝ)) × (Unit → ℝ)) =>
          (q_p.2 none).1.1 :=
        measurable_fst.comp (measurable_fst.comp
          ((measurable_pi_apply none).comp measurable_snd))
      refine ((Finset.measurable_sum _ fun i _ => ?_).const_mul _).sub_const _
      exact (measurable_units_cast.comp ((measurable_pi_apply i).comp h_some)).mul
        (measurable_units_cast.comp ((measurable_pi_apply i).comp h_none))
    exact measurable_integral_pi_tilted_prod_tilted μ₀_base γ_aux hEm_joint hE₀i_all hV_split_m
      ((hR_o.mul (hfl_o (some ()))).mul (hfl_o none))

/-- **Gaussian IBP on a single `s`-interpolating constraint field (Eq. (2.82)):**
for `s ∈ (0, 1)`, `q ∈ [0, 1]`, and any constraint `k : Fin M`,
`ν_s(S'_{k, s} u'(S_{k, s})) = - (1 / 2) ν_s((R_{1,2} - q) u'(S^1_{k, s}) u'(S^2_{k, s}))`. -/
theorem integral_interpolating_field_deriv_ibp
    {N M : ℕ} {u : ℝ → ℝ} {B D₁ D₂ : ℝ} (hu : SmartPathPotential₂ u B D₁ D₂)
    {q : ℝ} (hq : q ∈ Icc (0 : ℝ) 1) (r : ℝ) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (k : Fin M) :
    let P_g := Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1
    let P_z := Measure.pi fun _ : Fin M => gaussianReal 0 1
    let P_z' := Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1
    let P := (P_g.prod P_z).prod P_z'
    let μ_s := (Measure.count : Measure (Fin (N + 1) → ℤˣ)).prod
      (Measure.pi fun _ : Fin M => gaussianReal 0 1)
    let S_fn (ω : ((Fin M → Fin (N + 1) → ℝ) × (Fin M → ℝ)) × (Fin (N + 1) → ℝ))
        (x : (Fin (N + 1) → ℤˣ) × (Fin M → ℝ)) (k' : Fin M) : ℝ :=
      Real.sqrt s * ((Real.sqrt (N + 1 : ℕ))⁻¹ * ∑ i, ω.1.1 k' i * ((x.1 i : ℤ) : ℝ)) +
        Real.sqrt (1 - s) * (Real.sqrt q * ω.1.2 k' + Real.sqrt (1 - q) * x.2 k')
    let S'_fn (ω : ((Fin M → Fin (N + 1) → ℝ) × (Fin M → ℝ)) × (Fin (N + 1) → ℝ))
        (x : (Fin (N + 1) → ℤˣ) × (Fin M → ℝ)) (k' : Fin M) : ℝ :=
      (1 / (2 * Real.sqrt s)) *
          ((Real.sqrt (N + 1 : ℕ))⁻¹ * ∑ i, ω.1.1 k' i * ((x.1 i : ℤ) : ℝ)) -
        (1 / (2 * Real.sqrt (1 - s))) * (Real.sqrt q * ω.1.2 k' + Real.sqrt (1 - q) * x.2 k')
    let E_s (ω : ((Fin M → Fin (N + 1) → ℝ) × (Fin M → ℝ)) × (Fin (N + 1) → ℝ))
        (x : (Fin (N + 1) → ℤˣ) × (Fin M → ℝ)) : ℝ :=
      (∑ k' : Fin M, u (S_fn ω x k')) +
        ∑ i : Fin (N + 1), ((x.1 i : ℤ) : ℝ) * Real.sqrt (1 - s) * ω.2 i * Real.sqrt r
    ∫ ω, ∫ x : (Fin (N + 1) → ℤˣ) × (Fin M → ℝ),
        S'_fn ω x k * deriv u (S_fn ω x k) ∂(μ_s.tilted (E_s ω)) ∂P =
      -(1 / 2) * ∫ ω, ∫ σ : Fin 2 → (Fin (N + 1) → ℤˣ) × (Fin M → ℝ),
        ((((N : ℝ) + 1)⁻¹ * ∑ i, (((σ 0).1 i : ℤ) : ℝ) * (((σ 1).1 i : ℤ) : ℝ)) - q) *
          deriv u (S_fn ω (σ 0) k) * deriv u (S_fn ω (σ 1) k)
        ∂(Measure.pi fun _ : Fin 2 => μ_s.tilted (E_s ω)) ∂P := by
  intro P_g P_z P_z' P μ_s S_fn S'_fn E_s
  have h := integral_interp_fieldDeriv_ibp (N := N) (hu.toField (M := M)) hq r hs k
  simp only [interpFieldDeriv_def, S'_fn, S_fn, div_eq_inv_mul, mul_one] at h ⊢
  exact h

/-- **Regrouped derivative formula for the `s`-interpolating pressure (Eq. (2.83)):**
for `s ∈ (0, 1)`, `q ∈ [0, 1]`, `r ≥ 0`, and `u` satisfying `SmartPathPotential₂`,
`d/ds p_{N+1, M, s}(u) = -(r / 2)(1 - q)`
`- (1 / 2) ν_s((R_{1,2} - q)((N + 1)⁻¹ ∑ₖ u'(S¹_{k,s}) u'(S²_{k,s}) - r))`. -/
theorem hasDerivAt_interpolating_pressure_regrouped
    {N M : ℕ} {u : ℝ → ℝ} {B D₁ D₂ : ℝ} (hu : SmartPathPotential₂ u B D₁ D₂)
    {q : ℝ} (hq : q ∈ Icc (0 : ℝ) 1) {r : ℝ} (hr0 : 0 ≤ r) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    let P_g := Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1
    let P_z := Measure.pi fun _ : Fin M => gaussianReal 0 1
    let P_z' := Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1
    let P := (P_g.prod P_z).prod P_z'
    let μ_s := (Measure.count : Measure (Fin (N + 1) → ℤˣ)).prod
      (Measure.pi fun _ : Fin M => gaussianReal 0 1)
    let S_fn (s' : ℝ) (ω : ((Fin M → Fin (N + 1) → ℝ) × (Fin M → ℝ)) × (Fin (N + 1) → ℝ))
        (x : (Fin (N + 1) → ℤˣ) × (Fin M → ℝ)) (k : Fin M) : ℝ :=
      Real.sqrt s' * ((Real.sqrt (N + 1 : ℕ))⁻¹ * ∑ i, ω.1.1 k i * ((x.1 i : ℤ) : ℝ)) +
        Real.sqrt (1 - s') * (Real.sqrt q * ω.1.2 k + Real.sqrt (1 - q) * x.2 k)
    let E_s (s' : ℝ) (ω : ((Fin M → Fin (N + 1) → ℝ) × (Fin M → ℝ)) × (Fin (N + 1) → ℝ))
        (x : (Fin (N + 1) → ℤˣ) × (Fin M → ℝ)) : ℝ :=
      (∑ k : Fin M, u (S_fn s' ω x k)) +
        ∑ i : Fin (N + 1), ((x.1 i : ℤ) : ℝ) * Real.sqrt (1 - s') * ω.2 i * Real.sqrt r
    HasDerivAt
      (fun s' => ((N : ℝ) + 1)⁻¹ * ∫ ω, Real.log (∫ x, Real.exp (E_s s' ω x) ∂μ_s) ∂P)
      (-(r / 2) * (1 - q) -
        (1 / 2) * ∫ ω, ∫ σ : Fin 2 → (Fin (N + 1) → ℤˣ) × (Fin M → ℝ),
          ((((N : ℝ) + 1)⁻¹ * ∑ i, (((σ 0).1 i : ℤ) : ℝ) * (((σ 1).1 i : ℤ) : ℝ)) - q) *
            ((((N : ℝ) + 1)⁻¹ * ∑ k : Fin M,
              deriv u (S_fn s ω (σ 0) k) * deriv u (S_fn s ω (σ 1) k)) - r)
          ∂(Measure.pi fun _ : Fin 2 => μ_s.tilted (E_s s ω)) ∂P) s := by
  intro P_g P_z P_z' P μ_s S_fn E_s
  have h := hasDerivAt_interpPressure_of_field (N := N)
    (hu.toField (M := M)) hq hr0 hs
  have hf : (fun s' => ((N : ℝ) + 1)⁻¹ * ∫ ω, Real.log (∫ x, Real.exp (E_s s' ω x) ∂μ_s) ∂P) =
      interpPressure N M (fun S : Fin M → ℝ => ∑ k, u (S k)) q r := by
    funext s'
    simp only [interpPressure, one_div]
    rfl
  rw [hf]
  refine h.congr_deriv ?_
  simp only [div_eq_inv_mul, mul_one]
  rfl

end DerivativeAndIBP

end SpinGlasses
