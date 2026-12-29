/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.DotProduct
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.SqrtSub
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.LogIntegral.PiLogIntegralExpSum
import LeanMachineLearning.SpinGlasses.Talagrand.FieldInterpolation.InterpolatingExternalFieldStein
import LeanMachineLearning.SpinGlasses.Talagrand.FieldInterpolation.InterpolatingPressureContinuity
import LeanMachineLearning.SpinGlasses.Talagrand.FieldInterpolation.InterpolatingPressureOfField
import LeanMachineLearning.SpinGlasses.Talagrand.FieldInterpolation.InterpolatingPressureZero
public import LeanMachineLearning.SpinGlasses.Talagrand.Perceptron.InterpolatingOverlap
import LeanMachineLearning.ForMathlib.Probability.Gibbs.FiniteGibbsMeasure
import LeanMachineLearning.SpinGlasses.Talagrand.DecoupledSystems.SKDecoupled
import LeanMachineLearning.ForMathlib.Probability.Gibbs.IBPLinear
import LeanMachineLearning.ForMathlib.MeasureTheory.Constructions.Pi
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Iterated.IteratedBound
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.BoundedTilted
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Units
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.ChangeOfVariables
import Statlib.ForMathlib.MeasureTheory.Measure.Prod
public import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Embedding
public import LeanMachineLearning.SpinGlasses.Talagrand.FieldInterpolation.InterpolatingPressureDerivative
public import LeanMachineLearning.SpinGlasses.Talagrand.Perceptron.SmartPathModel
import LeanMachineLearning.ForMathlib.MeasureTheory.Constructions.PiSnoc
import LeanMachineLearning.ForMathlib.Probability.Gibbs.Gaussian.TiltedSteinRatio
import LeanMachineLearning.SpinGlasses.Basic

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

/-- The law of the disorder `((g, z), z')` for `M` constraints and `L` spins: all coordinates are
independent standard Gaussians. -/
local notation "ℙ[" M ", " L "]" => Measure.prod
  (Measure.prod (Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin L => gaussianReal 0 1)
    (Measure.pi fun _ : Fin M => gaussianReal 0 1))
  (Measure.pi fun _ : Fin L => gaussianReal 0 1)

/-- The standard Gaussian law on `K → ℝ`. -/
local notation "γ[" K "]" => Measure.pi fun _ : K => gaussianReal 0 1

/-! ### Notation for the interpolating system with the potential `u`

These notations stand for expressions in the definitions of
`FieldInterpolation/InterpolatingSystem.lean`, with the field energy `S ↦ ∑_k u(S_k)`. -/

namespace InterpolatingNotation

/-- The partition function `∫ exp(-H_{M, N+1, s}) dμ` of the interpolating system. -/
scoped notation "Z[" N ", " M ", " u ", " q ", " r "](" s ", " ω ")" =>
  ∫ x, Real.exp (interpEnergy N M (fun S => ∑ k, u (S k)) q r s ω x) ∂interpBase N M

/-- The free energy per spin `A(s, ω) = (N + 1)⁻¹ log Z(s, ω)` of the interpolating system. -/
scoped notation "A[" N ", " M ", " u ", " q ", " r "](" s ", " ω ")" =>
  ((N : ℝ) + 1)⁻¹ * Real.log Z[N, M, u, q, r](s, ω)

/-- The pressure `p_{N+1, M, s}(u) = (N + 1)⁻¹ 𝔼 log Z(s)` of the interpolating system. -/
scoped notation "p[" N ", " M ", " u ", " q ", " r "](" s ")" =>
  ((N : ℝ) + 1)⁻¹ * ∫ ω, Real.log Z[N, M, u, q, r](s, ω) ∂interpDisorderLaw N M

/-- The Gibbs measure of the interpolating system. -/
scoped notation "μ[" N ", " M ", " u ", " q ", " r "](" s ", " ω ")" =>
  Measure.tilted (interpBase N M) (interpEnergy N M (fun S => ∑ k, u (S k)) q r s ω)

/-- The overlap `R₁₂ - q` of two replicas. -/
scoped notation "R[" N ", " q "](" σ ")" =>
  ((N : ℝ) + 1)⁻¹ * ∑ i, ((Prod.fst (σ 0) i : ℤ) : ℝ) * ((Prod.fst (σ 1) i : ℤ) : ℝ) - q

/-- The empirical product `(N + 1)⁻¹ ∑_k u'(S_k¹) u'(S_k²) - r` of two replicas. -/
scoped notation "T[" N ", " M ", " u ", " q ", " r "](" s ", " ω ", " σ ")" =>
  ((N : ℝ) + 1)⁻¹ * ∑ k, deriv u (interpField N M q s ω (σ 0) k) *
    deriv u (interpField N M q s ω (σ 1) k) - r

/-- The Gibbs average of the product of `R` and `T` over two independent replicas. -/
scoped notation "RT[" N ", " M ", " u ", " q ", " r "](" s ", " ω ")" =>
  ∫ σ : Fin 2 → InterpState N M, R[N, q](σ) * T[N, M, u, q, r](s, ω, σ)
    ∂(Measure.pi fun _ : Fin 2 => μ[N, M, u, q, r](s, ω))

end InterpolatingNotation

open scoped InterpolatingNotation

section Measurability

/-- The `k`-th interpolating field is jointly measurable in the disorder and the state. -/
lemma measurable_interpField_joint {L M : ℕ} (s q : ℝ) (k : Fin M) :
    Measurable fun p : (((Fin M → Fin L → ℝ) × (Fin M → ℝ)) × (Fin L → ℝ)) ×
        ((Fin L → ℤˣ) × (Fin M → ℝ)) =>
      Real.sqrt s * ((Real.sqrt (L : ℕ))⁻¹ * ∑ i, p.1.1.1 k i * ((p.2.1 i : ℤ) : ℝ)) +
        Real.sqrt (1 - s) * (Real.sqrt q * p.1.1.2 k + Real.sqrt (1 - q) * p.2.2 k) := by
  fun_prop

/-- For a fixed disorder `ω`, the `k`-th interpolating field is measurable in the state. -/
lemma measurable_interpField_slice {L M : ℕ} (s q : ℝ) (ω : ((Fin M → Fin L → ℝ) × (Fin M → ℝ)) ×
    (Fin L → ℝ)) (k : Fin M) :
    Measurable fun x : (Fin L → ℤˣ) × (Fin M → ℝ) =>
      Real.sqrt s * ((Real.sqrt (L : ℕ))⁻¹ * ∑ i, ω.1.1 k i * ((x.1 i : ℤ) : ℝ)) +
        Real.sqrt (1 - s) * (Real.sqrt q * ω.1.2 k + Real.sqrt (1 - q) * x.2 k) := by
  -- elaborated before it is unified with the goal, which is much cheaper
  have h := (measurable_interpField_joint (L := L) (M := M) s q k).comp
      (measurable_const (a := ω) |>.prodMk measurable_id)
  exact h

/-- The `k`-th interpolating field of replica `l` is jointly measurable in the disorder and the
replica tuple. -/
lemma measurable_interpField_replica_joint {L M : ℕ} {R : Type*} (s q : ℝ) (k : Fin M) (l : R) :
    Measurable fun p : (((Fin M → Fin L → ℝ) × (Fin M → ℝ)) × (Fin L → ℝ)) ×
        (R → (Fin L → ℤˣ) × (Fin M → ℝ)) =>
      Real.sqrt s * ((Real.sqrt (L : ℕ))⁻¹ * ∑ i, p.1.1.1 k i * (((p.2 l).1 i : ℤ) : ℝ)) +
        Real.sqrt (1 - s) * (Real.sqrt q * p.1.1.2 k + Real.sqrt (1 - q) * (p.2 l).2 k) :=
  by fun_prop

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
  fun_prop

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
  simp only [abs_mul, abs_unit_intCast, one_mul, le_refl]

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

end Measurability

section PressureAndEndpoints

/-- The interpolating pressure of the field energy `S ↦ ∑_k u(S_k)`, as a function of `s`. -/
private lemma interpPressure_sum_comp_eq (N M : ℕ) (u : ℝ → ℝ) (q r : ℝ) :
    interpPressure N M (fun S => ∑ k, u (S k)) q r = fun s => p[N, M, u, q, r](s) := by
  funext s
  rw [interpPressure, one_div]

/-- Marginalization of the auxiliary Gaussian vector `ξ : Fin M → ℝ` inside the partition function:
`∫ ξ, ∑ σ, exp (E_s ω (σ, ξ)) dγ_M = ∑ σ, exp (E_eff ω σ)`. -/
lemma integral_sum_exp_interpolating_eq
    {L M : ℕ} {u : ℝ → ℝ} (hu : Measurable u) {B : ℝ} (hB : ∀ x, u x ≤ B)
    (s q r : ℝ) (ω : ((Fin M → Fin L → ℝ) × (Fin M → ℝ)) × (Fin L → ℝ)) :
    ∫ x : (Fin L → ℤˣ) × (Fin M → ℝ), Real.exp ((∑ k : Fin M, u (Real.sqrt s *
          ((Real.sqrt (L : ℕ))⁻¹ * ∑ i, ω.1.1 k i * ((x.1 i : ℤ) : ℝ)) +
        Real.sqrt (1 - s) * (Real.sqrt q * ω.1.2 k + Real.sqrt (1 - q) * x.2 k))) +
      ∑ i : Fin L, ((x.1 i : ℤ) : ℝ) * Real.sqrt (1 - s) * ω.2 i * Real.sqrt r)
      ∂(Measure.count.prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)) =
      ∑ τ : Fin L → ℤˣ, Real.exp (interpSpinEnergy u s q r ω τ) := by
  have hi := integrable_exp_of_ae_le (μ := (Measure.count : Measure (Fin L → ℤˣ)).prod
    (Measure.pi fun _ : Fin M => gaussianReal 0 1))
    (measurable_interpEnergy_slice hu s q r ω).aemeasurable
    (ae_of_all _ (interpEnergy_le hB s q r ω))
  rw [integral_prod _ hi, integral_fintype Integrable.of_finite]
  simp only [Measure.real, Measure.count_singleton, ENNReal.toReal_one, one_smul]
  refine Finset.sum_congr rfl fun τ _ => ?_
  simp only [interpSpinEnergy_def, Real.exp_add, Real.exp_sum]
  rw [integral_mul_const, mul_comm,
    integral_fintype_prod_eq_prod (μ := fun _ : Fin M => gaussianReal 0 1)
      (fun k ξ => Real.exp (u (Real.sqrt s *
          ((Real.sqrt (L : ℕ))⁻¹ * ∑ i, ω.1.1 k i * ((τ i : ℤ) : ℝ)) +
        Real.sqrt (1 - s) * (Real.sqrt q * ω.1.2 k + Real.sqrt (1 - q) * ξ))))]
  refine congrArg _ (Finset.prod_congr rfl fun k _ => (Real.exp_log ?_).symm)
  exact integral_exp_pos_of_ae_le (hu.comp (by fun_prop)).aemeasurable
    (ae_of_all _ fun _ => hB _)

/-- **Continuity of the `s`-interpolating pressure `p_{N+1, M, s}(u)` on `[0, 1]`.** -/
theorem continuousOn_interpolating_pressure
    {N M : ℕ} {u : ℝ → ℝ} (hu : Continuous u) {B : ℝ} (hB : ∀ x, |u x| ≤ B) (q r : ℝ) :
    ContinuousOn (fun s => p[N, M, u, q, r](s)) (Icc (0 : ℝ) 1) :=
  interpPressure_sum_comp_eq N M u q r ▸
    continuousOn_interpPressure N M (by fun_prop) (abs_sum_comp_apply_le hB) q r

/-- At the right endpoint the log partition depends only on the original Gaussian disorder. -/
lemma log_interpPartition_one_eq
    {N M : ℕ} {u : ℝ → ℝ} (hu : Measurable u) {B : ℝ} (hB : ∀ x, u x ≤ B)
    (q r : ℝ) (ω : InterpDisorder N M) :
    Real.log Z[N, M, u, q, r](1, ω) =
      Real.log (∑ τ : Fin (N + 1) → ℤˣ,
        Real.exp (∑ k : Fin M,
          u ((Real.sqrt (N + 1 : ℕ))⁻¹ * ∑ i, ω.1.1 k i * ((τ i : ℤ) : ℝ)))) := by
  refine (congrArg Real.log (integral_sum_exp_interpolating_eq hu hB 1 q r ω)).trans ?_
  simp [interpSpinEnergy_def]

/-- **Endpoint `s = 1`:** `p_{N+1, M, 1}(u)` equals the Section 2.1 perceptron pressure
`p_{N+1, M}(u)`. -/
theorem interpolating_pressure_one_eq
    {N M : ℕ} {u : ℝ → ℝ} (hu : Measurable u) {B : ℝ} (hB : ∀ x, u x ≤ B) (q r : ℝ) :
    p[N, M, u, q, r](1) =
      ((N : ℝ) + 1)⁻¹ * ∫ g : Fin M → Fin (N + 1) → ℝ,
        Real.log (∑ τ : Fin (N + 1) → ℤˣ,
          Real.exp (∑ k : Fin M, u ((Real.sqrt (N + 1 : ℕ))⁻¹ * ∑ i, g k i * ((τ i : ℤ) : ℝ))))
        ∂(Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1) := by
  simp_rw [log_interpPartition_one_eq hu hB q r]
  congr 1
  rw [interpDisorderLaw_def,
    integral_prod_fun_fst_of_isProbabilityMeasure _ _ fun gz : (Fin M → Fin (N + 1) → ℝ) ×
      (Fin M → ℝ) => Real.log (∑ τ : Fin (N + 1) → ℤˣ, Real.exp (∑ k : Fin M,
        u ((Real.sqrt (N + 1 : ℕ))⁻¹ * ∑ i, gz.1 k i * ((τ i : ℤ) : ℝ)))),
    integral_prod_fun_fst_of_isProbabilityMeasure _ _ fun g : Fin M → Fin (N + 1) → ℝ =>
      Real.log (∑ τ : Fin (N + 1) → ℤˣ, Real.exp (∑ k : Fin M,
        u ((Real.sqrt (N + 1 : ℕ))⁻¹ * ∑ i, g k i * ((τ i : ℤ) : ℝ))))]

/-- At zero interpolation time, the log partition is the sum of the spin-field
and constraint contributions. -/
lemma log_interpPartition_zero_eq
    {N M : ℕ} {u : ℝ → ℝ} (hu : Measurable u) {B : ℝ} (hB : ∀ x, u x ≤ B)
    (q r : ℝ) (ω : InterpDisorder N M) :
    Real.log Z[N, M, u, q, r](0, ω) =
      (((N : ℝ) + 1) * Real.log 2 +
          ∑ i : Fin (N + 1), Real.log (Real.cosh (ω.2 i * Real.sqrt r))) +
        ∑ k : Fin M, Real.log (∫ ξ : ℝ,
          Real.exp (u (Real.sqrt q * ω.1.2 k + Real.sqrt (1 - q) * ξ)) ∂gaussianReal 0 1) := by
  refine (congrArg Real.log (integral_sum_exp_interpolating_eq hu hB 0 q r ω)).trans ?_
  simp only [interpSpinEnergy_def, Real.exp_add, Real.sqrt_zero, zero_mul, zero_add, sub_zero,
    Real.sqrt_one, one_mul, mul_one, mul_assoc]
  have hsum_pos : 0 < ∑ τ : Fin (N + 1) → ℤˣ,
      Real.exp (∑ i : Fin (N + 1), ((τ i : ℤ) : ℝ) * (ω.2 i * Real.sqrt r)) :=
    Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty
  have hspin := log_decoupled_partition_function_eq fun i : Fin (N + 1) => ω.2 i * Real.sqrt r
  simp only [Fintype.card_fin, Nat.cast_add, Nat.cast_one] at hspin
  rw [← Finset.sum_mul, Real.log_mul hsum_pos.ne' (Real.exp_pos _).ne', Real.log_exp, hspin]

/-- **Endpoint `s = 0`:** the spins decouple into i.i.d. local fields `z'_i √r` and the
constraints decouple into `M` i.i.d. copies of `log 𝔼_ξ exp u(√q z + √(1 - q) ξ)`, giving
`p_{N+1, M, 0}(u) = log 2 + 𝔼 log cosh(z √r) + (M / (N + 1)) 𝔼 log 𝔼_ξ exp u(θ)`. -/
theorem interpolating_pressure_zero_eq
    {N M : ℕ} {u : ℝ → ℝ} (hu : Measurable u) {B : ℝ} (hB : ∀ x, |u x| ≤ B)
    (q r : ℝ) :
    p[N, M, u, q, r](0) =
      Real.log 2 + (∫ z : ℝ, Real.log (Real.cosh (z * Real.sqrt r)) ∂gaussianReal 0 1) +
        ((M : ℝ) / ((N : ℝ) + 1)) *
          ∫ z : ℝ, Real.log (∫ ξ : ℝ,
            Real.exp (u (Real.sqrt q * z + Real.sqrt (1 - q) * ξ)) ∂gaussianReal 0 1)
          ∂gaussianReal 0 1 := by
  have hfac := integral_log_integral_exp_sum_pi (ι := Fin M) (gaussianReal 0 1) (gaussianReal 0 1)
    (f := fun a b => u (Real.sqrt q * a + Real.sqrt (1 - q) * b)) (B := B)
    (hu.comp (by fun_prop)) (fun a b => hB _)
  rw [Fintype.card_fin] at hfac
  have h := interpPressure_zero (N := N) (V := fun S : Fin M → ℝ => ∑ k, u (S k))
    (Finset.measurable_sum _ fun k _ => hu.comp (measurable_pi_apply k))
    (abs_sum_comp_apply_le hB) q r
  rw [interpPressure_sum_comp_eq, hfac] at h
  refine h.trans ?_
  ring

end PressureAndEndpoints

section DerivativeAndIBP

/-- Measurability and disorder-envelope bound for the `s`-interpolating log-partition function
`log ∫ exp (E_s s ω x) dμ_s` when `0 ≤ s`. -/
lemma measurable_and_abs_log_interpPartition_le
    {N M : ℕ} {u : ℝ → ℝ} (hu : Measurable u) {B : ℝ} (hB : ∀ x, |u x| ≤ B)
    (q r : ℝ) {s : ℝ} (hs0 : 0 ≤ s) :
    (Measurable fun ω => Real.log Z[N, M, u, q, r](s, ω)) ∧ ∀ ω, |Real.log Z[N, M, u, q, r](s, ω)| ≤
      ((N : ℝ) + 1) * Real.log 2 + M * B + ∑ i : Fin (N + 1), |ω.2 i| * Real.sqrt r := by
  have hV : Measurable fun S : Fin M → ℝ => ∑ k, u (S k) :=
    Finset.measurable_sum _ fun k _ => hu.comp (measurable_pi_apply k)
  refine ⟨Real.measurable_log.comp (Real.measurable_exp.comp
    (measurable_interpEnergy_uncurry N M hV q r s)
    ).stronglyMeasurable.integral_prod_right'.measurable, fun ω => ?_⟩
  have h := abs_log_integral_exp_interpEnergy_le N M hV (abs_sum_comp_apply_le hB) q r hs0 ω
  have hcard : (interpBase N M).real Set.univ = 2 ^ (N + 1) := by
    rw [measureReal_def, interpBase_def, ← Set.univ_prod_univ, Measure.prod_prod]
    simp
  rw [hcard, abs_of_nonneg (Real.log_nonneg (one_le_pow₀ one_le_two)), Real.log_pow] at h
  push_cast at h
  rw [add_assoc]
  exact h

/-- **Differentiation of the `s`-interpolating pressure (Eq. (2.81)):**
for `s ∈ (0, 1)`, `d/ds p_{N+1, M, s}(u) = (N + 1)⁻¹ * ν_s(∂_s(-H_{M, N+1, s}))`. -/
theorem hasDerivAt_interpolating_pressure
    {N M : ℕ} {u : ℝ → ℝ} (hu : Differentiable ℝ u)
    {B D₁ : ℝ} (hB : ∀ x, |u x| ≤ B) (hD₁ : ∀ x, |deriv u x| ≤ D₁)
    (q r : ℝ) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun s' => p[N, M, u, q, r](s'))
      (((N : ℝ) + 1)⁻¹ * ∫ ω, ∫ x,
        (∑ k, deriv u (interpField N M q s ω x k) * interpFieldDeriv N M q s ω x k -
          (2 * √(1 - s))⁻¹ * ∑ i, ((x.1 i : ℤ) : ℝ) * ω.2 i * √r)
        ∂μ[N, M, u, q, r](s, ω) ∂interpDisorderLaw N M) s := by
  have h := hasDerivAt_interpPressure_eq N M (V' := fun k S => deriv u (S k))
    (hasFDerivAt_sum_comp_apply hu) (abs_sum_comp_apply_le hB) (fun k S => hD₁ (S k)) q r hs
  rw [interpPressure_sum_comp_eq, one_div] at h
  exact h

/-- **Gaussian IBP on the external field `z'_i` (`r ≥ 0`, `s < 1`):**
`(N + 1)⁻¹ ν_s((2 √(1 - s))⁻¹ ∑ᵢ σᵢ z'ᵢ √r) = (r / 2)(1 - ν_s(R_{1,2}))`. -/
theorem integral_interpolating_external_field_ibp
    {N M : ℕ} {u : ℝ → ℝ} (hu : Measurable u) {B : ℝ} (hB : ∀ x, u x ≤ B)
    (q : ℝ) {r : ℝ} (hr0 : 0 ≤ r) {s : ℝ} (hs1 : s < 1) :
    1 / ((N : ℝ) + 1) * ∫ ω, ∫ x, (2 * √(1 - s))⁻¹ * ∑ i, ((x.1 i : ℤ) : ℝ) * ω.2 i * √r
        ∂μ[N, M, u, q, r](s, ω) ∂interpDisorderLaw N M =
      r / 2 * (1 - ∫ ω, ∫ σ : Fin 2 → InterpState N M,
        (∑ i, (((σ 0).1 i : ℤ) : ℝ) * (((σ 1).1 i : ℤ) : ℝ)) / ((N : ℝ) + 1)
        ∂(Measure.pi fun _ : Fin 2 => μ[N, M, u, q, r](s, ω)) ∂interpDisorderLaw N M) :=
  integral_interp_external_field_ibp N M
    (Finset.measurable_sum _ fun k _ => hu.comp (measurable_pi_apply k))
    (B := M * B) (fun S => (Finset.sum_le_sum fun k _ => hB (S k)).trans_eq (by simp)) q hr0 hs1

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
    MeasurePreserving (interpConstraintDisorderSwap (L := L) k₁ k₂) ℙ[M, L] ℙ[M, L] :=
  ((measurePreserving_pi_comp_injective _ (Equiv.injective _)).prod
    (measurePreserving_pi_comp_injective _ (Equiv.injective _))).prod (MeasurePreserving.id _)

lemma measurePreserving_interpConstraintStateSwap {L M : ℕ} (k₁ k₂ : Fin M) :
    MeasurePreserving ⇑(interpConstraintStateSwap (L := L) k₁ k₂)
      (Measure.count.prod (Measure.pi fun _ : Fin M => gaussianReal 0 1))
      (Measure.count.prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)) :=
  (MeasurePreserving.id _).prod (measurePreserving_pi_comp_injective _ (Equiv.injective _))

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
    MeasurePreserving
      (fun ω : ((Fin (M + 1) → Fin L → ℝ) × (Fin (M + 1) → ℝ)) × (Fin L → ℝ) =>
        (((Fin.init ω.1.1, Fin.init ω.1.2), ω.2),
          (Sum.elim (ω.1.1 (Fin.last M)) (fun _ : Unit => ω.1.2 (Fin.last M)) :
            (Fin L ⊕ Unit) → ℝ)))
      ℙ[M + 1, L] (Measure.prod ℙ[M, L] (Measure.pi fun _ : Fin L ⊕ Unit => gaussianReal 0 1)) :=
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
    have hsq_L : (Real.sqrt (N + 1 : ℕ))⁻¹ * (Real.sqrt (N + 1 : ℕ))⁻¹ = ((N : ℝ) + 1)⁻¹ := by
      rw [Real.inv_sqrt_mul_self (Nat.cast_nonneg _)]; push_cast; rfl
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
    have hself : (((N : ℝ) + 1)⁻¹ * ∑ i : Fin (N + 1), ((τ i : ℤ) : ℝ) * ((τ i : ℤ) : ℝ)) = 1 :=
      inv_mul_units_dotProduct_self (by simp) (by positivity) τ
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
    ∫ w, ∫ σ : Unit → α × (K_aux → ℝ),
        1 * (W_sh (π (σ ()).1) ⬝ᵥ w + W_aux (π (σ ()).1) ⬝ᵥ (σ ()).2) *
          (∏ r_u : Unit, deriv u (α_sh (π (σ r_u).1) ⬝ᵥ w + α_aux (π (σ r_u).1) ⬝ᵥ (σ r_u).2))
        ∂(Measure.pi fun _ : Unit => (μ₀.prod γ[K_aux]).tilted
          (fun y => u (α_sh (π y.1) ⬝ᵥ w + α_aux (π y.1) ⬝ᵥ y.2))) ∂γ[K_sh] =
      -(1 / 2) * ∫ w, ∫ σ : Option Unit → α × (K_aux → ℝ),
        c (π (σ (some ())).1) (π (σ none).1) *
          deriv u (α_sh (π (σ (some ())).1) ⬝ᵥ w + α_aux (π (σ (some ())).1) ⬝ᵥ (σ (some ())).2) *
          deriv u (α_sh (π (σ none).1) ⬝ᵥ w + α_aux (π (σ none).1) ⬝ᵥ (σ none).2)
        ∂(Measure.pi fun _ : Option Unit => (μ₀.prod γ[K_aux]).tilted
          (fun y => u (α_sh (π y.1) ⬝ᵥ w + α_aux (π y.1) ⬝ᵥ y.2))) ∂γ[K_sh] := by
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
        ∂(Measure.pi fun _ : Unit => (μ₀.prod γ[K_aux]).tilted
          (fun q_1 => u (α_sh (π q_1.1) ⬝ᵥ w + α_aux (π q_1.1) ⬝ᵥ q_1.2))) ∂γ[K_sh]) = 0 := by
    rw [show (Finset.univ : Finset Unit) = {()} from rfl, Finset.sum_singleton]
    refine (integral_congr_ae (g := fun _ => (0 : ℝ)) (ae_of_all _ fun w => ?_)).trans
      (integral_zero _ ℝ)
    refine (integral_congr_ae (g := fun _ => (0 : ℝ)) (ae_of_all _ fun σ => ?_)).trans
      (integral_zero _ ℝ)
    dsimp only
    simp only [↓reduceIte, hcov_diag (π (σ ()).1)]
    ring
  have hcard : (Fintype.card Unit : ℝ) = 1 := by simp
  rw [hdiag_zero, zero_sub, hcard, one_mul]
  symm
  rw [neg_mul, ← integral_const_mul, neg_inj]
  refine integral_congr_ae (ae_of_all _ fun w => ?_)
  dsimp only
  rw [← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun σ => ?_)
  dsimp only
  simp only [Finset.univ_unique, Finset.prod_singleton, hcov_sh]
  ring

/-- **Gaussian IBP on a single `s`-interpolating constraint field (Eq. (2.82)):**
for `s ∈ (0, 1)`, `q ∈ [0, 1]`, and any constraint `k : Fin M`,
`ν_s(S'_{k, s} u'(S_{k, s})) = - (1 / 2) ν_s((R_{1,2} - q) u'(S^1_{k, s}) u'(S^2_{k, s}))`. -/
theorem integral_interpolating_field_deriv_ibp
    {N M : ℕ} {u : ℝ → ℝ} {B D₁ D₂ : ℝ} (hu : SmartPathPotential₂ u B D₁ D₂)
    {q : ℝ} (hq : q ∈ Icc (0 : ℝ) 1) (r : ℝ) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (k : Fin M) :
    ∫ ω, ∫ x, interpFieldDeriv N M q s ω x k * deriv u (interpField N M q s ω x k)
        ∂μ[N, M, u, q, r](s, ω) ∂interpDisorderLaw N M =
      -(1 / 2) * ∫ ω, ∫ σ : Fin 2 → InterpState N M,
        ((∑ i, (((σ 0).1 i : ℤ) : ℝ) * (((σ 1).1 i : ℤ) : ℝ)) / ((N : ℝ) + 1) - q) *
          deriv u (interpField N M q s ω (σ 0) k) * deriv u (interpField N M q s ω (σ 1) k)
        ∂(Measure.pi fun _ : Fin 2 => μ[N, M, u, q, r](s, ω)) ∂interpDisorderLaw N M :=
  integral_interp_fieldDeriv_ibp (hu.toField (M := M)) hq r hs k

/-- **Regrouped derivative formula for the `s`-interpolating pressure (Eq. (2.83)):**
for `s ∈ (0, 1)`, `q ∈ [0, 1]`, `r ≥ 0`, and `u` satisfying `SmartPathPotential₂`,
`d/ds p_{N+1, M, s}(u) = -(r / 2)(1 - q)`
`- (1 / 2) ν_s((R_{1,2} - q)((N + 1)⁻¹ ∑ₖ u'(S¹_{k,s}) u'(S²_{k,s}) - r))`. -/
theorem hasDerivAt_interpolating_pressure_regrouped
    {N M : ℕ} {u : ℝ → ℝ} {B D₁ D₂ : ℝ} (hu : SmartPathPotential₂ u B D₁ D₂)
    {q : ℝ} (hq : q ∈ Icc (0 : ℝ) 1) {r : ℝ} (hr0 : 0 ≤ r) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun s' => p[N, M, u, q, r](s'))
      (-(r / 2) * (1 - q) -
        (1 / 2) * ∫ ω, RT[N, M, u, q, r](s, ω) ∂interpDisorderLaw N M) s := by
  have h := hasDerivAt_interpPressure_of_field (N := N) (hu.toField (M := M)) hq hr0 hs
  rw [interpPressure_sum_comp_eq] at h
  simp only [div_eq_inv_mul, mul_one] at h ⊢
  exact h

end DerivativeAndIBP

end SpinGlasses
