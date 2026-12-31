/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Algebra.Order.Ring.AbsMul
import LeanMachineLearning.ForMathlib.MeasureTheory.Constructions.PiUnique
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.TiltedZeroTemperature
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Tilted.QuadraticTilt
import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaAverageContinuity
public import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaProduct
import LeanMachineLearning.ForMathlib.Analysis.Normed.Group.PolyGrowth
import LeanMachineLearning.ForMathlib.MeasureTheory.Function.AEStronglyMeasurableDeriv
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.BoundedTilted
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.TiltedPi
import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
import Statlib.ForMathlib.MeasureTheory.Constructions.Pi

/-!
# Replica averages under a confined energy

The space is a finite-dimensional real normed space with an additive Haar measure `μ`. The energies
are bounded by `A + B ‖x‖ - κ ‖x‖²` with `κ > 0`, so the Gibbs densities relative to `μ` have
Gaussian tails. Observables and energy derivatives may grow polynomially
in each replica, which covers the unbounded spins of continuous spin glass models.

## Main statements

* `MeasureTheory.memLp_of_poly_bound_of_confining`,
  `MeasureTheory.memLp_pi_tilted_of_confining`: observables of polynomial growth have finite
  moments of every order, for one replica and for finitely many.
* `MeasureTheory.exists_integral_one_add_norm_pow_tilted_le`: a moment bound which is polynomial
  in the linear growth of the energy and in its lower bound on the unit ball.
* `MeasureTheory.integrable_pi_mul_exp_of_confining`: integrability of replica observables of
  polynomial growth against the product weight; `MeasureTheory.integrable_pi_exp_smul_of_confining`
  for observables valued in a normed space.
* The deterministic polynomial-growth bounds used here (`norm_sum_le_mul_prod_one_add_norm_pow`,
  `exp_sum_le_prod_of_confining`, …) are in `ForMathlib/Analysis/Normed/Group/PolyGrowth.lean`.
* `MeasureTheory.continuousOn_integral_pi_tilted_of_confining`: continuity of a replica average in a
  parameter of the energy and of the observable.
* `MeasureTheory.hasDerivAt_integral_pi_tilted_of_confining`: the derivative of a replica average
  whose energy and observable depend on a parameter, and its replica-difference form
  `MeasureTheory.hasDerivAt_integral_pi_tilted_of_confining_replicaDiff`;
  `MeasureTheory.hasDerivAt_integral_tilted_of_confining` is the case of one replica and a fixed
  observable.
* `hasDerivAt_integral_tilted_sum_comp_inner_line`: differentiation of `⟨F⟩` along a line of the
  vectors defining the density proportional to `exp (∑ k, u ⟪v k, σ⟫ - V σ - κ ‖σ‖² + ⟪a, σ⟫)`.
-/

@[expose] public section

open MeasureTheory Filter
open scoped Topology NNReal ENNReal

namespace MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] {R : Type*} [Fintype R]

/-- Replica observables of polynomial growth, valued in any real normed space, are integrable
against the confined product weight. -/
theorem integrable_pi_exp_smul_of_confining {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {κ : ℝ} (hκ : 0 < κ) {e : E → ℝ} (he : AEStronglyMeasurable e μ)
    {A B : ℝ} (hconf : ∀ x, e x ≤ A + B * ‖x‖ - κ * ‖x‖ ^ 2) {Ψ : (R → E) → V}
    (hΨ : AEStronglyMeasurable Ψ (Measure.pi fun _ : R => μ)) {C : ℝ} {m : ℕ}
    (hΨb : ∀ σ, ‖Ψ σ‖ ≤ C * ∏ i, (1 + ‖σ i‖) ^ m) :
    Integrable (fun σ => Real.exp (∑ i, e (σ i)) • Ψ σ) (Measure.pi fun _ : R => μ) := by
  have hprod : Integrable (fun σ : R → E => ∏ i,
      Real.exp A * ((1 + ‖σ i‖) ^ m * Real.exp (B * ‖σ i‖ - κ * ‖σ i‖ ^ 2)))
      (Measure.pi fun _ : R => μ) :=
    Integrable.fintype_prod (f := fun _ : R => fun x : E =>
      Real.exp A * ((1 + ‖x‖) ^ m * Real.exp (B * ‖x‖ - κ * ‖x‖ ^ 2)))
      fun _ => (integrable_one_add_norm_pow_mul_exp (μ := μ) hκ B m).const_mul _
  have hsum : AEStronglyMeasurable (fun σ : R → E => ∑ i, e (σ i)) (Measure.pi fun _ : R => μ) :=
    Finset.aestronglyMeasurable_fun_sum _ fun i _ =>
      he.comp_quasiMeasurePreserving (Measure.quasiMeasurePreserving_eval _ i)
  exact (hprod.const_mul C).mono'
    ((Real.continuous_exp.comp_aestronglyMeasurable hsum).smul hΨ)
    (ae_of_all _ fun σ => norm_exp_sum_smul_le_of_confining hconf (hΨb σ))

/-- Replica observables of polynomial growth are integrable against the confined product
weight. -/
theorem integrable_pi_mul_exp_of_confining {κ : ℝ} (hκ : 0 < κ) {e : E → ℝ}
    (he : AEStronglyMeasurable e μ) {A B : ℝ} (hconf : ∀ x, e x ≤ A + B * ‖x‖ - κ * ‖x‖ ^ 2)
    {Ψ : (R → E) → ℝ} (hΨ : AEStronglyMeasurable Ψ (Measure.pi fun _ : R => μ)) {C : ℝ} {m : ℕ}
    (hΨb : ∀ σ, |Ψ σ| ≤ C * ∏ i, (1 + ‖σ i‖) ^ m) :
    Integrable (fun σ => Ψ σ * Real.exp (∑ i, e (σ i))) (Measure.pi fun _ : R => μ) := by
  simpa only [smul_eq_mul, mul_comm (Real.exp _)] using
    integrable_pi_exp_smul_of_confining (μ := μ) hκ he hconf hΨ hΨb

/-- The Gibbs weight of a confined energy is integrable. -/
theorem integrable_exp_of_confining {κ : ℝ} (hκ : 0 < κ) {e : E → ℝ}
    (he : AEStronglyMeasurable e μ) {A B : ℝ} (hconf : ∀ x, e x ≤ A + B * ‖x‖ - κ * ‖x‖ ^ 2) :
    Integrable (fun x => Real.exp (e x)) μ := by
  refine ((integrable_one_add_norm_pow_mul_exp (μ := μ) hκ B 0).const_mul
    (Real.exp A)).mono' (Real.continuous_exp.comp_aestronglyMeasurable he)
    (ae_of_all _ fun x => ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, pow_zero, one_mul, ← Real.exp_add]
  exact Real.exp_le_exp.2 ((hconf x).trans_eq (add_sub_assoc _ _ _))

/-- Under the Gibbs measure of an energy `e x ≤ A + B ‖x‖ - κ ‖x‖²`, the exponential moment
`exp (a ‖x‖²)` is finite for every `a < κ`. -/
theorem integrable_exp_mul_sq_norm_tilted_of_confining {κ a : ℝ} (hκ : 0 < κ) (ha : a < κ)
    {e : E → ℝ} (he : AEStronglyMeasurable e μ) {A B : ℝ}
    (hconf : ∀ x, e x ≤ A + B * ‖x‖ - κ * ‖x‖ ^ 2) :
    Integrable (fun x => Real.exp (a * ‖x‖ ^ 2)) (μ.tilted e) := by
  rw [integrable_tilted_iff (integrable_exp_of_confining hκ he hconf)]
  refine (integrable_exp_of_confining (sub_pos.2 ha)
    (he.add ((measurable_norm.pow_const 2).const_mul a).aestronglyMeasurable) (A := A) (B := B)
    fun x => ?_).congr (ae_of_all _ fun x => (Real.exp_add _ _).trans (smul_eq_mul _ _).symm)
  rw [Pi.add_apply]
  linarith only [hconf x]

/-- Under the Gibbs measure of a confined energy, observables of polynomial growth have finite
moments of every order. -/
theorem memLp_of_poly_bound_of_confining {F : Type*} [NormedAddCommGroup F] {κ : ℝ} (hκ : 0 < κ)
    {e : E → ℝ} (he : AEStronglyMeasurable e μ) {A B : ℝ}
    (hconf : ∀ x, e x ≤ A + B * ‖x‖ - κ * ‖x‖ ^ 2) {f : E → F}
    (hf : AEStronglyMeasurable f μ) {C : ℝ} {m : ℕ} (hfb : ∀ x, ‖f x‖ ≤ C * (1 + ‖x‖) ^ m)
    (p : ℝ≥0) : MemLp f p (μ.tilted e) := by
  have hexp := integrable_exp_of_confining (μ := μ) hκ he hconf
  have : IsProbabilityMeasure (μ.tilted e) := isProbabilityMeasure_tilted hexp
  have hfm : AEStronglyMeasurable f (μ.tilted e) :=
    hf.mono_ac (tilted_absolutelyContinuous _ _)
  obtain ⟨k, hk⟩ := exists_nat_ge p
  have hpk : (p : ℝ≥0∞) ≤ ((k + 1 : ℕ) : ℝ≥0∞) := by
    exact_mod_cast hk.trans (Nat.cast_le.2 k.le_succ)
  refine MemLp.mono_exponent ?_ hpk
  refine (integrable_norm_rpow_iff hfm (by simp) (ENNReal.natCast_ne_top _)).1 ?_
  simp only [ENNReal.toReal_natCast, Real.rpow_natCast]
  rw [integrable_tilted_iff hexp]
  refine ((integrable_one_add_norm_pow_mul_exp (μ := μ) hκ B (m * (k + 1))).const_mul
    (Real.exp A * C ^ (k + 1))).mono'
    ((Real.continuous_exp.comp_aestronglyMeasurable he).smul (hf.norm.pow _))
    (ae_of_all _ fun x => ?_)
  rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, norm_pow, norm_norm]
  have h1 : Real.exp (e x) ≤ Real.exp A * Real.exp (B * ‖x‖ - κ * ‖x‖ ^ 2) := by
    rw [← Real.exp_add, Real.exp_le_exp, ← add_sub_assoc]
    exact hconf x
  refine (mul_le_mul h1 (pow_le_pow_left₀ (norm_nonneg _) (hfb x) (k + 1)) (by positivity)
    (by positivity)).trans_eq ?_
  rw [mul_pow, ← pow_mul]
  ring

/-- A quadratic confinement absorbs a linear term and a constant at a large radius. -/
private lemma mul_sub_mul_sq_le_of_large {κ B c r : ℝ} (hκ : 0 < κ) (hB : 0 ≤ B) (hc : 0 ≤ c)
    (hr : (3 + 3 / κ) * (1 + B + c) < 1 + r) :
    B * r - κ * r ^ 2 ≤ -c + (0 * r - κ / 4 * r ^ 2) := by
  have h0 : (3 + 3 / κ) * (1 + B + c) = 3 + 3 * B + 3 * c + 3 / κ + 3 * (B / κ) + 3 * (c / κ) := by
    ring
  have hi : 0 < 3 / κ := by positivity
  have hBκ := div_nonneg hB hκ.le
  have hcκ := div_nonneg hc hκ.le
  have h1 : 2 * B ≤ κ * r := by
    have : 2 * B / κ ≤ r := by rw [mul_div_assoc]; linarith
    rwa [div_le_iff₀' hκ] at this
  have h2 : 4 * c ≤ κ * r ^ 2 := by
    have h4 : 4 * (c / κ) ≤ r ^ 2 := le_trans (by linarith [sq_nonneg (c / κ - 1)])
      (pow_le_pow_left₀ (by positivity) (by linarith : 1 + c / κ ≤ r) 2)
    rwa [mul_div_assoc', div_le_iff₀' hκ] at h4
  have h3 := mul_le_mul_of_nonneg_right h1 (by linarith : 0 ≤ r)
  linarith

/-- **Polynomial moments of a confined Gibbs measure.** For `κ > 0` and `k : ℕ` there is a
constant `K` such that, for every energy with `e x ≤ B ‖x‖ - κ ‖x‖²` everywhere and `-c ≤ e x`
on the unit ball, the Gibbs measure of `e` satisfies `⟨(1 + ‖x‖)^k⟩ ≤ K (1 + B + c)^k`. The
bound is polynomial in `B` and `c`, which keeps it integrable against Gaussian disorder. -/
theorem exists_integral_one_add_norm_pow_tilted_le (μ : Measure E) [μ.IsAddHaarMeasure] {κ : ℝ}
    (hκ : 0 < κ) (k : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (e : E → ℝ), Measurable e → ∀ B c : ℝ, 0 ≤ B → 0 ≤ c →
      (∀ x, e x ≤ B * ‖x‖ - κ * ‖x‖ ^ 2) → (∀ x, ‖x‖ ≤ 1 → -c ≤ e x) →
      ∫ x, (1 + ‖x‖) ^ k ∂(μ.tilted e) ≤ K * (1 + B + c) ^ k := by
  set V : ℝ := μ.real (Metric.closedBall (0 : E) 1) with hV
  have hV0 : 0 < V := ENNReal.toReal_pos
    (Metric.measure_closedBall_pos μ (0 : E) one_pos).ne' measure_closedBall_lt_top.ne
  set I : ℝ := ∫ x : E, (1 + ‖x‖) ^ k * Real.exp (0 * ‖x‖ - κ / 4 * ‖x‖ ^ 2) ∂μ with hI
  have hI0 : 0 ≤ I := integral_nonneg fun x => by positivity
  refine ⟨(3 + 3 / κ) ^ k + I / V, by positivity, fun e he B c hB hc hup hlow => ?_⟩
  have hZi := integrable_exp_of_confining (μ := μ) (A := 0) (B := B) hκ he.aestronglyMeasurable
    (by simpa using hup)
  set Z : ℝ := ∫ x, Real.exp (e x) ∂μ with hZ
  have hZ0 : 0 < Z := integral_exp_pos hZi
  have hZlow : V * Real.exp (-c) ≤ Z := measureReal_mul_exp_le_integral_exp hZi
    measurableSet_closedBall measure_closedBall_lt_top.ne fun x hx => hlow x (by simpa using hx)
  set T : ℝ := (3 + 3 / κ) * (1 + B + c) with hT
  -- outside a ball of radius about `T` the weight is small compared with the normalizer
  have hpt (x : E) : (1 + ‖x‖) ^ k * Real.exp (e x) ≤ T ^ k * Real.exp (e x) +
      Real.exp (-c) * ((1 + ‖x‖) ^ k * Real.exp (0 * ‖x‖ - κ / 4 * ‖x‖ ^ 2)) := by
    rcases le_or_gt (1 + ‖x‖) T with hx | hx
    · exact le_add_of_le_of_nonneg (by gcongr) (by positivity)
    refine le_add_of_nonneg_of_le (by positivity) ?_
    rw [mul_left_comm, ← Real.exp_add]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ((hup x).trans
      (mul_sub_mul_sq_le_of_large hκ hB hc hx))) (by positivity)
  have hIi : Integrable (fun x : E => (1 + ‖x‖) ^ k * Real.exp (0 * ‖x‖ - κ / 4 * ‖x‖ ^ 2)) μ :=
    integrable_one_add_norm_pow_mul_exp (by positivity) 0 k
  have hNi : Integrable (fun x : E => (1 + ‖x‖) ^ k * Real.exp (e x)) μ := by
    refine (integrable_one_add_norm_pow_mul_exp (μ := μ) hκ B k).mono'
      ((by fun_prop : Measurable fun x : E => (1 + ‖x‖) ^ k).mul he.exp).aestronglyMeasurable
      (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (hup x)) (by positivity)
  have hnum : ∫ x, (1 + ‖x‖) ^ k * Real.exp (e x) ∂μ ≤ T ^ k * Z + Real.exp (-c) * I := by
    refine (integral_mono hNi ((hZi.const_mul _).add (hIi.const_mul _)) hpt).trans_eq ?_
    simp only [Pi.add_apply]
    rw [integral_add (hZi.const_mul _) (hIi.const_mul _), integral_const_mul, integral_const_mul]
  have htail : Real.exp (-c) * I ≤ I / V * Z := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hV0]
    exact (by ring : _ = I * (V * Real.exp (-c))).trans_le (mul_le_mul_of_nonneg_left hZlow hI0)
  have h1 : I / V ≤ I / V * (1 + B + c) ^ k :=
    le_mul_of_one_le_right (div_nonneg hI0 hV0.le) (one_le_pow₀ (by linarith))
  rw [integral_tilted_eq_div e fun x => (1 + ‖x‖) ^ k, ← hZ, div_le_iff₀ hZ0]
  calc _ ≤ T ^ k * Z + I / V * (1 + B + c) ^ k * Z := hnum.trans
        (add_le_add_right (htail.trans (mul_le_mul_of_nonneg_right h1 hZ0.le)) _)
    _ = _ := by rw [hT, mul_pow, add_mul, add_mul]

/-- Replica observables of polynomial growth, with values in a normed space, are integrable for
the replicated Gibbs measure of a confined energy. -/
theorem integrable_pi_tilted_of_confining {F : Type*} [NormedAddCommGroup F] {κ : ℝ}
    (hκ : 0 < κ) {e : E → ℝ} (he : AEStronglyMeasurable e μ) {A B : ℝ}
    (hconf : ∀ x, e x ≤ A + B * ‖x‖ - κ * ‖x‖ ^ 2) {Ψ : (R → E) → F}
    (hΨ : AEStronglyMeasurable Ψ (Measure.pi fun _ : R => μ)) {C : ℝ} {m : ℕ}
    (hΨb : ∀ σ, ‖Ψ σ‖ ≤ C * ∏ i, (1 + ‖σ i‖) ^ m) :
    Integrable Ψ (Measure.pi fun _ : R => μ.tilted e) := by
  have : IsProbabilityMeasure (μ.tilted e) :=
    isProbabilityMeasure_tilted
      (integrable_exp_of_confining (μ := μ) hκ he hconf)
  have h1 : Integrable (fun x : E => (1 + ‖x‖) ^ m) (μ.tilted e) :=
    (memLp_of_poly_bound_of_confining hκ he hconf (f := fun x : E => (1 + ‖x‖) ^ m)
      (by fun_prop) (C := 1) (m := m)
      (fun x => by rw [Real.norm_of_nonneg (by positivity), one_mul]) 1).integrable (by simp)
  have hΨ' : AEStronglyMeasurable Ψ (Measure.pi fun _ : R => μ.tilted e) := by
    rw [pi_tilted_eq_tilted_pi]
    exact hΨ.mono_ac (tilted_absolutelyContinuous _ _)
  exact ((Integrable.fintype_prod (f := fun _ : R => fun x : E => (1 + ‖x‖) ^ m)
    fun _ => h1).const_mul C).mono' hΨ' (ae_of_all _ hΨb)

/-- Replica observables of polynomial growth have finite moments of every order for the
replicated Gibbs measure of a confined energy. -/
theorem memLp_pi_tilted_of_confining {F : Type*} [NormedAddCommGroup F] {κ : ℝ} (hκ : 0 < κ)
    {e : E → ℝ} (he : AEStronglyMeasurable e μ) {A B : ℝ}
    (hconf : ∀ x, e x ≤ A + B * ‖x‖ - κ * ‖x‖ ^ 2) {Ψ : (R → E) → F}
    (hΨ : AEStronglyMeasurable Ψ (Measure.pi fun _ : R => μ)) {C : ℝ} {m : ℕ}
    (hΨb : ∀ σ, ‖Ψ σ‖ ≤ C * ∏ i, (1 + ‖σ i‖) ^ m) (p : ℝ≥0) :
    MemLp Ψ p (Measure.pi fun _ : R => μ.tilted e) := by
  have : IsProbabilityMeasure (μ.tilted e) :=
    isProbabilityMeasure_tilted
      (integrable_exp_of_confining (μ := μ) hκ he hconf)
  have hΨ' : AEStronglyMeasurable Ψ (Measure.pi fun _ : R => μ.tilted e) := by
    rw [pi_tilted_eq_tilted_pi]
    exact hΨ.mono_ac (tilted_absolutelyContinuous _ _)
  obtain ⟨k, hk⟩ := exists_nat_ge p
  have hpk : (p : ℝ≥0∞) ≤ ((k + 1 : ℕ) : ℝ≥0∞) := by
    exact_mod_cast hk.trans (Nat.cast_le.2 k.le_succ)
  refine MemLp.mono_exponent ?_ hpk
  refine (integrable_norm_rpow_iff hΨ' (by simp) (ENNReal.natCast_ne_top _)).1 ?_
  simp only [ENNReal.toReal_natCast, Real.rpow_natCast]
  refine integrable_pi_tilted_of_confining hκ he hconf (hΨ.norm.pow _) (C := C ^ (k + 1))
    (m := m * (k + 1)) fun σ => ?_
  rw [norm_pow, norm_norm]
  refine (pow_le_pow_left₀ (norm_nonneg _) (hΨb σ) _).trans_eq ?_
  rw [mul_pow, ← Finset.prod_pow]
  exact congrArg _ (Finset.prod_congr rfl fun i _ => (pow_mul _ _ _).symm)

/-- **Continuity of a replica average under a confined energy.** If the energy and the observable
depend continuously on a parameter at every configuration, and the confinement of the energy and
the polynomial growth of the observable are uniform in the parameter, then the replica average is
continuous in the parameter. -/
theorem continuousOn_integral_pi_tilted_of_confining {T V : Type*} [TopologicalSpace T]
    [FirstCountableTopology T] [NormedAddCommGroup V] [NormedSpace ℝ V] {s : Set T} {κ : ℝ}
    (hκ : 0 < κ) {e : T → E → ℝ} (he : ∀ t ∈ s, Measurable (e t)) {A B : ℝ}
    (hconf : ∀ t ∈ s, ∀ x, e t x ≤ A + B * ‖x‖ - κ * ‖x‖ ^ 2)
    (hec : ∀ x, ContinuousOn (fun t => e t x) s) {Ψ : T → (R → E) → V}
    (hΨ : ∀ t ∈ s, AEStronglyMeasurable (Ψ t) (Measure.pi fun _ : R => μ)) {C : ℝ} {m : ℕ}
    (hΨb : ∀ t ∈ s, ∀ σ, ‖Ψ t σ‖ ≤ C * ∏ i, (1 + ‖σ i‖) ^ m)
    (hΨc : ∀ σ, ContinuousOn (fun t => Ψ t σ) s) :
    ContinuousOn (fun t => ∫ σ, Ψ t σ ∂(Measure.pi fun _ : R => μ.tilted (e t))) s := by
  have hw (m : ℕ) : Integrable (fun x : E => Real.exp A *
      ((1 + ‖x‖) ^ m * Real.exp (B * ‖x‖ - κ * ‖x‖ ^ 2))) μ :=
    (integrable_one_add_norm_pow_mul_exp hκ B m).const_mul _
  refine fun t₀ ht₀ => tendsto_integral_pi_tilted_of_dominated (eventually_mem_nhdsWithin.mono
      fun t ht => (he t ht).exp.aestronglyMeasurable) (eventually_mem_nhdsWithin.mono hΨ) (hw 0)
    ((Integrable.fintype_prod fun _ : R => hw m).const_mul C)
    (eventually_mem_nhdsWithin.mono fun t ht => ae_of_all _ fun x => ?_)
    (eventually_mem_nhdsWithin.mono fun t ht => ae_of_all _ fun σ => ?_)
    (ae_of_all _ fun x => hec x t₀ ht₀) (ae_of_all _ fun σ => hΨc σ t₀ ht₀)
  · rw [pow_zero, one_mul, ← Real.exp_add, ← add_sub_assoc]
    exact Real.exp_le_exp.2 (hconf t ht x)
  · simpa only [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le] using
      norm_exp_sum_smul_le_of_confining (hconf t ht) (hΨb t ht σ)

/-- **Differentiation of a replica average under a confined energy.** Let the energies `e r` be
bounded by `A + B ‖x‖ - κ ‖x‖²` with `κ > 0`, uniformly for `r` near `t`, with derivative of
polynomial growth. For a replica observable `Ψ r` which, together with its derivative, grows at
most polynomially in each replica, the derivative of `r ↦ ⟨Ψ r⟩` is
`⟨∂ Ψ⟩ + ⟨Ψ X⟩ - ⟨Ψ⟩ ⟨X⟩`, where `X σ = ∑ i, ∂ e (σ i)`. -/
theorem hasDerivAt_integral_pi_tilted_of_confining {κ : ℝ} (hκ : 0 < κ) {e e' : ℝ → E → ℝ}
    {t : ℝ} {s : Set ℝ} (hs : s ∈ 𝓝 t) (he : ∀ r ∈ s, Measurable (e r))
    {A B L : ℝ} {n : ℕ}
    (hconf : ∀ r ∈ s, ∀ x, e r x ≤ A + B * ‖x‖ - κ * ‖x‖ ^ 2)
    (he'b : ∀ r ∈ s, ∀ x, |e' r x| ≤ L * (1 + ‖x‖) ^ n)
    (hd : ∀ x, ∀ r ∈ s, HasDerivAt (fun q => e q x) (e' r x) r)
    {Ψ Ψ' : ℝ → (R → E) → ℝ} (hΨ : ∀ r ∈ s, Measurable (Ψ r))
    {C : ℝ} {m : ℕ} (hΨb : ∀ r ∈ s, ∀ σ, |Ψ r σ| ≤ C * ∏ i, (1 + ‖σ i‖) ^ m)
    (hΨ'b : ∀ r ∈ s, ∀ σ, |Ψ' r σ| ≤ C * ∏ i, (1 + ‖σ i‖) ^ m)
    (hΨd : ∀ σ, ∀ r ∈ s, HasDerivAt (fun q => Ψ q σ) (Ψ' r σ) r) :
    HasDerivAt (fun r => ∫ σ, Ψ r σ ∂(Measure.pi fun _ : R => μ.tilted (e r)))
      ((∫ σ, Ψ' t σ ∂(Measure.pi fun _ : R => μ.tilted (e t))) +
        ((∫ σ, Ψ t σ * (∑ i, e' t (σ i)) ∂(Measure.pi fun _ : R => μ.tilted (e t))) -
          (∫ σ, Ψ t σ ∂(Measure.pi fun _ : R => μ.tilted (e t))) *
            ∫ σ, (∑ i, e' t (σ i)) ∂(Measure.pi fun _ : R => μ.tilted (e t)))) t := by
  have ht : t ∈ s := mem_of_mem_nhds hs
  have hC : 0 ≤ C := by simpa using (abs_nonneg _).trans (hΨb t ht 0)
  have hΨ' : AEStronglyMeasurable (Ψ' t) (Measure.pi fun _ : R => μ) :=
    aestronglyMeasurable_of_hasDerivAt_param_of_eventually (G := fun σ r => Ψ r σ)
      (ae_of_all _ fun σ => hΨd σ t ht)
      (eventually_of_mem hs fun r hr => (hΨ r hr).aestronglyMeasurable)
  have he' : Measurable (e' t) := measurable_of_hasDerivAt_param_of_eventually
    (G := fun x r => e r x) (hd · t ht) (eventually_of_mem hs he)
  have hem (r : ℝ) (hr : r ∈ s) : Measurable fun σ : R → E => ∑ i, e r (σ i) := by
    have := he r hr
    fun_prop
  have hbi (k : ℕ) (K : ℝ) : Integrable (fun σ : R → E => K * ∏ i, Real.exp A *
      ((1 + ‖σ i‖) ^ k * Real.exp (B * ‖σ i‖ - κ * ‖σ i‖ ^ 2))) (Measure.pi fun _ : R => μ) :=
    (Integrable.fintype_prod (f := fun _ : R => fun x : E =>
      Real.exp A * ((1 + ‖x‖) ^ k * Real.exp (B * ‖x‖ - κ * ‖x‖ ^ 2)))
      fun _ => (integrable_one_add_norm_pow_mul_exp (μ := μ) hκ B k).const_mul _).const_mul K
  have hX (r : ℝ) (hr : r ∈ s) (σ : R → E) := abs_sum_le_mul_prod_one_add_norm_pow (he'b r hr) σ
  have hΨX (r : ℝ) (hr : r ∈ s) (σ : R → E) := abs_mul_le_mul_prod_one_add_norm_pow (hΨb r hr σ)
    (hX r hr σ)
  -- the derivative of the numerator, divided by the weight
  have hnum (r : ℝ) (hr : r ∈ s) (σ : R → E) : |Ψ' r σ + Ψ r σ * ∑ i, e' r (σ i)| ≤
      (C + C * (L * Fintype.card R)) * ∏ i, (1 + ‖σ i‖) ^ (m + n) := by
    rw [add_mul]
    refine abs_add_le_add_of_abs_le ((hΨ'b r hr σ).trans (mul_le_mul_of_nonneg_left
      (Finset.prod_le_prod₀ (fun _ _ => by positivity) fun i _ => ?_) hC)) (hΨX r hr σ)
    exact pow_le_pow_right₀ (le_add_of_nonneg_right (norm_nonneg _)) (Nat.le_add_right _ _)
  have hw (r : ℝ) (hr : r ∈ s) := (hem r hr).exp
  have h := hasDerivAt_integral_tilted_moving_of_dominated (μ := Measure.pi fun _ : R => μ)
    (e := fun r σ => ∑ i, e r (σ i)) (e' := fun r σ => ∑ i, e' r (σ i)) (F := Ψ) (F' := Ψ') hs
    (mem_of_superset hs fun r hr => (hw r hr).aestronglyMeasurable)
    (by simpa using integrable_pi_mul_exp_of_confining (R := R) (μ := μ) hκ
          (he t ht).aestronglyMeasurable (hconf t ht) (Ψ := fun _ => 1)
          aestronglyMeasurable_const (C := 1) (m := 0) fun _ => by simp)
    (hbi n (L * Fintype.card R))
    (ae_of_all _ fun σ r hr => abs_mul_exp_sum_le_of_confining (hconf r hr) (hX r hr σ))
    (ae_of_all _ fun σ r hr => HasDerivAt.fun_sum fun i _ => hd (σ i) r hr)
    (mem_of_superset hs fun r hr => ((hw r hr).smul (hΨ r hr)).aestronglyMeasurable)
    (by simpa only [smul_eq_mul, mul_comm] using integrable_pi_mul_exp_of_confining hκ
          (he t ht).aestronglyMeasurable (hconf t ht) (hΨ t ht).aestronglyMeasurable (hΨb t ht))
    (hbi (m + n) (C + C * (L * Fintype.card R)))
    (ae_of_all _ fun σ r hr => by
      simpa only [Real.norm_eq_abs, smul_eq_mul, mul_comm (∑ i, e' r (σ i)), abs_mul,
        Real.abs_exp] using abs_mul_exp_sum_le_of_confining (hconf r hr) (hnum r hr σ))
    (ae_of_all _ hΨd)
  simp only [← pi_tilted_eq_tilted_pi, smul_eq_mul, mul_comm (∑ i, e' t _)] at h
  rwa [integral_add (integrable_pi_tilted_of_confining hκ (he t ht).aestronglyMeasurable
      (hconf t ht) hΨ' (hΨ'b t ht))
    (integrable_pi_tilted_of_confining hκ (he t ht).aestronglyMeasurable (hconf t ht)
      (Measurable.aestronglyMeasurable (by have := hΨ t ht; fun_prop)) (hΨX t ht)), add_sub_assoc,
    mul_comm (∫ _, _ ∂_)] at h

/-- The derivative of `hasDerivAt_integral_pi_tilted_of_confining` written with the replica
difference: `⟨∂ Ψ⟩ + ∑ i, ⟨Ψ ∂ e (σ i)⟩ - |R| ⟨Ψ ∂ e (σ_*)⟩`, with one fresh replica `σ_*`. -/
theorem hasDerivAt_integral_pi_tilted_of_confining_replicaDiff {κ : ℝ} (hκ : 0 < κ)
    {e e' : ℝ → E → ℝ} {t : ℝ} {s : Set ℝ} (hs : s ∈ 𝓝 t) (he : ∀ r ∈ s, Measurable (e r))
    {A B L : ℝ} {n : ℕ}
    (hconf : ∀ r ∈ s, ∀ x, e r x ≤ A + B * ‖x‖ - κ * ‖x‖ ^ 2)
    (he'b : ∀ r ∈ s, ∀ x, |e' r x| ≤ L * (1 + ‖x‖) ^ n)
    (hd : ∀ x, ∀ r ∈ s, HasDerivAt (fun q => e q x) (e' r x) r)
    {Ψ Ψ' : ℝ → (R → E) → ℝ} (hΨ : ∀ r ∈ s, Measurable (Ψ r))
    {C : ℝ} {m : ℕ} (hΨb : ∀ r ∈ s, ∀ σ, |Ψ r σ| ≤ C * ∏ i, (1 + ‖σ i‖) ^ m)
    (hΨ'b : ∀ r ∈ s, ∀ σ, |Ψ' r σ| ≤ C * ∏ i, (1 + ‖σ i‖) ^ m)
    (hΨd : ∀ σ, ∀ r ∈ s, HasDerivAt (fun q => Ψ q σ) (Ψ' r σ) r) :
    HasDerivAt (fun r => ∫ σ, Ψ r σ ∂(Measure.pi fun _ : R => μ.tilted (e r)))
      ((∫ σ, Ψ' t σ ∂(Measure.pi fun _ : R => μ.tilted (e t))) +
        replicaDiff (μ.tilted (e t)) (Ψ t) (e' t)) t := by
  have ht : t ∈ s := mem_of_mem_nhds hs
  refine (hasDerivAt_integral_pi_tilted_of_confining hκ hs he hconf he'b hd hΨ hΨb
    hΨ'b hΨd).congr_deriv ?_
  have he' : Measurable (e' t) := measurable_of_hasDerivAt_param_of_eventually
    (G := fun x r => e r x) (hd · t ht) (eventually_of_mem hs he)
  have : IsProbabilityMeasure (μ.tilted (e t)) :=
    isProbabilityMeasure_tilted (integrable_exp_of_confining (μ := μ) hκ
      (he t ht).aestronglyMeasurable (hconf t ht))
  have hh : Integrable (e' t) (μ.tilted (e t)) :=
    (memLp_of_poly_bound_of_confining hκ (he t ht).aestronglyMeasurable (hconf t ht)
      he'.aestronglyMeasurable (he'b t ht) 1).integrable (by simp)
  have hFI : ∀ i : R, Integrable (fun σ => Ψ t σ * e' t (σ i))
      (Measure.pi fun _ : R => μ.tilted (e t)) := fun i =>
    integrable_pi_tilted_of_confining hκ (he t ht).aestronglyMeasurable (hconf t ht)
      ((hΨ t ht).mul (he'.comp (measurable_pi_apply i))).aestronglyMeasurable fun σ =>
        abs_mul_le_mul_prod_one_add_norm_pow (hΨb t ht σ) (abs_comp_eval_le_prod (he'b t ht) σ i)
  rw [integral_pi_cov_sum_eq_sum_sub_fresh_of_integrable _ _
    (hΨ t ht).aestronglyMeasurable _ hh hFI]

/-- **Differentiation of a Gibbs average under a confined energy**, for one replica and an
observable of polynomial growth that does not depend on the parameter: the derivative of
`r ↦ ⟨F⟩` is the covariance `⟨F ∂e⟩ - ⟨F⟩ ⟨∂e⟩`. -/
theorem hasDerivAt_integral_tilted_of_confining {κ : ℝ} (hκ : 0 < κ) {e e' : ℝ → E → ℝ}
    {t : ℝ} {s : Set ℝ} (hs : s ∈ 𝓝 t) (he : ∀ r ∈ s, Measurable (e r))
    {A B L : ℝ} {n : ℕ}
    (hconf : ∀ r ∈ s, ∀ x, e r x ≤ A + B * ‖x‖ - κ * ‖x‖ ^ 2)
    (he'b : ∀ r ∈ s, ∀ x, |e' r x| ≤ L * (1 + ‖x‖) ^ n)
    (hd : ∀ x, ∀ r ∈ s, HasDerivAt (fun q => e q x) (e' r x) r) {F : E → ℝ} (hF : Measurable F)
    {C : ℝ} {m : ℕ} (hFb : ∀ x, |F x| ≤ C * (1 + ‖x‖) ^ m) :
    HasDerivAt (fun r => ∫ x, F x ∂μ.tilted (e r))
      ((∫ x, F x * e' t x ∂μ.tilted (e t)) -
        (∫ x, F x ∂μ.tilted (e t)) * ∫ x, e' t x ∂μ.tilted (e t)) t := by
  have hC : 0 ≤ C := by simpa using (abs_nonneg _).trans (hFb 0)
  have hu (r : ℝ) (G : E → ℝ) : ∫ σ : Unit → E, G (σ ()) ∂(Measure.pi fun _ => μ.tilted (e r)) =
      ∫ x, G x ∂μ.tilted (e r) := integral_pi_unique _ G
  have h := hasDerivAt_integral_pi_tilted_of_confining (R := Unit) (μ := μ) hκ hs he hconf
    he'b hd (Ψ := fun _ σ => F (σ ())) (Ψ' := fun _ _ => 0) (C := C) (m := m)
    (fun _ _ => by fun_prop) (fun _ _ σ => by simpa using hFb (σ ()))
    (fun _ _ σ => by simpa using by positivity) fun σ r _ => hasDerivAt_const r (F (σ ()))
  simpa only [integral_zero, zero_add, Finset.univ_unique, Finset.sum_singleton,
    PUnit.default_eq_unit, hu, hu t fun x => F x * e' t x] using h

end MeasureTheory

section RidgePotential

open scoped RealInnerProductSpace

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The derivative of the energy `∑ k, u k ⟪v k, σ⟫ - V - κ ‖σ‖² + ⟪a, σ⟫` along a line of the
parameters `(v, a)`. -/
private theorem hasDerivAt_sum_comp_inner_line {u : ι → ℝ → ℝ} (hu : ∀ k, Differentiable ℝ (u k))
    (V κ : ℝ) (v w : ι → E) (a c σ : E) (r : ℝ) :
    HasDerivAt (fun q : ℝ => (∑ k, u k ⟪v k + q • w k, σ⟫) - V - κ * ‖σ‖ ^ 2 + ⟪a + q • c, σ⟫)
      ((∑ k, deriv (u k) ⟪v k + r • w k, σ⟫ * ⟪w k, σ⟫) + ⟪c, σ⟫) r := by
  have hlin (x y : E) : HasDerivAt (fun q : ℝ => ⟪x + q • y, σ⟫) ⟪y, σ⟫ r := by
    simpa only [inner_add_left, real_inner_smul_left] using
      (hasDerivAt_mul_const (x := r) ⟪y, σ⟫).const_add ⟪x, σ⟫
  exact ((HasDerivAt.fun_sum fun k _ =>
    (hu k _).hasDerivAt.comp r (hlin (v k) (w k))).sub_const V
      |>.sub_const (κ * ‖σ‖ ^ 2)).add (hlin a c)

/-- The derivative of the energy along the line grows at most linearly. -/
private theorem abs_sum_deriv_mul_inner_add_le {u : ι → ℝ → ℝ} {D : ℝ}
    (hD : ∀ k x, |deriv (u k) x| ≤ D) (y : ι → ℝ) (w : ι → E) (c σ : E) :
    |(∑ k, deriv (u k) (y k) * ⟪w k, σ⟫) + ⟪c, σ⟫| ≤ (D * (∑ k, ‖w k‖) + ‖c‖) * ‖σ‖ := by
  rw [add_mul, Finset.mul_sum, Finset.sum_mul]
  refine abs_add_le_add_of_abs_le ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun k _ => ?_)) (abs_real_inner_le_norm _ _)
  rw [mul_assoc]
  exact abs_mul_le_mul_of_abs_le (hD k _) (abs_real_inner_le_norm _ _)

/-- The energy along the line is confined, uniformly for parameters `|r| ≤ T`. -/
private theorem sum_comp_inner_line_le {u : ι → ℝ → ℝ} {B₀ : ℝ} (hu0 : ∀ k x, u k x ≤ B₀)
    {V : ℝ} (hV : 0 ≤ V) (κ : ℝ) (y : ι → ℝ) (a c σ : E) {r T : ℝ} (hr : |r| ≤ T) :
    (∑ k, u k (y k)) - V - κ * ‖σ‖ ^ 2 + ⟪a + r • c, σ⟫ ≤
      Fintype.card ι * B₀ + (‖a‖ + T * ‖c‖) * ‖σ‖ - κ * ‖σ‖ ^ 2 := by
  have h1 : ∑ k, u k (y k) ≤ Fintype.card ι * B₀ :=
    (Finset.sum_le_sum fun k _ => hu0 k _).trans_eq (by simp)
  have h2 : ‖a + r • c‖ ≤ ‖a‖ + T * ‖c‖ := (norm_add_le _ _).trans
    (add_le_add le_rfl ((norm_smul_le _ _).trans (mul_le_mul_of_nonneg_right hr (norm_nonneg _))))
  linarith [(real_inner_le_norm (a + r • c) σ).trans
    (mul_le_mul_of_nonneg_right h2 (norm_nonneg _))]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- **Differentiation of a Gibbs average along a line of the parameters.** Let the density be
proportional to `exp (∑ k, u k ⟪v k, σ⟫ - V σ - κ ‖σ‖² + ⟪a, σ⟫)`, with every `u k` differentiable,
bounded above, `|u k'| ≤ D`, and a measurable `V ≥ 0` that does not depend on the parameters. For
an observable of polynomial growth, `r ↦ ⟨F⟩` along `(v + r w, a + r c)` has derivative
`⟨F X⟩ - ⟨F⟩ ⟨X⟩` at `t`, where
`X σ = ∑ k, u k' ⟪v k + t w k, σ⟫ ⟪w k, σ⟫ + ⟪c, σ⟫`. -/
theorem hasDerivAt_integral_tilted_sum_comp_inner_line {κ : ℝ} (hκ : 0 < κ) {u : ι → ℝ → ℝ}
    (hu : ∀ k, Differentiable ℝ (u k)) {B₀ : ℝ} (hu0 : ∀ k x, u k x ≤ B₀) {D : ℝ}
    (hD : ∀ k x, |deriv (u k) x| ≤ D) {V : E → ℝ} (hV : Measurable V) (hV0 : ∀ σ, 0 ≤ V σ)
    (v w : ι → E) (a c : E) {F : E → ℝ} (hF : Measurable F) {C : ℝ} {m : ℕ}
    (hFb : ∀ σ, |F σ| ≤ C * (1 + ‖σ‖) ^ m) (t : ℝ) :
    HasDerivAt (fun r : ℝ => ∫ σ, F σ ∂(volume.tilted fun σ =>
        (∑ k, u k ⟪v k + r • w k, σ⟫) - V σ - κ * ‖σ‖ ^ 2 + ⟪a + r • c, σ⟫))
      ((∫ σ, F σ * ((∑ k, deriv (u k) ⟪v k + t • w k, σ⟫ * ⟪w k, σ⟫) + ⟪c, σ⟫)
          ∂(volume.tilted fun σ =>
            (∑ k, u k ⟪v k + t • w k, σ⟫) - V σ - κ * ‖σ‖ ^ 2 + ⟪a + t • c, σ⟫)) -
        (∫ σ, F σ ∂(volume.tilted fun σ =>
            (∑ k, u k ⟪v k + t • w k, σ⟫) - V σ - κ * ‖σ‖ ^ 2 + ⟪a + t • c, σ⟫)) *
          ∫ σ, (∑ k, deriv (u k) ⟪v k + t • w k, σ⟫ * ⟪w k, σ⟫) + ⟪c, σ⟫
            ∂(volume.tilted fun σ =>
              (∑ k, u k ⟪v k + t • w k, σ⟫) - V σ - κ * ‖σ‖ ^ 2 + ⟪a + t • c, σ⟫)) t := by
  have hum (k : ι) : Measurable (u k) := (hu k).continuous.measurable
  have hL : 0 ≤ D * (∑ k, ‖w k‖) + ‖c‖ := by
    rcases isEmpty_or_nonempty ι with h | ⟨⟨k⟩⟩
    · simp
    · have := (abs_nonneg _).trans (hD k 0)
      positivity
  refine hasDerivAt_integral_tilted_of_confining (n := 1)
    (L := D * (∑ k, ‖w k‖) + ‖c‖) hκ (Metric.ball_mem_nhds t one_pos)
    (e := fun r σ => (∑ k, u k ⟪v k + r • w k, σ⟫) - V σ - κ * ‖σ‖ ^ 2 + ⟪a + r • c, σ⟫)
    (e' := fun r σ => (∑ k, deriv (u k) ⟪v k + r • w k, σ⟫ * ⟪w k, σ⟫) + ⟪c, σ⟫)
    (fun r _ => by fun_prop)
    (fun r hr σ => sum_comp_inner_line_le hu0 (hV0 σ) κ _ a c σ (T := |t| + 1) ?_)
    (fun r _ σ => (abs_sum_deriv_mul_inner_add_le hD _ w c σ).trans ?_)
    (fun σ r _ => hasDerivAt_sum_comp_inner_line hu (V σ) κ v w a c σ r) hF hFb
  · rw [Metric.mem_ball, Real.dist_eq] at hr
    linarith [abs_sub_abs_le_abs_sub r t]
  · rw [pow_one]
    exact mul_le_mul_of_nonneg_left (by linarith) hL

end RidgePotential
