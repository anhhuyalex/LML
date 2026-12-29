/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Pi.FiniteProduct
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.LipschitzAffine
public import LeanMachineLearning.SpinGlasses.Talagrand.Perceptron.ReplicaSymmetricFreeEnergy
import LeanMachineLearning.ForMathlib.Analysis.Calculus.FixedPointDeriv
import LeanMachineLearning.ForMathlib.Analysis.Calculus.IntervalDerivative
import LeanMachineLearning.ForMathlib.Analysis.Calculus.QuadraticTaylor
import LeanMachineLearning.ForMathlib.Analysis.Calculus.StationaryEnvelope
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.LogIntegral.QuenchedPressureDeriv
import LeanMachineLearning.ForMathlib.Probability.Gibbs.LogPartitionSqrtPath
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.SqrtSub
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.Tanh
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.BoundedTilted
import LeanMachineLearning.ForMathlib.Order.Interval.UnitIoo
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.ChangeOfVariables
import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaTransport
import LeanMachineLearning.SpinGlasses.Talagrand.GuerraReplicaSymmetric.SKFixedPointRS
import LeanMachineLearning.SpinGlasses.Talagrand.Perceptron.RSFixedPoint
import LeanMachineLearning.SpinGlasses.Talagrand.SKModel.FixedPoint
import Mathlib.Probability.Distributions.Gaussian.Fernique

/-!
# Variational stationary structure and envelope formula (Talagrand Section 2.4)

Talagrand, *Spin Glasses: A Challenge for Mathematicians*, Vol. I, Section 2.4, Eqs. (2.87)--(2.89)
and Lemma 2.4.4.

Consider `perceptronRSFunctional u α r q`:
$$F(\alpha, r, q) = -\frac{1}{2}\,r(1 - q) + \mathbb{E}\log\bigl(2\cosh(z\sqrt{r})\bigr) +
  \alpha\,\mathbb{E}\log\mathbb{E}_\xi \exp u\bigl(\sqrt{q}\,z + \sqrt{1 - q}\,\xi\bigr)$$
as a function of three unrelated real variables `α`, `r`, `q`.

## Main declarations

* `SpinGlasses.hasDerivAt_integral_log_two_cosh_sqrt`: for `r > 0`,
  `(d/dr) 𝔼 log(2 cosh(z √r)) = (1 / 2)(1 - 𝔼 tanh²(z √r))`.
* `SpinGlasses.hasDerivAt_perceptronRSFunctional_r`: for `r > 0`,
  `∂F / ∂r = (1 / 2)(q - 𝔼 tanh²(z √r))`.
* `SpinGlasses.hasDerivAt_integral_log_integral_exp_q`: for `q ∈ (0, 1)`, under `C²` boundedness of
  `u`, `(d/dq) 𝔼 log 𝔼_ξ exp u(√q z + √(1 - q) ξ) = -(1 / 2) r̂(q)`.
* `SpinGlasses.abs_integral_log_integral_exp_sub_le_mul_abs_sub`: `q ↦ 𝔼 log 𝔼_ξ exp u(θ(q))` is
  `((1 / 2) * D₁²)`-Lipschitz on `[0, 1]` under `SmartPathPotential₂`.
* `SpinGlasses.hasDerivAt_perceptronRSFunctional_q`: for `q ∈ (0, 1)`, under `C²` boundedness of
  `u`, `∂F / ∂q = (1 / 2)(r - α r̂(q))` via Gaussian integration by parts.
* `SpinGlasses.deriv_perceptronRSFunctional_eq_zero_iff`: Lemma 2.4.4, characterizing the critical
  conditions `∂F / ∂r = 0` (`r > 0`) and `∂F / ∂q = 0` (`q ∈ (0, 1)`) as the replica-symmetric
  fixed-point equations (2.87).
* `SpinGlasses.hasDerivAt_perceptronRSFunctional_alpha`: conditional helper for Eq. (2.89) along
  any critical curve that is Lipschitz at `α`, `a ↦ (q a, r a)` with `r α > 0` and `q α ∈ (0, 1)`.
* `SpinGlasses.exists_hasDerivAt_perceptronRSFunctional_small_load`: Eq. (2.89) for the unique
  small-load solution under (2.7) at positive load `α > 0` with `α * K(D) < 1`, handling both the
  affine zero branch `r̂(0) = 0` and the interior branch `r̂(0) > 0`, which is Lipschitz at `α`.
* `SpinGlasses.hasDerivWithinAt_perceptronRSFunctional_zero`: Eq. (2.89) right derivative at zero
  load `α = 0` within `[0, ∞)` for a first-order bounded potential.
* `SpinGlasses.exists_branch_hasDerivAt_perceptronRSFunctional`: Eq. (2.89) for the constructed
  unique solution branch of Theorem 2.4.1.
* `SpinGlasses.exists_branch_taylor_perceptronRSFunctional_le`: Lipschitz bound `D⁴` on `F'(α)` and
  second-order Taylor remainder `|F(b) - F(a) - (b - a) F'(a)| ≤ (D⁴ / 2)(b - a)²` along the
  unique solution branch on `[0, 1 / K(D)]` (the `F''` step of Talagrand's second proof).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators NNReal ENNReal Topology

namespace SpinGlasses

section VariationalCalculus

/-- Derivative of `r' ↦ 𝔼 log(2 cosh(z √r'))` for `r > 0`:
equals `(1 / 2) * (1 - 𝔼 tanh²(z √r))`. -/
theorem hasDerivAt_integral_log_two_cosh_sqrt {r : ℝ} (hr : 0 < r) :
    HasDerivAt
      (fun r' => ∫ z : ℝ, Real.log (2 * Real.cosh (z * Real.sqrt r')) ∂gaussianReal 0 1)
      ((1 / 2) * (1 - ∫ z : ℝ, Real.tanh (z * Real.sqrt r) ^ 2 ∂gaussianReal 0 1)) r := by
  have hfun : (fun r' => ∫ z : ℝ, Real.log (2 * Real.cosh (z * Real.sqrt r')) ∂gaussianReal 0 1) =
      fun r' => Real.log 2 +
        ∫ z : ℝ, Real.log (Real.cosh (1 * Real.sqrt r' * z + 0)) ∂gaussianReal 0 1 := by
    funext r'
    rw [integral_log_two_cosh_sqrt_eq]
    congr 1
    exact integral_congr_ae (ae_of_all _ fun z => by ring_nf)
  have hd_cosh := hasDerivAt_integral_log_cosh_sqrt 1 0 hr
  have hsub : (∫ z : ℝ, (1 - Real.tanh (1 * Real.sqrt r * z + 0) ^ 2) ∂gaussianReal 0 1) =
      1 - ∫ z : ℝ, Real.tanh (z * Real.sqrt r) ^ 2 ∂gaussianReal 0 1 := by
    rw [integral_sub (integrable_const 1) (integrable_tanh_sq_affine (1 * Real.sqrt r) 0),
      integral_const, probReal_univ, one_smul]
    congr 1
    exact integral_congr_ae (ae_of_all _ fun z => by ring_nf)
  rw [hfun]
  exact (hd_cosh.const_add (Real.log 2)).congr_deriv (by rw [hsub]; ring)

/-- Continuity of `r ↦ 𝔼 log cosh(z √r)` on all of `ℝ` (for `r ≤ 0` the integrand is `0`). -/
theorem continuous_integral_log_cosh_sqrt :
    Continuous
      (fun r : ℝ => ∫ z : ℝ, Real.log (Real.cosh (z * Real.sqrt r)) ∂gaussianReal 0 1) := by
  have h := (continuous_integral_comp_mul_add (μ := gaussianReal 0 1) IsGaussian.integrable_id
    Real.lipschitzWith_log_cosh).comp (by fun_prop : Continuous fun r : ℝ => (√r, (0 : ℝ)))
  simpa only [Function.comp_def, add_zero, mul_comm] using h

/-- **Partial derivative `∂F / ∂r` of `perceptronRSFunctional`:**
for `r > 0`, `r' ↦ F(α, r', q)` has derivative `(1 / 2) * (q - 𝔼 tanh²(z √r))` at `r`. -/
theorem hasDerivAt_perceptronRSFunctional_r (u : ℝ → ℝ) (α : ℝ) {r : ℝ} (hr : 0 < r) (q : ℝ) :
    HasDerivAt (fun r' => perceptronRSFunctional u α r' q)
      ((1 / 2) * (q - ∫ z : ℝ, Real.tanh (z * Real.sqrt r) ^ 2 ∂gaussianReal 0 1)) r := by
  simp only [perceptronRSFunctional_def]
  have hd_lin : HasDerivAt (fun r' : ℝ => -(1 / 2) * r' * (1 - q)) (-(1 / 2) * (1 - q)) r :=
    (((hasDerivAt_id r).const_mul (-(1 / 2 : ℝ))).mul_const (1 - q)).congr_deriv (by ring)
  exact ((hd_lin.add (hasDerivAt_integral_log_two_cosh_sqrt hr)).add_const _).congr_deriv (by ring)

/-- **Gaussian expectation of `(z / (2 √q) - ξ / (2 √(1 - q))) u'(θ) e^{u(θ)} / 𝔼_ξ e^{u(θ)}`:**
for `q ∈ (0, 1)`, this equals `-(1 / 2) * perceptronRhat u q` (Talagrand's step after Eq. (2.88),
proved via `stein_tilted_unit_replica_deriv` on `Unit` with `α_sh = √q`, `W_sh = 1 / (2 √q)`,
`α_aux = √(1 - q)`, `W_aux = -1 / (2 √(1 - q))`). -/
theorem integral_theta_deriv_tilted_eq_neg_half_rhat
    {u : ℝ → ℝ} {B D₁ D₂ : ℝ} (hu : SmartPathPotential₂ u B D₁ D₂)
    {q : ℝ} (hq : q ∈ Ioo (0 : ℝ) 1) :
    ∫ z : ℝ,
        (∫ ξ : ℝ, (z / (2 * Real.sqrt q) - ξ / (2 * Real.sqrt (1 - q))) *
          deriv u (Real.sqrt q * z + Real.sqrt (1 - q) * ξ)
          ∂((gaussianReal 0 1).tilted fun ξ => u (Real.sqrt q * z + Real.sqrt (1 - q) * ξ)))
        ∂gaussianReal 0 1 =
      -(1 / 2) * perceptronRhat u q := by
  have h1 := (Real.sqrt_pos.2 hq.1).ne'
  have h2 := (Real.sqrt_pos.2 (sub_pos.2 hq.2)).ne'
  have hmap : ((Measure.dirac ()).prod (Measure.pi fun _ : Unit => gaussianReal 0 1)).map
      (fun x : Unit × (Unit → ℝ) => x.2 ()) = gaussianReal 0 1 :=
    ((measurePreserving_eval (fun _ : Unit => gaussianReal 0 1) ()).comp
      measurePreserving_snd).map_eq
  have hst := stein_tilted_unit_replica_deriv (Measure.dirac ()) (id : Unit → Unit) measurable_id
    (fun _ (_ : Unit) => √q) (fun _ _ => 1 / (2 * √q)) (fun _ (_ : Unit) => √(1 - q))
    (fun _ _ => -(1 / (2 * √(1 - q)))) hu (fun _ _ => 1)
    (fun _ _ => by simp [dotProduct]; field_simp)
    (fun _ => by simp only [dotProduct, Finset.univ_unique, Finset.sum_singleton]; field_simp; ring)
  have hu' := measurable_deriv u
  have hl := integral_integral_pi_tilted_comp_of_map_eq (R := Unit)
    (Tz := fun w : Unit → ℝ => w ()) (Tξ := fun x : Unit × (Unit → ℝ) => x.2 ())
    (measurable_pi_apply ()) (by fun_prop)
    (measurePreserving_eval (fun _ : Unit => gaussianReal 0 1) ()).map_eq hmap
    (h := fun z τ => (z / (2 * √q) - τ () / (2 * √(1 - q))) * deriv u (√q * z + √(1 - q) * τ ()))
    (γ := fun z ξ => u (√q * z + √(1 - q) * ξ)) (by fun_prop) (hu.measurable.comp (by fun_prop))
  have hr := integral_integral_pi_tilted_comp_of_map_eq (R := Option Unit)
    (Tz := fun w : Unit → ℝ => w ()) (Tξ := fun x : Unit × (Unit → ℝ) => x.2 ())
    (measurable_pi_apply ()) (by fun_prop)
    (measurePreserving_eval (fun _ : Unit => gaussianReal 0 1) ()).map_eq hmap
    (h := fun z τ => deriv u (√q * z + √(1 - q) * τ (some ())) *
      deriv u (√q * z + √(1 - q) * τ none))
    (γ := fun z ξ => u (√q * z + √(1 - q) * ξ)) (by fun_prop) (hu.measurable.comp (by fun_prop))
  have hprob := isProbabilityMeasure_tilted_comp_sqrt_mul_add_sqrt_one_sub_mul hu.measurable hu.le q
  rw [perceptronRhat_eq_integral_sq_integral_tilted]
  refine Eq.trans ?_ (hst.trans (congrArg (-(1 / 2) * ·) (Eq.trans ?_
    (hr.trans (integral_congr_ae (ae_of_all _ fun z => ?_))))))
  · refine Eq.trans (integral_congr_ae (ae_of_all _ fun z => ?_)) (hl.symm.trans ?_)
    · exact (integral_comp_eval (μ := fun _ : Unit => (gaussianReal 0 1).tilted fun ξ =>
        u (√q * z + √(1 - q) * ξ)) (i := ()) (by fun_prop)).symm
    · simp [dotProduct, div_eq_mul_inv, sub_eq_add_neg, mul_comm]
  · simp [dotProduct]
  · exact (integral_pi_mul_of_ne
      (fun _ => (gaussianReal 0 1).tilted fun ξ => u (√q * z + √(1 - q) * ξ))
      (by decide : (some () : Option Unit) ≠ none)
      (fun ξ => deriv u (√q * z + √(1 - q) * ξ))
      (fun ξ => deriv u (√q * z + √(1 - q) * ξ))).trans (sq _).symm

/-- **`q`-derivative of the nested Gaussian log-partition integral**
`q' ↦ 𝔼_z log 𝔼_ξ exp u(√q' z + √(1 - q') ξ)` on `q ∈ (0, 1)`: under `SmartPathPotential₂`, its
derivative at `q` equals `-(1 / 2) * perceptronRhat u q`. -/
theorem hasDerivAt_integral_log_integral_exp_q
    {u : ℝ → ℝ} {B D₁ D₂ : ℝ} (hu : SmartPathPotential₂ u B D₁ D₂)
    {q : ℝ} (hq : q ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt
      (fun q' => ∫ z : ℝ, Real.log (∫ ξ : ℝ,
        Real.exp (u (Real.sqrt q' * z + Real.sqrt (1 - q') * ξ)) ∂gaussianReal 0 1)
        ∂gaussianReal 0 1)
      (-(1 / 2) * perceptronRhat u q) q := by
  obtain ⟨δ, hδ, hδ_bd⟩ := exists_Ioo_nhds_bound hq
  have hu' := measurable_deriv u
  have hE (t : ℝ) : Measurable fun p : ℝ × ℝ => u (√t * p.1 + √(1 - t) * p.2) :=
    hu.measurable.comp (by fun_prop)
  have hbd (z : ℝ) {t : ℝ} (ht : t ∈ Ioo (q - δ) (q + δ)) :
      |∫ ξ, (z / (2 * √t) - ξ / (2 * √(1 - t))) * deriv u (√t * z + √(1 - t) * ξ)
        ∂((gaussianReal 0 1).tilted fun ξ => u (√t * z + √(1 - t) * ξ))| ≤
      Real.exp (2 * B) * (|D₁| / (2 * √δ) * (|z| + ∫ ξ, |ξ| ∂gaussianReal 0 1)) := by
    have hξ : Integrable (fun ξ : ℝ => |ξ|) (gaussianReal 0 1) := IsGaussian.integrable_id.abs
    have hi := ((integrable_const |z|).add hξ).const_mul (|D₁| / (2 * √δ))
    have hle (ξ : ℝ) : |(z / (2 * √t) - ξ / (2 * √(1 - t))) * deriv u (√t * z + √(1 - t) * ξ)| ≤
        |D₁| / (2 * √δ) * (|z| + |ξ|) := by
      rw [abs_mul, mul_comm]
      exact (mul_le_mul (hu.abs_deriv_le_abs _) (abs_div_two_sqrt_sub_le hδ (hδ_bd t ht).1
        (hδ_bd t ht).2) (abs_nonneg _) (abs_nonneg D₁)).trans_eq (by ring)
    have hY : Integrable (fun ξ => (z / (2 * √t) - ξ / (2 * √(1 - t))) *
        deriv u (√t * z + √(1 - t) * ξ)) (gaussianReal 0 1) :=
      hi.mono' (by fun_prop) (ae_of_all _ hle)
    refine (abs_integral_tilted_le_exp_mul_integral_abs
      ((hE t).comp measurable_prodMk_left).aemeasurable (ae_of_all _ fun _ => hu.abs_le _)
      hY).trans ?_
    rw [probReal_univ, div_one]
    refine mul_le_mul_of_nonneg_left ((integral_mono hY.abs hi hle).trans_eq ?_) (Real.exp_pos _).le
    rw [integral_const_mul]
    exact congrArg _ ((integral_add (integrable_const _) hξ).trans (by simp))
  refine (hasDerivAt_integral_log_integral_exp_of_dominated
    (E := fun t z ξ => u (√t * z + √(1 - t) * ξ))
    (E' := fun t z ξ => (z / (2 * √t) - ξ / (2 * √(1 - t))) * deriv u (√t * z + √(1 - t) * ξ))
    (Ioo_mem_nhds (by linarith) (by linarith)) hE
    (integrable_log_integral_exp_cavityPath hu.measurable hu.abs_le q)
    (((IsGaussian.integrable_id.abs.add (integrable_const _)).const_mul _).const_mul _)
    (ae_of_all _ fun z t ht => hbd z ht) (ae_of_all _ fun z t ht => ?_)).congr_deriv
      (integral_theta_deriv_tilted_eq_neg_half_rhat hu hq)
  obtain ⟨h0, h1⟩ := hδ_bd t ht
  exact hasDerivAt_log_integral_exp_sqrt_path hu.differentiable hu.le hu.abs_deriv_le
    (A := fun _ => z) (C := id) (integrable_const z)
    IsGaussian.integrable_id ⟨hδ.trans_le h0, by linarith⟩

/-- **Partial derivative `∂F / ∂q` of `perceptronRSFunctional` (Eq. (2.88) + Gaussian IBP):**
for `q ∈ (0, 1)` and `u` satisfying `SmartPathPotential₂`, `q' ↦ F(α, r, q')` has derivative
`(1 / 2) * (r - α * perceptronRhat u q)` at `q`. -/
theorem hasDerivAt_perceptronRSFunctional_q
    {u : ℝ → ℝ} {B D₁ D₂ : ℝ} (hu : SmartPathPotential₂ u B D₁ D₂)
    (α r : ℝ) {q : ℝ} (hq : q ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun q' => perceptronRSFunctional u α r q')
      ((1 / 2) * (r - α * perceptronRhat u q)) q := by
  have hd_pot := hasDerivAt_integral_log_integral_exp_q hu hq
  simp only [perceptronRSFunctional_def]
  have hd_lin : HasDerivAt (fun q' : ℝ => -(1 / 2) * r * (1 - q')) ((1 / 2) * r) q := by
    have hsub : HasDerivAt (fun q' : ℝ => 1 - q') (-1) q := by
      simpa using (hasDerivAt_id q).const_sub 1
    exact (hsub.const_mul (-(1 / 2) * r)).congr_deriv (by ring)
  exact ((hd_lin.add_const _).add (hd_pot.const_mul α)).congr_deriv (by ring)

/-- **Talagrand Section 2.4, Lemma 2.4.4 (critical point characterization of (2.87)):**
For `r > 0` and `q ∈ (0, 1)`, under `SmartPathPotential₂`, the partial derivatives of
`F(α, r, q) = perceptronRSFunctional u α r q` vanish if and only if `(q, r)` solves the
replica-symmetric system (2.87):
* `∂F / ∂r = 0 ↔ q = 𝔼 tanh²(z √r)`
* `∂F / ∂q = 0 ↔ r = α * perceptronRhat u q`. -/
theorem deriv_perceptronRSFunctional_eq_zero_iff
    {u : ℝ → ℝ} {B D₁ D₂ : ℝ} (hu : SmartPathPotential₂ u B D₁ D₂)
    (α : ℝ) {r : ℝ} (hr : 0 < r) {q : ℝ} (hq : q ∈ Ioo (0 : ℝ) 1) :
    (deriv (fun r' => perceptronRSFunctional u α r' q) r = 0 ↔
        q = ∫ z : ℝ, Real.tanh (z * Real.sqrt r) ^ 2 ∂gaussianReal 0 1) ∧
      (deriv (fun q' => perceptronRSFunctional u α r q') q = 0 ↔
        r = α * perceptronRhat u q) := by
  rw [(hasDerivAt_perceptronRSFunctional_r u α hr q).deriv,
    (hasDerivAt_perceptronRSFunctional_q hu α r hq).deriv]
  constructor
  · rw [mul_eq_zero, or_iff_right (by norm_num : (1 / 2 : ℝ) ≠ 0), sub_eq_zero]
  · rw [mul_eq_zero, or_iff_right (by norm_num : (1 / 2 : ℝ) ≠ 0), sub_eq_zero]

/-- **Conditional envelope step of Eq. (2.89) (envelope theorem along the critical curve).**
This is a helper: it assumes interiority (`r α > 0`, `q α ∈ (0, 1)`) and that the branch is
Lipschitz at `α`, which `exists_hasDerivAt_perceptronRSFunctional_small_load` derives. Cite that
theorem, not this one, as the statement of (2.89).
If `q a - q α` and `r a - r α` are `O(a - α)` with `r α > 0`, `q α ∈ (0, 1)`, and `(q α, r α)`
satisfies the critical-point system (2.87) at `α`, then `a ↦ F(a, r a, q a)` has derivative
`𝔼 log 𝔼_ξ exp u(√(q α) z + √(1 - q α) ξ)` at `α`. -/
theorem hasDerivAt_perceptronRSFunctional_alpha
    {u : ℝ → ℝ} {B D₁ D₂ : ℝ} (hu : SmartPathPotential₂ u B D₁ D₂)
    {α : ℝ} {q r : ℝ → ℝ}
    (hr_pos : 0 < r α) (hq_mem : q α ∈ Ioo (0 : ℝ) 1)
    (hq_crit : q α = ∫ z : ℝ, Real.tanh (z * Real.sqrt (r α)) ^ 2 ∂gaussianReal 0 1)
    (hr_crit : r α = α * perceptronRhat u (q α))
    (hr : (fun a => r a - r α) =O[𝓝 α] fun a => a - α)
    (hq : (fun a => q a - q α) =O[𝓝 α] fun a => a - α) :
    HasDerivAt (fun a => perceptronRSFunctional u a (r a) (q a))
      (∫ z : ℝ, Real.log (∫ ξ : ℝ,
        Real.exp (u (Real.sqrt (q α) * z + Real.sqrt (1 - q α) * ξ)) ∂gaussianReal 0 1)
        ∂gaussianReal 0 1) α := by
  have hα : HasFDerivAt (𝕜 := ℝ) (fun p : ℝ × ℝ × ℝ => p.1) _ (α, r α, q α) := hasFDerivAt_fst
  have hr' : HasFDerivAt (𝕜 := ℝ) (fun p : ℝ × ℝ × ℝ => p.2.1) _ (α, r α, q α) :=
    hasFDerivAt_snd.fst
  have hq' : HasFDerivAt (𝕜 := ℝ) (fun p : ℝ × ℝ × ℝ => p.2.2) _ (α, r α, q α) :=
    hasFDerivAt_snd.snd
  have hp := (((hr'.const_mul (-(1 / 2))).mul (hq'.const_sub 1)).add
    ((hasDerivAt_integral_log_two_cosh_sqrt hr_pos).comp_hasFDerivAt (α, r α, q α) hr')).add
      (hα.mul ((hasDerivAt_integral_log_integral_exp_q hu hq_mem).comp_hasFDerivAt
        (α, r α, q α) hq'))
  simp only [perceptronRSFunctional_def]
  refine (hasDerivAt_comp_prodMk_of_stationary (y := fun a => (r a, q a)) hp (fun v => ?_)
    (hr.prod_left hq)).congr_deriv ?_
  · simp only [one_div, neg_mul, smul_neg, neg_smul, neg_neg, Function.comp_apply, add_apply,
      smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd', smul_eq_mul,
      neg_apply, ContinuousLinearMap.coe_fst', mul_zero, add_zero]
    rw [← hq_crit, hr_crit]
    ring
  · simp

/-- Right derivative of `r ↦ 𝔼 log(2 cosh(z √r))` at `0` within `[0, ∞)`: equals `1 / 2`. -/
private lemma hasDerivWithinAt_integral_log_two_cosh_sqrt_zero :
    HasDerivWithinAt
      (fun r : ℝ => ∫ z : ℝ, Real.log (2 * Real.cosh (z * Real.sqrt r)) ∂gaussianReal 0 1)
      (1 / 2) (Ici 0) 0 := by
  have h := hasDerivWithinAt_Icc_of_continuous_derivative zero_lt_one
    (fun r : ℝ => ∫ z : ℝ, Real.log (2 * Real.cosh (z * Real.sqrt r)) ∂gaussianReal 0 1)
    (fun r => (1 / 2) * (1 - ∫ z : ℝ, Real.tanh (z * Real.sqrt r) ^ 2 ∂gaussianReal 0 1))
    (((continuousOn_const (c := Real.log 2)).add
      continuous_integral_log_cosh_sqrt.continuousOn).congr fun r _ =>
        integral_log_two_cosh_sqrt_eq r)
    (continuous_const.mul (continuous_const.sub
      lipschitzWith_one_integral_tanh_sq_sqrt.continuous)).continuousOn
    (fun r hr => hasDerivAt_integral_log_two_cosh_sqrt hr.1) 0 ⟨le_rfl, zero_le_one⟩
  exact (h.mono_of_mem_nhdsWithin (Icc_mem_nhdsGE zero_lt_one)).congr_deriv (by simp)

/-- Continuity of `q ↦ 𝔼_z log 𝔼_ξ exp u(√q z + √(1 - q) ξ)` on `[0, 1]` for bounded continuous
`u`. -/
theorem continuousOn_integral_log_integral_exp {u : ℝ → ℝ} (hu : Continuous u)
    {B : ℝ} (hB : ∀ x, |u x| ≤ B) :
    ContinuousOn
      (fun q : ℝ => ∫ z : ℝ, Real.log (∫ ξ : ℝ,
        Real.exp (u (Real.sqrt q * z + Real.sqrt (1 - q) * ξ)) ∂gaussianReal 0 1)
        ∂gaussianReal 0 1)
      (Icc 0 1) := by
  let γ : Measure ℝ := gaussianReal 0 1
  have hum : Measurable u := hu.measurable
  have hB_le : ∀ x, u x ≤ B := fun x => le_of_abs_le (hB x)
  let Z_fn (q z : ℝ) : ℝ :=
    ∫ ξ : ℝ, Real.exp (u (Real.sqrt q * z + Real.sqrt (1 - q) * ξ)) ∂γ
  have hZ_cont (z : ℝ) : Continuous fun q => Z_fn q z :=
    continuous_of_dominated (bound := fun _ => Real.exp B)
      (fun q => (Real.continuous_exp.comp (hu.comp (by fun_prop))).measurable.aestronglyMeasurable)
      (fun q => ae_of_all _ fun _ => by
        rw [Real.norm_of_nonneg (Real.exp_pos _).le]; exact Real.exp_le_exp.2 (hB_le _))
      (integrable_const _)
      (ae_of_all _ fun _ => Real.continuous_exp.comp (hu.comp (by fun_prop)))
  have hlog_cont (z : ℝ) : Continuous fun q => Real.log (Z_fn q z) :=
    (hZ_cont z).log fun q => (integral_exp_pos
      (integrable_exp_comp_sqrt_mul_add_sqrt_one_sub_mul hum hB_le q z)).ne'
  have hlog_meas (q : ℝ) : AEStronglyMeasurable (fun z => Real.log (Z_fn q z)) γ :=
    (integrable_log_integral_exp_cavityPath hum hB q).aestronglyMeasurable
  have hlog_bd (q z : ℝ) : ‖Real.log (Z_fn q z)‖ ≤ |B| := by
    rw [Real.norm_eq_abs]
    exact (abs_log_integral_exp_cavityPath_le hum hB q z).trans (le_abs_self B)
  exact (continuous_of_dominated (bound := fun _ => |B|) hlog_meas
    (fun q => ae_of_all _ (hlog_bd q)) (integrable_const _) (ae_of_all _ hlog_cont)).continuousOn

/-- **`q ↦ 𝔼 log 𝔼_ξ exp u(√q z + √(1 - q) ξ)` is `((1 / 2) * D₁²)`-Lipschitz on `[0, 1]`** under
`SmartPathPotential₂ u B D₁ D₂`: its derivative on `(0, 1)` is `-(1 / 2) * r̂(q)` and
`0 ≤ r̂(q) ≤ D₁²`. -/
theorem abs_integral_log_integral_exp_sub_le_mul_abs_sub
    {u : ℝ → ℝ} {B D₁ D₂ : ℝ} (hu : SmartPathPotential₂ u B D₁ D₂)
    {q₁ q₂ : ℝ} (hq₁ : q₁ ∈ Icc (0 : ℝ) 1) (hq₂ : q₂ ∈ Icc (0 : ℝ) 1) :
    |(∫ z : ℝ, Real.log (∫ ξ : ℝ,
          Real.exp (u (Real.sqrt q₁ * z + Real.sqrt (1 - q₁) * ξ)) ∂gaussianReal 0 1)
          ∂gaussianReal 0 1) -
      (∫ z : ℝ, Real.log (∫ ξ : ℝ,
          Real.exp (u (Real.sqrt q₂ * z + Real.sqrt (1 - q₂) * ξ)) ∂gaussianReal 0 1)
          ∂gaussianReal 0 1)| ≤
      (1 / 2) * D₁ ^ 2 * |q₁ - q₂| := by
  refine norm_sub_le_of_continuousOn_Icc_of_hasDerivAt_Ioo
    (continuousOn_integral_log_integral_exp hu.continuous hu.abs_le)
    (fun q hq => ⟨-(1 / 2) * perceptronRhat u q,
      hasDerivAt_integral_log_integral_exp_q hu hq, ?_⟩) hq₂ hq₁
  have hm := rhat_mem_Icc hu.abs_deriv_le q
    (fun z => integrable_exp_comp_sqrt_mul_add_sqrt_one_sub_mul hu.measurable hu.le q z)
  have habs : |-(1 / 2) * perceptronRhat u q| = 1 / 2 * perceptronRhat u q := by
    rw [neg_mul, abs_neg, abs_of_nonneg (mul_nonneg one_half_pos.le hm.1)]
  rw [Real.norm_eq_abs, habs]
  exact mul_le_mul_of_nonneg_left hm.2 (by positivity)

/-- **Talagrand Section 2.4, Eq. (2.89) for the small-load solution at positive load:**
Given `D ∈ ℝ`, there exists `K(D) > 0` (chosen before `u, q, r, α`) such that whenever `u` satisfies
(2.7), `0 < α` with `α * K(D) < 1`, and `(q a, r a)` solves (2.68) for all `a` near `α` (the unique
small-load branch of Theorem 2.4.1 is such a family), the composite functional
`a ↦ F(a, r a, q a)` is differentiable at `α` with derivative
`𝔼 log 𝔼_ξ exp u(√(q α) z + √(1 - q α) ξ)`. This unconditionally covers both the
zero branch `perceptronRhat u 0 = 0` (where `(q, r) = (0, 0)` and `F` is affine in `α`) and the
interior branch `perceptronRhat u 0 > 0` (where `r α > 0`, `q α ∈ (0, 1)`, and
`(q, r)` are Lipschitz at `α`). -/
theorem exists_hasDerivAt_perceptronRSFunctional_small_load (D : ℝ) :
    ∃ K : ℝ, 0 < K ∧
      ∀ {u : ℝ → ℝ}, (∀ j < 3, Differentiable ℝ (iteratedDeriv j u)) →
        (∀ j ≤ 3, ∀ x, |iteratedDeriv j u x| ≤ D) →
        ∀ {q r : ℝ → ℝ} {α : ℝ}, 0 < α → α * K < 1 →
        (∀ᶠ a in 𝓝 α,
          q a = (∫ z : ℝ, Real.tanh (z * Real.sqrt (r a)) ^ 2 ∂gaussianReal 0 1) ∧
            r a = a * perceptronRhat u (q a)) →
        HasDerivAt (fun a => perceptronRSFunctional u a (r a) (q a))
          (∫ z : ℝ, Real.log (∫ ξ : ℝ,
            Real.exp (u (Real.sqrt (q α) * z + Real.sqrt (1 - q α) * ξ)) ∂gaussianReal 0 1)
            ∂gaussianReal 0 1) α := by
  obtain ⟨K, hK0, h_sub⟩ := exists_abs_rs_fixed_point_sub_le D
  obtain ⟨_, -, h_rhat⟩ := exists_hasDerivAt_rhat_abs_le D
  refine ⟨K + 1, by positivity, fun {u} hd hb q r α hα hαK hfix => ?_⟩
  obtain ⟨hu, -, -⟩ := smartPathPotential_two_of_iteratedDeriv hd hb
  obtain ⟨hqα, hrα⟩ := hfix.self_of_nhds
  rcases (perceptronRhat_nonneg u 0).eq_or_lt with h0 | h0
  · have hzero : ∀ᶠ a in 𝓝 α, q a = 0 ∧ r a = 0 := by
      filter_upwards [hfix, eventually_gt_nhds hα, (continuous_id.mul
        continuous_const).continuousAt.eventually_lt continuousAt_const hαK] with a ha ha0 haK
      have haK : a * (K + 1) < 1 := haK
      have h := h_sub hd hb ha0.le (by linarith) ha.1 ha.2
        (qb := 0) (rb := 0) (b := a) (by simp) (by rw [← h0, mul_zero])
      rw [sub_self, abs_zero, mul_zero, sub_zero] at h
      have hq0 := abs_nonpos_iff.1 h
      exact ⟨hq0, by rw [ha.2, hq0, ← h0, mul_zero]⟩
    rw [hzero.self_of_nhds.1]
    refine (((hasDerivAt_id α).mul_const _).const_add
      (∫ z : ℝ, Real.log (2 * Real.cosh 0) ∂gaussianReal 0 1)).congr_deriv (one_mul _)
        |>.congr_of_eventuallyEq ?_
    filter_upwards [hzero] with a ha
    simp [perceptronRSFunctional_def, ha.1, ha.2]
  · have hr_pos : 0 < r α := by
      refine lt_of_le_of_ne (hrα ▸ mul_nonneg hα.le (perceptronRhat_nonneg u _)) fun h => ?_
      have hq0 : q α = 0 := by rw [hqα, ← h]; simp
      rw [hq0] at hrα
      exact (mul_pos hα h0).ne (h.trans hrα)
    have hq_mem : q α ∈ Ioo (0 : ℝ) 1 := hqα ▸ integral_tanh_sq_sqrt_mem_Ioo hr_pos
    have hq : (fun a => q a - q α) =O[𝓝 α] fun a => a - α := by
      refine .of_bound (2 * D ^ 2) (hfix.mono fun a ha => ?_)
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_sub_comm (q a), abs_sub_comm a]
      exact h_sub hd hb hα.le (by linarith) hqα hrα ha.1 ha.2
    obtain ⟨R', hR, -⟩ := h_rhat hd hb hq_mem
    have hqc : Tendsto q (𝓝 α) (𝓝 (q α)) := tendsto_sub_nhds_zero_iff.1 (hq.trans_tendsto
      (tendsto_sub_nhds_zero_iff.2 tendsto_id))
    refine hasDerivAt_perceptronRSFunctional_alpha hu hr_pos hq_mem hqα hrα ?_ hq
    refine (((Asymptotics.isBigO_refl (fun a => a - α) _).mul
      ((hR.continuousAt.tendsto.comp hqc).isBigO_one ℝ)).congr_right (fun a => mul_one _) |>.add
        (((hR.isBigO_sub.comp_tendsto hqc).trans hq).const_mul_left α)).congr' ?_ .rfl
    filter_upwards [hfix] with a ha
    rw [ha.2, hrα]
    simp only [Function.comp_apply]
    ring

/-- **Talagrand Section 2.4, Eq. (2.89) right derivative at zero load `α = 0`:**
For a first-order bounded potential (`u` differentiable, `|u| ≤ B`, `|u'| ≤ D`; no second or third
derivative is needed), if `(q a, r a)` solves (2.68) for `a ∈ [0, δ)` (`δ > 0`), then
`(q 0, r 0) = (0, 0)` and `a ↦ F(a, r a, q a)` has right derivative
`𝔼 log 𝔼_ξ exp u(√(q 0) z + √(1 - q 0) ξ)` (`= log 𝔼_ξ exp u(ξ)`) at `0` within `[0, ∞)`. -/
theorem hasDerivWithinAt_perceptronRSFunctional_zero
    {u : ℝ → ℝ} {B D : ℝ} (hu : SmartPathPotential u B D)
    {q r : ℝ → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hq_fix : ∀ a ∈ Ico 0 δ,
      q a = ∫ z : ℝ, Real.tanh (z * Real.sqrt (r a)) ^ 2 ∂gaussianReal 0 1)
    (hr_fix : ∀ a ∈ Ico 0 δ, r a = a * perceptronRhat u (q a)) :
    HasDerivWithinAt (fun a => perceptronRSFunctional u a (r a) (q a))
      (∫ z : ℝ, Real.log (∫ ξ : ℝ,
        Real.exp (u (Real.sqrt (q 0) * z + Real.sqrt (1 - q 0) * ξ)) ∂gaussianReal 0 1)
        ∂gaussianReal 0 1)
      (Ici 0) 0 := by
  have hr0 : r 0 = 0 := by rw [hr_fix 0 ⟨le_rfl, hδ⟩, zero_mul]
  have hq0 : q 0 = 0 := by rw [hq_fix 0 ⟨le_rfl, hδ⟩, hr0]; simp
  have hr_mem {a : ℝ} (ha : a ∈ Ico 0 δ) : 0 ≤ r a ∧ r a ≤ D ^ 2 * a := by
    have hm := rhat_mem_Icc hu.abs_deriv_le (q a)
      (fun z => integrable_exp_comp_sqrt_mul_add_sqrt_one_sub_mul hu.measurable hu.le (q a) z)
    rw [hr_fix a ha, mul_comm (D ^ 2) a]
    exact ⟨mul_nonneg ha.1 hm.1, mul_le_mul_of_nonneg_left hm.2 ha.1⟩
  have hq_mem {a : ℝ} (ha : a ∈ Ico 0 δ) : q a ∈ Icc (0 : ℝ) 1 ∧ q a ≤ D ^ 2 * a := by
    rw [hq_fix a ha]
    exact ⟨integral_tanh_sq_sqrt_mem_Icc _,
      (integral_tanh_sq_sqrt_le (hr_mem ha).1).trans (hr_mem ha).2⟩
  have hbigO {f : ℝ → ℝ} (hf : ∀ a ∈ Ico 0 δ, 0 ≤ f a ∧ f a ≤ D ^ 2 * a) :
      f =O[𝓝[≥] 0] fun a => a - 0 := by
    refine .of_bound (D ^ 2) ?_
    filter_upwards [Ico_mem_nhdsGE hδ] with a ha
    rw [sub_zero, Real.norm_of_nonneg (hf a ha).1, Real.norm_of_nonneg ha.1]
    exact (hf a ha).2
  have hr_O := hbigO fun a ha => hr_mem ha
  have hr_t : Tendsto r (𝓝[≥] 0) (𝓝[≥] 0) := tendsto_nhdsGE_of_le_mul hδ fun _ ha => hr_mem ha
  have hq_t : Tendsto q (𝓝[≥] 0) (𝓝[≥] 0) :=
    tendsto_nhdsGE_of_le_mul hδ fun _ ha => ⟨(hq_mem ha).1.1, (hq_mem ha).2⟩
  have hC := (hasDerivWithinAt_integral_log_two_cosh_sqrt_zero.isLittleO.comp_tendsto
    hr_t).trans_isBigO (hr_O.congr_left fun a => (sub_zero (r a)).symm)
  have hrq := hr_O.mul_isLittleO ((Asymptotics.isLittleO_one_iff ℝ).2
    (tendsto_nhds_of_tendsto_nhdsWithin hq_t))
  have hψ := (continuousOn_integral_log_integral_exp hu.continuous hu.abs_le 0
    ⟨le_rfl, zero_le_one⟩).tendsto.comp (tendsto_nhdsWithin_iff.2
      ⟨tendsto_nhds_of_tendsto_nhdsWithin hq_t, by
        filter_upwards [Ico_mem_nhdsGE hδ] with a ha using (hq_mem ha).1⟩)
  have hψ' := (Asymptotics.isBigO_refl (fun a : ℝ => a - 0) (𝓝[≥] 0)).mul_isLittleO
    ((Asymptotics.isLittleO_one_iff ℝ).2 (tendsto_sub_nhds_zero_iff.2 hψ))
  rw [hasDerivWithinAt_iff_isLittleO]
  refine ((hC.add ((hrq.congr_right fun a => mul_one _).const_mul_left (1 / 2))).add
    (hψ'.congr_right fun a => mul_one _)).congr_left fun a => ?_
  simp only [perceptronRSFunctional_def, Function.comp_apply, hr0, hq0, sub_zero, smul_eq_mul]
  ring

/-- **Talagrand Section 2.4, Eq. (2.89) for the solution branch of Theorem 2.4.1.**
Given `D`, there is `K(D) > 0` such that for every `u` satisfying (2.7) there are functions
`q, r : ℝ → ℝ` with `(q a, r a)` solving (2.68) for every load `a ≥ 0` with `a * K(D) ≤ 1` (the
unique solution of Theorem 2.4.1), and the composite functional `a ↦ F(a, r a, q a)` has derivative
`𝔼 log 𝔼_ξ exp u(√(q α) z + √(1 - q α) ξ)` at every `α ∈ (0, 1 / K(D))`, and the corresponding right
derivative at `0` within `[0, ∞)`. No solution family is assumed. -/
theorem exists_branch_hasDerivAt_perceptronRSFunctional (D : ℝ) :
    ∃ K : ℝ, 0 < K ∧
      ∀ {u : ℝ → ℝ}, (∀ j < 3, Differentiable ℝ (iteratedDeriv j u)) →
        (∀ j ≤ 3, ∀ x, |iteratedDeriv j u x| ≤ D) →
        ∃ q r : ℝ → ℝ,
          (∀ a, 0 ≤ a → a * K ≤ 1 →
            q a = (∫ z : ℝ, Real.tanh (z * Real.sqrt (r a)) ^ 2 ∂gaussianReal 0 1) ∧
              r a = a * perceptronRhat u (q a)) ∧
          (∀ α, 0 < α → α * K < 1 →
            HasDerivAt (fun a => perceptronRSFunctional u a (r a) (q a))
              (∫ z : ℝ, Real.log (∫ ξ : ℝ,
                Real.exp (u (Real.sqrt (q α) * z + Real.sqrt (1 - q α) * ξ)) ∂gaussianReal 0 1)
                ∂gaussianReal 0 1) α) ∧
          HasDerivWithinAt (fun a => perceptronRSFunctional u a (r a) (q a))
            (∫ z : ℝ, Real.log (∫ ξ : ℝ,
              Real.exp (u (Real.sqrt (q 0) * z + Real.sqrt (1 - q 0) * ξ)) ∂gaussianReal 0 1)
              ∂gaussianReal 0 1) (Ici 0) 0 := by
  obtain ⟨K₁, hK₁, h_small⟩ := exists_hasDerivAt_perceptronRSFunctional_small_load D
  obtain ⟨K₂, hK₂, h_uniq⟩ := exists_unique_rs_fixed_point D
  let K : ℝ := max K₁ K₂
  have hK_pos : 0 < K := lt_of_lt_of_le hK₁ (le_max_left _ _)
  refine ⟨K, hK_pos, ?_⟩
  intro u hd hb
  have hex : ∀ a : ℝ, 0 ≤ a → a * K ≤ 1 → ∃ p : ℝ × ℝ,
      p.1 = (∫ z : ℝ, Real.tanh (z * Real.sqrt p.2) ^ 2 ∂gaussianReal 0 1) ∧
        p.2 = a * perceptronRhat u p.1 := fun a ha0 haK =>
    (h_uniq hd hb ha0
      ((mul_le_mul_of_nonneg_left (le_max_right _ _) ha0).trans haK)).exists
  choose! P hspec using hex
  obtain ⟨hu, -, -⟩ := smartPathPotential_two_of_iteratedDeriv hd hb
  refine ⟨fun a => (P a).1, fun a => (P a).2, hspec, ?_, ?_⟩
  · intro α hα_pos hαK
    have hαK₁ : α * K₁ < 1 :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_left (le_max_left _ _) hα_pos.le) hαK
    refine h_small hd hb hα_pos hαK₁ ?_
    have hev : ∀ᶠ a in 𝓝 α, 0 < a ∧ a * K < 1 :=
      (eventually_gt_nhds hα_pos).and
        ((continuous_id.mul continuous_const).continuousAt.eventually_lt
          continuousAt_const hαK)
    filter_upwards [hev] with a ha
    exact hspec a ha.1.le ha.2.le
  · refine hasDerivWithinAt_perceptronRSFunctional_zero hu.toSmartPathPotential
      (δ := 1 / K) (by positivity) (fun a ha => (hspec a ha.1 ?_).1)
      (fun a ha => (hspec a ha.1 ?_).2)
    all_goals exact ((lt_div_iff₀ hK_pos).1 ha.2).le

/-- **Second-order increment bound along the replica-symmetric solution branch (the `F''` step of
Talagrand's second proof of Theorem 2.4.2).**
Given `D ∈ ℝ`, there exists `K(D) > 0` such that for every `u` satisfying (2.7) there are functions
`q, r : ℝ → ℝ` solving (2.68) for every load `a ≥ 0` with `a * K(D) ≤ 1` (the unique branch of
Theorem 2.4.1), for which `F'(a) = 𝔼 log 𝔼_ξ exp u(√(q a) z + √(1 - q a) ξ)` is `D⁴`-Lipschitz on
`[0, 1 / K(D)]` and every `a, b ∈ [0, 1 / K(D)]` satisfies
$$|F(b) - F(a) - (b - a)\,F'(a)| \le \frac{D^4}{2}\,(b - a)^2,$$
so `|F((M + 1) / (N + 1)) - F(M / (N + 1)) - (N + 1)⁻¹ F'(M / (N + 1))| ≤ D⁴ / (2 (N + 1)²)`. -/
theorem exists_branch_taylor_perceptronRSFunctional_le (D : ℝ) :
    ∃ K : ℝ, 0 < K ∧
      ∀ {u : ℝ → ℝ}, (∀ j < 3, Differentiable ℝ (iteratedDeriv j u)) →
        (∀ j ≤ 3, ∀ x, |iteratedDeriv j u x| ≤ D) →
        ∃ q r : ℝ → ℝ,
          (∀ a, 0 ≤ a → a * K ≤ 1 →
            q a = (∫ z : ℝ, Real.tanh (z * Real.sqrt (r a)) ^ 2 ∂gaussianReal 0 1) ∧
              r a = a * perceptronRhat u (q a)) ∧
          (∀ a b, 0 ≤ a → a * K ≤ 1 → 0 ≤ b → b * K ≤ 1 →
            |(∫ z : ℝ, Real.log (∫ ξ : ℝ,
                  Real.exp (u (Real.sqrt (q a) * z + Real.sqrt (1 - q a) * ξ)) ∂gaussianReal 0 1)
                  ∂gaussianReal 0 1) -
              (∫ z : ℝ, Real.log (∫ ξ : ℝ,
                  Real.exp (u (Real.sqrt (q b) * z + Real.sqrt (1 - q b) * ξ)) ∂gaussianReal 0 1)
                  ∂gaussianReal 0 1)| ≤
              D ^ 4 * |a - b|) ∧
          (∀ a b, 0 ≤ a → a * K ≤ 1 → 0 ≤ b → b * K ≤ 1 →
            |perceptronRSFunctional u b (r b) (q b) - perceptronRSFunctional u a (r a) (q a) -
                (b - a) * ∫ z : ℝ, Real.log (∫ ξ : ℝ,
                  Real.exp (u (Real.sqrt (q a) * z + Real.sqrt (1 - q a) * ξ)) ∂gaussianReal 0 1)
                  ∂gaussianReal 0 1| ≤
              (D ^ 4 / 2) * (b - a) ^ 2) := by
  obtain ⟨K₁, hK₁, h_branch⟩ := exists_branch_hasDerivAt_perceptronRSFunctional D
  obtain ⟨K₂, hK₂, h_sub⟩ := exists_abs_rs_fixed_point_sub_le D
  refine ⟨2 * K₁ + K₂, by positivity, fun {u} hd hb => ?_⟩
  obtain ⟨hu, -, -⟩ := smartPathPotential_two_of_iteratedDeriv hd hb
  obtain ⟨q, r, hspec, hder_pos, hder_zero⟩ := h_branch hd hb
  have hK {a : ℝ} (ha0 : 0 ≤ a) (haK : a * (2 * K₁ + K₂) ≤ 1) : a * K₁ < 1 ∧ a * K₂ ≤ 1 := by
    have h1 := mul_nonneg ha0 hK₁.le
    have h2 := mul_nonneg ha0 hK₂
    constructor <;> linarith
  have hlip (a b : ℝ) (ha0 : 0 ≤ a) (haK : a * (2 * K₁ + K₂) ≤ 1) (hb0 : 0 ≤ b)
      (hbK : b * (2 * K₁ + K₂) ≤ 1) :
      |(∫ z : ℝ, Real.log (∫ ξ : ℝ,
          Real.exp (u (√(q a) * z + √(1 - q a) * ξ)) ∂gaussianReal 0 1) ∂gaussianReal 0 1) -
        (∫ z : ℝ, Real.log (∫ ξ : ℝ,
          Real.exp (u (√(q b) * z + √(1 - q b) * ξ)) ∂gaussianReal 0 1) ∂gaussianReal 0 1)| ≤
        D ^ 4 * |a - b| := by
    obtain ⟨hqa, hra⟩ := hspec a ha0 (hK ha0 haK).1.le
    obtain ⟨hqb, hrb⟩ := hspec b hb0 (hK hb0 hbK).1.le
    refine (abs_integral_log_integral_exp_sub_le_mul_abs_sub hu
      (hqa ▸ integral_tanh_sq_sqrt_mem_Icc _) (hqb ▸ integral_tanh_sq_sqrt_mem_Icc _)).trans ?_
    exact (mul_le_mul_of_nonneg_left (h_sub hd hb ha0 (hK ha0 haK).2 hqa hra hqb hrb)
      (by positivity)).trans_eq (by ring)
  refine ⟨q, r, fun a ha0 haK => hspec a ha0 (hK ha0 haK).1.le, hlip, fun a b ha0 haK hb0 hbK => ?_⟩
  have hseg {t : ℝ} (ht : t ∈ uIcc a b) : 0 ≤ t ∧ t * (2 * K₁ + K₂) ≤ 1 := by
    refine ⟨(le_inf ha0 hb0).trans ht.1,
      (mul_le_mul_of_nonneg_right ht.2 (by positivity)).trans ?_⟩
    rcases max_cases a b with h | h <;> rw [h.1] <;> assumption
  have h := norm_sub_sub_smul_le_of_norm_deriv_sub_le_mul_abs (x₀ := a) (x := b) (L := D ^ 4)
    (f := fun a => perceptronRSFunctional u a (r a) (q a))
    (f' := fun a => ∫ z : ℝ, Real.log (∫ ξ : ℝ,
      Real.exp (u (√(q a) * z + √(1 - q a) * ξ)) ∂gaussianReal 0 1) ∂gaussianReal 0 1)
    (fun t ht => by
      rcases (hseg ht).1.eq_or_lt with rfl | h0
      · exact hder_zero.mono fun _ hs => (hseg hs).1
      · exact (hder_pos t h0 (hK h0.le (hseg ht).2).1).hasDerivWithinAt)
    fun t ht => hlip t a (hseg ht).1 (hseg ht).2 ha0 haK
  simpa only [Real.norm_eq_abs, smul_eq_mul, sq_abs] using h

end VariationalCalculus

end SpinGlasses
