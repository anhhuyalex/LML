/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.TiltedZeroTemperature
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Smoothing.LogSmoothing
import LeanMachineLearning.ForMathlib.Probability.Gibbs.LogPartitionSqrtPath
import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaConfinedSteinBound

public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.BoundedTilted
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
public import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaConfinedStein
import LeanMachineLearning.ForMathlib.Probability.Gibbs.TiltedSecondOrder

/-!
# Log-partition differentiation along a square-root cavity path under quadratic confinement

Given a confined base energy `E₀ ω x ≤ B₀ ω ‖x‖ - κ ‖x‖²` (`κ > 0`) on a finite-dimensional
normed space `E` with additive Haar measure `μ`, consider the log-partition average
```
φ(v) = ∫ ω, ∫ w, log ∫ p : E × ℝ, exp (u (S_v(w, p))) d((μ.tilted (E₀ ω)) × 𝒩(0, 1)) dγ(w) dP₀(ω)
```
where `S_v(w, (x, ξ)) = √v (X x ⬝ᵥ w) + √(1 - v) (Y ⬝ᵥ w + c_ξ ξ)`, `X x ⬝ᵥ Y = 0`, and
`u ≤ 0` has bounded first two derivatives.

The general theorems of `Gibbs/LogPartitionSqrtPath` give continuity and the derivative under the
expectations. Their hypotheses follow from one bound for the averages of functions of polynomial
growth, `exists_forall_abs_integral_pi_tilted_prod_gaussianReal_sqrt_le`. Gaussian integration by
parts for a single replica (`integral_sqrt_path_velocity_mul_prod_pi_tilted`) yields
`ContinuousOn φ [0, 1]` and, for `v ∈ (0, 1)`,
```
φ'(v) = (1 / 2) * (
  𝔼 [ ν_v ( (X(x¹) ⬝ᵥ X(x¹) - (Y ⬝ᵥ Y + c_ξ²)) (u'' + u'²)(S_v(w, p¹)) ) ] -
  𝔼 [ ν_v^⊗2 ( (X(x¹) ⬝ᵥ X(x²) - Y ⬝ᵥ Y) u'(S_v(w, p¹)) u'(S_v(w, p²)) ) ] ).
```
This is the model-free core of Talagrand, *Spin Glasses*, Vol. I, Lemma 3.3.5.

## Main declarations

* `MeasureTheory.continuousOn_integral_log_integral_exp_tilted_prod_gaussianReal_sqrt`:
  continuity of `φ` on `[0, 1]`. It needs neither `X x ⬝ᵥ Y = 0` nor a second derivative of `u`.
* `MeasureTheory.hasDerivAt_and_continuousOn_log_integral_exp_comp_measurePreserving`: the same
  with the disorder and the Gaussian vector read from one variable.
* `MeasureTheory.hasDerivAt_and_continuousOn_log_integral_exp_tilted_prod_gaussianReal_sqrt`:
  continuity on `[0, 1]` and derivative-by-parts formula on `(0, 1)` for `φ`.
* `MeasureTheory.integrable_log_integral_exp_of_confining`,
  `MeasureTheory.integrable_log_integral_exp_sum_comp_inner`: integrability of the log
  partition function, in general and for random linear constraints.
* `MeasureTheory.isProbabilityMeasure_tilted_of_confining`.

The moment hypothesis makes the disorder measure `P₀` finite.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology BigOperators RealInnerProductSpace

namespace MeasureTheory

section LogPartitionConfined

/-- A quadratically confined exponent defines a probability tilt of a Haar measure. -/
theorem isProbabilityMeasure_tilted_of_confining {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] {κ A B : ℝ} (hκ : 0 < κ) {e : E → ℝ}
    (he : Measurable e) (hc : ∀ x, e x ≤ A + B * ‖x‖ - κ * ‖x‖ ^ 2) :
    IsProbabilityMeasure (μ.tilted e) :=
  isProbabilityMeasure_tilted (integrable_exp_of_confining hκ he.aestronglyMeasurable hc)

section SqrtPath

variable {Ω E K : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
  [Fintype K] {P₀ : Measure Ω} {κ : ℝ} (hκ : 0 < κ) {B₀ c₀ : Ω → ℝ} (hB₀ : ∀ ω, 0 ≤ B₀ ω)
  (hmom : ∀ deg : ℕ, Integrable (fun ω => (1 + B₀ ω + c₀ ω) ^ deg) P₀)
  {E₀ : Ω → E → ℝ} (hE₀m : Measurable fun p : Ω × E => E₀ p.1 p.2)
  (hE₀_conf : ∀ ω x, E₀ ω x ≤ B₀ ω * ‖x‖ - κ * ‖x‖ ^ 2)
  (hE₀_low : ∀ ω x, ‖x‖ ≤ 1 → -c₀ ω ≤ E₀ ω x)
  (X : E → K → ℝ) (Y : K → ℝ) (hXm : ∀ k, Measurable fun x => X x k)
  {L_X : ℝ} {n_X : ℕ} (hXb : ∀ k x, |X x k| ≤ L_X * (1 + ‖x‖) ^ n_X)
  (horth : ∀ x, X x ⬝ᵥ Y = 0) (c_ξ : ℝ)
  {u : ℝ → ℝ} (hu : Differentiable ℝ u) (hu₂ : Differentiable ℝ (deriv u)) (hu0 : ∀ x, u x ≤ 0)
  {D₁ D₂ : ℝ} (hD₁ : ∀ x, |deriv u x| ≤ D₁) (hD₂ : ∀ x, |deriv (deriv u) x| ≤ D₂)

/-- The law of the shared Gaussian vector `w`. -/
local notation "γK" => Measure.pi fun _ : K => gaussianReal 0 1

/-- The field `√v (X x ⬝ᵥ w) + √(1 - v) (Y ⬝ᵥ w + c_ξ ξ)` at the state `p = (x, ξ)`. -/
local notation "S[" v ", " w ", " p "]" =>
  Real.sqrt v * (X (Prod.fst p) ⬝ᵥ w) + Real.sqrt (1 - v) * (Y ⬝ᵥ w + c_ξ * Prod.snd p)

/-- The Gibbs law of one replica for the energy `E₀ ω x + u (S[v, w, (x, ξ)])`. -/
local notation "ν[" ω ", " v ", " w "]" =>
  Measure.tilted (μ.prod (gaussianReal 0 1)) fun p : E × ℝ => E₀ ω (Prod.fst p) + u (S[v, w, p])

/-- The base law of one replica: the Gibbs law for `E₀ ω`, and a standard Gaussian coordinate. -/
local notation "ρ[" ω "]" => Measure.prod (μ.tilted (E₀ ω)) (gaussianReal 0 1)

/-- The random log-partition function. -/
local notation "logZ[" ω ", " v ", " w "]" =>
  Real.log (∫ p : E × ℝ, Real.exp (u (S[v, w, p])) ∂ρ[ω])

/-- An average over one replica is an average for the product over the type `Unit`. -/
private lemma integral_pi_unit {α : Type*} [MeasurableSpace α] (ν : Measure α)
    (G : α → ℝ) : ∫ σ : Unit → α, G (σ ()) ∂(Measure.pi fun _ => ν) = ∫ p, G p ∂ν :=
  (measurePreserving_funUnique ν Unit).integral_comp
    (MeasurableEquiv.funUnique Unit α).measurableEmbedding G

include hκ hB₀ hmom hE₀m hE₀_conf hE₀_low hXm hXb hu hu0 hD₁ in
/-- **One integrable bound for one replica.** The averages of the functions which are at most
linear in `w` and of polynomial growth in the state have a bound which is integrable in the disorder
and the same for all `v ∈ [0, 1]`. -/
private lemma exists_integrable_forall_integral_abs_le (m : ℕ) :
    ∃ M : Ω × (K → ℝ) → ℝ, Integrable M (P₀.prod γK) ∧ ∀ v ∈ Icc (0 : ℝ) 1,
      ∀ (q : Ω × (K → ℝ)) {g : E × ℝ → ℝ} {C : ℝ}, 0 ≤ C →
        (∀ p, |g p| ≤ C * (1 + ∑ k, |q.2 k|) * (1 + ‖p‖) ^ m) →
        ∫ p, |g p| ∂ν[q.1, v, q.2] ≤ C * M q := by
  have hP₀ : IsFiniteMeasure P₀ := (integrable_const_iff_isFiniteMeasure one_ne_zero).1
    (by simpa only [pow_zero] using hmom 0 : Integrable (fun _ => (1 : ℝ)) P₀)
  obtain ⟨W, hW0, hWi, hW⟩ := exists_forall_abs_integral_pi_tilted_prod_gaussianReal_sqrt_le
    (ι := Unit) μ hκ hB₀ hE₀m hE₀_conf hE₀_low X Y hXm hXb c_ξ hu hu0 hD₁ m
  refine ⟨fun q => (1 + B₀ q.1 + c₀ q.1) ^ (m * Fintype.card Unit) *
    ((1 + ∑ k, |q.2 k|) ^ 1 * W q.2), (hmom _).mul_prod (hWi 1), fun v hv q g C hC hg => ?_⟩
  have hum : Measurable u := hu.continuous.measurable
  have hE : Measurable (E₀ q.1) := hE₀m.of_uncurry_left
  have hs : 0 ≤ ∑ k, |q.2 k| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hb := (hW hv.1 hv.2 (G := fun _ σ => (1 + ‖σ ()‖) ^ m) (by fun_prop) zero_le_one
    fun w σ => by
      rw [abs_of_nonneg (by positivity), Fintype.prod_unique, one_mul]).2 q.1 q.2
  have hi : Integrable (fun p : E × ℝ => (1 + ‖p‖) ^ m) ν[q.1, v, q.2] := by
    simp only [tilted_prod_gaussianReal_zero_one]
    exact (memLp_of_poly_bound_of_confining (μ := μ.prod volume) (lt_min hκ one_half_pos)
      (by fun_prop [dotProduct]) (prod_gaussian_exponent_confining hκ (hB₀ q.1) (hE₀_conf q.1)
        hu0 _) (by fun_prop) (C := 1) (m := m)
      (fun p => by rw [Real.norm_of_nonneg (by positivity), one_mul]) 1).integrable le_rfl
  rw [integral_pi_unit ν[q.1, v, q.2] fun p => (1 + ‖p‖) ^ m] at hb
  refine (integral_mono_of_nonneg (ae_of_all _ fun p => abs_nonneg _) (hi.const_mul _)
    (ae_of_all _ hg)).trans ?_
  rw [integral_const_mul]
  refine (mul_le_mul_of_nonneg_left ((le_abs_self _).trans hb) (by positivity)).trans_eq ?_
  ring

omit [Fintype K] in
include hκ hE₀m hE₀_conf in
/-- The base law of one replica is a probability measure, and its tilts are the Gibbs laws. -/
private lemma isProbabilityMeasure_and_tilted_eq (ω : Ω) :
    IsProbabilityMeasure ρ[ω] ∧ ∀ U : E × ℝ → ℝ,
      ρ[ω].tilted U = (μ.prod (gaussianReal 0 1)).tilted fun p => E₀ ω p.1 + U p := by
  obtain ⟨h1, h2⟩ := tilted_prod_gaussianReal_add_eq_tilted_tilted μ hκ
    (hE₀m.of_uncurry_left (x := ω)) (hE₀_conf ω)
  rw [tilted_prod_comp_fst] at h1
  exact ⟨h1, fun U => by rw [h2, tilted_prod_comp_fst]⟩

include hκ hB₀ hmom hE₀m hE₀_conf hE₀_low hXm hXb hu hu0 hD₁ in
/-- Along the square-root path the log-partition function is measurable in the disorder, and
bounded on `v ∈ [0, 1]` by one integrable function. -/
private lemma measurable_and_exists_integrable_bound_logZ :
    (∀ v : ℝ, Measurable fun q : Ω × (K → ℝ) => logZ[q.1, v, q.2]) ∧
      ∃ b : Ω × (K → ℝ) → ℝ, Integrable b (P₀.prod γK) ∧
        ∀ v ∈ Icc (0 : ℝ) 1, ∀ q : Ω × (K → ℝ), |logZ[q.1, v, q.2]| ≤ b q := by
  have hum : Measurable u := hu.continuous.measurable
  obtain ⟨M, hM, hMb⟩ := exists_integrable_forall_integral_abs_le μ hκ hB₀ hmom hE₀m hE₀_conf
    hE₀_low X Y hXm hXb c_ξ (differentiable_const 0) (fun _ => le_rfl) (D₁ := 0) (by simp) (n_X + 1)
  have hD₁0 : 0 ≤ D₁ := (abs_nonneg _).trans (hD₁ 0)
  refine ⟨fun v => ?_, _, hM.const_mul (|u 0| + D₁ * (1 * (|L_X| + ∑ k, |Y k| + |c_ξ|))),
    fun v hv q => ?_⟩
  · simp only [← tilted_prod_comp_fst]
    exact Real.measurable_log.comp (measurable_integral_tilted_dep
      (e := fun (q : Ω × (K → ℝ)) (p : E × ℝ) => E₀ q.1 p.1)
      (Y := fun (q : Ω × (K → ℝ)) (p : E × ℝ) => Real.exp (u (S[v, q.2, p])))
      (by fun_prop) (by fun_prop [dotProduct]))
  obtain ⟨hρ, hρt⟩ := isProbabilityMeasure_and_tilted_eq μ hκ hE₀m hE₀_conf q.1
  have hg (p : E × ℝ) : |u (S[v, q.2, p])| ≤ (|u 0| + D₁ * (1 * (|L_X| + ∑ k, |Y k| + |c_ξ|))) *
      (1 + ∑ k, |q.2 k|) * (1 + ‖p‖) ^ (n_X + 1) := by
    have h {x : ℝ} (hx : x ≤ 1) : |Real.sqrt x| ≤ 1 :=
      (abs_of_nonneg (Real.sqrt_nonneg _)).trans_le (Real.sqrt_le_one.2 hx)
    have hs : 0 ≤ ∑ k, |q.2 k| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have h1 : 1 ≤ (1 + ∑ k, |q.2 k|) * (1 + ‖p‖) ^ (n_X + 1) := one_le_mul_of_one_le_of_one_le
      (by linarith) (one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg _)))
    refine (norm_le_norm_zero_add_of_norm_deriv_le hu hD₁ _).trans ((add_le_add
      (le_mul_of_one_le_right (abs_nonneg (u 0)) h1) (mul_le_mul_of_nonneg_left
        (abs_mul_dotProduct_add_mul_dotProduct_add_le hXb Y (h hv.2) (h (sub_le_self 1 hv.1)) c_ξ
          q.2 p) hD₁0)).trans_eq ?_)
    ring
  have hi : Integrable (fun p => u (S[v, q.2, p])) ρ[q.1] := by
    rw [← tilted_prod_comp_fst]
    exact integrable_tilted_prod_gaussianReal_base_of_poly μ hκ hE₀m.of_uncurry_left
      (hE₀_conf q.1) (by fun_prop [dotProduct]) hg
  refine (abs_log_integral_exp_le_exp_mul_integral_abs hi le_rfl
    (ae_of_all _ fun _ => hu0 _)).trans ?_
  rw [Real.exp_zero, one_mul]
  have h := hMb v hv q (by positivity) hg
  simpa only [add_zero, tilted_prod_comp_fst] using h

include hκ hB₀ hmom hE₀m hE₀_conf hE₀_low hXm hXb hu hu0 hD₁ in
/-- **Continuity on `[0, 1]` of the disorder-averaged log-partition function** along a
square-root cavity path under quadratic confinement. No orthogonality between `X` and `Y` and no
second derivative of `u` is needed. -/
theorem continuousOn_integral_log_integral_exp_tilted_prod_gaussianReal_sqrt :
    ContinuousOn (fun v : ℝ => ∫ ω, ∫ w : K → ℝ, Real.log (∫ p : E × ℝ,
        Real.exp (u (Real.sqrt v * (X p.1 ⬝ᵥ w) + Real.sqrt (1 - v) * (Y ⬝ᵥ w + c_ξ * p.2)))
        ∂((μ.tilted (E₀ ω)).prod (gaussianReal 0 1)))
        ∂(Measure.pi fun _ : K => gaussianReal 0 1) ∂P₀) (Icc 0 1) := by
  have hP₀ : IsFiniteMeasure P₀ := (integrable_const_iff_isFiniteMeasure one_ne_zero).1
    (by simpa only [pow_zero] using hmom 0 : Integrable (fun _ => (1 : ℝ)) P₀)
  obtain ⟨hm, b, hb, hbd⟩ := measurable_and_exists_integrable_bound_logZ μ hκ hB₀ hmom hE₀m
    hE₀_conf hE₀_low X Y hXm hXb c_ξ hu hu0 hD₁
  have hρ (q : Ω × (K → ℝ)) := (isProbabilityMeasure_and_tilted_eq μ hκ hE₀m hE₀_conf q.1).1
  exact (continuousOn_integral_log_integral_exp_sqrt_path (P := P₀.prod γK)
    (ρ := fun q : Ω × (K → ℝ) => ρ[q.1]) (A := fun q p => X p.1 ⬝ᵥ q.2)
    (C := fun q p => Y ⬝ᵥ q.2 + c_ξ * p.2) hu.continuous hu0 (fun q => by fun_prop [dotProduct])
    (fun q => by fun_prop) (fun v _ => (hm v).aestronglyMeasurable) hb
    fun v hv => ae_of_all _ (hbd v hv)).congr fun v hv => (integral_prod _
      (hb.mono' (hm v).aestronglyMeasurable (ae_of_all _ (hbd v hv)))).symm

include hκ hE₀m hE₀_conf hXm hXb horth hu hu₂ hu0 hD₁ hD₂ in
/-- Integration by parts for the velocity of one replica. -/
private lemma integral_velocity_mul_deriv (ω : Ω) {v₀ : ℝ} (hv₀ : v₀ ∈ Ioo (0 : ℝ) 1) :
    ∫ w, ∫ p : E × ℝ,
        ((X p.1 ⬝ᵥ w) / (2 * Real.sqrt v₀) - (Y ⬝ᵥ w + c_ξ * p.2) / (2 * Real.sqrt (1 - v₀))) *
          deriv u (S[v₀, w, p]) ∂ν[ω, v₀, w] ∂γK =
      (1 / 2) * (
        (∫ w, ∫ p : E × ℝ, (X p.1 ⬝ᵥ X p.1 - (Y ⬝ᵥ Y + c_ξ ^ 2)) *
            (deriv (deriv u) (S[v₀, w, p]) + deriv u (S[v₀, w, p]) ^ 2) ∂ν[ω, v₀, w] ∂γK) -
        (∫ w, ∫ σ : Fin 2 → E × ℝ, (X (σ 0).1 ⬝ᵥ X (σ 1).1 - Y ⬝ᵥ Y) *
            deriv u (S[v₀, w, σ 0]) * deriv u (S[v₀, w, σ 1])
          ∂(Measure.pi fun _ : Fin 2 => ν[ω, v₀, w]) ∂γK)) := by
  have h := integral_sqrt_path_velocity_mul_prod_pi_tilted (R := Unit) μ hκ
    (hE₀m.of_uncurry_left (x := ω)) (hE₀_conf ω) X Y hXm
    hXb horth c_ξ hu hu0 hD₁ (fun _ => deriv u) (fun _ => hu₂) (fun _ => hD₁) (fun _ => hD₂)
    (f := fun _ => 1) measurable_const (C_f := 1) (m_f := 0) (fun _ => by simp) hv₀ ()
  -- relabel `some ()` and `none` as the replicas `0` and `1`
  let e : Fin 2 ≃ Option Unit :=
    finSuccEquivLast.trans (Equiv.optionCongr (Equiv.ofUnique (Fin 1) Unit))
  have htwo (w : K → ℝ) (G : E × ℝ → E × ℝ → ℝ) :
      ∫ σ : Option Unit → E × ℝ, G (σ (some ())) (σ none) ∂(Measure.pi fun _ => ν[ω, v₀, w]) =
        ∫ σ : Fin 2 → E × ℝ, G (σ 0) (σ 1) ∂(Measure.pi fun _ => ν[ω, v₀, w]) := by
    refine ((measurePreserving_piCongrLeft (fun _ : Option Unit => ν[ω, v₀, w]) e).integral_comp'
      _).symm.trans (integral_congr_ae (ae_of_all _ fun σ => ?_))
    exact congrArg₂ G
      (MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : Option Unit => E × ℝ) e σ 0)
      (MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : Option Unit => E × ℝ) e σ 1)
  simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.erase_singleton, Finset.sum_empty,
    Finset.prod_empty, Finset.prod_singleton, Fintype.card_unit, Nat.cast_one, one_mul, mul_one,
    add_zero] at h
  refine (integral_congr_ae (ae_of_all _ fun w => ?_)).trans (h.trans (congrArg _ (congrArg₂ _
    (integral_congr_ae (ae_of_all _ fun w => ?_)) (integral_congr_ae (ae_of_all _ fun w => ?_)))))
  · refine Eq.trans (integral_congr_ae (ae_of_all _ fun p => ?_))
      (integral_pi_unit ν[ω, v₀, w] fun p =>
      (1 / (2 * Real.sqrt v₀) * (X p.1 ⬝ᵥ w) +
        -(1 / (2 * Real.sqrt (1 - v₀))) * (Y ⬝ᵥ w + c_ξ * p.2)) * deriv u (S[v₀, w, p])).symm
    ring
  · refine (integral_pi_unit ν[ω, v₀, w] fun p => (X p.1 ⬝ᵥ X p.1 - (Y ⬝ᵥ Y + c_ξ ^ 2)) *
      (deriv (deriv u) (S[v₀, w, p]) + deriv u (S[v₀, w, p]) * deriv u (S[v₀, w, p]))).trans
        (integral_congr_ae (ae_of_all _ fun p => ?_))
    ring
  · exact htwo w fun p q => (X p.1 ⬝ᵥ X q.1 - Y ⬝ᵥ Y) * deriv u (S[v₀, w, p]) *
      deriv u (S[v₀, w, q])

include hκ hB₀ hmom hE₀m hE₀_conf hE₀_low hXm hXb hu hu0 hD₁ hD₂ in
/-- The two covariance terms of the derivative are integrable in the disorder. -/
private lemma integrable_covariance_terms {v₀ : ℝ} (hv₀ : v₀ ∈ Icc (0 : ℝ) 1) :
    Integrable (fun q : Ω × (K → ℝ) => ∫ p : E × ℝ, (X p.1 ⬝ᵥ X p.1 - (Y ⬝ᵥ Y + c_ξ ^ 2)) *
          (deriv (deriv u) (S[v₀, q.2, p]) + deriv u (S[v₀, q.2, p]) ^ 2) ∂ν[q.1, v₀, q.2])
        (P₀.prod γK) ∧
      Integrable (fun q : Ω × (K → ℝ) => ∫ σ : Fin 2 → E × ℝ,
          (X (σ 0).1 ⬝ᵥ X (σ 1).1 - Y ⬝ᵥ Y) * deriv u (S[v₀, q.2, σ 0]) * deriv u (S[v₀, q.2, σ 1])
        ∂(Measure.pi fun _ : Fin 2 => ν[q.1, v₀, q.2])) (P₀.prod γK) := by
  constructor
  · refine (integrable_prod_pi_tilted_prod_gaussianReal_sqrt (ι := Unit) μ P₀ hκ hB₀ hmom hE₀m
      hE₀_conf hE₀_low X Y hXm hXb c_ξ hu hu0 hD₁ hv₀.1 hv₀.2
      (G := fun w σ => (X (σ ()).1 ⬝ᵥ X (σ ()).1 - (Y ⬝ᵥ Y + c_ξ ^ 2)) *
        (deriv (deriv u) (S[v₀, w, σ ()]) + deriv u (S[v₀, w, σ ()]) ^ 2))
      (by fun_prop [dotProduct]) fun w σ => (abs_mul_le_mul_of_abs_le
        (abs_variance_le_mul_prod hXb c_ξ σ ())
        (abs_deriv_deriv_add_sq_deriv_le hD₁ hD₂ _)).trans_eq
          (mul_right_comm _ _ _)).congr
      (ae_of_all _ fun q => integral_pi_unit _ fun p => (X p.1 ⬝ᵥ X p.1 - (Y ⬝ᵥ Y + c_ξ ^ 2)) *
        (deriv (deriv u) (S[v₀, q.2, p]) + deriv u (S[v₀, q.2, p]) ^ 2))
  · refine (integrable_prod_pi_tilted_prod_gaussianReal_sqrt (ι := Fin 2) μ P₀ hκ hB₀ hmom hE₀m
      hE₀_conf hE₀_low X Y hXm hXb c_ξ hu hu0 hD₁ hv₀.1 hv₀.2
      (G := fun w σ => (X (σ 0).1 ⬝ᵥ X (σ 1).1 - Y ⬝ᵥ Y) * deriv u (S[v₀, w, σ 0]) *
        deriv u (S[v₀, w, σ 1])) (by fun_prop [dotProduct]) fun w σ =>
          (congrArg abs (mul_assoc _ _ _)).trans_le ((abs_mul_le_mul_of_abs_le
            (abs_covariance_le_mul_prod hXb c_ξ σ 0 1) (abs_mul_le_sq_of_abs_le (hD₁ _)
              (hD₁ _))).trans_eq (mul_right_comm _ _ _)))

include hκ hB₀ hmom hE₀m hE₀_conf hE₀_low hXm hXb hu hu0 hD₁ in
/-- The derivative of the disorder-averaged log-partition function, before the integration by
parts. -/
private lemma hasDerivAt_integral_integral_logZ {v₀ : ℝ} (hv₀ : v₀ ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun v => ∫ ω, ∫ w, logZ[ω, v, w] ∂γK ∂P₀)
      (∫ ω, ∫ w, ∫ p : E × ℝ,
        ((X p.1 ⬝ᵥ w) / (2 * Real.sqrt v₀) - (Y ⬝ᵥ w + c_ξ * p.2) / (2 * Real.sqrt (1 - v₀))) *
          deriv u (S[v₀, w, p]) ∂ν[ω, v₀, w] ∂γK ∂P₀) v₀ := by
  have hP₀ : IsFiniteMeasure P₀ := (integrable_const_iff_isFiniteMeasure one_ne_zero).1
    (by simpa only [pow_zero] using hmom 0 : Integrable (fun _ => (1 : ℝ)) P₀)
  have hum : Measurable u := hu.continuous.measurable
  have hum' : Measurable (deriv u) := measurable_deriv u
  obtain ⟨hm, b, hb, hbd⟩ := measurable_and_exists_integrable_bound_logZ μ hκ hB₀ hmom hE₀m
    hE₀_conf hE₀_low X Y hXm hXb c_ξ hu hu0 hD₁
  have hi (v : ℝ) (hv : v ∈ Icc (0 : ℝ) 1) :=
    hb.mono' (hm v).aestronglyMeasurable (ae_of_all _ (hbd v hv))
  obtain ⟨M, hM, hMb⟩ := exists_integrable_forall_integral_abs_le μ hκ hB₀ hmom hE₀m hE₀_conf
    hE₀_low X Y hXm hXb c_ξ hu hu0 hD₁ (n_X + 1)
  have hρ (q : Ω × (K → ℝ)) := (isProbabilityMeasure_and_tilted_eq μ hκ hE₀m hE₀_conf q.1).1
  have hρt (q : Ω × (K → ℝ)) := (isProbabilityMeasure_and_tilted_eq μ hκ hE₀m hE₀_conf q.1).2
  have hA (q : Ω × (K → ℝ)) (p : E × ℝ) := abs_mul_dotProduct_add_mul_dotProduct_add_le hXb Y
    (γ := 1) (abs_one (α := ℝ)).le (abs_zero.trans_le zero_le_one) c_ξ q.2 p
  have hC (q : Ω × (K → ℝ)) (p : E × ℝ) := abs_mul_dotProduct_add_mul_dotProduct_add_le hXb Y
    (γ := 1) (abs_zero.trans_le zero_le_one) (abs_one (α := ℝ)).le c_ξ q.2 p
  simp only [one_mul, zero_mul, add_zero, zero_add] at hA hC
  have hbase {q : Ω × (K → ℝ)} {G : E × ℝ → ℝ} (hG : Measurable G) {C : ℝ} {m : ℕ}
      (h : ∀ p, |G p| ≤ C * (1 + ‖p‖) ^ m) : Integrable G ρ[q.1] := by
    rw [← tilted_prod_comp_fst]
    exact integrable_tilted_prod_gaussianReal_base_of_poly μ hκ hE₀m.of_uncurry_left
      (hE₀_conf q.1) hG h
  have hbM (v : ℝ) (hv : v ∈ Ioo (0 : ℝ) 1) (q : Ω × (K → ℝ)) :
      ∫ p : E × ℝ, (|X p.1 ⬝ᵥ q.2| + |Y ⬝ᵥ q.2 + c_ξ * p.2|)
        ∂ρ[q.1].tilted (fun p => u (S[v, q.2, p])) ≤ 2 * (|L_X| + ∑ k, |Y k| + |c_ξ|) * M q := by
    rw [hρt]
    refine (integral_congr_ae (ae_of_all _ fun p => (abs_of_nonneg (by positivity)).symm)).trans_le
      (hMb v (Ioo_subset_Icc_self hv) q (by positivity) fun p => ?_)
    rw [abs_of_nonneg (by positivity)]
    exact (add_le_add (hA q p) (hC q p)).trans_eq (by ring)
  have hdm : Measurable fun q : Ω × (K → ℝ) => ∫ p : E × ℝ,
      ((X p.1 ⬝ᵥ q.2) / (2 * Real.sqrt v₀) - (Y ⬝ᵥ q.2 + c_ξ * p.2) / (2 * Real.sqrt (1 - v₀))) *
        deriv u (S[v₀, q.2, p]) ∂ν[q.1, v₀, q.2] :=
    measurable_integral_tilted_dep (by fun_prop [dotProduct]) (by fun_prop [dotProduct])
  obtain ⟨hdi, hd⟩ := integrable_and_hasDerivAt_integral_log_integral_exp_sqrt_path
    (P := P₀.prod γK) (ρ := fun q : Ω × (K → ℝ) => ρ[q.1]) (A := fun q p => X p.1 ⬝ᵥ q.2)
    (C := fun q p => Y ⬝ᵥ q.2 + c_ξ * p.2) hu hu0 hD₁ (fun q => by fun_prop [dotProduct])
    (fun q => by fun_prop) (fun q => hbase (by fun_prop [dotProduct]) (hA q))
    (fun q => hbase (by fun_prop) (hC q)) (hM.const_mul _) hbM hv₀
    (fun v _ => (hm v).aestronglyMeasurable) (hi v₀ (Ioo_subset_Icc_self hv₀))
    (by simpa only [hρt] using hdm.aestronglyMeasurable)
  simp only [hρt] at hdi hd
  rw [integral_prod _ hdi] at hd
  exact hd.congr_of_eventuallyEq (eventually_of_mem (Ioo_mem_nhds hv₀.1 hv₀.2) fun v hv =>
    (integral_prod _ (hi v (Ioo_subset_Icc_self hv))).symm)

include hκ hB₀ hmom hE₀m hE₀_conf hE₀_low hXm hXb horth hu hu₂ hu0 hD₁ hD₂ in
/-- **Continuity on `[0, 1]` and derivative-by-parts formula on `(0, 1)` for the disorder-averaged
log-partition function along a square-root cavity path** under quadratic confinement. -/
theorem hasDerivAt_and_continuousOn_log_integral_exp_tilted_prod_gaussianReal_sqrt :
    let γ_sh := Measure.pi fun _ : K => gaussianReal 0 1
    let S (v : ℝ) (w : K → ℝ) (p : E × ℝ) : ℝ :=
      Real.sqrt v * (X p.1 ⬝ᵥ w) + Real.sqrt (1 - v) * (Y ⬝ᵥ w + c_ξ * p.2)
    let G₀ (ω : Ω) : Measure E := μ.tilted (E₀ ω)
    let φ (v : ℝ) : ℝ :=
      ∫ ω, ∫ w, Real.log (∫ p : E × ℝ, Real.exp (u (S v w p))
        ∂((G₀ ω).prod (gaussianReal 0 1))) ∂γ_sh ∂P₀
    let ν (v : ℝ) (ω : Ω) (w : K → ℝ) : Measure (E × ℝ) :=
      (μ.prod (gaussianReal 0 1)).tilted (fun p => E₀ ω p.1 + u (S v w p))
    let C_off (x y : E) : ℝ := X x ⬝ᵥ X y - Y ⬝ᵥ Y
    let C_diag (x : E) : ℝ := X x ⬝ᵥ X x - (Y ⬝ᵥ Y + c_ξ ^ 2)
    ContinuousOn φ (Icc 0 1) ∧
      ∀ v ∈ Ioo (0 : ℝ) 1, HasDerivAt φ
        ((1 / 2) * (
          (∫ ω, ∫ w, ∫ p : E × ℝ,
            C_diag p.1 * (deriv (deriv u) (S v w p) + deriv u (S v w p) ^ 2)
            ∂(ν v ω w) ∂γ_sh ∂P₀) -
          (∫ ω, ∫ w, ∫ σ : Fin 2 → E × ℝ,
            C_off (σ 0).1 (σ 1).1 * deriv u (S v w (σ 0)) * deriv u (S v w (σ 1))
            ∂(Measure.pi fun _ : Fin 2 => ν v ω w) ∂γ_sh ∂P₀))) v := by
  intro γ_sh S G₀ φ ν C_off C_diag
  refine ⟨continuousOn_integral_log_integral_exp_tilted_prod_gaussianReal_sqrt μ hκ hB₀ hmom hE₀m
    hE₀_conf hE₀_low X Y hXm hXb c_ξ hu hu0 hD₁, fun v hv => ?_⟩
  obtain ⟨h1, h2⟩ := integrable_covariance_terms μ hκ hB₀ hmom hE₀m hE₀_conf hE₀_low X Y hXm hXb
    c_ξ hu hu0 hD₁ hD₂ (Ioo_subset_Icc_self hv)
  refine (hasDerivAt_integral_integral_logZ μ hκ hB₀ hmom hE₀m hE₀_conf hE₀_low X Y hXm hXb c_ξ
    hu hu0 hD₁ hv).congr_deriv ?_
  simp only [integral_velocity_mul_deriv μ hκ hE₀m hE₀_conf X Y hXm hXb horth c_ξ hu hu₂ hu0 hD₁
    hD₂ _ hv]
  rw [integral_const_mul, integral_sub h1.integral_prod_left h2.integral_prod_left]

include hκ hB₀ hmom hE₀m hE₀_conf hE₀_low hXm hXb horth hu hu₂ hu0 hD₁ hD₂ in
/-- The log-partition function along a square-root path, with the disorder `ω` and the Gaussian
vector `w` read from one variable: `T` maps its law to the product of the two laws. -/
theorem hasDerivAt_and_continuousOn_log_integral_exp_comp_measurePreserving {Ω' : Type*}
    [MeasurableSpace Ω'] {P : Measure Ω'} {T : Ω' → Ω × (K → ℝ)}
    (hT : MeasurePreserving T P (P₀.prod (Measure.pi fun _ : K => gaussianReal 0 1))) :
    ContinuousOn (fun v => ∫ ω, logZ[(T ω).1, v, (T ω).2] ∂P) (Icc 0 1) ∧
      ∀ v ∈ Ioo (0 : ℝ) 1, HasDerivAt (fun v => ∫ ω, logZ[(T ω).1, v, (T ω).2] ∂P)
        ((1 / 2) * (
          (∫ ω, ∫ p : E × ℝ, (X p.1 ⬝ᵥ X p.1 - (Y ⬝ᵥ Y + c_ξ ^ 2)) *
            (deriv (deriv u) (S[v, (T ω).2, p]) + deriv u (S[v, (T ω).2, p]) ^ 2)
            ∂ν[(T ω).1, v, (T ω).2] ∂P) -
          (∫ ω, ∫ σ : Fin 2 → E × ℝ, (X (σ 0).1 ⬝ᵥ X (σ 1).1 - Y ⬝ᵥ Y) *
            deriv u (S[v, (T ω).2, σ 0]) * deriv u (S[v, (T ω).2, σ 1])
            ∂(Measure.pi fun _ : Fin 2 => ν[(T ω).1, v, (T ω).2]) ∂P))) v := by
  have hP₀ : IsFiniteMeasure P₀ := (integrable_const_iff_isFiniteMeasure one_ne_zero).1
    (by simpa only [pow_zero] using hmom 0 : Integrable (fun _ => (1 : ℝ)) P₀)
  obtain ⟨hm, b, hb, hbd⟩ := measurable_and_exists_integrable_bound_logZ μ hκ hB₀ hmom hE₀m
    hE₀_conf hE₀_low X Y hXm hXb c_ξ hu hu0 hD₁
  have htr {F : Ω × (K → ℝ) → ℝ} (hF : Integrable F (P₀.prod γK)) :
      ∫ ω, F (T ω) ∂P = ∫ ω, ∫ w, F (ω, w) ∂γK ∂P₀ :=
    (hT.integral_comp_of_aestronglyMeasurable hF.aestronglyMeasurable).trans (integral_prod F hF)
  have hφ (v : ℝ) (hv : v ∈ Icc (0 : ℝ) 1) :=
    htr (hb.mono' (hm v).aestronglyMeasurable (ae_of_all _ (hbd v hv)))
  obtain ⟨hc, hd⟩ := hasDerivAt_and_continuousOn_log_integral_exp_tilted_prod_gaussianReal_sqrt μ
    hκ hB₀ hmom hE₀m hE₀_conf hE₀_low X Y hXm hXb horth c_ξ hu hu₂ hu0 hD₁ hD₂
  refine ⟨hc.congr hφ, fun v hv => ?_⟩
  obtain ⟨h1, h2⟩ := integrable_covariance_terms μ hκ hB₀ hmom hE₀m hE₀_conf hE₀_low X Y hXm hXb
    c_ξ hu hu0 hD₁ hD₂ (Ioo_subset_Icc_self hv)
  rw [htr h1, htr h2]
  exact (hd v hv).congr_of_eventuallyEq (eventually_of_mem (Ioo_mem_nhds hv.1 hv.2) fun s hs =>
    hφ s (Ioo_subset_Icc_self hs))

end SqrtPath

/-- The log normalizer is integrable under quadratic confinement and a lower bound on the
unit ball. Only a second moment of the linear coefficient and a first moment of the lower
bound are needed. -/
theorem integrable_log_integral_exp_of_confining
    {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] {P : Measure Ω} [IsFiniteMeasure P]
    {κ : ℝ} (hκ : 0 < κ) {B c : Ω → ℝ}
    (hBi : Integrable (fun ω => B ω ^ 2) P) (hci : Integrable c P)
    {e : Ω → E → ℝ} (hem : Measurable fun p : Ω × E => e p.1 p.2)
    (hu : ∀ ω x, e ω x ≤ B ω * ‖x‖ - κ * ‖x‖ ^ 2)
    (hl : ∀ ω x, ‖x‖ ≤ 1 → -c ω ≤ e ω x) :
    Integrable (fun ω => Real.log (∫ x, Real.exp (e ω x) ∂μ)) P := by
  let V := μ.real (Metric.closedBall (0 : E) 1)
  have hV : 0 < V := ENNReal.toReal_pos
    (Metric.measure_closedBall_pos μ (0 : E) one_pos).ne' measure_closedBall_lt_top.ne
  have hGi : Integrable (fun x : E => Real.exp (-(κ / 2) * ‖x‖ ^ 2)) μ := by
    simpa only [pow_zero, one_mul, zero_mul, zero_sub, neg_mul] using
      integrable_one_add_norm_pow_mul_exp (μ := μ) (show 0 < κ / 2 by positivity) 0 0
  let J := ∫ x, Real.exp (-(κ / 2) * ‖x‖ ^ 2) ∂μ
  have hJ : 0 < J := integral_exp_pos hGi
  have hZi ω : Integrable (fun x => Real.exp (e ω x)) μ :=
    integrable_exp_of_confining hκ (hem.comp measurable_prodMk_left).aestronglyMeasurable
      (A := 0) (by simpa only [zero_add] using hu ω)
  have hZlo (ω : Ω) : Real.log V - c ω ≤ Real.log (∫ x, Real.exp (e ω x) ∂μ) := by
    have h := Real.log_le_log (mul_pos hV (Real.exp_pos _)) (measureReal_mul_exp_le_integral_exp
      (hZi ω) measurableSet_closedBall measure_closedBall_lt_top.ne
      fun x hx => hl ω x (mem_closedBall_zero_iff.1 hx))
    rwa [Real.log_mul hV.ne' (Real.exp_ne_zero _), Real.log_exp, ← sub_eq_add_neg] at h
  have hZhi (ω : Ω) : Real.log (∫ x, Real.exp (e ω x) ∂μ) ≤
      B ω ^ 2 / (2 * κ) + Real.log J := by
    have hpt (x : E) : e ω x ≤ B ω ^ 2 / (2 * κ) - κ / 2 * ‖x‖ ^ 2 := by
      have h := div_nonneg (sq_nonneg (κ * ‖x‖ - B ω)) (by positivity : 0 ≤ 2 * κ)
      have hdiv : (κ * ‖x‖ - B ω) ^ 2 / (2 * κ) =
          κ / 2 * ‖x‖ ^ 2 - B ω * ‖x‖ + B ω ^ 2 / (2 * κ) := by
        field_simp
        ring
      rw [hdiv] at h
      linarith [hu ω x]
    have hb := integral_mono (hZi ω) (hGi.const_mul (Real.exp (B ω ^ 2 / (2 * κ))))
      fun x => by
        rw [← Real.exp_add]
        exact Real.exp_le_exp.2 ((hpt x).trans_eq (by ring))
    rw [integral_const_mul] at hb
    have h := Real.log_le_log (integral_exp_pos (hZi ω)) hb
    rwa [Real.log_mul (Real.exp_ne_zero _) hJ.ne', Real.log_exp] at h
  have hm : Measurable fun ω => Real.log (∫ x, Real.exp (e ω x) ∂μ) :=
    Real.measurable_log.comp hem.exp.stronglyMeasurable.integral_prod_right'.measurable
  have hnonneg (ω : Ω) : 0 ≤ c ω := by
    have h := hl ω 0 (by simp)
    simpa using h.trans (hu ω 0)
  refine (((hBi.div_const (2 * κ)).add hci).add
    (integrable_const (|Real.log V| + |Real.log J|))).mono' hm.aestronglyMeasurable
    (ae_of_all _ fun ω => ?_)
  rw [Real.norm_eq_abs, abs_le]
  simp only [Pi.add_apply]
  have hB0 : 0 ≤ B ω ^ 2 / (2 * κ) := by positivity
  exact ⟨by linarith [hZlo ω, neg_abs_le (Real.log V), abs_nonneg (Real.log J)],
    by linarith [hZhi ω, le_abs_self (Real.log J), hnonneg ω, abs_nonneg (Real.log V)]⟩

/-- **Log partition function with random linear constraints.** On a finite-dimensional inner
product space, with `κ > 0`, potentials `u k ≤ 0` with `u k x ≥ -D * (1 + |x|)`, constraint
directions with integrable norms and an external field with integrable squared norm, the log
partition function of `x ↦ ∑ k, u k ⟪a k, x⟫ + ⟪b, x⟫ - κ ‖x‖²` is integrable. -/
theorem integrable_log_integral_exp_sum_comp_inner {Ω E K : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] [Fintype K] (μ : Measure E) [μ.IsAddHaarMeasure] {P : Measure Ω}
    [IsFiniteMeasure P] {κ D : ℝ} (hκ : 0 < κ) {a : K → Ω → E} {b : Ω → E}
    (ha : ∀ k, Measurable (a k)) (hb : Measurable b) (hai : ∀ k, Integrable (fun ω => ‖a k ω‖) P)
    (hbi : Integrable (fun ω => ‖b ω‖ ^ 2) P) {u : K → ℝ → ℝ}
    (hu : ∀ k, Measurable (u k)) (hu0 : ∀ k x, u k x ≤ 0)
    (hgrow : ∀ k x, -D * (1 + |x|) ≤ u k x) :
    Integrable (fun ω => Real.log (∫ x, Real.exp
      ((∑ k, u k ⟪a k ω, x⟫) + ⟪b ω, x⟫ - κ * ‖x‖ ^ 2) ∂μ)) P := by
  have hD (k : K) : 0 ≤ D := by
    have h := (hgrow k 0).trans (hu0 k 0)
    simp only [abs_zero, add_zero, mul_one] at h
    linarith
  have hb1 : Integrable (fun ω => ‖b ω‖) P :=
    ((integrable_const (1 : ℝ)).add hbi).mono' hb.norm.aestronglyMeasurable
      (ae_of_all _ fun ω => by
        rw [norm_norm, Pi.add_apply]
        nlinarith [sq_nonneg (‖b ω‖ - 1), norm_nonneg (b ω)])
  refine integrable_log_integral_exp_of_confining μ hκ (B := fun ω => ‖b ω‖)
    (c := fun ω => κ + ‖b ω‖ + ∑ k, D * (1 + ‖a k ω‖)) hbi
    (((integrable_const κ).add hb1).add (integrable_finsetSum _ fun k _ =>
      ((integrable_const (1 : ℝ)).add (hai k)).const_mul D)) ?_ (fun ω x => ?_) fun ω x hx => ?_
  · refine ((Finset.measurable_sum _ fun k _ => (hu k).comp ?_).add ?_).sub ?_
    · exact ((ha k).comp measurable_fst).inner measurable_snd
    · exact (hb.comp measurable_fst).inner measurable_snd
    · exact (measurable_snd.norm.pow_const 2).const_mul κ
  · have h1 : ∑ k, u k ⟪a k ω, x⟫ ≤ 0 := Finset.sum_nonpos fun k _ => hu0 k _
    linarith [real_inner_le_norm (b ω) x]
  · have hin (v : E) : |⟪v, x⟫| ≤ ‖v‖ :=
      (abs_real_inner_le_norm v x).trans (mul_le_of_le_one_right (norm_nonneg _) hx)
    have hU : -(∑ k, D * (1 + ‖a k ω‖)) ≤ ∑ k, u k ⟪a k ω, x⟫ := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_le_sum fun k _ => le_trans ?_ (hgrow k _)
      have := mul_le_mul_of_nonneg_left (hin (a k ω)) (hD k)
      linarith
    have hq : κ * ‖x‖ ^ 2 ≤ κ :=
      mul_le_of_le_one_right hκ.le (pow_le_one₀ (norm_nonneg _) hx)
    linarith [neg_le_of_abs_le (hin (b ω))]

end LogPartitionConfined

end MeasureTheory
