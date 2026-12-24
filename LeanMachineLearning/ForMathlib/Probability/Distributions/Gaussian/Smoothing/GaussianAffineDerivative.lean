/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Probability.Distributions.Gaussian.Fernique
public import LeanMachineLearning.ForMathlib.Analysis.Calculus.PolynomialGrowth
public import LeanMachineLearning.ForMathlib.MeasureTheory.Function.AEStronglyMeasurableDeriv
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.IntegrationByParts.GaussianStein
import TauCeti.Probability.Distributions.Gaussian.Basic

/-!
# Differentiation of averages along affine maps, and the Gaussian variance derivative

For `γ = N(0,1)` put `G(w) = 𝔼 f(w z + h)`.  Stein's lemma gives
`𝔼 [z f'(w z + h)] = w 𝔼 f''(w z + h)`, and differentiation under the integral sign then gives
`G'(w) = w 𝔼 f''(w z + h)` (Talagrand, *Spin Glasses*, Eq. (1.75), after the substitution
`w = β √x`).  The differentiation step is proved for any measure on `ℝ`, for vector-valued `f`
and along an arbitrary curve `t ↦ (m t, σ t)` of affine maps.

## Main declarations

* `ProbabilityTheory.hasDerivAt_integral_comp_add_mul_of_dominated`: differentiation of
  `t ↦ ∫ f (m t + σ t z) dμ` under an integrable domination.
* `ProbabilityTheory.hasDerivAt_integral_comp_mul_add_smul`,
  `ProbabilityTheory.hasDerivAt_integral_comp_add_mul`: its consequences for a bounded derivative
  and for polynomial growth against a finite measure with enough moments.
* `ProbabilityTheory.hasDerivAt_integral_comp_add_mul_gaussianReal_smul`: the Gaussian case.
* `ProbabilityTheory.integral_id_smul_deriv_comp_affine_gaussianReal`: the Stein identity.
* `ProbabilityTheory.hasDerivAt_integral_comp_mul_add_gaussianReal_curve`: the derivative along a
  curve of means and standard deviations, in terms of `𝔼 f'` and `𝔼 f''`.
* `ProbabilityTheory.hasDerivAt_integral_comp_affine_gaussianReal_smul`: the derivative in `w`.
* `ProbabilityTheory.hasDerivAt_integral_gaussianPDFReal_sub_smul` and
  `ProbabilityTheory.hasDerivAt_integral_mul_gaussianPDFReal_sub_smul`: location derivatives
  obtained by differentiating the Gaussian density, for bounded measurable observables.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal

namespace ProbabilityTheory

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **Differentiation of an average along a curve of affine maps, dominated form:** let `f`, with
values in a normed space, have derivative `f'`, let `m` and `σ` be differentiable on a
neighbourhood `S` of `t`, and let `bound` be a `μ`-integrable bound on the derivative integrand
over `S`. Then `d/dt ∫ f (m t + σ t z) dμ = ∫ (m' t + σ' t z) • f' (m t + σ t z) dμ`. -/
theorem hasDerivAt_integral_comp_add_mul_of_dominated {μ : Measure ℝ} {f f' : ℝ → F}
    {m σ m' σ' bound : ℝ → ℝ} {S : Set ℝ} {t : ℝ} (hf : ∀ y, HasDerivAt f (f' y) y)
    (hS : S ∈ 𝓝 t) (hm : ∀ s ∈ S, HasDerivAt m (m' s) s) (hσ : ∀ s ∈ S, HasDerivAt σ (σ' s) s)
    (hint : Integrable (fun z => f (m t + σ t * z)) μ)
    (hbound : ∀ᵐ z ∂μ, ∀ s ∈ S, ‖(m' s + σ' s * z) • f' (m s + σ s * z)‖ ≤ bound z)
    (hboundint : Integrable bound μ) :
    HasDerivAt (fun s => ∫ z, f (m s + σ s * z) ∂μ)
      (∫ z, (m' t + σ' t * z) • f' (m t + σ t * z) ∂μ) t := by
  have hfc : Continuous f := continuous_iff_continuousAt.2 fun y => (hf y).continuousAt
  have hf'm : StronglyMeasurable f' := stronglyMeasurable_of_forall_hasDerivAt hf
  have haff : ∀ a b : ℝ, Continuous fun z : ℝ => a + b * z := fun a b => by fun_prop
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ)
    (F := fun s z => f (m s + σ s * z))
    (F' := fun s z => (m' s + σ' s * z) • f' (m s + σ s * z)) hS
    (Eventually.of_forall fun s => (hfc.comp (haff _ _)).aestronglyMeasurable) hint
    ((haff _ _).aestronglyMeasurable.smul
      (hf'm.comp_measurable (haff _ _).measurable).aestronglyMeasurable) hbound hboundint
    (ae_of_all _ fun z s hs => (hf _).scomp s ((hm s hs).add ((hσ s hs).mul_const z)))).2

/-- **Derivative in the scale of an affine average, vector-valued:** if `f'` is a bounded
derivative of `f`, `|z|` is `μ`-integrable and `f(w z + h)` is integrable, then
`(d/dw) ∫ f(w z + h) dμ = ∫ z • f'(w z + h) dμ`. -/
theorem hasDerivAt_integral_comp_mul_add_smul {μ : Measure ℝ} {f f' : ℝ → F} {C : ℝ}
    (hf : ∀ y, HasDerivAt f (f' y) y) (hC : ∀ y, ‖f' y‖ ≤ C)
    (hz : Integrable (fun z : ℝ => |z|) μ) (h w : ℝ)
    (hint : Integrable (fun z => f (w * z + h)) μ) :
    HasDerivAt (fun v => ∫ z, f (v * z + h) ∂μ) (∫ z, z • f' (w * z + h) ∂μ) w := by
  have := hasDerivAt_integral_comp_add_mul_of_dominated (μ := μ) (m := fun _ => h) (σ := id)
    (m' := fun _ => 0) (σ' := fun _ => 1) (bound := fun z => |z| * C) (t := w) hf univ_mem
    (fun s _ => hasDerivAt_const s h) (fun s _ => hasDerivAt_id s)
    (by simpa only [id, add_comm h] using hint)
    (ae_of_all _ fun z s _ => by
      rw [zero_add, one_mul, norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hC _) (abs_nonneg _))
    (hz.mul_const C)
  simpa only [id, zero_add, one_mul, add_comm h] using this

/-- **Derivative in the scale of an affine average:** the real-valued case of
`hasDerivAt_integral_comp_mul_add_smul`. -/
theorem hasDerivAt_integral_comp_mul_add {μ : Measure ℝ} {f f' : ℝ → ℝ} {C₁ : ℝ}
    (hf : ∀ y, HasDerivAt f (f' y) y) (hC₁ : ∀ y, |f' y| ≤ C₁)
    (hz : Integrable (fun z : ℝ => |z|) μ) (h w : ℝ)
    (hint : Integrable (fun z => f (w * z + h)) μ) :
    HasDerivAt (fun v => ∫ z, f (v * z + h) ∂μ) (∫ z, f' (w * z + h) * z ∂μ) w := by
  simpa only [smul_eq_mul, mul_comm] using
    hasDerivAt_integral_comp_mul_add_smul hf hC₁ hz h w hint

/-- A function bounded almost everywhere by `C (1 + |z|) ^ k` is integrable against every real
Gaussian. -/
theorem integrable_gaussianReal_of_norm_le_pow {E : Type*} [NormedAddCommGroup E] {m : ℝ}
    {v : ℝ≥0} {g : ℝ → E} (hg : AEStronglyMeasurable g (gaussianReal m v)) {C : ℝ} {k : ℕ}
    (h : ∀ᵐ z ∂gaussianReal m v, ‖g z‖ ≤ C * (1 + |z|) ^ k) :
    Integrable g (gaussianReal m v) := by
  have hm : MemLp (fun z : ℝ => 1 + ‖z‖) k (gaussianReal m v) :=
    (memLp_const 1).add (memLp_id_gaussianReal (μ := m) (v := v) k).norm
  refine (hm.integrable_norm_pow'.const_mul C).mono' hg (h.mono fun z hz => hz.trans_eq ?_)
  rw [Real.norm_of_nonneg (by positivity), Real.norm_eq_abs]

/-- A function whose derivative has growth at most `(1 + |y|) ^ k` has growth at most
`(1 + |y|) ^ (k + 1)`. -/
theorem norm_le_mul_one_add_abs_pow_of_hasDerivAt {f f' : ℝ → F}
    (hf : ∀ y, HasDerivAt f (f' y) y) {C : ℝ} {k : ℕ} (hC : ∀ y, ‖f' y‖ ≤ C * (1 + |y|) ^ k)
    (y : ℝ) : ‖f y‖ ≤ (‖f 0‖ + C) * (1 + |y|) ^ (k + 1) :=
  norm_le_mul_one_add_norm_pow_of_norm_fderiv_le (fun y => (hf y).differentiableAt) (fun y => by
    rw [← norm_deriv_eq_norm_fderiv, (hf y).deriv]
    exact hC y) y

/-- A function of polynomial growth at an affine argument, times an affine factor, is integrable
against every real Gaussian `gaussianReal m₀ v₀`. -/
theorem integrable_add_mul_smul_comp_add_mul_gaussianReal {m₀ : ℝ} {v₀ : ℝ≥0} {g : ℝ → F}
    (hg : StronglyMeasurable g)
    {C : ℝ} {k : ℕ} (hC : ∀ y, ‖g y‖ ≤ C * (1 + |y|) ^ k) (a b c d : ℝ) :
    Integrable (fun z => (c + d * z) • g (a + b * z)) (gaussianReal m₀ v₀) := by
  have hC0 : 0 ≤ C := by simpa using (norm_nonneg _).trans (hC 0)
  have haff : ∀ (a b z : ℝ), |a + b * z| ≤ |a| + |b| * |z| := fun a b z =>
    (abs_add_le _ _).trans_eq (by rw [abs_mul])
  have hm : AEStronglyMeasurable (fun z : ℝ => (c + d * z) • g (a + b * z))
      (gaussianReal m₀ v₀) :=
    (by fun_prop : Continuous fun z : ℝ => c + d * z).aestronglyMeasurable.smul
      (hg.comp_measurable (by fun_prop : Measurable fun z : ℝ => a + b * z)).aestronglyMeasurable
  refine integrable_gaussianReal_of_norm_le_pow hm
    (C := (|c| + |d|) * (C * (1 + |a| + |b|) ^ k)) (k := k + 1) (ae_of_all _ fun z => ?_)
  have h1 : 1 + |a + b * z| ≤ (1 + |a| + |b|) * (1 + |z|) := by
    nlinarith [haff a b z, abs_nonneg a, abs_nonneg b, abs_nonneg z,
      mul_nonneg (abs_nonneg a) (abs_nonneg z)]
  have h2 : |c + d * z| ≤ (|c| + |d|) * (1 + |z|) := by
    nlinarith [haff c d z, abs_nonneg c, abs_nonneg d, abs_nonneg z,
      mul_nonneg (abs_nonneg c) (abs_nonneg z)]
  rw [norm_smul, Real.norm_eq_abs]
  have h3 := (hC (a + b * z)).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) h1 k) hC0)
  refine (mul_le_mul h2 h3 (norm_nonneg _) (by positivity)).trans_eq ?_
  rw [mul_pow (1 + |a| + |b|), pow_succ (1 + |z|)]
  ring

/-- A function of polynomial growth at an affine argument, times an affine factor, is integrable
against every real Gaussian: the real-valued case. -/
theorem integrable_comp_add_mul_mul_add_mul_gaussianReal {m₀ : ℝ} {v₀ : ℝ≥0} {g : ℝ → ℝ}
    (hg : Measurable g) {C : ℝ}
    {k : ℕ} (hC : ∀ y, |g y| ≤ C * (1 + |y|) ^ k) (a b c d : ℝ) :
    Integrable (fun z => g (a + b * z) * (c + d * z)) (gaussianReal m₀ v₀) := by
  simpa only [smul_eq_mul, mul_comm] using
    integrable_add_mul_smul_comp_add_mul_gaussianReal hg.stronglyMeasurable hC a b c d

/-- **Differentiation of an average along a curve of affine maps:** let `μ` be a finite measure
on `ℝ` with a finite moment of order `k + 1`, and let `f`, with values in a normed space, have
derivative `f'` of growth at most `(1 + |y|) ^ k`, with `f (m t + σ t z)` integrable. Then
`d/dt ∫ f (m t + σ t z) dμ = ∫ (m' t + σ' t z) • f' (m t + σ t z) dμ`. -/
theorem hasDerivAt_integral_comp_add_mul {μ : Measure ℝ} [IsFiniteMeasure μ] {f f' : ℝ → F}
    {m σ m' σ' : ℝ → ℝ} {C t : ℝ} {k : ℕ} (hμ : MemLp id ((k + 1 : ℕ) : ℝ≥0∞) μ)
    (hf : ∀ y, HasDerivAt f (f' y) y) (hint₀ : Integrable (fun z => f (m t + σ t * z)) μ)
    (hC' : ∀ y, ‖f' y‖ ≤ C * (1 + |y|) ^ k)
    (hm : ∀ᶠ s in 𝓝 t, HasDerivAt m (m' s) s) (hσ : ∀ᶠ s in 𝓝 t, HasDerivAt σ (σ' s) s)
    (hm' : ContinuousAt m' t) (hσ' : ContinuousAt σ' t) :
    HasDerivAt (fun s => ∫ z, f (m s + σ s * z) ∂μ)
      (∫ z, (m' t + σ' t * z) • f' (m t + σ t * z) ∂μ) t := by
  have hC0 : 0 ≤ C := by simpa using (norm_nonneg _).trans (hC' 0)
  set B : ℝ := |m t| + |σ t| + |m' t| + |σ' t| + 1 with hB
  have hnear : ∀ᶠ s in 𝓝 t, HasDerivAt m (m' s) s ∧ HasDerivAt σ (σ' s) s ∧ |m s| ≤ B ∧
      |σ s| ≤ B ∧ |m' s| ≤ B ∧ |σ' s| ≤ B := by
    have key : ∀ g : ℝ → ℝ, ContinuousAt g t → |g t| + 1 ≤ B → ∀ᶠ s in 𝓝 t, |g s| ≤ B :=
      fun g hg hle => (hg.abs.eventually_lt_const (lt_add_one _)).mono
        fun s hs => hs.le.trans hle
    have h1 := abs_nonneg (m t)
    have h2 := abs_nonneg (σ t)
    have h3 := abs_nonneg (m' t)
    have h4 := abs_nonneg (σ' t)
    filter_upwards [hm, hσ, key m hm.self_of_nhds.continuousAt (by linarith),
      key σ hσ.self_of_nhds.continuousAt (by linarith), key m' hm' (by linarith),
      key σ' hσ' (by linarith)] with s a b c d e g using ⟨a, b, c, d, e, g⟩
  have hpow : ∀ a b : ℝ, |a| ≤ B → |b| ≤ B → ∀ z : ℝ,
      C * (1 + |a + b * z|) ^ k ≤ C * (1 + B) ^ k * (1 + |z|) ^ k := fun a b ha hb z => by
    rw [mul_assoc, ← mul_pow]
    refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ k) hC0
    have h1 : |a + b * z| ≤ B + B * |z| :=
      (abs_add_le _ _).trans (add_le_add ha (by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_right hb (abs_nonneg _)))
    have h2 := abs_nonneg z
    nlinarith
  have hint : ∀ n ≤ k + 1, Integrable (fun z : ℝ => (1 + |z|) ^ n) μ := fun n hn => by
    have h : MemLp (fun z : ℝ => 1 + ‖z‖) n μ :=
      (memLp_const 1).add (hμ.mono_exponent (by exact_mod_cast hn)).norm
    refine h.integrable_norm_pow'.congr (ae_of_all _ fun z => ?_)
    simp only
    rw [Real.norm_of_nonneg (by positivity), Real.norm_eq_abs]
  refine hasDerivAt_integral_comp_add_mul_of_dominated (μ := μ)
    (bound := fun z => C * (1 + B) ^ k * B * (1 + |z|) ^ (k + 1)) hf hnear (fun s hs => hs.1)
    (fun s hs => hs.2.1) hint₀ (ae_of_all _ fun z s hs => ?_) ((hint (k + 1) le_rfl).const_mul _)
  obtain ⟨-, -, h1, h2, h3, h4⟩ := hs
  have h5 : |m' s + σ' s * z| ≤ B * (1 + |z|) := by
    rw [mul_add, mul_one]
    exact (abs_add_le _ _).trans (add_le_add h3 (by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_right h4 (abs_nonneg _)))
  rw [norm_smul, Real.norm_eq_abs]
  refine (mul_le_mul h5 ((hC' _).trans (hpow _ _ h1 h2 z)) (norm_nonneg _)
    (by positivity)).trans_eq ?_
  ring

/-- **Differentiation of a Gaussian average along a curve of affine maps**, vector-valued: if the
derivative `f'` of `f` has polynomial growth, then
`d/dt 𝔼 f (m t + σ t z) = 𝔼 [(m' t + σ' t z) • f' (m t + σ t z)]` for `z` with any real
Gaussian law `gaussianReal m₀ v₀`. -/
theorem hasDerivAt_integral_comp_add_mul_gaussianReal_smul {m₀ : ℝ} {v₀ : ℝ≥0} {f f' : ℝ → F}
    {m σ m' σ' : ℝ → ℝ} {C t : ℝ} {k : ℕ} (hf : ∀ y, HasDerivAt f (f' y) y)
    (hC' : ∀ y, ‖f' y‖ ≤ C * (1 + |y|) ^ k) (hm : ∀ᶠ s in 𝓝 t, HasDerivAt m (m' s) s)
    (hσ : ∀ᶠ s in 𝓝 t, HasDerivAt σ (σ' s) s) (hm' : ContinuousAt m' t)
    (hσ' : ContinuousAt σ' t) :
    HasDerivAt (fun s => ∫ z, f (m s + σ s * z) ∂(gaussianReal m₀ v₀))
      (∫ z, (m' t + σ' t * z) • f' (m t + σ t * z) ∂(gaussianReal m₀ v₀)) t := by
  have hfc : Continuous f := continuous_iff_continuousAt.2 fun y => (hf y).continuousAt
  refine hasDerivAt_integral_comp_add_mul (memLp_id_gaussianReal (μ := m₀) (v := v₀)
    ((k + 1 : ℕ) : ℝ≥0)) hf ?_ hC' hm hσ hm' hσ'
  have h := integrable_add_mul_smul_comp_add_mul_gaussianReal (m₀ := m₀) (v₀ := v₀)
    hfc.stronglyMeasurable (norm_le_mul_one_add_abs_pow_of_hasDerivAt hf hC') (m t) (σ t) 1 0
  simpa only [zero_mul, add_zero, one_smul] using h

/-- **Differentiation of a Gaussian average along a curve of affine maps:** if the derivative `f'`
of `f` has polynomial growth, then
`d/dt 𝔼 f (m t + σ t z) = 𝔼 [f' (m t + σ t z) (m' t + σ' t z)]` for `z` with any real Gaussian
law `gaussianReal m₀ v₀`. -/
theorem hasDerivAt_integral_comp_add_mul_gaussianReal {m₀ : ℝ} {v₀ : ℝ≥0}
    {f f' m σ m' σ' : ℝ → ℝ} {C t : ℝ}
    {k : ℕ} (hf : ∀ y, HasDerivAt f (f' y) y) (hC' : ∀ y, |f' y| ≤ C * (1 + |y|) ^ k)
    (hm : ∀ᶠ s in 𝓝 t, HasDerivAt m (m' s) s) (hσ : ∀ᶠ s in 𝓝 t, HasDerivAt σ (σ' s) s)
    (hm' : ContinuousAt m' t) (hσ' : ContinuousAt σ' t) :
    HasDerivAt (fun s => ∫ z, f (m s + σ s * z) ∂(gaussianReal m₀ v₀))
      (∫ z, f' (m t + σ t * z) * (m' t + σ' t * z) ∂(gaussianReal m₀ v₀)) t := by
  simpa only [smul_eq_mul, mul_comm] using
    hasDerivAt_integral_comp_add_mul_gaussianReal_smul hf hC' hm hσ hm' hσ'

/-- **Stein's lemma for an affine Gaussian argument**, vector-valued: if `f'` has derivative `f''`
of polynomial growth, then `𝔼 [z • f'(w z + h)] = w • 𝔼 f''(w z + h)` for `z ~ N(0,1)`. -/
theorem integral_id_smul_deriv_comp_affine_gaussianReal {f' f'' : ℝ → F}
    (hf' : ∀ y, HasDerivAt f' (f'' y) y) {C : ℝ} {k : ℕ}
    (hC : ∀ y, ‖f'' y‖ ≤ C * (1 + |y|) ^ k) (h w : ℝ) :
    ∫ z, z • f' (w * z + h) ∂(gaussianReal 0 1) =
      w • ∫ z, f'' (w * z + h) ∂(gaussianReal 0 1) := by
  have hf'c : Continuous f' := continuous_iff_continuousAt.2 fun y => (hf' y).continuousAt
  have hf''m : StronglyMeasurable f'' := stronglyMeasurable_of_forall_hasDerivAt hf'
  have h1 : Integrable (fun z : ℝ => z • f' (h + w * z)) (gaussianReal 0 1) := by
    simpa only [zero_add, one_mul] using integrable_add_mul_smul_comp_add_mul_gaussianReal
      hf'c.stronglyMeasurable (norm_le_mul_one_add_abs_pow_of_hasDerivAt hf' hC) h w 0 1
  have h2 : Integrable (fun z : ℝ => f'' (h + w * z)) (gaussianReal 0 1) := by
    simpa only [zero_mul, add_zero, one_smul] using
      integrable_add_mul_smul_comp_add_mul_gaussianReal hf''m hC h w 1 0
  have := integral_id_smul_comp_affine_gaussianReal 1 hf' h w h1 h2
  simpa only [NNReal.coe_one, one_mul, add_comm h] using this

/-- **Stein's lemma for an affine Gaussian argument:** if `f'` has a bounded derivative `f''`,
then `𝔼 [f'(w z + h) z] = w 𝔼 f''(w z + h)` for `z ~ N(0,1)`. -/
theorem integral_deriv_comp_affine_mul_id_gaussianReal_of_bounded {f' f'' : ℝ → ℝ} {C₂ : ℝ}
    (hf' : ∀ y, HasDerivAt f' (f'' y) y) (hC₂ : ∀ y, |f'' y| ≤ C₂) (h w : ℝ) :
    ∫ z, f' (w * z + h) * z ∂(gaussianReal 0 1) =
      w * ∫ z, f'' (w * z + h) ∂(gaussianReal 0 1) := by
  have := integral_id_smul_deriv_comp_affine_gaussianReal hf' (C := C₂) (k := 0)
    (by simpa using hC₂) h w
  simpa only [smul_eq_mul, mul_comm] using this

/-- **The derivative of a Gaussian average along a curve of means and standard deviations:** if the
second derivative `f''` of `f` has polynomial growth, then for a standard Gaussian variable `z`
`d/dt 𝔼 f (σ t z + m t) = m' t • 𝔼 f' (σ t z + m t) + (σ t σ' t) • 𝔼 f'' (σ t z + m t)`. The second
term comes from the Stein identity. -/
theorem hasDerivAt_integral_comp_mul_add_gaussianReal_curve {f f' f'' : ℝ → F}
    {m σ m' σ' : ℝ → ℝ} {C t : ℝ} {k : ℕ} (hf : ∀ y, HasDerivAt f (f' y) y)
    (hf' : ∀ y, HasDerivAt f' (f'' y) y) (hC : ∀ y, ‖f'' y‖ ≤ C * (1 + |y|) ^ k)
    (hm : ∀ᶠ s in 𝓝 t, HasDerivAt m (m' s) s) (hσ : ∀ᶠ s in 𝓝 t, HasDerivAt σ (σ' s) s)
    (hm' : ContinuousAt m' t) (hσ' : ContinuousAt σ' t) :
    HasDerivAt (fun s => ∫ z, f (σ s * z + m s) ∂gaussianReal 0 1)
      (m' t • ∫ z, f' (σ t * z + m t) ∂gaussianReal 0 1 +
        (σ t * σ' t) • ∫ z, f'' (σ t * z + m t) ∂gaussianReal 0 1) t := by
  have hC' := norm_le_mul_one_add_abs_pow_of_hasDerivAt hf' hC
  have hf'm : StronglyMeasurable f' := stronglyMeasurable_of_forall_hasDerivAt hf
  have h1 := hasDerivAt_integral_comp_add_mul_gaussianReal_smul (m₀ := 0) (v₀ := 1) hf hC' hm hσ
    hm' hσ'
  have i1 := integrable_add_mul_smul_comp_add_mul_gaussianReal (m₀ := 0) (v₀ := 1) hf'm hC'
    (m t) (σ t) (m' t) 0
  have i2 := integrable_add_mul_smul_comp_add_mul_gaussianReal (m₀ := 0) (v₀ := 1) hf'm hC'
    (m t) (σ t) 0 (σ' t)
  simp only [add_comm (m _)] at h1 i1 i2
  refine h1.congr_deriv ?_
  simp only [zero_mul, add_zero, zero_add] at i1 i2
  simp only [add_smul]
  rw [integral_add i1 i2, integral_smul, mul_comm (σ t), mul_smul,
    ← integral_id_smul_deriv_comp_affine_gaussianReal hf' hC (m t) (σ t)]
  simp only [mul_smul, integral_smul]

/-- **Derivative of the Gaussian average in the standard deviation**, vector-valued: if `f'` is a
derivative of `f`, and `f''` a derivative of `f'` with polynomial growth, then
`(d/dw) 𝔼 f(w z + h) = w • 𝔼 f''(w z + h)`. -/
theorem hasDerivAt_integral_comp_affine_gaussianReal_smul {f f' f'' : ℝ → F}
    (hf : ∀ y, HasDerivAt f (f' y) y) (hf' : ∀ y, HasDerivAt f' (f'' y) y) {C : ℝ} {k : ℕ}
    (hC : ∀ y, ‖f'' y‖ ≤ C * (1 + |y|) ^ k) (h w : ℝ) :
    HasDerivAt (fun v => ∫ z, f (v * z + h) ∂(gaussianReal 0 1))
      (w • ∫ z, f'' (w * z + h) ∂(gaussianReal 0 1)) w := by
  simpa using hasDerivAt_integral_comp_mul_add_gaussianReal_curve (m := fun _ => h) (σ := id)
    (m' := fun _ => 0) (σ' := fun _ => 1) (t := w) hf hf' hC
    (.of_forall fun s => hasDerivAt_const s h) (.of_forall fun s => hasDerivAt_id s)
    continuousAt_const continuousAt_const

/-- **Derivative of the Gaussian average in the standard deviation:** if `f` has derivative `f'`,
and `f'` has a bounded derivative `f''`, then `(d/dw) 𝔼 f(w z + h) = w 𝔼 f''(w z + h)`. -/
theorem hasDerivAt_integral_comp_affine_gaussianReal_of_bounded {f f' f'' : ℝ → ℝ} {C₂ : ℝ}
    (hf : ∀ y, HasDerivAt f (f' y) y) (hf' : ∀ y, HasDerivAt f' (f'' y) y)
    (hC₂ : ∀ y, |f'' y| ≤ C₂) (h w : ℝ) :
    HasDerivAt (fun v => ∫ z, f (v * z + h) ∂(gaussianReal 0 1))
      (w * ∫ z, f'' (w * z + h) ∂(gaussianReal 0 1)) w :=
  hasDerivAt_integral_comp_affine_gaussianReal_smul hf hf' (C := C₂) (k := 0)
    (by simpa using hC₂) h w

private theorem integrable_one_add_abs_pow_mul_exp_neg_mul_sq
    {b : ℝ} (hb : 0 < b) (k : ℕ) :
    Integrable (fun x : ℝ => (1 + |x|) ^ k * Real.exp (-b * x ^ 2)) := by
  have hk : Integrable (fun x : ℝ => |x| ^ k * Real.exp (-b * x ^ 2)) := by
    have h := (integrable_rpow_mul_exp_neg_mul_sq hb
      (show -1 < (k : ℝ) by linarith [Nat.cast_nonneg (α := ℝ) k])).abs
    simpa only [Real.rpow_natCast, abs_mul, abs_pow, abs_of_nonneg (Real.exp_pos _).le] using h
  have hi := ((integrable_exp_neg_mul_sq hb).add hk).const_mul (2 ^ (k - 1) : ℝ)
  refine hi.mono' (by fun_prop) (ae_of_all _ fun x => ?_)
  rw [Real.norm_of_nonneg (by positivity), Pi.add_apply]
  have h := mul_le_mul_of_nonneg_right (add_pow_le (zero_le_one' ℝ) (abs_nonneg x) k)
    (Real.exp_pos (-b * x ^ 2)).le
  refine h.trans_eq ?_
  rw [one_pow]
  ring

/-- Differentiate a translated kernel against a bounded observable. The derivative
of the kernel has an integrable Gaussian envelope even after a bounded translation. -/
private theorem hasDerivAt_integral_comp_sub_smul_of_decay
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ℝ → E} (hg : AEStronglyMeasurable g volume) {B : ℝ}
    (hB : ∀ᵐ x ∂volume, ‖g x‖ ≤ B)
    {p p' : ℝ → ℝ} (hp : ∀ x, HasDerivAt p (p' x) x)
    (hpi : Integrable p) {b C : ℝ} (hb : 0 < b) {k : ℕ}
    (hdecay : ∀ x, |p' x| ≤ C * ((1 + |x|) ^ k * Real.exp (-b * x ^ 2)))
    (s : ℝ) :
    HasDerivAt (fun y => ∫ x, p (x - y) • g x)
      (∫ x, (-p' (x - s)) • g x) s := by
  obtain ⟨x, hx⟩ := hB.exists
  have hB0 := (norm_nonneg (g x)).trans hx
  have hC : 0 ≤ C := by simpa using (abs_nonneg _).trans (hdecay 0)
  let L := C * (2 : ℝ) ^ k * Real.exp b * B
  let D (x : ℝ) := L * ((1 + |x - s|) ^ k * Real.exp (-(b / 2) * (x - s) ^ 2))
  have hD : Integrable D :=
    ((integrable_one_add_abs_pow_mul_exp_neg_mul_sq (half_pos hb) k).comp_sub_right s).const_mul L
  have hpm : Measurable p := (continuous_iff_continuousAt.2 fun x => (hp x).continuousAt).measurable
  have hpm' : Measurable p' := by
    rw [show p' = deriv p from funext fun x => (hp x).deriv.symm]
    exact measurable_deriv _
  have hsm (y : ℝ) : AEStronglyMeasurable (fun x => p (x - y) • g x) volume :=
    (hpm.comp (measurable_id.sub_const y)).aestronglyMeasurable.smul hg
  have hF : Integrable (fun x => p (x - s) • g x) := by
    refine ((hpi.abs.comp_sub_right s).const_mul B).mono' (hsm s) ?_
    filter_upwards [hB] with x hx
    rw [norm_smul, Real.norm_eq_abs, mul_comm B]
    exact mul_le_mul_of_nonneg_left hx (abs_nonneg _)
  have hdsm : AEStronglyMeasurable (fun x => (-p' (x - s)) • g x) volume :=
    (hpm'.neg.comp (measurable_id.sub_const s)).aestronglyMeasurable.smul hg
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := Metric.ball s 1)
    (bound := D) (F := fun y x => p (x - y) • g x) (F' := fun y x => (-p' (x - y)) • g x)
    (Metric.ball_mem_nhds s zero_lt_one) (Eventually.of_forall hsm) hF hdsm ?_ hD ?_).2
  · filter_upwards [hB] with x hx y hy
    have hy' : |y - s| ≤ 1 := by
      have h := (Metric.mem_ball.mp hy).le
      rwa [Real.dist_eq] at h
    have hs' : |s - y| ≤ 1 := (abs_sub_comm s y).trans_le hy'
    have habs := (abs_sub_le x s y).trans (add_le_add le_rfl hs')
    have hpoly : (1 + |x - y|) ^ k ≤ (2 : ℝ) ^ k * (1 + |x - s|) ^ k := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity) (by linarith [abs_nonneg (x - s)]) _
    have hsq : (x - s) ^ 2 / 2 - 1 ≤ (x - y) ^ 2 := by
      have hys : (y - s) ^ 2 ≤ 1 := by
        rw [← sq_abs]
        exact (pow_le_pow_left₀ (abs_nonneg _) hy' 2).trans_eq (by norm_num)
      nlinarith [sq_nonneg ((x - y) - (y - s))]
    have hexp : Real.exp (-b * (x - y) ^ 2) ≤
        Real.exp b * Real.exp (-(b / 2) * (x - s) ^ 2) := by
      rw [← Real.exp_add, Real.exp_le_exp]
      linear_combination b * hsq
    rw [norm_smul, Real.norm_eq_abs, abs_neg]
    refine (mul_le_mul (hdecay _) hx (norm_nonneg (g x)) (by positivity)).trans ?_
    calc
      _ ≤ (C * (((2 : ℝ) ^ k * (1 + |x - s|) ^ k) *
          (Real.exp b * Real.exp (-(b / 2) * (x - s) ^ 2)))) * B :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (mul_le_mul hpoly hexp (Real.exp_pos _).le (by positivity)) hC) hB0
      _ = _ := by dsimp only [D, L]; ring
  · exact ae_of_all _ fun x y _ => by
      have harg : HasDerivAt (fun y : ℝ => x - y) (-1) y := (hasDerivAt_id y).const_sub x
      simpa only [Function.comp_def, mul_neg, mul_one] using
        ((hp (x - y)).comp y harg).smul_const (g x)

private theorem gaussianPDFReal_zero_mul_integrable {v : ℝ≥0} (hv : v ≠ 0) :
    Integrable (fun x => (x / v) * gaussianPDFReal 0 v x) := by
  have hi := (integrable_mul_exp_neg_mul_sq (b := (2 * (v : ℝ))⁻¹)
    (by positivity)).const_mul ((Real.sqrt (2 * Real.pi * v))⁻¹ / v)
  refine hi.congr (ae_of_all _ fun x => ?_)
  simp only [gaussianPDFReal_def, sub_zero, div_eq_mul_inv]
  ring_nf

/-- The derivative in the location of a Gaussian density integral. The bounded observable
may be only almost everywhere strongly measurable. -/
theorem hasDerivAt_integral_gaussianPDFReal_sub_smul
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ℝ → E} (hg : AEStronglyMeasurable g volume) {B : ℝ}
    (hB : ∀ᵐ x ∂volume, ‖g x‖ ≤ B)
    {v : ℝ≥0} (hv : v ≠ 0) (s : ℝ) :
    HasDerivAt (fun y => ∫ x, gaussianPDFReal 0 v (x - y) • g x)
      (∫ x, ((x - s) / v * gaussianPDFReal 0 v (x - s)) • g x) s := by
  have hv0 : 0 < (v : ℝ) := by exact_mod_cast pos_of_ne_zero hv
  let A := (Real.sqrt (2 * Real.pi * v))⁻¹
  have hh (x : ℝ) :
      |-(x / v) * gaussianPDFReal 0 v x| ≤ (A / v) *
        ((1 + |x|) ^ 1 * Real.exp (-(2 * (v : ℝ))⁻¹ * x ^ 2)) := by
    rw [abs_mul, abs_neg, abs_div, abs_of_nonneg hv0.le,
      abs_of_nonneg (gaussianPDFReal_nonneg _ _ _), pow_one]
    simp only [gaussianPDFReal_def, sub_zero]
    calc
      _ ≤ ((1 + |x|) / v) * (A * Real.exp (-(x ^ 2) / (2 * v))) := by
        gcongr
        linarith
      _ = _ := by simp only [div_eq_mul_inv]; ring_nf
  have hd (x : ℝ) : HasDerivAt (gaussianPDFReal 0 v) (-(x / v) * gaussianPDFReal 0 v x) x := by
    simpa only [sub_zero, neg_div] using TauCeti.Probability.hasDerivAt_gaussianPDFReal 0 v x
  have h := hasDerivAt_integral_comp_sub_smul_of_decay hg hB hd
    (integrable_gaussianPDFReal 0 v) (by positivity) hh s
  simpa only [neg_mul, neg_neg] using h

/-- The derivative of the Gaussian location score integral. In particular, the second
location derivative of a Gaussian average needs no derivative of the observable. -/
theorem hasDerivAt_integral_mul_gaussianPDFReal_sub_smul
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ℝ → E} (hg : AEStronglyMeasurable g volume) {B : ℝ}
    (hB : ∀ᵐ x ∂volume, ‖g x‖ ≤ B)
    {v : ℝ≥0} (hv : v ≠ 0) (s : ℝ) :
    HasDerivAt (fun y => ∫ x, ((x - y) / v * gaussianPDFReal 0 v (x - y)) • g x)
      (∫ x, ((((x - s) / v) ^ 2 - (v : ℝ)⁻¹) * gaussianPDFReal 0 v (x - s)) • g x) s := by
  let A := (Real.sqrt (2 * Real.pi * v))⁻¹
  let p (x : ℝ) := (x / v) * gaussianPDFReal 0 v x
  let p' (x : ℝ) := ((v : ℝ)⁻¹ - (x / v) ^ 2) * gaussianPDFReal 0 v x
  have hp (x : ℝ) : HasDerivAt p (p' x) x := by
    have h₁ := (hasDerivAt_id x).div_const (v : ℝ)
    refine (h₁.mul (TauCeti.Probability.hasDerivAt_gaussianPDFReal 0 v x)).congr_deriv ?_
    simp only [p', id_eq, one_div, sub_zero]
    ring
  have hdecay (x : ℝ) :
      |p' x| ≤ (A * ((v : ℝ)⁻¹ + (v : ℝ)⁻¹ ^ 2)) *
        ((1 + |x|) ^ 2 * Real.exp (-(2 * (v : ℝ))⁻¹ * x ^ 2)) := by
    have hInv : 0 ≤ (v : ℝ)⁻¹ := by positivity
    have hpoly : |(v : ℝ)⁻¹ - (x / v) ^ 2| ≤
        ((v : ℝ)⁻¹ + (v : ℝ)⁻¹ ^ 2) * (1 + |x|) ^ 2 := by
      refine (abs_sub _ _).trans ?_
      rw [abs_of_nonneg hInv, abs_of_nonneg (sq_nonneg _), div_pow, div_eq_mul_inv, ← inv_pow,
        add_mul]
      have hx : (1 : ℝ) ≤ (1 + |x|) ^ 2 := by nlinarith [abs_nonneg x, sq_nonneg |x|]
      have hx' : x ^ 2 ≤ (1 + |x|) ^ 2 := by nlinarith [abs_nonneg x, sq_abs x]
      exact add_le_add (le_mul_of_one_le_right hInv hx)
        (by rw [mul_comm]; exact mul_le_mul_of_nonneg_left hx' (sq_nonneg _))
    dsimp only [p']
    rw [abs_mul, abs_of_nonneg (gaussianPDFReal_nonneg _ _ _)]
    refine (mul_le_mul_of_nonneg_right hpoly (gaussianPDFReal_nonneg _ _ _)).trans_eq ?_
    simp only [gaussianPDFReal_def, sub_zero, div_eq_mul_inv, A]
    ring_nf
  have h := hasDerivAt_integral_comp_sub_smul_of_decay hg hB hp
    (gaussianPDFReal_zero_mul_integrable hv) (by positivity) hdecay s
  simpa only [p, p', ← neg_mul, neg_sub] using h

section LocationDensityCoefficients

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem integral_gaussianReal_affine_smul_eq_integral_density_smul {c : ℝ} (hc : c ≠ 0)
    (s : ℝ) (g : ℝ → E) :
    let v : ℝ≥0 := ⟨c ^ 2, sq_nonneg _⟩
    ∫ ξ, g (s + c * ξ) ∂gaussianReal 0 1 = ∫ x, gaussianPDFReal 0 v (x - s) • g x := by
  intro v
  have hv : v ≠ 0 := NNReal.coe_ne_zero.1 (pow_ne_zero 2 hc)
  have hm : (gaussianReal 0 1).map (fun ξ => s + c * ξ) = gaussianReal s v := by
    rw [show (fun ξ : ℝ => s + c * ξ) = (s + ·) ∘ (c * ·) from rfl,
      ← Measure.map_map (by fun_prop) (by fun_prop), gaussianReal_map_const_mul,
      mul_zero, mul_one, gaussianReal_map_const_add, zero_add]
    rfl
  let T : ℝ ≃ᵐ ℝ := (MeasurableEquiv.mulLeft₀ c hc).trans (MeasurableEquiv.addLeft s)
  have hT : ∀ ξ : ℝ, T ξ = s + c * ξ := fun _ => rfl
  calc
    _ = ∫ x, g x ∂((gaussianReal 0 1).map T) := by
      simpa only [hT] using (integral_map_equiv T g).symm
    _ = ∫ x, gaussianPDFReal 0 v (x - s) • g x := by
      rw [show (gaussianReal 0 1).map T = gaussianReal s v from hm,
        integral_gaussianReal_eq_integral_smul hv]
      simp only [gaussianPDFReal_def, sub_zero]

/-- The score of the translated density at an affine point is `ξ / c`. -/
private theorem add_mul_sub_div_sq {c : ℝ} (hc : c ≠ 0) (y ξ : ℝ) :
    (y + c * ξ - y) / c ^ 2 = ξ / c := by
  field_simp
  ring

/-- The Gaussian location derivative in standard-normal coordinates. The factor
`ξ / c` comes from the derivative of the translated density. -/
theorem hasDerivAt_integral_comp_add_mul_gaussianReal_of_ae_bounded
    {g : ℝ → E} (hg : AEStronglyMeasurable g volume) {B : ℝ}
    (hB : ∀ᵐ x ∂volume, ‖g x‖ ≤ B) {c : ℝ} (hc : c ≠ 0) (s : ℝ) :
    HasDerivAt (fun y => ∫ ξ, g (y + c * ξ) ∂gaussianReal 0 1)
      (∫ ξ, (ξ / c) • g (s + c * ξ) ∂gaussianReal 0 1) s := by
  let v : ℝ≥0 := ⟨c ^ 2, sq_nonneg _⟩
  have hv : v ≠ 0 := NNReal.coe_ne_zero.1 (pow_ne_zero 2 hc)
  have h := hasDerivAt_integral_gaussianPDFReal_sub_smul hg hB hv s
  have he (ξ : ℝ) : (s + c * ξ - s) / (v : ℝ) = ξ / c := add_mul_sub_div_sq hc s ξ
  have hscore := integral_gaussianReal_affine_smul_eq_integral_density_smul hc s
    (fun x => ((x - s) / (v : ℝ)) • g x)
  simp only [he, ← mul_smul, mul_comm] at hscore
  rw [← hscore] at h
  exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y =>
    integral_gaussianReal_affine_smul_eq_integral_density_smul hc y g)

/-- The second Gaussian location derivative in standard-normal coordinates, obtained by
differentiating the first score-weighted integral. -/
theorem hasDerivAt_integral_id_div_smul_comp_add_mul_gaussianReal
    {g : ℝ → E} (hg : AEStronglyMeasurable g volume) {B : ℝ}
    (hB : ∀ᵐ x ∂volume, ‖g x‖ ≤ B) {c : ℝ} (hc : c ≠ 0) (s : ℝ) :
    HasDerivAt (fun y => ∫ ξ, (ξ / c) • g (y + c * ξ) ∂gaussianReal 0 1)
      (∫ ξ, ((ξ ^ 2 - 1) / c ^ 2) • g (s + c * ξ) ∂gaussianReal 0 1) s := by
  let v : ℝ≥0 := ⟨c ^ 2, sq_nonneg _⟩
  have hv : v ≠ 0 := NNReal.coe_ne_zero.1 (pow_ne_zero 2 hc)
  have h := hasDerivAt_integral_mul_gaussianPDFReal_sub_smul hg hB hv s
  have harg (y ξ : ℝ) : (y + c * ξ - y) / (v : ℝ) = ξ / c := add_mul_sub_div_sq hc y ξ
  have he (ξ : ℝ) : ((s + c * ξ - s) / (v : ℝ)) ^ 2 - (v : ℝ)⁻¹ =
      (ξ ^ 2 - 1) / c ^ 2 := by
    rw [harg]
    change (ξ / c) ^ 2 - (c ^ 2)⁻¹ = (ξ ^ 2 - 1) / c ^ 2
    ring
  have hscore (y : ℝ) := integral_gaussianReal_affine_smul_eq_integral_density_smul hc y
    (fun x => ((x - y) / (v : ℝ)) • g x)
  have hscore' := integral_gaussianReal_affine_smul_eq_integral_density_smul hc s
    (fun x => ((((x - s) / (v : ℝ)) ^ 2) - (v : ℝ)⁻¹) • g x)
  simp only [harg, ← mul_smul, mul_comm] at hscore
  simp only [he, ← mul_smul, mul_comm] at hscore'
  rw [← hscore'] at h
  exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall hscore)

end LocationDensityCoefficients

private theorem hasDerivAt_integral_comp_add_mul_of_norm_le {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure ℝ} [IsFiniteMeasure μ]
    {f : ℝ → E} (hf : Differentiable ℝ f) {C : ℝ}
    (hC : ∀ x, ‖f x‖ ≤ C) (hC' : ∀ x, ‖deriv f x‖ ≤ C) (c t : ℝ) :
    HasDerivAt (fun s => ∫ z, f (s + c * z) ∂μ) (∫ z, deriv f (t + c * z) ∂μ) t := by
  have ha : Continuous (fun z : ℝ => f (t + c * z)) :=
    hf.continuous.comp (by fun_prop)
  have h := hasDerivAt_integral_comp_add_mul_of_dominated
    (m := id) (σ := fun _ => c) (m' := fun _ => 1) (σ' := fun _ => 0)
    (bound := fun _ => C) (μ := μ) (S := Set.univ) (t := t)
    (fun y => (hf y).hasDerivAt)
    univ_mem (fun s _ => hasDerivAt_id s) (fun s _ => hasDerivAt_const s c)
    (Integrable.of_bound ha.aestronglyMeasurable C (ae_of_all _ fun z => hC (t + c * z)))
    (ae_of_all μ fun z s _ => by
      simpa only [id_eq, zero_mul, add_zero, one_smul] using hC' (s + c * z))
    (integrable_const C)
  simpa only [id_eq, zero_mul, add_zero, one_smul] using h

/-- Bounded iterated derivatives pass through an affine location average under a finite measure.
Only the derivative of next order is used for domination at each step. -/
theorem iteratedDeriv_integral_comp_add_mul_of_norm_le {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure ℝ} [IsFiniteMeasure μ]
    {f : ℝ → E} {n : ℕ} (c : ℝ) (hd : ∀ j < n, Differentiable ℝ (iteratedDeriv j f))
    {C : ℝ} (hC : ∀ j ≤ n, ∀ x, ‖iteratedDeriv j f x‖ ≤ C) :
    iteratedDeriv n (fun s => ∫ z, f (s + c * z) ∂μ) =
      fun s => ∫ z, iteratedDeriv n f (s + c * z) ∂μ := by
  induction n with
  | zero => simp only [iteratedDeriv_zero]
  | succ j ih =>
    rw [iteratedDeriv_succ, ih (fun k hk => hd k (by omega)) (fun k hk => hC k (by omega))]
    funext t
    rw [iteratedDeriv_succ]
    exact (hasDerivAt_integral_comp_add_mul_of_norm_le (μ := μ) (hd j (Nat.lt_succ_self j))
      (hC j (Nat.le_succ j)) (fun x => by rw [← iteratedDeriv_succ]; exact hC _ le_rfl x)
      c t).deriv

/-- The two derivatives above the last bounded derivative of the observable come from the
Gaussian location weight and its derivative. -/
theorem iteratedDeriv_succ_succ_integral_comp_add_mul_gaussianReal {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → E} {n : ℕ}
    (hd : ∀ j < n, Differentiable ℝ (iteratedDeriv j f))
    (hm : AEStronglyMeasurable (iteratedDeriv n f) volume)
    {C : ℝ} (hC : ∀ j ≤ n, ∀ x, ‖iteratedDeriv j f x‖ ≤ C)
    {c : ℝ} (hc : c ≠ 0) :
    let W (s : ℝ) := ∫ z, f (s + c * z) ∂gaussianReal 0 1
    (iteratedDeriv (n + 1) W =
      fun s => ∫ z, (z / c) • iteratedDeriv n f (s + c * z) ∂gaussianReal 0 1) ∧
    (iteratedDeriv (n + 2) W =
      fun s => ∫ z, ((z ^ 2 - 1) / c ^ 2) • iteratedDeriv n f (s + c * z) ∂gaussianReal 0 1) := by
  intro W
  have hB := ae_of_all volume (hC n le_rfl)
  have h1 : iteratedDeriv (n + 1) W =
      fun s => ∫ z, (z / c) • iteratedDeriv n f (s + c * z) ∂gaussianReal 0 1 := by
    rw [iteratedDeriv_succ,
      iteratedDeriv_integral_comp_add_mul_of_norm_le (μ := gaussianReal 0 1) c hd hC]
    funext s
    exact (hasDerivAt_integral_comp_add_mul_gaussianReal_of_ae_bounded hm hB hc s).deriv
  refine ⟨h1, ?_⟩
  rw [iteratedDeriv_succ, h1]
  funext s
  exact (hasDerivAt_integral_id_div_smul_comp_add_mul_gaussianReal hm hB hc s).deriv

/-- At nonzero scale, a Gaussian location average gains two derivatives above any given order
of bounded derivatives of the observable. The highest input derivative need only be measurable. -/
theorem differentiable_iteratedDeriv_integral_comp_add_mul_gaussianReal
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → E} {n : ℕ}
    (hd : ∀ j < n, Differentiable ℝ (iteratedDeriv j f))
    (hm : AEStronglyMeasurable (iteratedDeriv n f) volume)
    {C : ℝ} (hC : ∀ j ≤ n, ∀ x, ‖iteratedDeriv j f x‖ ≤ C)
    {c : ℝ} (hc : c ≠ 0) :
    let W (s : ℝ) := ∫ z, f (s + c * z) ∂gaussianReal 0 1
    ∀ j < n + 2, Differentiable ℝ (iteratedDeriv j W) := by
  intro W j hj
  let γ := gaussianReal 0 1
  have hB := ae_of_all volume (hC n le_rfl)
  by_cases hjn : j < n
  · have hWj : iteratedDeriv j W = fun s => ∫ z, iteratedDeriv j f (s + c * z) ∂γ :=
      iteratedDeriv_integral_comp_add_mul_of_norm_le c
        (fun i hi => hd i (hi.trans hjn)) (fun i hi => hC i (hi.trans hjn.le))
    rw [hWj]
    exact fun t => (hasDerivAt_integral_comp_add_mul_of_norm_le (μ := γ) (hd j hjn)
      (hC j hjn.le) (fun x => by rw [← iteratedDeriv_succ]; exact hC _ (by omega) x)
      c t).differentiableAt
  rcases (show j = n ∨ j = n + 1 by omega) with he | he
  · rw [he]
    change Differentiable ℝ (iteratedDeriv n (fun s => ∫ z, f (s + c * z) ∂γ))
    rw [iteratedDeriv_integral_comp_add_mul_of_norm_le c hd hC]
    exact fun s =>
      (hasDerivAt_integral_comp_add_mul_gaussianReal_of_ae_bounded hm hB hc s).differentiableAt
  · rw [he]
    obtain ⟨hWj, -⟩ := iteratedDeriv_succ_succ_integral_comp_add_mul_gaussianReal hd hm hC hc
    change iteratedDeriv (n + 1) W = _ at hWj
    rw [hWj]
    exact fun s =>
      (hasDerivAt_integral_id_div_smul_comp_add_mul_gaussianReal hm hB hc s).differentiableAt

/-- **Price's theorem** in one dimension: the derivative of a Gaussian average in the variance is
half the average of the second derivative. -/
theorem hasDerivAt_integral_comp_sqrt_mul_add_gaussianReal {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f f' f'' : ℝ → F} (hf : ∀ y, HasDerivAt f (f' y) y)
    (hf' : ∀ y, HasDerivAt f' (f'' y) y) {C : ℝ} {k : ℕ} (hC : ∀ y, ‖f'' y‖ ≤ C * (1 + |y|) ^ k)
    (h : ℝ) {v : ℝ} (hv : 0 < v) :
    HasDerivAt (fun v => ∫ z, f (√v * z + h) ∂gaussianReal 0 1)
      ((1 / 2 : ℝ) • ∫ z, f'' (√v * z + h) ∂gaussianReal 0 1) v := by
  have hs : √v ≠ 0 := (Real.sqrt_pos.2 hv).ne'
  refine ((hasDerivAt_integral_comp_affine_gaussianReal_smul hf hf' hC h (√v)).scomp v
    ((hasDerivAt_id v).sqrt hv.ne')).congr_deriv ?_
  rw [smul_smul]
  congr 1
  simp only [id]
  field_simp

end ProbabilityTheory
