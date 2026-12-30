/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Analysis.SpecificLimits.NatFloorMul
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.IntegrableActivation
import TauCeti.MeasureTheory.Group.Measure
import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaEquivariance
import LeanMachineLearning.ForMathlib.Probability.Moments.CGFGaussianPoint
import LeanMachineLearning.ForMathlib.Probability.Moments.LogConcave.LinearTilt
public import Mathlib.Analysis.Convex.Strong.Basic
import LeanMachineLearning.ForMathlib.Probability.Moments.SignSum.SignSumTail
import LeanMachineLearning.ForMathlib.Probability.Moments.Tilted.GaussianField
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.PressureDifferentiability
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.ReplicaSymmetrySymmetricUnit
public import TauCeti.Probability.Distributions.Rademacher.Basic
import TauCeti.MeasureTheory.Integral.Pi

/-!
# Random restricted Boltzmann machines

A restricted Boltzmann machine has two layers. The visible units `s i` are independent with the laws
`ν i` before the coupling, the hidden units `t a` are independent with the laws `μ a`, and the only
interactions are the products `g a i * s i * t a` between the layers. In the random model, the
visible units are uniform signs and the couplings are `β N^{-1/2}` times independent standard
Gaussian variables. This model is also called the bipartite spin glass.

The integral over the hidden units is a product of integrals over one unit. So the free energy is
the free energy of the Ising perceptron whose activation is the cumulant generating function of a
hidden unit, `y ↦ log ∫ exp (β y t) dμ(t)`, and the Parisi formula for the perceptron gives the
limit.

## Main results

* `SpinGlasses.bipartiteFreeEnergy`: the free energy of two layers with the couplings `g`.
* `SpinGlasses.bipartiteFreeEnergy_transpose`: the two layers can be exchanged.
* `SpinGlasses.bipartiteFreeEnergy_eq_log_integral_cgf`: the integral over the hidden units.
* `SpinGlasses.bipartiteFreeEnergy_rademacherMeasure`: the identity with the Ising perceptron, and
  `SpinGlasses.bipartiteFreeEnergy_rademacherMeasure_eq_isingPatternFreeEnergy`: the same if every
  hidden unit has its own law.
* `SpinGlasses.tendsto_integral_bipartiteFreeEnergy`,
  `SpinGlasses.tendsto_integral_abs_bipartiteFreeEnergy_sub`: **the Parisi formula for random
  restricted Boltzmann machines**, for every law `μ` of the hidden units such that
  `exp (β² t² / 2)` is integrable.
* `SpinGlasses.exists_const_tendsto_integral_bipartiteFreeEnergy`: for hidden units in an interval
  `[A, B]` and `α (β (B - A) / 2)⁴ ≤ 1`, the limit is the value at a constant path.
* `SpinGlasses.tendsto_integral_bipartiteFreeEnergy_annealed_iff`: the exact region in which the
  limit is the annealed value, for symmetric bounded hidden units whose cumulant generating function
  has a decreasing second derivative on `[0, ∞)`.
* `SpinGlasses.tendsto_integral_bipartiteFreeEnergy_annealed_of_variance_tilted_le`: a sufficient
  condition for symmetric hidden units that may be unbounded, and
  `SpinGlasses.tendsto_integral_bipartiteFreeEnergy_annealed_of_strongConvexOn`: hidden units with a
  uniformly log-concave law.
* `SpinGlasses.tendsto_integral_bipartiteFreeEnergy_rademacherMeasure_iff`: for two layers of signs
  this region is `α β⁴ ≤ 1`.

## References

* A. Barra, G. Genovese, F. Guerra, *Equilibrium statistical mechanics of bipartite spin systems*,
  2011, arXiv:1012.1261, Section 3 and Theorem 3.
* A. Barra, G. Genovese, P. Sollich, D. Tantari, *Phase diagram of restricted Boltzmann machines and
  generalised Hopfield networks with arbitrary priors*, arXiv:1702.05882.
* OpenAI, *The free energy of the Ising random perceptron*, 2026, Theorem 8.3.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Set
open TauCeti.Probability (rademacherMeasure)
open scoped Matrix NNReal Pointwise

namespace SpinGlasses

open scoped IsingPerturbation

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- **The free energy of a restricted Boltzmann machine**: `log ∫∫ exp (∑ a i, g a i * s i * t a)`,
where the visible units `s i` are integrated against `ν i`, the hidden units `t a` are integrated
against `μ a`, and `g` is the matrix of the couplings. Every unit has its own law, so a bias `b a`
of a hidden unit is the density `exp (b a * t)` of `μ a`, and similarly for the visible units. -/
noncomputable def bipartiteFreeEnergy (ν : ι → Measure ℝ) (μ : κ → Measure ℝ) (g : Matrix κ ι ℝ) :
    ℝ :=
  Real.log (∫ p : (ι → ℝ) × (κ → ℝ), Real.exp (p.2 ⬝ᵥ g *ᵥ p.1)
    ∂(Measure.pi ν).prod (Measure.pi μ))

theorem bipartiteFreeEnergy_def (ν : ι → Measure ℝ) (μ : κ → Measure ℝ) (g : Matrix κ ι ℝ) :
    bipartiteFreeEnergy ν μ g =
      Real.log (∫ p : (ι → ℝ) × (κ → ℝ), Real.exp (p.2 ⬝ᵥ g *ᵥ p.1)
        ∂(Measure.pi ν).prod (Measure.pi μ)) := rfl

/-- **The symmetry between the layers:** if the layers are exchanged and the matrix of the couplings
is transposed, then the free energy does not change. -/
theorem bipartiteFreeEnergy_transpose (ν : ι → Measure ℝ) (μ : κ → Measure ℝ)
    [∀ i, SigmaFinite (ν i)] [∀ a, SigmaFinite (μ a)] (g : Matrix κ ι ℝ) :
    bipartiteFreeEnergy μ ν gᵀ = bipartiteFreeEnergy ν μ g := by
  simp only [bipartiteFreeEnergy_def]
  rw [← integral_prod_swap]
  simp only [Prod.fst_swap, Prod.snd_swap, Matrix.mulVec_transpose, Matrix.dotProduct_mulVec,
    dotProduct_comm]

/-- **The integral over the hidden units.** Let the laws `μ a ≠ 0` of the hidden units be
σ-finite. The laws `ν i` of the visible units are any measures. Let `u = g *ᵥ s` be the vector of
the fields on the hidden units, and for almost every configuration `s` of the visible units let
`exp (u a * t)` be `μ a`-integrable in `t` for all `a`. Then the free energy is
`log ∫ exp (∑ a, K a (u a))`, where `K a` is the cumulant generating function of the
unit `a`. If the integral over `s` is infinite, then both sides are `log 0`. -/
theorem bipartiteFreeEnergy_eq_log_integral_cgf {ν : ι → Measure ℝ} {μ : κ → Measure ℝ}
    [∀ a, SigmaFinite (μ a)] [∀ a, NeZero (μ a)] {g : Matrix κ ι ℝ} (h : ∀ᵐ s ∂Measure.pi ν, ∀ a,
      Integrable (fun y => Real.exp ((g *ᵥ s) a * y)) (μ a)) :
    bipartiteFreeEnergy ν μ g =
      Real.log (∫ s, Real.exp (∑ a, cgf id (μ a) ((g *ᵥ s) a)) ∂Measure.pi ν) := by
  rw [bipartiteFreeEnergy_def, integral_eq_lintegral_of_nonneg_ae
    (.of_forall fun _ => (Real.exp_pos _).le) (by fun_prop), lintegral_prod _ (by fun_prop)]
  have key : ∀ᵐ s ∂Measure.pi ν,
      ∫⁻ t, ENNReal.ofReal (Real.exp (t ⬝ᵥ g *ᵥ s)) ∂Measure.pi μ =
        ENNReal.ofReal (Real.exp (∑ a, cgf id (μ a) ((g *ᵥ s) a))) := by
    filter_upwards [h] with s hs
    have e (t : κ → ℝ) : ENNReal.ofReal (Real.exp (t ⬝ᵥ g *ᵥ s)) =
        ∏ a, ENNReal.ofReal (Real.exp ((g *ᵥ s) a * t a)) := by
      rw [← ENNReal.ofReal_prod_of_nonneg fun _ _ => (Real.exp_pos _).le, ← Real.exp_sum]
      simp only [dotProduct, mul_comm]
    simp only [e]
    rw [TauCeti.lintegral_fintype_prod_eq_prod μ
      (f := fun a y => ENNReal.ofReal (Real.exp ((g *ᵥ s) a * y))) fun a => by fun_prop,
      Real.exp_sum, ENNReal.ofReal_prod_of_nonneg fun _ _ => (Real.exp_pos _).le]
    refine Finset.prod_congr rfl fun a _ => ?_
    rw [← ofReal_integral_eq_lintegral_ofReal (hs a) (.of_forall fun _ => (Real.exp_pos _).le)]
    exact congrArg ENNReal.ofReal (exp_cgf (X := id) (hs a)).symm
  rw [lintegral_congr_ae key]
  have hc (a : κ) : Measurable (cgf id (μ a)) := measurable_cgf aemeasurable_id
  have hF : Measurable fun s => Real.exp (∑ a, cgf id (μ a) ((g *ᵥ s) a)) :=
    Real.measurable_exp.comp (Finset.measurable_sum _ fun a _ => (hc a).comp (by fun_prop))
  rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ => (Real.exp_pos _).le)
    hF.aestronglyMeasurable]

variable {N M : ℕ} {μ : Measure ℝ} {α β A B : ℝ}

/-- **A restricted Boltzmann machine with visible signs is an Ising perceptron with one activation
function for each hidden unit.** Let the visible units be `N` uniform signs. Let the hidden unit `a`
have the type `(x a).1` and the σ-finite law `μ (x a).1 ≠ 0`, and let its couplings be
`β N^{-1/2} (x a).2 i`. If `exp (β y t)` is integrable in `t` for the law of every hidden unit and
for all `y`, then the free energy is that of the patterns `x a` with the activation
`y ↦ log ∫ exp (β y t) dμ θ (t)` for the type `θ`. -/
theorem bipartiteFreeEnergy_rademacherMeasure_eq_isingPatternFreeEnergy {Θ : Type*}
    {μ : Θ → Measure ℝ} [∀ θ, SigmaFinite (μ θ)] [∀ θ, NeZero (μ θ)] {x : Fin M → Θ × (Fin N → ℝ)}
    (hμ : ∀ a y, Integrable (fun t => Real.exp (β * y * t)) (μ (x a).1)) :
    bipartiteFreeEnergy (fun _ => rademacherMeasure) (fun a => μ (x a).1)
        ((β / √N) • Matrix.of fun a => (x a).2) =
      isingPatternFreeEnergy (fun σ y => cgf id (μ y.1) (β * patternField[N, σ, y.2])) x := by
  have e (s : Fin N → ℝ) (a : Fin M) : (((β / √N) • Matrix.of fun a => (x a).2) *ᵥ s) a =
      β * ((fun i => (√(N : ℝ))⁻¹ * s i) ⬝ᵥ (x a).2) := by
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
    ring
  have hc (θ : Θ) : Measurable (cgf id (μ θ)) := measurable_cgf aemeasurable_id
  rw [bipartiteFreeEnergy_eq_log_integral_cgf
      (.of_forall fun s a => by simpa only [e] using hμ a _),
    isingPatternFreeEnergy_eq_log_integral_uniformOn,
    ← measurePreserving_coe_uniformOn_pi_rademacherMeasure.map_eq, integral_map]
  · simp only [e]
  · exact measurePreserving_coe_uniformOn_pi_rademacherMeasure.measurable.aemeasurable
  · exact (Real.measurable_exp.comp (Finset.measurable_sum _ fun a _ =>
      (hc _).comp (by fun_prop))).aestronglyMeasurable

/-- **A restricted Boltzmann machine with visible signs is an Ising perceptron.** Let the visible
units be `N` uniform signs, let the couplings be `β N^{-1/2} x a i`, and let `exp (β y t)` be
integrable for the law `μ ≠ 0` of a hidden unit, for all `y`. Then the free energy is that of the
perceptron with the patterns `x a` and the activation `y ↦ log ∫ exp (β y t) dμ(t)`. -/
theorem bipartiteFreeEnergy_rademacherMeasure [SigmaFinite μ] [NeZero μ]
    (hμ : ∀ y, Integrable (fun h => Real.exp (β * y * h)) μ) (x : Fin M → Fin N → ℝ) :
    bipartiteFreeEnergy (fun _ => rademacherMeasure) (fun _ => μ) ((β / √N) • Matrix.of x) =
      perceptronFreeEnergy (fun y => cgf id μ (β * y)) x :=
  bipartiteFreeEnergy_rademacherMeasure_eq_isingPatternFreeEnergy (Θ := Unit) (μ := fun _ => μ)
    (x := fun a => ((), x a)) fun _ => hμ

/-- If `exp (β² t² / 2)` is integrable, then so is `exp (β y t)` for all `y`, and the activation
`y ↦ log ∫ exp (β y t) dμ(t)` satisfies the conditions of the Parisi formula. -/
private theorem integrable_activation_of_integrable_exp_sq [NeZero μ]
    (hμ : Integrable (fun t => Real.exp (β ^ 2 / 2 * t ^ 2)) μ) :
    IsFiniteMeasure μ ∧ (∀ y, Integrable (fun t => Real.exp (β * y * t)) μ) ∧
      Integrable (fun y => cgf id μ (β * y)) (gaussianReal 0 1) ∧
        Integrable (fun y => Real.exp (cgf id μ (β * y))) (gaussianReal 0 1) := by
  have _ : IsFiniteMeasure μ := (integrable_const_iff_isFiniteMeasure (one_ne_zero (α := ℝ))).1 <|
    hμ.mono' (by fun_prop) (.of_forall fun h => by
      rw [norm_one]
      exact Real.one_le_exp (by positivity))
  have hi : Integrable (fun t : ℝ => Real.exp (0 * id t + β ^ 2 / 2 * id t ^ 2)) μ := by
    simpa using hμ
  have h1 := integrable_exp_add_mul_mul_of_sq aemeasurable_id hi
  have h2 := integrable_exp_cgf_add_mul_gaussianReal aemeasurable_id hi
  have h3 := integrable_cgf_add_mul_gaussianReal aemeasurable_id hi
  simp only [zero_add, id_eq] at h1 h2 h3
  exact ⟨‹_›, h1, h3, h2⟩

/-- **The Parisi formula for random restricted Boltzmann machines.** The visible units are `N`
uniform signs, the `M N` hidden units have the law `μ ≠ 0`, and the couplings are `β N^{-1/2}` times
independent standard Gaussian variables. If `exp (β² t² / 2)` is `μ`-integrable and `M N / N → α`
with `α ≥ 0`, then the mean free energy per visible unit converges to the variational value of the
Ising perceptron with the activation `y ↦ log ∫ exp (β y t) dμ(t)`. The condition on `μ` holds for
bounded hidden units and every `β`, and for standard Gaussian hidden units if `β² < 1`. -/
theorem tendsto_integral_bipartiteFreeEnergy [NeZero μ] {M : ℕ → ℕ}
    (hμ : Integrable (fun h => Real.exp (β ^ 2 / 2 * h ^ 2)) μ)
    (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α)) :
    Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * ∫ x, bipartiteFreeEnergy
      (fun _ => rademacherMeasure) (fun _ => μ)
      ((β / √N) • Matrix.of x) ∂patternLaw[M N, N]) atTop
        (𝓝 (perceptronParisiValue (fun y => cgf id μ (β * y)) α)) := by
  obtain ⟨_, h1, h2, h3⟩ := integrable_activation_of_integrable_exp_sq hμ
  simp only [bipartiteFreeEnergy_rademacherMeasure h1]
  exact tendsto_integral_perceptronFreeEnergy_of_integrable
    ((measurable_cgf aemeasurable_id).comp (by fun_prop)) h2 h3 hM

/-- **The free energy of a random restricted Boltzmann machine converges in `L¹`**, under the
conditions of `tendsto_integral_bipartiteFreeEnergy`: `μ ≠ 0`, `exp (β² t² / 2)` is `μ`-integrable,
and `M N / N → α` with `α ≥ 0`. So it is self-averaging. -/
theorem tendsto_integral_abs_bipartiteFreeEnergy_sub [NeZero μ] {M : ℕ → ℕ}
    (hμ : Integrable (fun t => Real.exp (β ^ 2 / 2 * t ^ 2)) μ)
    (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α)) :
    Tendsto (fun N : ℕ => ∫ x, |(N : ℝ)⁻¹ * bipartiteFreeEnergy
      (fun _ => rademacherMeasure) (fun _ => μ)
      ((β / √N) • Matrix.of x) - perceptronParisiValue (fun y => cgf id μ (β * y)) α|
        ∂patternLaw[M N, N]) atTop (𝓝 0) := by
  obtain ⟨_, h1, h2, h3⟩ := integrable_activation_of_integrable_exp_sq hμ
  simp only [bipartiteFreeEnergy_rademacherMeasure h1]
  exact tendsto_integral_abs_perceptronFreeEnergy_sub_of_integrable
    ((measurable_cgf aemeasurable_id).comp (by fun_prop)) h2 h3 hM

/-- For bounded hidden units, `exp (β² t² / 2)` is integrable. -/
private theorem integrable_exp_sq_of_mem_Icc [IsFiniteMeasure μ] (hb : ∀ᵐ t ∂μ, t ∈ Icc A B)
    (β : ℝ) : Integrable (fun t => Real.exp (β ^ 2 / 2 * t ^ 2)) μ := by
  simpa using integrable_exp_mul_add_mul_sq_of_mem_Icc (X := id) aemeasurable_id hb 0 (β ^ 2 / 2)

/-- The data of the constant path `c`, with one interval. -/
local macro "κ[" c:term "]" : term => `(fun p : ℕ => if p = 0 then (0 : ℝ) else $c)

/-- **Replica symmetry for bounded hidden units.** Let the law `μ ≠ 0` of the hidden units be a
finite measure on an interval `[A, B]`, let `α ≥ 0`, and let `α (β (B - A) / 2)⁴ ≤ 1`. For an
interval of length `2 ℓ` this is `α β⁴ ℓ⁴ ≤ 1`. Then the limit of the mean free energy per visible
unit is the value of the variational functional at a constant path. No symmetry of `μ` is needed. -/
theorem exists_const_tendsto_integral_bipartiteFreeEnergy [NeZero μ] [IsFiniteMeasure μ]
    {M : ℕ → ℕ} (hb : ∀ᵐ t ∂μ, t ∈ Icc A B) (hαβ : α * (β * (B - A) / 2) ^ 4 ≤ 1)
    (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α)) :
    ∃ c ∈ Icc (0 : ℝ) 1, Tendsto (fun N : ℕ => (((N : ℝ)⁻¹ * ∫ x, bipartiteFreeEnergy
      (fun _ => rademacherMeasure) (fun _ => μ) ((β / √N) • Matrix.of x)
        ∂patternLaw[M N, N] : ℝ) : EReal)) atTop
        (𝓝 (((α * stepPathRecursion (fun y => cgf id μ (β * y)) 1 1 (fun p => p) κ[c] : ℝ) :
          EReal) + isingEntropy (stepPath 1 (fun p => p) κ[c]))) := by
  have hα := nonneg_of_tendsto_natCast_div hM
  obtain ⟨c, hc, h⟩ := exists_const_minimizer_cgf_mul_add (X := id) aemeasurable_id hb hα hαβ 0
  simp only [add_zero] at h
  refine ⟨c, hc, h ▸ (continuous_coe_real_ereal.tendsto _).comp ?_⟩
  exact tendsto_integral_bipartiteFreeEnergy (integrable_exp_sq_of_mem_Icc hb β) hM

/-- **The exact annealed region for symmetric hidden units.** Let the law `μ ≠ 0` of the hidden
units be a finite symmetric measure on `[-B, B]`, let the second derivative of its cumulant
generating function decrease on `[0, ∞)` (this is the property in the GHS inequality), and let
`M N / N → α` with `α ≥ 0`. The mean free energy per visible unit converges to the annealed value
`α log ∫ exp (β² t² / 2) dμ(t)` if and only if `α (β² m)² ≤ 1`, where `m` is the second moment of a
hidden unit for the density proportional to `exp (β² t² / 2)`. -/
theorem tendsto_integral_bipartiteFreeEnergy_annealed_iff [NeZero μ] [IsFiniteMeasure μ]
    {M : ℕ → ℕ} (hb : ∀ᵐ t ∂μ, |t| ≤ B) (hsymm : IdentDistrib id (fun t => -t) μ μ)
    (hanti : AntitoneOn (deriv (deriv (cgf id μ))) (Ici 0))
    (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α)) :
    Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * ∫ x, bipartiteFreeEnergy
      (fun _ => rademacherMeasure) (fun _ => μ)
      ((β / √N) • Matrix.of x) ∂patternLaw[M N, N]) atTop
        (𝓝 (α * Real.log (∫ t, Real.exp (β ^ 2 / 2 * t ^ 2) ∂μ))) ↔
      α * (β ^ 2 * ∫ t, t ^ 2 ∂μ.tilted fun t => β ^ 2 / 2 * t ^ 2) ^ 2 ≤ 1 := by
  have hα := nonneg_of_tendsto_natCast_div hM
  have h := tendsto_integral_bipartiteFreeEnergy
    (integrable_exp_sq_of_mem_Icc (hb.mono fun _ h => abs_le.1 h) β) hM
  refine Iff.trans ⟨fun h' => tendsto_nhds_unique h h', fun e => e ▸ h⟩ ?_
  exact perceptronParisiValue_cgf_eq_iff_of_antitoneOn (X := id) aemeasurable_id hb hsymm hanti hα

/-- **The annealed value for symmetric hidden units with bounded tilted variances.** Let the law
`μ ≠ 0` of the hidden units be symmetric with all exponential moments, and let its variance be at
most `v` after every exponential tilt. If `β² v < 1`, `M N / N → α` and
`α (β² v / (1 - β² v))² ≤ 1`, then the mean free energy per visible unit converges to the annealed
value `α log ∫ exp (β² t² / 2) dμ(t)`. The hidden units may be unbounded. -/
theorem tendsto_integral_bipartiteFreeEnergy_annealed_of_variance_tilted_le [NeZero μ] [SFinite μ]
    {M : ℕ → ℕ} {v : ℝ} (hset : integrableExpSet id μ = univ)
    (hsymm : IdentDistrib id (fun t => -t) μ μ)
    (hv : ∀ x, Var[id; μ.tilted fun t => x * t] ≤ v) (hβ : β ^ 2 * v < 1)
    (hαβ : α * (β ^ 2 * v / (1 - β ^ 2 * v)) ^ 2 ≤ 1)
    (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α)) :
    Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * ∫ x, bipartiteFreeEnergy
      (fun _ => rademacherMeasure) (fun _ => μ)
      ((β / √N) • Matrix.of x) ∂patternLaw[M N, N]) atTop
        (𝓝 (α * Real.log (∫ t, Real.exp (β ^ 2 / 2 * t ^ 2) ∂μ))) := by
  have h := tendsto_integral_bipartiteFreeEnergy
    (by simpa only [zero_mul, zero_add, id] using
      integrable_exp_mul_add_sq_of_variance_tilted_le aemeasurable_id hset hv hβ 0) hM
  rwa [perceptronParisiValue_cgf_of_variance_tilted_le aemeasurable_id hset hsymm hv hβ
    (nonneg_of_tendsto_natCast_div hM) hαβ] at h

/-- **The annealed value for uniformly log-concave hidden units.** Let the hidden units have a
density proportional to `exp (-H)` on a symmetric set `C`, where `H` is even and `m`-strongly convex
on `C`. If `β² < m`, `M N / N → α` and `α (β² / (m - β²))² ≤ 1`, then the mean free energy per
visible unit converges to the annealed value `α log ∫ exp (β² t² / 2) dμ(t)`. For the standard
Gaussian law `H t = t² / 2` and `m = 1`. -/
theorem tendsto_integral_bipartiteFreeEnergy_annealed_of_strongConvexOn {M : ℕ → ℕ} {C : Set ℝ}
    {H : ℝ → ℝ} {m : ℝ≥0} (hH : StrongConvexOn C m H) (hC : -C = C) (heven : H.Even)
    (hμ : μ = (volume.restrict C).tilted fun t => -H t) [NeZero μ] (hβ : β ^ 2 < m)
    (hαβ : α * (β ^ 2 / (m - β ^ 2)) ^ 2 ≤ 1)
    (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α)) :
    Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * ∫ x, bipartiteFreeEnergy
      (fun _ => rademacherMeasure) (fun _ => μ)
      ((β / √N) • Matrix.of x) ∂patternLaw[M N, N]) atTop
        (𝓝 (α * Real.log (∫ t, Real.exp (β ^ 2 / 2 * t ^ 2) ∂μ))) := by
  have hm : (0 : ℝ) < m := (sq_nonneg β).trans_lt hβ
  have hm0 : m ≠ 0 := (NNReal.coe_pos.1 hm).ne'
  have : (volume.restrict C).IsNegInvariant := Measure.isNegInvariant_restrict hC
  have : μ.IsNegInvariant := hμ ▸ isNegInvariant_tilted _ fun t => congrArg _ (heven t)
  have : SFinite μ := by rw [hμ]; infer_instance
  refine tendsto_integral_bipartiteFreeEnergy_annealed_of_variance_tilted_le (v := (m : ℝ)⁻¹)
    (hμ ▸ integrableExpSet_eq_univ_of_strongConvexOn hH hm0 (.id ℝ ℝ))
    ⟨aemeasurable_id, measurable_neg.aemeasurable, by
      rw [Measure.map_id]; exact (Measure.map_neg_eq_self μ).symm⟩ (fun x => ?_) ?_ ?_ hM
  · simpa [hμ] using variance_tilted_mul_le_of_strongConvexOn hH hm0 (.id ℝ ℝ) x
  · rwa [← div_eq_mul_inv, div_lt_one hm]
  · rwa [← div_eq_mul_inv, one_sub_div hm.ne', div_div_div_cancel_right₀ hm.ne']

/-- **The exact annealed region for two layers of signs.** Let `M N / N → α` with `α ≥ 0`. The mean
free energy per visible unit of two layers of uniform signs converges to the annealed value
`α β² / 2` if and only if `α β⁴ ≤ 1`. With `N₁` visible and `N₂` hidden units, `a = N₁ / (N₁ + N₂)`
and the couplings `b √(2 / (N₁ + N₂))`, one has `α = (1 - a) / a` and `β² = 2 a b²`, and the
condition is `2 b² √(a (1 - a)) ≤ 1`. -/
theorem tendsto_integral_bipartiteFreeEnergy_rademacherMeasure_iff {M : ℕ → ℕ}
    (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α)) :
    Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * ∫ x, bipartiteFreeEnergy
      (fun _ => rademacherMeasure) (fun _ => rademacherMeasure)
      ((β / √N) • Matrix.of x) ∂patternLaw[M N, N]) atTop (𝓝 (α * (β ^ 2 / 2))) ↔
        α * β ^ 4 ≤ 1 := by
  have hα := nonneg_of_tendsto_natCast_div hM
  have h := tendsto_integral_bipartiteFreeEnergy (μ := rademacherMeasure) (β := β)
    (TauCeti.Probability.integrable_rademacherMeasure _) hM
  simp only [TauCeti.Probability.cgf_id_rademacherMeasure] at h
  exact Iff.trans ⟨fun h' => tendsto_nhds_unique h h', fun e => e ▸ h⟩
    (perceptronParisiValue_log_cosh_eq_iff hα)

end SpinGlasses
