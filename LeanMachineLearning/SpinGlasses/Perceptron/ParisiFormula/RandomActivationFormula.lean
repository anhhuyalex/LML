/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Moment.MeanAbsoluteDeviation
import LeanMachineLearning.ForMathlib.Analysis.SpecificLimits.NatFloorMul
import LeanMachineLearning.ForMathlib.MeasureTheory.Function.FiniteLabelApproximation
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.MeanSquareConvergence
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.ContactPointUpperBound
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.RandomActivationLowerBound
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.RandomActivationReplacement
import LeanMachineLearning.ForMathlib.Analysis.Normed.Group.CompactSupportBound
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.MeasurePreservingSymmetry

/-!
# The Parisi formula for the Ising perceptron with random activation functions

Each of the `M` patterns consists of a type `θ` with the law `ν` and an independent standard
Gaussian vector `x ∈ ℝ^N`, and it contributes `f θ (N^{-1/2} σ · x)` to the energy of the
configuration `σ`. Let `M / N → α`. Under the integrability conditions
`SpinGlasses.IsIntegrableActivation`, the free energy per spin converges in `L¹` to the variational
value `randomPerceptronParisiValue ν f α`, which is the infimum over the step paths `q` of
`α ∫ V_{f θ}(q) dν(θ)` plus the Ising entropy of `q`.

For finitely many smooth functions with compact support, the limit in mean is the combination of the
upper bound of `ContactPointUpperBound.lean` and of the lower bound of
`RandomActivationLowerBound.lean`. A bounded measurable random function is close, in `L¹` of the
type and the field, to a random function with finitely many smooth values. The general case is
reduced to the bounded one in `RandomActivationReplacement.lean`.

The conditions hold if `|f θ y| ≤ k θ + L θ |y|` with `k` integrable and `L` square integrable, see
`SpinGlasses.IsIntegrableActivation.of_abs_le_add_mul_abs`.
Fu and Sohn assume one Lipschitz constant for all types, and an integrable value at `0`; this is the
case of a constant `L`. The formula for one activation function is the case of a constant family.

## Main results

* `SpinGlasses.IsIntegrableActivation.tendsto_integral_abs_isingPatternFreeEnergy_sub`: convergence
  in `L¹`.
* `SpinGlasses.IsIntegrableActivation.tendsto_integral_isingPatternFreeEnergy`,
  `SpinGlasses.IsIntegrableActivation.tendsto_measureReal_isingPatternFreeEnergy_sub`: convergence
  in mean and in probability.
* `SpinGlasses.tendsto_integral_sq_isingPatternFreeEnergy_sub`: convergence in mean square, if
  `exp |f θ (G)|` is integrable over the type and the field.

## References

* OpenAI, *The free energy of the Ising random perceptron*, 2026, Theorems 2.3 and 8.3 for one
  activation function.
* D. Fu, Y. Sohn, *Parisi formula for Ising and spherical perceptrons*, 2026, Theorem 1.1, for
  random Lipschitz functions.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics Function
open scoped NNReal

namespace SpinGlasses

open scoped IsingPerturbation

variable {Θ : Type*} [MeasurableSpace Θ] {ν : Measure Θ} [IsProbabilityMeasure ν]
  {f : Θ → ℝ → ℝ} {α ε B : ℝ} {M : ℕ → ℕ}

/-! ### Square integrability -/

/-- The free energy is square integrable, and its variance is at most `M 𝔼 exp |f θ (G)|`. -/
theorem memLp_two_and_variance_typed_isingPatternFreeEnergy_le (hf : Measurable (uncurry f))
    (he : Integrable (fun z => Real.exp |uncurry f z|) (ν.prod (gaussianReal 0 1))) {N : ℕ}
    (hN : N ≠ 0) (m : ℕ) :
    MemLp (fun x => isingPatternFreeEnergy typedEnergy[N, f] x) 2
        (Measure.pi fun _ : Fin m => typedPatternLaw[ν, N]) ∧
      Var[fun x => isingPatternFreeEnergy typedEnergy[N, f] x;
        Measure.pi fun _ : Fin m => typedPatternLaw[ν, N]] ≤
          m * ∫ z, Real.exp |uncurry f z| ∂(ν.prod (gaussianReal 0 1)) := by
  have hmp (σ : Fin N → ℤˣ) := (MeasurePreserving.id ν).prod (measurePreserving_patternField hN σ)
  exact variance_isingPatternFreeEnergy_le (fun σ => measurable_typedEnergy hf σ)
    (fun _ σ => (hmp σ).integrable_comp_of_integrable he)
    (fun _ σ => ((hmp σ).integral_comp_of_aestronglyMeasurable he.1).le)

/-- The exponential of the absolute value of a bounded random activation function is integrable. -/
theorem integrable_exp_abs_uncurry_of_abs_le (hf : Measurable (uncurry f))
    (hB : ∀ θ x, |f θ x| ≤ B) :
    Integrable (fun z => Real.exp |uncurry f z|) (ν.prod (gaussianReal 0 1)) :=
  .of_bound (continuous_abs.measurable.comp hf).exp.aestronglyMeasurable (Real.exp B)
    (ae_of_all _ fun z => by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_exp.2 (hB z.1 z.2))

/-! ### Finitely many smooth functions -/

/-- **The limit for a finite family of smooth activations with compact support.** -/
theorem tendsto_integral_isingPatternFreeEnergy_of_contDiff [Finite Θ] [MeasurableSingletonClass Θ]
    (hf : ∀ θ, ContDiff ℝ 3 (f θ)) (hfc : ∀ θ, HasCompactSupport (f θ))
    (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α)) :
    Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * ∫ x, isingPatternFreeEnergy typedEnergy[N, f] x
      ∂(Measure.pi fun _ : Fin (M N) => typedPatternLaw[ν, N])) atTop
        (𝓝 (randomPerceptronParisiValue ν f α)) := by
  obtain ⟨B, hB⟩ := HasCompactSupport.exists_forall_norm_le hfc fun θ => (hf θ).continuous
  have hB (θ : Θ) (x : ℝ) : |f θ x| ≤ B.toNNReal := (hB θ x).trans (Real.le_coe_toNNReal B)
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  filter_upwards [eventually_integral_isingPatternFreeEnergy_le (ν := ν)
    (measurable_from_prod_countable_right fun θ => (hf θ).continuous.measurable) hB hM
      (half_pos hε), eventually_le_integral_isingPatternFreeEnergy_of_contDiff (ν := ν) hf hfc hM
        (half_pos hε)] with N h1 h2
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- The free energy depends only on the law of the activation function: it can be calculated with a
label `τ θ` of the type, if the activation function is a function of the label. -/
theorem integral_comp_isingPatternFreeEnergy_map {T : Type*} [MeasurableSpace T] {τ : Θ → T}
    (hτ : Measurable τ) {g : T → ℝ → ℝ} (hg : Measurable (uncurry g)) (N m : ℕ) {F : ℝ → ℝ}
    (hF : Measurable F) :
    ∫ x, F (isingPatternFreeEnergy typedEnergy[N, fun θ => g (τ θ)] x)
        ∂(Measure.pi fun _ : Fin m => typedPatternLaw[ν, N]) =
      ∫ x, F (isingPatternFreeEnergy typedEnergy[N, g] x)
        ∂(Measure.pi fun _ : Fin m => typedPatternLaw[ν.map τ, N]) := by
  have := (Measure.isProbabilityMeasure_map_iff hτ.aemeasurable).2 ‹IsProbabilityMeasure ν›
  exact (measurePreserving_pi _ (fun _ : Fin m => typedPatternLaw[ν.map τ, N]) fun _ =>
    (hτ.measurePreserving ν).prod
      (MeasurePreserving.id (Measure.pi fun _ : Fin N =>
        gaussianReal 0 1))).integral_comp_of_aestronglyMeasurable
        (g := fun x => F (isingPatternFreeEnergy typedEnergy[N, g] x))
        (hF.comp (measurable_isingPatternFreeEnergy
          fun σ => measurable_typedEnergy hg σ)).aestronglyMeasurable

/-- The convergence in `L¹` for finitely many smooth functions `ψ` and a random label `τ`. -/
theorem tendsto_integral_abs_isingPatternFreeEnergy_sub_of_label {T : Type*} [Finite T]
    [MeasurableSpace T] [MeasurableSingletonClass T] {τ : Θ → T} (hτ : Measurable τ)
    {ψ : T → ℝ → ℝ} (hψ : ∀ t, ContDiff ℝ 3 (ψ t)) (hψc : ∀ t, HasCompactSupport (ψ t))
    (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α)) :
    Tendsto (fun N : ℕ => ∫ x, |(N : ℝ)⁻¹ * isingPatternFreeEnergy typedEnergy[N, fun θ => ψ (τ θ)]
      x - randomPerceptronParisiValue ν (fun θ => ψ (τ θ)) α|
        ∂(Measure.pi fun _ : Fin (M N) => typedPatternLaw[ν, N])) atTop (𝓝 0) := by
  have := (Measure.isProbabilityMeasure_map_iff hτ.aemeasurable).2 ‹IsProbabilityMeasure ν›
  have hψm : Measurable (uncurry ψ) :=
    measurable_from_prod_countable_right fun t => (hψ t).continuous.measurable
  obtain ⟨B, hB⟩ := HasCompactSupport.exists_forall_norm_le hψc fun t => (hψ t).continuous
  have h := tendsto_integral_abs_isingPatternFreeEnergy_sub_of_abs_le
    (ρ := fun N _ => typedPatternLaw[ν.map τ, N]) (U := fun N => typedEnergy[N, ψ])
    (fun N σ => measurable_typedEnergy hψm σ) (fun N σ y => hB _ _) hM
    (tendsto_integral_isingPatternFreeEnergy_of_contDiff hψ hψc hM)
  rw [randomPerceptronParisiValue_map hτ hψm] at h
  refine h.congr fun N => ?_
  exact (integral_comp_isingPatternFreeEnergy_map hτ hψm N (M N) (F := fun t => |(N : ℝ)⁻¹ * t -
    randomPerceptronParisiValue ν (fun θ => ψ (τ θ)) α|) (by fun_prop)).symm

/-! ### Passage to the limit in the activation function -/

/-- **The convergence is stable under replacements with a small error.** If `f` can be replaced with
an arbitrarily small error by functions `g` for which the free energy per spin converges in `L¹` to
the variational value, then this holds for `f`. -/
theorem IsIntegrableActivation.tendsto_integral_abs_of_forall_exists_replacement
    (hf : IsIntegrableActivation ν f)
    (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α))
    (h : ∀ δ > 0, ∃ g φ : Θ → ℝ → ℝ, IsIntegrableActivation ν g ∧ IsActivationReplacement ν f g φ ∧
      ∫ z, uncurry φ z ∂(ν.prod (gaussianReal 0 1)) ≤ δ ∧
      (∀ᶠ N : ℕ in atTop, Integrable (fun x => isingPatternFreeEnergy typedEnergy[N, g] x)
        (Measure.pi fun _ : Fin (M N) => typedPatternLaw[ν, N])) ∧
      Tendsto (fun N : ℕ => ∫ x, |(N : ℝ)⁻¹ * isingPatternFreeEnergy typedEnergy[N, g] x -
        randomPerceptronParisiValue ν g α|
          ∂(Measure.pi fun _ : Fin (M N) => typedPatternLaw[ν, N])) atTop (𝓝 0)) :
    Tendsto (fun N : ℕ => ∫ x, |(N : ℝ)⁻¹ * isingPatternFreeEnergy typedEnergy[N, f] x -
      randomPerceptronParisiValue ν f α|
        ∂(Measure.pi fun _ : Fin (M N) => typedPatternLaw[ν, N])) atTop (𝓝 0) := by
  have hα := nonneg_of_tendsto_natCast_div hM
  refine tendsto_integral_abs_isingPatternFreeEnergy_sub_of_forall_exists
    (U := fun N => typedEnergy[N, f]) hM fun δ hδ => ?_
  obtain ⟨g, φ, hg, hφ, hφδ, hgi, hlim⟩ := h δ hδ
  refine ⟨fun N => typedEnergy[N, g], _, (hφ.abs_randomPerceptronParisiValue_sub_le hf hg hα).trans
    (mul_le_mul_of_nonneg_left hφδ hα), hlim, ?_⟩
  filter_upwards [eventually_ne_atTop 0, hgi] with N hN h2
  obtain ⟨h3, h4⟩ := hφ.integrable_and_integral_abs_isingPatternFreeEnergy_sub_le hf.measurable
    hg.measurable hN (M N)
  exact ⟨h2, h3, h4.trans (mul_le_mul_of_nonneg_left hφδ (Nat.cast_nonneg _))⟩

/-- **The convergence in `L¹` for bounded activation functions.** -/
theorem tendsto_integral_abs_isingPatternFreeEnergy_sub_of_bounded (hf : Measurable (uncurry f))
    (hB : ∀ θ x, |f θ x| ≤ B)
    (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α)) :
    Tendsto (fun N : ℕ => ∫ x, |(N : ℝ)⁻¹ * isingPatternFreeEnergy typedEnergy[N, f] x -
      randomPerceptronParisiValue ν f α|
        ∂(Measure.pi fun _ : Fin (M N) => typedPatternLaw[ν, N])) atTop (𝓝 0) := by
  have hfI := IsIntegrableActivation.of_abs_le (ν := ν) hf hB
  refine hfI.tendsto_integral_abs_of_forall_exists_replacement hM fun δ hδ => ?_
  obtain ⟨K, τ, ψ, hτ, hψ, hψc, hψB, hle⟩ :=
    exists_measurable_label_contDiff_integral_integral_norm_sub_le (ν := ν)
      (gaussianReal_absolutelyContinuous 0 (v := 1) one_ne_zero) hf.stronglyMeasurable hB
        (by positivity : 0 < δ / Real.exp (2 * B))
  have hgm : Measurable (uncurry fun θ => ψ (τ θ)) :=
    (measurable_from_prod_countable_right fun k => (hψ k).continuous.measurable :
      Measurable (uncurry ψ)).comp (hτ.prodMap measurable_id)
  have hgB (θ : Θ) (x : ℝ) : |ψ (τ θ) x| ≤ B := hψB _ x
  have hrep := isActivationReplacement_of_abs_le (ν := ν) hf hgm hB hgB
  refine ⟨_, _, .of_abs_le hgm hgB, hrep, ?_, (eventually_ne_atTop 0).mono fun N hN =>
    (memLp_two_and_variance_typed_isingPatternFreeEnergy_le hgm
      (integrable_exp_abs_uncurry_of_abs_le hgm hgB) hN (M N)).1.integrable one_le_two,
    tendsto_integral_abs_isingPatternFreeEnergy_sub_of_label hτ
      (fun k => (hψ k).of_le (by norm_cast)) hψc hM⟩
  rw [integral_prod _ hrep.integrable]
  simp only [uncurry_apply_pair, integral_const_mul]
  rwa [le_div_iff₀' (Real.exp_pos _)] at hle

/-! ### The formula under the integrability conditions -/

namespace IsIntegrableActivation

/-- The free energy is integrable under the integrability conditions. -/
theorem integrable_isingPatternFreeEnergy (hf : IsIntegrableActivation ν f) {N : ℕ} (hN : N ≠ 0)
    (m : ℕ) : Integrable (fun x => isingPatternFreeEnergy typedEnergy[N, f] x)
      (Measure.pi fun _ : Fin m => typedPatternLaw[ν, N]) :=
  SpinGlasses.integrable_isingPatternFreeEnergy fun _ σ =>
    ((MeasurePreserving.id ν).prod
      (measurePreserving_patternField hN σ)).integrable_comp_of_integrable hf.integrable

/-- **The Parisi formula for random activation functions.** Let every pattern have an independent
random type `θ` with the law `ν` and the activation function `f θ`, and let the integrability
conditions hold. If `M / N → α`, then the free energy per spin converges in `L¹` to the variational
value. -/
theorem tendsto_integral_abs_isingPatternFreeEnergy_sub (hf : IsIntegrableActivation ν f)
    (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α)) :
    Tendsto (fun N : ℕ => ∫ x, |(N : ℝ)⁻¹ * isingPatternFreeEnergy typedEnergy[N, f] x -
      randomPerceptronParisiValue ν f α|
        ∂(Measure.pi fun _ : Fin (M N) => typedPatternLaw[ν, N])) atTop (𝓝 0) := by
  refine hf.tendsto_integral_abs_of_forall_exists_replacement hM fun δ hδ => ?_
  obtain ⟨g, φ, hg, he, hφ, hφδ⟩ := hf.exists_replacement_integrable_exp hδ
  refine ⟨g, φ, hg, hφ, hφδ, (eventually_ne_atTop 0).mono fun N hN =>
    hg.integrable_isingPatternFreeEnergy hN (M N), ?_⟩
  refine hg.tendsto_integral_abs_of_forall_exists_replacement hM fun δ hδ => ?_
  obtain ⟨g', φ', C, hg', hC, hφ', hφδ'⟩ := exists_replacement_bounded hg he hδ
  have hgI := of_abs_le (ν := ν) hg' hC
  exact ⟨g', φ', hgI, hφ', hφδ', (eventually_ne_atTop 0).mono fun N hN =>
    hgI.integrable_isingPatternFreeEnergy hN (M N),
      tendsto_integral_abs_isingPatternFreeEnergy_sub_of_bounded hg' hC hM⟩

/-- **The fluctuations of the free energy around its mean** are of smaller order than `N`. -/
theorem tendsto_integral_abs_isingPatternFreeEnergy_sub_integral
    (hf : IsIntegrableActivation ν f)
    (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α)) :
    Tendsto (fun N : ℕ => (∫ x, |isingPatternFreeEnergy typedEnergy[N, f] x -
        ∫ x, isingPatternFreeEnergy typedEnergy[N, f] x
          ∂(Measure.pi fun _ : Fin (M N) => typedPatternLaw[ν, N])|
      ∂(Measure.pi fun _ : Fin (M N) => typedPatternLaw[ν, N])) / N) atTop (𝓝 0) := by
  have h1 := (hf.tendsto_integral_abs_isingPatternFreeEnergy_sub hM).const_mul 2
  rw [mul_zero] at h1
  refine squeeze_zero' (.of_forall fun N => by positivity) ?_ h1
  filter_upwards [eventually_ne_atTop 0] with N hN
  have hN' : (0 : ℝ) < N := by positivity
  rw [div_le_iff₀ hN']
  set F := isingPatternFreeEnergy typedEnergy[N, f]
  set p := randomPerceptronParisiValue ν f α
  refine (integral_norm_sub_integral_le_two_mul (hf.integrable_isingPatternFreeEnergy hN (M N))
    (N * p)).trans_eq ?_
  rw [mul_assoc, mul_comm _ (N : ℝ), ← integral_const_mul (N : ℝ)]
  refine congrArg (fun z : ℝ => 2 * z) (integral_congr_ae (ae_of_all _ fun x => ?_))
  have e : F x - N * p = N * ((N : ℝ)⁻¹ * F x - p) := by
    linear_combination -mul_inv_cancel_left₀ hN'.ne' (F x)
  exact (congrArg abs e).trans (by rw [abs_mul, Nat.abs_cast])

/-- The energies of the patterns are integrable for every configuration. -/
theorem integrable_sum_typedEnergy (hf : IsIntegrableActivation ν f) {N : ℕ} (hN : N ≠ 0) (m : ℕ)
    (σ : Fin N → ℤˣ) : Integrable (fun x => ∑ a, typedEnergy[N, f] σ (x a))
      (Measure.pi fun _ : Fin m => typedPatternLaw[ν, N]) :=
  integrable_finsetSum _ fun a _ => (measurePreserving_eval (fun _ : Fin m => typedPatternLaw[ν, N])
    a).integrable_comp_of_integrable (((MeasurePreserving.id ν).prod
      (measurePreserving_patternField hN σ)).integrable_comp_of_integrable hf.integrable)

/-- **The mean free energy per spin converges** to the variational value under the integrability
conditions. -/
theorem tendsto_integral_isingPatternFreeEnergy (hf : IsIntegrableActivation ν f)
    (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α)) :
    Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * ∫ x, isingPatternFreeEnergy typedEnergy[N, f] x
      ∂(Measure.pi fun _ : Fin (M N) => typedPatternLaw[ν, N])) atTop
        (𝓝 (randomPerceptronParisiValue ν f α)) := by
  simpa only [integral_const_mul] using tendsto_integral_of_tendsto_integral_norm_sub
    ((eventually_ne_atTop 0).mono fun N hN =>
      (hf.integrable_isingPatternFreeEnergy hN (M N)).const_mul _)
    (hf.tendsto_integral_abs_isingPatternFreeEnergy_sub hM)

/-- **The error of the variational value.** Let `f` and `g` satisfy the integrability conditions,
and let `φ ≥ 0` be integrable over the type and the field. If the free energies of one pattern
differ by at most the average of `φ`, for every law of the configurations, then the variational
values at `α` differ by at most `α 𝔼 φ`. This follows from the limit of the free energies. In
contrast to `IsActivationReplacement.abs_randomPerceptronParisiValue_sub_le` no error bound for the
path recursion is needed. -/
theorem abs_randomPerceptronParisiValue_sub_le {g φ : Θ → ℝ → ℝ}
    (hf : IsIntegrableActivation ν f) (hg : IsIntegrableActivation ν g) (hφ0 : ∀ θ y, 0 ≤ φ θ y)
    (hφ : Integrable (uncurry φ) (ν.prod (gaussianReal 0 1)))
    (h : ∀ {N : ℕ} (θ : Θ) (u : (Fin N → ℤˣ) → ℝ) (P : Measure (Fin N → ℤˣ))
      [IsProbabilityMeasure P],
      |Real.log (∫ σ, Real.exp (g θ (u σ)) ∂P) - Real.log (∫ σ, Real.exp (f θ (u σ)) ∂P)| ≤
        ∫ σ, φ θ (u σ) ∂P) (hα : 0 ≤ α) :
    |randomPerceptronParisiValue ν g α - randomPerceptronParisiValue ν f α| ≤
      α * ∫ z, uncurry φ z ∂(ν.prod (gaussianReal 0 1)) := by
  obtain ⟨M, hM⟩ : ∃ M : ℕ → ℕ, Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α) :=
    ⟨fun N => ⌊α * N⌋₊,
      (tendsto_nat_floor_mul_div_atTop hα).comp (tendsto_natCast_atTop_atTop (R := ℝ))⟩
  refine le_of_tendsto_of_tendsto ((hg.tendsto_integral_isingPatternFreeEnergy hM).sub
    (hf.tendsto_integral_isingPatternFreeEnergy hM)).abs (hM.mul_const _) ?_
  filter_upwards [eventually_ne_atTop 0] with N hN
  have hmp (σ : Fin N → ℤˣ) := (MeasurePreserving.id ν).prod (measurePreserving_patternField hN σ)
  have hle := (integrable_and_integral_abs_isingPatternFreeEnergy_sub_le (M := M N)
    (measurable_typedEnergy hf.measurable) (measurable_typedEnergy hg.measurable)
    (φ := typedEnergy[N, φ]) (fun _ _ => hφ0 _ _)
    (fun _ σ => (hmp σ).integrable_comp_of_integrable hφ)
    (fun _ σ => ((hmp σ).integral_comp_of_aestronglyMeasurable hφ.1).le)
    (fun x P _ => h x.1 (fun σ => patternField[N, σ, x.2]) P)).2
  rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity)]
  rw [← integral_sub (hg.integrable_isingPatternFreeEnergy hN _)
    (hf.integrable_isingPatternFreeEnergy hN _), div_mul_eq_mul_div,
    div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left (abs_integral_le_integral_abs.trans hle) (by positivity)

/-- **The free energy per spin converges in probability** to the variational value under the
integrability conditions. -/
theorem tendsto_measureReal_isingPatternFreeEnergy_sub (hf : IsIntegrableActivation ν f)
    (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α)) (hε : 0 < ε) :
    Tendsto (fun N : ℕ => (Measure.pi fun _ : Fin (M N) => typedPatternLaw[ν, N]).real
      {x | ε ≤ |(N : ℝ)⁻¹ * isingPatternFreeEnergy typedEnergy[N, f] x -
        randomPerceptronParisiValue ν f α|}) atTop (𝓝 0) :=
  tendsto_measureReal_le_abs_of_tendsto_integral_abs ((eventually_ne_atTop 0).mono fun N hN =>
    ((hf.integrable_isingPatternFreeEnergy hN (M N)).const_mul _).sub (integrable_const _))
    (hf.tendsto_integral_abs_isingPatternFreeEnergy_sub hM) hε

end IsIntegrableActivation

/-- **The free energy per spin converges in mean square** to the variational value, if
`exp |f θ (G)|` is integrable over the type and the field. -/
theorem tendsto_integral_sq_isingPatternFreeEnergy_sub (hf : IsIntegrableActivation ν f)
    (he : Integrable (fun z => Real.exp |uncurry f z|) (ν.prod (gaussianReal 0 1)))
    (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α)) :
    Tendsto (fun N : ℕ => ∫ x, ((N : ℝ)⁻¹ * isingPatternFreeEnergy typedEnergy[N, f] x -
      randomPerceptronParisiValue ν f α) ^ 2
        ∂(Measure.pi fun _ : Fin (M N) => typedPatternLaw[ν, N])) atTop (𝓝 0) :=
  tendsto_integral_sq_isingPatternFreeEnergy_sub_of_tendsto_integral
    (U := fun N => typedEnergy[N, f]) ((eventually_ne_atTop 0).mono fun N hN =>
      memLp_two_and_variance_typed_isingPatternFreeEnergy_le hf.measurable he hN (M N)) hM
    (hf.tendsto_integral_isingPatternFreeEnergy hM)

end SpinGlasses
