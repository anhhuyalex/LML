/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.Function.FiniteLabelApproximation
public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.MeanSquareConvergence
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.ContactPointUpperBound
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.RandomActivationLowerBound
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.RandomActivationReplacement
import TauCeti.Probability.Distributions.Chi.Gaussian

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

The conditions hold if `|f θ y| ≤ k θ + L θ |y|` with `k` integrable and `L` square integrable.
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
* `SpinGlasses.IsIntegrableActivation.of_abs_le_add_mul_abs`: the case of linear growth.

## References

* OpenAI, *The free energy of the Ising random perceptron*, 2026, Theorems 2.3 and 8.3 for one
  activation function.
* S. Fu, Y. Sohn, *Parisi formula for Ising and spherical perceptrons*, 2026, Theorem 1.1, for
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
    (fun σ => (hmp σ).integrable_comp_of_integrable he)
    (fun σ => ((hmp σ).integral_comp_of_aestronglyMeasurable he.1).le) m

/-- If the mean free energy per spin converges, then the free energy per spin converges in mean
square to the same limit, provided that `exp |f θ (G)|` is integrable. -/
theorem tendsto_integral_sq_isingPatternFreeEnergy_sub_of_tendsto_integral
    (hf : Measurable (uncurry f))
    (he : Integrable (fun z => Real.exp |uncurry f z|) (ν.prod (gaussianReal 0 1)))
    (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α)) {P : ℝ}
    (hP : Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * ∫ x, isingPatternFreeEnergy typedEnergy[N, f] x
      ∂(Measure.pi fun _ : Fin (M N) => typedPatternLaw[ν, N])) atTop (𝓝 P)) :
    Tendsto (fun N : ℕ => ∫ x, ((N : ℝ)⁻¹ * isingPatternFreeEnergy typedEnergy[N, f] x - P) ^ 2
      ∂(Measure.pi fun _ : Fin (M N) => typedPatternLaw[ν, N])) atTop (𝓝 0) := by
  have hV (N : ℕ) (hN : N ≠ 0) :=
    memLp_two_and_variance_typed_isingPatternFreeEnergy_le hf he hN (M N)
  have hlim := (hM.mul tendsto_inv_atTop_nhds_zero_nat).mul_const
    (∫ z, Real.exp |uncurry f z| ∂(ν.prod (gaussianReal 0 1)))
  rw [mul_zero, zero_mul] at hlim
  refine tendsto_integral_sq_sub_of_tendsto_variance
    ((eventually_ne_atTop 0).mono fun N hN => (hV N hN).1.const_mul (N : ℝ)⁻¹)
    (by simpa only [integral_const_mul] using hP)
    (squeeze_zero' (.of_forall fun N => variance_nonneg _ _)
      ((eventually_ne_atTop 0).mono fun N hN => ?_) hlim)
  rw [variance_const_mul]
  exact (mul_le_mul_of_nonneg_left (hV N hN).2 (sq_nonneg _)).trans_eq (by ring)

/-- The exponential of the absolute value of a bounded random activation function is integrable. -/
theorem integrable_exp_abs_uncurry_of_abs_le (hf : Measurable (uncurry f))
    (hB : ∀ θ x, |f θ x| ≤ B) :
    Integrable (fun z => Real.exp |uncurry f z|) (ν.prod (gaussianReal 0 1)) :=
  .of_bound (continuous_abs.measurable.comp hf).exp.aestronglyMeasurable (Real.exp B)
    (ae_of_all _ fun z => by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_exp.2 (hB z.1 z.2))

/-- For bounded activation functions, convergence in mean implies convergence in `L¹`. -/
theorem tendsto_integral_abs_isingPatternFreeEnergy_sub_of_abs_le (hf : Measurable (uncurry f))
    (hB : ∀ θ x, |f θ x| ≤ B) (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α)) {P : ℝ}
    (hP : Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * ∫ x, isingPatternFreeEnergy typedEnergy[N, f] x
      ∂(Measure.pi fun _ : Fin (M N) => typedPatternLaw[ν, N])) atTop (𝓝 P)) :
    Tendsto (fun N : ℕ => ∫ x, |(N : ℝ)⁻¹ * isingPatternFreeEnergy typedEnergy[N, f] x - P|
      ∂(Measure.pi fun _ : Fin (M N) => typedPatternLaw[ν, N])) atTop (𝓝 0) := by
  have he := integrable_exp_abs_uncurry_of_abs_le (ν := ν) hf hB
  exact tendsto_integral_abs_of_tendsto_integral_sq ((eventually_ne_atTop 0).mono fun N hN =>
    ((memLp_two_and_variance_typed_isingPatternFreeEnergy_le hf he hN (M N)).1.const_mul _).sub
      (memLp_const _))
    (tendsto_integral_sq_isingPatternFreeEnergy_sub_of_tendsto_integral hf he hM hP)

/-! ### Finitely many smooth functions -/

/-- **The limit for a finite family of smooth activations with compact support.** -/
theorem tendsto_integral_isingPatternFreeEnergy_of_contDiff [Finite Θ] [MeasurableSingletonClass Θ]
    (hf : ∀ θ, ContDiff ℝ 3 (f θ)) (hfc : ∀ θ, HasCompactSupport (f θ)) (hα : 0 ≤ α)
    (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α)) :
    Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * ∫ x, isingPatternFreeEnergy typedEnergy[N, f] x
      ∂(Measure.pi fun _ : Fin (M N) => typedPatternLaw[ν, N])) atTop
        (𝓝 (randomPerceptronParisiValue ν f α)) := by
  obtain ⟨B, hB⟩ := Finite.exists_forall_forall_le (g := fun θ x => |f θ x|) fun θ =>
    (hfc θ).exists_bound_of_continuous (hf θ).continuous
  have hB (θ : Θ) (x : ℝ) : |f θ x| ≤ B.toNNReal := (hB θ x).trans (Real.le_coe_toNNReal B)
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  filter_upwards [eventually_integral_isingPatternFreeEnergy_le (ν := ν)
    (measurable_from_prod_countable_right fun θ => (hf θ).continuous.measurable) hB hα hM
      (half_pos hε), eventually_le_integral_isingPatternFreeEnergy_of_contDiff (ν := ν) hf hfc hα hM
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
    (hα : 0 ≤ α) (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α)) :
    Tendsto (fun N : ℕ => ∫ x, |(N : ℝ)⁻¹ * isingPatternFreeEnergy typedEnergy[N, fun θ => ψ (τ θ)]
      x - randomPerceptronParisiValue ν (fun θ => ψ (τ θ)) α|
        ∂(Measure.pi fun _ : Fin (M N) => typedPatternLaw[ν, N])) atTop (𝓝 0) := by
  have := (Measure.isProbabilityMeasure_map_iff hτ.aemeasurable).2 ‹IsProbabilityMeasure ν›
  have hψm : Measurable (uncurry ψ) :=
    measurable_from_prod_countable_right fun t => (hψ t).continuous.measurable
  obtain ⟨B, hB⟩ := Finite.exists_forall_forall_le (g := fun t x => |ψ t x|) fun t =>
    (hψc t).exists_bound_of_continuous (hψ t).continuous
  have h := tendsto_integral_abs_isingPatternFreeEnergy_sub_of_abs_le (ν := ν.map τ) hψm hB hM
    (tendsto_integral_isingPatternFreeEnergy_of_contDiff hψ hψc hα hM)
  rw [randomPerceptronParisiValue_map hτ] at h
  refine h.congr fun N => ?_
  exact (integral_comp_isingPatternFreeEnergy_map hτ hψm N (M N) (F := fun t => |(N : ℝ)⁻¹ * t -
    randomPerceptronParisiValue ν (fun θ => ψ (τ θ)) α|) (by fun_prop)).symm

/-! ### Passage to the limit in the activation function -/

/-- **The convergence is stable under replacements with a small error.** If `f` can be replaced with
an arbitrarily small error by functions `g` for which the free energy per spin converges in `L¹` to
the variational value, then this holds for `f`. -/
theorem IsIntegrableActivation.tendsto_integral_abs_of_forall_exists_replacement
    (hf : IsIntegrableActivation ν f) (hα : 0 ≤ α)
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
  refine Metric.tendsto_nhds.2 fun η hη => ?_
  set δ := η / (2 * α + 2) with hδ
  have hδ0 : 0 < δ := by positivity
  have hδη : (α + 1) * δ + δ + α * δ = η := by rw [hδ]; field_simp; ring
  obtain ⟨g, φ, hg, hφ, hφδ, hgi, hlim⟩ := h δ hδ0
  have hP := (hφ.abs_randomPerceptronParisiValue_sub_le hf hg hα).trans
    (mul_le_mul_of_nonneg_left hφδ hα)
  filter_upwards [eventually_ne_atTop 0, hlim.eventually_lt_const hδ0,
    hM.eventually_le_const (lt_add_one α), hgi] with N hN h1 h2 h3
  obtain ⟨Ψ, hΨ, h4, h5⟩ := hφ.exists_integrable_abs_isingPatternFreeEnergy_sub_le hf.measurable
    hg.measurable hN (M N)
  have hN0 : 0 ≤ (N : ℝ)⁻¹ := by positivity
  have hD : Integrable (fun x => |(N : ℝ)⁻¹ * isingPatternFreeEnergy typedEnergy[N, g] x -
      randomPerceptronParisiValue ν g α|) (Measure.pi fun _ : Fin (M N) => typedPatternLaw[ν, N]) :=
    ((h3.const_mul (N : ℝ)⁻¹).sub
    (integrable_const (randomPerceptronParisiValue ν g α))).abs
  have h6 : (N : ℝ)⁻¹ * ∫ x, Ψ x ∂(Measure.pi fun _ : Fin (M N) => typedPatternLaw[ν, N]) ≤
      (α + 1) * δ :=
    calc _ ≤ (N : ℝ)⁻¹ * (M N * δ) := mul_le_mul_of_nonneg_left
          (h5.trans (mul_le_mul_of_nonneg_left hφδ (Nat.cast_nonneg _))) hN0
      _ = M N / N * δ := by ring
      _ ≤ (α + 1) * δ := mul_le_mul_of_nonneg_right h2 hδ0.le
  rw [Real.dist_0_eq_abs, abs_of_nonneg (integral_nonneg fun _ => abs_nonneg _)]
  refine (integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _)
    (((hΨ.const_mul (N : ℝ)⁻¹).add hD).add (integrable_const (α * δ)))
      (ae_of_all _ fun x => ?_)).trans_lt ?_
  · have h7 : |(N : ℝ)⁻¹ * isingPatternFreeEnergy typedEnergy[N, f] x -
        (N : ℝ)⁻¹ * isingPatternFreeEnergy typedEnergy[N, g] x| ≤ (N : ℝ)⁻¹ * Ψ x := by
      rw [← mul_sub, abs_mul, abs_of_nonneg hN0, abs_sub_comm]
      exact mul_le_mul_of_nonneg_left (h4 x) hN0
    have h8 := abs_sub_le ((N : ℝ)⁻¹ * isingPatternFreeEnergy typedEnergy[N, f] x)
      ((N : ℝ)⁻¹ * isingPatternFreeEnergy typedEnergy[N, g] x) (randomPerceptronParisiValue ν f α)
    have h9 := abs_sub_le ((N : ℝ)⁻¹ * isingPatternFreeEnergy typedEnergy[N, g] x)
      (randomPerceptronParisiValue ν g α) (randomPerceptronParisiValue ν f α)
    simp only [Pi.add_apply]
    linarith
  · rw [integral_add' ((hΨ.const_mul _).add hD) (integrable_const _),
      integral_add' (hΨ.const_mul _) hD, integral_const_mul, integral_const, probReal_univ,
      one_smul]
    linarith

/-- A bounded measurable function on the line is a limit in `L¹` of a standard Gaussian variable of
smooth functions with compact support and the same bound. -/
theorem exists_contDiff_abs_le_integral_abs_sub_lt {f : ℝ → ℝ} (hf : Measurable f)
    (hB : ∀ x, |f x| ≤ B) (hε : 0 < ε) :
    ∃ ψ : ℝ → ℝ, ContDiff ℝ 3 ψ ∧ HasCompactSupport ψ ∧ (∀ x, |ψ x| ≤ B) ∧
      ∫ y, |f y - ψ y| ∂gaussianReal 0 1 < ε := by
  have hfl : LocallyIntegrable f volume := (locallyIntegrable_const B).mono hf.aestronglyMeasurable
    (ae_of_all _ fun x => (hB x).trans (le_abs_self B))
  obtain ⟨g, hg, hgc, hgb, hlim⟩ := hfl.exists_seq_contDiff_tendsto_ae
  have hgB (n : ℕ) (x : ℝ) : |g n x| ≤ B := hgb n x B fun y _ => hB y
  have hlim' : ∀ᵐ y ∂gaussianReal 0 1, Tendsto (fun n => g n y) atTop (𝓝 (f y)) :=
    (gaussianReal_absolutelyContinuous 0 (v := 1) one_ne_zero).ae_le hlim
  have h : Tendsto (fun n => ∫ y, |f y - g n y| ∂gaussianReal 0 1) atTop (𝓝 0) := by
    have h := tendsto_integral_of_dominated_convergence (μ := gaussianReal 0 1)
      (F := fun n y => |f y - g n y|) (f := fun _ => (0 : ℝ)) (fun _ => B + B)
      (fun n => (continuous_abs.measurable.comp
        (hf.sub (hg n).continuous.measurable)).aestronglyMeasurable) (integrable_const _)
      (fun n => ae_of_all _ fun y => by
        rw [Real.norm_eq_abs, abs_abs]
        exact (abs_sub _ _).trans (add_le_add (hB y) (hgB n y)))
      (hlim'.mono fun y hy => by simpa using (hy.const_sub (f y)).abs)
    rwa [integral_zero] at h
  obtain ⟨n, hn⟩ := (h.eventually_lt_const hε).exists
  exact ⟨g n, (hg n).of_le (by norm_cast), hgc n, hgB n, hn⟩

/-- **The convergence in `L¹` for bounded activation functions.** -/
theorem tendsto_integral_abs_isingPatternFreeEnergy_sub_of_bounded (hf : Measurable (uncurry f))
    (hB : ∀ θ x, |f θ x| ≤ B) (hα : 0 ≤ α)
    (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α)) :
    Tendsto (fun N : ℕ => ∫ x, |(N : ℝ)⁻¹ * isingPatternFreeEnergy typedEnergy[N, f] x -
      randomPerceptronParisiValue ν f α|
        ∂(Measure.pi fun _ : Fin (M N) => typedPatternLaw[ν, N])) atTop (𝓝 0) := by
  have hfI := IsIntegrableActivation.of_abs_le (ν := ν) hf hB
  obtain ⟨θ₀⟩ := ν.nonempty_of_neZero
  let 𝒮 : Set (ℝ → ℝ) := {ψ | ContDiff ℝ 3 ψ ∧ HasCompactSupport ψ ∧ ∀ x, |ψ x| ≤ B}
  have h𝒮 : 𝒮.Nonempty := ⟨fun _ => 0, contDiff_const, HasCompactSupport.zero, fun x => by
    simpa using (abs_nonneg _).trans (hB θ₀ x)⟩
  have hi {ψ : ℝ → ℝ} (hψ : ψ ∈ 𝒮) : Integrable ψ (gaussianReal 0 1) :=
    .of_bound hψ.1.continuous.aestronglyMeasurable B (ae_of_all _ hψ.2.2)
  have : Fact ((1 : ENNReal) ≠ ⊤) := ⟨ENNReal.one_ne_top⟩
  obtain ⟨ψ, hψ, hdense⟩ :=
    exists_seq_forall_exists_integral_norm_sub_lt (μ := gaussianReal 0 1) h𝒮 fun _ => hi
  have happ (θ : Θ) (ε : ℝ) (hε : ε > 0) : ∃ n, ∫ x, ‖f θ x - ψ n x‖ ∂gaussianReal 0 1 < ε := by
    obtain ⟨g, hg1, hg2, hg3, hg⟩ := exists_contDiff_abs_le_integral_abs_sub_lt
      hf.of_uncurry_left (hB θ) (half_pos hε)
    obtain ⟨n, hn⟩ := hdense g ⟨hg1, hg2, hg3⟩ _ (half_pos hε)
    have h1 : Integrable (f θ) (gaussianReal 0 1) :=
      .of_bound hf.of_uncurry_left.aestronglyMeasurable B (ae_of_all _ (hB θ))
    have h2 := hi (show g ∈ 𝒮 from ⟨hg1, hg2, hg3⟩)
    refine ⟨n, (integral_mono (h1.sub (hi (hψ n))).norm ((h1.sub h2).norm.add
      (h2.sub (hi (hψ n))).norm) fun x => norm_sub_le_norm_sub_add_norm_sub _ _ _).trans_lt ?_⟩
    rw [integral_add' (h1.sub h2).norm (h2.sub (hi (hψ n))).norm]
    simp only [Pi.sub_apply, Real.norm_eq_abs] at hn ⊢
    linarith
  refine hfI.tendsto_integral_abs_of_forall_exists_replacement hα hM fun δ hδ => ?_
  obtain ⟨K, τ, hτ, hle⟩ := exists_measurable_label_integral_integral_norm_sub_le (ν := ν)
    hf.stronglyMeasurable hfI.integrable (fun n => (hψ n).1.continuous.stronglyMeasurable)
    (fun n => hi (hψ n)) happ (by positivity : 0 < δ / Real.exp (2 * B))
  have hgm : Measurable (uncurry fun θ => ψ (τ θ)) :=
    (measurable_from_prod_countable_right fun k : Fin (K + 1) =>
      (hψ k).1.continuous.measurable : Measurable (uncurry fun k : Fin (K + 1) => ψ k)).comp
        (hτ.prodMap measurable_id)
  have hgB (θ : Θ) (x : ℝ) : |ψ (τ θ) x| ≤ B := (hψ _).2.2 x
  have hrep := isActivationReplacement_of_abs_le (ν := ν) hf hgm hB hgB
  refine ⟨_, _, .of_abs_le hgm hgB, hrep, ?_, (eventually_ne_atTop 0).mono fun N hN =>
    (memLp_two_and_variance_typed_isingPatternFreeEnergy_le hgm
      (integrable_exp_abs_uncurry_of_abs_le hgm hgB) hN (M N)).1.integrable one_le_two,
    tendsto_integral_abs_isingPatternFreeEnergy_sub_of_label hτ (ψ := fun k : Fin (K + 1) => ψ k)
      (fun k => (hψ k).1) (fun k => (hψ k).2.1) hα hM⟩
  rw [integral_prod _ hrep.integrable]
  simp only [uncurry_apply_pair, integral_const_mul]
  rwa [le_div_iff₀' (Real.exp_pos _)] at hle

/-! ### The formula under the integrability conditions -/

namespace IsIntegrableActivation

/-- The free energy is integrable under the integrability conditions. -/
theorem integrable_isingPatternFreeEnergy (hf : IsIntegrableActivation ν f) {N : ℕ} (hN : N ≠ 0)
    (m : ℕ) : Integrable (fun x => isingPatternFreeEnergy typedEnergy[N, f] x)
      (Measure.pi fun _ : Fin m => typedPatternLaw[ν, N]) := by
  -- a replacement changes the free energy by an integrable function
  have key {f g φ : Θ → ℝ → ℝ} (hf : Measurable (uncurry f)) (hg : Measurable (uncurry g))
      (h : IsActivationReplacement ν f g φ)
      (hi : Integrable (fun x => isingPatternFreeEnergy typedEnergy[N, g] x)
        (Measure.pi fun _ : Fin m => typedPatternLaw[ν, N])) :
      Integrable (fun x => isingPatternFreeEnergy typedEnergy[N, f] x)
        (Measure.pi fun _ : Fin m => typedPatternLaw[ν, N]) := by
    obtain ⟨Ψ, hΨ, h1, -⟩ := h.exists_integrable_abs_isingPatternFreeEnergy_sub_le hf hg hN m
    refine (hi.abs.add hΨ).mono' (measurable_isingPatternFreeEnergy
      fun σ => measurable_typedEnergy hf σ).aestronglyMeasurable (ae_of_all _ fun x => ?_)
    have h2 := abs_sub_abs_le_abs_sub (isingPatternFreeEnergy typedEnergy[N, f] x)
      (isingPatternFreeEnergy typedEnergy[N, g] x)
    rw [abs_sub_comm] at h2
    rw [Real.norm_eq_abs, Pi.add_apply]
    linarith [h1 x]
  obtain ⟨g, φ, hg, he, hφ, -⟩ := hf.exists_replacement_integrable_exp one_pos
  obtain ⟨g', φ', C, hg', hC, hφ', -⟩ := exists_replacement_bounded hg he one_pos
  exact key hf.measurable hg.measurable hφ (key hg.measurable hg' hφ'
    ((memLp_two_and_variance_typed_isingPatternFreeEnergy_le hg'
      (integrable_exp_abs_uncurry_of_abs_le hg' hC) hN m).1.integrable one_le_two))

/-- **The Parisi formula for random activation functions.** Let every pattern have an independent
random type `θ` with the law `ν` and the activation function `f θ`, and let the integrability
conditions hold. If `M / N → α`, then the free energy per spin converges in `L¹` to the variational
value. -/
theorem tendsto_integral_abs_isingPatternFreeEnergy_sub (hf : IsIntegrableActivation ν f)
    (hα : 0 ≤ α) (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α)) :
    Tendsto (fun N : ℕ => ∫ x, |(N : ℝ)⁻¹ * isingPatternFreeEnergy typedEnergy[N, f] x -
      randomPerceptronParisiValue ν f α|
        ∂(Measure.pi fun _ : Fin (M N) => typedPatternLaw[ν, N])) atTop (𝓝 0) := by
  refine hf.tendsto_integral_abs_of_forall_exists_replacement hα hM fun δ hδ => ?_
  obtain ⟨g, φ, hg, he, hφ, hφδ⟩ := hf.exists_replacement_integrable_exp hδ
  refine ⟨g, φ, hg, hφ, hφδ, (eventually_ne_atTop 0).mono fun N hN =>
    hg.integrable_isingPatternFreeEnergy hN (M N), ?_⟩
  refine hg.tendsto_integral_abs_of_forall_exists_replacement hα hM fun δ hδ => ?_
  obtain ⟨g', φ', C, hg', hC, hφ', hφδ'⟩ := exists_replacement_bounded hg he hδ
  have hgI := of_abs_le (ν := ν) hg' hC
  exact ⟨g', φ', hgI, hφ', hφδ', (eventually_ne_atTop 0).mono fun N hN =>
    hgI.integrable_isingPatternFreeEnergy hN (M N),
      tendsto_integral_abs_isingPatternFreeEnergy_sub_of_bounded hg' hC hα hM⟩

/-- **The mean free energy per spin converges** to the variational value under the integrability
conditions. -/
theorem tendsto_integral_isingPatternFreeEnergy (hf : IsIntegrableActivation ν f) (hα : 0 ≤ α)
    (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α)) :
    Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * ∫ x, isingPatternFreeEnergy typedEnergy[N, f] x
      ∂(Measure.pi fun _ : Fin (M N) => typedPatternLaw[ν, N])) atTop
        (𝓝 (randomPerceptronParisiValue ν f α)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero' (.of_forall fun _ => dist_nonneg)
    ((eventually_ne_atTop 0).mono fun N hN => ?_)
    (hf.tendsto_integral_abs_isingPatternFreeEnergy_sub hα hM)
  have hF := hf.integrable_isingPatternFreeEnergy hN (M N)
  refine le_trans (le_of_eq ?_) abs_integral_le_integral_abs
  rw [integral_sub (hF.const_mul _) (integrable_const _), integral_const_mul, Real.dist_eq]
  simp

/-- **The free energy per spin converges in probability** to the variational value under the
integrability conditions. -/
theorem tendsto_measureReal_isingPatternFreeEnergy_sub (hf : IsIntegrableActivation ν f)
    (hα : 0 ≤ α) (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α)) (hε : 0 < ε) :
    Tendsto (fun N : ℕ => (Measure.pi fun _ : Fin (M N) => typedPatternLaw[ν, N]).real
      {x | ε ≤ |(N : ℝ)⁻¹ * isingPatternFreeEnergy typedEnergy[N, f] x -
        randomPerceptronParisiValue ν f α|}) atTop (𝓝 0) :=
  tendsto_measureReal_le_abs_of_tendsto_integral_abs ((eventually_ne_atTop 0).mono fun N hN =>
    ((hf.integrable_isingPatternFreeEnergy hN (M N)).const_mul _).sub (integrable_const _))
    (hf.tendsto_integral_abs_isingPatternFreeEnergy_sub hα hM) hε

/-- **The case of linear growth.** Let `|f θ y| ≤ k θ + L θ |y|`, where `k` is integrable and `L` is
square integrable. Then the integrability conditions hold. A constant `L` is the case of a common
Lipschitz constant and an integrable value at `0`. -/
theorem of_abs_le_add_mul_abs (hf : Measurable (uncurry f)) {k L : Θ → ℝ} (hk : Integrable k ν)
    (hL : MemLp L 2 ν) (hfL : ∀ θ y, |f θ y| ≤ k θ + L θ * |y|) : IsIntegrableActivation ν f := by
  have hexp (θ : Θ) : Integrable (fun y => Real.exp (k θ + L θ * |y|)) (gaussianReal 0 1) := by
    simpa only [Real.exp_add] using (integrable_exp_mul_abs_gaussianReal (L θ)).const_mul _
  have hfθ (θ : Θ) : Integrable (fun y => Real.exp (f θ y)) (gaussianReal 0 1) :=
    (hexp θ).mono' hf.of_uncurry_left.exp.aestronglyMeasurable (ae_of_all _ fun y => by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_exp.2 (le_of_abs_le (hfL θ y)))
  have hbound : Integrable (fun z : Θ × ℝ => k z.1 + L z.1 * |z.2|) (ν.prod (gaussianReal 0 1)) :=
    (hk.comp_fst _).add ((hL.integrable one_le_two).mul_prod integrable_abs_id_gaussianReal)
  have hi : Integrable (uncurry f) (ν.prod (gaussianReal 0 1)) :=
    hbound.mono' hf.aestronglyMeasurable (ae_of_all _ fun z => hfL z.1 z.2)
  refine ⟨hf, hi, ae_of_all _ hfθ, ?_⟩
  refine (hi.integral_prod_left.abs.add ((hk.add (hL.integrable_sq.div_const 2)).add
    (integrable_const (Real.log 2))).abs).mono' (hf.exp.stronglyMeasurable.integral_prod_right'
      (ν := gaussianReal 0 1)).measurable.log.aestronglyMeasurable ?_
  filter_upwards [hi.prod_right_ae] with θ hθ
  have h1 : ∫ y, f θ y ∂gaussianReal 0 1 ≤ Real.log (∫ y, Real.exp (f θ y) ∂gaussianReal 0 1) :=
    integral_le_log_integral_exp hθ (hfθ θ)
  have h2 : Real.log (∫ y, Real.exp (f θ y) ∂gaussianReal 0 1) ≤
      k θ + L θ ^ 2 / 2 + Real.log 2 := by
    refine (Real.log_le_log (integral_exp_pos (hfθ θ)) ((integral_mono (hfθ θ) (hexp θ) fun y =>
      Real.exp_le_exp.2 (le_of_abs_le (hfL θ y))).trans ?_)).trans_eq
        (Real.log_exp (k θ + L θ ^ 2 / 2 + Real.log 2))
    simp only [Real.exp_add, integral_const_mul, Real.exp_log two_pos,
      TauCeti.Probability.integral_exp_mul_abs_gaussianReal, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    rw [mul_comm (Real.exp _) 2]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (Real.exp_pos _).le (cdf_le_one _ _))
      two_pos.le
  exact (abs_le_max_abs_abs h1 h2).trans (max_le_add_of_nonneg (abs_nonneg _) (abs_nonneg _))

end IsIntegrableActivation

/-- **The free energy per spin converges in mean square** to the variational value, if
`exp |f θ (G)|` is integrable over the type and the field. -/
theorem tendsto_integral_sq_isingPatternFreeEnergy_sub (hf : IsIntegrableActivation ν f)
    (he : Integrable (fun z => Real.exp |uncurry f z|) (ν.prod (gaussianReal 0 1))) (hα : 0 ≤ α)
    (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α)) :
    Tendsto (fun N : ℕ => ∫ x, ((N : ℝ)⁻¹ * isingPatternFreeEnergy typedEnergy[N, f] x -
      randomPerceptronParisiValue ν f α) ^ 2
        ∂(Measure.pi fun _ : Fin (M N) => typedPatternLaw[ν, N])) atTop (𝓝 0) :=
  tendsto_integral_sq_isingPatternFreeEnergy_sub_of_tendsto_integral hf.measurable he hM
    (hf.tendsto_integral_isingPatternFreeEnergy hα hM)

end SpinGlasses
