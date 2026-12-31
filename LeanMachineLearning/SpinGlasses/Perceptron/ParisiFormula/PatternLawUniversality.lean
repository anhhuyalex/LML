/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.NormIntegralLe
import TauCeti.MeasureTheory.Integral.Bochner.Fatou
import LeanMachineLearning.ForMathlib.MeasureTheory.Function.FiniteLabelApproximation
import LeanMachineLearning.ForMathlib.Probability.Gibbs.SmoothEnergyUniversality
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.FreeEnergyLimit
import TauCeti.MeasureTheory.Measure.Portmanteau
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.RandomActivationFreeEnergy
public import TauCeti.Probability.Distributions.Rademacher.Basic
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.LogSumExpMax
import LeanMachineLearning.ForMathlib.Analysis.Calculus.SmoothApproximation
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.MeanSquareConvergence
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.MeasurePreservingSymmetry
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.DotProduct
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.Portmanteau
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.StandardVector.InnerPowMoments
import LeanMachineLearning.ForMathlib.Probability.Gibbs.IndependentEnergyTerms

/-!
# The free energy of the Ising perceptron for general patterns

The limit of the free energy of the Ising perceptron is the same for all laws of the patterns with
independent entries of mean `0`, variance `1` and bounded third moments. The entries need not have
the same law. The activation function is bounded and measurable, and it is continuous at almost
every point for the Gaussian law. The paper states this for uniform random signs. The last condition
is needed there, because the field of a pattern with signs takes countably many values.

For a smooth activation function this is the Lindeberg replacement method. The same theorem for one
pattern and one configuration is the central limit theorem for the field, uniformly in the
configuration. The general case follows, since the mean free energy of a bounded activation function
is continuous in `L¹` of the law of the field.

## Main results

* `SpinGlasses.integrable_and_integral_le_of_frequently_integral_comp_patternField_le`: a bound for
  the means of a function `f ≥ 0` of the field of one pattern holds also for the Gaussian law.
* `SpinGlasses.eventually_forall_abs_integral_log_sum_exp_add_sub_gaussian_lt`,
  `SpinGlasses.eventually_forall_abs_integral_log_sum_exp_patternField_sub_gaussian_lt`: the
  comparison with Gaussian patterns for random activation functions and for one function, uniformly
  in an additional energy, whenever `M N / N` is bounded.
* `SpinGlasses.tendsto_integral_isingPatternFreeEnergy_sub_gaussian`: the case without an
  additional energy.
* `SpinGlasses.tendsto_integral_perceptronFreeEnergy_sub_gaussian`: the case of one function.
* `SpinGlasses.tendsto_integral_perceptronFreeEnergy_of_moments`,
  `SpinGlasses.tendsto_integral_sq_perceptronFreeEnergy_sub_of_moments`,
  `SpinGlasses.tendsto_measureReal_perceptronFreeEnergy_sub_of_moments`: the limit of the mean, and
  the convergence in mean square and in probability.
* `SpinGlasses.tendsto_integral_perceptronFreeEnergy_rademacher`: patterns with random signs.

## References

* OpenAI, *The free energy of the Ising random perceptron*, 2026, Theorem 8.5.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics Function
open TauCeti.Probability
open scoped ContDiff

namespace SpinGlasses

open scoped IsingPerturbation

variable {μ : ∀ N : ℕ, ℕ → Fin N → Measure ℝ} [∀ N a i, IsProbabilityMeasure (μ N a i)] {f : ℝ → ℝ}
  {α K κ : ℝ} {M : ℕ → ℕ}
  {Θ : Type*} [MeasurableSpace Θ] {ν : Measure Θ}

/-- **The free energy of the perceptron does not depend on the law of the patterns,** for smooth
activation functions from a finite family, where the pattern `a` has the function `f (t a)`. For
entries with mean `0`, variance `1` and third absolute moments at most `κ`, the mean free energy
differs from the one for Gaussian entries by at most `C M / √N`, for every choice `t` of the
functions. -/
theorem exists_forall_abs_integral_log_sum_exp_field_sub_gaussian_le {T : Type*} [Finite T]
    {f : T → ℝ → ℝ} (h3 : ∀ N a i, Integrable (fun x => |x| ^ 3) (μ N a i))
    (hκ : ∀ N a i, ∫ x, |x| ^ 3 ∂μ N a i ≤ κ) (h1 : ∀ N a i, ∫ x, x ∂μ N a i = 0)
    (h2 : ∀ N a i, ∫ x, x ^ 2 ∂μ N a i = 1) (hf : ∀ t, ContDiff ℝ 3 (f t))
    (hfc : ∀ t, HasCompactSupport (f t)) :
    ∃ C, 0 ≤ C ∧ ∀ (S : Type) [Fintype S] [Nonempty S] (N M : ℕ) (h : S → ℝ)
      (σ : S → Fin N → ℤˣ) (t : Fin M → T),
      |(∫ x, Real.log (∑ s, Real.exp (h s + ∑ a, f (t a) patternField[N, σ s, x a]))
          ∂(Measure.pi fun a : Fin M => Measure.pi (μ N a))) -
        ∫ x, Real.log (∑ s, Real.exp (h s + ∑ a, f (t a) patternField[N, σ s, x a]))
          ∂patternLaw[M, N]| ≤ C * M * (√N)⁻¹ := by
  choose D' hD' using fun t => (hfc t).exists_forall_hasDerivAt_abs_le (hf t)
  obtain ⟨D₀, hD₀⟩ := Finite.exists_le D'
  set D := max D₀ 0
  have hle (t : T) : D' t ≤ D := (hD₀ t).trans (le_max_left _ _)
  have hG3 : Integrable (fun x : ℝ => |x| ^ 3) (gaussianReal 0 1) := by
    simpa using (memLp_id_gaussianReal (μ := 0) (v := 1) 3).integrable_norm_pow (by norm_num)
  have hG1 : ∫ x, x ∂gaussianReal 0 1 = 0 := integral_id_gaussianReal
  have hD0 : 0 ≤ D := le_max_right _ _
  have hκ0 : 0 ≤ κ := (integral_nonneg fun x => by positivity).trans (hκ 1 0 0)
  set L := (D + 6 * (D * D) + 6 * D ^ 3) / 6 * (κ + ∫ x, |x| ^ 3 ∂gaussianReal 0 1) with hL
  have hL0 : 0 ≤ L := mul_nonneg (by positivity)
    (add_nonneg hκ0 (integral_nonneg fun x => by positivity))
  refine ⟨L, hL0, fun S _ _ N M h σ t => ?_⟩
  refine (abs_integral_log_sum_exp_comp_linear_sub_le (μ := fun a : Fin M => μ N a)
    (ν := fun _ _ => gaussianReal 0 1) (fun a => h3 N a) (fun _ _ => hG3)
    (fun a i => (h1 N a i).trans hG1.symm)
    (fun a i => (h2 N a i).trans integral_sq_gaussianReal_zero_one.symm)
    (fun a y => (hD' (t a) y).1.1) (fun a y => (hD' (t a) y).1.2.1)
    (fun a y => (hD' (t a) y).1.2.2) (fun a y => (hD' (t a) y).2.1.trans (hle _))
    (fun a y => (hD' (t a) y).2.2.1.trans (hle _)) (fun a y => (hD' (t a) y).2.2.2.trans (hle _)) h
    (w := fun s i => (√(N : ℝ))⁻¹ * ((σ s i : ℤ) : ℝ)) (δ := (√(N : ℝ))⁻¹)
    fun s i => ?_).trans ?_
  · rw [abs_mul, abs_unit_intCast, mul_one, abs_of_nonneg (by positivity)]
  · refine (Finset.sum_le_sum fun (a : Fin M) _ => Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (add_le_add_left (hκ N a i) _) (by positivity)).trans_eq ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rcases N.eq_zero_or_pos with rfl | hN
    · simp
    have hN' : (√(N : ℝ)) ≠ 0 := (Real.sqrt_pos.2 (Nat.cast_pos.2 hN)).ne'
    have e : (N : ℝ) * (√(N : ℝ))⁻¹ ^ 3 = (√(N : ℝ))⁻¹ := by
      nth_rewrite 1 [← Real.mul_self_sqrt (Nat.cast_nonneg N)]
      field_simp
    linear_combination (M : ℝ) * L * e

/-- **The central limit theorem for the fields, uniformly in the configuration.** Let the entries of
a pattern be independent, where the entry `i` of the pattern `a` has the law `μ N a i` with mean
`0`, variance `1` and third absolute moment at most `κ`. For a bounded measurable function that is
continuous at almost every point for the Gaussian law, the mean of the function of the field is
close to the Gaussian mean, uniformly over all configurations. -/
theorem eventually_forall_abs_integral_comp_patternField_sub_le
    (h3 : ∀ N a i, Integrable (fun x => |x| ^ 3) (μ N a i))
    (hκ : ∀ N a i, ∫ x, |x| ^ 3 ∂μ N a i ≤ κ)
    (h1 : ∀ N a i, ∫ x, x ∂μ N a i = 0) (h2 : ∀ N a i, ∫ x, x ^ 2 ∂μ N a i = 1)
    (hf : Measurable f) (hK : ∀ x, |f x| ≤ K)
    (hc : ∀ᵐ x ∂gaussianReal 0 1, ContinuousAt f x) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ (a : ℕ) (σ : Fin N → ℤˣ),
      |∫ x, f patternField[N, σ, x] ∂(Measure.pi (μ N a)) -
        ∫ y, f y ∂gaussianReal 0 1| ≤ ε := by
  -- for every `N` a pattern and a configuration that decide the statement
  choose p hp using fun N : ℕ => (forall_imp_iff_exists_imp (α := ℕ × (Fin N → ℤˣ))
    (p := fun p =>
    |∫ x, f patternField[N, p.2, x] ∂(Measure.pi (μ N p.1)) - ∫ y, f y ∂gaussianReal 0 1| ≤ ε)).1 id
  let Λ : ℕ → ProbabilityMeasure ℝ := fun N =>
    ProbabilityMeasure.map ⟨Measure.pi (μ N (p N).1), inferInstance⟩ fun x =>
      patternField[N, (p N).2, x]
  have hΛ (N : ℕ) {g : ℝ → ℝ} (hg : Measurable g) : ∫ y, g y ∂(Λ N : Measure ℝ) =
      ∫ x, g patternField[N, (p N).2, x] ∂(Measure.pi (μ N (p N).1)) := by
    simp only [Λ]
    exact integral_map (by fun_prop) hg.aestronglyMeasurable
  have hlim : Tendsto Λ atTop (𝓝 ⟨gaussianReal 0 1, inferInstance⟩) := by
    refine ProbabilityMeasure.tendsto_of_forall_tendsto_integral_contDiff_hasCompactSupport
      fun g hg hgc => ?_
    obtain ⟨C, -, hC⟩ := exists_forall_abs_integral_log_sum_exp_field_sub_gaussian_le (T := Unit)
      (f := fun _ => g) (μ := fun N _ => μ N (p N).1) (fun N _ => h3 N _) (fun N _ => hκ N _)
      (fun N _ => h1 N _) (fun N _ => h2 N _) (fun _ => hg.of_le (by norm_cast)) fun _ => hgc
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero' (.of_forall fun _ => dist_nonneg)
      ((eventually_ne_atTop 0).mono fun N hN => ?_)
      (by simpa using ((tendsto_inv_atTop_zero.comp Real.tendsto_sqrt_atTop).comp
        (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul C)
    have h := hC Unit N 1 (fun _ => 0) (fun _ => (p N).2) fun _ => ()
    simp only [Fin.sum_univ_one, Nat.cast_one, mul_one] at h
    simp only [Finset.univ_unique, Finset.sum_singleton, zero_add, Real.log_exp] at h
    have e (ρ : Measure (Fin N → ℝ)) [IsProbabilityMeasure ρ] :
        ∫ x : Fin 1 → Fin N → ℝ, g patternField[N, (p N).2, x 0] ∂(Measure.pi fun _ : Fin 1 => ρ) =
        ∫ x, g patternField[N, (p N).2, x] ∂ρ :=
      integral_comp_eval (μ := fun _ : Fin 1 => ρ) (i := 0)
        (f := fun x => g patternField[N, (p N).2, x])
        (hg.continuous.comp (by fun_prop)).aestronglyMeasurable
    rw [e, e, integral_comp_patternField hN hg.continuous.aestronglyMeasurable] at h
    rw [Real.dist_eq, hΛ N hg.continuous.measurable]
    exact h
  have h := ProbabilityMeasure.tendsto_integral_of_ae_continuousAt hlim
    (fun _ => hf.aestronglyMeasurable) hc hK
  filter_upwards [Metric.tendsto_nhds.1 h ε hε] with N hN a σ
  rw [Real.dist_eq, hΛ N hf] at hN
  exact hp N hN.le (a, σ)

/-- **Means for the Gaussian law as limits of means for the field of one pattern.** Let `f ≥ 0` be
continuous at almost every point for the Gaussian law. If the mean of `f` for the field of one
pattern is at most `C` for infinitely many `N`, each with some configuration, then the Gaussian mean
is at most `C`. The entries have mean `0`, variance `1` and third absolute moments at most `κ`. -/
theorem integrable_and_integral_le_of_frequently_integral_comp_patternField_le
    (h3 : ∀ N a i, Integrable (fun x => |x| ^ 3) (μ N a i))
    (hκ : ∀ N a i, ∫ x, |x| ^ 3 ∂μ N a i ≤ κ)
    (h1 : ∀ N a i, ∫ x, x ∂μ N a i = 0) (h2 : ∀ N a i, ∫ x, x ^ 2 ∂μ N a i = 1)
    (hf : Measurable f) (hc : ∀ᵐ x ∂gaussianReal 0 1, ContinuousAt f x) (hf0 : ∀ x, 0 ≤ f x)
    {C : ℝ} (hC : ∃ᶠ N : ℕ in atTop, ∃ (a : ℕ) (σ : Fin N → ℤˣ),
      Integrable (fun x => f patternField[N, σ, x]) (Measure.pi (μ N a)) ∧
        ∫ x, f patternField[N, σ, x] ∂(Measure.pi (μ N a)) ≤ C) :
    Integrable f (gaussianReal 0 1) ∧ ∫ x, f x ∂gaussianReal 0 1 ≤ C := by
  have hb (n : ℕ) (x : ℝ) : |min (f x) n| ≤ n := by
    rw [abs_of_nonneg (le_min (hf0 x) n.cast_nonneg)]
    exact min_le_right _ _
  have hm (n : ℕ) : Measurable fun x => min (f x) n := hf.min measurable_const
  have hi (n : ℕ) : Integrable (fun x => min (f x) n) (gaussianReal 0 1) :=
    .of_bound (hm n).aestronglyMeasurable n (ae_of_all _ (hb n))
  have hle (n : ℕ) : ∫ x, min (f x) n ∂gaussianReal 0 1 ≤ C := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨N, ⟨a, σ, hσi, hσ⟩, hN⟩ := (hC.and_eventually
      (eventually_forall_abs_integral_comp_patternField_sub_le h3 hκ h1 h2 (hm n) (hb n)
        (hc.mono fun x hx => hx.min continuousAt_const) hε)).exists
    have h4 : ∫ x, min (f patternField[N, σ, x]) n ∂(Measure.pi (μ N a)) ≤ C :=
      (integral_mono_of_nonneg (ae_of_all _ fun x => le_min (hf0 _) n.cast_nonneg) hσi
        (ae_of_all _ fun x => min_le_left _ _)).trans hσ
    linarith [(abs_le.1 (hN a σ)).1]
  have hlim : ∀ᵐ x ∂gaussianReal 0 1, Tendsto (fun n : ℕ => min (f x) n) atTop (𝓝 (f x)) :=
    ae_of_all _ fun x => tendsto_const_nhds.congr' <| by
      filter_upwards [eventually_ge_atTop ⌈f x⌉₊] with n hn
      exact (min_eq_left (Nat.ceil_le.1 hn)).symm
  have hp : ∀ᶠ n : ℕ in atTop, 0 ≤ᵐ[gaussianReal 0 1] fun x => min (f x) n :=
    .of_forall fun n => ae_of_all _ fun x => le_min (hf0 x) n.cast_nonneg
  exact ⟨TauCeti.integrable_of_tendsto_of_integral_le (.of_forall hi) hp hlim
      (Frequently.of_forall hle),
    TauCeti.integral_le_of_tendsto_of_integral_le (.of_forall hi) hp hlim
      (Frequently.of_forall hle)⟩

/-- **The central limit theorem for the fields and a random bounded function.** In the situation of
`eventually_forall_abs_integral_comp_patternField_sub_le`, let the function `g θ` depend on a random
type `θ`, which is independent of the pattern. It is enough that `g θ` is continuous at almost every
point for almost every `θ`. -/
theorem eventually_forall_abs_integral_comp_typedField_sub_le [IsProbabilityMeasure ν]
    (h3 : ∀ N a i, Integrable (fun x => |x| ^ 3) (μ N a i))
    (hκ : ∀ N a i, ∫ x, |x| ^ 3 ∂μ N a i ≤ κ)
    (h1 : ∀ N a i, ∫ x, x ∂μ N a i = 0) (h2 : ∀ N a i, ∫ x, x ^ 2 ∂μ N a i = 1)
    {g : Θ → ℝ → ℝ} (hg : Measurable (uncurry g)) (hK : ∀ θ x, |g θ x| ≤ K)
    (hc : ∀ᵐ θ ∂ν, ∀ᵐ x ∂gaussianReal 0 1, ContinuousAt (g θ) x) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ (a : ℕ) (σ : Fin N → ℤˣ),
      |∫ z, typedEnergy[N, g] σ z ∂(ν.prod (Measure.pi (μ N a))) -
        ∫ z, uncurry g z ∂(ν.prod (gaussianReal 0 1))| ≤ ε := by
  choose p hp using fun N : ℕ => (forall_imp_iff_exists_imp (α := ℕ × (Fin N → ℤˣ))
    (p := fun p =>
    |∫ z, typedEnergy[N, g] p.2 z ∂(ν.prod (Measure.pi (μ N p.1))) -
      ∫ z, uncurry g z ∂(ν.prod (gaussianReal 0 1))| ≤ ε)).1 id
  have hbd (N : ℕ) (θ : Θ) :
      ‖∫ x, g θ patternField[N, (p N).2, x] ∂(Measure.pi (μ N (p N).1))‖ ≤ K := by
    exact norm_integral_le_of_ae_norm_le (μ := Measure.pi (μ N (p N).1))
      (f := fun x => g θ patternField[N, (p N).2, x]) (ae_of_all _ fun x => hK θ _)
  have hlim : Tendsto (fun N : ℕ => ∫ θ, ∫ x, g θ patternField[N, (p N).2, x]
      ∂(Measure.pi (μ N (p N).1)) ∂ν) atTop (𝓝 (∫ θ, ∫ y, g θ y ∂gaussianReal 0 1 ∂ν)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => K) (fun N =>
      (measurable_typedEnergy hg ((p N).2)).stronglyMeasurable.integral_prod_right'
        |>.aestronglyMeasurable) (integrable_const _) (fun N => ae_of_all _ (hbd N))
        (hc.mono fun θ hθ => ?_)
    refine Metric.tendsto_nhds.2 fun η hη => ?_
    filter_upwards [eventually_forall_abs_integral_comp_patternField_sub_le h3 hκ h1 h2
      hg.of_uncurry_left (hK θ) hθ (half_pos hη)] with N hN
    exact (hN (p N).1 (p N).2).trans_lt (half_lt_self hη)
  filter_upwards [Metric.tendsto_nhds.1 hlim ε hε] with N hN a σ
  refine hp N ?_ (a, σ)
  rw [integral_prod _ (.of_bound (measurable_typedEnergy hg ((p N).2)).aestronglyMeasurable K
      (ae_of_all _ fun z => hK _ _)), integral_prod _ (.of_bound hg.aestronglyMeasurable K
      (ae_of_all _ fun z => hK _ _))]
  exact hN.le

/-- **Patterns with random smooth activation functions from a finite family.** The mean free energy
for entries with mean `0`, variance `1` and third absolute moments at most `κ` differs from the one
for Gaussian entries by at most `C M / √N`, for every additional energy `h`. -/
private theorem exists_forall_abs_integral_typed_sub_gaussian_le [IsProbabilityMeasure ν]
    {T : Type*} [Finite T] [MeasurableSpace T] [MeasurableSingletonClass T] {τ : Θ → T}
    (hτ : Measurable τ) {ψ : T → ℝ → ℝ} (h3 : ∀ N a i, Integrable (fun x => |x| ^ 3) (μ N a i))
    (hκ : ∀ N a i, ∫ x, |x| ^ 3 ∂μ N a i ≤ κ)
    (h1 : ∀ N a i, ∫ x, x ∂μ N a i = 0) (h2 : ∀ N a i, ∫ x, x ^ 2 ∂μ N a i = 1)
    (hψ : ∀ t, ContDiff ℝ 3 (ψ t)) (hψc : ∀ t, HasCompactSupport (ψ t)) (hψK : ∀ t x, |ψ t x| ≤ K) :
    ∃ C, 0 ≤ C ∧ ∀ (N m : ℕ) (h : (Fin N → ℤˣ) → ℝ),
      |(∫ x, Real.log (∑ σ, Real.exp (h σ + ∑ a, typedEnergy[N, fun θ => ψ (τ θ)] σ (x a)))
          ∂(Measure.pi fun a : Fin m => ν.prod (Measure.pi (μ N a)))) -
        ∫ x, Real.log (∑ σ, Real.exp (h σ + ∑ a, typedEnergy[N, fun θ => ψ (τ θ)] σ (x a)))
          ∂(Measure.pi fun _ : Fin m => typedPatternLaw[ν, N])| ≤ C * m * (√N)⁻¹ := by
  have hm : Measurable (uncurry fun θ => ψ (τ θ)) :=
    (measurable_from_prod_countable_right fun t => (hψ t).continuous.measurable :
      Measurable (uncurry ψ)).comp (hτ.prodMap measurable_id)
  obtain ⟨C, hC0, hC⟩ := exists_forall_abs_integral_log_sum_exp_field_sub_gaussian_le h3 hκ h1 h2 hψ
    hψc
  refine ⟨C, hC0, fun N m h => ?_⟩
  -- the mean over the patterns for fixed types
  have key (ρ : Fin m → Measure (Fin N → ℝ)) [∀ a, IsProbabilityMeasure (ρ a)] :
      Integrable (fun θ : Fin m → Θ => ∫ x, Real.log (∑ σ, Real.exp (h σ +
        ∑ a, typedEnergy[N, fun θ => ψ (τ θ)] σ (θ a, x a))) ∂(Measure.pi ρ))
          (Measure.pi fun _ : Fin m => ν) ∧
      ∫ x, Real.log (∑ σ, Real.exp (h σ + ∑ a, typedEnergy[N, fun θ => ψ (τ θ)] σ (x a)))
          ∂(Measure.pi fun a => ν.prod (ρ a)) =
        ∫ θ, ∫ x, Real.log (∑ σ, Real.exp (h σ +
            ∑ a, typedEnergy[N, fun θ => ψ (τ θ)] σ (θ a, x a)))
          ∂(Measure.pi ρ) ∂(Measure.pi fun _ : Fin m => ν) := by
    have hi : Integrable (fun p : (Fin m → Θ) × (Fin m → Fin N → ℝ) =>
        Real.log (∑ σ, Real.exp (h σ +
          ∑ a, typedEnergy[N, fun θ => ψ (τ θ)] σ (p.1 a, p.2 a))))
        ((Measure.pi fun _ : Fin m => ν).prod (Measure.pi ρ)) :=
      integrable_log_sum_exp fun σ => (integrable_const _).add (integrable_finsetSum _ fun a _ =>
        .of_bound ((measurable_typedEnergy hm σ).comp (by fun_prop :
          Measurable fun p : (Fin m → Θ) × (Fin m → Fin N → ℝ) =>
            (p.1 a, p.2 a))).aestronglyMeasurable K (ae_of_all _ fun p => hψK _ _))
    refine ⟨hi.integral_prod_left, ?_⟩
    rw [← integral_prod _ hi]
    exact (measurePreserving_arrowProdEquivProdArrow Θ (Fin N → ℝ) (Fin m) (fun _ => ν)
      ρ).integral_comp' (g := fun p => Real.log (∑ σ, Real.exp (h σ +
        ∑ a, typedEnergy[N, fun θ => ψ (τ θ)] σ (p.1 a, p.2 a))))
  have k1 := key fun a => Measure.pi (μ N a)
  have k2 := key fun _ => Measure.pi fun _ : Fin N => gaussianReal 0 1
  rw [k1.2, k2.2, ← integral_sub k1.1 k2.1, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le_const (C := C * m * (√N)⁻¹)
    (ae_of_all _ fun θ => ?_)).trans_eq (by simp)
  exact hC (Fin N → ℤˣ) N m h id fun a => τ (θ a)

/-- The comparison of the two laws for one approximation level `δ`: for large `N` and every number
`m` of patterns, the mean free energies differ by at most `m (3 exp (2 K) δ + C / √N)`, for every
additional energy `h`. -/
private theorem exists_eventually_forall_abs_integral_typed_sub_gaussian_le
    [IsProbabilityMeasure ν] {f : Θ → ℝ → ℝ} (h3 : ∀ N a i, Integrable (fun x => |x| ^ 3) (μ N a i))
    (hκ : ∀ N a i, ∫ x, |x| ^ 3 ∂μ N a i ≤ κ)
    (h1 : ∀ N a i, ∫ x, x ∂μ N a i = 0) (h2 : ∀ N a i, ∫ x, x ^ 2 ∂μ N a i = 1)
    (hf : Measurable (uncurry f))
    (hK : ∀ θ x, |f θ x| ≤ K) (hc : ∀ᵐ θ ∂ν, ∀ᵐ x ∂gaussianReal 0 1, ContinuousAt (f θ) x) {δ : ℝ}
    (hδ0 : 0 < δ) :
    ∃ C, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop, ∀ (m : ℕ) (h : (Fin N → ℤˣ) → ℝ),
      |(∫ x, Real.log (∑ σ, Real.exp (h σ + ∑ a, typedEnergy[N, f] σ (x a)))
          ∂(Measure.pi fun a : Fin m => ν.prod (Measure.pi (μ N a)))) -
        ∫ x, Real.log (∑ σ, Real.exp (h σ + ∑ a, typedEnergy[N, f] σ (x a)))
          ∂(Measure.pi fun _ : Fin m => typedPatternLaw[ν, N])| ≤
        m * (3 * Real.exp (2 * K) * δ + C * (√(N : ℝ))⁻¹) := by
  -- finitely many smooth functions that are close to `f` for the Gaussian law
  obtain ⟨n, τ, ψ, hτ, hψ, hψc, hψK, hn⟩ :=
    exists_measurable_label_contDiff_integral_integral_norm_sub_le (ν := ν)
      (gaussianReal_absolutelyContinuous 0 (v := 1) one_ne_zero) hf.stronglyMeasurable hK hδ0
  simp only [Real.norm_eq_abs] at hψK hn
  have hgm : Measurable (uncurry fun θ => ψ (τ θ)) :=
    (measurable_from_prod_countable_right fun t => (hψ t).continuous.measurable :
      Measurable (uncurry ψ)).comp (hτ.prodMap measurable_id)
  have hFm : Measurable (uncurry fun θ x => |f θ x - ψ (τ θ) x|) :=
    continuous_abs.measurable.comp (hf.sub hgm)
  have hFK (θ : Θ) (x : ℝ) : |(|f θ x - ψ (τ θ) x|)| ≤ K + K := by
    rw [abs_abs]
    exact (abs_sub _ _).trans (add_le_add (hK θ x) (hψK _ x))
  have hFi : ∫ z, uncurry (fun θ x => |f θ x - ψ (τ θ) x|) z ∂(ν.prod (gaussianReal 0 1)) ≤ δ :=
    (integral_prod _ (.of_bound hFm.aestronglyMeasurable (K + K)
      (ae_of_all _ fun z => hFK z.1 z.2))).trans_le hn
  obtain ⟨C, hC0, hC⟩ := exists_forall_abs_integral_typed_sub_gaussian_le (ν := ν) hτ h3 hκ h1 h2
    (fun t => (hψ t).of_le (by norm_cast)) hψc hψK
  refine ⟨C, hC0, ?_⟩
  filter_upwards [eventually_ne_atTop 0, eventually_forall_abs_integral_comp_typedField_sub_le
    (ν := ν) h3 hκ h1 h2 hFm hFK (hc.mono fun θ hθ => hθ.mono fun x hx =>
      (hx.sub (hψ _).continuous.continuousAt).abs) hδ0] with N hN hcN m h
  have hrep (ρ : Fin m → Measure (Fin N → ℝ)) [∀ a, IsProbabilityMeasure (ρ a)] {η : ℝ}
      (hη : ∀ a (σ : Fin N → ℤˣ),
        ∫ z, typedEnergy[N, fun θ x => |f θ x - ψ (τ θ) x|] σ z ∂(ν.prod (ρ a)) ≤ η) :=
    abs_integral_log_sum_exp_sub_le_of_integral_abs_sub_le (μ := fun a => ν.prod (ρ a))
      (g := fun _ => typedEnergy[N, f]) (g' := fun _ => typedEnergy[N, fun θ => ψ (τ θ)])
      (fun _ => measurable_typedEnergy hf) (fun _ => measurable_typedEnergy hgm)
      (fun _ _ _ => hK _ _) (fun _ _ _ => hψK _ _) hη h
  have e1 := hrep (fun a => Measure.pi (μ N a)) (η := 2 * δ) fun a σ => by
    linarith [(abs_le.1 (hcN a σ)).2]
  have e2 := hrep (fun _ => Measure.pi fun _ : Fin N => gaussianReal 0 1) (η := δ) fun _ σ =>
    (((MeasurePreserving.id ν).prod
      (measurePreserving_patternField hN σ)).integral_comp_of_aestronglyMeasurable
        hFm.aestronglyMeasurable).trans_le hFi
  have e3 := hC N m h
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at e1 e2
  rw [abs_le] at *
  constructor <;> linarith [e1.1, e1.2, e2.1, e2.2, e3.1, e3.2]

/-- **Universality of the free energy for random activation functions,** uniformly in an additional
energy. Let the entries of the patterns be independent, where the entry `i` of the pattern `a` has
the law `μ N a i` with mean `0`, variance `1` and third absolute moment at most `κ`. Let every
pattern have an independent type `θ` with the law `ν` and the activation function `f θ`, where `f`
is bounded and jointly measurable, and `f θ` is continuous at almost every point for the Gaussian
law for almost every `θ`. If `M N / N` is bounded, then for every `ε > 0` and all large `N` the mean
free energy per spin differs from the one for Gaussian patterns by less than `ε`, for every
additional energy `h`. This energy can be an external field, or the energy of other patterns. -/
theorem eventually_forall_abs_integral_log_sum_exp_add_sub_gaussian_lt [IsProbabilityMeasure ν]
    {f : Θ → ℝ → ℝ} (h3 : ∀ N a i, Integrable (fun x => |x| ^ 3) (μ N a i))
    (hκ : ∀ N a i, ∫ x, |x| ^ 3 ∂μ N a i ≤ κ) (h1 : ∀ N a i, ∫ x, x ∂μ N a i = 0)
    (h2 : ∀ N a i, ∫ x, x ^ 2 ∂μ N a i = 1) (hf : Measurable (uncurry f)) (hK : ∀ θ x, |f θ x| ≤ K)
    (hc : ∀ᵐ θ ∂ν, ∀ᵐ x ∂gaussianReal 0 1, ContinuousAt (f θ) x) {r : ℝ}
    (hr : ∀ᶠ N : ℕ in atTop, (M N : ℝ) / N ≤ r) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ h : (Fin N → ℤˣ) → ℝ,
      |(N : ℝ)⁻¹ * (∫ x, Real.log (∑ σ, Real.exp (h σ + ∑ a, typedEnergy[N, f] σ (x a)))
          ∂(Measure.pi fun a : Fin (M N) => ν.prod (Measure.pi (μ N a)))) -
        (N : ℝ)⁻¹ * ∫ x, Real.log (∑ σ, Real.exp (h σ + ∑ a, typedEnergy[N, f] σ (x a)))
          ∂(Measure.pi fun _ : Fin (M N) => typedPatternLaw[ν, N])| < ε := by
  have hr0 : 0 ≤ r := by
    obtain ⟨N, hN⟩ := hr.exists
    exact le_trans (by positivity) hN
  set δ : ℝ := ε / (4 * (Real.exp (2 * K) * (r + 1))) with hδ
  have hδ0 : 0 < δ := by positivity
  obtain ⟨C, hC0, hC⟩ :=
    exists_eventually_forall_abs_integral_typed_sub_gaussian_le (ν := ν) h3 hκ h1 h2 hf hK hc hδ0
  have hsmall : Tendsto (fun N : ℕ => r * C * (√(N : ℝ))⁻¹) atTop (𝓝 0) := by
    simpa using ((tendsto_inv_atTop_zero.comp Real.tendsto_sqrt_atTop).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul (r * C)
  filter_upwards [hr, eventually_ne_atTop 0, hsmall.eventually (gt_mem_nhds (by positivity :
    0 < ε / 4)), hC] with N hrN hN hsN hCN h
  have hN0 : (0 : ℝ) < N := by positivity
  rw [← mul_sub, abs_mul, abs_of_pos (inv_pos.2 hN0)]
  set I₁ := ∫ x, Real.log (∑ σ, Real.exp (h σ + ∑ a, typedEnergy[N, f] σ (x a)))
    ∂(Measure.pi fun a : Fin (M N) => ν.prod (Measure.pi (μ N a)))
  set I₂ := ∫ x, Real.log (∑ σ, Real.exp (h σ + ∑ a, typedEnergy[N, f] σ (x a)))
    ∂(Measure.pi fun _ : Fin (M N) => typedPatternLaw[ν, N])
  have e4 : |I₁ - I₂| ≤ M N * (3 * Real.exp (2 * K) * δ + C * (√(N : ℝ))⁻¹) := hCN (M N) h
  have e5 : 3 * Real.exp (2 * K) * δ * (r + 1) = 3 * ε / 4 := by
    rw [hδ]; field_simp
  calc (N : ℝ)⁻¹ * |I₁ - I₂|
      ≤ (N : ℝ)⁻¹ * (M N * (3 * Real.exp (2 * K) * δ + C * (√(N : ℝ))⁻¹)) := by gcongr
    _ = M N / N * (3 * Real.exp (2 * K) * δ + C * (√(N : ℝ))⁻¹) := by ring
    _ ≤ r * (3 * Real.exp (2 * K) * δ + C * (√(N : ℝ))⁻¹) := by gcongr
    _ < ε := by
      have : 0 < 3 * Real.exp (2 * K) * δ := by positivity
      linarith

/-- **Universality for one activation function,** uniformly in an additional energy: the case of
`eventually_forall_abs_integral_log_sum_exp_add_sub_gaussian_lt` without types. -/
theorem eventually_forall_abs_integral_log_sum_exp_patternField_sub_gaussian_lt
    (h3 : ∀ N a i, Integrable (fun x => |x| ^ 3) (μ N a i))
    (hκ : ∀ N a i, ∫ x, |x| ^ 3 ∂μ N a i ≤ κ) (h1 : ∀ N a i, ∫ x, x ∂μ N a i = 0)
    (h2 : ∀ N a i, ∫ x, x ^ 2 ∂μ N a i = 1) (hf : Measurable f) (hK : ∀ x, |f x| ≤ K)
    (hc : ∀ᵐ x ∂gaussianReal 0 1, ContinuousAt f x) {r : ℝ}
    (hr : ∀ᶠ N : ℕ in atTop, (M N : ℝ) / N ≤ r) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ h : (Fin N → ℤˣ) → ℝ,
      |(N : ℝ)⁻¹ * (∫ x, Real.log (∑ σ, Real.exp (h σ + ∑ a, f patternField[N, σ, x a]))
          ∂(Measure.pi fun a : Fin (M N) => Measure.pi (μ N a))) -
        (N : ℝ)⁻¹ * ∫ x, Real.log (∑ σ, Real.exp (h σ + ∑ a, f patternField[N, σ, x a]))
          ∂patternLaw[M N, N]| < ε := by
  filter_upwards [eventually_forall_abs_integral_log_sum_exp_add_sub_gaussian_lt
    (ν := Measure.dirac ()) (f := fun _ => f) h3 hκ h1 h2 (hf.comp measurable_snd) (fun _ => hK)
    (ae_of_all _ fun _ => hc) hr hε] with N hN h
  have e (ρ : Fin (M N) → Measure (Fin N → ℝ)) [∀ a, IsProbabilityMeasure (ρ a)] :
      ∫ x, Real.log (∑ σ, Real.exp (h σ + ∑ a, typedEnergy[N, fun _ : Unit => f] σ (x a)))
          ∂(Measure.pi fun a => (Measure.dirac ()).prod (ρ a)) =
        ∫ x, Real.log (∑ σ, Real.exp (h σ + ∑ a, f patternField[N, σ, x a])) ∂(Measure.pi ρ) :=
    (measurePreserving_snd_pi_prod ρ).integral_comp_of_aestronglyMeasurable
      (g := fun x => Real.log (∑ σ, Real.exp (h σ + ∑ a, f patternField[N, σ, x a])))
      (Measurable.aestronglyMeasurable (by fun_prop))
  simpa only [e] using hN h

/-- **Universality of the free energy for random activation functions,** without an additional
energy. -/
theorem tendsto_integral_isingPatternFreeEnergy_sub_gaussian [IsProbabilityMeasure ν]
    {f : Θ → ℝ → ℝ} (h3 : ∀ N a i, Integrable (fun x => |x| ^ 3) (μ N a i))
    (hκ : ∀ N a i, ∫ x, |x| ^ 3 ∂μ N a i ≤ κ) (h1 : ∀ N a i, ∫ x, x ∂μ N a i = 0)
    (h2 : ∀ N a i, ∫ x, x ^ 2 ∂μ N a i = 1) (hf : Measurable (uncurry f)) (hK : ∀ θ x, |f θ x| ≤ K)
    (hc : ∀ᵐ θ ∂ν, ∀ᵐ x ∂gaussianReal 0 1, ContinuousAt (f θ) x) {r : ℝ}
    (hr : ∀ᶠ N : ℕ in atTop, (M N : ℝ) / N ≤ r) :
    Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * (∫ x, isingPatternFreeEnergy typedEnergy[N, f] x
        ∂(Measure.pi fun a : Fin (M N) => ν.prod (Measure.pi (μ N a)))) -
      (N : ℝ)⁻¹ * ∫ x, isingPatternFreeEnergy typedEnergy[N, f] x
        ∂(Measure.pi fun _ : Fin (M N) => typedPatternLaw[ν, N])) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  filter_upwards [eventually_forall_abs_integral_log_sum_exp_add_sub_gaussian_lt h3 hκ h1 h2 hf hK
    hc hr hε] with N hN
  simpa only [isingPatternFreeEnergy_eq_log_sum_exp, Real.dist_eq, sub_zero] using
    hN fun _ => -Real.log (2 ^ N)

/-- **Universality of the free energy of the Ising perceptron** (OpenAI, Theorem 8.5, for general
laws). Let the entries of the patterns be independent, where the entry `i` of the pattern `a` has
the law `μ N a i` with mean `0`, variance `1` and third absolute moment at most `κ`. Let `f` be
bounded, measurable and continuous at almost every point for the Gaussian law, and let `M N / N` be
bounded. Then the mean free energy per spin differs from the one for Gaussian patterns by `o(1)`. -/
theorem tendsto_integral_perceptronFreeEnergy_sub_gaussian
    (h3 : ∀ N a i, Integrable (fun x => |x| ^ 3) (μ N a i))
    (hκ : ∀ N a i, ∫ x, |x| ^ 3 ∂μ N a i ≤ κ)
    (h1 : ∀ N a i, ∫ x, x ∂μ N a i = 0) (h2 : ∀ N a i, ∫ x, x ^ 2 ∂μ N a i = 1)
    (hf : Measurable f) (hK : ∀ x, |f x| ≤ K)
    (hc : ∀ᵐ x ∂gaussianReal 0 1, ContinuousAt f x) {r : ℝ}
    (hr : ∀ᶠ N : ℕ in atTop, (M N : ℝ) / N ≤ r) :
    Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * (∫ x, perceptronFreeEnergy f x
        ∂(Measure.pi fun a : Fin (M N) => Measure.pi (μ N a))) -
      (N : ℝ)⁻¹ * ∫ x, perceptronFreeEnergy f x ∂patternLaw[M N, N]) atTop (𝓝 0) := by
  simpa only [integral_isingPatternFreeEnergy_const_eq hf] using
    tendsto_integral_isingPatternFreeEnergy_sub_gaussian (ν := Measure.dirac ())
      (f := fun _ => f) h3 hκ h1 h2 (hf.comp measurable_snd) (fun _ => hK)
      (ae_of_all _ fun _ => hc) hr

/-- **The Parisi formula for the Ising perceptron with general patterns** (OpenAI, Theorem 8.5, for
general laws). The entries of the patterns are independent, the entry `i` of the pattern `a` has the
law `μ N a i` with
mean `0`, variance `1` and third absolute moment at most `κ`, and `f` is bounded, measurable and
continuous at almost every point for the Gaussian law. The limit is the one for Gaussian patterns.
-/
theorem tendsto_integral_perceptronFreeEnergy_of_moments
    (h3 : ∀ N a i, Integrable (fun x => |x| ^ 3) (μ N a i))
    (hκ : ∀ N a i, ∫ x, |x| ^ 3 ∂μ N a i ≤ κ)
    (h1 : ∀ N a i, ∫ x, x ∂μ N a i = 0) (h2 : ∀ N a i, ∫ x, x ^ 2 ∂μ N a i = 1)
    (hf : Measurable f) (hK : ∀ x, |f x| ≤ K) (hc : ∀ᵐ x ∂gaussianReal 0 1, ContinuousAt f x)
    (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α)) :
    Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * ∫ x, perceptronFreeEnergy f x
        ∂(Measure.pi fun a : Fin (M N) => Measure.pi (μ N a))) atTop
      (𝓝 (perceptronParisiValue f α)) := by
  simpa using (tendsto_integral_perceptronFreeEnergy_sub_gaussian h3 hκ h1 h2 hf hK hc
    (hM.eventually_le_const (lt_add_one α))).add
      (tendsto_integral_perceptronFreeEnergy hf
        (isBigO_one_add_abs_of_forall_abs_le hK) hM)

/-- The free energy of a bounded activation function is square integrable, for independent patterns
of any laws. -/
theorem memLp_two_perceptronFreeEnergy_of_abs_le {N m : ℕ}
    (ν : Fin m → Measure (Fin N → ℝ)) [∀ a, IsProbabilityMeasure (ν a)] (hf : Measurable f)
    (hK : ∀ x, |f x| ≤ K) :
    MemLp (fun x => perceptronFreeEnergy f x) 2 (Measure.pi ν) :=
  (memLp_two_and_variance_isingPatternFreeEnergy_le_of_abs_le ν
    (U := fun σ x => f patternField[N, σ, x]) (fun _ => hf.comp (by fun_prop))
    fun _ _ => hK _).1

/-- The free energy per spin converges in mean square for general patterns. -/
theorem tendsto_integral_sq_perceptronFreeEnergy_sub_of_moments
    (h3 : ∀ N a i, Integrable (fun x => |x| ^ 3) (μ N a i))
    (hκ : ∀ N a i, ∫ x, |x| ^ 3 ∂μ N a i ≤ κ)
    (h1 : ∀ N a i, ∫ x, x ∂μ N a i = 0) (h2 : ∀ N a i, ∫ x, x ^ 2 ∂μ N a i = 1)
    (hf : Measurable f) (hK : ∀ x, |f x| ≤ K) (hc : ∀ᵐ x ∂gaussianReal 0 1, ContinuousAt f x)
    (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α)) :
    Tendsto (fun N : ℕ => ∫ x, ((N : ℝ)⁻¹ * perceptronFreeEnergy f x -
      perceptronParisiValue f α) ^ 2 ∂(Measure.pi fun a : Fin (M N) =>
        Measure.pi (μ N a))) atTop (𝓝 0) :=
  tendsto_integral_sq_isingPatternFreeEnergy_sub_of_abs_le (ρ := fun N a => Measure.pi (μ N a))
    (U := fun N σ x => f patternField[N, σ, x]) (fun N σ => hf.comp (by fun_prop))
    (fun N σ x => hK _) hM
    (tendsto_integral_perceptronFreeEnergy_of_moments h3 hκ h1 h2 hf hK hc hM)

/-- The free energy per spin converges in probability for general patterns. -/
theorem tendsto_measureReal_perceptronFreeEnergy_sub_of_moments
    (h3 : ∀ N a i, Integrable (fun x => |x| ^ 3) (μ N a i))
    (hκ : ∀ N a i, ∫ x, |x| ^ 3 ∂μ N a i ≤ κ)
    (h1 : ∀ N a i, ∫ x, x ∂μ N a i = 0) (h2 : ∀ N a i, ∫ x, x ^ 2 ∂μ N a i = 1)
    (hf : Measurable f) (hK : ∀ x, |f x| ≤ K) (hc : ∀ᵐ x ∂gaussianReal 0 1, ContinuousAt f x)
    (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun N : ℕ => (Measure.pi fun a : Fin (M N) => Measure.pi (μ N a)).real
      {x | ε ≤ |(N : ℝ)⁻¹ * perceptronFreeEnergy f x - perceptronParisiValue f α|}) atTop (𝓝 0) :=
  tendsto_measureReal_le_abs_of_tendsto_integral_sq (.of_forall fun N =>
    ((memLp_two_perceptronFreeEnergy_of_abs_le (fun a : Fin (M N) => Measure.pi (μ N a)) hf
      hK).const_mul (N : ℝ)⁻¹).sub (memLp_const _))
    (tendsto_integral_sq_perceptronFreeEnergy_sub_of_moments h3 hκ h1 h2 hf hK hc hM) hε

/-- The third moment, the mean and the variance of a random sign. -/
theorem moments_rademacherMeasure :
    Integrable (fun x => |x| ^ 3) rademacherMeasure ∧ ∫ x, x ∂rademacherMeasure = 0 ∧
      ∫ x, x ^ 2 ∂rademacherMeasure = 1 :=
  ⟨integrable_rademacherMeasure _, integral_id_rademacherMeasure,
    by simp [integral_pow_rademacherMeasure]⟩

/-- **Patterns with random signs** (OpenAI, Theorem 8.5): the free energy per spin has the same
limit as for Gaussian patterns. -/
theorem tendsto_integral_perceptronFreeEnergy_rademacher
    (hf : Measurable f) (hK : ∀ x, |f x| ≤ K) (hc : ∀ᵐ x ∂gaussianReal 0 1, ContinuousAt f x)
    (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α)) :
    Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * ∫ x, perceptronFreeEnergy f x
        ∂(Measure.pi fun _ : Fin (M N) => Measure.pi fun _ : Fin N => rademacherMeasure)) atTop
      (𝓝 (perceptronParisiValue f α)) :=
  tendsto_integral_perceptronFreeEnergy_of_moments (μ := fun _ _ _ => rademacherMeasure)
    (fun _ _ _ => moments_rademacherMeasure.1) (fun _ _ _ => le_rfl)
    (fun _ _ _ => moments_rademacherMeasure.2.1)
    (fun _ _ _ => moments_rademacherMeasure.2.2) hf hK hc
    hM

end SpinGlasses
