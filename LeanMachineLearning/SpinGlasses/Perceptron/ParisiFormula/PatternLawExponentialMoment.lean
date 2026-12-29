/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Analysis.SpecificLimits.NatFloorMul
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.PatternLawUniversality
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.LogIntegral.LogIntegralExpTruncation
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.MeanSquareConvergence
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Moment.ExpMoment
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Units
import LeanMachineLearning.ForMathlib.Probability.Moments.IndependentSum.ExponentialLawLargeNumbers
import LeanMachineLearning.ForMathlib.Probability.Moments.SubExponentialWeightedSum
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.FreeEnergyLimit
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.IntegrableActivation
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.RandomActivationFormula
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.RandomActivationReplacement
import TauCeti.MeasureTheory.Integral.Bochner.Fatou
import TauCeti.Probability.Moments.IntegrableExpMul

/-!
# General patterns and unbounded activation functions

`PatternLawUniversality.lean` proves the Parisi formula for patterns with independent entries of
general laws, which may differ from site to site, if the activation function `f` is bounded. This
file removes the bound. For one `p > 1`, the mean of `exp (p |f|)` for the field of one pattern has
to be bounded, uniformly in the configuration and in `N`. This holds for every `f` of linear growth
if the entries have an exponential moment.

The proof truncates `f` at the levels `-J` and `2 J / (p - 1)`. This changes the free energy per
pattern in mean by at most a constant times `exp (-J)`, for every law of the patterns. The bound
does not contain the number of configurations.

## Main results

* `SpinGlasses.integrable_and_integral_abs_perceptronFreeEnergy_truncation_sub_le`,
  `SpinGlasses.abs_perceptronParisiValue_truncation_sub_le`: the error of the truncation, for the
  free energy and for the variational formula.
* `SpinGlasses.tendsto_integral_abs_perceptronFreeEnergy_sub_of_integral_exp_le`,
  `SpinGlasses.tendsto_integral_perceptronFreeEnergy_of_integral_exp_le`: the Parisi formula under
  the bound for `exp (p |f|)`, in `L¹` and in mean.
* `SpinGlasses.tendsto_integral_abs_perceptronFreeEnergy_sub_of_exp_moment`,
  `SpinGlasses.tendsto_integral_perceptronFreeEnergy_of_exp_moment`: the Parisi formula for
  activation functions of linear growth and entries with an exponential moment, in `L¹` and in mean.

## References

* OpenAI, *The free energy of the Ising random perceptron*, 2026, Theorems 8.3 and 8.5 (Gaussian
  patterns with integrable `f`, and patterns with random signs and bounded `f`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics Function

namespace SpinGlasses

variable {μ : ∀ N : ℕ, ℕ → Fin N → Measure ℝ} [∀ N a i, IsProbabilityMeasure (μ N a i)] {f : ℝ → ℝ}
  {α κ : ℝ} {M : ℕ → ℕ}

/-- **Truncation of the activation in the free energy.** The patterns are independent with any laws
`ν a`. If `𝔼 exp (p |f(u)|) ≤ C` for one `p > 1` and the field `u` of every configuration, then the
free energy is integrable, and the truncation of `f` at the levels `-J` and `2 J / (p - 1)` changes
the free energy of `m` patterns in mean by at most `2 m C exp (-J)`. The number of configurations
does not enter. -/
theorem integrable_and_integral_abs_perceptronFreeEnergy_truncation_sub_le {N m : ℕ}
    (ν : Fin m → Measure (Fin N → ℝ)) [∀ a, IsProbabilityMeasure (ν a)] (hf : Measurable f)
    {p J C : ℝ} (hp : 1 < p) (hJ : 0 ≤ J)
    (hC : ∀ a (σ : Fin N → ℤˣ),
      Integrable (fun x => Real.exp (p * |f patternField[N, σ, x]|)) (ν a) ∧
        ∫ x, Real.exp (p * |f patternField[N, σ, x]|) ∂ν a ≤ C) :
    Integrable (fun x => perceptronFreeEnergy f x) (Measure.pi ν) ∧
      ∫ x, |perceptronFreeEnergy (fun y => min (max (f y) (-J)) (2 * J / (p - 1))) x -
        perceptronFreeEnergy f x| ∂(Measure.pi ν) ≤
          m * (2 * Real.exp (-J) * C) := by
  have hg : Measurable fun y => min (max (f y) (-J)) (2 * J / (p - 1)) := by fun_prop
  have h := integrable_and_integral_abs_isingPatternFreeEnergy_sub_le (ρ := ν)
    (U := fun σ x => f patternField[N, σ, x])
    (U' := fun σ x => min (max (f patternField[N, σ, x]) (-J)) (2 * J / (p - 1)))
    (φ := fun σ x => 2 * Real.exp (-J) * Real.exp (p * |f patternField[N, σ, x]|))
    (δ := 2 * Real.exp (-J) * C) (fun σ => hf.comp (by fun_prop)) (fun σ => hg.comp (by fun_prop))
    (fun σ x => by positivity) (fun a σ => (hC a σ).1.const_mul _)
    (fun a σ => by
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (hC a σ).2 (by positivity))
    (fun x P _ => abs_log_integral_exp_truncation_sub_le Measurable.of_discrete.aemeasurable hp hJ
      .of_finite)
  refine ⟨?_, h.2⟩
  have hgi := (memLp_two_perceptronFreeEnergy_of_abs_le ν hg
    (fun x => abs_min_max_neg_le (f x) J (2 * J / (p - 1)))).integrable one_le_two
  refine (hgi.sub h.1).congr (ae_of_all _ fun x => ?_)
  exact sub_sub_cancel _ _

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

/-- **Truncation of the activation in the variational formula.** Let `𝔼 exp (p |f(G)|)` be finite
for one `p > 1`. The truncation of `f` at the levels `-J` and `2 J / (p - 1)` changes the value at
`α` by at most `2 α exp (-J) 𝔼 exp (p |f(G)|)`. -/
theorem abs_perceptronParisiValue_truncation_sub_le (hf : Measurable f) {p J : ℝ} (hp : 1 < p)
    (hJ : 0 ≤ J) (he : Integrable (fun y => Real.exp (p * |f y|)) (gaussianReal 0 1))
    (hα : 0 ≤ α) :
    |perceptronParisiValue (fun y => min (max (f y) (-J)) (2 * J / (p - 1))) α -
      perceptronParisiValue f α| ≤
        α * (2 * Real.exp (-J) * ∫ y, Real.exp (p * |f y|) ∂gaussianReal 0 1) := by
  have hfle (y : ℝ) : |f y| ≤ p * |f y| := le_mul_of_one_le_left (abs_nonneg _) hp.le
  have hfi : Integrable f (gaussianReal 0 1) :=
    he.mono' hf.aestronglyMeasurable (ae_of_all _ fun y => by
      linarith [Real.add_one_le_exp (p * |f y|), hfle y, Real.norm_eq_abs (f y)])
  have hfe : Integrable (fun y => Real.exp (f y)) (gaussianReal 0 1) :=
    he.mono' hf.exp.aestronglyMeasurable (ae_of_all _ fun y => by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_exp.2 ((le_abs_self _).trans (hfle y)))
  have hf' : Measurable (uncurry fun _ : Unit => f) := hf.comp measurable_snd
  have hg' : Measurable (uncurry fun _ : Unit => fun y => min (max (f y) (-J)) (2 * J / (p - 1))) :=
    (hf'.max measurable_const).min measurable_const
  have h := IsIntegrableActivation.abs_randomPerceptronParisiValue_sub_le
    (ν := Measure.dirac ()) (φ := fun _ y => 2 * Real.exp (-J) * Real.exp (p * |f y|))
    ⟨hf', hfi.comp_snd _, ae_of_all _ fun _ => hfe, integrable_const _⟩
    (.of_abs_le hg' fun _ y => abs_min_max_neg_le (f y) J (2 * J / (p - 1)))
    (fun _ _ => by positivity) ((he.const_mul _).comp_snd _) (fun _ u P _ =>
      abs_log_integral_exp_truncation_sub_le (f := fun σ => f (u σ))
        Measurable.of_discrete.aemeasurable hp hJ .of_finite) hα
  have e : ∫ z, uncurry (fun (_ : Unit) y => 2 * Real.exp (-J) * Real.exp (p * |f y|)) z
      ∂((Measure.dirac ()).prod (gaussianReal 0 1)) =
        2 * Real.exp (-J) * ∫ y, Real.exp (p * |f y|) ∂gaussianReal 0 1 :=
    (integral_fun_snd fun y => 2 * Real.exp (-J) * Real.exp (p * |f y|)).trans (by
      rw [probReal_univ, one_smul, integral_const_mul])
  rwa [randomPerceptronParisiValue_const, randomPerceptronParisiValue_const, e] at h

/-- **The Parisi formula for general patterns and unbounded activations.** The entries of the
patterns are independent, and the entry `i` of the pattern `a` has the law `μ N a i` with mean `0`,
variance `1` and third absolute moment at most `κ`. The function `f` is measurable and continuous at
almost every point for the Gaussian law. For one `p > 1` and for large `N`, the mean of `exp (p
|f|)` for the field of one pattern is at most `C`, for every configuration. If `M N / N → α` with `α
≥ 0`, then the free energy per spin converges in `L¹` to the variational value. -/
theorem tendsto_integral_abs_perceptronFreeEnergy_sub_of_integral_exp_le
    (h3 : ∀ N a i, Integrable (fun x => |x| ^ 3) (μ N a i))
    (hκ : ∀ N a i, ∫ x, |x| ^ 3 ∂μ N a i ≤ κ)
    (h1 : ∀ N a i, ∫ x, x ∂μ N a i = 0) (h2 : ∀ N a i, ∫ x, x ^ 2 ∂μ N a i = 1)
    (hf : Measurable f) (hc : ∀ᵐ x ∂gaussianReal 0 1, ContinuousAt f x) {p C : ℝ} (hp : 1 < p)
    (hC : ∀ᶠ N : ℕ in atTop, ∀ (a : ℕ) (σ : Fin N → ℤˣ),
      Integrable (fun x => Real.exp (p * |f patternField[N, σ, x]|))
        (Measure.pi (μ N a)) ∧
      ∫ x, Real.exp (p * |f patternField[N, σ, x]|) ∂(Measure.pi (μ N a)) ≤ C)
    (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α)) :
    Tendsto (fun N : ℕ => ∫ x, |(N : ℝ)⁻¹ * perceptronFreeEnergy f x - perceptronParisiValue f α|
      ∂(Measure.pi fun a : Fin (M N) => Measure.pi (μ N a))) atTop (𝓝 0) := by
  have hα := nonneg_of_tendsto_natCast_div hM
  -- the same bound for the Gaussian law
  obtain ⟨hGi, hGC⟩ := integrable_and_integral_le_of_frequently_integral_comp_patternField_le h3 hκ
    h1 h2 (f := fun y => Real.exp (p * |f y|)) (by fun_prop)
    (hc.mono fun x hx => (hx.abs.const_mul p).rexp) (fun _ => (Real.exp_pos _).le)
    (hC.mono fun N h => ⟨0, 1, h 0 1⟩).frequently
  have hC0 : 0 ≤ C := (integral_nonneg fun _ => (Real.exp_pos _).le).trans hGC
  refine tendsto_integral_abs_isingPatternFreeEnergy_sub_of_forall_exists
    (ρ := fun N a => Measure.pi (μ N a)) (U := fun N σ x => f patternField[N, σ, x]) hM
      fun δ hδ => ?_
  obtain ⟨J, hJ0, hJ⟩ : ∃ J : ℝ, 0 ≤ J ∧ 2 * Real.exp (-J) * C ≤ δ := by
    have : Tendsto (fun J : ℝ => 2 * Real.exp (-J) * C) atTop (𝓝 0) := by
      simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.const_mul 2).mul_const C
    exact ((eventually_ge_atTop 0).and (this.eventually_le_const hδ)).exists
  set g : ℝ → ℝ := fun y => min (max (f y) (-J)) (2 * J / (p - 1)) with hg
  have hgm : Measurable g := by fun_prop
  have hgK (x : ℝ) : |g x| ≤ max |J| |2 * J / (p - 1)| := abs_min_max_neg_le _ _ _
  have hL (N : ℕ) := memLp_two_perceptronFreeEnergy_of_abs_le
    (fun a : Fin (M N) => Measure.pi (μ N a)) hgm hgK
  refine ⟨fun N σ x => g patternField[N, σ, x], perceptronParisiValue g α, ?_, ?_, ?_⟩
  · refine (abs_perceptronParisiValue_truncation_sub_le hf hp hJ0 hGi hα).trans
      (mul_le_mul_of_nonneg_left (le_trans ?_ hJ) hα)
    gcongr
  · -- the theorem for the bounded function `g`
    exact tendsto_integral_abs_of_tendsto_integral_sq (.of_forall fun N =>
      ((hL N).const_mul (N : ℝ)⁻¹).sub (memLp_const _))
      (tendsto_integral_sq_perceptronFreeEnergy_sub_of_moments h3 hκ h1 h2 hgm hgK
        (hc.mono fun x hx => (hx.max continuousAt_const).min continuousAt_const) hM)
  · filter_upwards [hC] with N hCN
    obtain ⟨hFi, hF⟩ := integrable_and_integral_abs_perceptronFreeEnergy_truncation_sub_le
      (fun a : Fin (M N) => Measure.pi (μ N a)) hf hp hJ0 fun a => hCN a
    have hGi := (hL N).integrable one_le_two
    exact ⟨hGi, hGi.sub hFi, hF.trans (mul_le_mul_of_nonneg_left hJ (Nat.cast_nonneg _))⟩

/-- **The mean free energy for general patterns and unbounded activations**, under the conditions of
`tendsto_integral_abs_perceptronFreeEnergy_sub_of_integral_exp_le`. -/
theorem tendsto_integral_perceptronFreeEnergy_of_integral_exp_le
    (h3 : ∀ N a i, Integrable (fun x => |x| ^ 3) (μ N a i))
    (hκ : ∀ N a i, ∫ x, |x| ^ 3 ∂μ N a i ≤ κ)
    (h1 : ∀ N a i, ∫ x, x ∂μ N a i = 0) (h2 : ∀ N a i, ∫ x, x ^ 2 ∂μ N a i = 1)
    (hf : Measurable f) (hc : ∀ᵐ x ∂gaussianReal 0 1, ContinuousAt f x) {p C : ℝ} (hp : 1 < p)
    (hC : ∀ᶠ N : ℕ in atTop, ∀ (a : ℕ) (σ : Fin N → ℤˣ),
      Integrable (fun x => Real.exp (p * |f patternField[N, σ, x]|))
        (Measure.pi (μ N a)) ∧
      ∫ x, Real.exp (p * |f patternField[N, σ, x]|) ∂(Measure.pi (μ N a)) ≤ C)
    (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α)) :
    Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * ∫ x, perceptronFreeEnergy f x
      ∂(Measure.pi fun a : Fin (M N) => Measure.pi (μ N a))) atTop
        (𝓝 (perceptronParisiValue f α)) := by
  simpa only [integral_const_mul] using tendsto_integral_of_tendsto_integral_norm_sub
    (hC.mono fun N hN => (integrable_and_integral_abs_perceptronFreeEnergy_truncation_sub_le
      (fun a : Fin (M N) => Measure.pi (μ N a)) hf hp le_rfl fun a => hN a).1.const_mul (N : ℝ)⁻¹)
    (tendsto_integral_abs_perceptronFreeEnergy_sub_of_integral_exp_le h3 hκ h1 h2 hf hc hp hC hM)

/-- **Exponential moments of the field of one pattern.** Let the entries have mean `0` and `𝔼 exp (θ
|x|) ≤ κ` for one `θ > 0`. Then for every `t ≥ 0` there is a `C` that bounds `𝔼 exp (t |u|)` for the
field `u` of every configuration, for all large `N`. -/
theorem exists_eventually_forall_integral_exp_mul_abs_patternField_le {θ : ℝ} (hθ : 0 < θ)
    (he : ∀ N a i, Integrable (fun x => Real.exp (θ * |x|)) (μ N a i))
    (hκ : ∀ N a i, ∫ x, Real.exp (θ * |x|) ∂μ N a i ≤ κ) (h1 : ∀ N a i, ∫ x, x ∂μ N a i = 0) {t : ℝ}
    (ht : 0 ≤ t) :
    ∃ C, ∀ᶠ N : ℕ in atTop, ∀ (a : ℕ) (σ : Fin N → ℤˣ),
      Integrable (fun x => Real.exp (t * |patternField[N, σ, x]|)) (Measure.pi (μ N a)) ∧
        ∫ x, Real.exp (t * |patternField[N, σ, x]|) ∂(Measure.pi (μ N a)) ≤ C := by
  obtain ⟨V, hsub⟩ : ∃ V, ∀ N a i, HasSubexponentialMGF (fun x => x) V (2 / θ) (μ N a i) := by
    refine ⟨8 * κ ^ 2 / θ ^ 2, fun N a i => ?_⟩
    simpa only [id, h1, sub_zero] using hasSubexponentialMGF_sub_integral_of_integral_exp_le
      (X := id) (μ := μ N a i) (c := 0) aemeasurable_id hθ (by simpa using he N a i)
      (by simpa using hκ N a i)
  refine ⟨2 * Real.exp (V * t ^ 2 / 2), ?_⟩
  have hsqrt : Tendsto (fun N : ℕ => (√(N : ℝ))⁻¹ * (2 / θ) * t) atTop (𝓝 0) := by
    simpa using ((tendsto_inv_atTop_zero.comp Real.tendsto_sqrt_atTop).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).mul_const (2 / θ) |>.mul_const t
  filter_upwards [hsqrt.eventually (gt_mem_nhds one_pos), eventually_ne_atTop 0] with N hN hN0 a σ
  have hσ (i : Fin N) : |(√(N : ℝ))⁻¹ * ((σ i : ℤ) : ℝ)| = (√(N : ℝ))⁻¹ := by
    rcases Int.units_eq_one_or (σ i) with h | h <;> simp [h]
  have hx (i : Fin N) : HasSubexponentialMGF (fun x : Fin N → ℝ => x i) V (2 / θ)
      (Measure.pi (μ N a)) :=
    .of_map (X := fun x => x) (measurable_pi_apply i).aemeasurable (by
      rw [(measurePreserving_eval (μ N a) i).map_eq]; exact hsub N a i)
  have h4 := HasSubexponentialMGF.fun_sum_mul_of_iIndepFun (V := fun _ => V)
    (iIndepFun_pi (μ := μ N a) (X := fun _ x => x) fun _ => aemeasurable_id)
    (by positivity) hx fun i => (hσ i).le
  have hsum : ∑ i : Fin N, ((√(N : ℝ))⁻¹ * ((σ i : ℤ) : ℝ)) ^ 2 * V = V := by
    simp only [← sq_abs (_ * ((σ _ : ℤ) : ℝ)), hσ, inv_pow, Real.sq_sqrt N.cast_nonneg]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  rw [hsum] at h4
  exact h4.integral_exp_mul_abs_le (by rw [abs_of_nonneg ht]; exact hN.le)

/-- **Exponential moments of an activation of linear growth.** Under the conditions of
`exists_eventually_forall_integral_exp_mul_abs_patternField_le`, let `f` be measurable of linear
growth. Then for every `p ≥ 0` there is a `C` that bounds `𝔼 exp (p |f(u)|)` for the field `u` of
every configuration, for all large `N`. -/
theorem exists_eventually_forall_integral_exp_mul_abs_comp_patternField_le {θ : ℝ} (hθ : 0 < θ)
    (he : ∀ N a i, Integrable (fun x => Real.exp (θ * |x|)) (μ N a i))
    (hκ : ∀ N a i, ∫ x, Real.exp (θ * |x|) ∂μ N a i ≤ κ) (h1 : ∀ N a i, ∫ x, x ∂μ N a i = 0)
    (hf : Measurable f) (hfO : f =O[⊤] fun x => 1 + |x|) {p : ℝ} (hp : 0 ≤ p) :
    ∃ C, ∀ᶠ N : ℕ in atTop, ∀ (a : ℕ) (σ : Fin N → ℤˣ),
      Integrable (fun x => Real.exp (p * |f patternField[N, σ, x]|))
        (Measure.pi (μ N a)) ∧
      ∫ x, Real.exp (p * |f patternField[N, σ, x]|) ∂(Measure.pi (μ N a)) ≤ C := by
  obtain ⟨L, hL⟩ := Asymptotics.isBigO_top.1 hfO
  have hL' (y : ℝ) : |f y| ≤ |L| * (1 + |y|) := by
    have := hL y
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)] at this
    exact this.trans (mul_le_mul_of_nonneg_right (le_abs_self L) (by positivity))
  obtain ⟨C, hC⟩ := exists_eventually_forall_integral_exp_mul_abs_patternField_le hθ he hκ h1
    (t := p * |L|) (by positivity)
  refine ⟨Real.exp (p * |L|) * C, hC.mono fun N hN a σ => ?_⟩
  obtain ⟨h5, h6⟩ := hN a σ
  have hle (x : Fin N → ℝ) : Real.exp (p * |f patternField[N, σ, x]|) ≤
      Real.exp (p * |L|) * Real.exp (p * |L| * |patternField[N, σ, x]|) := by
    rw [← Real.exp_add, Real.exp_le_exp]
    linarith [mul_le_mul_of_nonneg_left (hL' patternField[N, σ, x]) hp]
  have h7 := h5.const_mul (Real.exp (p * |L|))
  have h8 : Integrable (fun x => Real.exp (p * |f patternField[N, σ, x]|))
      (Measure.pi (μ N a)) :=
    h7.mono' (Measurable.aestronglyMeasurable (by fun_prop)) (ae_of_all _ fun x => by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]; exact hle x)
  refine ⟨h8, (integral_mono h8 h7 hle).trans ?_⟩
  rw [integral_const_mul]
  gcongr

/-- **The Parisi formula for patterns with an exponential moment.** The entries of the patterns are
independent, and the entry `i` of the pattern `a` has the law `μ N a i` with mean `0`, variance `1`
and `𝔼 exp (θ |x|) ≤ κ` for one `θ > 0`. The function `f` is measurable, has linear growth, and is
continuous at almost every point for the Gaussian law. If `M N / N → α` with `α ≥ 0`, then the free
energy per spin converges in `L¹` to the variational value. It is the same value as for Gaussian
patterns. -/
theorem tendsto_integral_abs_perceptronFreeEnergy_sub_of_exp_moment {θ : ℝ} (hθ : 0 < θ)
    (he : ∀ N a i, Integrable (fun x => Real.exp (θ * |x|)) (μ N a i))
    (hκ : ∀ N a i, ∫ x, Real.exp (θ * |x|) ∂μ N a i ≤ κ) (h1 : ∀ N a i, ∫ x, x ∂μ N a i = 0)
    (h2 : ∀ N a i, ∫ x, x ^ 2 ∂μ N a i = 1) (hf : Measurable f) (hfO : f =O[⊤] fun x => 1 + |x|)
    (hc : ∀ᵐ x ∂gaussianReal 0 1, ContinuousAt f x)
    (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α)) :
    Tendsto (fun N : ℕ => ∫ x, |(N : ℝ)⁻¹ * perceptronFreeEnergy f x - perceptronParisiValue f α|
      ∂(Measure.pi fun a : Fin (M N) => Measure.pi (μ N a))) atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := exists_eventually_forall_integral_exp_mul_abs_comp_patternField_le hθ he hκ h1
    hf hfO zero_le_two
  exact tendsto_integral_abs_perceptronFreeEnergy_sub_of_integral_exp_le
    (fun N a i => integrable_pow_of_integrable_exp_mul (ae_of_all _ abs_nonneg) hθ (he N a i) 3)
    (fun N a i => (integral_pow_le_factorial_div_pow_mul_integral_exp (ae_of_all _ abs_nonneg) hθ
      (he N a i) 3).trans
      (mul_le_mul_of_nonneg_left (hκ N a i) (by positivity))) h1 h2 hf hc one_lt_two hC hM

/-- **The mean free energy for patterns with an exponential moment**, under the conditions of
`tendsto_integral_abs_perceptronFreeEnergy_sub_of_exp_moment`. -/
theorem tendsto_integral_perceptronFreeEnergy_of_exp_moment {θ : ℝ} (hθ : 0 < θ)
    (he : ∀ N a i, Integrable (fun x => Real.exp (θ * |x|)) (μ N a i))
    (hκ : ∀ N a i, ∫ x, Real.exp (θ * |x|) ∂μ N a i ≤ κ) (h1 : ∀ N a i, ∫ x, x ∂μ N a i = 0)
    (h2 : ∀ N a i, ∫ x, x ^ 2 ∂μ N a i = 1) (hf : Measurable f) (hfO : f =O[⊤] fun x => 1 + |x|)
    (hc : ∀ᵐ x ∂gaussianReal 0 1, ContinuousAt f x)
    (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α)) :
    Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * ∫ x, perceptronFreeEnergy f x
      ∂(Measure.pi fun a : Fin (M N) => Measure.pi (μ N a))) atTop
        (𝓝 (perceptronParisiValue f α)) := by
  obtain ⟨C, hC⟩ := exists_eventually_forall_integral_exp_mul_abs_comp_patternField_le hθ he hκ h1
    hf hfO zero_le_two
  exact tendsto_integral_perceptronFreeEnergy_of_integral_exp_le
    (fun N a i => integrable_pow_of_integrable_exp_mul (ae_of_all _ abs_nonneg) hθ (he N a i) 3)
    (fun N a i => (integral_pow_le_factorial_div_pow_mul_integral_exp (ae_of_all _ abs_nonneg) hθ
      (he N a i) 3).trans
      (mul_le_mul_of_nonneg_left (hκ N a i) (by positivity))) h1 h2 hf hc one_lt_two hC hM

end SpinGlasses
