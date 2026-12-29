/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.PatternLawUniversality
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.LogIntegral.LogIntegralExpTruncation
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.MeanSquareConvergence
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Units
import LeanMachineLearning.ForMathlib.Probability.Moments.IndependentSum.ExponentialLawLargeNumbers
import LeanMachineLearning.ForMathlib.Probability.Moments.SubExponentialWeightedSum
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.FreeEnergyLimit
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.IntegrableActivation
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.RandomActivationReplacement
import TauCeti.MeasureTheory.Integral.Bochner.Fatou
import TauCeti.Probability.Moments.IntegrableExpMul

/-!
# General patterns and unbounded activation functions

`PatternLawUniversality.lean` proves the Parisi formula for patterns with independent entries of a
general law, if the activation function `f` is bounded. This file removes the bound. For one
`p > 1`, the mean of `exp (p |f|)` for the field of one pattern has to be bounded, uniformly in the
configuration and in `N`. This holds for every `f` of linear growth if the entries have an
exponential moment.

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

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics

namespace SpinGlasses

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {f : ℝ → ℝ} {α : ℝ} {M : ℕ → ℕ}

/-- **Truncation of the activation in the free energy.** The patterns are independent with any law
`ν`. If `𝔼 exp (p |f(u)|) ≤ C` for one `p > 1` and the field `u` of every configuration, then the
free energy is integrable, and the truncation of `f` at the levels `-J` and `2 J / (p - 1)` changes
the free energy of `m` patterns in mean by at most `2 m C exp (-J)`. The number of configurations
does not enter. -/
theorem integrable_and_integral_abs_perceptronFreeEnergy_truncation_sub_le {N : ℕ}
    (ν : Measure (Fin N → ℝ)) [IsProbabilityMeasure ν] (hf : Measurable f) {p J C : ℝ}
    (hp : 1 < p) (hJ : 0 ≤ J)
    (hC : ∀ σ : Fin N → ℤˣ, Integrable (fun x => Real.exp (p * |f patternField[N, σ, x]|)) ν ∧
      ∫ x, Real.exp (p * |f patternField[N, σ, x]|) ∂ν ≤ C) (m : ℕ) :
    Integrable (fun x => perceptronFreeEnergy f x) (Measure.pi fun _ : Fin m => ν) ∧
      ∫ x, |perceptronFreeEnergy (fun y => min (max (f y) (-J)) (2 * J / (p - 1))) x -
        perceptronFreeEnergy f x| ∂(Measure.pi fun _ : Fin m => ν) ≤
          m * (2 * Real.exp (-J) * C) := by
  have hg : Measurable fun y => min (max (f y) (-J)) (2 * J / (p - 1)) := by fun_prop
  have h := integrable_and_integral_abs_isingPatternFreeEnergy_sub_le (ρ := ν)
    (U := fun σ x => f patternField[N, σ, x])
    (U' := fun σ x => min (max (f patternField[N, σ, x]) (-J)) (2 * J / (p - 1)))
    (φ := fun σ x => 2 * Real.exp (-J) * Real.exp (p * |f patternField[N, σ, x]|))
    (δ := 2 * Real.exp (-J) * C) (fun σ => hf.comp (by fun_prop)) (fun σ => hg.comp (by fun_prop))
    (fun σ x => by positivity) (fun σ => (hC σ).1.const_mul _)
    (fun σ => by
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (hC σ).2 (by positivity))
    (fun x P _ => abs_log_integral_exp_truncation_sub_le Measurable.of_discrete.aemeasurable hp hJ
      .of_finite) m
  refine ⟨?_, h.2⟩
  have hgi := (memLp_two_perceptronFreeEnergy_of_abs_le ν hg
    (fun x => abs_min_max_neg_le (f x) J (2 * J / (p - 1))) m).integrable one_le_two
  refine (hgi.sub h.1).congr (ae_of_all _ fun x => ?_)
  exact sub_sub_cancel _ _

/-- **Means for the Gaussian law as limits of means for the field of one pattern.** Let `f ≥ 0` be
continuous at almost every point for the Gaussian law. If the mean of `f` for the field of one
pattern is at most `C` for infinitely many `N`, each with some configuration, then the Gaussian mean
is at most `C`. The entries have mean `0`, variance `1` and a finite third moment. -/
theorem integrable_and_integral_le_of_frequently_integral_comp_patternField_le
    (h3 : Integrable (fun x => |x| ^ 3) μ) (h1 : ∫ x, x ∂μ = 0) (h2 : ∫ x, x ^ 2 ∂μ = 1)
    (hf : Measurable f) (hc : ∀ᵐ x ∂gaussianReal 0 1, ContinuousAt f x) (hf0 : ∀ x, 0 ≤ f x)
    {C : ℝ} (hC : ∃ᶠ N : ℕ in atTop, ∃ σ : Fin N → ℤˣ,
      Integrable (fun x => f patternField[N, σ, x]) (Measure.pi fun _ : Fin N => μ) ∧
        ∫ x, f patternField[N, σ, x] ∂(Measure.pi fun _ : Fin N => μ) ≤ C) :
    Integrable f (gaussianReal 0 1) ∧ ∫ x, f x ∂gaussianReal 0 1 ≤ C := by
  have hb (n : ℕ) (x : ℝ) : |min (f x) n| ≤ n := by
    rw [abs_of_nonneg (le_min (hf0 x) n.cast_nonneg)]
    exact min_le_right _ _
  have hm (n : ℕ) : Measurable fun x => min (f x) n := hf.min measurable_const
  have hi (n : ℕ) : Integrable (fun x => min (f x) n) (gaussianReal 0 1) :=
    .of_bound (hm n).aestronglyMeasurable n (ae_of_all _ (hb n))
  have hle (n : ℕ) : ∫ x, min (f x) n ∂gaussianReal 0 1 ≤ C := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨N, ⟨σ, hσi, hσ⟩, hN⟩ := (hC.and_eventually
      (eventually_forall_abs_integral_comp_patternField_sub_le h3 h1 h2 (hm n) (hb n)
        (hc.mono fun x hx => hx.min continuousAt_const) hε)).exists
    have h4 : ∫ x, min (f patternField[N, σ, x]) n ∂(Measure.pi fun _ : Fin N => μ) ≤ C :=
      (integral_mono_of_nonneg (ae_of_all _ fun x => le_min (hf0 _) n.cast_nonneg) hσi
        (ae_of_all _ fun x => min_le_left _ _)).trans hσ
    linarith [(abs_le.1 (hN σ)).1]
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
  set g : ℝ → ℝ := fun y => min (max (f y) (-J)) (2 * J / (p - 1)) with hg
  have hgm : Measurable g := by fun_prop
  have hgK (x : ℝ) : |g x| ≤ max |J| |2 * J / (p - 1)| := abs_min_max_neg_le _ _ _
  obtain ⟨M, hM⟩ : ∃ M : ℕ → ℕ, Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α) :=
    ⟨fun N => ⌊α * N⌋₊,
      (tendsto_nat_floor_mul_div_atTop hα).comp (tendsto_natCast_atTop_atTop (R := ℝ))⟩
  have l1 := tendsto_integral_perceptronFreeEnergy hgm (isBigO_one_add_abs_of_forall_abs_le hgK)
    hα hM
  have l2 := tendsto_integral_perceptronFreeEnergy_of_integrable hf hfi hfe hα hM
  refine le_of_tendsto_of_tendsto (l1.sub l2).abs (hM.mul_const _) ?_
  filter_upwards [eventually_ne_atTop 0] with N hN
  have hN0 : (0 : ℝ) < N := by positivity
  obtain ⟨hFi, hF⟩ := integrable_and_integral_abs_perceptronFreeEnergy_truncation_sub_le
    (Measure.pi fun _ : Fin N => gaussianReal 0 1) hf hp hJ (fun σ =>
      ⟨(measurePreserving_patternField hN σ).integrable_comp_of_integrable he,
        (integral_comp_patternField hN he.aestronglyMeasurable σ).le⟩) (M N)
  rw [← hg] at hF
  have hGi := (memLp_two_perceptronFreeEnergy_of_abs_le
    (Measure.pi fun _ : Fin N => gaussianReal 0 1) hgm hgK (M N)).integrable one_le_two
  rw [← mul_sub, ← integral_sub hGi hFi, abs_mul, abs_of_pos (inv_pos.2 hN0)]
  rw [div_mul_eq_mul_div, div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left (abs_integral_le_integral_abs.trans hF) (by positivity)

/-- The triangle inequality for `c F - v`, `c G - w` and the means of the absolute values. -/
private theorem integral_abs_mul_sub_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F G : Ω → ℝ} (hF : Integrable F P) (hG : Integrable G P) {c : ℝ}
    (hc : 0 ≤ c) (v w : ℝ) :
    ∫ x, |c * F x - v| ∂P ≤ c * (∫ x, |G x - F x| ∂P) + (∫ x, |c * G x - w| ∂P) + |w - v| := by
  have hi1 : Integrable (fun x => c * |G x - F x|) P := (hG.sub hF).abs.const_mul _
  have hi2 : Integrable (fun x => |c * G x - w|) P :=
    ((hG.const_mul _).sub (integrable_const _)).abs
  have h : ∫ x, (c * |G x - F x| + |c * G x - w| + |w - v|) ∂P =
      c * (∫ x, |G x - F x| ∂P) + (∫ x, |c * G x - w| ∂P) + |w - v| := by
    rw [integral_add (hi1.fun_add hi2) (integrable_const _), integral_add hi1 hi2]
    simp only [integral_const_mul, integral_const, probReal_univ, one_smul]
  refine (integral_mono ((hF.const_mul _).sub (integrable_const _)).abs
    ((hi1.add hi2).add (integrable_const _)) fun x => ?_).trans_eq h
  have h1 : c * F x - v = -(c * (G x - F x)) + (c * G x - w) + (w - v) := by ring
  simp only [Pi.add_apply, Pi.sub_apply]
  rw [h1]
  refine (abs_add_three _ _ _).trans_eq ?_
  rw [abs_neg, abs_mul, abs_of_nonneg hc]

/-- **The Parisi formula for general patterns and unbounded activations.** The entries of the
patterns are independent with the law `μ`, with mean `0`, variance `1` and a finite third moment.
The function `f` is measurable and continuous at almost every point for the Gaussian law. For one
`p > 1` and for large `N`, the mean of `exp (p |f|)` for the field of one pattern is at most `C`,
for every configuration. If `M N / N → α` with `α ≥ 0`, then the free energy per spin converges in
`L¹` to the variational value. -/
theorem tendsto_integral_abs_perceptronFreeEnergy_sub_of_integral_exp_le
    (h3 : Integrable (fun x => |x| ^ 3) μ) (h1 : ∫ x, x ∂μ = 0) (h2 : ∫ x, x ^ 2 ∂μ = 1)
    (hf : Measurable f) (hc : ∀ᵐ x ∂gaussianReal 0 1, ContinuousAt f x) {p C : ℝ} (hp : 1 < p)
    (hC : ∀ᶠ N : ℕ in atTop, ∀ σ : Fin N → ℤˣ,
      Integrable (fun x => Real.exp (p * |f patternField[N, σ, x]|))
        (Measure.pi fun _ : Fin N => μ) ∧
      ∫ x, Real.exp (p * |f patternField[N, σ, x]|) ∂(Measure.pi fun _ : Fin N => μ) ≤ C)
    (hα : 0 ≤ α) (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α)) :
    Tendsto (fun N : ℕ => ∫ x, |(N : ℝ)⁻¹ * perceptronFreeEnergy f x - perceptronParisiValue f α|
      ∂(Measure.pi fun _ : Fin (M N) => Measure.pi fun _ : Fin N => μ)) atTop (𝓝 0) := by
  -- the same bound for the Gaussian law
  obtain ⟨hGi, hGC⟩ := integrable_and_integral_le_of_frequently_integral_comp_patternField_le h3 h1
    h2 (f := fun y => Real.exp (p * |f y|)) (by fun_prop)
    (hc.mono fun x hx => (hx.abs.const_mul p).rexp) (fun _ => (Real.exp_pos _).le)
    (hC.mono fun N h => ⟨1, h 1⟩).frequently
  have hC0 : 0 ≤ C := (integral_nonneg fun _ => (Real.exp_pos _).le).trans hGC
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨J, hJ0, hJ⟩ : ∃ J : ℝ, 0 ≤ J ∧ (2 * α + 1) * (2 * Real.exp (-J) * C) < ε / 2 := by
    have : Tendsto (fun J : ℝ => (2 * α + 1) * (2 * Real.exp (-J) * C)) atTop (𝓝 0) := by
      simpa using ((Real.tendsto_exp_neg_atTop_nhds_zero.const_mul 2).mul_const C).const_mul
        (2 * α + 1)
    exact ((eventually_ge_atTop 0).and (this.eventually (gt_mem_nhds (half_pos hε)))).exists
  set g : ℝ → ℝ := fun y => min (max (f y) (-J)) (2 * J / (p - 1)) with hg
  have hgm : Measurable g := by fun_prop
  have hgK (x : ℝ) : |g x| ≤ max |J| |2 * J / (p - 1)| := abs_min_max_neg_le _ _ _
  have hL (N : ℕ) := memLp_two_perceptronFreeEnergy_of_abs_le (Measure.pi fun _ : Fin N => μ)
    hgm hgK (M N)
  -- the theorem for the bounded function `g`
  have hbdd := tendsto_integral_abs_of_tendsto_integral_sq (.of_forall fun N =>
    ((hL N).const_mul (N : ℝ)⁻¹).sub (memLp_const _))
    (tendsto_integral_sq_perceptronFreeEnergy_sub_of_moments h3 h1 h2 hgm hgK
      (hc.mono fun x hx => (hx.max continuousAt_const).min continuousAt_const) hα hM)
  simp only [Pi.sub_apply] at hbdd
  filter_upwards [hC, hbdd.eventually (gt_mem_nhds (half_pos hε)),
    hM.eventually_lt_const (lt_add_one α)] with N hCN hbN hMN
  obtain ⟨hFi, hF⟩ := integrable_and_integral_abs_perceptronFreeEnergy_truncation_sub_le
    (Measure.pi fun _ : Fin N => μ) hf hp hJ0 hCN (M N)
  rw [← hg] at hF
  have h4 := integral_abs_mul_sub_le hFi ((hL N).integrable one_le_two)
    (inv_nonneg.2 N.cast_nonneg) (perceptronParisiValue f α) (perceptronParisiValue g α)
  have h5 : |perceptronParisiValue g α - perceptronParisiValue f α| ≤
      α * (2 * Real.exp (-J) * C) :=
    (abs_perceptronParisiValue_truncation_sub_le hf hp hJ0 hGi hα).trans (by gcongr)
  have h6 := mul_le_mul_of_nonneg_left hF (inv_nonneg.2 (N.cast_nonneg (α := ℝ)))
  rw [← mul_assoc, ← div_eq_inv_mul (M N : ℝ)] at h6
  have h7 := mul_le_mul_of_nonneg_right hMN.le (by positivity : 0 ≤ 2 * Real.exp (-J) * C)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => abs_nonneg _)]
  linarith

/-- **The mean free energy for general patterns and unbounded activations**, under the conditions of
`tendsto_integral_abs_perceptronFreeEnergy_sub_of_integral_exp_le`. -/
theorem tendsto_integral_perceptronFreeEnergy_of_integral_exp_le
    (h3 : Integrable (fun x => |x| ^ 3) μ) (h1 : ∫ x, x ∂μ = 0) (h2 : ∫ x, x ^ 2 ∂μ = 1)
    (hf : Measurable f) (hc : ∀ᵐ x ∂gaussianReal 0 1, ContinuousAt f x) {p C : ℝ} (hp : 1 < p)
    (hC : ∀ᶠ N : ℕ in atTop, ∀ σ : Fin N → ℤˣ,
      Integrable (fun x => Real.exp (p * |f patternField[N, σ, x]|))
        (Measure.pi fun _ : Fin N => μ) ∧
      ∫ x, Real.exp (p * |f patternField[N, σ, x]|) ∂(Measure.pi fun _ : Fin N => μ) ≤ C)
    (hα : 0 ≤ α) (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α)) :
    Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * ∫ x, perceptronFreeEnergy f x
      ∂(Measure.pi fun _ : Fin (M N) => Measure.pi fun _ : Fin N => μ)) atTop
        (𝓝 (perceptronParisiValue f α)) := by
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_
    (tendsto_integral_abs_perceptronFreeEnergy_sub_of_integral_exp_le h3 h1 h2 hf hc hp hC hα hM))
  filter_upwards [hC] with N hN
  have hF := (integrable_and_integral_abs_perceptronFreeEnergy_truncation_sub_le
    (Measure.pi fun _ : Fin N => μ) hf hp le_rfl hN (M N)).1.const_mul (N : ℝ)⁻¹
  have h := integral_sub hF (integrable_const (perceptronParisiValue f α))
  rw [integral_const_mul, integral_const, probReal_univ, one_smul] at h
  rw [← h]
  exact abs_integral_le_integral_abs

omit [IsProbabilityMeasure μ] in
/-- The third absolute moment is finite if `exp (θ |x|)` is integrable for one `θ > 0`. -/
private theorem integrable_abs_pow_three_of_exp {θ : ℝ} (hθ : 0 < θ)
    (he : Integrable (fun x => Real.exp (θ * |x|)) μ) : Integrable (fun x => |x| ^ 3) μ :=
  integrable_pow_abs_of_mem_interior_integrableExpSet (X := id)
    (TauCeti.Ioo_subset_interior_integrableExpSet_of_integrable_exp_mul_abs aemeasurable_id he
      ⟨neg_neg_of_pos hθ, hθ⟩) 3

/-- **Exponential moments of the field of one pattern.** Let the entries have mean `0` and
`𝔼 exp (θ |x|) < ∞` for one `θ > 0`. Then for every `t ≥ 0` there is a `C` that bounds
`𝔼 exp (t |u|)` for the field `u` of every configuration, for all large `N`. -/
theorem exists_eventually_forall_integral_exp_mul_abs_patternField_le {θ : ℝ} (hθ : 0 < θ)
    (he : Integrable (fun x => Real.exp (θ * |x|)) μ) (h1 : ∫ x, x ∂μ = 0) {t : ℝ} (ht : 0 ≤ t) :
    ∃ C, ∀ᶠ N : ℕ in atTop, ∀ σ : Fin N → ℤˣ,
      Integrable (fun x => Real.exp (t * |patternField[N, σ, x]|)) (Measure.pi fun _ : Fin N => μ) ∧
        ∫ x, Real.exp (t * |patternField[N, σ, x]|) ∂(Measure.pi fun _ : Fin N => μ) ≤ C := by
  obtain ⟨V, hV, hsub⟩ := exists_hasSubexponentialMGF_sub_integral (X := id) (μ := μ)
    aemeasurable_id hθ he
  simp only [id, h1, sub_zero] at hsub
  refine ⟨2 * Real.exp (V * t ^ 2 / 2), ?_⟩
  have hsqrt : Tendsto (fun N : ℕ => (√(N : ℝ))⁻¹ * (2 / θ) * t) atTop (𝓝 0) := by
    simpa using ((tendsto_inv_atTop_zero.comp Real.tendsto_sqrt_atTop).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).mul_const (2 / θ) |>.mul_const t
  filter_upwards [hsqrt.eventually (gt_mem_nhds one_pos), eventually_ne_atTop 0] with N hN hN0 σ
  have hσ (i : Fin N) : |(√(N : ℝ))⁻¹ * ((σ i : ℤ) : ℝ)| = (√(N : ℝ))⁻¹ := by
    rcases Int.units_eq_one_or (σ i) with h | h <;> simp [h]
  have hx (i : Fin N) : HasSubexponentialMGF (fun x : Fin N → ℝ => x i) V (2 / θ)
      (Measure.pi fun _ : Fin N => μ) :=
    .of_map (X := fun x => x) (measurable_pi_apply i).aemeasurable (by
      rwa [(measurePreserving_eval (fun _ : Fin N => μ) i).map_eq])
  have h4 := HasSubexponentialMGF.fun_sum_mul_of_iIndepFun (V := fun _ => V)
    (iIndepFun_pi (μ := fun _ : Fin N => μ) (X := fun _ x => x) fun _ => aemeasurable_id)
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
    (he : Integrable (fun x => Real.exp (θ * |x|)) μ) (h1 : ∫ x, x ∂μ = 0) (hf : Measurable f)
    (hfO : f =O[⊤] fun x => 1 + |x|) {p : ℝ} (hp : 0 ≤ p) :
    ∃ C, ∀ᶠ N : ℕ in atTop, ∀ σ : Fin N → ℤˣ,
      Integrable (fun x => Real.exp (p * |f patternField[N, σ, x]|))
        (Measure.pi fun _ : Fin N => μ) ∧
      ∫ x, Real.exp (p * |f patternField[N, σ, x]|) ∂(Measure.pi fun _ : Fin N => μ) ≤ C := by
  obtain ⟨L, hL⟩ := Asymptotics.isBigO_top.1 hfO
  have hL' (y : ℝ) : |f y| ≤ |L| * (1 + |y|) := by
    have := hL y
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)] at this
    exact this.trans (mul_le_mul_of_nonneg_right (le_abs_self L) (by positivity))
  obtain ⟨C, hC⟩ := exists_eventually_forall_integral_exp_mul_abs_patternField_le hθ he h1
    (t := p * |L|) (by positivity)
  refine ⟨Real.exp (p * |L|) * C, hC.mono fun N hN σ => ?_⟩
  obtain ⟨h5, h6⟩ := hN σ
  have hle (x : Fin N → ℝ) : Real.exp (p * |f patternField[N, σ, x]|) ≤
      Real.exp (p * |L|) * Real.exp (p * |L| * |patternField[N, σ, x]|) := by
    rw [← Real.exp_add, Real.exp_le_exp]
    linarith [mul_le_mul_of_nonneg_left (hL' patternField[N, σ, x]) hp]
  have h7 := h5.const_mul (Real.exp (p * |L|))
  have h8 : Integrable (fun x => Real.exp (p * |f patternField[N, σ, x]|))
      (Measure.pi fun _ : Fin N => μ) :=
    h7.mono' (Measurable.aestronglyMeasurable (by fun_prop)) (ae_of_all _ fun x => by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]; exact hle x)
  refine ⟨h8, (integral_mono h8 h7 hle).trans ?_⟩
  rw [integral_const_mul]
  gcongr

/-- **The Parisi formula for patterns with an exponential moment.** The entries of the patterns are
independent with the law `μ`, with mean `0`, variance `1` and `𝔼 exp (θ |x|) < ∞` for one `θ > 0`.
The function `f` is measurable, has linear growth, and is continuous at almost every point for the
Gaussian law. If `M N / N → α` with `α ≥ 0`, then the free energy per spin converges in `L¹` to the
variational value. It is the same value as for Gaussian patterns. -/
theorem tendsto_integral_abs_perceptronFreeEnergy_sub_of_exp_moment {θ : ℝ} (hθ : 0 < θ)
    (he : Integrable (fun x => Real.exp (θ * |x|)) μ) (h1 : ∫ x, x ∂μ = 0)
    (h2 : ∫ x, x ^ 2 ∂μ = 1) (hf : Measurable f) (hfO : f =O[⊤] fun x => 1 + |x|)
    (hc : ∀ᵐ x ∂gaussianReal 0 1, ContinuousAt f x) (hα : 0 ≤ α)
    (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α)) :
    Tendsto (fun N : ℕ => ∫ x, |(N : ℝ)⁻¹ * perceptronFreeEnergy f x - perceptronParisiValue f α|
      ∂(Measure.pi fun _ : Fin (M N) => Measure.pi fun _ : Fin N => μ)) atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := exists_eventually_forall_integral_exp_mul_abs_comp_patternField_le hθ he h1 hf
    hfO zero_le_two
  exact tendsto_integral_abs_perceptronFreeEnergy_sub_of_integral_exp_le
    (integrable_abs_pow_three_of_exp hθ he) h1 h2 hf hc one_lt_two hC hα hM

/-- **The mean free energy for patterns with an exponential moment**, under the conditions of
`tendsto_integral_abs_perceptronFreeEnergy_sub_of_exp_moment`. -/
theorem tendsto_integral_perceptronFreeEnergy_of_exp_moment {θ : ℝ} (hθ : 0 < θ)
    (he : Integrable (fun x => Real.exp (θ * |x|)) μ) (h1 : ∫ x, x ∂μ = 0)
    (h2 : ∫ x, x ^ 2 ∂μ = 1) (hf : Measurable f) (hfO : f =O[⊤] fun x => 1 + |x|)
    (hc : ∀ᵐ x ∂gaussianReal 0 1, ContinuousAt f x) (hα : 0 ≤ α)
    (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α)) :
    Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * ∫ x, perceptronFreeEnergy f x
      ∂(Measure.pi fun _ : Fin (M N) => Measure.pi fun _ : Fin N => μ)) atTop
        (𝓝 (perceptronParisiValue f α)) := by
  obtain ⟨C, hC⟩ := exists_eventually_forall_integral_exp_mul_abs_comp_patternField_le hθ he h1 hf
    hfO zero_le_two
  exact tendsto_integral_perceptronFreeEnergy_of_integral_exp_le
    (integrable_abs_pow_three_of_exp hθ he) h1 h2 hf hc one_lt_two hC hα hM

end SpinGlasses
