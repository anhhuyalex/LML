/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Analysis.SpecificLimits.NatFloorMul
import LeanMachineLearning.ForMathlib.Analysis.Cesaro
import LeanMachineLearning.ForMathlib.Analysis.TwoParameterGrowth
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Pi.FiniteProduct
import LeanMachineLearning.ForMathlib.Probability.StrongLawMixture
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.IncrementsAtGoodParameters
import LeanMachineLearning.ForMathlib.Analysis.Normed.Group.CompactSupportBound
import LeanMachineLearning.ForMathlib.Order.FiniteCommonBound
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.MeasurePreservingSymmetry
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Pi.Basic
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.BoundedTilted
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.FiniteTilted
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Units
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.LogSumExpMax
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Moment.ParameterSelection
import LeanMachineLearning.ForMathlib.Probability.ExchangeableMixture
import LeanMachineLearning.ForMathlib.Probability.Gibbs.SplitIndependentEnergyTerms
import LeanMachineLearning.ForMathlib.Probability.Kernel.MeasurableLogIntegralExp

/-!
# The lower bound for patterns with random activations from a finite family

Every pattern of the Ising perceptron has an independent random type `θ` with the law `ν` on a
finite space, and the activation `f θ`, which is smooth with compact support. If `M / N → α`, then
the mean free energy per spin is asymptotically at least the variational value
`randomPerceptronParisiValue ν f α`.

For almost every sequence of types the proportions of the types converge, so the lower bound of
`IncrementsAtGoodParameters.lean` for the increments applies to the first `M` types. It passes to
the mean over the types, because the increments have a uniform lower bound
(`MeasureTheory.eventually_sub_le_integral_of_ae_forall_eventually`). The mean of the increment for
one fresh pattern is the increment of the mean free energy in `M`. So the bound passes from the
increments to the free energy by the lemma on functions of two integers
(`Filter.Eventually.sub_le_inv_mul_of_le_add_mul`).

## Main results

* `SpinGlasses.eventually_le_integral_min_typedIncrement`: the lower bound for the mean increments.
* `SpinGlasses.exists_averaged_free_energy`: the mean free energy of the perturbed model as a
  function of the numbers of spins and patterns.
* `SpinGlasses.eventually_le_integral_isingPatternFreeEnergy_of_contDiff`: the lower bound for the
  mean free energy.

## References

* OpenAI, *The free energy of the Ising random perceptron*, 2026, Proposition 7.3 for one
  activation function.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Function Topology Set
open scoped Matrix NNReal

namespace SpinGlasses

open scoped IsingPerturbation

variable {Θ : Type*} {f : Θ → ℝ → ℝ} [MeasurableSpace Θ] {ν : Measure Θ} [IsProbabilityMeasure ν]
  {B : ℝ}

/-- The mean of `log ∑ exp` for `M` patterns with random types and a perturbation. -/
scoped notation "typedMeanLogZ[" N ", " M ", " ν ", " f ", " s ", " y "]" =>
  ∫ z, Real.log (∑ σ : Fin N → ℤˣ, Real.exp (∑ a, typedEnergy[N, f] σ (Prod.fst z a) +
    perturbation[N, s, y, σ, Prod.snd z]))
      ∂(Measure.prod (Measure.pi fun _ : Fin M => typedPatternLaw[ν, N]) tensorField[N])

/-- The mean of `log ∑ exp` is an integrable function of the parameters of the perturbation, and the
perturbation increases its mean over the parameters by at most `s²`. -/
theorem integrable_typedMeanLogZ_and_integral_le (hf : Measurable (uncurry f))
    (hB : ∀ θ x, |f θ x| ≤ B) {N : ℕ} (hN : N ≠ 0) (M : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    Integrable (fun y => typedMeanLogZ[N, M, ν, f, s, y]) uniformParameters[ℕ] ∧
      ∫ y, typedMeanLogZ[N, M, ν, f, s, y] ∂uniformParameters[ℕ] ≤
        ∫ x, Real.log (∑ σ : Fin N → ℤˣ, Real.exp (∑ a, typedEnergy[N, f] σ (x a)))
          ∂(Measure.pi fun _ : Fin M => typedPatternLaw[ν, N]) + s ^ 2 := by
  -- elaborated before it is unified with the goal, which is much cheaper
  have h := integrable_and_integral_perturbed_free_energy_le (Nat.pos_of_ne_zero hN) hs
    (integrable_sum_pattern_of_abs_le (ρ := typedPatternLaw[ν, N])
      (measurable_typedEnergy (N := N) hf) (fun _ _ => hB _ _) M)
  exact h

/-- One more pattern changes the mean of `log ∑ exp`, averaged over the parameters of the
perturbation, by at most `sup |f|`. -/
theorem abs_integral_typedMeanLogZ_succ_sub_le (hf : Measurable (uncurry f))
    (hB : ∀ θ x, |f θ x| ≤ B) {N : ℕ} (hN : N ≠ 0) (M : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    |∫ y, typedMeanLogZ[N, M + 1, ν, f, s, y] ∂uniformParameters[ℕ] -
      ∫ y, typedMeanLogZ[N, M, ν, f, s, y] ∂uniformParameters[ℕ]| ≤ B := by
  rw [← integral_sub (integrable_typedMeanLogZ_and_integral_le hf hB hN _ hs).1
    (integrable_typedMeanLogZ_and_integral_le hf hB hN _ hs).1, ← Real.norm_eq_abs]
  exact (norm_integral_le_of_norm_le_const (ae_forall_abs_le_two_uniformParameters.mono
    fun y hy => abs_integral_log_sum_exp_succ_sub_le M typedPatternLaw[ν, N] tensorField[N]
      (fun σ => measurable_typedEnergy hf σ) (fun _ _ => hB _ _)
      (integrable_perturbation hN hs hy))).trans_eq (by simp)

/-- **Conditioning on the types of the patterns.** The mean of `log ∑ exp` is the mean over the
types of the means for given types. -/
theorem typedMeanLogZ_eq_integral_familyMeanLogZ (hf : Measurable (uncurry f))
    (hB : ∀ θ x, |f θ x| ≤ B) {N : ℕ} (hN : N ≠ 0) (M : ℕ) {s : ℝ} (hs : 0 ≤ s) {y : ℕ → ℝ}
    (hy : ∀ q, |y q| ≤ 2) :
    typedMeanLogZ[N, M, ν, f, s, y] =
      ∫ τ : Fin M → Θ, familyMeanLogZ[N, M, f, τ, s, y] ∂(Measure.pi fun _ => ν) :=
  integral_pi_prod_prod ν _ _ (integrable_log_sum_exp fun σ =>
    ((integrable_sum_pattern_of_abs_le (measurable_typedEnergy hf) (fun _ _ => hB _ _)
      M σ).comp_fst _).add ((integrable_perturbation hN hs hy σ).comp_snd _))

/-- The increment of the mean of `log ∑ exp` for one more pattern is the mean over the types of the
present patterns of the mean free energy of a fresh pattern. -/
theorem typedMeanLogZ_succ_sub_eq_integral_freshPatternMean (hf : Measurable (uncurry f))
    (hB : ∀ θ x, |f θ x| ≤ B) {N : ℕ} (hN : N ≠ 0) (M : ℕ) {s : ℝ} (hs : 0 ≤ s) {y : ℕ → ℝ}
    (hy : ∀ q, |y q| ≤ 2) :
    typedMeanLogZ[N, M + 1, ν, f, s, y] - typedMeanLogZ[N, M, ν, f, s, y] =
      ∫ τ : Fin M → Θ, freshPatternMean[N, M, ν, f, τ, s, y] ∂(Measure.pi fun _ => ν) := by
  have hG : Measurable fun ω : (Fin M → Θ × (Fin N → ℝ)) × (∀ q : ℕ, (Fin (q + 1) → Fin N) → ℝ) =>
      (Measure.count : Measure (Fin N → ℤˣ)).tilted fun σ =>
        ∑ a, typedEnergy[N, f] σ (ω.1 a) + perturbation[N, s, y, σ, ω.2] :=
    measurable_count_tilted _ fun σ => (Finset.measurable_fun_sum _ fun a _ =>
      (measurable_typedEnergy hf σ).comp (by fun_prop)).add
        ((measurable_perturbation s y σ).comp measurable_snd)
  have hm := measurable_log_integral_exp_of_measurable_measure hG
    (u := fun (σ : Fin N → ℤˣ) (x : Θ × (Fin N → ℝ)) => typedEnergy[N, f] σ x)
    (measurable_from_prod_countable_right fun σ => measurable_typedEnergy hf σ)
  rw [integral_log_sum_exp_succ_sub M typedPatternLaw[ν, N] tensorField[N]
    (fun σ => .of_bound (measurable_typedEnergy hf σ).aestronglyMeasurable B
      (ae_of_all _ fun _ => hB _ _)) (integrable_perturbation hN hs hy)]
  refine integral_pi_prod_prod ν _ _ (.of_bound
    (hm.stronglyMeasurable.integral_prod_right' (ν := typedPatternLaw[ν, N])).aestronglyMeasurable B
      (ae_of_all _ fun ω => ?_))
  refine (norm_integral_le_of_norm_le_const (C := B) (ae_of_all _ fun x =>
    abs_log_integral_exp_le_of_ae_abs_le (measurable_of_finite _).aemeasurable
      (ae_of_all _ fun _ => hB _ _))).trans_eq (by simp)

variable [Finite Θ] [MeasurableSingletonClass Θ]

/-- The sum of the increments of the free energy at `ω = (τ, y)`, for an infinite sequence `τ` of
types and for the parameters `y` of the perturbation. The pattern `b < M` has the type `τ b`. -/
scoped notation "typedIncrement[" N ", " M ", " ν ", " f ", " α ", " s ", " s' ", " ω "]" =>
  familyIncrement[N, M, ν, f, fun b : Fin M => Prod.fst ω (Fin.val b), α, s, s', Prod.snd ω]

/-- The joint law of independent types with the law `ν` and of the parameters of the perturbation.
-/
scoped notation "typesAndParameters[" ν "]" =>
  Measure.prod (Measure.infinitePi fun _ : ℕ => ν) uniformParameters[ℕ]

omit [Finite Θ] [MeasurableSingletonClass Θ] in
/-- The types of the first `M` patterns and the parameters. -/
theorem measurePreserving_prefix_prod_uniformParameters (M : ℕ) :
    MeasurePreserving (fun ω : (ℕ → Θ) × (ℕ → ℝ) => ((fun b : Fin M => ω.1 b), ω.2))
      typesAndParameters[ν] ((Measure.pi fun _ : Fin M => ν).prod uniformParameters[ℕ]) :=
  (Measure.measurePreserving_prefixMap ν M).prod (.id _)

/-- The sum of the increments is integrable over the types and the parameters. -/
theorem integrable_typedIncrement (hf : ∀ θ, Measurable (f θ)) (hB : ∀ θ x, |f θ x| ≤ B)
    {N : ℕ} (hN : N ≠ 0) (M : ℕ) {s s' : ℝ} (hs : 0 ≤ s) (hs' : 0 ≤ s') (α : ℝ) :
    Integrable (fun ω : (ℕ → Θ) × (ℕ → ℝ) => typedIncrement[N, M, ν, f, α, s, s', ω])
      typesAndParameters[ν] :=
  (measurePreserving_prefix_prod_uniformParameters M).integrable_comp_of_integrable
    (g := fun ω : (Fin M → Θ) × (ℕ → ℝ) => familyIncrement[N, M, ν, f, ω.1, α, s, s', ω.2])
    ((integrable_prod_iff (measurable_familyIncrement hf N M α s s').aestronglyMeasurable).2
      ⟨ae_of_all _ fun τ => integrable_familyIncrement hf hB hN τ hs hs' α, .of_finite⟩)

/-- **Conditioning on the types in the increments.** The mean over the parameters of the sum of the
increments for random types is the mean over the types and the parameters of the sum of the
increments for given types. -/
theorem integral_typed_increments_eq (hf : ∀ θ, Measurable (f θ)) (hB : ∀ θ x, |f θ x| ≤ B)
    {N : ℕ} (hN : N ≠ 0) (M : ℕ) {s s' : ℝ} (hs : 0 ≤ s) (hs' : 0 ≤ s') (α : ℝ) :
    ∫ y, (typedMeanLogZ[N + 1, M, ν, f, s', y] - typedMeanLogZ[N, M, ν, f, s, y] - Real.log 2 +
      α * (typedMeanLogZ[N, M + 1, ν, f, s, y] - typedMeanLogZ[N, M, ν, f, s, y]))
        ∂uniformParameters[ℕ] =
      ∫ ω : (ℕ → Θ) × (ℕ → ℝ), typedIncrement[N, M, ν, f, α, s, s', ω] ∂typesAndParameters[ν] := by
  have hfm : Measurable (uncurry f) := measurable_from_prod_countable_right hf
  have hlin (a b d : (Fin M → Θ) → ℝ) : ∫ τ, (a τ - b τ - Real.log 2 + α * d τ)
      ∂(Measure.pi fun _ : Fin M => ν) = ∫ τ, a τ ∂(Measure.pi fun _ : Fin M => ν) -
        ∫ τ, b τ ∂(Measure.pi fun _ : Fin M => ν) - Real.log 2 +
          α * ∫ τ, d τ ∂(Measure.pi fun _ : Fin M => ν) := by
    rw [integral_add .of_finite .of_finite, integral_sub .of_finite .of_finite,
      integral_sub .of_finite .of_finite, integral_const_mul]
    simp only [integral_const, probReal_univ, one_smul]
  have hm := measurable_familyIncrement (ν := ν) hf N M α s s'
  rw [(measurePreserving_prefix_prod_uniformParameters M).integral_comp_of_aestronglyMeasurable
      (g := fun ω : (Fin M → Θ) × (ℕ → ℝ) => familyIncrement[N, M, ν, f, ω.1, α, s, s', ω.2])
      hm.aestronglyMeasurable,
    integral_prod _ ((integrable_prod_iff hm.aestronglyMeasurable).2
      ⟨ae_of_all _ fun τ => integrable_familyIncrement hf hB hN τ hs hs' α, .of_finite⟩),
    ← integral_integral_swap_of_finite (Measure.pi fun _ : Fin M => ν) fun τ =>
      integrable_familyIncrement hf hB hN τ hs hs' α]
  refine integral_congr_ae (ae_forall_abs_le_two_uniformParameters.mono fun y hy => ?_)
  have h1 : typedMeanLogZ[N + 1, M, ν, f, s', y] =
      ∫ τ : Fin M → Θ, familyMeanLogZ[N + 1, M, f, τ, s', y] ∂(Measure.pi fun _ => ν) := by
    simpa only [Nat.cast_add, Nat.cast_one] using
      typedMeanLogZ_eq_integral_familyMeanLogZ hfm hB (N := N + 1) N.succ_ne_zero M hs' hy
  exact (congrArg₂ (· + ·) (congrArg (· - Real.log 2) (congrArg₂ (· - ·) h1
    (typedMeanLogZ_eq_integral_familyMeanLogZ hfm hB hN M hs hy))) (congrArg (α * ·)
      (typedMeanLogZ_succ_sub_eq_integral_freshPatternMean hfm hB hN M hs hy))).trans
        (hlin _ _ _).symm

/-- **The lower bound for the mean increments of the free energy, for random types.** The increments
may be cut off at any level that is not below the variational value. -/
theorem eventually_le_integral_min_typedIncrement {ι : Type*} {l : Filter ι}
    {N M : ι → ℕ} (hN : Tendsto N l atTop) {α : ℝ}
    (hα : Tendsto (fun i => (M i : ℝ) / N i) l (𝓝 α)) (hf : ∀ θ, ContDiff ℝ 3 (f θ))
    (hfc : ∀ θ, HasCompactSupport (f θ)) {s s' : ι → ℝ} (hs : ∀ i, 0 ≤ s i)
    (hs' : ∀ i, 0 ≤ s' i) (hst : Tendsto s l atTop)
    (hMs : Tendsto (fun i => M i / s i ^ 4) l (𝓝 0))
    (hss : Tendsto (fun i => s' i ^ 2 - s i ^ 2) l (𝓝 0))
    (hsN : Tendsto (fun i => s i ^ 2 / ((N i : ℝ) + 1)) l (𝓝 0)) {c : ℝ}
    (hc : randomPerceptronParisiValue ν f α ≤ c) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in l, randomPerceptronParisiValue ν f α - ε ≤
      ∫ ω : (ℕ → Θ) × (ℕ → ℝ), min typedIncrement[N i, M i, ν, f, α, s i, s' i, ω] c
        ∂typesAndParameters[ν] := by
  classical
  -- the largest filter with these limits is countably generated
  wlog hl : l.IsCountablyGenerated generalizing l with H
  · have hlim := hN.prodMk (hα.prodMk (hst.prodMk (hMs.prodMk (hss.prodMk hsN))))
    have hc' := tendsto_comap (f := fun i => (N i, (M i : ℝ) / N i, s i, M i / s i ^ 4,
      s' i ^ 2 - s i ^ 2, s i ^ 2 / ((N i : ℝ) + 1)))
      (x := (atTop : Filter ℕ) ×ˢ 𝓝 α ×ˢ (atTop : Filter ℝ) ×ˢ 𝓝 0 ×ˢ 𝓝 0 ×ˢ 𝓝 0)
    simp only [tendsto_prod_iff'] at hc'
    exact (H hc'.1 hc'.2.1 hc'.2.2.1 hc'.2.2.2.1 hc'.2.2.2.2.1 hc'.2.2.2.2.2
      inferInstance).filter_mono (tendsto_iff_comap.1 hlim)
  rcases l.eq_or_neBot with rfl | _
  · exact eventually_bot
  have hα0 : 0 ≤ α := ge_of_tendsto' hα fun i => by positivity
  have hfm (θ : Θ) := (hf θ).continuous.measurable
  obtain ⟨B, hB⟩ := HasCompactSupport.exists_forall_norm_le hfc fun θ => (hf θ).continuous
  obtain ⟨C, hC⟩ := exists_forall_neg_le_familyIncrement (ν := ν) hf hfc
    (add_nonneg hα0 zero_le_one) hα0
  have hint (i : ι) (hi : N i ≠ 0) :=
    (integrable_typedIncrement (ν := ν) hfm hB hi (M i) (hs i) (hs' i) α).inf (integrable_const c)
  have h := eventually_sub_le_integral_of_ae_forall_eventually
    (μ := Measure.infinitePi fun _ : ℕ => ν) (l := l) (m := min (-C) c)
    (P := randomPerceptronParisiValue ν f α)
    (A := fun i τ => ∫ y, min typedIncrement[N i, M i, ν, f, α, s i, s' i, (τ, y)] c
      ∂uniformParameters[ℕ])
    ((hN.eventually_ne_atTop 0).mono fun i hi => (hint i hi).integral_prod_left) ?_
    ((ae_forall_tendsto_card_filter_div ν hN hα).mono fun τ hτ δ hδ =>
      eventually_le_integral_min_familyIncrement (ν := ν) hN hα hf hfc hτ hs hs' hst hMs hss hsN hc
        hδ) hε
  · filter_upwards [h, hN.eventually_ne_atTop 0] with i hi hNi
    exact hi.trans_eq (integral_prod _ (hint i hNi)).symm
  · filter_upwards [hN.eventually_ne_atTop 0, hα.eventually_le_const (lt_add_one α),
      hss.abs.eventually_le_const (u := 1) (by simp), hsN.eventually_le_const one_pos]
      with i h1 h2 h3 h4
    refine .of_forall fun τ => ?_
    have hle := integral_mono_ae (integrable_const (min (-C) c))
      ((integrable_familyIncrement (ν := ν) hfm hB h1 (fun b : Fin (M i) => τ b) (hs i) (hs' i)
        α).inf (integrable_const c))
      (ae_forall_abs_le_two_uniformParameters.mono fun y hy => min_le_min_right c
        (hC _ _ h1 h2 _ _ _ (hs i) (hs' i) h3 h4 y hy))
    rwa [integral_const, probReal_univ, one_smul] at hle

/-- The mean of the sum of two increments, one of which is multiplied by `α`, in terms of the means
of the functions. The first increment is one in the number `n` of spins, for functions from which
`n c` is subtracted. -/
private theorem integral_sub_add_mul_integral_sub_eq {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {u v w : Ω → ℝ} (hu : Integrable u μ)
    (hv : Integrable v μ) (hw : Integrable w μ) (α c : ℝ) (n : ℕ) :
    (∫ y, v y ∂μ - ((n + 1 : ℕ) : ℝ) * c) - (∫ y, u y ∂μ - n * c) +
      α * ((∫ y, w y ∂μ - n * c) - (∫ y, u y ∂μ - n * c)) =
        ∫ y, (v y - u y - c + α * (w y - u y)) ∂μ := by
  rw [integral_add (by fun_prop) (by fun_prop), integral_sub (by fun_prop) (by fun_prop),
    integral_sub hv hu]
  rw [integral_const_mul, integral_sub hw hu]
  simp only [integral_const, probReal_univ, one_smul]
  push_cast
  ring

/-- The conditions of `eventually_le_integral_min_typedIncrement` on the strength of the
perturbation, along the pairs `(n, m)` with `n → ∞` and `m / n → α`. -/
theorem tendsto_perturbation_strength_comap {s : ℕ → ℝ} (α : ℝ)
    (hs4 : Tendsto (fun n : ℕ => (n : ℝ) / s n ^ 4) atTop (𝓝 0))
    (hs2 : Tendsto (fun n => s (n + 1) ^ 2 - s n ^ 2) atTop (𝓝 0)) {l : Filter (ℕ × ℕ)}
    (hl : l = comap (fun p : ℕ × ℕ => (p.1, (p.2 : ℝ) / p.1)) (atTop ×ˢ 𝓝 α)) :
    Tendsto (fun p : ℕ × ℕ => (p.2 : ℝ) / s p.1 ^ 4) l (𝓝 0) ∧
      Tendsto (fun p : ℕ × ℕ => s p.1 ^ 2 / ((p.1 : ℝ) + 1)) l (𝓝 0) := by
  obtain ⟨h1, h2⟩ := tendsto_prod_iff'.1 (hl ▸ tendsto_comap : Tendsto _ l _)
  refine ⟨Tendsto.congr' ((h1.eventually_ne_atTop 0).mono fun p hp => ?_)
    (by simpa using h2.mul (hs4.comp h1)), ?_⟩
  · exact div_mul_div_cancel₀ (Nat.cast_ne_zero.2 hp)
  · exact ((tendsto_add_sub_and_div_natCast_add (u := fun n => s n ^ 2) hs2 1).2.comp h1).congr
      fun p => by simp

/-- **The averaged free energy as a function of two integers.** Let `F n m` be the mean of
`log ∑ exp`, over the parameters of the perturbation, for `n` spins and `m` patterns with random
types, minus `n log 2`. The strength `s n` of the perturbation tends to infinity faster than
`n ^ (1 / 4)`, and the increments of `s n ^ 2` tend to `0`. Then the increments of `F` in `m` are
bounded, the sum of the increment in `n` and of `α` times the one in `m` is the mean of the
increment of the free energy, it is asymptotically at least the variational value along
`m / n → α`, and `F n m` exceeds the mean free energy of the unperturbed model by at most
`s n ^ 2`. -/
theorem exists_averaged_free_energy (hf : ∀ θ, ContDiff ℝ 3 (f θ))
    (hfc : ∀ θ, HasCompactSupport (f θ)) (α : ℝ) {s : ℕ → ℝ} (hs0 : ∀ n, 0 ≤ s n)
    (hst : Tendsto s atTop atTop) (hs4 : Tendsto (fun n : ℕ => (n : ℝ) / s n ^ 4) atTop (𝓝 0))
    (hs2 : Tendsto (fun n => s (n + 1) ^ 2 - s n ^ 2) atTop (𝓝 0)) :
    ∃ (F : ℕ → ℕ → ℝ) (B : ℝ), (∀ n m, |F n (m + 1) - F n m| ≤ B) ∧
      (∀ n ≠ 0, ∀ m, F (n + 1) m - F n m + α * (F n (m + 1) - F n m) =
        ∫ ω : (ℕ → Θ) × (ℕ → ℝ), typedIncrement[n, m, ν, f, α, s n, s (n + 1), ω]
          ∂typesAndParameters[ν]) ∧
      (∀ ε > 0, ∀ᶠ p in comap (fun p : ℕ × ℕ => (p.1, (p.2 : ℝ) / p.1)) (atTop ×ˢ 𝓝 α),
        randomPerceptronParisiValue ν f α - ε ≤
          F (p.1 + 1) p.2 - F p.1 p.2 + α * (F p.1 (p.2 + 1) - F p.1 p.2)) ∧
      ∀ n ≠ 0, ∀ m, F n m ≤ ∫ x, isingPatternFreeEnergy typedEnergy[n, f] x
        ∂(Measure.pi fun _ : Fin m => typedPatternLaw[ν, n]) + s n ^ 2 := by
  have hfm (θ : Θ) := (hf θ).continuous.measurable
  have hfu : Measurable (uncurry f) := measurable_from_prod_countable_right hfm
  obtain ⟨B, hB0, hB⟩ := Finite.exists_ge_forall_forall_le (c := (0 : ℝ))
    (g := fun θ x => |f θ x|) fun θ => (hfc θ).exists_bound_of_continuous (hf θ).continuous
  obtain ⟨U, hU⟩ : ∃ U : ℕ → ℕ → (ℕ → ℝ) → ℝ, ∀ n m y,
      U n m y = typedMeanLogZ[n, m, ν, f, s n, y] := ⟨_, fun _ _ _ => rfl⟩
  have hUi {n : ℕ} (hn : n ≠ 0) (m : ℕ) :=
    integrable_typedMeanLogZ_and_integral_le (ν := ν) hfu hB hn m (hs0 n)
  have hUp {n : ℕ} (hn : n ≠ 0) (m : ℕ) :=
    abs_integral_typedMeanLogZ_succ_sub_le (ν := ν) hfu hB hn m (hs0 n)
  have heq {n : ℕ} (hn : n ≠ 0) (m : ℕ) :=
    integral_typed_increments_eq (ν := ν) hfm hB hn m (hs0 n) (hs0 (n + 1)) α
  simp only [← hU] at hUi hUp heq
  have hΔ {n : ℕ} (hn : n ≠ 0) (m : ℕ) := (integral_sub_add_mul_integral_sub_eq (hUi hn m).1
    (hUi n.succ_ne_zero m).1 (hUi hn (m + 1)).1 α (Real.log 2) n).trans (heq hn m)
  refine ⟨fun n m => if n = 0 then 0 else ∫ y, U n m y ∂uniformParameters[ℕ] - n * Real.log 2, B,
    fun n m => ?_, fun n hn m => ?_, fun ε hε => ?_, fun n hn m => ?_⟩
  · by_cases hn : n = 0
    · simpa [hn] using hB0
    · simpa [hn] using hUp hn m
  · simp only [ite_eq_right hn, ite_eq_right n.succ_ne_zero]
    exact hΔ hn m
  · set l : Filter (ℕ × ℕ) := comap (fun p : ℕ × ℕ => (p.1, (p.2 : ℝ) / p.1)) (atTop ×ˢ 𝓝 α) with hl
    obtain ⟨h1, h2⟩ := tendsto_prod_iff'.1 (hl ▸ tendsto_comap : Tendsto _ l _)
    obtain ⟨h3, h4⟩ := tendsto_perturbation_strength_comap α hs4 hs2 hl
    filter_upwards [eventually_le_integral_min_typedIncrement (ν := ν) h1 h2 hf hfc
      (fun p => hs0 p.1) (fun p => hs0 (p.1 + 1)) (hst.comp h1) h3 (hs2.comp h1) h4 le_rfl hε,
      h1.eventually_ne_atTop 0] with p hp hp0
    simp only [ite_eq_right hp0, ite_eq_right p.1.succ_ne_zero]
    have hi := integrable_typedIncrement (ν := ν) hfm hB hp0 p.2 (hs0 p.1) (hs0 (p.1 + 1)) α
    exact (hp.trans (integral_mono (hi.inf (integrable_const _)) hi fun _ => min_le_left _ _)
      ).trans_eq (hΔ hp0 p.2).symm
  · simp only [ite_eq_right hn]
    rw [integral_isingPatternFreeEnergy_eq (measurable_typedEnergy hfu) fun _ _ => hB _ _]
    linarith [(hUi hn m).2]

/-- **The lower bound for a finite family of smooth activations.** Let every pattern have an
independent type with the law `ν` on a finite space, and the activation `f θ` if its type is `θ`. If
`M / N → α`, then the mean free energy per spin is eventually at least
`randomPerceptronParisiValue ν f α - ε`. -/
theorem eventually_le_integral_isingPatternFreeEnergy_of_contDiff (hf : ∀ θ, ContDiff ℝ 3 (f θ))
    (hfc : ∀ θ, HasCompactSupport (f θ)) {α : ℝ} {M : ℕ → ℕ}
    (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, randomPerceptronParisiValue ν f α - ε ≤
      (N : ℝ)⁻¹ * ∫ x, isingPatternFreeEnergy typedEnergy[N, f] x
        ∂(Measure.pi fun _ : Fin (M N) => typedPatternLaw[ν, N]) := by
  have hα := nonneg_of_tendsto_natCast_div hM
  obtain ⟨s, hs0, hst, hs4, hs2⟩ := exists_tendsto_atTop_and_tendsto_sq_sub_sq
  obtain ⟨F, B, hFB, -, hF, hFs⟩ := exists_averaged_free_energy (ν := ν) hf hfc α hs0 hst
    (squeeze_zero (fun n => by have := hs0 n; positivity) (fun n => by
      have := hs0 n
      gcongr
      linarith) hs4) hs2
  have hpair : Tendsto (fun N => (N, M N))
      atTop (comap (fun p : ℕ × ℕ => (p.1, (p.2 : ℝ) / p.1)) (atTop ×ˢ 𝓝 α)) :=
    tendsto_comap_iff.2 (tendsto_id.prodMk hM)
  filter_upwards [hpair.eventually (Eventually.sub_le_inv_mul_of_le_add_mul hα rfl hFB 0
      (hF _ (by positivity : 0 < ε / 3)) (by positivity : 0 < ε / 3)), eventually_ne_atTop 0,
    (Tendsto.div_natCast_of_tendsto_sub (u := fun N => s N ^ 2) hs2).eventually_le_const
      (by positivity : 0 < ε / 3)] with N hN hN0 hs
  have h4 := mul_le_mul_of_nonneg_left (hFs N hN0 (M N)) (inv_nonneg.2 (Nat.cast_nonneg (α := ℝ) N))
  rw [mul_add, inv_mul_eq_div _ (s N ^ 2)] at h4
  linarith

end SpinGlasses
