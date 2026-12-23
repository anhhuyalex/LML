/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Analysis.Cesaro
public import LeanMachineLearning.ForMathlib.Analysis.TwoParameterGrowth
public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.FiniteProduct
public import LeanMachineLearning.ForMathlib.Probability.StrongLawMixture
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.FamilyIncrements

/-!
# The lower bound for patterns with random activations from a finite family

Every pattern of the Ising perceptron has an independent random type `θ` with the law `ν` on a
finite space, and the activation `f θ`, which is smooth with compact support. If `M / N → α`, then
the mean free energy per spin is asymptotically at least the variational value
`randomPerceptronParisiValue ν f α`.

For almost every sequence of types the proportions of the types converge, so the lower bound of
`FamilyIncrements.lean` for the increments applies to the first `M` types. It passes to the mean
over the types, because the increments have a uniform lower bound
(`MeasureTheory.eventually_sub_le_integral_of_forall_seq`). The mean of the increment for one fresh
pattern is the increment of the mean free energy in `M`. So the bound passes from the increments to
the free energy by the lemma on functions of two integers
(`Filter.Eventually.sub_le_inv_mul_of_le_add_mul`).

## Main results

* `SpinGlasses.eventually_le_integral_typed_increments`: the lower bound for the mean increments.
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
          ∂(Measure.pi fun _ : Fin M => typedPatternLaw[ν, N]) + s ^ 2 :=
  integrable_and_integral_perturbed_free_energy_le (Nat.pos_of_ne_zero hN) hs
    (integrable_sum_pattern_of_abs_le (measurable_typedEnergy hf) (fun _ _ => hB _ _) M)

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

/-- **Conditioning on the types in the increments.** The mean over the parameters of the sum of the
increments is the mean over the types of the first `M` patterns of the mean increments for given
types. -/
theorem integral_typed_increments_eq (hf : ∀ θ, Measurable (f θ)) (hB : ∀ θ x, |f θ x| ≤ B)
    {N : ℕ} (hN : N ≠ 0) (M : ℕ) {s s' : ℝ} (hs : 0 ≤ s) (hs' : 0 ≤ s') (α : ℝ) :
    ∫ y, (typedMeanLogZ[N + 1, M, ν, f, s', y] - typedMeanLogZ[N, M, ν, f, s, y] - Real.log 2 +
      α * (typedMeanLogZ[N, M + 1, ν, f, s, y] - typedMeanLogZ[N, M, ν, f, s, y]))
        ∂uniformParameters[ℕ] =
      ∫ τ : Fin M → Θ, ∫ y, (familyMeanLogZ[N + 1, M, f, τ, s', y] -
        familyMeanLogZ[N, M, f, τ, s, y] - Real.log 2 +
          α * freshPatternMean[N, M, ν, f, τ, s, y]) ∂uniformParameters[ℕ]
            ∂(Measure.pi fun _ => ν) := by
  have hfm : Measurable (uncurry f) := measurable_from_prod_countable_right hf
  have hlin (a b d : (Fin M → Θ) → ℝ) : ∫ τ, (a τ - b τ - Real.log 2 + α * d τ)
      ∂(Measure.pi fun _ : Fin M => ν) = ∫ τ, a τ ∂(Measure.pi fun _ : Fin M => ν) -
        ∫ τ, b τ ∂(Measure.pi fun _ : Fin M => ν) - Real.log 2 +
          α * ∫ τ, d τ ∂(Measure.pi fun _ : Fin M => ν) := by
    rw [integral_add .of_finite .of_finite, integral_sub .of_finite .of_finite,
      integral_sub .of_finite .of_finite, integral_const_mul, integral_const, probReal_univ,
      one_smul]
  rw [← integral_integral_swap_of_finite (Measure.pi fun _ : Fin M => ν) fun τ =>
    integrable_family_increments hf hB hN τ hs hs' α]
  refine integral_congr_ae (ae_forall_abs_le_two_uniformParameters.mono fun y hy => ?_)
  have h1 : typedMeanLogZ[N + 1, M, ν, f, s', y] =
      ∫ τ : Fin M → Θ, familyMeanLogZ[N + 1, M, f, τ, s', y] ∂(Measure.pi fun _ => ν) := by
    simpa only [Nat.cast_add, Nat.cast_one] using
      typedMeanLogZ_eq_integral_familyMeanLogZ hfm hB (N := N + 1) N.succ_ne_zero M hs' hy
  exact (congrArg₂ (· + ·) (congrArg (· - Real.log 2) (congrArg₂ (· - ·) h1
    (typedMeanLogZ_eq_integral_familyMeanLogZ hfm hB hN M hs hy))) (congrArg (α * ·)
      (typedMeanLogZ_succ_sub_eq_integral_freshPatternMean hfm hB hN M hs hy))).trans
        (hlin _ _ _).symm

/-- **The lower bound for the mean increments of the free energy, for random types.** -/
theorem eventually_le_integral_typed_increments {ι : Type*} {l : Filter ι}
    [l.IsCountablyGenerated] {N M : ι → ℕ} (hN : Tendsto N l atTop) {α : ℝ}
    (hα : Tendsto (fun i => (M i : ℝ) / N i) l (𝓝 α)) (hf : ∀ θ, ContDiff ℝ 3 (f θ))
    (hfc : ∀ θ, HasCompactSupport (f θ)) {s s' : ι → ℝ} (hs : ∀ i, 0 ≤ s i)
    (hs' : ∀ i, 0 ≤ s' i) (hst : Tendsto s l atTop)
    (hMs : Tendsto (fun i => M i / s i ^ 4) l (𝓝 0))
    (hss : Tendsto (fun i => s' i ^ 2 - s i ^ 2) l (𝓝 0))
    (hsN : Tendsto (fun i => s i ^ 2 / ((N i : ℝ) + 1)) l (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in l, randomPerceptronParisiValue ν f α - ε ≤
      ∫ y, (typedMeanLogZ[N i + 1, M i, ν, f, s' i, y] - typedMeanLogZ[N i, M i, ν, f, s i, y] -
        Real.log 2 + α * (typedMeanLogZ[N i, M i + 1, ν, f, s i, y] -
          typedMeanLogZ[N i, M i, ν, f, s i, y])) ∂uniformParameters[ℕ] := by
  classical
  rcases l.eq_or_neBot with rfl | _
  · exact eventually_bot
  have hα0 : 0 ≤ α := ge_of_tendsto' hα fun i => by positivity
  have hfm (θ : Θ) := (hf θ).continuous.measurable
  obtain ⟨B, hB⟩ := Finite.exists_forall_forall_le (g := fun θ x => |f θ x|) fun θ =>
    (hfc θ).exists_bound_of_continuous (hf θ).continuous
  obtain ⟨C, hC⟩ := exists_forall_neg_le_family_increments (ν := ν) hf hfc
    (add_nonneg hα0 zero_le_one) hα0
  have hpre (M : ℕ) := Measure.measurePreserving_prefixMap ν M
  have h := eventually_sub_le_integral_of_ae_forall_eventually
    (μ := Measure.infinitePi fun _ : ℕ => ν) (l := l) (m := -C)
    (P := randomPerceptronParisiValue ν f α)
    (A := fun i τ => ∫ y, (familyMeanLogZ[N i + 1, M i, f, fun b : Fin (M i) => τ b, s' i, y] -
      familyMeanLogZ[N i, M i, f, fun b : Fin (M i) => τ b, s i, y] - Real.log 2 +
        α * freshPatternMean[N i, M i, ν, f, fun b : Fin (M i) => τ b, s i, y])
          ∂uniformParameters[ℕ])
    (.of_forall fun i => (hpre (M i)).integrable_comp_of_integrable
      (g := fun τ : Fin (M i) → Θ => ∫ y, (familyMeanLogZ[N i + 1, M i, f, τ, s' i, y] -
        familyMeanLogZ[N i, M i, f, τ, s i, y] - Real.log 2 +
          α * freshPatternMean[N i, M i, ν, f, τ, s i, y]) ∂uniformParameters[ℕ]) .of_finite) ?_
    ((ae_forall_tendsto_card_filter_div ν hN hα).mono fun τ hτ δ hδ =>
      eventually_le_integral_family_increments (ν := ν) hN hα hf hfc hτ hs hs' hst hMs hss hsN hδ)
    hε
  · filter_upwards [h, hN.eventually_ne_atTop 0] with i hi hNi
    rw [integral_typed_increments_eq hfm hB hNi (M i) (hs i) (hs' i) α]
    refine hi.trans_eq ?_
    rw [← (hpre (M i)).map_eq, integral_map (hpre (M i)).measurable.aemeasurable
      (measurable_of_finite _).aestronglyMeasurable]
  · filter_upwards [hN.eventually_ne_atTop 0, hα.eventually_le_const (lt_add_one α),
      hss.abs.eventually_le_const (u := 1) (by simp), hsN.eventually_le_const one_pos]
      with i h1 h2 h3 h4
    refine .of_forall fun τ => ?_
    simpa using integral_mono_ae (integrable_const (-C))
      (integrable_family_increments (ν := ν) hfm hB h1 (fun b : Fin (M i) => τ b) (hs i) (hs' i) α)
      (ae_forall_abs_le_two_uniformParameters.mono fun y hy =>
        hC _ _ h1 h2 _ _ _ (hs i) (hs' i) h3 h4 y hy)

/-- **The lower bound for the increments near the ray `M / N = α`.** For suitable strengths `s N` of
the perturbation, the lower bound holds for all large `N` and `M` with `M / N` close to `α`. -/
theorem exists_perturbation_eventually_le_integral_typed_increments
    (hf : ∀ θ, ContDiff ℝ 3 (f θ)) (hfc : ∀ θ, HasCompactSupport (f θ)) (α : ℝ) :
    ∃ s : ℕ → ℝ, (∀ N, 0 ≤ s N) ∧ Tendsto (fun N : ℕ => s N ^ 2 / N) atTop (𝓝 0) ∧
      ∀ ε > 0, ∀ᶠ p : ℕ × ℕ in comap (fun p : ℕ × ℕ => (p.1, (p.2 : ℝ) / p.1)) (atTop ×ˢ 𝓝 α),
        randomPerceptronParisiValue ν f α - ε ≤
          ∫ y, (typedMeanLogZ[p.1 + 1, p.2, ν, f, s (p.1 + 1), y] -
            typedMeanLogZ[p.1, p.2, ν, f, s p.1, y] - Real.log 2 +
              α * (typedMeanLogZ[p.1, p.2 + 1, ν, f, s p.1, y] -
                typedMeanLogZ[p.1, p.2, ν, f, s p.1, y])) ∂uniformParameters[ℕ] := by
  obtain ⟨s, hs0, hst, hs4, hs2⟩ := exists_tendsto_atTop_and_tendsto_sq_sub_sq
  have hsN : Tendsto (fun N : ℕ => s N ^ 2 / N) atTop (𝓝 0) :=
    Tendsto.div_natCast_of_tendsto_sub (u := fun N => s N ^ 2) hs2
  refine ⟨s, hs0, hsN, fun ε hε => ?_⟩
  set l : Filter (ℕ × ℕ) := comap (fun p : ℕ × ℕ => (p.1, (p.2 : ℝ) / p.1)) (atTop ×ˢ 𝓝 α) with hl
  obtain ⟨h1, h2⟩ := tendsto_prod_iff'.1 (hl ▸ tendsto_comap : Tendsto _ l _)
  have hM4 : Tendsto (fun p : ℕ × ℕ => (p.2 : ℝ) / s p.1 ^ 4) l (𝓝 0) := by
    refine squeeze_zero' (.of_forall fun p => by have := hs0 p.1; positivity)
      ((h1.eventually_ne_atTop 0).mono fun p hp => ?_) (by simpa using h2.mul (hs4.comp h1))
    have hp0 : (0 : ℝ) < p.1 := Nat.cast_pos.2 (Nat.pos_of_ne_zero hp)
    have h4 := pow_nonneg (hs0 p.1) 4
    rw [← mul_div_assoc, div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_right ((le_div_iff₀ hp0).2 ?_) h4
    nlinarith [(p.2.cast_nonneg : (0 : ℝ) ≤ p.2)]
  refine eventually_le_integral_typed_increments h1 h2 hf hfc (fun p => hs0 p.1)
    (fun p => hs0 (p.1 + 1)) (hst.comp h1) hM4 (hs2.comp h1)
    (squeeze_zero' (.of_forall fun p => by positivity)
      ((h1.eventually_ne_atTop 0).mono fun p hp => ?_) (hsN.comp h1)) hε
  have hp0 : (0 : ℝ) < p.1 := Nat.cast_pos.2 (Nat.pos_of_ne_zero hp)
  simp only [comp_apply]
  gcongr
  linarith

/-- **The lower bound for a finite family of smooth activations.** Let every pattern have an
independent type with the law `ν` on a finite space, and the activation `f θ` if its type is `θ`. If
`M / N → α`, then the mean free energy per spin is eventually at least
`randomPerceptronParisiValue ν f α - ε`. -/
theorem eventually_le_integral_isingPatternFreeEnergy_of_contDiff (hf : ∀ θ, ContDiff ℝ 3 (f θ))
    (hfc : ∀ θ, HasCompactSupport (f θ)) {α : ℝ} (hα : 0 ≤ α) {M : ℕ → ℕ}
    (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, randomPerceptronParisiValue ν f α - ε ≤
      (N : ℝ)⁻¹ * ∫ x, isingPatternFreeEnergy typedEnergy[N, f] x
        ∂(Measure.pi fun _ : Fin (M N) => typedPatternLaw[ν, N]) := by
  have hfm : Measurable (uncurry f) :=
    measurable_from_prod_countable_right fun θ => (hf θ).continuous.measurable
  obtain ⟨B, hB⟩ := Finite.exists_forall_forall_le (g := fun θ x => |f θ x|) fun θ =>
    (hfc θ).exists_bound_of_continuous (hf θ).continuous
  obtain ⟨s, hs0, hsN, key⟩ :=
    exists_perturbation_eventually_le_integral_typed_increments (ν := ν) hf hfc α
  obtain ⟨U, hU⟩ : ∃ U : ℕ → ℕ → (ℕ → ℝ) → ℝ, ∀ n m y,
      U n m y = typedMeanLogZ[n, m, ν, f, s n, y] := ⟨_, fun _ _ _ => rfl⟩
  have hUi {n : ℕ} (hn : n ≠ 0) (m : ℕ) :=
    integrable_typedMeanLogZ_and_integral_le (ν := ν) hfm hB hn m (hs0 n)
  have hUp {n : ℕ} (hn : n ≠ 0) (m : ℕ) :=
    abs_integral_typedMeanLogZ_succ_sub_le (ν := ν) hfm hB hn m (hs0 n)
  have hcast (n m : ℕ) (y : ℕ → ℝ) :
      U (n + 1) m y = typedMeanLogZ[n + 1, m, ν, f, s (n + 1), y] := by
    simpa only [Nat.cast_add, Nat.cast_one] using hU (n + 1) m y
  simp only [← hU, ← hcast] at hUi hUp key
  have h1 : Tendsto Prod.fst (comap (fun p : ℕ × ℕ => (p.1, (p.2 : ℝ) / p.1)) (atTop ×ˢ 𝓝 α))
      atTop := (tendsto_prod_iff'.1 tendsto_comap).1
  -- the averaged free energy
  let F (n m : ℕ) : ℝ := if n = 0 then 0 else
    ∫ y, U n m y ∂uniformParameters[ℕ] - n * Real.log 2
  have hF := Eventually.sub_le_inv_mul_of_le_add_mul (F := F) (B := max B 0)
    (P := randomPerceptronParisiValue ν f α - ε / 3) hα rfl (fun n m => ?_) ?_
    (by positivity : 0 < ε / 3)
  · filter_upwards [(tendsto_comap_iff.2 (tendsto_id.prodMk hM) :
      Tendsto (fun N => (N, M N)) atTop _).eventually hF, eventually_ne_atTop 0,
      hsN.eventually_le_const (by positivity : 0 < ε / 3)] with N hN hN0 hs
    simp only [F, ite_eq_right hN0] at hN
    have h3 : ∫ y, U N (M N) y ∂uniformParameters[ℕ] - N * Real.log 2 ≤
        ∫ x, isingPatternFreeEnergy typedEnergy[N, f] x
          ∂(Measure.pi fun _ : Fin (M N) => typedPatternLaw[ν, N]) + s N ^ 2 := by
      rw [integral_isingPatternFreeEnergy_eq (measurable_typedEnergy hfm) fun _ _ => hB _ _]
      linarith [(hUi hN0 (M N)).2]
    have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ (N : ℝ)⁻¹)
    rw [mul_add, inv_mul_eq_div _ (s N ^ 2)] at h4
    linarith
  · by_cases hn : n = 0
    · simp [F, hn]
    · simpa [F, hn] using .inl (hUp hn m)
  · filter_upwards [key (ε / 3) (by positivity), h1.eventually_ne_atTop 0] with p hp hp0
    refine hp.trans_eq ?_
    have i1 := (hUi p.1.succ_ne_zero p.2).1
    have i2 := (hUi hp0 p.2).1
    have i3 := (hUi hp0 (p.2 + 1)).1
    rw [integral_add (by fun_prop) (by fun_prop), integral_sub (by fun_prop) (by fun_prop),
      integral_sub i1 i2, integral_const_mul, integral_sub i3 i2]
    simp only [F, ite_eq_right hp0, ite_eq_right p.1.succ_ne_zero, integral_const, probReal_univ,
      one_smul]
    push_cast
    ring

end SpinGlasses
