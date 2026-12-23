/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.FamilyRestoredCovariance
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.RandomActivationFreeEnergy
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.RandomActivationValue

/-!
# The increments of the free energy for a finite family of activations

The pattern `b` of an Ising perceptron with `M` patterns has the activation `f (τ b)`, where `f` is
a finite family of smooth functions with compact support. Let `M / N → α`, and let the proportion of
the patterns of type `t` converge to `ν {t}`, for a probability measure `ν` on the types. Consider
the increment of the mean of `log ∑ exp` for one more spin, plus `α` times the increment for one
more pattern whose type has the law `ν`. This sum is asymptotically at least the variational value
`randomPerceptronParisiValue ν f α` plus `log 2`, for good parameters of the perturbation.

## Main results

* `SpinGlasses.exists_good_parameters_frequently_le_family_increments`: the lower bound for the sum
  of the two increments at good parameters.
* `SpinGlasses.eventually_le_integral_family_increments`: the lower bound for the mean over the
  parameters.

## References

* OpenAI, *The free energy of the Ising random perceptron*, 2026, Propositions 7.2 and 7.3 for one
  activation function.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Function Topology Set
open scoped Matrix NNReal

namespace SpinGlasses

open scoped IsingPerturbation

variable {Θ : Type*} {f : Θ → ℝ → ℝ}

/-- The energy of `σ` in the perceptron with the patterns `z.1` and the perturbation `z.2`, if the
pattern `a` has the activation `f (τ a)`. -/
scoped notation "familyEnergy[" N ", " f ", " τ ", " s ", " y ", " σ ", " z "]" =>
  ∑ a, f (τ a) patternField[N, σ, Prod.fst z a] + perturbation[N, s, y, σ, Prod.snd z]

/-- The mean of `log ∑ exp` for the types `τ` of the patterns. -/
scoped notation "familyMeanLogZ[" N ", " M ", " f ", " τ ", " s ", " y "]" =>
  ∫ z, Real.log (∑ σ : Fin N → ℤˣ, Real.exp familyEnergy[N, f, τ, s, y, σ, z])
    ∂(Measure.prod patternLaw[M, N] tensorField[N])

/-- The mean free energy of one more pattern whose type has the law `ν`, if the present patterns
have the types `τ`. -/
scoped notation "freshPatternMean[" N ", " M ", " ν ", " f ", " τ ", " s ", " y "]" =>
  ∫ z, ∫ x, Real.log (∫ σ, Real.exp (typedEnergy[N, f] σ x) ∂(Measure.tilted Measure.count
    fun σ : Fin N → ℤˣ => familyEnergy[N, f, τ, s, y, σ, z])) ∂typedPatternLaw[ν, N]
      ∂(Measure.prod patternLaw[M, N] tensorField[N])

variable [MeasurableSpace Θ] {ν : Measure Θ} [IsProbabilityMeasure ν]

/-- The mean free energy of one more pattern is at most `sup |f|` in absolute value. -/
theorem abs_freshPatternMean_le {B : ℝ} (hB : ∀ θ x, |f θ x| ≤ B) {N M : ℕ} (τ : Fin M → Θ)
    (s : ℝ) (y : ℕ → ℝ) : |freshPatternMean[N, M, ν, f, τ, s, y]| ≤ B :=
  abs_integral_integral_le_of_forall_abs_le _ (fun _ => typedPatternLaw[ν, N]) _ fun _ _ =>
    abs_log_integral_exp_le_of_ae_abs_le (measurable_of_finite _).aemeasurable
      (ae_of_all _ fun _ => hB _ _)

variable [Finite Θ] [MeasurableSingletonClass Θ]

omit [IsProbabilityMeasure ν] in
/-- The mean free energy of one more pattern is a measurable function of the parameters. -/
theorem measurable_freshPatternMean (hf : ∀ θ, Measurable (f θ)) {N M : ℕ} (τ : Fin M → Θ)
    (s : ℝ) : Measurable fun y : ℕ → ℝ => freshPatternMean[N, M, ν, f, τ, s, y] := by
  have hE (σ : Fin N → ℤˣ) : Measurable
      fun q : (ℕ → ℝ) × (Fin M → Fin N → ℝ) × (∀ q : ℕ, (Fin (q + 1) → Fin N) → ℝ) =>
        familyEnergy[N, f, τ, s, q.1, σ, q.2] := by
    refine Measurable.add (by fun_prop) (Measurable.tsum fun r => ?_)
    simp only [dotProduct, Pi.smul_apply, smul_eq_mul]
    fun_prop
  have hm := measurable_log_integral_exp_of_measurable_measure (measurable_count_tilted _ hE)
    (u := fun (σ : Fin N → ℤˣ) (x : Θ × (Fin N → ℝ)) => typedEnergy[N, f] σ x)
    (measurable_from_prod_countable_right fun σ =>
      measurable_typedEnergy (measurable_from_prod_countable_right hf) σ)
  exact (hm.stronglyMeasurable.integral_prod_right'
    (ν := typedPatternLaw[ν, N])).integral_prod_right'.measurable

omit [Finite Θ] [MeasurableSpace Θ] [MeasurableSingletonClass Θ] in
/-- The mean of `log ∑ exp` is an integrable function of the parameters. -/
theorem integrable_familyMeanLogZ (hf : ∀ θ, Measurable (f θ)) {B : ℝ}
    (hB : ∀ θ x, |f θ x| ≤ B) {N : ℕ} (hN : N ≠ 0) {M : ℕ} (τ : Fin M → Θ) {s : ℝ} (hs : 0 ≤ s) :
    Integrable (fun y => familyMeanLogZ[N, M, f, τ, s, y]) uniformParameters[ℕ] :=
  (integrable_and_integral_perturbed_free_energy_le (P := patternLaw[M, N])
    (H := fun x σ => ∑ a, f (τ a) patternField[N, σ, x a]) (Nat.pos_of_ne_zero hN) hs fun σ =>
      integrable_finsetSum _ fun a _ => .of_bound
        ((hf (τ a)).comp (by fun_prop)).aestronglyMeasurable B (ae_of_all _ fun x => hB _ _)).1

/-- **The increments of the free energy at good parameters, for a finite family of activations.** -/
theorem exists_good_parameters_frequently_le_family_increments [DecidableEq Θ] {N M : ℕ → ℕ}
    (hN0 : ∀ i, N i ≠ 0) (hN : Tendsto N atTop atTop) {α : ℝ}
    (hα : Tendsto (fun i => (M i : ℝ) / N i) atTop (𝓝 α)) (hf : ∀ θ, ContDiff ℝ 3 (f θ))
    (hfc : ∀ θ, HasCompactSupport (f θ)) {τ : ∀ i, Fin (M i) → Θ}
    (hτ : ∀ t, Tendsto (fun i => ((Finset.univ.filter fun b => τ i b = t).card : ℝ) / N i) atTop
      (𝓝 (α * ν.real {t}))) {s s' : ℕ → ℝ} (hs : ∀ i, 0 ≤ s i)
    (hs' : ∀ i, 0 ≤ s' i) (hst : Tendsto s atTop atTop)
    (hMs : Tendsto (fun i => M i / s i ^ 4) atTop (𝓝 0))
    (hss : Tendsto (fun i => s' i ^ 2 - s i ^ 2) atTop (𝓝 0))
    (hsN : Tendsto (fun i => s i ^ 2 / ((N i : ℝ) + 1)) atTop (𝓝 0)) :
    ∃ S : ℕ → Set (ℕ → ℝ), (∀ i, MeasurableSet (S i)) ∧
      Tendsto (fun i => uniformParameters[ℕ].real (S i)) atTop (𝓝 1) ∧
      ∀ y : ℕ → ℕ → ℝ, (∀ i q, |y i q| ≤ 2) → (∀ᶠ i in atTop, y i ∈ S i) → ∀ ε > 0,
        ∃ᶠ i in atTop, randomPerceptronParisiValue ν f α - ε ≤
          familyMeanLogZ[N i + 1, M i, f, τ i, s' i, y i] -
            familyMeanLogZ[N i, M i, f, τ i, s i, y i] - Real.log 2 +
              α * freshPatternMean[N i, M i, ν, f, τ i, s i, y i] := by
  have hfm (θ : Θ) := (hf θ).continuous.measurable
  have hα0 : 0 ≤ α := ge_of_tendsto' hα fun i => by positivity
  obtain ⟨B, hB⟩ := Finite.exists_forall_forall_le (g := fun θ x => |f θ x|) fun θ =>
    (hfc θ).exists_bound_of_continuous (hf θ).continuous
  obtain ⟨r, hr⟩ := hα.bddAbove_range
  have hr (i : ℕ) : (M i : ℝ) / N i ≤ r := hr ⟨i, rfl⟩
  obtain ⟨S, hS, hS1, hgood⟩ := exists_good_parameters_forall_family_restored_covariance hN
    (fun θ => (hf θ).of_le (by norm_num)) hfc hτ hst hMs
  refine ⟨S, hS, hS1, fun y hy hyS ε hε => ?_⟩
  have hd (θ : Θ) := measurable_deriv (f θ)
  have hd' (θ : Θ) := measurable_deriv (deriv (f θ))
  have hG (i : ℕ) := measurable_count_tilted _
    (measurable_perturbedPerceptron_energy (N := N i) (fun b => hfm (τ i b)) (s i) (y i))
  let Λ (i : ℕ) : ProbabilityMeasure ((ℕ → ℕ → ℝ × ℝ) × (ℕ → ℝ)) :=
    ⟨_, Measure.isProbabilityMeasure_bind_map_infinitePi (κ := ℕ)
      (P := patternLaw[M i, N i].prod tensorField[N i]) (hG i)
      (Φ := fun ω σ => cavityArray[N i, f, τ i, ω.1, σ]) (by fun_prop)⟩
  have hU : ((Ultrafilter.of atTop : Ultrafilter ℕ) : Filter ℕ) ≤ atTop := Ultrafilter.of_le atTop
  obtain ⟨Λ', Γ, a, c, hlim, hΓ, hΛΓ, ha, ha0, hac, haΛ⟩ := hgood y hyS _ hU (Λ := Λ) fun i => rfl
  obtain ⟨p, hp⟩ := exists_isQuantilePath hΓ
  obtain ⟨S₀, hS₀, h1⟩ := exists_tendsto_isingEntropy_eq_family_spin_increment hN0
    (hN.mono_left hU) hr hf hfc hs hs' (hss.mono_left hU) (hsN.mono_left hU) hy (fun i => rfl) hlim
    hΓ hΛΓ ha (ha0 0) hac haΛ hp
  have hov : Continuous fun (X : (ℕ → ℕ → ℝ × ℝ) × (ℕ → ℝ)) (k k' : ℕ) => (X.1 k k').1 := by
    fun_prop
  have hΓ' : Λ'.map (fun X k k' => (X.1 k k').1) = Γ := ProbabilityMeasure.toMeasure_injective <| by
    rw [ProbabilityMeasure.toMeasure_map, hΛΓ]
  have h2 := tendsto_integral_log_integral_exp_typedField_comp_of_finite (ν := ν) hN0 hfm hB hG
    (fun _ σ => σ) (fun i => by
      rw [ProbabilityMeasure.toMeasure_map]
      exact Measure.map_bind_map_eq_map_bind (Measure.measurable_infinitePi_const (hG i))
        (by fun_prop) (by fun_prop) (by fun_prop) fun _ _ => rfl)
    (hΓ' ▸ ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hlim hov) hΓ hp
  refine Frequently.filter_mono (Eventually.frequently ?_) hU
  filter_upwards [h1.eventually_const_lt (sub_lt_self _ (half_pos hε)),
    (h2.const_mul α).eventually_const_lt (sub_lt_self _ (half_pos hε))]
    with i hi1 hi2
  have h3 := randomPerceptronParisiValue_le_add_isingEntropy (ν := ν)
    (measurable_from_prod_countable_right hfm) hB hα0 hp.isMonotonePath
  rw [hS₀, ← EReal.coe_add, EReal.coe_le_coe_iff] at h3
  linarith

/-- The function of the parameters in `eventually_le_integral_family_increments` is integrable. -/
theorem integrable_family_increments (hf : ∀ θ, Measurable (f θ)) {B : ℝ}
    (hB : ∀ θ x, |f θ x| ≤ B) {N : ℕ} (hN : N ≠ 0) {M : ℕ} (τ : Fin M → Θ) {s s' : ℝ}
    (hs : 0 ≤ s) (hs' : 0 ≤ s') (α : ℝ) :
    Integrable (fun y => familyMeanLogZ[N + 1, M, f, τ, s', y] -
      familyMeanLogZ[N, M, f, τ, s, y] - Real.log 2 +
        α * freshPatternMean[N, M, ν, f, τ, s, y]) uniformParameters[ℕ] := by
  have h1 : Integrable (fun y => familyMeanLogZ[N + 1, M, f, τ, s', y]) uniformParameters[ℕ] := by
    simpa only [Nat.cast_add, Nat.cast_one] using
      integrable_familyMeanLogZ hf hB (N := N + 1) N.succ_ne_zero τ hs'
  have h2 := integrable_familyMeanLogZ hf hB hN τ hs
  have h3 : Integrable (fun y => freshPatternMean[N, M, ν, f, τ, s, y]) uniformParameters[ℕ] :=
    .of_bound (measurable_freshPatternMean hf τ s).aestronglyMeasurable B
      (ae_of_all _ fun y => abs_freshPatternMean_le hB τ s y)
  fun_prop

omit [MeasurableSingletonClass Θ] in
/-- The function of the parameters in `eventually_le_integral_family_increments` has a lower bound
that is uniform in the system sizes and in the types of the patterns. -/
theorem exists_forall_neg_le_family_increments (hf : ∀ θ, ContDiff ℝ 3 (f θ))
    (hfc : ∀ θ, HasCompactSupport (f θ)) {r α : ℝ} (hr : 0 ≤ r) (hα : 0 ≤ α) :
    ∃ C, ∀ (N M : ℕ), N ≠ 0 → (M : ℝ) / N ≤ r → ∀ (τ : Fin M → Θ) (s s' : ℝ), 0 ≤ s → 0 ≤ s' →
      |s' ^ 2 - s ^ 2| ≤ 1 → s ^ 2 / (N + 1) ≤ 1 → ∀ y : ℕ → ℝ, (∀ q, |y q| ≤ 2) →
        -C ≤ familyMeanLogZ[N + 1, M, f, τ, s', y] - familyMeanLogZ[N, M, f, τ, s, y] -
          Real.log 2 + α * freshPatternMean[N, M, ν, f, τ, s, y] := by
  obtain ⟨B, hB⟩ := Finite.exists_forall_forall_le (g := fun θ x => |f θ x|) fun θ =>
    (hfc θ).exists_bound_of_continuous (hf θ).continuous
  obtain ⟨C, hC⟩ := exists_forall_neg_le_family_spin_increment hf hfc hr
  refine ⟨C + Real.log 2 + α * B, fun N M hN hMN τ s s' hs hs' h1 h2 y hy => ?_⟩
  have h3 := mul_le_mul_of_nonneg_left
    (neg_le_of_abs_le (abs_freshPatternMean_le (ν := ν) (N := N) hB τ s y)) hα
  linarith [hC N M hN hMN τ s s' hs hs' h1 h2 y hy]

/-- **The lower bound for the mean increments of the free energy, for given types.** -/
theorem eventually_le_integral_family_increments [DecidableEq Θ] {ι : Type*} {l : Filter ι}
    [l.IsCountablyGenerated] {N M : ι → ℕ} (hN : Tendsto N l atTop) {α : ℝ}
    (hα : Tendsto (fun i => (M i : ℝ) / N i) l (𝓝 α)) (hf : ∀ θ, ContDiff ℝ 3 (f θ))
    (hfc : ∀ θ, HasCompactSupport (f θ)) {τ : ∀ i, Fin (M i) → Θ}
    (hτ : ∀ t, Tendsto (fun i => ((Finset.univ.filter fun b => τ i b = t).card : ℝ) / N i) l
      (𝓝 (α * ν.real {t}))) {s s' : ι → ℝ} (hs : ∀ i, 0 ≤ s i)
    (hs' : ∀ i, 0 ≤ s' i) (hst : Tendsto s l atTop)
    (hMs : Tendsto (fun i => M i / s i ^ 4) l (𝓝 0))
    (hss : Tendsto (fun i => s' i ^ 2 - s i ^ 2) l (𝓝 0))
    (hsN : Tendsto (fun i => s i ^ 2 / ((N i : ℝ) + 1)) l (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in l, randomPerceptronParisiValue ν f α - ε ≤
      ∫ y, (familyMeanLogZ[N i + 1, M i, f, τ i, s' i, y] -
        familyMeanLogZ[N i, M i, f, τ i, s i, y] - Real.log 2 +
          α * freshPatternMean[N i, M i, ν, f, τ i, s i, y]) ∂uniformParameters[ℕ] := by
  rcases l.eq_or_neBot with rfl | _
  · exact eventually_bot
  have hα0 : 0 ≤ α := ge_of_tendsto' hα fun i => by positivity
  obtain ⟨B, hB⟩ := Finite.exists_forall_forall_le (g := fun θ x => |f θ x|) fun θ =>
    (hfc θ).exists_bound_of_continuous (hf θ).continuous
  obtain ⟨C, hC⟩ := exists_forall_neg_le_family_increments (ν := ν) hf hfc
    (add_nonneg hα0 zero_le_one) hα0
  exact eventually_sub_le_integral_of_forall_seq
    ((hN.eventually_ne_atTop 0).and ((hα.eventually_le_const (lt_add_one α)).and
      ((hss.abs.eventually_le_const (u := 1) (by simp)).and
        (hsN.eventually_le_const one_pos))))
    (fun i hi => integrable_family_increments (fun θ => (hf θ).continuous.measurable) hB hi.1 _
      (hs i) (hs' i) α)
    (fun _ => ae_forall_abs_le_two_uniformParameters)
    (fun i hi y hy => hC _ _ hi.1 hi.2.1 _ _ _ (hs _) (hs' _) hi.2.2.1 hi.2.2.2 y hy)
    (fun n hn hq => exists_good_parameters_frequently_le_family_increments (fun j => (hq j).1)
      (hN.comp hn) (hα.comp hn) hf hfc (fun t => (hτ t).comp hn) (fun j => hs (n j))
      (fun j => hs' (n j)) (hst.comp hn) (hMs.comp hn) (hss.comp hn) (hsN.comp hn)) hε

end SpinGlasses
