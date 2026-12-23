/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Analysis.TwoParameterGrowth
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.MonotonePathFormula
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.PatternArrayCompactness
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.SpinIncrementLimit

/-!
# The lower bound for the free energy of the Ising perceptron

For a smooth activation function with compact support, the mean free energy per spin of the
perceptron with `M` patterns, `M / N → α`, is asymptotically at least the variational value
`perceptronParisiValue f α`.

The sum of the increment for one more spin and of `α` times the increment for one more pattern is
considered for one and the same system. For good parameters of the perturbation, and along a
subsequence, the overlap arrays converge to a law with the Ghirlanda–Guerra identities. The first
increment is then at least the Ising entropy of the quantile path `p` of the overlap, and the second
one converges to the value of the pattern recursion at `p`, up to `o(1)`. So the sum is at least the
variational value. The bound passes to the mean over the parameters
(`MeasureTheory.eventually_sub_le_integral_of_forall_seq`) and from the increments to the free
energy (`Filter.Eventually.sub_le_inv_mul_of_le_add_mul`).

The paper adds `L` spins and about `α L` patterns in one step, and lets `L → ∞` at the end. The
lemma on functions of two integers replaces this limit, so one spin and one pattern suffice here.

## Main results

* `SpinGlasses.exists_good_parameters_frequently_le_increments`: the increments at good parameters.
* `SpinGlasses.eventually_le_integral_increments`: the increments averaged over the parameters.
* `SpinGlasses.eventually_le_integral_perceptronFreeEnergy_of_contDiff`: the lower bound.

## References

* OpenAI, *The free energy of the Ising random perceptron*, 2026, Proposition 7.3.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Function Topology Set Asymptotics
open scoped Matrix NNReal

namespace SpinGlasses

open scoped IsingPerturbation

/-- The energy of `σ` in the perceptron with the patterns `z.1` and the perturbation `z.2`. -/
local notation "energy[" N ", " f ", " s ", " y ", " σ ", " z "]" =>
  ∑ a, f patternField[N, σ, Prod.fst z a] + perturbation[N, s, y, σ, Prod.snd z]

/-- **The increments of the free energy at good parameters.** -/
theorem exists_good_parameters_frequently_le_increments {N M : ℕ → ℕ} (hN0 : ∀ i, N i ≠ 0)
    (hN : Tendsto N atTop atTop) {α : ℝ}
    (hα : Tendsto (fun i => ((M i + 2 : ℕ) : ℝ) / N i) atTop (𝓝 α)) {f : ℝ → ℝ}
    (hf : ContDiff ℝ 3 f) (hfc : HasCompactSupport f) {s s' : ℕ → ℝ} (hs : ∀ i, 0 ≤ s i)
    (hs' : ∀ i, 0 ≤ s' i) (hst : Tendsto s atTop atTop)
    (hMs : Tendsto (fun i => M i / s i ^ 4) atTop (𝓝 0))
    (hss : Tendsto (fun i => s' i ^ 2 - s i ^ 2) atTop (𝓝 0))
    (hsN : Tendsto (fun i => s i ^ 2 / ((N i : ℝ) + 1)) atTop (𝓝 0)) :
    ∃ S : ℕ → Set (ℕ → ℝ), (∀ i, MeasurableSet (S i)) ∧
      Tendsto (fun i => uniformParameters[ℕ].real (S i)) atTop (𝓝 1) ∧
      ∀ y : ℕ → ℕ → ℝ, (∀ i q, |y i q| ≤ 2) → (∀ᶠ i in atTop, y i ∈ S i) → ∀ ε > 0,
        ∃ᶠ i in atTop, perceptronParisiValue f α - ε ≤
          meanLogZ[N i + 1, M i + 2, f, s' i, y i] - meanLogZ[N i, M i + 2, f, s i, y i] -
            Real.log 2 + α * (meanLogZ[N i, M i + 2 + 1, f, s i, y i] -
              meanLogZ[N i, M i + 2, f, s i, y i]) := by
  have hf1 : ContDiff ℝ 2 (deriv f) := (contDiff_succ_iff_deriv (n := 2).1 hf).2.2
  have hf2 : ContDiff ℝ 1 (deriv (deriv f)) := (contDiff_succ_iff_deriv (n := 1).1 hf1).2.2
  have hfm := hf.continuous.measurable
  have hf1m := hf1.continuous.measurable
  have hf2m := hf2.continuous.measurable
  have hα0 : 0 ≤ α := ge_of_tendsto' hα fun i => by positivity
  obtain ⟨B, hB⟩ := hfc.exists_bound_of_continuous hf.continuous
  obtain ⟨D₁, hD₁⟩ := hfc.deriv.exists_bound_of_continuous hf1.continuous
  obtain ⟨D, hD⟩ := hfc.exists_forall_abs_deriv_deriv_sub_mul_deriv_le (hf.of_le (by norm_num))
  simp only [Real.norm_eq_abs] at hB hD₁
  obtain ⟨r, hr⟩ := hα.bddAbove_range
  have hr (i : ℕ) : ((M i + 2 : ℕ) : ℝ) / N i ≤ r := hr ⟨i, rfl⟩
  have hr' (i : ℕ) : (M i : ℝ) / N i ≤ r := le_trans (by gcongr; omega) (hr i)
  obtain ⟨S, hS, -, hS1, hgood⟩ := exists_good_parameters_forall_restored_covariance hN hα
    (hf.of_le (by norm_num)) hfc hD₁ hst hMs
  refine ⟨S, hS, hS1, fun y hy hyS ε hε => ?_⟩
  have hHm (i : ℕ) := measurable_perturbation (N := N i) (s i) (y i)
  -- the laws of the arrays for `K i` patterns, and the convergence along a subsequence
  have hprob (K : ℕ → ℕ) (i : ℕ) : IsProbabilityMeasure
      ((patternLaw[K i, N i].prod tensorField[N i]).bind fun ω =>
        (Measure.infinitePi fun _ : ℕ => Measure.count.tilted fun σ : Fin (N i) → ℤˣ =>
          energy[N i, f, s i, y i, σ, ω]).map
            fun σ => patternArray[N i, deriv f, deriv (deriv f), ω.1, σ]) :=
    isProbabilityMeasure_bind (Measure.measurable_map_of_measurable_of_measurable_uncurry
      (Measure.measurable_infinitePi_const (measurable_count_tilted _ fun σ =>
        (Finset.measurable_fun_sum _ fun a _ => hfm.comp (by fun_prop)).add
          ((hHm i σ).comp measurable_snd))) (by fun_prop)).aemeasurable
      (ae_of_all _ fun ω => (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance)
  let Λ (K : ℕ → ℕ) (i : ℕ) : ProbabilityMeasure ((ℕ → ℕ → ℝ × ℝ) × (ℕ → ℝ)) := ⟨_, hprob K i⟩
  obtain ⟨θ₁, Λ', hθ₁, hlim₁⟩ := exists_tendsto_subseq_patternArray (M := fun i => M i + 2) hr
    hHm hfm hf1m hf2m hD₁ hD (Λ := Λ fun i => M i + 2) fun i => rfl
  obtain ⟨θ₂, Λ'', hθ₂, hlim₂⟩ := exists_tendsto_subseq_patternArray (N := N ∘ θ₁) (M := M ∘ θ₁)
    (fun i => hr' _) (fun i => hHm (θ₁ i)) hfm hf1m hf2m hD₁ hD (Λ := Λ M ∘ θ₁) fun i => rfl
  have hl : map (θ₁ ∘ θ₂) atTop ≤ atTop := (hθ₁.comp hθ₂).tendsto_atTop
  have hlim : Tendsto (Λ fun i => M i + 2) (map (θ₁ ∘ θ₂) atTop) (𝓝 Λ') :=
    tendsto_map'_iff.2 (hlim₁.comp hθ₂.tendsto_atTop)
  have hov : Continuous fun (X : (ℕ → ℕ → ℝ × ℝ) × (ℕ → ℝ)) (k k' : ℕ) => (X.1 k k').1 := by
    fun_prop
  have hmap (K : ℕ → ℕ) (i : ℕ) : ((Λ K i).map fun X k k' => (X.1 k k').1).toMeasure =
      perturbedPerceptronOverlapLaw[N i, K i, f, s i, y i] := by
    rw [ProbabilityMeasure.toMeasure_map]
    exact map_overlap_patternArray_eq (hHm i) hfm hf1m hf2m
  obtain ⟨hΓ, hΛΓ, a, c, ha, ha0, hac, haΛ⟩ := hgood y hyS hl hlim
    (Λo := fun i => (Λ M i).map fun X k k' => (X.1 k k').1)
    (ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _
      (tendsto_map'_iff.2 hlim₂) hov) (fun i => rfl) (hmap M)
  obtain ⟨p, hp⟩ := exists_isQuantilePath hΓ
  obtain ⟨S₀, hS₀, h1⟩ := exists_tendsto_isingEntropy_eq_spin_increment hN0 (hN.mono_left hl) hr hf
    hfc hs hs' (hss.mono_left hl) (hsN.mono_left hl) hy (fun i => rfl) hlim hΓ hΛΓ ha
    (ha0 0).1 hac haΛ hp
  have h2 := tendsto_meanLogZ_succ_pattern_sub (M := fun i => M i + 2) hN0 hfm
    (isBigO_one_add_abs_of_forall_abs_le hB) hs hy
    (hmap fun i => M i + 2) (ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hlim hov)
    (by rwa [ProbabilityMeasure.toMeasure_map, hΛΓ])
    (p := p) (by rwa [ProbabilityMeasure.toMeasure_map, hΛΓ])
  refine Frequently.filter_mono (Eventually.frequently ?_) hl
  filter_upwards [h1.eventually_const_lt (sub_lt_self _ (half_pos hε)),
    (h2.const_mul α).eventually_const_lt (sub_lt_self _ (half_pos hε))]
    with i hi1 hi2
  have h3 := perceptronParisiValue_le_add_isingEntropy hfm
    (isBigO_one_add_abs_of_forall_abs_le hB) hα0 hp.isMonotonePath
  rw [hS₀, ← EReal.coe_add, EReal.coe_le_coe_iff] at h3
  linarith

/-- The mean of `log ∑ exp` is an integrable function of the parameters of the perturbation, and the
perturbation increases its mean over the parameters by at most `s²`. -/
theorem integrable_meanLogZ_and_integral_le {N : ℕ} (hN : N ≠ 0) (M : ℕ) {f : ℝ → ℝ}
    (hf : Measurable f) {B : ℝ} (hB : ∀ x, |f x| ≤ B) {s : ℝ} (hs : 0 ≤ s) :
    Integrable (fun y => meanLogZ[N, M, f, s, y]) uniformParameters[ℕ] ∧
      ∫ y, meanLogZ[N, M, f, s, y] ∂uniformParameters[ℕ] ≤
        ∫ x, Real.log (∑ σ : Fin N → ℤˣ, Real.exp (∑ a, f patternField[N, σ, x a]))
          ∂patternLaw[M, N] + s ^ 2 := by
  exact integrable_and_integral_perturbed_free_energy_le (Nat.pos_of_ne_zero hN) hs
    (integrable_sum_comp_patternField M hf hB)

/-- **The lower bound for the mean increments of the free energy.** -/
theorem eventually_le_integral_increments {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {N M : ι → ℕ} (hN : Tendsto N l atTop) {α : ℝ}
    (hα : Tendsto (fun i => ((M i + 2 : ℕ) : ℝ) / N i) l (𝓝 α)) {f : ℝ → ℝ}
    (hf : ContDiff ℝ 3 f) (hfc : HasCompactSupport f) {s s' : ι → ℝ} (hs : ∀ i, 0 ≤ s i)
    (hs' : ∀ i, 0 ≤ s' i) (hst : Tendsto s l atTop)
    (hMs : Tendsto (fun i => M i / s i ^ 4) l (𝓝 0))
    (hss : Tendsto (fun i => s' i ^ 2 - s i ^ 2) l (𝓝 0))
    (hsN : Tendsto (fun i => s i ^ 2 / ((N i : ℝ) + 1)) l (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in l, perceptronParisiValue f α - ε ≤
      ∫ y, (meanLogZ[N i + 1, M i + 2, f, s' i, y] - meanLogZ[N i, M i + 2, f, s i, y] -
        Real.log 2 + α * (meanLogZ[N i, M i + 2 + 1, f, s i, y] -
          meanLogZ[N i, M i + 2, f, s i, y])) ∂uniformParameters[ℕ] := by
  have hfm := hf.continuous.measurable
  obtain ⟨B, hB⟩ := hfc.exists_bound_of_continuous hf.continuous
  simp only [Real.norm_eq_abs] at hB
  rcases l.eq_or_neBot with rfl | _
  · exact eventually_bot
  have hα0 : 0 ≤ α := ge_of_tendsto' hα fun i => by positivity
  obtain ⟨C, hC⟩ := exists_forall_neg_le_meanLogZ_succ_spin_sub hf hfc
    (add_nonneg hα0 zero_le_one)
  have hint (N M : ℕ) (hN : N ≠ 0) (s : ℝ) (hs : 0 ≤ s) :=
    (integrable_meanLogZ_and_integral_le hN M hfm hB hs).1
  have hint' (N M : ℕ) (s : ℝ) (hs : 0 ≤ s) :
      Integrable (fun y => meanLogZ[N + 1, M, f, s, y]) uniformParameters[ℕ] := by
    simpa only [Nat.cast_add, Nat.cast_one] using hint (N + 1) M N.succ_ne_zero s hs
  refine eventually_sub_le_integral_of_forall_seq (m := -C - Real.log 2 + α * -B)
    ((hN.eventually_ne_atTop 0).and ((hα.eventually_le_const (lt_add_one α)).and
      ((hss.abs.eventually_le_const (abs_zero (α := ℝ) ▸ one_pos)).and
        (hsN.eventually_le_const one_pos))))
    (fun i hi => ?_) (fun _ => ae_forall_abs_le_two_uniformParameters) (fun i hi y hy => ?_)
    (fun n hn hq => ?_) hε
  · exact (((hint' _ _ _ (hs' _)).sub (hint _ _ hi.1 _ (hs _))).sub
      (integrable_const _)).add
        (((hint _ _ hi.1 _ (hs _)).sub (hint _ _ hi.1 _ (hs _))).const_mul α)
  · exact add_le_add (sub_le_sub_right (hC _ _ hi.1 hi.2.1 _ _ (hs _) (hs' _) hi.2.2.1 hi.2.2.2 y
      hy) _) (mul_le_mul_of_nonneg_left
        (neg_le_of_abs_le (abs_meanLogZ_succ_pattern_sub_le hi.1 hfm hB (hs _) hy)) hα0)
  · exact exists_good_parameters_frequently_le_increments (fun j => (hq j).1) (hN.comp hn)
      (hα.comp hn) hf hfc (fun j => hs (n j)) (fun j => hs' (n j)) (hst.comp hn) (hMs.comp hn)
      (hss.comp hn) (hsN.comp hn)

/-- One more pattern changes the mean of `log ∑ exp`, averaged over the parameters of the
perturbation, by at most `sup |f|`. -/
theorem abs_integral_meanLogZ_succ_pattern_sub_le {N : ℕ} (hN : N ≠ 0) (M : ℕ) {f : ℝ → ℝ}
    (hf : Measurable f) {B : ℝ} (hB : ∀ x, |f x| ≤ B) {s : ℝ} (hs : 0 ≤ s) :
    |∫ y, meanLogZ[N, M + 1, f, s, y] ∂uniformParameters[ℕ] -
      ∫ y, meanLogZ[N, M, f, s, y] ∂uniformParameters[ℕ]| ≤ B := by
  rw [← integral_sub (integrable_meanLogZ_and_integral_le hN _ hf hB hs).1
    (integrable_meanLogZ_and_integral_le hN _ hf hB hs).1, ← Real.norm_eq_abs]
  exact (norm_integral_le_of_norm_le_const (ae_forall_abs_le_two_uniformParameters.mono
    fun y hy => abs_meanLogZ_succ_pattern_sub_le hN hf hB hs hy)).trans_eq (by simp)

/-- **The lower bound for smooth activations** (OpenAI, Proposition 7.3). -/
theorem eventually_le_integral_perceptronFreeEnergy_of_contDiff {f : ℝ → ℝ} (hf : ContDiff ℝ 3 f)
    (hfc : HasCompactSupport f) {α : ℝ} (hα : 0 ≤ α) {M : ℕ → ℕ}
    (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, perceptronParisiValue f α - ε ≤
      (N : ℝ)⁻¹ * ∫ x, perceptronFreeEnergy f x ∂patternLaw[M N, N] := by
  have hfm := hf.continuous.measurable
  obtain ⟨B, hB⟩ := hfc.exists_bound_of_continuous hf.continuous
  simp only [Real.norm_eq_abs] at hB
  obtain ⟨s, hs0, hst, hs4, hs2⟩ := exists_tendsto_atTop_and_tendsto_sq_sub_sq
  have hsN : Tendsto (fun N : ℕ => s N ^ 2 / N) atTop (𝓝 0) :=
    Tendsto.div_natCast_of_tendsto_sub (u := fun N => s N ^ 2) hs2
  obtain ⟨U, hU⟩ : ∃ U : ℕ → ℕ → (ℕ → ℝ) → ℝ, ∀ n m y, U n m y = meanLogZ[n, m, f, s n, y] :=
    ⟨_, fun _ _ _ => rfl⟩
  have hUi {n : ℕ} (hn : n ≠ 0) (m : ℕ) := integrable_meanLogZ_and_integral_le hn m hfm hB (hs0 n)
  have hUp {n : ℕ} (hn : n ≠ 0) (m : ℕ) :=
    abs_integral_meanLogZ_succ_pattern_sub_le hn m hfm hB (hs0 n)
  set l : Filter (ℕ × ℕ) := comap (fun p : ℕ × ℕ => (p.1, (p.2 : ℝ) / p.1)) (atTop ×ˢ 𝓝 α) with hl
  obtain ⟨h1, h2⟩ := tendsto_prod_iff'.1 (hl ▸ tendsto_comap : Tendsto _ l _)
  have h2' : Tendsto (fun p : ℕ × ℕ => ((p.2 + 2 : ℕ) : ℝ) / p.1) l (𝓝 α) := by
    simpa [add_div] using h2.add ((tendsto_const_div_atTop_nhds_zero_nat (2 : ℝ)).comp h1)
  have hM4 : Tendsto (fun p : ℕ × ℕ => (p.2 : ℝ) / s p.1 ^ 4) l (𝓝 0) := by
    refine squeeze_zero' (.of_forall fun p => by have := hs0 p.1; positivity)
      ((h1.eventually_ne_atTop 0).mono fun p hp => ?_)
      (by simpa using h2.mul (hs4.comp h1))
    have hp0 : (0 : ℝ) < p.1 := Nat.cast_pos.2 (Nat.pos_of_ne_zero hp)
    have h4 := pow_nonneg (hs0 p.1) 4
    rw [← mul_div_assoc, div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_right ((le_div_iff₀ hp0).2 ?_) h4
    nlinarith [(p.2.cast_nonneg : (0 : ℝ) ≤ p.2)]
  have key {ε : ℝ} (hε : 0 < ε) := eventually_le_integral_increments h1 h2' hf hfc
    (fun p => hs0 p.1) (fun p => hs0 (p.1 + 1)) (hst.comp h1) hM4 (hs2.comp h1)
    (squeeze_zero' (.of_forall fun p => by positivity)
      ((h1.eventually_ne_atTop 0).mono fun p hp => by
      have hp0 : (0 : ℝ) < p.1 := Nat.cast_pos.2 (Nat.pos_of_ne_zero hp)
      simp only [comp_apply]
      gcongr
      linarith) (hsN.comp h1)) hε
  have hcast (n m : ℕ) (y : ℕ → ℝ) : U (n + 1) m y = meanLogZ[n + 1, m, f, s (n + 1), y] := by
    simpa only [Nat.cast_add, Nat.cast_one] using hU (n + 1) m y
  simp only [← hU, ← hcast] at hUi hUp key
  -- the two increments of the averaged free energy with two additional patterns
  let F (n m : ℕ) : ℝ := if n = 0 then 0 else
    ∫ y, U n (m + 2) y ∂uniformParameters[ℕ] - n * Real.log 2
  have hF := Eventually.sub_le_inv_mul_of_le_add_mul (F := F) (B := B)
    (P := perceptronParisiValue f α - ε / 4) hα hl (fun n m => ?_) ?_
    (by positivity : 0 < ε / 4)
  · have hpair : Tendsto (fun N => (N, M N)) atTop l := tendsto_comap_iff.2 (tendsto_id.prodMk hM)
    filter_upwards [hpair.eventually hF, eventually_ne_atTop 0,
      hsN.eventually_le_const (by positivity : 0 < ε / 4),
      (tendsto_const_div_atTop_nhds_zero_nat (2 * B)).eventually_le_const
        (by positivity : 0 < ε / 4)] with N hN hN0 hs hB2
    have hN' : (0 : ℝ) < (N : ℝ)⁻¹ := by positivity
    simp only [F, ite_eq_right hN0] at hN
    have h3 : ∫ y, U N (M N + 2) y ∂uniformParameters[ℕ] - N * Real.log 2 ≤
        ∫ x, perceptronFreeEnergy f x ∂patternLaw[M N, N] + s N ^ 2 + 2 * B := by
      rw [integral_perceptronFreeEnergy_eq _ hfm hB]
      linarith [(hUi hN0 (M N)).2, (abs_le.1 (hUp hN0 (M N))).2,
        (abs_le.1 (hUp hN0 (M N + 1))).2]
    have h4 := mul_le_mul_of_nonneg_left h3 hN'.le
    rw [mul_add, mul_add, inv_mul_eq_div _ (s N ^ 2), inv_mul_eq_div _ (2 * B)] at h4
    linarith
  · by_cases hn : n = 0
    · simpa [F, hn] using (abs_nonneg _).trans (hB 0)
    · simpa [F, hn] using hUp hn (m + 2)
  · filter_upwards [key (by positivity : 0 < ε / 4), h1.eventually_ne_atTop 0] with p hp hp0
    refine hp.trans_eq ?_
    have i1 := (hUi p.1.succ_ne_zero (p.2 + 2)).1
    have i2 := (hUi hp0 (p.2 + 2)).1
    have i3 := (hUi hp0 (p.2 + 2 + 1)).1
    rw [integral_add (by fun_prop) (by fun_prop), integral_sub (by fun_prop) (by fun_prop),
      integral_sub i1 i2, integral_const_mul, integral_sub i3 i2]
    simp only [F, ite_eq_right hp0, ite_eq_right p.1.succ_ne_zero, integral_const, probReal_univ,
      one_smul]
    rw [show p.2 + 1 + 2 = p.2 + 2 + 1 from rfl]
    push_cast
    ring

end SpinGlasses
