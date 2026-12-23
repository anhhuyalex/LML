/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Analysis.TwoParameterGrowth
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.IncrementsAtGoodParameters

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
* `SpinGlasses.eventually_le_integral_min_increments`,
  `SpinGlasses.eventually_le_integral_increments`: the increments averaged over the parameters.
* `SpinGlasses.exists_averaged_free_energy`: the averaged free energy of the perturbed model as a
  function of the numbers of spins and patterns.
* `SpinGlasses.eventually_le_integral_perceptronFreeEnergy_of_contDiff`: the lower bound.

## References

* OpenAI, *The free energy of the Ising random perceptron*, 2026, Proposition 7.3.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Function Topology Set Asymptotics
open scoped Matrix NNReal

namespace SpinGlasses

open scoped IsingPerturbation

/-- **The increments of the free energy at good parameters.** -/
theorem exists_good_parameters_frequently_le_increments {N M : ℕ → ℕ} (hN : Tendsto N atTop atTop)
    {α : ℝ}
    (hα : Tendsto (fun i => ((M i + 2 : ℕ) : ℝ) / N i) atTop (𝓝 α)) {f : ℝ → ℝ}
    (hf : ContDiff ℝ 3 f) (hfc : HasCompactSupport f) {s s' : ℕ → ℝ} (hs : ∀ i, 0 ≤ s i)
    (hs' : ∀ i, 0 ≤ s' i) (hst : Tendsto s atTop atTop)
    (hMs : Tendsto (fun i => M i / s i ^ 4) atTop (𝓝 0))
    (hss : Tendsto (fun i => s' i ^ 2 - s i ^ 2) atTop (𝓝 0))
    (hsN : Tendsto (fun i => s i ^ 2 / ((N i : ℝ) + 1)) atTop (𝓝 0)) :
    ∃ S : ℕ → Set (ℕ → ℝ), (∀ i, MeasurableSet (S i)) ∧
      Tendsto (fun i => uniformParameters[ℕ].real (S i)) atTop (𝓝 1) ∧
      ∀ y : ℕ → ℕ → ℝ, (∀ᶠ i in atTop, y i ∈ S i) → ∀ ε > 0,
        ∃ᶠ i in atTop, perceptronParisiValue f α - ε ≤
          meanLogZ[N i + 1, M i + 2, f, s' i, y i] - meanLogZ[N i, M i + 2, f, s i, y i] -
            Real.log 2 + α * (meanLogZ[N i, M i + 2 + 1, f, s i, y i] -
              meanLogZ[N i, M i + 2, f, s i, y i]) := by
  have hfm := hf.continuous.measurable
  have hα0 : 0 ≤ α := ge_of_tendsto' hα fun i => by positivity
  obtain ⟨B, hB⟩ := hfc.exists_bound_of_continuous hf.continuous
  obtain ⟨S, hS, hS1, hgood⟩ := exists_good_parameters_forall_add_isingEntropy_le hN hα hf hfc hs
    hs' hst hMs hss hsN
  refine ⟨S, hS, hS1, fun y hyS ε hε hcon => ?_⟩
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : ℕ → ProbabilityMeasure (ℕ → ℕ → ℝ),
      ∀ i, (Λ i).toMeasure = perturbedPerceptronOverlapLaw[N i, M i, f, s i, y i] :=
    ⟨fun i => ⟨_, (isProbabilityMeasure_perturbedPerceptronOverlapLaw_and_ae_mem (N i) (M i) hfm
      (s i) (y i)).1⟩, fun i => rfl⟩
  obtain ⟨θ, Γ, hθ, hlim⟩ := exists_tendsto_subseq_perturbedPerceptronOverlapLaw hfm hΛ
  have hl : map θ atTop ≤ atTop := hθ.tendsto_atTop
  obtain ⟨hΓ, h⟩ := hgood y hyS hl (tendsto_map'_iff.2 hlim) hΛ
  obtain ⟨p, hp⟩ := exists_isQuantilePath hΓ
  have h1 := (perceptronParisiValue_le_add_isingEntropy hfm
    (isBigO_one_add_abs_of_forall_abs_le hB) hα0 hp.isMonotonePath).trans
      (h p hp (perceptronParisiValue f α - ε)
        ((Eventually.filter_mono hl hcon).mono fun i hi => (not_le.1 hi).le).frequently)
  linarith [EReal.coe_le_coe_iff.1 h1]

/-- The mean of `log ∑ exp` is an integrable function of the parameters of the perturbation, and the
perturbation increases its mean over the parameters by at most `s²`. -/
theorem integrable_meanLogZ_and_integral_le {N : ℕ} (hN : N ≠ 0) (M : ℕ) {f : ℝ → ℝ}
    (hf : Measurable f) {B : ℝ} (hB : ∀ x, |f x| ≤ B) {s : ℝ} (hs : 0 ≤ s) :
    Integrable (fun y => meanLogZ[N, M, f, s, y]) uniformParameters[ℕ] ∧
      ∫ y, meanLogZ[N, M, f, s, y] ∂uniformParameters[ℕ] ≤
        ∫ x, Real.log (∑ σ : Fin N → ℤˣ, Real.exp (∑ a, f patternField[N, σ, x a]))
          ∂patternLaw[M, N] + s ^ 2 := by
  -- elaborated before it is unified with the goal, which is much cheaper
  have h := integrable_and_integral_perturbed_free_energy_le (Nat.pos_of_ne_zero hN) hs
    (integrable_sum_comp_patternField M hf hB)
  exact h

/-- The sum of the increments is an integrable function of the parameters of the perturbation. -/
theorem integrable_cavityIncrement {N : ℕ} (hN : N ≠ 0) (M : ℕ) {f : ℝ → ℝ} (hf : Measurable f)
    {B : ℝ} (hB : ∀ x, |f x| ≤ B) (α : ℝ) {s s' : ℝ} (hs : 0 ≤ s) (hs' : 0 ≤ s') :
    Integrable (fun y => cavityIncrement[N, M, f, α, s, s', y]) uniformParameters[ℕ] := by
  have h1 : Integrable (fun y => meanLogZ[N + 1, M + 2, f, s', y]) uniformParameters[ℕ] := by
    simpa only [Nat.cast_add, Nat.cast_one] using
      (integrable_meanLogZ_and_integral_le (N := N + 1) N.succ_ne_zero (M + 2) hf hB hs').1
  have h2 (m : ℕ) := (integrable_meanLogZ_and_integral_le hN m hf hB hs).1
  exact ((h1.sub (h2 _)).sub (integrable_const _)).add (((h2 _).sub (h2 _)).const_mul α)

/-- **The lower bound for the truncated increments of the free energy.** The mean over the
parameters is still asymptotically at least the variational value if the increments are cut off at
any level that is not below this value. -/
theorem eventually_le_integral_min_increments {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {N M : ι → ℕ} (hN : Tendsto N l atTop) {α : ℝ}
    (hα : Tendsto (fun i => ((M i + 2 : ℕ) : ℝ) / N i) l (𝓝 α)) {f : ℝ → ℝ}
    (hf : ContDiff ℝ 3 f) (hfc : HasCompactSupport f) {s s' : ι → ℝ} (hs : ∀ i, 0 ≤ s i)
    (hs' : ∀ i, 0 ≤ s' i) (hst : Tendsto s l atTop)
    (hMs : Tendsto (fun i => M i / s i ^ 4) l (𝓝 0))
    (hss : Tendsto (fun i => s' i ^ 2 - s i ^ 2) l (𝓝 0))
    (hsN : Tendsto (fun i => s i ^ 2 / ((N i : ℝ) + 1)) l (𝓝 0)) {c : ℝ}
    (hc : perceptronParisiValue f α ≤ c) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in l, perceptronParisiValue f α - ε ≤
      ∫ y, min cavityIncrement[N i, M i, f, α, s i, s' i, y] c ∂uniformParameters[ℕ] := by
  have hfm := hf.continuous.measurable
  obtain ⟨B, hB⟩ := hfc.exists_bound_of_continuous hf.continuous
  simp only [Real.norm_eq_abs] at hB
  rcases l.eq_or_neBot with rfl | _
  · exact eventually_bot
  have hα0 : 0 ≤ α := ge_of_tendsto' hα fun i => by positivity
  obtain ⟨C, hC⟩ := exists_forall_neg_le_meanLogZ_succ_spin_sub hf hfc
    (add_nonneg hα0 zero_le_one)
  refine eventually_sub_le_integral_of_forall_seq (m := min (-C - Real.log 2 + α * -B) c)
    ((hN.eventually_ne_atTop 0).and ((hα.eventually_le_const (lt_add_one α)).and
      ((hss.abs.eventually_le_const (abs_zero (α := ℝ) ▸ one_pos)).and
        (hsN.eventually_le_const one_pos))))
    (fun i hi => (integrable_cavityIncrement hi.1 (M i) hfm hB α (hs i) (hs' i)).inf
      (integrable_const c))
    (fun _ => ae_forall_abs_le_two_uniformParameters) (fun i hi y hy => ?_) (fun n hn hq => ?_) hε
  · exact min_le_min_right c (add_le_add (sub_le_sub_right (hC _ _ hi.1 hi.2.1 _ _ (hs _) (hs' _)
      hi.2.2.1 hi.2.2.2 y hy) _) (mul_le_mul_of_nonneg_left
        (neg_le_of_abs_le (abs_meanLogZ_succ_pattern_sub_le hi.1 hfm hB (hs _) hy)) hα0))
  · obtain ⟨S, hS, hS1, h⟩ := exists_good_parameters_frequently_le_increments
      (hN.comp hn) (hα.comp hn) hf hfc (fun j => hs (n j)) (fun j => hs' (n j))
      (hst.comp hn) (hMs.comp hn) (hss.comp hn) (hsN.comp hn)
    exact ⟨S, hS, hS1, fun y _ hyS ε hε => (h y hyS ε hε).mono fun j hj =>
      le_min hj ((sub_le_self _ hε.le).trans hc)⟩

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
  obtain ⟨B, hB⟩ := hfc.exists_bound_of_continuous hf.continuous
  filter_upwards [eventually_le_integral_min_increments hN hα hf hfc hs hs' hst hMs hss hsN le_rfl
    hε, hN.eventually_ne_atTop 0] with i hi hNi
  have h := integrable_cavityIncrement hNi (M i) hf.continuous.measurable hB α (hs i) (hs' i)
  exact hi.trans (integral_mono (h.inf (integrable_const _)) h fun y => min_le_left _ _)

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
    integral_sub hv hu, integral_const_mul, integral_sub hw hu]
  simp only [integral_const, probReal_univ, one_smul]
  push_cast
  ring

/-- **The averaged free energy as a function of two integers.** Let `F n m` be the mean of
`log ∑ exp`, over the parameters of the perturbation, for `n` spins and `m + 2` patterns, minus
`n log 2`. The strength `s n` of the perturbation tends to infinity faster than `n ^ (1 / 4)`, and
the increments of `s n ^ 2` tend to `0`. Then the increments of `F` in `m` are bounded, the sum of
the increment in `n` and of `α` times the one in `m` is the mean of the increment of the free
energy, it is asymptotically at least the variational value along `m / n → α`, and `F n m` exceeds
the mean free energy of the unperturbed model by at most `s n ^ 2` and a constant. -/
theorem exists_averaged_free_energy {f : ℝ → ℝ} (hf : ContDiff ℝ 3 f)
    (hfc : HasCompactSupport f) (α : ℝ) {s : ℕ → ℝ} (hs0 : ∀ n, 0 ≤ s n)
    (hst : Tendsto s atTop atTop) (hs4 : Tendsto (fun n : ℕ => (n : ℝ) / s n ^ 4) atTop (𝓝 0))
    (hs2 : Tendsto (fun n => s (n + 1) ^ 2 - s n ^ 2) atTop (𝓝 0)) :
    ∃ (F : ℕ → ℕ → ℝ) (B : ℝ), (∀ n m, |F n (m + 1) - F n m| ≤ B) ∧
      (∀ n ≠ 0, ∀ m, F (n + 1) m - F n m + α * (F n (m + 1) - F n m) =
        ∫ y, cavityIncrement[n, m, f, α, s n, s (n + 1), y] ∂uniformParameters[ℕ]) ∧
      (∀ ε > 0, ∀ᶠ p in comap (fun p : ℕ × ℕ => (p.1, (p.2 : ℝ) / p.1)) (atTop ×ˢ 𝓝 α),
        perceptronParisiValue f α - ε ≤
          F (p.1 + 1) p.2 - F p.1 p.2 + α * (F p.1 (p.2 + 1) - F p.1 p.2)) ∧
      ∀ n ≠ 0, ∀ m, F n m ≤ ∫ x, perceptronFreeEnergy f x ∂patternLaw[m, n] + s n ^ 2 + 2 * B := by
  have hfm := hf.continuous.measurable
  obtain ⟨B, hB⟩ := hfc.exists_bound_of_continuous hf.continuous
  simp only [Real.norm_eq_abs] at hB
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
    refine Tendsto.congr' ((h1.eventually_ne_atTop 0).mono fun p hp => ?_)
      (by simpa using h2.mul (hs4.comp h1))
    exact div_mul_div_cancel₀ (Nat.cast_ne_zero.2 hp)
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
  simp only [← hU, ← hcast] at hUi hUp key ⊢
  have hΔ (n : ℕ) (hn : n ≠ 0) (m : ℕ) := integral_sub_add_mul_integral_sub_eq (hUi hn (m + 2)).1
    (hUi n.succ_ne_zero (m + 2)).1 (hUi hn (m + 2 + 1)).1 α (Real.log 2) n
  refine ⟨fun n m => if n = 0 then 0 else
    ∫ y, U n (m + 2) y ∂uniformParameters[ℕ] - n * Real.log 2, B, fun n m => ?_,
      fun n hn m => ?_, fun ε hε => ?_, fun n hn m => ?_⟩
  · by_cases hn : n = 0
    · simpa [hn] using (abs_nonneg _).trans (hB 0)
    · simpa [hn] using hUp hn (m + 2)
  · simp only [ite_eq_right hn, ite_eq_right n.succ_ne_zero]
    exact hΔ n hn m
  · filter_upwards [key hε, h1.eventually_ne_atTop 0] with p hp hp0
    simp only [ite_eq_right hp0, ite_eq_right p.1.succ_ne_zero]
    exact hp.trans_eq (hΔ p.1 hp0 p.2).symm
  · simp only [ite_eq_right hn]
    rw [integral_perceptronFreeEnergy_eq _ hfm hB]
    linarith [(hUi hn m).2, (abs_le.1 (hUp hn m)).2, (abs_le.1 (hUp hn (m + 1))).2]

/-- **The lower bound for smooth activations** (OpenAI, Proposition 7.3). -/
theorem eventually_le_integral_perceptronFreeEnergy_of_contDiff {f : ℝ → ℝ} (hf : ContDiff ℝ 3 f)
    (hfc : HasCompactSupport f) {α : ℝ} (hα : 0 ≤ α) {M : ℕ → ℕ}
    (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, perceptronParisiValue f α - ε ≤
      (N : ℝ)⁻¹ * ∫ x, perceptronFreeEnergy f x ∂patternLaw[M N, N] := by
  obtain ⟨s, hs0, hst, hs4, hs2⟩ := exists_tendsto_atTop_and_tendsto_sq_sub_sq
  obtain ⟨F, B, hFB, -, hF, hFs⟩ := exists_averaged_free_energy hf hfc α hs0 hst
    (squeeze_zero (fun n => by have := hs0 n; positivity) (fun n => by
      have := hs0 n
      gcongr
      linarith) hs4) hs2
  have hpair : Tendsto (fun N => (N, M N))
      atTop (comap (fun p : ℕ × ℕ => (p.1, (p.2 : ℝ) / p.1)) (atTop ×ˢ 𝓝 α)) :=
    tendsto_comap_iff.2 (tendsto_id.prodMk hM)
  filter_upwards [hpair.eventually (Eventually.sub_le_inv_mul_of_le_add_mul hα rfl hFB
      (hF _ (by positivity : 0 < ε / 4)) (by positivity : 0 < ε / 4)), eventually_ne_atTop 0,
    (Tendsto.div_natCast_of_tendsto_sub (u := fun N => s N ^ 2) hs2).eventually_le_const
      (by positivity : 0 < ε / 4),
    (tendsto_const_div_atTop_nhds_zero_nat (2 * B)).eventually_le_const
      (by positivity : 0 < ε / 4)] with N hN hN0 hs hB2
  have h4 := mul_le_mul_of_nonneg_left (hFs N hN0 (M N)) (inv_nonneg.2 (Nat.cast_nonneg (α := ℝ) N))
  rw [mul_add, mul_add, inv_mul_eq_div _ (s N ^ 2), inv_mul_eq_div _ (2 * B)] at h4
  linarith

end SpinGlasses
