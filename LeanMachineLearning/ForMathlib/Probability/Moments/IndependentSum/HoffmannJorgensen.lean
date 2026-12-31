/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.IdentDistrib
public import TauCeti.Probability.IndependentSeries.PartialSum
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.SqrtAddSq
import Mathlib.MeasureTheory.Integral.Layercake
import TauCeti.Probability.Independence.Basic
import TauCeti.Probability.Independence.FirstPassage
import TauCeti.Probability.IndependentSeries.SymmetricMaximal

/-!
# The Hoffmann-Jørgensen inequality with separate levels

Let `X 0, X 1, …` be independent random vectors in a seminormed space, and let
`S k = ∑ i < k, X i`. If some `‖S k‖` with `k ≤ N` exceeds `t + u + s`, then either some `‖X i‖`
exceeds `s`, or after the first time `j` with `‖S j‖ > t` some increment `S k - S j` exceeds `u`.
The increment is independent of the past, so the probability of the second event is at most
`P(max ‖S k‖ > t)` times a bound for the probability of a large increment.

Tau Ceti has the case of the levels `t`, `2 t`, `s` in
`TauCeti.Probability.IndependentSeries.HoffmannJorgensen`. For symmetric vectors the increments are
bounded by Lévy's inequality, applied to a rotation of the sequence. Integration over the levels
then bounds the mean of `‖S N‖` by a quantile of `‖S N‖` and the mean of the largest `‖X i‖`.

## Main results

* `ProbabilityTheory.iIndepFun.measureReal_exists_lt_norm_partialSum_and_le_mul`: the inequality
  on the event that all terms are small.
* `ProbabilityTheory.iIndepFun.measureReal_exists_lt_norm_partialSum_le_add_mul`: the inequality
  with the largest increment.
* `ProbabilityTheory.iIndepFun.measureReal_exists_lt_norm_partialSum_le_add_four_mul`: the
  inequality for symmetric vectors.
* `ProbabilityTheory.iIndepFun.one_sub_mul_sqrt_integral_norm_partialSum_le`: the bound for the
  mean of the norm.

## References

* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities*, Oxford University Press
  (2013), Lemma 11.13 and Corollaries 11.14 and 11.15.
-/

public section

open MeasureTheory Set
open TauCeti.Probability (partialSum partialSum_add_eq_add_partialSum partialSum_apply
  partialSum_zero partialSum_succ
  partialSum_sub_partialSum measurable_partialSum ae_forall_le_partialSum_eq blockSigma
  measurable_blockSigma_of_mem blockSigma_le)
open scoped ENNReal

namespace ProbabilityTheory.iIndepFun

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

section Seminormed

variable [SeminormedAddCommGroup E] {X : ℕ → Ω → E} {N : ℕ} {t u s c : ℝ}

/-- After the first passage above `t` at time `j`, some increment is larger than `u`. -/
private theorem exists_lt_norm_sub {j : ℕ} {ω : Ω} (ht : 0 ≤ t) (hu : 0 ≤ u) (hs : 0 ≤ s)
    (hj : t < ‖partialSum X j ω‖) (hbefore : ∀ m < j, ‖partialSum X m ω‖ ≤ t)
    (hω : ∃ k ≤ N, t + u + s < ‖partialSum X k ω‖) (hX : ∀ i < N, ‖X i ω‖ ≤ s) :
    ∃ k ∈ Finset.Icc j N, u < ‖partialSum X k ω - partialSum X j ω‖ := by
  obtain ⟨k, hkN, hk⟩ := hω
  have hjk : j ≤ k := not_lt.1 fun hkj ↦ by linarith [hbefore k hkj]
  refine ⟨k, Finset.mem_Icc.2 ⟨hjk, hkN⟩, ?_⟩
  rcases j with _ | m
  · simp only [partialSum_zero, Pi.zero_apply, norm_zero] at hj
    linarith
  have h1 := norm_add_le (partialSum X m ω) (X m ω)
  rw [← partialSum_succ] at h1
  have h2 := norm_le_norm_add_norm_sub' (partialSum X k ω) (partialSum X (m + 1) ω)
  linarith [hbefore m m.lt_succ_self, hX m (by omega)]

variable [MeasurableSpace E] [OpensMeasurableSpace E] [MeasurableAdd₂ E]

/-- The inequality on the event that all terms are small, for measurable vectors. -/
private theorem measureReal_exists_lt_norm_partialSum_and_le_mul_of_measurable
    (hind : iIndepFun X μ) (hX : ∀ i, Measurable (X i)) (ht : 0 ≤ t) (hu : 0 ≤ u) (hs : 0 ≤ s)
    (hc : ∀ j ≤ N, μ.real {ω | ∃ k ∈ Finset.Icc j N,
      u < ‖partialSum X k ω - partialSum X j ω‖} ≤ c) :
    μ.real {ω | (∃ k ≤ N, t + u + s < ‖partialSum X k ω‖) ∧ ∀ i < N, ‖X i ω‖ ≤ s} ≤
      μ.real {ω | ∃ k ≤ N, t < ‖partialSum X k ω‖} * c := by
  have := hind.isProbabilityMeasure
  set D := {ω | (∃ k ≤ N, t + u + s < ‖partialSum X k ω‖) ∧ ∀ i < N, ‖X i ω‖ ≤ s}
  set F : ℕ → Set Ω := fun j ↦ {ω | t < ‖partialSum X j ω‖}
  set B : ℕ → Set Ω := fun j ↦
    {ω | ∃ k ∈ Finset.Icc j N, u < ‖partialSum X k ω - partialSum X j ω‖}
  have hSm (k : ℕ) : Measurable fun ω ↦ ‖partialSum X k ω‖ :=
    continuous_norm.measurable.comp (measurable_partialSum fun i _ ↦ hX i)
  have hF (j : ℕ) : MeasurableSet[blockSigma X (Iio j)] (F j) :=
    measurableSet_lt measurable_const (continuous_norm.measurable.comp (measurable_partialSum
      fun l hl ↦ measurable_blockSigma_of_mem (mem_Iio.2 hl)))
  have hB (j : ℕ) : MeasurableSet[blockSigma X (Ici j)] (B j) := by
    have hBj : B j = ⋃ k ∈ Finset.Icc j N, {ω | u < ‖∑ i ∈ Finset.Ico j k, X i ω‖} := by
      ext ω
      simp only [B, mem_ofPred_eq, mem_iUnion, exists_prop]
      exact exists_congr fun k ↦ and_congr_right fun hk ↦ by
        rw [partialSum_sub_partialSum X (Finset.mem_Icc.1 hk).1]
    rw [hBj]
    exact Finset.measurableSet_biUnion _ fun k _ ↦ measurableSet_lt measurable_const
      (continuous_norm.measurable.comp (Finset.measurable_sum _ fun i hi ↦
        measurable_blockSigma_of_mem (mem_Ici.2 (Finset.mem_Ico.1 hi).1)))
  have hM : (⋃ j ∈ Finset.range (N + 1), F j) = {ω | ∃ k ≤ N, t < ‖partialSum X k ω‖} := by
    ext ω
    simp [F]
  have key := hind.mul_measureReal_biUnion_le hX (s := Finset.range (N + 1)) (A := F)
    (B := fun j ↦ (B j)ᶜ) (T := {ω | ∃ k ≤ N, t < ‖partialSum X k ω‖} \ D) (c := 1 - c)
    (fun j _ ↦ hF j) (fun j _ ↦ (hB j).compl) (fun j hj ↦ by
      rw [probReal_compl_eq_one_sub (blockSigma_le _ (fun i _ ↦ hX i) _ (hB j))]
      exact sub_le_sub_left (hc j (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))) _)
    fun j hj ω hω hbefore hcomp ↦ ⟨hM ▸ mem_biUnion hj hω, fun hD ↦ hcomp
      (exists_lt_norm_sub ht hu hs hω (fun m hm ↦ not_lt.1 (hbefore m (Finset.mem_range.2
        (hm.trans (Finset.mem_range.1 hj))) hm)) hD.1 hD.2)⟩
  have hD : MeasurableSet D := by
    refine MeasurableSet.inter (s₁ := {ω | ∃ k ≤ N, t + u + s < ‖partialSum X k ω‖})
      (s₂ := {ω | ∀ i < N, ‖X i ω‖ ≤ s}) ?_ ?_
    · simp only [ofPred_exists, ofPred_and]
      exact .iUnion fun k ↦ (MeasurableSet.const _).inter
        (measurableSet_lt measurable_const (hSm k))
    · simp only [ofPred_forall]
      exact .iInter fun i ↦ .iInter fun _ ↦ measurableSet_le
        (continuous_norm.measurable.comp (hX i)) measurable_const
  have hDM : D ⊆ {ω | ∃ k ≤ N, t < ‖partialSum X k ω‖} := fun ω ⟨⟨k, hk, h⟩, _⟩ ↦
    ⟨k, hk, by linarith⟩
  rw [hM, measureReal_sdiff hDM hD] at key
  linarith

/-- **The Hoffmann-Jørgensen inequality on the event that all terms are small.** Let `X` be an
independent family in a seminormed group with partial sums `S k`, let `t, u, s ≥ 0`, and suppose
that for every `j ≤ N` some `‖S k - S j‖` with `j ≤ k ≤ N` exceeds `u` with probability at most `c`.
Then `P(∃ k ≤ N, t + u + s < ‖S k‖, and ‖X i‖ ≤ s for all i < N) ≤ P(∃ k ≤ N, t < ‖S k‖) * c`. -/
theorem measureReal_exists_lt_norm_partialSum_and_le_mul (hind : iIndepFun X μ)
    (hX : ∀ i < N, AEMeasurable (X i) μ) (ht : 0 ≤ t) (hu : 0 ≤ u) (hs : 0 ≤ s)
    (hc : ∀ j ≤ N, μ.real {ω | ∃ k ∈ Finset.Icc j N,
      u < ‖partialSum X k ω - partialSum X j ω‖} ≤ c) :
    μ.real {ω | (∃ k ≤ N, t + u + s < ‖partialSum X k ω‖) ∧ ∀ i < N, ‖X i ω‖ ≤ s} ≤
      μ.real {ω | ∃ k ≤ N, t < ‖partialSum X k ω‖} * c := by
  obtain ⟨Y, hYm, hXY, -, hindY⟩ := hind.exists_measurable_ae_eq (s := {i | i < N}) hX 0
  have hS := ae_forall_le_partialSum_eq (n := N) hXY
  have hT : ∀ᵐ ω ∂μ, ∀ i < N, X i ω = Y i ω := (ae_ball_iff (to_countable {i | i < N})).2 hXY
  have h (r : ℝ) : ∀ᵐ ω ∂μ, (∃ k ≤ N, r < ‖partialSum X k ω‖) ↔
      ∃ k ≤ N, r < ‖partialSum Y k ω‖ := hS.mono fun ω hω ↦
    exists_congr fun k ↦ and_congr_right fun hk ↦ by rw [hω k hk]
  have h1 : μ.real {ω | (∃ k ≤ N, t + u + s < ‖partialSum X k ω‖) ∧ ∀ i < N, ‖X i ω‖ ≤ s} =
      μ.real {ω | (∃ k ≤ N, t + u + s < ‖partialSum Y k ω‖) ∧ ∀ i < N, ‖Y i ω‖ ≤ s} :=
    measureReal_congr <| Filter.Eventually.set_eq <| by
      filter_upwards [h (t + u + s), hT] with ω hω hω'
      exact and_congr hω (forall₂_congr fun i hi ↦ by rw [hω' i hi])
  have h2 : μ.real {ω | ∃ k ≤ N, t < ‖partialSum X k ω‖} =
      μ.real {ω | ∃ k ≤ N, t < ‖partialSum Y k ω‖} :=
    measureReal_congr (Filter.Eventually.set_eq (h t))
  rw [h1, h2]
  refine measureReal_exists_lt_norm_partialSum_and_le_mul_of_measurable hindY hYm ht hu hs
    fun j hj ↦ le_trans (le_of_eq ?_) (hc j hj)
  exact measureReal_congr <| Filter.Eventually.set_eq <| hS.mono fun ω hω ↦
    exists_congr fun k ↦ and_congr_right fun hk ↦ by rw [hω k (Finset.mem_Icc.1 hk).2, hω j hj]

omit [MeasurableSpace E] [OpensMeasurableSpace E] [MeasurableAdd₂ E] in
/-- Either all terms are small, or one of them is large. -/
private theorem measureReal_le_add_and_forall_norm_le [IsFiniteMeasure μ] (p : Ω → Prop) :
    μ.real {ω | p ω} ≤ μ.real {ω | ∃ i < N, s < ‖X i ω‖} +
      μ.real {ω | p ω ∧ ∀ i < N, ‖X i ω‖ ≤ s} := by
  refine (measureReal_mono fun ω hω ↦ ?_).trans (measureReal_union_le _ _)
  by_cases hXs : ∀ i < N, ‖X i ω‖ ≤ s
  · exact .inr ⟨hω, hXs⟩
  · push Not at hXs
    exact .inl hXs

/-- **The Hoffmann-Jørgensen inequality** with the largest increment (Boucheron, Lugosi and
Massart, Lemma 11.13): for independent `X i` with partial sums `S k` and for `t, u, s ≥ 0`,
`P(∃ k ≤ N, t + u + s < ‖S k‖)` is at most
`P(∃ i < N, s < ‖X i‖) + P(∃ k ≤ N, t < ‖S k‖) * P(∃ j ≤ k ≤ N, u < ‖S k - S j‖)`. -/
theorem measureReal_exists_lt_norm_partialSum_le_add_mul (hind : iIndepFun X μ)
    (hX : ∀ i < N, AEMeasurable (X i) μ) (ht : 0 ≤ t) (hu : 0 ≤ u) (hs : 0 ≤ s) :
    μ.real {ω | ∃ k ≤ N, t + u + s < ‖partialSum X k ω‖} ≤
      μ.real {ω | ∃ i < N, s < ‖X i ω‖} + μ.real {ω | ∃ k ≤ N, t < ‖partialSum X k ω‖} *
        μ.real {ω | ∃ j ≤ N, ∃ k ∈ Finset.Icc j N,
          u < ‖partialSum X k ω - partialSum X j ω‖} := by
  have := hind.isProbabilityMeasure
  have h := hind.measureReal_exists_lt_norm_partialSum_and_le_mul hX ht hu hs
    (c := μ.real {ω | ∃ j ≤ N, ∃ k ∈ Finset.Icc j N,
      u < ‖partialSum X k ω - partialSum X j ω‖}) fun j hj ↦
      measureReal_mono fun ω hω ↦ ⟨j, hj, hω⟩
  exact (measureReal_le_add_and_forall_norm_le _).trans (add_le_add le_rfl h)

end Seminormed

section Symmetric

variable [SeminormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [OpensMeasurableSpace E] [MeasurableNeg E] [MeasurableAdd₂ E] {X : ℕ → Ω → E} {N : ℕ}

/-- **Lévy's inequality for the increments** after a fixed time `j ≤ N`: for independent symmetric
`X i` with partial sums `S k`, `P(∃ k ∈ [j, N], t < ‖S k - S j‖) ≤ 2 P(t < ‖S N‖)`. -/
theorem measureReal_exists_lt_norm_partialSum_sub_le (hind : iIndepFun X μ)
    (hsymm : ∀ i < N, IdentDistrib (fun ω ↦ -X i ω) (X i) μ μ) {j : ℕ} (hj : j ≤ N) (t : ℝ) :
    μ.real {ω | ∃ k ∈ Finset.Icc j N, t < ‖partialSum X k ω - partialSum X j ω‖} ≤
      2 * μ.real {ω | t < ‖partialSum X N ω‖} := by
  have := hind.isProbabilityMeasure
  -- The rotation moves the terms `X j, …, X (N - 1)` to the front.
  set σ : ℕ → ℕ := fun i ↦ if i < N - j then j + i else if i < N then i - (N - j) else i
  have hσ : Function.Injective σ := fun a b h ↦ by
    simp only [σ] at h
    split_ifs at h <;> omega
  have hσN (i : ℕ) (hi : i < N) : σ i < N := by
    simp only [σ]
    split_ifs <;> omega
  have h1 (m : ℕ) (hm : m ≤ N - j) (ω : Ω) :
      partialSum (fun i ↦ X (σ i)) m ω = partialSum X (j + m) ω - partialSum X j ω := by
    simp only [partialSum_apply, Finset.sum_range_add, add_sub_cancel_left]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    simp only [σ]
    rw [ite_eq_left ((Finset.mem_range.1 hi).trans_le hm)]
  have h2 (ω : Ω) : partialSum (fun i ↦ X (σ i)) N ω = partialSum X N ω := by
    have h3 := partialSum_add_eq_add_partialSum (fun i ↦ X (σ i)) (N - j) j ω
    rw [Nat.sub_add_cancel hj, h1 _ le_rfl, Nat.add_sub_cancel' hj] at h3
    rw [h3, sub_add_eq_add_sub, sub_eq_iff_eq_add]
    refine congrArg _ ?_
    simp only [partialSum_apply]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi' := Finset.mem_range.1 hi
    simp only [σ]
    rw [ite_eq_right (by omega), ite_eq_left (by omega), Nat.add_sub_cancel_left]
  have h := (hind.precomp hσ).measure_exists_lt_norm_partialSum_le (N := N)
    (fun i hi ↦ hsymm _ (hσN i hi)) t
  simp only [h2] at h
  have h3 := ENNReal.toReal_mono (by finiteness) h
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofNat] at h3
  refine (measureReal_mono fun ω hω ↦ ?_).trans h3
  obtain ⟨k, hk, hlt⟩ := hω
  obtain ⟨hjk, hkN⟩ := Finset.mem_Icc.1 hk
  refine ⟨k - j, by omega, ?_⟩
  rwa [h1 _ (by omega), Nat.add_sub_cancel' hjk]

/-- **The Hoffmann-Jørgensen inequality for symmetric vectors** (Boucheron, Lugosi and Massart,
Corollary 11.14, there with `t = u`): for independent symmetric `X i` with partial sums `S k` and
for `t, u, s ≥ 0`, `P(∃ k ≤ N, t + u + s < ‖S k‖)` is at most
`P(∃ i < N, s < ‖X i‖) + 4 P(t < ‖S N‖) P(u < ‖S N‖)`. -/
theorem measureReal_exists_lt_norm_partialSum_le_add_four_mul (hind : iIndepFun X μ)
    (hsymm : ∀ i < N, IdentDistrib (fun ω ↦ -X i ω) (X i) μ μ) {t u s : ℝ} (ht : 0 ≤ t)
    (hu : 0 ≤ u) (hs : 0 ≤ s) :
    μ.real {ω | ∃ k ≤ N, t + u + s < ‖partialSum X k ω‖} ≤ μ.real {ω | ∃ i < N, s < ‖X i ω‖} +
      4 * (μ.real {ω | t < ‖partialSum X N ω‖} * μ.real {ω | u < ‖partialSum X N ω‖}) := by
  have := hind.isProbabilityMeasure
  have h := hind.measureReal_exists_lt_norm_partialSum_and_le_mul
    (fun i hi ↦ (hsymm i hi).aemeasurable_snd) ht hu hs
    fun j hj ↦ hind.measureReal_exists_lt_norm_partialSum_sub_le hsymm hj u
  have h1 := ENNReal.toReal_mono (by finiteness) (hind.measure_exists_lt_norm_partialSum_le hsymm t)
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofNat] at h1
  have h2 := mul_le_mul_of_nonneg_right h1
    (mul_nonneg zero_le_two (measureReal_nonneg (μ := μ) (s := {ω | u < ‖partialSum X N ω‖})))
  have h3 := measureReal_le_add_and_forall_norm_le (μ := μ) (X := X) (N := N) (s := s)
    fun ω ↦ ∃ k ≤ N, t + u + s < ‖partialSum X k ω‖
  simp only [measureReal_def] at h h2 h3 ⊢
  linarith

end Symmetric

section Mean

/-- Integration of a tail bound with a product of two tails: if
`P(x < Z) ≤ P(α x < M) + 4 P(β x < Z) P(γ x < Z)` for `x > 0`, then
`E Z ≤ E M / α + 4 t / β + 4 P(t < Z) E Z / γ`. -/
private theorem integral_le_of_forall_measureReal_le [IsProbabilityMeasure μ] {Y M : Ω → ℝ}
    (hY : Integrable Y μ) (hM : Integrable M μ) (hY0 : ∀ ω, 0 ≤ Y ω) (hM0 : ∀ ω, 0 ≤ M ω)
    {α β γ t : ℝ} (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (ht : 0 ≤ t)
    (h : ∀ x, 0 < x → μ.real {ω | x < Y ω} ≤ μ.real {ω | α * x < M ω} +
      4 * (μ.real {ω | β * x < Y ω} * μ.real {ω | γ * x < Y ω})) :
    ∫ ω, Y ω ∂μ ≤ (∫ ω, M ω ∂μ) / α + 4 * t / β +
      4 * μ.real {ω | t < Y ω} * (∫ ω, Y ω ∂μ) / γ := by
  have hlayer {W : Ω → ℝ} (hW : Integrable W μ) (hW0 : ∀ ω, 0 ≤ W ω) {a : ℝ} (ha : 0 < a) :
      ∫⁻ x in Ioi 0, μ {ω | a * x < W ω} = ENNReal.ofReal ((∫ ω, W ω ∂μ) / a) := by
    rw [← integral_div, ofReal_integral_eq_lintegral_ofReal (hW.div_const a)
      (ae_of_all _ fun ω ↦ div_nonneg (hW0 ω) ha.le), lintegral_eq_lintegral_meas_lt μ
        (ae_of_all _ fun ω ↦ div_nonneg (hW0 ω) ha.le) (hW.div_const a).aemeasurable]
    simp only [lt_div_iff₀' ha]
  have hanti {W : Ω → ℝ} {a : ℝ} (ha : 0 < a) : Measurable fun x ↦ μ {ω | a * x < W ω} :=
    Antitone.measurable fun x y hxy ↦ measure_mono fun ω hω ↦
      (mul_le_mul_of_nonneg_left hxy ha.le).trans_lt hω
  set p := μ {ω | t < Y ω} with hp
  have hpt (x : ℝ) (hx : x ∈ Ioi (0 : ℝ)) : μ {ω | 1 * x < Y ω} ≤ μ {ω | α * x < M ω} +
      ((Ioc 0 (t / β)).indicator (fun _ ↦ 4) x + 4 * p * μ {ω | γ * x < Y ω}) := by
    have h1 : μ {ω | x < Y ω} ≤ μ {ω | α * x < M ω} +
        4 * (μ {ω | β * x < Y ω} * μ {ω | γ * x < Y ω}) := by
      rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness),
        ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_mul, ENNReal.toReal_mul]
      exact h x hx
    rw [one_mul]
    refine h1.trans (add_le_add le_rfl ?_)
    by_cases hxt : x ≤ t / β
    · rw [indicator_of_mem (mem_Ioc.2 ⟨hx, hxt⟩)]
      refine le_add_right ?_
      calc _ ≤ 4 * (1 * 1 : ℝ≥0∞) := by gcongr <;> exact prob_le_one
        _ = 4 := by norm_num
    · refine le_add_left ?_
      rw [mul_assoc]
      gcongr
      exact measure_mono fun ω hω ↦ ((div_lt_iff₀' hβ).1 (not_le.1 hxt)).trans hω
  have hint := setLIntegral_mono' (μ := volume) measurableSet_Ioi hpt
  rw [hlayer hY hY0 one_pos, lintegral_add_left (hanti hα), hlayer hM hM0 hα] at hint
  rw [lintegral_add_left (measurable_const.indicator measurableSet_Ioc),
    lintegral_const_mul _ (hanti hγ), hlayer hY hY0 hγ] at hint
  have hind : ∫⁻ x in Ioi 0, (Ioc 0 (t / β)).indicator (fun _ ↦ (4 : ℝ≥0∞)) x ≤
      ENNReal.ofReal (4 * t / β) := by
    refine (setLIntegral_le_lintegral _ _).trans_eq ?_
    rw [lintegral_indicator measurableSet_Ioc, setLIntegral_const, Real.volume_Ioc, sub_zero]
    rw [mul_div_assoc, ENNReal.ofReal_mul zero_le_four, ENNReal.ofReal_ofNat]
  have hEY : 0 ≤ ∫ ω, Y ω ∂μ := integral_nonneg hY0
  have hEM : 0 ≤ ∫ ω, M ω ∂μ := integral_nonneg hM0
  have hp4 : 4 * p * ENNReal.ofReal ((∫ ω, Y ω ∂μ) / γ) =
      ENNReal.ofReal (4 * μ.real {ω | t < Y ω} * (∫ ω, Y ω ∂μ) / γ) := by
    rw [mul_div_assoc, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul zero_le_four]
    rw [ENNReal.ofReal_ofNat, ofReal_measureReal]
  rw [hp4, div_one] at hint
  have h2 := hint.trans (add_le_add le_rfl (add_le_add hind le_rfl))
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at h2
  linarith

variable [SeminormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [OpensMeasurableSpace E] [MeasurableNeg E] [MeasurableAdd₂ E] {X : ℕ → Ω → E} {N : ℕ}

/-- **The mean of the norm of a sum of symmetric vectors** (Boucheron, Lugosi and Massart,
Corollary 11.15): for independent symmetric `X i` with integrable norms, for `S = ∑ i < N, X i` and
`t ≥ 0`, `(1 - √(4 P(t < ‖S‖))) * √(𝔼 ‖S‖) ≤ √(4 t) + √(𝔼 max_{i < N} ‖X i‖)`. The bound is
informative if `P(t < ‖S‖) < 1 / 4`. -/
theorem one_sub_mul_sqrt_integral_norm_partialSum_le (hind : iIndepFun X μ)
    (hsymm : ∀ i < N, IdentDistrib (fun ω ↦ -X i ω) (X i) μ μ)
    (hX : ∀ i < N, Integrable (fun ω ↦ ‖X i ω‖) μ) {t : ℝ} (ht : 0 ≤ t) :
    (1 - √(4 * μ.real {ω | t < ‖partialSum X N ω‖})) * √(∫ ω, ‖partialSum X N ω‖ ∂μ) ≤
      √(4 * t) + √(∫ ω, ⨆ i : Fin N, ‖X i ω‖ ∂μ) := by
  have := hind.isProbabilityMeasure
  have hsum : Integrable (fun ω ↦ ∑ i : Fin N, ‖X i ω‖) μ :=
    integrable_finsetSum _ fun i _ ↦ hX i i.isLt
  have hSm : AEMeasurable (partialSum X N) μ := by
    simp only [funext (partialSum_apply X N)]
    exact Finset.aemeasurable_fun_sum _ fun i hi ↦
      (hsymm i (Finset.mem_range.1 hi)).aemeasurable_snd
  have hY : Integrable (fun ω ↦ ‖partialSum X N ω‖) μ := by
    refine hsum.mono' (continuous_norm.measurable.comp_aemeasurable hSm).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ ?_)
    rw [norm_norm, partialSum_apply, Finset.sum_range]
    exact norm_sum_le _ _
  have hM0 (ω : Ω) : 0 ≤ ⨆ i : Fin N, ‖X i ω‖ := Real.iSup_nonneg fun i ↦ norm_nonneg _
  have hM : Integrable (fun ω ↦ ⨆ i : Fin N, ‖X i ω‖) μ := by
    refine hsum.mono' (AEMeasurable.iSup fun i : Fin N ↦
      continuous_norm.measurable.comp_aemeasurable
        (hsymm i i.isLt).aemeasurable_snd).aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (hM0 ω)]
    exact Real.iSup_le (fun i ↦ Finset.single_le_sum (f := fun i : Fin N ↦ ‖X i ω‖)
      (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ i)) (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
  have hEM : 0 ≤ ∫ ω, ⨆ i : Fin N, ‖X i ω‖ ∂μ := integral_nonneg hM0
  have hE : 0 ≤ ∫ ω, ‖partialSum X N ω‖ ∂μ := integral_nonneg fun ω ↦ norm_nonneg _
  have hp : 0 ≤ 4 * μ.real {ω | t < ‖partialSum X N ω‖} := by positivity
  -- The weights belong to the levels for the terms, and to the two levels for the sum.
  have h := le_sq_sum_sqrt_of_forall_pos (x := ∫ ω, ‖partialSum X N ω‖ ∂μ)
    (A := ![∫ ω, ⨆ i : Fin N, ‖X i ω‖ ∂μ, 4 * t,
      4 * μ.real {ω | t < ‖partialSum X N ω‖} * ∫ ω, ‖partialSum X N ω‖ ∂μ])
    (by simp [Fin.forall_fin_succ, hEM, ht, mul_nonneg hp hE]) fun w hw hw1 ↦ by
      rw [Fin.sum_univ_three] at hw1 ⊢
      refine integral_le_of_forall_measureReal_le hY hM (fun ω ↦ norm_nonneg _) hM0 (hw 0) (hw 1)
        (hw 2) ht fun x hx ↦ ?_
      have h1 := hind.measureReal_exists_lt_norm_partialSum_le_add_four_mul hsymm
        (mul_pos (hw 1) hx).le (mul_pos (hw 2) hx).le (mul_pos (hw 0) hx).le
      rw [← add_mul, ← add_mul, show w 1 + w 2 + w 0 = 1 by linarith, one_mul] at h1
      refine (measureReal_mono fun ω hω ↦ by exact ⟨N, le_rfl, hω⟩).trans (h1.trans ?_)
      refine add_le_add (measureReal_mono fun ω hω ↦ ?_) le_rfl
      obtain ⟨i, hi, h2⟩ := hω
      exact h2.trans_le
        (le_ciSup (f := fun i : Fin N ↦ ‖X i ω‖) (finite_range _).bddAbove ⟨i, hi⟩)
  rw [Fin.sum_univ_three, ← Real.sqrt_le_left (by positivity)] at h
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h
  rw [Real.sqrt_mul hp] at h
  linarith

end Mean

end ProbabilityTheory.iIndepFun
