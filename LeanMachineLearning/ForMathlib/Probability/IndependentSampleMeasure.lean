/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Prod
public import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Random sets and independent samples

Let `G` be a probability measure on `T` and `A ⊆ T × Ω` a random subset `A_ω = {t | (t, ω) ∈ A}` of
`T`. If for typical points `t₁, …, t_n` it is unlikely that at most `ε n` of them belong to `A_ω`,
then it is unlikely that `G A_ω ≤ ε / 4`. This is the argument by which Talagrand (*Mean Field
Models for Spin Glasses*, Volume II, Proposition 8.2.6) passes from finite Gaussian families to
Gibbs measures. It does not use that the randomness is Gaussian.

## Main declarations

* `MeasureTheory.one_sub_le_measureReal_pi_forall_and_pairwise`: independent samples satisfy with
  large probability a condition on each point and a condition on each pair of points.
* `MeasureTheory.measureReal_measureReal_le_le_of_sample`: the transfer from samples to `G`.
-/

@[expose] public section

namespace MeasureTheory

variable {T : Type*} [MeasurableSpace T] {G : Measure T} [IsProbabilityMeasure G]
  {ι : Type*} [Fintype ι]

/-- If `G B ≥ 1 - η` and `(G ⊗ G) D ≥ 1 - η`, then `n` independent samples of `G` all belong to `B`
and all their pairs belong to `D` with probability at least `1 - n² η`. -/
theorem one_sub_le_measureReal_pi_forall_and_pairwise {B : Set T} {D : Set (T × T)}
    (hB : MeasurableSet B) (hD : MeasurableSet D) {η : ℝ} (hBη : 1 - η ≤ G.real B)
    (hDη : 1 - η ≤ (G.prod G).real D) :
    1 - (Fintype.card ι : ℝ) ^ 2 * η ≤ (Measure.pi fun _ : ι => G).real
      {t | (∀ a, t a ∈ B) ∧ ∀ a a', a ≠ a' → (t a, t a') ∈ D} := by
  classical
  let E : ι × ι → Set (ι → T) := fun q =>
    if q.1 = q.2 then (fun t => t q.1) ⁻¹' Bᶜ else (fun t => (t q.1, t q.2)) ⁻¹' Dᶜ
  have hE (q : ι × ι) : (Measure.pi fun _ : ι => G).real (E q) ≤ η := by
    by_cases h : q.1 = q.2
    · have h1 := (measurePreserving_eval (fun _ : ι => G) q.1).measureReal_preimage
        hB.compl.nullMeasurableSet
      simp only [E, ite_eq_left h]
      refine h1.trans_le ?_
      rw [probReal_compl_eq_one_sub hB]
      linarith
    · have h1 := (TauCeti.measurePreserving_eval_pair (fun _ : ι => G)
        h).measureReal_preimage hD.compl.nullMeasurableSet
      simp only [E, ite_eq_right h]
      refine h1.trans_le ?_
      rw [probReal_compl_eq_one_sub hD]
      linarith
  have hunion : (Measure.pi fun _ : ι => G).real (⋃ q, E q) ≤ (Fintype.card ι : ℝ) ^ 2 * η := by
    refine (measureReal_iUnion_fintype_le E).trans ((Finset.sum_le_card_nsmul _ _ η
      fun q _ => hE q).trans_eq ?_)
    simp [pow_two]
  have hcover : Set.univ ⊆
      {t : ι → T | (∀ a, t a ∈ B) ∧ ∀ a a', a ≠ a' → (t a, t a') ∈ D} ∪ ⋃ q, E q := by
    intro t _
    by_contra h
    simp only [Set.mem_union, Set.mem_iUnion, not_or, not_exists] at h
    refine h.1 ⟨fun a => ?_, fun a a' ha => ?_⟩
    · simpa [E] using h.2 (a, a)
    · simpa [E, ha] using h.2 (a, a')
  have h1 := (measureReal_mono (μ := Measure.pi fun _ : ι => G) hcover).trans
    (measureReal_union_le _ _)
  rw [probReal_univ] at h1
  linarith

/-- **Markov's inequality for the number of samples in a set.** If `G A ≤ ε / 4`, then at least
`ε n` of `n` independent samples of `G` belong to `A` with probability at most `1 / 4`. -/
theorem measureReal_pi_le_card_filter_mem_le [Nonempty ι] {A : Set T} [DecidablePred (· ∈ A)]
    (hA : MeasurableSet A) {ε : ℝ} (hε : 0 < ε) (hAε : G.real A ≤ ε / 4) :
    (Measure.pi fun _ : ι => G).real
      {t | ε * Fintype.card ι ≤ ((Finset.univ.filter fun a => t a ∈ A).card : ℝ)} ≤ 1 / 4 := by
  have hn : 0 < (Fintype.card ι : ℝ) := Nat.cast_pos.2 Fintype.card_pos
  have hcard (t : ι → T) : ((Finset.univ.filter fun a => t a ∈ A).card : ℝ) =
      ∑ a, ((fun t => t a) ⁻¹' A).indicator (fun _ => (1 : ℝ)) t := by
    simp only [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    exact Finset.sum_congr rfl fun a _ => by by_cases h : t a ∈ A <;> simp [h]
  have hm (a : ι) : MeasurableSet ((fun t : ι → T => t a) ⁻¹' A) := measurable_pi_apply a hA
  have hi (a : ι) : Integrable (((fun t : ι → T => t a) ⁻¹' A).indicator fun _ => (1 : ℝ))
      (Measure.pi fun _ : ι => G) := (integrable_const _).indicator (hm a)
  have hmean : ∫ t, ((Finset.univ.filter fun a => t a ∈ A).card : ℝ)
      ∂(Measure.pi fun _ : ι => G) = Fintype.card ι * G.real A := by
    simp only [hcard]
    rw [integral_finsetSum _ fun a _ => hi a]
    simp only [integral_indicator_const _ (hm _), smul_eq_mul, mul_one,
      (measurePreserving_eval (fun _ : ι => G) _).measureReal_preimage hA.nullMeasurableSet]
    simp
  have h1 := mul_meas_ge_le_integral_of_nonneg (μ := Measure.pi fun _ : ι => G)
    (f := fun t => ((Finset.univ.filter fun a => t a ∈ A).card : ℝ))
    (.of_forall fun t => Nat.cast_nonneg _) (by
      simp only [hcard]
      exact integrable_finsetSum _ fun a _ => hi a) (ε * Fintype.card ι)
  rw [hmean] at h1
  refine le_of_mul_le_mul_left (h1.trans ?_) (mul_pos hε hn)
  linarith [mul_le_mul_of_nonneg_left hAε hn.le]

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- **From samples to the measure.** Let `A ⊆ T × Ω` be measurable, and let `Q` be a set of
`n`-tuples with probability at least `1 / 2` under `G ^ n`. Suppose that for every tuple `t ∈ Q` the
probability that at most `ε n` of the points `t a` belong to `A_ω = {x | (x, ω) ∈ A}` is at
most `p`. Then `G A_ω ≤ ε / 4` with probability at most `4 p`. -/
theorem measureReal_measureReal_le_le_of_sample [Nonempty ι] {A : Set (T × Ω)}
    [DecidablePred (· ∈ A)] (hA : MeasurableSet A) {Q : Set (ι → T)} (hQm : MeasurableSet Q)
    (hQ : 1 / 2 ≤ (Measure.pi fun _ : ι => G).real Q) {ε p : ℝ} (hε : 0 < ε)
    (hp : ∀ t ∈ Q, P.real {ω | ((Finset.univ.filter fun a => (t a, ω) ∈ A).card : ℝ) ≤
      ε * Fintype.card ι} ≤ p) :
    P.real {ω | G.real {x | (x, ω) ∈ A} ≤ ε / 4} ≤ 4 * p := by
  set μ := Measure.pi fun _ : ι => G
  have hp0 : 0 ≤ p := by
    obtain ⟨t, ht⟩ : Q.Nonempty := by
      refine Set.ne_empty_iff_nonempty.1 fun h => ?_
      rw [h, measureReal_empty] at hQ
      norm_num at hQ
    exact measureReal_nonneg.trans (hp t ht)
  have hcardm : Measurable fun z : (ι → T) × Ω =>
      ((Finset.univ.filter fun a => (z.1 a, z.2) ∈ A).card : ℝ) := by
    have h1 (z : (ι → T) × Ω) : ((Finset.univ.filter fun a => (z.1 a, z.2) ∈ A).card : ℝ) =
        ∑ a, A.indicator (fun _ => (1 : ℝ)) (z.1 a, z.2) := by
      simp only [Finset.card_filter, Set.indicator_apply, Nat.cast_sum,
      Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    simp only [h1]
    exact Finset.measurable_fun_sum _ fun a _ => (measurable_const.indicator hA).comp
      (((measurable_pi_apply a).comp measurable_fst).prodMk measurable_snd)
  set S : Set ((ι → T) × Ω) := {z | z.1 ∈ Q ∧
    ((Finset.univ.filter fun a => (z.1 a, z.2) ∈ A).card : ℝ) ≤ ε * Fintype.card ι}
  have hS : MeasurableSet S :=
    (measurable_fst hQm).inter (measurableSet_le hcardm measurable_const)
  have hSp : ∫⁻ ω, μ ((fun t => (t, ω)) ⁻¹' S) ∂P ≤ ENNReal.ofReal p := by
    rw [← Measure.prod_apply_symm hS, Measure.prod_apply hS]
    refine (lintegral_mono (g := fun _ => ENNReal.ofReal p) fun t => ?_).trans_eq (by simp [μ])
    by_cases ht : t ∈ Q
    · rw [← ofReal_measureReal]
      refine ENNReal.ofReal_le_ofReal ((measureReal_mono fun ω hω => ?_).trans (hp t ht))
      exact hω.2
    · have : Prod.mk t ⁻¹' S = ∅ := Set.eq_empty_of_forall_notMem fun ω hω => ht hω.1
      simp [this]
  have hsub : {ω | G.real {x | (x, ω) ∈ A} ≤ ε / 4} ⊆
      {ω | ENNReal.ofReal (1 / 4) ≤ μ ((fun t => (t, ω)) ⁻¹' S)} := by
    intro ω hω
    have h1 := measureReal_pi_le_card_filter_mem_le (ι := ι) (G := G)
      (A := {x | (x, ω) ∈ A}) (measurable_prodMk_right hA) hε hω
    have h2 : Q ⊆ ((fun t => (t, ω)) ⁻¹' S) ∪ {t | ε * Fintype.card ι ≤
        ((Finset.univ.filter fun a => t a ∈ {x | (x, ω) ∈ A}).card : ℝ)} := fun t ht =>
      (le_total _ _).imp (fun h => ⟨ht, h⟩) fun h => h
    have h3 := (measureReal_mono (μ := μ) h2).trans (measureReal_union_le _ _)
    refine ENNReal.ofReal_le_of_le_toReal ?_
    change 1 / 4 ≤ μ.real _
    linarith
  have h4 := (mul_meas_ge_le_lintegral₀ (μ := P)
    (measurable_measure_prodMk_right hS).aemeasurable (ENNReal.ofReal (1 / 4))).trans hSp
  have h5 := (mul_le_mul_right (measure_mono hsub) (ENNReal.ofReal (1 / 4))).trans h4
  rw [← ofReal_measureReal, ← ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_le_ofReal_iff hp0]
    at h5
  linarith

end MeasureTheory
