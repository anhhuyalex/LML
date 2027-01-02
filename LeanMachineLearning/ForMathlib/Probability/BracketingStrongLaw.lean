/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Probability.HasLaw

import Mathlib.Probability.StrongLaw

/-!
# The uniform strong law of large numbers by bracketing

A class of integrable functions `f t` satisfies the strong law of large numbers uniformly in `t`
if for every `ε > 0` finitely many brackets `[l, u]` with `∫ u - ∫ l ≤ ε` cover the class. The
class may be uncountable, and only pairwise independence of the samples is used.

## Main results

* `ProbabilityTheory.ae_tendstoUniformly_inv_mul_sum_of_brackets`: classes of functions.
* `ProbabilityTheory.ae_tendstoUniformly_inv_mul_sum_indicator_of_brackets`: classes of sets.
* `ProbabilityTheory.exists_finset_brackets_of_monotone`: brackets for monotone families of sets.
* `ProbabilityTheory.ae_tendstoUniformly_inv_mul_sum_indicator_Iic`: the Glivenko–Cantelli theorem
  for the empirical distribution function.

## References

* R. van Handel, *Probability in High Dimension*, version of December 2016, Problem 7.10: uniform
  laws of large numbers for classes of infinite VC dimension. The theorem on the empirical
  distribution function is quoted in Problem 7.11.
-/

public section

open Filter Finset MeasureTheory
open scoped Topology

namespace ProbabilityTheory

variable {Ω Z T : Type*} [MeasurableSpace Ω] [MeasurableSpace Z] {P : Measure Ω} {μ : Measure Z}
  {Y : ℕ → Ω → Z}

private theorem ae_tendsto_inv_mul_sum (hY : ∀ i, HasLaw (Y i) μ P)
    (hindep : Pairwise (Function.onFun (fun X X' => X ⟂ᵢ[P] X') Y)) {g : Z → ℝ}
    (hg : Integrable g μ) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ i ∈ range n, g (Y i ω)) atTop
      (𝓝 (∫ x, g x ∂μ)) := by
  have hm (i) : AEMeasurable g (P.map (Y i)) := (hY i).map_eq ▸ hg.aemeasurable
  have h := strong_law_ae (fun i ω => g (Y i ω)) ((hY 0).integrable_comp hg)
    (fun i j hij => (hindep hij).comp₀ (hY i).aemeasurable (hY j).aemeasurable (hm i) (hm j))
    fun i => ((hY i).identDistrib (hY 0)).comp_of_aemeasurable (hm i)
  have h0 : ∫ ω, g (Y 0 ω) ∂P = ∫ x, g x ∂μ := (hY 0).integral_comp hg.1
  simpa only [smul_eq_mul, h0] using h

/-- **The uniform strong law of large numbers by bracketing**: if for every `ε > 0` finitely many
brackets `[l, u]` with `∫ u - ∫ l ≤ ε` cover the class of integrable functions `f t`, then almost
surely the averages of `f t` over the sample converge to `∫ f t`, uniformly in `t`. -/
theorem ae_tendstoUniformly_inv_mul_sum_of_brackets (hY : ∀ i, HasLaw (Y i) μ P)
    (hindep : Pairwise (Function.onFun (fun X X' => X ⟂ᵢ[P] X') Y)) {f : T → Z → ℝ}
    (hf : ∀ t, Integrable (f t) μ)
    (hB : ∀ ε > 0, ∃ B : Finset ((Z → ℝ) × (Z → ℝ)),
      (∀ b ∈ B, Integrable b.1 μ ∧ Integrable b.2 μ ∧ ∫ x, b.2 x ∂μ - ∫ x, b.1 x ∂μ ≤ ε) ∧
        ∀ t, ∃ b ∈ B, b.1 ≤ f t ∧ f t ≤ b.2) :
    ∀ᵐ ω ∂P, TendstoUniformly (fun (n : ℕ) t => (n : ℝ)⁻¹ * ∑ i ∈ range n, f t (Y i ω))
      (fun t => ∫ x, f t x ∂μ) atTop := by
  choose! B hBint hBcov using hB
  have hae : ∀ᵐ ω ∂P, ∀ m : ℕ, ∀ b ∈ B (1 / (m + 1)),
      Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ i ∈ range n, b.1 (Y i ω)) atTop (𝓝 (∫ x, b.1 x ∂μ)) ∧
      Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ i ∈ range n, b.2 (Y i ω)) atTop (𝓝 (∫ x, b.2 x ∂μ)) :=
    ae_all_iff.2 fun m => (B _).eventually_all.2 fun b hb => by
      obtain ⟨h1, h2, -⟩ := hBint _ Nat.one_div_pos_of_nat b hb
      exact (ae_tendsto_inv_mul_sum hY hindep h1).and (ae_tendsto_inv_mul_sum hY hindep h2)
  filter_upwards [hae] with ω hω
  refine Metric.tendstoUniformly_iff.2 fun ε hε => ?_
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt (half_pos hε)
  have hev : ∀ᶠ n : ℕ in atTop, ∀ b ∈ B (1 / (m + 1)),
      ∫ x, b.1 x ∂μ - ε / 2 < (n : ℝ)⁻¹ * ∑ i ∈ range n, b.1 (Y i ω) ∧
        (n : ℝ)⁻¹ * ∑ i ∈ range n, b.2 (Y i ω) < ∫ x, b.2 x ∂μ + ε / 2 :=
    (B _).eventually_all.2 fun b hb =>
      ((hω m b hb).1.eventually_const_lt (sub_lt_self _ (half_pos hε))).and
        ((hω m b hb).2.eventually_lt_const (lt_add_of_pos_right _ (half_pos hε)))
  filter_upwards [hev] with n hn t
  obtain ⟨b, hb, hl, hu⟩ := hBcov _ Nat.one_div_pos_of_nat t
  obtain ⟨h1, h2, hgap⟩ := hBint _ Nat.one_div_pos_of_nat b hb
  have hmean (g g' : Z → ℝ) (h : g ≤ g') : (n : ℝ)⁻¹ * ∑ i ∈ range n, g (Y i ω) ≤
      (n : ℝ)⁻¹ * ∑ i ∈ range n, g' (Y i ω) :=
    mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => h _) (by positivity)
  rw [dist_comm, Real.dist_eq, abs_lt]
  constructor
  · linarith only [(hn b hb).1, hmean _ _ hl, hgap, hm, integral_mono (hf t) h2 hu]
  · linarith only [(hn b hb).2, hmean _ _ hu, hgap, hm, integral_mono h1 (hf t) hl]

/-- **The uniform strong law of large numbers for a class of sets**: if for every `ε > 0` finitely
many pairs `L ⊆ U` of measurable sets with `μ (U \ L) ≤ ε` bracket the class, then almost surely the
empirical frequencies converge to the probabilities, uniformly over the class. -/
theorem ae_tendstoUniformly_inv_mul_sum_indicator_of_brackets [IsFiniteMeasure μ]
    (hY : ∀ i, HasLaw (Y i) μ P)
    (hindep : Pairwise (Function.onFun (fun X X' => X ⟂ᵢ[P] X') Y)) {A : T → Set Z}
    (hA : ∀ t, NullMeasurableSet (A t) μ)
    (hB : ∀ ε > 0, ∃ B : Finset (Set Z × Set Z),
      (∀ b ∈ B, MeasurableSet b.1 ∧ MeasurableSet b.2 ∧ μ.real (b.2 \ b.1) ≤ ε) ∧
        ∀ t, ∃ b ∈ B, b.1 ⊆ A t ∧ A t ⊆ b.2) :
    ∀ᵐ ω ∂P, TendstoUniformly
      (fun (n : ℕ) t => (n : ℝ)⁻¹ * ∑ i ∈ range n, (A t).indicator 1 (Y i ω))
      (fun t => μ.real (A t)) atTop := by
  classical
  have h := ae_tendstoUniformly_inv_mul_sum_of_brackets hY hindep
    (f := fun t => (A t).indicator (1 : Z → ℝ))
    (fun t => (integrable_const (1 : ℝ)).indicator₀ (hA t)) fun ε hε => by
      obtain ⟨B, hB1, hB2⟩ := hB ε hε
      refine ⟨B.image fun b => (b.1.indicator 1, b.2.indicator 1), ?_, fun t => ?_⟩
      · simp only [mem_image, forall_exists_index, and_imp]
        rintro _ b hb rfl
        obtain ⟨h1, h2, h3⟩ := hB1 b hb
        refine ⟨(integrable_const (1 : ℝ)).indicator h1,
          (integrable_const (1 : ℝ)).indicator h2, ?_⟩
        rw [integral_indicator_one h1, integral_indicator_one h2]
        exact (le_measureReal_sdiff ..).trans h3
      obtain ⟨b, hb, hl, hu⟩ := hB2 t
      exact ⟨_, mem_image_of_mem _ hb, Set.indicator_le_indicator_of_subset hl fun _ => zero_le_one,
        Set.indicator_le_indicator_of_subset hu fun _ => zero_le_one⟩
  have hint (t : T) : ∫ x, (A t).indicator (1 : Z → ℝ) x ∂μ = μ.real (A t) := by
    rw [integral_indicator₀ (hA t)]
    simp
  simpa only [hint] using h

/-! ### Monotone families of sets -/

section Monotone

variable [LinearOrder T] [TopologicalSpace T] [OrderTopology T] [SecondCountableTopology T]
  {A : T → Set Z}

/-- The union and the intersection of the sets `A t` for `t` in an interval `S`, for a monotone
family of measurable sets: their measures differ by at most the oscillation of `μ (A t)` on `S`. -/
private theorem measurableSet_and_measureReal_sdiff_le [IsFiniteMeasure μ] (hA : Monotone A)
    (hAm : ∀ t, MeasurableSet (A t)) {S : Set T} (hS : S.OrdConnected) {a b : ℝ} (ha : 0 ≤ a)
    (hab : a ≤ b) (h : ∀ t ∈ S, a ≤ μ.real (A t) ∧ μ.real (A t) ≤ b) :
    MeasurableSet (⋂ t : S, A t) ∧ MeasurableSet (⋃ t : S, A t) ∧
      μ.real ((⋃ t : S, A t) \ ⋂ t : S, A t) ≤ b - a := by
  rcases isEmpty_or_nonempty S with hSe | hSn
  · simpa using hab
  have hA' : Monotone fun t : S => A t := fun s t hst => hA hst
  obtain ⟨x, -, hx⟩ := exists_seq_monotone_tendsto_atTop_atTop S
  obtain ⟨y, -, hy⟩ := exists_seq_antitone_tendsto_atTop_atBot S
  have hU : ⋃ t : S, A t = ⋃ n, A (x n) := (hA'.iUnion_comp_tendsto_atTop hx).symm
  have hL : ⋂ t : S, A t = ⋂ n, A (y n) := (hA'.iInter_comp_tendsto_atBot hy).symm
  have hUm : MeasurableSet (⋃ t : S, A t) := hU ▸ .iUnion fun n => hAm _
  have hLm : MeasurableSet (⋂ t : S, A t) := hL ▸ .iInter fun n => hAm _
  refine ⟨hLm, hUm, ?_⟩
  have hsub : ⋂ t : S, A t ⊆ ⋃ t : S, A t :=
    (Set.iInter_subset _ (Classical.arbitrary S)).trans (Set.subset_iUnion (fun t : S => A t) _)
  rw [measureReal_sdiff hsub hLm]
  refine sub_le_sub ?_ ?_
  · refine ENNReal.toReal_le_of_le_ofReal (ha.trans hab) ?_
    rw [hA'.measure_iUnion]
    exact iSup_le fun t => (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _)
      (ha.trans hab)).2 (h t t.property).2
  · rw [measureReal_def, ← ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _),
      hA'.measure_iInter (fun t => (hAm t).nullMeasurableSet)
        ⟨Classical.arbitrary S, measure_ne_top _ _⟩]
    exact le_iInf fun t => (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).2
      (h t t.property).1

/-- **Finitely many brackets for a monotone family of sets**, e.g. the half-lines. -/
theorem exists_finset_brackets_of_monotone [IsFiniteMeasure μ] (hA : Monotone A)
    (hAm : ∀ t, MeasurableSet (A t)) {ε : ℝ} (hε : 0 < ε) :
    ∃ B : Finset (Set Z × Set Z),
      (∀ b ∈ B, MeasurableSet b.1 ∧ MeasurableSet b.2 ∧ μ.real (b.2 \ b.1) ≤ ε) ∧
        ∀ t, ∃ b ∈ B, b.1 ⊆ A t ∧ A t ⊆ b.2 := by
  -- the parameters for which the measure lies between `j ε` and `(j + 1) ε`
  let S (j : ℕ) : Set T := {t | ⌊μ.real (A t) / ε⌋₊ = j}
  have hmono : Monotone fun t => ⌊μ.real (A t) / ε⌋₊ := fun s t hst =>
    Nat.floor_mono (div_le_div_of_nonneg_right (measureReal_mono (hA hst)) hε.le)
  have hS (j : ℕ) : (S j).OrdConnected := ⟨fun s hs t ht u hu =>
    le_antisymm ((hmono hu.2).trans_eq ht) (hs.symm.trans_le (hmono hu.1))⟩
  refine ⟨(range (⌊μ.real Set.univ / ε⌋₊ + 1)).image fun j => (⋂ t : S j, A t, ⋃ t : S j, A t),
    ?_, fun t => ?_⟩
  · simp only [mem_image, forall_exists_index, and_imp]
    rintro _ j - rfl
    have h := measurableSet_and_measureReal_sdiff_le (μ := μ) hA hAm (hS j) (a := j * ε)
      (b := (j + 1) * ε) (by positivity) (by gcongr; linarith) fun t ht => by
        have h0 : 0 ≤ μ.real (A t) / ε := by positivity
        have hj : ⌊μ.real (A t) / ε⌋₊ = j := ht
        rw [← le_div_iff₀ hε, ← div_le_iff₀ hε, ← hj]
        exact ⟨Nat.floor_le h0, (Nat.lt_floor_add_one _).le⟩
    exact ⟨h.1, h.2.1, h.2.2.trans_eq (by ring)⟩
  · refine ⟨_, mem_image_of_mem _ (mem_range.2 (Nat.lt_succ_of_le (Nat.floor_mono
      (div_le_div_of_nonneg_right (measureReal_mono (Set.subset_univ (A t))) hε.le)))), ?_, ?_⟩
    · exact Set.iInter_subset (fun s : S _ => A s) ⟨t, rfl⟩
    · exact Set.subset_iUnion (fun s : S _ => A s) ⟨t, rfl⟩

/-- **The Glivenko–Cantelli theorem**: for pairwise independent samples with an arbitrary law on a
second-countable linear order, almost surely the empirical distribution functions converge uniformly
to the distribution function. -/
theorem ae_tendstoUniformly_inv_mul_sum_indicator_Iic [MeasurableSpace T] [OpensMeasurableSpace T]
    {ν : Measure T} [IsFiniteMeasure ν] {X : ℕ → Ω → T} (hX : ∀ i, HasLaw (X i) ν P)
    (hindep : Pairwise (Function.onFun (fun X X' => X ⟂ᵢ[P] X') X)) :
    ∀ᵐ ω ∂P, TendstoUniformly
      (fun (n : ℕ) t => (n : ℝ)⁻¹ * ∑ i ∈ range n, (Set.Iic t).indicator 1 (X i ω))
      (fun t => ν.real (Set.Iic t)) atTop :=
  ae_tendstoUniformly_inv_mul_sum_indicator_of_brackets hX hindep
    (fun _ => measurableSet_Iic.nullMeasurableSet)
    fun _ hε => exists_finset_brackets_of_monotone (fun _ _ h => Set.Iic_subset_Iic.2 h)
      (fun _ => measurableSet_Iic) hε

end Monotone

end ProbabilityTheory
