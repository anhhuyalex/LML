/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.TsumNonneg
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Choosing parameters at which averaged statements hold

A statement that holds on average over a random parameter `x` holds for some value of `x`. If one
function `A` has to stay near its mean and another function `Δ ≥ 0` has to be small, the first
moment method for `A + r Δ`, with the weight `r = (𝔼 Δ)^{-1/2}`, gives one value of `x` for both.
The asymptotic version treats countably many functions at once, along any filter.

## Main declarations

* `MeasureTheory.exists_le_integral_add_sqrt_and_le`: one function `Δ`.
* `MeasureTheory.exists_measurableSet_tendsto_one_and_forall_tendsto_of_tendsto_integral_abs`:
  sets of almost full measure on which countably many functions with small absolute means are
  small.
* `MeasureTheory.exists_eventually_mem_of_tendsto_measureReal_one`: points in such sets at which a
  given function is near its mean.
* `MeasureTheory.eventually_sub_le_integral_of_forall_seq`: a lower bound for means from lower
  bounds at good parameters along sequences.
* `MeasureTheory.eventually_sub_le_integral_of_ae_forall_eventually`: a lower bound for means from
  the same lower bound at almost every point.
* `MeasureTheory.exists_forall_tendsto_of_tendsto_integral_abs`: a family of probability spaces
  and countably many functions whose absolute means tend to zero.

## References

* [D. Panchenko, *The Sherrington-Kirkpatrick Model*, Springer, 2013], Lemma 3.3.
-/

@[expose] public section

open Filter Topology

namespace MeasureTheory

/-- **A choice of parameters, one function.**  Let `A` be bounded below by `m`, let `Δ ≥ 0`, and let
`p` hold almost surely.  Then there is a point `x` with `p x` at which `A` is at most
`𝔼 A + √(𝔼 Δ)` and `Δ` is at most `𝔼 Δ + (𝔼 A - m) √(𝔼 Δ)`. -/
theorem exists_le_integral_add_sqrt_and_le {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {A Δ : X → ℝ} (hA : Integrable A μ) (hΔ : Integrable Δ μ)
    (hΔ0 : 0 ≤ᵐ[μ] Δ) {m : ℝ} (hm : ∀ᵐ x ∂μ, m ≤ A x) {p : X → Prop} (hp : ∀ᵐ x ∂μ, p x) :
    ∃ x, p x ∧ A x ≤ (∫ y, A y ∂μ) + √(∫ y, Δ y ∂μ) ∧
      Δ x ≤ (∫ y, Δ y ∂μ) + ((∫ y, A y ∂μ) - m) * √(∫ y, Δ y ∂μ) := by
  rcases (integral_nonneg_of_ae hΔ0).eq_or_lt with h0 | h0
  · obtain ⟨x, hx, hpx, hx0⟩ := ((frequently_ae_iff.2
      (measure_le_integral_pos hA).ne').and_eventually (hp.and
        ((integral_eq_zero_iff_of_nonneg_ae hΔ0 hΔ).1 h0.symm))).exists
    exact ⟨x, hpx, by simpa [← h0] using hx, by simpa [← h0] using hx0.le⟩
  set r := √(∫ y, Δ y ∂μ)
  have hr : 0 < r := Real.sqrt_pos.2 h0
  have hrr : r⁻¹ * ∫ y, Δ y ∂μ = r := by
    rw [inv_mul_eq_iff_eq_mul₀ hr.ne', Real.mul_self_sqrt h0.le]
  obtain ⟨x, hx, hpx, hx0, hmx⟩ := ((frequently_ae_iff.2 (measure_le_integral_pos
    (hA.add (hΔ.const_mul r⁻¹))).ne').and_eventually (hp.and (hΔ0.and hm))).exists
  simp only [Pi.add_apply] at hx
  rw [integral_add hA (hΔ.const_mul r⁻¹), integral_const_mul, hrr] at hx
  refine ⟨x, hpx, by linarith [mul_nonneg (inv_pos.2 hr).le hx0], ?_⟩
  have h1 : r⁻¹ * Δ x ≤ (∫ y, A y ∂μ) - m + r := by linarith
  rw [inv_mul_le_iff₀ hr, mul_add, Real.mul_self_sqrt h0.le] at h1
  linarith

/-- Shared weighted-sum construction controlling countably many functions whose absolute means
tend to `0`. -/
private theorem exists_weighted_min_abs_tendsto_zero {ι J : Type*} [Countable J] {l : Filter ι}
    {X : ι → Type*} [∀ i, MeasurableSpace (X i)] {μ : ∀ i, Measure (X i)}
    [∀ i, IsProbabilityMeasure (μ i)] {D : J → ∀ i, X i → ℝ}
    (hD : ∀ j i, Integrable (D j i) (μ i))
    (hlim : ∀ j, Tendsto (fun i => ∫ x, |D j i x| ∂μ i) l (𝓝 0)) :
    ∃ S : ∀ i, X i → ℝ,
      (∀ i x, 0 ≤ S i x) ∧
      (∀ i, Integrable (S i) (μ i)) ∧
      Tendsto (fun i => ∫ x, S i x ∂μ i) l (𝓝 0) ∧
      (∀ (x : ∀ i, X i), Tendsto (fun i => S i (x i)) l (𝓝 0) →
        ∀ j, Tendsto (fun i => D j i (x i)) l (𝓝 0)) ∧
      (∀ i, (∀ j, Measurable (D j i)) → Measurable (S i)) := by
  have := Encodable.ofCountable J
  obtain ⟨w, hw0, c, hw, -⟩ := posSumOfEncodable one_pos J
  let F : J → ∀ i, X i → ℝ := fun j i x => w j * min 1 |D j i x|
  have hF0 : ∀ j i x, 0 ≤ F j i x := fun j i x =>
    mul_nonneg (hw0 j).le (le_min zero_le_one (abs_nonneg _))
  have hF1 : ∀ j i x, F j i x ≤ w j := fun j i x =>
    mul_le_of_le_one_right (hw0 j).le (min_le_left _ _)
  have hFs : ∀ i x, Summable fun j => F j i x := fun i x =>
    .of_nonneg_of_le (fun j => hF0 j i x) (fun j => hF1 j i x) hw.summable
  have hFi : ∀ j i, Integrable (F j i) (μ i) := fun j i =>
    ((integrable_const (1 : ℝ)).inf (hD j i).abs).const_mul _
  have hFl : ∀ j i, ∫ x, F j i x ∂μ i ≤ w j := fun j i =>
    (integral_mono (hFi j i) (integrable_const _) (hF1 j i)).trans_eq (by simp)
  have hsum : ∀ i, Summable fun j => ∫ x, ‖F j i x‖ ∂μ i := fun i => by
    simp only [Real.norm_eq_abs, abs_of_nonneg (hF0 _ _ _)]
    exact .of_nonneg_of_le (fun j => integral_nonneg (hF0 j i)) (fun j => hFl j i) hw.summable
  have hS : ∀ i, Integrable (fun x => ∑' j, F j i x) (μ i) := fun i =>
    (ae_summable_and_integrable_tsum_of_summable_integral_norm (fun j => hFi j i) (hsum i)).2
  have hε : Tendsto (fun i => ∫ x, ∑' j, F j i x ∂μ i) l (𝓝 0) := by
    simp only [fun i => (integral_tsum_of_summable_integral_norm (fun j => hFi j i) (hsum i)).symm]
    rw [← tsum_zero (α := ℝ) (β := J)]
    refine tendsto_tsum_of_dominated_convergence hw.summable (fun j => ?_)
      (.of_forall fun i j => ?_)
    · refine squeeze_zero (fun i => integral_nonneg (hF0 j i)) (fun i => ?_)
        (by simpa using (hlim j).const_mul (w j))
      rw [← integral_const_mul]
      exact integral_mono (hFi j i) ((hD j i).abs.const_mul _) fun x =>
        mul_le_mul_of_nonneg_left (min_le_right _ _) (hw0 j).le
    · rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg (hF0 j i))]
      exact hFl j i
  refine ⟨fun i x => ∑' j, F j i x, fun i x => tsum_nonneg fun j => hF0 j i x, hS, hε,
    fun x hSx j => ?_, fun i hDm => Measurable.tsum fun j =>
      measurable_const.mul (measurable_const.min (continuous_abs.measurable.comp (hDm j)))⟩
  have h1 : Tendsto (fun i => min 1 |D j i (x i)|) l (𝓝 0) := by
    refine squeeze_zero (fun i => le_min zero_le_one (abs_nonneg _)) (fun i => ?_)
      (by simpa using hSx.const_mul (w j)⁻¹)
    rw [← inv_mul_cancel_left₀ (hw0 j).ne' (min 1 _)]
    exact mul_le_mul_of_nonneg_left ((hFs i (x i)).le_tsum j fun k _ => hF0 k i _)
      (inv_pos.2 (hw0 j)).le
  refine (tendsto_zero_iff_abs_tendsto_zero _).2 (h1.congr' ?_)
  filter_upwards [h1.eventually (gt_mem_nhds one_pos)] with i hi
  exact min_eq_right ((min_lt_iff.1 hi).resolve_left (lt_irrefl _)).le

/-- **Uniform good parameter sets for countably many functions.**  For every `i`, let `D j i` be
measurable integrable functions on a probability space `(X i, μ i)` whose absolute means tend to
`0` along a filter `l` for every `j` in a countable type `J`.  Then there exist measurable sets
`G i ⊆ X i` with `μ i (G i) → 1` such that for *every* sequence `x i` eventually lying in `G i`,
`D j i (x i) → 0` for all `j`.

This is the uniform-set strengthening of `exists_forall_tendsto_of_tendsto_integral_abs` (needed
when averaging over parameters outside the limit, as in OpenAI Lemma 6.1). -/
theorem exists_measurableSet_tendsto_one_and_forall_tendsto_of_tendsto_integral_abs
    {ι J : Type*} [Countable J] {l : Filter ι}
    {X : ι → Type*} [∀ i, MeasurableSpace (X i)] {μ : ∀ i, Measure (X i)}
    [∀ i, IsProbabilityMeasure (μ i)]
    {D : J → ∀ i, X i → ℝ} (hDm : ∀ j i, Measurable (D j i))
    (hD : ∀ j i, Integrable (D j i) (μ i))
    (hlim : ∀ j, Tendsto (fun i => ∫ x, |D j i x| ∂μ i) l (𝓝 0)) :
    ∃ G : ∀ i, Set (X i), (∀ i, MeasurableSet (G i)) ∧
      Tendsto (fun i => (μ i).real (G i)) l (𝓝 1) ∧
      ∀ (x : ∀ i, X i), (∀ᶠ i in l, x i ∈ G i) →
        ∀ j, Tendsto (fun i => D j i (x i)) l (𝓝 0) := by
  obtain ⟨S, hS0, hS, hε, hSlim, hSm⟩ := exists_weighted_min_abs_tendsto_zero hD hlim
  have hδ : Tendsto (fun i => √(∫ x, S i x ∂μ i)) l (𝓝 0) := by simpa using hε.sqrt
  let G : ∀ i, Set (X i) := fun i => {x | S i x ≤ √(∫ y, S i y ∂μ i)}
  have hGm : ∀ i, MeasurableSet (G i) := fun i =>
    measurableSet_le (hSm i fun j => hDm j i) measurable_const
  refine ⟨G, hGm, ?_, fun x hx => hSlim x (squeeze_zero' (.of_forall fun i => hS0 i _) hx hδ)⟩
  have hcompl : Tendsto (fun i => (μ i).real (G i)ᶜ) l (𝓝 0) := by
    refine squeeze_zero (fun _ => measureReal_nonneg) (fun i => ?_) hδ
    set m_i := ∫ y, S i y ∂μ i
    have hm0 : 0 ≤ m_i := integral_nonneg fun x => hS0 i x
    rcases hm0.eq_or_lt with h0 | h0
    · have hae : S i =ᵐ[μ i] 0 := (integral_eq_zero_iff_of_nonneg (hS0 i) (hS i)).1 h0.symm
      have hzero : (μ i) (G i)ᶜ = 0 := by
        refine measure_mono_null (fun x hx => ?_) (ae_iff.1 hae)
        simp only [G, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hx
        rw [show √m_i = 0 by rw [← h0, Real.sqrt_zero]] at hx
        exact hx.ne'
      simp [measureReal_def, hzero, ← h0]
    · have hsr : 0 < √m_i := Real.sqrt_pos.2 h0
      have hmk := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ (hS0 i)) (hS i) (√m_i)
      have hsub : (G i)ᶜ ⊆ {x | √m_i ≤ S i x} := fun x hx => by
        simp only [G, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hx
        exact hx.le
      have hle : √m_i * (μ i).real (G i)ᶜ ≤ m_i :=
        (mul_le_mul_of_nonneg_left (measureReal_mono hsub) hsr.le).trans hmk
      calc (μ i).real (G i)ᶜ
          ≤ m_i / √m_i := (le_div_iff₀' hsr).2 hle
        _ = √m_i := by rw [div_eq_iff hsr.ne', Real.mul_self_sqrt h0.le]
  have heq : (fun i => (μ i).real (G i)) = fun i => 1 - (μ i).real (G i)ᶜ := by
    funext i
    rw [probReal_compl_eq_one_sub (hGm i)]
    ring
  rw [heq]
  simpa using tendsto_const_nhds.sub hcompl

/-- **A choice of parameters in sets of almost full measure.**  For every `i` let `A i` be a
function on a probability space `X i`, bounded below by `m` and with mean at most `M`, and let
`S i` be measurable sets whose measures tend to `1` along `l`.  Then there are points `x i` that
eventually lie in `S i` and at which `A i` exceeds its mean by at most `δ i → 0`.  The points can be
chosen in sets `{x | p i x}` of full measure.  This is `exists_le_integral_add_sqrt_and_le` for the
indicator of the complement of `S i`. -/
theorem exists_eventually_mem_of_tendsto_measureReal_one {ι : Type*} {l : Filter ι}
    {X : ι → Type*} [∀ i, MeasurableSpace (X i)] {μ : ∀ i, Measure (X i)}
    [∀ i, IsProbabilityMeasure (μ i)] {A : ∀ i, X i → ℝ} (hA : ∀ i, Integrable (A i) (μ i))
    {m M : ℝ} (hm : ∀ i, ∀ᵐ x ∂μ i, m ≤ A i x) (hM : ∀ i, ∫ x, A i x ∂μ i ≤ M)
    {S : ∀ i, Set (X i)} (hS : ∀ i, MeasurableSet (S i))
    (hSlim : Tendsto (fun i => (μ i).real (S i)) l (𝓝 1)) {p : ∀ i, X i → Prop}
    (hp : ∀ i, ∀ᵐ x ∂μ i, p i x) :
    ∃ (x : ∀ i, X i) (δ : ι → ℝ), Tendsto δ l (𝓝 0) ∧
      (∀ i, p i (x i) ∧ A i (x i) ≤ (∫ y, A i y ∂μ i) + δ i) ∧ ∀ᶠ i in l, x i ∈ S i := by
  have hΔ : ∀ i, ∫ y, (S i)ᶜ.indicator (fun _ => (1 : ℝ)) y ∂μ i = 1 - (μ i).real (S i) :=
    fun i => by
      rw [integral_indicator_const _ (hS i).compl, smul_eq_mul, mul_one,
        probReal_compl_eq_one_sub (hS i)]
  choose x hpx hx1 hx2 using fun i => exists_le_integral_add_sqrt_and_le (hA i)
    ((integrable_const (1 : ℝ)).indicator (hS i).compl)
    (ae_of_all _ (Set.indicator_nonneg fun _ _ => zero_le_one)) (hm i) (hp i)
  simp only [hΔ] at hx1 hx2
  have hε : Tendsto (fun i => 1 - (μ i).real (S i)) l (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hSlim
  refine ⟨x, _, by simpa using hε.sqrt, fun i => ⟨hpx i, hx1 i⟩, ?_⟩
  have hlim := hε.add (hε.sqrt.const_mul (M - m))
  rw [Real.sqrt_zero, mul_zero, add_zero] at hlim
  filter_upwards [hlim.eventually_lt_const one_pos] with i hi
  by_contra hxS
  have h2 := hx2 i
  rw [Set.indicator_of_mem (Set.mem_compl hxS)] at h2
  have h3 : ((∫ y, A i y ∂μ i) - m) * √(1 - (μ i).real (S i)) ≤
      (M - m) * √(1 - (μ i).real (S i)) := by
    gcongr
    exact hM i
  linarith

/-- **A choice of parameters, countably many functions** (Panchenko, Lemma 3.3).  For every `i` let
`A i` be a function on a probability space `X i`, bounded below by `m` and with mean at most `M`,
and let the means of `|D j i|` tend to `0` along a filter `l`, for every `j` in a countable set.
Then there are points `x i` at which `A i` exceeds its mean by at most `δ i → 0` and at which
`D j i (x i) → 0` for every `j`.  The points can be chosen in sets `{x | p i x}` of full measure. -/
theorem exists_forall_tendsto_of_tendsto_integral_abs {ι J : Type*} [Countable J] {l : Filter ι}
    {X : ι → Type*} [∀ i, MeasurableSpace (X i)] {μ : ∀ i, Measure (X i)}
    [∀ i, IsProbabilityMeasure (μ i)] {A : ∀ i, X i → ℝ} (hA : ∀ i, Integrable (A i) (μ i))
    {m M : ℝ} (hm : ∀ i, ∀ᵐ x ∂μ i, m ≤ A i x) (hM : ∀ i, ∫ x, A i x ∂μ i ≤ M)
    {D : J → ∀ i, X i → ℝ} (hD : ∀ j i, Integrable (D j i) (μ i))
    (hlim : ∀ j, Tendsto (fun i => ∫ x, |D j i x| ∂μ i) l (𝓝 0)) {p : ∀ i, X i → Prop}
    (hp : ∀ i, ∀ᵐ x ∂μ i, p i x) :
    ∃ (x : ∀ i, X i) (δ : ι → ℝ), Tendsto δ l (𝓝 0) ∧
      (∀ i, p i (x i) ∧ A i (x i) ≤ (∫ y, A i y ∂μ i) + δ i) ∧
      ∀ j, Tendsto (fun i => D j i (x i)) l (𝓝 0) := by
  obtain ⟨S, hS0, hS, hε, hSlim, -⟩ := exists_weighted_min_abs_tendsto_zero hD hlim
  have hδ : Tendsto (fun i => √(∫ x, S i x ∂μ i)) l (𝓝 0) := by simpa using hε.sqrt
  choose x hpx hx1 hx2 using fun i => exists_le_integral_add_sqrt_and_le (hA i) (hS i)
    (ae_of_all _ (hS0 i)) (hm i) (hp i)
  refine ⟨x, _, hδ, fun i => ⟨hpx i, hx1 i⟩, hSlim x ?_⟩
  have hlim' := hε.add (hδ.const_mul (M - m))
  rw [mul_zero, add_zero] at hlim'
  refine squeeze_zero (fun i => hS0 i _) (fun i => (hx2 i).trans ?_) hlim'
  gcongr
  exact hM i

/-- If two events and the entire space have measures tending to the same finite limit, so does
their intersection. Only one of the events needs to be measurable. -/
theorem tendsto_measureReal_inter_of_tendsto_univ {ι : Type*} {l : Filter ι}
    {X : ι → Type*} [∀ i, MeasurableSpace (X i)] {μ : ∀ i, Measure (X i)}
    [∀ i, IsFiniteMeasure (μ i)] {m : ℝ} {S T : ∀ i, Set (X i)}
    (hμ : Tendsto (fun i => (μ i).real Set.univ) l (𝓝 m))
    (hT : ∀ i, MeasurableSet (T i))
    (hSlim : Tendsto (fun i => (μ i).real (S i)) l (𝓝 m))
    (hTlim : Tendsto (fun i => (μ i).real (T i)) l (𝓝 m)) :
    Tendsto (fun i => (μ i).real (S i ∩ T i)) l (𝓝 m) := by
  have hlower :
      Tendsto (fun i => (μ i).real (S i) + (μ i).real (T i) - (μ i).real Set.univ) l (𝓝 m) := by
    simpa using (hSlim.add hTlim).sub hμ
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlower hμ (fun i => ?_)
    (fun _ => measureReal_mono (Set.subset_univ _))
  have h := measureReal_union_add_inter (μ := μ i) (s := S i) (hT i)
  linarith [measureReal_mono (μ := μ i) (Set.subset_univ (S i ∪ T i))]

/-- If the measures of finitely many measurable events tend to the same limit as the measure
of the entire space, so does the measure of their intersection. -/
theorem tendsto_measureReal_biInter_finset_of_tendsto_univ {ι J : Type*} {l : Filter ι}
    {X : ι → Type*} [∀ i, MeasurableSpace (X i)] {μ : ∀ i, Measure (X i)}
    [∀ i, IsFiniteMeasure (μ i)] {m : ℝ} (A : Finset J) {S : J → ∀ i, Set (X i)}
    (hμ : Tendsto (fun i => (μ i).real Set.univ) l (𝓝 m))
    (hS : ∀ j ∈ A, ∀ i, MeasurableSet (S j i))
    (hlim : ∀ j ∈ A, Tendsto (fun i => (μ i).real (S j i)) l (𝓝 m)) :
    Tendsto (fun i => (μ i).real (⋂ j ∈ A, S j i)) l (𝓝 m) := by
  classical
  induction A using Finset.induction_on with
  | empty => simpa using hμ
  | insert j A hj ih =>
    simp only [Finset.set_biInter_insert]
    have hm : ∀ k ∈ A, ∀ i, MeasurableSet (S k i) := fun k hk => hS k (Finset.mem_insert_of_mem hk)
    exact tendsto_measureReal_inter_of_tendsto_univ hμ
      (fun i => A.measurableSet_biInter fun k hk => hm k hk i)
      (hlim j (Finset.mem_insert_self _ _))
      (ih hm fun k hk => hlim k (Finset.mem_insert_of_mem hk))

/-- **A lower bound for means from good parameters along sequences.** For every `i` let `A i` be an
integrable function on a probability space `X i`, bounded below by `m`. Suppose that every sequence
`n` along `l` has sets of parameters whose probability tends to `1` such that, for all choices of
parameters `x j` that eventually lie in these sets, `P - ε ≤ A (n j) (x j)` for infinitely many `j`,
for every `ε > 0`. Then the mean of `A i` is eventually at least `P - ε`. The sequences may be
restricted to a property `q` that holds eventually, and the parameters to a property `p` that holds
almost surely. -/
theorem eventually_sub_le_integral_of_forall_seq {ι : Type*} {l : Filter ι}
    [l.IsCountablyGenerated] {X : ι → Type*} [∀ i, MeasurableSpace (X i)]
    {μ : ∀ i, Measure (X i)} [∀ i, IsProbabilityMeasure (μ i)] {A : ∀ i, X i → ℝ} {m P : ℝ}
    {q : ι → Prop} (hq : ∀ᶠ i in l, q i) (hA : ∀ i, q i → Integrable (A i) (μ i))
    {p : ∀ i, X i → Prop} (hp : ∀ i, ∀ᵐ x ∂μ i, p i x) (hm : ∀ i, q i → ∀ x, p i x → m ≤ A i x)
    (h : ∀ n : ℕ → ι, Tendsto n atTop l → (∀ j, q (n j)) →
      ∃ S : ∀ j, Set (X (n j)), (∀ j, MeasurableSet (S j)) ∧
        Tendsto (fun j => (μ (n j)).real (S j)) atTop (𝓝 1) ∧
        ∀ x : ∀ j, X (n j), (∀ j, p (n j) (x j)) → (∀ᶠ j in atTop, x j ∈ S j) →
          ∀ ε > 0, ∃ᶠ j in atTop, P - ε ≤ A (n j) (x j)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in l, P - ε ≤ ∫ x, A i x ∂μ i := by
  by_contra hcon
  obtain ⟨n, hn, hev⟩ := exists_seq_forall_of_frequently
    ((not_eventually.1 hcon).and_eventually hq)
  obtain ⟨S, hS, hS1, hfreq⟩ := h n hn fun j => (hev j).2
  obtain ⟨x, δ, hδ, hx, hxS⟩ := exists_eventually_mem_of_tendsto_measureReal_one
    (fun j => hA (n j) (hev j).2) (fun j => (hp (n j)).mono (hm (n j) (hev j).2))
    (fun j => (not_le.1 (hev j).1).le) hS hS1 fun j => hp (n j)
  obtain ⟨j, hj, hδj⟩ := ((hfreq x (fun j => (hx j).1) hxS (ε / 2) (half_pos hε)).and_eventually
    (hδ.eventually_lt_const (half_pos hε))).exists
  linarith [(hx j).2, not_le.1 (hev j).1]

/-- **A lower bound for means from a lower bound at almost every point.** On a probability space let
`A i` be integrable functions with a common lower bound `m`. Suppose that for almost every `x` and
every `ε > 0`, `P - ε ≤ A i x` eventually. Then the mean of `A i` is eventually at least `P - ε`.
This is Fatou's lemma for a filter with a countable basis. -/
theorem eventually_sub_le_integral_of_ae_forall_eventually {ι X : Type*} {l : Filter ι}
    [l.IsCountablyGenerated] [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {A : ι → X → ℝ} {m P : ℝ} (hA : ∀ᶠ i in l, Integrable (A i) μ)
    (hm : ∀ᶠ i in l, ∀ᵐ x ∂μ, m ≤ A i x)
    (h : ∀ᵐ x ∂μ, ∀ ε > 0, ∀ᶠ i in l, P - ε ≤ A i x) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in l, P - ε ≤ ∫ x, A i x ∂μ := by
  have hlim : Tendsto (fun i => ∫ x, min (A i x) P ∂μ) l (𝓝 (∫ _, P ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => max |m| |P|)
      (hA.mono fun i hi => (hi.inf (integrable_const P)).aestronglyMeasurable)
      (hm.mono fun i hi => hi.mono fun x hx => ?_) (integrable_const _)
      (h.mono fun x hx => Metric.tendsto_nhds.2 fun δ hδ => (hx _ (half_pos hδ)).mono fun i hi =>
        ?_)
    · refine abs_le.2 ⟨?_, (min_le_right _ _).trans ((le_abs_self P).trans (le_max_right _ _))⟩
      exact le_min ((neg_le_neg (le_max_left _ _)).trans ((neg_abs_le m).trans hx))
        ((neg_le_neg (le_max_right _ _)).trans (neg_abs_le P))
    · rw [Real.dist_eq, abs_sub_lt_iff]
      constructor
      · linarith [min_le_right (A i x) P]
      · linarith [le_min hi (by linarith : P - δ / 2 ≤ P)]
  rw [integral_const, probReal_univ, one_smul] at hlim
  filter_upwards [hlim.eventually_const_le (sub_lt_self P hε), hA] with i hi hAi
  exact hi.trans (integral_mono (hAi.inf (integrable_const P)) hAi fun x => min_le_left _ _)

end MeasureTheory
