/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Analysis.SpecialFunctions.Exp

import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.ExpProductApproximation

/-!
# Whether one of many independent samples hits its target

For independent `x i ∼ μ i`, `i ∈ ι`, no sample lies in its set `A i` with probability
`∏ i, (1 - μ i (A i))`. Hence, along a sequence of families, some sample hits with probability
tending to one if the expected number of hits `∑ i, μ i (A i)` tends to infinity, and with
probability tending to zero if it tends to zero. The samples need not be identically
distributed.

## Main results

* `MeasureTheory.measureReal_pi_forall_notMem`: the probability that no sample hits.
* `MeasureTheory.exists_forall_exists_mem_of_sum_prod_lt_one`: a point which hits each of finitely
  many families of targets, by the union bound.
* `MeasureTheory.tendsto_measureReal_pi_forall_notMem`,
  `MeasureTheory.tendsto_measureReal_pi_exists_mem`: the two limits.
* `MeasureTheory.measureReal_pi_le_abs_ncard_sub_le`: the number of hits concentrates about its
  mean `M`, and `MeasureTheory.tendsto_measureReal_pi_log_ncard_div`: if `log M` grows like
  `σ L` with `σ > 0`, so does the logarithm of the number of hits.
* `MeasureTheory.measureReal_pi_ncard_mem_eq`: the number of i.i.d. samples in a set is binomial.
* `MeasureTheory.measureReal_pi_forall_exists_mem`: the probability that every one of several
  targets is hit and a forbidden set is not, by inclusion–exclusion,
  `MeasureTheory.measureReal_pi_two_le_card_missed`: that at least two targets are missed, and
  `MeasureTheory.measureReal_pi_forall_exists_mem_of_disjoint` for identically distributed
  samples and disjoint targets of equal mass (the coupon collector).
-/

@[expose] public section

open Filter Finset Real
open scoped Topology

namespace MeasureTheory

/-- The probability that no sample lies in its set. -/
theorem measureReal_pi_forall_notMem {ι : Type*} [Fintype ι] {X : ι → Type*}
    [∀ i, MeasurableSpace (X i)] (μ : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)]
    {A : ∀ i, Set (X i)} (hA : ∀ i, MeasurableSet (A i)) :
    (Measure.pi μ).real {x | ∀ i, x i ∉ A i} = ∏ i, (1 - (μ i).real (A i)) := by
  have hset : {x : ∀ i, X i | ∀ i, x i ∉ A i} = Set.univ.pi fun i => (A i)ᶜ := by
    ext x
    simp
  rw [hset, measureReal_def, Measure.pi_pi, ENNReal.toReal_prod]
  exact prod_congr rfl fun i _ => probReal_compl_eq_one_sub (hA i)

/-- **A sample which hits each of finitely many families of targets.** If the probabilities
`∏ i, μ i (D j i)ᶜ` that independent samples `x i ∼ μ i` miss all the targets `D j i` of the family
`j` have a sum less than `1`, then some `x` hits a target of each family. The sets need not be
measurable. -/
theorem exists_forall_exists_mem_of_sum_prod_lt_one {ι κ : Type*} [Fintype ι] {X : ι → Type*}
    [∀ i, MeasurableSpace (X i)] (μ : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)]
    {J : Finset κ} {D : κ → ∀ i, Set (X i)} (h : ∑ j ∈ J, ∏ i, (μ i).real (D j i)ᶜ < 1) :
    ∃ x : ∀ i, X i, ∀ j ∈ J, ∃ i, x i ∈ D j i := by
  by_contra! hcon
  have huniv : (Set.univ : Set (∀ i, X i)) ⊆ ⋃ j ∈ J, Set.univ.pi fun i => (D j i)ᶜ := fun x _ => by
    obtain ⟨j, hj, hx⟩ := hcon x
    exact Set.mem_iUnion₂.2 ⟨j, hj, fun i _ => hx i⟩
  have hle := (measureReal_mono huniv (measure_ne_top (Measure.pi μ) _)).trans
    (measureReal_biUnion_finset_le J _)
  rw [probReal_univ] at hle
  simp only [measureReal_def (Measure.pi μ), Measure.pi_pi,
    ENNReal.toReal_prod] at hle
  exact h.not_ge hle

variable {α : Type*} {l : Filter α} {ι : α → Type*} {X : ∀ n, ι n → Type*} [∀ n, Fintype (ι n)]
  [∀ n i, MeasurableSpace (X n i)] {μ : ∀ n i, Measure (X n i)}
  [∀ n i, IsProbabilityMeasure (μ n i)] {A : ∀ n i, Set (X n i)}

/-- **Many expected hits**: if `∑ i, μ i (A i) → ∞`, some sample hits with high probability. -/
theorem tendsto_measureReal_pi_forall_notMem (hA : ∀ n i, MeasurableSet (A n i))
    (h : Tendsto (fun n => ∑ i, (μ n i).real (A n i)) l atTop) :
    Tendsto (fun n => (Measure.pi (μ n)).real {x | ∀ i, x i ∉ A n i}) l (𝓝 0) := by
  refine squeeze_zero (fun _ => measureReal_nonneg) (fun n => ?_)
    (tendsto_exp_neg_atTop_nhds_zero.comp h)
  rw [measureReal_pi_forall_notMem (μ n) (hA n)]
  exact prod_one_sub_le_exp_neg_sum fun _ _ => measureReal_le_one

/-- **Few expected hits**: if `∑ i, μ i (A i) → 0`, no sample hits with high probability. -/
theorem tendsto_measureReal_pi_exists_mem
    (h : Tendsto (fun n => ∑ i, (μ n i).real (A n i)) l (𝓝 0)) :
    Tendsto (fun n => (Measure.pi (μ n)).real {x | ∃ i, x i ∈ A n i}) l (𝓝 0) := by
  refine squeeze_zero (fun _ => measureReal_nonneg) (fun n => ?_) h
  have hset : {x : ∀ i, X n i | ∃ i, x i ∈ A n i} = ⋃ i, Function.eval i ⁻¹' A n i := by
    ext x
    simp
  rw [hset]
  refine (measureReal_iUnion_fintype_le _).trans (sum_le_sum fun i _ => ?_)
  exact ENNReal.toReal_mono (measure_ne_top _ _)
    ((measurePreserving_eval (μ n) i).measure_preimage_le _)

/-- **The number of hits concentrates**: Chebyshev's inequality, since the variance of the number
of hits is at most its mean. -/
theorem measureReal_pi_le_abs_ncard_sub_le {ι : Type*} [Fintype ι] {X : ι → Type*}
    [∀ i, MeasurableSpace (X i)] (μ : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)]
    {A : ∀ i, Set (X i)} (hA : ∀ i, MeasurableSet (A i)) {t : ℝ} (ht : 0 < t) :
    (Measure.pi μ).real {x | t ≤ |({i | x i ∈ A i}.ncard : ℝ) - ∑ i, (μ i).real (A i)|} ≤
      (∑ i, (μ i).real (A i)) / t ^ 2 := by
  classical
  set f : ∀ i, X i → ℝ := fun i => (A i).indicator 1
  have hf (i : ι) : MemLp (f i) 2 (μ i) := (memLp_const 1).indicator (hA i).nullMeasurableSet
  have hint (i : ι) : ∫ y, f i y ∂(μ i) = (μ i).real (A i) := integral_indicator_one (hA i)
  have hcount (x : ∀ i, X i) : ({i | x i ∈ A i}.ncard : ℝ) = (∑ i, fun x => f i (x i)) x := by
    rw [Finset.sum_apply, Set.ncard_eq_toFinset_card', Set.toFinset_ofPred,
      Finset.card_filter]
    push_cast
    exact Finset.sum_congr rfl fun i _ => by simp [f, Set.indicator_apply]
  have hmem : MemLp (∑ i, fun x : ∀ i, X i => f i (x i)) 2 (Measure.pi μ) :=
    memLp_finsetSum' _ fun i _ => (hf i).comp_measurePreserving (measurePreserving_eval μ i)
  have hmean : ∫ x, (∑ i, fun x : ∀ i, X i => f i (x i)) x ∂(Measure.pi μ) =
      ∑ i, (μ i).real (A i) := by
    simp only [Finset.sum_apply]
    rw [integral_finsetSum (f := fun i (x : ∀ i, X i) => f i (x i)) _ fun i _ =>
      ((hf i).comp_measurePreserving (measurePreserving_eval μ i)).integrable one_le_two]
    exact Finset.sum_congr rfl fun i _ => by
      rw [integral_comp_eval (μ := μ) (i := i) (hf i).aestronglyMeasurable, hint]
  have hvar : ProbabilityTheory.variance (∑ i, fun x : ∀ i, X i => f i (x i)) (Measure.pi μ) ≤
      ∑ i, (μ i).real (A i) := by
    rw [ProbabilityTheory.variance_sum_pi hf]
    refine Finset.sum_le_sum fun i _ => ?_
    refine (ProbabilityTheory.variance_le_expectation_sq
      (hf i).aestronglyMeasurable).trans_eq ?_
    rw [← hint]
    congr 1 with y
    by_cases hy : y ∈ A i <;> simp [f, hy]
  simp only [hcount]
  refine ENNReal.toReal_le_of_le_ofReal
    (div_nonneg (sum_nonneg fun _ _ => measureReal_nonneg) (sq_nonneg _)) ?_
  have h := ProbabilityTheory.meas_ge_le_variance_div_sq hmem ht
  rw [hmean] at h
  exact h.trans (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right hvar (sq_nonneg _)))

/-- **Exponential growth of the number of hits**: if the expected number `M n` of hits satisfies
`log (M n) / L n → σ > 0` with `L n → ∞`, then `log (number of hits) / L n → σ` in probability. -/
theorem tendsto_measureReal_pi_log_ncard_div (hA : ∀ n i, MeasurableSet (A n i)) {L : α → ℝ}
    (hL : Tendsto L l atTop) {σ : ℝ} (hσ : 0 < σ)
    (h : Tendsto (fun n => log (∑ i, (μ n i).real (A n i)) / L n) l (𝓝 σ)) {ε : ℝ}
    (hε : 0 < ε) :
    Tendsto (fun n => (Measure.pi (μ n)).real
      {x | ε ≤ |log ({i | x i ∈ A n i}.ncard) / L n - σ|}) l (𝓝 0) := by
  set M : α → ℝ := fun n => ∑ i, (μ n i).real (A n i)
  have hM0 (n : α) : 0 ≤ M n := sum_nonneg fun _ _ => measureReal_nonneg
  have hlogM : Tendsto (fun n => log (M n)) l atTop := by
    refine (h.pos_mul_atTop hσ hL).congr' ?_
    filter_upwards [hL.eventually_ne_atTop 0] with n hn
    rw [div_mul_cancel₀ _ hn]
  have hM : Tendsto M l atTop :=
    tendsto_atTop_mono (fun n => log_le_self (hM0 n)) hlogM
  have hsmall : Tendsto (fun n => 4 / M n) l (𝓝 0) := hM.const_div_atTop 4
  refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) ?_ hsmall
  filter_upwards [hM.eventually_gt_atTop 0, hL.eventually_gt_atTop 0,
    (Metric.tendsto_nhds.1 h) _ (half_pos hε),
    (hL.const_div_atTop (log 2)).eventually_lt_const (half_pos hε)] with n hMn hLn hmean h2
  refine (measureReal_mono fun x hx => ?_).trans
    ((measureReal_pi_le_abs_ncard_sub_le (μ n) (hA n) (half_pos hMn)).trans_eq
      (by change M n / (M n / 2) ^ 2 = 4 / M n; field_simp; ring))
  change M n / 2 ≤ |({i | x i ∈ A n i}.ncard : ℝ) - M n|
  by_contra hc
  rw [not_le, abs_lt] at hc
  set C : ℝ := ({i | x i ∈ A n i}.ncard : ℝ)
  have hC : 0 < C := by linarith
  have hlo : log (M n) - log 2 ≤ log C := by
    rw [← log_div hMn.ne' two_ne_zero]
    exact log_le_log (half_pos hMn) (by linarith)
  have hhi : log C ≤ log (M n) + log 2 := by
    rw [← log_mul hMn.ne' two_ne_zero]
    exact log_le_log hC (by linarith)
  have hdev : |log C / L n - log (M n) / L n| < ε / 2 := by
    refine lt_of_le_of_lt ?_ h2
    rw [← sub_div, abs_div, abs_of_pos hLn]
    exact div_le_div_of_nonneg_right (abs_le.2 ⟨by linarith, by linarith⟩) hLn.le
  rw [Real.dist_eq] at hmean
  have := abs_sub_le (log C / L n) (log (M n) / L n) σ
  change ε ≤ |log C / L n - σ| at hx
  linarith

/-- The configurations with exactly `k` coordinates in `F`, as a union of boxes. -/
private theorem setOf_ncard_mem_eq {ι S : Type*} [Fintype ι] [DecidableEq ι] (F : Set S) (k : ℕ) :
    {x : ι → S | {i | x i ∈ F}.ncard = k} =
      ⋃ T ∈ (univ : Finset ι).powersetCard k,
        Set.univ.pi fun i => if i ∈ T then F else Fᶜ := by
  classical
  ext x
  have hbox (T : Finset ι) : (x ∈ Set.univ.pi fun i => if i ∈ T then F else Fᶜ) ↔
      T = {i | x i ∈ F}.toFinset := by
    rw [Set.mem_univ_pi, Finset.ext_iff]
    refine forall_congr' fun i => ?_
    by_cases hi : i ∈ T <;> simp [hi]
  simp only [Set.mem_iUnion, hbox, mem_powersetCard_univ, exists_prop,
    exists_eq_right, Set.mem_ofPred_eq, Set.ncard_eq_toFinset_card']

/-- The number of coordinates in a measurable set is measurable. -/
theorem measurableSet_ncard_mem_eq {ι S : Type*} [Finite ι] [MeasurableSpace S] {F : Set S}
    (hF : MeasurableSet F) (k : ℕ) : MeasurableSet {x : ι → S | {i | x i ∈ F}.ncard = k} := by
  classical
  have := Fintype.ofFinite ι
  rw [setOf_ncard_mem_eq]
  refine Finset.measurableSet_biUnion _ fun T _ => MeasurableSet.univ_pi fun i => ?_
  split_ifs
  exacts [hF, hF.compl]

/-- **The number of i.i.d. samples in a set is binomial.** -/
theorem measureReal_pi_ncard_mem_eq {ι S : Type*} [Fintype ι] [MeasurableSpace S]
    (ν : Measure S) [IsProbabilityMeasure ν] {F : Set S} (hF : MeasurableSet F) (k : ℕ) :
    (Measure.pi fun _ : ι => ν).real {x | {i | x i ∈ F}.ncard = k} =
      (Fintype.card ι).choose k * ν.real F ^ k * (1 - ν.real F) ^ (Fintype.card ι - k) := by
  classical
  have hbox (T : Finset ι) (hT : T.card = k) :
      (Measure.pi fun _ : ι => ν).real (Set.univ.pi fun i => if i ∈ T then F else Fᶜ) =
        ν.real F ^ k * (1 - ν.real F) ^ (Fintype.card ι - k) := by
    rw [measureReal_def, Measure.pi_pi, ENNReal.toReal_prod]
    have (i : ι) : (ν (if i ∈ T then F else Fᶜ)).toReal =
        if i ∈ T then ν.real F else 1 - ν.real F := by
      split_ifs
      exacts [rfl, probReal_compl_eq_one_sub hF]
    simp only [this, prod_ite, prod_const, filter_univ_mem, filter_notMem_eq_sdiff,
      card_univ_sdiff, hT]
  rw [setOf_ncard_mem_eq, measureReal_biUnion_finset]
  · rw [sum_congr rfl fun T hT => hbox T (mem_powersetCard.1 hT).2, sum_const,
      card_powersetCard, card_univ, nsmul_eq_mul, mul_assoc]
  · intro T _ T' _ hne
    refine Set.disjoint_left.2 fun x hx hx' => hne (Finset.ext fun i => ?_)
    have h := hx i (Set.mem_univ i)
    have h' := hx' i (Set.mem_univ i)
    by_cases hi : i ∈ T <;> by_cases hi' : i ∈ T' <;> simp_all
  · refine fun T _ => MeasurableSet.univ_pi fun i => ?_
    split_ifs
    exacts [hF, hF.compl]

/-- `∑_{T ⊆ U, #T ≥ 2} (-1)^#T (#T - 1)` is one if `U` has at least two elements, else zero. -/
theorem _root_.Finset.sum_powerset_two_le_card {κ : Type*} (U : Finset κ) :
    ∑ T ∈ U.powerset with 2 ≤ #T, (-1 : ℝ) ^ #T * (#T - 1) = if 2 ≤ #U then 1 else 0 := by
  rw [sum_filter, sum_powerset_apply_card
    (fun k => if 2 ≤ k then (-1 : ℝ) ^ k * (k - 1) else 0)]
  have h (k : ℕ) : (#U).choose k • (if 2 ≤ k then (-1 : ℝ) ^ k * (k - 1) else 0) =
      (-1) ^ k * (#U).choose k * (k - 1) + if k = 0 then 1 else 0 := by
    rcases k with _ | _ | k
    · simp
    · simp
    · rw [ite_eq_left (by omega), ite_eq_right (by omega), nsmul_eq_mul]
      push_cast
      ring
  simp_rw [h]
  rw [sum_add_distrib, sum_ite_eq' (range (#U + 1)) 0, ite_eq_left (by simp)]
  have halt (n : ℕ) : ∑ k ∈ range (n + 1), (-1 : ℝ) ^ k * n.choose k =
      if n = 0 then 1 else 0 := by
    exact_mod_cast Int.alternating_sum_range_choose (n := n)
  have hsum : ∑ k ∈ range (#U + 1), (-1 : ℝ) ^ k * (#U).choose k * (k - 1) =
      -(if #U = 1 then 1 else 0) - if #U = 0 then 1 else 0 := by
    simp_rw [mul_sub_one]
    rw [sum_sub_distrib, halt]
    congr 1
    rcases Nat.eq_zero_or_pos #U with h0 | h0
    · simp [h0]
    obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le' h0
    rw [hn, sum_range_succ']
    have hk (k : ℕ) : (-1 : ℝ) ^ (k + 1) * (n + 1).choose (k + 1) * ((k + 1 : ℕ) : ℝ) =
        -(n + 1) * ((-1) ^ k * n.choose k) := by
      have := congrArg (Nat.cast : ℕ → ℝ) (Nat.add_one_mul_choose_eq n k)
      push_cast at this ⊢
      rw [pow_succ]
      linear_combination (-1 : ℝ) ^ k * this
    simp_rw [hk]
    rw [← mul_sum, halt]
    rcases Nat.eq_zero_or_pos n with h1 | h1
    · simp [h1]
    · simp [h1.ne']
  rw [hsum]
  rcases h : #U with _ | _ | n <;> simp

/-- **Every target is hit, and no forbidden set**: inclusion–exclusion over the set of targets
that are missed. -/
theorem measureReal_pi_forall_exists_mem {ι κ : Type*} [Fintype ι] {X : ι → Type*}
    [∀ i, MeasurableSpace (X i)] (μ : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)]
    (S : Finset κ) {A : κ → ∀ i, Set (X i)} (hA : ∀ a i, MeasurableSet (A a i))
    {F : ∀ i, Set (X i)} (hF : ∀ i, MeasurableSet (F i)) :
    (Measure.pi μ).real {x | (∀ a ∈ S, ∃ i, x i ∈ A a i) ∧ ∀ i, x i ∉ F i} =
      ∑ T ∈ S.powerset, (-1) ^ #T * ∏ i, (1 - (μ i).real (F i ∪ ⋃ a ∈ T, A a i)) := by
  have hU (T : Finset κ) (i : ι) : MeasurableSet (F i ∪ ⋃ a ∈ T, A a i) :=
    (hF i).union (T.measurableSet_biUnion fun a _ => hA a i)
  set N : Set (∀ i, X i) := {x | ∀ i, x i ∉ F i} with hN
  set B : κ → Set (∀ i, X i) := fun a => N ∩ {x | ∀ i, x i ∉ A a i}
  have hNm : MeasurableSet N := by
    simp only [hN, Set.ofPred_forall]
    exact MeasurableSet.iInter fun i => (hF i).compl.preimage (measurable_pi_apply i)
  have hB (a : κ) : MeasurableSet (B a) := by
    refine hNm.inter ?_
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun i => (hA a i).compl.preimage (measurable_pi_apply i)
  have hinter (T : Finset κ) (hT : T.Nonempty) : (Measure.pi μ).real (⋂ a ∈ T, B a) =
      ∏ i, (1 - (μ i).real (F i ∪ ⋃ a ∈ T, A a i)) := by
    rw [← measureReal_pi_forall_notMem μ (hU T)]
    congr 1
    ext x
    obtain ⟨b, hb⟩ := hT
    simp only [B, N, Set.mem_iInter, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_union,
      Set.mem_iUnion, not_or, not_exists]
    exact ⟨fun h i => ⟨(h b hb).1 i, fun a ha => (h a ha).2 i⟩,
      fun h a ha => ⟨fun i => (h i).1, fun i => (h i).2 a ha⟩⟩
  have hsplit : {x : ∀ i, X i | (∀ a ∈ S, ∃ i, x i ∈ A a i) ∧ ∀ i, x i ∉ F i} =
      N \ ⋃ a ∈ S, B a := by
    ext x
    simp only [B, N, Set.mem_sdiff, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq,
      not_exists, not_and, not_forall, not_not]
    exact ⟨fun h => ⟨h.2, fun a ha _ => h.1 a ha⟩, fun h => ⟨fun a ha => h.2 a ha h.1, h.1⟩⟩
  have hsub : (⋃ a ∈ S, B a) ⊆ N := Set.iUnion₂_subset fun _ _ => Set.inter_subset_left
  have h0 : S.powerset.filter (fun T => ¬T.Nonempty) = {∅} := by
    ext T
    simp +contextual [not_nonempty_iff_eq_empty]
  rw [hsplit, measureReal_sdiff hsub (S.measurableSet_biUnion fun a _ => hB a),
    measureReal_biUnion_eq_sum_powerset fun a _ => hB a,
    ← sum_filter_add_sum_filter_not S.powerset Finset.Nonempty
      (fun T => (-1 : ℝ) ^ #T * ∏ i, (1 - (μ i).real (F i ∪ ⋃ a ∈ T, A a i))),
    h0, sum_singleton, sub_eq_add_neg, add_comm, ← sum_neg_distrib]
  congr 1
  · refine sum_congr rfl fun T hT => ?_
    rw [hinter T (mem_filter.1 hT).2, pow_succ, mul_neg_one, neg_mul, neg_neg]
  · simp [hN, measureReal_pi_forall_notMem μ hF]

/-- **At least two targets are missed**, by inclusion–exclusion with the weights `#T - 1`. -/
theorem measureReal_pi_two_le_card_missed {ι κ : Type*} [Fintype ι] {X : ι → Type*}
    [∀ i, MeasurableSpace (X i)] (μ : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)]
    (S : Finset κ) {A : κ → ∀ i, Set (X i)} (hA : ∀ a i, MeasurableSet (A a i))
    [∀ x : ∀ i, X i, DecidablePred fun a => ∀ i, x i ∉ A a i] :
    (Measure.pi μ).real {x | 2 ≤ #{a ∈ S | ∀ i, x i ∉ A a i}} =
      ∑ T ∈ S.powerset with 2 ≤ #T,
        (-1 : ℝ) ^ #T * ((#T : ℝ) - 1) * ∏ i, (1 - (μ i).real (⋃ a ∈ T, A a i)) := by
  classical
  have hU (T : Finset κ) (i : ι) : MeasurableSet (⋃ a ∈ T, A a i) :=
    T.measurableSet_biUnion fun a _ => hA a i
  have hmeas (T : Finset κ) : MeasurableSet {x : ∀ i, X i | ∀ i, x i ∉ ⋃ a ∈ T, A a i} := by
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun i => (hU T i).compl.preimage (measurable_pi_apply i)
  have hind (x : ∀ i, X i) :
      (if 2 ≤ #{a ∈ S | ∀ i, x i ∉ A a i} then (1 : ℝ) else 0) =
        ∑ T ∈ S.powerset with 2 ≤ #T, (-1 : ℝ) ^ #T * ((#T : ℝ) - 1) *
          {x : ∀ i, X i | ∀ i, x i ∉ ⋃ a ∈ T, A a i}.indicator 1 x := by
    set U := {a ∈ S | ∀ i, x i ∉ A a i} with hUdef
    have hmem (T : Finset κ) (hT : T ∈ S.powerset) :
        (∀ i, x i ∉ ⋃ a ∈ T, A a i) ↔ T ⊆ U := by
      simp only [Set.mem_iUnion, not_exists, hUdef, subset_iff, mem_filter]
      exact ⟨fun h a ha => ⟨mem_powerset.1 hT ha, fun i => h i a ha⟩,
        fun h i a ha => (h ha).2 i⟩
    rw [← sum_powerset_two_le_card U]
    refine sum_subset_zero_on_sdiff (fun T hT => ?_) (fun T hT => ?_) fun T hT => ?_
    · rw [mem_filter, mem_powerset] at hT ⊢
      exact ⟨hT.1.trans (filter_subset _ _), hT.2⟩
    · rw [Finset.mem_sdiff, mem_filter, mem_filter] at hT
      rw [Set.indicator_of_notMem, mul_zero]
      exact fun h => hT.2 ⟨mem_powerset.2 ((hmem T hT.1.1).1 h), hT.1.2⟩
    · rw [mem_filter, mem_powerset] at hT
      rw [Set.indicator_of_mem, Pi.one_apply, mul_one]
      exact (hmem T (mem_powerset.2 (hT.1.trans (filter_subset _ _)))).2 hT.1
  have hset : {x : ∀ i, X i | 2 ≤ #{a ∈ S | ∀ i, x i ∉ A a i}} =
      (fun x => ∑ T ∈ S.powerset with 2 ≤ #T, (-1 : ℝ) ^ #T * ((#T : ℝ) - 1) *
        {x : ∀ i, X i | ∀ i, x i ∉ ⋃ a ∈ T, A a i}.indicator (1 : (∀ i, X i) → ℝ) x) ⁻¹'
          {1} := by
    ext x
    rw [Set.mem_preimage, ← hind x]
    split_ifs with h <;> simp [h]
  have hm : MeasurableSet {x : ∀ i, X i | 2 ≤ #{a ∈ S | ∀ i, x i ∉ A a i}} := by
    rw [hset]
    refine (Finset.measurable_sum _ fun T _ => ?_) (measurableSet_singleton 1)
    exact (measurable_one.indicator (hmeas T)).const_mul _
  rw [← integral_indicator_one hm]
  simp_rw [Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply, hind]
  rw [integral_finsetSum _ fun T _ => ((integrable_const 1).indicator (hmeas T)).const_mul _]
  refine sum_congr rfl fun T _ => ?_
  rw [integral_const_mul, integral_indicator_one (hmeas T),
    measureReal_pi_forall_notMem μ (hU T)]

/-- **The coupon collector**: `card ι` independent samples of `ν` hit all of `#S` disjoint targets
of mass `p` with the probability given by inclusion–exclusion. -/
theorem measureReal_pi_forall_exists_mem_of_disjoint {ι κ X : Type*} [Fintype ι]
    [MeasurableSpace X] (ν : Measure X) [IsProbabilityMeasure ν] (S : Finset κ) {A : κ → Set X}
    (hA : ∀ a, MeasurableSet (A a)) (hd : (S : Set κ).PairwiseDisjoint A) {p : ℝ}
    (hp : ∀ a ∈ S, ν.real (A a) = p) :
    (Measure.pi fun _ : ι => ν).real {x | ∀ a ∈ S, ∃ i, x i ∈ A a} =
      ∑ r ∈ range (#S + 1), (-1) ^ r * (#S).choose r * (1 - r * p) ^ Fintype.card ι := by
  have hmass (T : Finset κ) (hT : T ∈ S.powerset) : ν.real (⋃ a ∈ T, A a) = #T * p := by
    rw [mem_powerset] at hT
    rw [measureReal_biUnion_finset (hd.subset (coe_subset.2 hT)) fun a _ => hA a,
      sum_congr rfl fun a ha => hp a (hT ha), sum_const, nsmul_eq_mul]
  have h := measureReal_pi_forall_exists_mem (fun _ : ι => ν) S (fun a _ => hA a)
    (F := fun _ => ∅) fun _ => MeasurableSet.empty
  simp only [Set.mem_empty_iff_false, not_false_eq_true, implies_true, and_true,
    Set.empty_union] at h
  rw [h, sum_congr rfl fun T hT => by rw [prod_const, card_univ, hmass T hT],
    sum_powerset_apply_card (fun r => (-1 : ℝ) ^ r * (1 - r * p) ^ Fintype.card ι)]
  refine sum_congr rfl fun r _ => ?_
  rw [nsmul_eq_mul]
  ring

end MeasureTheory
