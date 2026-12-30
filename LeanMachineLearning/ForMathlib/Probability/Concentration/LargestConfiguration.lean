/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Logic.Function.DependsOn
public import Mathlib.Probability.Moments.SubGaussian
public import TauCeti.Probability.Concentration.EntropyMethod.WeaklySelfBounding
import LeanMachineLearning.ForMathlib.MeasureTheory.ConditionalExpectation.EfronStein
import LeanMachineLearning.ForMathlib.Probability.Concentration.OneSidedLipschitz
import TauCeti.Analysis.SpecialFunctions.Log.Bennett
import TauCeti.Probability.McDiarmid.Basic

/-!
# The size of the largest configuration among independent random variables

Let `x i`, `i ∈ ι`, be independent random variables, not necessarily with the same law. For every
finite set `s` of indices let `Q s` be a property of the coordinates in `s` which passes to
subsets of `s`. If `x ∈ Q s`, then `s` is a *configuration* of `x`. Let `N x` be the size of the
largest configuration of `x`. Examples are the number of distinct values (`x` is injective on `s`),
the longest increasing subsequence (`x` is increasing on `s`), and the largest clique of a graph
whose edges are determined by the variables at the vertices.

A largest configuration `s` of `x` certifies the value `N x`: a point `y` that differs from `x` in
`k` coordinates of `s` satisfies `N x ≤ N y + k`. Also, `N` is self-bounding: the witness `g i` is
the size of the largest configuration without the index `i`. Therefore `N` has a variance of at most
its mean, a Bernstein tail above the mean and a Gaussian tail below the mean. Talagrand's inequality
gives the variance proxy `sup N`, and McDiarmid's inequality gives `|ι| / 4`.

The value `N x` is given by the hypothesis `IsGreatest {n | ∃ s, x ∈ Q s ∧ #s = n} (N x)`, so the
theorems apply to every description of `N`.

## Main results

* `TauCeti.IsWeaklySelfBounding.variance_le`, `TauCeti.IsSelfBounding.variance_le_integral`: the
  variance of a weakly `(a, b)`-self-bounding function `f` is at most `a E f + b`, and the variance
  of a self-bounding function is at most its mean.
* `TauCeti.IsSelfBounding.measureReal_integral_add_le`,
  `TauCeti.IsSelfBounding.measureReal_le_integral_sub`: Bernstein's form of the upper tail, and the
  Gaussian form of the lower tail.
* `ProbabilityTheory.exists_card_eq_and_forall_le_of_isGreatest`: the certificate.
* `ProbabilityTheory.exists_isSelfBounding_of_isGreatest`: the size of the largest configuration is
  self-bounding.
* `ProbabilityTheory.variance_le_integral_of_isGreatest`,
  `ProbabilityTheory.measureReal_integral_add_le_of_isGreatest`,
  `ProbabilityTheory.measureReal_le_integral_sub_of_isGreatest`: the variance and the two tails.
* `ProbabilityTheory.hasSubgaussianMGF_of_isGreatest`,
  `ProbabilityTheory.hasSubgaussianMGF_div_four_of_isGreatest`: the inequalities of Talagrand and
  McDiarmid.

The lemmas `antitone_setOf_pairwise`, `dependsOn_setOf_pairwise` and `measurableSet_setOf_pairwise`
check the hypotheses for sets of indices whose coordinates are pairwise related.

## References

* M. Talagrand, *Concentration of measure and isoperimetric inequalities in product spaces*, Publ.
  Math. IHES 81 (1995), Theorem 7.1.3 on configuration functions, for the deviation from the median.
* R. van Handel, *Probability in High Dimension*, version of December 2016, Problem 4.7, for the
  number of occupied bins.
-/

open Finset MeasureTheory ProbabilityTheory
open scoped NNReal

public section

variable {ι : Type*} [Fintype ι] {α : ι → Type*} [∀ i, MeasurableSpace (α i)]
  (P : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (P i)]

/-- **The variance of a weakly `(a, b)`-self-bounding function `f` is at most `a E f + b`**, by the
Efron-Stein inequality. -/
theorem TauCeti.IsWeaklySelfBounding.variance_le [DecidableEq ι] {a b : ℝ≥0}
    {f : (∀ i, α i) → ℝ} {g : ι → (∀ i, α i) → ℝ} (h : IsWeaklySelfBounding a b f g)
    (hf : Measurable f) (hg : ∀ i, Measurable (g i)) :
    Var[f; Measure.pi P] ≤ a * ∫ x, f x ∂Measure.pi P + b := by
  have hfi := h.integrable (P := P) hf.aemeasurable
  have hb (i : ι) : MemLp (fun x ↦ f x - g i x) 2 (Measure.pi P) := by
    refine (memLp_two_iff_integrable_sq (hf.sub (hg i)).aestronglyMeasurable).2
      (((hfi.const_mul a).add (integrable_const (b : ℝ))).mono'
        ((hf.sub (hg i)).pow_const 2).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_))
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact (single_le_sum (fun j _ ↦ sq_nonneg (f x - g j x)) (mem_univ i)).trans
      (h.sum_sq_sub_le x)
  refine (variance_pi_le_sum_integral_sq_of_abs_sub_le P hf hg h.update_eq (fun i ↦ (hb i).abs)
    fun i ↦ ae_of_all _ fun x ↦ le_rfl).trans ?_
  simp only [Pi.abs_apply, sq_abs]
  rw [← integral_finsetSum _ fun i _ ↦ (hb i).integrable_sq]
  refine (integral_mono (integrable_finsetSum _ fun i _ ↦ (hb i).integrable_sq)
    ((hfi.const_mul a).add (integrable_const (b : ℝ))) h.sum_sq_sub_le).trans_eq ?_
  simp [integral_add (hfi.const_mul a) (integrable_const (b : ℝ)), integral_const_mul]

namespace TauCeti.IsSelfBounding

variable [DecidableEq ι] {f : (∀ i, α i) → ℝ} {g : ι → (∀ i, α i) → ℝ}

/-- **The variance of a self-bounding function is at most its mean.** -/
theorem variance_le_integral (h : IsSelfBounding f g) (hf : Measurable f)
    (hg : ∀ i, Measurable (g i)) : Var[f; Measure.pi P] ≤ ∫ x, f x ∂Measure.pi P := by
  simpa using h.isWeaklySelfBounding.variance_le P hf hg

/-- **Bernstein's form of the upper tail of a self-bounding function**. -/
theorem measureReal_integral_add_le (h : IsSelfBounding f g) (hf : AEMeasurable f (Measure.pi P))
    (hg : ∀ i, Measurable (g i)) {t : ℝ} (ht : 0 ≤ t) :
    (Measure.pi P).real {x | ∫ y, f y ∂Measure.pi P + t ≤ f x} ≤
      Real.exp (-t ^ 2 / (2 * (∫ y, f y ∂Measure.pi P + t / 3))) := by
  rcases ht.eq_or_lt with rfl | ht0
  · simp
  rcases (integral_nonneg h.nonneg : 0 ≤ ∫ y, f y ∂Measure.pi P).eq_or_lt with hm | hm
  · -- If the mean vanishes, then `f` vanishes almost everywhere.
    have h0 := (integral_eq_zero_iff_of_nonneg h.nonneg (h.integrable hf)).1 hm.symm
    have h1 : (Measure.pi P).real {x | ∫ y, f y ∂Measure.pi P + t ≤ f x} = 0 := by
      refine (measureReal_eq_zero_iff (by finiteness)).2 (measure_eq_zero_iff_ae_notMem.2 ?_)
      filter_upwards [h0] with x hx
      simp [← hm, hx, ht0]
    exact h1.trans_le (Real.exp_pos _).le
  refine (h.measureReal_ge_le hf hg ht).trans (Real.exp_le_exp.2 ?_)
  have hu := Real.sq_div_le_bennettH (u := t / ∫ y, f y ∂Measure.pi P)
    (by linarith [div_nonneg ht hm.le])
  rw [neg_div, neg_le_neg_iff]
  refine Eq.trans_le ?_ (mul_le_mul_of_nonneg_left hu hm.le)
  field_simp

/-- **The lower tail of a self-bounding function** is Gaussian with its mean as variance proxy. -/
theorem measureReal_le_integral_sub (h : IsSelfBounding f g) (hf : AEMeasurable f (Measure.pi P))
    (hg : ∀ i, Measurable (g i)) {t : ℝ} (ht : 0 ≤ t) :
    (Measure.pi P).real {x | f x ≤ ∫ y, f y ∂Measure.pi P - t} ≤
      Real.exp (-t ^ 2 / (2 * ∫ y, f y ∂Measure.pi P)) := by
  rcases lt_or_ge (∫ y, f y ∂Measure.pi P) t with htm | htm
  · -- The event is empty, since `f` is nonnegative.
    have h0 : {x | f x ≤ ∫ y, f y ∂Measure.pi P - t} = ∅ :=
      Set.eq_empty_of_forall_notMem fun x hx ↦
        ((h.nonneg x).trans hx).not_gt (sub_neg.2 htm)
    rw [h0, measureReal_empty]
    exact (Real.exp_pos _).le
  rcases (integral_nonneg h.nonneg : 0 ≤ ∫ y, f y ∂Measure.pi P).eq_or_lt with hm | hm
  · simp [← hm]
  refine (h.measureReal_le_le hf hg ht).trans (Real.exp_le_exp.2 ?_)
  have h1 : t / ∫ y, f y ∂Measure.pi P ≤ 1 := (div_le_one hm).2 htm
  have h0 : 0 ≤ t / ∫ y, f y ∂Measure.pi P := div_nonneg ht hm.le
  have hu := Real.sq_div_le_bennettH (neg_le_neg h1)
  rw [neg_div, neg_le_neg_iff]
  calc t ^ 2 / (2 * ∫ y, f y ∂Measure.pi P)
      = (∫ y, f y ∂Measure.pi P) * ((-(t / ∫ y, f y ∂Measure.pi P)) ^ 2 / (2 * 1)) := by
        field_simp
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left (le_trans ?_ hu) hm.le
        gcongr <;> linarith

end TauCeti.IsSelfBounding

namespace ProbabilityTheory

variable {Q : Finset ι → Set (∀ i, α i)} {N : (∀ i, α i) → ℕ}

omit [Fintype ι] [∀ i, MeasurableSpace (α i)] in
/-- **The certificate for the size of the largest configuration**: a point `y` which differs from
`x` in `k` coordinates of a largest configuration of `x` satisfies `N x ≤ N y + k`. -/
theorem exists_card_eq_and_forall_le_of_isGreatest (hQ : Antitone Q)
    (hQd : ∀ s, DependsOn (· ∈ Q s) s) (hN : ∀ x, IsGreatest {n | ∃ s, x ∈ Q s ∧ #s = n} (N x))
    (x : ∀ i, α i) :
    ∃ s : Finset ι, #s = N x ∧ ∀ y : ∀ i, α i, ∀ t : Finset ι, (∀ i ∈ s, i ∉ t → x i = y i) →
      N x ≤ N y + #t := by
  classical
  obtain ⟨s, hs, hsN⟩ := (hN x).1
  refine ⟨s, hsN, fun y t hy ↦ ?_⟩
  have h : y ∈ Q (s \ t) := (hQd (s \ t) fun i hi ↦ by
    have := mem_sdiff.1 (mem_coe.1 hi)
    exact hy i this.1 this.2).mp (hQ sdiff_subset hs)
  rw [← hsN]
  exact card_le_card_sdiff_add_card.trans (Nat.add_le_add_right ((hN y).2 ⟨_, h, rfl⟩) _)

omit [Fintype ι] in
/-- The size of the largest configuration is measurable. The configurations may consist of items of
any finite type `κ`. -/
theorem measurable_of_isGreatest {κ : Type*} [Finite κ] {Q : Finset κ → Set (∀ i, α i)}
    (hQm : ∀ s, MeasurableSet (Q s))
    (hN : ∀ x, IsGreatest {n | ∃ s, x ∈ Q s ∧ #s = n} (N x)) :
    Measurable N := by
  refine measurable_of_Ici fun n ↦ ?_
  have h : N ⁻¹' Set.Ici n = ⋃ s ∈ {s : Finset κ | n ≤ #s}, Q s := by
    ext x
    simp only [Set.mem_preimage, Set.mem_Ici, Set.mem_iUnion, exists_prop]
    constructor
    · obtain ⟨s, hs, hsN⟩ := (hN x).1
      exact fun hn ↦ ⟨s, hn.trans_eq hsN.symm, hs⟩
    · rintro ⟨s, hn, hs⟩
      exact le_trans hn ((hN x).2 ⟨s, hs, rfl⟩)
  rw [h]
  exact .biUnion (Set.to_countable _) fun s _ ↦ hQm s

omit [Fintype ι] in
/-- **The size of the largest configuration without a coordinate.** Let the configurations be sets
of items, where the item `k` uses the coordinates in `J k`. The size `g i` of the largest
configuration whose items do not use the coordinate `i` is measurable and does not depend on this
coordinate, and it is smaller than `N` by at most the number of items of a largest configuration
that use `i`. -/
theorem exists_measurable_sub_le_card_of_isGreatest [DecidableEq ι] {κ : Type*} [Finite κ]
    {J : κ → Finset ι} {Q : Finset κ → Set (∀ i, α i)} (hQm : ∀ s, MeasurableSet (Q s))
    (hQ : Antitone Q) (hQd : ∀ s, DependsOn (· ∈ Q s) {i | ∃ k ∈ s, i ∈ J k})
    (hN : ∀ x, IsGreatest {n | ∃ s, x ∈ Q s ∧ #s = n} (N x)) :
    ∃ g : ι → (∀ i, α i) → ℕ, (∀ i, Measurable (g i)) ∧
      (∀ i x y, g i (Function.update x i y) = g i x) ∧ (∀ i x, g i x ≤ N x) ∧
      ∀ x s, x ∈ Q s → #s = N x → ∀ i, N x ≤ g i x + #{k ∈ s | i ∈ J k} := by
  classical
  have := Fintype.ofFinite κ
  let F (i : ι) (x : ∀ i, α i) : Finset (Finset κ) := {s | (∀ k ∈ s, i ∉ J k) ∧ x ∈ Q s}
  have h0 (i : ι) (x : ∀ i, α i) : ∅ ∈ F i x := by
    obtain ⟨s, hs, -⟩ := (hN x).1
    simpa [F] using hQ (empty_subset s) hs
  refine ⟨fun i x ↦ (F i x).sup card, fun i ↦ measurable_of_isGreatest
    (Q := fun s ↦ {x | (∀ k ∈ s, i ∉ J k) ∧ x ∈ Q s})
    (fun s ↦ (MeasurableSet.const _).inter (hQm s)) fun x ↦ ⟨?_, ?_⟩,
    fun i x y ↦ ?_, fun i x ↦ ?_, fun x s hs hsN i ↦ ?_⟩
  · obtain ⟨s, hs, hsG⟩ := exists_mem_eq_sup (F i x) ⟨∅, h0 i x⟩ card
    exact ⟨s, (mem_filter.1 hs).2, hsG.symm⟩
  · rintro n ⟨s, hs, rfl⟩
    exact le_sup (f := card) (mem_filter.2 ⟨mem_univ _, hs⟩)
  · have h : F i (Function.update x i y) = F i x := filter_congr fun s _ ↦
      and_congr_right fun hi ↦ (hQd s fun j ⟨k, hk, hj⟩ ↦ Function.update_of_ne
        (ne_of_mem_of_not_mem hj (hi k hk)) _ _).to_iff
    simp only [h]
  · exact Finset.sup_le fun s hs ↦ (hN x).2 ⟨s, (mem_filter.1 hs).2.2, rfl⟩
  · -- Remove the items that use the coordinate `i`.
    rw [← hsN, ← card_filter_add_card_filter_not (s := s) (i ∈ J ·), add_comm]
    exact Nat.add_le_add_right (le_sup (f := card) (mem_filter.2 ⟨mem_univ _,
      fun k hk ↦ (mem_filter.1 hk).2, hQ (filter_subset _ s) hs⟩)) _

/-- **The size of the largest configuration is self-bounding.** The witness for the index `i` is the
size of the largest configuration without `i`. -/
theorem exists_isSelfBounding_of_isGreatest [DecidableEq ι] (hQm : ∀ s, MeasurableSet (Q s))
    (hQ : Antitone Q) (hQd : ∀ s, DependsOn (· ∈ Q s) s)
    (hN : ∀ x, IsGreatest {n | ∃ s, x ∈ Q s ∧ #s = n} (N x)) :
    ∃ g : ι → (∀ i, α i) → ℝ, TauCeti.IsSelfBounding (fun x ↦ (N x : ℝ)) g ∧
      ∀ i, Measurable (g i) := by
  obtain ⟨g, hgm, hgi, hgN, hg⟩ := exists_measurable_sub_le_card_of_isGreatest (J := singleton)
    hQm hQ (fun s ↦ by simpa using hQd s) hN
  have hsub (x : ∀ i, α i) {s : Finset ι} (hs : x ∈ Q s) (hsN : #s = N x) (i : ι) :
      (N x : ℝ) - g i x ≤ if i ∈ s then 1 else 0 := by
    have h := hg x s hs hsN i
    simp only [mem_singleton, filter_eq] at h
    rw [sub_le_iff_le_add']
    split_ifs with hi <;> simp only [hi, ite_true, ite_false, card_singleton, card_empty] at h <;>
      exact_mod_cast h
  refine ⟨fun i x ↦ g i x, TauCeti.isSelfBounding_def.2
    ⟨fun i x y ↦ by rw [hgi], fun i x ↦ ⟨by simpa using hgN i x, ?_⟩, fun x ↦ ?_⟩,
    fun i ↦ measurable_from_top.comp (hgm i)⟩
  · obtain ⟨s, hs, hsN⟩ := (hN x).1
    exact (hsub x hs hsN i).trans (by split_ifs <;> simp)
  · obtain ⟨s, hs, hsN⟩ := (hN x).1
    exact (sum_le_sum fun i _ ↦ hsub x hs hsN i).trans_eq (by simp [hsN])

/-- **The variance of the size of the largest configuration is at most its mean.** -/
theorem variance_le_integral_of_isGreatest (hQm : ∀ s, MeasurableSet (Q s))
    (hQ : Antitone Q) (hQd : ∀ s, DependsOn (· ∈ Q s) s)
    (hN : ∀ x, IsGreatest {n | ∃ s, x ∈ Q s ∧ #s = n} (N x)) :
    Var[fun x ↦ (N x : ℝ); Measure.pi P] ≤ ∫ x, (N x : ℝ) ∂Measure.pi P := by
  classical
  obtain ⟨g, h, hg⟩ := exists_isSelfBounding_of_isGreatest hQm hQ hQd hN
  exact h.variance_le_integral P (measurable_from_top.comp (measurable_of_isGreatest hQm hN)) hg

/-- **The upper tail of the size of the largest configuration**, in Bernstein's form. -/
theorem measureReal_integral_add_le_of_isGreatest (hQm : ∀ s, MeasurableSet (Q s))
    (hQ : Antitone Q) (hQd : ∀ s, DependsOn (· ∈ Q s) s)
    (hN : ∀ x, IsGreatest {n | ∃ s, x ∈ Q s ∧ #s = n} (N x)) {t : ℝ} (ht : 0 ≤ t) :
    (Measure.pi P).real {x | ∫ y, (N y : ℝ) ∂Measure.pi P + t ≤ N x} ≤
      Real.exp (-t ^ 2 / (2 * (∫ y, (N y : ℝ) ∂Measure.pi P + t / 3))) := by
  classical
  obtain ⟨g, h, hg⟩ := exists_isSelfBounding_of_isGreatest hQm hQ hQd hN
  exact h.measureReal_integral_add_le P
    (measurable_from_top.comp (measurable_of_isGreatest hQm hN)).aemeasurable hg ht

/-- **The lower tail of the size of the largest configuration** has its mean as variance proxy. -/
theorem measureReal_le_integral_sub_of_isGreatest (hQm : ∀ s, MeasurableSet (Q s))
    (hQ : Antitone Q) (hQd : ∀ s, DependsOn (· ∈ Q s) s)
    (hN : ∀ x, IsGreatest {n | ∃ s, x ∈ Q s ∧ #s = n} (N x)) {t : ℝ} (ht : 0 ≤ t) :
    (Measure.pi P).real {x | (N x : ℝ) ≤ ∫ y, (N y : ℝ) ∂Measure.pi P - t} ≤
      Real.exp (-t ^ 2 / (2 * ∫ y, (N y : ℝ) ∂Measure.pi P)) := by
  classical
  obtain ⟨g, h, hg⟩ := exists_isSelfBounding_of_isGreatest hQm hQ hQd hN
  exact h.measureReal_le_integral_sub P
    (measurable_from_top.comp (measurable_of_isGreatest hQm hN)).aemeasurable hg ht

/-- **McDiarmid's inequality for the size of the largest configuration**: the variance proxy is a
quarter of the number of variables. -/
theorem hasSubgaussianMGF_div_four_of_isGreatest (hQm : ∀ s, MeasurableSet (Q s))
    (hQ : Antitone Q) (hQd : ∀ s, DependsOn (· ∈ Q s) s)
    (hN : ∀ x, IsGreatest {n | ∃ s, x ∈ Q s ∧ #s = n} (N x)) :
    HasSubgaussianMGF (fun x ↦ (N x : ℝ) - ∫ y, (N y : ℝ) ∂Measure.pi P) (Fintype.card ι / 4)
      (Measure.pi P) := by
  have hle (i : ι) (x y : ∀ i, α i) (h : ∀ j, j ≠ i → x j = y j) : (N x : ℝ) - N y ≤ 1 := by
    obtain ⟨s, -, hs⟩ := exists_card_eq_and_forall_le_of_isGreatest hQ hQd hN x
    rw [sub_le_iff_le_add']
    exact_mod_cast hs y {i} fun j _ hj ↦ h j (by simpa using hj)
  convert TauCeti.Probability.hasSubgaussianMGF_of_bounded_differences P (fun x ↦ (N x : ℝ))
    (measurable_from_top.comp (measurable_of_isGreatest hQm hN)) (fun _ ↦ 1) fun i x y h ↦
      abs_sub_le_iff.2 ⟨hle i x y h, hle i y x fun j hj ↦ (h j hj).symm⟩ using 1
  simp [div_eq_mul_inv]

/-- **Talagrand's inequality for the size of the largest configuration**: the variance proxy is an
upper bound of that size. -/
theorem hasSubgaussianMGF_of_isGreatest [∀ i, StandardBorelSpace (α i)]
    (hQm : ∀ s, MeasurableSet (Q s)) (hQ : Antitone Q) (hQd : ∀ s, DependsOn (· ∈ Q s) s)
    (hN : ∀ x, IsGreatest {n | ∃ s, x ∈ Q s ∧ #s = n} (N x)) {v : ℝ≥0}
    (hv : ∀ᵐ x ∂Measure.pi P, (N x : ℝ) ≤ v) :
    HasSubgaussianMGF (fun x ↦ (N x : ℝ) - ∫ y, (N y : ℝ) ∂Measure.pi P) v (Measure.pi P) := by
  classical
  choose s hs h using exists_card_eq_and_forall_le_of_isGreatest hQ hQd hN
  refine hasSubgaussianMGF_sub_integral_pi (c := fun i x ↦ if i ∈ s x then 1 else 0)
    (measurable_from_top.comp (measurable_of_isGreatest hQm hN)).aemeasurable
    (ae_of_all _ fun x y ↦ ?_) (hv.mono fun x hx ↦ by simpa [hs] using hx)
  rw [sub_le_iff_le_add']
  refine (Nat.cast_le (α := ℝ).2 (h x y {i ∈ s x | x i ≠ y i} fun i hi hi' ↦ by
    simpa [hi] using hi')).trans_eq ?_
  simp only [Nat.cast_add, Set.indicator_apply, Set.mem_ofPred_eq, ← ite_and, sum_boole]
  congr 3
  ext i
  simp [and_comm]

section Pairwise

variable (R : ∀ i j, α i → α j → Prop)

omit [Fintype ι] [∀ i, MeasurableSpace (α i)] in
/-- Sets of indices whose coordinates are pairwise related: the property passes to subsets. -/
theorem antitone_setOf_pairwise :
    Antitone fun s : Finset ι ↦ {x : ∀ i, α i | (s : Set ι).Pairwise fun i j ↦ R i j (x i) (x j)} :=
  fun _ _ hst _ hx ↦ Set.Pairwise.mono (coe_subset.2 hst) hx

omit [Fintype ι] [∀ i, MeasurableSpace (α i)] in
/-- Sets of indices whose coordinates are pairwise related: the property is determined by the
coordinates in the set. -/
theorem dependsOn_setOf_pairwise (s : Finset ι) :
    DependsOn (· ∈ {x : ∀ i, α i | (s : Set ι).Pairwise fun i j ↦ R i j (x i) (x j)}) s :=
  fun x y h ↦ propext <| forall₂_congr fun i hi ↦ forall₂_congr fun j hj ↦ by
    simp only [h i hi, h j hj]

omit [Fintype ι] in
/-- Sets of indices whose coordinates are pairwise related: the property is measurable if the
relations are. -/
theorem measurableSet_setOf_pairwise {R : ∀ i j, α i → α j → Prop}
    (hR : ∀ i j, i ≠ j → MeasurableSet {p : α i × α j | R i j p.1 p.2}) (s : Finset ι) :
    MeasurableSet {x : ∀ i, α i | (s : Set ι).Pairwise fun i j ↦ R i j (x i) (x j)} := by
  simp only [Set.Pairwise, Set.ofPred_forall]
  exact .biInter s.countable_toSet fun i _ ↦ .biInter s.countable_toSet fun j _ ↦
    .iInter fun hij ↦ (hR i j hij).preimage
      ((measurable_pi_apply i).prodMk (measurable_pi_apply j))

end Pairwise

end ProbabilityTheory
