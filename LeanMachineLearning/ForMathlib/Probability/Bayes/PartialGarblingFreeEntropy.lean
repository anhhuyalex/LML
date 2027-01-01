/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Bayes.ObservationExchange
public import LeanMachineLearning.ForMathlib.Probability.Kernel.PartialGarbling
public import Mathlib.MeasureTheory.Constructions.Pi
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.LogRpow
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.DisjointUnion
import LeanMachineLearning.ForMathlib.Probability.Bayes.ConditionalMeanComparison
import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.MeasurableSpace.Pi.SplitAt

/-!
# The free entropy of observations of which a few are garbled

Given the parameter `x`, the observations `y j` are independent with the densities `p j · x`. Every
observation is kept with probability `1 - ε`, and it is garbled with probability `ε`: then it is
replaced by a random variable `w` with the density `g j · (y j)`. In the reference model it is
replaced by pure noise instead. The difference of the free entropies of the two models is at most
`ε` times the sum over `j` of the information of the garbled observation `j`, for a statistician who
knows all other observations `y k`, `k ≠ j`, without any garbling.

This gives a lower bound for the information of a new observation by a difference of free entropies.
The garbled observations can be chosen freely, for example as signs that are almost independent of
the parameter; then the information is a mean square of a posterior mean.

## Main results

* `ProbabilityTheory.integrable_mul_log_integral_prod`: the free entropy of independent
  observations is an absolutely convergent integral.
* `ProbabilityTheory.evidenceEntropy_partialGarbling_sub_le`: the comparison.
* `ProbabilityTheory.integral_evidenceEntropy_partialGarbling_sub_le`: the same comparison, averaged
  over a random design that is known.

## References

No source found for this form. The use of a small number of additional observations is from
J. Barbier, F. Krzakala, N. Macris, L. Miolane and L. Zdeborová, *Optimal errors and phase
transitions in high-dimensional generalized linear models*, PNAS (2019), arXiv:1708.03395,
Section 5.1.
-/

public section

open MeasureTheory Real Set TauCeti

namespace ProbabilityTheory

variable {X J : Type*} [MeasurableSpace X] [Fintype J] {μ : Measure X}

section Product

variable {O : J → Type*} [∀ j, MeasurableSpace (O j)] {ν : ∀ j, Measure (O j)}
  [∀ j, SigmaFinite (ν j)] {L : ∀ j, O j → X → ℝ} {m M : ∀ j, O j → ℝ}

omit [∀ j, SigmaFinite (ν j)] in
/-- The evidence `Z` of independent observations satisfies
`|Z log Z| ≤ ∏ j, M j (1 + |log (m j)| + |log (M j)|)`, if the density of the observation `j` is
between `m j > 0` and `M j`. -/
theorem abs_mul_log_integral_prod_le [IsProbabilityMeasure μ]
    (hL : ∀ j, Measurable (Function.uncurry (L j))) (hm : ∀ j y, 0 < m j y)
    (hLm : ∀ j y x, L j y x ∈ Icc (m j y) (M j y)) (y : ∀ j, O j) :
    |(∫ x, ∏ j, L j (y j) x ∂μ) * log (∫ x, ∏ j, L j (y j) x ∂μ)| ≤
      ∏ j, M j (y j) * (1 + |log (m j (y j))| + |log (M j (y j))|) := by
  obtain ⟨x₀⟩ := nonempty_of_isProbabilityMeasure μ
  have hM (j : J) (y : O j) : 0 < M j y := (hm j y).trans_le ((hLm j y x₀).1.trans (hLm j y x₀).2)
  have hprod (x : X) : ∏ j, L j (y j) x ∈ Icc (∏ j, m j (y j)) (∏ j, M j (y j)) :=
    ⟨Finset.prod_le_prod₀ (fun j _ => (hm j _).le) fun j _ => (hLm j _ x).1,
      Finset.prod_le_prod₀ (fun j _ => (hm j _).le.trans (hLm j _ x).1) fun j _ => (hLm j _ x).2⟩
  have hint : Integrable (fun x => ∏ j, L j (y j) x) μ :=
    .of_bound ((measurable_prod_likelihood hL).comp measurable_prodMk_left).aestronglyMeasurable
      (∏ j, M j (y j)) (.of_forall fun x => (norm_of_nonneg (Finset.prod_nonneg fun j _ =>
        (hm j _).le.trans (hLm j _ x).1)).trans_le (hprod x).2)
  have hZm : ∫ x, ∏ j, L j (y j) x ∂μ ∈ Icc (∏ j, m j (y j)) (∏ j, M j (y j)) :=
    ⟨by simpa using integral_mono (integrable_const _) hint fun x => (hprod x).1,
      by simpa using integral_mono hint (integrable_const _) fun x => (hprod x).2⟩
  have h0 : 0 < ∏ j, m j (y j) := Finset.prod_pos fun j _ => hm j _
  rw [abs_mul, abs_of_nonneg (h0.le.trans hZm.1)]
  refine le_trans ?_ (prod_mul_one_add_abs_log_le (fun j => hm j (y j)) fun j => hM j (y j))
  refine mul_le_mul hZm.2 ((abs_log_le_of_mem_Icc h0 hZm).trans ?_) (abs_nonneg _)
    (Finset.prod_nonneg fun j _ => (hM j _).le)
  linarith

/-- **The free entropy of independent observations is an absolutely convergent integral** if the
density `L j y x` is between `m j y > 0` and `M j y` for all `x`, and the functions
`M j * (1 + |log (m j)| + |log (M j)|)` are integrable. -/
theorem integrable_mul_log_integral_prod [IsProbabilityMeasure μ]
    (hL : ∀ j, Measurable (Function.uncurry (L j))) (hm : ∀ j y, 0 < m j y)
    (hLm : ∀ j y x, L j y x ∈ Icc (m j y) (M j y))
    (hi : ∀ j, Integrable (fun y => M j y * (1 + |log (m j y)| + |log (M j y)|)) (ν j)) :
    Integrable (fun y : ∀ j, O j => (∫ x, ∏ j, L j (y j) x ∂μ) * log (∫ x, ∏ j, L j (y j) x ∂μ))
      (Measure.pi ν) := by
  have hZ : Measurable fun y : ∀ j, O j => ∫ x, ∏ j, L j (y j) x ∂μ :=
    (StronglyMeasurable.integral_prod_right' (ν := μ)
      (measurable_prod_likelihood hL).stronglyMeasurable).measurable
  exact (Integrable.fintype_prod_dep hi).mono' (hZ.mul hZ.log).aestronglyMeasurable
    (.of_forall (abs_mul_log_integral_prod_le hL hm hLm))

/-- One observation is separated from the others in the free entropy. -/
private theorem evidenceEntropy_prod_eq [DecidableEq J] (i : J) :
    evidenceEntropy (Measure.pi ν) μ (fun y x => ∏ j, L j (y j) x) =
      evidenceEntropy ((ν i).prod (Measure.pi fun j : {j // j ≠ i} => ν j)) μ
        (fun z x => L i z.1 x * ∏ j : {j // j ≠ i}, L j (z.2 j) x) := by
  have h := (measurePreserving_piSplitAt ν i).integral_comp' (g := fun z =>
    (∫ x, L i z.1 x * ∏ j : {j // j ≠ i}, L j (z.2 j) x ∂μ) *
      log (∫ x, L i z.1 x * ∏ j : {j // j ≠ i}, L j (z.2 j) x ∂μ))
  rw [evidenceEntropy_def, evidenceEntropy_def, ← h]
  refine integral_congr_ae (.of_forall fun y => ?_)
  simp only [Fintype.prod_eq_mul_prod_subtype_ne _ i, MeasurableEquiv.piSplitAt_apply]

/-- The integrand of the free entropy with one observation separated is integrable. -/
private theorem integrable_evidence_prod [DecidableEq J] (i : J)
    (h : Integrable (fun y : ∀ j, O j =>
      (∫ x, ∏ j, L j (y j) x ∂μ) * log (∫ x, ∏ j, L j (y j) x ∂μ)) (Measure.pi ν)) :
    Integrable (fun z : O i × (∀ j : {j // j ≠ i}, O j) =>
      (∫ x, L i z.1 x * ∏ j : {j // j ≠ i}, L j (z.2 j) x ∂μ) *
        log (∫ x, L i z.1 x * ∏ j : {j // j ≠ i}, L j (z.2 j) x ∂μ))
      ((ν i).prod (Measure.pi fun j : {j // j ≠ i} => ν j)) := by
  refine ((measurePreserving_piSplitAt ν i).integrable_comp_emb
    (MeasurableEquiv.measurableEmbedding _)).1 (h.congr (.of_forall fun y => ?_))
  simp only [Fintype.prod_eq_mul_prod_subtype_ne _ i, Function.comp_apply,
    MeasurableEquiv.piSplitAt_apply]

end Product

section Garbling

variable {Y W : Type*} [MeasurableSpace Y] [MeasurableSpace W] {ν : Measure Y} {ρ : Measure W}
  {p : Y → X → ℝ} {g : W → Y → ℝ} {m M : Y → ℝ} {a b ε : ℝ}

/-- The density of a garbled observation is between the bounds of the garbling. -/
private theorem integral_mul_mem_Icc {p : Y → ℝ} (hp0 : ∀ y, 0 ≤ p y) (hp1 : ∫ y, p y ∂ν = 1)
    {h : Y → ℝ} (hh : Measurable h) (hab : ∀ y, h y ∈ Icc a b) :
    Integrable (fun y => h y * p y) ν ∧ ∫ y, h y * p y ∂ν ∈ Icc a b := by
  have hpi : Integrable p ν := .of_integral_ne_zero (hp1.trans_ne one_ne_zero)
  have hi : Integrable (fun y => h y * p y) ν :=
    hpi.bdd_mul (c := max |a| |b|) hh.aestronglyMeasurable
      (.of_forall fun y => abs_le_max_abs_abs (hab y).1 (hab y).2)
  refine ⟨hi, ?_, ?_⟩
  · simpa [integral_const_mul, hp1] using integral_mono (hpi.const_mul a) hi
      fun y => mul_le_mul_of_nonneg_right (hab y).1 (hp0 y)
  · simpa [integral_const_mul, hp1] using integral_mono hi (hpi.const_mul b)
      fun y => mul_le_mul_of_nonneg_right (hab y).2 (hp0 y)

/-- The density of a garbled observation has total mass one. -/
private theorem integral_integral_mul_eq_one [SFinite ν] [IsProbabilityMeasure ρ] {p : Y → ℝ}
    (hp1 : ∫ y, p y ∂ν = 1) (hg : Measurable (Function.uncurry g)) (hab : ∀ w y, g w y ∈ Icc a b)
    (hg1 : ∀ y, ∫ w, g w y ∂ρ = 1) : ∫ w, ∫ y, g w y * p y ∂ν ∂ρ = 1 := by
  have hpi : Integrable p ν := .of_integral_ne_zero (hp1.trans_ne one_ne_zero)
  have hi : Integrable (fun z : W × Y => g z.1 z.2 * p z.2) (ρ.prod ν) :=
    (hpi.comp_snd ρ).bdd_mul (c := max |a| |b|) hg.aestronglyMeasurable
      (.of_forall fun z => abs_le_max_abs_abs (hab z.1 z.2).1 (hab z.1 z.2).2)
  rw [integral_integral_swap hi]
  simp only [integral_mul_const, hg1, one_mul, hp1]

/-- The density of a garbled observation is measurable in the observation and the parameter. -/
private theorem measurable_integral_mul [SFinite ν] (hp : Measurable (Function.uncurry p))
    (hg : Measurable (Function.uncurry g)) :
    Measurable (Function.uncurry fun w x => ∫ y, g w y * p y x ∂ν) := by
  have h : Measurable fun z : (W × X) × Y => g z.1.1 z.2 * p z.2 z.1.2 :=
    (hg.comp (measurable_fst.fst.prodMk measurable_snd)).mul
      (hp.comp (measurable_snd.prodMk measurable_fst.snd))
  exact (StronglyMeasurable.integral_prod_right' (ν := ν) h.stronglyMeasurable).measurable

private theorem measurable_partialGarblingDensity [SFinite ν]
    (hp : Measurable (Function.uncurry p)) (hg : Measurable (Function.uncurry g)) :
    Measurable (Function.uncurry fun z x => partialGarblingDensity ν ε g (fun y => p y x) z) := by
  have h : Measurable (Sum.elim (fun z : Y × X => (1 - ε) * p z.1 z.2)
      fun z : W × X => ε * ∫ y, g z.1 y * p y z.2 ∂ν) :=
    (hp.const_mul _).sumElim ((measurable_integral_mul hp hg).const_mul _)
  simp only [partialGarblingDensity_def]
  convert h.comp (MeasurableEquiv.sumProdDistrib Y W X).measurable using 1
  ext ⟨y | w, x⟩ <;> rfl

omit [MeasurableSpace X] in
private theorem partialGarblingDensity_mem_Icc (hε : ε ∈ Ioo 0 1) (hm : ∀ y, 0 < m y)
    (hpm : ∀ y x, p y x ∈ Icc (m y) (M y)) (hp1 : ∀ x, ∫ y, p y x ∂ν = 1)
    (hg : Measurable (Function.uncurry g)) (hab : ∀ w y, g w y ∈ Icc a b) (z : Y ⊕ W) (x : X) :
    partialGarblingDensity ν ε g (fun y => p y x) z ∈
      Icc (Sum.elim (fun y => (1 - ε) * m y) (fun _ => ε * a) z)
        (Sum.elim (fun y => (1 - ε) * M y) (fun _ => ε * b) z) := by
  rw [partialGarblingDensity_def]
  rcases z with y | w
  · exact ⟨mul_le_mul_of_nonneg_left (hpm y x).1 (sub_nonneg.2 hε.2.le),
      mul_le_mul_of_nonneg_left (hpm y x).2 (sub_nonneg.2 hε.2.le)⟩
  · have h := (integral_mul_mem_Icc (fun y => (hm y).le.trans (hpm y x).1) (hp1 x)
      (hg.comp measurable_prodMk_left) (hab w)).2
    exact ⟨mul_le_mul_of_nonneg_left h.1 hε.1.le, mul_le_mul_of_nonneg_left h.2 hε.1.le⟩

/-- The integrability condition for an observation that is garbled with probability `ε`. -/
private theorem integrable_bound_partialGarbling [IsFiniteMeasure ρ] (hε : ε ∈ Ioo 0 1)
    (hmm : Measurable m) (hMm : Measurable M) (hm : ∀ y, 0 < m y) (hM : ∀ y, 0 < M y)
    (hi : Integrable (fun y => M y * (1 + |log (m y)| + |log (M y)|)) ν) :
    Integrable (fun z => Sum.elim (fun y => (1 - ε) * M y) (fun _ => ε * b) z *
      (1 + |log (Sum.elim (fun y => (1 - ε) * m y) (fun _ => ε * a) z)| +
        |log (Sum.elim (fun y => (1 - ε) * M y) (fun _ => ε * b) z)|))
      (ν.map Sum.inl + ρ.map Sum.inr : Measure (Y ⊕ W)) := by
  have hε' : 0 < 1 - ε := sub_pos.2 hε.2
  refine integrable_map_inl_add_map_inr_iff.2 ⟨?_, by
    simp only [Sum.elim_inr]
    exact integrable_const _⟩
  refine (hi.const_mul ((1 - ε) * (1 + 2 * |log (1 - ε)|))).mono'
    (by simp only [Sum.elim_inl]; fun_prop : Measurable _).aestronglyMeasurable
    (.of_forall fun y => ?_)
  have hMy := hM y
  simp only [Sum.elim_inl]
  rw [norm_of_nonneg (by positivity)]
  calc _ ≤ (1 - ε) * M y * ((1 + 2 * |log (1 - ε)|) * (1 + |log (m y)| + |log (M y)|)) :=
        mul_le_mul_of_nonneg_left (one_add_abs_log_mul_add_le hε' (hm y) hMy) (by positivity)
    _ = _ := by ring

end Garbling

section Comparison

variable {Y W : J → Type*} [∀ j, MeasurableSpace (Y j)] [∀ j, MeasurableSpace (W j)]
  {ν : ∀ j, Measure (Y j)} [∀ j, SigmaFinite (ν j)] {ρ : ∀ j, Measure (W j)}
  [∀ j, IsProbabilityMeasure (ρ j)] {p : ∀ j, Y j → X → ℝ} {m M : ∀ j, Y j → ℝ}
  {g : ∀ j, W j → Y j → ℝ} {a b ε : ℝ}

/-- The free entropy of partly garbled observations is an absolutely convergent integral. -/
private theorem integrable_mul_log_partialGarbling [IsProbabilityMeasure μ]
    (hp : ∀ j, Measurable (Function.uncurry (p j))) (hmm : ∀ j, Measurable (m j))
    (hMm : ∀ j, Measurable (M j)) (hm : ∀ j y, 0 < m j y)
    (hpm : ∀ j y x, p j y x ∈ Icc (m j y) (M j y)) (hp1 : ∀ j x, ∫ y, p j y x ∂ν j = 1)
    (hi : ∀ j, Integrable (fun y => M j y * (1 + |log (m j y)| + |log (M j y)|)) (ν j))
    (hε : ε ∈ Ioo 0 1) (ha : 0 < a) (hg : ∀ j, Measurable (Function.uncurry (g j)))
    (hab : ∀ j w y, g j w y ∈ Icc a b) :
    Integrable (fun z : ∀ j, Y j ⊕ W j =>
      (∫ x, ∏ j, partialGarblingDensity (ν j) ε (g j) (fun y => p j y x) (z j) ∂μ) *
        log (∫ x, ∏ j, partialGarblingDensity (ν j) ε (g j) (fun y => p j y x) (z j) ∂μ))
      (Measure.pi fun j => (ν j).map Sum.inl + (ρ j).map Sum.inr) := by
  obtain ⟨x₀⟩ := nonempty_of_isProbabilityMeasure μ
  refine integrable_mul_log_integral_prod
    (L := fun j z x => partialGarblingDensity (ν j) ε (g j) (fun y => p j y x) z)
    (fun j => measurable_partialGarblingDensity (hp j) (hg j)) ?_
    (fun j => partialGarblingDensity_mem_Icc hε (hm j) (hpm j) (hp1 j) (hg j) (hab j))
    fun j => integrable_bound_partialGarbling hε (hmm j) (hMm j) (hm j)
      (fun y => (hm j y).trans_le ((hpm j y x₀).1.trans (hpm j y x₀).2)) (hi j)
  rintro j (y | w)
  exacts [mul_pos (sub_pos.2 hε.2) (hm j y), mul_pos hε.1 ha]

/-- The information of a garbled observation `i` decreases if the other observations are partly
garbled, too. -/
private theorem observationInformation_partialGarbling_le [IsProbabilityMeasure μ] [DecidableEq J]
    (hp : ∀ j, Measurable (Function.uncurry (p j))) (hp0 : ∀ j y x, 0 ≤ p j y x)
    (hp1 : ∀ j x, ∫ y, p j y x ∂ν j = 1)
    (hε : ε ∈ Ioo 0 1) (ha : 0 < a) (hg : ∀ j, Measurable (Function.uncurry (g j)))
    (hab : ∀ j w y, g j w y ∈ Icc a b) (hg1 : ∀ j y, ∫ w, g j w y ∂ρ j = 1) (i : J) :
    observationInformation (Measure.pi fun j : {j // j ≠ i} => (ν j).map Sum.inl +
        (ρ j).map Sum.inr) μ (ρ i) (fun z x => ∏ j : {j // j ≠ i},
          partialGarblingDensity (ν j) ε (g j) (fun y => p j y x) (z j))
        (fun w x => ∫ y, g i w y * p i y x ∂ν i) ≤
      observationInformation (Measure.pi fun j : {j // j ≠ i} => ν j) μ (ρ i)
        (fun y x => ∏ j : {j // j ≠ i}, p j (y j) x) (fun w x => ∫ y, g i w y * p i y x ∂ν i) := by
  have hmem (j : J) (w : W j) (x : X) := integral_mul_mem_Icc (fun y => hp0 j y x) (hp1 j x)
    ((hg j).comp (measurable_prodMk_left (x := w))) (hab j w)
  have hg0 (j : J) (w : W j) (y : Y j) : 0 ≤ g j w y := ha.le.trans (hab j w y).1
  have hq0 (j : J) (z : Y j ⊕ W j) (x : X) :
      0 ≤ partialGarblingDensity (ν j) ε (g j) (fun y => p j y x) z := by
    rw [partialGarblingDensity_def]
    rcases z with y | w
    exacts [mul_nonneg (sub_nonneg.2 hε.2.le) (hp0 j y x),
      mul_nonneg hε.1.le (ha.le.trans (hmem j w x).2.1)]
  choose κ hκ hκp using fun j => exists_kernel_comp_withDensity_eq_partialGarblingDensity
    (ν := ν j) (ρ := ρ j) (hg j) (hg0 j) (hg1 j) (Ioo_subset_Icc_self hε)
  obtain ⟨κJ, hκJ, h⟩ := exists_kernel_pi_comp_withDensity_eq (J := {j // j ≠ i})
    (ν := fun j => ν j) (κ := fun j => κ j)
    (ρ := fun j => (ν j).map Sum.inl + (ρ j).map Sum.inr) (L := fun j => p j)
    (L' := fun j z x => partialGarblingDensity (ν j) ε (g j) (fun y => p j y x) z)
    (fun j => hp j) (fun j => hp0 j) (fun j => hp1 j)
    (fun j => measurable_partialGarblingDensity (hp j) (hg j)) (fun j => hq0 j)
    fun j x => hκp j _ ((hp j).comp measurable_prodMk_right) (fun y => hp0 j y x)
      fun w => (hmem j w x).1
  exact observationInformation_le_of_comp (measurable_integral_mul (hp i) (hg i)) ha
    (fun w x => (hmem i w x).2) (measurable_prod_likelihood fun j : {j // j ≠ i} => hp j)
    (fun y x => Finset.prod_nonneg fun j _ => hp0 j _ x)
    (integrable_prod_likelihood (fun j : {j // j ≠ i} => hp j) (fun j => hp0 j) fun j => hp1 j)
    (measurable_prod_likelihood fun j : {j // j ≠ i} =>
      measurable_partialGarblingDensity (hp j) (hg j))
    (fun z x => Finset.prod_nonneg fun j _ => hq0 j _ x) (.of_forall h)

/-- The comparison for one observation: the noise instead of the garbled observation `i`. -/
private theorem evidenceEntropy_partialGarbling_sub_update_le [IsProbabilityMeasure μ]
    [DecidableEq J] (hp : ∀ j, Measurable (Function.uncurry (p j)))
    (hmm : ∀ j, Measurable (m j)) (hMm : ∀ j, Measurable (M j)) (hm : ∀ j y, 0 < m j y)
    (hpm : ∀ j y x, p j y x ∈ Icc (m j y) (M j y)) (hp1 : ∀ j x, ∫ y, p j y x ∂ν j = 1)
    (hi : ∀ j, Integrable (fun y => M j y * (1 + |log (m j y)| + |log (M j y)|)) (ν j))
    (hε : ε ∈ Ioo 0 1) (ha : 0 < a) (h1 : 1 ∈ Icc a b)
    (hg : ∀ j, Measurable (Function.uncurry (g j))) (hab : ∀ j w y, g j w y ∈ Icc a b)
    (hg1 : ∀ j y, ∫ w, g j w y ∂ρ j = 1) (i : J) :
    evidenceEntropy (Measure.pi fun j => (ν j).map Sum.inl + (ρ j).map Sum.inr) μ
        (fun z x => ∏ j, partialGarblingDensity (ν j) ε (g j) (fun y => p j y x) (z j)) -
      evidenceEntropy (Measure.pi fun j => (ν j).map Sum.inl + (ρ j).map Sum.inr) μ
        (fun z x => ∏ j, partialGarblingDensity (ν j) ε
          (Function.update g i (fun _ _ => 1) j) (fun y => p j y x) (z j)) ≤
      ε * observationInformation (Measure.pi fun j : {j // j ≠ i} => ν j) μ (ρ i)
        (fun y x => ∏ j : {j // j ≠ i}, p j (y j) x) (fun w x => ∫ y, g i w y * p i y x ∂ν i) := by
  have hp0 (j : J) (y : Y j) (x : X) : 0 ≤ p j y x := (hm j y).le.trans (hpm j y x).1
  have hmem (w : W i) (x : X) := integral_mul_mem_Icc (fun y => hp0 i y x) (hp1 i x)
    ((hg i).comp (measurable_prodMk_left (x := w))) (hab i w)
  have hpgd (j : J) (z : Y j ⊕ W j) (x : X) :
      partialGarblingDensity (ν j) ε (g j) (fun y => p j y x) z ∈
        Icc 0 (Sum.elim (fun y => (1 - ε) * M j y) (fun _ => ε * b) z) := by
    have h := partialGarblingDensity_mem_Icc hε (hm j) (hpm j) (hp1 j) (hg j) (hab j) z x
    refine ⟨le_trans ?_ h.1, h.2⟩
    rcases z with y | w
    exacts [mul_nonneg (sub_nonneg.2 hε.2.le) (hm j y).le, mul_nonneg hε.1.le ha.le]
  have hg' : ∀ j, Measurable (Function.uncurry (Function.update g i (fun _ _ => 1) j)) :=
    (Function.forall_update_iff g fun j h => Measurable (Function.uncurry h)).2
      ⟨measurable_const, fun j _ => hg j⟩
  have hab' : ∀ j w y, Function.update g i (fun _ _ => 1) j w y ∈ Icc a b :=
    (Function.forall_update_iff g fun j h => ∀ w y, h w y ∈ Icc a b).2
      ⟨fun _ _ => h1, fun j _ => hab j⟩
  have hi1 := integrable_evidence_prod (L := fun j z x =>
    partialGarblingDensity (ν j) ε (g j) (fun y => p j y x) z) i
    (integrable_mul_log_partialGarbling (μ := μ) (ρ := ρ) hp hmm hMm hm hpm hp1 hi hε ha hg hab)
  have hi2 := integrable_evidence_prod (L := fun j z x => partialGarblingDensity (ν j) ε
    (Function.update g i (fun _ _ => 1) j) (fun y => p j y x) z) i
    (integrable_mul_log_partialGarbling (μ := μ) (ρ := ρ) hp hmm hMm hm hpm hp1 hi hε ha hg' hab')
  have hne (j : {j // j ≠ i}) : Function.update g i (fun _ _ => 1) j = g j :=
    Function.update_of_ne j.property _ _
  rw [evidenceEntropy_prod_eq (L := fun j z x =>
      partialGarblingDensity (ν j) ε (g j) (fun y => p j y x) z) i,
    evidenceEntropy_prod_eq (L := fun j z x => partialGarblingDensity (ν j) ε
      (Function.update g i (fun _ _ => 1) j) (fun y => p j y x) z) i]
  simp only [hne, Function.update_self, partialGarblingDensity_def (ν i), one_mul, hp1,
    mul_one] at hi1 hi2 ⊢
  refine (evidenceEntropy_sumElim_sub_eq (b := b) (measurable_integral_mul (hp i) (hg i))
    (fun w x => ha.le.trans (hmem w x).2.1) (fun w x => (hmem w x).2.2) ?_ ?_ ?_ hi1 hi2).trans_le
    (mul_le_mul_of_nonneg_left (observationInformation_partialGarbling_le hp hp0 hp1 hε ha hg hab
      hg1 i) hε.1.le)
  · exact fun x => integral_integral_mul_eq_one (hp1 i x) (hg i) (hab i) (hg1 i)
  · exact fun z x => Finset.prod_nonneg fun j _ => (hpgd j _ x).1
  · have h0 (z : ∀ j : {j // j ≠ i}, Y j ⊕ W j) (x : X) (j : {j // j ≠ i}) := hpgd j (z j) x
    refine .of_forall fun z => .of_bound ((measurable_prod_likelihood fun j : {j // j ≠ i} =>
      measurable_partialGarblingDensity (hp j) (hg j)).comp
        measurable_prodMk_left).aestronglyMeasurable
      (∏ j : {j // j ≠ i}, Sum.elim (fun y => (1 - ε) * M j y) (fun _ => ε * b) (z j))
      (.of_forall fun x => ?_)
    exact (norm_of_nonneg (Finset.prod_nonneg fun j _ => (h0 z x j).1)).trans_le
      (Finset.prod_le_prod₀ (fun j _ => (h0 z x j).1) fun j _ => (h0 z x j).2)

/-- **The free entropy of observations of which a few are garbled.** Given the parameter `x` with
the law `μ`, the observations `y j` are independent with the densities `p j · x`. With probability
`ε` the observation `y j` is replaced by a random variable with the density `g j · (y j)`, which is
between two positive constants `a` and `b`. In the reference model it is replaced by noise, which
has the density `1`. The difference of the free entropies is at most `ε` times the sum over `i` of
the information of the garbled observation `i` given all other observations `y j`, `j ≠ i`. -/
theorem evidenceEntropy_partialGarbling_sub_le [IsProbabilityMeasure μ] [DecidableEq J]
    (hp : ∀ j, Measurable (Function.uncurry (p j)))
    (hmm : ∀ j, Measurable (m j)) (hMm : ∀ j, Measurable (M j)) (hm : ∀ j y, 0 < m j y)
    (hpm : ∀ j y x, p j y x ∈ Icc (m j y) (M j y)) (hp1 : ∀ j x, ∫ y, p j y x ∂ν j = 1)
    (hi : ∀ j, Integrable (fun y => M j y * (1 + |log (m j y)| + |log (M j y)|)) (ν j))
    (hε : ε ∈ Ioo 0 1) (ha : 0 < a)
    (hg : ∀ j, Measurable (Function.uncurry (g j))) (hab : ∀ j w y, g j w y ∈ Icc a b)
    (hg1 : ∀ j y, ∫ w, g j w y ∂ρ j = 1) :
    evidenceEntropy (Measure.pi fun j => (ν j).map Sum.inl + (ρ j).map Sum.inr) μ
        (fun z x => ∏ j, partialGarblingDensity (ν j) ε (g j) (fun y => p j y x) (z j)) -
      evidenceEntropy (Measure.pi fun j => (ν j).map Sum.inl + (ρ j).map Sum.inr) μ
        (fun z x => ∏ j, partialGarblingDensity (ν j) ε (fun _ _ => 1) (fun y => p j y x) (z j)) ≤
      ε * ∑ i, observationInformation (Measure.pi fun j : {j // j ≠ i} => ν j) μ (ρ i)
        (fun y x => ∏ j : {j // j ≠ i}, p j (y j) x) (fun w x => ∫ y, g i w y * p i y x ∂ν i) := by
  obtain ⟨G, hG⟩ : ∃ G : Finset J → ∀ j, W j → Y j → ℝ,
      ∀ S j, G S j = if j ∈ S then g j else fun _ _ => 1 := ⟨_, fun _ _ => rfl⟩
  have key (S : Finset J) :
      evidenceEntropy (Measure.pi fun j => (ν j).map Sum.inl + (ρ j).map Sum.inr) μ
          (fun z x => ∏ j, partialGarblingDensity (ν j) ε (G S j) (fun y => p j y x) (z j)) -
        evidenceEntropy (Measure.pi fun j => (ν j).map Sum.inl + (ρ j).map Sum.inr) μ
          (fun z x => ∏ j, partialGarblingDensity (ν j) ε (G ∅ j) (fun y => p j y x) (z j)) ≤
        ε * ∑ i ∈ S, observationInformation (Measure.pi fun j : {j // j ≠ i} => ν j) μ (ρ i)
          (fun y x => ∏ j : {j // j ≠ i}, p j (y j) x)
          (fun w x => ∫ y, g i w y * p i y x ∂ν i) := by
    induction S using Finset.induction_on with
    | empty => simp
    | insert i S hiS ih =>
      have hup : Function.update (G (insert i S)) i (fun _ _ => 1) = G S := by
        ext1 j
        by_cases hj : j = i
        · subst hj
          rw [Function.update_self, hG, ite_eq_right hiS]
        · rw [Function.update_of_ne hj, hG, hG]
          simp [hj]
      have hstep := evidenceEntropy_partialGarbling_sub_update_le (μ := μ) (ρ := ρ)
        (g := G (insert i S)) (a := min a 1) (b := max b 1) hp hmm hMm hm hpm hp1 hi hε
        (lt_min ha one_pos) ⟨min_le_right a 1, le_max_right b 1⟩ (fun j => ?_) (fun j w y => ?_)
        (fun j y => ?_) i
      · rw [hup, show G (insert i S) i = g i by simp [hG]] at hstep
        rw [Finset.sum_insert hiS, mul_add]
        linarith
      all_goals
        rw [hG]
        split_ifs
      exacts [hg j, measurable_const,
        ⟨(min_le_left a 1).trans (hab j w y).1, (hab j w y).2.trans (le_max_left b 1)⟩,
        ⟨min_le_right a 1, le_max_right b 1⟩, hg1 j y, by simp]
  simpa only [hG, Finset.mem_univ, ite_true, Finset.notMem_empty, ite_false] using key Finset.univ

/-- The free entropy of partly garbled observations is integrable over a random design. -/
private theorem integrable_evidenceEntropy_partialGarbling [IsProbabilityMeasure μ] {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P] {p : Ω → ∀ j, Y j → X → ℝ}
    (hp : ∀ j, Measurable (Function.uncurry fun (y : Y j) (z : Ω × X) => p z.1 j y z.2))
    (hmm : ∀ j, Measurable (m j)) (hMm : ∀ j, Measurable (M j)) (hm : ∀ j y, 0 < m j y)
    (hpm : ∀ ω j y x, p ω j y x ∈ Icc (m j y) (M j y))
    (hp1 : ∀ ω j x, ∫ y, p ω j y x ∂ν j = 1)
    (hi : ∀ j, Integrable (fun y => M j y * (1 + |log (m j y)| + |log (M j y)|)) (ν j))
    (hε : ε ∈ Ioo 0 1) (ha : 0 < a) (hg : ∀ j, Measurable (Function.uncurry (g j)))
    (hab : ∀ j w y, g j w y ∈ Icc a b) :
    Integrable (fun ω => evidenceEntropy (Measure.pi fun j => (ν j).map Sum.inl +
      (ρ j).map Sum.inr) μ fun z x => ∏ j, partialGarblingDensity (ν j) ε (g j)
        (fun y => p ω j y x) (z j)) P := by
  obtain ⟨x₀⟩ := nonempty_of_isProbabilityMeasure μ
  rcases isEmpty_or_nonempty Ω with hΩ | ⟨⟨ω₀⟩⟩
  · exact .of_subsingleton
  have hpω (ω : Ω) (j : J) : Measurable (Function.uncurry (p ω j)) :=
    (hp j).comp (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))
  have hjoint := measurable_prod_likelihood (X := Ω × X) fun j =>
    measurable_partialGarblingDensity (ν := ν j) (ε := ε) (hp j) (hg j)
  refine integrable_evidenceEntropy (P := P) (μ := μ)
    (A := fun ω z x => ∏ j, partialGarblingDensity (ν j) ε (g j) (fun y => p ω j y x) (z j))
    (hjoint.comp (measurable_fst.snd.prodMk (measurable_fst.fst.prodMk measurable_snd)))
    (Integrable.fintype_prod_dep fun j => integrable_bound_partialGarbling (ρ := ρ j) (a := a)
      (b := b) hε
      (hmm j) (hMm j) (hm j)
      (fun y => (hm j y).trans_le ((hpm ω₀ j y x₀).1.trans (hpm ω₀ j y x₀).2)) (hi j))
    fun ω => abs_mul_log_integral_prod_le (μ := μ)
      (L := fun j z x => partialGarblingDensity (ν j) ε (g j) (fun y => p ω j y x) z)
      (fun j => measurable_partialGarblingDensity (hpω ω j) (hg j)) ?_
      fun j => partialGarblingDensity_mem_Icc hε (hm j) (hpm ω j) (hp1 ω j) (hg j) (hab j)
  rintro j (y | w)
  exacts [mul_pos (sub_pos.2 hε.2) (hm j y), mul_pos hε.1 ha]

/-- **The comparison for a random design.** The densities `p ω j · x` of the observations depend on
a design `ω` that is known, with the law `P`. The bound for a fixed design is averaged over `ω`. -/
theorem integral_evidenceEntropy_partialGarbling_sub_le [IsProbabilityMeasure μ] [DecidableEq J]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {p : Ω → ∀ j, Y j → X → ℝ}
    (hp : ∀ j, Measurable (Function.uncurry fun (y : Y j) (z : Ω × X) => p z.1 j y z.2))
    (hmm : ∀ j, Measurable (m j)) (hMm : ∀ j, Measurable (M j)) (hm : ∀ j y, 0 < m j y)
    (hpm : ∀ ω j y x, p ω j y x ∈ Icc (m j y) (M j y))
    (hp1 : ∀ ω j x, ∫ y, p ω j y x ∂ν j = 1)
    (hi : ∀ j, Integrable (fun y => M j y * (1 + |log (m j y)| + |log (M j y)|)) (ν j))
    (hε : ε ∈ Ioo 0 1) (ha : 0 < a) (hg : ∀ j, Measurable (Function.uncurry (g j)))
    (hab : ∀ j w y, g j w y ∈ Icc a b) (hg1 : ∀ j y, ∫ w, g j w y ∂ρ j = 1) :
    ∫ ω, evidenceEntropy (Measure.pi fun j => (ν j).map Sum.inl + (ρ j).map Sum.inr) μ
        (fun z x => ∏ j, partialGarblingDensity (ν j) ε (g j) (fun y => p ω j y x) (z j)) ∂P -
      ∫ ω, evidenceEntropy (Measure.pi fun j => (ν j).map Sum.inl + (ρ j).map Sum.inr) μ
        (fun z x => ∏ j, partialGarblingDensity (ν j) ε (fun _ _ => 1) (fun y => p ω j y x) (z j))
          ∂P ≤
      ε * ∑ i, ∫ ω, observationInformation (Measure.pi fun j : {j // j ≠ i} => ν j) μ (ρ i)
        (fun y x => ∏ j : {j // j ≠ i}, p ω j (y j) x)
        (fun w x => ∫ y, g i w y * p ω i y x ∂ν i) ∂P := by
  have hpω (ω : Ω) (j : J) : Measurable (Function.uncurry (p ω j)) :=
    (hp j).comp (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))
  have hp0 (ω : Ω) (j : J) (y : Y j) (x : X) : 0 ≤ p ω j y x := (hm j y).le.trans (hpm ω j y x).1
  have hI (i : J) : Integrable (fun ω => observationInformation
      (Measure.pi fun j : {j // j ≠ i} => ν j) μ (ρ i)
      (fun y x => ∏ j : {j // j ≠ i}, p ω j (y j) x)
      (fun w x => ∫ y, g i w y * p ω i y x ∂ν i)) P := by
    have h1 := measurable_prod_likelihood (X := Ω × X) fun j : {j // j ≠ i} => hp j
    have h2 := measurable_integral_mul (X := Ω × X) (ν := ν i) (hp i) (hg i)
    refine integrable_observationInformation (b := max |a| |b|)
      (A := fun ω (y : ∀ j : {j // j ≠ i}, Y j) x => ∏ j : {j // j ≠ i}, p ω j (y j) x)
      (q := fun ω w x => ∫ y, g i w y * p ω i y x ∂ν i)
      (h1.comp (measurable_fst.snd.prodMk (measurable_fst.fst.prodMk measurable_snd)))
      (fun ω y x => Finset.prod_nonneg fun j _ => hp0 ω j _ x) (fun ω x => ?_)
      (h2.comp (measurable_fst.snd.prodMk (measurable_fst.fst.prodMk measurable_snd)))
      fun ω w x => ?_
    · rw [integral_fintype_prod_eq_prod fun (j : {j // j ≠ i}) y => p ω j y x]
      simp [hp1]
    · have h := (integral_mul_mem_Icc (fun y => hp0 ω i y x) (hp1 ω i x)
        ((hg i).comp (measurable_prodMk_left (x := w))) (hab i w)).2
      exact abs_le_max_abs_abs h.1 h.2
  have hF1 := integrable_evidenceEntropy_partialGarbling (μ := μ) (ρ := ρ) (P := P) hp hmm hMm hm
    hpm hp1 hi hε ha hg hab
  have hF2 := integrable_evidenceEntropy_partialGarbling (μ := μ) (ρ := ρ) (P := P)
    (g := fun _ _ _ => 1) hp hmm hMm hm hpm hp1 hi hε one_pos (fun _ => measurable_const)
    fun _ _ _ => left_mem_Icc.2 (le_refl 1)
  rw [← integral_sub hF1 hF2, ← integral_finsetSum _ fun i _ => hI i, ← integral_const_mul]
  exact integral_mono (hF1.sub hF2) ((integrable_finsetSum _ fun i _ => hI i).const_mul ε)
    fun ω => evidenceEntropy_partialGarbling_sub_le (hpω ω) hmm hMm hm (hpm ω) (hp1 ω) hi hε ha hg
      hab hg1

end Comparison

end ProbabilityTheory
