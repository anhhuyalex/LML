/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.IntegrationByParts.GaussianVector
public import TauCeti.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import TauCeti.Analysis.SpecialFunctions.SmoothTransition
import TauCeti.Analysis.SpecialFunctions.SmoothTransition.Product
import TauCeti.Probability.Distributions.Gaussian.Gordon
import TauCeti.Probability.Distributions.Gaussian.Interpolation

/-!
# Gordon's inequality with a separate threshold for each entry, and for compact index sets

`TauCeti.Probability.gordon` compares `P (∀ u, ∃ t, τ ≤ X (u, t))` for two centered Gaussian
families on a finite product `κ × ι`, with one threshold `τ`. This file extends it in three ways.

* `ProbabilityTheory.measureReal_multivariateGaussian_forall_exists_le_of_covariance` allows a
  threshold `b u t` that depends on the entry. The case of a constant `b` is `gordon`. The proof
  translates the smooth cutoff by `b` and uses the comparison principle
  `TauCeti.Probability.integral_le_integral_multivariateGaussian_of_sum_nonneg`.
* `ProbabilityTheory.IsGaussianProcess.measureReal_exists_forall_mem_lt_le` allows a separable row
  index set and finitely many columns.
* `ProbabilityTheory.IsGaussianProcess.measureReal_exists_forall_le_le` is the version for
  processes indexed by `I × J`, with `I` compact and separable and `J` separable:
  `P (∃ i, ∀ j, X (i, j) ≤ b i j) ≤ P' (∃ i, ∀ j, Y (i, j) ≤ b i j)`.
  The events need not be measurable.

## References

* Y. Gordon, *Some inequalities for Gaussian processes and applications*, Israel J. Math. 50
  (1985), 265-289.
* C. Thrampoulidis, S. Oymak, B. Hassibi, *Regularized linear regression: a precise analysis of
  the estimation error*, COLT 2015 (the form with entry-dependent thresholds).
-/

@[expose] public section

open MeasureTheory Filter Topology TopologicalSpace TauCeti TauCeti.Probability

namespace ProbabilityTheory

/-- **Gordon's inequality with a threshold for each entry.** Let `S` and `T` be positive
semidefinite matrices with equal diagonals. If the entries of `T` are at most those of `S` within
every row and at least those of `S` across different rows, then the probability that every row `u`
has an entry `x (u, t) ≥ b u t` is at most as large under `S` as under `T`. -/
theorem measureReal_multivariateGaussian_forall_exists_le_of_covariance {κ ι : Type*} [Fintype κ]
    [Fintype ι] [DecidableEq κ] [DecidableEq ι] {S T : Matrix (κ × ι) (κ × ι) ℝ}
    (hS : S.PosSemidef) (hT : T.PosSemidef) (hdiag : ∀ p, S p p = T p p)
    (hrow : ∀ u t s, T (u, t) (u, s) ≤ S (u, t) (u, s))
    (hcross : ∀ u v, u ≠ v → ∀ t s, S (u, t) (v, s) ≤ T (u, t) (v, s)) (b : κ → ι → ℝ) :
    (multivariateGaussian 0 S).real {x | ∀ u, ∃ t, b u t ≤ x (u, t)} ≤
      (multivariateGaussian 0 T).real {x | ∀ u, ∃ t, b u t ≤ x (u, t)} := by
  let a : EuclideanSpace ℝ (κ × ι) := WithLp.toLp 2 fun p => b p.1 p.2
  have hset : {x : EuclideanSpace ℝ (κ × ι) | ∀ u, ∃ t, b u t ≤ x (u, t)} =
      {x | ∀ u, ∃ t, 0 ≤ (x - a) (u, t)} := by
    ext x; simp [a]
  have hf (u : κ) (t : ι) : Measurable fun x : EuclideanSpace ℝ (κ × ι) => (x - a) (u, t) := by
    fun_prop
  rw [hset]
  refine le_of_tendsto_of_tendsto'
    (Measure.tendsto_integral_prod_one_sub_prod_smoothTransition _ hf 0)
    (Measure.tendsto_integral_prod_one_sub_prod_smoothTransition _ hf 0) fun n => ?_
  let F : EuclideanSpace ℝ (κ × ι) → ℝ := fun x =>
    ∏ u, (1 - ∏ t, Real.smoothTransition (((n : ℝ) + 1) * (0 - x (u, t))))
  have hF : ContDiff ℝ 2 F := contDiff_prod fun u _ => contDiff_const.sub
    (contDiff_prod fun t _ => Real.smoothTransition.contDiff.comp (by fun_prop))
  obtain ⟨C, hC⟩ := exists_forall_norm_iteratedFDeriv_prod_one_sub_prod_smoothTransition_le
    (fun u t => (EuclideanSpace.proj (u, t) : StrongDual ℝ (EuclideanSpace ℝ (κ × ι))))
    ((n : ℝ) + 1) 0 2
  have hD (x) : iteratedFDeriv ℝ 2 (fun x => F (x - a)) x = iteratedFDeriv ℝ 2 F (x - a) := by
    rw [iteratedFDeriv_comp_sub]
  refine integral_le_integral_multivariateGaussian_of_sum_nonneg (f := fun x => F (x - a)) hT hS
    (hF.comp (contDiff_id.sub contDiff_const)) ⟨C, fun x => ?_⟩ fun x => ?_
  · rw [hD]
    simpa [F] using hC 2 le_rfl (x - a)
  · rw [hD]
    exact sum_sum_mul_iteratedFDeriv_two_prod_one_sub_prod_smoothTransition_nonneg hdiag
      (fun u t s => by linarith [hrow u t s, hdiag (u, t), hdiag (u, s)])
      (fun u v h t s => by linarith [hcross u v h t s, hdiag (u, t), hdiag (v, s)]) _ 0 (x - a)

/-- The event `∃ u, ∀ t, X (u, t) < b u t` of a finite centered Gaussian family, written with the
multivariate Gaussian law that has the same covariance matrix. -/
theorem IsGaussianProcess.measureReal_exists_forall_lt_eq {κ ι Ω : Type*} [Fintype κ]
    [Fintype ι] [DecidableEq κ] [DecidableEq ι] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {X : κ × ι → Ω → ℝ} (hX : IsGaussianProcess X P) (hX0 : ∀ p, P[X p] = 0) (b : κ → ι → ℝ) :
    P.real {ω | ∃ u, ∀ t, X (u, t) ω < b u t} =
      1 - (multivariateGaussian 0 (Matrix.of fun i j => cov[X i, X j; P])).real
        {x | ∀ u, ∃ t, b u t ≤ x (u, t)} := by
  have := hX.isProbabilityMeasure
  have hL := HasGaussianLaw.toLp_pi 2 hX.hasGaussianLaw_pi
  have hm : MeasurableSet {x : EuclideanSpace ℝ (κ × ι) | ∀ u, ∃ t, b u t ≤ x (u, t)} := by
    measurability
  rw [← ProbabilityTheory.map_toLp_eq_multivariateGaussian hX.hasGaussianLaw_pi hX0,
    map_measureReal_apply_of_aemeasurable hL.aemeasurable hm,
    ← probReal_compl_eq_one_sub₀ (hL.aemeasurable.nullMeasurableSet_preimage hm)]
  congr 1
  ext ω
  simp

/-- **Gordon's inequality for a finite Gaussian family on two probability spaces**, for the event
that some row lies strictly below the thresholds. -/
theorem IsGaussianProcess.measureReal_exists_forall_lt_le {κ ι Ω Ω' : Type*} [Finite κ]
    [Finite ι] {mΩ : MeasurableSpace Ω} {mΩ' : MeasurableSpace Ω'} {P : Measure Ω}
    {P' : Measure Ω'} {X : κ × ι → Ω → ℝ} {Y : κ × ι → Ω' → ℝ} (hX : IsGaussianProcess X P)
    (hY : IsGaussianProcess Y P') (hX0 : ∀ p, P[X p] = 0) (hY0 : ∀ p, P'[Y p] = 0)
    (hdiag : ∀ p, cov[X p, X p; P] = cov[Y p, Y p; P'])
    (hrow : ∀ u t s, cov[X (u, t), X (u, s); P] ≤ cov[Y (u, t), Y (u, s); P'])
    (hcross : ∀ u v, u ≠ v → ∀ t s,
      cov[Y (u, t), Y (v, s); P'] ≤ cov[X (u, t), X (v, s); P]) (b : κ → ι → ℝ) :
    P.real {ω | ∃ u, ∀ t, X (u, t) ω < b u t} ≤ P'.real {ω | ∃ u, ∀ t, Y (u, t) ω < b u t} := by
  classical
  have := Fintype.ofFinite κ
  have := Fintype.ofFinite ι
  have := hX.isProbabilityMeasure
  have := hY.isProbabilityMeasure
  rw [hX.measureReal_exists_forall_lt_eq hX0, hY.measureReal_exists_forall_lt_eq hY0]
  have := measureReal_multivariateGaussian_forall_exists_le_of_covariance
    (posSemidef_covariance fun p => (hY.hasGaussianLaw_pi.eval p).memLp_two)
    (posSemidef_covariance fun p => (hX.hasGaussianLaw_pi.eval p).memLp_two)
    (fun p => (hdiag p).symm) hrow hcross b
  linarith

/-- Finitely many strict inequalities between continuous functions of `i` have a common solution if
and only if they have one in a given dense set. -/
theorem _root_.exists_forall_mem_lt_iff_of_dense {I J : Type*} [TopologicalSpace I] {D : Set I}
    (hD : Dense D) (F : Finset J) {f g : I → J → ℝ} (hf : ∀ j, Continuous fun i => f i j)
    (hg : ∀ j, Continuous fun i => g i j) :
    (∃ i, ∀ j ∈ F, f i j < g i j) ↔ ∃ i ∈ D, ∀ j ∈ F, f i j < g i j := by
  refine ⟨fun ⟨i, hi⟩ => ?_, fun ⟨i, _, hi⟩ => ⟨i, hi⟩⟩
  have hU : IsOpen {i | ∀ j ∈ F, f i j < g i j} := by
    simp only [Set.ofPred_forall]
    exact F.finite_toSet.isOpen_biInter fun j _ => isOpen_lt (hf j) (hg j)
  obtain ⟨i, h1, h2⟩ := hD.exists_mem_open hU ⟨i, hi⟩
  exact ⟨i, h1, h2⟩

/-- **Compactness.** Let `I` be compact and `E` dense in `J`. If for every finite part `F` of `E`
and every `n` some `i` satisfies `f i j < g i j + 1 / (n + 1)` for all `j ∈ F`, then one `i`
satisfies `f i j ≤ g i j` for all `j`. -/
theorem _root_.exists_forall_le_of_forall_finset {I J : Type*} [TopologicalSpace I]
    [CompactSpace I] [TopologicalSpace J] {E : Set J} (hE : Dense E) {f g : I → J → ℝ}
    (hf : ∀ j, Continuous fun i => f i j) (hf' : ∀ i, Continuous (f i))
    (hg : ∀ j, Continuous fun i => g i j) (hg' : ∀ i, Continuous (g i))
    (h : ∀ (F : Finset E) (n : ℕ), ∃ i, ∀ j ∈ F, f i j < g i j + 1 / ((n : ℝ) + 1)) :
    ∃ i, ∀ j, f i j ≤ g i j := by
  classical
  let K : Finset E × ℕ → Set I := fun q => {i | ∀ j ∈ q.1, f i j ≤ g i j + 1 / ((q.2 : ℝ) + 1)}
  have hKc (q) : IsClosed (K q) := by
    simp only [K, Set.ofPred_forall]
    exact isClosed_biInter fun j _ => isClosed_le (hf j) ((hg j).add continuous_const)
  have hK : Directed (· ⊇ ·) K := by
    intro p q
    refine ⟨(p.1 ∪ q.1, max p.2 q.2), fun i hi j hj => ?_, fun i hi j hj => ?_⟩
    · refine (hi j (Finset.mem_union_left _ hj)).trans (add_le_add_right ?_ _)
      exact one_div_le_one_div_of_le (by positivity) (by simp)
    · refine (hi j (Finset.mem_union_right _ hj)).trans (add_le_add_right ?_ _)
      exact one_div_le_one_div_of_le (by positivity) (by simp)
  obtain ⟨i, hi⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed K hK
    (fun q => (h q.1 q.2).imp fun i hi j hj => (hi j hj).le) (fun q => (hKc q).isCompact) hKc
  refine ⟨i, fun j => ?_⟩
  refine hE.induction (P := fun j => f i j ≤ g i j) (fun j hj => ?_)
    (isClosed_le (hf' i) (hg' i)) j
  refine ge_of_tendsto' (tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat |>.trans
    (by simp)) fun n => Set.mem_iInter.1 hi ({⟨j, hj⟩}, n) ⟨j, hj⟩ (by simp)

/-- **Gordon's inequality for a separable row index and finitely many columns**, with strict
inequalities. Both processes have to be continuous in the row index `i` only. -/
theorem IsGaussianProcess.measureReal_exists_forall_mem_lt_le {I J Ω Ω' : Type*}
    [TopologicalSpace I] [SeparableSpace I] {mΩ : MeasurableSpace Ω} {mΩ' : MeasurableSpace Ω'}
    {P : Measure Ω} {P' : Measure Ω'} {X : I × J → Ω → ℝ} {Y : I × J → Ω' → ℝ}
    (hX : IsGaussianProcess X P) (hY : IsGaussianProcess Y P') (hX0 : ∀ p, P[X p] = 0)
    (hY0 : ∀ p, P'[Y p] = 0) (hdiag : ∀ p, cov[X p, X p; P] = cov[Y p, Y p; P'])
    (hrow : ∀ u t s, cov[X (u, t), X (u, s); P] ≤ cov[Y (u, t), Y (u, s); P'])
    (hcross : ∀ u v, u ≠ v → ∀ t s,
      cov[Y (u, t), Y (v, s); P'] ≤ cov[X (u, t), X (v, s); P])
    (hXc : ∀ ω j, Continuous fun i => X (i, j) ω) {b : I → J → ℝ}
    (hb : ∀ j, Continuous fun i => b i j) (F : Finset J) :
    P.real {ω | ∃ i, ∀ j ∈ F, X (i, j) ω < b i j} ≤
      P'.real {ω | ∃ i, ∀ j ∈ F, Y (i, j) ω < b i j} := by
  have := hX.isProbabilityMeasure
  have := hY.isProbabilityMeasure
  obtain ⟨D, hDc, hD⟩ := exists_countable_dense I
  have := hDc.to_subtype
  let A : Finset D → Set Ω := fun G => {ω | ∃ i : G, ∀ j : F, X ((i : D), (j : J)) ω < b (i : D) j}
  have hA : Directed (· ⊆ ·) A :=
    Monotone.directed_le fun G H h ω ⟨i, hi⟩ => ⟨⟨i, Finset.mem_of_subset h i.property⟩, hi⟩
  have hsub : {ω | ∃ i, ∀ j ∈ F, X (i, j) ω < b i j} ⊆ ⋃ G, A G := by
    intro ω hω
    obtain ⟨i, hiD, hi⟩ := (exists_forall_mem_lt_iff_of_dense hD F (hXc ω) hb).1 hω
    exact Set.mem_iUnion.2 ⟨{⟨i, hiD⟩}, ⟨⟨i, hiD⟩, by simp⟩, fun j => hi j j.property⟩
  refine (measureReal_mono hsub).trans (ENNReal.toReal_le_of_le_ofReal measureReal_nonneg ?_)
  rw [hA.measure_iUnion]
  refine iSup_le fun G => ?_
  rw [ofReal_measureReal, ← ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)]
  have hX' : IsGaussianProcess (fun p : G × F => X (((p.1 : D) : I), (p.2 : J))) P :=
    hX.comp_right fun p : G × F => (((p.1 : D) : I), (p.2 : J))
  have hY' : IsGaussianProcess (fun p : G × F => Y (((p.1 : D) : I), (p.2 : J))) P' :=
    hY.comp_right fun p : G × F => (((p.1 : D) : I), (p.2 : J))
  refine (hX'.measureReal_exists_forall_lt_le hY' (fun _ => hX0 _) (fun _ => hY0 _)
    (fun _ => hdiag _) (fun _ _ _ => hrow _ _ _) (fun u v h _ _ => hcross _ _
      (fun h' => h (Subtype.ext (Subtype.ext h'))) _ _) fun i j => b (i : D) j).trans
    (measureReal_mono fun ω ⟨i, hi⟩ => ⟨((i : D) : I), fun j hj => hi ⟨j, hj⟩⟩)

/-- **Gordon's inequality for a compact index set.** Let `X` and `Y` be centered Gaussian processes
on `I × J` with equal variances, where `I` is compact. Suppose that within a row the covariances of
`X` are at most those of `Y`, and across rows they are at least those of `Y`. Then the probability
that some `i` satisfies `X (i, j) ≤ b i j` for all `j` is at most the same probability for `Y`.
The process `X` has to be continuous in `i` only. -/
theorem IsGaussianProcess.measureReal_exists_forall_le_le {I J Ω Ω' : Type*} [TopologicalSpace I]
    [CompactSpace I] [SeparableSpace I] [TopologicalSpace J] [SeparableSpace J]
    {mΩ : MeasurableSpace Ω} {mΩ' : MeasurableSpace Ω'} {P : Measure Ω}
    {P' : Measure Ω'} {X : I × J → Ω → ℝ} {Y : I × J → Ω' → ℝ} (hX : IsGaussianProcess X P)
    (hY : IsGaussianProcess Y P') (hX0 : ∀ p, P[X p] = 0) (hY0 : ∀ p, P'[Y p] = 0)
    (hdiag : ∀ p, cov[X p, X p; P] = cov[Y p, Y p; P'])
    (hrow : ∀ u t s, cov[X (u, t), X (u, s); P] ≤ cov[Y (u, t), Y (u, s); P'])
    (hcross : ∀ u v, u ≠ v → ∀ t s,
      cov[Y (u, t), Y (v, s); P'] ≤ cov[X (u, t), X (v, s); P])
    (hXc : ∀ ω j, Continuous fun i => X (i, j) ω) (hYc : ∀ ω j, Continuous fun i => Y (i, j) ω)
    (hYc' : ∀ ω i, Continuous fun j => Y (i, j) ω) {b : I → J → ℝ}
    (hb : ∀ j, Continuous fun i => b i j) (hb' : ∀ i, Continuous (b i)) :
    P.real {ω | ∃ i, ∀ j, X (i, j) ω ≤ b i j} ≤ P'.real {ω | ∃ i, ∀ j, Y (i, j) ω ≤ b i j} := by
  classical
  have := hX.isProbabilityMeasure
  have := hY.isProbabilityMeasure
  obtain ⟨D, hDc, hD⟩ := exists_countable_dense I
  obtain ⟨E, hEc, hE⟩ := exists_countable_dense J
  have := hDc.to_subtype
  have := hEc.to_subtype
  let B : Finset E × ℕ → Set Ω' := fun q =>
    {ω | ∃ i, ∀ j ∈ q.1.map (.subtype _), Y (i, j) ω < b i j + 1 / ((q.2 : ℝ) + 1)}
  have hbc (n : ℕ) (j) : Continuous fun i => b i j + 1 / ((n : ℝ) + 1) :=
    (hb j).add continuous_const
  -- Every member of the decreasing family dominates the first event.
  have hle (q) : P.real {ω | ∃ i, ∀ j, X (i, j) ω ≤ b i j} ≤ P'.real (B q) := by
    refine (measureReal_mono ?_).trans
      (hX.measureReal_exists_forall_mem_lt_le hY hX0 hY0 hdiag hrow hcross hXc (hbc q.2) _)
    exact fun ω ⟨i, hi⟩ => ⟨i, fun j _ => (hi j).trans_lt (lt_add_of_pos_right _ (by positivity))⟩
  have hBm (q) : NullMeasurableSet (B q) P' := by
    have : B q = ⋃ i : D, ⋂ j : q.1,
        {ω | Y ((i : I), (j : E)) ω < b i (j : E) + 1 / ((q.2 : ℝ) + 1)} := by
      ext ω
      simp only [B, Set.mem_ofPred_eq]
      rw [exists_forall_mem_lt_iff_of_dense hD _ (hYc ω) (hbc q.2)]
      simp
    rw [this]
    exact .iUnion fun i => .iInter fun j =>
      nullMeasurableSet_lt (hY.aemeasurable _) aemeasurable_const
  have hBd : Directed (· ⊇ ·) B := by
    intro p q
    refine ⟨(p.1 ∪ q.1, max p.2 q.2), ?_, ?_⟩ <;> rintro ω ⟨i, hi⟩ <;>
      refine ⟨i, fun j hj => (hi j ?_).trans_le (add_le_add_right
        (one_div_le_one_div_of_le (by positivity) (by simp)) _)⟩ <;>
      simp only [Finset.mem_map, Finset.mem_union] at hj ⊢ <;> grind
  have hsub : ⋂ q, B q ⊆ {ω | ∃ i, ∀ j, Y (i, j) ω ≤ b i j} := by
    intro ω hω
    refine exists_forall_le_of_forall_finset hE (hYc ω) (hYc' ω) hb hb' fun F n => ?_
    obtain ⟨i, hi⟩ := Set.mem_iInter.1 hω (F, n)
    exact ⟨i, fun j hj => hi j (by simpa using hj)⟩
  refine le_trans ?_ (measureReal_mono hsub)
  rw [measureReal_def P', hBd.measure_iInter hBm ⟨(∅, 0), measure_ne_top _ _⟩,
    ENNReal.toReal_iInf fun _ => measure_ne_top _ _]
  exact le_ciInf hle
end ProbabilityTheory
