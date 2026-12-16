/-
Copyright (c) 2026 LML contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.PointProcess.Poisson.RankedPoints
public import LeanMachineLearning.ForMathlib.Probability.PointProcess.PoissonDirichlet.RankedAtoms

/-!
# The ranked points of the Poisson process behind the Poisson-Dirichlet distribution

Let `0 < ζ < 1`. The points of the Poisson process on `(0, ∞)` with intensity `ζ x ^ (-1 - ζ) dx`
can be put in decreasing order `u₀ > u₁ > …`. The law of this sequence is `rankedZetaPoissonLaw ζ`,
and the law of the normalized sequence `vₙ = uₙ / ∑ₘ uₘ` is the Poisson-Dirichlet distribution
`poissonDirichletLaw ζ`, called `PD(ζ)`. A theorem about the points has the hypothesis
`HasLaw u (rankedZetaPoissonLaw ζ) P`, which does not mention a construction of the process.

## Main results

* `ProbabilityTheory.HasLaw.ae_rankedZetaPoissonLaw`: the points are almost surely strictly
  decreasing, positive and summable.
* `ProbabilityTheory.HasLaw.sum_dirac_rankedZetaPoissonLaw`: their counting measure is the Poisson
  process.

These two facts are the hypotheses of `ProbabilityTheory.exists_equiv_hasLaw_ranked_poissonProcess`:
if random points with marks, in any order, form a Poisson process with intensity
`ζ x ^ (-1 - ζ) dx ⊗ τ`, then in decreasing order they are the ranked points with independent marks
of law `τ`.
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace ProbabilityTheory

variable {Ω T α : Type*} [MeasurableSpace Ω] [MeasurableSpace T] {P : Measure Ω} {ζ : ℝ}

/-- The law of the points `u₀ > u₁ > …` of the Poisson process with intensity `ζ x ^ (-1 - ζ) dx`,
in decreasing order, as random elements of `[0, ∞]`. For `0 < ζ < 1` the points are almost surely
positive, finite, distinct and summable. -/
noncomputable def rankedZetaPoissonLaw (ζ : ℝ) : Measure (ℕ → ℝ≥0∞) :=
  (poissonProcessLaw (zetaPoissonMeasure ζ)).map fun M n => nthLargestAtom n M

/-- The sequence of the ranked atoms is a measurable function of the measure. -/
theorem measurable_nthLargestAtom_pi :
    Measurable fun (M : Measure ℝ) (n : ℕ) => nthLargestAtom n M :=
  measurable_pi_iff.2 measurable_nthLargestAtom

instance isProbabilityMeasure_rankedZetaPoissonLaw :
    IsProbabilityMeasure (rankedZetaPoissonLaw ζ) :=
  (Measure.isProbabilityMeasure_map_iff measurable_nthLargestAtom_pi.aemeasurable).2 inferInstance

/-- The set of the sequences that are strictly decreasing, positive, finite and summable, is
measurable. -/
private theorem measurableSet_strictAnti_summable :
    MeasurableSet {u : ℕ → ℝ≥0∞ | StrictAnti u ∧ (∀ n, 0 < u n) ∧ ∑' n, u n < ∞} := by
  change MeasurableSet ({u | StrictAnti u} ∩ ({u | ∀ n, 0 < u n} ∩ {u | ∑' n, u n < ∞}))
  refine .inter ?_ (.inter ?_ ?_)
  · have : {u : ℕ → ℝ≥0∞ | StrictAnti u} = ⋂ n, {u | u (n + 1) < u n} := by
      ext u; simpa using ⟨fun h n => h n.lt_succ_self, strictAnti_nat_of_succ_lt⟩
    rw [this]
    exact .iInter fun n => measurableSet_lt (by fun_prop) (by fun_prop)
  · simp only [ofPred_forall]
    exact .iInter fun n => measurableSet_lt (by fun_prop) (by fun_prop)
  · exact measurableSet_lt (by fun_prop) (by fun_prop)

/-- The process on the line and its ranked points: almost surely the points are strictly decreasing,
positive and summable, and their counting measure is the process. -/
private theorem ae_poissonProcessLaw_zeta (hζ0 : 0 < ζ) (hζ1 : ζ < 1) :
    ∃ (Ω' : Type) (_ : MeasurableSpace Ω') (Q : Measure Ω') (M : Ω' → Measure ℝ),
      HasLaw M (poissonProcessLaw (zetaPoissonMeasure ζ)) Q ∧
      ∀ᵐ ω ∂Q, (StrictAnti fun n => nthLargestAtom n (M ω)) ∧
        (∀ n, 0 < nthLargestAtom n (M ω)) ∧ ∑' n, nthLargestAtom n (M ω) < ∞ ∧
        (M ω).map ENNReal.ofReal = Measure.sum fun n => Measure.dirac (nthLargestAtom n (M ω)) := by
  obtain ⟨ν, r, _, hμ⟩ := exists_probabilityMeasure_sum_smul_eq (zetaPoissonMeasure ζ)
  obtain ⟨Q, hQ, hm, hB, hlaw⟩ := exists_poissonBlocks ν r
  refine ⟨_, _, Q, _, hasLaw_poissonCountingMeasure hB hlaw hμ, ?_⟩
  filter_upwards [ae_exists_equiv_nthLargestAtom hζ0 hζ1 hB hlaw hμ,
    ae_poissonDirichletWeight ν r hζ0 hζ1 hB hlaw hμ fun _ => rfl] with ω ⟨e, he, hpos, hinj⟩ h
  refine ⟨(antitone_nthLargestAtom _).strictAnti_of_injective fun m n hmn => ?_, h.1, h.2.1, ?_⟩
  · simp only [he] at hmn
    exact e.symm.injective
      (hinj ((ENNReal.ofReal_eq_ofReal_iff (hpos _).le (hpos _).le).1 hmn))
  · simp only [he]
    rw [poissonCountingMeasure_eq_sum_dirac, Measure.map_sum (by fun_prop)]
    simp only [Measure.map_dirac' ENNReal.measurable_ofReal]
    exact (Measure.sum_comp_equiv e.symm fun q : {q : ℕ × ℕ // q.2 < (ω q.1).1} =>
      Measure.dirac (ENNReal.ofReal ((ω q.1.1).2 q.1.2))).symm

/-- Almost surely the ranked points are strictly decreasing, positive and summable. -/
theorem HasLaw.ae_rankedZetaPoissonLaw (hζ0 : 0 < ζ) (hζ1 : ζ < 1) {u : Ω → ℕ → ℝ≥0∞}
    (hu : HasLaw u (rankedZetaPoissonLaw ζ) P) :
    ∀ᵐ ω ∂P, StrictAnti (u ω) ∧ (∀ n, 0 < u ω n) ∧ ∑' n, u ω n < ∞ := by
  obtain ⟨Ω', _, Q, M, hM, h⟩ := ae_poissonProcessLaw_zeta hζ0 hζ1
  have h1 : HasLaw (fun ω n => nthLargestAtom n (M ω)) (rankedZetaPoissonLaw ζ) Q :=
    HasLaw.comp ⟨measurable_nthLargestAtom_pi.aemeasurable, rfl⟩ hM
  exact (h1.identDistrib hu).ae_snd measurableSet_strictAnti_summable
    (h.mono fun ω hω => ⟨hω.1, hω.2.1, hω.2.2.1⟩)

/-- **The ranked points form the Poisson process.** -/
theorem HasLaw.sum_dirac_rankedZetaPoissonLaw (hζ0 : 0 < ζ) (hζ1 : ζ < 1) {u : Ω → ℕ → ℝ≥0∞}
    (hu : HasLaw u (rankedZetaPoissonLaw ζ) P) :
    HasLaw (fun ω => Measure.sum fun n => Measure.dirac (u ω n))
      (poissonProcessLaw ((zetaPoissonMeasure ζ).map ENNReal.ofReal)) P := by
  obtain ⟨Ω', _, Q, M, hM, h⟩ := ae_poissonProcessLaw_zeta hζ0 hζ1
  have h1 : HasLaw (fun ω n => nthLargestAtom n (M ω)) (rankedZetaPoissonLaw ζ) Q :=
    HasLaw.comp ⟨measurable_nthLargestAtom_pi.aemeasurable, rfl⟩ hM
  have h2 : HasLaw (fun ω => (M ω).map ENNReal.ofReal)
      (poissonProcessLaw ((zetaPoissonMeasure ζ).map ENNReal.ofReal)) Q :=
    HasLaw.comp ⟨(Measure.measurable_map _ ENNReal.measurable_ofReal).aemeasurable,
      poissonProcessLaw_map ENNReal.measurable_ofReal⟩ hM
  have h3 := h2.congr (h.mono fun ω hω => hω.2.2.2.symm)
  have hs : Measurable fun x : ℕ → ℝ≥0∞ => Measure.sum fun n => Measure.dirac (x n) :=
    Measure.measurable_sum_dirac
  exact ((h1.identDistrib hu).comp hs).hasLaw h3

/-! ### The normalized points -/

/-- **The Poisson-Dirichlet distribution `PD(ζ)`**, as a law of sequences of real numbers: the law
of the weights `vₙ = uₙ / ∑ₘ uₘ`, where `u₀ > u₁ > …` are the points of the Poisson process with
intensity `ζ x ^ (-1 - ζ) dx`. -/
noncomputable def poissonDirichletLaw (ζ : ℝ) : Measure (ℕ → ℝ) :=
  (rankedZetaPoissonLaw ζ).map fun u n => (u n / ∑' m, u m).toReal

/-- The normalized points have the law `PD(ζ)`. -/
theorem HasLaw.normalize_rankedZetaPoissonLaw {u : Ω → ℕ → ℝ≥0∞}
    (hu : HasLaw u (rankedZetaPoissonLaw ζ) P) :
    HasLaw (fun ω n => (u ω n / ∑' m, u ω m).toReal) (poissonDirichletLaw ζ) P :=
  HasLaw.comp ⟨(by fun_prop : Measurable fun (u : ℕ → ℝ≥0∞) n =>
    (u n / ∑' m, u m).toReal).aemeasurable, rfl⟩ hu

instance isProbabilityMeasure_poissonDirichletLaw :
    IsProbabilityMeasure (poissonDirichletLaw ζ) :=
  (HasLaw.id (μ := rankedZetaPoissonLaw ζ)).normalize_rankedZetaPoissonLaw
    |>.isProbabilityMeasure_iff.1 inferInstance

/-- Almost surely the weights with the law `PD(ζ)` are strictly decreasing and positive, and their
sum is one. -/
theorem HasLaw.ae_poissonDirichletLaw (hζ0 : 0 < ζ) (hζ1 : ζ < 1) {v : Ω → ℕ → ℝ}
    (hv : HasLaw v (poissonDirichletLaw ζ) P) :
    ∀ᵐ ω ∂P, StrictAnti (v ω) ∧ (∀ n, 0 < v ω n) ∧ ∑' n, ENNReal.ofReal (v ω n) = 1 := by
  have hs : MeasurableSet {x : ℕ → ℝ | StrictAnti x ∧ (∀ n, 0 < x n) ∧
      ∑' n, ENNReal.ofReal (x n) = 1} := by
    simp only [StrictAnti, Set.ofPred_and, Set.ofPred_forall]
    exact .inter (.iInter fun a => .iInter fun b => .iInter fun _ =>
      measurableSet_lt (by fun_prop) (by fun_prop)) (.inter (.iInter fun n =>
        measurableSet_lt measurable_const (by fun_prop)) (measurableSet_eq_fun
          (Measurable.tsum fun n => by fun_prop) measurable_const))
  refine (ae_map_iff hv.aemeasurable hs).1 ?_
  rw [hv.map_eq, poissonDirichletLaw, ae_map_iff (Measurable.aemeasurable (by fun_prop)) hs]
  refine (HasLaw.id.ae_rankedZetaPoissonLaw hζ0 hζ1).mono fun u ⟨hanti, hpos, hsum⟩ => ?_
  have h0 : ∑' m, u m ≠ 0 := fun h => (hpos 0).ne' (tsum_eq_zero_iff.1 h 0)
  have hfin (n : ℕ) : u n / ∑' m, u m ≠ ∞ :=
    ENNReal.div_ne_top (ne_top_of_tsum_ne_top hsum.ne n) h0
  refine ⟨fun a b hab => (ENNReal.toReal_lt_toReal (hfin b) (hfin a)).2
    (ENNReal.div_lt_div_right h0 hsum.ne (hanti hab)), fun n => ENNReal.toReal_pos
      (ENNReal.div_pos (hpos n).ne' hsum.ne).ne' (hfin n), ?_⟩
  rw [tsum_congr fun n => ENNReal.ofReal_toReal (hfin n)]
  simp only [div_eq_mul_inv, ENNReal.tsum_mul_right]
  exact ENNReal.mul_inv_cancel h0 hsum.ne

/-- The weights `poissonDirichletWeight n M` of a Poisson process `M` with intensity
`ζ x ^ (-1 - ζ) dx` have the law `PD(ζ)`. -/
theorem hasLaw_poissonDirichletWeight {M : Ω → Measure ℝ}
    (hM : HasLaw M (poissonProcessLaw (zetaPoissonMeasure ζ)) P) :
    HasLaw (fun ω n => poissonDirichletWeight n (M ω)) (poissonDirichletLaw ζ) P :=
  (HasLaw.comp ⟨measurable_nthLargestAtom_pi.aemeasurable, rfl⟩ hM).normalize_rankedZetaPoissonLaw

/-! ### Recognition of the ranked points -/

end ProbabilityTheory
