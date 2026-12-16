/-
Copyright (c) 2026 LML contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.InfinitePiCurryRestrict
public import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.MapPairInfinitePi
public import LeanMachineLearning.ForMathlib.Probability.Independence.InfinitePi
public import LeanMachineLearning.ForMathlib.Probability.InfinitePiZip
public import LeanMachineLearning.ForMathlib.Probability.PointProcess.PoissonDirichlet.MarkedSum
public import LeanMachineLearning.ForMathlib.Probability.PointProcess.PoissonDirichlet.RankedAtoms
public import LeanMachineLearning.ForMathlib.Probability.PointProcess.PoissonDirichlet.ReplicaIntegrals

/-!
# Marks attached to the ranked atoms of a Poisson process

Let `u₀ > u₁ > …` be the points of the Poisson process with intensity `ζ x ^ (-1 - ζ) dx`,
`0 < ζ < 1`, in decreasing order, and let `Y₀, Y₁, …` be i.i.d. marks with law `τ` in any measurable
space, independent of the process. The main theorem says that the points `(uₙ, Yₙ)` form a Poisson
process with intensity `ζ x ^ (-1 - ζ) dx ⊗ τ`. So marks given by the rank are as good as marks
given to the points of the blocks from which the process is built.

The other results follow from this theorem and from the mapping theorem for Poisson processes.

The hypothesis `h` in the theorems says that the blocks and the marks together have the product law.

## Main statements

* `ProbabilityTheory.identDistrib_ranked_marks`: the law of the points `(uₙ, Yₙ)`.
* `ProbabilityTheory.identDistrib_ranked_marks_map`: if `X ^ ζ • τ` is mapped to `τ` by `Φ`, then
  the points `(uₙ X(Yₙ), Φ(Yₙ))` have the same law as the points `(uₙ, Yₙ)`.
* `ProbabilityTheory.identDistrib_ranked_replica_sum_map`: the same for any family of sums over
  tuples of points.
* `ProbabilityTheory.identDistrib_ranked_marked_sum`: `∑ uₙ X(Yₙ)` has the law of
  `(E X(Y) ^ ζ) ^ (1 / ζ) ∑ uₙ`.
* `ProbabilityTheory.lintegral_ranked_marked_sum_rpow_lt_top`: the moments of order `a < ζ` of
  `∑ uₙ Yₙ` are finite when `E Y ^ ζ` is finite.
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace MeasureTheory

/-- The counting measure `∑ₐ δ_{zₐ}` is a measurable function of the countable family of points. -/
theorem Measure.measurable_sum_dirac {α S : Type*} [Countable α] [MeasurableSpace S] :
    Measurable fun z : α → S => Measure.sum fun a => Measure.dirac (z a) := by
  refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
  simp only [Measure.sum_apply _ hs]
  exact Measurable.tsum fun a => (Measure.measurable_coe hs).comp
    (Measure.measurable_dirac.comp (measurable_pi_apply a))

end MeasureTheory

namespace ProbabilityTheory

variable {ι Ω T : Type*} [Countable ι] [MeasurableSpace Ω] [MeasurableSpace T] {P : Measure Ω}
  {ζ : ℝ} {ν : ι → Measure ℝ} [∀ k, IsProbabilityMeasure (ν k)] {r : ι → ℝ≥0}
  {τ : Measure T} [IsProbabilityMeasure τ] {B : ι → Ω → ℕ × (ℕ → ℝ)} {Y : ℕ → Ω → T}

/-- The independence and the laws that are contained in the hypothesis `h` of this file. -/
private theorem blocks_and_marks_of_hasLaw
    (h : HasLaw (fun ω => ((fun k => B k ω), fun n => Y n ω))
      ((Measure.infinitePi fun k => Po(r k).prod (Measure.infinitePi fun _ : ℕ => ν k)).prod
        (Measure.infinitePi fun _ : ℕ => τ)) P) :
    iIndepFun B P ∧
      (∀ k, HasLaw (B k) (Po(r k).prod (Measure.infinitePi fun _ : ℕ => ν k)) P) ∧
      ∀ n, HasLaw (Y n) τ P := by
  have := h.isProbabilityMeasure
  obtain ⟨hB, hlaw⟩ := iIndepFun_hasLaw_of_hasLaw_infinitePi (X := fun ω k => B k ω)
    (μ := fun k => Po(r k).prod (Measure.infinitePi fun _ : ℕ => ν k))
    (HasLaw.comp (Y := Prod.fst) ⟨measurable_fst.aemeasurable, by simp⟩ h)
  exact ⟨hB, hlaw, (iIndepFun_hasLaw_of_hasLaw_infinitePi (X := fun ω n => Y n ω) (μ := fun _ => τ)
    (HasLaw.comp (Y := Prod.snd) ⟨measurable_snd.aemeasurable, by simp⟩ h)).2⟩

omit [Countable ι] in
/-- For fixed blocks whose ranked atoms are the points in another order, marks by rank and marks by
point give the same law to the random measure of the points with marks. -/
private theorem map_sum_dirac_ranked_eq (b : ι → ℕ × (ℕ → ℝ))
    (e : {q : ι × ℕ // q.2 < (b q.1).1} ≃ ℕ)
    (he : ∀ n, nthLargestAtom n (poissonCountingMeasure (fun k => (b k).1) fun k l => (b k).2 l) =
      ENNReal.ofReal ((b (e.symm n).1.1).2 (e.symm n).1.2))
    (hpos : ∀ q : {q : ι × ℕ // q.2 < (b q.1).1}, 0 < (b q.1.1).2 q.1.2) :
    (Measure.infinitePi fun _ : ℕ => τ).map (fun y => Measure.sum fun n => Measure.dirac
        ((nthLargestAtom n (poissonCountingMeasure (fun k => (b k).1) fun k l =>
          (b k).2 l)).toReal, y n)) =
      (Measure.infinitePi fun _ : ι => Measure.infinitePi fun _ : ℕ => τ).map (fun y =>
        poissonCountingMeasure (fun k => (b k).1) fun k l => ((b k).2 l, y k l)) := by
  simp only [he, ENNReal.toReal_ofReal (hpos _).le]
  have hg : Measurable fun y : ℕ → T => Measure.sum fun n =>
      Measure.dirac ((b (e.symm n).1.1).2 (e.symm n).1.2, y n) :=
    Measure.measurable_sum_dirac.comp (by fun_prop)
  have hf : Measurable fun (y : ι → ℕ → T) (n : ℕ) => y (e.symm n).1.1 (e.symm n).1.2 := by
    fun_prop
  refine (congrArg (Measure.map _) (Measure.map_infinitePi_infinitePi_restrict_equiv τ
    {q : ι × ℕ | q.2 < (b q.1).1} e).symm).trans ?_
  rw [Measure.map_map hg hf]
  refine congrArg (fun f => Measure.map f _) (funext fun y => ?_)
  rw [poissonCountingMeasure_eq_sum_dirac, ← Measure.sum_comp_equiv e.symm]
  rfl

/-- The random measure of the points `(uₙ, Yₙ)` is a measurable function of blocks and marks. -/
private theorem measurable_sum_dirac_nthLargestAtom :
    Measurable fun p : (ι → ℕ × (ℕ → ℝ)) × (ℕ → T) =>
      Measure.sum fun n => Measure.dirac ((nthLargestAtom n
        (poissonCountingMeasure (fun k => (p.1 k).1) fun k l => (p.1 k).2 l)).toReal, p.2 n) :=
  Measure.measurable_sum_dirac.comp <| measurable_pi_iff.2 fun n =>
    ((measurable_nthLargestAtom n).comp
      (measurable_poissonCountingMeasure.comp measurable_fst)).ennreal_toReal.prodMk (by fun_prop)

/-- On the canonical product spaces, marks by rank and marks by point give the same law. -/
private theorem map_prod_sum_dirac_ranked_eq (hζ0 : 0 < ζ) (hζ1 : ζ < 1)
    (hμ : zetaPoissonMeasure ζ = Measure.sum fun k => (r k : ℝ≥0∞) • ν k) :
    ((Measure.infinitePi fun k => Po(r k).prod (Measure.infinitePi fun _ : ℕ => ν k)).prod
      (Measure.infinitePi fun _ : ℕ => τ)).map (fun p => Measure.sum fun n => Measure.dirac
        ((nthLargestAtom n (poissonCountingMeasure (fun k => (p.1 k).1) fun k l =>
          (p.1 k).2 l)).toReal, p.2 n)) =
      ((Measure.infinitePi fun k => Po(r k).prod (Measure.infinitePi fun _ : ℕ => ν k)).prod
        (Measure.infinitePi fun _ : ι => Measure.infinitePi fun _ : ℕ => τ)).map (fun p =>
          poissonCountingMeasure (fun k => (p.1 k).1) fun k l => ((p.1 k).2 l, p.2 k l)) := by
  obtain ⟨hB, hlaw⟩ := iIndepFun_hasLaw_of_hasLaw_infinitePi (X := fun b => b)
    (HasLaw.id (μ := Measure.infinitePi fun k =>
      Po(r k).prod (Measure.infinitePi fun _ : ℕ => ν k)))
  have hG : Measurable fun p : (ι → ℕ × (ℕ → ℝ)) × (ι → ℕ → T) =>
      poissonCountingMeasure (fun k => (p.1 k).1) fun k l => ((p.1 k).2 l, p.2 k l) :=
    measurable_poissonCountingMeasure_comp (B := fun k (p : (ι → ℕ × (ℕ → ℝ)) × (ι → ℕ → T)) =>
      ((p.1 k).1, fun l => ((p.1 k).2 l, p.2 k l))) fun k => by fun_prop
  refine Measure.map_prod_eq_of_ae_map_fiber_eq _ _ _ measurable_sum_dirac_nthLargestAtom hG ?_
  filter_upwards [ae_exists_equiv_nthLargestAtom hζ0 hζ1 hB hlaw hμ] with b ⟨e, he, hpos, _⟩
  exact map_sum_dirac_ranked_eq b e he hpos

/-- Blocks with marks by point are blocks of the product space. -/
private theorem hasLaw_blocks_attach_marks :
    HasLaw (fun (p : (ι → ℕ × (ℕ → ℝ)) × (ι → ℕ → T)) k =>
        ((p.1 k).1, fun l => ((p.1 k).2 l, p.2 k l)))
      (Measure.infinitePi fun k => Po(r k).prod (Measure.infinitePi fun _ : ℕ => (ν k).prod τ))
      ((Measure.infinitePi fun k => Po(r k).prod (Measure.infinitePi fun _ : ℕ => ν k)).prod
        (Measure.infinitePi fun _ : ι => Measure.infinitePi fun _ : ℕ => τ)) :=
  ⟨by fun_prop, Measure.prod_infinitePi_map_attach_marks (fun k => Po(r k))
    (fun k _ => ν k) fun _ _ => τ⟩

/-- Blocks with marks by point have the intensity `ζ x ^ (-1 - ζ) dx ⊗ τ`, so they give the law of
any process with this intensity. -/
private theorem identDistrib_marks_by_point
    (hμ : zetaPoissonMeasure ζ = Measure.sum fun k => (r k : ℝ≥0∞) • ν k)
    {ι' Ω' : Type*} [Countable ι'] [MeasurableSpace Ω'] {Q : Measure Ω'}
    {ν' : ι' → Measure (ℝ × T)} [∀ k, IsProbabilityMeasure (ν' k)] {r' : ι' → ℝ≥0}
    {B' : ι' → Ω' → ℕ × (ℕ → ℝ × T)} (hB' : iIndepFun B' Q)
    (hlaw' : ∀ k, HasLaw (B' k) (Po(r' k).prod (Measure.infinitePi fun _ : ℕ => ν' k)) Q)
    (hμ' : (zetaPoissonMeasure ζ).prod τ = Measure.sum fun k => (r' k : ℝ≥0∞) • ν' k) :
    IdentDistrib
      (fun p : (ι → ℕ × (ℕ → ℝ)) × (ι → ℕ → T) =>
        poissonCountingMeasure (fun k => (p.1 k).1) fun k l => ((p.1 k).2 l, p.2 k l))
      (fun ω => poissonCountingMeasure (fun k => (B' k ω).1) fun k l => (B' k ω).2 l)
      ((Measure.infinitePi fun k => Po(r k).prod (Measure.infinitePi fun _ : ℕ => ν k)).prod
        (Measure.infinitePi fun _ : ι => Measure.infinitePi fun _ : ℕ => τ)) Q := by
  obtain ⟨hD, hDlaw⟩ := iIndepFun_hasLaw_of_hasLaw_infinitePi
    (hasLaw_blocks_attach_marks (ν := ν) (r := r) (τ := τ))
  have hμ'' : (Measure.sum fun k => (r k : ℝ≥0∞) • (ν k).prod τ) =
      Measure.sum fun k => (r' k : ℝ≥0∞) • ν' k := by
    rw [← hμ', hμ]; simp only [Measure.prod_sum_left, Measure.prod_smul_left]
  exact identDistrib_poissonCountingMeasure_of_intensity_eq (fun k => (ν k).prod τ) r ν' r'
    hD hDlaw hB' hlaw' hμ''

/-- **Marks by rank.** The points `(uₙ, Yₙ)`, where `uₙ` are the ranked atoms of a `ζ`-Poisson
process and `Yₙ` are i.i.d. marks with law `τ`, form a Poisson process with intensity
`ζ x ^ (-1 - ζ) dx ⊗ τ`: they have the law of any process built from blocks with this intensity. -/
theorem identDistrib_ranked_marks (hζ0 : 0 < ζ) (hζ1 : ζ < 1)
    (hμ : zetaPoissonMeasure ζ = Measure.sum fun k => (r k : ℝ≥0∞) • ν k)
    (h : HasLaw (fun ω => ((fun k => B k ω), fun n => Y n ω))
      ((Measure.infinitePi fun k => Po(r k).prod (Measure.infinitePi fun _ : ℕ => ν k)).prod
        (Measure.infinitePi fun _ : ℕ => τ)) P)
    {ι' Ω' : Type*} [Countable ι'] [MeasurableSpace Ω'] {Q : Measure Ω'}
    {ν' : ι' → Measure (ℝ × T)} [∀ k, IsProbabilityMeasure (ν' k)] {r' : ι' → ℝ≥0}
    {B' : ι' → Ω' → ℕ × (ℕ → ℝ × T)} (hB' : iIndepFun B' Q)
    (hlaw' : ∀ k, HasLaw (B' k) (Po(r' k).prod (Measure.infinitePi fun _ : ℕ => ν' k)) Q)
    (hμ' : (zetaPoissonMeasure ζ).prod τ = Measure.sum fun k => (r' k : ℝ≥0∞) • ν' k) :
    IdentDistrib
      (fun ω => Measure.sum fun n => Measure.dirac ((nthLargestAtom n
        (poissonCountingMeasure (fun k => (B k ω).1) fun k l => (B k ω).2 l)).toReal, Y n ω))
      (fun ω => poissonCountingMeasure (fun k => (B' k ω).1) fun k l => (B' k ω).2 l) P Q := by
  have h2 := identDistrib_marks_by_point (r := r) (ν := ν) hμ hB' hlaw' hμ'
  have h1 := measurable_sum_dirac_nthLargestAtom.comp_aemeasurable h.aemeasurable
  refine ⟨h1, h2.aemeasurable_snd, ?_⟩
  -- marks by rank and marks by point have the same law
  rw [← h2.map_eq]
  refine Eq.trans ?_ (map_prod_sum_dirac_ranked_eq hζ0 hζ1 hμ)
  rw [← h.map_eq, AEMeasurable.map_map_of_aemeasurable
    measurable_sum_dirac_nthLargestAtom.aemeasurable h.aemeasurable]
  rfl

variable {X : T → ℝ} {Φ : T → T}

/-- **Invariance under a change of marks.** Let `X > 0` and let `Φ` map the measure with density
`X ^ ζ` with respect to `τ` to `τ`. Then the points `(uₙ X(Yₙ), Φ(Yₙ))` have the same law as the
points `(uₙ, Yₙ)`. -/
theorem identDistrib_ranked_marks_map (hζ0 : 0 < ζ) (hζ1 : ζ < 1)
    (hμ : zetaPoissonMeasure ζ = Measure.sum fun k => (r k : ℝ≥0∞) • ν k)
    (h : HasLaw (fun ω => ((fun k => B k ω), fun n => Y n ω))
      ((Measure.infinitePi fun k => Po(r k).prod (Measure.infinitePi fun _ : ℕ => ν k)).prod
        (Measure.infinitePi fun _ : ℕ => τ)) P)
    (hX : Measurable X) (hpos : ∀ᵐ t ∂τ, 0 < X t) (hΦ : Measurable Φ)
    (hτ : (τ.withDensity fun t => ENNReal.ofReal (X t) ^ ζ).map Φ = τ) :
    IdentDistrib
      (fun ω => Measure.sum fun n => Measure.dirac ((nthLargestAtom n (poissonCountingMeasure
        (fun k => (B k ω).1) fun k l => (B k ω).2 l)).toReal * X (Y n ω), Φ (Y n ω)))
      (fun ω => Measure.sum fun n => Measure.dirac ((nthLargestAtom n (poissonCountingMeasure
        (fun k => (B k ω).1) fun k l => (B k ω).2 l)).toReal, Y n ω)) P P := by
  have hμ' : (zetaPoissonMeasure ζ).prod τ = Measure.sum fun k => (r k : ℝ≥0∞) • (ν k).prod τ := by
    rw [hμ]; simp only [Measure.prod_sum_left, Measure.prod_smul_left]
  obtain ⟨hD, hDlaw⟩ := iIndepFun_hasLaw_of_hasLaw_infinitePi (X := fun b => b)
    (HasLaw.id (μ := Measure.infinitePi fun k => Po(r k).prod
      (Measure.infinitePi fun _ : ℕ => (ν k).prod τ)))
  have h1 := identDistrib_ranked_marks hζ0 hζ1 hμ h hD hDlaw hμ'
  have hmap : Measurable fun p : ℝ × T => (p.1 * X p.2, Φ p.2) := by fun_prop
  have h2 := identDistrib_poissonDirichlet_mark_map hζ0 τ hX hpos hΦ hD hDlaw hμ' hD hDlaw
    (by rw [hτ, hμ'])
  have h3 := ((h1.comp (Measure.measurable_map _ hmap)).trans h2).trans h1.symm
  simpa only [Function.comp_def, Measure.map_sum hmap.aemeasurable, Measure.map_dirac' hmap]
    using h3

/-- **Invariance of the replica sums under a change of marks.** Under the hypotheses of
`identDistrib_ranked_marks_map`, replacing every pair `(uₙ, Yₙ)` by `(uₙ X(Yₙ), Φ(Yₙ))` does not
change the joint law of any family of sums over finite tuples of ranked atoms. -/
theorem identDistrib_ranked_replica_sum_map (hζ0 : 0 < ζ) (hζ1 : ζ < 1)
    (hμ : zetaPoissonMeasure ζ = Measure.sum fun k => (r k : ℝ≥0∞) • ν k)
    (h : HasLaw (fun ω => ((fun k => B k ω), fun n => Y n ω))
      ((Measure.infinitePi fun k => Po(r k).prod (Measure.infinitePi fun _ : ℕ => ν k)).prod
        (Measure.infinitePi fun _ : ℕ => τ)) P)
    (hX : Measurable X) (hpos : ∀ᵐ t ∂τ, 0 < X t) (hΦ : Measurable Φ)
    (hτ : (τ.withDensity fun t => ENNReal.ofReal (X t) ^ ζ).map Φ = τ)
    {κ : Type*} {J : κ → Type*} [∀ i, Finite (J i)] (Θ : (i : κ) → (J i → ℝ≥0∞ × T) → ℝ≥0∞)
    (hΘ : ∀ i, Measurable (Θ i)) :
    IdentDistrib
      (fun ω i => ∑' m : J i → ℕ, Θ i fun l => (nthLargestAtom (m l) (poissonCountingMeasure
        (fun k => (B k ω).1) fun k l => (B k ω).2 l) * ENNReal.ofReal (X (Y (m l) ω)),
          Φ (Y (m l) ω)))
      (fun ω i => ∑' m : J i → ℕ, Θ i fun l => (nthLargestAtom (m l) (poissonCountingMeasure
        (fun k => (B k ω).1) fun k l => (B k ω).2 l), Y (m l) ω)) P P := by
  have := fun i => Fintype.ofFinite (J i)
  have hμ' : (zetaPoissonMeasure ζ).prod τ = Measure.sum fun k => (r k : ℝ≥0∞) • (ν k).prod τ := by
    rw [hμ]; simp only [Measure.prod_sum_left, Measure.prod_smul_left]
  obtain ⟨hD, hDlaw⟩ := iIndepFun_hasLaw_of_hasLaw_infinitePi (X := fun b => b)
    (HasLaw.id (μ := Measure.infinitePi fun k => Po(r k).prod
      (Measure.infinitePi fun _ : ℕ => (ν k).prod τ)))
  have hid := identDistrib_ranked_marks_map hζ0 hζ1 hμ h hX hpos hΦ hτ
  -- the counts away from zero are finite for both families of points
  have hS := measurableSet_forall_measure_lt_top fun k : ℕ =>
    (measurableSet_Ioi (a := 1 / ((k : ℝ) + 1))).prod (MeasurableSet.univ (α := T))
  have hfin := (identDistrib_ranked_marks hζ0 hζ1 hμ h hD hDlaw hμ').symm.ae_snd hS
    (ae_poissonCountingMeasure_Ioi_inv_succ_prod_univ_lt_top hζ0 τ hDlaw hμ')
  have hfin' := hid.symm.ae_snd hS hfin
  -- the atoms and the factors are positive
  obtain ⟨hB, hlaw, hYlaw⟩ := blocks_and_marks_of_hasLaw h
  have hatom := ae_injective_nthLargestAtom_pos_finite hζ0 hζ1 hB hlaw hμ
  have hXpos : ∀ᵐ ω ∂P, ∀ n, 0 < X (Y n ω) := ae_all_iff.2 fun n =>
    ae_of_ae_map (hYlaw n).aemeasurable ((hYlaw n).map_eq ▸ hpos)
  have hΘ' : ∀ i, Measurable fun q : J i → ℝ × T =>
      Θ i fun l => (ENNReal.ofReal (q l).1, (q l).2) := fun i => (hΘ i).comp (by fun_prop)
  have key := hid.lintegral_pi_restrict_pos hfin hΘ'
  refine (IdentDistrib.of_ae_eq key.aemeasurable_fst ?_).symm.trans
    (key.trans (IdentDistrib.of_ae_eq key.aemeasurable_snd ?_))
  · filter_upwards [hfin', hatom, hXpos] with ω h1 h2 h3
    funext i
    rw [lintegral_pi_restrict_pos_sum_dirac _ (fun n => mul_pos
      (ENNReal.toReal_pos (h2.2 n).1 (h2.2 n).2) (h3 n)) h1 (hΘ' i)]
    simp only [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (h2.2 _).2]
  · filter_upwards [hfin, hatom] with ω h1 h2
    funext i
    rw [lintegral_pi_restrict_pos_sum_dirac _ (fun n =>
      ENNReal.toReal_pos (h2.2 n).1 (h2.2 n).2) h1 (hΘ' i)]
    simp only [ENNReal.ofReal_toReal (h2.2 _).2]

/-- **Theorem 2.6 for ranked atoms.** Let `X > 0` with `E X(Y) ^ ζ < ∞`. Then `∑ uₙ X(Yₙ)` has the
law of `c ∑ uₙ` with `c = (E X(Y) ^ ζ) ^ (1 / ζ)`. -/
theorem identDistrib_ranked_marked_sum (hζ0 : 0 < ζ) (hζ1 : ζ < 1)
    (hμ : zetaPoissonMeasure ζ = Measure.sum fun k => (r k : ℝ≥0∞) • ν k)
    (h : HasLaw (fun ω => ((fun k => B k ω), fun n => Y n ω))
      ((Measure.infinitePi fun k => Po(r k).prod (Measure.infinitePi fun _ : ℕ => ν k)).prod
        (Measure.infinitePi fun _ : ℕ => τ)) P)
    (hX : Measurable X) (hpos : ∀ᵐ t ∂τ, 0 < X t)
    (hfin : ∫⁻ t, ENNReal.ofReal (X t) ^ ζ ∂τ < ∞) :
    IdentDistrib
      (fun ω => ∑' n, nthLargestAtom n (poissonCountingMeasure
        (fun k => (B k ω).1) fun k l => (B k ω).2 l) * ENNReal.ofReal (X (Y n ω)))
      (fun ω => ENNReal.ofReal ((∫⁻ t, ENNReal.ofReal (X t) ^ ζ ∂τ).toReal ^ ζ⁻¹) *
        ∑' n, nthLargestAtom n (poissonCountingMeasure
          (fun k => (B k ω).1) fun k l => (B k ω).2 l)) P P := by
  have hμ' : (zetaPoissonMeasure ζ).prod τ = Measure.sum fun k => (r k : ℝ≥0∞) • (ν k).prod τ := by
    rw [hμ]; simp only [Measure.prod_sum_left, Measure.prod_smul_left]
  obtain ⟨hD, hDlaw⟩ := iIndepFun_hasLaw_of_hasLaw_infinitePi (X := fun b => b)
    (HasLaw.id (μ := Measure.infinitePi fun k => Po(r k).prod
      (Measure.infinitePi fun _ : ℕ => (ν k).prod τ)))
  obtain ⟨hB, hlaw, _⟩ := blocks_and_marks_of_hasLaw h
  have hmap : Measurable fun p : ℝ × T => p.1 * X p.2 := by fun_prop
  have hL : Measurable fun M : Measure (ℝ × T) =>
      ∫⁻ y in Ioi 0, ENNReal.ofReal y ∂M.map fun p => p.1 * X p.2 :=
    (Measure.measurable_lintegral_restrict measurableSet_Ioi ENNReal.measurable_ofReal).comp
      (Measure.measurable_map _ hmap)
  have key := ((identDistrib_ranked_marks hζ0 hζ1 hμ h hD hDlaw hμ').comp hL).trans
    (identDistrib_marked_sum hζ0 τ hX hpos hfin _ r hD hDlaw hμ' ν r hB hlaw hμ)
  simp only [← tsum_nthLargestAtom_poissonCountingMeasure] at key
  refine (IdentDistrib.of_ae_eq key.aemeasurable_fst ?_).symm.trans key
  filter_upwards [ae_injective_nthLargestAtom_pos_finite hζ0 hζ1 hB hlaw hμ] with ω hω
  simp only [Function.comp_apply]
  rw [setLIntegral_eq_of_support_subset fun y hy => by simpa using hy,
    Measure.map_sum hmap.aemeasurable, lintegral_sum_measure]
  refine tsum_congr fun n => ?_
  rw [Measure.map_dirac' hmap, lintegral_dirac' _ ENNReal.measurable_ofReal,
    ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (hω.2 n).2]

/-- **Moments of a sum with marks.** Let the marks `Yₙ` have values in `[0, ∞]` and `E Y ^ ζ < ∞`.
Then `E (∑ uₙ Yₙ) ^ a < ∞` for `0 < a < ζ`. The marks may be zero. -/
theorem lintegral_ranked_marked_sum_rpow_lt_top {a : ℝ} (ha0 : 0 < a) (haζ : a < ζ) (hζ1 : ζ < 1)
    (hμ : zetaPoissonMeasure ζ = Measure.sum fun k => (r k : ℝ≥0∞) • ν k)
    {τ : Measure ℝ≥0∞} [IsProbabilityMeasure τ] {Y : ℕ → Ω → ℝ≥0∞}
    (h : HasLaw (fun ω => ((fun k => B k ω), fun n => Y n ω))
      ((Measure.infinitePi fun k => Po(r k).prod (Measure.infinitePi fun _ : ℕ => ν k)).prod
        (Measure.infinitePi fun _ : ℕ => τ)) P)
    (hmom : ∫⁻ t, t ^ ζ ∂τ ≠ ∞) :
    ∫⁻ ω, (∑' n, nthLargestAtom n (poissonCountingMeasure
      (fun k => (B k ω).1) fun k l => (B k ω).2 l) * Y n ω) ^ a ∂P < ∞ := by
  have hζ0 := ha0.trans haζ
  have := h.isProbabilityMeasure
  obtain ⟨hB, hlaw, hYlaw⟩ := blocks_and_marks_of_hasLaw h
  -- the sum without marks
  have hbase := lintegral_poisson_sum_rpow_le ha0 haζ hζ1
    (aemeasurable_poissonCountingMeasure_of_hasLaw hlaw) (fun _ => ⟨_, _, rfl⟩)
    fun f hf => lintegral_lintegral_zeta_of_blocks ν r hlaw hμ (fun _ => rfl) hf
  simp only [← tsum_nthLargestAtom_poissonCountingMeasure] at hbase
  -- the marks are replaced by the larger marks `Y + 1`, which are positive and finite
  have hYfin : ∀ᵐ ω ∂P, ∀ n, Y n ω ≠ ∞ := by
    refine ae_all_iff.2 fun n => ae_of_ae_map (p := (· ≠ ∞)) (hYlaw n).aemeasurable ?_
    rw [(hYlaw n).map_eq]
    filter_upwards [ae_lt_top (by fun_prop) hmom] with t ht
    rintro rfl
    simp [ENNReal.top_rpow_of_pos hζ0] at ht
  have hfin : ∫⁻ t, ENNReal.ofReal (t.toReal + 1) ^ ζ ∂τ < ∞ := by
    refine (lintegral_mono fun t : ℝ≥0∞ => ?_).trans_lt (b := ∫⁻ t, (t ^ ζ + 1) ∂τ) ?_
    · rw [ENNReal.ofReal_add ENNReal.toReal_nonneg zero_le_one, ENNReal.ofReal_one]
      refine (ENNReal.rpow_add_le_add_rpow _ _ hζ0.le hζ1.le).trans ?_
      rw [ENNReal.one_rpow]
      gcongr
      exact ENNReal.ofReal_toReal_le
    · rw [lintegral_add_right _ measurable_const]
      simpa [ENNReal.add_lt_top] using hmom.lt_top
  have hid := identDistrib_ranked_marked_sum hζ0 hζ1 hμ h
    (X := fun t : ℝ≥0∞ => t.toReal + 1) (by fun_prop) (.of_forall fun t => by positivity) hfin
  calc _ ≤ _ := lintegral_mono_ae (by
        filter_upwards [hYfin] with ω hω
        refine ENNReal.rpow_le_rpow (tsum_le_tsum fun n => mul_le_mul_right ?_ _) ha0.le
        rw [ENNReal.ofReal_add ENNReal.toReal_nonneg zero_le_one, ENNReal.ofReal_toReal (hω n)]
        exact le_self_add)
    _ = _ := (hid.comp (u := fun x : ℝ≥0∞ => x ^ a) (by fun_prop)).lintegral_eq
    _ < ∞ := by
      simp only [Function.comp_def, ENNReal.mul_rpow_of_nonneg _ _ ha0.le]
      rw [lintegral_const_mul' _ _ (by finiteness)]
      exact ENNReal.mul_lt_top (by finiteness) (hbase.trans_lt (by simp [ENNReal.add_lt_top]))

end ProbabilityTheory
