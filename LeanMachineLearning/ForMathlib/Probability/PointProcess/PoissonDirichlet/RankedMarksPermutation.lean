/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.LocallyFiniteKernel
public import LeanMachineLearning.ForMathlib.Probability.PointProcess.PoissonDirichlet.GaussianMarks
public import LeanMachineLearning.ForMathlib.Probability.PointProcess.PoissonDirichlet.RankedMarks
public import LeanMachineLearning.ForMathlib.Probability.PointProcess.RankedSequenceLaw

/-!
# The random permutation in the Bolthausen–Sznitman invariance

Let `u 0 > u 1 > …` be the points of the Poisson process with intensity `ζ x ^ (-1 - ζ) dx`, with
i.i.d. marks.  `RankedMarks.lean` shows that a change of the points by a function of the marks can
leave the law of the point process with marks invariant.  This file states the invariance for
sequences: after a random permutation that puts the new points in decreasing order, the sequence of
the new points and marks has the law of the old sequence.

## Main statements

* `ProbabilityTheory.exists_perm_identDistrib_ranked_marks_map`: the points, Eq. (2.24).
* `ProbabilityTheory.exists_perm_identDistrib_poissonDirichletWeight_marks_map`: the normalized
  weights, Eq. (2.26) for general marks.
* `ProbabilityTheory.exists_perm_identDistrib_poissonDirichletWeight_gaussian`: Eq. (2.26).

## References

* [D. Panchenko, *The Sherrington-Kirkpatrick Model*, Springer, 2013], Section 2.2,
  Eqs. (2.23)–(2.26).
-/

@[expose] public section

open MeasureTheory Set Function
open scoped ENNReal NNReal

namespace ProbabilityTheory

variable {ι Ω T : Type*} [Countable ι] [MeasurableSpace Ω] [MeasurableSpace T] {P : Measure Ω}
  {ζ : ℝ} {ν : ι → Measure ℝ} [∀ k, IsProbabilityMeasure (ν k)] {r : ι → ℝ≥0}
  {τ : Measure T} [IsProbabilityMeasure τ] {B : ι → Ω → ℕ × (ℕ → ℝ)} {Y : ℕ → Ω → T}
  {X : T → ℝ} {Φ : T → T} {u : ℕ → Ω → ℝ}

/-- **The ranked points with their marks** (Panchenko, Eq. (2.24)).  Let `u 0 > u 1 > …` be the
points of the Poisson process with intensity `ζ x ^ (-1 - ζ) dx`, with i.i.d. marks `Y n` of law
`τ`.  Let `X > 0`, and let `Φ` map the measure with density `X ^ ζ` with respect to `τ` to `τ`.
There is a random permutation `π` that puts the points `u n * X (Y n)` in decreasing order, and the
sequence of these points with the marks `Φ (Y n)`, in the new order, has the law of the sequence
`(u n, Y n)`. -/
theorem exists_perm_identDistrib_ranked_marks_map (hζ0 : 0 < ζ) (hζ1 : ζ < 1)
    (hμ : zetaPoissonMeasure ζ = Measure.sum fun k => (r k : ℝ≥0∞) • ν k)
    (h : HasLaw (fun ω => ((fun k => B k ω), fun n => Y n ω))
      ((Measure.infinitePi fun k => Po(r k).prod (Measure.infinitePi fun _ : ℕ => ν k)).prod
        (Measure.infinitePi fun _ : ℕ => τ)) P)
    (hu : ∀ n ω, u n ω = (nthLargestAtom n (poissonCountingMeasure (fun k => (B k ω).1)
      fun k l => (B k ω).2 l)).toReal)
    (hX : Measurable X) (hpos : ∀ᵐ t ∂τ, 0 < X t) (hΦ : Measurable Φ)
    (hτ : (τ.withDensity fun t => ENNReal.ofReal (X t) ^ ζ).map Φ = τ) :
    ∃ π : Ω → Equiv.Perm ℕ, (∀ n m, MeasurableSet {ω | π ω n = m}) ∧
      (∀ᵐ ω ∂P, StrictAnti fun n => u (π ω n) ω * X (Y (π ω n) ω)) ∧
      IdentDistrib (fun ω n => (u (π ω n) ω * X (Y (π ω n) ω), Φ (Y (π ω n) ω)))
        (fun ω n => (u n ω, Y n ω)) P P := by
  have hμ' : (zetaPoissonMeasure ζ).prod τ = Measure.sum fun k => (r k : ℝ≥0∞) • (ν k).prod τ := by
    rw [hμ]; simp only [Measure.prod_sum_left, Measure.prod_smul_left]
  obtain ⟨hD, hDlaw⟩ := iIndepFun_hasLaw_of_hasLaw_infinitePi (X := fun b => b)
    (HasLaw.id (μ := Measure.infinitePi fun k => Po(r k).prod
      (Measure.infinitePi fun _ : ℕ => (ν k).prod τ)))
  have hid := identDistrib_ranked_marks_map hζ0 hζ1 hμ h hX hpos hΦ hτ
  have hrk := identDistrib_ranked_marks hζ0 hζ1 hμ h hD hDlaw hμ'
  simp only [← hu] at hid hrk
  obtain ⟨hB, hlaw, hYlaw⟩ := blocks_and_marks_of_hasLaw h
  have hum : ∀ n, AEMeasurable (u n) P := fun n => by
    simp only [funext (hu n)]
    exact ((measurable_nthLargestAtom n).comp_aemeasurable
      (aemeasurable_poissonCountingMeasure_of_hasLaw hlaw)).ennreal_toReal
  have hYm : ∀ n, AEMeasurable (Y n) P := fun n => (hYlaw n).aemeasurable
  have hatom := ae_injective_nthLargestAtom_pos_finite hζ0 hζ1 hB hlaw hμ
  -- the points `u n` are strictly decreasing
  have hanti : ∀ᵐ ω ∂P, StrictAnti fun n => u n ω := by
    filter_upwards [hatom] with ω hω m n hmn
    simp only [hu]
    exact (ENNReal.toReal_lt_toReal (hω.2 n).2 (hω.2 m).2).2
      (((antitone_nthLargestAtom _) hmn.le).lt_of_ne fun he => hmn.ne' (hω.1 he))
  -- the new points are positive, and finitely many of them are above a positive level
  have hfin := hid.symm.ae_snd (measurableSet_forall_measure_lt_top fun k : ℕ =>
    (measurableSet_Ioi (a := 1 / ((k : ℝ) + 1))).prod (MeasurableSet.univ (α := T)))
    (hrk.symm.ae_snd (measurableSet_forall_measure_lt_top fun k : ℕ =>
      (measurableSet_Ioi (a := 1 / ((k : ℝ) + 1))).prod (MeasurableSet.univ (α := T)))
      (ae_poissonCountingMeasure_Ioi_inv_succ_prod_univ_lt_top hζ0 τ hDlaw hμ'))
  have hXpos : ∀ᵐ ω ∂P, ∀ n, 0 < X (Y n ω) := ae_all_iff.2 fun n =>
    ae_of_ae_map (hYm n) ((hYlaw n).map_eq ▸ hpos)
  refine exists_equiv_identDistrib_of_identDistrib_sum_dirac (α := ℕ) measurable_fst
    (z := fun n ω => (u n ω * X (Y n ω), Φ (Y n ω))) (z' := fun n ω => (u n ω, Y n ω))
    (fun n => ((hum n).mul (hX.comp_aemeasurable (hYm n))).prodMk (hΦ.comp_aemeasurable (hYm n)))
    (fun n => (hum n).prodMk (hYm n)) ?_ hanti hid
  filter_upwards [hfin, hatom, hXpos] with ω h1 h2 h3 n
  have hn : 0 < u n ω * X (Y n ω) := by
    rw [hu]; exact mul_pos (ENNReal.toReal_pos (h2.2 n).1 (h2.2 n).2) (h3 n)
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hn
  have h4 : {m | (u m ω * X (Y m ω), Φ (Y m ω)) ∈ Ioi (1 / ((k : ℝ) + 1)) ×ˢ univ}.Finite := by
    have h5 := h1 k
    rw [sum_dirac_apply _ (measurableSet_Ioi.prod .univ)] at h5
    exact encard_lt_top_iff.1 (by exact_mod_cast h5)
  exact h4.subset fun m hm => ⟨hk.trans_le hm, trivial⟩

/-- **Bolthausen–Sznitman invariance of the Poisson–Dirichlet weights with their marks** (Panchenko,
Eq. (2.26)).  Let `v 0 > v 1 > …` be the `PD(ζ)` weights, and give the weight `v n` the new weight
`v n * X (Y n) / ∑ m, v m * X (Y m)` and the new mark `Φ (Y n)`.  There is a random permutation `π`
that puts the new weights in decreasing order, and then the sequence of the weights with their marks
has the old law. -/
theorem exists_perm_identDistrib_poissonDirichletWeight_marks_map (hζ0 : 0 < ζ) (hζ1 : ζ < 1)
    (hμ : zetaPoissonMeasure ζ = Measure.sum fun k => (r k : ℝ≥0∞) • ν k)
    (h : HasLaw (fun ω => ((fun k => B k ω), fun n => Y n ω))
      ((Measure.infinitePi fun k => Po(r k).prod (Measure.infinitePi fun _ : ℕ => ν k)).prod
        (Measure.infinitePi fun _ : ℕ => τ)) P) {v : ℕ → Ω → ℝ}
    (hv : ∀ n ω, v n ω = poissonDirichletWeight n (poissonCountingMeasure (fun k => (B k ω).1)
      fun k l => (B k ω).2 l))
    (hX : Measurable X) (hpos : ∀ᵐ t ∂τ, 0 < X t) (hΦ : Measurable Φ)
    (hτ : (τ.withDensity fun t => ENNReal.ofReal (X t) ^ ζ).map Φ = τ) :
    ∃ π : Ω → Equiv.Perm ℕ, (∀ n m, MeasurableSet {ω | π ω n = m}) ∧
      (∀ᵐ ω ∂P, StrictAnti fun n => v (π ω n) ω * X (Y (π ω n) ω)) ∧
      IdentDistrib (fun ω n => (v (π ω n) ω * X (Y (π ω n) ω) / ∑' m, v m ω * X (Y m ω),
        Φ (Y (π ω n) ω))) (fun ω n => (v n ω, Y n ω)) P P := by
  let u : ℕ → Ω → ℝ := fun n ω => (nthLargestAtom n (poissonCountingMeasure (fun k => (B k ω).1)
    fun k l => (B k ω).2 l)).toReal
  obtain ⟨π, hπ, hanti, hid⟩ :=
    exists_perm_identDistrib_ranked_marks_map (u := u) hζ0 hζ1 hμ h (fun _ _ => rfl) hX hpos hΦ hτ
  obtain ⟨hB, hlaw, -⟩ := blocks_and_marks_of_hasLaw h
  have := h.isProbabilityMeasure
  -- the weights are the points divided by their sum
  have hvu : ∀ᵐ ω ∂P, 0 < ∑' m, u m ω ∧ ∀ n, v n ω = u n ω / ∑' m, u m ω := by
    filter_upwards [ae_poissonDirichletWeight ν r hζ0 hζ1 hB hlaw hμ fun _ => rfl]
      with ω ⟨h1, h2, _⟩
    have h3 : ∑' m, u m ω = (∑' m, nthLargestAtom m (poissonCountingMeasure
        (fun k => (B k ω).1) fun k l => (B k ω).2 l)).toReal :=
      (ENNReal.tsum_toReal_eq (ne_top_of_tsum_ne_top h2.ne)).symm
    have h4 := (h1 0).trans_le (le_tsum (f := fun m => nthLargestAtom m (poissonCountingMeasure
      (fun k => (B k ω).1) fun k l => (B k ω).2 l)) 0)
    refine ⟨h3 ▸ ENNReal.toReal_pos h4.ne' h2.ne, fun n => ?_⟩
    rw [h3, hv, poissonDirichletWeight_def, ENNReal.toReal_div]
  have hg : Measurable fun (x : ℕ → ℝ × T) n => ((x n).1 / ∑' m, (x m).1, (x n).2) := by
    have : Measurable fun x : ℕ → ℝ × T => ∑' m, (x m).1 := .tsum fun m => by fun_prop
    fun_prop
  refine ⟨π, hπ, ?_, ?_⟩
  · filter_upwards [hanti, hvu] with ω h1 ⟨h2, h3⟩ m n hmn
    simp only [h3, div_mul_eq_mul_div]
    exact div_lt_div_of_pos_right (h1 hmn) h2
  · refine (IdentDistrib.of_ae_eq (hid.comp hg).aemeasurable_fst ?_).symm.trans
      ((hid.comp hg).trans (IdentDistrib.of_ae_eq (hid.comp hg).aemeasurable_snd ?_))
    · filter_upwards [hvu] with ω ⟨h2, h3⟩
      funext n
      simp only [comp_apply, h3, div_mul_eq_mul_div, tsum_div_const,
        div_div_div_cancel_right₀ h2.ne', Equiv.tsum_eq (π ω) fun m => u m ω * X (Y m ω)]
    · filter_upwards [hvu] with ω ⟨_, h3⟩
      funext n
      simp only [comp_apply, h3]

/-- **Eq. (2.26) for Gaussian marks.**  Let `v 0 > v 1 > …` be the `PD(ζ)` weights, and let `g n` be
independent standard Gaussian variables. There is a random permutation `π` that puts the weights
`v n * exp (t * g n)` in decreasing order, and after normalization the sequence of these weights
with the marks `g n - t * ζ` has the law of the sequence `(v n, g n)`. -/
theorem exists_perm_identDistrib_poissonDirichletWeight_gaussian (hζ0 : 0 < ζ) (hζ1 : ζ < 1)
    (t : ℝ) (hμ : zetaPoissonMeasure ζ = Measure.sum fun k => (r k : ℝ≥0∞) • ν k)
    {g : ℕ → Ω → ℝ} (h : HasLaw (fun ω => ((fun k => B k ω), fun n => g n ω))
      ((Measure.infinitePi fun k => Po(r k).prod (Measure.infinitePi fun _ : ℕ => ν k)).prod
        (Measure.infinitePi fun _ : ℕ => gaussianReal 0 1)) P) {v : ℕ → Ω → ℝ}
    (hv : ∀ n ω, v n ω = poissonDirichletWeight n (poissonCountingMeasure (fun k => (B k ω).1)
      fun k l => (B k ω).2 l)) :
    ∃ π : Ω → Equiv.Perm ℕ, (∀ n m, MeasurableSet {ω | π ω n = m}) ∧
      (∀ᵐ ω ∂P, StrictAnti fun n => v (π ω n) ω * Real.exp (t * g (π ω n) ω)) ∧
      IdentDistrib (fun ω n => (v (π ω n) ω * Real.exp (t * g (π ω n) ω) /
        ∑' m, v m ω * Real.exp (t * g m ω), g (π ω n) ω - t * ζ))
        (fun ω n => (v n ω, g n ω)) P P := by
  obtain ⟨π, hπ, hanti, hid⟩ := exists_perm_identDistrib_poissonDirichletWeight_marks_map hζ0 hζ1
    hμ h hv (X := fun x => Real.exp (t * (x - t * ζ / 2))) (Φ := fun x => x - t * ζ) (by fun_prop)
    (.of_forall fun x => Real.exp_pos _) (by fun_prop)
    (gaussianReal_withDensity_cameronMartin_map_sub ζ t)
  have hexp : ∀ a x : ℝ, a * Real.exp (t * (x - t * ζ / 2)) =
      a * Real.exp (t * x) * Real.exp (-(t * (t * ζ / 2))) := fun a x => by
    rw [mul_assoc, ← Real.exp_add]; ring_nf
  simp only [hexp, tsum_mul_right, mul_div_mul_right _ _ (Real.exp_pos _).ne'] at hanti hid
  exact ⟨π, hπ, hanti.mono fun ω hω m n hmn => lt_of_mul_lt_mul_right (hω hmn) (Real.exp_pos _).le,
    hid⟩

end ProbabilityTheory
