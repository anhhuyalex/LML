/-
Copyright (c) 2026 LML contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.PiKernelLIntegral
public import LeanMachineLearning.ForMathlib.Probability.PointProcess.Poisson.Basic

/-!
# Integrals against block counting measures as series over the block indices

`poissonCountingMeasure N X` counts the points `X n l` with `l < N n`. An integral against it, or
against a finite power of it, is a series over the indices `(n, l)`, or over tuples of indices. No
ranking of the points is needed, and repeated points are counted with multiplicity. All statements
are deterministic. They are also given for the restriction to a measurable set `A`, which can be
sigma-finite when the measure itself is not.

## Main statements

* `ProbabilityTheory.lintegral_pi_poissonCountingMeasure_restrict_eq_tsum`: integrals of
  nonnegative functions against a finite power.
* `ProbabilityTheory.integral_pi_poissonCountingMeasure_restrict_eq_tsum`: the same for real
  functions, without hypotheses on the function.
* `ProbabilityTheory.integral_div_pi_poissonCountingMeasure_restrict_eq_tsum`: a ratio of two such
  integrals is an average with normalized weights.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace ProbabilityTheory

/-- Integrating against the restriction of a block counting measure sums exactly the
indices whose sampled point lies in the restriction set. No sigma-finiteness of the
unrestricted measure is needed. -/
theorem lintegral_poissonCountingMeasure_restrict_eq_tsum
    {S : Type*} [MeasurableSpace S] (N : ℕ → ℕ) (X : ℕ → ℕ → S)
    {A : Set S} [DecidablePred (· ∈ A)] (hA : MeasurableSet A)
    {f : S → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ x, f x ∂(poissonCountingMeasure N X).restrict A) =
      ∑' q : {p : ℕ × ℕ // p.2 < N p.1},
        (if X q.1.1 q.1.2 ∈ A then f (X q.1.1 q.1.2) else 0) := by
  simp only [poissonCountingMeasure_eq_sum_dirac]
  rw [← lintegral_indicator hA, lintegral_sum_measure]
  exact tsum_congr fun q => by
    rw [lintegral_dirac' _ (hf.indicator hA)]
    simp [Set.indicator]

/-- Replica integrals against a restricted block counting measure are sums over
block-index tuples. This applies even if the unrestricted measure is not sigma-finite.
The one-point restricted formula above is the induction step. -/
theorem lintegral_pi_poissonCountingMeasure_restrict_eq_tsum
    {S : Type*} [MeasurableSpace S] (N : ℕ → ℕ) (X : ℕ → ℕ → S)
    {A : Set S} [DecidablePred (· ∈ A)] (hA : MeasurableSet A)
    [SigmaFinite ((poissonCountingMeasure N X).restrict A)]
    (n : ℕ) {Φ : (Fin n → S) → ℝ≥0∞} (hΦ : Measurable Φ) :
    (∫⁻ q, Φ q ∂Measure.pi fun _ : Fin n =>
      (poissonCountingMeasure N X).restrict A) =
      ∑' q : Fin n → {p : ℕ × ℕ // p.2 < N p.1},
        (if ∀ i, X (q i).1.1 (q i).1.2 ∈ A then
          Φ (fun i => X (q i).1.1 (q i).1.2) else 0) := by
  induction n with
  | zero =>
    rw [lintegral_pi_fin_zero _ hΦ, tsum_fin_zero]
    simp only [IsEmpty.forall_iff, ↓reduceIte]
    exact congrArg Φ (funext fun i => isEmptyElim i)
  | succ n ih =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => S) (Fin.last n)
    have hmp := measurePreserving_piFinSuccAbove
      (fun _ : Fin (n + 1) => (poissonCountingMeasure N X).restrict A) (Fin.last n)
    have h := hmp.lintegral_comp_emb e.measurableEmbedding
      (fun z => Φ (e.symm z))
    simp only [MeasurableEquiv.symm_apply_apply, e] at h
    change (∫⁻ q, Φ q ∂Measure.pi fun _ : Fin (n + 1) =>
      (poissonCountingMeasure N X).restrict A) =
      (∫⁻ z, Φ (e.symm z) ∂((poissonCountingMeasure N X).restrict A).prod
        (Measure.pi fun _ : Fin n => (poissonCountingMeasure N X).restrict A)) at h
    rw [h, lintegral_prod_symm]
    · have hmeas : Measurable fun y : Fin n → S =>
          ∫⁻ x, Φ (e.symm (x, y)) ∂(poissonCountingMeasure N X).restrict A :=
        (hΦ.comp e.symm.measurable).lintegral_prod_left'
      rw [ih hmeas]
      have hx (y : Fin n → S) : Measurable fun x : S => Φ (e.symm (x, y)) :=
        (hΦ.comp e.symm.measurable).comp
          (measurable_id.prodMk measurable_const)
      simp_rw [lintegral_poissonCountingMeasure_restrict_eq_tsum N X hA (hx _)]
      simp_rw [ite_tsum_zero]
      rw [tsum_comm, ← tsum_prod]
      let eI := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) =>
        {p : ℕ × ℕ // p.2 < N p.1}) (Fin.last n)
      refine (Equiv.tsum_eq eI.toEquiv
        (fun z => if (∀ i, X (z.2 i).1.1 (z.2 i).1.2 ∈ A) then
          (if X z.1.1.1 z.1.1.2 ∈ A then
            Φ (e.symm (X z.1.1.1 z.1.1.2,
              fun i => X (z.2 i).1.1 (z.2 i).1.2)) else 0) else 0)).symm.trans ?_
      congr 1
      funext q
      have hc : (fun i => X (q i).1.1 (q i).1.2) =
          e.symm (X (eI q).1.1.1 (eI q).1.1.2,
            fun i => X ((eI q).2 i).1.1 ((eI q).2 i).1.2) := by
        apply e.injective
        ext i <;> simp [e, eI, Fin.init_def]
      have hp : (∀ i, X (q i).1.1 (q i).1.2 ∈ A) ↔
          (∀ i, X ((eI q).2 i).1.1 ((eI q).2 i).1.2 ∈ A) ∧
            X (eI q).1.1.1 (eI q).1.1.2 ∈ A := by
        simp only [eI, MeasurableEquiv.piFinSuccAbove_apply, Fin.insertNthEquiv_last,
          Fin.snocEquiv_symm_apply, Fin.init_def]
        exact Fin.forall_fin_succ'
      rw [hc]
      by_cases hlast : X (eI q).1.1.1 (eI q).1.1.2 ∈ A <;>
        by_cases hrest : ∀ i, X ((eI q).2 i).1.1 ((eI q).2 i).1.2 ∈ A <;>
        simp [hp, hlast, hrest]
    · exact (hΦ.comp e.symm.measurable).aemeasurable

/-- Expand an `n`-fold integral against a block counting measure into a series over
replica choices of actual block indices. This identity counts repeated atoms with
multiplicity, and does not require atomlessness. The sigma-finiteness assumption is
necessary for Mathlib's finite product measure construction; it is not automatic for
counting measures with infinitely many coincident atoms. It is the case `A = univ` of
`lintegral_pi_poissonCountingMeasure_restrict_eq_tsum`. -/
theorem lintegral_pi_poissonCountingMeasure_eq_tsum
    {S : Type*} [MeasurableSpace S] (N : ℕ → ℕ) (X : ℕ → ℕ → S)
    [SigmaFinite (poissonCountingMeasure N X)]
    (n : ℕ) {Φ : (Fin n → S) → ℝ≥0∞} (hΦ : Measurable Φ) :
    (∫⁻ q, Φ q ∂Measure.pi fun _ : Fin n => poissonCountingMeasure N X) =
      ∑' q : Fin n → {p : ℕ × ℕ // p.2 < N p.1},
        Φ (fun i => X (q i).1.1 (q i).1.2) := by
  have _ : SigmaFinite ((poissonCountingMeasure N X).restrict Set.univ) := by
    rwa [Measure.restrict_univ]
  simpa only [Measure.restrict_univ, Set.mem_univ, implies_true, ite_true] using
    lintegral_pi_poissonCountingMeasure_restrict_eq_tsum N X MeasurableSet.univ n hΦ

/-- The restriction of a block counting measure is a sum of Dirac masses at the sampled points
that lie in the restriction set, one per block index. -/
theorem poissonCountingMeasure_restrict_eq_sum_dirac
    {S : Type*} [MeasurableSpace S] (N : ℕ → ℕ) (X : ℕ → ℕ → S)
    {A : Set S} [DecidablePred (· ∈ A)] (hA : MeasurableSet A) :
    (poissonCountingMeasure N X).restrict A =
      Measure.sum fun p : {p : ℕ × ℕ // p.2 < N p.1} =>
        (if X p.1.1 p.1.2 ∈ A then (1 : ℝ≥0∞) else 0) • Measure.dirac (X p.1.1 p.1.2) := by
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  rw [lintegral_poissonCountingMeasure_restrict_eq_tsum N X hA hf, lintegral_sum_measure]
  refine tsum_congr fun p => ?_
  rw [lintegral_smul_measure, lintegral_dirac' _ hf]
  split_ifs <;> simp

/-- The `n`-fold power of a restricted block counting measure is a sum of Dirac masses at the
sampled replica tuples, one per tuple of block indices whose points all lie in the set. This is
the measure-level form of the block-index bridge. -/
theorem pi_poissonCountingMeasure_restrict_eq_sum_dirac
    {S : Type*} [MeasurableSpace S] (N : ℕ → ℕ) (X : ℕ → ℕ → S)
    {A : Set S} [DecidablePred (· ∈ A)] (hA : MeasurableSet A)
    [SigmaFinite ((poissonCountingMeasure N X).restrict A)] (n : ℕ) :
    Measure.pi (fun _ : Fin n => (poissonCountingMeasure N X).restrict A) =
      Measure.sum fun q : Fin n → {p : ℕ × ℕ // p.2 < N p.1} =>
        (if ∀ i, X (q i).1.1 (q i).1.2 ∈ A then (1 : ℝ≥0∞) else 0) •
          Measure.dirac (fun i => X (q i).1.1 (q i).1.2) := by
  refine Measure.ext_of_lintegral _ fun Φ hΦ => ?_
  rw [lintegral_pi_poissonCountingMeasure_restrict_eq_tsum N X hA n hΦ, lintegral_sum_measure]
  refine tsum_congr fun q => ?_
  rw [lintegral_smul_measure, lintegral_dirac' _ hΦ]
  split_ifs <;> simp

/-- The real-valued one-point block-index formula. It holds for every function: when the series
is not summable both sides are `0`. -/
theorem integral_poissonCountingMeasure_restrict_eq_tsum
    {S : Type*} [MeasurableSpace S] [MeasurableSingletonClass S] (N : ℕ → ℕ) (X : ℕ → ℕ → S)
    {A : Set S} [DecidablePred (· ∈ A)] (hA : MeasurableSet A) (f : S → ℝ) :
    (∫ x, f x ∂(poissonCountingMeasure N X).restrict A) =
      ∑' p : {p : ℕ × ℕ // p.2 < N p.1}, if X p.1.1 p.1.2 ∈ A then f (X p.1.1 p.1.2) else 0 := by
  rw [poissonCountingMeasure_restrict_eq_sum_dirac N X hA,
    integral_sum_dirac (fun p => by split_ifs <;> simp)]
  refine tsum_congr fun p => ?_
  split_ifs <;> simp

/-- The real-valued block-index bridge: no measurability, integrability, or summability of the
integrand is needed, because both the integral and the series are `0` when it is not summable. -/
theorem integral_pi_poissonCountingMeasure_restrict_eq_tsum
    {S : Type*} [MeasurableSpace S] [MeasurableSingletonClass S] (N : ℕ → ℕ) (X : ℕ → ℕ → S)
    {A : Set S} [DecidablePred (· ∈ A)] (hA : MeasurableSet A)
    [SigmaFinite ((poissonCountingMeasure N X).restrict A)] (n : ℕ) (F : (Fin n → S) → ℝ) :
    (∫ q, F q ∂Measure.pi fun _ : Fin n => (poissonCountingMeasure N X).restrict A) =
      ∑' q : Fin n → {p : ℕ × ℕ // p.2 < N p.1},
        if ∀ i, X (q i).1.1 (q i).1.2 ∈ A then F (fun i => X (q i).1.1 (q i).1.2) else 0 := by
  rw [pi_poissonCountingMeasure_restrict_eq_sum_dirac N X hA,
    integral_sum_dirac (fun q => by split_ifs <;> simp)]
  refine tsum_congr fun q => ?_
  split_ifs <;> simp

/-- **Normalized-weight form of a replica average.** For a weight function `w` and an
observable `F` of `n` replicas, the ratio of order-free integrals against a restricted block
counting measure is the Gibbs series over replica tuples of block indices, with the normalized
weights `w(X_p) / W` where `W = ∑ₚ w(X_p)`. No summability is assumed: all divergent cases take
the same junk value `0` on both sides. -/
theorem integral_div_pi_poissonCountingMeasure_restrict_eq_tsum
    {S : Type*} [MeasurableSpace S] [MeasurableSingletonClass S] (N : ℕ → ℕ) (X : ℕ → ℕ → S)
    {A : Set S} [DecidablePred (· ∈ A)] (hA : MeasurableSet A)
    [SigmaFinite ((poissonCountingMeasure N X).restrict A)] (w : S → ℝ) (n : ℕ)
    (F : (Fin n → S) → ℝ) :
    (∫ q, (∏ l, w (q l)) * F q
        ∂Measure.pi fun _ : Fin n => (poissonCountingMeasure N X).restrict A) /
        (∫ q, ∏ l, w (q l)
          ∂Measure.pi fun _ : Fin n => (poissonCountingMeasure N X).restrict A) =
      ∑' q : Fin n → {p : ℕ × ℕ // p.2 < N p.1},
        if ∀ i, X (q i).1.1 (q i).1.2 ∈ A then
          (∏ i, w (X (q i).1.1 (q i).1.2) /
            ∑' p : {p : ℕ × ℕ // p.2 < N p.1},
              if X p.1.1 p.1.2 ∈ A then w (X p.1.1 p.1.2) else 0) *
            F (fun i => X (q i).1.1 (q i).1.2) else 0 := by
  rw [integral_pi_poissonCountingMeasure_restrict_eq_tsum N X hA n,
    integral_fintype_prod_eq_pow (fun x => w x) (μ := (poissonCountingMeasure N X).restrict A),
    integral_poissonCountingMeasure_restrict_eq_tsum N X hA, Fintype.card_fin, ← tsum_div_const]
  refine tsum_congr fun q => ?_
  split_ifs
  · rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    ring
  · simp

end ProbabilityTheory
