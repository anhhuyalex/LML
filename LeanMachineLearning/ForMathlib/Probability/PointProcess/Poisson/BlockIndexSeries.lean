/-
Copyright (c) 2026 LML contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.PiSumDirac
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
    {ι S : Type*} [MeasurableSpace S] (N : ι → ℕ) (X : ι → ℕ → S)
    {A : Set S} [DecidablePred (· ∈ A)] (hA : MeasurableSet A)
    {f : S → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ x, f x ∂(poissonCountingMeasure N X).restrict A) =
      ∑' q : {p : ι × ℕ // p.2 < N p.1},
        (if X q.1.1 q.1.2 ∈ A then f (X q.1.1 q.1.2) else 0) := by
  simp only [poissonCountingMeasure_eq_sum_dirac]
  rw [← lintegral_indicator hA, lintegral_sum_measure]
  exact tsum_congr fun q => by
    rw [lintegral_dirac' _ (hf.indicator hA)]
    simp [Set.indicator]

/-- The restriction of a block counting measure is a sum of Dirac masses at the sampled points
that lie in the restriction set, one per block index. -/
theorem poissonCountingMeasure_restrict_eq_sum_dirac
    {ι S : Type*} [MeasurableSpace S] (N : ι → ℕ) (X : ι → ℕ → S)
    {A : Set S} [DecidablePred (· ∈ A)] (hA : MeasurableSet A) :
    (poissonCountingMeasure N X).restrict A =
      Measure.sum fun p : {p : ι × ℕ // p.2 < N p.1} =>
        (if X p.1.1 p.1.2 ∈ A then (1 : ℝ≥0∞) else 0) • Measure.dirac (X p.1.1 p.1.2) := by
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  rw [lintegral_poissonCountingMeasure_restrict_eq_tsum N X hA hf, lintegral_sum_measure]
  refine tsum_congr fun p => ?_
  rw [lintegral_smul_measure, lintegral_dirac' _ hf]
  split_ifs <;> simp

/-- A finite power of a restricted block counting measure is a sum of Dirac masses at the
sampled replica tuples, one per tuple of block indices whose points all lie in the set. It is the
product formula for purely atomic measures, `Measure.pi_sum_smul_dirac`. -/
theorem pi_poissonCountingMeasure_restrict_eq_sum_dirac
    {ι S J : Type*} [MeasurableSpace S] [Fintype J] (N : ι → ℕ) (X : ι → ℕ → S)
    {A : Set S} [DecidablePred (· ∈ A)] (hA : MeasurableSet A)
    [SigmaFinite ((poissonCountingMeasure N X).restrict A)] :
    Measure.pi (fun _ : J => (poissonCountingMeasure N X).restrict A) =
      Measure.sum fun q : J → {p : ι × ℕ // p.2 < N p.1} =>
        (if ∀ i, X (q i).1.1 (q i).1.2 ∈ A then (1 : ℝ≥0∞) else 0) •
          Measure.dirac (fun i => X (q i).1.1 (q i).1.2) := by
  have e := poissonCountingMeasure_restrict_eq_sum_dirac N X hA
  have : SigmaFinite (Measure.sum fun p : {p : ι × ℕ // p.2 < N p.1} =>
      (if X p.1.1 p.1.2 ∈ A then (1 : ℝ≥0∞) else 0) • Measure.dirac (X p.1.1 p.1.2)) := e ▸ ‹_›
  simp_rw [e]
  rw [Measure.pi_sum_smul_dirac]
  congr! 3 with q
  simp [Finset.prod_ite_zero]

/-- Replica integrals against a restricted block counting measure are sums over
block-index tuples. This applies even if the unrestricted measure is not sigma-finite. -/
theorem lintegral_pi_poissonCountingMeasure_restrict_eq_tsum
    {ι S J : Type*} [MeasurableSpace S] [Fintype J] (N : ι → ℕ) (X : ι → ℕ → S)
    {A : Set S} [DecidablePred (· ∈ A)] (hA : MeasurableSet A)
    [SigmaFinite ((poissonCountingMeasure N X).restrict A)]
    {Φ : (J → S) → ℝ≥0∞} (hΦ : Measurable Φ) :
    (∫⁻ q, Φ q ∂Measure.pi fun _ : J => (poissonCountingMeasure N X).restrict A) =
      ∑' q : J → {p : ι × ℕ // p.2 < N p.1},
        (if ∀ i, X (q i).1.1 (q i).1.2 ∈ A then
          Φ (fun i => X (q i).1.1 (q i).1.2) else 0) := by
  rw [pi_poissonCountingMeasure_restrict_eq_sum_dirac N X hA, lintegral_sum_measure]
  refine tsum_congr fun q => ?_
  rw [lintegral_smul_measure, lintegral_dirac' _ hΦ]
  split_ifs <;> simp

/-- Expand an iterated integral against a block counting measure into a series over
replica choices of actual block indices. This identity counts repeated atoms with
multiplicity, and does not require atomlessness. The sigma-finiteness assumption is
necessary for Mathlib's finite product measure construction; it is not automatic for
counting measures with infinitely many coincident atoms. It is the case `A = univ` of
`lintegral_pi_poissonCountingMeasure_restrict_eq_tsum`. -/
theorem lintegral_pi_poissonCountingMeasure_eq_tsum
    {ι S J : Type*} [MeasurableSpace S] [Fintype J] (N : ι → ℕ) (X : ι → ℕ → S)
    [SigmaFinite (poissonCountingMeasure N X)]
    {Φ : (J → S) → ℝ≥0∞} (hΦ : Measurable Φ) :
    (∫⁻ q, Φ q ∂Measure.pi fun _ : J => poissonCountingMeasure N X) =
      ∑' q : J → {p : ι × ℕ // p.2 < N p.1},
        Φ (fun i => X (q i).1.1 (q i).1.2) := by
  have _ : SigmaFinite ((poissonCountingMeasure N X).restrict Set.univ) := by
    rwa [Measure.restrict_univ]
  simpa only [Measure.restrict_univ, Set.mem_univ, implies_true, ite_true] using
    lintegral_pi_poissonCountingMeasure_restrict_eq_tsum N X MeasurableSet.univ hΦ

/-- The real-valued one-point block-index formula. It holds for every function: when the series
is not summable both sides are `0`. -/
theorem integral_poissonCountingMeasure_restrict_eq_tsum
    {ι S : Type*} [Countable ι] [MeasurableSpace S] [MeasurableSingletonClass S] (N : ι → ℕ)
    (X : ι → ℕ → S) {A : Set S} [DecidablePred (· ∈ A)] (hA : MeasurableSet A) (f : S → ℝ) :
    (∫ x, f x ∂(poissonCountingMeasure N X).restrict A) =
      ∑' p : {p : ι × ℕ // p.2 < N p.1}, if X p.1.1 p.1.2 ∈ A then f (X p.1.1 p.1.2) else 0 := by
  rw [poissonCountingMeasure_restrict_eq_sum_dirac N X hA,
    integral_sum_dirac (fun p => by split_ifs <;> simp)]
  refine tsum_congr fun p => ?_
  split_ifs <;> simp

/-- The real-valued block-index bridge: no measurability, integrability, or summability of the
integrand is needed, because both the integral and the series are `0` when it is not summable. -/
theorem integral_pi_poissonCountingMeasure_restrict_eq_tsum
    {ι S J : Type*} [Countable ι] [MeasurableSpace S] [MeasurableSingletonClass S] [Fintype J]
    (N : ι → ℕ) (X : ι → ℕ → S) {A : Set S} [DecidablePred (· ∈ A)] (hA : MeasurableSet A)
    [SigmaFinite ((poissonCountingMeasure N X).restrict A)] (F : (J → S) → ℝ) :
    (∫ q, F q ∂Measure.pi fun _ : J => (poissonCountingMeasure N X).restrict A) =
      ∑' q : J → {p : ι × ℕ // p.2 < N p.1},
        if ∀ i, X (q i).1.1 (q i).1.2 ∈ A then F (fun i => X (q i).1.1 (q i).1.2) else 0 := by
  rw [pi_poissonCountingMeasure_restrict_eq_sum_dirac N X hA,
    integral_sum_dirac (fun q => by split_ifs <;> simp)]
  refine tsum_congr fun q => ?_
  split_ifs <;> simp

/-- **Normalized-weight form of a replica average.** For a weight function `w` and an
observable `F` of finitely many replicas (indexed by `J`), the ratio of order-free integrals against
a restricted block counting measure is the Gibbs series over replica tuples of block indices, with
the normalized weights `w(X_p) / W` where `W = ∑ₚ w(X_p)`. No summability is assumed: all divergent
cases take the same junk value `0` on both sides. -/
theorem integral_div_pi_poissonCountingMeasure_restrict_eq_tsum
    {ι S J : Type*} [Countable ι] [MeasurableSpace S] [MeasurableSingletonClass S] [Fintype J]
    (N : ι → ℕ) (X : ι → ℕ → S) {A : Set S} [DecidablePred (· ∈ A)] (hA : MeasurableSet A)
    [SigmaFinite ((poissonCountingMeasure N X).restrict A)] (w : S → ℝ)
    (F : (J → S) → ℝ) :
    (∫ q, (∏ l, w (q l)) * F q
        ∂Measure.pi fun _ : J => (poissonCountingMeasure N X).restrict A) /
        (∫ q, ∏ l, w (q l)
          ∂Measure.pi fun _ : J => (poissonCountingMeasure N X).restrict A) =
      ∑' q : J → {p : ι × ℕ // p.2 < N p.1},
        if ∀ i, X (q i).1.1 (q i).1.2 ∈ A then
          (∏ i, w (X (q i).1.1 (q i).1.2) /
            ∑' p : {p : ι × ℕ // p.2 < N p.1},
              if X p.1.1 p.1.2 ∈ A then w (X p.1.1 p.1.2) else 0) *
            F (fun i => X (q i).1.1 (q i).1.2) else 0 := by
  rw [integral_pi_poissonCountingMeasure_restrict_eq_tsum N X hA,
    integral_fintype_prod_eq_pow (fun x => w x) (μ := (poissonCountingMeasure N X).restrict A),
    integral_poissonCountingMeasure_restrict_eq_tsum N X hA, ← tsum_div_const]
  refine tsum_congr fun q => ?_
  split_ifs
  · rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ]
    ring
  · simp

end ProbabilityTheory
