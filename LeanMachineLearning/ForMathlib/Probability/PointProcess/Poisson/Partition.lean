/-
Copyright (c) 2026 LML contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.PointProcess.Poisson.AlmostSurePoints
public import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.RestrictPartition

/-!
# Poisson processes: conditional i.i.d. structure on a partition (Panchenko, Theorem 2.4)

For a measurable partition `S = ⊔ₘ Aₘ` with `0 < μ(Aₘ) < ∞`, the book states that, given the
counts `(M(Aₘ))ₘ`, the points of `M` in `Aₘ` form an i.i.d. sample of that size from
`μ[|Aₘ] = μ(· ∩ Aₘ)/μ(Aₘ)`, independently over `m`. We state this without ordering the atoms
of `M`, as an equality in law for the pair (counts, restrictions `M|Aₘ`) with an explicit model:
independent blocks `(Nₘ, (Zₘₗ)ₗ) ~ Po(μ(Aₘ)) ⊗ μ[|Aₘ]^{⊗ℕ}`, the counts being `Nₘ` and the
restrictions being the sample counting measures `∑_{l<Nₘ} δ_{Zₘₗ}`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace ProbabilityTheory

variable {ι S Ω : Type*} [Countable ι] [Nonempty ι] [MeasurableSpace S] [MeasurableSpace Ω]

/-- **Equivalence Theorem 2.4, conditional i.i.d. form.** Let `M` be the counting measure of
independent Poisson blocks with intensity `μ`, and let `(Aₘ)` be a measurable partition of `S`
into sets of finite `μ`-mass. Then there are independent blocks `(Nₘ, (Zₘₗ)ₗ)` with law
`Po(μ(Aₘ)) ⊗ νₘ^{⊗ℕ}`, where `νₘ = μ[|Aₘ] = μ(· ∩ Aₘ)/μ(Aₘ)` whenever `μ(Aₘ) ≠ 0` (a cell of
mass zero has an empty block almost surely, so its sample law is an arbitrary probability measure),
such that the pair `((M(Aₘ))ₘ, (M|Aₘ)ₘ)` has the same law as `((Nₘ)ₘ, (∑_{l<Nₘ} δ_{Zₘₗ})ₘ)`.
In particular, conditionally on the counts, the restriction of `M` to `Aₘ` is the counting measure
of an i.i.d. sample of size `M(Aₘ)` from `μ[|Aₘ]`, independently over `m`. -/
theorem exists_identDistrib_restrict_poissonCountingMeasure {P : Measure Ω}
    (ν : ι → Measure S) [∀ n, IsProbabilityMeasure (ν n)]
    (r : ι → ℝ≥0) {B : ι → Ω → ℕ × (ℕ → S)}
    (hB : iIndepFun B P)
    (hlaw : ∀ n, HasLaw (B n) (Po(r n).prod (Measure.infinitePi fun _ : ℕ => ν n)) P)
    {μ : Measure S} (hμ : μ = Measure.sum fun n => (r n : ℝ≥0∞) • ν n)
    {M : Ω → Measure S}
    (hM : ∀ ω, M ω = poissonCountingMeasure (fun n => (B n ω).1) (fun n l => (B n ω).2 l))
    {A : ℕ → Set S} (hA : ∀ m, MeasurableSet (A m))
    (hdisj : Pairwise (Function.onFun Disjoint A)) (hcover : ⋃ m, A m = Set.univ)
    (hfin : ∀ m, μ (A m) ≠ ∞) :
    ∃ (ν' : ℕ → Measure S) (P' : Measure (ℕ → ℕ × (ℕ → S))),
      (∀ m, IsProbabilityMeasure (ν' m)) ∧ (∀ m, μ (A m) ≠ 0 → ν' m = μ[|A m]) ∧
      IsProbabilityMeasure P' ∧ iIndepFun (fun m (q : ℕ → ℕ × (ℕ → S)) => q m) P' ∧
      (∀ m, HasLaw (fun q : ℕ → ℕ × (ℕ → S) => q m)
        (Po((μ (A m)).toNNReal).prod (Measure.infinitePi fun _ : ℕ => ν' m)) P') ∧
      IdentDistrib (fun ω => (fun m => M ω (A m), fun m => (M ω).restrict (A m)))
        (fun q : ℕ → ℕ × (ℕ → S) => (fun m => (((q m).1 : ℕ) : ℝ≥0∞),
          fun m => ∑ l ∈ Finset.range (q m).1, Measure.dirac ((q m).2 l))) P P' := by
  obtain rfl : M = fun ω => poissonCountingMeasure
    (fun n => (B n ω).1) (fun n l => (B n ω).2 l) := funext hM
  obtain ⟨ν', hprob, hcond, hint⟩ :=
    exists_probabilityMeasure_family_sum_smul_eq μ hA hdisj hcover hfin (ν (Classical.arbitrary ι))
  obtain ⟨P', hP', hm', hi', hl'⟩ := exists_poissonBlocks ν' (fun m => (μ (A m)).toNNReal)
  have hid := identDistrib_poissonCountingMeasure_of_intensity_eq ν r ν'
    (fun m => (μ (A m)).toNNReal) hB hlaw hi' hl' (hμ.symm.trans hint.symm)
  let Φ : Measure S → (ℕ → ℝ≥0∞) × (ℕ → Measure S) := fun m =>
    (fun k => m (A k), fun k => m.restrict (A k))
  have hΦ : Measurable Φ := Measurable.prodMk
    (measurable_pi_iff.2 fun k => Measure.measurable_coe (hA k))
    (measurable_pi_iff.2 fun k => Measure.measurable_restrict (hA k))
  have hsupp : ∀ᵐ q ∂P', ∀ m, ∀ l < (q m).1, (q m).2 l ∈ A m := ae_all_iff.2 fun m => by
    have hp : ∀ᵐ s ∂Measure.sum fun _ : Unit => ((μ (A m)).toNNReal : ℝ≥0∞) • ν' m, s ∈ A m :=
      Measure.ae_sum_iff.2 fun _ => by
        rcases eq_or_ne (μ (A m)) 0 with h | h
        · simp [h]
        · rw [hcond m h]
          exact Measure.ae_smul_measure (ae_cond_mem (hA m)) _
    exact (ae_forall_poissonBlocks (B := fun _ (q : ℕ → ℕ × (ℕ → S)) => q m)
      (fun _ => hl' m) hp).mono fun q hq l hl => hq ⟨((), l), hl⟩
  refine ⟨ν', P', hprob, hcond, hP', hi', hl', ?_⟩
  refine (hid.comp hΦ).trans (IdentDistrib.of_ae_eq
    ((hΦ.comp (measurable_poissonCountingMeasure_comp hm')).aemeasurable) ?_)
  filter_upwards [hsupp] with q hq
  refine Prod.ext (funext fun m => ?_) (funext fun m => ?_)
  · exact poissonCountingMeasure_partition_apply _ _ A hdisj (fun n l hl => hq n l hl) hA m
  · exact poissonCountingMeasure_restrict_partition _ _ A hdisj (fun n l hl => hq n l hl) hA m

/-- **Poisson blocks with a prescribed s-finite intensity.** Every s-finite measure `μ` on a
nonempty space is `∑ₙ rₙ νₙ` for probability measures `νₙ` and weights `rₙ ∈ ℝ≥0`; with
`exists_poissonBlocks` this gives a Poisson process with intensity `μ`. The s-finite measures are
the largest possible class, since every such sum is s-finite. -/
theorem exists_probabilityMeasure_sum_smul_eq [Nonempty S] (μ : Measure S) [SFinite μ] :
    ∃ (ν : ℕ → Measure S) (r : ℕ → ℝ≥0), (∀ n, IsProbabilityMeasure (ν n)) ∧
      μ = Measure.sum fun n => (r n : ℝ≥0∞) • ν n := by
  have h (m : Measure S) [IsFiniteMeasure m] :
      ∃ ν : Measure S, IsProbabilityMeasure ν ∧ m = ((m Set.univ).toNNReal : ℝ≥0∞) • ν := by
    rcases eq_zero_or_neZero m with rfl | _
    · exact ⟨Measure.dirac (Classical.arbitrary S), inferInstance, by simp⟩
    · refine ⟨(m Set.univ)⁻¹ • m, inferInstance, ?_⟩
      rw [ENNReal.coe_toNNReal (measure_ne_top m _), smul_smul,
        ENNReal.mul_inv_cancel (NeZero.ne _) (measure_ne_top m _), one_smul]
  choose ν hν hμ using fun n => h (sfiniteSeq μ n)
  exact ⟨ν, _, hν, (sum_sfiniteSeq μ).symm.trans (congrArg Measure.sum (funext hμ))⟩

end ProbabilityTheory
