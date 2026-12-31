/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import TauCeti.Probability.Process.EmpiricalMeasure
import TauCeti.InformationTheory.KullbackLeibler.Variational
import LeanMachineLearning.ForMathlib.Probability.Concentration.ProductChernoff

/-!
# The upper bound of Sanov's theorem

Let `C` be a compact set of probability measures, and let `a` be smaller than the relative entropy
`D(ν ‖ μ)` of every `ν ∈ C`. Then the empirical measure of `n` independent samples of `μ` lies in
`C` with probability at most `N * exp (-n a)`, where `N` does not depend on `n`. This is the upper
bound in Sanov's theorem, with an explicit form of the error.

By the variational formula of Donsker and Varadhan, every `ν ∈ C` has a neighbourhood
`{ρ | s < ∫ f dρ}`, with `f` bounded and continuous, whose probability is at most `exp (-n a)` by
the exponential Chebyshev inequality. Finitely many of them cover `C`.

## Main results

* `ProbabilityTheory.exists_forall_pi_empiricalMeasure_mem_le`: the bound for every sample size.
* `ProbabilityTheory.limsup_log_pi_empiricalMeasure_le_neg_iInf_klDiv`: the upper bound of Sanov's
  theorem.

## References

* R. van Handel, *Probability in High Dimension*, Problem 4.12.
-/

open Filter InformationTheory MeasureTheory
open Real (exp log)
open scoped BoundedContinuousFunction ENNReal Topology

public section

namespace ProbabilityTheory

variable {X : Type*} [MeasurableSpace X] [TopologicalSpace X] {μ : Measure X}
  [IsProbabilityMeasure μ]

/-- The exponential Chebyshev inequality for the empirical mean of a bounded continuous function. -/
private lemma pi_lt_integral_empiricalMeasure_le [BorelSpace X] (f : X →ᵇ ℝ) (a : ℝ) {ι : Type*}
    [Fintype ι] [Nonempty ι] :
    Measure.pi (fun _ : ι => μ) {x | a + log (∫ y, exp (f y) ∂μ) <
      ∫ y, f y ∂(TauCeti.Probability.empiricalMeasureOfFintype x : Measure X)} ≤
      ENNReal.ofReal (exp (-(Fintype.card ι * a))) := by
  have hint : Integrable (fun y => exp (f y)) μ :=
    .of_mem_Icc 0 (exp ‖f‖) f.continuous.measurable.exp.aemeasurable (.of_forall fun x =>
      ⟨(Real.exp_pos _).le, Real.exp_le_exp.2 ((Real.le_norm_self _).trans (f.norm_coe_le_norm x))⟩)
  have hpos : 0 < ∫ y, exp (f y) ∂μ := integral_exp_pos hint
  have hcard : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 Fintype.card_pos
  set s := a + log (∫ y, exp (f y) ∂μ) with hs
  have h := measureReal_le_sum_le_exp_neg_mul_pow (μ := fun _ : ι => μ) (f := fun _ => f)
    (I := Finset.univ) (fun _ _ => hint) (fun _ _ => le_rfl) (Fintype.card ι * s)
  have hbound : exp (-(Fintype.card ι * s)) * (∫ y, exp (f y) ∂μ) ^ (Finset.univ : Finset ι).card =
      exp (-(Fintype.card ι * a)) := by
    rw [Finset.card_univ, ← Real.exp_log (pow_pos hpos _), Real.log_pow, ← Real.exp_add]
    congr 1
    ring
  rw [hbound] at h
  refine (measure_mono fun x hx => ?_).trans
    ((ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (Real.exp_pos _).le).2 h)
  have hx' : s < ∫ y, f y ∂(TauCeti.Probability.empiricalMeasureOfFintype x : Measure X) := hx
  rw [TauCeti.Probability.integral_empiricalMeasureOfFintype
    f.continuous.measurable.stronglyMeasurable, smul_eq_mul, lt_inv_mul_iff₀ hcard] at hx'
  exact hx'.le

variable [TopologicalSpace.PseudoMetrizableSpace X] [BorelSpace X]

/-- **Sanov's theorem, upper bound for every sample size**: if `C` is a compact set of probability
measures and `a < D(ν ‖ μ)` for every `ν ∈ C`, then the empirical measure of `n` independent samples
of `μ` lies in `C` with probability at most `N * exp (-(n * a))`, with `N` independent of `n`. -/
theorem exists_forall_pi_empiricalMeasure_mem_le {C : Set (ProbabilityMeasure X)}
    (hC : IsCompact C) {a : ℝ} (ha : ∀ ν ∈ C, (a : EReal) < klDiv (ν : Measure X) μ) :
    ∃ N : ℕ, ∀ (ι : Type*) [Fintype ι] [Nonempty ι], Measure.pi (fun _ : ι => μ)
      {x | TauCeti.Probability.empiricalMeasureOfFintype x ∈ C} ≤
        N * ENNReal.ofReal (exp (-(Fintype.card ι * a))) := by
  have hf (ν : ProbabilityMeasure X) (hν : ν ∈ C) : ∃ f : X →ᵇ ℝ,
      a + log (∫ y, exp (f y) ∂μ) < ∫ y, f y ∂(ν : Measure X) := by
    rcases lt_or_ge a 0 with h0 | h0
    · exact ⟨0, by simpa using h0⟩
    have h := ha ν hν
    rw [← max_eq_left h0, ← EReal.coe_ennreal_ofReal, EReal.coe_ennreal_lt_coe_ennreal_iff,
      TauCeti.klDiv_eq_iSup_boundedContinuousFunction_integral_sub_log_integral_exp] at h
    obtain ⟨f, hf⟩ := lt_iSup_iff.1 h
    exact ⟨f, lt_sub_iff_add_lt.1 (ENNReal.ofReal_lt_ofReal_iff'.1 hf).1⟩
  choose! f hf using hf
  let U (ν : ProbabilityMeasure X) : Set (ProbabilityMeasure X) :=
    {ρ | a + log (∫ y, exp (f ν y) ∂μ) < ∫ y, f ν y ∂(ρ : Measure X)}
  have hU (ν : ProbabilityMeasure X) : IsOpen (U ν) :=
    isOpen_lt continuous_const (ProbabilityMeasure.continuous_integral _)
  obtain ⟨t, -, htC⟩ := hC.elim_nhds_subcover U fun ν hν => (hU ν).mem_nhds (hf ν hν)
  refine ⟨t.card, fun ι _ _ => ?_⟩
  calc Measure.pi (fun _ : ι => μ) {x | TauCeti.Probability.empiricalMeasureOfFintype x ∈ C}
      ≤ Measure.pi (fun _ : ι => μ)
          (⋃ ν ∈ t, {x | TauCeti.Probability.empiricalMeasureOfFintype x ∈ U ν}) :=
        measure_mono fun x hx => by simpa using htC hx
    _ ≤ ∑ ν ∈ t, Measure.pi (fun _ : ι => μ)
          {x | TauCeti.Probability.empiricalMeasureOfFintype x ∈ U ν} :=
        measure_biUnion_finset_le _ _
    _ ≤ ∑ _ν ∈ t, ENNReal.ofReal (exp (-(Fintype.card ι * a))) :=
        Finset.sum_le_sum fun ν _ => pi_lt_integral_empiricalMeasure_le (f ν) a
    _ = t.card * ENNReal.ofReal (exp (-(Fintype.card ι * a))) := by
        rw [Finset.sum_const, nsmul_eq_mul]

/-- **Sanov's theorem, upper bound** (van Handel, Problem 4.12): for a compact set `C` of
probability measures, the probability that the empirical measure of `n + 1` independent samples of
`μ` lies in `C` decays at least at the exponential rate `inf_{ν ∈ C} D(ν ‖ μ)`. -/
theorem limsup_log_pi_empiricalMeasure_le_neg_iInf_klDiv {C : Set (ProbabilityMeasure X)}
    (hC : IsCompact C) :
    limsup (fun n : ℕ => ((((n : ℝ) + 1)⁻¹ : ℝ) : EReal) * ENNReal.log
        (Measure.pi (fun _ : Fin (n + 1) => μ)
          {x | TauCeti.Probability.empiricalMeasureOfFintype x ∈ C})) atTop ≤
      -((⨅ ν ∈ C, klDiv (ν : Measure X) μ : ℝ≥0∞) : EReal) := by
  refine EReal.le_of_forall_lt_iff_le.1 fun z hz => ?_
  obtain ⟨a, rfl⟩ : ∃ a : ℝ, z = -a := ⟨-z, (neg_neg z).symm⟩
  rw [EReal.coe_neg, EReal.neg_lt_neg_iff] at hz
  have ha' (ν : ProbabilityMeasure X) (hν : ν ∈ C) : (a : EReal) < klDiv (ν : Measure X) μ :=
    hz.trans_le (EReal.coe_ennreal_le_coe_ennreal_iff.2 (iInf₂_le ν hν))
  obtain ⟨N, hN⟩ := exists_forall_pi_empiricalMeasure_mem_le hC ha'
  have hlim : Tendsto (fun n : ℕ => (((n : ℝ) + 1)⁻¹ * log (N + 1) - a : ℝ)) atTop (𝓝 (-a)) := by
    have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const (log (N + 1))
    simpa using h.sub_const a
  refine (limsup_le_limsup (.of_forall fun n => ?_)).trans
    (((continuous_coe_real_ereal.tendsto _).comp hlim).limsup_eq.le)
  have h1 : Measure.pi (fun _ : Fin (n + 1) => μ)
      {x | TauCeti.Probability.empiricalMeasureOfFintype x ∈ C} ≤
        ENNReal.ofReal ((N + 1) * exp (-((n + 1) * a))) := by
    refine (hN (Fin (n + 1))).trans ?_
    rw [ENNReal.ofReal_mul (by positivity), Fintype.card_fin, Nat.cast_add_one]
    refine mul_le_mul_left ?_ _
    rw [← ENNReal.ofReal_natCast]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have hlog := ENNReal.log_le_log h1
  rw [ENNReal.log_ofReal_of_pos (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_exp] at hlog
  have hn0 : (0 : ℝ) ≤ ((n : ℝ) + 1)⁻¹ := by positivity
  refine (mul_le_mul_of_nonneg_left hlog (EReal.coe_nonneg.2 hn0)).trans_eq ?_
  rw [← EReal.coe_mul, Function.comp_apply]
  congr 1
  field_simp
  ring

end ProbabilityTheory

end
