/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
public import TauCeti.Probability.Process.EmpiricalMeasure
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Pi.InfinitePi
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.LogLikelihoodRatio
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.TendstoEventuallyMem
import LeanMachineLearning.ForMathlib.Probability.EmpiricalConvergence
import Statlib.ForMathlib.Probability.StrongLaw
import Statlib.Testing.ChangeMeasure

/-!
# The lower bound of Sanov's theorem

If `ν` has finite relative entropy `D` with respect to `μ`, then any events which have probability
bounded below under `ν ^ n` have probability at least `exp (-n (D + ε))` under `μ ^ n`, on an
arbitrary measurable space. Applied to the events that the empirical measure lies in an open set of
probability measures, this is the lower bound of the large deviation principle of Sanov.

## Main results

* `MeasureTheory.eventually_exp_le_measure_of_tendsto_measure_llr_gt`: a lower bound under `μ k`
  for events which are not small under `ν k`, when the log-likelihood ratio is concentrated.
* `ProbabilityTheory.eventually_exp_le_pi_of_klDiv_ne_top`: the case of independent samples.
* `ProbabilityTheory.tendsto_pi_empiricalMeasure_mem_of_mem_nhds`: the empirical measure is close
  to the law of the samples with high probability.
* `ProbabilityTheory.neg_iInf_klDiv_le_liminf_log_pi_empiricalMeasure`: the lower bound of Sanov's
  theorem.

## References

* R. van Handel, *Probability in High Dimension*, Theorem 4.32.
-/

open Filter Finset InformationTheory MeasureTheory
open Real (exp log)
open scoped ENNReal Topology

public section

namespace MeasureTheory

/-- **Change of measure lower bound.** Let `ν k ≪ μ k`, let `s k → ∞` and suppose the
log-likelihood ratio exceeds `s k * c` with `ν k`-probability tending to `0`. If the events `A k`
have `ν k`-probability at least `δ ≠ 0`, then for every `b > c` eventually
`exp (-s k * b) ≤ μ k (A k)`. The events need not be measurable. -/
theorem eventually_exp_le_measure_of_tendsto_measure_llr_gt {κ : Type*} {l : Filter κ}
    {Ω : κ → Type*} [∀ k, MeasurableSpace (Ω k)] {μ ν : ∀ k, Measure (Ω k)}
    [∀ k, SigmaFinite (μ k)] [∀ k, SigmaFinite (ν k)] (hac : ∀ k, ν k ≪ μ k) {s : κ → ℝ}
    (hs : Tendsto s l atTop) {c : ℝ}
    (htail : Tendsto (fun k => ν k {x | s k * c < llr (ν k) (μ k) x}) l (𝓝 0))
    {A : ∀ k, Set (Ω k)} {δ : ℝ≥0∞} (hδ : δ ≠ 0) (hA : ∀ᶠ k in l, δ ≤ ν k (A k)) {b : ℝ}
    (hb : c < b) : ∀ᶠ k in l, ENNReal.ofReal (exp (-(s k * b))) ≤ μ k (A k) := by
  have hr0 : min δ 1 ≠ 0 := (lt_min (pos_iff_ne_zero.2 hδ) one_pos).ne'
  have hrtop : min δ 1 ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _)
  have hlarge : ∀ᶠ k in l, ENNReal.ofReal (exp (-(s k * (b - c)))) ≤ min δ 1 / 2 := by
    have he : Tendsto (fun k => ENNReal.ofReal (exp (-(s k * (b - c))))) l (𝓝 0) := by
      rw [← ENNReal.ofReal_zero]
      exact ENNReal.tendsto_ofReal (Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (hs.atTop_mul_const (sub_pos.2 hb)))
    exact (he.eventually_lt_const (ENNReal.half_pos hr0)).mono fun _ => le_of_lt
  filter_upwards [htail.eventually_lt_const (ENNReal.half_pos hr0), hlarge, hA] with k hk hk' hkA
  have hmain := ProbabilityTheory.measure_sub_le_measure_mul_exp (hac k) (A k) (s k * c)
  have hhalf : min δ 1 / 2 ≤ μ k (A k) * ENNReal.ofReal (exp (s k * c)) := by
    refine le_trans (ENNReal.le_sub_of_add_le_right (ne_top_of_le_ne_top
      (ENNReal.div_ne_top hrtop two_ne_zero) hk.le) ?_) hmain
    refine (add_le_add_right hk.le _).trans ?_
    rw [ENNReal.add_halves]
    exact (min_le_left _ _).trans hkA
  refine (ENNReal.mul_le_mul_iff_left (c := ENNReal.ofReal (exp (s k * c)))
    (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne' ENNReal.ofReal_ne_top).1 ?_
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  refine (le_of_eq ?_).trans (hk'.trans hhalf)
  ring_nf

end MeasureTheory

namespace ProbabilityTheory

variable {X : Type*} [MeasurableSpace X] {μ ν : Measure X} [IsProbabilityMeasure μ]
  [IsProbabilityMeasure ν]

/-- Under `ν ^ n` the log-likelihood ratio exceeds `n c`, for `c` above the relative entropy, with
probability tending to `0`. -/
private lemma tendsto_pi_measure_llr_gt (hac : ν ≪ μ) (hint : Integrable (llr ν μ) ν)
    {c : ℝ} (hc : ∫ x, llr ν μ x ∂ν < c) :
    Tendsto (fun n : ℕ => Measure.pi (fun _ : Fin n => ν)
      {x | n * c < llr (Measure.pi fun _ => ν) (Measure.pi fun _ => μ) x}) atTop (𝓝 0) := by
  set P := Measure.infinitePi fun _ : ℕ => ν
  set D := ∫ x, llr ν μ x ∂ν with hD
  refine (tendsto_add_atTop_iff_nat 1).1 ?_
  have h := ENNReal.tendsto_ofReal
    (tendsto_measureReal_lt_sum_comp_eval hint (sub_pos.2 hc))
  rw [ENNReal.ofReal_zero] at h
  refine h.congr fun m => ?_
  have hr : MeasurePreserving (fun (ω : ℕ → X) (i : Fin (m + 1)) => ω i) P
      (Measure.pi fun _ => ν) :=
    measurePreserving_infinitePi_comp_injective (fun _ => ν) Fin.val_injective
  have hllr := llr_pi fun _ : Fin (m + 1) => hac
  have hsm : MeasurableSet {x : Fin (m + 1) → X | (m + 1 : ℕ) * c < ∑ i, llr ν μ (x i)} :=
    measurableSet_lt measurable_const (Finset.measurable_sum _ fun i _ =>
      (measurable_llr ν μ).comp (measurable_pi_apply i))
  have hset : {x : Fin (m + 1) → X |
        (m + 1 : ℕ) * c < llr (Measure.pi fun _ => ν) (Measure.pi fun _ => μ) x}
      =ᵐ[Measure.pi fun _ => ν] {x | (m + 1 : ℕ) * c < ∑ i, llr ν μ (x i)} := by
    refine eventuallyEqSet_iff.2 (hllr.mono fun x hx => ?_)
    simp only [Set.mem_ofPred_eq, hx]
  rw [ofReal_measureReal, measure_congr hset, ← hr.measure_preimage hsm.nullMeasurableSet]
  congr 1
  ext ω
  simp only [Set.mem_ofPred_eq, Set.preimage_ofPred_eq, ← hD, add_sub_cancel, Nat.cast_add,
    Nat.cast_one, ← Nat.range_succ_eq_Iic, Fin.sum_univ_eq_sum_range fun i => llr ν μ (ω i)]

/-- **Change of measure for independent samples.** Let `ν` have finite relative entropy `D` with
respect to `μ`, and let the events `A k` of `N k → ∞` samples have `ν`-probability at least
`δ ≠ 0`. Then for every `ε > 0` eventually `exp (-N k (D + ε)) ≤ μ ^ N k (A k)`. The events need
not be measurable. -/
theorem eventually_exp_le_pi_of_klDiv_ne_top (h : klDiv ν μ ≠ ∞) {κ : Type*} {l : Filter κ}
    {N : κ → ℕ} (hN : Tendsto N l atTop) {A : ∀ k, Set (Fin (N k) → X)} {δ : ℝ≥0∞} (hδ : δ ≠ 0)
    (hA : ∀ᶠ k in l, δ ≤ Measure.pi (fun _ => ν) (A k)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in l, ENNReal.ofReal (exp (-(N k * ((klDiv ν μ).toReal + ε)))) ≤
      Measure.pi (fun _ => μ) (A k) := by
  obtain ⟨hac, hint⟩ := klDiv_ne_top_iff.1 h
  rw [toReal_klDiv_of_measure_eq hac (by simp)]
  set D := ∫ x, llr ν μ x ∂ν with hD
  exact eventually_exp_le_measure_of_tendsto_measure_llr_gt
    (fun k => Measure.AbsolutelyContinuous.pi' fun _ => hac)
    (tendsto_natCast_atTop_atTop.comp hN) (c := D + ε / 2)
    ((tendsto_pi_measure_llr_gt hac hint (by linarith only [hD, hε])).comp hN) hδ hA
    (by linarith only [hε])

variable [TopologicalSpace X] [OpensMeasurableSpace X] [SecondCountableTopology X]

/-- The empirical measure of `n + 1` independent samples with law `ν` lies in a given
neighbourhood of `ν` with probability tending to `1`. -/
theorem tendsto_pi_empiricalMeasure_mem_of_mem_nhds {ν : ProbabilityMeasure X}
    {O : Set (ProbabilityMeasure X)} (hO : O ∈ 𝓝 ν) :
    Tendsto (fun n : ℕ => Measure.pi (fun _ : Fin (n + 1) => (ν : Measure X))
      {x | TauCeti.Probability.empiricalMeasureOfFintype x ∈ O}) atTop (𝓝 1) := by
  refine tendsto_pi_measure_of_ae_eventually_mem (ν : Measure X) (N := fun n => n + 1) ?_
  filter_upwards [ae_tendsto_empiricalMeasure (ν : Measure X)] with ω hω
  have hO' : O ∈ 𝓝 (ν : Measure X).toProbabilityMeasure := hO
  filter_upwards [hω.eventually_mem hO'] with n hn
  rwa [TauCeti.Probability.empiricalMeasure_eq_empiricalMeasureOfFintype] at hn

/-- **Sanov's theorem, lower bound** (van Handel, Theorem 4.32): for an open set `O` of
probability measures, the probability that the empirical measure of `n + 1` independent samples
of `μ` lies in `O` decays at most at the exponential rate `inf_{ν ∈ O} D(ν ‖ μ)`. The space is any
second-countable space whose open sets are measurable. -/
theorem neg_iInf_klDiv_le_liminf_log_pi_empiricalMeasure {O : Set (ProbabilityMeasure X)}
    (hO : IsOpen O) :
    -((⨅ ν ∈ O, klDiv (ν : Measure X) μ : ℝ≥0∞) : EReal) ≤
      liminf (fun n : ℕ => ((((n : ℝ) + 1)⁻¹ : ℝ) : EReal) * ENNReal.log
        (Measure.pi (fun _ : Fin (n + 1) => μ)
          {x | TauCeti.Probability.empiricalMeasureOfFintype x ∈ O})) atTop := by
  set L := liminf (fun n : ℕ => ((((n : ℝ) + 1)⁻¹ : ℝ) : EReal) * ENNReal.log
    (Measure.pi (fun _ : Fin (n + 1) => μ)
      {x | TauCeti.Probability.empiricalMeasureOfFintype x ∈ O})) atTop with hL
  have key : ∀ ν ∈ O, -L ≤ ((klDiv (ν : Measure X) μ : ℝ≥0∞) : EReal) := by
    intro ν hν
    rcases eq_or_ne (klDiv (ν : Measure X) μ) ∞ with htop | htop
    · simp [htop]
    set D := (klDiv (ν : Measure X) μ).toReal with hD
    have hbound (ε : ℝ) (hε : 0 < ε) : ((-(D + ε) : ℝ) : EReal) ≤ L := by
      refine le_liminf_of_le (h := ?_)
      filter_upwards [eventually_exp_le_pi_of_klDiv_ne_top htop (tendsto_add_atTop_nat 1)
        (δ := 1 / 2) (by norm_num) ((tendsto_pi_empiricalMeasure_mem_of_mem_nhds
          (hO.mem_nhds hν)).eventually_const_le (by norm_num)) hε] with n hn
      have hlog := ENNReal.log_le_log hn
      rw [ENNReal.log_ofReal_of_pos (Real.exp_pos _), Real.log_exp, ← hD] at hlog
      have hn0 : (0 : ℝ) ≤ ((n : ℝ) + 1)⁻¹ := by positivity
      refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_left hlog (EReal.coe_nonneg.2 hn0))
      rw [← EReal.coe_mul]
      congr 1
      push_cast
      field_simp
    have hDL : ((-D : ℝ) : EReal) ≤ L := by
      refine EReal.ge_of_forall_gt_iff_ge.1 fun z hz => ?_
      have hz' : z < -D := EReal.coe_lt_coe_iff.1 hz
      simpa using hbound (-D - z) (sub_pos.2 hz')
    rw [← ENNReal.ofReal_toReal htop, EReal.coe_ennreal_ofReal,
      max_eq_left ENNReal.toReal_nonneg]
    rw [← hD, EReal.neg_le, ← EReal.coe_neg]
    exact hDL
  have h : (-L).toENNReal ≤ ⨅ ν ∈ O, klDiv (ν : Measure X) μ :=
    le_iInf₂ fun ν hν => by simpa using EReal.toENNReal_le_toENNReal (key ν hν)
  rw [EReal.neg_le]
  refine le_trans ?_ (EReal.coe_ennreal_le_coe_ennreal_iff.2 h)
  rw [EReal.coe_toENNReal_eq_max]
  exact le_max_right _ _

end ProbabilityTheory

end
