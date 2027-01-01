/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.PosLog
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Probability.UniformOn
public import TauCeti.Combinatorics.SetFamily.VCDimSet
import LeanMachineLearning.ForMathlib.Combinatorics.SmallSetsCovering
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Moment.SqrtCauchySchwarz
import LeanMachineLearning.ForMathlib.Probability.Distributions.Poisson.CompoundSupremumVariance
import LeanMachineLearning.ForMathlib.Probability.Distributions.Poisson.Moments
import LeanMachineLearning.ForMathlib.Probability.ExchangeableMixture
import LeanMachineLearning.ForMathlib.Probability.Moments.CombinatorialUniformLaw
import LeanMachineLearning.ForMathlib.Probability.Moments.PaleyZygmund
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.Probability.Moments.Variance

/-!
# The supremum of the Kac process over a VC class

Observe a Poisson number `N` of independent points of law `μ`. For a class of sets let `Z` be the
supremum over the class of the number of points in `A` minus `N μ(A)`. If the sets have probability
at most `σ²` and the class has VC dimension at most `d`, then the variance of `Z` is at most
`r σ² + 72 σ √(Q r) + 1296 Q`, where `r` is the mean of `N` and `Q` is of the order
`(d + 1) (1 + log⁺ σ⁻¹)`. The last summand does not tend to `0` with `σ`, and a counterexample
shows that it cannot be replaced by a multiple of `σ² Q`.

## Main results

* `ProbabilityTheory.integral_iSup_sum_range_le_integral`: the mean of the supremum for a random
  number of terms from the means for fixed numbers.
* `ProbabilityTheory.memLp_and_variance_iSup_sum_range_indicator_sub_le`: the bound by the mean of
  `Z`, for any countable class.
* `ProbabilityTheory.variance_iSup_sum_range_indicator_sub_le_of_vcDimSet_le`: the bound for a VC
  class.
* `ProbabilityTheory.exists_lt_variance_iSup_sum_range_indicator_sub`: the counterexample.

## References

* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities*, Oxford University Press
  (2013), Exercise 13.37.
-/

public section

open Finset MeasureTheory Real TauCeti.Probability
open scoped NNReal

namespace ProbabilityTheory

variable {X : Type*} [MeasurableSpace X]

/-- The mean of the supremum of the sums of a random number of terms is at most the mean of any
bound for the mean largest absolute values of the sums of a fixed number of terms. -/
theorem integral_iSup_sum_range_le_integral {T : Type*} [Countable T] [Nonempty T]
    (ν : Measure X) [IsProbabilityMeasure ν] {f : T → X → ℝ} (hf : ∀ t, Measurable (f t)) {b : ℝ}
    (hb : ∀ t x, |f t x| ≤ b) {ρ : Measure ℕ} [IsFiniteMeasure ρ]
    (hi : Integrable (fun p : ℕ × (ℕ → X) ↦ ⨆ t, ∑ j ∈ range p.1, f t (p.2 j))
      (ρ.prod (Measure.infinitePi fun _ : ℕ ↦ ν))) {G : ℕ → ℝ} (hGi : Integrable G ρ)
    (hG : ∀ k, ∫ z : Fin k → X, ⨆ t, |∑ j, f t (z j)| ∂Measure.pi (fun _ : Fin k ↦ ν) ≤ G k) :
    ∫ p : ℕ × (ℕ → X), ⨆ t, ∑ j ∈ range p.1, f t (p.2 j)
      ∂ρ.prod (Measure.infinitePi fun _ : ℕ ↦ ν) ≤ ∫ k, G k ∂ρ := by
  rw [integral_prod _ hi]
  refine integral_mono hi.integral_prod_left hGi fun k ↦ le_trans ?_ (hG k)
  have hsum (t : T) : Measurable fun z : Fin k → X ↦ ∑ j, f t (z j) :=
    Finset.measurable_sum _ fun j _ ↦ (hf t).comp (measurable_pi_apply j)
  have hk (z : Fin k → X) (t : T) : |∑ j, f t (z j)| ≤ k * b :=
    (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun j _ ↦ hb t (z j)).trans_eq (by simp))
  have hle (z : Fin k → X) : |⨆ t, ∑ j, f t (z j)| ≤ ⨆ t, |∑ j, f t (z j)| := by
    have h1 := le_ciSup (f := fun t ↦ |∑ j, f t (z j)|) ⟨_, Set.forall_mem_range.2 (hk z)⟩
    have h2 := le_ciSup (f := fun t ↦ ∑ j, f t (z j))
      ⟨_, Set.forall_mem_range.2 fun t ↦ (le_abs_self _).trans (hk z t)⟩
    obtain ⟨t⟩ := ‹Nonempty T›
    exact abs_le.2 ⟨(neg_le_neg (h1 t)).trans ((neg_abs_le _).trans (h2 t)),
      ciSup_le fun t ↦ (le_abs_self _).trans (h1 t)⟩
  have hp := Measure.measurePreserving_prefixMap ν k
  have hmap : ∫ x : ℕ → X, ⨆ t, ∑ j ∈ range k, f t (x j) ∂Measure.infinitePi (fun _ : ℕ ↦ ν) =
      ∫ z, ⨆ t, ∑ j, f t (z j) ∂Measure.pi (fun _ : Fin k ↦ ν) := by
    rw [← hp.map_eq, integral_map hp.measurable.aemeasurable
      (Measurable.iSup hsum).aestronglyMeasurable]
    simp only [sum_range]
  refine hmap.trans_le (integral_mono (.of_bound (Measurable.iSup hsum).aestronglyMeasurable (k * b)
    (.of_forall fun z ↦ (hle z).trans (ciSup_le (hk z))))
      (.of_bound (Measurable.iSup fun t ↦ (hsum t).norm).aestronglyMeasurable (k * b)
        (.of_forall fun z ↦ ?_)) fun z ↦ (le_abs_self _).trans (hle z))
  rw [Real.norm_of_nonneg ((abs_nonneg _).trans (hle z))]
  exact ciSup_le (hk z)

/-- The indicator of a set minus its probability is at most `1`. -/
private theorem abs_indicator_sub_le_one (μ : Measure X) [IsProbabilityMeasure μ] (A : Set X)
    (x : X) : |A.indicator (1 : X → ℝ) x - μ.real A| ≤ 1 := by
  simpa using abs_average_indicator_sub_le_one μ A (fun _ : Unit ↦ x)

/-- **Variance of the Kac process over a class of sets**: for a countable class of measurable sets
with probability at most `p`, a number `N ~ Po(r)` of independent points and the supremum `Z` of the
deviations of the counts from `N μ(A)`, the variance of `Z` is at most `r p + 2 𝔼 Z`. -/
theorem memLp_and_variance_iSup_sum_range_indicator_sub_le (μ : Measure X) [IsProbabilityMeasure μ]
    {C : Set (Set X)} (hC : C.Countable) (hne : C.Nonempty) (hm : ∀ A ∈ C, MeasurableSet A) {p : ℝ}
    (h : ∀ A ∈ C, μ.real A ≤ p) (r : ℝ≥0) :
    MemLp (fun q : ℕ × (ℕ → X) ↦ ⨆ A : C, ∑ j ∈ range q.1, (A.val.indicator 1 (q.2 j) -
        μ.real A.val)) 2 ((poissonMeasure r).prod (Measure.infinitePi fun _ : ℕ ↦ μ)) ∧
      Var[fun q : ℕ × (ℕ → X) ↦ ⨆ A : C, ∑ j ∈ range q.1, (A.val.indicator 1 (q.2 j) -
          μ.real A.val); (poissonMeasure r).prod (Measure.infinitePi fun _ : ℕ ↦ μ)] ≤
        r * p + 2 * ∫ q : ℕ × (ℕ → X), ⨆ A : C, ∑ j ∈ range q.1, (A.val.indicator 1 (q.2 j) -
          μ.real A.val) ∂(poissonMeasure r).prod (Measure.infinitePi fun _ : ℕ ↦ μ) := by
  have : Countable C := hC.to_subtype
  have : Nonempty C := hne.to_subtype
  have hmean (A : C) : ∫ x, A.val.indicator (1 : X → ℝ) x ∂μ = μ.real A.val :=
    integral_indicator_one (hm _ A.property)
  have hind (A : C) : Measurable (A.val.indicator (1 : X → ℝ)) :=
    measurable_one.indicator (hm _ A.property)
  have key := memLp_and_variance_iSup_sum_range_le (ν := μ) (b := 1) (σ2 := p)
    (f := fun (A : C) x ↦ A.val.indicator (1 : X → ℝ) x - μ.real A.val)
    (fun A ↦ (hind A).sub_const _) (fun A ↦ .of_forall (abs_indicator_sub_le_one μ A.val))
    (fun A ↦ by
      have hi : Integrable (A.val.indicator (1 : X → ℝ)) μ :=
        (integrable_const 1).indicator (hm _ A.property)
      rw [integral_sub hi (integrable_const _), hmean]
      simp)
    (fun A ↦ by
      have h1 := variance_eq_integral (μ := μ) (hind A).aemeasurable
      rw [hmean, TauCeti.variance_indicator_one (hm _ A.property)] at h1
      rw [← h1]
      linarith [h _ A.property, mul_self_nonneg (μ.real A.val)]) r
  simpa only [mul_one] using key

/-- **Variance of the Kac process over a VC class** (Boucheron, Lugosi and Massart, Exercise 13.37,
corrected): for a countable class of measurable sets of VC dimension at most `d` and probability at
most `σ²`, let `Q = 60 (d + 1) (5 / 2 + log⁺ σ⁻¹)`, and let `N ~ Po(r)` be independent of the
independent points `x j`. The variance of the supremum over the class of the deviations of the
counts from `N μ(A)` is at most `r σ² + 72 σ √(Q r) + 1296 Q`. -/
theorem variance_iSup_sum_range_indicator_sub_le_of_vcDimSet_le (μ : Measure X)
    [IsProbabilityMeasure μ] {C : Set (Set X)} (hC : C.Countable) (hne : C.Nonempty)
    (hm : ∀ A ∈ C, MeasurableSet A) {d : ℕ} (hvc : C.vcDimSet ≤ d) {σ : ℝ} (hσ : 0 < σ)
    (h : ∀ A ∈ C, μ.real A ≤ σ ^ 2) (r : ℝ≥0) :
    Var[fun p : ℕ × (ℕ → X) ↦ ⨆ A : C, ∑ j ∈ range p.1, (A.val.indicator 1 (p.2 j) -
        μ.real A.val); (poissonMeasure r).prod (Measure.infinitePi fun _ : ℕ ↦ μ)] ≤
      r * σ ^ 2 + 72 * σ * √(60 * (d + 1) * (5 / 2 + log⁺ σ⁻¹)) * √r +
        1296 * (60 * (d + 1) * (5 / 2 + log⁺ σ⁻¹)) := by
  have : Countable C := hC.to_subtype
  have : Nonempty C := hne.to_subtype
  obtain ⟨hL, hV⟩ := memLp_and_variance_iSup_sum_range_indicator_sub_le μ hC hne hm h r
  set Q := 60 * (d + 1) * (5 / 2 + log⁺ σ⁻¹)
  have hN := (memLp_natCast_poissonMeasure r).integrable one_le_two
  have hN0 : 0 ≤ᵐ[poissonMeasure r] fun k : ℕ ↦ (k : ℝ) := .of_forall fun k ↦ Nat.cast_nonneg k
  have hNs : Integrable (fun k : ℕ ↦ √(k : ℝ)) (poissonMeasure r) :=
    (memLp_two_sqrt_of_integrable hN hN0).integrable one_le_two
  have hsqrt := integral_sqrt_le_sqrt_integral_of_integrable hN hN0
  rw [integral_natCast_poissonMeasure] at hsqrt
  have hmean := integral_iSup_sum_range_le_integral μ
    (f := fun (A : C) x ↦ A.val.indicator (1 : X → ℝ) x - μ.real A.val)
    (fun A ↦ (measurable_one.indicator (hm _ A.property)).sub_const _)
    (fun A ↦ abs_indicator_sub_le_one μ A.val) (hL.integrable one_le_two)
    (G := fun k ↦ 36 * σ * √Q * √k + 648 * Q)
    ((hNs.const_mul (36 * σ * √Q)).add (integrable_const (648 * Q)))
    fun k ↦ by
      have h1 := integral_iSup_abs_sum_indicator_sub_le_of_measureReal_le_sq (ι := Fin k) μ hC hne
        hm hvc hσ h
      rwa [Fintype.card_fin] at h1
  rw [integral_add (hNs.const_mul _) (integrable_const _), integral_const_mul, integral_const,
    probReal_univ, one_smul] at hmean
  have h1 := mul_le_mul_of_nonneg_left hsqrt (by positivity : 0 ≤ 36 * σ * √Q)
  linarith

section Counterexample

/-- The bound of the book for one expected point and VC dimension `1` tends to `0` with `σ`. -/
private theorem tendsto_mul_log_exp_one_div (κ : ℝ) :
    Filter.Tendsto (fun s : ℝ ↦ s ^ 2 + κ * s * √(log (exp 1 / s)) +
      κ * s ^ 2 * log (exp 1 / s)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have h0 : Filter.Tendsto (fun s : ℝ ↦ s ^ 2) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have h : Filter.Tendsto (fun s : ℝ ↦ s ^ 2) (nhds 0) (nhds (0 ^ 2)) :=
      (continuous_pow 2).tendsto 0
    simpa using h.mono_left nhdsWithin_le_nhds
  have h1 : Filter.Tendsto (fun s : ℝ ↦ s ^ 2 * log (exp 1 / s)) (nhdsWithin 0 (Set.Ioi 0))
      (nhds 0) := by
    have h := h0.sub (tendsto_log_mul_rpow_nhdsGT_zero (r := 2) two_pos)
    rw [sub_zero] at h
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    rw [log_div (exp_pos 1).ne' (ne_of_gt hs), log_exp, rpow_two]
    ring
  have h2 := (h0.add ((h1.sqrt).const_mul κ)).add (h1.const_mul κ)
  simp only [sqrt_zero, mul_zero, add_zero] at h2
  refine h2.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  rw [sqrt_mul (sq_nonneg s), sqrt_sq (le_of_lt hs)]
  ring

/-- The mean of the indicator of at least one observation, minus a multiple of the number of
observations, for one expected observation. -/
private theorem integrable_and_integral_one_sub_indicator_sub_poissonMeasure (c : ℝ) :
    Integrable (fun k : ℕ ↦ 1 - ({0} : Set ℕ).indicator 1 k - c * k) (poissonMeasure 1) ∧
      ∫ k : ℕ, (1 - ({0} : Set ℕ).indicator 1 k - c * k) ∂poissonMeasure 1 = 1 - exp (-1) - c := by
  have hN := ((memLp_natCast_poissonMeasure 1).integrable one_le_two).const_mul c
  have h0 : Integrable (({0} : Set ℕ).indicator (1 : ℕ → ℝ)) (poissonMeasure 1) :=
    (integrable_const 1).indicator .of_discrete
  have h1 : Integrable (fun k : ℕ ↦ 1 - ({0} : Set ℕ).indicator (1 : ℕ → ℝ) k)
    (poissonMeasure 1) := (integrable_const 1).sub h0
  refine ⟨h1.sub hN, ?_⟩
  rw [integral_sub h1 hN, integral_sub (integrable_const _) h0, integral_indicator_one .of_discrete]
  rw [integral_const_mul, integral_natCast_poissonMeasure]
  simp [poissonMeasure_real_singleton_zero]

/-- With at least one observation the supremum over the sets with at most one point is at least
`1 - N / m`. -/
private theorem one_sub_indicator_sub_le_iSup_sum_range {m : ℕ} (p : ℕ × (ℕ → Fin m)) :
    let μ := uniformOn (Set.univ : Set (Fin m))
    1 - ({0} : Set ℕ).indicator 1 p.1 - (m : ℝ)⁻¹ * p.1 ≤
      ⨆ A : {s : Set (Fin m) | s.encard ≤ (1 : ℕ)},
        ∑ j ∈ range p.1, (A.val.indicator 1 (p.2 j) - μ.real A.val) := by
  intro μ
  obtain ⟨k, x⟩ := p
  have hμ : μ.real {x 0} = (m : ℝ)⁻¹ := by
    rw [measureReal_def, uniformOn_univ]
    simp
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  refine le_trans ?_ (le_ciSup (f := fun A : {s : Set (Fin m) | s.encard ≤ (1 : ℕ)} ↦
    ∑ j ∈ range k, (A.val.indicator (1 : Fin m → ℝ) (x j) - μ.real A.val))
    (Set.finite_range _).bddAbove ⟨{x 0}, by simp⟩)
  have h1 := single_le_sum (f := fun j ↦ ({x 0} : Set (Fin m)).indicator (1 : Fin m → ℝ) (x j))
    (fun j _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _) (mem_range.2 hk)
  simp only [Set.mem_singleton_iff, Set.indicator_of_mem, Pi.one_apply] at h1
  simp only [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, hμ]
  rw [Set.indicator_of_notMem (by simpa using hk.ne')]
  linarith

/-- For at least `8` equally likely points and one expected observation, the supremum over the sets
with at most one point has a variance above a fixed number. -/
private theorem lt_variance_iSup_sum_range_indicator_sub {m : ℕ} (hm : 8 ≤ m) :
    let μ := uniformOn (Set.univ : Set (Fin m))
    9 / 100 < Var[fun p : ℕ × (ℕ → Fin m) ↦ ⨆ A : {s : Set (Fin m) | s.encard ≤ (1 : ℕ)},
      ∑ j ∈ range p.1, (A.val.indicator 1 (p.2 j) - μ.real A.val);
      (poissonMeasure 1).prod (Measure.infinitePi fun _ : ℕ ↦ μ)] := by
  intro μ
  have : Nonempty (Fin m) := ⟨⟨0, by lia⟩⟩
  set P := (poissonMeasure 1).prod (Measure.infinitePi fun _ : ℕ ↦ μ)
  obtain ⟨hLZ, -⟩ := memLp_and_variance_iSup_sum_range_indicator_sub_le μ
    (Set.to_countable {s : Set (Fin m) | s.encard ≤ (1 : ℕ)}) ⟨∅, by simp⟩ (fun _ _ ↦ .of_discrete)
    (fun _ _ ↦ measureReal_le_one) 1
  have hp0 : P.real {p | p.1 = 0} = exp (-1) := by
    have h : {p : ℕ × (ℕ → Fin m) | p.1 = 0} = {0} ×ˢ Set.univ := by ext; simp
    rw [h, measureReal_def, Measure.prod_prod, measure_univ, mul_one, ← measureReal_def]
    simp [poissonMeasure_real_singleton_zero]
  have hzero : exp (-1) ≤ P.real {p | ⨆ A : {s : Set (Fin m) | s.encard ≤ (1 : ℕ)},
      ∑ j ∈ range p.1, (A.val.indicator 1 (p.2 j) - μ.real A.val) = 0} :=
    hp0.symm.trans_le (measureReal_mono (Set.ofPred_subset_ofPred.2 fun p hp ↦ by
      simp only [hp, range_zero, sum_empty, Real.iSup_const_zero]))
  have h1 := (mul_le_mul_of_nonneg_right hzero (sq_nonneg _)).trans
    (measureReal_eq_mul_sq_integral_sub_le_variance hLZ 0)
  rw [sub_zero] at h1
  obtain ⟨hi, hmean⟩ := integrable_and_integral_one_sub_indicator_sub_poissonMeasure (m : ℝ)⁻¹
  have h2 := integral_mono (hi.comp_fst (Measure.infinitePi fun _ : ℕ ↦ μ))
    (hLZ.integrable one_le_two) fun p ↦ one_sub_indicator_sub_le_iSup_sum_range p
  rw [integral_fun_fst (f := fun k : ℕ ↦ 1 - ({0} : Set ℕ).indicator (1 : ℕ → ℝ) k -
    (m : ℝ)⁻¹ * k), hmean, probReal_univ, one_smul] at h2
  have h3 : (m : ℝ)⁻¹ ≤ 1 / 8 := by
    rw [← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hm)
  have he1 := exp_neg_one_gt_d9
  have he2 := exp_neg_one_lt_d9
  have h4 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) (le_trans (by linarith) h2) 2
  have h5 := mul_le_mul_of_nonneg_left h4 (exp_pos (-1)).le
  linarith

/-- **The variance of the Kac process does not vanish with the probabilities of the sets.** In
Boucheron, Lugosi and Massart, Exercise 13.37, the variance is bounded by
`n σ² + κ σ √(V n log (e / σ)) + κ V σ² log (e / σ)` with a universal constant `κ`. This is false
for every `κ`, already for `n = 1` and `V = 1`: take the sets with at most one point in a space with
`m` equally likely points, for large `m`. With probability `1 / e` there is no observation, and the
supremum is `0`; otherwise it is at least `1 - N / m`. -/
theorem exists_lt_variance_iSup_sum_range_indicator_sub (κ : ℝ) :
    ∃ m : ℕ, ∃ σ : ℝ, 0 < σ ∧ let μ := uniformOn (Set.univ : Set (Fin m))
      {s : Set (Fin m) | s.encard ≤ (1 : ℕ)}.vcDimSet = (1 : ℕ) ∧
      (∀ A ∈ {s : Set (Fin m) | s.encard ≤ (1 : ℕ)}, μ.real A ≤ σ ^ 2) ∧
      σ ^ 2 + κ * σ * √(log (exp 1 / σ)) + κ * σ ^ 2 * log (exp 1 / σ) <
        Var[fun p : ℕ × (ℕ → Fin m) ↦ ⨆ A : {s : Set (Fin m) | s.encard ≤ (1 : ℕ)},
            ∑ j ∈ range p.1, (A.val.indicator 1 (p.2 j) - μ.real A.val);
          (poissonMeasure 1).prod (Measure.infinitePi fun _ : ℕ ↦ μ)] := by
  have h1 : Filter.Tendsto (fun m : ℕ ↦ (√(m : ℝ))⁻¹) Filter.atTop (nhdsWithin 0 (Set.Ioi 0)) :=
    tendsto_inv_atTop_nhdsGT_zero.comp
      (tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  obtain ⟨m, hm, hm8⟩ := ((((tendsto_mul_log_exp_one_div κ).comp h1).eventually_lt_const
    (show (0 : ℝ) < 9 / 100 by norm_num)).and (Filter.eventually_ge_atTop 8)).exists
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (by lia : 0 < m)
  refine ⟨m, (√(m : ℝ))⁻¹, by positivity, Set.vcDimSet_setOf_encard_le ?_, fun A hA ↦ ?_,
    hm.trans (lt_variance_iSup_sum_range_indicator_sub hm8)⟩
  · simp only [ENat.card_eq_coe_fintype_card, Fintype.card_fin]
    exact_mod_cast (by lia : 1 ≤ m)
  · rw [inv_pow, sq_sqrt hm0.le]
    rcases Set.encard_le_one_iff_eq.1 (by exact_mod_cast hA) with rfl | ⟨x, rfl⟩
    · simp
    · rw [measureReal_def, uniformOn_univ]
      simp

end Counterexample

end ProbabilityTheory
