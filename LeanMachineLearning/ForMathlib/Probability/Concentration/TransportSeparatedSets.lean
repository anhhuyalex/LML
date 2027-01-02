/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import TauCeti.Probability.Concentration.EntropyMethod.T1
import LeanMachineLearning.ForMathlib.InformationTheory.KullbackLeibler.CumulantLegendreTransform
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.TransportCost
import TauCeti.Probability.Concentration.EntropyMethod.Marton

/-!
# The distance of two sets of large probability

Assume that a probability measure `μ` satisfies a transport inequality: the cost of moving a
probability measure `ν` to `μ` is at most `√(K D (ν ‖ μ))`. The relative entropy of the conditional
measure of a set `A` is `log (1 / μ A)`. So the mass of `A` can be moved to `μ`, and from there to
the conditional measure of a set `B`, at the cost `√(K log (1 / μ A)) + √(K log (1 / μ B))`, and the
distance of `A` and `B` cannot be larger. This argument is due to Marton.

## Main results

* `MeasureTheory.le_sqrt_add_sqrt_of_forall_transportCost_sq_le`: the bound for a general cost.
* `TauCeti.SatisfiesT1.le_sqrt_add_sqrt`: the bound for a metric and the inequality `T₁`.
* `MeasureTheory.le_sqrt_add_sqrt_of_forall_le_sum_ne`: the bound for a weighted Hamming distance
  and a product measure.
* `MeasureTheory.measureReal_le_exp_of_forall_le_sum_ne`: the blow-up lemma.

## References

* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities*, Oxford University Press
  (2013), Exercise 8.1.
* K. Marton, *A simple proof of the blowing-up lemma*, IEEE Trans. Inform. Theory 32 (1986),
  445--446.
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory Set Real
open TauCeti (IsCoupling transportCost SatisfiesT1)
open scoped ENNReal NNReal

namespace MeasureTheory

/-- **The distance of two sets under a transport inequality.** Let `c` be a symmetric cost which
satisfies the triangle inequality, and let the square of the transport cost from `ν` to `μ` be at
most `K * D (ν ‖ μ)` for every probability measure `ν`. If `c ≥ t` on `A × B`, then
`t ≤ √(K log (1 / μ A)) + √(K log (1 / μ B))`. -/
theorem le_sqrt_add_sqrt_of_forall_transportCost_sq_le {X : Type*} [MeasurableSpace X]
    [StandardBorelSpace X] {μ : Measure X} [IsProbabilityMeasure μ] {c : X × X → ℝ≥0∞}
    (hc : Measurable c) (hsymm : ∀ x y, c (x, y) = c (y, x))
    (htri : ∀ x y z, c (x, z) ≤ c (x, y) + c (y, z)) {K : ℝ≥0}
    (h : ∀ ν : Measure X, IsProbabilityMeasure ν → klDiv ν μ ≠ ∞ →
      transportCost c ν μ ^ 2 ≤ K * klDiv ν μ)
    {A B : Set X} (hA : NullMeasurableSet A μ) (hB : NullMeasurableSet B μ) (hA0 : μ A ≠ 0)
    (hB0 : μ B ≠ 0) {t : ℝ} (hAB : ∀ x ∈ A, ∀ y ∈ B, ENNReal.ofReal t ≤ c (x, y)) :
    t ≤ √(K * -log (μ.real A)) + √(K * -log (μ.real B)) := by
  have hX : Nonempty X := nonempty_of_isProbabilityMeasure μ
  have hcost {S : Set X} (hS : NullMeasurableSet S μ) (hS0 : μ S ≠ 0) :
      transportCost c μ[|S] μ ≤ ENNReal.ofReal √(K * -log (μ.real S)) := by
    have := cond_isProbabilityMeasure hS0
    have h1 := h μ[|S] inferInstance (by rw [klDiv_cond_eq hS hS0]; finiteness)
    have hL : 0 ≤ -log (μ.real S) := neg_nonneg.2 (log_nonpos measureReal_nonneg measureReal_le_one)
    refine (ENNReal.pow_le_pow_left_iff two_ne_zero).1 (h1.trans_eq ?_)
    have h2 : ENNReal.ofReal √(K * -log (μ.real S)) ^ 2 = ENNReal.ofReal (K * -log (μ.real S)) := by
      rw [← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt (mul_nonneg K.coe_nonneg hL)]
    rw [h2, ENNReal.ofReal_mul K.coe_nonneg, ENNReal.ofReal_coe_nnreal, klDiv_cond_eq hS hS0]
  have := cond_isProbabilityMeasure hA0
  have := cond_isProbabilityMeasure hB0
  have h1 : ENNReal.ofReal t ≤ transportCost c μ[|A] μ[|B] := by
    have h2 := TauCeti.transportCost_mono_of_ae_mem (c := fun _ ↦ ENNReal.ofReal t) (c' := c)
      (ae_cond_mem₀ hA) (ae_cond_mem₀ hB) hAB
    rwa [TauCeti.transportCost_const ⟨_, TauCeti.isCoupling_prod _ _⟩, measure_univ, mul_one] at h2
  have h3 := h1.trans (transportCost_le_add hc hc hc htri μ[|A] μ μ[|B])
  rw [TauCeti.transportCost_comm hsymm μ] at h3
  have h4 := h3.trans (add_le_add (hcost hA hA0) (hcost hB hB0))
  rw [← ENNReal.ofReal_add (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)] at h4
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h4

/-- **The distance of two sets under `T₁`**: if all points of `A` have at least the distance `t`
from all points of `B`, then `t ≤ √(2 C log (1 / μ A)) + √(2 C log (1 / μ B))`. -/
theorem _root_.TauCeti.SatisfiesT1.le_sqrt_add_sqrt {X : Type*} [PseudoEMetricSpace X]
    [MeasurableSpace X] [StandardBorelSpace X] {μ : Measure X} [IsProbabilityMeasure μ] {C : ℝ≥0}
    (h : SatisfiesT1 μ C) (hd : Measurable fun z : X × X ↦ edist z.1 z.2) {A B : Set X}
    (hA : NullMeasurableSet A μ) (hB : NullMeasurableSet B μ) (hA0 : μ A ≠ 0) (hB0 : μ B ≠ 0)
    {t : ℝ} (hAB : ∀ x ∈ A, ∀ y ∈ B, ENNReal.ofReal t ≤ edist x y) :
    t ≤ √(2 * C * -log (μ.real A)) + √(2 * C * -log (μ.real B)) := by
  have h1 := le_sqrt_add_sqrt_of_forall_transportCost_sq_le (K := 2 * C) hd
    (fun x y ↦ edist_comm x y) (fun x y z ↦ edist_triangle x y z) (fun ν _ hν ↦ by
      have h2 := h.apply hν
      rw [TauCeti.wassersteinEDist_one_eq_transportCost hd] at h2
      exact_mod_cast h2) hA hB hA0 hB0 hAB
  exact_mod_cast h1

section Pi

/-- The Cauchy--Schwarz inequality for finite sums in `[0, ∞]`. -/
private theorem sq_sum_mul_le_of_ne_top {ι : Type*} [Fintype ι] (c : ι → ℝ≥0) {r : ι → ℝ≥0∞}
    (hr : ∀ i, r i ≠ ∞) : (∑ i, c i * r i) ^ 2 ≤ (∑ i, (c i : ℝ≥0∞) ^ 2) * ∑ i, r i ^ 2 := by
  lift r to ι → ℝ≥0 using hr
  beta_reduce
  exact_mod_cast Finset.sum_mul_sq_le_sq_mul_sq Finset.univ c r

variable {ι : Type*} [Fintype ι] {X : ι → Type*} [∀ i, MeasurableSpace (X i)]
  [∀ i, StandardBorelSpace (X i)] {P : ∀ i, Measure (X i)} [∀ i, IsProbabilityMeasure (P i)]

/-- **The Hamming distance of two sets** (Boucheron, Lugosi and Massart, Exercise 8.1, for weighted
distances): under a product measure `P`, if `∑ i, c i * 1_{x i ≠ y i} ≥ t` for all `x ∈ A` and
`y ∈ B`, then `t ≤ √(S / 2 * log (1 / P A)) + √(S / 2 * log (1 / P B))` with
`S = ∑ i, c i ^ 2`. -/
theorem le_sqrt_add_sqrt_of_forall_le_sum_ne (c : ι → ℝ≥0) {A B : Set (∀ i, X i)}
    (hA : NullMeasurableSet A (Measure.pi P)) (hB : NullMeasurableSet B (Measure.pi P))
    (hA0 : Measure.pi P A ≠ 0) (hB0 : Measure.pi P B ≠ 0) {t : ℝ}
    (hAB : ∀ x ∈ A, ∀ y ∈ B, t ≤ ∑ i, {i | x i ≠ y i}.indicator (fun i ↦ (c i : ℝ)) i) :
    t ≤ √((∑ i, (c i : ℝ) ^ 2) / 2 * -log ((Measure.pi P).real A)) +
      √((∑ i, (c i : ℝ) ^ 2) / 2 * -log ((Measure.pi P).real B)) := by
  let d : (∀ i, X i) × (∀ i, X i) → ℝ≥0∞ :=
    fun z ↦ ∑ i, {z : (∀ i, X i) × (∀ i, X i) | z.1 i ≠ z.2 i}.indicator (fun _ ↦ (c i : ℝ≥0∞)) z
  have hs (i : ι) : MeasurableSet {z : (∀ i, X i) × (∀ i, X i) | z.1 i ≠ z.2 i} :=
    (measurableSet_eq_fun ((measurable_pi_apply i).comp measurable_fst)
      ((measurable_pi_apply i).comp measurable_snd)).compl
  have hd : Measurable d := Finset.measurable_sum _ fun i _ ↦ measurable_const.indicator (hs i)
  have hdsymm (x y : ∀ i, X i) : d (x, y) = d (y, x) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases h1 : x i = y i
    · simp [h1]
    · simp [h1, Ne.symm h1]
  have h1 := le_sqrt_add_sqrt_of_forall_transportCost_sq_le (K := (∑ i, c i ^ 2) / 2) hd
    hdsymm (fun x y z ↦ ?_) (fun ν _ _ ↦ ?_) hA hB hA0 hB0 (t := t) (fun x hx y hy ↦ ?_)
  · exact_mod_cast h1
  · rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    simp only [Set.indicator, mem_ofPred_eq]
    split_ifs with hxz hxy hyz hyz
    exacts [le_self_add, le_self_add, le_add_self,
      (hxz ((not_not.1 hxy).trans (not_not.1 hyz))).elim, zero_le, zero_le, zero_le, zero_le]
  · have hdual (ρ : Measure ((∀ i, X i) × (∀ i, X i))) (hρ : IsCoupling ρ (Measure.pi P) ν) :
        transportCost d ν (Measure.pi P) ^ 2 ≤
          (∑ i, (c i : ℝ≥0∞) ^ 2) * ∑ i, ρ {z | z.1 i ≠ z.2 i} ^ 2 := by
      have h2 : transportCost d ν (Measure.pi P) ≤ ∑ i, c i * ρ {z | z.1 i ≠ z.2 i} := by
        rw [TauCeti.transportCost_comm hdsymm]
        refine (TauCeti.transportCost_le_lintegral hρ d).trans_eq ?_
        rw [lintegral_finsetSum _ fun i _ ↦ measurable_const.indicator (hs i)]
        exact Finset.sum_congr rfl fun i _ ↦ lintegral_indicator_const (hs i) _
      have := hρ.isProbabilityMeasure
      refine (pow_le_pow_left h2 2).trans ?_
      exact sq_sum_mul_le_of_ne_top c fun i ↦ measure_ne_top _ _
    have hc2 : ((((∑ i, c i ^ 2) / 2 : ℝ≥0)) : ℝ≥0∞) * klDiv ν (Measure.pi P) =
        (∑ i, (c i : ℝ≥0∞) ^ 2) * (klDiv ν (Measure.pi P) / 2) := by
      rw [ENNReal.coe_div two_ne_zero]
      push_cast
      rw [ENNReal.mul_div_right_comm.symm, mul_div_assoc]
    rw [hc2]
    rcases eq_or_ne (∑ i, (c i : ℝ≥0∞) ^ 2) 0 with h0 | h0
    · simpa [h0] using hdual _ (TauCeti.isCoupling_prod _ _)
    · have htop : ∑ i, (c i : ℝ≥0∞) ^ 2 ≠ ∞ := ENNReal.sum_ne_top.2 fun i _ ↦ by finiteness
      refine le_trans ?_ (mul_le_mul_right (Measure.marton (P := P) ν) _)
      rw [mul_comm, ← ENNReal.div_le_iff h0 htop]
      refine le_iInf₂ fun ρ hρ ↦ ?_
      rw [ENNReal.div_le_iff h0 htop, mul_comm]
      exact hdual ρ hρ
  · refine (ENNReal.ofReal_le_ofReal (hAB x hx y hy)).trans_eq ?_
    rw [ENNReal.ofReal_sum_of_nonneg fun i _ ↦ indicator_nonneg (fun i _ ↦ (c i).coe_nonneg) _]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases h1 : x i = y i <;> simp [h1]

/-- **The blow-up lemma**: under a product measure `P`, the points whose weighted Hamming distance
from `A` is at least `√(S / 2 * log (1 / P A)) + t` have probability at most `exp (-2 t ^ 2 / S)`,
where `S = ∑ i, c i ^ 2`. The set `B` of such points need not be all of them, since the distance
from `A` need not be measurable. -/
theorem measureReal_le_exp_of_forall_le_sum_ne (c : ι → ℝ≥0) {A B : Set (∀ i, X i)}
    (hA : NullMeasurableSet A (Measure.pi P)) (hB : NullMeasurableSet B (Measure.pi P))
    (hA0 : Measure.pi P A ≠ 0) {t : ℝ} (ht : 0 ≤ t)
    (hAB : ∀ x ∈ A, ∀ y ∈ B,
      √((∑ i, (c i : ℝ) ^ 2) / 2 * -log ((Measure.pi P).real A)) + t ≤
        ∑ i, {i | x i ≠ y i}.indicator (fun i ↦ (c i : ℝ)) i) :
    (Measure.pi P).real B ≤ exp (-2 * t ^ 2 / ∑ i, (c i : ℝ) ^ 2) := by
  rcases eq_or_ne (Measure.pi P B) 0 with hB0 | hB0
  · simp [measureReal_def, hB0, exp_nonneg]
  have h1 := le_of_add_le_add_left (le_sqrt_add_sqrt_of_forall_le_sum_ne c hA hB hA0 hB0 hAB)
  have hpos : 0 < (Measure.pi P).real B := ENNReal.toReal_pos hB0 (measure_ne_top _ _)
  have hS : 0 ≤ ∑ i, (c i : ℝ) ^ 2 := Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  rcases hS.eq_or_lt with h0 | h0
  · simp [← h0]
  rw [← log_le_iff_le_exp hpos, le_div_iff₀ h0]
  have hL : 0 ≤ -log ((Measure.pi P).real B) :=
    neg_nonneg.2 (log_nonpos measureReal_nonneg measureReal_le_one)
  have h2 := pow_le_pow_left₀ ht h1 2
  rw [Real.sq_sqrt (by positivity)] at h2
  linarith

end Pi

end MeasureTheory
