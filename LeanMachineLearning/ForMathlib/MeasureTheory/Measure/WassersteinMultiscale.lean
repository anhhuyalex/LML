/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.NormIntegralLe
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.KantorovichRubinstein

/-!
# A multi-scale bound on the Wasserstein distance

Two laws `μ`, `ν` on a metric space are compared through a finite tree of approximations. At level
`k` a point `x` gets a label `p k x` in a finite type `ι k`, and the label `i` stands for the point
`c k i`. The label at level `k` is a function of the label at level `k + 1`, and the two
corresponding points are at distance at most `ε k`. If there is only one label at level `0` and
every point is within `ε K` of its approximation at level `K`, then

`W₁ (μ, ν) ≤ 2 ε K + ∑ k < K, ε k ∑ i, |μ (p (k + 1) = i) - ν (p (k + 1) = i)|`.

The cells of level `k + 1` are paid at the price `ε k`, not at the price of the diameter of the
space. This is what gives the correct rate in the Wasserstein law of large numbers.

## Main results

* `MeasureTheory.integral_comp_eq_sum_measureReal_preimage_smul`: the integral of a function of a
  label with finitely many values.
* `MeasureTheory.exists_measurable_labels`: a label at one level gives labels at all lower levels.
* `MeasureTheory.wassersteinEDist_one_le_sum_mul_sum_abs_sub`: the multi-scale bound.

## References

* R. van Handel, *Probability in High Dimension*, Problem 5.11.
* E. Boissard, T. Le Gouic, *On the mean speed of convergence of empirical and occupation measures
  in Wasserstein distance*, Ann. Inst. H. Poincaré Probab. Statist. 50 (2014).
-/

public section

open Set TauCeti
open scoped ENNReal NNReal

namespace MeasureTheory

variable {X : Type*} [MeasurableSpace X] {μ ν : Measure X}

/-- The integral of a function of a label with finitely many values. -/
theorem integral_comp_eq_sum_measureReal_preimage_smul {ι E : Type*} [Fintype ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [IsFiniteMeasure μ] {p : X → ι} (hp : Measurable p) (g : ι → E) :
    ∫ x, g (p x) ∂μ = ∑ i, μ.real (p ⁻¹' {i}) • g i := by
  have hg : Integrable g (μ.map p) := .of_finite
  rw [← integral_map hp.aemeasurable hg.aestronglyMeasurable, integral_fintype hg]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [map_measureReal_apply hp (measurableSet_singleton i)]

/-- A label at level `K` determines labels at all lower levels, by the maps `T k` from the labels
of level `k + 1` to the labels of level `k`. -/
theorem exists_measurable_labels {ι : ℕ → Type*} [∀ k, MeasurableSpace (ι k)]
    {T : ∀ k, ι (k + 1) → ι k} (hT : ∀ k, Measurable (T k)) (p₀ : ∀ k, X → ι k) {K : ℕ}
    {q : X → ι K} (hq : Measurable q) :
    ∃ p : ∀ k, X → ι k, p K = q ∧ (∀ k ≤ K, Measurable (p k)) ∧
      ∀ k < K, ∀ x, p k x = T k (p (k + 1) x) := by
  induction K with
  | zero =>
    refine ⟨Function.update p₀ 0 q, by simp, fun k hk ↦ ?_, fun k hk ↦ absurd hk k.not_lt_zero⟩
    obtain rfl := Nat.le_zero.1 hk
    simpa using hq
  | succ K ih =>
    obtain ⟨p, hpK, hpm, hpT⟩ := ih ((hT K).comp hq)
    refine ⟨Function.update p (K + 1) q, by simp, fun k hk ↦ ?_, fun k hk x ↦ ?_⟩
    · rcases hk.eq_or_lt with rfl | hlt
      · simpa using hq
      · simpa [hlt.ne] using hpm k (Nat.lt_succ_iff.1 hlt)
    · rcases (Nat.lt_succ_iff.1 hk).eq_or_lt with rfl | hlt
      · simp [hpK]
      · simpa [hk.ne, hlt.ne] using hpT k hlt x

variable [PseudoMetricSpace X] {ι : ℕ → Type*} [∀ k, Fintype (ι k)] [∀ k, MeasurableSpace (ι k)]
  [∀ k, MeasurableSingletonClass (ι k)] {p : ∀ k, X → ι k} {c : ∀ k, ι k → X}
  {T : ∀ k, ι (k + 1) → ι k} {ε : ℕ → ℝ≥0} {K : ℕ}

/-- The telescoping sum over the levels, for one Lipschitz function. -/
private lemma integral_comp_label_sub_le [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [Subsingleton (ι 0)] (hp : ∀ k ≤ K, Measurable (p k))
    (hT : ∀ k < K, ∀ x, p k x = T k (p (k + 1) x))
    (hc : ∀ k < K, ∀ i, dist (c (k + 1) i) (c k (T k i)) ≤ ε k)
    {f : X → ℝ} (hf : LipschitzWith 1 f) :
    ∫ x, f (c K (p K x)) ∂μ - ∫ x, f (c K (p K x)) ∂ν ≤
      ∑ k ∈ Finset.range K,
        ε k * ∑ i, |μ.real (p (k + 1) ⁻¹' {i}) - ν.real (p (k + 1) ⁻¹' {i})| := by
  induction K with
  | zero =>
    obtain ⟨x₀⟩ := μ.nonempty_of_neZero
    have h (x : X) : f (c 0 (p 0 x)) = f (c 0 (p 0 x₀)) := by
      rw [Subsingleton.elim (p 0 x) (p 0 x₀)]
    simp [h]
  | succ K ih =>
    have ih := ih (fun k hk ↦ hp k (hk.trans K.le_succ)) (fun k hk ↦ hT k (hk.trans K.lt_succ_self))
      fun k hk ↦ hc k (hk.trans K.lt_succ_self)
    have hint (ρ : Measure X) [IsProbabilityMeasure ρ] :=
      integral_comp_eq_sum_measureReal_preimage_smul (μ := ρ) (E := ℝ) (hp (K + 1) le_rfl)
    simp only [hT K K.lt_succ_self] at ih
    rw [hint μ fun i ↦ f (c K (T K i)), hint ν fun i ↦ f (c K (T K i))] at ih
    rw [hint μ fun i ↦ f (c (K + 1) i), hint ν fun i ↦ f (c (K + 1) i), Finset.sum_range_succ,
      Finset.mul_sum]
    simp only [smul_eq_mul] at ih ⊢
    have hstep : ∑ i, (μ.real (p (K + 1) ⁻¹' {i}) - ν.real (p (K + 1) ⁻¹' {i})) *
        (f (c (K + 1) i) - f (c K (T K i))) ≤
        ∑ i, ε K * |μ.real (p (K + 1) ⁻¹' {i}) - ν.real (p (K + 1) ⁻¹' {i})| := by
      refine Finset.sum_le_sum fun i _ ↦ (le_abs_self _).trans ?_
      rw [abs_mul, mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      simpa [Real.dist_eq] using (hf.dist_le_mul _ _).trans (by simpa using hc K K.lt_succ_self i)
    simp only [sub_mul, mul_sub, Finset.sum_sub_distrib] at hstep
    linarith

variable [OpensMeasurableSpace X] [SecondCountableTopology X] [StandardBorelSpace X]

/-- **The multi-scale bound on the Wasserstein distance.** Let `p k x` be labels of the points `x`
in finite types `ι k`, let the label `i : ι k` stand for the point `c k i`, let there be one label
at level `0`, and let the label at level `k < K` be a function `T k` of the label at level `k + 1`
with `dist (c (k + 1) i) (c k (T k i)) ≤ ε k`. If almost all points are within `ε K` of their
approximation at level `K`, then
`W₁ (μ, ν) ≤ 2 ε K + ∑ k < K, ε k ∑ i, |μ (p (k + 1) = i) - ν (p (k + 1) = i)|`. -/
theorem wassersteinEDist_one_le_sum_mul_sum_abs_sub [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] [Subsingleton (ι 0)] (hp : ∀ k ≤ K, Measurable (p k))
    (hT : ∀ k < K, ∀ x, p k x = T k (p (k + 1) x))
    (hc : ∀ k < K, ∀ i, dist (c (k + 1) i) (c k (T k i)) ≤ ε k)
    (hμ : ∀ᵐ x ∂μ, dist x (c K (p K x)) ≤ ε K) (hν : ∀ᵐ x ∂ν, dist x (c K (p K x)) ≤ ε K) :
    wassersteinEDist 1 μ ν ≤ 2 * ε K + ∑ k ∈ Finset.range K,
      ε k * ∑ i, ‖μ.real (p (k + 1) ⁻¹' {i}) - ν.real (p (k + 1) ⁻¹' {i})‖ₑ := by
  have hsum : ENNReal.ofReal (2 * ε K + ∑ k ∈ Finset.range K,
      ε k * ∑ i, |μ.real (p (k + 1) ⁻¹' {i}) - ν.real (p (k + 1) ⁻¹' {i})|) =
      2 * ε K + ∑ k ∈ Finset.range K,
        ε k * ∑ i, ‖μ.real (p (k + 1) ⁻¹' {i}) - ν.real (p (k + 1) ⁻¹' {i})‖ₑ := by
    have h0 (k : ℕ) : 0 ≤ ε k * ∑ i, |μ.real (p (k + 1) ⁻¹' {i}) - ν.real (p (k + 1) ⁻¹' {i})| :=
      mul_nonneg (ε k).coe_nonneg (Finset.sum_nonneg fun i _ ↦ abs_nonneg _)
    rw [ENNReal.ofReal_add (by positivity) (Finset.sum_nonneg fun k _ ↦ h0 k),
      ENNReal.ofReal_sum_of_nonneg fun k _ ↦ h0 k]
    simp only [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_mul (NNReal.coe_nonneg _),
      ENNReal.ofReal_sum_of_nonneg fun i _ ↦ abs_nonneg _, Real.eNorm_eq_ofReal_abs,
      ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_ofNat]
  have hbdd : Bornology.IsBounded (⋃ i, Metric.closedBall (c K i) (ε K)) :=
    (Bornology.isBounded_iUnion).2 fun i ↦ Metric.isBounded_closedBall
  have hmom {ρ : Measure X} [IsProbabilityMeasure ρ] (h : ∀ᵐ x ∂ρ, dist x (c K (p K x)) ≤ ε K) :
      HasFiniteMoment 1 ρ :=
    have : Nonempty X := ρ.nonempty_of_neZero
    hasFiniteMoment_of_ae_mem_of_isBounded (Classical.arbitrary X) hbdd
      (h.mono fun x hx ↦ mem_iUnion.2 ⟨p K x, hx⟩)
  rw [wassersteinEDist_one_eq_iSup (hmom hμ) (hmom hν), ← hsum]
  refine iSup₂_le fun f hf ↦ ENNReal.ofReal_le_ofReal ?_
  have hclose {ρ : Measure X} [IsProbabilityMeasure ρ] (h : ∀ᵐ x ∂ρ, dist x (c K (p K x)) ≤ ε K) :
      |∫ x, f x ∂ρ - ∫ x, f (c K (p K x)) ∂ρ| ≤ ε K := by
    have hi : Integrable (fun x ↦ f (c K (p K x))) ρ :=
      (Integrable.of_finite (μ := ρ.map (p K)) (f := fun i ↦ f (c K i))).comp_measurable
        (hp K le_rfl)
    rw [← integral_sub ((hmom h).integrable_of_lipschitzWith hf) hi]
    refine (norm_integral_le_of_ae_norm_le (f := fun x ↦ f x - f (c K (p K x))) (C := ε K)
      (h.mono fun x hx ↦ ?_))
    simpa [Real.dist_eq] using (hf.dist_le_mul _ _).trans (by simpa using hx)
  have h1 := (abs_le.1 (hclose hμ)).2
  have h2 := (abs_le.1 (hclose hν)).1
  linarith [integral_comp_label_sub_le (μ := μ) (ν := ν) hp hT hc hf]

end MeasureTheory
