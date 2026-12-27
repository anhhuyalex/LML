/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Topology.MetricSpace.CoveringNumbers
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic
public import TauCeti.Probability.Process.EmpiricalMeasure
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.WassersteinEmpiricalCovering
import TauCeti.Analysis.Normed.Module.CoveringNumber

/-!
# The rate of the Wasserstein law of large numbers in terms of the dimension

Let `μₙ` be the empirical measure of `n` pairwise independent random points with law `μ`, and let
the set `A` carry `μ`. Suppose that `A` is covered by one ball of radius `D` and that its covering
numbers satisfy `N(ε) ≤ C (D / ε) ^ d` for `ε ≤ D`. The exponent `d ≥ 0` is a real number; it
plays the role of the dimension. Then

* `E W₁(μₙ, μ) ≤ 8 √C / (2 - d) * D n ^ (-1/2)` if `d < 2`,
* `E W₁(μₙ, μ) ≤ (8 + 2 √C log n) D n ^ (-1/2)` if `d = 2`,
* `E W₁(μₙ, μ) ≤ (8 + 8 √C / (d - 2)) D n ^ (-1/d)` if `d > 2`.

## Main results

* `MeasureTheory.lintegral_wassersteinEDist_one_empiricalFiniteMeasure_le_of_lt_two`,
  `MeasureTheory.lintegral_wassersteinEDist_one_empiricalFiniteMeasure_le_of_eq_two`,
  `MeasureTheory.lintegral_wassersteinEDist_one_empiricalFiniteMeasure_le_of_two_lt`: the three
  rates.
* `MeasureTheory.lintegral_wassersteinEDist_one_empiricalFiniteMeasure_le_of_two_lt_finrank` and
  `MeasureTheory.lintegral_wassersteinEDist_one_empiricalFiniteMeasure_le_of_finrank_eq_two`: laws
  on a ball of a normed space.

The rate `n ^ (-1/d)` is sharp for laws with a bounded density, see
`WassersteinQuantizationLowerBound.lean`. For laws on the line see `WassersteinEmpiricalRate.lean`.

## References

* R. van Handel, *Probability in High Dimension*, Problem 5.11(d).
* E. Boissard, T. Le Gouic, *On the mean speed of convergence of empirical and occupation measures
  in Wasserstein distance*, Ann. Inst. H. Poincaré Probab. Statist. 50 (2014), Corollary 1.2.
-/

public section

open Metric ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal

namespace MeasureTheory

variable {Ω κ Y : Type*} {mΩ : MeasurableSpace Ω} [Fintype κ] [Nonempty κ] {P : Measure Ω}
  [MeasurableSpace Y] {μ : Measure Y} [IsProbabilityMeasure μ] {X : κ → Ω → Y}
  [PseudoMetricSpace Y] [OpensMeasurableSpace Y] [SecondCountableTopology Y]
  [StandardBorelSpace Y] {A : Set Y} {D : ℝ≥0} {C d : ℝ}

/-- The bound by an integral of real numbers, for polynomial covering numbers. -/
private lemma lintegral_wassersteinEDist_one_empiricalFiniteMeasure_le_integral {δ : ℝ≥0}
    (hX : ∀ k, HasLaw (X k) μ P) (hind : Pairwise fun k l ↦ X k ⟂ᵢ[P] X l)
    (hA : ∀ᵐ x ∂μ, x ∈ A) (hD : coveringNumber D A ≤ 1) (hC : 0 ≤ C)
    (hN : ∀ ε : ℝ≥0, 0 < ε → ε ≤ D →
      (coveringNumber ε A : ℝ≥0∞) ≤ ENNReal.ofReal (C * (D / ε) ^ d))
    (hδ : 0 < δ) (hδD : δ ≤ D) :
    ∫⁻ ω, wassersteinEDist 1 (empiricalFiniteMeasure fun k ↦ X k ω : Measure Y) μ ∂P ≤
      ENNReal.ofReal (8 * δ + 4 * (√(C / Fintype.card κ) *
        (D ^ (d / 2) * ∫ ε in (δ : ℝ)..D, ε ^ (-(d / 2))))) := by
  have hδD' : (δ : ℝ) ≤ D := hδD
  have hδ' : (0 : ℝ) < δ := hδ
  have hn : (0 : ℝ) < Fintype.card κ := by exact_mod_cast Fintype.card_pos
  have hint : IntegrableOn (fun ε : ℝ ↦ √(C / Fintype.card κ) * (D ^ (d / 2) * ε ^ (-(d / 2))))
      (Ioc (δ : ℝ) D) := by
    refine Integrable.const_mul (Integrable.const_mul ?_ _) _
    refine (ContinuousOn.integrableOn_Icc fun x hx ↦ ?_).mono_set Ioc_subset_Icc_self
    exact (Real.continuousAt_rpow_const x _ (.inl (hδ'.trans_le hx.1).ne')).continuousWithinAt
  have hle : ∫⁻ ε in Ioc (δ : ℝ) D,
      ((coveringNumber ε.toNNReal A : ℝ≥0∞) / Fintype.card κ) ^ (2⁻¹ : ℝ) ≤
      ENNReal.ofReal (√(C / Fintype.card κ) *
        (D ^ (d / 2) * ∫ ε in (δ : ℝ)..D, ε ^ (-(d / 2)))) := by
    rw [intervalIntegral.integral_of_le hδD', ← integral_const_mul, ← integral_const_mul,
      ofReal_integral_eq_lintegral_ofReal hint ((ae_restrict_mem measurableSet_Ioc).mono
        fun ε hε ↦ by have := hδ'.trans hε.1; positivity)]
    refine setLIntegral_mono' measurableSet_Ioc fun ε hε ↦ ?_
    have hε0 : 0 < ε := hδ'.trans hε.1
    have hcov := hN ε.toNNReal (Real.toNNReal_pos.2 hε0) (Real.toNNReal_le_iff_le_coe.2 hε.2)
    rw [Real.coe_toNNReal _ hε0.le] at hcov
    calc _ ≤ (ENNReal.ofReal (C * (D / ε) ^ d) / Fintype.card κ) ^ (2⁻¹ : ℝ) := by gcongr
      _ = ENNReal.ofReal √(C * (D / ε) ^ d / Fintype.card κ) := by
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_div_of_pos hn, Real.sqrt_eq_rpow]
        rw [one_div, ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num)]
      _ = _ := by
        congr 1
        rw [mul_div_right_comm, Real.sqrt_mul (by positivity), Real.sqrt_eq_rpow ((_ : ℝ) ^ d),
          ← Real.rpow_mul (by positivity)]
        rw [Real.div_rpow D.coe_nonneg hε0.le, Real.rpow_neg hε0.le, mul_one_div]
        exact congrArg _ (div_eq_mul_inv _ _)
  refine (lintegral_wassersteinEDist_one_empiricalFiniteMeasure_le_setLIntegral hX hind hA hδ hδD
    hD).trans ?_
  have hI : 0 ≤ ∫ ε in (δ : ℝ)..D, ε ^ (-(d / 2)) :=
    intervalIntegral.integral_nonneg hδD' fun ε hε ↦ Real.rpow_nonneg (hδ'.le.trans hε.1) _
  rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by norm_num),
    ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4), ENNReal.ofReal_coe_nnreal]
  gcongr
  · simp
  · simp

/-- The trivial bound by the radius of `A`. -/
private lemma lintegral_wassersteinEDist_one_empiricalFiniteMeasure_le_two_mul
    (hX : ∀ k, HasLaw (X k) μ P) (hind : Pairwise fun k l ↦ X k ⟂ᵢ[P] X l)
    (hA : ∀ᵐ x ∂μ, x ∈ A) (hD : coveringNumber D A ≤ 1) :
    ∫⁻ ω, wassersteinEDist 1 (empiricalFiniteMeasure fun k ↦ X k ω : Measure Y) μ ∂P ≤ 2 * D := by
  simpa using lintegral_wassersteinEDist_one_empiricalFiniteMeasure_le_sum_coveringNumber
    (ε := fun _ ↦ D) (K := 0) hX hind hA (by simp) hD

/-- **The Wasserstein law of large numbers in dimension greater than two**: if `A` carries `μ`, is
covered by one ball of radius `D` and has covering numbers `N(ε) ≤ C (D / ε) ^ d` with `d > 2`, then
`E W₁(μₙ, μ) ≤ (8 + 8 √C / (d - 2)) D n ^ (-1/d)` for `n` pairwise independent points. -/
theorem lintegral_wassersteinEDist_one_empiricalFiniteMeasure_le_of_two_lt
    (hX : ∀ k, HasLaw (X k) μ P) (hind : Pairwise fun k l ↦ X k ⟂ᵢ[P] X l)
    (hA : ∀ᵐ x ∂μ, x ∈ A) (hD : coveringNumber D A ≤ 1) (hC : 0 ≤ C)
    (hN : ∀ ε : ℝ≥0, 0 < ε → ε ≤ D →
      (coveringNumber ε A : ℝ≥0∞) ≤ ENNReal.ofReal (C * (D / ε) ^ d)) (hd : 2 < d) :
    ∫⁻ ω, wassersteinEDist 1 (empiricalFiniteMeasure fun k ↦ X k ω : Measure Y) μ ∂P ≤
      ENNReal.ofReal ((8 + 8 * √C / (d - 2)) * D * (Fintype.card κ : ℝ) ^ (-d⁻¹)) := by
  rcases eq_zero_or_pos D with rfl | hD0
  · simpa using lintegral_wassersteinEDist_one_empiricalFiniteMeasure_le_two_mul hX hind hA hD
  have hD0' : (0 : ℝ) < D := hD0
  set n : ℝ := (Fintype.card κ : ℝ) with hn_def
  have hn : 1 ≤ n := Nat.one_le_cast.2 Fintype.card_pos
  have hn0 : 0 < n := zero_lt_one.trans_le hn
  set δ : ℝ≥0 := D * (Fintype.card κ : ℝ≥0) ^ (-d⁻¹) with hδ_def
  have hδ : (δ : ℝ) = D * n ^ (-d⁻¹) := by simp [hδ_def, hn_def]
  have hδ0 : 0 < δ := by positivity
  have hδD : δ ≤ D := mul_le_of_le_one_right zero_le
    (NNReal.rpow_le_one_of_one_le_of_nonpos (Nat.one_le_cast.2 Fintype.card_pos)
      (neg_nonpos.2 (inv_nonneg.2 (by linarith))))
  refine (lintegral_wassersteinEDist_one_empiricalFiniteMeasure_le_integral hX hind hA hD hC hN hδ0
    hδD).trans (ENNReal.ofReal_le_ofReal ?_)
  have h0 : (0 : ℝ) ∉ uIcc (δ : ℝ) D := by
    rw [uIcc_of_le (by exact_mod_cast hδD)]
    exact fun h ↦ h.1.not_gt hδ0
  have hint : D ^ (d / 2) * ∫ ε in (δ : ℝ)..D, ε ^ (-(d / 2)) ≤
      2 / (d - 2) * (D * n ^ (2⁻¹ - d⁻¹)) := by
    have h1 : (D : ℝ) ^ (d / 2) * (D * n ^ (-d⁻¹)) ^ (1 - d / 2) = D * n ^ (2⁻¹ - d⁻¹) := by
      rw [Real.mul_rpow D.coe_nonneg (by positivity), ← mul_assoc, ← Real.rpow_add hD0',
        ← Real.rpow_mul hn0.le]
      congr 2
      · simp
      · field_simp
        ring
    rw [integral_rpow (.inr ⟨by linarith, h0⟩), ← h1, ← hδ, neg_add_eq_sub]
    have h2 : (D ^ (1 - d / 2) - δ ^ (1 - d / 2)) / (1 - d / 2) ≤
        2 / (d - 2) * (δ : ℝ) ^ (1 - d / 2) := by
      rw [← neg_div_neg_eq, neg_sub, neg_sub, div_le_iff₀ (by linarith)]
      have h3 : 2 / (d - 2) * (δ : ℝ) ^ (1 - d / 2) * (d / 2 - 1) = (δ : ℝ) ^ (1 - d / 2) := by
        have : d - 2 ≠ 0 := by linarith
        field_simp
      rw [h3]
      exact sub_le_self _ (by positivity)
    refine (mul_le_mul_of_nonneg_left h2 (by positivity)).trans_eq ?_
    ring
  have hsq : √(C / n) * n ^ (2⁻¹ - d⁻¹) = √C * n ^ (-d⁻¹) := by
    rw [Real.sqrt_div' _ hn0.le, sub_eq_add_neg, Real.rpow_add hn0]
    rw [← one_div 2, ← Real.sqrt_eq_rpow]
    have := (Real.sqrt_pos.2 hn0).ne'
    field_simp
  calc _ ≤ 8 * (D * n ^ (-d⁻¹)) +
        4 * (√(C / n) * (2 / (d - 2) * (D * n ^ (2⁻¹ - d⁻¹)))) := by
        rw [← hδ]
        exact add_le_add_right (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hint
          (Real.sqrt_nonneg _)) (by norm_num)) _
    _ = 8 * (D * n ^ (-d⁻¹)) + 8 / (d - 2) * D * (√(C / n) * n ^ (2⁻¹ - d⁻¹)) := by ring
    _ = _ := by rw [hsq]; ring

/-- **The Wasserstein law of large numbers in dimension two**: if `A` carries `μ`, is covered by
one ball of radius `D` and has covering numbers `N(ε) ≤ C (D / ε) ^ 2`, then
`E W₁(μₙ, μ) ≤ (8 + 2 √C log n) D n ^ (-1/2)` for `n` pairwise independent points. -/
theorem lintegral_wassersteinEDist_one_empiricalFiniteMeasure_le_of_eq_two
    (hX : ∀ k, HasLaw (X k) μ P) (hind : Pairwise fun k l ↦ X k ⟂ᵢ[P] X l)
    (hA : ∀ᵐ x ∂μ, x ∈ A) (hD : coveringNumber D A ≤ 1) (hC : 0 ≤ C)
    (hN : ∀ ε : ℝ≥0, 0 < ε → ε ≤ D →
      (coveringNumber ε A : ℝ≥0∞) ≤ ENNReal.ofReal (C * (D / ε) ^ (2 : ℝ))) :
    ∫⁻ ω, wassersteinEDist 1 (empiricalFiniteMeasure fun k ↦ X k ω : Measure Y) μ ∂P ≤
      ENNReal.ofReal ((8 + 2 * √C * Real.log (Fintype.card κ)) * D / √(Fintype.card κ)) := by
  rcases eq_zero_or_pos D with rfl | hD0
  · simpa using lintegral_wassersteinEDist_one_empiricalFiniteMeasure_le_two_mul hX hind hA hD
  have hD0' : (0 : ℝ) < D := hD0
  set n : ℝ := (Fintype.card κ : ℝ) with hn_def
  have hn : 1 ≤ n := Nat.one_le_cast.2 Fintype.card_pos
  have hs : 1 ≤ √n := Real.one_le_sqrt.2 hn
  have hs0 : 0 < √n := zero_lt_one.trans_le hs
  set δ : ℝ≥0 := D / NNReal.sqrt (Fintype.card κ) with hδ_def
  have hδ : (δ : ℝ) = D / √n := by simp [hδ_def, hn_def]
  have hδ0' : (0 : ℝ) < δ := by rw [hδ]; positivity
  have hδD' : (δ : ℝ) ≤ D := hδ ▸ div_le_self D.coe_nonneg hs
  refine (lintegral_wassersteinEDist_one_empiricalFiniteMeasure_le_integral hX hind hA hD hC hN
    hδ0' hδD').trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
  have hint : ∫ ε in (δ : ℝ)..D, ε ^ (-((2 : ℝ) / 2)) = Real.log n / 2 := by
    have h1 (ε : ℝ) : ε ^ (-((2 : ℝ) / 2)) = ε⁻¹ := by
      rw [div_self two_ne_zero, Real.rpow_neg_one]
    simp only [h1]
    rw [integral_inv_of_pos hδ0' hD0', hδ, div_div_cancel₀ hD0'.ne', Real.log_sqrt (by linarith)]
  rw [hint, hδ, Real.sqrt_div' _ (by linarith)]
  rw [div_self two_ne_zero, Real.rpow_one]
  field_simp
  ring

/-- **The Wasserstein law of large numbers in dimension less than two**: if `A` carries `μ`, is
covered by one ball of radius `D` and has covering numbers `N(ε) ≤ C (D / ε) ^ d` with `d < 2`, then
`E W₁(μₙ, μ) ≤ 8 √C / (2 - d) * D n ^ (-1/2)` for `n` pairwise independent points. -/
theorem lintegral_wassersteinEDist_one_empiricalFiniteMeasure_le_of_lt_two
    (hX : ∀ k, HasLaw (X k) μ P) (hind : Pairwise fun k l ↦ X k ⟂ᵢ[P] X l)
    (hA : ∀ᵐ x ∂μ, x ∈ A) (hD : coveringNumber D A ≤ 1) (hC : 0 ≤ C)
    (hN : ∀ ε : ℝ≥0, 0 < ε → ε ≤ D →
      (coveringNumber ε A : ℝ≥0∞) ≤ ENNReal.ofReal (C * (D / ε) ^ d)) (hd : d < 2) :
    ∫⁻ ω, wassersteinEDist 1 (empiricalFiniteMeasure fun k ↦ X k ω : Measure Y) μ ∂P ≤
      ENNReal.ofReal (8 * √C / (2 - d) * D / √(Fintype.card κ)) := by
  rcases eq_zero_or_pos D with rfl | hD0
  · simpa using lintegral_wassersteinEDist_one_empiricalFiniteMeasure_le_two_mul hX hind hA hD
  have hD0' : (0 : ℝ) < D := hD0
  set B : ℝ := 8 * √C / (2 - d) * D / √(Fintype.card κ) with hB
  have hs : 0 < 1 - d / 2 := by linarith
  have key (δ : ℝ≥0) (hδ0 : 0 < δ) (hδD : δ ≤ D) :
      ∫⁻ ω, wassersteinEDist 1 (empiricalFiniteMeasure fun k ↦ X k ω : Measure Y) μ ∂P ≤
        ENNReal.ofReal (8 * δ + B) := by
    refine (lintegral_wassersteinEDist_one_empiricalFiniteMeasure_le_integral hX hind hA hD hC hN
      hδ0 hδD).trans (ENNReal.ofReal_le_ofReal (add_le_add_right ?_ _))
    have h1 : D ^ (d / 2) * ∫ ε in (δ : ℝ)..D, ε ^ (-(d / 2)) ≤ D / (1 - d / 2) := by
      rw [integral_rpow (.inl (by linarith)), neg_add_eq_sub, ← mul_div_assoc]
      gcongr
      calc _ ≤ (D : ℝ) ^ (d / 2) * D ^ (1 - d / 2) := by
            gcongr
            exact sub_le_self _ (by positivity)
        _ = D := by rw [← Real.rpow_add hD0', add_sub_cancel, Real.rpow_one]
    calc _ ≤ 4 * (√(C / Fintype.card κ) * (D / (1 - d / 2))) := by gcongr
      _ = B := by
        have h2 : 2 - d ≠ 0 := by linarith
        rw [hB, Real.sqrt_div' _ (Nat.cast_nonneg _),
          show 1 - d / 2 = (2 - d) / 2 by ring]
        field_simp
        ring
  refine ENNReal.le_of_forall_pos_le_add fun η hη _ ↦ ?_
  refine (key (min D (η / 8)) (lt_min hD0 (by positivity)) (min_le_left _ _)).trans ?_
  rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_add (by positivity) η.coe_nonneg]
  refine ENNReal.ofReal_le_ofReal ?_
  have : ((min D (η / 8) : ℝ≥0) : ℝ) ≤ η / 8 := by exact_mod_cast min_le_right D (η / 8)
  linarith

section NormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [IsProbabilityMeasure μ] {X : κ → Ω → E}
  {x₀ : E} {r : ℝ≥0}

omit [MeasurableSpace E] [BorelSpace E] in
/-- A ball of radius `r` in a normed space of dimension `m` has covering numbers at most
`2 ^ m (2 r / ε) ^ m` for `ε ≤ 2 r`. -/
private lemma coveringNumber_closedBall_le (ε : ℝ≥0) (hε : 0 < ε) (hεr : ε ≤ 2 * r) :
    (coveringNumber ε (closedBall x₀ r) : ℝ≥0∞) ≤ ENNReal.ofReal
      (2 ^ Module.finrank ℝ E * (((2 * r : ℝ≥0) : ℝ) / ε) ^ (Module.finrank ℝ E : ℝ)) := by
  refine (coveringNumber_le_of_subset_closedBall Subset.rfl).trans ?_
  have h1 : (1 : ℝ≥0∞) + 2 * r / ε = ((1 + 2 * r / ε : ℝ≥0) : ℝ≥0∞) := by
    rw [ENNReal.coe_add, ENNReal.coe_div hε.ne', ENNReal.coe_mul]
    norm_num
  have h2 : (1 : ℝ≥0) ≤ 2 * r / ε := (one_le_div hε).2 hεr
  rw [h1, ← ENNReal.coe_pow, ← ENNReal.ofReal_coe_nnreal]
  rw [Real.rpow_natCast, ← mul_pow]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [NNReal.coe_pow]
  gcongr
  have h3 : (1 : ℝ) ≤ 2 * r / ε := by exact_mod_cast h2
  push_cast
  linarith

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [NormedSpace ℝ E] in
private lemma coveringNumber_closedBall_le_one :
    coveringNumber (2 * r) (closedBall x₀ r) ≤ 1 :=
  coveringNumber_le_one_of_ediam_le 
    (ediam_closedBall_le.trans_eq (by rw [ENNReal.ofReal_coe_nnreal, ENNReal.coe_mul]; rfl))

/-- **The Wasserstein law of large numbers in a normed space of dimension `m ≥ 3`**: for a law
carried by a ball of radius `r`,
`E W₁(μₙ, μ) ≤ (8 + 8 √(2 ^ m) / (m - 2)) 2 r n ^ (-1/m)`. -/
theorem lintegral_wassersteinEDist_one_empiricalFiniteMeasure_le_of_two_lt_finrank
    (hX : ∀ k, HasLaw (X k) μ P) (hind : Pairwise fun k l ↦ X k ⟂ᵢ[P] X l)
    (hμ : ∀ᵐ x ∂μ, x ∈ closedBall x₀ r) (hm : 2 < Module.finrank ℝ E) :
    ∫⁻ ω, wassersteinEDist 1 (empiricalFiniteMeasure fun k ↦ X k ω : Measure E) μ ∂P ≤
      ENNReal.ofReal ((8 + 8 * √(2 ^ Module.finrank ℝ E) / (Module.finrank ℝ E - 2)) * (2 * r) *
        (Fintype.card κ : ℝ) ^ (-(Module.finrank ℝ E : ℝ)⁻¹)) := by
  have := FiniteDimensional.completeSpace ℝ E
  simpa using lintegral_wassersteinEDist_one_empiricalFiniteMeasure_le_of_two_lt hX hind hμ
    coveringNumber_closedBall_le_one (by positivity) coveringNumber_closedBall_le
    (by exact_mod_cast hm)

/-- **The Wasserstein law of large numbers in a normed plane**: for a law carried by a ball of
radius `r`, `E W₁(μₙ, μ) ≤ (8 + 4 log n) 2 r n ^ (-1/2)`. -/
theorem lintegral_wassersteinEDist_one_empiricalFiniteMeasure_le_of_finrank_eq_two
    (hX : ∀ k, HasLaw (X k) μ P) (hind : Pairwise fun k l ↦ X k ⟂ᵢ[P] X l)
    (hμ : ∀ᵐ x ∂μ, x ∈ closedBall x₀ r) (hm : Module.finrank ℝ E = 2) :
    ∫⁻ ω, wassersteinEDist 1 (empiricalFiniteMeasure fun k ↦ X k ω : Measure E) μ ∂P ≤
      ENNReal.ofReal ((8 + 4 * Real.log (Fintype.card κ)) * (2 * r) / √(Fintype.card κ)) := by
  have := FiniteDimensional.completeSpace ℝ E
  have hN (ε : ℝ≥0) (hε : 0 < ε) (hεr : ε ≤ 2 * r) :
      (coveringNumber ε (closedBall x₀ r) : ℝ≥0∞) ≤
        ENNReal.ofReal (4 * (((2 * r : ℝ≥0) : ℝ) / ε) ^ (2 : ℝ)) := by
    have := coveringNumber_closedBall_le (x₀ := x₀) ε hε hεr
    rw [hm] at this
    norm_num at this ⊢
    exact this
  refine (lintegral_wassersteinEDist_one_empiricalFiniteMeasure_le_of_eq_two hX hind hμ
    coveringNumber_closedBall_le_one zero_le_four hN).trans_eq ?_
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
  norm_num

end NormedSpace

end MeasureTheory
