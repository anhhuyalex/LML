/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.TransportCostConcentration
public import LeanMachineLearning.SpinGlasses.Talagrand.Assignment.EmpiricalMeasures
import LeanMachineLearning.SpinGlasses.Talagrand.Assignment.RowRatioDecoupling
import LeanMachineLearning.ForMathlib.MeasureTheory.Constructions.Pi
import LeanMachineLearning.ForMathlib.MeasureTheory.Constructions.PiRowColumnPerm
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.AverageLipschitz
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Moment.BoundedMoments
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Pi.CoordinateAverageBound
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.CovarianceDecoupling
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Replica.ExchangeableAverage
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.PiUpdate
import LeanMachineLearning.ForMathlib.Probability.Gibbs.LogPartitionRemovedTerm
import LeanMachineLearning.SpinGlasses.Talagrand.Assignment.Decoupling
import Mathlib.Algebra.Order.Chebyshev
public import TauCeti.MeasureTheory.OptimalTransport.Cost.Basic
public import TauCeti.Probability.Process.EmpiricalMeasure
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.TransportCostQuadratic
import LeanMachineLearning.ForMathlib.Probability.Distributions.ExpNegUniformMoments
import LeanMachineLearning.ForMathlib.Probability.Moments.IndependentSum.RandomWeightedSum
import LeanMachineLearning.SpinGlasses.Talagrand.Assignment.CavityRatioMonotonicity
import LeanMachineLearning.SpinGlasses.Talagrand.Assignment.MatrixExchangeability

/-!
# Concentration of the cavity ratios at a fixed size (Talagrand, Section 7.5)

This file gives the estimates of Section 7.5 of Talagrand's *Mean Field Models for Spin Glasses*
(Volume I) that hold for every finite matrix of i.i.d. uniform-cost weights at scale `γ`, with
explicit constants. The limits `N → ∞` are in
`LeanMachineLearning/SpinGlasses/Talagrand/Assignment/EmpiricalConcentration.lean`.

## Main statements

1. **Fourth moment of the row ratio `w`:** `integral_pow_four_cavityW_le_uniformCost`, derived
   from (7.28) and Lemma 7.4.8 (`integral_rpow_neg_sum_mul_pi_le`).
2. **Lemmas 7.5.3 and 7.5.11 in `ℝ≥0∞` form:** `lintegral_edist_sq_inv_one_add_uniformCost_le` and
   `lintegral_edist_sq_inv_sum_le_uniformCost`.
3. **Lemma 7.5.4 and Corollary 7.5.5 for Lipschitz functions, with a rate:**
   `abs_integral_mul_sub_bar_u_le_uniformCost` and `integral_sq_empirical_sub_bar_u_le_uniformCost`
   for the column ratios, `abs_integral_mul_sub_bar_w_le_uniformCost` and
   `integral_sq_empirical_sub_bar_w_le_uniformCost` for the row ratios truncated at `b`. The second
   statement of each pair follows from the first one and an exact identity for exchangeable indices,
   `integral_sq_average_colRatio_sub_eq` and `integral_sq_average_rowRatio_sub_eq`.
4. **Lemmas 7.5.7, 7.5.8 and 7.5.12:** `ae_transportCost_edist_sq_map_inv_one_add_muPrime_le` and
   `ae_transportCost_edist_sq_map_inv_sum_nuPrime_le` bound the distance of the laws `μ̄`, `ν̄` of
   one matrix to their mean laws `μ'`, `ν'`, and `lintegral_enorm_rpow_nuPrime_le` bounds the
   moments of `ν'`.

## References

* [M. Talagrand, *Mean Field Models for Spin Glasses*, Vol. I, 2011], Section 7.5.
-/

@[expose] public section

open TauCeti

open Finset MeasureTheory ProbabilityTheory Real Filter
open scoped EmbeddingSum SpinGlasses.Assignment ENNReal

namespace SpinGlasses

/-! ### Section 1: Fourth moment of the row ratio `w` (used in (7.80)) -/

/-- Almost every weight matrix has all its entries at least `exp (-γ)`. -/
lemma ae_forall_forall_exp_neg_le_weightMatrixLaw {ι κ : Type*} [Fintype ι] [Fintype κ]
    {γ : ℝ} (hγ : 0 ≤ γ) : ∀ᵐ a ∂weightMatrixLaw[ι, κ, γ], ∀ x y, exp (-γ) ≤ a x y :=
  ae_forall_forall_pi_pi ((ae_map_exp_neg_mul_mem_Icc hγ).mono fun _ ht => ht.1)

/-- The mean of the squared distances of two finite families of real numbers. -/
private lemma inv_card_mul_sum_edist_sq {ι : Type*} [Fintype ι] [Nonempty ι] (w w' : ι → ℝ) :
    (Fintype.card ι : ℝ≥0∞)⁻¹ * ∑ k, edist (w k) (w' k) ^ 2 =
      ENNReal.ofReal ((Fintype.card ι : ℝ)⁻¹ * ∑ k, (w k - w' k) ^ 2) := by
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_inv_of_pos (by positivity),
    ENNReal.ofReal_natCast, ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _]
  simp only [Real.edist_sq_eq_ofReal]

/-- A sum over `S` is a sum over all indices after the two families are extended by zero. -/
private lemma sum_univ_indicator {ι : Type*} [Fintype ι] (S : Finset ι) (w w' : ι → ℝ)
    (φ : ι → ℝ → ℝ → ℝ) (h0 : ∀ k, φ k 0 0 = 0) :
    ∑ k, φ k ((S : Set ι).indicator w k) ((S : Set ι).indicator w' k) =
      ∑ k ∈ S, φ k (w k) (w' k) := by
  rw [← Finset.sum_subset (subset_univ S) fun k _ hk => by simp [hk, h0]]
  exact sum_congr rfl fun k hk => by simp [hk]

private lemma inv_one_add_mem_Icc {x : ℝ} (hx : 0 ≤ x) : (1 + x)⁻¹ ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨by positivity, inv_le_one_of_one_le₀ (by linarith)⟩

private lemma sq_sub_le_sq_of_mem_Icc {x y C : ℝ} (hx : x ∈ Set.Icc 0 C) (hy : y ∈ Set.Icc 0 C) :
    (x - y) ^ 2 ≤ C ^ 2 :=
  sq_le_sq' (by linarith [hx.1, hy.2]) (by linarith [hx.2, hy.1])

section FourthMoment

variable {ι κ : Type*} [DecidableEq ι] [Fintype ι] [Fintype κ]

omit [Fintype ι] in
/-- Conditional 4th-moment bound for `w_{S,T}(i)` when row `i` is resampled from a law `ρ`
satisfying (W0) and (W3). From (7.28) and Lemma 7.4.8 (`integral_rpow_neg_sum_mul_pi_le`). -/
theorem integral_pow_four_cavityW_update_le {ρ : Measure ℝ} [IsProbabilityMeasure ρ]
    (h01 : ∀ᵐ t ∂ρ, t ∈ Set.Icc (0 : ℝ) 1) {θ : ℝ} (hθ : 0 ≤ θ)
    (hL : ∀ t, 1 ≤ t → ∫ x, exp (-(t * x)) ∂ρ ≤ t ^ (-θ))
    {S : Finset ι} {T : Finset κ} {i : ι} (hi : i ∈ S)
    (a : ι → κ → ℝ) (ha : ∀ x ∈ S.erase i, ∀ y ∈ T, 0 < a x y)
    {s : ℝ} (hs : s ≤ (T.card - (S.erase i).card : ℕ)) (hθs : 8 ≤ θ * s) :
    ∫ b, rowRatio[Function.update a i b](S, T, i) ^ 4 ∂(Measure.pi fun _ : κ => ρ) ≤
      2 * (exp 1 / (θ * s)) ^ 4 := by
  classical
  have hsp : 0 < s := pos_of_mul_pos_right (by linarith) hθ
  have hcard := (Nat.sub_pos_iff_lt.1 (Nat.cast_pos.1 (hsp.trans_le hs))).le
  have hZ : Z[a](S.erase i, T) ≠ 0 := (Finset.embeddingSum_pos ha hcard).ne'
  have hu := colRatios_mem_Icc fun x hx y hy => (ha x hx y hy).le
  obtain ⟨hpos, -, hle⟩ := integral_rpow_neg_sum_mul_pi_le h01 hθ hL (fun j => (hu j).1)
    (fun j => (hu j).2) (hs.trans_eq (sum_colRatios hZ).symm) (q := 4) (by norm_num) (by linarith)
  refine (integral_congr_ae (hpos.mono fun b hb => ?_)).trans_le
    (hle.trans_eq (by rw [← rpow_natCast]; norm_num))
  simp only [embeddingSum_erase_row_div_update_eq hi hZ, one_div, rpow_neg hb.le, inv_pow,
    rpow_ofNat]

/-- Unconditional 4th-moment bound for `w_{S,T}(i)` for any weight law supported on `[c, 1]`
(`c > 0`) satisfying (W3). The bound is independent of `c`. -/
theorem integral_pow_four_cavityW_le {ρ : Measure ℝ} [IsProbabilityMeasure ρ]
    {c : ℝ} (hc : 0 < c) (hbox : ∀ᵐ t ∂ρ, t ∈ Set.Icc c 1) {θ : ℝ} (hθ : 0 ≤ θ)
    (hL : ∀ t, 1 ≤ t → ∫ x, exp (-(t * x)) ∂ρ ≤ t ^ (-θ))
    {S : Finset ι} {T : Finset κ} {i : ι} (hi : i ∈ S)
    {s : ℝ} (hs : s ≤ (T.card - (S.erase i).card : ℕ)) (hθs : 8 ≤ θ * s) :
    ∫ a, rowRatio[a](S, T, i) ^ 4 ∂(Measure.pi fun _ : ι => Measure.pi fun _ : κ => ρ) ≤
      2 * (exp 1 / (θ * s)) ^ 4 := by
  have hsp : 0 < s := pos_of_mul_pos_right (by linarith) hθ
  let P := Measure.pi fun _ : ι => Measure.pi fun _ : κ => ρ
  have hlower : ∀ᵐ t ∂ρ, c ≤ t := hbox.mono fun _ ht => ht.1
  have hint := integrable_rowRatio_pow (ι := ι) hc hlower hi
    (card_le_card_of_pos_sub_card_erase hi (hsp.trans_le hs)) 4
  rw [integral_pi_eq_integral_update _ i hint]
  calc ∫ a, ∫ b, rowRatio[Function.update a i b](S, T, i) ^ 4 ∂(Measure.pi fun _ : κ => ρ) ∂P
      ≤ ∫ _ : ι → κ → ℝ, (2 * (exp 1 / (θ * s)) ^ 4) ∂P :=
        integral_mono_ae (integrable_update_pi _ i hint).integral_prod_left (integrable_const _)
          ((ae_forall_forall_pi_pi hlower).mono fun a ha => integral_pow_four_cavityW_update_le
            (hbox.mono fun _ ht => ⟨hc.le.trans ht.1, ht.2⟩) hθ hL hi a
            (fun x _ y _ => hc.trans_le (ha x y)) hs hθs)
    _ = 2 * (exp 1 / (θ * s)) ^ 4 := by simp

/-- **Uniform-cost 4th-moment bound for `w_{S,T}(i)`** (used in (7.80)). For `γ ≥ 1`,
`s ≤ |T| - |S - i|` and `16 γ ≤ s`, `E w_{S,T}(i)⁴ ≤ 2 (2 e γ / s)⁴ ≤ 2 (e / 8)⁴`. -/
theorem integral_pow_four_cavityW_le_uniformCost {γ : ℝ} (hγ : 1 ≤ γ)
    {S : Finset ι} {T : Finset κ} {i : ι} (hi : i ∈ S)
    {s : ℝ} (hs : s ≤ (T.card - (S.erase i).card : ℕ)) (hγs : 16 * γ ≤ s) :
    ∫ a, rowRatio[a](S, T, i) ^ 4 ∂weightMatrixLaw[ι, κ, γ] ≤
      2 * (2 * exp 1 * γ / s) ^ 4 := by
  have hγ0 : 0 < γ := zero_lt_one.trans_le hγ
  have hθs : 8 ≤ (2 * γ)⁻¹ * s := by
    rw [← div_eq_inv_mul]
    exact (le_div_iff₀ (by positivity)).2 (by linarith)
  have h := integral_pow_four_cavityW_le (exp_pos (-γ)) (ae_map_exp_neg_mul_mem_Icc hγ0.le)
    (by positivity) (fun t ht => integral_exp_neg_mul_map_exp_neg_mul_le hγ ht) hi hs hθs
  refine h.trans_eq ?_
  congr 2
  field_simp

/-- **Lintegral 4th-moment bound for `w_{S,T}(i)`**, convenient for the truncation estimate
  (7.80). -/
theorem lintegral_ofReal_pow_four_cavityW_le_uniformCost {γ : ℝ} (hγ : 1 ≤ γ)
    {S : Finset ι} {T : Finset κ} {i : ι} (hi : i ∈ S)
    {s : ℝ} (hs : s ≤ (T.card - (S.erase i).card : ℕ)) (hγs : 16 * γ ≤ s) :
    ∫⁻ a, ENNReal.ofReal (rowRatio[a](S, T, i) ^ 4) ∂weightMatrixLaw[ι, κ, γ] ≤
      ENNReal.ofReal (2 * (2 * exp 1 * γ / s) ^ 4) := by
  have hγ0 : 0 < γ := zero_lt_one.trans_le hγ
  have hint := integrable_rowRatio_pow (ι := ι) (exp_pos (-γ))
    ((ae_map_exp_neg_mul_mem_Icc hγ0.le).mono fun _ ht => ht.1) hi
    (card_le_card_of_pos_sub_card_erase hi (by linarith)) 4
  rw [← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun a => by positivity)]
  exact ENNReal.ofReal_le_ofReal (integral_pow_four_cavityW_le_uniformCost hγ hi hs hγs)

end FourthMoment

/-! ### Section 2: Lemma 7.5.3 and Lemma 7.5.11 in `ℝ≥0∞` form for uniform-cost weights -/

section UniformCostReciprocalBounds

variable {ι : Type*} [Fintype ι] {γ : ℝ}

/-- The map `c ↦ (1 + ∑ k ∈ S, c k * w k)⁻¹` takes values in `[0, 1]`, so the square of a difference
of two such maps is at most `1`. -/
private lemma ae_sq_inv_one_add_sub_le_one (hγ : 0 ≤ γ) {S : Finset ι} {w w' : ι → ℝ}
    (hw : ∀ k ∈ S, 0 ≤ w k) (hw' : ∀ k ∈ S, 0 ≤ w' k) :
    ∀ᵐ c ∂(Measure.pi fun _ : ι => weightLaw[γ]),
      ((1 + ∑ k ∈ S, c k * w k)⁻¹ - (1 + ∑ k ∈ S, c k * w' k)⁻¹) ^ 2 ≤ 1 :=
  (ae_forall_pos_pi_weightLaw hγ).mono fun _ hc =>
    (sq_sub_le_sq_of_mem_Icc
      (inv_one_add_mem_Icc (sum_nonneg fun k hk => mul_nonneg (hc k).le (hw k hk)))
      (inv_one_add_mem_Icc (sum_nonneg fun k hk => mul_nonneg (hc k).le (hw' k hk)))).trans_eq
      (one_pow 2)

private lemma integrable_sq_inv_one_add_sub (hγ : 0 ≤ γ) {S : Finset ι} {w w' : ι → ℝ}
    (hw : ∀ k ∈ S, 0 ≤ w k) (hw' : ∀ k ∈ S, 0 ≤ w' k) :
    Integrable (fun c => ((1 + ∑ k ∈ S, c k * w k)⁻¹ - (1 + ∑ k ∈ S, c k * w' k)⁻¹) ^ 2)
      (Measure.pi fun _ : ι => weightLaw[γ]) :=
  Integrable.of_bound (by fun_prop) 1 ((ae_sq_inv_one_add_sub_le_one hγ hw hw').mono fun c hc => by
    rwa [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)])

/-- **Lemma 7.5.3 (7.64) for the uniform-cost weights, for sums over a set `S` of indices.** If
`w, w' ≥ 0` on `S`, then
`E ((1 + ∑ c w)⁻¹ - (1 + ∑ c w')⁻¹)² ≤ (1 / (2γ) + |S| / γ²) ∑ (w - w')²`. -/
private theorem integral_sq_inv_one_add_sub_le_uniformCost (hγ0 : 0 < γ) {S : Finset ι}
    {w w' : ι → ℝ} (hw : ∀ k ∈ S, 0 ≤ w k) (hw' : ∀ k ∈ S, 0 ≤ w' k) :
    ∫ c, ((1 + ∑ k ∈ S, c k * w k)⁻¹ - (1 + ∑ k ∈ S, c k * w' k)⁻¹) ^ 2
        ∂(Measure.pi fun _ : ι => weightLaw[γ]) ≤
      (1 / (2 * γ) + #S / γ ^ 2) * ∑ k ∈ S, (w k - w' k) ^ 2 := by
  have h := integral_sq_inv_one_add_sub_pi_le
    ((ae_map_exp_neg_mul hγ0.le).mono fun _ ht => Set.Ioc_subset_Icc_self ht)
    (integral_map_exp_neg_mul_le hγ0) (integral_sq_map_exp_neg_mul_le hγ0)
    (w := (S : Set ι).indicator w) (w' := (S : Set ι).indicator w')
    (Set.indicator_nonneg hw) (Set.indicator_nonneg hw')
  have hsum : ∀ c v : ι → ℝ, ∑ k, c k * (S : Set ι).indicator v k = ∑ k ∈ S, c k * v k :=
    fun _ v => sum_univ_indicator S v v (fun k x _ => _ * x) fun _ => mul_zero _
  simp only [hsum, sum_univ_indicator S w w' (fun _ x y => (x - y) ^ 2) (by simp),
    sum_univ_indicator S w w' (fun _ x y => x - y) (by simp), one_div] at h
  refine h.trans ?_
  calc (2 * γ)⁻¹ * ∑ k ∈ S, (w k - w' k) ^ 2 + γ⁻¹ ^ 2 * (∑ k ∈ S, (w k - w' k)) ^ 2
      ≤ (2 * γ)⁻¹ * ∑ k ∈ S, (w k - w' k) ^ 2 +
          γ⁻¹ ^ 2 * (#S * ∑ k ∈ S, (w k - w' k) ^ 2) := by
        gcongr; exact sq_sum_le_card_mul_sum_sq
    _ = (1 / (2 * γ) + #S / γ ^ 2) * ∑ k ∈ S, (w k - w' k) ^ 2 := by field_simp

/-- **Lemma 7.5.3 (7.64) (uniform-cost `ℝ≥0∞` form).** For every `γ > 0` and `w, w' ≥ 0`, with
`n = card ι`, the mean of `edist (1 + ∑ a w)⁻¹ (1 + ∑ a w')⁻¹ ^ 2` is at most
`(n / (2γ) + (n / γ)²)` times the mean of `edist (w k) (w' k) ^ 2`. If `γ = β n`, the factor is
`1 / (2β) + 1 / β²`. The book has `L / β²`, which is the same for bounded `β`. -/
theorem lintegral_edist_sq_inv_one_add_uniformCost_le [Nonempty ι] (hγ : 0 < γ) {w w' : ι → ℝ}
    (hw : 0 ≤ w) (hw' : 0 ≤ w') :
    ∫⁻ a, edist ((1 + ∑ k, a k * w k)⁻¹) ((1 + ∑ k, a k * w' k)⁻¹) ^ 2
        ∂(Measure.pi fun _ : ι => weightLaw[γ]) ≤
      ENNReal.ofReal ((Fintype.card ι : ℝ) / (2 * γ) + ((Fintype.card ι : ℝ) / γ) ^ 2) *
        ((Fintype.card ι : ℝ≥0∞)⁻¹ * ∑ k : ι, edist (w k) (w' k) ^ 2) := by
  rw [lintegral_edist_sq_eq_ofReal_integral (integrable_sq_inv_one_add_sub (S := univ) hγ.le
    (fun k _ => hw k) fun k _ => hw' k), inv_card_mul_sum_edist_sq,
    ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ((integral_sq_inv_one_add_sub_le_uniformCost (S := univ) hγ
    (fun k _ => hw k) fun k _ => hw' k).trans_eq ?_)
  rw [card_univ]
  field_simp

omit [Fintype ι] in
/-- If all `r j ≥ exp (-γ)` and `∑ u ≥ s > 0`, then `(∑ r u)⁻¹` is at most `(exp (-γ) s)⁻¹`. -/
private lemma inv_sum_mul_mem_Icc {s : ℝ} (hs0 : 0 < s) {T : Finset ι} {r u : ι → ℝ}
    (hr : ∀ j, exp (-γ) ≤ r j) (hu : ∀ j ∈ T, 0 ≤ u j) (hs : s ≤ ∑ j ∈ T, u j) :
    (∑ j ∈ T, r j * u j)⁻¹ ∈ Set.Icc 0 (exp (-γ) * s)⁻¹ := by
  have h : exp (-γ) * s ≤ ∑ j ∈ T, r j * u j := calc
    exp (-γ) * s ≤ exp (-γ) * ∑ j ∈ T, u j := by gcongr
    _ = ∑ j ∈ T, exp (-γ) * u j := mul_sum _ _ _
    _ ≤ ∑ j ∈ T, r j * u j := sum_le_sum fun j hj => mul_le_mul_of_nonneg_right (hr j) (hu j hj)
  have hpos : 0 < exp (-γ) * s := by positivity
  exact ⟨inv_nonneg.2 (hpos.le.trans h), inv_anti₀ hpos h⟩

private lemma integrable_sq_inv_sum_sub (hγ : 0 ≤ γ) {s : ℝ} (hs0 : 0 < s) {T : Finset ι}
    {u v : ι → ℝ} (hu : ∀ j ∈ T, 0 ≤ u j) (hv : ∀ j ∈ T, 0 ≤ v j) (hsu : s ≤ ∑ j ∈ T, u j)
    (hsv : s ≤ ∑ j ∈ T, v j) :
    Integrable (fun r => ((∑ j ∈ T, r j * u j)⁻¹ - (∑ j ∈ T, r j * v j)⁻¹) ^ 2)
      (Measure.pi fun _ : ι => weightLaw[γ]) := by
  have hr : ∀ᵐ r ∂(Measure.pi fun _ : ι => weightLaw[γ]), ∀ j, exp (-γ) ≤ r j :=
    ae_all_iff.2 fun _ => Measure.tendsto_eval_ae_ae.eventually
      ((ae_map_exp_neg_mul_mem_Icc hγ).mono fun _ ht => ht.1)
  refine Integrable.of_bound (by fun_prop) ((exp (-γ) * s)⁻¹ ^ 2) (hr.mono fun r hr => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact sq_sub_le_sq_of_mem_Icc (inv_sum_mul_mem_Icc hs0 hr hu hsu)
    (inv_sum_mul_mem_Icc hs0 hr hv hsv)

/-- **Lemma 7.5.11 (7.77) for the uniform-cost weights, in real form.** If `∑ u = ∑ u'`, then
`E ((∑ a u)⁻¹ - (∑ a u')⁻¹)²` is at most a constant times `∑ (u - u')²`. -/
private theorem integral_sq_inv_sum_sub_le_uniformCost {s : ℝ} (hγ : 1 ≤ γ) (hγs : 24 * γ ≤ s)
    {u u' : ι → ℝ} (hu : ∀ l, u l ∈ Set.Icc (0 : ℝ) 1) (hu' : ∀ l, u' l ∈ Set.Icc (0 : ℝ) 1)
    (heq : ∑ l, u l = ∑ l, u' l) (hs : s + 2 ≤ ∑ l, u l) :
    ∫ a, ((∑ l, a l * u l)⁻¹ - (∑ l, a l * u' l)⁻¹) ^ 2 ∂(Measure.pi fun _ : ι => weightLaw[γ]) ≤
      (2 * (2 * exp 1) ^ 4 * γ ^ 3 / s ^ 4 +
        80 * (2 * exp 1) ^ 6 * (Fintype.card ι : ℝ) * γ ^ 4 / s ^ 6) * ∑ l, (u l - u' l) ^ 2 := by
  have hγ0 : 0 < γ := zero_lt_one.trans_le hγ
  have hs0 : 0 < s := by linarith
  have h := integral_sq_inv_sub_inv_le
    ((ae_map_exp_neg_mul hγ0.le).mono fun _ ht => Set.Ioc_subset_Icc_self ht)
    (integral_map_exp_neg_mul_le hγ0) (integral_sq_map_exp_neg_mul_le hγ0) (by positivity)
    (fun t ht => integral_exp_neg_mul_map_exp_neg_mul_le hγ ht)
    (fun l => (hu l).1) (fun l => (hu l).2) (fun l => (hu' l).1) (fun l => (hu' l).2)
    hs (heq ▸ hs) (by rw [← div_eq_inv_mul, le_div_iff₀ (by positivity)]; linarith)
  have hdiff0 : ∑ l, (u l - u' l) = 0 := by rw [sum_sub_distrib, heq, sub_self]
  have hcomm : ∀ a v : ι → ℝ, 1 / ∑ l, v l * a l = (∑ l, a l * v l)⁻¹ := fun a v => by
    simp only [one_div, mul_comm]
  have hCS : (∑ l, |u l - u' l|) ^ 2 ≤ Fintype.card ι * ∑ l, (u l - u' l) ^ 2 := by
    simpa [sq_abs] using sq_sum_le_card_mul_sum_sq (s := univ) (f := fun l => |u l - u' l|)
  have hpow (k : ℕ) : (exp 1 / ((2 * γ)⁻¹ * s)) ^ k = (2 * exp 1) ^ k * (γ / s) ^ k := by
    rw [← mul_pow]; congr 1; field_simp
  simp only [hcomm, hdiff0] at h
  refine h.trans ((add_le_add le_rfl (mul_le_mul_of_nonneg_left hCS (by positivity))).trans_eq ?_)
  rw [hpow, hpow]
  field_simp
  ring

/-- **Lemma 7.5.11 (uniform-cost `ℝ≥0∞` form, equal-sum case).** For `γ ≥ 1`, `24 * γ ≤ s`,
and `u, u' : κ → ℝ` with `u, u' ∈ [0, 1]`, `∑ u = ∑ u'` and `s + 2 ≤ ∑ u`,
`∫⁻ a, edist ((∑ l, a l * u l)⁻¹) ((∑ l, a l * u' l)⁻¹) ^ 2 ∂ρ_γ^κ ≤
  ENNReal.ofReal (C_w * (γ / s) ^ 3 * (card κ / s) * (1 + card κ / s ^ 2 * (γ / s))) *
    ((card κ)⁻¹ * ∑ l, edist (u l) (u' l) ^ 2)`.
When `s = α N / 2`, `γ = β N` and `M = card κ = ⌊N(1+α)⌋`, this gives `L β³ / α⁶` (actually
`L (1 + α) β³ / α⁴` + `L (1 + α)² β⁴ / α⁶`). -/
theorem lintegral_edist_sq_inv_sum_le_uniformCost {κ : Type*} [Fintype κ] [Nonempty κ]
    {s : ℝ} (hγ : 1 ≤ γ) (hγs : 24 * γ ≤ s)
    {u u' : κ → ℝ} (hu : ∀ l, u l ∈ Set.Icc (0 : ℝ) 1) (hu' : ∀ l, u' l ∈ Set.Icc (0 : ℝ) 1)
    (heq : ∑ l, u l = ∑ l, u' l) (hs : s + 2 ≤ ∑ l, u l) :
    ∫⁻ a, edist ((∑ l, a l * u l)⁻¹) ((∑ l, a l * u' l)⁻¹) ^ 2
        ∂(Measure.pi fun _ : κ => weightLaw[γ]) ≤
      ENNReal.ofReal ((2 * (2 * exp 1) ^ 4 * (Fintype.card κ : ℝ) * γ ^ 3 / s ^ 4 +
        80 * (2 * exp 1) ^ 6 * (Fintype.card κ : ℝ) ^ 2 * γ ^ 4 / s ^ 6)) *
        ((Fintype.card κ : ℝ≥0∞)⁻¹ * ∑ l : κ, edist (u l) (u' l) ^ 2) := by
  have hγ0 : 0 < γ := zero_lt_one.trans_le hγ
  have hs0 : 0 < s := by linarith
  rw [lintegral_edist_sq_eq_ofReal_integral (integrable_sq_inv_sum_sub (T := univ) hγ0.le hs0
    (fun l _ => (hu l).1) (fun l _ => (hu' l).1) (by linarith) (by linarith)),
    inv_card_mul_sum_edist_sq, ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal
    ((integral_sq_inv_sum_sub_le_uniformCost hγ hγs hu hu' heq hs).trans_eq ?_)
  field_simp

/-- **Moments of the inverse of a random weighted sum.** For `γ ≥ 1`, `q > 0` and coefficients
`u ∈ [0, 1]` with `4 q γ ≤ s ≤ ∑ u`, the moment of order `q` of `(∑ₗ a(ℓ) u(ℓ))⁻¹`, for i.i.d.
weights `a(ℓ) = exp (-γ X_ℓ)`, is at most `2 (2 e γ / s) ^ q`. This is Lemma 7.4.8. -/
theorem lintegral_enorm_inv_sum_rpow_le {ι : Type*} [Fintype ι] {γ s q : ℝ} (hγ : 1 ≤ γ)
    {u : ι → ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hus : s ≤ ∑ l, u l) (hq : 0 < q)
    (hs : 4 * q * γ ≤ s) :
    ∫⁻ a, ‖(∑ l, a l * u l)⁻¹‖ₑ ^ q ∂(Measure.pi fun _ : ι => weightLaw[γ]) ≤
      ENNReal.ofReal (2 * (2 * exp 1 * γ / s) ^ q) := by
  have hγ0 : 0 < γ := one_pos.trans_le hγ
  have hθs : 2 * q ≤ (2 * γ)⁻¹ * s := by
    rw [← div_eq_inv_mul, le_div_iff₀ (by positivity)]
    linarith
  obtain ⟨hpos, hint, hle⟩ := integral_rpow_neg_sum_mul_pi_le
    ((ae_map_exp_neg_mul hγ0.le).mono fun _ ht => Set.Ioc_subset_Icc_self ht)
    (by positivity : (0 : ℝ) ≤ (2 * γ)⁻¹)
    (fun t ht => integral_exp_neg_mul_map_exp_neg_mul_le hγ ht) hu0 hu1 hus hq hθs
  have hrew : ∀ᵐ a ∂(Measure.pi fun _ : ι => weightLaw[γ]),
      ‖(∑ l, a l * u l)⁻¹‖ₑ ^ q = ENNReal.ofReal ((∑ l, u l * a l) ^ (-q)) := by
    filter_upwards [hpos] with a ha
    simp_rw [mul_comm (a _)]
    rw [Real.eNorm_eq_ofReal (inv_nonneg.2 ha.le),
      ENNReal.ofReal_rpow_of_nonneg (inv_nonneg.2 ha.le) hq.le, inv_rpow ha.le, rpow_neg ha.le]
  rw [lintegral_congr_ae hrew,
    ← ofReal_integral_eq_lintegral_ofReal hint (hpos.mono fun a ha => rpow_nonneg ha.le _)]
  refine ENNReal.ofReal_le_ofReal (hle.trans_eq ?_)
  congr 2
  field_simp

/-- **Fourth moment of the inverse of a random weighted sum**, the case `q = 4` of
`lintegral_enorm_inv_sum_rpow_le`. -/
theorem lintegral_enorm_inv_sum_pow_four_le {ι : Type*} [Fintype ι] {γ s : ℝ} (hγ : 1 ≤ γ)
    {u : ι → ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hus : s ≤ ∑ l, u l) (hs : 16 * γ ≤ s) :
    ∫⁻ a, ‖(∑ l, a l * u l)⁻¹‖ₑ ^ (4 : ℝ) ∂(Measure.pi fun _ : ι => weightLaw[γ]) ≤
      ENNReal.ofReal (2 * (2 * exp 1 * γ / s) ^ 4) := by
  simpa only [← rpow_natCast, Nat.cast_ofNat] using
    lintegral_enorm_inv_sum_rpow_le hγ hu0 hu1 hus four_pos (by linarith)

end UniformCostReciprocalBounds

/-! ### Section 3: Lemma 7.5.4, Corollary 7.5.5 and Corollary 7.5.6 -/

section Lemma754

variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ] [Fintype ι] [Fintype κ]

/-- **Mean square of the average over the columns.** For a bounded measurable `f` and
`B a = ∫ f dμ̄`, where `μ̄` is the law of `(1 + ∑ k ∈ S, c k * w(k))⁻¹` for fresh weights `c`, the
expectation of `(|T|⁻¹ ∑_{j ∈ T} f(u(j)) - B)²` is the combination of one diagonal and one
off-diagonal term given by the exchangeability of the columns. -/
theorem integral_sq_average_colRatio_sub_eq (γ : ℝ) {S : Finset ι} {T : Finset κ} {j₁ j₂ : κ}
    (hj₁ : j₁ ∈ T) (hj₂ : j₂ ∈ T) (hne : j₁ ≠ j₂) {f : ℝ → ℝ} (hf : Measurable f) {C : ℝ}
    (hC : ∀ x, |f x| ≤ C) :
    ∫ a, ((#T : ℝ)⁻¹ * ∑ j ∈ T, f (colRatio[a](S, T, j)) -
        ∫ c, f (1 + ∑ k ∈ S, c k * rowRatio[a](S, T, k))⁻¹
          ∂(Measure.pi fun _ : ι => weightLaw[γ])) ^ 2
        ∂weightMatrixLaw[ι, κ, γ] =
      (#T : ℝ)⁻¹ * ∫ a, (f (colRatio[a](S, T, j₁)) -
          ∫ c, f (1 + ∑ k ∈ S, c k * rowRatio[a](S, T, k))⁻¹
            ∂(Measure.pi fun _ : ι => weightLaw[γ])) ^ 2
          ∂weightMatrixLaw[ι, κ, γ] +
        ((#T : ℝ) - 1) / #T * ∫ a, (f (colRatio[a](S, T, j₁)) -
            ∫ c, f (1 + ∑ k ∈ S, c k * rowRatio[a](S, T, k))⁻¹
              ∂(Measure.pi fun _ : ι => weightLaw[γ])) *
          (f (colRatio[a](S, T, j₂)) -
            ∫ c, f (1 + ∑ k ∈ S, c k * rowRatio[a](S, T, k))⁻¹
              ∂(Measure.pi fun _ : ι => weightLaw[γ]))
          ∂weightMatrixLaw[ι, κ, γ] := by
  have hU : ∀ j, Measurable fun a : ι → κ → ℝ => colRatio[a](S, T, j) := measurable_colRatio S T
  have hW : Measurable fun (a : ι → κ → ℝ) k => rowRatio[a](S, T, k) :=
    measurable_pi_iff.2 (measurable_rowRatio S T)
  have hY : Measurable (Function.uncurry fun (w c : ι → ℝ) => (1 + ∑ k ∈ S, c k * w k)⁻¹) := by
    fun_prop
  have hΦ : ∀ σ : Equiv.Perm κ, MeasurePreserving (fun (a : ι → κ → ℝ) i j => a i (σ j))
      weightMatrixLaw[ι, κ, γ] weightMatrixLaw[ι, κ, γ] := fun σ =>
    measurePreserving_pi _ _ fun _ => measurePreserving_pi_comp_injective _ σ.injective
  exact integral_sq_average_comp_sub_eq (P := weightMatrixLaw[ι, κ, γ])
    (Q := Measure.pi fun _ : ι => weightLaw[γ]) hj₁ hj₂ hne hU hW hY hf hC fun σ hσ =>
      ⟨_, hΦ σ, fun a => ⟨funext fun k => by
        rw [embeddingSum_comp_perm_cols, embeddingSum_comp_perm_cols, hσ], fun j _ => by
        rw [embeddingSum_comp_perm_cols, embeddingSum_comp_perm_cols, map_erase, hσ]; rfl⟩⟩

/-- **Mean square of the average over the rows**, the analogue of
`integral_sq_average_colRatio_sub_eq` for the row ratios `w(i)`. Here `B a` is the integral of `f`
for the law of `(∑ j ∈ T, r j * u(j))⁻¹` with fresh weights `r`. -/
theorem integral_sq_average_rowRatio_sub_eq (γ : ℝ) {S : Finset ι} {T : Finset κ} {i₁ i₂ : ι}
    (hi₁ : i₁ ∈ S) (hi₂ : i₂ ∈ S) (hne : i₁ ≠ i₂) {f : ℝ → ℝ} (hf : Measurable f) {C : ℝ}
    (hC : ∀ x, |f x| ≤ C) :
    ∫ a, ((#S : ℝ)⁻¹ * ∑ i ∈ S, f (rowRatio[a](S, T, i)) -
        ∫ r, f (∑ j ∈ T, r j * colRatio[a](S, T, j))⁻¹ ∂(Measure.pi fun _ : κ => weightLaw[γ])) ^ 2
        ∂weightMatrixLaw[ι, κ, γ] =
      (#S : ℝ)⁻¹ * ∫ a, (f (rowRatio[a](S, T, i₁)) -
          ∫ r, f (∑ j ∈ T, r j * colRatio[a](S, T, j))⁻¹
            ∂(Measure.pi fun _ : κ => weightLaw[γ])) ^ 2
          ∂weightMatrixLaw[ι, κ, γ] +
        ((#S : ℝ) - 1) / #S * ∫ a, (f (rowRatio[a](S, T, i₁)) -
            ∫ r, f (∑ j ∈ T, r j * colRatio[a](S, T, j))⁻¹
              ∂(Measure.pi fun _ : κ => weightLaw[γ])) *
          (f (rowRatio[a](S, T, i₂)) -
            ∫ r, f (∑ j ∈ T, r j * colRatio[a](S, T, j))⁻¹ ∂(Measure.pi fun _ : κ => weightLaw[γ]))
          ∂weightMatrixLaw[ι, κ, γ] := by
  have hU : ∀ i, Measurable fun a : ι → κ → ℝ => rowRatio[a](S, T, i) := measurable_rowRatio S T
  have hW : Measurable fun (a : ι → κ → ℝ) j => colRatio[a](S, T, j) :=
    measurable_pi_iff.2 (measurable_colRatio S T)
  have hY : Measurable (Function.uncurry fun (u r : κ → ℝ) => (∑ j ∈ T, r j * u j)⁻¹) := by
    fun_prop
  have hΦ : ∀ σ : Equiv.Perm ι, MeasurePreserving (fun (a : ι → κ → ℝ) i j => a (σ i) j)
      weightMatrixLaw[ι, κ, γ] weightMatrixLaw[ι, κ, γ] := fun σ =>
    measurePreserving_pi_comp_injective _ σ.injective
  exact integral_sq_average_comp_sub_eq (P := weightMatrixLaw[ι, κ, γ])
    (Q := Measure.pi fun _ : κ => weightLaw[γ]) hi₁ hi₂ hne hU hW hY hf hC fun σ hσ =>
      ⟨_, hΦ σ, fun a => ⟨funext fun j => by
        rw [embeddingSum_comp_perm_rows, embeddingSum_comp_perm_rows, hσ], fun i _ => by
        rw [embeddingSum_comp_perm_rows, embeddingSum_comp_perm_rows, map_erase, hσ]; rfl⟩⟩

omit [DecidableEq ι] [DecidableEq κ] in
/-- Given two random row-ratio vectors `w₁, w₂` on `S`, integrating the squared difference
of `c ↦ (1 + ∑_{k ∈ S} c k * w k)⁻¹` over an independent fresh column `c` with uniform-cost weights
bounds the expectation by `(|S| / (2γ) + (|S| / γ)²) δ` whenever `E (w₁ k - w₂ k)² ≤ δ` for every
`k ∈ S`. The inner integral is an integrable function of the matrix. -/
private theorem integral_integral_sq_inv_one_add_sub_le_uniformCost {γ : ℝ} (hγ0 : 0 < γ)
    {S : Finset ι} {w₁ w₂ : (ι → κ → ℝ) → ι → ℝ} (hm₁ : Measurable w₁)
    (hm₂ : Measurable w₂)
    (hnn : ∀ᵐ a ∂weightMatrixLaw[ι, κ, γ], ∀ k ∈ S, 0 ≤ w₁ a k ∧ 0 ≤ w₂ a k)
    {δ : ℝ} (hδ : ∀ k ∈ S, ∫ a, (w₁ a k - w₂ a k) ^ 2 ∂weightMatrixLaw[ι, κ, γ] ≤ δ)
    (hint : ∀ k ∈ S, Integrable (fun a => (w₁ a k - w₂ a k) ^ 2) weightMatrixLaw[ι, κ, γ]) :
    Integrable (fun a => ∫ c, ((1 + ∑ k ∈ S, c k * w₁ a k)⁻¹ - (1 + ∑ k ∈ S, c k * w₂ a k)⁻¹) ^ 2
        ∂(Measure.pi fun _ : ι => weightLaw[γ])) weightMatrixLaw[ι, κ, γ] ∧
      ∫ a, ∫ c, ((1 + ∑ k ∈ S, c k * w₁ a k)⁻¹ - (1 + ∑ k ∈ S, c k * w₂ a k)⁻¹) ^ 2
        ∂(Measure.pi fun _ : ι => weightLaw[γ]) ∂weightMatrixLaw[ι, κ, γ] ≤
        (#S / (2 * γ) + (#S / γ) ^ 2) * δ := by
  let P := weightMatrixLaw[ι, κ, γ]
  let Q := Measure.pi fun _ : ι => weightLaw[γ]
  let G : (ι → κ → ℝ) → (ι → ℝ) → ℝ := fun a c =>
    ((1 + ∑ k ∈ S, c k * w₁ a k)⁻¹ - (1 + ∑ k ∈ S, c k * w₂ a k)⁻¹) ^ 2
  have hG : Measurable (Function.uncurry G) := by fun_prop
  obtain ⟨hD, hle⟩ := integrable_and_integral_integral_le (Q := Q) hG.aestronglyMeasurable
    (fun _ _ => sq_nonneg _)
    ((integrable_finsetSum S hint).const_mul (1 / (2 * γ) + #S / γ ^ 2)) (hnn.mono fun a ha =>
      integral_sq_inv_one_add_sub_le_uniformCost hγ0 (fun k hk => (ha k hk).1) fun k hk =>
        (ha k hk).2)
  refine ⟨hD, hle.trans ?_⟩
  calc ∫ a, (1 / (2 * γ) + #S / γ ^ 2) * ∑ k ∈ S, (w₁ a k - w₂ a k) ^ 2 ∂P
    _ = (1 / (2 * γ) + #S / γ ^ 2) * ∑ k ∈ S, ∫ a, (w₁ a k - w₂ a k) ^ 2 ∂P := by
        rw [integral_const_mul, integral_finsetSum S hint]
    _ ≤ (1 / (2 * γ) + #S / γ ^ 2) * ∑ _k ∈ S, δ := by gcongr with k hk; exact hδ k hk
    _ = (#S / (2 * γ) + (#S / γ) ^ 2) * δ := by
        rw [sum_const, nsmul_eq_mul]; field_simp

omit [DecidableEq κ] in
/-- If `|S₁| ≤ |T₁|` and `|S₂| ≤ |T₂|`, the squared difference of the row ratios `w_{S₁,T₁}(i)` and
`w_{S₂,T₂}(i)` of a row `i ∈ S₁ ∩ S₂` is integrable for the uniform-cost weights. -/
theorem integrable_sq_sub_rowRatio_uniformCost {γ : ℝ} (hγ : 0 ≤ γ) {S₁ S₂ : Finset ι}
    {T₁ T₂ : Finset κ} {i : ι} (hi₁ : i ∈ S₁) (hi₂ : i ∈ S₂) (h₁ : #S₁ ≤ #T₁) (h₂ : #S₂ ≤ #T₂) :
    Integrable (fun a => (rowRatio[a](S₁, T₁, i) - rowRatio[a](S₂, T₂, i)) ^ 2)
      weightMatrixLaw[ι, κ, γ] :=
  integrable_sq_sub_cavityW (exp_pos (-γ)) ((ae_map_exp_neg_mul_mem_Icc hγ).mono fun _ ht => ht.1)
    hi₁ hi₂ h₁ h₂

/-- The squared difference of a column ratio and a value `(1 + ∑_{k ∈ S} a(k,j) w_{S,T'}(k))⁻¹` is
integrable, because both variables are in `[0, 1]`. -/
private theorem integrable_sq_colRatio_sub_inv_one_add {γ : ℝ} (hγ : 0 ≤ γ) (S : Finset ι)
    (T T' : Finset κ) (j : κ) :
    Integrable (fun a : ι → κ → ℝ => (colRatio[a](S, T, j) -
      (1 + ∑ k ∈ S, a k j * rowRatio[a](S, T', k))⁻¹) ^ 2) weightMatrixLaw[ι, κ, γ] := by
  refine Integrable.of_bound (by fun_prop) 1
    ((ae_forall_forall_pos_weightMatrixLaw hγ).mono fun a ha => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact (sq_sub_le_sq_of_mem_Icc (colRatio_mem_Icc ha S T j) (inv_one_add_mem_Icc
    (sum_nonneg fun k _ => mul_nonneg (ha k j).le (rowRatio_nonneg ha S T' k)))).trans_eq
      (one_pow 2)

omit [DecidableEq ι] [Fintype ι] [Fintype κ] in
/-- If `T` without two of its elements has a positive surplus over `S` without one element, then
`S` has at most as many elements as `T` without the two elements. -/
private lemma card_le_card_erase_erase {s : ℝ} (hs0 : 0 < s) {S : Finset ι} {T : Finset κ}
    (hs : s + 2 ≤ ((#T - 2) - (#S - 1) : ℕ)) {j₁ j₂ : κ} (hj₁ : j₁ ∈ T) (hj₂ : j₂ ∈ T)
    (hj : j₁ ≠ j₂) : #((T.erase j₁).erase j₂) = #T - 2 ∧ #S ≤ #((T.erase j₁).erase j₂) := by
  have hcard : #((T.erase j₁).erase j₂) = #T - 2 := by
    rw [card_erase_of_mem (mem_erase.2 ⟨hj.symm, hj₂⟩), card_erase_of_mem hj₁]; omega
  have hgap : 0 < (#T - 2) - (#S - 1) := by
    by_contra! hn; rw [Nat.eq_zero_of_le_zero hn, Nat.cast_zero] at hs; linarith
  exact ⟨hcard, by omega⟩

/-- **L² approximation of a column ratio `u_{S, T}(j₁)` by its two-column-decoupled version**
`(1 + ∑_{k ∈ S} a(k, j₁) w_{S, T \ {j₁, j₂}}(k))⁻¹` (Step 2 of Lemma 7.5.4 for `u`). -/
private theorem integral_sq_colRatio_sub_decoupled_le_uniformCost {γ s : ℝ} (hγ : 1 ≤ γ)
    {S : Finset ι} {T : Finset κ}
    (hs : s + 2 ≤ ((#T - 2) - (#S - 1) : ℕ)) (hγs : 24 * γ ≤ s)
    {j₁ j₂ : κ} (hj₁ : j₁ ∈ T) (hj₂ : j₂ ∈ T) (hj : j₁ ≠ j₂) :
    ∫ a, (colRatio[a](S, T, j₁) -
        (1 + ∑ k ∈ S, a k j₁ * rowRatio[a](S, (T.erase j₁).erase j₂, k))⁻¹) ^ 2
          ∂weightMatrixLaw[ι, κ, γ] ≤
      (#S / (2 * γ) + (#S / γ) ^ 2) * ((6 * (2 * exp 1) ^ 4 + 80 * (2 * exp 1) ^ 6) / s) := by
  set T₂ := (T.erase j₁).erase j₂
  have hγ0 : 0 < γ := zero_lt_one.trans_le hγ
  obtain ⟨hT₂, hST₂⟩ := card_le_card_erase_erase (by linarith) hs hj₁ hj₂ hj
  have hST₁ : #S ≤ #(T.erase j₁) := hST₂.trans (card_le_card (erase_subset _ _))
  -- the column `j₁` is resampled; the row ratios without this column do not change
  rw [integral_pi_pi_eq_integral_update_column j₁
    (integrable_sq_colRatio_sub_inv_one_add hγ0.le S T T₂ j₁)]
  have hj₂' : j₁ ∉ T₂ := fun h => notMem_erase j₁ T (mem_of_mem_erase h)
  have hpos := ae_forall_forall_pos_weightMatrixLaw (ι := ι) (κ := κ) hγ0.le
  rw [integral_congr_ae (hpos.mono fun a ha => integral_congr_ae (Eventually.of_forall fun c => by
    simp only [colRatio_update_column_self hj₁ hST₁ ha, Function.update_self,
      rowRatio_update_column hj₂']; rfl))]
  exact (integral_integral_sq_inv_one_add_sub_le_uniformCost hγ0
    (w₁ := fun a k => rowRatio[a](S, T.erase j₁, k))
    (w₂ := fun a k => rowRatio[a](S, T₂, k))
    (measurable_pi_iff.2 (measurable_rowRatio S (T.erase j₁)))
    (measurable_pi_iff.2 (measurable_rowRatio S T₂))
    (hpos.mono fun a ha k _ => ⟨rowRatio_nonneg ha _ _ k, rowRatio_nonneg ha _ _ k⟩)
    (fun k hk => integral_sq_sub_cavityW_erase_le_uniformCost hγ hk (mem_erase.2 ⟨hj.symm, hj₂⟩)
      (by rwa [hT₂, card_erase_of_mem hk]) hγs)
    fun k hk => integrable_sq_sub_rowRatio_uniformCost hγ0.le hk hk hST₁ hST₂).2

/-- Removing two columns changes a row ratio by at most `4 C_w / s` in mean square. This is (7.48)
applied twice. -/
private theorem integral_sq_rowRatio_sub_erase_erase_le_uniformCost {γ s : ℝ} (hγ : 1 ≤ γ)
    {S : Finset ι} {T : Finset κ} (hs : s + 2 ≤ ((#T - 2) - (#S - 1) : ℕ)) (hγs : 24 * γ ≤ s)
    {j₁ j₂ : κ} (hj₁ : j₁ ∈ T) (hj₂ : j₂ ∈ T) (hj : j₁ ≠ j₂) {i : ι} (hi : i ∈ S) :
    ∫ a, (rowRatio[a](S, T, i) - rowRatio[a](S, (T.erase j₁).erase j₂, i)) ^ 2
        ∂weightMatrixLaw[ι, κ, γ] ≤ 4 * ((6 * (2 * exp 1) ^ 4 + 80 * (2 * exp 1) ^ 6) / s) := by
  have hγ0 : 0 < γ := zero_lt_one.trans_le hγ
  obtain ⟨hT₂, hST₂⟩ := card_le_card_erase_erase (by linarith) hs hj₁ hj₂ hj
  have hST₁ : #S ≤ #(T.erase j₁) := hST₂.trans (card_le_card (erase_subset _ _))
  have hST : #S ≤ #T := hST₁.trans (card_le_card (erase_subset _ _))
  have h₁ := integral_sq_sub_cavityW_erase_le_uniformCost hγ hi hj₁ (s := s) (hs.trans
    (Nat.cast_le.2 (by rw [card_erase_of_mem hj₁, card_erase_of_mem hi]; omega))) hγs
  have h₂ := integral_sq_sub_cavityW_erase_le_uniformCost hγ hi (mem_erase.2 ⟨hj.symm, hj₂⟩)
    (s := s) (by rwa [hT₂, card_erase_of_mem hi]) hγs
  linarith [integral_sq_sub_le_two_mul_add
    (integrable_sq_sub_rowRatio_uniformCost hγ0.le hi hi hST hST₁)
    (integrable_sq_sub_rowRatio_uniformCost hγ0.le hi hi hST₁ hST₂)]

/-- Helper for Lemma 7.5.4 (column ratios): L² difference between the full cavity average `B`
and the two-column-removed cavity average `B₀`. -/
private theorem integral_sq_bar_u_sub_bar_u_erase_two_le_uniformCost {γ s : ℝ} (hγ : 1 ≤ γ)
    {S : Finset ι} {T : Finset κ}
    (hs : s + 2 ≤ ((#T - 2) - (#S - 1) : ℕ)) (hγs : 24 * γ ≤ s)
    {j₁ j₂ : κ} (hj₁ : j₁ ∈ T) (hj₂ : j₂ ∈ T) (hj : j₁ ≠ j₂)
    {f : ℝ → ℝ} {K : NNReal} (hfK : LipschitzWith K f) :
    ∫ a, (∫ c, f (1 + ∑ k ∈ S, c k * rowRatio[a](S, T, k))⁻¹
      ∂(Measure.pi fun _ : ι => weightLaw[γ]) -
        ∫ c, f (1 + ∑ k ∈ S, c k * rowRatio[a](S, (T.erase j₁).erase j₂, k))⁻¹
          ∂(Measure.pi fun _ : ι => weightLaw[γ])) ^ 2 ∂weightMatrixLaw[ι, κ, γ] ≤
      (K : ℝ) ^ 2 * (4 * (#S / (2 * γ) + (#S / γ) ^ 2) *
        ((6 * (2 * exp 1) ^ 4 + 80 * (2 * exp 1) ^ 6) / s)) := by
  set T₂ := (T.erase j₁).erase j₂
  have hγ0 : 0 < γ := zero_lt_one.trans_le hγ
  obtain ⟨-, hST₂⟩ := card_le_card_erase_erase (by linarith) hs hj₁ hj₂ hj
  have hST : #S ≤ #T := hST₂.trans (card_le_card ((erase_subset _ _).trans (erase_subset _ _)))
  have hpos := ae_forall_forall_pos_weightMatrixLaw (ι := ι) (κ := κ) hγ0.le
  let F (w c : ι → ℝ) : ℝ := (1 + ∑ k ∈ S, c k * w k)⁻¹
  let w (T' : Finset κ) (a : ι → κ → ℝ) (k : ι) : ℝ := rowRatio[a](S, T', k)
  have hF : Measurable (Function.uncurry F) := by fun_prop
  have h := integral_integral_sq_inv_one_add_sub_le_uniformCost hγ0 (w₁ := w T) (w₂ := w T₂)
    (measurable_pi_iff.2 (measurable_rowRatio S T)) (measurable_pi_iff.2 (measurable_rowRatio S T₂))
    (hpos.mono fun a ha k _ => ⟨rowRatio_nonneg ha _ _ k, rowRatio_nonneg ha _ _ k⟩)
    (fun k hk => integral_sq_rowRatio_sub_erase_erase_le_uniformCost hγ hs hγs hj₁ hj₂ hj hk)
    fun k hk => integrable_sq_sub_rowRatio_uniformCost hγ0.le hk hk hST hST₂
  refine (integral_sq_average_sub_average_le F
    (fun _ => hF.of_uncurry_left.aestronglyMeasurable) (w T) (w T₂) hfK
    (hpos.mono fun a ha => integrable_sq_inv_one_add_sub hγ0.le
      (fun k _ => rowRatio_nonneg ha _ _ k) fun k _ => rowRatio_nonneg ha _ _ k) h.1 h.2).trans_eq
    ?_
  ring

/-- **Quantitative Lemma 7.5.4 for column ratios `u`.**
For `γ ≥ 1`, `s + 2 ≤ |T| - 2 - (|S| - 1)`, `24 γ ≤ s`, distinct columns
`j₁, j₂ ∈ T`, and any `K`-Lipschitz `f : ℝ → ℝ` with values in `[0, 1]`,
`|E [(f(u(j₁)) - ∫ f dμ̄) (f(u(j₂)) - ∫ f dμ̄)]| ≤ 4 K √(4 (|S| / (2γ) + (|S| / γ)²) C_w / s)`. -/
theorem abs_integral_mul_sub_bar_u_le_uniformCost {γ s : ℝ} (hγ : 1 ≤ γ)
    {S : Finset ι} {T : Finset κ}
    (hs : s + 2 ≤ ((T.card - 2) - (S.card - 1) : ℕ)) (hγs : 24 * γ ≤ s)
    {j₁ j₂ : κ} (hj₁ : j₁ ∈ T) (hj₂ : j₂ ∈ T) (hj : j₁ ≠ j₂)
    {f : ℝ → ℝ} {K : NNReal} (hfK : LipschitzWith K f) (hf01 : ∀ x, 0 ≤ f x ∧ f x ≤ 1) :
    |∫ a, (f (colRatio[a](S, T, j₁)) -
          ∫ c, f (1 + ∑ k ∈ S, c k * rowRatio[a](S, T, k))⁻¹
            ∂(Measure.pi fun _ : ι => weightLaw[γ])) *
        (f (colRatio[a](S, T, j₂)) -
          ∫ c, f (1 + ∑ k ∈ S, c k * rowRatio[a](S, T, k))⁻¹
            ∂(Measure.pi fun _ : ι => weightLaw[γ]))
        ∂weightMatrixLaw[ι, κ, γ]| ≤
      (2 * K + 2 * K) * Real.sqrt (4 * (#S / (2 * γ) + (#S / γ) ^ 2) *
        ((6 * (2 * exp 1) ^ 4 + 80 * (2 * exp 1) ^ 6) / s)) := by
  let Q := Measure.pi fun _ : ι => weightLaw[γ]
  let Cw : ℝ := 6 * (2 * exp 1) ^ 4 + 80 * (2 * exp 1) ^ 6
  have hγ0 : 0 < γ := zero_lt_one.trans_le hγ
  set T₂ := (T.erase j₁).erase j₂ with hT₂
  let F (w c : ι → ℝ) : ℝ := (1 + ∑ k ∈ S, c k * w k)⁻¹
  let w₂ (a : ι → κ → ℝ) (k : ι) : ℝ := rowRatio[a](S, T₂, k)
  have hF : Measurable (Function.uncurry F) := by fun_prop
  have hcol : ∀ j, Measurable fun (a : ι → κ → ℝ) i => a i j := fun j => by fun_prop
  -- Step 1: the ratios without the columns `j₁`, `j₂` do not depend on the column `j₁`
  have hw₂ : ∀ (a : ι → κ → ℝ) (c : ι → ℝ), w₂ (fun i => Function.update (a i) j₁ (c i)) = w₂ a :=
    fun a c => funext (rowRatio_update_column (fun h => notMem_erase j₁ T (mem_of_mem_erase h))
      a c S)
  have hzero := integral_sub_integral_mul_eq_zero_of_update_column (μ := weightLaw[γ]) (j := j₁)
    (φ := fun a c => f (F (w₂ a) c))
    (ψ := fun a => f (F (w₂ a) fun i => a i j₂) - ∫ c, f (F (w₂ a) c) ∂Q)
    (fun a c => by rw [hw₂]) fun a c => by simp only [hw₂, Function.update_of_ne hj.symm]
  -- Step 2: the three mean square errors
  have hs0 : 0 < s := by linarith
  have hle : ((#S : ℝ) / (2 * γ) + (#S / γ) ^ 2) * (Cw / s) ≤
      4 * (#S / (2 * γ) + (#S / γ) ^ 2) * (Cw / s) := by
    have : 0 ≤ ((#S : ℝ) / (2 * γ) + (#S / γ) ^ 2) * (Cw / s) := by dsimp only [Cw]; positivity
    linarith
  have hU₁ := integral_sq_colRatio_sub_decoupled_le_uniformCost hγ hs hγs hj₁ hj₂ hj
  have hU₂ := integral_sq_colRatio_sub_decoupled_le_uniformCost hγ hs hγs hj₂ hj₁ hj.symm
  rw [erase_right_comm, ← hT₂] at hU₂
  exact abs_integral_mul_sub_average_le hF (measurable_pi_iff.2 (measurable_rowRatio S T))
    (measurable_pi_iff.2 (measurable_rowRatio S T₂)) (hcol j₁) (hcol j₂)
    (measurable_colRatio S T j₁) (measurable_colRatio S T j₂) hfK hf01 hzero
    (integrable_sq_colRatio_sub_inv_one_add hγ0.le S T T₂ j₁)
    (integrable_sq_colRatio_sub_inv_one_add hγ0.le S T T₂ j₂) (hU₁.trans hle) (hU₂.trans hle)
    (integral_sq_bar_u_sub_bar_u_erase_two_le_uniformCost hγ hs hγs hj₁ hj₂ hj hfK)

/-- **Quantitative Corollary 7.5.5 for column ratios `u`.**
For `γ ≥ 1`, `s + 2 ≤ |T| - 2 - (|S| - 1)`, `24 γ ≤ s`, `2 ≤ |T|`, and any
`K`-Lipschitz `f : ℝ → ℝ` with values in `[0, 1]`,
`E (|T|⁻¹ ∑_{j ∈ T} f(u(j)) - ∫ f dμ̄)² ≤ |T|⁻¹ + 4 K √(4 (|S| / (2γ) + (|S| / γ)²) C_w / s)`. -/
theorem integral_sq_empirical_sub_bar_u_le_uniformCost {γ s : ℝ} (hγ : 1 ≤ γ)
    {S : Finset ι} {T : Finset κ} (hT2 : 2 ≤ T.card)
    (hs : s + 2 ≤ ((T.card - 2) - (S.card - 1) : ℕ)) (hγs : 24 * γ ≤ s)
    {f : ℝ → ℝ} {K : NNReal} (hfK : LipschitzWith K f) (hf01 : ∀ x, 0 ≤ f x ∧ f x ≤ 1) :
    ∫ a, ((T.card : ℝ)⁻¹ * ∑ j ∈ T, f (colRatio[a](S, T, j)) -
        ∫ c, f (1 + ∑ k ∈ S, c k * rowRatio[a](S, T, k))⁻¹
          ∂(Measure.pi fun _ : ι => weightLaw[γ])) ^ 2
        ∂weightMatrixLaw[ι, κ, γ] ≤
      (T.card : ℝ)⁻¹ + (2 * K + 2 * K) * Real.sqrt (4 * (#S / (2 * γ) + (#S / γ) ^ 2) *
        ((6 * (2 * exp 1) ^ 4 + 80 * (2 * exp 1) ^ 6) / s)) := by
  obtain ⟨j₁, hj₁, j₂, hj₂, hne⟩ := Finset.one_lt_card.1 (by omega : 1 < T.card)
  exact le_inv_add_of_average_eq (by exact_mod_cast (by omega : 1 ≤ T.card))
    (integral_sq_sub_integral_le_one _ _ hf01 _ _)
    (abs_integral_mul_sub_bar_u_le_uniformCost hγ hs hγs hj₁ hj₂ hne hfK hf01)
    (integral_sq_average_colRatio_sub_eq γ hj₁ hj₂ hne hfK.continuous.measurable (C := 1)
      fun x => by rw [abs_of_nonneg (hf01 x).1]; exact (hf01 x).2)

end Lemma754

/-! ### Section 4: Row-ratio analogue of Lemma 7.5.4 and Corollary 7.5.5 (truncated at `b`) -/

section Lemma754Row

variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ] [Fintype ι] [Fintype κ]

omit [DecidableEq κ] in
/-- **Proposition 7.4.5 for the uniform-cost weights, for sums over a set `T` of indices.** If
`0 ≤ v ≤ u ≤ 1` on `T`, the total masses differ by `1`, and `∑ v ≥ s + 2`, then
`E ((∑ r v)⁻¹ - (∑ r u)⁻¹)² ≤ C_w / s`. -/
private theorem integral_sq_inv_sum_sub_le_of_sum_sub_eq_one_uniformCost {γ s : ℝ} (hγ : 1 ≤ γ)
    (hγs : 24 * γ ≤ s) {T : Finset κ} {u v : κ → ℝ} (hu : ∀ j ∈ T, u j ∈ Set.Icc (0 : ℝ) 1)
    (hv : ∀ j ∈ T, v j ∈ Set.Icc (0 : ℝ) 1) (hvu : ∀ j ∈ T, v j ≤ u j)
    (hδ : ∑ j ∈ T, (u j - v j) = 1) (hs : s + 2 ≤ ∑ j ∈ T, v j) :
    ∫ r, ((∑ j ∈ T, r j * v j)⁻¹ - (∑ j ∈ T, r j * u j)⁻¹) ^ 2
        ∂(Measure.pi fun _ : κ => weightLaw[γ]) ≤
      (6 * (2 * exp 1) ^ 4 + 80 * (2 * exp 1) ^ 6) / s := by
  have hγ0 : 0 < γ := zero_lt_one.trans_le hγ
  have h01 : ∀ {w : κ → ℝ}, (∀ j ∈ T, w j ∈ Set.Icc (0 : ℝ) 1) →
      ∀ j, (T : Set κ).indicator w j ∈ Set.Icc (0 : ℝ) 1 := fun hw j => by
    by_cases hj : j ∈ T
    · simpa [hj] using hw j hj
    · simp [hj]
  have hsum : ∀ w r : κ → ℝ, ∑ j, (T : Set κ).indicator w j * r j = ∑ j ∈ T, r j * w j :=
    fun w r => (sum_univ_indicator T w w (fun j x _ => x * r j) fun _ => zero_mul _).trans
      (sum_congr rfl fun _ _ => mul_comm _ _)
  have h := integral_sq_inv_sub_inv_le_of_sum_sub_eq_one
    ((ae_map_exp_neg_mul hγ0.le).mono fun _ ht => Set.Ioc_subset_Icc_self ht)
    (integral_map_exp_neg_mul_le hγ0) (integral_sq_map_exp_neg_mul_le hγ0) (by positivity)
    (fun t ht => integral_exp_neg_mul_map_exp_neg_mul_le hγ ht) (h01 hu) (h01 hv)
    (fun j => Set.indicator_le_indicator' (hvu j))
    ((sum_univ_indicator T u v (fun _ x y => x - y) fun _ => sub_self _).trans hδ)
    (hs.trans_eq (sum_univ_indicator T v v (fun _ x _ => x) fun _ => rfl).symm)
    (half_inv_scale_mul_slack hγ0 hγs)
  simp only [hsum, one_div] at h
  simp only [sub_sq_comm (∑ j ∈ T, _ * v j)⁻¹]
  refine h.trans ?_
  simpa only [one_div] using uniformCost_reciprocal_bound_le_div hγ hγs

omit [Fintype ι] in
/-- Single-row-removal `L²` sensitivity of `(∑_{j ∈ T} r j * u_{A,T}(j))⁻¹` under a fresh
uniform-cost row `r`: removing one row `l ∈ A` shifts `u_{A,T}` monotonically by total mass `1`,
so Proposition 7.4.5 (`integral_sq_inv_sub_inv_le_of_sum_sub_eq_one`) bounds the squared difference
by `Cw / s`. -/
theorem integral_sq_inv_sum_colRatio_sub_erase_row_le_uniformCost {γ s : ℝ} (hγ : 1 ≤ γ)
    {A : Finset ι} {T : Finset κ} {l : ι} (hl : l ∈ A) (hAT : A.card ≤ T.card)
    (hsA : s + 2 ≤ (T.card - A.card : ℕ)) (hγs : 24 * γ ≤ s)
    {a : ι → κ → ℝ} (ha : ∀ x y, exp (-γ) ≤ a x y) :
    ∫ r, ((∑ j ∈ T, r j * colRatio[a](A, T, j))⁻¹ -
        (∑ j ∈ T, r j * colRatio[a](A.erase l, T, j))⁻¹) ^ 2
        ∂(Measure.pi fun _ : κ => weightLaw[γ]) ≤
      (6 * (2 * exp 1) ^ 4 + 80 * (2 * exp 1) ^ 6) / s := by
  have hpos : ∀ x y, 0 < a x y := fun x y => (exp_pos (-γ)).trans_le (ha x y)
  have ha0 : ∀ x ∈ A, ∀ y ∈ T, 0 ≤ a x y := fun x _ y _ => (hpos x y).le
  have hZ : Z[a](A, T) ≠ 0 := (embeddingSum_pos (fun x _ y _ => hpos x y) hAT).ne'
  exact integral_sq_inv_sum_sub_le_of_sum_sub_eq_one_uniformCost hγ hγs
    (fun j _ => colRatio_mem_Icc hpos (A.erase l) T j) (fun j _ => colRatio_mem_Icc hpos A T j)
    (fun j _ => embeddingSum_erase_div_le_erase_row_div ha0 l j)
    (sum_sub_embeddingSum_erase_row_div ha0 hl hZ)
    (hsA.trans_eq (sum_embeddingSum_erase_div a hZ).symm)

omit [DecidableEq ι] [Fintype ι] in
/-- Integrability of `r ↦ ((∑ j ∈ T, r j * u_{A,T}(j))⁻¹ - (∑ j ∈ T, r j * u_{B',T}(j))⁻¹)²`
under a fresh uniform-cost row `r`, whenever `a ≥ exp(-γ)` and `|T| - |A|, |T| - |B'| ≥ s`. -/
theorem integrable_sq_inv_sum_colRatio_sub_uniformCost {γ s : ℝ} (hγ0 : 0 ≤ γ)
    (hs0 : 0 < s) {A B' : Finset ι} {T : Finset κ}
    (hAT : A.card ≤ T.card) (hBT : B'.card ≤ T.card)
    (hsA : s ≤ (T.card - A.card : ℕ)) (hsB : s ≤ (T.card - B'.card : ℕ))
    {a : ι → κ → ℝ} (ha : ∀ x y, exp (-γ) ≤ a x y) :
    Integrable (fun r : κ → ℝ => ((∑ j ∈ T, r j * colRatio[a](A, T, j))⁻¹ -
        (∑ j ∈ T, r j * colRatio[a](B', T, j))⁻¹) ^ 2)
      (Measure.pi fun _ : κ => weightLaw[γ]) := by
  have hpos : ∀ x y, 0 < a x y := fun x y => (exp_pos (-γ)).trans_le (ha x y)
  exact integrable_sq_inv_sum_sub hγ0 hs0 (fun j _ => (colRatio_mem_Icc hpos A T j).1)
    (fun j _ => (colRatio_mem_Icc hpos B' T j).1) (hsA.trans_eq (sum_colRatio hpos hAT).symm)
    (hsB.trans_eq (sum_colRatio hpos hBT).symm)

omit [Fintype ι] in
/-- Removing two rows changes `(∑_{j ∈ T} r j * u_{S,T}(j))⁻¹` by at most `4 C_w / s` in mean square
for a fresh uniform-cost row `r`. -/
private theorem integral_sq_inv_sum_colRatio_sub_erase_erase_le_uniformCost {γ s : ℝ} (hγ : 1 ≤ γ)
    {S : Finset ι} {T : Finset κ} (hST : #S ≤ #T) (hs : s + 2 ≤ (#T - #S : ℕ)) (hγs : 24 * γ ≤ s)
    {i₁ i₂ : ι} (hi₁ : i₁ ∈ S) (hi₂ : i₂ ∈ S) (hi : i₁ ≠ i₂) {a : ι → κ → ℝ}
    (ha : ∀ x y, exp (-γ) ≤ a x y) :
    Integrable (fun r : κ → ℝ => ((∑ j ∈ T, r j * colRatio[a](S, T, j))⁻¹ -
      (∑ j ∈ T, r j * colRatio[a]((S.erase i₁).erase i₂, T, j))⁻¹) ^ 2)
        (Measure.pi fun _ : κ => weightLaw[γ]) ∧
      ∫ r, ((∑ j ∈ T, r j * colRatio[a](S, T, j))⁻¹ -
          (∑ j ∈ T, r j * colRatio[a]((S.erase i₁).erase i₂, T, j))⁻¹) ^ 2
          ∂(Measure.pi fun _ : κ => weightLaw[γ]) ≤ 4 *
            ((6 * (2 * exp 1) ^ 4 + 80 * (2 * exp 1) ^ 6) / s) := by
  have hγ0 : 0 ≤ γ := by linarith
  have hs0 : 0 < s := by linarith
  have hcard : ∀ {C : Finset ι}, C ⊆ S → #C ≤ #T ∧ s + 2 ≤ (#T - #C : ℕ) := fun hC =>
    ⟨(card_le_card hC).trans hST,
      hs.trans (Nat.cast_le.2 (Nat.sub_le_sub_left (card_le_card hC) _))⟩
  obtain ⟨hT₁, hs₁⟩ := hcard (erase_subset i₁ S)
  obtain ⟨hT₂, hs₂⟩ := hcard ((erase_subset i₂ _).trans (erase_subset i₁ S))
  have hint := fun {A B : Finset ι} hA hB hsA hsB =>
    integrable_sq_inv_sum_colRatio_sub_uniformCost (A := A) (B' := B) (T := T) hγ0 hs0 hA hB hsA hsB
      ha
  have hint₀₂ := hint hST hT₂ (by linarith) (by linarith)
  refine ⟨hint₀₂, ?_⟩
  have h := integral_sq_sub_le_two_mul_add (hint hST hT₁ (by linarith) (by linarith))
    (hint hT₁ hT₂ (by linarith) (by linarith))
  have h₁ := integral_sq_inv_sum_colRatio_sub_erase_row_le_uniformCost hγ hi₁ hST hs hγs ha
  have h₂ := integral_sq_inv_sum_colRatio_sub_erase_row_le_uniformCost hγ
    (mem_erase.2 ⟨hi.symm, hi₂⟩) hT₁ hs₁ hγs ha
  linarith

/-- Truncation `x ↦ f (min x b)` preserves `K`-Lipschitz continuity. -/
private lemma lipschitzWith_comp_min {f : ℝ → ℝ} {K : NNReal} (hfK : LipschitzWith K f) (b : ℝ) :
    LipschitzWith K (fun x => f (min x b)) := by
  rw [← mul_one K]
  exact hfK.comp (LipschitzWith.id.min_const b)

/-- Helper for Lemma 7.5.4 (row ratios): L² difference between the full cavity average `B` and the
two-row-removed cavity average `B₀`. -/
private theorem integral_sq_bar_w_sub_bar_w_erase_two_le_uniformCost {γ s : ℝ} (hγ : 1 ≤ γ)
    {S : Finset ι} {T : Finset κ}
    (hs : s + 2 ≤ (T.card - S.card : ℕ)) (hγs : 24 * γ ≤ s)
    {i₁ i₂ : ι} (hi₁ : i₁ ∈ S) (hi₂ : i₂ ∈ S) (hi : i₁ ≠ i₂)
    {g : ℝ → ℝ} {K : NNReal} (hgK : LipschitzWith K g) :
    ∫ a, (∫ r, g (∑ j ∈ T, r j * colRatio[a](S, T, j))⁻¹ ∂(Measure.pi fun _ : κ => weightLaw[γ]) -
        ∫ r, g (∑ j ∈ T, r j * colRatio[a]((S.erase i₁).erase i₂, T, j))⁻¹
          ∂(Measure.pi fun _ : κ => weightLaw[γ])) ^ 2 ∂weightMatrixLaw[ι, κ, γ] ≤
      (K : ℝ) ^ 2 * (4 * ((6 * (2 * exp 1) ^ 4 + 80 * (2 * exp 1) ^ 6) / s)) := by
  let P := weightMatrixLaw[ι, κ, γ]
  let Q := Measure.pi fun _ : κ => weightLaw[γ]
  let S₂ := (S.erase i₁).erase i₂
  let Cw : ℝ := 6 * (2 * exp 1) ^ 4 + 80 * (2 * exp 1) ^ 6
  have hγ0 : 0 ≤ γ := by linarith
  have hST : S.card ≤ T.card := by
    by_contra! h; rw [Nat.sub_eq_zero_of_le h.le, Nat.cast_zero] at hs; linarith
  let F (u r : κ → ℝ) : ℝ := (∑ j ∈ T, r j * u j)⁻¹
  let u (A : Finset ι) (a : ι → κ → ℝ) (j : κ) : ℝ := colRatio[a](A, T, j)
  have hF : Measurable (Function.uncurry F) := by fun_prop
  -- the two sampling maps are close for almost every matrix
  have hpt : ∀ᵐ a ∂P, Integrable (fun r => (F (u S a) r - F (u S₂ a) r) ^ 2) Q ∧
      ∫ r, (F (u S a) r - F (u S₂ a) r) ^ 2 ∂Q ≤ 4 * (Cw / s) :=
    (ae_forall_forall_exp_neg_le_weightMatrixLaw hγ0).mono fun a ha =>
      integral_sq_inv_sum_colRatio_sub_erase_erase_le_uniformCost hγ hST hs hγs hi₁ hi₂ hi ha
  obtain ⟨hint, hle⟩ := integrable_and_integral_integral_le (P := P) (Q := Q)
    (H := fun a r => (F (u S a) r - F (u S₂ a) r) ^ 2)
    (Measurable.aestronglyMeasurable (by fun_prop)) (fun _ _ => sq_nonneg _) (integrable_const _)
    (hpt.mono fun _ h => h.2)
  exact integral_sq_average_sub_average_le F
    (fun _ => hF.of_uncurry_left.aestronglyMeasurable) (u S) (u S₂) hgK
    (hpt.mono fun _ h => h.1) hint (by simpa using hle)

/-- **L² approximation of a row ratio by its two-row-decoupled version.** Let `i₁ ≠ i₂` be rows in
`S`. Almost surely the ratio `w_{S-i₂,T}(i₁)` is equal to
`(∑_{j ∈ T} a(i₁, j) u_{S-i₁-i₂,T}(j))⁻¹`, so (7.49) bounds its distance to `w_{S,T}(i₁)`. -/
private theorem integral_sq_rowRatio_sub_decoupled_le_uniformCost {γ s : ℝ} (hγ : 1 ≤ γ)
    {S : Finset ι} {T : Finset κ} (hST : #S ≤ #T) (hs : s + 2 ≤ (#T - #S : ℕ)) (hγs : 24 * γ ≤ s)
    {i₁ i₂ : ι} (hi₁ : i₁ ∈ S) (hi₂ : i₂ ∈ S) (hi : i₁ ≠ i₂) :
    Integrable (fun a => (rowRatio[a](S, T, i₁) -
        (∑ j ∈ T, a i₁ j * colRatio[a]((S.erase i₁).erase i₂, T, j))⁻¹) ^ 2)
          weightMatrixLaw[ι, κ, γ] ∧
      ∫ a, (rowRatio[a](S, T, i₁) -
          (∑ j ∈ T, a i₁ j * colRatio[a]((S.erase i₁).erase i₂, T, j))⁻¹) ^ 2
            ∂weightMatrixLaw[ι, κ, γ] ≤
        (6 * (2 * exp 1) ^ 4 + 80 * (2 * exp 1) ^ 6) / s := by
  have hγ0 : 0 ≤ γ := by linarith
  have hST₂ : #(S.erase i₂) ≤ #T := (card_le_card (erase_subset _ _)).trans hST
  have hi₁' : i₁ ∈ S.erase i₂ := mem_erase.2 ⟨hi, hi₁⟩
  have heq : (fun a => (rowRatio[a](S, T, i₁) - rowRatio[a](S.erase i₂, T, i₁)) ^ 2)
      =ᵐ[weightMatrixLaw[ι, κ, γ]] fun a => (rowRatio[a](S, T, i₁) -
        (∑ j ∈ T, a i₁ j * colRatio[a]((S.erase i₁).erase i₂, T, j))⁻¹) ^ 2 := by
    filter_upwards [ae_forall_forall_pos_weightMatrixLaw hγ0] with a ha
    have hZ : Z[a]((S.erase i₂).erase i₁, T) ≠ 0 := (embeddingSum_pos (fun x _ y _ => ha x y)
      ((card_le_card (erase_subset _ _)).trans hST₂)).ne'
    rw [embeddingSum_erase_row_div_eq_inv _ hi₁' hZ, erase_right_comm]
  refine ⟨(integrable_sq_sub_rowRatio_uniformCost hγ0 hi₁ hi₁' hST hST₂).congr heq, ?_⟩
  rw [← integral_congr_ae heq]
  exact integral_sq_sub_cavityW_erase_row_le_uniformCost hγ hi₁ (mem_erase.2 ⟨hi.symm, hi₂⟩)
    (hs.trans (Nat.cast_le.2 (Nat.sub_le_sub_left (card_le_card (erase_subset _ _)) _))) hγs

/-- **Quantitative row-ratio analogue of Lemma 7.5.4 (for truncated `w`).**
For `γ ≥ 1`, `s + 2 ≤ |T| - |S|`, `24 γ ≤ s`, distinct rows `i₁, i₂ ∈ S`, `b > 0`, and any
`K`-Lipschitz `f : ℝ → ℝ` with values in `[0, 1]`, writing `g x = f (min x b)` and
`B_w a = ∫ r, g ((∑ j ∈ T, r j * u_{S,T}(j))⁻¹) ∂Q`, we have
`|E [(g(w(i₁)) - B_w)(g(w(i₂)) - B_w)]| ≤ 4 K √(4 Cw / s)` with
`Cw = 6 (2e)⁴ + 80 (2e)⁶`.
The proof compares with the system where row `i₂` (resp. `i₁`) is removed:
`E (w_{S,T}(i₁) - w_{S-i₂,T}(i₁))² ≤ Cw / s` is (7.49)
(`integral_sq_sub_cavityW_erase_row_le_uniformCost`), and the averages `B_w` for `u_{S,T}` and
`u_{S-i₁-i₂,T}` (which differ by total mass `2`) are compared through
`integral_sq_inv_sub_inv_le_of_sum_sub_eq_one`. -/
theorem abs_integral_mul_sub_bar_w_le_uniformCost {γ s : ℝ} (hγ : 1 ≤ γ)
    {S : Finset ι} {T : Finset κ}
    (hs : s + 2 ≤ (T.card - S.card : ℕ)) (hγs : 24 * γ ≤ s)
    {i₁ i₂ : ι} (hi₁ : i₁ ∈ S) (hi₂ : i₂ ∈ S) (hi : i₁ ≠ i₂)
    {b : ℝ} {f : ℝ → ℝ} {K : NNReal} (hfK : LipschitzWith K f)
    (hf01 : ∀ x, 0 ≤ f x ∧ f x ≤ 1) :
    |∫ a, (f (min (rowRatio[a](S, T, i₁)) b) -
          ∫ r, f (min (∑ j ∈ T, r j * colRatio[a](S, T, j))⁻¹ b)
            ∂(Measure.pi fun _ : κ => weightLaw[γ])) *
        (f (min (rowRatio[a](S, T, i₂)) b) -
          ∫ r, f (min (∑ j ∈ T, r j * colRatio[a](S, T, j))⁻¹ b)
            ∂(Measure.pi fun _ : κ => weightLaw[γ]))
        ∂weightMatrixLaw[ι, κ, γ]| ≤
      (2 * K + 2 * K) * Real.sqrt (4 * ((6 * (2 * exp 1) ^ 4 + 80 * (2 * exp 1) ^ 6) / s)) := by
  let Q := Measure.pi fun _ : κ => weightLaw[γ]
  let g (x : ℝ) : ℝ := f (min x b)
  let Cw : ℝ := 6 * (2 * exp 1) ^ 4 + 80 * (2 * exp 1) ^ 6
  have hST : S.card ≤ T.card := by
    by_contra! h; rw [Nat.sub_eq_zero_of_le h.le, Nat.cast_zero] at hs; linarith
  have hgK : LipschitzWith K g := lipschitzWith_comp_min hfK b
  have hg01 : ∀ x, 0 ≤ g x ∧ g x ≤ 1 := fun x => hf01 (min x b)
  set S₂ := (S.erase i₁).erase i₂ with hS₂
  let F (u r : κ → ℝ) : ℝ := (∑ j ∈ T, r j * u j)⁻¹
  let u₂ (a : ι → κ → ℝ) (j : κ) : ℝ := colRatio[a](S₂, T, j)
  have hF : Measurable (Function.uncurry F) := by fun_prop
  -- Step 1: the ratios without the rows `i₁`, `i₂` do not depend on the row `i₁`
  have hu₂ : ∀ (a : ι → κ → ℝ) (r : κ → ℝ), u₂ (Function.update a i₁ r) = u₂ a := fun a r =>
    funext (colRatio_update_row (fun h => notMem_erase i₁ S (mem_of_mem_erase h)) a r T)
  have hzero := integral_sub_integral_mul_eq_zero_of_update
    (μ := fun _ : ι => Measure.pi fun _ : κ => weightLaw[γ]) (i := i₁)
    (φ := fun a r => g (F (u₂ a) r)) (ψ := fun a => g (F (u₂ a) (a i₂)) - ∫ r, g (F (u₂ a) r) ∂Q)
    (fun a r => by rw [hu₂]) fun a r => by simp only [hu₂, Function.update_of_ne hi.symm]
  -- Step 2: the three mean square errors
  obtain ⟨hint₁, hW₁⟩ := integral_sq_rowRatio_sub_decoupled_le_uniformCost hγ hST hs hγs hi₁ hi₂ hi
  obtain ⟨hint₂, hW₂⟩ :=
    integral_sq_rowRatio_sub_decoupled_le_uniformCost hγ hST hs hγs hi₂ hi₁ hi.symm
  rw [erase_right_comm, ← hS₂] at hint₂ hW₂
  have hs0 : 0 < s := by linarith
  have hle : Cw / s ≤ 4 * (Cw / s) := by
    have : 0 ≤ Cw / s := by dsimp only [Cw]; positivity
    linarith
  exact abs_integral_mul_sub_average_le hF (measurable_pi_iff.2 (measurable_colRatio S T))
    (measurable_pi_iff.2 (measurable_colRatio S₂ T)) (measurable_pi_apply i₁)
    (measurable_pi_apply i₂) (measurable_rowRatio S T i₁) (measurable_rowRatio S T i₂) hgK hg01
    hzero hint₁ hint₂ (hW₁.trans hle) (hW₂.trans hle)
    (integral_sq_bar_w_sub_bar_w_erase_two_le_uniformCost hγ hs hγs hi₁ hi₂ hi hgK)

/-- **Quantitative row-ratio analogue of Corollary 7.5.5 (truncated at `b`).**
For `γ ≥ 1`, `2 ≤ |S|`, `s + 2 ≤ |T| - |S|`, `24 γ ≤ s`, `b : ℝ`, and any `K`-Lipschitz
`f : ℝ → ℝ` with values in `[0, 1]`, writing `g x = f (min x b)` and
`B_w a = ∫ r, g ((∑ j ∈ T, r j * u_{S,T}(j))⁻¹) ∂Q`, we have
`E (|S|⁻¹ ∑_{i ∈ S} g(w(i)) - B_w)² ≤ |S|⁻¹ + 4 K √(4 C_w / s)`. -/
theorem integral_sq_empirical_sub_bar_w_le_uniformCost {γ s : ℝ} (hγ : 1 ≤ γ)
    {S : Finset ι} {T : Finset κ} (hS2 : 2 ≤ S.card)
    (hs : s + 2 ≤ (T.card - S.card : ℕ)) (hγs : 24 * γ ≤ s)
    {b : ℝ} {f : ℝ → ℝ} {K : NNReal} (hfK : LipschitzWith K f) (hf01 : ∀ x, 0 ≤ f x ∧ f x ≤ 1) :
    ∫ a, ((S.card : ℝ)⁻¹ * ∑ i ∈ S, f (min (rowRatio[a](S, T, i)) b) -
        ∫ r, f (min (∑ j ∈ T, r j * colRatio[a](S, T, j))⁻¹ b)
          ∂(Measure.pi fun _ : κ => weightLaw[γ])) ^ 2
        ∂weightMatrixLaw[ι, κ, γ] ≤
      (S.card : ℝ)⁻¹ + (2 * K + 2 * K) * Real.sqrt (4 *
        ((6 * (2 * exp 1) ^ 4 + 80 * (2 * exp 1) ^ 6) / s)) := by
  obtain ⟨i₁, hi₁, i₂, hi₂, hne⟩ := Finset.one_lt_card.1 (by omega : 1 < S.card)
  have havg := integral_sq_average_rowRatio_sub_eq (T := T) (f := fun x => f (min x b)) γ hi₁ hi₂
    hne (lipschitzWith_comp_min hfK b).continuous.measurable (C := 1)
    fun x => by rw [abs_of_nonneg (hf01 _).1]; exact (hf01 _).2
  exact le_inv_add_of_average_eq (by exact_mod_cast (by omega : 1 ≤ S.card))
    (integral_sq_sub_integral_le_one _ _ (f := fun x => f (min x b)) (fun _ => hf01 _) _ _)
    (abs_integral_mul_sub_bar_w_le_uniformCost hγ hs hγs hi₁ hi₂ hne hfK hf01) havg

end Lemma754Row

/-! ### Section 5: the auxiliary laws `μ'` and `ν'` -/

section AuxiliaryLaws

variable {ι κ : Type*} [Fintype ι] [Fintype κ] {γ s : ℝ}

/-- **Lemmas 7.5.7 and 7.5.8.** For almost every matrix `a`, the law `μ̄(a)` of
`(1 + ∑ k, c k * w(k))⁻¹` is close to its mean law `μ'`: the distance is at most
`n / (2γ) + (n / γ)²` times the mean distance of the empirical measure `ν(a)` of the row ratios to
an independent copy. Here `n` is the number of rows. If `γ = β n`, then the factor is
`1 / (2β) + 1 / β²`. -/
theorem ae_transportCost_edist_sq_map_inv_one_add_muPrime_le [DecidableEq ι] [Nonempty ι]
    (hγ : 0 < γ) :
    ∀ᵐ a ∂weightMatrixLaw[ι, κ, γ], transportCost (fun z : ℝ × ℝ => edist z.1 z.2 ^ 2)
        ((Measure.pi fun _ : ι => weightLaw[γ]).map fun c =>
          (1 + ∑ k, c k * rowRatio[a](Finset.univ, Finset.univ, k))⁻¹) muPrime[ι, κ, γ] ≤
      ENNReal.ofReal ((Fintype.card ι : ℝ) / (2 * γ) + ((Fintype.card ι : ℝ) / γ) ^ 2) *
        ∫⁻ a', transportCost (fun z : ℝ × ℝ => edist z.1 z.2 ^ 2) rowRatioEmpirical[a]
          rowRatioEmpirical[a'] ∂weightMatrixLaw[ι, κ, γ] :=
  ae_transportCost_edist_sq_map_le_of_perm_invariant weightMatrixLaw[ι, κ, γ] weightLaw[γ]
    (fun a i => rowRatio[a](Finset.univ, Finset.univ, i))
    (measurable_pi_iff.2 (measurable_rowRatio univ univ)) (fun c w => (1 + ∑ k, c k * w k)⁻¹)
    (by fun_prop)
    (fun τ c w => by congr 2; exact Fintype.sum_equiv τ _ _ fun k => by simp)
    (A := {w | 0 ≤ w}) (fun τ _ hw k => hw (τ k))
    ((ae_forall_forall_pos_weightMatrixLaw hγ.le).mono fun a ha k => rowRatio_nonneg ha univ univ k)
    fun _ hw _ hw' => lintegral_edist_sq_inv_one_add_uniformCost_le hγ hw hw'

/-- For almost every matrix of weights with at least as many columns as rows, the column ratios are
in `[0, 1]` and their sum is `card κ - card ι`. -/
theorem ae_colRatio_mem_Icc_and_sum_eq [DecidableEq κ] (h : Fintype.card ι ≤ Fintype.card κ)
    (hγ : 0 ≤ γ) :
    ∀ᵐ a ∂weightMatrixLaw[ι, κ, γ],
      (∀ j, colRatio[a](Finset.univ, Finset.univ, j) ∈ Set.Icc (0 : ℝ) 1) ∧
        ∑ j, colRatio[a](Finset.univ, Finset.univ, j) =
          ((Fintype.card κ - Fintype.card ι : ℕ) : ℝ) :=
  (ae_forall_forall_pos_weightMatrixLaw hγ).mono fun _ ha =>
    ⟨colRatio_mem_Icc ha univ univ, sum_colRatio (S := univ) (T := univ) ha h⟩

/-- **Lemma 7.5.12.** For almost every matrix `a`, the law `ν̄(a)` of `(∑ j, r j * u(j))⁻¹` is close
to its mean law `ν'`: the distance is at most a constant times the mean distance of the empirical
measure `μ(a)` of the column ratios to an independent copy. -/
theorem ae_transportCost_edist_sq_map_inv_sum_nuPrime_le [DecidableEq κ] (hγ : 1 ≤ γ)
    (hγs : 24 * γ ≤ s) (hs : s + 2 ≤ (Fintype.card κ - Fintype.card ι : ℕ)) :
    ∀ᵐ a ∂weightMatrixLaw[ι, κ, γ], transportCost (fun z : ℝ × ℝ => edist z.1 z.2 ^ 2)
        ((Measure.pi fun _ : κ => weightLaw[γ]).map fun r =>
          (∑ j, r j * colRatio[a](Finset.univ, Finset.univ, j))⁻¹) nuPrime[ι, κ, γ] ≤
      ENNReal.ofReal (2 * (2 * exp 1) ^ 4 * (Fintype.card κ : ℝ) * γ ^ 3 / s ^ 4 +
        80 * (2 * exp 1) ^ 6 * (Fintype.card κ : ℝ) ^ 2 * γ ^ 4 / s ^ 6) *
        ∫⁻ a', transportCost (fun z : ℝ × ℝ => edist z.1 z.2 ^ 2) colRatioEmpirical[a]
          colRatioEmpirical[a'] ∂weightMatrixLaw[ι, κ, γ] := by
  have hgap := Nat.sub_pos_iff_lt.1 (Nat.cast_pos.1 (by linarith : (0 : ℝ) < _))
  have : Nonempty κ := Fintype.card_pos_iff.1 (Nat.zero_lt_of_lt hgap)
  exact ae_transportCost_edist_sq_map_le_of_perm_invariant weightMatrixLaw[ι, κ, γ] weightLaw[γ]
    (fun a j => colRatio[a](Finset.univ, Finset.univ, j))
    (measurable_pi_iff.2 (measurable_colRatio univ univ)) (fun r u => (∑ j, r j * u j)⁻¹)
    (by fun_prop)
    (fun τ r u => by congr 1; exact Fintype.sum_equiv τ _ _ fun j => by simp)
    (A := {u | (∀ j, u j ∈ Set.Icc (0 : ℝ) 1) ∧
      ∑ j, u j = (Fintype.card κ - Fintype.card ι : ℕ)})
    (fun τ u ⟨hu, hsum⟩ => ⟨fun j => hu (τ j), (Equiv.sum_comp τ u).trans hsum⟩)
    (ae_colRatio_mem_Icc_and_sum_eq hgap.le (by linarith)) fun u ⟨hu, hsum⟩ u' ⟨hu', hsum'⟩ =>
      lintegral_edist_sq_inv_sum_le_uniformCost hγ hγs hu hu' (hsum.trans hsum'.symm) (hsum ▸ hs)

/-- **Moments of the law `ν'`.** If `γ ≥ 1`, `q > 0` and `4 q γ ≤ s ≤ card κ - card ι`, then the
moment of order `q` of `ν'` is at most `2 (2 e γ / s) ^ q`. -/
theorem lintegral_enorm_rpow_nuPrime_le [DecidableEq κ] {q : ℝ} (hγ : 1 ≤ γ) (hq : 0 < q)
    (hγs : 4 * q * γ ≤ s) (hs : s ≤ (Fintype.card κ - Fintype.card ι : ℕ)) :
    ∫⁻ x, ‖x‖ₑ ^ q ∂nuPrime[ι, κ, γ] ≤ ENNReal.ofReal (2 * (2 * exp 1 * γ / s) ^ q) := by
  have hs0 : 0 < s := lt_of_lt_of_le (by positivity) hγs
  have hgap := Nat.sub_pos_iff_lt.1 (Nat.cast_pos.1 (hs0.trans_le hs))
  rw [lintegral_map (by fun_prop) (by fun_prop), lintegral_prod _ (by fun_prop)]
  refine (lintegral_mono_ae ((ae_colRatio_mem_Icc_and_sum_eq hgap.le (by linarith)).mono
    fun a ⟨hu, hsum⟩ => lintegral_enorm_inv_sum_rpow_le hγ (fun j => (hu j).1)
      (fun j => (hu j).2) (hs.trans_eq hsum.symm) hq hγs)).trans_eq ?_
  rw [lintegral_const, measure_univ, mul_one]

end AuxiliaryLaws

end SpinGlasses
