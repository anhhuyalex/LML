/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Topology.MetricSpace.EntropyIntegralLowerBound
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Order.SuccPred.IntervalSucc
public import LeanMachineLearning.ForMathlib.Topology.MetricSpace.PartitioningScheme
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.Topology.MetricSpace.CoveringNumbers

/-!
# Iteration of covering number bounds over the scales

If `A` is covered by balls of radius `2 ε`, and the part of `A` in each of them is covered by balls
of radius `ε`, then `A` is covered by the smaller balls. The logarithms of the numbers of balls add
up, and the bound can be iterated until the radius exceeds the size of `A`. The only input is a
bound for the covering numbers of the parts `A ∩ B(x, 2 ε)` at the scale `ε`.

Such a bound follows from an inequality of Sudakov's type for a set functional `F`, for example for
the expected supremum of a Gaussian process. It gives an entropy bound in terms of the local modulus
`r ↦ sup_x F(A ∩ B(x, r))`. This is much better than Sudakov's inequality on all of `A`, which only
uses the value `F(A)`.

## Main results

* `Metric.log_externalCoveringNumber_le_sum`: the iteration, for an arbitrary sequence of radii.
* `Metric.HasSeparatedGrowthAt.log_iSup_externalCoveringNumber_le`: the local bound
  from an inequality of Sudakov's type.
* `Metric.log_externalCoveringNumber_le_sum_localModulus`: the sum over the dyadic scales.
* `Metric.log_externalCoveringNumber_le_lintegral_localModulus`: the bound by an integral.

## References

* R. van Handel, *Probability in High Dimension*, version of December 2016, Section 7.4 (the
  iteration method) and Problem 7.17.
-/

open MeasureTheory Set
open scoped ENNReal NNReal

public section

namespace Metric

/-- **The iteration method.** The entropy of `A` at the radius `ρ 0` is at most its entropy at the
radius `ρ n`, plus the sum over `k < n` of the largest entropy at the radius `ρ k` of the part of
`A` in a ball of radius `ρ (k + 1)`. -/
theorem log_externalCoveringNumber_le_sum {X : Type*} [PseudoEMetricSpace X] (A : Set X)
    (ρ : ℕ → ℝ≥0) (n : ℕ) :
    (ENNReal.log (externalCoveringNumber (ρ 0) A : ℕ∞)).toENNReal ≤
      ∑ k ∈ Finset.range n, (ENNReal.log ((⨆ x : X,
        externalCoveringNumber (ρ k) (A ∩ closedEBall x (ρ (k + 1))) : ℕ∞) : ℝ≥0∞)).toENNReal +
      (ENNReal.log (externalCoveringNumber (ρ n) A : ℕ∞)).toENNReal := by
  induction n with
  | zero => simp
  | succ n ih =>
    refine ih.trans ?_
    rw [Finset.sum_range_succ, add_assoc]
    gcongr
    refine (EReal.toENNReal_le_toENNReal (ENNReal.log_le_log (ENat.toENNReal_mono
      (externalCoveringNumber_le_mul_iSup_inter_closedEBall (ρ (n + 1)) (ρ n) A)))).trans ?_
    rw [ENat.toENNReal_mul, ENNReal.log_mul_add, add_comm]
    exact EReal.toENNReal_add_le

variable {T : Type*} [PseudoMetricSpace T] {F : Set T → ℝ≥0∞} {c α : ℝ}

/-- **Entropy of a set from an inequality of Sudakov's type.** If `F` satisfies the growth condition
at the scale `ε`, then `log N(A, ε) ≤ (F A / (c ε))²`. -/
theorem HasSeparatedGrowthAt.log_externalCoveringNumber_le {ε : ℝ≥0}
    (h : HasSeparatedGrowthAt F c α ε) (hc : 0 < c) (hε : 0 < ε) (A : Set T) :
    (ENNReal.log (externalCoveringNumber ε A : ℕ∞)).toENNReal ≤
      (F A / ENNReal.ofReal (c * ε)) ^ 2 := by
  rcases A.eq_empty_or_nonempty with rfl | hA
  · simp
  have h1 := h.mul_sqrt_log_externalCoveringNumber_add_le hc hε subset_rfl hA (b := 0)
    fun _ _ ↦ zero_le
  have hcε : 0 < c * ε := by positivity
  rw [add_zero, mul_comm, ← ENNReal.le_div_iff_mul_le (.inl (ENNReal.ofReal_pos.2 hcε).ne')
    (.inl ENNReal.ofReal_ne_top)] at h1
  refine le_trans (le_of_eq ?_) (pow_le_pow_left₀ zero_le h1 2)
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

/-- **Local entropy from an inequality of Sudakov's type**: at the scale `ε`, the entropy of the
part of `A` in any ball of radius `r` is at most `(ω / (c ε))²`, where `ω` is the largest value of
`F` on such a part. -/
theorem HasSeparatedGrowthAt.log_iSup_externalCoveringNumber_le {ε : ℝ≥0}
    (h : HasSeparatedGrowthAt F c α ε) (hc : 0 < c) (hε : 0 < ε) (A : Set T) (r : ℝ≥0) :
    (ENNReal.log ((⨆ x : T, externalCoveringNumber ε (A ∩ closedEBall x r) : ℕ∞) :
      ℝ≥0∞)).toENNReal ≤ ((⨆ x : T, F (A ∩ closedBall x r)) / ENNReal.ofReal (c * ε)) ^ 2 := by
  have hm : Monotone fun x : ℝ≥0∞ ↦ (ENNReal.log x).toENNReal := fun _ _ hxy ↦
    EReal.toENNReal_le_toENNReal (ENNReal.log_le_log hxy)
  have hcont : Continuous fun x : ℝ≥0∞ ↦ (ENNReal.log x).toENNReal :=
    EReal.continuous_toENNReal.comp ENNReal.continuous_log
  rw [ENat.toENNReal_iSup, hm.map_iSup_of_continuousAt hcont.continuousAt (by simp)]
  refine iSup_le fun x ↦ ?_
  rw [closedEBall_coe]
  refine (h.log_externalCoveringNumber_le hc hε _).trans ?_
  gcongr
  exact le_iSup (fun x : T ↦ F (A ∩ closedBall x r)) x

/-- **Iteration of an inequality of Sudakov's type** (van Handel, Problem 7.17(b), the sum): let `F`
satisfy the growth condition at every scale, let `ω r` be the largest value of `F` on the part of
`A` in a ball of radius `r`, and let `A` be contained in a ball of radius `2 ^ n ε`. Then
`log N(A, ε) ≤ ∑ k < n, (ω (2 ^ (k + 1) ε) / (c 2 ^ k ε))²`. -/
theorem log_externalCoveringNumber_le_sum_localModulus
    (h : ∀ ε : ℝ, 0 < ε → HasSeparatedGrowthAt F c α ε) (hc : 0 < c) {A : Set T} {x₀ : T} {ε : ℝ≥0}
    (hε : 0 < ε) {n : ℕ} (hA : A ⊆ closedBall x₀ (2 ^ n * ε)) :
    (ENNReal.log (externalCoveringNumber ε A : ℕ∞)).toENNReal ≤
      ∑ k ∈ Finset.range n, ((⨆ x : T, F (A ∩ closedBall x (2 ^ (k + 1) * ε))) /
        ENNReal.ofReal (c * (2 ^ k * ε))) ^ 2 := by
  have h1 := log_externalCoveringNumber_le_sum A (fun k ↦ 2 ^ k * ε) n
  have h2 : (ENNReal.log (externalCoveringNumber (2 ^ n * ε) A : ℕ∞)).toENNReal = 0 := by
    rw [EReal.toENNReal_eq_zero_iff, ENNReal.log_le_zero_iff]
    have h3 : externalCoveringNumber (2 ^ n * ε) A ≤ ({x₀} : Set T).encard := by
      refine IsCover.externalCoveringNumber_le_encard fun x hx ↦ ⟨x₀, rfl, ?_⟩
      have h4 : dist x x₀ ≤ (2 ^ n * ε : ℝ≥0) := by exact_mod_cast hA hx
      exact edist_le_coe.2 h4
    simpa using ENat.toENNReal_mono h3
  simp only [h2, add_zero, pow_zero, one_mul] at h1
  refine h1.trans (Finset.sum_le_sum fun k _ ↦ ?_)
  have h5 := (h (2 ^ k * ε : ℝ≥0) (by positivity)).log_iSup_externalCoveringNumber_le hc
    (by positivity) A (2 ^ (k + 1) * ε)
  simpa only [NNReal.coe_mul, NNReal.coe_pow, NNReal.coe_ofNat] using h5

/-- For an increasing function `G`, the value `G (2 r) / r²` is at most `8 ∫ G(2 x) / x³ dx` over
`(r, 2 r]`. -/
private lemma div_sq_le_setLIntegral_Ioc {G : ℝ → ℝ≥0∞} (hG : Monotone G) {r : ℝ} (hr : 0 < r) :
    G (2 * r) / ENNReal.ofReal (r ^ 2) ≤
      8 * ∫⁻ x in Ioc r (2 * r), G (2 * x) / ENNReal.ofReal (x ^ 3) := by
  have h1 : ∫⁻ _ in Ioc r (2 * r), G (2 * r) / ENNReal.ofReal ((2 * r) ^ 3) ≤
      ∫⁻ x in Ioc r (2 * r), G (2 * x) / ENNReal.ofReal (x ^ 3) := by
    refine setLIntegral_mono' measurableSet_Ioc fun x hx ↦ ?_
    have hx0 : 0 < x := hr.trans hx.1
    refine ENNReal.div_le_div (hG (by linarith [hx.1])) (ENNReal.ofReal_le_ofReal ?_)
    exact pow_le_pow_left₀ hx0.le hx.2 3
  refine le_trans (le_of_eq ?_) (mul_le_mul_right h1 8)
  rw [setLIntegral_const, Real.volume_Ioc]
  rw [two_mul, add_sub_cancel_right, ← two_mul]
  simp only [div_eq_mul_inv]
  rw [← ENNReal.ofReal_inv_of_pos (by positivity), ← ENNReal.ofReal_inv_of_pos (by positivity),
    mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  rw [mul_left_comm, ← ENNReal.ofReal_ofNat 8, ← ENNReal.ofReal_mul (by norm_num)]
  congr 2
  field_simp
  norm_num

/-- **Iteration of an inequality of Sudakov's type** (van Handel, Problem 7.17(b), the integral): if
`A` is contained in a ball of radius `R` and `ω r` is the largest value of `F` on the part of `A` in
a ball of radius `r`, then `log N(A, ε) ≤ (8 / c²) ∫ ω(2 x)² / x³ dx` over `(ε, 2 R]`. -/
theorem log_externalCoveringNumber_le_lintegral_localModulus (hF : Monotone F)
    (h : ∀ ε : ℝ, 0 < ε → HasSeparatedGrowthAt F c α ε) (hc : 0 < c) {A : Set T} {x₀ : T} {R : ℝ}
    (hA : A ⊆ closedBall x₀ R) {ε : ℝ≥0} (hε : 0 < ε) :
    (ENNReal.log (externalCoveringNumber ε A : ℕ∞)).toENNReal ≤
      ENNReal.ofReal (8 / c ^ 2) * ∫⁻ x in Ioc (ε : ℝ) (2 * R),
        (⨆ y : T, F (A ∩ closedBall y (2 * x))) ^ 2 / ENNReal.ofReal (x ^ 3) := by
  have hε' : (0 : ℝ) < ε := hε
  set G : ℝ → ℝ≥0∞ := fun x ↦ (⨆ y : T, F (A ∩ closedBall y x)) ^ 2 with hG
  have hGm : Monotone G := fun a b hab ↦ by
    refine pow_le_pow_left₀ zero_le (iSup_mono fun y ↦ hF ?_) 2
    exact inter_subset_inter_right _ (closedBall_subset_closedBall hab)
  have hex : ∃ n : ℕ, R ≤ 2 ^ n * ε := by
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (R / ε) one_lt_two
    exact ⟨n, ((div_lt_iff₀ hε').1 hn).le⟩
  set n := Nat.find hex
  have hn : R ≤ 2 ^ n * ε := Nat.find_spec hex
  have hlt {k : ℕ} (hk : k < n) : 2 ^ k * (ε : ℝ) < R := not_le.1 (Nat.find_min hex hk)
  have hmono : Monotone fun k : ℕ ↦ 2 ^ k * (ε : ℝ) := fun a b hab ↦ by
    beta_reduce
    gcongr
    norm_num
  refine (log_externalCoveringNumber_le_sum_localModulus h hc hε
    (hA.trans (closedBall_subset_closedBall hn))).trans ?_
  have hterm (k : ℕ) : ((⨆ x : T, F (A ∩ closedBall x (2 ^ (k + 1) * ε))) /
      ENNReal.ofReal (c * (2 ^ k * ε))) ^ 2 ≤ ENNReal.ofReal (8 / c ^ 2) *
        ∫⁻ x in Ioc (2 ^ k * (ε : ℝ)) (2 ^ (k + 1) * ε), G (2 * x) / ENNReal.ofReal (x ^ 3) := by
    have h1 := div_sq_le_setLIntegral_Ioc hGm (r := 2 ^ k * ε) (by positivity)
    rw [show 2 * (2 ^ k * (ε : ℝ)) = 2 ^ (k + 1) * ε by ring] at h1
    calc _ = ENNReal.ofReal (1 / c ^ 2) *
          (G (2 ^ (k + 1) * ε) / ENNReal.ofReal ((2 ^ k * ε) ^ 2)) := by
          simp only [div_eq_mul_inv, mul_pow]
          rw [← ENNReal.ofReal_inv_of_pos (by positivity), ← ENNReal.ofReal_pow (by positivity)]
          rw [← ENNReal.ofReal_inv_of_pos (by positivity), mul_left_comm (ENNReal.ofReal _),
            ← ENNReal.ofReal_mul (by positivity)]
          congr 2
          field_simp
      _ ≤ ENNReal.ofReal (1 / c ^ 2) * (8 * ∫⁻ x in Ioc (2 ^ k * (ε : ℝ)) (2 ^ (k + 1) * ε),
          G (2 * x) / ENNReal.ofReal (x ^ 3)) := by gcongr
      _ = _ := by
          rw [← mul_assoc, ← ENNReal.ofReal_ofNat 8, ← ENNReal.ofReal_mul (by positivity),
            one_div_mul_eq_div]
  refine (Finset.sum_le_sum fun k _ ↦ hterm k).trans ?_
  have hunion := lintegral_biUnion_finset (s := Finset.range n) (μ := volume)
    (hmono.pairwise_disjoint_on_Ioc_succ.set_pairwise _) (fun _ _ ↦ measurableSet_Ioc)
    fun x ↦ G (2 * x) / ENNReal.ofReal (x ^ 3)
  simp only [Nat.succ_eq_succ, Nat.succ_eq_add_one] at hunion
  rw [← Finset.mul_sum, ← hunion]
  gcongr
  refine iUnion₂_subset fun k hk ↦ ?_
  have hk' := hlt (Finset.mem_range.1 hk)
  refine Ioc_subset_Ioc (by simpa using hmono (Nat.zero_le k)) ?_
  rw [pow_succ]
  linarith

end Metric

end
