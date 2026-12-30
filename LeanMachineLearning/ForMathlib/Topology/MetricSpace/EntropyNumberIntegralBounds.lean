/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.MetricSpace.CoveringNumbers
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.WeightedMeasureSum
import TauCeti.MeasureTheory.Measure.Lebesgue.IntervalEstimates

/-!
# The entropy integral between two sums over entropy numbers

Let `N ε` be a decreasing function of the radius `ε`, for example a covering number, and let `β n`
be an increasing sequence of thresholds. The entropy numbers are
`e n = inf {ε | N ε < β n}`. For an increasing function `φ` the integral of `φ (N ε)` lies between
`∑ n, φ (β n) (e n - e (n + 1))` and `∑ n, φ (β (n + 1)) (e n - e (n + 1))`. With
`φ x = √(log x)` this compares the entropy integral with sums over entropy numbers.

The upper bound needs `e n → 0`. For an infinite set of points at distance one from each other all
entropy numbers are equal to one, so the sum vanishes, but the entropy integral is infinite.

## Main results

* `Metric.tsum_mul_iInf_sub_iInf_le_lintegral` and `Metric.lintegral_le_tsum_mul_iInf_sub_iInf`: the
  two bounds for a decreasing function `N`.
* `Metric.tsum_sqrt_log_mul_iInf_sub_iInf_le_lintegral` and
  `Metric.lintegral_sqrt_log_le_tsum_mul_iInf_sub_iInf`: the two bounds for covering numbers.
* `Metric.exists_tsum_eq_zero_and_lintegral_sqrt_log_eq_top`: the counterexample to the upper bound
  if the entropy numbers do not tend to zero.

## References

* R. van Handel, *Probability in High Dimension*, version of December 2016, Remark 6.28.
-/

public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace Metric

section Antitone

variable {N : ℝ≥0 → ℝ≥0∞} {β : ℕ → ℝ≥0∞} {φ : ℝ≥0∞ → ℝ≥0∞}

private lemma antitone_iInf (hβ : Monotone β) :
    Antitone fun n => ⨅ (ε : ℝ≥0) (_ : N ε < β n), (ε : ℝ≥0∞) := fun _ _ hmn =>
  iInf_mono fun _ => iInf_mono' fun h => ⟨h.trans_le (hβ hmn), le_rfl⟩

private lemma iInf_le_ofReal {b : ℝ≥0∞} {x : ℝ} (h : N x.toNNReal < b) :
    ⨅ (ε : ℝ≥0) (_ : N ε < b), (ε : ℝ≥0∞) ≤ ENNReal.ofReal x :=
  iInf₂_le (f := fun (ε : ℝ≥0) (_ : N ε < b) => (ε : ℝ≥0∞)) x.toNNReal h

private lemma measurableSet_le_comp (hN : Antitone N) (b : ℝ≥0∞) :
    MeasurableSet {x : ℝ | b ≤ N x.toNNReal} :=
  measurableSet_le measurable_const (hN.measurable.comp measurable_real_toNNReal)

/-- The set of the positive radii `x` with `N x ≥ b` has measure `inf {ε | N ε < b}`. -/
private lemma volume_restrict_setOf_le_comp (hN : Antitone N) (b : ℝ≥0∞) :
    volume.restrict (Ioi 0) {x : ℝ | b ≤ N x.toNNReal} = ⨅ (ε : ℝ≥0) (_ : N ε < b), (ε : ℝ≥0∞) := by
  refine le_antisymm (le_of_forall_gt fun c hc => ?_) ?_
  · obtain ⟨ε, hε⟩ := iInf_lt_iff.1 hc
    obtain ⟨hNε, hεc⟩ := iInf_lt_iff.1 hε
    refine lt_of_le_of_lt ?_ hεc
    rw [Measure.restrict_apply (measurableSet_le_comp hN b)]
    refine (measure_mono (t := Ioc 0 (ε : ℝ)) ?_).trans_eq (by simp)
    rintro x ⟨hx, hx0⟩
    refine ⟨hx0, ?_⟩
    by_contra! h
    exact ((hN (NNReal.le_toNNReal_of_coe_le h.le)).trans_lt hNε).not_ge hx
  · refine (ENNReal.volume_restrict_Ioi_setOf_ofReal_lt _).symm.trans_le
      (measure_mono fun x hx => ?_)
    by_contra h
    exact (iInf_le_ofReal (not_le.1 h)).not_gt hx

private lemma volume_restrict_layer (hN : Antitone N) (hβ : Monotone β) (n : ℕ) :
    volume.restrict (Ioi 0)
        ({x : ℝ | β n ≤ N x.toNNReal} \ {x : ℝ | β (n + 1) ≤ N x.toNNReal}) =
      (⨅ (ε : ℝ≥0) (_ : N ε < β n), (ε : ℝ≥0∞)) -
        ⨅ (ε : ℝ≥0) (_ : N ε < β (n + 1)), (ε : ℝ≥0∞) := by
  rcases eq_or_ne (⨅ (ε : ℝ≥0) (_ : N ε < β (n + 1)), (ε : ℝ≥0∞)) ∞ with h | h
  · have hempty : {x : ℝ | β n ≤ N x.toNNReal} \ {x : ℝ | β (n + 1) ≤ N x.toNNReal} = ∅ := by
      refine eq_empty_of_forall_notMem fun x hx => ?_
      exact ENNReal.ofReal_ne_top (top_le_iff.1
        (h.symm.trans_le (iInf_le_ofReal (not_le.1 hx.2))))
    rw [hempty, measure_empty, h, ENNReal.sub_top]
  · rw [measure_sdiff (fun x hx => (hβ n.le_succ).trans hx)
      (measurableSet_le_comp hN _).nullMeasurableSet (by rwa [volume_restrict_setOf_le_comp hN]),
      volume_restrict_setOf_le_comp hN, volume_restrict_setOf_le_comp hN]

/-- **The lower bound of an entropy integral by entropy numbers** `e n = inf {ε | N ε < β n}`, for a
decreasing function `N` and an increasing function `φ`. -/
theorem tsum_mul_iInf_sub_iInf_le_lintegral (hN : Antitone N) (hβ : Monotone β)
    (hφ : Monotone φ) :
    ∑' n, φ (β n) * ((⨅ (ε : ℝ≥0) (_ : N ε < β n), (ε : ℝ≥0∞)) -
        ⨅ (ε : ℝ≥0) (_ : N ε < β (n + 1)), (ε : ℝ≥0∞)) ≤
      ∫⁻ ε in Ioi (0 : ℝ), φ (N ε.toNNReal) := by
  simp only [← volume_restrict_layer hN hβ]
  exact tsum_mul_measure_sdiff_le_lintegral (w := fun n => φ (β n))
    (fun _ _ hmn _ hx => (hβ hmn).trans hx) (fun n => measurableSet_le_comp hN (β n))
    fun _ _ hx => hφ hx

/-- **The upper bound of an entropy integral by entropy numbers** `e n = inf {ε | N ε < β n}`, for a
decreasing function `N` and an increasing function `φ` that vanishes on the values of `N` below
`β 0`. The entropy numbers have to tend to zero. -/
theorem lintegral_le_tsum_mul_iInf_sub_iInf (hN : Antitone N) (hβ : Monotone β)
    (hφ : Monotone φ) (h0 : ∀ ε, N ε < β 0 → φ (N ε) = 0)
    (hlim : ⨅ (n : ℕ) (ε : ℝ≥0) (_ : N ε < β n), (ε : ℝ≥0∞) = 0) :
    ∫⁻ ε in Ioi (0 : ℝ), φ (N ε.toNNReal) ≤
      ∑' n, φ (β (n + 1)) * ((⨅ (ε : ℝ≥0) (_ : N ε < β n), (ε : ℝ≥0∞)) -
        ⨅ (ε : ℝ≥0) (_ : N ε < β (n + 1)), (ε : ℝ≥0∞)) := by
  simp only [← volume_restrict_layer hN hβ]
  refine lintegral_le_tsum_mul_measure_sdiff (w := fun n => φ (β n))
    (fun _ _ hmn _ hx => (hβ hmn).trans hx) (fun n => measurableSet_le_comp hN (β n))
    (fun _ _ hx => hφ (not_le.1 hx).le) (fun x hx => h0 _ (not_le.1 hx)) ?_
  refine le_antisymm (le_trans (le_iInf fun n => ?_) hlim.le) zero_le
  rw [← volume_restrict_setOf_le_comp hN]
  exact measure_mono (iInter_subset _ n)

end Antitone

private lemma monotone_sqrt_log :
    Monotone fun x : ℝ≥0∞ => (ENNReal.log x).toENNReal ^ (2⁻¹ : ℝ) := fun _ _ h =>
  ENNReal.rpow_le_rpow (EReal.toENNReal_le_toENNReal (ENNReal.log_le_log h)) (by norm_num)

section CoveringNumber

variable {T : Type*} [PseudoEMetricSpace T] {s : Set T} {β : ℕ → ℝ≥0∞}

private lemma antitone_externalCoveringNumber (s : Set T) :
    Antitone fun ε : ℝ≥0 => (externalCoveringNumber ε s : ℝ≥0∞) := fun _ _ h =>
  ENat.toENNReal_le.2 (externalCoveringNumber_anti h)

/-- **The entropy integral is at least a sum over entropy numbers**
`e n = inf {ε | N(s, ε) < β n}`. -/
theorem tsum_sqrt_log_mul_iInf_sub_iInf_le_lintegral (hβ : Monotone β) :
    ∑' n, (ENNReal.log (β n)).toENNReal ^ (2⁻¹ : ℝ) *
        ((⨅ (ε : ℝ≥0) (_ : externalCoveringNumber ε s < β n), (ε : ℝ≥0∞)) -
          ⨅ (ε : ℝ≥0) (_ : externalCoveringNumber ε s < β (n + 1)), (ε : ℝ≥0∞)) ≤
      ∫⁻ ε in Ioi (0 : ℝ),
        (ENNReal.log (externalCoveringNumber ε.toNNReal s)).toENNReal ^ (2⁻¹ : ℝ) :=
  tsum_mul_iInf_sub_iInf_le_lintegral (antitone_externalCoveringNumber s) hβ monotone_sqrt_log

/-- **The entropy integral is at most a sum over entropy numbers** `e n = inf {ε | N(s, ε) < β n}`
if `β 0 ≤ 2` and the entropy numbers tend to zero. -/
theorem lintegral_sqrt_log_le_tsum_mul_iInf_sub_iInf (hβ : Monotone β) (hβ0 : β 0 ≤ 2)
    (hlim : ⨅ (n : ℕ) (ε : ℝ≥0) (_ : externalCoveringNumber ε s < β n), (ε : ℝ≥0∞) = 0) :
    ∫⁻ ε in Ioi (0 : ℝ),
        (ENNReal.log (externalCoveringNumber ε.toNNReal s)).toENNReal ^ (2⁻¹ : ℝ) ≤
      ∑' n, (ENNReal.log (β (n + 1))).toENNReal ^ (2⁻¹ : ℝ) *
        ((⨅ (ε : ℝ≥0) (_ : externalCoveringNumber ε s < β n), (ε : ℝ≥0∞)) -
          ⨅ (ε : ℝ≥0) (_ : externalCoveringNumber ε s < β (n + 1)), (ε : ℝ≥0∞)) := by
  refine lintegral_le_tsum_mul_iInf_sub_iInf (antitone_externalCoveringNumber s) hβ
    monotone_sqrt_log (fun ε hε => ?_) hlim
  have h2 : externalCoveringNumber ε s < 2 := by
    have h := hε.trans_le hβ0
    exact ENat.toENNReal_lt.1 (by simpa using h)
  have h1 : (externalCoveringNumber ε s : ℝ≥0∞) ≤ 1 := by
    have h : externalCoveringNumber ε s ≤ 1 := Order.le_of_lt_add_one (by rwa [one_add_one_eq_two])
    simpa using ENat.toENNReal_le.2 h
  have hlog : ENNReal.log (externalCoveringNumber ε s) ≤ 0 := by
    simpa using ENNReal.log_le_log h1
  simp [EReal.toENNReal_of_nonpos hlog]

end CoveringNumber

/-- **The upper bound fails if the entropy numbers do not tend to zero.** For the discrete metric on
an infinite set all entropy numbers are equal to one, so that the sums of the differences vanish.
But the entropy integral is infinite. -/
theorem exists_tsum_eq_zero_and_lintegral_sqrt_log_eq_top :
    ∃ (T : Type) (_ : MetricSpace T), (∀ x y : T, dist x y ≤ 1) ∧
      (∀ β : ℕ → ℝ≥0∞, (∀ n, 1 < β n ∧ β n ≠ ∞) →
        ∑' n, (ENNReal.log (β (n + 1))).toENNReal ^ (2⁻¹ : ℝ) *
          ((⨅ (ε : ℝ≥0) (_ : externalCoveringNumber ε (univ : Set T) < β n), (ε : ℝ≥0∞)) -
            ⨅ (ε : ℝ≥0) (_ : externalCoveringNumber ε (univ : Set T) < β (n + 1)),
              (ε : ℝ≥0∞)) = 0) ∧
      ∫⁻ ε in Ioi (0 : ℝ),
        (ENNReal.log (externalCoveringNumber ε.toNNReal (univ : Set T))).toENNReal ^ (2⁻¹ : ℝ) =
        ∞ := by
  let m : MetricSpace (Option ℕ) :=
    { dist := fun x y => if x = y then 0 else 1
      dist_self := fun x => by simp
      dist_comm := fun x y => by simp only [eq_comm]
      dist_triangle := fun x y z => by
        by_cases hxz : x = z <;> by_cases hxy : x = y <;> by_cases hyz : y = z <;>
          simp_all
      eq_of_dist_eq_zero := fun {x y} h => by by_contra hxy; simp [hxy] at h }
  have hd (x y : Option ℕ) : dist x y = if x = y then 0 else 1 := rfl
  have hle (x y : Option ℕ) : dist x y ≤ 1 := by rw [hd]; split_ifs <;> norm_num
  have htop {ε : ℝ≥0} (hε : ε < 1) : externalCoveringNumber ε (univ : Set (Option ℕ)) = ⊤ := by
    simp only [externalCoveringNumber, iInf_eq_top]
    intro C hC
    have hCu : C = univ := eq_univ_of_forall fun x => by
      obtain ⟨y, hy, hxy⟩ := hC (mem_univ x)
      have h : dist x y < 1 := by
        rw [← coe_nnDist]
        exact_mod_cast (ENNReal.coe_le_coe.1 (by rwa [← eDist_nnDist])).trans_lt hε
      rw [hd] at h
      by_cases hx : x = y
      · exact hx ▸ hy
      · simp [hx] at h
    rw [hCu, encard_univ, ENat.card_eq_top_of_infinite]
  have hone : externalCoveringNumber 1 (univ : Set (Option ℕ)) = 1 := by
    refine externalCoveringNumber_eq_one_of_ediam_le univ_nonempty ?_
    exact ediam_le fun x _ y _ => by rw [edist_dist]; simpa using hle x y
  have he {b : ℝ≥0∞} (hb : 1 < b ∧ b ≠ ∞) :
      ⨅ (ε : ℝ≥0) (_ : externalCoveringNumber ε (univ : Set (Option ℕ)) < b), (ε : ℝ≥0∞) = 1 := by
    refine le_antisymm (iInf₂_le 1 (by simpa [hone] using hb.1)) (le_iInf₂ fun ε hε => ?_)
    by_contra! h
    rw [htop (by exact_mod_cast h)] at hε
    exact not_top_lt hε
  refine ⟨Option ℕ, m, hle, fun β hβ => by simp [he (hβ _)], ?_⟩
  refine top_le_iff.1 (le_trans ?_
    (lintegral_mono_set (μ := volume) (Ioo_subset_Ioi_self : Ioo (0 : ℝ) 1 ⊆ Ioi 0)))
  rw [setLIntegral_congr_fun (g := fun _ => ∞) measurableSet_Ioo fun ε hε => ?_]
  · simp
  · rw [htop (by simpa using hε.2)]
    simp
end Metric
