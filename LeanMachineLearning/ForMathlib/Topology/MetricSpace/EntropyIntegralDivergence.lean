/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Mathlib.Topology.MetricSpace.CoveringNumbers
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.SqrtENNRealLog
import LeanMachineLearning.ForMathlib.Topology.MetricSpace.LipschitzEntropy
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import TauCeti.Analysis.Normed.Module.CoveringNumber

/-!
# Divergence of the entropy integral

If the covering numbers of a set are at least `exp (c ε ^ (-p))` with `p ≥ 2`, then
`∫₀ √(log N(ε)) dε = ∞`, so Dudley's inequality gives no bound. This is the case for the Lipschitz
functions on a set with nonempty interior in a space of dimension `d ≥ 2`, where `p = d`.

## Main results

* `Metric.setLIntegral_sqrt_log_externalCoveringNumber_eq_top`: the general statement.
* `Metric.totallyBounded_iff_externalCoveringNumber_ne_top`: total boundedness by covering numbers.
* `Metric.totallyBounded_of_setLIntegral_sqrt_log_ne_top`: a set with a finite entropy integral is
  totally bounded.
* `Metric.exists_finset_isSeparated_card_eq`, `Metric.exists_finset_isSeparated_card_eq_ceil`:
  separated sets with a given number of points.
* `lintegral_sqrt_log_externalCoveringNumber_eq_top_of_lipschitzWith_subset` and
  `lintegral_sqrt_log_externalCoveringNumber_lipschitzWith_eq_zero_eq_top`, in the namespace
  `BoundedContinuousFunction`: the Lipschitz functions.

## References

* R. van Handel, *Probability in High Dimension*, Problem 5.11(c).
-/

public section

open Filter MeasureTheory Set
open scoped BoundedContinuousFunction ENNReal NNReal Topology

namespace Metric

variable {X : Type*} [PseudoEMetricSpace X] {A : Set X}

/-- **Divergence of the entropy integral**: if `N(ε) ≥ exp (c ε ^ (-p))` for small `ε`, where
`c > 0` and `p ≥ 2`, then `∫₀^δ √(log N(ε)) dε = ∞` for every `δ > 0`. -/
theorem setLIntegral_sqrt_log_externalCoveringNumber_eq_top {c p : ℝ} (hc : 0 < c) (hp : 2 ≤ p)
    (h : ∀ᶠ ε : ℝ≥0 in 𝓝[>] 0,
      ENNReal.ofReal (Real.exp (c * (ε : ℝ) ^ (-p))) ≤ externalCoveringNumber ε A)
    {r : ℝ} (hr : 0 < r) :
    ∫⁻ ε in Ioo 0 r,
      (ENNReal.log (externalCoveringNumber ε.toNNReal A : ℝ≥0∞)).toENNReal ^ (2⁻¹ : ℝ) = ∞ := by
  obtain ⟨b, hb, hbh⟩ := (nhdsGT_basis (0 : ℝ≥0)).eventually_iff.1 h
  have hδ : 0 < min r b := lt_min hr hb
  set δ : ℝ := min r b
  have hdiv : ∫⁻ ε in Ioo 0 δ, ENNReal.ofReal (√c * ε ^ (-p / 2)) = ∞ := by
    by_contra htop
    have hint : IntegrableOn (fun ε : ℝ ↦ √c * ε ^ (-p / 2)) (Ioo 0 δ) := by
      refine ⟨by fun_prop, ?_⟩
      rw [hasFiniteIntegral_iff_ofReal]
      · exact lt_top_iff_ne_top.2 htop
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with ε hε
        have := hε.1
        positivity
    have := (intervalIntegral.integrableOn_Ioo_rpow_iff hδ).1
      ((integrable_const_mul_iff (Real.sqrt_pos.2 hc).ne'.isUnit _).1 hint)
    linarith
  refine top_le_iff.1 (hdiv.ge.trans ((setLIntegral_mono' measurableSet_Ioo fun ε hε ↦ ?_).trans
    (lintegral_mono_set (Ioo_subset_Ioo_right (min_le_left r b)))))
  have hε0 := hε.1
  have h1 := hbh ⟨Real.toNNReal_pos.2 hε0,
    (Real.toNNReal_lt_iff_lt_coe hε0.le).2 (hε.2.trans_le (min_le_right r b))⟩
  rw [Real.coe_toNNReal _ hε0.le] at h1
  refine le_trans (le_of_eq ?_) (ENNReal.monotone_sqrt_log h1)
  dsimp only
  rw [ENNReal.sqrt_log_ofReal (Real.one_le_exp (by positivity)), Real.log_exp, Real.sqrt_mul hc.le]
  rw [Real.sqrt_eq_rpow (ε ^ (-p)), ← Real.rpow_mul hε0.le, mul_one_div]

/-- A set is totally bounded if and only if its covering numbers at all positive radii are
finite. -/
theorem totallyBounded_iff_externalCoveringNumber_ne_top :
    TotallyBounded A ↔ ∀ ε : ℝ≥0, 0 < ε → externalCoveringNumber ε A ≠ ⊤ := by
  refine ⟨fun h ε hε => ?_, fun h => EMetric.totallyBounded_iff.2 fun ε hε => ?_⟩
  · obtain ⟨N, -, hN, hcov⟩ := exists_finite_isCover_of_totallyBounded hε.ne' h
    exact ne_top_of_le_ne_top hN.encard_lt_top.ne hcov.externalCoveringNumber_le_encard
  · obtain ⟨δ, hδ0, hδε⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hε
    have h1 := lt_top_iff_ne_top.2 (h δ (ENNReal.coe_pos.1 hδ0))
    simp only [externalCoveringNumber, iInf_lt_iff] at h1
    obtain ⟨C, hC, hCfin⟩ := h1
    refine ⟨C, encard_lt_top_iff.1 hCfin, fun a ha => mem_iUnion₂.2 ?_⟩
    obtain ⟨c, hc, hac⟩ := hC ha
    exact ⟨c, hc, lt_of_le_of_lt hac hδε⟩

/-- **A finite entropy integral gives a totally bounded set**, however small the interval of
integration is. -/
theorem totallyBounded_of_setLIntegral_sqrt_log_ne_top {r : ℝ} (hr : 0 < r)
    (h : ∫⁻ ε in Ioo 0 r,
      (ENNReal.log (externalCoveringNumber ε.toNNReal A : ℝ≥0∞)).toENNReal ^ (2⁻¹ : ℝ) ≠ ∞) :
    TotallyBounded A := by
  refine totallyBounded_iff_externalCoveringNumber_ne_top.2 fun δ hδ htop =>
    h (top_le_iff.1 ?_)
  have h1 : ∫⁻ _ in Ioo 0 (min r δ), ∞ = ∞ := by
    simp [ENNReal.top_mul, hr, hδ.ne']
  refine h1.ge.trans ((setLIntegral_mono' measurableSet_Ioo fun ε hε => ?_).trans
    (lintegral_mono_set (Ioo_subset_Ioo_right (min_le_left r δ))))
  have h2 : externalCoveringNumber ε.toNNReal A = ⊤ := top_le_iff.1 (htop.ge.trans
    (externalCoveringNumber_anti (Real.toNNReal_le_iff_le_coe.2
      (hε.2.le.trans (min_le_right r δ)))))
  simp [h2]

/-- A set whose packing number is at least `m` has separated subsets with exactly `m` points. -/
theorem exists_finset_isSeparated_card_eq {ε : ℝ≥0} {m : ℕ} (h : m ≤ packingNumber ε A) :
    ∃ I : Finset X, (I : Set X) ⊆ A ∧ IsSeparated ε (I : Set X) ∧ I.card = m := by
  obtain ⟨C, hCA, hC, hm⟩ : ∃ C ⊆ A, IsSeparated ε C ∧ (m : ℕ∞) ≤ C.encard := by
    rcases m with _ | m
    · exact ⟨∅, empty_subset A, by simp, by simp⟩
    · have : (m : ℕ∞) < packingNumber ε A := lt_of_lt_of_le (by exact_mod_cast m.lt_succ_self) h
      simp only [packingNumber, lt_iSup_iff] at this
      obtain ⟨C, hCA, hC, hm⟩ := this
      exact ⟨C, hCA, hC, by exact_mod_cast Order.add_one_le_of_lt hm⟩
  obtain ⟨I, hIC, hI⟩ := exists_subset_encard_eq hm
  have hfin := finite_of_encard_eq_coe hI
  refine ⟨hfin.toFinset, by simpa using hIC.trans hCA, by simpa using hC.subset hIC, ?_⟩
  rw [hfin.encard_eq_coe_toFinset_card] at hI
  exact_mod_cast hI

/-- A set which is not covered by fewer than `x` balls of radius `ε` contains `⌈x⌉` points with
distances more than `ε`. -/
theorem exists_finset_isSeparated_card_eq_ceil {ε : ℝ≥0} {x : ℝ}
    (h : ENNReal.ofReal x ≤ coveringNumber ε A) :
    ∃ I : Finset X, (I : Set X) ⊆ A ∧ IsSeparated ε (I : Set X) ∧ I.card = ⌈x⌉₊ := by
  refine exists_finset_isSeparated_card_eq (le_trans ?_ (coveringNumber_le_packingNumber ε A))
  generalize coveringNumber ε A = N at h ⊢
  induction N with
  | top => exact le_top
  | coe N =>
    rw [ENat.toENNReal_coe, ENNReal.ofReal_le_natCast] at h
    exact_mod_cast Nat.ceil_le.2 h

end Metric

namespace BoundedContinuousFunction

open Metric

/-- **The Lipschitz functions on a space of dimension `p ≥ 2`** have an infinite entropy integral:
let the covering numbers of `X` be at least `c η ^ (-p)` for small `η`. If a class contains the
`L`-Lipschitz functions `X → [0, M]` which vanish at `x₀`, then its entropy integral diverges at
zero. -/
theorem setLIntegral_sqrt_log_externalCoveringNumber_eq_top_of_lipschitzWith_subset {X : Type*}
    [PseudoMetricSpace X] {L : ℝ≥0} (hL : 0 < L) {M : ℝ} (hM : 0 < M) {x₀ : X} {A : Set (X →ᵇ ℝ)}
    (hA : {f : X →ᵇ ℝ | LipschitzWith L f ∧ f x₀ = 0 ∧ ∀ x, f x ∈ Icc 0 M} ⊆ A) {c p : ℝ}
    (hc : 0 < c) (hp : 2 ≤ p) (h : ∀ᶠ η : ℝ≥0 in 𝓝[>] 0,
      ENNReal.ofReal (c * (η : ℝ) ^ (-p)) ≤ coveringNumber η (univ : Set X)) {r : ℝ} (hr : 0 < r) :
    ∫⁻ ε in Ioo 0 r,
      (ENNReal.log (externalCoveringNumber ε.toNNReal A : ℝ≥0∞)).toENNReal ^ (2⁻¹ : ℝ) = ∞ := by
  have hL' : (0 : ℝ) < L := hL
  have hK : 0 < c * (6 / L) ^ (-p) := by positivity
  set K : ℝ := c * (6 / L) ^ (-p) with hKdef
  refine setLIntegral_sqrt_log_externalCoveringNumber_eq_top (c := Real.log 2 * (K / 2)) (p := p)
    (mul_pos (Real.log_pos one_lt_two) (by positivity)) hp ?_ hr
  -- separation at the scale `6 ε / L`
  have hη : Tendsto (fun ε : ℝ≥0 ↦ 6 / L * ε) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Continuous fun ε : ℝ≥0 ↦ 6 / L * ε := by fun_prop
      simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      have : 0 < ε := hε
      exact Set.mem_Ioi.2 (by positivity)
  have hcoe : Tendsto (fun ε : ℝ≥0 ↦ (ε : ℝ)) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨(NNReal.continuous_coe.tendsto 0).mono_left nhdsWithin_le_nhds,
      self_mem_nhdsWithin⟩
  filter_upwards [hη.eventually h, self_mem_nhdsWithin,
    hcoe.eventually (nhdsWithin_le_nhds (Iio_mem_nhds (by positivity : (0 : ℝ) < M / 3))),
    ((tendsto_rpow_neg_nhdsGT_zero (by linarith : -p < 0)).comp hcoe).eventually_ge_atTop (2 / K)]
    with ε hηε hε hεM hεK
  have hε' : (0 : ℝ) < ε := hε
  have hrpow : c * ((6 / L * ε : ℝ≥0) : ℝ) ^ (-p) = K * (ε : ℝ) ^ (-p) := by
    push_cast
    rw [Real.mul_rpow (by positivity) hε'.le, ← mul_assoc]
  rw [hrpow] at hηε
  obtain ⟨I, -, hI, hIcard⟩ := exists_finset_isSeparated_card_eq_ceil hηε
  have hpack := two_pow_card_sub_one_le_packingNumber_of_lipschitzWith_subset (δ := 2 * ε)
    (ε := 3 * ε) (by push_cast; linarith) (by linarith [mem_Iio.1 hεM]) hA (I := I)
    fun x hx y hy hxy ↦ by
      have h1 : ((6 / L * ε : ℝ≥0) : ℝ≥0∞) < edist x y := hI hx hy hxy
      rw [eDist_nnDist, ENNReal.coe_lt_coe, ← NNReal.coe_lt_coe, coe_nnDist] at h1
      push_cast at h1
      have h2 := mul_le_mul_of_nonneg_left h1.le hL'.le
      rw [← mul_assoc, mul_div_cancel₀ _ hL'.ne'] at h2
      linarith
  refine le_trans ?_ (ENat.toENNReal_le.2
    (hpack.trans (packingNumber_two_mul_le_externalCoveringNumber ε _)))
  rw [hIcard, ENat.toENNReal_coe, ← ENNReal.ofReal_natCast]
  refine ENNReal.ofReal_le_ofReal ?_
  push_cast
  rw [mul_assoc, Real.exp_mul, Real.exp_log two_pos, ← Real.rpow_natCast]
  refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
  have h1 : 2 ≤ K * (ε : ℝ) ^ (-p) := by
    have := (div_le_iff₀' hK).1 hεK
    exact this
  have h2 : K * (ε : ℝ) ^ (-p) ≤ ⌈K * (ε : ℝ) ^ (-p)⌉₊ := Nat.le_ceil _
  rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 (by linarith)).ne'), Nat.cast_one]
  linarith

/-- **No bound from the entropy integral in dimension `d ≥ 2`**: let `K` be a set with nonempty
interior in a normed space of finite dimension at least two, and `L, M > 0`. If a class contains the
`L`-Lipschitz functions `K → [0, M]` which vanish at `x₀ ∈ K`, then its entropy integral is
infinite. -/
theorem lintegral_sqrt_log_externalCoveringNumber_eq_top_of_lipschitzWith_subset {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (hE : 2 ≤ Module.finrank ℝ E) {K : Set E} (hK : (interior K).Nonempty) {L : ℝ≥0} (hL : 0 < L)
    {M : ℝ} (hM : 0 < M) {x₀ : K} {A : Set (K →ᵇ ℝ)}
    (hA : {f : K →ᵇ ℝ | LipschitzWith L f ∧ f x₀ = 0 ∧ ∀ x, f x ∈ Icc 0 M} ⊆ A) :
    ∫⁻ ε in Ioi (0 : ℝ),
      (ENNReal.log (externalCoveringNumber ε.toNNReal A : ℝ≥0∞)).toENNReal ^ (2⁻¹ : ℝ) = ∞ := by
  obtain ⟨x, hx⟩ := hK
  obtain ⟨r, hr, hrK⟩ := nhds_basis_closedBall.mem_iff.1 (mem_interior_iff_mem_nhds.1 hx)
  lift r to ℝ≥0 using hr.le
  refine top_le_iff.1 ((setLIntegral_sqrt_log_externalCoveringNumber_eq_top_of_lipschitzWith_subset
    hL hM hA (c := (r : ℝ) ^ Module.finrank ℝ E) (p := Module.finrank ℝ E) (by positivity)
    (by exact_mod_cast hE) ?_ one_pos).ge.trans (lintegral_mono_set Ioo_subset_Ioi_self))
  filter_upwards [self_mem_nhdsWithin] with η hη
  have hη' : (0 : ℝ) < η := hη
  have h1 : (externalCoveringNumber η (closedBall x r) : ℝ≥0∞) ≤
      coveringNumber η (univ : Set K) := by
    refine ENat.toENNReal_le.2 ((externalCoveringNumber_mono_set hrK).trans
      ((externalCoveringNumber_le_coveringNumber η K).trans_eq ?_))
    rw [← isometry_subtypeVal.coveringNumber_image' Subtype.val_injective.injOn, image_univ,
      Subtype.range_coe]
  refine le_trans (le_of_eq ?_)
    ((TauCeti.div_pow_finrank_le_externalCoveringNumber_closedBall x r η).trans h1)
  rw [Real.rpow_neg hη'.le, Real.rpow_natCast, ← div_eq_mul_inv, ← div_pow]
  rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_div_of_pos hη', ENNReal.ofReal_coe_nnreal,
    ENNReal.ofReal_coe_nnreal]

/-- **No bound from the entropy integral for the Wasserstein distance in dimension `d ≥ 2`** (van
Handel, Problem 5.11(c)): the entropy integral of the `L`-Lipschitz functions on `K` which vanish at
`x₀` is infinite, for every set `K` with nonempty interior. -/
theorem lintegral_sqrt_log_externalCoveringNumber_lipschitzWith_eq_zero_eq_top {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (hE : 2 ≤ Module.finrank ℝ E) {K : Set E} (hK : (interior K).Nonempty) {L : ℝ≥0} (hL : 0 < L)
    (x₀ : K) :
    ∫⁻ ε in Ioi (0 : ℝ), (ENNReal.log (externalCoveringNumber ε.toNNReal
      {f : K →ᵇ ℝ | LipschitzWith L f ∧ f x₀ = 0} : ℝ≥0∞)).toENNReal ^ (2⁻¹ : ℝ) = ∞ :=
  lintegral_sqrt_log_externalCoveringNumber_eq_top_of_lipschitzWith_subset hE hK hL one_pos
    fun _ hf ↦ ⟨hf.1, hf.2.1⟩

end BoundedContinuousFunction
