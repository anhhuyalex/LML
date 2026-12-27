/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Topology.MetricSpace.PartitioningScheme
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.SqrtENNRealLog
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.SumInvSq
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.GeometricRiemannSum
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Combinatorics.Hall.Basic
import Mathlib.MeasureTheory.Measure.Real
import TauCeti.Topology.MetricSpace.Cover

/-!
# Majorizing measures

The chaining functional `γ_α(T)` of a pseudometric space `T` is defined by numbered partitions. Here
the numbers are replaced by a measure `μ` on `T`: a piece `A` is given the number `1 / μ A`. In the
end also the partitions disappear. Up to constants which depend on `α` only,

`γ_α(T) ≍ inf_μ sup_t ∫₀^∞ √(log (1 / μ (B(t, ε)))) dε`,

where `μ` runs over the probability measures on `T`. This is the original form of the functional in
the theorems of Fernique and Talagrand on Gaussian processes.

*From a measure to partitions.* At the scale `ε` the points `t` are grouped by the size of
`μ (B(t, ε))` up to a factor `2`. In the group of the points with `μ (B(t, ε)) ≈ 2 ^ (-j)` there are
at most `2 ^ (j + 1)` points with disjoint balls, so the group is divided into so many pieces of
diameter at most `4 ε`. By Hall's theorem all the pieces can be numbered such that the piece of `t`
has a number less than `4 / μ (B(t, ε))`. The partitions at different scales are not related, and no
growth condition is needed.

*From partitions to a measure.* The measure is a sum of point masses, one in each piece at each
level, with weight `∏ m ≤ n, 1 / (4 (ℓ m + 1) ^ 2)` for the piece with the numbers `ℓ 0, …, ℓ n`.

The square root of the logarithm is written as in Dudley's entropy integral, so it is `∞` on balls
of mass `0`. The balls are closed. For open balls the integral is the same, since the masses differ
for countably many radii only.

## Main results

* `exists_injective_add_one_mul_le_one`: positive numbers of sum at most `1` can be numbered such
  that the number `k` is at most `1 / (k + 1)`.
* `Metric.chainingFunctional_le_iSup_tsum_sqrt_log_measure`: the upper bound for `γ_α(T)` by a sum
  over partitions and a measure.
* `Metric.chainingFunctional_le_iSup_lintegral_sqrt_log_measure`: the upper bound by the integral.
* `Metric.exists_isProbabilityMeasure_sqrt_log_inv_measure_le`: the measure of a sequence of
  numbered partitions.
* `Metric.iInf_iSup_lintegral_sqrt_log_measure_le_chainingFunctional`: the lower bound for `γ_α(T)`.

## References

* R. van Handel, *Probability in High Dimension*, lecture notes, Princeton University, 2016,
  Problem 6.10.
* M. Talagrand, *Regularity of Gaussian processes*, Acta Mathematica 159, 1987, 99–149.
-/

open MeasureTheory Set
open scoped ENNReal NNReal

public section

/-- **Numbering by size**: if at most `m + 1` elements `k` satisfy `c k ≤ m`, for every `m`, then
the elements can be numbered without repetition such that the number of `k` is at most `c k`. -/
theorem exists_injective_forall_le_of_card_le {κ : Type*} {c : κ → ℕ}
    (h : ∀ (m : ℕ) (s : Finset κ), (∀ k ∈ s, c k ≤ m) → s.card ≤ m + 1) :
    ∃ ℓ : κ → ℕ, Function.Injective ℓ ∧ ∀ k, ℓ k ≤ c k := by
  obtain ⟨ℓ, hℓ, hc⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective
    fun k => Finset.range (c k + 1)).1 fun s => by
      rcases s.eq_empty_or_nonempty with rfl | hs
      · simp
      obtain ⟨k, hk, hmax⟩ := s.exists_max_image c hs
      refine (h (c k) s hmax).trans ?_
      rw [← Finset.card_range (c k + 1)]
      exact Finset.card_le_card (Finset.subset_biUnion_of_mem (fun k => Finset.range (c k + 1)) hk)
  exact ⟨ℓ, hℓ, fun k => Nat.lt_succ_iff.1 (Finset.mem_range.1 (hc k))⟩

/-- **Numbering by mass**: positive numbers `m k` whose finite sums are at most `1` can be numbered
without repetition by `0, 1, 2, …` such that `m k ≤ 1 / (ℓ k + 1)`. For finitely many numbers in
decreasing order this is the inequality `m k ≤ 1 / k`. -/
theorem exists_injective_add_one_mul_le_one {κ : Type*} {m : κ → ℝ} (h0 : ∀ k, 0 < m k)
    (h1 : ∀ s : Finset κ, ∑ k ∈ s, m k ≤ 1) :
    ∃ ℓ : κ → ℕ, Function.Injective ℓ ∧ ∀ k, ((ℓ k + 1 : ℕ) : ℝ) * m k ≤ 1 := by
  have hm (k : κ) : m k ≤ 1 := by simpa using h1 {k}
  have hfloor (k : κ) : 1 ≤ ⌊(m k)⁻¹⌋₊ :=
    Nat.le_floor (by simpa using (one_le_inv₀ (h0 k)).2 (hm k))
  obtain ⟨ℓ, hℓ, hle⟩ := exists_injective_forall_le_of_card_le
    (c := fun k => ⌊(m k)⁻¹⌋₊ - 1) fun n s hs => by
      have h2 : ∀ k ∈ s, ((n + 2 : ℕ) : ℝ)⁻¹ < m k := fun k hk => by
        have h3 : ⌊(m k)⁻¹⌋₊ < n + 2 := by have := hs k hk; omega
        exact inv_lt_of_inv_lt₀ (h0 k) (Nat.lt_of_floor_lt h3)
      rcases s.eq_empty_or_nonempty with rfl | hne
      · simp
      have h4 := (Finset.sum_lt_sum_of_nonempty hne h2).trans_le (h1 s)
      rw [Finset.sum_const, nsmul_eq_mul, ← div_eq_mul_inv, div_lt_one (by positivity)] at h4
      have h5 : s.card < n + 2 := by exact_mod_cast h4
      omega
  refine ⟨ℓ, hℓ, fun k => ?_⟩
  have h2 : ℓ k + 1 ≤ ⌊(m k)⁻¹⌋₊ := by have := hle k; have := hfloor k; omega
  rw [← le_div_iff₀ (h0 k), one_div]
  exact (Nat.cast_le.2 h2).trans (Nat.floor_le (inv_pos.2 (h0 k)).le)

namespace Metric

/-- The square root of the logarithm of an extended nonnegative number. -/
local notation "sqrtLog(" x ")" => EReal.toENNReal (ENNReal.log x) ^ (2⁻¹ : ℝ)

variable {T : Type*} [PseudoMetricSpace T] {α r : ℝ≥0}

/-- The chaining functional is at most the cost of any sequence of numbered partitions; the
partitions need not be finer and finer. -/
private lemma chainingFunctional_le_iSup_tsum {ℓ : ℕ → T → ℕ} {f : ℕ → T → ℝ≥0∞}
    (hT : ∀ s t : T, nnDist s t ≤ 2 * r)
    (hℓ : ∀ n s t, ℓ n s = ℓ n t → nnDist s t ≤ 2 * (r * α ^ (n + 1)))
    (hf : ∀ n t, sqrtLog(((ℓ n t + 1 : ℕ) : ℝ≥0∞)) ≤ f n t) :
    chainingFunctional α T ≤ ⨆ t, ∑' n, ((r * α ^ n : ℝ≥0) : ℝ≥0∞) * (1 + f n t) := by
  rw [chainingFunctional_def]
  refine iInf₂_le_of_le r ℓ (iInf_le_of_le (fun n s t h => ?_) (iSup_mono fun t =>
    tsum_le_tsum fun n => ?_))
  · rcases n with - | n
    · simpa using hT s t
    · exact hℓ n s t (h n n.lt_succ_self)
  · refine mul_le_mul_right ?_ _
    rw [ENNReal.ofReal_add zero_le_one (Real.sqrt_nonneg _), ENNReal.ofReal_one,
      ← ENNReal.sqrt_log_natCast (Nat.succ_pos _)]
    exact add_le_add_right (hf n t) 1

/-- **Majorizing measures bound the chaining functional, discrete form** (van Handel, Problem
6.10(a)). Let the pieces of the partition `p n` of `T` have diameter at most `2 r α ^ (n + 1)`, and
let `μ` have mass at most `1`. Then
`γ_α(T) ≤ sup_t ∑ n, r α ^ n (1 + √(log (1 / μ (A n t))))`, where `A n t` is the piece of `t` in
`p n`. -/
theorem chainingFunctional_le_iSup_tsum_sqrt_log_measure [MeasurableSpace T] {μ : Measure T}
    (hμ : μ univ ≤ 1) (hα : 0 < α) (hr : 0 < r) (hT : ∀ s t : T, nnDist s t ≤ 2 * r)
    {κ : ℕ → Type*} {p : ∀ n, T → κ n} (hm : ∀ n t, MeasurableSet {s | p n s = p n t})
    (hp : ∀ n s t, p n s = p n t → nnDist s t ≤ 2 * (r * α ^ (n + 1))) :
    chainingFunctional α T ≤ ⨆ t, ∑' n, ((r * α ^ n : ℝ≥0) : ℝ≥0∞) *
      (1 + sqrtLog((μ {s | p n s = p n t})⁻¹)) := by
  by_cases h0 : ∃ n t, μ {s | p n s = p n t} = 0
  · obtain ⟨n, t, h0⟩ := h0
    refine le_top.trans (top_le_iff.1 (le_trans ?_ (le_iSup_of_le t (le_tsum _ n)))).ge
    have h2 : ((r * α ^ n : ℝ≥0) : ℝ≥0∞) ≠ 0 := by positivity
    simp only [h0, ENNReal.inv_zero, ENNReal.sqrt_log_top, add_top, ENNReal.mul_top h2, le_refl]
  push Not at h0
  have : IsFiniteMeasure μ := ⟨hμ.trans_lt ENNReal.one_lt_top⟩
  have hex (n : ℕ) : ∃ ℓ : range (p n) → ℕ, Function.Injective ℓ ∧
      ∀ k, ((ℓ k + 1 : ℕ) : ℝ) * μ.real (p n ⁻¹' {(k : κ n)}) ≤ 1 := by
    have hm' (k : range (p n)) : MeasurableSet (p n ⁻¹' {(k : κ n)}) := by
      obtain ⟨-, t, rfl⟩ := k
      exact hm n t
    refine exists_injective_add_one_mul_le_one (fun k => ?_) fun s => ?_
    · obtain ⟨-, t, rfl⟩ := k
      exact ENNReal.toReal_pos (h0 n t) (measure_ne_top _ _)
    · rw [← measureReal_biUnion_finset (fun k _ l _ hkl => Disjoint.preimage _
        (disjoint_singleton.2 (Subtype.coe_injective.ne hkl))) fun k _ => hm' k]
      exact (measureReal_mono (subset_univ _)).trans
        (ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hμ))
  choose ℓ hℓ hle using hex
  refine chainingFunctional_le_iSup_tsum (ℓ := fun n t => ℓ n ⟨p n t, mem_range_self t⟩) hT
    (fun n s t h => hp n s t (congrArg Subtype.val (hℓ n h))) fun n t =>
      ENNReal.monotone_sqrt_log ?_
  have h2 := hle n ⟨p n t, mem_range_self t⟩
  have h3 : 0 < μ.real {s | p n s = p n t} := ENNReal.toReal_pos (h0 n t) (measure_ne_top _ _)
  rw [← ofReal_measureReal, ← ENNReal.ofReal_inv_of_pos h3, ← ENNReal.ofReal_natCast]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [← one_div, le_div_iff₀ h3]
  exact h2

omit [PseudoMetricSpace T] in
/-- If the set `N i` has at most `2 ^ (i + 1)` elements, then the pairs `(i, x)` with `x ∈ N i` can
be numbered such that the pair `(i, x)` has a number less than `2 ^ (i + 2)`. -/
private lemma exists_injective_sigma_add_one_le {N : ℕ → Set T}
    (hcard : ∀ (i : ℕ) (s : Finset T), (s : Set T) ⊆ N i → s.card ≤ 2 ^ (i + 1)) :
    ∃ ℓ : (Σ i, N i) → ℕ, Function.Injective ℓ ∧ ∀ k, ℓ k + 1 ≤ 2 ^ (k.1 + 2) := by
  obtain ⟨ℓ, hℓ, hle⟩ := exists_injective_forall_le_of_card_le
    (κ := Σ i, N i) (c := fun k => 2 ^ (k.1 + 2) - 1) fun m s hs => by
      rcases s.eq_empty_or_nonempty with rfl | hne
      · simp
      obtain ⟨k, hk, hmax⟩ := s.exists_max_image Sigma.fst hne
      let P (i : ℕ) : Finset (N i) := s.preimage (fun x : N i => (⟨i, x⟩ : Σ i, N i))
        fun _ _ _ _ h => eq_of_heq (Sigma.mk.inj h).2
      have h2 : s ⊆ (Finset.range (k.1 + 1)).sigma P := fun x hx =>
        Finset.mem_sigma.2 ⟨Finset.mem_range.2 (Nat.lt_succ_of_le (hmax x hx)),
          Finset.mem_preimage.2 hx⟩
      have h3 (i : ℕ) : (P i).card ≤ 2 ^ (i + 1) := by
        rw [← Finset.card_map (Function.Embedding.subtype _)]
        exact hcard i _ fun x hx => by
          obtain ⟨y, -, rfl⟩ := Finset.mem_map.1 (Finset.mem_coe.1 hx)
          exact y.property
      have h4 : ∑ i ∈ Finset.range (k.1 + 1), 2 ^ (i + 1) ≤ 2 ^ (k.1 + 2) := by
        simp only [pow_succ _ (_ : ℕ), ← Finset.sum_mul]
        have := Nat.geomSum_lt (m := 2) (s := Finset.range (k.1 + 1)) (n := k.1 + 1) le_rfl
          fun i hi => Finset.mem_range.1 hi
        rw [pow_succ] at this
        omega
      have h5 := hs k hk
      calc s.card ≤ _ := Finset.card_le_card h2
        _ ≤ 2 ^ (k.1 + 2) := by
            rw [Finset.card_sigma]
            exact (Finset.sum_le_sum fun i _ => h3 i).trans h4
        _ ≤ m + 1 := by omega
  refine ⟨ℓ, hℓ, fun k => ?_⟩
  have h2 := hle k
  have h3 : 1 ≤ 2 ^ (k.1 + 2) := Nat.one_le_two_pow
  omega

/-- **Numbered pieces of a given size from a measure.** If `μ` has mass at most `1` and all balls of
radius `ε` have positive mass, then `T` is divided into numbered pieces of diameter at most `4 ε`
such that the piece of `t` has a number less than `4 / μ (B(t, ε))`. The points are grouped by the
size of `μ (B(t, ε))` up to a factor `2`, and a maximal set of points with disjoint balls is chosen
in each group. -/
theorem exists_label_add_one_le_mul_inv_measure_closedBall [MeasurableSpace T]
    [OpensMeasurableSpace T] {μ : Measure T} (hμ : μ univ ≤ 1) {ε : ℝ≥0}
    (h0 : ∀ t, μ (closedBall t ε) ≠ 0) :
    ∃ ℓ : T → ℕ, (∀ s t, ℓ s = ℓ t → nnDist s t ≤ 4 * ε) ∧
      ∀ t, ((ℓ t + 1 : ℕ) : ℝ≥0∞) ≤ 4 * (μ (closedBall t ε))⁻¹ := by
  have : IsFiniteMeasure μ := ⟨hμ.trans_lt ENNReal.one_lt_top⟩
  have hμ1 (A : Set T) : μ.real A ≤ 1 := (measureReal_mono (subset_univ _)).trans
    (ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hμ))
  have hpos (t : T) : 0 < μ.real (closedBall t ε) := ENNReal.toReal_pos (h0 t) (measure_ne_top _ _)
  choose j hj hj' using fun t => exists_nat_pow_near_of_lt_one (hpos t) (hμ1 _)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  choose N hNj hsep hcov using fun i =>
    TauCeti.Metric.exists_isSeparated_isCover (2 * ε) {t | j t = i}
  choose q hqN hq using fun t => hcov (j t) (show t ∈ {s | j s = j t} from rfl)
  -- At most `2 ^ (i + 1)` points were chosen in the group `i`.
  have hcard (i : ℕ) (s : Finset T) (hs : (s : Set T) ⊆ N i) : s.card ≤ 2 ^ (i + 1) := by
    have hdisj : (s : Set T).PairwiseDisjoint fun t => closedBall t (ε : ℝ) :=
      fun x hx y hy hxy => closedBall_disjoint_closedBall (by
        have h2 : ((2 * ε : ℝ≥0) : ℝ≥0∞) < edist x y := hsep i (hs hx) (hs hy) hxy
        rw [eDist_nnDist, ENNReal.coe_lt_coe, ← NNReal.coe_lt_coe] at h2
        push_cast at h2
        linarith)
    have h2 : s.card * (1 / 2 : ℝ) ^ (i + 1) ≤ 1 := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      refine (Finset.sum_le_sum fun t ht => ?_).trans ((measureReal_biUnion_finset hdisj
        fun t _ => measurableSet_closedBall).symm.trans_le (hμ1 _))
      have h3 : j t = i := hNj i (hs ht)
      exact h3 ▸ (hj t).le
    rw [one_div, inv_pow, ← div_eq_mul_inv, div_le_one (by positivity)] at h2
    exact_mod_cast h2
  obtain ⟨ℓ, hℓ, hle⟩ := exists_injective_sigma_add_one_le hcard
  refine ⟨fun t => ℓ ⟨j t, q t, hqN t⟩, fun s t h => ?_, fun t => ?_⟩
  · have h2 := hℓ h
    have h3 : q s = q t := congrArg (fun k : Σ i, N i => (k.2 : T)) h2
    have h4 (t : T) : nnDist t (q t) ≤ 2 * ε := by
      have : edist t (q t) ≤ ((2 * ε : ℝ≥0) : ℝ≥0∞) := hq t
      rwa [eDist_nnDist, ENNReal.coe_le_coe] at this
    calc nnDist s t ≤ nnDist s (q s) + nnDist (q s) t := nnDist_triangle _ _ _
      _ ≤ 2 * ε + 2 * ε := add_le_add (h4 s) (by rw [h3, nnDist_comm]; exact h4 t)
      _ = 4 * ε := by ring
  · have h4 : ((ℓ ⟨j t, q t, hqN t⟩ + 1 : ℕ) : ℝ) ≤ 4 * (μ.real (closedBall t ε))⁻¹ := by
      calc _ ≤ ((2 ^ (j t + 2) : ℕ) : ℝ) := Nat.cast_le.2 (hle ⟨j t, q t, hqN t⟩)
        _ = 4 * ((1 / 2 : ℝ) ^ j t)⁻¹ := by
            push_cast
            rw [one_div, inv_pow, inv_inv]
            ring
        _ ≤ _ := by
            gcongr
            · exact hpos t
            · exact hj' t
    rw [← ofReal_measureReal, ← ENNReal.ofReal_inv_of_pos (hpos t), ← ENNReal.ofReal_natCast]
    rw [← ENNReal.ofReal_ofNat 4, ← ENNReal.ofReal_mul (by norm_num)]
    exact ENNReal.ofReal_le_ofReal h4

private lemma antitone_sqrtLog_inv_closedBall [MeasurableSpace T] (μ : Measure T) (t : T) :
    Antitone fun ε : ℝ => sqrtLog((μ (closedBall t ε))⁻¹) := fun _ _ h =>
  ENNReal.monotone_sqrt_log (ENNReal.inv_le_inv.2 (measure_mono (closedBall_subset_closedBall h)))

/-- The diameter is at most a multiple of the integrals: two disjoint balls cannot both have mass
more than `1 / 2`. -/
private lemma edist_le_mul_iSup_lintegral [MeasurableSpace T] [OpensMeasurableSpace T]
    {μ : Measure T} (hμ : μ univ ≤ 1) (s t : T) :
    edist s t ≤ 5 * ⨆ t, ∫⁻ ε in Ioi (0 : ℝ), sqrtLog((μ (closedBall t ε))⁻¹) := by
  set I := ⨆ t, ∫⁻ ε in Ioi (0 : ℝ), sqrtLog((μ (closedBall t ε))⁻¹)
  have h45 : ENNReal.ofReal (4 / 5) ≤ sqrtLog((2 : ℝ≥0∞)) := by
    have h := ENNReal.sqrt_log_natCast (n := 2) two_pos
    rw [Nat.cast_ofNat] at h
    rw [h]
    refine ENNReal.ofReal_le_ofReal (Real.le_sqrt_of_sq_le ?_)
    push_cast
    linarith [Real.log_two_gt_d9]
  have hpt : ∀ ε ∈ Ioo (0 : ℝ) (dist s t / 2), ENNReal.ofReal (4 / 5) ≤
      sqrtLog((μ (closedBall s ε))⁻¹) + sqrtLog((μ (closedBall t ε))⁻¹) := fun ε hε => by
    have hdisj : Disjoint (closedBall s ε) (closedBall t ε) :=
      closedBall_disjoint_closedBall (by linarith [hε.2])
    have h1 : μ (closedBall s ε) + μ (closedBall t ε) ≤ 1 := by
      rw [← measure_union hdisj measurableSet_closedBall]
      exact (measure_mono (subset_univ _)).trans hμ
    have h2 : μ (closedBall s ε) ≤ 2⁻¹ ∨ μ (closedBall t ε) ≤ 2⁻¹ := by
      by_contra! h
      exact (ENNReal.add_lt_add h.1 h.2).not_ge (by rwa [ENNReal.inv_two_add_inv_two])
    rcases h2 with h2 | h2
    · exact (h45.trans (ENNReal.monotone_sqrt_log (ENNReal.le_inv_iff_le_inv.2 h2))).trans
        le_self_add
    · exact (h45.trans (ENNReal.monotone_sqrt_log (ENNReal.le_inv_iff_le_inv.2 h2))).trans
        le_add_self
  have h1 : ENNReal.ofReal (4 / 5) * ENNReal.ofReal (dist s t / 2) ≤ 2 * I := by
    calc _ = ∫⁻ _ in Ioo (0 : ℝ) (dist s t / 2), ENNReal.ofReal (4 / 5) := by
          rw [setLIntegral_const, Real.volume_Ioo, sub_zero]
      _ ≤ _ := setLIntegral_mono' measurableSet_Ioo hpt
      _ ≤ _ := lintegral_mono_set Ioo_subset_Ioi_self
      _ = _ := lintegral_add_left (antitone_sqrtLog_inv_closedBall μ s).measurable _
      _ ≤ I + I := add_le_add (le_iSup_of_le s le_rfl) (le_iSup_of_le t le_rfl)
      _ = 2 * I := (two_mul I).symm
  calc edist s t = ENNReal.ofReal (5 / 2) *
        (ENNReal.ofReal (4 / 5) * ENNReal.ofReal (dist s t / 2)) := by
        rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num), edist_dist]
        congr 1
        ring
    _ ≤ ENNReal.ofReal (5 / 2) * (ENNReal.ofReal 2 * I) := by
        rw [ENNReal.ofReal_ofNat]
        gcongr
    _ = 5 * I := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_ofNat 5]
        norm_num

/-- The sum over the scales in the proof of the bound by the integral. -/
private lemma tsum_scales_le (hα : 0 < α) (hα1 : α < 1) {I : ℝ≥0} {g : ℝ → ℝ≥0∞}
    (hg : Antitone g) (hI : ∫⁻ ε in Ioi (0 : ℝ), g ε ≤ I) :
    ∑' n : ℕ, ((5 / 2 * I * α ^ n : ℝ≥0) : ℝ≥0∞) *
      (1 + (ENNReal.ofReal (6 / 5) + g (5 / 2 * I * α ^ (n + 1) / 2 : ℝ≥0))) ≤
        ENNReal.ofReal ((11 / 2 + 2 / α) / (1 - α)) * I := by
  have hα0 : (α : ℝ≥0∞) ≠ 0 := by simpa using hα.ne'
  have h1α : (0 : ℝ) < 1 - α := sub_pos.2 (by exact_mod_cast hα1)
  have hK : (1 - α : ℝ≥0∞) = ENNReal.ofReal (1 - α) := by
    rw [ENNReal.ofReal_sub _ α.coe_nonneg, ENNReal.ofReal_one, ENNReal.ofReal_coe_nnreal]
  have hK0 : (1 - α : ℝ≥0∞) ≠ 0 := by rw [hK]; exact (ENNReal.ofReal_pos.2 h1α).ne'
  have hKt : (1 - α : ℝ≥0∞) ≠ ∞ := by rw [hK]; exact ENNReal.ofReal_ne_top
  set ρ : ℝ≥0 := 5 / 2 * I * α / 2 with hρ
  have h1 : ∑' n : ℕ, ((ρ * α ^ n : ℝ≥0) : ℝ≥0∞) * g (ρ * α ^ n : ℝ≥0) ≤
      (1 - α : ℝ≥0∞)⁻¹ * I :=
    (ENNReal.mul_le_iff_le_inv hK0 hKt).1
      ((mul_tsum_geometric_mul_le_setLIntegral_Ioc (hg.antitoneOn _) hα1.le ρ).trans
        ((lintegral_mono_set Ioc_subset_Ioi_self).trans hI))
  have hterm (n : ℕ) : ((5 / 2 * I * α ^ n : ℝ≥0) : ℝ≥0∞) *
      (1 + (ENNReal.ofReal (6 / 5) + g (5 / 2 * I * α ^ (n + 1) / 2 : ℝ≥0))) =
        ENNReal.ofReal (11 / 5) * (5 / 2 * I : ℝ≥0) * (α : ℝ≥0∞) ^ n +
          (2 / α : ℝ≥0) * (((ρ * α ^ n : ℝ≥0) : ℝ≥0∞) * g (ρ * α ^ n : ℝ≥0)) := by
    have h2 : 5 / 2 * I * α ^ (n + 1) / 2 = ρ * α ^ n := by rw [hρ]; ring
    have h3 : 5 / 2 * I * α ^ n = 2 / α * (ρ * α ^ n) := by
      rw [hρ]
      field_simp
    have h4 : 1 + ENNReal.ofReal (6 / 5) = ENNReal.ofReal (11 / 5) := by
      rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (by norm_num)]
      norm_num
    rw [h2, ← add_assoc, h4, mul_add]
    rw [← mul_assoc, ← ENNReal.coe_mul (2 / α), ← h3]
    push_cast
    ring
  simp only [hterm]
  rw [tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
  refine (add_le_add_right (mul_le_mul_right h1 _) _).trans_eq ?_
  rw [hK, ← ENNReal.ofReal_inv_of_pos h1α]
  simp only [← ENNReal.ofReal_coe_nnreal]
  rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  push_cast
  field_simp

/-- **Majorizing measures bound the chaining functional, integral form** (van Handel, Problem
6.10(h), (i)): if `μ` has mass at most `1`, then
`γ_α(T) ≤ C sup_t ∫₀^∞ √(log (1 / μ (B(t, ε)))) dε` with `C = (11 / 2 + 2 / α) / (1 - α)`. -/
theorem chainingFunctional_le_iSup_lintegral_sqrt_log_measure [MeasurableSpace T]
    [OpensMeasurableSpace T] {μ : Measure T} (hμ : μ univ ≤ 1) (hα : 0 < α) (hα1 : α < 1) :
    chainingFunctional α T ≤ ENNReal.ofReal ((11 / 2 + 2 / α) / (1 - α)) *
      ⨆ t, ∫⁻ ε in Ioi (0 : ℝ), sqrtLog((μ (closedBall t ε))⁻¹) := by
  have h1α : (0 : ℝ) < 1 - α := sub_pos.2 (by exact_mod_cast hα1)
  have hdist := edist_le_mul_iSup_lintegral (T := T) hμ
  have hle (t : T) := le_iSup (fun t => ∫⁻ ε in Ioi (0 : ℝ), sqrtLog((μ (closedBall t ε))⁻¹)) t
  generalize ⨆ t, ∫⁻ ε in Ioi (0 : ℝ), sqrtLog((μ (closedBall t ε))⁻¹) = I at hdist hle ⊢
  rcases eq_or_ne I ∞ with htop | htop
  · rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.2 (by positivity)).ne']
    exact le_top
  lift I to ℝ≥0 using htop
  have hdist' (s t : T) : nnDist s t ≤ 2 * (5 / 2 * I) := by
    have h := hdist s t
    rw [eDist_nnDist] at h
    have h2 : nnDist s t ≤ 5 * I := by exact_mod_cast h
    exact h2.trans_eq (by ring)
  rcases eq_zero_or_pos I with h0 | h0
  · refine (chainingFunctional_le_iSup_tsum (r := 0) (ℓ := fun _ _ => 0) (f := fun _ _ => 0)
      (fun s t => by simpa [h0] using hdist' s t) (fun n s t _ => by simpa [h0] using hdist' s t)
      (by simp)).trans (by simp)
  have hpos {ε : ℝ≥0} (hε : 0 < ε) (t : T) : μ (closedBall t ε) ≠ 0 := fun h => by
    refine ENNReal.coe_ne_top (top_le_iff.1 (le_trans ?_ (hle t)))
    have h2 : ∀ x ∈ Ioc (0 : ℝ) ε, ∞ ≤ sqrtLog((μ (closedBall t x))⁻¹) := fun x hx => by
      rw [measure_mono_null (closedBall_subset_closedBall hx.2) h, ENNReal.inv_zero,
        ENNReal.sqrt_log_top]
    refine le_trans ?_ ((setLIntegral_mono' measurableSet_Ioc h2).trans
      (lintegral_mono_set Ioc_subset_Ioi_self))
    rw [setLIntegral_const, Real.volume_Ioc, sub_zero, ENNReal.top_mul]
    simpa using hε.ne'
  choose ℓ hℓ hℓμ using fun n : ℕ => exists_label_add_one_le_mul_inv_measure_closedBall hμ
    (hpos (by positivity : 0 < 5 / 2 * I * α ^ (n + 1) / 2))
  have h4 : sqrtLog((4 : ℝ≥0∞)) ≤ ENNReal.ofReal (6 / 5) := by
    have h := ENNReal.sqrt_log_natCast (n := 4) four_pos
    rw [Nat.cast_ofNat] at h
    rw [h]
    refine ENNReal.ofReal_le_ofReal (Real.sqrt_le_iff.2 ⟨by norm_num, ?_⟩)
    rw [show ((4 : ℕ) : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    push_cast
    linarith [Real.log_two_lt_d9]
  refine (chainingFunctional_le_iSup_tsum hdist' (fun n s t h => (hℓ n s t h).trans_eq (by ring))
    fun n t => (ENNReal.monotone_sqrt_log (hℓμ n t)).trans ((ENNReal.sqrt_log_mul_le _ _).trans
      (add_le_add_left h4 _))).trans (iSup_le fun t => ?_)
  exact tsum_scales_le hα hα1 (antitone_sqrtLog_inv_closedBall μ t) (hle t)

/-- The products of the numbers `1 / (4 (k + 1) ^ 2)` over all finite nonempty sequences have sum at
most `1`. -/
private lemma tsum_ofReal_prod_inv_sq_le_one : ∑' x : Σ n : ℕ, Fin (n + 1) → ℕ,
    ENNReal.ofReal (∏ m, 4⁻¹ * (((x.2 m : ℝ) + 1) ^ 2)⁻¹) ≤ 1 := by
  obtain ⟨hs, hs2⟩ := summable_and_tsum_inv_add_one_sq_le_two
  have h : ∑' k : ℕ, ENNReal.ofReal (4⁻¹ * (((k : ℝ) + 1) ^ 2)⁻¹) ≤ 2⁻¹ := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) (hs.mul_left _), tsum_mul_left,
      ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_inv_of_pos two_pos]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have hw (x : Σ n : ℕ, Fin (n + 1) → ℕ) :
      ENNReal.ofReal (∏ m, 4⁻¹ * (((x.2 m : ℝ) + 1) ^ 2)⁻¹) =
        ∏ m, ENNReal.ofReal (4⁻¹ * (((x.2 m : ℝ) + 1) ^ 2)⁻¹) :=
    ENNReal.ofReal_prod_of_nonneg fun m _ => by positivity
  simp only [hw]
  rw [ENNReal.tsum_sigma_prod_fin_succ fun k : ℕ => ENNReal.ofReal (4⁻¹ * (((k : ℝ) + 1) ^ 2)⁻¹)]
  calc _ ≤ 2⁻¹ * (1 - 2⁻¹ : ℝ≥0∞)⁻¹ := by gcongr
    _ = 1 := by
      rw [ENNReal.one_sub_inv_two, inv_inv, ENNReal.inv_mul_cancel two_ne_zero
        ENNReal.ofNat_ne_top]

private lemma inv_prod_inv_sq_le_exp {n : ℕ} (q : Fin n → ℕ) :
    (∏ m, 4⁻¹ * (((q m : ℝ) + 1) ^ 2)⁻¹)⁻¹ ≤
      Real.exp ((3 / 2 * ∑ m, (1 + √(Real.log ((q m + 1 : ℕ) : ℝ)))) ^ 2) := by
  have h (m : Fin n) : 4 * ((q m : ℝ) + 1) ^ 2 ≤
      Real.exp (9 / 4 * (1 + √(Real.log ((q m + 1 : ℕ) : ℝ))) ^ 2) := by
    have h4 : 0 ≤ Real.log ((q m + 1 : ℕ) : ℝ) := Real.log_natCast_nonneg _
    have h5 : (0 : ℝ) < (q m : ℝ) + 1 := by positivity
    rw [← Real.log_le_iff_le_exp (by positivity), Real.log_mul (by norm_num) (by positivity),
      Real.log_pow]
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    push_cast at h4 ⊢
    nlinarith [Real.log_two_lt_d9, Real.sq_sqrt h4, Real.sqrt_nonneg (Real.log ((q m : ℝ) + 1))]
  calc _ = ∏ m, 4 * ((q m : ℝ) + 1) ^ 2 := by
        rw [← Finset.prod_inv_distrib]
        exact Finset.prod_congr rfl fun m _ => by rw [mul_inv, inv_inv, inv_inv]
    _ ≤ ∏ m, Real.exp (9 / 4 * (1 + √(Real.log ((q m + 1 : ℕ) : ℝ))) ^ 2) :=
        Finset.prod_le_prod₀ (fun m _ => by positivity) fun m _ => h m
    _ = Real.exp (9 / 4 * ∑ m, (1 + √(Real.log ((q m + 1 : ℕ) : ℝ))) ^ 2) := by
        rw [← Real.exp_sum, Finset.mul_sum]
    _ ≤ _ := by
        refine Real.exp_le_exp.2 ?_
        rw [mul_pow]
        norm_num
        exact Finset.sum_sq_le_sq_sum_of_nonneg fun m _ => by positivity

/-- **A measure from numbered partitions** (van Handel, Problem 6.10(d), (e)): for all functions
`ℓ n : T → ℕ` there is a probability measure `μ` on `T` such that
`√(log (1 / μ (A n t))) ≤ 3 / 2 * ∑ m < n, (1 + √(log (ℓ m t + 1)))`, where `A n t` is the set of
points `s` with `ℓ m s = ℓ m t` for all `m < n`. The measure is a sum of point masses, so this holds
for every σ-algebra on `T`. -/
theorem exists_isProbabilityMeasure_sqrt_log_inv_measure_le {T : Type*} [MeasurableSpace T]
    [Nonempty T] (ℓ : ℕ → T → ℕ) : ∃ μ : Measure T, IsProbabilityMeasure μ ∧
      ∀ n t, sqrtLog((μ {s | ∀ m < n, ℓ m s = ℓ m t})⁻¹) ≤ ENNReal.ofReal (3 / 2) *
        ∑ m ∈ Finset.range n, ENNReal.ofReal (1 + √(Real.log ((ℓ m t + 1 : ℕ) : ℝ))) := by
  obtain ⟨t₀⟩ := ‹Nonempty T›
  have hτ (x : Σ n : ℕ, Fin (n + 1) → ℕ) :
      ∃ s : T, (∃ t, ∀ i : Fin (x.1 + 1), ℓ i t = x.2 i) → ∀ i : Fin (x.1 + 1), ℓ i s = x.2 i := by
    by_cases h : ∃ t, ∀ i : Fin (x.1 + 1), ℓ i t = x.2 i
    · exact ⟨h.choose, fun _ => h.choose_spec⟩
    · exact ⟨t₀, fun h' => absurd h' h⟩
  choose τ hτ using hτ
  let w (x : Σ n : ℕ, Fin (n + 1) → ℕ) : ℝ := ∏ m, 4⁻¹ * (((x.2 m : ℝ) + 1) ^ 2)⁻¹
  have hw0 (x) : 0 < w x := Finset.prod_pos fun m _ => by positivity
  set ν : Measure T := Measure.sum fun x => ENNReal.ofReal (w x) • Measure.dirac (τ x) with hν
  have hν1 : ν univ ≤ 1 := by
    simp only [hν, Measure.sum_apply _ MeasurableSet.univ, smul_apply, measure_univ, smul_eq_mul,
      mul_one]
    exact tsum_ofReal_prod_inv_sq_le_one
  refine ⟨ν + (1 - ν univ) • Measure.dirac t₀, ⟨by simp [add_tsub_cancel_of_le hν1]⟩,
    fun n t => ?_⟩
  rcases n with - | n
  · simp [add_tsub_cancel_of_le hν1]
  set x : Σ n : ℕ, Fin (n + 1) → ℕ := ⟨n, fun i => ℓ i t⟩ with hx
  set A : Set T := {s | ∀ m < n + 1, ℓ m s = ℓ m t} with hA
  have hmem : τ x ∈ A := fun m hm => hτ x ⟨t, fun _ => rfl⟩ ⟨m, hm⟩
  have h1 : ENNReal.ofReal (w x) ≤ (ν + (1 - ν univ) • Measure.dirac t₀) A := by
    refine le_trans ?_ ((Measure.le_sum_apply _ A).trans (by
      rw [add_apply]
      exact le_self_add))
    refine le_trans ?_ (le_tsum _ x)
    rw [smul_apply, smul_eq_mul]
    refine le_mul_of_one_le_right' (le_trans ?_ (Measure.le_dirac_apply (s := A)))
    rw [indicator_of_mem hmem, Pi.one_apply]
  set a : ℕ → ℝ := fun m => 1 + √(Real.log ((ℓ m t + 1 : ℕ) : ℝ)) with ha
  have h2 : (w x)⁻¹ ≤ Real.exp ((3 / 2 * ∑ m ∈ Finset.range (n + 1), a m) ^ 2) := by
    rw [← Fin.sum_univ_eq_sum_range]
    exact inv_prod_inv_sq_le_exp fun i : Fin (n + 1) => ℓ i t
  have hS : 0 ≤ 3 / 2 * ∑ m ∈ Finset.range (n + 1), a m :=
    mul_nonneg (by norm_num) (Finset.sum_nonneg fun m _ => by positivity)
  have h3 : ((ν + (1 - ν univ) • Measure.dirac t₀) A)⁻¹ ≤
      ENNReal.ofReal (Real.exp ((3 / 2 * ∑ m ∈ Finset.range (n + 1), a m) ^ 2)) := by
    refine (ENNReal.inv_le_inv.2 h1).trans ?_
    rw [← ENNReal.ofReal_inv_of_pos (hw0 x)]
    exact ENNReal.ofReal_le_ofReal h2
  refine (ENNReal.monotone_sqrt_log h3).trans_eq ?_
  beta_reduce
  rw [ENNReal.sqrt_log_ofReal (Real.one_le_exp (sq_nonneg _)), Real.log_exp, Real.sqrt_sq hS]
  rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_sum_of_nonneg fun m _ => by positivity]

/-- **Summation by parts for a geometric series** (van Handel, Problem 6.10(b)):
`∑ n, α ^ n ∑ m ≤ n, b m = (1 - α)⁻¹ ∑ n, α ^ n b n` in `[0, ∞]`. -/
theorem _root_.ENNReal.tsum_pow_mul_sum_range_succ (α : ℝ≥0∞) (b : ℕ → ℝ≥0∞) :
    ∑' n, α ^ n * ∑ m ∈ Finset.range (n + 1), b m = (1 - α)⁻¹ * ∑' n, α ^ n * b n := by
  have h1 (n : ℕ) : α ^ n * ∑ m ∈ Finset.range (n + 1), b m =
      ∑' m, if m ≤ n then α ^ n * b m else 0 := by
    rw [tsum_eq_sum (s := Finset.range (n + 1)) fun m hm => ite_eq_right (by simpa using hm),
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun m hm => (ite_eq_left (by simpa [Nat.lt_succ_iff] using hm)).symm
  simp only [h1]
  rw [tsum_comm, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun m => ?_
  rw [← (add_left_injective m).tsum_eq fun n hn => ?_]
  · simp only [le_add_iff_nonneg_left, zero_le, ite_true, pow_add, mul_assoc]
    rw [ENNReal.tsum_mul_right, ENNReal.tsum_geometric]
  · have h2 : m ≤ n := by
      by_contra h
      simp [h] at hn
    exact ⟨n - m, Nat.sub_add_cancel h2⟩

/-- **The integral form is at most the discrete form** (van Handel, Problem 6.10(g)): for numbered
partitions whose pieces have diameter at most `2 r α ^ n` there is a probability measure `μ` with
`∫₀^∞ √(log (1 / μ (B(t, ε)))) dε ≤ 3 ∑ n, r α ^ n (1 + √(log (ℓ n t + 1)))` for every `t`. -/
theorem exists_isProbabilityMeasure_lintegral_sqrt_log_le [MeasurableSpace T] [Nonempty T]
    (hα : 0 < α) (hα1 : α < 1) {ℓ : ℕ → T → ℕ}
    (hℓ : ∀ n s t, (∀ m < n, ℓ m s = ℓ m t) → nnDist s t ≤ 2 * (r * α ^ n)) :
    ∃ μ : Measure T, IsProbabilityMeasure μ ∧
      ∀ t, ∫⁻ ε in Ioi (0 : ℝ), sqrtLog((μ (closedBall t ε))⁻¹) ≤
        3 * ∑' n, ((r * α ^ n : ℝ≥0) : ℝ≥0∞) *
          ENNReal.ofReal (1 + √(Real.log ((ℓ n t + 1 : ℕ) : ℝ))) := by
  obtain ⟨μ, hμ, hle⟩ := exists_isProbabilityMeasure_sqrt_log_inv_measure_le ℓ
  refine ⟨μ, hμ, fun t => ?_⟩
  set b : ℕ → ℝ≥0∞ := fun n => ENNReal.ofReal (1 + √(Real.log ((ℓ n t + 1 : ℕ) : ℝ)))
  have hanti := antitone_sqrtLog_inv_closedBall μ t
  have hball (n : ℕ) : {s | ∀ m < n, ℓ m s = ℓ m t} ⊆
      closedBall t ((2 * r * α ^ n : ℝ≥0) : ℝ) := fun s hs => by
    rw [mem_closedBall, ← coe_nnDist, NNReal.coe_le_coe, mul_assoc]
    exact hℓ n s t hs
  have hzero : ∫⁻ ε in Ioi ((2 * r : ℝ≥0) : ℝ), sqrtLog((μ (closedBall t ε))⁻¹) = 0 := by
    refine (setLIntegral_congr_fun measurableSet_Ioi fun ε hε => ?_).trans lintegral_zero
    have h : closedBall t ε = univ := univ_subset_iff.1 fun s _ => closedBall_subset_closedBall
      (le_of_lt hε) (by simpa using hball 0 (fun m hm => absurd hm m.not_lt_zero : s ∈ _))
    simp [h]
  have hK0 : (1 - α : ℝ≥0∞) ≠ 0 := (tsub_pos_of_lt (by exact_mod_cast hα1)).ne'
  have hKt : (1 - α : ℝ≥0∞) ≠ ∞ := ENNReal.sub_ne_top ENNReal.one_ne_top
  calc _ ≤ ∫⁻ ε in Ioc (0 : ℝ) (2 * r : ℝ≥0), sqrtLog((μ (closedBall t ε))⁻¹) := by
        rw [← Ioc_union_Ioi_eq_Ioi (NNReal.coe_nonneg (2 * r))]
        exact (lintegral_union_le _ _ _).trans_eq (by rw [hzero, add_zero])
    _ ≤ (1 - α : ℝ≥0∞) * ∑' n : ℕ, ((2 * r * α ^ n : ℝ≥0) : ℝ≥0∞) *
          (ENNReal.ofReal (3 / 2) * ∑ m ∈ Finset.range (n + 1), b m) := by
        refine (setLIntegral_Ioc_le_mul_tsum_geometric (hanti.antitoneOn _) hα hα1 _).trans ?_
        gcongr with n
        exact (ENNReal.monotone_sqrt_log (ENNReal.inv_le_inv.2 (measure_mono (hball _)))).trans
          (hle (n + 1) t)
    _ = (1 - α : ℝ≥0∞) * (3 * r * ((1 - α : ℝ≥0∞)⁻¹ * ∑' n, (α : ℝ≥0∞) ^ n * b n)) := by
        rw [← ENNReal.tsum_pow_mul_sum_range_succ, ← ENNReal.tsum_mul_left (a := 3 * (r : ℝ≥0∞))]
        congr 1
        refine tsum_congr fun n => ?_
        have h3 : (2 : ℝ≥0∞) * ENNReal.ofReal (3 / 2) = 3 := by
          rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num),
            ← ENNReal.ofReal_ofNat 3]
          norm_num
        rw [← h3]
        push_cast
        ring
    _ = _ := by
        rw [mul_left_comm, ← mul_assoc (1 - α : ℝ≥0∞), ENNReal.mul_inv_cancel hK0 hKt]
        rw [one_mul, mul_assoc, ← ENNReal.tsum_mul_left]
        refine congrArg (fun x : ℝ≥0∞ => 3 * x) (tsum_congr fun n => ?_)
        rw [ENNReal.coe_mul, ENNReal.coe_pow, mul_assoc]

/-- **The majorizing measure functional is at most the chaining functional** (van Handel, Problem
6.10(f), (g)): `inf_μ sup_t ∫₀^∞ √(log (1 / μ (B(t, ε)))) dε ≤ 3 γ_α(T)`, with the infimum over the
probability measures on `T`. The other inequality is
`Metric.chainingFunctional_le_iSup_lintegral_sqrt_log_measure`. -/
theorem iInf_iSup_lintegral_sqrt_log_measure_le_chainingFunctional [MeasurableSpace T] [Nonempty T]
    (hα : 0 < α) (hα1 : α < 1) :
    ⨅ (μ : Measure T) (_ : IsProbabilityMeasure μ), ⨆ t,
      ∫⁻ ε in Ioi (0 : ℝ), sqrtLog((μ (closedBall t ε))⁻¹) ≤ 3 * chainingFunctional α T := by
  rw [mul_comm, ← ENNReal.div_le_iff_le_mul (.inl three_ne_zero) (.inl ENNReal.ofNat_ne_top)]
  refine le_iInf₂ fun r ℓ => le_iInf fun hℓ => ?_
  rw [ENNReal.div_le_iff_le_mul (.inl three_ne_zero) (.inl ENNReal.ofNat_ne_top), mul_comm]
  obtain ⟨μ, hμ, hle⟩ := exists_isProbabilityMeasure_lintegral_sqrt_log_le hα hα1 hℓ
  exact iInf₂_le_of_le μ hμ (iSup_le fun t => (hle t).trans
    (mul_le_mul_right (le_iSup (fun t => ∑' n, ((r * α ^ n : ℝ≥0) : ℝ≥0∞) *
      ENNReal.ofReal (1 + √(Real.log ((ℓ n t + 1 : ℕ) : ℝ)))) t) _))

end Metric

end
