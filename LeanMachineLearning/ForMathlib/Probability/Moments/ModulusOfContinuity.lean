/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
public import Mathlib.Probability.Moments.SubGaussian
public import Mathlib.Topology.MetricSpace.CoveringNumbers
import LeanMachineLearning.ForMathlib.Probability.Moments.ChainingTail
import LeanMachineLearning.ForMathlib.Probability.Moments.GenericChaining
import LeanMachineLearning.ForMathlib.Topology.MetricSpace.EntropyNumbers
import TauCeti.MeasureTheory.Integral.Lebesgue.Encard

/-!
# The modulus of continuity of a sub-Gaussian process

Let `X t`, `t : T`, be indexed by a pseudometric space, with sub-Gaussian increments of variance
proxy `dist s t ^ 2`, let `s` be a countable set of points, and let
`ω δ = ∫₀^δ √(log N(ε)) dε`, where `N(ε)` is the external covering number of `s`. For `x ≥ 1`, with
probability at least `1 - exp (-x²)`,
`X t - X u ≤ 360 ω (dist t u) + 6 x dist t u` for all `t, u ∈ s` at the same time.

As `dist t u ≤ 10 ω (dist t u)`, the function `ω` is a modulus of continuity:
`X t - X u ≤ (360 + 60 x) ω (dist t u)`. The constants are universal, and nothing is assumed about
the covering numbers.

The proof is one union bound over all links between points of two consecutive nets of the levels
`n ≥ m`, where `2 ^ m` is of the order of `x²`: no link exceeds `4 √(2 ^ n)` times its length.
An increment `X t - X u` is a sum of such links from any level `K ≥ m` on, and `K` is chosen by the
distance `dist t u`.

## Main results

* `ProbabilityTheory.measure_exists_setLIntegral_coveringNumber_lt_sub_le`: the simultaneous bound.
* `ProbabilityTheory.measure_exists_nnDist_le_lt_sub_le`: the local chaining inequality, for the
  pairs at distance at most `δ`.
* `ProbabilityTheory.measure_exists_mul_setLIntegral_coveringNumber_lt_sub_le`: the modulus of
  continuity.
* `ProbabilityTheory.lintegral_iSup_ofReal_sub_div_setLIntegral_coveringNumber_le`: the modulus of
  continuity in expectation.
* `ProbabilityTheory.lintegral_iSup_ofReal_sub_le_setLIntegral_coveringNumber`: the expected
  supremum of the increments over the pairs at distance at most `δ`.

## References

* R. van Handel, *Probability in High Dimension*, version of December 2016, Theorem 5.32 (with a
  lower bound on the covering numbers), Remarks 5.33 and 5.34, and Proposition 5.35.
-/

public section

open Filter MeasureTheory Metric Set
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

variable {T ι Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {X : T → Ω → ℝ}

/-- The points of two consecutive nets have few pairs, so the links from the level `m` on have total
weight at most `exp (-2 ^ m)` at the levels `4 √(2 ^ n)`. -/
private theorem tsum_links_le {A : ℕ → Set T} (hfin : ∀ n, (A n).Finite)
    (hcard : ∀ n, (A n).ncard ≤ 2 * 2 ^ 2 ^ (n + 1)) (m : ℕ) :
    ∑' e : Σ n, A (m + n) × A (m + n),
      ENNReal.ofReal (Real.exp (-((4 * NNReal.sqrt (2 ^ (m + e.1)) : ℝ≥0) : ℝ) ^ 2 / 2)) ≤
        ENNReal.ofReal (Real.exp (-2 ^ m)) := by
  have hc (n : ℕ) [Fintype (A n)] : (Fintype.card (A n × A n) : ℝ) ≤ 64 ^ 2 ^ n := by
    have h1 : Fintype.card (A n) ≤ 2 * 2 ^ 2 ^ (n + 1) := by
      rw [← Nat.card_eq_fintype_card]
      exact hcard n
    have h2 : 2 * 2 ^ 2 ^ (n + 1) ≤ 8 ^ 2 ^ n := by
      rw [pow_succ, pow_mul', show (8 : ℕ) = 2 * 2 ^ 2 by norm_num, mul_pow]
      exact Nat.mul_le_mul_right _ (Nat.le_self_pow (by positivity) 2)
    rw [Fintype.card_prod, show (64 : ℝ) = 8 * 8 by norm_num, mul_pow]
    exact_mod_cast Nat.mul_le_mul (h1.trans h2) (h1.trans h2)
  have h8 : 64 * Real.exp (-8) ≤ Real.exp (-1) * (1 / 2) := by
    have h1 : (2 : ℝ) ^ 7 ≤ Real.exp 7 := by
      rw [show (7 : ℝ) = (7 : ℕ) * 1 by norm_num, Real.exp_natCast_mul]
      exact pow_le_pow_left₀ two_pos.le (by linarith only [Real.add_one_le_exp (1 : ℝ)]) 7
    have h2 : Real.exp (-1) = Real.exp 7 * Real.exp (-8) := by
      rw [← Real.exp_add]
      norm_num
    rw [h2, mul_right_comm]
    exact mul_le_mul_of_nonneg_right (by linarith only [h1]) (Real.exp_pos _).le
  have hterm (n : ℕ) : ∑' e : A (m + n) × A (m + n),
      ENNReal.ofReal (Real.exp (-((4 * NNReal.sqrt (2 ^ (m + n)) : ℝ≥0) : ℝ) ^ 2 / 2)) ≤
        ENNReal.ofReal (Real.exp (-2 ^ m) * (1 / 2) ^ (n + 1)) := by
    have := (hfin (m + n)).fintype
    have ha : -((4 * NNReal.sqrt (2 ^ (m + n)) : ℝ≥0) : ℝ) ^ 2 / 2 = (2 ^ (m + n) : ℕ) * (-8) := by
      have h2 : √((2 : ℝ) ^ (m + n)) ^ 2 = 2 ^ (m + n) := Real.sq_sqrt (by positivity)
      push_cast
      linear_combination (-8 : ℝ) * h2
    rw [tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [ha, Real.exp_natCast_mul, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    refine ENNReal.ofReal_le_ofReal
      ((mul_le_mul_of_nonneg_right (hc (m + n)) (by positivity)).trans ?_)
    rw [← mul_pow]
    refine (pow_le_pow_left₀ (by positivity) h8 _).trans ?_
    rw [mul_pow, ← Real.exp_natCast_mul]
    refine mul_le_mul (Real.exp_le_exp.2 ?_) (pow_le_pow_of_le_one (by norm_num) (by norm_num) ?_)
      (by positivity) (Real.exp_pos _).le
    · push_cast
      rw [mul_neg_one]
      exact neg_le_neg (pow_le_pow_right₀ one_le_two (Nat.le_add_right m n))
    · exact (Nat.succ_le_of_lt Nat.lt_two_pow_self).trans
        (Nat.pow_le_pow_right two_pos (Nat.le_add_left n m))
  have hgeo : HasSum (fun n : ℕ ↦ Real.exp (-2 ^ m) * (1 / 2 : ℝ) ^ (n + 1))
      (Real.exp (-2 ^ m)) := by
    simpa [pow_succ, mul_assoc] using (hasSum_geometric_two.mul_right (1 / 2 : ℝ)).mul_left
      (Real.exp (-2 ^ m))
  rw [tsum_sigma', ← hgeo.tsum_eq,
    ENNReal.ofReal_tsum_of_nonneg (fun n ↦ by positivity) hgeo.summable]
  exact tsum_le_tsum hterm

/-- The positive part of an increment is at most the sum of the positive parts of its steps. -/
private theorem ofReal_sub_le_sum_Ico (g : ℕ → ℝ) {J N : ℕ} (h : J ≤ N) :
    ENNReal.ofReal (g N - g J) ≤ ∑ n ∈ Finset.Ico J N, ENNReal.ofReal (g (n + 1) - g n) := by
  induction N, h using Nat.le_induction with
  | base => simp
  | succ N h ih =>
    rw [Finset.sum_Ico_succ_top h, ← sub_add_sub_cancel (g (N + 1)) (g N) (g J), add_comm]
    exact ENNReal.ofReal_add_le.trans (add_le_add_left ih _)

/-- The deterministic step: if every link of a level `n ≥ K` is at most `4 √(2 ^ n)` times its
length, an increment is at most four times the chaining sum from the level `K` on. -/
private theorem ofReal_sub_le_of_forall_links [PseudoMetricSpace T] {x : T → ℝ} {net : ℕ → ι → T}
    {r : ℕ → ℝ≥0} {p : ι → T} {M K : ℕ} (hM : ∀ n ≥ M, ∀ i, net n i = p i)
    (hr : ∀ n i, nnDist (p i) (net n i) ≤ r n)
    (hK : ∀ n ≥ K, ∀ a ∈ range (net n) ∪ range (net (n + 1)),
      ∀ b ∈ range (net n) ∪ range (net (n + 1)),
      ENNReal.ofReal (x a - x b) ≤ nnDist a b * (4 * NNReal.sqrt (2 ^ n) : ℝ≥0)) (i j : ι) :
    ENNReal.ofReal (x (p i) - x (p j)) ≤ 4 *
      ((NNReal.sqrt (2 ^ K) : ℝ≥0∞) * (nnDist (p i) (p j) + 2 * r K) +
        2 * ∑' n, (NNReal.sqrt (2 ^ (K + n)) : ℝ≥0∞) * (r (K + n + 1) + r (K + n))) := by
  set S := ∑' n, (NNReal.sqrt (2 ^ (K + n)) : ℝ≥0∞) * (r (K + n + 1) + r (K + n)) with hS
  -- the links along the nets of one point
  have hstep (i : ι) (n : ℕ) : nnDist (net (n + 1) i) (net n i) ≤ r (n + 1) + r n :=
    (nnDist_triangle_left _ _ (p i)).trans (add_le_add (hr (n + 1) i) (hr n i))
  have hchain {g : ℕ → ℝ} {i : ι} (hg : ∀ n ≥ K, ENNReal.ofReal (g (n + 1) - g n) ≤
      nnDist (net (n + 1) i) (net n i) * (4 * NNReal.sqrt (2 ^ n) : ℝ≥0)) :
      ENNReal.ofReal (g (K + M) - g K) ≤ 4 * S := by
    refine (ofReal_sub_le_sum_Ico g (Nat.le_add_right K M)).trans ?_
    rw [Finset.sum_Ico_eq_sum_range, hS, ← ENNReal.tsum_mul_left]
    refine (Finset.sum_le_sum fun n _ ↦ (hg (K + n) (by lia)).trans ?_).trans (sum_le_tsum _)
    have h := hstep i (K + n)
    calc _ ≤ ((r (K + n + 1) + r (K + n) : ℝ≥0) : ℝ≥0∞) *
          (4 * NNReal.sqrt (2 ^ (K + n)) : ℝ≥0) := by gcongr
      _ = _ := by push_cast; ring
  have h1 := hchain (g := fun n ↦ x (net n i)) (i := i) fun n hn ↦
    hK n hn _ (.inr (mem_range_self i)) _ (.inl (mem_range_self i))
  have h2 := hchain (g := fun n ↦ -x (net n j)) (i := j) fun n hn ↦ by
    rw [neg_sub_neg, nnDist_comm]
    exact hK n hn _ (.inl (mem_range_self j)) _ (.inr (mem_range_self j))
  have h3 := hK K le_rfl _ (.inl (mem_range_self i)) _ (.inl (mem_range_self j))
  have hcross : nnDist (net K i) (net K j) ≤ nnDist (p i) (p j) + 2 * r K := by
    have h := (nnDist_triangle_left (net K i) (net K j) (p i)).trans
      (add_le_add_right (nnDist_triangle (p i) (p j) (net K j)) _)
    exact (h.trans (add_le_add (hr K i) (add_le_add_right (hr K j) _))).trans_eq (by ring)
  rw [hM _ (Nat.le_add_left M K)] at h1 h2
  calc ENNReal.ofReal (x (p i) - x (p j))
      = ENNReal.ofReal ((x (p i) - x (net K i)) + (-x (p j) - -x (net K j)) +
          (x (net K i) - x (net K j))) := by ring_nf
    _ ≤ 4 * S + 4 * S + ((nnDist (p i) (p j) + 2 * r K : ℝ≥0) : ℝ≥0∞) *
          (4 * NNReal.sqrt (2 ^ K) : ℝ≥0) := by
        refine ENNReal.ofReal_add_le.trans (add_le_add (ENNReal.ofReal_add_le.trans
          (add_le_add h1 h2)) (h3.trans ?_))
        gcongr
    _ = _ := by push_cast; ring

local notation "ω[" s ", " δ "]" => ∫⁻ ε in Ioc (0 : ℝ) δ,
  EReal.toENNReal (ENNReal.log (externalCoveringNumber (Real.toNNReal ε) s : ℝ≥0∞)) ^ (2⁻¹ : ℝ)

variable [PseudoMetricSpace T] {s : Set T}

/-- The simultaneous bound on a finite set, with a small error. -/
private theorem measure_exists_mem_finset_lt_sub_le (F : Finset T) {x η : ℝ≥0} (hx : 1 ≤ x)
    (hη : 0 < η) (h : ∀ a b, HasSubgaussianMGF (fun ω ↦ X a ω - X b ω) (nnDist a b ^ 2) μ) :
    μ {ω | ∃ t ∈ F, ∃ u ∈ F, 360 * ω[(F : Set T), nnDist t u] + 6 * x * nnDist t u + 64 * η <
      ENNReal.ofReal (X t ω - X u ω)} ≤ ENNReal.ofReal (Real.exp (-(x : ℝ) ^ 2)) := by
  rcases F.eq_empty_or_nonempty with rfl | ⟨t₀, ht₀⟩
  · simp
  obtain ⟨r, C, hcard, h0, hcov, hK⟩ := exists_nets_forall_exists_level_le F ht₀ hη
  obtain ⟨net, hfin, hncard, -, hex, hdist⟩ := exists_admissible_net_of_cover F hcard h0 hcov
  -- the first level, with `x² ≤ 2 ^ m ≤ 2 x²`
  obtain ⟨k, hk, hk'⟩ := exists_nat_pow_near (one_le_pow₀ hx : (1 : ℝ≥0) ≤ x ^ 2) one_lt_two
  set m := k + 1 with hm
  have hmx : 4 * NNReal.sqrt (2 ^ m) ≤ 6 * x := by
    have h2 : NNReal.sqrt (2 ^ m) ≤ 3 / 2 * x := by
      refine NNReal.sqrt_le_iff_le_sq.2 ?_
      rw [hm, pow_succ', mul_pow]
      exact (mul_le_mul_right hk 2).trans
        (mul_le_mul_left (by rw [← NNReal.coe_le_coe]; norm_num) _)
    refine (mul_le_mul_right h2 4).trans_eq ?_
    rw [← mul_assoc]
    norm_num
  let A (n : ℕ) : Set T := range (net n) ∪ range (net (n + 1))
  have hAfin (n : ℕ) : (A n).Finite := (hfin n).union (hfin (n + 1))
  have hAcard (n : ℕ) : (A n).ncard ≤ 2 * 2 ^ 2 ^ (n + 1) := by
    refine (ncard_union_le _ _).trans ((add_le_add (hncard n) (hncard (n + 1))).trans ?_)
    rw [two_mul]
    gcongr
    lia
  have (n : ℕ) : Countable (A n) := (hAfin n).countable.to_subtype
  refine (measure_mono fun ω hω ↦ ?_).trans ((measure_exists_mul_lt_le
    (E := Σ n, A (m + n) × A (m + n)) (Y := fun e ω ↦ X e.2.1 ω - X e.2.2 ω)
    (σ := fun e ↦ nnDist (e.2.1 : T) e.2.2) (a := fun e ↦ 4 * NNReal.sqrt (2 ^ (m + e.1)))
    fun e ↦ h e.2.1 e.2.2).trans ((tsum_links_le hAfin hAcard m).trans ?_))
  · by_contra hlinks
    simp only [mem_ofPred_eq, not_exists, not_lt] at hlinks
    obtain ⟨t, ht, u, hu, hlt⟩ := hω
    obtain ⟨K, hKm, hK⟩ := hK t ht u hu m
    refine hlt.not_ge ((ofReal_sub_le_of_forall_links (x := fun t ↦ X t ω)
      (p := fun i : F ↦ (i : T)) (K := K) hex hdist (fun n hn b hb c hc ↦ ?_)
      ⟨t, ht⟩ ⟨u, hu⟩).trans ?_)
    · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le (hKm.trans hn)
      rw [← ENNReal.coe_mul, ← ENNReal.ofReal_coe_nnreal, NNReal.coe_mul]
      exact ENNReal.ofReal_le_ofReal (hlinks ⟨n, ⟨b, hb⟩, ⟨c, hc⟩⟩)
    · have hmx' : (4 * NNReal.sqrt (2 ^ m) : ℝ≥0∞) ≤ 6 * x := by exact_mod_cast hmx
      calc _ ≤ 4 * (90 * ω[(F : Set T), nnDist t u] + NNReal.sqrt (2 ^ m) * nnDist t u +
            16 * η) := by gcongr
        _ = 360 * ω[(F : Set T), nnDist t u] + 4 * NNReal.sqrt (2 ^ m) * nnDist t u + 64 * η := by
            ring
        _ ≤ _ := by gcongr
  · refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (neg_le_neg ?_))
    exact_mod_cast hk'.le

/-- **The simultaneous bound on all increments** of a sub-Gaussian process on a pseudometric space.
If the increments `X a - X b` are sub-Gaussian with variance proxy `dist a b ^ 2`, `s` is a
countable set and `N(ε)` its external covering number, then for `x ≥ 1`, with probability at least
`1 - exp (-x²)`, all `t, u ∈ s` satisfy
`X t - X u ≤ 360 ∫₀^δ √(log N(ε)) dε + 6 x δ` with `δ = dist t u`. -/
theorem measure_exists_setLIntegral_coveringNumber_lt_sub_le (hs : s.Countable) {x : ℝ≥0}
    (hx : 1 ≤ x) (h : ∀ a b, HasSubgaussianMGF (fun ω ↦ X a ω - X b ω) (nnDist a b ^ 2) μ) :
    μ {ω | ∃ t ∈ s, ∃ u ∈ s, 360 * ω[s, nnDist t u] + 6 * x * nnDist t u <
      ENNReal.ofReal (X t ω - X u ω)} ≤ ENNReal.ofReal (Real.exp (-(x : ℝ) ^ 2)) := by
  classical
  rcases s.eq_empty_or_nonempty with rfl | hne
  · simp
  obtain ⟨τ, rfl⟩ := hs.exists_eq_range hne
  let F (m : ℕ) : Finset T := (Finset.range m).image τ
  have hF {m n : ℕ} (hmn : m ≤ n) : F m ⊆ F n := Finset.image_subset_image (Finset.range_mono hmn)
  have hFs (m : ℕ) : (F m : Set T) ⊆ range τ := by simp [F]
  let η (m : ℕ) : ℝ≥0 := (m + 1 : ℝ≥0)⁻¹
  have hη {m n : ℕ} (hmn : m ≤ n) : η n ≤ η m := inv_anti₀ (by positivity) (by gcongr)
  let B (m : ℕ) : Set Ω := {ω | ∃ t ∈ F m, ∃ u ∈ F m,
    360 * ω[range τ, nnDist t u] + 6 * x * nnDist t u + 64 * η m < ENNReal.ofReal (X t ω - X u ω)}
  have hB : Monotone B := fun m n hmn ω ⟨t, ht, u, hu, hlt⟩ ↦ by
    have hη := hη hmn
    refine ⟨t, hF hmn ht, u, hF hmn hu, lt_of_le_of_lt ?_ hlt⟩
    gcongr
  refine (measure_mono (t := ⋃ m, B m) ?_).trans ?_
  · rintro ω ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, hlt⟩
    obtain ⟨δ, hδ, hδlt⟩ := ENNReal.lt_iff_exists_add_pos_lt.1 hlt
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (K := ℝ≥0) (div_pos hδ (by norm_num : (0 : ℝ≥0) < 64))
    refine mem_iUnion.2 ⟨max k (max i j + 1), τ i, Finset.mem_image_of_mem τ
      (Finset.mem_range.2 (by lia)), τ j, Finset.mem_image_of_mem τ (Finset.mem_range.2 (by lia)),
      lt_of_le_of_lt ?_ hδlt⟩
    have hδη : 64 * η (max k (max i j + 1)) ≤ δ := by
      have h1 : η k ≤ δ / 64 := by simpa only [η, one_div] using hk.le
      exact (mul_le_mul_right ((hη (le_max_left _ _)).trans h1) 64).trans_eq
        (mul_div_cancel₀ _ (by norm_num))
    gcongr
    exact_mod_cast hδη
  rw [hB.measure_iUnion]
  refine iSup_le fun m ↦ (measure_mono ?_).trans
    (measure_exists_mem_finset_lt_sub_le (F m) hx (η := η m) (by positivity) h)
  rintro ω ⟨t, ht, u, hu, hlt⟩
  refine ⟨t, ht, u, hu, lt_of_le_of_lt ?_ hlt⟩
  gcongr with ε
  exact EReal.toENNReal_le_toENNReal
    (ENNReal.log_le_log (by exact_mod_cast externalCoveringNumber_mono_set (hFs m)))

/-- **The local chaining inequality** (van Handel, Proposition 5.35): for `x ≥ 1`, the probability
that some `X t - X u`, with `t, u ∈ s` at distance at most `δ`, exceeds
`360 ∫₀^δ √(log N(ε)) dε + 6 x δ` is at most `exp (-x²)`. -/
theorem measure_exists_nnDist_le_lt_sub_le (hs : s.Countable) {x δ : ℝ≥0} (hx : 1 ≤ x)
    (h : ∀ a b, HasSubgaussianMGF (fun ω ↦ X a ω - X b ω) (nnDist a b ^ 2) μ) :
    μ {ω | ∃ t ∈ s, ∃ u ∈ s, nnDist t u ≤ δ ∧
      360 * ω[s, δ] + 6 * x * δ < ENNReal.ofReal (X t ω - X u ω)} ≤
        ENNReal.ofReal (Real.exp (-(x : ℝ) ^ 2)) := by
  refine (measure_mono ?_).trans (measure_exists_setLIntegral_coveringNumber_lt_sub_le hs hx h)
  rintro ω ⟨t, ht, u, hu, hd, hlt⟩
  refine ⟨t, ht, u, hu, lt_of_le_of_lt ?_ hlt⟩
  gcongr

/-- **The modulus of continuity of a sub-Gaussian process** (van Handel, Theorem 5.32 and Remarks
5.33 and 5.34): with `ω δ = ∫₀^δ √(log N(ε)) dε`, for `x ≥ 1` the probability that some `X t - X u`
with `t, u ∈ s` exceeds `(360 + 60 x) ω (dist t u)` is at most `exp (-x²)`. No lower bound on the
covering numbers `N(ε)` is needed. -/
theorem measure_exists_mul_setLIntegral_coveringNumber_lt_sub_le (hs : s.Countable) {x : ℝ≥0}
    (hx : 1 ≤ x) (h : ∀ a b, HasSubgaussianMGF (fun ω ↦ X a ω - X b ω) (nnDist a b ^ 2) μ) :
    μ {ω | ∃ t ∈ s, ∃ u ∈ s, (360 + 60 * x) * ω[s, nnDist t u] <
      ENNReal.ofReal (X t ω - X u ω)} ≤ ENNReal.ofReal (Real.exp (-(x : ℝ) ^ 2)) := by
  refine (measure_mono ?_).trans (measure_exists_setLIntegral_coveringNumber_lt_sub_le hs hx h)
  rintro ω ⟨t, ht, u, hu, hlt⟩
  refine ⟨t, ht, u, hu, lt_of_le_of_lt ?_ hlt⟩
  calc _ ≤ 360 * ω[s, nnDist t u] + 6 * x * (10 * ω[s, nnDist t u]) := by
        gcongr
        exact nnDist_le_mul_setLIntegral_sqrt_log ht hu
    _ = _ := by ring

/-- **The modulus of continuity in expectation** (van Handel, Theorem 5.32):
`𝔼 sup_{t, u ∈ s} (X t - X u)₊ / ω (dist t u) ≤ 480`, where `ω δ = ∫₀^δ √(log N(ε)) dε`. The
quotient is `0` if `ω (dist t u) = ∞`, or if the numerator and the denominator are `0`. -/
theorem lintegral_iSup_ofReal_sub_div_setLIntegral_coveringNumber_le (hs : s.Countable)
    (h : ∀ a b, HasSubgaussianMGF (fun ω ↦ X a ω - X b ω) (nnDist a b ^ 2) μ) :
    ∫⁻ ω, ⨆ t ∈ s, ⨆ u ∈ s, ENNReal.ofReal (X t ω - X u ω) / ω[s, nnDist t u] ∂μ ≤ 480 := by
  rcases s.eq_empty_or_nonempty with rfl | ⟨t₀, ht₀⟩
  · simp
  set R : Ω → ℝ≥0∞ := fun ω ↦ ⨆ t ∈ s, ⨆ u ∈ s, ENNReal.ofReal (X t ω - X u ω) / ω[s, nnDist t u]
  have h60 : (60 : ℝ≥0∞) ≠ 0 := by norm_num
  have htail (n : ℕ) : μ {ω | (n : ℝ≥0∞) < (R ω - 420) / 60} ≤
      ENNReal.ofReal (Real.exp (-1) * (1 / 2) ^ n) := by
    refine (measure_mono fun ω hω ↦ ?_).trans
      ((measure_exists_mul_setLIntegral_coveringNumber_lt_sub_le (x := n + 1) hs
        le_add_self h).trans (ENNReal.ofReal_le_ofReal ?_))
    · rw [mem_ofPred_eq, ENNReal.lt_div_iff_mul_lt (.inl h60) (.inl ENNReal.ofNat_ne_top),
        lt_tsub_iff_right] at hω
      simp only [R, lt_iSup_iff] at hω
      obtain ⟨t, ht, u, hu, hlt⟩ := hω
      refine ⟨t, ht, u, hu, ?_⟩
      convert ENNReal.mul_lt_of_lt_div hlt using 2
      push_cast
      ring
    · have h2 : Real.exp (-1) ≤ 1 / 2 := by
        rw [Real.exp_neg, ← one_div]
        exact one_div_le_one_div_of_le two_pos (by linarith only [Real.add_one_le_exp (1 : ℝ)])
      refine le_trans ?_ (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (Real.exp_pos _).le h2 n) (Real.exp_pos _).le)
      rw [← Real.exp_natCast_mul, ← Real.exp_add, Real.exp_le_exp]
      push_cast
      nlinarith only [Nat.cast_nonneg (α := ℝ) n]
  have hgeo : HasSum (fun n : ℕ ↦ Real.exp (-1) * (1 / 2 : ℝ) ^ n) (Real.exp (-1) * 2) :=
    hasSum_geometric_two.mul_left _
  have hμ := (h t₀ t₀).measure_univ_le_one
  have hsum : ∫⁻ ω, (R ω - 420) / 60 ∂μ ≤ 1 := by
    refine (lintegral_le_tsum_measure_natCast_lt μ _).trans ((tsum_le_tsum htail).trans ?_)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ by positivity) hgeo.summable, hgeo.tsum_eq,
      ← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)]
    linarith only [Real.add_one_le_exp (1 : ℝ)]
  calc ∫⁻ ω, R ω ∂μ ≤ ∫⁻ ω, (420 + 60 * ((R ω - 420) / 60)) ∂μ := lintegral_mono fun ω ↦ by
        rw [ENNReal.mul_div_cancel h60 ENNReal.ofNat_ne_top]
        exact le_add_tsub
    _ = 420 * μ univ + 60 * ∫⁻ ω, (R ω - 420) / 60 ∂μ := by
        rw [lintegral_add_left measurable_const, lintegral_const,
          lintegral_const_mul' _ _ ENNReal.ofNat_ne_top]
    _ ≤ 420 * 1 + 60 * 1 := by gcongr
    _ = 480 := by norm_num

/-- **The expected oscillation at a scale** (van Handel, Proposition 5.35, in expectation): the
expected supremum of `X t - X u` over the pairs in `s` at distance at most `δ` is at most
`480 ∫₀^δ √(log N(ε)) dε`. -/
theorem lintegral_iSup_ofReal_sub_le_setLIntegral_coveringNumber
    (hs : s.Countable) (h : ∀ a b, HasSubgaussianMGF (fun ω ↦ X a ω - X b ω) (nnDist a b ^ 2) μ)
    (δ : ℝ≥0) :
    ∫⁻ ω, ⨆ t ∈ s, ⨆ u ∈ s, ⨆ _ : nnDist t u ≤ δ, ENNReal.ofReal (X t ω - X u ω) ∂μ ≤
      480 * ω[s, δ] := by
  rcases eq_or_ne ω[s, δ] ∞ with hI | hI
  · simp [hI]
  have hR := lintegral_iSup_ofReal_sub_div_setLIntegral_coveringNumber_le hs h
  refine le_trans (lintegral_mono_ae ?_)
    ((lintegral_mul_const' ω[s, δ] _ hI).trans_le (mul_le_mul_left hR _))
  have hRm : AEMeasurable (fun ω ↦ ⨆ t ∈ s, ⨆ u ∈ s,
      ENNReal.ofReal (X t ω - X u ω) / ω[s, nnDist t u]) μ :=
    .biSup _ hs fun t _ ↦ .biSup _ hs fun u _ ↦ (h t u).aemeasurable.ennreal_ofReal.div_const _
  filter_upwards [ae_lt_top' hRm (hR.trans_lt ENNReal.ofNat_lt_top).ne] with ω hω
  refine iSup₂_le fun t ht ↦ iSup₂_le fun u hu ↦ iSup_le fun hd ↦ ?_
  have hωδ : ω[s, nnDist t u] ≤ ω[s, δ] := lintegral_mono_set (Ioc_subset_Ioc_right hd)
  refine le_trans ?_ (mul_le_mul_right hωδ _)
  exact (ENNReal.div_le_iff_le_mul (.inr hω.ne) (.inl (ne_top_of_le_ne_top hI hωδ))).1
    (le_iSup₂_of_le t ht (le_iSup₂_of_le u hu le_rfl))

end ProbabilityTheory
