/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
public import Mathlib.Topology.MetricSpace.CoveringNumbers
public import TauCeti.Probability.Moments.SubGamma
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.SqrtENNRealLog
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Moment.ExpTailMean
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.CountableUnionBound
import LeanMachineLearning.ForMathlib.Topology.MetricSpace.EntropyNumbers
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Chaining for increments with sub-gamma tails

Let `X t`, `t : T`, be a process such that `X s - X t - a s t` is sub-gamma with the variance factor
`(d s t) ^ 2` and the scale `b s t`. Its increments have a Gaussian part, of size `d`, and an
exponential part, of size `b`. The two sizes need not come from the same distance. Chaining bounds
the whole tail of `sup_t (X t - X t₀)`: this supremum exceeds `u S` with probability at most
`κ exp (-u)`, where `S` is the chaining sum.

## Main results

* `ProbabilityTheory.measure_exists_lt_sub_le_of_levels`: the bound for any sequence of finite nets
  and any weights.
* `ProbabilityTheory.measure_exists_lt_sub_le_of_admissible_of_hasSubgammaMGF`: nets of at most
  `2 ^ 2 ^ n` points.
* `ProbabilityTheory.measure_exists_mem_lt_sub_le_of_nets`: nets at the radii `r n → 0` of one
  distance.
* `ProbabilityTheory.measure_exists_mem_lt_sub_le_of_dyadic`: the radii `δ / 2 ^ n`.
* `ProbabilityTheory.lintegral_iSup_le_of_forall_measure_exists_lt_le`: the mean of a supremum from
  such a tail.

## References

* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities*, Oxford University Press
  (2013), Exercise 13.9.
-/

public section

open Filter MeasureTheory Metric Real Set Topology
open scoped ENNReal NNReal

namespace ProbabilityTheory

variable {Ω T ι : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {X : T → Ω → ℝ} {t₀ : T}
  {u : ℝ≥0}

/-- **The mean of a supremum from an exponential tail.** If `sup_t Y t` exceeds `u E` with
probability at most `2 κ exp (-u)` for all `u ≥ 1`, then its mean is at most `(1 + κ) E`. -/
theorem lintegral_iSup_le_of_forall_measure_exists_lt_le (hμ : μ univ ≤ 1) {Y : T → Ω → ℝ≥0∞}
    {E : ℝ≥0∞} {κ : ℝ≥0}
    (h : ∀ u : ℝ≥0, 1 ≤ u → μ {ω | ∃ t, u * E < Y t ω} ≤ 2 * κ * ENNReal.ofReal (exp (-u))) :
    ∫⁻ ω, ⨆ t, Y t ω ∂μ ≤ (1 + κ) * E := by
  rcases eq_or_ne E ∞ with rfl | htop
  · rw [ENNReal.mul_top (by simp)]
    exact le_top
  lift E to ℝ≥0 using htop
  refine (lintegral_le_of_measure_lt_le_exp hμ (a := E) (b := E) (S := κ) fun z ↦ ?_).trans_eq
    (by ring)
  have hz := h (1 + z) le_self_add
  have hset : {ω | (E + E * z : ℝ≥0∞) < ⨆ t, Y t ω} =
      {ω | ∃ t, ((1 + z : ℝ≥0) : ℝ≥0∞) * E < Y t ω} := by
    ext ω
    have h1 : (E + E * z : ℝ≥0∞) = ((1 + z : ℝ≥0) : ℝ≥0∞) * E := by
      push_cast
      ring
    simp only [mem_ofPred_eq, lt_iSup_iff, h1]
  rw [hset]
  refine hz.trans ?_
  have h2 : 2 * ENNReal.ofReal (exp (-(1 + z : ℝ≥0))) ≤ ENNReal.ofReal (exp (-z)) := by
    rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul two_pos.le]
    refine ENNReal.ofReal_le_ofReal ?_
    have h3 : exp (-(1 + z : ℝ≥0)) = exp (-1) * exp (-z) := by
      rw [← exp_add]
      push_cast
      ring_nf
    have h4 : 2 * exp (-1) ≤ 1 := by
      rw [exp_neg, ← div_eq_mul_inv, div_le_one (exp_pos 1)]
      linarith [exp_one_gt_d9]
    rw [h3, ← mul_assoc]
    exact mul_le_of_le_one_left (exp_pos _).le h4
  calc _ = κ * (2 * ENNReal.ofReal (exp (-(1 + z : ℝ≥0)))) := by ring
    _ ≤ κ * ENNReal.ofReal (exp (-z)) := by gcongr

/-- A real form of a strict bound in `[0, ∞]`. -/
lemma mul_toNNReal_lt_of_mul_lt_ofReal {u : ℝ≥0} {S : ℝ≥0∞} {y : ℝ} (hS : S ≠ ∞)
    (h : u * S < ENNReal.ofReal y) : (u * S.toNNReal : ℝ) < y := by
  rw [← ENNReal.coe_toNNReal hS, ← ENNReal.coe_mul, ← ENNReal.ofReal_coe_nnreal] at h
  exact_mod_cast (ENNReal.ofReal_lt_ofReal_iff'.1 h).1

section Levels

variable {a d b : T → T → ℝ≥0} {net : ℕ → ι → T}

/-- The tail of one link, at the level `u w` with `u ≥ 1`. -/
private lemma measure_link_le {Y : Ω → ℝ} {a σ b w u : ℝ≥0}
    (h : TauCeti.HasSubgammaMGF (fun ω ↦ Y ω - a) (σ ^ 2) b μ) (hu : 1 ≤ u) :
    μ {ω | (u * (a + NNReal.sqrt (2 * w) * σ + w * b : ℝ≥0) : ℝ) < Y ω} ≤
      ENNReal.ofReal (exp (-(u * w))) := by
  have := h.isFiniteMeasure
  have hu1 : (1 : ℝ) ≤ u := by exact_mod_cast hu
  rw [← ofReal_measureReal]
  refine ENNReal.ofReal_le_ofReal (le_trans (measureReal_mono fun ω hω ↦ ?_)
    (h.measureReal_gt_sqrt_add_le (u * w)))
  rw [mem_ofPred_eq] at hω ⊢
  rw [lt_sub_iff_add_lt]
  refine lt_of_le_of_lt ?_ hω
  have hs : √(2 * (σ ^ 2 : ℝ≥0) * (u * w)) ≤ u * (√(2 * w) * σ) := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
    push_cast
    have h1 : (u : ℝ) ≤ u ^ 2 := by nlinarith
    linarith [mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ 2 * w * (σ : ℝ) ^ 2)]
  have ha : (a : ℝ) ≤ u * a := le_mul_of_one_le_left a.coe_nonneg hu1
  push_cast at hs ⊢
  linarith


/-- **Chaining for increments with sub-gamma tails.** Let `X s - X t - a s t` be sub-gamma with the
variance factor `(d s t) ^ 2` and the scale `b s t`. A point `i` is reached by the links from
`net n i` to `net (n + 1) i`, and the links of the level `n` have the weight `w n ≥ 1`. If the
sum of `a + √(2 w n) d + w n b` over the links of each point is at most `S`, then some
`X (net N i) - X t₀` exceeds `u S` with probability at most `κ exp (-u)` for `u ≥ 1`. Here `κ` is
the sum of `|net (n + 1)| |net n| exp (1 - w n)`. -/
theorem measure_exists_lt_sub_le_of_levels {S : ℝ≥0} {w : ℕ → ℝ≥0}
    (h : ∀ s t, TauCeti.HasSubgammaMGF (fun ω ↦ X s ω - X t ω - a s t) (d s t ^ 2) (b s t) μ)
    (hfin : ∀ n, (range (net n)).Finite) (h0 : ∀ i, net 0 i = t₀) (hw : ∀ n, 1 ≤ w n)
    (hS : ∀ i, ∑' n, ((a (net (n + 1) i) (net n i) +
      NNReal.sqrt (2 * w n) * d (net (n + 1) i) (net n i) +
      w n * b (net (n + 1) i) (net n i) : ℝ≥0) : ℝ≥0∞) ≤ S) (hu : 1 ≤ u) :
    μ {ω | ∃ i N, (u * S : ℝ) < X (net N i) ω - X t₀ ω} ≤
      (∑' n, ((range (net (n + 1))).ncard * (range (net n)).ncard : ℝ≥0∞) *
        ENNReal.ofReal (exp (1 - w n))) * ENNReal.ofReal (exp (-u)) := by
  have (n : ℕ) : Fintype (range (net n)) := (hfin n).fintype
  let E := Σ n, range (net (n + 1)) × range (net n)
  let lev (n : ℕ) (s t : T) : ℝ≥0 := a s t + NNReal.sqrt (2 * w n) * d s t + w n * b s t
  let B (e : E) : Set Ω := {ω | (u * lev e.1 e.2.1 e.2.2 : ℝ) < X e.2.1 ω - X e.2.2 ω}
  have hu1 : (1 : ℝ) ≤ u := by exact_mod_cast hu
  have hsub : {ω | ∃ i N, (u * S : ℝ) < X (net N i) ω - X t₀ ω} ⊆ ⋃ e, B e := by
    rintro ω ⟨i, N, hN⟩
    by_contra hω
    simp only [mem_iUnion, not_exists, B, mem_ofPred_eq, not_lt] at hω
    refine hN.not_ge ?_
    rw [← h0 i, ← Finset.sum_range_sub (fun n ↦ X (net n i) ω)]
    have h1 : ∑ n ∈ Finset.range N, lev n (net (n + 1) i) (net n i) ≤ S := by
      have := (sum_le_tsum (Finset.range N)).trans (hS i)
      rw [← ENNReal.ofNNReal_finsetSum] at this
      exact ENNReal.coe_le_coe.1 this
    have h1' : ∑ n ∈ Finset.range N, (lev n (net (n + 1) i) (net n i) : ℝ) ≤ S := by
      exact_mod_cast h1
    refine le_trans (Finset.sum_le_sum fun n _ ↦
      hω ⟨n, ⟨_, mem_range_self i⟩, ⟨_, mem_range_self i⟩⟩) ?_
    rw [← Finset.mul_sum]
    gcongr
  have hB (e : E) : μ (B e) ≤ ENNReal.ofReal (exp (1 - w e.1)) * ENNReal.ofReal (exp (-u)) := by
    have hw1 : (1 : ℝ) ≤ w e.1 := by exact_mod_cast hw e.1
    refine (measure_link_le (h e.2.1 e.2.2) hu).trans ?_
    rw [← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add]
    refine ENNReal.ofReal_le_ofReal (exp_le_exp.2 ?_)
    linarith [mul_nonneg (sub_nonneg.2 hu1) (sub_nonneg.2 hw1)]
  refine (measure_mono hsub).trans ((measure_iUnion_le _).trans ?_)
  rw [tsum_sigma', ← ENNReal.tsum_mul_right]
  refine tsum_le_tsum fun n ↦ (tsum_le_tsum fun p ↦ hB ⟨n, p⟩).trans_eq ?_
  simp only
  rw [tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_prod,
    ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, Nat.cast_mul]
  simp only [mul_assoc, Nat.card_coe_set_eq]

/-- The factor `κ` for nets of at most `2 ^ 2 ^ n` points and the weights `4 * 2 ^ n`. -/
private lemma tsum_admissible_le (hcard : ∀ n, (range (net n)).ncard ≤ 2 ^ 2 ^ n) :
    ∑' n, ((range (net (n + 1))).ncard * (range (net n)).ncard : ℝ≥0∞) *
      ENNReal.ofReal (exp (1 - (4 * 2 ^ n : ℝ≥0))) ≤ 1 := by
  have hgeo : HasSum (fun n : ℕ ↦ ((1 / 2) ^ (n + 1) : ℝ)) 1 := by
    refine (hasSum_geometric_two' 1).congr_fun fun n ↦ ?_
    rw [pow_succ', one_div_pow, mul_one_div]
  have hone : ∑' n : ℕ, ENNReal.ofReal ((1 / 2) ^ (n + 1)) = 1 := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ by positivity) hgeo.summable, hgeo.tsum_eq,
      ENNReal.ofReal_one]
  rw [← hone]
  refine tsum_le_tsum fun n ↦ ?_
  have hpow : 2 ^ 2 ^ (n + 1) * 2 ^ 2 ^ n = 8 ^ 2 ^ n := by
    rw [pow_succ 2 n, mul_two, pow_add, ← mul_pow, ← mul_pow]
    norm_num
  have hc : ((range (net (n + 1))).ncard * (range (net n)).ncard : ℝ≥0∞) ≤
      ENNReal.ofReal ((8 : ℝ) ^ 2 ^ n) := by
    rw [← Nat.cast_mul, ← ENNReal.ofReal_natCast]
    refine ENNReal.ofReal_le_ofReal ?_
    exact_mod_cast hpow ▸ Nat.mul_le_mul (hcard (n + 1)) (hcard n)
  refine (mul_le_mul_left hc _).trans ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h8 : (8 : ℝ) = exp (3 * log 2) := by
    rw [mul_comm, exp_mul, exp_log two_pos]
    norm_num
  have h2 : (1 / 2 : ℝ) = exp (-log 2) := by rw [exp_neg, exp_log two_pos, one_div]
  rw [h8, h2, ← exp_natCast_mul, ← exp_natCast_mul, ← exp_add, exp_le_exp]
  push_cast
  have hn : (n : ℝ) + 1 ≤ 2 ^ n := by exact_mod_cast Nat.lt_two_pow_self
  have h1 : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ one_le_two
  nlinarith [mul_le_mul_of_nonneg_right hn (log_pos one_lt_two).le, log_two_lt_d9]

/-- **Generic chaining for increments with sub-gamma tails.** The case of admissible nets, with at
most `2 ^ 2 ^ n` points at the level `n`, and the weights `4 * 2 ^ n`. The variance factor and the
scale can belong to different distances. -/
theorem measure_exists_lt_sub_le_of_admissible_of_hasSubgammaMGF {S : ℝ≥0}
    (h : ∀ s t, TauCeti.HasSubgammaMGF (fun ω ↦ X s ω - X t ω - a s t) (d s t ^ 2) (b s t) μ)
    (hfin : ∀ n, (range (net n)).Finite) (hcard : ∀ n, (range (net n)).ncard ≤ 2 ^ 2 ^ n)
    (h0 : ∀ i, net 0 i = t₀)
    (hS : ∀ i, ∑' n, ((a (net (n + 1) i) (net n i) +
      NNReal.sqrt (2 * (4 * 2 ^ n)) * d (net (n + 1) i) (net n i) +
      4 * 2 ^ n * b (net (n + 1) i) (net n i) : ℝ≥0) : ℝ≥0∞) ≤ S) (hu : 1 ≤ u) :
    μ {ω | ∃ i N, (u * S : ℝ) < X (net N i) ω - X t₀ ω} ≤ ENNReal.ofReal (exp (-u)) := by
  refine (measure_exists_lt_sub_le_of_levels (w := fun n ↦ 4 * 2 ^ n) h hfin h0 (fun n ↦ ?_) hS
    hu).trans (mul_le_of_le_one_left zero_le (tsum_admissible_le hcard))
  exact one_le_mul (by norm_num) (one_le_pow₀ one_le_two)

end Levels

section Nets

variable [PseudoMetricSpace T] {a σ c : ℝ≥0}

/-- Along points that converge to `t`, the increments to `t` do not stay above a positive
number. -/
private lemma measure_forall_lt_sub_eq_zero {t : T} {s : ℕ → T}
    (h : ∀ s t, TauCeti.HasSubgammaMGF (fun ω ↦ X s ω - X t ω - a * dist s t)
      ((σ * nnDist s t) ^ 2) (c * nnDist s t) μ)
    (hs : Tendsto (fun n ↦ dist t (s n)) atTop (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    μ {ω | ∀ n, ε < X t ω - X (s n) ω} = 0 := by
  have := (h t t).isFiniteMeasure
  have hlim : Tendsto (fun x : ℝ ↦ ENNReal.ofReal (exp (-x))) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal tendsto_exp_neg_atTop_nhds_zero
  refine le_antisymm (ge_of_tendsto' hlim fun x ↦ ?_) zero_le
  have h0 : Tendsto (fun n ↦ √(2 * (σ * dist t (s n)) ^ 2 * x) + c * dist t (s n) * x +
      a * dist t (s n)) atTop (𝓝 0) := by
    have hcont : Continuous fun d : ℝ ↦ √(2 * (σ * d) ^ 2 * x) + c * d * x + a * d := by fun_prop
    have h1 := (hcont.tendsto 0).comp hs
    simpa [Function.comp_def] using h1
  obtain ⟨n, hn⟩ := (h0.eventually (gt_mem_nhds hε)).exists
  refine le_trans (measure_mono fun ω hω ↦ ?_) ((ofReal_measureReal (μ := μ)).symm.trans_le
    (ENNReal.ofReal_le_ofReal ((h t (s n)).measureReal_gt_sqrt_add_le x)))
  have hω := hω n
  rw [mem_ofPred_eq]
  push_cast
  linarith

/-- **Chaining along nets, for increments with sub-gamma tails and a drift.** The finite sets `C n`
cover `A` at the radii `r n → 0`, and `C 0` is the point `t₀`. The link of the level `n` has length
at most `r (n + 1) + r n` and the weight `w n ≥ 1`. -/
theorem measure_exists_mem_lt_sub_le_of_nets {A : Set T} (hA : A.Countable) {C : ℕ → Finset T}
    {r w : ℕ → ℝ≥0} {κ : ℝ≥0∞}
    (h : ∀ s t, TauCeti.HasSubgammaMGF (fun ω ↦ X s ω - X t ω - a * dist s t)
      ((σ * nnDist s t) ^ 2) (c * nnDist s t) μ)
    (hC₀ : C 0 = {t₀}) (hC : ∀ n, ∀ t ∈ A, ∃ p ∈ C n, nnDist t p ≤ r n)
    (hr : Tendsto r atTop (𝓝 0)) (hw : ∀ n, 1 ≤ w n)
    (hκ : ∑' n, ((C (n + 1)).card * (C n).card : ℝ≥0∞) * ENNReal.ofReal (exp (1 - w n)) ≤ κ)
    (hu : 1 ≤ u) :
    μ {ω | ∃ t ∈ A, u * ∑' n, (((a + NNReal.sqrt (2 * w n) * σ + w n * c) *
        (r (n + 1) + r n) : ℝ≥0) : ℝ≥0∞) < ENNReal.ofReal (X t ω - X t₀ ω)} ≤
      κ * ENNReal.ofReal (exp (-u)) := by
  have := hA.to_subtype
  choose net hnetC hnet using fun (n : ℕ) (i : A) ↦ hC n i i.property
  have h0 (i : A) : net 0 i = t₀ := by simpa [hC₀] using hnetC 0 i
  have hsub (n : ℕ) : range (net n) ⊆ C n := range_subset_iff.2 (hnetC n)
  set S := ∑' n, (((a + NNReal.sqrt (2 * w n) * σ + w n * c) *
        (r (n + 1) + r n) : ℝ≥0) : ℝ≥0∞) with hS
  rcases eq_or_ne S ∞ with htop | htop
  · have hu0 : (u : ℝ≥0∞) ≠ 0 := by simpa using (zero_lt_one.trans_le hu).ne'
    rw [htop, ENNReal.mul_top hu0]
    simp
  have hlim (i : A) : Tendsto (fun n ↦ dist (i : T) (net n i)) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ by exact_mod_cast hnet n i)
      (NNReal.tendsto_coe.2 hr)
  have hnull : μ (⋃ (i : A) (k : ℕ), {ω | ∀ n, (1 / (k + 1) : ℝ) < X i ω - X (net n i) ω}) = 0 :=
    measure_iUnion_null fun i ↦ measure_iUnion_null fun k ↦
      measure_forall_lt_sub_eq_zero h (hlim i) (by positivity)
  have hmain := measure_exists_lt_sub_le_of_levels (X := X) (t₀ := t₀) (S := S.toNNReal) (w := w)
    (a := fun s t ↦ a * nnDist s t) (d := fun s t ↦ σ * nnDist s t)
    (b := fun s t ↦ c * nnDist s t) (net := net) (fun s t ↦ by simpa using h s t)
    (fun n ↦ (C n).finite_toSet.subset (hsub n)) h0 hw (fun i ↦ ?_) hu
  · refine (measure_mono (t := {ω | ∃ i N, (u * S.toNNReal : ℝ) < X (net N i) ω - X t₀ ω} ∪
      ⋃ (i : A) (k : ℕ), {ω | ∀ n, (1 / (k + 1) : ℝ) < X i ω - X (net n i) ω}) fun ω hω ↦ ?_).trans
      ((measure_union_le _ _).trans ?_)
    · obtain ⟨t, ht, hlt⟩ := hω
      have hlt := mul_toNNReal_lt_of_mul_lt_ofReal htop hlt
      by_cases hN : ∃ i N, (u * S.toNNReal : ℝ) < X (net N i) ω - X t₀ ω
      · exact Or.inl hN
      push Not at hN
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.2 hlt)
      refine Or.inr (mem_iUnion₂.2 ⟨⟨t, ht⟩, k, fun n ↦ ?_⟩)
      linarith [hN ⟨t, ht⟩ n]
    rw [hnull, add_zero]
    refine hmain.trans (mul_le_mul_left (le_trans (tsum_le_tsum fun n ↦ ?_) hκ) _)
    have hcard (n : ℕ) : (range (net n)).ncard ≤ (C n).card :=
      (ncard_le_ncard (hsub n) (C n).finite_toSet).trans_eq (ncard_coe_finset _)
    gcongr <;> exact hcard _
  rw [ENNReal.coe_toNNReal htop, hS]
  refine tsum_le_tsum fun n ↦ ENNReal.coe_le_coe.2 ?_
  have hl : nnDist (net (n + 1) i) (net n i) ≤ r (n + 1) + r n :=
    (nnDist_triangle_left _ _ (i : T)).trans (add_le_add (hnet _ i) (hnet _ i))
  calc _ = (a + NNReal.sqrt (2 * w n) * σ + w n * c) * nnDist (net (n + 1) i) (net n i) := by ring
    _ ≤ _ := mul_le_mul_right hl _

private lemma tsum_exp_neg_le_two : ∑' n : ℕ, ENNReal.ofReal (exp (-n)) ≤ 2 := by
  have h2 : ∑' n : ℕ, (2⁻¹ : ℝ≥0∞) ^ n = 2 := by
    rw [ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv]
  rw [← h2]
  refine tsum_le_tsum fun n ↦ ?_
  have h1 : exp (-1) ≤ 2⁻¹ := by
    rw [exp_neg]
    exact inv_anti₀ two_pos (by linarith [exp_one_gt_d9])
  have h3 : exp (-n) = exp (-1) ^ n := by rw [← exp_natCast_mul]; ring_nf
  rw [h3, ENNReal.ofReal_pow (exp_pos _).le]
  refine pow_le_pow_left₀ zero_le ?_ n
  refine (ENNReal.ofReal_le_ofReal h1).trans_eq ?_
  rw [ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]

/-- The factor `κ` for nets of `k n ≤ m (n + 1)` points, with the weights
`n + 1 + 2 log (m (n + 1))`. -/
private lemma tsum_card_mul_card_mul_exp_le {k m : ℕ → ℕ} {w : ℕ → ℝ≥0} (hm : ∀ n, 1 ≤ m n)
    (h1 : ∀ n, k (n + 1) ≤ m (n + 1)) (h2 : ∀ n, k n ≤ m (n + 1))
    (hw : ∀ n, (w n : ℝ) = n + 1 + 2 * log (m (n + 1))) :
    ∑' n, ((k (n + 1) : ℝ≥0∞) * k n) * ENNReal.ofReal (exp (1 - w n)) ≤ 2 := by
  refine le_trans (tsum_le_tsum fun n ↦ ?_) tsum_exp_neg_le_two
  refine (mul_le_mul_left (mul_le_mul' (Nat.cast_le.2 (h1 n)) (Nat.cast_le.2 (h2 n))) _).trans ?_
  rw [← Nat.cast_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  have hm0 : (0 : ℝ) < m (n + 1) := by exact_mod_cast hm (n + 1)
  rw [Nat.cast_mul, hw]
  nth_rewrite 1 2 [← exp_log hm0]
  rw [← exp_add, ← exp_add]
  congr 1
  ring

/-- A smallest net of a finite set, with the logarithm of its size. -/
private lemma exists_cover_card_log_le (A : Finset T) (ε : ℝ≥0) :
    ∃ C : Finset T, C.card ≤ max 1 (externalCoveringNumber ε (A : Set T)).toNat ∧
      (∀ t ∈ A, ∃ p ∈ C, nnDist t p ≤ ε) ∧
      ENNReal.ofReal (log (max 1 (externalCoveringNumber ε (A : Set T)).toNat : ℕ)) ≤
        (ENNReal.log (externalCoveringNumber ε (A : Set T) : ℝ≥0∞)).toENNReal := by
  have htop : externalCoveringNumber ε (A : Set T) ≠ ⊤ :=
    ne_top_of_le_ne_top (by simp) (externalCoveringNumber_le_encard_self (A : Set T))
  obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.1 htop
  obtain ⟨C, hC, hcov⟩ := exists_finset_cover_of_externalCoveringNumber_le (s := (A : Set T))
    (ε := ε) (m := max 1 k) (by rw [← hk]; exact_mod_cast le_max_right 1 k)
  rw [← hk, ENat.toNat_natCast]
  refine ⟨C, hC, hcov, ?_⟩
  rcases le_or_gt k 1 with h | h
  · simp [max_eq_left h]
  · rw [max_eq_right h.le, ENat.toENNReal_coe, ENNReal.toENNReal_log_natCast (by omega)]

/-- The sum over the links for the radii `δ / 2 ^ n`. -/
private lemma tsum_dyadic_le {δ : ℝ≥0} {w : ℕ → ℝ≥0} {W : ℕ → ℝ≥0∞} (hw : ∀ n, w n ≤ W n) :
    ∑' n, (((a + NNReal.sqrt (2 * w n) * σ + w n * c) * (δ / 2 ^ (n + 1) + δ / 2 ^ n) : ℝ≥0) :
      ℝ≥0∞) ≤ 3 * a * δ + 6 * δ * ∑' n : ℕ, 2⁻¹ ^ (n + 1) *
        (σ * W n ^ (2⁻¹ : ℝ) + c * W n) := by
  have hgeo : ∑' n : ℕ, (2⁻¹ : ℝ≥0∞) ^ (n + 1) = 1 := by
    simp only [pow_succ']
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv,
      ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top]
  have h1 : (3 * a * δ : ℝ≥0∞) = ∑' n : ℕ, (3 * a * δ : ℝ≥0∞) * 2⁻¹ ^ (n + 1) := by
    rw [ENNReal.tsum_mul_left, hgeo, mul_one]
  rw [h1, ← ENNReal.tsum_mul_left, ← tsum_add]
  refine tsum_le_tsum fun n ↦ ?_
  have h2 : (a + NNReal.sqrt (2 * w n) * σ + w n * c) * (δ / 2 ^ (n + 1) + δ / 2 ^ n) ≤
      3 * a * δ * 2⁻¹ ^ (n + 1) +
        6 * δ * (2⁻¹ ^ (n + 1) * (σ * NNReal.sqrt (w n) + c * w n)) := by
    have h3 : NNReal.sqrt (2 * w n) ≤ 2 * NNReal.sqrt (w n) := by
      rw [NNReal.sqrt_mul]
      refine mul_le_mul_left (NNReal.sqrt_le_iff_le_sq.2 ?_) _
      exact le_self_pow₀ one_le_two two_ne_zero
    have h4 : δ / 2 ^ (n + 1) + δ / 2 ^ n = 3 * δ * 2⁻¹ ^ (n + 1) := by
      rw [inv_pow]
      field
    rw [h4]
    calc _ ≤ (a + 2 * NNReal.sqrt (w n) * σ + 2 * (w n * c)) * (3 * δ * 2⁻¹ ^ (n + 1)) :=
          mul_le_mul_left (add_le_add (add_le_add le_rfl (mul_le_mul_left h3 _))
            (le_mul_of_one_le_left zero_le one_le_two)) _
      _ = _ := by ring
  refine (ENNReal.coe_le_coe.2 h2).trans ?_
  have h5 : (NNReal.sqrt (w n) : ℝ≥0∞) ≤ W n ^ (2⁻¹ : ℝ) := by
    rw [NNReal.sqrt_eq_rpow, one_div,
      ENNReal.coe_rpow_of_nonneg _ (by norm_num : (0 : ℝ) ≤ 2⁻¹)]
    exact ENNReal.rpow_le_rpow (hw n) (by norm_num)
  have h6 := hw n
  push_cast
  gcongr

/-- The finite case of `ProbabilityTheory.measure_exists_mem_lt_sub_le_of_dyadic`. -/
private lemma measure_exists_mem_finset_lt_sub_le_of_dyadic (G : Finset T)
    (h : ∀ s t, TauCeti.HasSubgammaMGF (fun ω ↦ X s ω - X t ω - a * dist s t)
      ((σ * nnDist s t) ^ 2) (c * nnDist s t) μ)
    {δ : ℝ≥0} (hδ : ∀ t ∈ G, nnDist t t₀ ≤ δ) {L : ℕ → ℝ≥0∞}
    (hL : ∀ j, (ENNReal.log
      (externalCoveringNumber (δ / 2 ^ j) (G : Set T) : ℝ≥0∞)).toENNReal ≤ L j)
    (hu : 1 ≤ u) :
    μ {ω | ∃ t ∈ G, u * (3 * a * δ + 6 * δ * ∑' j : ℕ, 2⁻¹ ^ (j + 1) *
        (σ * ((j + 1 : ℕ) + 2 * L (j + 1)) ^ (2⁻¹ : ℝ) + c * ((j + 1 : ℕ) + 2 * L (j + 1)))) <
          ENNReal.ofReal (X t ω - X t₀ ω)} ≤ 2 * ENNReal.ofReal (exp (-u)) := by
  let N (j : ℕ) : ℕ∞ := externalCoveringNumber (δ / 2 ^ j) (G : Set T)
  let m (j : ℕ) : ℕ := max 1 (N j).toNat
  have hNtop (j : ℕ) : N j ≠ ⊤ :=
    ne_top_of_le_ne_top (by simp) (externalCoveringNumber_le_encard_self (G : Set T))
  have hrad : Antitone fun j : ℕ ↦ δ / 2 ^ j := fun i j hij ↦ by
    dsimp only
    gcongr
    exact one_le_two
  have hm : Monotone m := fun i j hij ↦ max_le_max le_rfl
    (ENat.toNat_le_toNat (externalCoveringNumber_anti (hrad hij)) (hNtop j))
  choose C hCm hcov hlog using fun j : ℕ ↦ exists_cover_card_log_le G (δ / 2 ^ j)
  let l (j : ℕ) : ℝ≥0 := (log (m j)).toNNReal
  have hl (j : ℕ) : (l j : ℝ) = log (m j) := Real.coe_toNNReal _ (log_natCast_nonneg _)
  have hlL (j : ℕ) : (l j : ℝ≥0∞) ≤ L j := (hlog j).trans (hL j)
  let w (n : ℕ) : ℝ≥0 := (n + 1 : ℕ) + 2 * l (n + 1)
  have hmain := measure_exists_mem_lt_sub_le_of_nets (X := X) (t₀ := t₀) (u := u)
    (A := (G : Set T)) G.countable_toSet (C := fun n ↦ if n = 0 then {t₀} else C n)
    (r := fun n ↦ δ / 2 ^ n) (w := w) (κ := 2) h rfl (fun n t ht ↦ ?_) ?_ (fun n ↦ ?_) ?_ hu
  · refine (measure_mono fun ω hω ↦ ?_).trans hmain
    obtain ⟨t, ht, hlt⟩ := hω
    refine ⟨t, ht, lt_of_le_of_lt (mul_le_mul_right ?_ _) hlt⟩
    exact tsum_dyadic_le fun n ↦ by
      simp only [w]
      push_cast
      gcongr
      exact hlL _
  · rcases eq_or_ne n 0 with rfl | hn
    · simpa using hδ t ht
    · simpa [hn] using hcov n t ht
  · have := (NNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2⁻¹ : ℝ≥0))
      (by rw [← NNReal.coe_lt_coe]; norm_num)).const_mul δ
    simpa [div_eq_mul_inv] using this
  · refine le_trans ?_ le_self_add
    exact_mod_cast Nat.succ_pos n
  · refine tsum_card_mul_card_mul_exp_le
      (k := fun n ↦ (if n = 0 then {t₀} else C n : Finset T).card) (m := m) (w := w)
      (fun n ↦ le_max_left _ _) (fun n ↦ ?_) (fun n ↦ ?_)
      fun n ↦ ?_
    · simp only [ite_eq_right n.succ_ne_zero]
      exact hCm (n + 1)
    · refine le_trans ?_ (hm n.le_succ)
      split_ifs
      · exact (Finset.card_singleton t₀).trans_le (le_max_left _ _)
      · exact hCm n
    · simp only [w]
      push_cast
      rw [hl]

/-- **The tail of the chaining bound** (Boucheron, Lugosi and Massart, Exercise 13.9). Let
`X s - X t - a d(s, t)` be sub-gamma with the variance factor `(σ d(s, t)) ^ 2` and the scale
`c d(s, t)`. Let the points of the countable set `A` have distances of at most `δ` to `t₀`, and let
`L j` be at least the logarithm of the covering number of `A` at the radius `δ / 2 ^ j`. With
`E = 3 a δ + 6 δ ∑_{j ≥ 1} 2⁻ʲ (σ √(j + 2 L j) + c (j + 2 L j))`, the supremum of `X t - X t₀` over
`A` exceeds `u E` with probability at most `2 exp (-u)`, for all `u ≥ 1`. -/
theorem measure_exists_mem_lt_sub_le_of_dyadic {A : Set T} (hA : A.Countable)
    (h : ∀ s t, TauCeti.HasSubgammaMGF (fun ω ↦ X s ω - X t ω - a * dist s t)
      ((σ * nnDist s t) ^ 2) (c * nnDist s t) μ)
    {δ : ℝ≥0} (hδ : ∀ t ∈ A, nnDist t t₀ ≤ δ) {L : ℕ → ℝ≥0∞}
    (hL : ∀ j, (ENNReal.log (externalCoveringNumber (δ / 2 ^ j) A : ℝ≥0∞)).toENNReal ≤ L j)
    (hu : 1 ≤ u) :
    μ {ω | ∃ t ∈ A, u * (3 * a * δ + 6 * δ * ∑' j : ℕ, 2⁻¹ ^ (j + 1) *
        (σ * ((j + 1 : ℕ) + 2 * L (j + 1)) ^ (2⁻¹ : ℝ) + c * ((j + 1 : ℕ) + 2 * L (j + 1)))) <
          ENNReal.ofReal (X t ω - X t₀ ω)} ≤ 2 * ENNReal.ofReal (exp (-u)) := by
  have := hA.to_subtype
  have hset (E : ℝ≥0∞) : {ω | ∃ t ∈ A, u * E < ENNReal.ofReal (X t ω - X t₀ ω)} =
      ⋃ t : A, {ω | u * E < ENNReal.ofReal (X t ω - X t₀ ω)} := by
    ext ω
    simp
  rw [hset]
  refine measure_iUnion_le_of_forall_finset fun F ↦ ?_
  let G : Finset T := F.map (Function.Embedding.subtype _)
  have hGA : (G : Set T) ⊆ A := by
    intro t ht
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.1 (Finset.mem_coe.1 ht)
    exact i.property
  refine (measure_mono fun ω hω ↦ ?_).trans (measure_exists_mem_finset_lt_sub_le_of_dyadic G h
    (fun t ht ↦ hδ t (hGA ht)) (fun j ↦ (EReal.toENNReal_le_toENNReal (ENNReal.log_le_log
      (ENat.toENNReal_mono (externalCoveringNumber_mono_set hGA)))).trans (hL j)) hu)
  simp only [mem_iUnion, mem_ofPred_eq] at hω
  obtain ⟨t, ht, hlt⟩ := hω
  exact ⟨t, Finset.mem_map_of_mem _ ht, hlt⟩

end Nets

end ProbabilityTheory
