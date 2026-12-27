/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Moments.ExpectedSup
public import LeanMachineLearning.ForMathlib.Topology.MetricSpace.PackingTree
public import Mathlib.Probability.Moments.SubGaussian
public import Mathlib.Topology.MetricSpace.CoveringNumbers
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.SumInvSq
import LeanMachineLearning.ForMathlib.Probability.Moments.GenericChaining
import LeanMachineLearning.ForMathlib.Topology.MetricSpace.LocalEntropyChaining
import LeanMachineLearning.ForMathlib.Topology.MetricSpace.MajorizingMeasure
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# The chaining functional bounds the expected supremum of a sub-Gaussian process

Let `X` be a centred process whose increments `X s - X t` are sub-Gaussian with variance proxy
`dist s t ^ 2`. Then `E sup X ≤ 5 / (1 - α) * γ_α(T)`, where `γ_α(T)` is the chaining functional
`Metric.chainingFunctional α T` of labelled partitions.

At the level `n` a point `t` is approximated by a point which depends only on the first `n` labels
of `t`. The link from the level `n` to the level `n + 1` is therefore one of the increments indexed
by the sequences of `n + 1` labels, and the union bound with one weight for every such sequence
(`ProbabilityTheory.lintegral_iSup_ofReal_sum_le`) applies. The weights of the links at the level
`n` involve the labels at all levels `m ≤ n`; summation by parts against the geometric scales
`α ^ n` reduces them to the label at the level `n`.

## Main results

* `ProbabilityTheory.expectedSup_le_chainingFunctional`: the generic chaining bound.
* `ProbabilityTheory.expectedSup_le_packingFunctional`: the bound by packing trees.
* `ProbabilityTheory.expectedSup_le_iSup_lintegral_sqrt_log_externalCoveringNumber_closedBall`: the
  bound by local covering numbers.
* `ProbabilityTheory.expectedSup_le_iSup_lintegral_sqrt_log_measure`: the bound by a measure on the
  index set.

## References

* R. van Handel, *Probability in High Dimension*, lecture notes, Princeton University, 2016,
  Problems 6.7 and 6.10 and Theorems 6.24 and 6.36.
* M. Talagrand, *Upper and Lower Bounds for Stochastic Processes*, second edition, Springer, 2021,
  Chapter 2.
-/

open Filter MeasureTheory Set
open Real (exp log)
open scoped ENNReal NNReal Real Topology

public section

namespace ProbabilityTheory

variable {Ω T : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {X : T → Ω → ℝ}

/-- Summation by parts for a geometric weight (van Handel, Problem 6.10 b). -/
private lemma sum_geom_mul_sum (x : ℝ) (w : ℕ → ℝ) (N : ℕ) :
    (1 - x) * ∑ n ∈ Finset.range N, x ^ n * ∑ m ∈ Finset.range (n + 1), w m +
      x ^ N * ∑ m ∈ Finset.range N, w m = ∑ m ∈ Finset.range N, x ^ m * w m := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ _ N, Finset.sum_range_succ (fun m => x ^ m * w m) N, ← ih,
      Finset.sum_range_succ w N]
    ring

/-- The total weight of all sequences of numbers. -/
private lemma tsum_exp_label_le {a : (Σ n : ℕ, Fin (n + 1) → ℕ) → ℝ≥0}
    (ha : ∀ e, (a e : ℝ) = 2 * ∑ m, (1 + √(log ((e.2 m + 1 : ℕ) : ℝ)))) :
    ENNReal.ofReal √(π / 2) * ∑' e, ENNReal.ofReal (exp (-(a e : ℝ) ^ 2 / 2)) ≤ 1 / 2 := by
  have hexp : exp (-2) ≤ 0.1354 := by
    have h := Real.exp_neg_one_lt_d9
    rw [show (-2 : ℝ) = -1 + -1 by norm_num, Real.exp_add]
    nlinarith [Real.exp_pos (-1)]
  have hle (e : Σ n : ℕ, Fin (n + 1) → ℕ) : exp (-(a e : ℝ) ^ 2 / 2) ≤
      ∏ m, exp (-2) * (((e.2 m : ℝ) + 1) ^ 2)⁻¹ := by
    have hw (m) : exp (-2) * (((e.2 m : ℝ) + 1) ^ 2)⁻¹ =
        exp (-2 * (1 + log ((e.2 m + 1 : ℕ) : ℝ))) := by
      have h1 : (0 : ℝ) < (e.2 m : ℝ) + 1 := by positivity
      push_cast
      have h2 : exp (-2 * log ((e.2 m : ℝ) + 1)) = (((e.2 m : ℝ) + 1) ^ 2)⁻¹ := by
        rw [mul_comm, ← Real.rpow_def_of_pos h1, Real.rpow_neg h1.le, Real.rpow_two]
      rw [mul_add, mul_one, Real.exp_add, h2]
    simp only [hw]
    rw [← Real.exp_sum, Real.exp_le_exp, ha, ← Finset.mul_sum]
    have h1 : ∑ m, (1 + log ((e.2 m + 1 : ℕ) : ℝ)) ≤
        (∑ m, (1 + √(log ((e.2 m + 1 : ℕ) : ℝ)))) ^ 2 := by
      refine le_trans (Finset.sum_le_sum fun m _ => ?_)
        (Finset.sum_sq_le_sq_sum_of_nonneg fun m _ => by positivity)
      have h2 : 0 ≤ log ((e.2 m + 1 : ℕ) : ℝ) := Real.log_natCast_nonneg _
      nlinarith [Real.sq_sqrt h2, Real.sqrt_nonneg (log ((e.2 m + 1 : ℕ) : ℝ))]
    linarith
  obtain ⟨hs, hs2⟩ := summable_and_tsum_inv_add_one_sq_le_two
  have hsum : ∑' k : ℕ, ENNReal.ofReal (exp (-2) * (((k : ℝ) + 1) ^ 2)⁻¹) ≤
      ENNReal.ofReal 0.2708 := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) (hs.mul_left _), tsum_mul_left]
    refine ENNReal.ofReal_le_ofReal ?_
    nlinarith [Real.exp_pos (-2)]
  have hπ : √(π / 2) ≤ 1.2534 := Real.sqrt_le_iff.2 ⟨by norm_num, by
    norm_num; linarith [Real.pi_lt_d4]⟩
  calc _ ≤ ENNReal.ofReal 1.2534 * ∑' e : Σ n : ℕ, Fin (n + 1) → ℕ,
          ∏ m, ENNReal.ofReal (exp (-2) * (((e.2 m : ℝ) + 1) ^ 2)⁻¹) := by
        refine mul_le_mul' (ENNReal.ofReal_le_ofReal hπ) (tsum_le_tsum fun e => ?_)
        rw [← ENNReal.ofReal_prod_of_nonneg fun m _ => by positivity]
        exact ENNReal.ofReal_le_ofReal (hle e)
    _ ≤ ENNReal.ofReal 1.2534 * (ENNReal.ofReal 0.2708 * (1 - ENNReal.ofReal 0.2708)⁻¹) := by
        rw [ENNReal.tsum_sigma_prod_fin_succ
          fun k : ℕ => ENNReal.ofReal (exp (-2) * (((k : ℝ) + 1) ^ 2)⁻¹)]
        gcongr
    _ ≤ 1 / 2 := by
        rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by norm_num),
          ← ENNReal.ofReal_inv_of_pos (by norm_num), ← ENNReal.ofReal_mul (by norm_num)]
        rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_ofNat,
          ← ENNReal.ofReal_div_of_pos (by norm_num)]
        exact ENNReal.ofReal_le_ofReal (by norm_num)

/-- The chain of approximations of the points of a finite set which belongs to a sequence of
numbered partitions. -/
private lemma exists_chain {F : Finset T} (hF : F.Nonempty) (ℓ : ℕ → T → ℕ) :
    ∃ ρ : ∀ n, (Fin n → ℕ) → T, (∀ n q, ρ n q ∈ F) ∧
      ∀ n, ∀ t ∈ F, ∀ m < n, ℓ m (ρ n fun i => ℓ i t) = ℓ m t := by
  obtain ⟨t₀, ht₀⟩ := hF
  have h (n : ℕ) (q : Fin n → ℕ) : ∃ s ∈ F, (∃ t ∈ F, ∀ i : Fin n, ℓ i t = q i) →
      ∀ i : Fin n, ℓ i s = q i := by
    by_cases hq : ∃ t ∈ F, ∀ i : Fin n, ℓ i t = q i
    · obtain ⟨t, ht, htq⟩ := hq
      exact ⟨t, ht, fun _ => htq⟩
    · exact ⟨t₀, ht₀, fun h => absurd h hq⟩
  choose ρ hρF hρ using h
  exact ⟨ρ, hρF, fun n t ht m hm => hρ n _ ⟨t, ht, fun _ => rfl⟩ ⟨m, hm⟩⟩

/-- The two sums over the links of one chain. -/
private lemma sum_link_le {α r : ℝ≥0} (hα : α < 1) {σ : ℕ → ℝ≥0}
    (hσ : ∀ n, σ n ≤ 2 * (r * α ^ n)) {w : ℕ → ℝ} (hw : ∀ n, 1 ≤ w n) (N : ℕ) :
    ∑ n ∈ Finset.range N, (σ n * (2 * ∑ m ∈ Finset.range (n + 1), w m).toNNReal : ℝ≥0∞) ≤
        ENNReal.ofReal (4 / (1 - α)) *
          ∑' n, ((r * α ^ n : ℝ≥0) : ℝ≥0∞) * ENNReal.ofReal (w n) ∧
      ∑ n ∈ Finset.range N, (σ n : ℝ≥0∞) ≤
        2 * ∑' n, ((r * α ^ n : ℝ≥0) : ℝ≥0∞) * ENNReal.ofReal (w n) := by
  have hα' : (0 : ℝ) < 1 - α := sub_pos.2 hα
  have hw0 (n : ℕ) : 0 ≤ w n := zero_le_one.trans (hw n)
  have hW (n : ℕ) : 0 ≤ ∑ m ∈ Finset.range n, w m := Finset.sum_nonneg fun m _ => hw0 m
  have hσ' (n : ℕ) : (σ n : ℝ) ≤ 2 * (r * α ^ n) := by exact_mod_cast hσ n
  constructor
  · refine le_trans ?_ (mul_le_mul_right (sum_le_tsum (Finset.range N)) _)
    have h1 (n : ℕ) : ((r * α ^ n : ℝ≥0) : ℝ≥0∞) * ENNReal.ofReal (w n) =
        ENNReal.ofReal (r * (α ^ n * w n)) := by
      rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (NNReal.coe_nonneg _)]
      push_cast
      rw [mul_assoc]
    have h2 (n : ℕ) : (σ n * (2 * ∑ m ∈ Finset.range (n + 1), w m).toNNReal : ℝ≥0∞) =
        ENNReal.ofReal (σ n * (2 * ∑ m ∈ Finset.range (n + 1), w m)) := by
      rw [ENNReal.ofReal_mul (NNReal.coe_nonneg _), ENNReal.ofReal_coe_nnreal]
      rfl
    simp only [h1, h2]
    rw [← ENNReal.ofReal_sum_of_nonneg fun n _ => mul_nonneg (NNReal.coe_nonneg _)
      (mul_nonneg zero_le_two (hW _)), ← ENNReal.ofReal_sum_of_nonneg fun n _ => mul_nonneg
        (NNReal.coe_nonneg _) (mul_nonneg (by positivity) (hw0 n)),
      ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h3 := sum_geom_mul_sum (α : ℝ) w N
    calc _ ≤ ∑ n ∈ Finset.range N, 2 * (r * (α : ℝ) ^ n) *
            (2 * ∑ m ∈ Finset.range (n + 1), w m) := Finset.sum_le_sum fun n _ =>
          mul_le_mul_of_nonneg_right (hσ' n) (mul_nonneg zero_le_two (hW _))
      _ = 4 * r * ∑ n ∈ Finset.range N, (α : ℝ) ^ n * ∑ m ∈ Finset.range (n + 1), w m := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun n _ => by ring
      _ ≤ 4 * r * ((∑ m ∈ Finset.range N, (α : ℝ) ^ m * w m) / (1 - α)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [le_div_iff₀ hα', ← h3, mul_comm]
          exact le_add_of_nonneg_right (mul_nonneg (by positivity) (hW N))
      _ = _ := by
          rw [← Finset.mul_sum]
          ring
  · refine le_trans ?_ (mul_le_mul_right (sum_le_tsum (Finset.range N)) _)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun n _ => ?_
    calc (σ n : ℝ≥0∞) ≤ 2 * ((r * α ^ n : ℝ≥0) : ℝ≥0∞) := by exact_mod_cast hσ n
      _ ≤ _ := by
          gcongr
          exact le_mul_of_one_le_right' (ENNReal.one_le_ofReal.2 (hw n))

variable [PseudoMetricSpace T]

/-- The bound for the links of the chains. -/
private lemma lintegral_iSup_ofReal_chain_le {α r : ℝ≥0} (hα : α < 1) {ℓ : ℕ → T → ℕ}
    (hℓ : ∀ n s t, (∀ m < n, ℓ m s = ℓ m t) → nnDist s t ≤ 2 * (r * α ^ n))
    (h : ∀ s t, HasSubgaussianMGF (fun ω => X s ω - X t ω) (nnDist s t ^ 2) μ)
    {F : Finset T} {ρ : ∀ n, (Fin n → ℕ) → T}
    (hρ : ∀ n, ∀ t ∈ F, ∀ m < n, ℓ m (ρ n fun i => ℓ i t) = ℓ m t) (N : ℕ) :
    ∫⁻ ω, ⨆ t : F, ENNReal.ofReal (X (ρ N fun i => ℓ i t) ω - X (ρ 0 fun i => ℓ i t) ω) ∂μ ≤
      ENNReal.ofReal (5 / (1 - α)) * ⨆ t, ∑' n, ((r * α ^ n : ℝ≥0) : ℝ≥0∞) *
        ENNReal.ofReal (1 + √(log ((ℓ n t + 1 : ℕ) : ℝ))) := by
  set S := ⨆ t, ∑' n, ((r * α ^ n : ℝ≥0) : ℝ≥0∞) *
        ENNReal.ofReal (1 + √(log ((ℓ n t + 1 : ℕ) : ℝ))) with hS
  have hα' : (α : ℝ) < 1 := hα
  let E := Σ n : ℕ, Fin (n + 1) → ℕ
  let Y (e : E) (ω : Ω) : ℝ := X (ρ (e.1 + 1) e.2) ω - X (ρ e.1 fun i => e.2 i.castSucc) ω
  let σ (e : E) : ℝ≥0 := nnDist (ρ (e.1 + 1) e.2) (ρ e.1 fun i => e.2 i.castSucc)
  let a (e : E) : ℝ≥0 := (2 * ∑ m, (1 + √(log ((e.2 m + 1 : ℕ) : ℝ)))).toNNReal
  have ha (e : E) : (a e : ℝ) = 2 * ∑ m, (1 + √(log ((e.2 m + 1 : ℕ) : ℝ))) :=
    Real.coe_toNNReal _ (by positivity)
  let link (t : F) : ℕ ↪ E := ⟨fun n => ⟨n, fun i => ℓ i t⟩, fun _ _ hab => congrArg Sigma.fst hab⟩
  have hσ (t : F) (n : ℕ) : σ (link t n) ≤ 2 * (r * α ^ n) := by
    refine hℓ n _ _ fun m hm => ?_
    exact (hρ (n + 1) t (Finset.coe_mem t) m (hm.trans n.lt_succ_self)).trans
      (hρ n t (Finset.coe_mem t) m hm).symm
  have hsum (t : F) (ω : Ω) : ∑ e ∈ (Finset.range N).map (link t), Y e ω =
      X (ρ N fun i => ℓ i t) ω - X (ρ 0 fun i => ℓ i t) ω := by
    rw [Finset.sum_map]
    exact Finset.sum_range_sub (fun n => X (ρ n fun i => ℓ i t) ω) N
  have key := lintegral_iSup_ofReal_sum_le (μ := μ) (Y := Y) (σ := σ) (fun e => h _ _)
    (fun t : F => (Finset.range N).map (link t)) a
  simp only [hsum, Finset.sum_map] at key
  have hw (t : T) (n : ℕ) : 1 ≤ 1 + √(log ((ℓ n t + 1 : ℕ) : ℝ)) :=
    le_add_of_nonneg_right (Real.sqrt_nonneg _)
  have hlink (t : F) := sum_link_le hα (hσ t) (hw t) N
  have hle (t : T) : ∑' n, ((r * α ^ n : ℝ≥0) : ℝ≥0∞) *
      ENNReal.ofReal (1 + √(log ((ℓ n t + 1 : ℕ) : ℝ))) ≤ S := le_iSup_of_le t le_rfl
  have hA : ⨆ t : F, ∑ n ∈ Finset.range N, (σ (link t n) * a (link t n) : ℝ≥0∞) ≤
      ENNReal.ofReal (4 / (1 - α)) * S := by
    refine iSup_le fun t => (le_of_eq (Finset.sum_congr rfl fun n _ => ?_)).trans
      ((hlink t).1.trans (mul_le_mul_right (hle t) _))
    simp only [a, Finset.sum_range]
    rfl
  have hB : ⨆ t : F, ∑ n ∈ Finset.range N, (σ (link t n) : ℝ≥0∞) ≤ 2 * S :=
    iSup_le fun t => (hlink t).2.trans (mul_le_mul_right (hle t) _)
  calc _ ≤ _ := key
    _ ≤ ENNReal.ofReal (4 / (1 - α)) * S + 2 * S * (1 / 2) :=
        add_le_add hA (mul_le_mul' hB (tsum_exp_label_le ha))
    _ = (ENNReal.ofReal (4 / (1 - α)) + 1) * S := by
        rw [mul_right_comm, ENNReal.mul_div_cancel (by simp) (by simp)]
        ring
    _ ≤ _ := by
        have h1 : (0 : ℝ) < 1 - α := sub_pos.2 hα'
        rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add (by positivity) zero_le_one]
        gcongr
        rw [div_add_one h1.ne', div_le_div_iff_of_pos_right h1]
        linarith [NNReal.coe_nonneg α]

/-- For a large level, the approximations of the points of a finite set are at distance `0`. -/
private lemma exists_forall_dist_eq_zero {α r : ℝ≥0} (hα : α < 1) (F : Finset T) :
    ∃ N : ℕ, ∀ s ∈ F, ∀ t ∈ F, nnDist s t ≤ 2 * (r * α ^ N) → nnDist s t = 0 := by
  have h : Tendsto (fun N : ℕ => 2 * (r * α ^ N)) atTop (𝓝 0) := by
    simpa using ((NNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hα).const_mul r).const_mul 2
  refine Filter.Eventually.exists (f := atTop) ((Filter.eventually_all_finset F).2 fun s _ =>
    (Filter.eventually_all_finset F).2 fun t _ => ?_)
  rcases eq_or_ne (nnDist s t) 0 with h0 | h0
  · exact .of_forall fun _ _ => h0
  · exact (h.eventually_lt_const (pos_iff_ne_zero.2 h0)).mono fun N hN h1 => absurd hN h1.not_gt

/-- **The generic chaining bound** (van Handel, Theorem 6.24): if the increments of a
centred process are sub-Gaussian for the distance of `T`, then its expected supremum is at most
`5 / (1 - α) * γ_α(T)`, for every `α < 1`. The variables need not be integrable or measurable: the
integral of a function that is not integrable is `0`. -/
theorem expectedSup_le_chainingFunctional {α : ℝ≥0} (hα : α < 1)
    (h : ∀ s t, HasSubgaussianMGF (fun ω => X s ω - X t ω) (nnDist s t ^ 2) μ)
    (h0 : ∀ t, ∫ ω, X t ω ∂μ = 0) (A : Set T) :
    expectedSup X μ A ≤ ENNReal.ofReal (5 / (1 - α)) * Metric.chainingFunctional α T := by
  have hα' : (0 : ℝ) < 1 - α := sub_pos.2 hα
  refine iSup₂_le fun F hF => iSup_le fun _ => ?_
  rw [mul_comm, ← ENNReal.div_le_iff_le_mul (.inl (ENNReal.ofReal_pos.2 (by positivity)).ne')
    (.inl ENNReal.ofReal_ne_top)]
  refine le_iInf₂ fun r ℓ => le_iInf fun hℓ => ?_
  rw [ENNReal.div_le_iff_le_mul (.inl (ENNReal.ofReal_pos.2 (by positivity)).ne')
    (.inl ENNReal.ofReal_ne_top), mul_comm]
  obtain ⟨ρ, hρF, hρ⟩ := exists_chain hF ℓ
  obtain ⟨N, hN⟩ := exists_forall_dist_eq_zero (r := r) hα F
  refine le_trans ?_ (lintegral_iSup_ofReal_chain_le hα hℓ h hρ N)
  set t₀ := ρ 0 fun i => i.elim0
  have h00 (t : T) : ρ 0 (fun i => ℓ i t) = t₀ := congrArg (ρ 0) (funext fun i => i.elim0)
  have hae : ∀ᵐ ω ∂μ, ∀ t ∈ F, X (ρ N fun i => ℓ i t) ω = X t ω := by
    refine (Filter.eventually_all_finset F).2 fun t ht => ?_
    have h1 := h (ρ N fun i => ℓ i t) t
    rw [hN _ (hρF _ _) t ht (hℓ N _ _ (hρ N t ht)), zero_pow two_ne_zero] at h1
    exact (HasSubgaussianMGF.ae_eq_zero_of_hasSubgaussianMGF_zero h1).mono
      fun ω hω => sub_eq_zero.1 hω
  refine (ofReal_integral_sup'_le_lintegral_iSup_sub hF (fun t _ => (h t t₀).integrable)
    (h0 t₀)).trans (lintegral_mono_ae (hae.mono fun ω hω => iSup₂_le fun t ht => ?_))
  refine le_iSup_of_le ⟨t, ht⟩ ?_
  rw [h00, hω t ht]

/-- **Generic chaining and packing trees** (van Handel, Theorem 6.36, upper bound): the expected
supremum of a centred process with sub-Gaussian increments is at most a constant times the largest
value of a packing tree. -/
theorem expectedSup_le_packingFunctional {α : ℝ≥0} (hα0 : 0 < α) (hα : α ≤ 1 / 2)
    (h : ∀ s t, HasSubgaussianMGF (fun ω => X s ω - X t ω) (nnDist s t ^ 2) μ)
    (h0 : ∀ t, ∫ ω, X t ω ∂μ = 0) (A : Set T) :
    expectedSup X μ A ≤ ENNReal.ofReal (5 / (1 - α) * (2 + 4 / α)) *
      Metric.packingFunctional α (univ : Set T) := by
  have hα1 : α < 1 := hα.trans_lt (by rw [← NNReal.coe_lt_coe]; norm_num)
  have hα' : (0 : ℝ) < 1 - α := sub_pos.2 (by exact_mod_cast hα1)
  rw [ENNReal.ofReal_mul (by positivity), mul_assoc]
  exact (expectedSup_le_chainingFunctional hα1 h h0 A).trans
    (mul_le_mul_right (Metric.chainingFunctional_le_packingFunctional hα0 hα) _)

/-- **Chaining with local covering numbers** (van Handel, Problem 6.7(a), for sub-Gaussian
processes): `E sup_A X ≤ 80 sup_t ∫₀^∞ √(log N(B(t, 8 ε), ε)) dε`. -/
theorem expectedSup_le_iSup_lintegral_sqrt_log_externalCoveringNumber_closedBall
    (h : ∀ s t, HasSubgaussianMGF (fun ω => X s ω - X t ω) (nnDist s t ^ 2) μ)
    (h0 : ∀ t, ∫ ω, X t ω ∂μ = 0) (A : Set T) :
    expectedSup X μ A ≤ 80 * ⨆ t : T, ∫⁻ ε in Ioi (0 : ℝ),
      (ENNReal.log (Metric.externalCoveringNumber ε.toNNReal
        (Metric.closedBall t (8 * ε)) : ℝ≥0∞)).toENNReal ^ (2⁻¹ : ℝ) := by
  refine (expectedSup_le_chainingFunctional (α := 1 / 2) (by norm_num [div_lt_one]) h h0 A).trans
    ((mul_le_mul_right
      (Metric.chainingFunctional_le_iSup_lintegral_externalCoveringNumber_closedBall (α := 1 / 2)
        (by simp) le_rfl (c := 8) (by norm_num)) _).trans_eq ?_)
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by norm_num)]
  congr 1
  norm_num

/-- **The majorizing measure bound** (van Handel, Problem 6.10, for sub-Gaussian processes): for
every measure `ν` of mass at most `1` on the index set,
`E sup_A X ≤ 120 sup_t ∫₀^∞ √(log (1 / ν (B(t, ε)))) dε`. -/
theorem expectedSup_le_iSup_lintegral_sqrt_log_measure [MeasurableSpace T] [OpensMeasurableSpace T]
    {ν : Measure T} (hν : ν univ ≤ 1)
    (h : ∀ s t, HasSubgaussianMGF (fun ω => X s ω - X t ω) (nnDist s t ^ 2) μ)
    (h0 : ∀ t, ∫ ω, X t ω ∂μ = 0) (A : Set T) :
    expectedSup X μ A ≤ 120 * ⨆ t, ∫⁻ ε in Ioi (0 : ℝ),
      (ENNReal.log (ν (Metric.closedBall t ε))⁻¹).toENNReal ^ (2⁻¹ : ℝ) := by
  have hα : (1 / 4 : ℝ≥0) < 1 := by norm_num [div_lt_one]
  refine (expectedSup_le_chainingFunctional hα h h0 A).trans ((mul_le_mul_right
    (Metric.chainingFunctional_le_iSup_lintegral_sqrt_log_measure hν (by positivity) hα)
      _).trans_eq ?_)
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_ofNat 120]
  norm_num

end ProbabilityTheory

end
