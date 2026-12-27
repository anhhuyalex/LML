/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import LeanMachineLearning.ForMathlib.Data.Nat.TwoPowTwoPow
import LeanMachineLearning.ForMathlib.Topology.Algebra.InfiniteSum.SqrtTwoPow
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Convex hulls of sequences from admissible partitions

Let `p n` be finer and finer partitions of a pseudometric space `T` into at most `2 ^ 2 ^ n` pieces,
such that the sums `∑ n, √(2 ^ n) diam (A n t)` over the pieces `A n t` of `t` are bounded by `M`.
Then the image of `T` under a map into a normed space which does not increase distances is contained
in the closed convex hull of a sequence `z k`, which converges to a given point `s` at the rate
`5 M / √(log (k + 2))`.

A point `x t` is the sum of `s` and of the links between its approximations at successive levels.
The links rescaled to the length `3 M / √(2 ^ n)` are the points of the sequence, up to the
translation by `s`, and `x t` is a convex combination of them. As the link at the level `n` depends
only on the piece at this level, there are at most `2 ^ 2 ^ n` of them.

## Main results

* `Convex.add_sum_smul_sub_mem`: a combination of differences with small weights.
* `Metric.exists_range_subset_closure_convexHull`: the sequence obtained from the partitions.

## References

* R. van Handel, *Probability in High Dimension*, lecture notes, Princeton University, 2016,
  proof of Theorem 6.33.
-/

open Filter Metric
open Finset (range insertNone)
open scoped ENNReal NNReal Topology

public section

/-- A convex set which contains `s` and the points `y n` contains `s + ∑ n, β n (y n - s)` for
nonnegative weights of sum at most one. -/
theorem Convex.add_sum_smul_sub_mem {𝕜 ι E : Type*} [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] [AddCommGroup E] [Module 𝕜 E] {S : Set E} (hS : Convex 𝕜 S) {s : E}
    (hs : s ∈ S) (I : Finset ι) {β : ι → 𝕜} {y : ι → E}
    (hβ : ∀ i ∈ I, 0 ≤ β i) (hβ1 : ∑ i ∈ I, β i ≤ 1) (hy : ∀ i ∈ I, y i ∈ S) :
    s + ∑ i ∈ I, β i • (y i - s) ∈ S := by
  have h := hS.sum_mem (t := insertNone I) (w := fun o => o.elim (1 - ∑ i ∈ I, β i) β)
    (z := fun o => o.elim s y) (fun o ho => ?_) (by simp [Finset.sum_insertNone])
    fun o ho => ?_
  · simp only [Finset.sum_insertNone, Option.elim] at h
    convert h using 1
    simp only [smul_sub, Finset.sum_sub_distrib, sub_smul, one_smul, Finset.sum_smul]
    abel
  · cases o with
    | none => exact sub_nonneg.2 hβ1
    | some i => exact hβ i (by simpa using ho)
  · cases o with
    | none => exact hs
    | some i => exact hy i (by simpa using ho)

namespace Metric

variable {T E : Type*} [PseudoMetricSpace T] [NormedAddCommGroup E]

/-- A family of points `y n i`, for `i < 2 ^ 2 ^ n`, at distance at most `R / √(2 ^ n)` from `s` can
be arranged in a sequence which converges to `s` at the rate `1 / √(log k)`. -/
private lemma exists_seq_of_levels {s : E} {R : ℝ} (hR : 0 ≤ R) {y : ℕ → ℕ → E}
    (hy : ∀ n i, ‖y n i - s‖ ≤ R / √(2 ^ n)) :
    ∃ z : ℕ → E, (∀ k, ‖z k - s‖ * √(Real.log ((k + 2 : ℕ) : ℝ)) ≤ 3 / 2 * R) ∧
      s ∈ Set.range z ∧ ∀ n i, i < 2 ^ 2 ^ n → y n i ∈ Set.range z := by
  classical
  let z (k : ℕ) : E := if h : ∃ q : ℕ × ℕ, q.2 < 2 ^ 2 ^ q.1 ∧ k = 2 ^ 2 ^ q.1 + q.2 then
    y h.choose.1 h.choose.2 else s
  refine ⟨z, fun k => ?_, ⟨0, dite_eq_right ?_⟩, fun n i hi => ⟨2 ^ 2 ^ n + i, ?_⟩⟩
  · by_cases h : ∃ q : ℕ × ℕ, q.2 < 2 ^ 2 ^ q.1 ∧ k = 2 ^ 2 ^ q.1 + q.2
    · have hz : z k = y h.choose.1 h.choose.2 := dite_eq_left h
      have hq := h.choose_spec
      set q := h.choose
      have h1 := Real.sqrt_log_two_pow_two_pow_add_le hq.1
      rw [← hq.2] at h1
      have ha : 0 < √((2 : ℝ) ^ q.1) := Real.sqrt_pos.2 (by positivity)
      calc _ ≤ R / √(2 ^ q.1) * (3 / 2 * √(2 ^ q.1)) := by
            rw [hz]
            exact mul_le_mul (hy _ _) h1 (Real.sqrt_nonneg _) (by positivity)
        _ = 3 / 2 * R := by field_simp
    · have hz : z k = s := dite_eq_right h
      rw [hz, sub_self, norm_zero, zero_mul]
      positivity
  · rintro ⟨q, -, hq⟩
    have : 0 < 2 ^ 2 ^ q.1 := by positivity
    omega
  · have h : ∃ q : ℕ × ℕ, q.2 < 2 ^ 2 ^ q.1 ∧ 2 ^ 2 ^ n + i = 2 ^ 2 ^ q.1 + q.2 := ⟨(n, i), hi, rfl⟩
    have hz : z (2 ^ 2 ^ n + i) = y h.choose.1 h.choose.2 := dite_eq_left h
    obtain ⟨h1, h2⟩ := Nat.two_pow_two_pow_add_inj hi h.choose_spec.1 h.choose_spec.2
    rw [hz, ← h1, ← h2]

/-- The links of admissible partitions: the link at the level `n` depends only on the piece at
this level, and the links of a point have a small weighted sum. -/
private lemma exists_links [Nonempty T] {p : ℕ → T → ℕ}
    (hpr : ∀ n s t, p (n + 1) s = p (n + 1) t → p n s = p n t) {M : ℝ≥0}
    (hpM : ∀ t, ∑' n, (NNReal.sqrt (2 ^ n) : ℝ≥0∞) * ediam {s | p n s = p n t} ≤ M)
    {x : T → E} (hx : LipschitzWith 1 x) {s : E} (hs : ∀ t, ‖x t - s‖ ≤ M) :
    ∃ d : ℕ → ℕ → E, ∀ t N, ∑ n ∈ range (N + 1), √(2 ^ n) * ‖d n (p n t)‖ ≤ 3 * M ∧
      ‖s + ∑ n ∈ range (N + 1), d n (p n t) - x t‖ ≤ M / √(2 ^ N) := by
  let rep (n : ℕ) : ℕ → T := Function.invFun (p n)
  have hrep (n : ℕ) (t : T) : p n (rep n (p n t)) = p n t := Function.invFun_eq ⟨t, rfl⟩
  let d : ℕ → ℕ → E := fun n i => match n with
    | 0 => x (rep 0 i) - s
    | n + 1 => x (rep (n + 1) i) - x (rep n (p n (rep (n + 1) i)))
  have hsum (t : T) (N : ℕ) : s + ∑ n ∈ range (N + 1), d n (p n t) = x (rep N (p N t)) := by
    induction N with
    | zero => simp [d]
    | succ N ih =>
      rw [Finset.sum_range_succ, ← add_assoc, ih]
      simp only [d, hpr N _ _ (hrep (N + 1) t)]
      abel
  -- Two points of the piece of `t` at the level `n` are close.
  have hle (t : T) (n : ℕ) : (NNReal.sqrt (2 ^ n) : ℝ≥0∞) * ediam {s | p n s = p n t} ≤ M :=
    (le_tsum _ n).trans (hpM t)
  have hfin (t : T) (n : ℕ) : ediam {s | p n s = p n t} ≠ ∞ := by
    refine ne_top_of_le_ne_top ENNReal.coe_ne_top (le_trans ?_ (hle t n))
    refine le_mul_of_one_le_left' (ENNReal.one_le_coe_iff.2 ?_)
    exact NNReal.one_le_sqrt.2 (one_le_pow₀ one_le_two)
  set Δ : T → ℕ → ℝ := fun t n => (ediam {s | p n s = p n t}).toReal with hΔ
  have hdist (t : T) (n : ℕ) {a b : T} (ha : p n a = p n t) (hb : p n b = p n t) :
      ‖x a - x b‖ ≤ Δ t n := by
    rw [← dist_eq_norm]
    refine (hx.dist_le_mul a b).trans ?_
    rw [NNReal.coe_one, one_mul, dist_edist]
    exact ENNReal.toReal_mono (hfin t n) (edist_le_ediam_of_mem ha hb)
  have hΔsum (t : T) (N : ℕ) : ∑ n ∈ range N, √(2 ^ n) * Δ t n ≤ M := by
    have h1 := ENNReal.toReal_mono ENNReal.coe_ne_top
      ((sum_le_tsum (Finset.range N)).trans (hpM t))
    rw [ENNReal.toReal_sum fun n _ => ENNReal.mul_ne_top ENNReal.coe_ne_top (hfin t n)] at h1
    simpa [ENNReal.toReal_mul] using h1
  refine ⟨d, fun t N => ⟨?_, ?_⟩⟩
  · rw [Finset.sum_range_succ']
    have h0 : √(2 ^ 0) * ‖d 0 (p 0 t)‖ ≤ M := by simpa [d] using hs (rep 0 (p 0 t))
    have h1 : ∑ n ∈ range N, √(2 ^ (n + 1)) * ‖d (n + 1) (p (n + 1) t)‖ ≤
        2 * ∑ n ∈ range N, √(2 ^ n) * Δ t n := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun n _ => ?_
      have h2 := Real.sqrt_two_pow_succ_le n
      have h3 := hpr n _ _ (hrep (n + 1) t)
      have h4 : ‖d (n + 1) (p (n + 1) t)‖ ≤ Δ t n := hdist t n h3 (by rw [hrep, h3])
      rw [← mul_assoc]
      exact mul_le_mul h2 h4 (norm_nonneg _) (by positivity)
    linarith [hΔsum t N]
  · rw [hsum]
    refine (hdist t N (hrep N t) rfl).trans ?_
    rw [le_div_iff₀ (Real.sqrt_pos.2 (by positivity)), mul_comm]
    have h1 := ENNReal.toReal_mono ENNReal.coe_ne_top (hle t N)
    simpa [ENNReal.toReal_mul] using h1

variable [NormedSpace ℝ E]

/-- **Convex hulls from admissible partitions.** Let `p n` be finer and finer partitions into at
most `2 ^ 2 ^ n` pieces, with `∑ n, √(2 ^ n) diam (A n t) ≤ M` for the pieces `A n t` of `t`. Then
the range of a map `x` which does not increase distances, and stays within `M` of `s`, is contained
in the closed convex hull of a sequence which converges to `s` at the rate `5 M / √(log (k + 2))`.
-/
theorem exists_range_subset_closure_convexHull {p : ℕ → T → ℕ} (hp : ∀ n t, p n t < 2 ^ 2 ^ n)
    (hpr : ∀ n s t, p (n + 1) s = p (n + 1) t → p n s = p n t) {M : ℝ≥0}
    (hpM : ∀ t, ∑' n, (NNReal.sqrt (2 ^ n) : ℝ≥0∞) * ediam {s | p n s = p n t} ≤ M)
    {x : T → E} (hx : LipschitzWith 1 x) {s : E} (hs : ∀ t, ‖x t - s‖ ≤ M) :
    ∃ z : ℕ → E, (∀ k, ‖z k - s‖ * √(Real.log ((k + 2 : ℕ) : ℝ)) ≤ 5 * M) ∧
      Set.range x ⊆ closure (convexHull ℝ (Set.range z)) := by
  rcases isEmpty_or_nonempty T with hT | hT
  · exact ⟨fun _ => s, fun k => by simp, by simp⟩
  rcases eq_zero_or_pos M with rfl | hM
  · refine ⟨fun _ => s, fun k => by simp, ?_⟩
    rintro _ ⟨t, rfl⟩
    have h : x t = s := by simpa [sub_eq_zero] using hs t
    rw [h]
    exact subset_closure (subset_convexHull ℝ _ ⟨0, rfl⟩)
  have hM' : (0 : ℝ) < M := hM
  obtain ⟨d, hd⟩ := exists_links hpr hpM hx hs
  have ha (n : ℕ) : 0 < √((2 : ℝ) ^ n) := Real.sqrt_pos.2 (by positivity)
  set R : ℝ := 3 * M with hR
  have hR0 : 0 < R := by positivity
  let y (n i : ℕ) : E := s + (R / √(2 ^ n)) • (‖d n i‖⁻¹ • d n i)
  have hy (n i : ℕ) : ‖y n i - s‖ ≤ R / √(2 ^ n) := by
    simp only [y, add_sub_cancel_left]
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    refine mul_le_of_le_one_right (by positivity) ?_
    rw [norm_smul, norm_inv, norm_norm]
    exact inv_mul_le_one
  obtain ⟨z, hz, hsz, hyz⟩ := exists_seq_of_levels hR0.le hy
  refine ⟨z, fun k => (hz k).trans (by rw [hR]; linarith), ?_⟩
  rintro _ ⟨t, rfl⟩
  have hlim : Tendsto (fun N => s + ∑ n ∈ range (N + 1), d n (p n t)) atTop (𝓝 (x t)) := by
    refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _)
      (fun N => (hd t N).2) ?_)
    exact (Real.tendsto_sqrt_atTop.comp
      (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)).const_div_atTop (M : ℝ)
  refine mem_closure_of_tendsto hlim (.of_forall fun N => ?_)
  have hterm (n : ℕ) : d n (p n t) = (√(2 ^ n) * ‖d n (p n t)‖ / R) • (y n (p n t) - s) := by
    simp only [y, add_sub_cancel_left, smul_smul]
    rcases eq_or_ne (d n (p n t)) 0 with h0 | h0
    · simp [h0]
    have h1 : ‖d n (p n t)‖ ≠ 0 := norm_ne_zero_iff.2 h0
    have h2 := (ha n).ne'
    have h3 : √(2 ^ n) * ‖d n (p n t)‖ / R * (R / √(2 ^ n) * ‖d n (p n t)‖⁻¹) = 1 := by
      field_simp
    rw [h3, one_smul]
  rw [Finset.sum_congr rfl fun n _ => hterm n]
  refine (convex_convexHull ℝ _).add_sum_smul_sub_mem (subset_convexHull ℝ _ hsz) _
    (fun n _ => by positivity) ?_ fun n _ => subset_convexHull ℝ _ (hyz n _ (hp n t))
  rw [← Finset.sum_div, div_le_one hR0]
  exact (hd t N).1

end Metric

end
