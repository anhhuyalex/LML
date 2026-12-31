/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Topology.MetricSpace.PartitioningScheme
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.MetricSpace.CoveringNumbers
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.SqrtENNRealLog
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Order.SuccPred.IntervalSucc
import TauCeti.Topology.MetricSpace.CoveringNumbers

/-!
# The chaining functional and local covering numbers

The entropy integral `∫ √(log N(T, ε)) dε` uses covers of the whole space at every scale. In a
sequence of finer and finer partitions, the parts at the scale `ε` have a diameter of order `ε`, so
only the covering numbers `N(B(t, c ε), ε)` of balls of a slightly larger radius matter, and the
supremum over the points `t` can be taken outside of the integral:

`γ_α(T) ≤ C sup_t ∫ √(log N(B(t, c ε), ε)) dε`.

This improves the bound of the chaining functional by the entropy integral.

## Main results

* `Metric.exists_label_of_externalCoveringNumber_ne_top`: a labelling of a set by a cover.
* `Metric.chainingFunctional_le_tsum_add_iSup_tsum_externalCoveringNumber`: the bound of the
  chaining functional by the covering numbers at the geometric scales.
* `Metric.chainingFunctional_le_iSup_lintegral_externalCoveringNumber_closedBall`: the bound of the
  chaining functional by the local entropy integral.
* `Metric.chainingFunctional_le_lintegral_externalCoveringNumber`: the bound by the entropy
  integral.

## References

* R. van Handel, *Probability in High Dimension*, version of December 2016, Problems 6.7(a) and
  6.8.
-/

open MeasureTheory Set
open scoped ENNReal NNReal

public section

namespace Metric

/-- The square root of the logarithm of an extended nonnegative number. -/
local notation "sqrtLog(" x ")" => EReal.toENNReal (ENNReal.log x) ^ (2⁻¹ : ℝ)

variable {T : Type*} [PseudoMetricSpace T]

/-- A set `A` with a finite covering number at the scale `ε` can be labelled by numbers less than
the covering number so that points with the same label are at distance at most `2 ε`. -/
theorem exists_label_of_externalCoveringNumber_ne_top {ε : ℝ≥0} {A : Set T}
    (hA : externalCoveringNumber ε A ≠ ⊤) : ∃ f : T → ℕ,
      (∀ s ∈ A, ∀ t ∈ A, f s = f t → dist s t ≤ 2 * ε) ∧
      ∀ s ∈ A, ((f s + 1 : ℕ) : ℕ∞) ≤ externalCoveringNumber ε A := by
  classical
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 hA
  obtain ⟨C, hCn, hC⟩ := externalCoveringNumber_le_natCast_iff.1 hn.ge
  have h (s : T) : ∃ p : T, s ∈ A → p ∈ C ∧ dist s p ≤ ε := by
    by_cases hs : s ∈ A
    · obtain ⟨p, hp, hsp⟩ := hC hs
      exact ⟨p, fun _ => ⟨hp, edist_le_coe.1 hsp⟩⟩
    · exact ⟨s, fun h => absurd h hs⟩
  choose p hp using h
  let f (s : T) : ℕ := if hs : p s ∈ C then C.equivFin ⟨p s, hs⟩ else 0
  have hf (s : T) (hs : s ∈ A) : f s = C.equivFin ⟨p s, (hp s hs).1⟩ :=
    dite_eq_left (hp s hs).1
  refine ⟨f, fun s hs t ht hst => ?_, fun s hs => ?_⟩
  · rw [hf s hs, hf t ht] at hst
    have h1 : p s = p t := congrArg Subtype.val (C.equivFin.injective (Fin.ext hst))
    have h2 := (hp s hs).2
    rw [h1] at h2
    linarith [dist_triangle_right s t (p t), (hp t ht).2]
  · rw [← hn, hf s hs]
    exact_mod_cast (Nat.succ_le_of_lt (C.equivFin ⟨p s, (hp s hs).1⟩).isLt).trans hCn

/-- **Partitions from covers at the geometric scales.** Let `T` have diameter at most `2 r`, and let
every ball of radius `2 r α ^ n` have a finite covering number at the scale `r α ^ (n + 1)`. Then
there are labels `ℓ n t` below these covering numbers such that points whose labels agree up to the
level `n` are at distance at most `2 r α ^ n`. -/
theorem exists_labels_of_externalCoveringNumber_closedBall_ne_top {α r : ℝ≥0}
    (hdiam : ∀ s t : T, nnDist s t ≤ 2 * r)
    (hfin : ∀ n (t : T), externalCoveringNumber (r * α ^ (n + 1))
      (closedBall t ((2 * (r * α ^ n) : ℝ≥0) : ℝ)) ≠ ⊤) :
    ∃ ℓ : ℕ → T → ℕ, (∀ n s t, (∀ m < n, ℓ m s = ℓ m t) → nnDist s t ≤ 2 * (r * α ^ n)) ∧
      ∀ n t, ((ℓ n t + 1 : ℕ) : ℕ∞) ≤ externalCoveringNumber (r * α ^ (n + 1))
        (closedBall t ((2 * (r * α ^ n) : ℝ≥0) : ℝ)) := by
  obtain ⟨ℓ, hℓ⟩ := exists_labels_of_forall_exists (T := T)
    (Q := fun n A f => externalCoveringNumber (r * α ^ (n + 1)) A ≠ ⊤ →
      (∀ s ∈ A, ∀ t ∈ A, f s = f t → dist s t ≤ 2 * (r * α ^ (n + 1) : ℝ≥0)) ∧
      ∀ s ∈ A, ((f s + 1 : ℕ) : ℕ∞) ≤ externalCoveringNumber (r * α ^ (n + 1)) A) fun n A => by
    by_cases hA : externalCoveringNumber (r * α ^ (n + 1)) A = ⊤
    · exact ⟨fun _ => 0, fun h => absurd hA h⟩
    · obtain ⟨f, hf⟩ := exists_label_of_externalCoveringNumber_ne_top hA
      exact ⟨f, fun _ => hf⟩
  have hsub {n : ℕ} (hn : ∀ s t, (∀ m < n, ℓ m s = ℓ m t) → nnDist s t ≤ 2 * (r * α ^ n))
      (t : T) : externalCoveringNumber (r * α ^ (n + 1)) {s | ∀ m < n, ℓ m s = ℓ m t} ≤
        externalCoveringNumber (r * α ^ (n + 1)) (closedBall t ((2 * (r * α ^ n) : ℝ≥0) : ℝ)) :=
    externalCoveringNumber_mono_set fun s hs => NNReal.coe_le_coe.2 (hn s t hs)
  have hdist (n : ℕ) (s t : T) (hst : ∀ m < n, ℓ m s = ℓ m t) : nnDist s t ≤ 2 * (r * α ^ n) := by
    induction n generalizing s t with
    | zero => simpa using hdiam s t
    | succ n ih =>
      obtain ⟨f, hf, hℓf⟩ := hℓ n t
      have hs (m : ℕ) (hm : m < n) : ℓ m s = ℓ m t := hst m (hm.trans n.lt_succ_self)
      refine NNReal.coe_le_coe.1 ((hf (ne_top_of_le_ne_top (hfin n t) (hsub ih t))).1 s hs t
        (fun _ _ => rfl) ?_)
      rw [← hℓf s hs, ← hℓf t fun _ _ => rfl, hst n n.lt_succ_self]
  refine ⟨ℓ, hdist, fun n t => ?_⟩
  obtain ⟨f, hf, hℓf⟩ := hℓ n t
  rw [hℓf t fun _ _ => rfl]
  exact ((hf (ne_top_of_le_ne_top (hfin n t) (hsub (hdist n) t))).2 t fun _ _ => rfl).trans
    (hsub (hdist n) t)

/-- **The chaining functional and covering numbers at the geometric scales.** If `T` has diameter at
most `2 r`, then `γ_α(T)` is at most
`∑ r α ^ n + sup_t ∑ r α ^ n √(log N(B(t, 2 r α ^ n), r α ^ (n + 1)))`. -/
theorem chainingFunctional_le_tsum_add_iSup_tsum_externalCoveringNumber {α r : ℝ≥0} (hα : 0 < α)
    (hdiam : ∀ s t : T, nnDist s t ≤ 2 * r) :
    chainingFunctional α T ≤ ∑' n : ℕ, ((r * α ^ n : ℝ≥0) : ℝ≥0∞) +
      ⨆ t : T, ∑' n : ℕ, ((r * α ^ n : ℝ≥0) : ℝ≥0∞) *
        sqrtLog((externalCoveringNumber (r * α ^ (n + 1))
          (closedBall t ((2 * (r * α ^ n) : ℝ≥0) : ℝ)) : ℕ∞)) := by
  rcases eq_zero_or_pos r with rfl | hr0
  · rw [chainingFunctional_def]
    refine (iInf₂_le_of_le 0 (fun _ _ => 0) (iInf_le _ fun n s t _ => ?_)).trans (by simp)
    simpa using hdiam s t
  set M : ℕ → T → ℕ∞ := fun n t =>
    externalCoveringNumber (r * α ^ (n + 1)) (closedBall t ((2 * (r * α ^ n) : ℝ≥0) : ℝ)) with hM
  by_cases hMfin : ∀ n t, M n t ≠ ⊤
  · obtain ⟨ℓ, hdist, hℓ⟩ := exists_labels_of_externalCoveringNumber_closedBall_ne_top hdiam hMfin
    rw [chainingFunctional_def]
    refine iInf₂_le_of_le r ℓ (iInf_le_of_le hdist (iSup_le fun t => ?_))
    refine le_trans ?_ (add_le_add_right (le_iSup (fun t => ∑' n : ℕ,
      ((r * α ^ n : ℝ≥0) : ℝ≥0∞) * sqrtLog((M n t : ℕ∞))) t) _)
    rw [← tsum_add]
    refine tsum_le_tsum fun n => ?_
    rw [← mul_one_add]
    gcongr
    refine ENNReal.ofReal_add_le.trans ?_
    rw [ENNReal.ofReal_one, ← ENNReal.sqrt_log_natCast (Nat.succ_pos _)]
    exact add_le_add le_rfl (ENNReal.monotone_sqrt_log
      (by simpa only [ENat.toENNReal_coe] using ENat.toENNReal_mono (hℓ n t)))
  · push Not at hMfin
    obtain ⟨n, t, htop⟩ := hMfin
    refine le_top.trans_eq (Eq.symm (top_le_iff.1 (le_trans (le_of_eq ?_) (le_add_left
      ((le_tsum _ n).trans (le_iSup (fun t => ∑' n : ℕ,
        ((r * α ^ n : ℝ≥0) : ℝ≥0∞) * sqrtLog((M n t : ℕ∞))) t))))))
    have h3 : r * α ^ n ≠ 0 := by positivity
    rw [htop, ENat.toENNReal_top, ENNReal.sqrt_log_top, ENNReal.mul_top (by exact_mod_cast h3)]

/-- The local entropy integral at `t`, with balls of radius `c ε`. -/
local notation "localEntropy(" c ", " t ")" => ∫⁻ ε in Ioi (0 : ℝ),
  sqrtLog((externalCoveringNumber ε.toNNReal (closedBall t (c * ε)) : ℕ∞))

/-- If two points are at distance `d`, then the local entropy integral is at least `d / 4`. -/
private lemma dist_le_four_mul_localEntropy {c : ℝ} (hc : 8 ≤ c) (s t : T) :
    ENNReal.ofReal (dist s t) ≤ 4 * localEntropy(c, t) := by
  set d := dist s t with hd
  have h1 : ENNReal.ofReal (4 / 5) * ENNReal.ofReal (d / 2 - d / 8) ≤ localEntropy(c, t) := by
    rw [← Real.volume_Ioo, ← setLIntegral_const]
    refine (setLIntegral_mono' measurableSet_Ioo fun ε hε => ?_).trans
      (lintegral_mono_set fun ε hε => (div_nonneg dist_nonneg (by norm_num)).trans_lt hε.1)
    have hd0 : 0 ≤ d := dist_nonneg
    have hε0 : 0 < ε := (by positivity : 0 ≤ d / 8).trans_lt hε.1
    have h2 : (2 : ℕ∞) ≤ externalCoveringNumber ε.toNNReal (closedBall t (c * ε)) := by
      by_contra! hcon
      have h3 : externalCoveringNumber ε.toNNReal (closedBall t (c * ε)) ≤ (1 : ℕ) :=
        ENat.lt_add_one_iff (by simp) |>.1 (by simpa [one_add_one_eq_two] using hcon)
      obtain ⟨C, hC1, hC⟩ := externalCoveringNumber_le_natCast_iff.1 h3
      have hmem : s ∈ closedBall t (c * ε) := by
        rw [mem_closedBall, ← hd]
        nlinarith [hε.1]
      obtain ⟨p, hp, hsp⟩ := hC hmem
      obtain ⟨q, hq, htq⟩ := hC (mem_closedBall_self (by positivity) : t ∈ closedBall t (c * ε))
      have h4 := edist_le_coe.1 hsp
      have h5 := edist_le_coe.1 htq
      rw [Finset.card_le_one.1 hC1 p hp q hq] at h4
      rw [← NNReal.coe_le_coe, coe_nnDist, Real.coe_toNNReal _ hε0.le] at h4 h5
      linarith [dist_triangle_right s t q, hε.2]
    refine le_trans ?_ (ENNReal.monotone_sqrt_log (ENat.toENNReal_mono h2))
    have h3 := ENNReal.sqrt_log_natCast (n := 2) two_pos
    push_cast at h3 ⊢
    rw [h3]
    refine ENNReal.ofReal_le_ofReal (Real.le_sqrt_of_sq_le ?_)
    linarith [Real.log_two_gt_d9]
  refine le_trans ?_ (mul_le_mul_right h1 4)
  rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_ofNat 4,
    ← ENNReal.ofReal_mul (by norm_num)]
  exact ENNReal.ofReal_le_ofReal (by linarith [(dist_nonneg : 0 ≤ d)])

/-- The local covering numbers at the geometric scales `r α ^ n` are controlled by the local entropy
integral. -/
private lemma tsum_mul_sqrtLog_le_localEntropy {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1) {c : ℝ}
    (hc : 2 ≤ c * α ^ 2) (r : ℝ≥0) (t : T) :
    (α * (1 - α) : ℝ≥0) * ∑' n : ℕ, ((r * α ^ n : ℝ≥0) : ℝ≥0∞) *
      sqrtLog((externalCoveringNumber (r * α ^ (n + 1))
        (closedBall t ((2 * (r * α ^ n) : ℝ≥0) : ℝ)) : ℕ∞)) ≤
        localEntropy(c, t) := by
  have hα' : (0 : ℝ) < α := hα
  set ρ : ℕ → ℝ := fun n => r * α ^ n with hρ
  have hanti : Antitone ρ := fun a b hab =>
    mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hα'.le hα1.le hab) r.coe_nonneg
  have hd := hanti.pairwise_disjoint_on_Ioc_succ
  have hsub : ⋃ n, Ioc (ρ (n + 2)) (ρ (n + 1)) ⊆ Ioi 0 :=
    iUnion_subset fun n x hx => (by positivity : 0 ≤ ρ (n + 2)).trans_lt hx.1
  refine le_trans ?_ (lintegral_mono_set hsub)
  have hd' : Pairwise (Function.onFun Disjoint fun n => Ioc (ρ (n + 2)) (ρ (n + 1))) :=
    fun m n hmn => hd (i := m + 1) (j := n + 1) fun h => hmn (Nat.succ_injective h)
  rw [lintegral_iUnion (fun _ => measurableSet_Ioc) hd', ← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun n => ?_
  have hvol : volume (Ioc (ρ (n + 2)) (ρ (n + 1))) =
      (α * (1 - α) : ℝ≥0) * ((r * α ^ n : ℝ≥0) : ℝ≥0∞) := by
    rw [Real.volume_Ioc, ← ENNReal.coe_mul, ← ENNReal.ofReal_coe_nnreal]
    congr 1
    push_cast [NNReal.coe_sub hα1.le]
    simp only [hρ]
    ring
  rw [← mul_assoc, ← hvol, mul_comm, ← setLIntegral_const]
  refine setLIntegral_mono' measurableSet_Ioc fun ε hε => ENNReal.monotone_sqrt_log
    (ENat.toENNReal_mono ((externalCoveringNumber_mono_set (closedBall_subset_closedBall ?_)).trans
      (externalCoveringNumber_anti ?_)))
  · push_cast
    have h1 : c * ρ (n + 2) ≤ c * ε := mul_le_mul_of_nonneg_left hε.1.le (by
      by_contra! hc0
      nlinarith [pow_pos hα' 2])
    refine le_trans ?_ h1
    calc 2 * (r * (α : ℝ) ^ n) ≤ c * α ^ 2 * (r * α ^ n) := by gcongr
      _ = _ := by simp only [hρ]; ring
  · exact Real.toNNReal_le_iff_le_coe.2 (by simpa [hρ] using hε.2)

/-- **The chaining functional and local covering numbers** (van Handel, Problem 6.8, the improved
bound): `γ_α(T) ≤ (2 + 1 / α) / (1 - α) * sup_t ∫ √(log N(B(t, c ε), ε)) dε`, if `c α² ≥ 2`. -/
theorem chainingFunctional_le_iSup_lintegral_externalCoveringNumber_closedBall {α : ℝ≥0}
    (hα : 0 < α) (hα2 : α ≤ 1 / 2) {c : ℝ} (hc : 2 ≤ c * α ^ 2) :
    chainingFunctional α T ≤ ENNReal.ofReal ((2 + 1 / α) / (1 - α)) *
      ⨆ t : T, ∫⁻ ε in Ioi (0 : ℝ),
        sqrtLog((externalCoveringNumber ε.toNNReal (closedBall t (c * ε)) : ℕ∞)) := by
  have hα' : (0 : ℝ) < α := hα
  have hα2' : (α : ℝ) ≤ 1 / 2 := by exact_mod_cast hα2
  have hα1 : α < 1 := hα2.trans_lt (by norm_num [div_lt_one])
  have hα1' : (0 : ℝ) < 1 - α := by linarith
  have hc8 : 8 ≤ c := by
    by_contra! hcon
    have h1 : (α : ℝ) ^ 2 ≤ (1 / 2) ^ 2 := pow_le_pow_left₀ hα'.le hα2' 2
    nlinarith [pow_pos hα' 2]
  set F := ⨆ t : T, localEntropy(c, t)
  rcases eq_or_ne F ∞ with htop | hfin
  · rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.2 (by positivity)).ne']
    exact le_top
  -- The space has diameter at most `2 r` for `r = 2 F`.
  set r : ℝ≥0 := 2 * F.toNNReal with hr
  have hrF : (r : ℝ≥0∞) = 2 * F := by rw [hr, ENNReal.coe_mul, ENNReal.coe_toNNReal hfin]; rfl
  have hdiam (s t : T) : nnDist s t ≤ 2 * r := by
    refine ENNReal.coe_le_coe.1 ?_
    rw [← eDist_nnDist, edist_dist, ENNReal.coe_mul, hrF]
    calc _ ≤ 4 * F := (dist_le_four_mul_localEntropy hc8 s t).trans
          (mul_le_mul_right (le_iSup (fun t : T => localEntropy(c, t)) t) 4)
      _ = _ := by rw [← mul_assoc]; norm_num
  have h1 : ∑' n : ℕ, ((r * α ^ n : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal (2 / (1 - α)) * F := by
    simp only [ENNReal.coe_mul, ENNReal.coe_pow, ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
    have h2 : (1 - (α : ℝ≥0∞))⁻¹ = ENNReal.ofReal (1 - (α : ℝ))⁻¹ := by
      rw [ENNReal.ofReal_inv_of_pos hα1', ENNReal.ofReal_sub _ hα'.le, ENNReal.ofReal_one,
        ENNReal.ofReal_coe_nnreal]
    rw [hrF, h2, div_eq_mul_inv]
    rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat, mul_right_comm]
  refine (chainingFunctional_le_tsum_add_iSup_tsum_externalCoveringNumber hα hdiam).trans ?_
  rw [h1]
  refine (add_le_add le_rfl (iSup_le (a := ENNReal.ofReal (1 / (α * (1 - α))) * F)
    fun t => ?_)).trans_eq ?_
  · have h3 : (0 : ℝ) < α * (1 - α) := by positivity
    have h4 : ((α * (1 - α) : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal (α * (1 - α)) := by
      rw [← ENNReal.ofReal_coe_nnreal, NNReal.coe_mul, NNReal.coe_sub hα1.le, NNReal.coe_one]
    have h5 := mul_le_mul_right ((tsum_mul_sqrtLog_le_localEntropy hα hα1 hc r t).trans
      (le_iSup (fun t : T => localEntropy(c, t)) t)) (ENNReal.ofReal (1 / (α * (1 - α))))
    rw [h4, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), one_div_mul_cancel h3.ne'] at h5
    rwa [ENNReal.ofReal_one, one_mul] at h5
  rw [← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 2
  field_simp

/-- **The chaining functional and covering numbers** (van Handel, Problem 6.8, the first bound):
`γ_α(T) ≤ (2 + 1 / α) / (1 - α) * ∫ √(log N(T, ε)) dε`. -/
theorem chainingFunctional_le_lintegral_externalCoveringNumber {α : ℝ≥0} (hα : 0 < α)
    (hα2 : α ≤ 1 / 2) : chainingFunctional α T ≤ ENNReal.ofReal ((2 + 1 / α) / (1 - α)) *
      ∫⁻ ε in Ioi (0 : ℝ), sqrtLog((externalCoveringNumber ε.toNNReal (univ : Set T) : ℕ∞)) := by
  have hα' : (0 : ℝ) < α := hα
  refine (chainingFunctional_le_iSup_lintegral_externalCoveringNumber_closedBall hα hα2
    (c := 2 / α ^ 2) (by field_simp; rfl)).trans (mul_le_mul_right (iSup_le fun t => ?_) _)
  exact lintegral_mono fun ε => ENNReal.monotone_sqrt_log
    (ENat.toENNReal_mono (externalCoveringNumber_mono_set (subset_univ _)))

end Metric

end
