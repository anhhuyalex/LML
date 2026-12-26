/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Topology.MetricSpace.PartitioningScheme
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.MetricSpace.CoveringNumbers
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.Instances.ENNReal.ENatENNReal
import TauCeti.Topology.MetricSpace.CoveringNumbers

/-!
# A lower bound by the entropy integral

Let `F` be a monotone functional of the subsets of a pseudometric space `T` with values in `[0, ∞]`
which satisfies the growth condition `Metric.HasSeparatedGrowthAt` of the partitioning scheme at
every scale. If `F` has the same value on all balls of the same radius, then

`∫ √(log N(T, ε)) dε ≤ C * F(T)`,

where `N(T, ε)` is the covering number. This is the metric part of Fernique's theorem on stationary
Gaussian processes, in which `F` is the expected supremum over a set. Without the assumption on
the balls the entropy integral has to be replaced by the smaller chaining functional.

The growth condition is applied to a separated set in the ball `B(x, ρ)` for the scale `α ρ`. It
bounds the covering number of `B(x, ρ)` by balls of radius `α ρ` by the difference between the
values of `F` on balls of radius `2 ρ` and `2 α ^ 3 ρ`. The sum over the scales telescopes, and the
submultiplicativity of the covering numbers at two scales replaces the balls by the whole space.

The square root of the logarithm of the covering number is written as in Dudley's entropy integral,
so it is `∞` if there is no finite cover.

## Main results

* `Metric.externalCoveringNumber_le_mul_iSup_closedEBall`: submultiplicativity of the covering
  numbers at two scales.
* `Metric.HasSeparatedGrowthAt.mul_sqrt_log_externalCoveringNumber_add_le`: the growth condition
  for covering numbers.
* `Metric.tsum_mul_sqrt_log_externalCoveringNumber_le` and
  `Metric.lintegral_sqrt_log_externalCoveringNumber_le`: the lower bounds of `F(T)` by the entropy
  sum and by the entropy integral.

## References

* R. van Handel, *Probability in High Dimension*, lecture notes, Princeton University, 2016,
  proof of Theorem 6.16.
* X. Fernique, *Régularité des trajectoires des fonctions aléatoires gaussiennes*, Lecture Notes
  in Mathematics 480, Springer, 1975, 1–96.
-/

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

public section

namespace Metric

/-- **Covering numbers at two scales.** If `A` is covered by `N` balls of radius `ε`, and every ball
of radius `ε` is covered by `M` balls of radius `δ`, then `A` is covered by `N * M` balls of radius
`δ`. -/
theorem externalCoveringNumber_le_mul_iSup_closedEBall {X : Type*} [PseudoEMetricSpace X]
    (ε δ : ℝ≥0) (A : Set X) : externalCoveringNumber δ A ≤
      externalCoveringNumber ε A * ⨆ x : X, externalCoveringNumber δ (closedEBall x ε) := by
  classical
  obtain rfl | ⟨x₀, hx₀⟩ := A.eq_empty_or_nonempty
  · simp
  have hN : externalCoveringNumber ε A ≠ 0 := by simpa using ⟨x₀, hx₀⟩
  have hM : ⨆ x : X, externalCoveringNumber δ (closedEBall x ε) ≠ 0 := by
    refine (lt_of_lt_of_le ?_ (le_iSup _ x₀)).ne'
    exact externalCoveringNumber_pos_iff.2 ⟨x₀, mem_closedEBall_self⟩
  rcases eq_or_ne (externalCoveringNumber ε A) ⊤ with h | hNtop
  · rw [h, ENat.top_mul hM]
    exact le_top
  rcases eq_or_ne (⨆ x : X, externalCoveringNumber δ (closedEBall x ε)) ⊤ with h | hMtop
  · rw [h, ENat.mul_top hN]
    exact le_top
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 hNtop
  obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.1 hMtop
  obtain ⟨C, hCn, hC⟩ := externalCoveringNumber_le_natCast_iff.1 hn.ge
  have h (x : X) := externalCoveringNumber_le_natCast_iff.1
    ((le_iSup (fun x => externalCoveringNumber δ (closedEBall x ε)) x).trans hm.ge)
  choose D hDm hD using h
  rw [← hn, ← hm, ← Nat.cast_mul]
  refine externalCoveringNumber_le_natCast_iff.2 ⟨C.biUnion D,
    (Finset.card_biUnion_le_card_mul _ _ _ fun x _ => hDm x).trans (Nat.mul_le_mul_right m hCn),
    fun y hy => ?_⟩
  obtain ⟨x, hx, hxy⟩ := hC hy
  obtain ⟨z, hz, hyz⟩ := hD x hxy
  exact ⟨z, Finset.mem_coe.2 (Finset.mem_biUnion.2 ⟨x, hx, hz⟩), hyz⟩

/-- The square root of the logarithm of an extended nonnegative number. -/
local notation "sqrtLog(" x ")" => EReal.toENNReal (ENNReal.log x) ^ (2⁻¹ : ℝ)

private lemma monotone_sqrtLog : Monotone fun x : ℝ≥0∞ => sqrtLog(x) := fun _ _ h =>
  ENNReal.rpow_le_rpow (EReal.toENNReal_le_toENNReal (ENNReal.log_le_log h)) (by norm_num)

private lemma sqrtLog_iSup {ι : Type*} (f : ι → ℕ∞) :
    sqrtLog((⨆ i, f i : ℕ∞)) = ⨆ i, sqrtLog((f i : ℕ∞)) := by
  have hc : Continuous fun x : ℝ≥0∞ => sqrtLog(x) := ENNReal.continuous_rpow_const.comp
    (EReal.continuous_toENNReal.comp ENNReal.continuous_log)
  rw [ENat.toENNReal_iSup]
  exact Monotone.map_iSup_of_continuousAt hc.continuousAt monotone_sqrtLog
    (by simp [ENNReal.zero_rpow_of_pos])

private lemma sqrtLog_mul_le (x y : ℝ≥0∞) : sqrtLog(x * y) ≤ sqrtLog(x) + sqrtLog(y) := by
  rw [ENNReal.log_mul_add]
  exact (ENNReal.rpow_le_rpow EReal.toENNReal_add_le (by norm_num)).trans
    (ENNReal.rpow_add_le_add_rpow _ _ (by norm_num) (by norm_num))

private lemma sqrtLog_natCast {n : ℕ} (hn : 0 < n) :
    sqrtLog((n : ℝ≥0∞)) = ENNReal.ofReal √(Real.log n) := by
  have h : (0 : ℝ) ≤ Real.log n := Real.log_natCast_nonneg n
  have hlog : ENNReal.log (n : ℝ≥0∞) = (Real.log n : ℝ) := by
    rw [← ENNReal.ofReal_natCast, ENNReal.log_ofReal_of_pos (by exact_mod_cast hn)]
  rw [hlog, EReal.real_coe_toENNReal, ENNReal.ofReal_rpow_of_nonneg h (by norm_num)]
  simp only [Real.sqrt_eq_rpow, one_div]

variable {T : Type*} [PseudoMetricSpace T] {F : Set T → ℝ≥0∞} {c : ℝ} {α : ℝ≥0}

/-- The growth condition with covering numbers instead of separated sets: if `B ⊆ A` is nonempty and
`F` is at least `b` on every ball of radius `a ε` about a point of `B`, then
`F A ≥ c ε √(log N(B, ε)) + b`. -/
theorem HasSeparatedGrowthAt.mul_sqrt_log_externalCoveringNumber_add_le {a : ℝ} {ε : ℝ≥0}
    (h : HasSeparatedGrowthAt F c a ε) (hc : 0 < c) (hε : 0 < ε) {A B : Set T} (hBA : B ⊆ A)
    (hB : B.Nonempty) {b : ℝ≥0∞} (hb : ∀ s ∈ B, b ≤ F (A ∩ closedBall s (a * ε))) :
    ENNReal.ofReal (c * ε) * sqrtLog((externalCoveringNumber ε B : ℕ∞)) + b ≤ F A := by
  have hstep (N : Finset T) (hN : N.Nonempty) (hNB : (N : Set T) ⊆ B)
      (hsep : IsSeparated ε (N : Set T)) :
      ENNReal.ofReal (c * ε * √(Real.log N.card)) + b ≤ F A := by
    refine h A N hN (hNB.trans hBA) (fun s hs t ht hst => ?_) b fun s hs => hb s (hNB hs)
    have h1 : (ε : ℝ≥0∞) < edist s t := hsep hs ht hst
    rw [eDist_nnDist, ENNReal.coe_lt_coe] at h1
    exact_mod_cast h1
  rcases eq_or_ne (F A) ∞ with hF | hF
  · simp [hF]
  have hcε : 0 < c * ε := by positivity
  set m : ℕ := ⌈Real.exp (((F A).toReal / (c * ε)) ^ 2)⌉₊ with hm
  have hpack : packingNumber ε B ≠ ⊤ := by
    have h1 : (packingNumber ε B : ℝ≥0∞) ≤ m := by
      refine TauCeti.packingNumber_le_of_forall_finset_card_le (by simp) fun N hNB hsep => ?_
      rcases N.eq_empty_or_nonempty with rfl | hN
      · simp
      have h2 := (ENNReal.ofReal_le_iff_le_toReal hF).1
        (le_self_add.trans (hstep N hN hNB hsep))
      rw [mul_comm, ← le_div_iff₀ hcε, Real.sqrt_le_left (by positivity),
        Real.log_le_iff_le_exp (by exact_mod_cast hN.card_pos)] at h2
      exact_mod_cast h2.trans (Nat.le_ceil _)
    rintro h2
    simp [h2] at h1
  obtain ⟨N, hNB, hcov, hsep, -⟩ :=
    TauCeti.exists_finset_isCover_isSeparated_card_eq_packingNumber hpack
  have hN : N.Nonempty := by
    obtain ⟨x, hx⟩ := hB
    obtain ⟨y, hy, -⟩ := hcov hx
    exact ⟨y, hy⟩
  refine le_trans ?_ (hstep N hN hNB hsep)
  rw [ENNReal.ofReal_mul hcε.le, ← sqrtLog_natCast hN.card_pos]
  refine add_le_add_left (mul_le_mul_right (monotone_sqrtLog ?_) _) b
  have h3 := hcov.externalCoveringNumber_le_encard
  rw [Set.encard_coe_eq_coe_finsetCard] at h3
  exact_mod_cast h3

/-- Discrete Fernique bound: the first `N` scales. -/
private lemma sum_mul_sqrtLog_le {e s f : ℕ → ℝ≥0∞} {ρ : ℕ → ℝ≥0} {C D K : ℝ≥0∞}
    (hρ : ∀ n, ρ (n + 1) = α * ρ n) (hK : 1 + α * K ≤ K) (he : ∀ n, e (n + 1) ≤ e n + s n)
    (h0 : C * ρ 0 * e 0 ≤ D) (hf : ∀ n, f n ≤ D)
    (hs : ∀ n, C * ρ (n + 1) * s n + f (n + 3) ≤ f n) (N : ℕ) :
    C * ∑ n ∈ Finset.range N, ρ n * e n ≤ K * (4 * D) := by
  have h1 (N : ℕ) : ∑ n ∈ Finset.range N, C * ρ (n + 1) * s n + (f N + f (N + 1) + f (N + 2)) ≤
      3 * D := by
    induction N with
    | zero =>
      calc _ ≤ 0 + (D + D + D) := by
            rw [Finset.sum_range_zero]
            gcongr <;> exact hf _
        _ = 3 * D := by ring
    | succ N ih =>
      refine le_trans ?_ ih
      calc _ = ∑ n ∈ Finset.range N, C * ρ (n + 1) * s n +
            ((C * ρ (N + 1) * s N + f (N + 3)) + f (N + 1) + f (N + 2)) := by
            rw [Finset.sum_range_succ]
            ring
        _ ≤ _ := by gcongr; exact hs N
  induction N with
  | zero => simp
  | succ N ih =>
    calc _ = C * ρ 0 * e 0 + ∑ n ∈ Finset.range N, C * ρ (n + 1) * e (n + 1) := by
          rw [Finset.sum_range_succ', mul_add, Finset.mul_sum, add_comm]
          simp only [mul_assoc]
      _ ≤ D + ∑ n ∈ Finset.range N, C * ρ (n + 1) * (e n + s n) := by
          gcongr
          exact he _
      _ = D + (α * (C * ∑ n ∈ Finset.range N, ρ n * e n) +
            ∑ n ∈ Finset.range N, C * ρ (n + 1) * s n) := by
          simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum, hρ, ENNReal.coe_mul]
          congr 2
          exact Finset.sum_congr rfl fun n _ => by ring
      _ ≤ D + (α * (K * (4 * D)) + 3 * D) := by
          gcongr
          exact le_self_add.trans (h1 N)
      _ = (1 + α * K) * (4 * D) := by ring
      _ ≤ _ := by gcongr

/-- The growth condition between the balls of radius `2 ρ n` and `2 ρ (n + 3)`. -/
private lemma growth_step (hF : Monotone F) (hc : 0 < c) (hα : 0 < α) (hα2 : α ≤ 1 / 2)
    (h : ∀ ε : ℝ, 0 < ε → HasSeparatedGrowthAt F c α ε)
    (hball : ∀ s t r, F (closedBall s r) = F (closedBall t r)) (t₀ : T) {ρ : ℕ → ℝ≥0}
    (hρ0 : ∀ n, 0 < ρ n) (hρs : ∀ n, ρ (n + 1) = α * ρ n) (n : ℕ) :
    ENNReal.ofReal c * ρ (n + 1) *
        sqrtLog((⨆ x : T, externalCoveringNumber (ρ (n + 1)) (closedEBall x (ρ n)) : ℕ∞)) +
      F (closedBall t₀ (2 * ρ (n + 3))) ≤ F (closedBall t₀ (2 * ρ n)) := by
  have hα' : (α : ℝ) ≤ 1 / 2 := by exact_mod_cast hα2
  have h1 : ((ρ (n + 1) : ℝ≥0) : ℝ) = α * ρ n := by rw [hρs, NNReal.coe_mul]
  have h3 : ((ρ (n + 3) : ℝ≥0) : ℝ) = α * (α * ρ (n + 1)) := by
    rw [hρs, hρs, NNReal.coe_mul, NNReal.coe_mul]
  have hpos : (0 : ℝ) < ρ n := hρ0 n
  have hpos1 : (0 : ℝ) < ρ (n + 1) := hρ0 (n + 1)
  have : Nonempty T := ⟨t₀⟩
  rw [sqrtLog_iSup, ENNReal.mul_iSup, ENNReal.iSup_add]
  refine iSup_le fun x => ?_
  rw [closedEBall_coe, ← ENNReal.ofReal_coe_nnreal (p := ρ (n + 1)), ← ENNReal.ofReal_mul hc.le,
    hball t₀ x (2 * ρ n)]
  refine (h (ρ (n + 1)) (hρ0 _)).mul_sqrt_log_externalCoveringNumber_add_le hc (hρ0 _)
    (closedBall_subset_closedBall (by linarith)) ⟨x, mem_closedBall_self hpos.le⟩ fun s hs => ?_
  rw [hball t₀ s]
  refine hF (subset_inter (closedBall_subset_closedBall' ?_) (closedBall_subset_closedBall ?_))
  · have h4 : dist s x ≤ ρ n := hs
    have h5 : 2 * (ρ (n + 3) : ℝ) ≤ ρ n := by
      rw [h3, h1]
      have : (α : ℝ) * (α * (α * ρ n)) ≤ 1 / 2 * (1 / 2 * (1 / 2 * ρ n)) := by gcongr
      linarith
    linarith
  · rw [h3]
    have : (α : ℝ) * (α * ρ (n + 1)) ≤ 1 / 2 * (α * ρ (n + 1)) := by gcongr
    linarith

/-- **Lower bound by the entropy sum.** If a monotone functional satisfies the growth condition at
every scale and has the same value on all balls of the same radius, then its value on the whole
space bounds the sum of `r α ^ n √(log N(T, r α ^ n))` over `n`, for every `r`. -/
theorem tsum_mul_sqrt_log_externalCoveringNumber_le (hF : Monotone F) (hc : 0 < c) (hα : 0 < α)
    (hα2 : α ≤ 1 / 2) (h : ∀ ε : ℝ, 0 < ε → HasSeparatedGrowthAt F c α ε)
    (hball : ∀ s t r, F (closedBall s r) = F (closedBall t r)) (r : ℝ≥0) :
    ∑' n : ℕ, ((r * α ^ n : ℝ≥0) : ℝ≥0∞) *
        sqrtLog((externalCoveringNumber (r * α ^ n) (univ : Set T) : ℕ∞)) ≤
      ENNReal.ofReal (4 / (c * (1 - α))) * F univ := by
  rcases isEmpty_or_nonempty T with hT | ⟨⟨t₀⟩⟩
  · simp [univ_eq_empty_iff.2 hT, ENNReal.zero_rpow_of_pos]
  rcases eq_zero_or_pos r with rfl | hr
  · simp
  have hα1 : (0 : ℝ) < 1 - α := by
    have : (α : ℝ) ≤ 1 / 2 := by exact_mod_cast hα2
    linarith
  set ρ : ℕ → ℝ≥0 := fun n => r * α ^ n with hρ
  have hρ0 (n : ℕ) : 0 < ρ n := by positivity
  have hρs (n : ℕ) : ρ (n + 1) = α * ρ n := by simp only [hρ]; ring
  set M : ℕ → ℕ∞ := fun n => ⨆ x : T, externalCoveringNumber (ρ (n + 1)) (closedEBall x (ρ n))
  have key (N : ℕ) := sum_mul_sqrtLog_le (C := ENNReal.ofReal c) (D := F univ) (ρ := ρ)
    (K := ENNReal.ofReal (1 / (1 - α))) (α := α) (N := N)
    (e := fun n => sqrtLog((externalCoveringNumber (ρ n) (univ : Set T) : ℕ∞)))
    (s := fun n => sqrtLog((M n : ℕ∞))) (f := fun n => F (closedBall t₀ (2 * ρ n))) hρs ?_ ?_ ?_
    (fun n => hF (subset_univ _)) ?_
  · rw [ENNReal.tsum_eq_iSup_nat]
    refine iSup_le fun N => ?_
    have hc' : ENNReal.ofReal c ≠ 0 := (ENNReal.ofReal_pos.2 hc).ne'
    rw [← ENNReal.mul_le_mul_iff_right hc' ENNReal.ofReal_ne_top]
    refine (key N).trans_eq ?_
    simp only [← mul_assoc, ← ENNReal.ofReal_ofNat 4]
    rw [← ENNReal.ofReal_mul hc.le, ← ENNReal.ofReal_mul (by positivity)]
    congr 2
    field_simp
  · rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul α.coe_nonneg, ← ENNReal.ofReal_one,
      ← ENNReal.ofReal_add zero_le_one (by positivity)]
    refine le_of_eq (congrArg _ ?_)
    field_simp
    ring
  · intro n
    refine (monotone_sqrtLog ?_).trans (sqrtLog_mul_le _ _)
    rw [← ENat.toENNReal_mul]
    exact ENat.toENNReal_mono (externalCoveringNumber_le_mul_iSup_closedEBall _ _ _)
  · have h1 := (h (ρ 0) (hρ0 0)).mul_sqrt_log_externalCoveringNumber_add_le hc (hρ0 0)
      (subset_univ univ) ⟨t₀, mem_univ _⟩ (b := 0) fun _ _ => zero_le
    rwa [add_zero, ENNReal.ofReal_mul hc.le, ENNReal.ofReal_coe_nnreal] at h1
  · exact fun n => growth_step hF hc hα hα2 h hball t₀ hρ0 hρs n

/-- The integral of an antitone function is at most a geometric Riemann sum. -/
private lemma setLIntegral_Ioc_le_tsum {g : ℝ≥0 → ℝ≥0∞} (hg : Antitone g) (hα : 0 < α)
    (hα1 : α < 1) (r : ℝ≥0) :
    ∫⁻ ε in Ioc (0 : ℝ) r, g ε.toNNReal ≤
      (α : ℝ≥0∞)⁻¹ * ∑' n : ℕ, ((r * α ^ n : ℝ≥0) : ℝ≥0∞) * g (r * α ^ n) := by
  have hsub : Ioc (0 : ℝ) r ⊆ ⋃ n : ℕ, Ioc ((r * α ^ (n + 1) : ℝ≥0) : ℝ) (r * α ^ n : ℝ≥0) := by
    intro x hx
    have hr : (0 : ℝ) < r := hx.1.trans_le hx.2
    obtain ⟨n, hn, hn'⟩ := exists_nat_pow_near_of_lt_one (div_pos hx.1 hr)
      ((div_le_one hr).2 hx.2) (by exact_mod_cast hα) (by exact_mod_cast hα1)
    refine mem_iUnion.2 ⟨n, ?_, ?_⟩
    · push_cast
      rwa [lt_div_iff₀' hr] at hn
    · push_cast
      rwa [div_le_iff₀' hr] at hn'
  refine (lintegral_mono_set hsub).trans ((lintegral_iUnion_le _ _).trans ?_)
  rw [← ENNReal.tsum_mul_left]
  have hterm (n : ℕ) : ∫⁻ ε in Ioc ((r * α ^ (n + 1) : ℝ≥0) : ℝ) (r * α ^ n : ℝ≥0),
      g ε.toNNReal ≤ (α : ℝ≥0∞)⁻¹ * (((r * α ^ (n + 1) : ℝ≥0) : ℝ≥0∞) * g (r * α ^ (n + 1))) := by
    calc _ ≤ ∫⁻ _ in Ioc ((r * α ^ (n + 1) : ℝ≥0) : ℝ) (r * α ^ n : ℝ≥0), g (r * α ^ (n + 1)) :=
          setLIntegral_mono' measurableSet_Ioc fun x hx =>
            hg (NNReal.le_toNNReal_of_coe_le hx.1.le)
      _ ≤ g (r * α ^ (n + 1)) * ((r * α ^ n : ℝ≥0) : ℝ≥0∞) := by
          rw [setLIntegral_const, Real.volume_Ioc]
          gcongr
          rw [← ENNReal.ofReal_coe_nnreal]
          exact ENNReal.ofReal_le_ofReal (sub_le_self _ (NNReal.coe_nonneg _))
      _ = _ := by
          have h1 : ((r * α ^ (n + 1) : ℝ≥0) : ℝ≥0∞) = α * (r * α ^ n : ℝ≥0) := by
            rw [← ENNReal.coe_mul]
            congr 1
            ring
          simp only [h1, ← mul_assoc]
          rw [ENNReal.inv_mul_cancel (by simpa using hα.ne') ENNReal.coe_ne_top, one_mul, mul_comm]
  refine (tsum_le_tsum hterm).trans ?_
  exact tsum_comp_le_tsum_of_injective (add_left_injective 1)
    fun n => (α : ℝ≥0∞)⁻¹ * (((r * α ^ n : ℝ≥0) : ℝ≥0∞) * g (r * α ^ n))

/-- **Lower bound by the entropy integral.** If a monotone functional satisfies the growth condition
at every scale and has the same value on all balls of the same radius, then its value on the whole
space bounds the entropy integral `∫ √(log N(T, ε)) dε` up to a constant. -/
theorem lintegral_sqrt_log_externalCoveringNumber_le (hF : Monotone F) (hc : 0 < c) (hα : 0 < α)
    (hα2 : α ≤ 1 / 2) (h : ∀ ε : ℝ, 0 < ε → HasSeparatedGrowthAt F c α ε)
    (hball : ∀ s t r, F (closedBall s r) = F (closedBall t r)) :
    ∫⁻ ε in Ioi (0 : ℝ), sqrtLog((externalCoveringNumber ε.toNNReal (univ : Set T) : ℕ∞)) ≤
      ENNReal.ofReal (4 / (c * α * (1 - α))) * F univ := by
  have hα1 : α < 1 := hα2.trans_lt (by norm_num [div_lt_one])
  have hα1' : (0 : ℝ) < 1 - α := sub_pos.2 (by exact_mod_cast hα1)
  have hU : Ioi (0 : ℝ) = ⋃ k : ℕ, Ioc (0 : ℝ) ((k : ℝ≥0) : ℝ) := by
    ext x
    simp only [mem_Ioi, mem_iUnion, mem_Ioc, exists_and_left, NNReal.coe_natCast]
    exact ⟨fun hx => ⟨hx, exists_nat_ge x⟩, fun hx => hx.1⟩
  have hmono : Monotone fun k : ℕ => Ioc (0 : ℝ) ((k : ℝ≥0) : ℝ) := fun a b hab =>
    Ioc_subset_Ioc_right (by simpa using hab)
  rw [hU, setLIntegral_iUnion_of_directed _ hmono.directed_le]
  refine iSup_le fun k => ?_
  have hg : Antitone fun ε : ℝ≥0 => sqrtLog((externalCoveringNumber ε (univ : Set T) : ℕ∞)) :=
    fun _ _ hab => monotone_sqrtLog (ENat.toENNReal_mono (externalCoveringNumber_anti hab))
  refine (setLIntegral_Ioc_le_tsum hg hα hα1 k).trans ((mul_le_mul_right
    (tsum_mul_sqrt_log_externalCoveringNumber_le hF hc hα hα2 h hball k) _).trans_eq ?_)
  rw [← mul_assoc, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_inv_of_pos (by exact_mod_cast hα),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 2
  field_simp

end Metric

end
