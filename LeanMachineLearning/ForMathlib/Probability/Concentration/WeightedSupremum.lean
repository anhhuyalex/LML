/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import LeanMachineLearning.ForMathlib.Probability.Concentration.Bousquet
import Mathlib.Analysis.SpecificLimits.Basic
import TauCeti.Analysis.Real.Sqrt
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Measure.Typeclasses.Probability
import TauCeti.Probability.Moments.SubGamma

/-!
# Weighted suprema of empirical processes

Let `f t`, `t : T`, be centered functions and let the size of `t` be measured by a number
`L t ≥ 0`, for example an excess risk. The sums `∑ i, f t (x i)` fluctuate more if `L t` is large,
so their supremum over all `t` says little about the `t` with small `L t`. The index set is
therefore cut into the slices `4 ^ k r² < L t ≤ 4 ^ (k + 1) r²`, and the sums are divided by
`1 + L t / r²`. Bousquet's inequality for the weighted supremum gives a bound for all `t`
simultaneously, in which the error is at most `ε (L t + r²)`.

## Main results

* `MeasureTheory.lintegral_iSup_ofReal_div_mul_le`: the mean of a weighted supremum from the means
  of the suprema over the sets `L t ≤ (2 ^ k r)²`.
* `ProbabilityTheory.measureReal_pi_exists_lt_abs_sum_le`: the deviation inequality for the weighted
  supremum.
* `ProbabilityTheory.measureReal_pi_exists_lt_abs_average_le` and
  `ProbabilityTheory.one_sub_le_measureReal_pi_forall_abs_average_le`: the bound `ε (L t + r²)`,
  where `r` solves an inequality that involves the modulus of continuity of the process.
* `ProbabilityTheory.measureReal_pi_exists_average_le_neg_le`: the bound `ε (1 - ε)⁻¹ r²` for the
  excess risk of empirical minimizers.

## References

* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities*, Oxford University Press
  (2013), Lemma 13.18 and Theorem 13.19.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace MeasureTheory

variable {T Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {L : T → ℝ} {r : ℝ}

/-- The sum of the weights of the slices. -/
private theorem tsum_ofReal_two_pow_div_le :
    ∑' j : ℕ, ENNReal.ofReal (2 ^ (j + 1) / (1 + 4 ^ j)) ≤ 3 := by
  have h (j : ℕ) : ENNReal.ofReal (2 ^ (j + 1 + 1) / (1 + 4 ^ (j + 1))) ≤ 2⁻¹ ^ j := by
    have h1 : (2 : ℝ) ^ (j + 1 + 1) / (1 + 4 ^ (j + 1)) ≤ 2⁻¹ ^ j := by
      have h4 : (4 : ℝ) = 2 * 2 := by norm_num
      rw [div_le_iff₀ (by positivity), h4, mul_pow, inv_pow]
      field_simp
      have h2 : (2 : ℝ) ^ (j + 1 + 1) * 2 ^ j = (2 ^ (j + 1)) ^ 2 := by ring
      linarith
    refine (ENNReal.ofReal_le_ofReal h1).trans_eq ?_
    rw [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_inv_of_pos zero_lt_two,
      ENNReal.ofReal_ofNat]
  rw [tsum_eq_zero_add' CompleteLattice.summable]
  refine (add_le_add le_rfl (tsum_le_tsum h)).trans_eq ?_
  rw [ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv]
  norm_num

/-- **The mean of a weighted supremum by slicing** (Boucheron, Lugosi and Massart, Lemma 13.18). Let
`Y t`, `t : T`, be a countable family of nonnegative variables, and let `L t ≥ 0`. If for every `k`
the supremum of `Y t` over the `t` with `L t ≤ (2 ^ k r)²` has a mean of at most `2 ^ k a`, then the
supremum of `r² / (r² + L t) * Y t` over all `t` has a mean of at most `4 a`. -/
theorem lintegral_iSup_ofReal_div_mul_le [Countable T] (hL : ∀ t, 0 ≤ L t) {Y : T → Ω → ℝ≥0∞}
    (hY : ∀ t, AEMeasurable (Y t) μ) (hr : 0 < r) {a : ℝ≥0∞}
    (h : ∀ k : ℕ, ∫⁻ ω, ⨆ t, ⨆ _ : L t ≤ (2 ^ k * r) ^ 2, Y t ω ∂μ ≤ 2 ^ k * a) :
    ∫⁻ ω, ⨆ t, ENNReal.ofReal (r ^ 2 / (r ^ 2 + L t)) * Y t ω ∂μ ≤ 4 * a := by
  let S (k : ℕ) (ω : Ω) : ℝ≥0∞ := ⨆ t, ⨆ _ : L t ≤ (2 ^ k * r) ^ 2, Y t ω
  have hS (k : ℕ) : AEMeasurable (S k) μ := .iSup fun t ↦ .iSup fun _ ↦ hY t
  have hpt (ω : Ω) : ⨆ t, ENNReal.ofReal (r ^ 2 / (r ^ 2 + L t)) * Y t ω ≤
      S 0 ω + ∑' j : ℕ, ENNReal.ofReal (1 / (1 + 4 ^ j)) * S (j + 1) ω := by
    refine iSup_le fun t ↦ ?_
    rcases le_total (L t) (r ^ 2) with ht | ht
    · refine le_add_right ((mul_le_of_le_one_left zero_le ?_).trans
        (le_iSup₂_of_le t (by simpa using ht) le_rfl))
      rw [ENNReal.ofReal_le_one, div_le_one (by positivity [hL t])]
      exact le_add_of_nonneg_right (hL t)
    · obtain ⟨j, hj, hj'⟩ := exists_nat_pow_near ((one_le_div (pow_pos hr 2)).2 ht)
        (by norm_num : (1 : ℝ) < 4)
      rw [le_div_iff₀ (by positivity)] at hj
      rw [div_lt_iff₀ (by positivity)] at hj'
      have h4 : (4 : ℝ) ^ (j + 1) * r ^ 2 = (2 ^ (j + 1) * r) ^ 2 := by
        rw [mul_pow, ← pow_mul, mul_comm (j + 1), pow_mul]
        norm_num
      have hSj : Y t ω ≤ S (j + 1) ω := le_iSup₂_of_le t (hj'.le.trans_eq h4) le_rfl
      refine le_add_left ((mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) hSj).trans
        (le_tsum (fun j : ℕ ↦ ENNReal.ofReal (1 / (1 + 4 ^ j)) * S (j + 1) ω) j))
      rw [div_le_div_iff₀ (by positivity [hL t]) (by positivity)]
      linarith
  refine (lintegral_mono hpt).trans ?_
  rw [lintegral_add_left' (hS 0), lintegral_tsum fun j ↦ (hS _).const_mul _]
  have hj (j : ℕ) : ∫⁻ ω, ENNReal.ofReal (1 / (1 + 4 ^ j)) * S (j + 1) ω ∂μ ≤
      ENNReal.ofReal (2 ^ (j + 1) / (1 + 4 ^ j)) * a := by
    rw [lintegral_const_mul'' _ (hS _)]
    refine (mul_le_mul_right (h (j + 1)) _).trans_eq ?_
    have h2 : ENNReal.ofReal (2 ^ (j + 1)) = 2 ^ (j + 1) := by
      rw [ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat]
    rw [← mul_assoc, ← h2, ← ENNReal.ofReal_mul (by positivity), one_div_mul_eq_div]
  calc _ ≤ 1 * a + ∑' j : ℕ, ENNReal.ofReal (2 ^ (j + 1) / (1 + 4 ^ j)) * a :=
        add_le_add (by simpa [S] using h 0) (tsum_le_tsum hj)
    _ = (1 + ∑' j : ℕ, ENNReal.ofReal (2 ^ (j + 1) / (1 + 4 ^ j))) * a := by
        rw [ENNReal.tsum_mul_right, add_mul]
    _ ≤ (1 + 3) * a := by gcongr; exact tsum_ofReal_two_pow_div_le
    _ = 4 * a := by norm_num

end MeasureTheory

namespace ProbabilityTheory

variable {ι T β : Type*} [Fintype ι] [MeasurableSpace β] {P : Measure β}
  [IsProbabilityMeasure P] {f : T → β → ℝ} {L : T → ℝ} {r : ℝ}

/-- The weights `r² / (r² + L t)` lie between `0` and `1`. -/
private theorem weight_mem_Icc (hr : 0 < r) {l : ℝ} (hl : 0 ≤ l) :
    r ^ 2 / (r ^ 2 + l) ∈ Icc (0 : ℝ) 1 :=
  ⟨by positivity, (div_le_one (by positivity)).2 (le_add_of_nonneg_right hl)⟩

/-- Division by `1 + l / r²` is multiplication by the weight. -/
private theorem lt_weight_mul_of_mul_lt (hr : 0 < r) {l A B : ℝ} (hl : 0 ≤ l)
    (h : A * (1 + l / r ^ 2) < B) : A < r ^ 2 / (r ^ 2 + l) * B := by
  have hd : 0 < r ^ 2 + l := by positivity
  rw [div_mul_eq_mul_div (r ^ 2), lt_div_iff₀ hd, mul_comm (r ^ 2)]
  rwa [one_add_div (by positivity : r ^ 2 ≠ 0), mul_div_assoc', div_lt_iff₀ (by positivity)] at h

/-- The variance factor of the weighted functions. -/
private theorem sq_weight_mul_max_le (hr : 0 < r) {l : ℝ} (hl : 0 ≤ l) :
    (r ^ 2 / (r ^ 2 + l)) ^ 2 * max 1 (l / r ^ 2) ≤ 1 := by
  have h2 : 0 < r ^ 2 := by positivity
  have h1 : r ^ 2 / (r ^ 2 + l) * max 1 (l / r ^ 2) ≤ 1 := by
    have h3 : r ^ 2 * (l / r ^ 2) = l := mul_div_cancel₀ _ h2.ne'
    rw [div_mul_eq_mul_div, div_le_one (by positivity)]
    rw [mul_max_of_nonneg _ _ h2.le, mul_one, h3]
    exact max_le (le_add_of_nonneg_right hl) (le_add_of_nonneg_left h2.le)
  rw [sq, mul_assoc]
  exact (mul_le_of_le_one_left (by positivity) (weight_mem_Icc hr hl).2).trans h1

omit [MeasurableSpace β] in
/-- The weighted supremum with both signs is nonnegative. -/
private theorem iSup_sum_weight_nonneg [Nonempty T] (hL : ∀ t, 0 ≤ L t) (hr : 0 < r) (x : ι → β) :
    0 ≤ ⨆ p : T × ℤˣ, ∑ i, r ^ 2 / (r ^ 2 + L p.1) * ((p.2 : ℤ) * f p.1 (x i)) := by
  obtain ⟨t⟩ := ‹Nonempty T›
  have hw := (weight_mem_Icc hr (hL t)).1
  refine Real.iSup_nonneg' ?_
  rcases le_total 0 (∑ i, f t (x i)) with h | h
  · exact ⟨(t, 1), by simpa [← Finset.mul_sum] using mul_nonneg hw h⟩
  · exact ⟨(t, -1), by simpa [← Finset.mul_sum] using mul_nonpos_of_nonneg_of_nonpos hw h⟩

omit [IsProbabilityMeasure P] in
/-- The mean of the weighted supremum in real numbers, with both signs. -/
private theorem integral_iSup_sum_weight_le [Countable T] [Nonempty T]
    (hfm : ∀ t, Measurable (f t)) (hL : ∀ t, 0 ≤ L t) (hr : 0 < r) {a : ℝ} (ha : 0 ≤ a)
    (hmean : ∀ k : ℕ, ∫⁻ x : ι → β, ⨆ t, ⨆ _ : L t ≤ (2 ^ k * r) ^ 2, ‖∑ i, f t (x i)‖ₑ
      ∂Measure.pi (fun _ ↦ P) ≤ ENNReal.ofReal (2 ^ k * a)) :
    ∫ x : ι → β, ⨆ p : T × ℤˣ, ∑ i, r ^ 2 / (r ^ 2 + L p.1) * ((p.2 : ℤ) * f p.1 (x i))
      ∂Measure.pi (fun _ ↦ P) ≤ 4 * a := by
  have hmeas : Measurable fun x : ι → β ↦
      ⨆ p : T × ℤˣ, ∑ i, r ^ 2 / (r ^ 2 + L p.1) * ((p.2 : ℤ) * f p.1 (x i)) :=
    .iSup fun p ↦ Finset.measurable_sum _ fun i _ ↦
      (((hfm p.1).comp (measurable_pi_apply i)).const_mul _).const_mul _
  have hle (x : ι → β) : ENNReal.ofReal
      (⨆ p : T × ℤˣ, ∑ i, r ^ 2 / (r ^ 2 + L p.1) * ((p.2 : ℤ) * f p.1 (x i))) ≤
        ⨆ t, ENNReal.ofReal (r ^ 2 / (r ^ 2 + L t)) * ‖∑ i, f t (x i)‖ₑ := by
    set R := ⨆ t, ENNReal.ofReal (r ^ 2 / (r ^ 2 + L t)) * ‖∑ i, f t (x i)‖ₑ with hR
    rcases eq_or_ne R ⊤ with h | h
    · exact h ▸ le_top
    refine ENNReal.ofReal_le_of_le_toReal (Real.iSup_le (fun p ↦ ?_) ENNReal.toReal_nonneg)
    refine le_trans ?_ (ENNReal.toReal_mono h (le_iSup _ p.1))
    simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (weight_mem_Icc hr (hL _)).1, toReal_eNorm,
      ← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ((le_abs_self _).trans_eq ?_) (weight_mem_Icc hr (hL _)).1
    rw [abs_mul, abs_unit_intCast, one_mul, Real.norm_eq_abs]
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (iSup_sum_weight_nonneg hL hr))
    hmeas.aestronglyMeasurable]
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ((lintegral_mono hle).trans ?_)
  refine (lintegral_iSup_ofReal_div_mul_le (a := ENNReal.ofReal a) hL (fun t ↦ ?_) hr
    fun k ↦ (hmean k).trans_eq ?_).trans_eq ?_
  · exact (Finset.measurable_sum _ fun i _ ↦
      (hfm t).comp (measurable_pi_apply i)).eNorm.aemeasurable
  · rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat]
  · rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]

/-- The threshold of the deviation inequality: `m + √(2 (n + 2 b m) x) + b x / 3` is at most
`2 m + √(2 n x) + 4 / 3 b x`. -/
private theorem threshold_le {m w b x : ℝ} (hm : 0 ≤ m) (hb : 0 ≤ b) (hx : 0 ≤ x) :
    m + (√(2 * (w + 2 * b * m) * x) + b / 3 * x) ≤ 2 * m + √(2 * w * x) + 4 / 3 * b * x := by
  have h1 : √(2 * (w + 2 * b * m) * x) ≤ √(2 * w * x) + √(4 * (b * x) * m) := by
    have h : 2 * (w + 2 * b * m) * x = 2 * w * x + 4 * (b * x) * m := by ring
    rw [h]
    exact Real.sqrt_add_le_add_sqrt _ _
  have h2 : √(4 * (b * x) * m) ≤ b * x + m :=
    Real.sqrt_le_iff.2 ⟨by positivity, by linarith [sq_nonneg (b * x - m)]⟩
  linarith

/-- **Deviations of a weighted supremum.** Let `f t`, `t : T`, be a countable family of centered
functions with `|f t| ≤ b`, let `L t ≥ 0`, and let `𝔼 (f t)² ≤ v max(1, L t / r²)`. Suppose that for
every `k` the supremum of `|∑ i, f t (y i)|` over the `t` with `L t ≤ (2 ^ k r)²` has a mean of at
most `2 ^ k a`. Then with probability at least `1 - exp (-x)`, for all `t` simultaneously,
`|∑ i, f t (y i)| ≤ (8 a + √(2 n v x) + 4 b x / 3) (1 + L t / r²)`. -/
theorem measureReal_pi_exists_lt_abs_sum_le [Countable T] (hfm : ∀ t, Measurable (f t))
    (h0 : ∀ t, ∫ y, f t y ∂P = 0) {b : ℝ≥0} (hb : 0 < b) (hle : ∀ᵐ y ∂P, ∀ t, |f t y| ≤ b)
    (hL : ∀ t, 0 ≤ L t) (hr : 0 < r) {v : ℝ≥0}
    (hv : ∀ t, ∫ y, f t y ^ 2 ∂P ≤ v * max 1 (L t / r ^ 2)) {a : ℝ} (ha : 0 ≤ a)
    (hmean : ∀ k : ℕ, ∫⁻ y : ι → β, ⨆ t, ⨆ _ : L t ≤ (2 ^ k * r) ^ 2, ‖∑ i, f t (y i)‖ₑ
      ∂Measure.pi (fun _ ↦ P) ≤ ENNReal.ofReal (2 ^ k * a)) {x : ℝ} (hx : 0 ≤ x) :
    (Measure.pi fun _ : ι ↦ P).real {y | ∃ t,
      (8 * a + √(2 * (Fintype.card ι * v) * x) + 4 / 3 * b * x) * (1 + L t / r ^ 2) <
        |∑ i, f t (y i)|} ≤ Real.exp (-x) := by
  rcases isEmpty_or_nonempty T with hT | hT
  · simp [Real.exp_nonneg]
  let g (p : T × ℤˣ) (y : β) : ℝ := r ^ 2 / (r ^ 2 + L p.1) * ((p.2 : ℤ) * f p.1 y)
  have hgm (p : T × ℤˣ) : Measurable (g p) := ((hfm p.1).const_mul _).const_mul _
  have habs (p : T × ℤˣ) (y : β) : |g p y| = r ^ 2 / (r ^ 2 + L p.1) * |f p.1 y| := by
    simp only [g, abs_mul, abs_unit_intCast, one_mul,
      abs_of_nonneg (weight_mem_Icc hr (hL _)).1]
  have hgb : ∀ᵐ y ∂P, ∀ p, |g p y| ≤ b := hle.mono fun y hy p ↦ by
    rw [habs]
    exact (mul_le_of_le_one_left (abs_nonneg _) (weight_mem_Icc hr (hL _)).2).trans (hy p.1)
  have hgv (p : T × ℤˣ) : Fintype.card ι * ∫ y, g p y ^ 2 ∂P ≤ (Fintype.card ι * v : ℝ≥0) := by
    have h1 (y : β) : g p y ^ 2 = (r ^ 2 / (r ^ 2 + L p.1)) ^ 2 * f p.1 y ^ 2 := by
      rw [← sq_abs, habs, mul_pow, sq_abs]
    simp only [h1, integral_const_mul]
    push_cast
    refine mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left (hv p.1) (sq_nonneg _)).trans ?_)
      (Nat.cast_nonneg _)
    rw [mul_left_comm]
    refine mul_le_of_le_one_right v.coe_nonneg ?_
    exact sq_weight_mul_max_le hr (hL p.1)
  have key := hasSubgammaMGF_iSup_sum_sub_integral (P := fun _ : ι ↦ P) (f := fun p _ ↦ g p)
    (fun p _ ↦ hgm p) (fun p _ ↦ by
      simp only [g, integral_const_mul]
      rw [h0, mul_zero, mul_zero]) hb
    (fun _ ↦ hgb.mono fun y hy p ↦ (le_abs_self _).trans (hy p))
    (fun p _ ↦ .of_bound (hgm p).aestronglyMeasurable b
      (hgb.mono fun y hy ↦ by simpa only [Real.norm_eq_abs] using hy p)) fun p _ ↦ hgv p
  have hm0 : 0 ≤ ∫ y : ι → β, ⨆ p, ∑ i, g p (y i) ∂Measure.pi fun _ ↦ P :=
    integral_nonneg (iSup_sum_weight_nonneg hL hr)
  have hm := integral_iSup_sum_weight_le hfm hL hr ha hmean
  refine (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)).trans
    (key.measureReal_gt_sqrt_add_le x)
  filter_upwards [Measure.ae_pi_of_ae fun _ : ι ↦ hgb] with y hy ⟨t, ht⟩
  have hbdd : BddAbove (range fun p ↦ ∑ i, g p (y i)) := by
    refine ⟨Fintype.card ι * b, forall_mem_range.2 fun p ↦ ?_⟩
    exact (Finset.sum_le_sum fun i _ ↦ (le_abs_self _).trans (hy i p)).trans (by simp)
  obtain ⟨u, hu⟩ : ∃ u : ℤˣ, ((u : ℤ) : ℝ) * ∑ i, f t (y i) = |∑ i, f t (y i)| := by
    rcases abs_choice (∑ i, f t (y i)) with h | h
    · exact ⟨1, by simp [h]⟩
    · exact ⟨-1, by simp [h]⟩
  have h1 : r ^ 2 / (r ^ 2 + L t) * |∑ i, f t (y i)| ≤ ⨆ p, ∑ i, g p (y i) := by
    refine le_trans (le_of_eq ?_) (le_ciSup hbdd (t, u))
    simp only [g, ← Finset.mul_sum, hu]
  have h2 := lt_weight_mul_of_mul_lt hr (hL t) ht
  have h3 := threshold_le hm0 (w := Fintype.card ι * v) b.coe_nonneg hx
  change _ < _
  push_cast
  rw [Real.coe_toNNReal _ hm0]
  linarith

/-- The threshold of the weighted supremum in terms of the number `r`. -/
private theorem threshold_mul_le {n b x ε l p q : ℝ} (hn : 0 < n) (hr : 0 < r) (hl : 0 ≤ l)
    (hq : 0 ≤ q) (h : 8 * p + q * √(2 * x) + 4 * b * x / (3 * √n) ≤ √n * ε * r ^ 2) :
    (8 * (√n * p) + √(2 * (n * q ^ 2) * x) + 4 / 3 * b * x) * (1 + l / r ^ 2) ≤
      n * (ε * (r ^ 2 + l)) := by
  have hs : 0 < √n := Real.sqrt_pos.2 hn
  have h1 : √(2 * (n * q ^ 2) * x) = √n * (q * √(2 * x)) := by
    have h : 2 * (n * q ^ 2) * x = n * (q ^ 2 * (2 * x)) := by ring
    rw [h, Real.sqrt_mul hn.le, Real.sqrt_mul (sq_nonneg q), Real.sqrt_sq hq]
  have h2 : 8 * (√n * p) + √(2 * (n * q ^ 2) * x) + 4 / 3 * b * x =
      √n * (8 * p + q * √(2 * x) + 4 * b * x / (3 * √n)) := by
    rw [h1]
    field_simp
  rw [h2]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h hs.le)
    (by positivity)).trans_eq ?_
  rw [mul_assoc √n ε, ← mul_assoc √n √n, Real.mul_self_sqrt hn.le]
  field_simp

/-- **Uniform deviations of an empirical process with an error proportional to `L t`** (Boucheron,
Lugosi and Massart, Theorem 13.19, with corrected constants). Let `f t`, `t : T`, be a countable
family of centered functions with `|f t| ≤ b`, let `L t ≥ 0`, and let `𝔼 (f t)² ≤ ρ (√(L t))²`. Let
`√n φ u` bound the mean of the supremum of `|∑ i, f t (y i)|` over the `t` with `L t ≤ u²`, for
`u ≥ r`. The function `ρ` is at most `ρ r` below `r`, and `ρ u / u` and `φ u / u` are at most their
values at `r` for `u ≥ r`. If
`8 φ r + ρ r √(2 log (1 / δ)) + 4 b log (1 / δ) / (3 √n) ≤ √n ε r²`, then with probability at most
`δ` some average satisfies `|n⁻¹ ∑ i, f t (y i)| > ε (r² + L t)`. -/
theorem measureReal_pi_exists_lt_abs_average_le [Countable T] [Nonempty ι]
    (hfm : ∀ t, Measurable (f t)) (h0 : ∀ t, ∫ y, f t y ∂P = 0) {b : ℝ≥0} (hb : 0 < b)
    (hle : ∀ᵐ y ∂P, ∀ t, |f t y| ≤ b) (hL : ∀ t, 0 ≤ L t) (hr : 0 < r) {ρ φ : ℝ → ℝ}
    (hv : ∀ t, ∫ y, f t y ^ 2 ∂P ≤ ρ √(L t) ^ 2) (hρ0 : ∀ u, 0 ≤ u → 0 ≤ ρ u)
    (hρ : ∀ u, 0 ≤ u → u ≤ r → ρ u ≤ ρ r) (hρr : ∀ u, r ≤ u → ρ u / u ≤ ρ r / r)
    (hφ0 : 0 ≤ φ r) (hφ : ∀ u, r ≤ u → φ u / u ≤ φ r / r)
    (hmean : ∀ u, r ≤ u → ∫⁻ y : ι → β, ⨆ t, ⨆ _ : L t ≤ u ^ 2, ‖∑ i, f t (y i)‖ₑ
      ∂Measure.pi (fun _ ↦ P) ≤ ENNReal.ofReal (√(Fintype.card ι) * φ u)) {ε δ : ℝ}
    (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hd : 8 * φ r + ρ r * √(2 * Real.log (1 / δ)) +
      4 * b * Real.log (1 / δ) / (3 * √(Fintype.card ι)) ≤ √(Fintype.card ι) * ε * r ^ 2) :
    (Measure.pi fun _ : ι ↦ P).real {y | ∃ t,
      ε * (r ^ 2 + L t) < |(Fintype.card ι : ℝ)⁻¹ * ∑ i, f t (y i)|} ≤ δ := by
  have hn : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 Fintype.card_pos
  have hx : 0 ≤ Real.log (1 / δ) := Real.log_nonneg ((one_le_div hδ).2 hδ1)
  have hρ1 (t : T) : ρ √(L t) ^ 2 ≤ (⟨ρ r ^ 2, sq_nonneg _⟩ : ℝ≥0) * max 1 (L t / r ^ 2) := by
    have h1 := hρ0 _ (Real.sqrt_nonneg (L t))
    change _ ≤ ρ r ^ 2 * _
    rcases le_total √(L t) r with h | h
    · exact (pow_le_pow_left₀ h1 (hρ _ (Real.sqrt_nonneg _) h) 2).trans
        (le_mul_of_one_le_right (sq_nonneg _) (le_max_left _ _))
    · refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_max_right _ _) (sq_nonneg _))
      have h2 := (div_le_iff₀ (hr.trans_le h)).1 (hρr _ h)
      refine (pow_le_pow_left₀ h1 h2 2).trans_eq ?_
      rw [mul_pow, Real.sq_sqrt (hL t), div_pow]
      ring
  have key := measureReal_pi_exists_lt_abs_sum_le hfm h0 hb hle hL hr
    (fun t ↦ (hv t).trans (hρ1 t)) (mul_nonneg (Real.sqrt_nonneg (Fintype.card ι)) hφ0)
    (fun k ↦ (hmean _ (le_mul_of_one_le_left hr.le (one_le_pow₀ one_le_two))).trans
      (ENNReal.ofReal_le_ofReal ?_)) hx
  · rw [← Real.log_inv, one_div, inv_inv, Real.exp_log hδ] at key
    refine le_trans (measureReal_mono fun y hy ↦ ?_) key
    obtain ⟨t, ht⟩ := hy
    refine ⟨t, lt_of_le_of_lt ?_ ((lt_inv_mul_iff₀ hn).1
      (by rwa [abs_mul, abs_of_pos (inv_pos.2 hn)] at ht))⟩
    rw [one_div] at hd
    exact threshold_mul_le hn hr (hL t) (hρ0 r hr.le) hd
  · have h2 : r ≤ 2 ^ k * r := le_mul_of_one_le_left hr.le (one_le_pow₀ one_le_two)
    have h3 := (div_le_iff₀ (hr.trans_le h2)).1 (hφ _ h2)
    rw [mul_left_comm]
    refine mul_le_mul_of_nonneg_left (h3.trans_eq ?_) (Real.sqrt_nonneg _)
    field_simp

/-- The complementary form of `ProbabilityTheory.measureReal_pi_exists_lt_abs_average_le`: with
probability at least `1 - δ` all averages satisfy `|n⁻¹ ∑ i, f t (y i)| ≤ ε (r² + L t)`. -/
theorem one_sub_le_measureReal_pi_forall_abs_average_le [Countable T] [Nonempty ι]
    (hfm : ∀ t, Measurable (f t)) (h0 : ∀ t, ∫ y, f t y ∂P = 0) {b : ℝ≥0} (hb : 0 < b)
    (hle : ∀ᵐ y ∂P, ∀ t, |f t y| ≤ b) (hL : ∀ t, 0 ≤ L t) (hr : 0 < r) {ρ φ : ℝ → ℝ}
    (hv : ∀ t, ∫ y, f t y ^ 2 ∂P ≤ ρ √(L t) ^ 2) (hρ0 : ∀ u, 0 ≤ u → 0 ≤ ρ u)
    (hρ : ∀ u, 0 ≤ u → u ≤ r → ρ u ≤ ρ r) (hρr : ∀ u, r ≤ u → ρ u / u ≤ ρ r / r)
    (hφ0 : 0 ≤ φ r) (hφ : ∀ u, r ≤ u → φ u / u ≤ φ r / r)
    (hmean : ∀ u, r ≤ u → ∫⁻ y : ι → β, ⨆ t, ⨆ _ : L t ≤ u ^ 2, ‖∑ i, f t (y i)‖ₑ
      ∂Measure.pi (fun _ ↦ P) ≤ ENNReal.ofReal (√(Fintype.card ι) * φ u)) {ε δ : ℝ}
    (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hd : 8 * φ r + ρ r * √(2 * Real.log (1 / δ)) +
      4 * b * Real.log (1 / δ) / (3 * √(Fintype.card ι)) ≤ √(Fintype.card ι) * ε * r ^ 2) :
    1 - δ ≤ (Measure.pi fun _ : ι ↦ P).real {y | ∀ t,
      |(Fintype.card ι : ℝ)⁻¹ * ∑ i, f t (y i)| ≤ ε * (r ^ 2 + L t)} := by
  refine le_trans (sub_le_sub_left ((measureReal_mono fun y hy ↦ ?_).trans
    (measureReal_pi_exists_lt_abs_average_le hfm h0 hb hle hL hr hv hρ0 hρ hρr hφ0 hφ hmean hδ hδ1
      hd)) 1) (Measure.one_sub_measureReal_compl_le (Measure.pi fun _ : ι ↦ P) _)
  simpa only [mem_compl_iff, mem_ofPred_eq, not_forall, not_le] using hy

/-- **Localization of empirical minimizers**: in the setting of
`ProbabilityTheory.measureReal_pi_exists_lt_abs_average_le`, with probability at least `1 - δ` every
`t` whose average is at most `-L t` satisfies `(1 - ε) L t ≤ ε r²`. If `L t` is the excess risk of
`t` and `f t` the centered excess loss, these are the `t` whose empirical risk is not larger than
the one of the reference point. -/
theorem measureReal_pi_exists_average_le_neg_le [Countable T] [Nonempty ι]
    (hfm : ∀ t, Measurable (f t)) (h0 : ∀ t, ∫ y, f t y ∂P = 0) {b : ℝ≥0} (hb : 0 < b)
    (hle : ∀ᵐ y ∂P, ∀ t, |f t y| ≤ b) (hL : ∀ t, 0 ≤ L t) (hr : 0 < r) {ρ φ : ℝ → ℝ}
    (hv : ∀ t, ∫ y, f t y ^ 2 ∂P ≤ ρ √(L t) ^ 2) (hρ0 : ∀ u, 0 ≤ u → 0 ≤ ρ u)
    (hρ : ∀ u, 0 ≤ u → u ≤ r → ρ u ≤ ρ r) (hρr : ∀ u, r ≤ u → ρ u / u ≤ ρ r / r)
    (hφ0 : 0 ≤ φ r) (hφ : ∀ u, r ≤ u → φ u / u ≤ φ r / r)
    (hmean : ∀ u, r ≤ u → ∫⁻ y : ι → β, ⨆ t, ⨆ _ : L t ≤ u ^ 2, ‖∑ i, f t (y i)‖ₑ
      ∂Measure.pi (fun _ ↦ P) ≤ ENNReal.ofReal (√(Fintype.card ι) * φ u)) {ε δ : ℝ}
    (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hd : 8 * φ r + ρ r * √(2 * Real.log (1 / δ)) +
      4 * b * Real.log (1 / δ) / (3 * √(Fintype.card ι)) ≤ √(Fintype.card ι) * ε * r ^ 2) :
    (Measure.pi fun _ : ι ↦ P).real {y | ∃ t, (Fintype.card ι : ℝ)⁻¹ * ∑ i, f t (y i) ≤ -L t ∧
      ε * r ^ 2 < (1 - ε) * L t} ≤ δ := by
  refine le_trans (measureReal_mono fun y hy ↦ ?_) (measureReal_pi_exists_lt_abs_average_le hfm h0
    hb hle hL hr hv hρ0 hρ hρr hφ0 hφ hmean hδ hδ1 hd)
  obtain ⟨t, h1, h2⟩ := hy
  exact ⟨t, lt_of_lt_of_le (by linarith) ((le_neg.2 h1).trans (neg_le_abs _))⟩

end ProbabilityTheory
