/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Order.Preorder.Chain
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.IndicatorConst
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.IntegrableISup
import LeanMachineLearning.ForMathlib.Probability.Concentration.BousquetPeeling
import LeanMachineLearning.ForMathlib.Probability.Moments.NestedSetDeviation
import LeanMachineLearning.ForMathlib.Probability.Moments.Symmetrization
import TauCeti.Probability.Moments.Variance

/-!
# The largest normalized deviation over nested sets

Let `A t` be measurable sets that are totally ordered by inclusion, with probabilities in
`[a, 1 - a]`, and let `n` independent points have the law `P`. The number of points in `A t`, minus
its mean and divided by its standard deviation, has a supremum over `t` with mean at most
`6 + √(2 (1 + 12 b) L) + b L / 3`, where `L = log (2 (log₂ (1 / a) + 1))` and `b = √(2 / (n a))`.
The order is `√(log log (1 / a))`. The sets are divided into about `2 log₂ (1 / a)` blocks on which
the variance changes at most by a constant factor. In each block the bound for nested sets has no
logarithmic factor, and Bousquet's inequality combines the blocks.

## Main results

* `ProbabilityTheory.integral_iSup_sum_mul_indicator_sub_le_of_isChain`: weighted deviations over
  nested sets of small probability.
* `ProbabilityTheory.integral_iSup_abs_sum_indicator_sub_div_sqrt_le_of_isChain`: the normalized
  deviations.

## References

* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities*, Oxford University Press
  (2013), Exercises 13.18 and 13.40.
-/

public section

open MeasureTheory Set TauCeti Real
open scoped NNReal

namespace ProbabilityTheory

section Weighted

variable {ι S Z : Type*} [Fintype ι] [Countable S] [Nonempty S] [MeasurableSpace Z] {P : Measure Z}
  [IsProbabilityMeasure P] {B : S → Set Z}

/-- Weighted deviations over nested sets of probability at most `c`. -/
theorem integral_iSup_sum_mul_indicator_sub_le_of_isChain (hB : ∀ s, MeasurableSet (B s))
    (hchain : IsChain (· ⊆ ·) (range B)) {c : ℝ} (hc : ∀ s, P.real (B s) ≤ c) {w : S → ℝ} {W : ℝ}
    (hw : ∀ s, |w s| ≤ W) :
    ∫ x, ⨆ s, ∑ i, w s * ((B s).indicator 1 (x i) - P.real (B s)) ∂Measure.pi (fun _ : ι ↦ P) ≤
      W * (2 * √(2 * (Fintype.card ι * c))) := by
  obtain ⟨s₀⟩ := ‹Nonempty S›
  have hW : 0 ≤ W := (abs_nonneg _).trans (hw s₀)
  have hc0 : 0 ≤ c := measureReal_nonneg.trans (hc s₀)
  have hU : P.real (⋃ s, B s) ≤ c := by
    have hd : Directed (· ⊆ ·) B := fun s t ↦
      (hchain.total (mem_range_self s) (mem_range_self t)).elim (fun h ↦ ⟨t, h, subset_rfl⟩)
        fun h ↦ ⟨s, subset_rfl, h⟩
    refine ENNReal.toReal_le_of_le_ofReal hc0 (hd.measure_iUnion.trans_le (iSup_le fun s ↦ ?_))
    rw [← ofReal_measureReal]
    exact ENNReal.ofReal_le_ofReal (hc s)
  have h := integral_iSup_abs_sum_indicator_sub_le_of_isChain (μ := fun _ : ι ↦ P) hB hchain
    (.iUnion hB) fun s ↦ subset_iUnion B s
  have hm (s : S) : Measurable fun y ↦ (B s).indicator (1 : Z → ℝ) y - P.real (B s) :=
    (measurable_one.indicator (hB s)).sub_const _
  have hm' (s : S) (i : ι) := (hm s).comp (measurable_pi_apply (X := fun _ : ι ↦ Z) i)
  have hind (s : S) := abs_indicator_one_sub_measureReal_le_one P (B s)
  have hbd (x : ι → Z) (s : S) :
      |∑ i, ((B s).indicator (1 : Z → ℝ) (x i) - P.real (B s))| ≤ ∑ _ : ι, (1 : ℝ) :=
    (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun i _ ↦ hind s (x i))
  calc _ ≤ ∫ x, W * ⨆ s, |∑ i, ((B s).indicator 1 (x i) - P.real (B s))|
        ∂Measure.pi (fun _ : ι ↦ P) := by
        refine integral_mono (integrable_iSup_sum (F := fun _ _ ↦ W)
          (fun s i _ ↦ ((hm' s i).const_mul (w s)).aemeasurable) (fun _ _ ↦ integrable_const _)
          fun i _ ↦ .of_forall fun x s ↦ ?_) ((integrable_iSup_abs_sum (F := fun _ _ ↦ 1)
          (fun s i _ ↦ (hm' s i).aemeasurable) (fun _ _ ↦ integrable_const _)
          fun i _ ↦ .of_forall fun x s ↦ hind s (x i)).const_mul W)
          fun x ↦ ciSup_le fun s ↦ ?_
        · rw [abs_mul]
          exact (mul_le_of_le_one_right (abs_nonneg _) (hind s (x i))).trans (hw s)
        · rw [← Finset.mul_sum]
          refine (le_abs_self _).trans ?_
          rw [abs_mul]
          exact mul_le_mul (hw s) (le_ciSup (f := fun s ↦ |∑ i, ((B s).indicator (1 : Z → ℝ) (x i) -
            P.real (B s))|) ⟨_, forall_mem_range.2 (hbd x)⟩ s) (abs_nonneg _) hW
    _ ≤ W * (2 * √(2 * ∑ _ : ι, P.real (⋃ s, B s))) := by
        rw [integral_const_mul]
        exact mul_le_mul_of_nonneg_left h hW
    _ ≤ _ := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        gcongr

end Weighted

section Nested
variable {ι T Z : Type*} [Fintype ι] [MeasurableSpace Z]
  {P : Measure Z} [IsProbabilityMeasure P] {A : T → Set Z}

/-- The power of `1 / 2` with exponent `⌊log₂ ⌊1 / q⌋⌋` lies between `q` and `2 q`. -/
private lemma pow_log_floor_bounds {q : ℝ} (hq : 0 < q) (hq1 : q ≤ 1) :
    q ≤ (2 ^ Nat.log 2 ⌊q⁻¹⌋₊ : ℝ)⁻¹ ∧ (2 ^ Nat.log 2 ⌊q⁻¹⌋₊ : ℝ)⁻¹ / 2 ≤ q := by
  have h0 : ⌊q⁻¹⌋₊ ≠ 0 := (Nat.floor_pos.2 (one_le_inv₀ hq |>.2 hq1)).ne'
  have h1 : (2 ^ Nat.log 2 ⌊q⁻¹⌋₊ : ℝ) ≤ q⁻¹ :=
    le_trans (by exact_mod_cast Nat.pow_log_le_self 2 h0) (Nat.floor_le (inv_nonneg.2 hq.le))
  have h2 : q⁻¹ ≤ 2 ^ (Nat.log 2 ⌊q⁻¹⌋₊ + 1) :=
    (Nat.lt_floor_add_one _).le.trans (by exact_mod_cast Nat.lt_pow_succ_log_self one_lt_two _)
  refine ⟨(le_inv_comm₀ (by positivity) hq).1 h1, ?_⟩
  rw [div_eq_mul_inv, ← mul_inv, ← pow_succ]
  exact (inv_le_comm₀ hq (by positivity)).1 h2

/-- The set itself or its complement, whichever has probability at most `1 / 2`, and the sign that
the centered indicator takes. -/
private lemma exists_small_side {A : Set Z} (hA : MeasurableSet A) :
    ∃ (B : Set Z) (ε : ℝ), MeasurableSet B ∧ P.real B = min (P.real A) (1 - P.real A) ∧ |ε| = 1 ∧
      (∀ x, A.indicator (1 : Z → ℝ) x - P.real A = ε * (B.indicator 1 x - P.real B)) ∧
      (P.real A ≤ 1 / 2 → B = A) ∧ (¬P.real A ≤ 1 / 2 → B = Aᶜ) := by
  by_cases h : P.real A ≤ 1 / 2
  · exact ⟨A, 1, hA, (min_eq_left (by linarith)).symm, by simp, fun x ↦ (one_mul _).symm,
      fun _ ↦ rfl, fun h1 ↦ absurd h h1⟩
  · have h2 : P.real Aᶜ = 1 - P.real A := probReal_compl_eq_one_sub hA
    refine ⟨Aᶜ, -1, hA.compl, h2.trans (min_eq_right (by linarith)).symm, by simp, fun x ↦ ?_,
      fun h1 ↦ absurd h1 h, fun _ ↦ rfl⟩
    rw [h2]
    by_cases hx : x ∈ A <;> simp [hx]

/-- One scale and one side. -/
private lemma integral_iSup_block_le [Nonempty ι] {S : Type*} [Countable S] [Nonempty S]
    {B : S → Set Z} (hB : ∀ s, MeasurableSet (B s)) (hchain : IsChain (· ⊆ ·) (range B))
    {c : ℝ} (hc0 : 0 < c)
    (hc : ∀ s, P.real (B s) ≤ c) (hc2 : ∀ s, c / 2 ≤ P.real (B s))
    (hhalf : ∀ s, P.real (B s) ≤ 1 / 2) {ε : S → ℝ} (hε : ∀ s, |ε s| = 1) :
    ∫ x, ⨆ s, ∑ i, ε s * (√(Fintype.card ι * (P.real (B s) * (1 - P.real (B s)))))⁻¹ *
      ((B s).indicator 1 (x i) - P.real (B s)) ∂Measure.pi (fun _ : ι ↦ P) ≤ 6 := by
  have hn : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hnc : 0 < Fintype.card ι * c := mul_pos hn hc0
  refine (integral_iSup_sum_mul_indicator_sub_le_of_isChain hB hchain hc
    (W := (√(Fintype.card ι * c / 4))⁻¹) fun s ↦ ?_).trans ?_
  · rw [abs_mul, hε, one_mul, abs_of_nonneg (by positivity)]
    gcongr
    rw [mul_div_assoc]
    gcongr
    nlinarith [hc2 s, hhalf s]
  · have h1 : √(Fintype.card ι * c / 4) = √(Fintype.card ι * c) / 2 := by
      rw [sqrt_div' _ (by norm_num)]
      congr 1
      exact (sqrt_eq_iff_mul_self_eq_of_pos two_pos).2 (by norm_num)
    have h2 : √2 ≤ 3 / 2 := sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
    have h3 : 0 < √(Fintype.card ι * c) := sqrt_pos.2 hnc
    have h4 : √(2 * (Fintype.card ι * c)) = √2 * √(Fintype.card ι * c) := sqrt_mul (by norm_num) _
    rw [h1, h4]
    generalize √(Fintype.card ι * c) = r at h3
    have h5 : (r / 2)⁻¹ * (2 * (√2 * r)) = 4 * √2 := by
      field_simp
      norm_num
    linarith only [h5, h2]

/-- One scale: all sets have probability at most `1 / 2`, or all have larger probability, and the
smaller of `p` and `1 - p` has the same binary order of magnitude for all of them. -/
private lemma integral_iSup_scale_le [Nonempty ι] {S : Type*} [Countable S]
    (hA : ∀ t, MeasurableSet (A t)) (hchain : IsChain (· ⊆ ·) (range A)) (t : S → T)
    {τ : S → ℝ} (hτ : ∀ s, |τ s| = 1)
    (hpos : ∀ s, 0 < min (P.real (A (t s))) (1 - P.real (A (t s)))) {e : Bool} {ℓ : ℕ}
    (hside : ∀ s, decide (P.real (A (t s)) ≤ 1 / 2) = e)
    (hscale : ∀ s, Nat.log 2 ⌊(min (P.real (A (t s))) (1 - P.real (A (t s))))⁻¹⌋₊ = ℓ) :
    ∫ x, ⨆ s, ∑ i, τ s *
      (√(Fintype.card ι * (P.real (A (t s)) * (1 - P.real (A (t s))))))⁻¹ *
      ((A (t s)).indicator 1 (x i) - P.real (A (t s))) ∂Measure.pi (fun _ : ι ↦ P) ≤ 6 := by
  rcases isEmpty_or_nonempty S with he | he
  · simp
  choose B ε hBm hBq hε hBA hB1 hB2 using fun t ↦ exists_small_side (P := P) (hA t)
  have hch : IsChain (· ⊆ ·) (range fun s ↦ B (t s)) := by
    rintro _ ⟨s, rfl⟩ _ ⟨r, rfl⟩ -
    have h0 := hchain.total (mem_range_self (t s)) (mem_range_self (t r))
    cases e with
    | true =>
      rwa [← hB1 _ (of_decide_eq_true (hside s)), ← hB1 _ (of_decide_eq_true (hside r))] at h0
    | false =>
      change B (t s) ⊆ B (t r) ∨ B (t r) ⊆ B (t s)
      rw [hB2 _ (of_decide_eq_false (hside s)), hB2 _ (of_decide_eq_false (hside r)),
        compl_subset_compl, compl_subset_compl]
      exact h0.symm
  have hhalf (p : ℝ) : min p (1 - p) ≤ 1 / 2 := by
    rcases le_total p (1 / 2) with h1 | h1
    · exact (min_le_left _ _).trans h1
    · exact (min_le_right _ _).trans (by linarith only [h1])
  have hq (s : S) := pow_log_floor_bounds (hpos s) ((hhalf _).trans (by norm_num))
  simp only [hscale] at hq
  have h1 := integral_iSup_block_le (ι := ι) (P := P) (B := fun s ↦ B (t s)) (c := (2 ^ ℓ)⁻¹)
    (ε := fun s ↦ τ s * ε (t s)) (fun s ↦ hBm _) hch (by positivity)
    (fun s ↦ (hBq _).trans_le (hq s).1) (fun s ↦ (hq s).2.trans_eq (hBq _).symm)
    (fun s ↦ (hBq _).trans_le (hhalf _)) fun s ↦ by rw [abs_mul, hτ, hε, one_mul]
  refine (integral_congr_ae (.of_forall fun x ↦ ?_)).trans_le h1
  refine iSup_congr fun s ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  have h2 : P.real (B (t s)) * (1 - P.real (B (t s))) =
      P.real (A (t s)) * (1 - P.real (A (t s))) := by
    rw [hBq]
    rcases min_choice (P.real (A (t s))) (1 - P.real (A (t s))) with h1 | h1 <;> rw [h1]
    ring
  simp only [h2, hBA]
  ring

/-- The supremum of the absolute values, divided by positive numbers, as a supremum of sums over
both signs. -/
private lemma iSup_abs_sum_div_eq [Nonempty T] {σ : T → ℝ} (hσ : ∀ t, 0 < σ t)
    {g : T → ι → ℝ} {b : ℝ} (hb : ∀ t i, |(σ t)⁻¹ * g t i| ≤ b) :
    ⨆ t, |∑ i, g t i| / σ t = ⨆ s : T × Bool, ∑ i, labelSign s.2 * (σ s.1)⁻¹ * g s.1 i := by
  have hsum (t : T) : |∑ i, g t i| / σ t = |(σ t)⁻¹ * ∑ i, g t i| := by
    rw [abs_mul, abs_inv, abs_of_pos (hσ t), div_eq_inv_mul]
  have hbdd : BddAbove (range fun t ↦ |(σ t)⁻¹ * ∑ i, g t i|) := by
    refine ⟨∑ _ : ι, b, forall_mem_range.2 fun t ↦ ?_⟩
    rw [Finset.mul_sum]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ hb t i)
  simp only [hsum, ← Finset.mul_sum, mul_assoc]
  exact (iSup_labelSign_mul_eq_iSup_abs hbdd).symm

/-- The first two moments of a normalized centered indicator function. -/
private lemma integral_normalized_indicator {A : Set Z} (hA : MeasurableSet A) {n ε : ℝ}
    (hn : 0 < n) (hε : |ε| = 1) (hp : 0 < P.real A * (1 - P.real A)) :
    ∫ x, ε * (√(n * (P.real A * (1 - P.real A))))⁻¹ * (A.indicator 1 x - P.real A) ∂P = 0 ∧
      n * ∫ x, (ε * (√(n * (P.real A * (1 - P.real A))))⁻¹ *
        (A.indicator 1 x - P.real A)) ^ 2 ∂P = 1 := by
  have h1 : Integrable (A.indicator (1 : Z → ℝ)) P := (integrable_const (1 : ℝ)).indicator hA
  have hvar : ∫ x, (A.indicator (1 : Z → ℝ) x - P.real A) ^ 2 ∂P = P.real A * (1 - P.real A) := by
    have h2 := variance_eq_integral (μ := P)
      (measurable_one.indicator hA : Measurable (A.indicator (1 : Z → ℝ))).aemeasurable
    rw [integral_indicator_one hA, variance_indicator_one hA] at h2
    exact h2.symm
  refine ⟨?_, ?_⟩
  · rw [integral_const_mul, integral_sub h1 (integrable_const _), integral_indicator_one hA]
    simp
  · have hsq : ε ^ 2 = 1 := by rw [← sq_abs, hε, one_pow]
    simp only [mul_pow, integral_const_mul, hvar, hsq, one_mul, inv_pow]
    rw [sq_sqrt (by positivity)]
    field_simp
    exact div_self hp.ne'

/-- The variance `p (1 - p)` is at least `a / 2` if `a ≤ p ≤ 1 - a`. -/
private lemma half_le_mul_one_sub {a p : ℝ} (ha : 0 < a) (h : p ∈ Icc a (1 - a)) :
    a / 2 ≤ p * (1 - p) := by
  rcases le_total p (1 / 2) with h1 | h1 <;> nlinarith only [h1, h.1, h.2, ha]

private lemma one_le_mul_sqrt {a b n p : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (hn : 0 < n)
    (h : p ∈ Icc a (1 - a)) (hab : 2 ≤ b ^ 2 * (n * a)) : 1 ≤ b * √(n * (p * (1 - p))) := by
  have h1 := mul_le_mul_of_nonneg_left (half_le_mul_one_sub ha h) (by positivity : 0 ≤ b ^ 2 * n)
  rw [← sqrt_sq hb, ← sqrt_mul (sq_nonneg _)]
  exact one_le_sqrt.2 (by linarith only [h1, hab])

/-- The signed form of the bound for the largest normalized deviation, from the peeling bound. -/
private lemma integral_iSup_signed_le [Nonempty ι] [Countable T] [Nonempty T]
    (hA : ∀ t, MeasurableSet (A t)) (hchain : IsChain (· ⊆ ·) (range A)) {a : ℝ} (ha : 0 < a)
    (h : ∀ t, P.real (A t) ∈ Icc a (1 - a)) {b : ℝ≥0} (hb : 0 < b)
    {f : T × Bool → Z → ℝ} (hf : ∀ s x, f s x = labelSign s.2 *
      (√(Fintype.card ι * (P.real (A s.1) * (1 - P.real (A s.1)))))⁻¹ *
        ((A s.1).indicator 1 x - P.real (A s.1))) (hfb : ∀ s x, |f s x| ≤ b) :
    ∫ x, ⨆ s, ∑ i, f s (x i) ∂Measure.pi (fun _ : ι ↦ P) ≤
      6 + (√(2 * (1 + 12 * b) * log (2 * (Nat.log 2 ⌊a⁻¹⌋₊ + 1))) +
        b / 3 * log (2 * (Nat.log 2 ⌊a⁻¹⌋₊ + 1))) := by
  have hn : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hfm (s : T × Bool) : Measurable (f s) := by
    rw [funext (hf s)]
    exact ((measurable_one.indicator (hA s.1)).sub_const _).const_mul _
  have hq (t : T) : a ≤ min (P.real (A t)) (1 - P.real (A t)) :=
    le_min (h t).1 (by linarith only [(h t).2])
  have hlog (t : T) :
      Nat.log 2 ⌊(min (P.real (A t)) (1 - P.real (A t)))⁻¹⌋₊ < Nat.log 2 ⌊a⁻¹⌋₊ + 1 :=
    Nat.lt_succ_of_le (Nat.log_mono_right (Nat.floor_mono (inv_anti₀ ha (hq t))))
  have hmom (s : T × Bool) : ∫ x, f s x ∂P = 0 ∧ Fintype.card ι * ∫ x, f s x ^ 2 ∂P = 1 := by
    simp only [hf]
    exact integral_normalized_indicator (hA s.1) hn (abs_labelSign s.2)
      ((half_pos ha).trans_le (half_le_mul_one_sub ha (h s.1)))
  let k (s : T × Bool) : Bool × Fin (Nat.log 2 ⌊a⁻¹⌋₊ + 1) :=
    (decide (P.real (A s.1) ≤ 1 / 2), ⟨_, hlog s.1⟩)
  have hblock (j : Bool × Fin (Nat.log 2 ⌊a⁻¹⌋₊ + 1)) :
      ∫ x, ⨆ s : {s // k s = j}, ∑ i, f s (x i) ∂Measure.pi (fun _ : ι ↦ P) ≤ 6 := by
    simp only [hf]
    exact integral_iSup_scale_le hA hchain (fun s : {s // k s = j} ↦ s.val.1)
      (fun s ↦ abs_labelSign s.val.2) (fun s ↦ ha.trans_le (hq _))
      (fun s ↦ congrArg Prod.fst s.property) fun s ↦ congrArg (fun j ↦ j.2.val) s.property
  have hmain := integral_iSup_sum_le_of_blocks (P := fun _ : ι ↦ P) (f := fun s _ ↦ f s)
    (v := 1) (m := 6) (fun s _ ↦ hfm s) (fun s _ ↦ (hmom s).1.ge) hb
    (fun _ ↦ .of_forall fun x s ↦ (le_abs_self _).trans (hfb s x))
    (fun s _ ↦ .of_bound (hfm s).aestronglyMeasurable b (.of_forall (hfb s)))
    (fun s _ ↦ (hmom s).2.le) k hblock
  have h12 : (2 : ℝ) * b * 6 = 12 * b := by ring
  simpa [h12] using hmain

/-- **The largest normalized deviation over nested sets.** Let the sets `A t` be totally ordered by
inclusion, with probabilities in `[a, 1 - a]`, and let `n` independent points have the law `P`. If
`b² n a ≥ 2`, then
`𝔼 sup_t |∑ i, (1_{A t}(x i) - P(A t))| / √(n P(A t) (1 - P(A t)))` is at most
`6 + √(2 (1 + 12 b) L) + b L / 3`
with `L = log (2 (log₂ (1 / a) + 1))`, so that the bound has the order `√(log log (1 / a))`. The
sets are divided into blocks of comparable probability; on each block the supremum has mean at most
`6`. -/
theorem integral_iSup_abs_sum_indicator_sub_div_sqrt_le_of_isChain [Countable T]
    (hA : ∀ t, MeasurableSet (A t)) (hchain : IsChain (· ⊆ ·) (range A)) {a : ℝ} (ha : 0 < a)
    (h : ∀ t, P.real (A t) ∈ Icc a (1 - a)) {b : ℝ≥0} (hb : 0 < b)
    (hab : 2 ≤ b ^ 2 * (Fintype.card ι * a)) :
    ∫ x, ⨆ t, |∑ i, ((A t).indicator 1 (x i) - P.real (A t))| /
        √(Fintype.card ι * (P.real (A t) * (1 - P.real (A t)))) ∂Measure.pi (fun _ : ι ↦ P) ≤
      6 + (√(2 * (1 + 12 * b) * log (2 * (Nat.log 2 ⌊a⁻¹⌋₊ + 1))) +
        b / 3 * log (2 * (Nat.log 2 ⌊a⁻¹⌋₊ + 1))) := by
  rcases isEmpty_or_nonempty T with hT | hT
  · have hL : 0 ≤ log (2 * (Nat.log 2 ⌊a⁻¹⌋₊ + 1)) :=
      log_nonneg (by linarith only [(Nat.log 2 ⌊a⁻¹⌋₊).cast_nonneg (α := ℝ)])
    simp only [iSup_of_isEmpty, integral_zero]
    positivity
  have hn : (0 : ℝ) < Fintype.card ι := by
    by_contra! h0
    rw [le_antisymm h0 (Nat.cast_nonneg _)] at hab
    norm_num at hab
  have : Nonempty ι := Fintype.card_pos_iff.1 (by exact_mod_cast hn)
  have hσ (t : T) := one_le_mul_sqrt ha b.coe_nonneg hn (h t) hab
  have hσ0 (t : T) : 0 < √(Fintype.card ι * (P.real (A t) * (1 - P.real (A t)))) :=
    pos_of_mul_pos_right (one_pos.trans_le (hσ t)) b.coe_nonneg
  have hgb (t : T) (x : Z) : |(√(Fintype.card ι * (P.real (A t) * (1 - P.real (A t)))))⁻¹ *
      ((A t).indicator (1 : Z → ℝ) x - P.real (A t))| ≤ b := by
    rw [abs_mul, abs_of_pos (inv_pos.2 (hσ0 t))]
    refine (mul_le_of_le_one_right (inv_pos.2 (hσ0 t)).le
      (abs_indicator_one_sub_measureReal_le_one P (A t) x)).trans ?_
    exact (inv_le_iff_one_le_mul₀ (hσ0 t)).2 (hσ t)
  have hsup (x : ι → Z) := iSup_abs_sum_div_eq hσ0
    (g := fun t i ↦ (A t).indicator 1 (x i) - P.real (A t)) fun t i ↦ hgb t (x i)
  simp only [hsup]
  refine integral_iSup_signed_le hA hchain ha h hb (f := fun s x ↦ labelSign s.2 *
    (√(Fintype.card ι * (P.real (A s.1) * (1 - P.real (A s.1)))))⁻¹ *
      ((A s.1).indicator 1 x - P.real (A s.1))) (fun _ _ ↦ rfl) fun s x ↦ ?_
  simpa only [mul_assoc, abs_mul (labelSign _), abs_labelSign, one_mul] using hgb s.1 x

end Nested

end ProbabilityTheory
