/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.SpinGlasses.Panchenko.ParisiFormula.RecursionDerivativeIncrement
public import LeanMachineLearning.SpinGlasses.Panchenko.ParisiFormula.RecursionFirstVariation
import LeanMachineLearning.ForMathlib.Analysis.Normed.LipschitzGrowth

/-!
# The second moments of the derivative for weights with one jump

Consider the Parisi recursion with the total variance `T` and with the weight `0` for the times
before `c` and `1` after `c`. This is the replica-symmetric recursion. This file defines the second
moment `g(t)` of the derivative at the time `t`, and proves that `g` is nondecreasing and Lipschitz.
Every recursion with levels at finitely many times and with these weights has the second moment
`g(t)` at a level that starts at the time `t`.

## Main definitions

* `SpinGlasses.oneJumpSecondMoment f T c t`: the second moment `g(t)`.

## Main results

* `SpinGlasses.parisiDerivSecondMoment_eq_oneJumpSecondMoment`: the second moments of a recursion
  with many levels.
* `SpinGlasses.oneJumpSecondMoment_sub_mem_Icc`: `0 ≤ g(s) - g(t) ≤ L² (s - t)` for `t ≤ s`.
* `SpinGlasses.oneJumpSecondMoment_eq_of_smoothing`: the terminal function can be replaced by its
  smoothing.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Asymptotics Set

namespace SpinGlasses

variable {f A : ℝ → ℝ} {C D D₂ L T c s t : ℝ}

/-- **The second moment of the derivative at the time `t`,** for the recursion with the total
variance `T` and the weights `0` before the time `c` and `1` after it. For `t < c` the levels are
`[0, t]`, `[t, c]` and `[c, T]`, and for `t ≥ c` they are `[0, c]`, `[c, t]` and `[t, T]`. -/
noncomputable def oneJumpSecondMoment (f : ℝ → ℝ) (T c t : ℝ) : ℝ :=
  if t < c then parisiDerivSecondMoment f 3 (fun p => if p < 2 then 0 else 1)
    (fun p => √(if p = 0 then t else if p = 1 then c - t else T - c)) 1 0
  else parisiDerivSecondMoment f 3 (fun p => if p < 1 then 0 else 1)
    (fun p => √(if p = 0 then c else if p = 1 then t - c else T - t)) 2 0

theorem oneJumpSecondMoment_def (f : ℝ → ℝ) (T c t : ℝ) : oneJumpSecondMoment f T c t =
    if t < c then parisiDerivSecondMoment f 3 (fun p => if p < 2 then 0 else 1)
      (fun p => √(if p = 0 then t else if p = 1 then c - t else T - c)) 1 0
    else parisiDerivSecondMoment f 3 (fun p => if p < 1 then 0 else 1)
      (fun p => √(if p = 0 then c else if p = 1 then t - c else T - t)) 2 0 := rfl

theorem oneJumpSecondMoment_of_lt (f : ℝ → ℝ) (T : ℝ) (h : t < c) : oneJumpSecondMoment f T c t =
    parisiDerivSecondMoment f 3 (fun p => if p < 2 then 0 else 1)
      (fun p => √(if p = 0 then t else if p = 1 then c - t else T - c)) 1 0 := ite_eq_left h

theorem oneJumpSecondMoment_of_le (f : ℝ → ℝ) (T : ℝ) (h : c ≤ t) : oneJumpSecondMoment f T c t =
    parisiDerivSecondMoment f 3 (fun p => if p < 1 then 0 else 1)
      (fun p => √(if p = 0 then c else if p = 1 then t - c else T - t)) 2 0 := ite_eq_right h.not_gt

/-- The second moments are nonnegative. -/
theorem oneJumpSecondMoment_nonneg (f : ℝ → ℝ) (T c t : ℝ) : 0 ≤ oneJumpSecondMoment f T c t := by
  rw [oneJumpSecondMoment]
  split_ifs <;> apply parisiDerivSecondMoment_nonneg

/-- The second moments are at most `D ^ 2` if `|f'| ≤ D`. -/
theorem oneJumpSecondMoment_le (hf : Differentiable ℝ f) (hD : ∀ x, |deriv f x| ≤ D)
    (T c t : ℝ) : oneJumpSecondMoment f T c t ≤ D ^ 2 := by
  rw [oneJumpSecondMoment]
  split_ifs <;> apply parisiDerivSecondMoment_le hf hD

/-! ### Two blocks of levels with equal weights -/

/-- The mean over two blocks of levels, each of them with one weight, depends only on the two
weights and on the two total variances. -/
theorem parisiRecursionMean_eq_of_two_blocks (hf : Measurable f) (hO : f =O[⊤] fun x => 1 + |x|)
    (hA : Measurable A) (hC : ∀ x, |A x| ≤ C) {a b a' b' : ℕ} {ζ ζ' δ δ' : ℕ → ℝ} {u v : ℝ}
    (hu : ∀ p < a, ζ p = u) (hu' : ∀ p < a', ζ' p = u) (hv : ∀ p < b, ζ (a + p) = v)
    (hv' : ∀ p < b', ζ' (a' + p) = v)
    (h : ∑ p ∈ Finset.range a, δ p ^ 2 = ∑ p ∈ Finset.range a', δ' p ^ 2)
    (h' : ∑ p ∈ Finset.range b, δ (a + p) ^ 2 = ∑ p ∈ Finset.range b', δ' (a' + p) ^ 2) :
    parisiRecursionMean f A (a + b) ζ δ = parisiRecursionMean f A (a' + b') ζ' δ' := by
  rw [parisiRecursionMean_add_levels, parisiRecursionMean_add_levels,
    parisiRecursion_eq_of_sum_sq_eq hf hO hv hv' h',
    parisiRecursionMean_eq_of_sum_sq_eq hf hO hA hC hv hv' h']
  exact parisiRecursionMean_eq_of_sum_sq_eq (measurable_parisiRecursion hf _ _ _)
    (isBigO_parisiRecursion hf hO _ _ _) (measurable_parisiRecursionMean hf hA _ _ _)
    (abs_parisiRecursionMean_le f hC _ _ _) hu hu' h

/-- The recursion over two blocks of levels, each of them with one weight, depends only on the two
weights and on the two total variances. -/
theorem parisiRecursion_eq_of_two_blocks (hf : Measurable f) (hO : f =O[⊤] fun x => 1 + |x|)
    {a b a' b' : ℕ} {ζ ζ' δ δ' : ℕ → ℝ} {u v : ℝ} (hu : ∀ p < a, ζ p = u)
    (hu' : ∀ p < a', ζ' p = u) (hv : ∀ p < b, ζ (a + p) = v) (hv' : ∀ p < b', ζ' (a' + p) = v)
    (h : ∑ p ∈ Finset.range a, δ p ^ 2 = ∑ p ∈ Finset.range a', δ' p ^ 2)
    (h' : ∑ p ∈ Finset.range b, δ (a + p) ^ 2 = ∑ p ∈ Finset.range b', δ' (a' + p) ^ 2) :
    parisiRecursion f (a + b) ζ δ = parisiRecursion f (a' + b') ζ' δ' :=
  parisiRecursion_add_levels_congr hf hO hu hu' h (parisiRecursion_eq_of_sum_sq_eq hf hO hv hv' h')

/-- **The second moments for three blocks of levels,** each of them with one weight, depend only on
the three weights and on the three total variances. The two levels are the starts of the second and
of the third block. -/
theorem parisiDerivSecondMoment_eq_of_three_blocks (hf : Differentiable ℝ f)
    (hD : ∀ x, |deriv f x| ≤ D) {a b d a' b' d' : ℕ} {ζ ζ' δ δ' : ℕ → ℝ} {u v w : ℝ}
    (hu : ∀ p < a, ζ p = u) (hu' : ∀ p < a', ζ' p = u) (hv : ∀ p < b, ζ (a + p) = v)
    (hv' : ∀ p < b', ζ' (a' + p) = v) (hw : ∀ p < d, ζ (a + (b + p)) = w)
    (hw' : ∀ p < d', ζ' (a' + (b' + p)) = w)
    (h : ∑ p ∈ Finset.range a, δ p ^ 2 = ∑ p ∈ Finset.range a', δ' p ^ 2)
    (h' : ∑ p ∈ Finset.range b, δ (a + p) ^ 2 = ∑ p ∈ Finset.range b', δ' (a' + p) ^ 2)
    (h'' : ∑ p ∈ Finset.range d, δ (a + (b + p)) ^ 2 =
      ∑ p ∈ Finset.range d', δ' (a' + (b' + p)) ^ 2) :
    parisiDerivSecondMoment f (a + (b + d)) ζ δ a =
        parisiDerivSecondMoment f (a' + (b' + d')) ζ' δ' a' ∧
      parisiDerivSecondMoment f (a + (b + d)) ζ δ (a + b) =
        parisiDerivSecondMoment f (a' + (b' + d')) ζ' δ' (a' + b') := by
  have hm := hf.continuous.measurable
  have hO := (hf.lipschitzWith_of_abs_deriv_le hD).isBigO_one_add_abs
  have hsq (r : ℕ) (ζ δ : ℕ → ℝ) (z : ℝ) : |deriv (parisiRecursion f r ζ δ) z ^ 2| ≤ D ^ 2 := by
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) ((deriv_parisiRecursion hf hD _ _ _).2.1 z) 2
  constructor <;> funext x <;> rw [parisiDerivSecondMoment_def, parisiDerivSecondMoment_def]
  · rw [Nat.add_sub_cancel_left, Nat.add_sub_cancel_left,
      parisiRecursion_eq_of_two_blocks hm hO hv hv' hw hw' h' h'']
    exact congrFun (parisiRecursionMean_eq_of_sum_sq_eq (measurable_parisiRecursion hm _ _ _)
      (isBigO_parisiRecursion hm hO _ _ _) ((measurable_deriv _).pow_const 2) (hsq _ _ _) hu hu'
      h) x
  · simp only [← add_assoc] at hw hw' h'' ⊢
    rw [Nat.add_sub_cancel_left, Nat.add_sub_cancel_left,
      parisiRecursion_eq_of_sum_sq_eq hm hO hw hw' h'']
    exact congrFun (parisiRecursionMean_eq_of_two_blocks (measurable_parisiRecursion hm _ _ _)
      (isBigO_parisiRecursion hm hO _ _ _) ((measurable_deriv _).pow_const 2) (hsq _ _ _) hu hu'
      hv hv' h h') x

/-- The variances of consecutive levels add up. -/
theorem sum_range_sq_sqrt_sub {N : ℕ} {τ : ℕ → ℝ} (hτ : ∀ p < N, τ p ≤ τ (p + 1)) (a : ℕ) :
    ∀ n, a + n ≤ N → ∑ p ∈ Finset.range n, √(τ (a + p + 1) - τ (a + p)) ^ 2 = τ (a + n) - τ a
  | 0, _ => by simp
  | n + 1, h => by
    rw [Finset.sum_range_succ, sum_range_sq_sqrt_sub hτ a n (by omega),
      Real.sq_sqrt (sub_nonneg.2 (hτ _ (by omega))), ← add_assoc]
    ring

/-- **The second moments of a recursion with many levels.** Let the levels start at the times
`τ 0 = 0 ≤ τ 1 ≤ …` and end at `τ N`, and let the weights be `0` before the time `c = τ j` and `1`
after it. Then the second moment at the level `P` is `oneJumpSecondMoment` at the time `τ P`. -/
theorem parisiDerivSecondMoment_eq_oneJumpSecondMoment (hf : Differentiable ℝ f)
    (hD : ∀ x, |deriv f x| ≤ D) {N j P : ℕ} {τ : ℕ → ℝ} (hτ : ∀ p < N, τ p ≤ τ (p + 1))
    (h0 : τ 0 = 0) (hj : j ≤ N) (hP : P ≤ N) (h : P < j ∧ τ P < τ j ∨ j ≤ P ∧ τ j ≤ τ P) :
    parisiDerivSecondMoment f N (fun p => if p < j then 0 else 1)
      (fun p => √(τ (p + 1) - τ p)) P 0 = oneJumpSecondMoment f (τ N) (τ j) (τ P) := by
  have hsum := sum_range_sq_sqrt_sub hτ
  have hsum0 (b : ℕ) (hb : b ≤ N) : ∑ p ∈ Finset.range b, √(τ (p + 1) - τ p) ^ 2 = τ b := by
    simpa [h0] using hsum 0 b (by omega)
  have hmono (a b : ℕ) (hb : a + b ≤ N) : 0 ≤ τ (a + b) - τ a := by
    rw [← hsum a b hb]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hpos (b : ℕ) (hb : b ≤ N) : 0 ≤ τ b := by
    rw [← hsum0 b hb]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le h1.le
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hj
    rw [oneJumpSecondMoment_of_lt _ _ h2, add_assoc]
    refine congrFun (parisiDerivSecondMoment_eq_of_three_blocks hf hD (a' := 1) (b' := 1)
      (d' := 1) (u := 0) (v := 0) (w := 1) (fun p hp => ite_eq_left (by omega))
      (fun p hp => ite_eq_left (by omega)) (fun p hp => ite_eq_left (by omega))
      (fun p hp => ite_eq_left (by omega)) (fun p hp => ite_eq_right (by omega))
      (fun p hp => ite_eq_right (by omega)) ?_ ?_ ?_).1 0
    · simp [hsum0 P hP, Real.sq_sqrt (hpos P hP)]
    · simp [hsum P b hj, Real.sq_sqrt (hmono P b hj)]
    · simp only [← add_assoc, hsum (P + b) d le_rfl]
      simp [Real.sq_sqrt (hmono (P + b) d le_rfl)]
  · obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le h1
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hP
    rw [oneJumpSecondMoment_of_le _ _ h2, add_assoc]
    refine congrFun (parisiDerivSecondMoment_eq_of_three_blocks hf hD (a' := 1) (b' := 1)
      (d' := 1) (u := 0) (v := 1) (w := 1) (fun p hp => ite_eq_left (by omega))
      (fun p hp => ite_eq_left (by omega)) (fun p hp => ite_eq_right (by omega))
      (fun p hp => ite_eq_right (by omega)) (fun p hp => ite_eq_right (by omega))
      (fun p hp => ite_eq_right (by omega)) ?_ ?_ ?_).2 0
    · simp [hsum0 j hj, Real.sq_sqrt (hpos j hj)]
    · simp [hsum j b hP, Real.sq_sqrt (hmono j b hP)]
    · simp only [← add_assoc, hsum (j + b) d le_rfl]
      simp [Real.sq_sqrt (hmono (j + b) d le_rfl)]

/-- The increment of `oneJumpSecondMoment` over one level of a recursion with many levels. -/
private theorem oneJumpSecondMoment_succ_sub_mem_Icc (hf : Differentiable ℝ f)
    (hD : ∀ x, |deriv f x| ≤ D) (hf' : Differentiable ℝ (deriv f))
    (hD₂ : ∀ x, |deriv (deriv f) x| ≤ D₂)
    (hL : ∀ (r : ℕ) (ζ δ : ℕ → ℝ), (∀ p < r, ζ p ∈ Icc (0 : ℝ) 1) →
      ∀ x, |deriv (deriv (parisiRecursion f r ζ δ)) x| ≤ L) {N j P : ℕ} {τ : ℕ → ℝ}
    (hτ : ∀ p < N, τ p ≤ τ (p + 1)) (h0 : τ 0 = 0) (hj : j ≤ N) (hP : P < N)
    (h : P < j ∧ τ P < τ j ∨ j ≤ P ∧ τ j ≤ τ P)
    (h' : P + 1 < j ∧ τ (P + 1) < τ j ∨ j ≤ P + 1 ∧ τ j ≤ τ (P + 1)) :
    oneJumpSecondMoment f (τ N) (τ j) (τ (P + 1)) - oneJumpSecondMoment f (τ N) (τ j) (τ P) ∈
      Icc 0 (L ^ 2 * (τ (P + 1) - τ P)) := by
  have h1 := parisiDerivSecondMoment_le_succ hf hD hP (fun p => if p < j then 0 else 1)
    (fun p => √(τ (p + 1) - τ p)) 0
  have h2 := parisiDerivSecondMoment_succ_sub_le hf hD hf' hD₂
    (fun r ζ δ hζ _ => hL r ζ δ hζ) hP
    (ζ := fun p => if p < j then 0 else 1)
    (δ := fun p => √(τ (p + 1) - τ p)) (fun p _ => by split_ifs <;> simp) le_rfl 0
  rw [parisiDerivSecondMoment_eq_oneJumpSecondMoment hf hD hτ h0 hj hP.le h,
    parisiDerivSecondMoment_eq_oneJumpSecondMoment hf hD hτ h0 hj hP h'] at h1 h2
  rw [Real.sq_sqrt (sub_nonneg.2 (hτ P hP)), mul_comm] at h2
  exact ⟨sub_nonneg.2 h1, h2⟩

/-- **The second moment is nondecreasing and Lipschitz in the time.** The constant is the square of
a bound `L` of the second derivatives of the functions of the recursion. -/
theorem oneJumpSecondMoment_sub_mem_Icc (hf : Differentiable ℝ f) (hD : ∀ x, |deriv f x| ≤ D)
    (hf' : Differentiable ℝ (deriv f)) (hD₂ : ∀ x, |deriv (deriv f) x| ≤ D₂)
    (hL : ∀ (r : ℕ) (ζ δ : ℕ → ℝ), (∀ p < r, ζ p ∈ Icc (0 : ℝ) 1) →
      ∀ x, |deriv (deriv (parisiRecursion f r ζ δ)) x| ≤ L)
    (hc : c ∈ Icc 0 T) (ht : 0 ≤ t) (hts : t ≤ s) (hs : s ≤ T) :
    oneJumpSecondMoment f T c s - oneJumpSecondMoment f T c t ∈ Icc 0 (L ^ 2 * (s - t)) := by
  have key {a b d : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hbd : b ≤ d) (hd : d ≤ T) (j P : ℕ)
      (hj : j ≤ 4) (hP : P < 4) :=
    oneJumpSecondMoment_succ_sub_mem_Icc (N := 4) (j := j) (P := P) (τ := fun p => if p = 0 then 0
      else if p = 1 then a else if p = 2 then b else if p = 3 then d else T) hf hD hf' hD₂ hL
      (fun p hp => by interval_cases p <;> simpa) rfl hj hP
  rcases lt_or_ge s c with h | h
  · simpa using key ht hts h.le hc.2 3 1 (by simp) (by simp) (by simp [hts.trans_lt h])
      (by simp [h])
  · have h1 {t : ℝ} (hct : c ≤ t) (hts : t ≤ s) :
        oneJumpSecondMoment f T c s - oneJumpSecondMoment f T c t ∈ Icc 0 (L ^ 2 * (s - t)) := by
      simpa using key hc.1 hct hts hs 1 2 (by simp) (by simp) (by simp [hct])
        (by simp [hct.trans hts])
    rcases lt_or_ge t c with h' | h'
    · have h2 := key ht h'.le h hs 2 1 (by simp) (by simp) (by simp [h']) (by simp)
      have h3 := h1 le_rfl h
      simp only [mem_Icc] at h2 h3 ⊢
      norm_num at h2
      constructor <;> linarith
    · exact h1 h' hts

/-- The second moment is a continuous function of the time in `[0, T]`. -/
theorem continuousOn_oneJumpSecondMoment (hf : Differentiable ℝ f) (hD : ∀ x, |deriv f x| ≤ D)
    (hf' : Differentiable ℝ (deriv f)) (hD₂ : ∀ x, |deriv (deriv f) x| ≤ D₂)
    (hL : ∀ (r : ℕ) (ζ δ : ℕ → ℝ), (∀ p < r, ζ p ∈ Icc (0 : ℝ) 1) →
      ∀ x, |deriv (deriv (parisiRecursion f r ζ δ)) x| ≤ L) (hc : c ∈ Icc 0 T) :
    ContinuousOn (oneJumpSecondMoment f T c) (Icc 0 T) :=
  (LipschitzOnWith.of_le_add_mul (Real.toNNReal (L ^ 2)) fun t ht s hs => by
    rw [Real.coe_toNNReal _ (sq_nonneg L), Real.dist_eq]
    rcases le_total s t with h | h
    · rw [abs_of_nonneg (sub_nonneg.2 h)]
      linarith [(oneJumpSecondMoment_sub_mem_Icc hf hD hf' hD₂ hL hc hs.1 h ht.2).2]
    · have := (oneJumpSecondMoment_sub_mem_Icc hf hD hf' hD₂ hL hc ht.1 h hs.2).1
      linarith [mul_nonneg (sq_nonneg L) (abs_nonneg (t - s))]).continuousOn

/-! ### Smoothing of the terminal function -/

/-- One level with the weight `1` is a Gaussian smoothing of the exponential. -/
theorem parisiRecursion_one_of_weight_eq_one (f : ℝ → ℝ) {ζ : ℕ → ℝ} (h : ζ 0 = 1) (δ : ℕ → ℝ) :
    parisiRecursion f 1 ζ δ =
      fun x => Real.log (∫ y, Real.exp (f (x + δ 0 * y)) ∂gaussianReal 0 1) := funext fun x => by
  simp [parisiRecursion_succ, parisiRecursion_zero, h, logMeanExp_one]

/-- One level with the weight `1`, for constant data. -/
theorem parisiRecursion_one_weight_one (f : ℝ → ℝ) (s : ℝ) :
    parisiRecursion f 1 (fun _ => 1) (fun _ => s) =
      fun x => Real.log (∫ y, Real.exp (f (x + s * y)) ∂gaussianReal 0 1) :=
  parisiRecursion_one_of_weight_eq_one f rfl _

/-- **The second moment after the jump as an integral:** for `c ≤ t` it is the mean of
`F' (√c X + √(t - c) Y)²` for `F x = log 𝔼 exp f(x + √(T - t) Z)`, where `X` and `Z` are standard
Gaussian variables and the law of `Y` given `X` is a standard Gaussian law that is tilted by
`F (√c X + √(t - c) Y)`. -/
theorem oneJumpSecondMoment_eq_integral_tilted (f : ℝ → ℝ) (T : ℝ) (h : c ≤ t) :
    oneJumpSecondMoment f T c t = ∫ x, ∫ y,
      deriv (fun x => Real.log (∫ z, Real.exp (f (x + √(T - t) * z)) ∂gaussianReal 0 1))
        (√c * x + √(t - c) * y) ^ 2 ∂(gaussianReal 0 1).tilted (fun y =>
          Real.log (∫ z, Real.exp (f (√c * x + √(t - c) * y + √(T - t) * z)) ∂gaussianReal 0 1))
            ∂gaussianReal 0 1 := by
  have e : parisiRecursion f 1 (fun p => if 2 + p < 1 then (0 : ℝ) else 1) (fun p =>
      √(if 2 + p = 0 then c else if 2 + p = 1 then t - c else T - t)) =
        parisiRecursion f 1 (fun _ => 1) fun _ => √(T - t) :=
    parisiRecursion_congr f (fun q _ => by simp) fun q _ => by
      simp [show ¬2 + q = 1 by omega]
  rw [oneJumpSecondMoment_of_le _ _ h, parisiDerivSecondMoment_def, e,
    parisiRecursion_one_weight_one]
  simp [parisiRecursionMean_succ, parisiRecursionMean_zero, parisiRecursion_zero]

/-- **The terminal function can be replaced by its smoothing:** for times `c`, `t` up to `T`, the
second moment for `f` and the total variance `S ≥ T` is the second moment for
`x ↦ log 𝔼 exp f(x + √(S - T) ξ)` and the total variance `T`. -/
theorem oneJumpSecondMoment_eq_of_smoothing (hf : Measurable f) (hO : f =O[⊤] fun x => 1 + |x|)
    {S : ℝ} (hc : c ≤ T) (ht : t ≤ T) (hT : T ≤ S) :
    oneJumpSecondMoment f S c t = oneJumpSecondMoment
      (fun x => Real.log (∫ ξ, Real.exp (f (x + √(S - T) * ξ)) ∂gaussianReal 0 1)) T c t := by
  have hsq {u v : ℝ} (h : v ≤ u) : √(u - v) ^ 2 = u - v := Real.sq_sqrt (sub_nonneg.2 h)
  -- the smoothing is one more level with the weight `1`
  have hlast {u : ℝ} (hu : u ≤ T) {ζ δ δ' : ℕ → ℝ} (hζ : ζ 0 = 1) (hδ : δ 0 = √(S - u))
      (hδ' : δ' 0 = √(T - u)) : parisiRecursion f 1 ζ δ = parisiRecursion
        (parisiRecursion f 1 (fun _ => 1) fun _ => √(S - T)) 1 ζ δ' := by
    have h := parisiRecursion_eq_of_sum_sq_eq hf hO (r := 1) (r' := 2) (ζ := ζ) (ζ' := fun _ => 1)
      (δ := δ) (δ' := fun p => if p = 0 then √(T - u) else √(S - T)) (t := 1) (by simpa using hζ)
      (by simp) (by simp [Finset.sum_range_succ, hδ, hsq hu, hsq hT, hsq (hu.trans hT)])
    rw [h, parisiRecursion_add_levels f 1 1]
    exact parisiRecursion_congr _ (fun p hp => by rw [Nat.lt_one_iff.1 hp, hζ]) fun p hp => by
      rw [Nat.lt_one_iff.1 hp, hδ', ite_eq_left rfl]
  rw [← parisiRecursion_one_weight_one]
  rcases lt_or_ge t c with h | h
  · rw [oneJumpSecondMoment_of_lt _ _ h, oneJumpSecondMoment_of_lt _ _ h,
      parisiDerivSecondMoment_def, parisiDerivSecondMoment_def]
    have hU : parisiRecursion f 2 (fun q => if 1 + q < 2 then (0 : ℝ) else 1) (fun q =>
        √(if 1 + q = 0 then t else if 1 + q = 1 then c - t else S - c)) = parisiRecursion
          (parisiRecursion f 1 (fun _ => 1) fun _ => √(S - T)) 2
            (fun q => if 1 + q < 2 then (0 : ℝ) else 1) (fun q =>
              √(if 1 + q = 0 then t else if 1 + q = 1 then c - t else T - c)) := by
      rw [parisiRecursion_add_levels _ 1 1, parisiRecursion_add_levels _ 1 1,
        hlast hc (δ' := fun q => √(if 1 + (1 + q) = 0 then t else if 1 + (1 + q) = 1 then c - t
          else T - c)) (by simp) (by simp) (by simp)]
      exact parisiRecursion_congr _ (fun _ _ => rfl) fun p hp => by simp [Nat.lt_one_iff.1 hp]
    rw [hU]
    exact congrFun (parisiRecursionMean_congr _ _ (fun _ _ => rfl) fun p hp => by
      simp [Nat.lt_one_iff.1 hp]) 0
  · simp only [oneJumpSecondMoment_of_le _ _ h, parisiDerivSecondMoment_def]
    rw [hlast ht (δ' := fun q =>
        √(if 2 + q = 0 then c else if 2 + q = 1 then t - c else T - t)) (by simp) (by simp)
          (by simp)]
    exact congrFun (parisiRecursionMean_congr _ _ (fun _ _ => rfl) fun p hp => by
      interval_cases p <;> simp) 0

end SpinGlasses
