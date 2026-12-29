/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Analysis.Calculus.NegQuadraticBound
import LeanMachineLearning.SpinGlasses.Panchenko.ParisiFormula.RecursionSecondMomentGrowth
import LeanMachineLearning.SpinGlasses.Panchenko.ParisiFormula.RecursionWeightConvexity
import TauCeti.Analysis.SpecialFunctions.Hyperbolic
public import LeanMachineLearning.SpinGlasses.Panchenko.ParisiFormula.RecursionFirstVariation
import LeanMachineLearning.SpinGlasses.Panchenko.ParisiFormula.RecursionWeightTangent

/-!
# The Parisi recursion is strictly convex in the weights

Let `f` have bounded first and second derivatives, and let `f''` be bounded below by a positive
number on every bounded interval. This file proves a lower bound for the difference between the
convex combination of the recursions for two sequences of weights `ζ`, `ζ'` and the recursion for
the convex combination of the weights. The bound does not depend on the number of the levels, so it
is still there in the limit of infinitely many levels.

The tangent inequality for the recursion uses the derivative of the terminal function as the slope.
Here the slope is `1 + ε` times the derivative at the first `i` levels, and it is constant at the
later levels. This changes the bound by `ε J i - Q`, where
`J i = (∑ p ≥ i, g p) Φ i + ∑ p < i, g p Φ p`, `g p = (ζ p - ζ' p) δ p ^ 2`,
and `Φ p` is the second moment of the derivative at the level `p`. The loss `Q` is paid by the
second derivative of `f`, and it is smaller than every multiple of `ε` if `ε` is small
(`SpinGlasses.exists_pos_forall_affine_sub_le`). So there is a gain if some `|J i|` is not small.
The numbers `J i` satisfy `J (i + 1) - J i = (∑ p > i, g p) (Φ (i + 1) - Φ i)`, and `Φ` grows
strictly. So they
cannot be small for all `i` if the weights differ on an interval.

## Main results

* `SpinGlasses.exists_pos_forall_affine_sub_le`: the loss for a small change of the slope.
* `SpinGlasses.affine_sub_le_parisiRecursion_of_level`: the lower bound with the changed slope.
* `SpinGlasses.parisiRecursion_combination_add_mul_abs_sub_le`: the convexity with a gain.
* `SpinGlasses.exists_mul_le_abs_weighted_second_moments`: some `J i` is not small.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Asymptotics Filter Set

namespace SpinGlasses

variable {f : ℝ → ℝ} {D D₂ L M Q ε k : ℝ}

/-- **A small change of the slope costs little.** Let `f''` be bounded below by a positive number on
every bounded interval. For every `θ > 0` there is `ε > 0` such that a slope that differs from the
derivative by at most `ε D` costs at most `θ ε cosh y` at the points `x` with `|x - y| ≤ M`. For `y`
in a large interval the second derivative pays for the change, and the cost has the order `ε²`.
Outside of this interval the cost is at most `ε D M`, and `cosh y` is large. -/
theorem exists_pos_forall_affine_sub_le (hf : Differentiable ℝ f)
    (hf' : Differentiable ℝ (deriv f)) (h : ∀ R, ∃ κ > 0, ∀ x, |x| ≤ R → κ ≤ deriv (deriv f) x)
    (D M : ℝ) {θ : ℝ} (hθ : 0 < θ) :
    ∃ ε > 0, ∀ c, |c| ≤ ε * D → ∀ x y, |x - y| ≤ M →
      f y + (deriv f y + c) * (x - y) - θ * ε * Real.cosh y ≤ f x := by
  obtain ⟨R, hR, hR0⟩ := ((Real.tendsto_cosh_atTop.eventually_ge_atTop (D * M / θ)).and
    (eventually_ge_atTop 0)).exists
  obtain ⟨κ, hκ, hfκ⟩ := h (R + M)
  refine ⟨2 * κ * θ / (D ^ 2 + 1), by positivity, fun c hc x y hxy => ?_⟩
  set ε := 2 * κ * θ / (D ^ 2 + 1) with hε
  have hε0 : 0 < ε := by positivity
  have htan (a : ℝ) (ha : ∀ t ∈ uIcc y x, a ≤ deriv (deriv f) t) :=
    add_mul_sub_add_mul_sq_le_of_le_deriv_deriv (fun t _ => (hf t).hasDerivAt)
      (fun t _ => (hf' t).hasDerivAt) ha
  rcases le_total |y| R with hy | hy
  · -- the second derivative is at least `κ` between `y` and `x`
    have h1 := htan κ fun t ht => hfκ t (by
      linarith [abs_add_le y (t - y), add_sub_cancel y t, (abs_sub_left_of_mem_uIcc ht).trans hxy,
        congrArg abs (add_sub_cancel y t)])
    have h2 : c ^ 2 ≤ 2 * κ * (θ * ε) := by
      have h3 : ε * (D ^ 2 + 1) = 2 * κ * θ := div_mul_cancel₀ _ (by positivity)
      calc c ^ 2 ≤ (ε * D) ^ 2 := sq_le_sq' (abs_le.1 hc).1 (abs_le.1 hc).2
        _ ≤ ε * (ε * (D ^ 2 + 1)) := by linarith [sq_nonneg ε, mul_pow ε D 2]
        _ = 2 * κ * (θ * ε) := by rw [h3]; ring
    have h4 : c * (x - y) ≤ κ / 2 * (x - y) ^ 2 + θ * ε := by
      have h5 : 0 ≤ (κ * (x - y) - c) ^ 2 / (2 * κ) := by positivity
      have h6 : (κ * (x - y) - c) ^ 2 / (2 * κ) =
          κ / 2 * (x - y) ^ 2 + c ^ 2 / (2 * κ) - c * (x - y) := by
        field_simp
        ring
      linarith [(div_le_iff₀' (by positivity : 0 < 2 * κ)).2 h2]
    linarith [mul_le_mul_of_nonneg_left (Real.one_le_cosh y) (mul_pos hθ hε0).le]
  · -- the tangent is below `f`, and `cosh y` is large
    have h1 := htan 0 fun t _ => by
      obtain ⟨κ', hκ', ht⟩ := h |t|
      exact hκ'.le.trans (ht t le_rfl)
    have h2 : c * (x - y) ≤ ε * D * M := (le_abs_self _).trans ((abs_mul _ _).trans_le
      (mul_le_mul hc hxy (abs_nonneg _) ((abs_nonneg _).trans hc)))
    have h3 : D * M ≤ θ * Real.cosh y := (div_le_iff₀' hθ).1
      (hR.trans (Real.cosh_le_cosh.2 (by rwa [abs_of_nonneg hR0])))
    linarith [mul_le_mul_of_nonneg_left h3 hε0.le]

/-- A sum with coefficients that are defined by cases. -/
private theorem sum_range_succ_ite_mul {i r : ℕ} (hi : i ≤ r) (A B Φ : ℕ → ℝ) (w ε : ℝ) :
    ∑ p ∈ Finset.range (r + 1), ((if p < r then A p else 0) +
        ε * ((if p < i then B p else 0) + if p = i then w else 0)) * Φ p =
      ∑ p ∈ Finset.range r, A p * Φ p + ε * (w * Φ i + ∑ p ∈ Finset.range i, B p * Φ p) := by
  have h (n : ℕ) (hn : n ≤ r + 1) (C : ℕ → ℝ) : ∑ p ∈ Finset.range (r + 1),
      (if p < n then C p else 0) * Φ p = ∑ p ∈ Finset.range n, C p * Φ p := by
    refine (Finset.sum_subset (Finset.range_subset_range.2 hn) fun p _ hp => ?_).symm.trans
      (Finset.sum_congr rfl fun p hp => ?_)
    · rw [ite_eq_right (fun hp' => hp (Finset.mem_range.2 hp')), zero_mul]
    · rw [ite_eq_left (Finset.mem_range.1 hp)]
  simp only [add_mul, mul_assoc, mul_add, Finset.sum_add_distrib, ← Finset.mul_sum,
    h r r.le_succ, h i (hi.trans r.le_succ)]
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_range, Nat.lt_succ_of_le hi,
    ite_true]
  ring

/-- **The lower bound of the recursion with the slope `(1 + ε) U'`.** The slope is `1 + ε` times the
derivative at the first `i` levels, and it is constant at the later levels. Compared with the
tangent, the bound contains the new terms `ε J i` and `- Q E cosh (k y)`, where `Q cosh (k y)` is
the loss for the terminal function, `E` is an exponential function of the total variance, and
`J i = (∑ p ≥ i, g p) Φ i + ∑ p < i, g p Φ p` for `g p = (ζ p - ζ₀ p) δ p ^ 2` and for the second
moments `Φ p` of the derivative. -/
theorem affine_sub_le_parisiRecursion_of_level (hf : Differentiable ℝ f)
    (hD : ∀ x, |deriv f x| ≤ D) (hf' : Differentiable ℝ (deriv f))
    (hD₂ : ∀ x, |deriv (deriv f) x| ≤ D₂)
    (hL : ∀ (r : ℕ) (ζ δ : ℕ → ℝ), (∀ p < r, ζ p ∈ Icc (0 : ℝ) 1) →
      ∀ x, |deriv (deriv (parisiRecursion f r ζ δ)) x| ≤ L) (hQ : 0 ≤ Q)
    (h : ∀ c, |c| ≤ |ε| * D → ∀ x y, |x - y| ≤ M →
      f y + (deriv f y + c) * (x - y) - Q * Real.cosh (k * y) ≤ f x) :
    ∀ {i r : ℕ} {ζ ζ₀ : ℕ → ℝ} (δ : ℕ → ℝ), i ≤ r → (∀ p < r, 0 < ζ p) →
      (∀ p < r, ζ₀ p ∈ Icc (0 : ℝ) 1) → ∀ x y,
      |x - y| + D * ∑ p ∈ Finset.range r, δ p ^ 2 * |ζ p - ζ₀ p| ≤ M →
        parisiRecursion f r ζ₀ δ y + (1 + ε) * deriv (parisiRecursion f r ζ₀ δ) y * (x - y) +
            (∑ p ∈ Finset.range r,
              (ζ p - ζ₀ p) / 2 * δ p ^ 2 * parisiDerivSecondMoment f r ζ₀ δ p y +
              ε * ((∑ p ∈ Finset.Ico i r, (ζ p - ζ₀ p) * δ p ^ 2) *
                  parisiDerivSecondMoment f r ζ₀ δ i y +
                ∑ p ∈ Finset.range i,
                  (ζ p - ζ₀ p) * δ p ^ 2 * parisiDerivSecondMoment f r ζ₀ δ p y) -
              ∑ p ∈ Finset.range r, ζ₀ p ^ 2 / (2 * ζ p) * (δ p ^ 4 * L ^ 2) -
              Q * Real.exp ((k ^ 2 / 2 + |k| * D) * ∑ p ∈ Finset.range r, δ p ^ 2) *
                Real.cosh (k * y)) ≤
          parisiRecursion f r ζ δ x
  | 0, r, ζ, ζ₀, δ, _, hζ, hζ₀, x, y, hxy => by
    have hu := (parisiRecursion_derivative_bounds hf hD hf' hD₂ r ζ₀ δ).2.1 y
    set u := deriv (parisiRecursion f r ζ₀ δ) y with hu'
    have h1 := affine_sub_le_parisiRecursion hf hD hf' hD₂ hL (c := ε * u) hQ
      (h _ (by rw [abs_mul]; gcongr)) δ hζ hζ₀ x y hxy
    rw [Finset.range_eq_Ico] at h1 ⊢
    rw [parisiDerivSecondMoment_zero, ← hu', Finset.range_zero, Finset.sum_empty]
    linarith
  | i + 1, 0, _, _, _, hi, _, _, _, _, _ => absurd hi (Nat.not_succ_le_zero i)
  | i + 1, r + 1, ζ, ζ₀, δ, hi, hζ, hζ₀, x, y, hxy => by
    have hi := Nat.le_of_succ_le_succ hi
    have hu := (parisiRecursion_derivative_bounds hf hD hf' hD₂ (r + 1) ζ₀ δ).2.1 y
    have hshift : |(ζ 0 - ζ₀ 0) * δ 0 ^ 2 * deriv (parisiRecursion f (r + 1) ζ₀ δ) y| ≤
        D * (δ 0 ^ 2 * |ζ 0 - ζ₀ 0|) := by
      rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg (δ 0))]
      exact (mul_le_mul_of_nonneg_left hu (by positivity)).trans_eq (by ring)
    rw [Finset.sum_range_succ', mul_add] at hxy
    have hstep := affine_sub_cosh_le_parisiRecursion_succ hf hD hf' hD₂ hL le_rfl
      (hζ 0 r.succ_pos) hζ₀ δ
      (fun p => (if p < r then (ζ (p + 1) - ζ₀ (p + 1)) / 2 * δ (p + 1) ^ 2 else 0) +
        ε * ((if p < i then (ζ (p + 1) - ζ₀ (p + 1)) * δ (p + 1) ^ 2 else 0) +
          if p = i then ∑ q ∈ Finset.Ico i r, (ζ (q + 1) - ζ₀ (q + 1)) * δ (q + 1) ^ 2 else 0))
      (s := 1 + ε) (c := 0) (e := 0)
      (c₀ := ∑ p ∈ Finset.range r, ζ₀ (p + 1) ^ 2 / (2 * ζ (p + 1)) * (δ (p + 1) ^ 4 * L ^ 2))
      (k := k) (x := x) (y := y) (mul_nonneg hQ (Real.exp_pos ((k ^ 2 / 2 + |k| * D) *
        ∑ p ∈ Finset.range r, δ (p + 1) ^ 2)).le) fun z => by
      have hx : x + (ζ 0 - ζ₀ 0) * δ 0 ^ 2 * deriv (parisiRecursion f (r + 1) ζ₀ δ) y + δ 0 * z -
          (y + δ 0 * z) =
            x - y + (ζ 0 - ζ₀ 0) * δ 0 ^ 2 * deriv (parisiRecursion f (r + 1) ζ₀ δ) y := by ring
      have ih := affine_sub_le_parisiRecursion_of_level hf hD hf' hD₂ hL hQ h
        (fun p => δ (p + 1)) hi
        (fun p hp => hζ _ (Nat.succ_lt_succ hp)) (fun p hp => hζ₀ _ (Nat.succ_lt_succ hp))
        (x + (ζ 0 - ζ₀ 0) * δ 0 ^ 2 * deriv (parisiRecursion f (r + 1) ζ₀ δ) y + δ 0 * z)
        (y + δ 0 * z) (by rw [hx]; linarith [abs_add_le (x - y) ((ζ 0 - ζ₀ 0) * δ 0 ^ 2 *
          deriv (parisiRecursion f (r + 1) ζ₀ δ) y)])
      rw [hx] at ih
      rwa [sum_range_succ_ite_mul hi, zero_mul, add_zero, add_zero]
    rw [sum_range_succ_ite_mul hi (Φ := fun p => parisiDerivSecondMoment f (r + 1) ζ₀ δ (p + 1) y),
      Finset.sum_Ico_add' (fun q => (ζ q - ζ₀ q) * δ q ^ 2) i r 1] at hstep
    simp only [Finset.sum_range_succ', parisiDerivSecondMoment_zero, mul_add, Real.exp_add]
    linarith

variable {a b : ℝ}

/-- **The convexity of the recursion in the weights with a gain.** The gain `2 a b ε J i` is linear
in `ε`, and `Q cosh (k y)` is the loss of the terminal function for a change of the slope by
`ε D`. -/
private theorem parisiRecursion_combination_add_mul_sub_le (hf : Differentiable ℝ f)
    (hD : ∀ x, |deriv f x| ≤ D) (hf' : Differentiable ℝ (deriv f))
    (hD₂ : ∀ x, |deriv (deriv f) x| ≤ D₂)
    (hL : ∀ (r : ℕ) (ζ δ : ℕ → ℝ), (∀ p < r, ζ p ∈ Icc (0 : ℝ) 1) →
      ∀ x, |deriv (deriv (parisiRecursion f r ζ δ)) x| ≤ L) (hQ : 0 ≤ Q)
    (h : ∀ c, |c| ≤ |ε| * D → ∀ x y, |x - y| ≤ M →
      f y + (deriv f y + c) * (x - y) - Q * Real.cosh (k * y) ≤ f x) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) {i r : ℕ} (hi : i ≤ r) {ζ ζ' : ℕ → ℝ} (δ : ℕ → ℝ)
    (hζ : ∀ p < r, ζ p ∈ Ioc (0 : ℝ) 1) (hζ' : ∀ p < r, ζ' p ∈ Ioc (0 : ℝ) 1) (y : ℝ)
    (hM : D * ∑ p ∈ Finset.range r, δ p ^ 2 ≤ M) :
    parisiRecursion f r (fun p => a * ζ p + b * ζ' p) δ y +
        2 * (a * b * ε * ((∑ p ∈ Finset.Ico i r, (ζ p - ζ' p) * δ p ^ 2) *
            parisiDerivSecondMoment f r (fun p => a * ζ p + b * ζ' p) δ i y +
          ∑ p ∈ Finset.range i, (ζ p - ζ' p) * δ p ^ 2 *
            parisiDerivSecondMoment f r (fun p => a * ζ p + b * ζ' p) δ p y)) -
        Q * Real.exp ((k ^ 2 / 2 + |k| * D) * ∑ p ∈ Finset.range r, δ p ^ 2) *
          Real.cosh (k * y) -
        ∑ p ∈ Finset.range r, (a / (2 * ζ p) + b / (2 * ζ' p)) * (δ p ^ 4 * L ^ 2) ≤
      a * parisiRecursion f r ζ δ y + b * parisiRecursion f r ζ' δ y := by
  have hD0 : 0 ≤ D := (abs_nonneg _).trans (hD 0)
  have hz (p : ℕ) (hp : p < r) : a * ζ p + b * ζ' p ∈ Icc (0 : ℝ) 1 :=
    (convex_Icc (0 : ℝ) 1) (Ioc_subset_Icc_self (hζ p hp)) (Ioc_subset_Icc_self (hζ' p hp)) ha hb
      hab
  have hM' {ξ : ℕ → ℝ} (hξ : ∀ p < r, ξ p ∈ Ioc (0 : ℝ) 1) : |y - y| +
      D * ∑ p ∈ Finset.range r, δ p ^ 2 * |ξ p - (a * ζ p + b * ζ' p)| ≤
        M := by
    rw [sub_self, abs_zero, zero_add]
    refine le_trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p hp => mul_le_of_le_one_right
      (sq_nonneg _) ?_) hD0) hM
    have h1 := hξ p (Finset.mem_range.1 hp)
    have h2 := hz p (Finset.mem_range.1 hp)
    exact abs_le.2 ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩
  have h1 := affine_sub_le_parisiRecursion_of_level hf hD hf' hD₂ hL hQ h δ hi
    (fun p hp => (hζ p hp).1) hz y y (hM' hζ)
  have h2 := affine_sub_le_parisiRecursion_of_level hf hD hf' hD₂ (ε := -ε) hL hQ
    (by simpa only [abs_neg] using h) δ hi (fun p hp => (hζ' p hp).1) hz y y (hM' hζ')
  have h3 := add_le_add (mul_le_mul_of_nonneg_left h1 ha) (mul_le_mul_of_nonneg_left h2 hb)
  have e1 (p : ℕ) : ζ p - (a * ζ p + b * ζ' p) = b * (ζ p - ζ' p) := by
    linear_combination -ζ p * hab
  have e2 (p : ℕ) : ζ' p - (a * ζ p + b * ζ' p) = -a * (ζ p - ζ' p) := by
    linear_combination -ζ' p * hab
  have hE := sum_error_combination_le (L := L) ha hb hab δ hζ hζ'
  simp only [e1, e2, sub_self, mul_zero, add_zero, mul_assoc, mul_div_assoc, ← Finset.mul_sum]
    at h3 hE ⊢
  set U := parisiRecursion f r (fun p => a * ζ p + b * ζ' p) δ y
  set P := Real.exp _ * _
  linear_combination h3 + hE + (Q * P - U) * hab

/-- **The convexity of the recursion in the weights with a gain for every level.** For every `i ≤ r`
the convex combination of the values for the weights `ζ` and `ζ'` is larger than the value for the
convex combination of the weights by `2 a b ε |J i|`, up to a loss and an error of the order `∑ p, δ
p ^ 4`. Here `J i = (∑ p ≥ i, g p) Φ i + ∑ p < i, g p Φ p` for `g p = (ζ p - ζ' p) δ p ^ 2` and for
the second moments `Φ p` of the derivative. The loss is `Q E cosh (k y)`, where `Q cosh (k y)` is
the loss of the terminal function for a change of the slope by `ε D`, and `E` is an exponential
function of the total variance. -/
theorem parisiRecursion_combination_add_mul_abs_sub_le (hf : Differentiable ℝ f)
    (hD : ∀ x, |deriv f x| ≤ D) (hf' : Differentiable ℝ (deriv f))
    (hD₂ : ∀ x, |deriv (deriv f) x| ≤ D₂)
    (hL : ∀ (r : ℕ) (ζ δ : ℕ → ℝ), (∀ p < r, ζ p ∈ Icc (0 : ℝ) 1) →
      ∀ x, |deriv (deriv (parisiRecursion f r ζ δ)) x| ≤ L) (hQ : 0 ≤ Q)
    (h : ∀ c, |c| ≤ |ε| * D → ∀ x y, |x - y| ≤ M →
      f y + (deriv f y + c) * (x - y) - Q * Real.cosh (k * y) ≤ f x) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) {i r : ℕ} (hi : i ≤ r) {ζ ζ' : ℕ → ℝ} (δ : ℕ → ℝ)
    (hζ : ∀ p < r, ζ p ∈ Ioc (0 : ℝ) 1) (hζ' : ∀ p < r, ζ' p ∈ Ioc (0 : ℝ) 1) (y : ℝ)
    (hM : D * ∑ p ∈ Finset.range r, δ p ^ 2 ≤ M) :
    parisiRecursion f r (fun p => a * ζ p + b * ζ' p) δ y +
        2 * (a * b * ε * |(∑ p ∈ Finset.Ico i r, (ζ p - ζ' p) * δ p ^ 2) *
            parisiDerivSecondMoment f r (fun p => a * ζ p + b * ζ' p) δ i y +
          ∑ p ∈ Finset.range i, (ζ p - ζ' p) * δ p ^ 2 *
            parisiDerivSecondMoment f r (fun p => a * ζ p + b * ζ' p) δ p y|) -
        Q * Real.exp ((k ^ 2 / 2 + |k| * D) * ∑ p ∈ Finset.range r, δ p ^ 2) *
          Real.cosh (k * y) -
        ∑ p ∈ Finset.range r, (a / (2 * ζ p) + b / (2 * ζ' p)) * (δ p ^ 4 * L ^ 2) ≤
      a * parisiRecursion f r ζ δ y + b * parisiRecursion f r ζ' δ y := by
  have h1 := parisiRecursion_combination_add_mul_sub_le hf hD hf' hD₂ hL hQ h ha hb hab hi δ hζ hζ'
    y hM
  have h2 := parisiRecursion_combination_add_mul_sub_le (ε := -ε) hf hD hf' hD₂ hL hQ
    (by simpa only [abs_neg] using h) ha hb hab hi δ hζ hζ' y hM
  rcases abs_cases ((∑ p ∈ Finset.Ico i r, (ζ p - ζ' p) * δ p ^ 2) *
      parisiDerivSecondMoment f r (fun p => a * ζ p + b * ζ' p) δ i y +
    ∑ p ∈ Finset.range i, (ζ p - ζ' p) * δ p ^ 2 *
      parisiDerivSecondMoment f r (fun p => a * ζ p + b * ζ' p) δ p y) with ⟨h3, -⟩ | ⟨h3, -⟩
  · rwa [h3]
  · rw [h3]
    linarith

/-- **The numbers `J i` cannot all be small.** Let `J i = (∑ p ≥ i, g p) Φ i + ∑ p < i, g p Φ p`,
let the increments of `Φ` be at least `η v p`, and let `g p ≥ d v p` for `i₀ ≤ p < i₄`. Suppose that
the sums of `v` over the four intervals between `i₀ ≤ i₁ ≤ i₂ ≤ i₃ ≤ i₄` are at least `l`. Then
`|J i| ≥ d η l² / 2` for some `i`. The bound does not depend on the number of the levels. -/
theorem exists_mul_le_abs_weighted_second_moments {r : ℕ} {g v Φ : ℕ → ℝ} {d η l : ℝ} (hd : 0 ≤ d)
    (hη : 0 ≤ η) (hl : 0 ≤ l) (hv : ∀ p, 0 ≤ v p) (hΦ : ∀ p < r, η * v p ≤ Φ (p + 1) - Φ p)
    {i₀ i₁ i₂ i₃ i₄ : ℕ} (h01 : i₀ ≤ i₁) (h12 : i₁ ≤ i₂) (h23 : i₂ ≤ i₃) (h34 : i₃ ≤ i₄)
    (h4 : i₄ ≤ r) (hg : ∀ p ∈ Finset.Ico i₀ i₄, d * v p ≤ g p)
    (hl1 : l ≤ ∑ p ∈ Finset.Ico i₀ i₁, v p) (hl2 : l ≤ ∑ p ∈ Finset.Ico i₁ i₂, v p)
    (hl3 : l ≤ ∑ p ∈ Finset.Ico i₂ i₃, v p) (hl4 : l ≤ ∑ p ∈ Finset.Ico i₃ i₄, v p) :
    ∃ i ≤ r, d * η * l ^ 2 / 2 ≤
      |(∑ p ∈ Finset.Ico i r, g p) * Φ i + ∑ p ∈ Finset.range i, g p * Φ p| := by
  set φ : ℕ → ℝ := fun i => ∑ p ∈ Finset.Ico i r, g p with hφ
  set J : ℕ → ℝ := fun i => φ i * Φ i + ∑ p ∈ Finset.range i, g p * Φ p with hJ
  have hstep (p : ℕ) (hp : p < r) : J (p + 1) - J p = φ (p + 1) * (Φ (p + 1) - Φ p) := by
    have h : φ p = g p + φ (p + 1) := Finset.sum_eq_sum_Ico_succ_bot hp g
    simp only [hJ, h, Finset.sum_range_succ]
    ring
  have hsum (s w : ℝ) (hw : 0 ≤ w) {m n : ℕ} (hmn : m ≤ n) (hn : n ≤ r)
      (h : ∀ p, m ≤ p → p < n → w ≤ s * φ (p + 1)) :
      w * (η * ∑ p ∈ Finset.Ico m n, v p) ≤ s * (J n - J m) := by
    rw [← Finset.sum_Ico_sub J hmn, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun p hp => ?_
    have hp := Finset.mem_Ico.1 hp
    rw [hstep p (hp.2.trans_le hn), ← mul_assoc s]
    have h1 := h p hp.1 hp.2
    exact mul_le_mul h1 (hΦ p (hp.2.trans_le hn)) (mul_nonneg hη (hv p)) (hw.trans h1)
  have hmono {m n : ℕ} (hm : i₀ ≤ m) (hmn : m ≤ n) (hn : n ≤ i₄) :
      φ n + d * ∑ p ∈ Finset.Ico m n, v p ≤ φ m := by
    have h : φ m = ∑ p ∈ Finset.Ico m n, g p + φ n :=
      (Finset.sum_Ico_consecutive g hmn (hn.trans h4)).symm
    rw [h, Finset.mul_sum, add_comm]
    exact add_le_add_left (Finset.sum_le_sum fun p hp => hg p (Finset.Ico_subset_Ico hm hn hp)) _
  have hnn (m n : ℕ) : 0 ≤ d * ∑ p ∈ Finset.Ico m n, v p :=
    mul_nonneg hd (Finset.sum_nonneg fun p _ => hv p)
  have hhalf {m n : ℕ} (hm : m ≤ r) (hn : n ≤ r) (h : d * l * (η * l) ≤ J n - J m) :
      ∃ i ≤ r, d * η * l ^ 2 / 2 ≤ |J i| := by
    by_contra! hcon
    have h1 := (abs_lt.1 (hcon m hm)).1
    have h2 := (abs_lt.1 (hcon n hn)).2
    linarith [show d * l * (η * l) = d * η * l ^ 2 by ring]
  have hdl := mul_nonneg hd hl
  rcases le_total 0 (φ i₂) with h0 | h0
  · refine hhalf (h01.trans (by omega)) (by omega) (le_trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hl1 hη) hdl) ((hsum 1 (d * l) hdl h01 (by omega)
        fun p hp hp' => ?_).trans_eq (one_mul _)))
    have h1 := hmono (m := p + 1) (n := i₁) (by omega) hp' (by omega)
    have h2 := hmono h01 h12 (h23.trans h34)
    linarith [hnn (p + 1) i₁, mul_le_mul_of_nonneg_left hl2 hd]
  · refine hhalf (n := i₃) (m := i₄) h4 (h34.trans h4) (le_trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hl4 hη) hdl) ((hsum (-1) (d * l) hdl h34 h4
        fun p hp hp' => ?_).trans_eq (by ring)))
    have h1 := hmono (m := i₃) (n := p + 1) (by omega) (by omega) hp'
    have h2 := hmono (h01.trans h12) h23 h34
    linarith [hnn i₃ (p + 1), mul_le_mul_of_nonneg_left hl3 hd]

end SpinGlasses
