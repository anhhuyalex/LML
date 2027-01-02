/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Tactic.LinearCombination

/-!
# The rate function `K exp (-x / K)`

Exponentially small probabilities are often stated with one constant, as `K exp (-x / K)`. The first
lemmas have explicit constants: the constant can be increased, finite sums add the constants, and
the bound is trivial for `x ≤ K` when `e ≤ K`. The other lemmas give some constant. They also absorb
linear prefactors.

## Main results

* `Real.mul_exp_neg_div_le_mul_exp_neg_div`: `K exp (-x / K)` increases with `K`.
* `Real.mul_exp_neg_div_add_mul_exp_neg_div_le`: a sum of two such bounds is such a bound.
* `Real.sum_mul_exp_neg_div_le`: a finite sum of such bounds is such a bound.
* `Real.one_le_mul_exp_neg_div`: `1 ≤ K exp (-x / K)` for `e ≤ K` and `x ≤ K`.
* `Real.exists_forall_le_mul_exp_neg_div_of_lt`: a bound for probabilities that holds for `x > x₀`
  holds for all `x ≥ 0`, with a larger constant.
* `Real.exists_add_le_mul_exp_neg_div`: the sum of two functions with such bounds has one.
* `Real.exists_add_mul_mul_exp_neg_le`: a linear prefactor is absorbed,
  `(A + B N) exp (-(θ N)) ≤ K exp (-(N / K))` for `A, B ≥ 0` and `θ > 0`.
* `Real.exists_sum_add_mul_mul_exp_neg_le`: the same for a finite sum of such terms.
* `Real.exists_mul_exp_neg_div_ge_add`: the case of two terms without linear prefactor.
* `Real.exists_eventually_exp_neg_add_exp_neg_le`: the sum of `exp (-(a n))` and `exp (-(c n))` is
  at most `exp (-(d n))` for some `d > 0` and all large `n`.
-/

public section

namespace Real

/-- For `0 ≤ x`, the bound `K exp (-x / K)` increases with `K > 0`. -/
theorem mul_exp_neg_div_le_mul_exp_neg_div {x K L : ℝ} (hK : 0 < K) (hKL : K ≤ L) (hx : 0 ≤ x) :
    K * exp (-x / K) ≤ L * exp (-x / L) := by
  refine mul_le_mul hKL (exp_le_exp.2 ?_) (exp_pos _).le (hK.le.trans hKL)
  rw [neg_div, neg_div, neg_le_neg_iff]
  exact div_le_div_of_nonneg_left hx hK hKL

/-- The bound `K exp (-x / K)` is at least one for `e ≤ K` and `x ≤ K`. -/
theorem one_le_mul_exp_neg_div {x K : ℝ} (hK : exp 1 ≤ K) (hx : x ≤ K) :
    1 ≤ K * exp (-x / K) := by
  have hK0 : 0 < K := (exp_pos 1).trans_le hK
  have h1 : -1 ≤ -x / K := by
    rw [neg_div, neg_le_neg_iff]
    exact (div_le_one hK0).2 hx
  calc (1 : ℝ) = exp 1 * exp (-1) := by rw [← exp_add]; simp
    _ ≤ K * exp (-x / K) := mul_le_mul hK (exp_le_exp.2 h1) (exp_pos _).le hK0.le

/-- A sum of two exponentially small bounds is such a bound, with the sum of the constants. -/
theorem mul_exp_neg_div_add_mul_exp_neg_div_le {x K L : ℝ} (hK : 0 < K) (hL : 0 < L) (hx : 0 ≤ x) :
    K * exp (-x / K) + L * exp (-x / L) ≤ (K + L) * exp (-x / (K + L)) := by
  have h {J : ℝ} (hJ : 0 < J) (hle : J ≤ K + L) : exp (-x / J) ≤ exp (-x / (K + L)) := by
    rw [exp_le_exp, neg_div, neg_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_left hx hJ hle
  rw [add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (h hK (le_add_of_nonneg_right hL.le)) hK.le)
    (mul_le_mul_of_nonneg_left (h hL (le_add_of_nonneg_left hK.le)) hL.le)

/-- A finite sum of exponentially small bounds is such a bound, with the sum of the constants. -/
theorem sum_mul_exp_neg_div_le {ι : Type*} {s : Finset ι} {K : ι → ℝ} {x : ℝ}
    (hK : ∀ i ∈ s, 0 < K i) (hx : 0 ≤ x) :
    ∑ i ∈ s, K i * exp (-x / K i) ≤ (∑ i ∈ s, K i) * exp (-x / ∑ i ∈ s, K i) := by
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) (hK i hi).le
  rw [neg_div, neg_div, neg_le_neg_iff]
  exact div_le_div_of_nonneg_left hx (hK i hi)
    (Finset.single_le_sum (fun j hj => (hK j hj).le) hi)

/-! ### Bounds with some constant -/

/-- **Small sizes can be ignored.** A bound `p ≤ K₀ exp (-x / K₀)` for numbers `p ≤ 1` and sizes
`x > x₀` gives a bound for all `x ≥ 0`, with a constant `K` that depends only on `K₀` and `x₀`. -/
theorem exists_forall_le_mul_exp_neg_div_of_lt (x₀ : ℝ) {K₀ : ℝ} (hK₀ : 0 < K₀) :
    ∃ K, 0 < K ∧ ∀ x p : ℝ, 0 ≤ x → p ≤ 1 → (x₀ < x → p ≤ K₀ * exp (-x / K₀)) →
      p ≤ K * exp (-x / K) := by
  refine ⟨max K₀ (max (exp 1) x₀), lt_max_of_lt_left hK₀, fun x p hx hp h => ?_⟩
  rcases le_or_gt x x₀ with hx₀ | hx₀
  · exact hp.trans (one_le_mul_exp_neg_div ((le_max_left _ _).trans (le_max_right _ _))
      (hx₀.trans ((le_max_right _ _).trans (le_max_right _ _))))
  · exact (h hx₀).trans (mul_exp_neg_div_le_mul_exp_neg_div hK₀ (le_max_left _ _) hx)

/-- **Two exponential rates combine:** if `f N ≤ K₁ exp (-(N / K₁))` and
`g N ≤ K₂ exp (-(N / K₂))` for `N ≥ 0`, then `f N + g N ≤ K exp (-(N / K))` with `K = K₁ + K₂`. -/
theorem exists_add_le_mul_exp_neg_div {f g : ℝ → ℝ}
    (hf : ∃ K, 0 < K ∧ ∀ N, 0 ≤ N → f N ≤ K * exp (-(N / K)))
    (hg : ∃ K, 0 < K ∧ ∀ N, 0 ≤ N → g N ≤ K * exp (-(N / K))) :
    ∃ K, 0 < K ∧ ∀ N, 0 ≤ N → f N + g N ≤ K * exp (-(N / K)) := by
  obtain ⟨K₁, hK₁, hf⟩ := hf
  obtain ⟨K₂, hK₂, hg⟩ := hg
  refine ⟨K₁ + K₂, add_pos hK₁ hK₂, fun N hN => (add_le_add (hf N hN) (hg N hN)).trans ?_⟩
  simpa only [neg_div] using mul_exp_neg_div_add_mul_exp_neg_div_le hK₁ hK₂ hN

/-- **A linear prefactor is absorbed by an exponential.** For `θ > 0` and `A, B ≥ 0` there is
`K > 0` with `(A + B N) exp (-(θ N)) ≤ K exp (-(N / K))` for every `N ≥ 0`. -/
theorem exists_add_mul_mul_exp_neg_le {θ A B : ℝ} (hθ : 0 < θ) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    ∃ K, 0 < K ∧ ∀ N, 0 ≤ N → (A + B * N) * exp (-(θ * N)) ≤ K * exp (-(N / K)) := by
  refine ⟨max (A + 2 * B / θ) (2 / θ), lt_max_of_lt_right (by positivity), fun N hN => ?_⟩
  set K := max (A + 2 * B / θ) (2 / θ) with hK
  have hK1 : A + 2 * B / θ ≤ K := le_max_left _ _
  have hK2 : 2 / θ ≤ K := le_max_right _ _
  have hKpos : 0 < K := lt_of_lt_of_le (by positivity) hK2
  -- `N ≤ (2 / θ) exp (θ N / 2)` and `exp (-(θ N)) = exp (-(θ N / 2))²`
  have hn : N ≤ 2 / θ * exp (θ * N / 2) := by
    have := add_one_le_exp (θ * N / 2)
    rw [div_mul_eq_mul_div, le_div_iff₀ hθ]
    nlinarith [exp_pos (θ * N / 2)]
  have hexp : exp (-(θ * N)) = exp (-(θ * N / 2)) * exp (-(θ * N / 2)) := by
    rw [← exp_add]; ring_nf
  have hmono : exp (-(θ * N / 2)) ≤ exp (-(N / K)) := by
    refine exp_le_exp.2 (neg_le_neg ?_)
    rw [div_le_iff₀ hKpos]
    have h2 : 2 / θ * θ = 2 := by field_simp
    nlinarith [mul_le_mul_of_nonneg_left hK2 hN]
  have hE1 : exp (θ * N / 2) * exp (-(θ * N / 2)) = 1 := by rw [← exp_add]; simp
  have hle1 : exp (-(θ * N / 2)) ≤ 1 := exp_le_one_iff.2 (by nlinarith)
  calc (A + B * N) * exp (-(θ * N))
      ≤ (A + B * (2 / θ * exp (θ * N / 2))) * exp (-(θ * N)) := by gcongr
    _ = (A * exp (-(θ * N / 2)) + B * (2 / θ)) * exp (-(θ * N / 2)) := by
        rw [hexp]; linear_combination (B * (2 / θ) * exp (-(θ * N / 2))) * hE1
    _ ≤ (A + B * (2 / θ)) * exp (-(θ * N / 2)) := by
        gcongr
        exact mul_le_of_le_one_right hA hle1
    _ = (A + 2 * B / θ) * exp (-(θ * N / 2)) := by ring
    _ ≤ K * exp (-(N / K)) := by gcongr

/-- **Finitely many exponential tails with linear prefactors are dominated by one:** for
`A i, B i ≥ 0` and `θ i > 0` there is `K > 0` with
`∑ i ∈ s, (A i + B i N) exp (-(θ i N)) ≤ K exp (-(N / K))` for every `N ≥ 0`. -/
theorem exists_sum_add_mul_mul_exp_neg_le {ι : Type*} (s : Finset ι) {θ A B : ι → ℝ}
    (hθ : ∀ i ∈ s, 0 < θ i) (hA : ∀ i ∈ s, 0 ≤ A i) (hB : ∀ i ∈ s, 0 ≤ B i) :
    ∃ K, 0 < K ∧ ∀ N, 0 ≤ N →
      ∑ i ∈ s, (A i + B i * N) * exp (-(θ i * N)) ≤ K * exp (-(N / K)) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, one_pos, fun N _ => by simpa using (exp_pos _).le⟩
  | insert i s hi ih =>
    simp only [Finset.mem_insert, forall_eq_or_imp] at hθ hA hB
    simp only [Finset.sum_insert hi]
    exact exists_add_le_mul_exp_neg_div (f := fun N => (A i + B i * N) * exp (-(θ i * N)))
      (exists_add_mul_mul_exp_neg_le hθ.1 hA.1 hB.1) (ih hθ.2 hA.2 hB.2)

/-- Two exponential tails `C₁ exp (-N θ₁) + C₂ exp (-N θ₂)` are bounded by `K exp (-N / K)` for one
`K > 0` and all `N ≥ 0`. -/
theorem exists_mul_exp_neg_div_ge_add {C₁ C₂ θ₁ θ₂ : ℝ} (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂) :
    ∃ K : ℝ, 0 < K ∧ ∀ N : ℝ, 0 ≤ N →
      C₁ * Real.exp (-(N * θ₁)) + C₂ * Real.exp (-(N * θ₂)) ≤ K * Real.exp (-(N / K)) := by
  obtain ⟨K, hK, h⟩ := exists_add_le_mul_exp_neg_div
    (exists_add_mul_mul_exp_neg_le hθ₁ hC₁ le_rfl) (exists_add_mul_mul_exp_neg_le hθ₂ hC₂ le_rfl)
  refine ⟨K, hK, fun N hN => ?_⟩
  simpa only [zero_mul, add_zero, mul_comm θ₁ N, mul_comm θ₂ N] using h N hN

/-- **Two exponential rates without prefactors combine:** for `a, c > 0` there is `d > 0` with
`exp (-(a n)) + exp (-(c n)) ≤ exp (-(d n))` for all large `n`. -/
theorem exists_eventually_exp_neg_add_exp_neg_le {a c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    ∃ d > 0, ∀ᶠ n : ℕ in Filter.atTop, exp (-(a * n)) + exp (-(c * n)) ≤ exp (-(d * n)) := by
  have hd : 0 < min a c / 2 := by positivity
  refine ⟨min a c / 2, hd, ?_⟩
  filter_upwards [(tendsto_exp_neg_atTop_nhds_zero.comp
    (tendsto_natCast_atTop_atTop.const_mul_atTop hd)).eventually_le_const
      (by positivity : (0 : ℝ) < 1 / 2)] with n hn
  have h {r : ℝ} (hr : min a c ≤ r) :
      exp (-(r * n)) ≤ exp (-(min a c / 2 * n)) * exp (-(min a c / 2 * n)) := by
    rw [← exp_add, exp_le_exp]
    linarith [mul_le_mul_of_nonneg_right hr (n.cast_nonneg (α := ℝ))]
  have h1 := mul_le_mul_of_nonneg_right hn (exp_pos (-(min a c / 2 * n))).le
  simp only [Function.comp_apply] at h1
  linarith [h (min_le_left a c), h (min_le_right a c)]

end Real
