/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Moments.GaussianClassMoments
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.IntegrationByParts.GaussianStein
import LeanMachineLearning.ForMathlib.Data.Nat.Recurrence
public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Gaussian class-product reference for a two-factor moment recurrence

A family `F` of mixed moments indexed by finite sets of factors satisfies, for a selected
factor `p`, an approximate recurrence that deletes `p` and a partner `u` of the same class and
multiplies by `(class size - 1) * c / (N + 1)`. Then `F` agrees, up to the usual
`(N+1)^(-(card + 1)/2)` error, with the product of centered Gaussian moments of the class sizes
times the moment of the unselected factors. This is the common reference step of the three
inductions of Talagrand, Section 1.10 (Propositions 1.10.4, 1.10.5 and the `T` step). For a single
sequence of moments, `exists_gaussian_moment_error_smul_of_recurrence` is the case of one class.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace ProbabilityTheory

/-- The scaled Gaussian moments satisfy the two-step recurrence `a(n+2) = (n+1) s² a(n)`. -/
theorem integral_pow_add_two_scaled_gaussianReal (s : ℝ) (n : ℕ) :
    ∫ x : ℝ, (s * x) ^ (n + 2) ∂(gaussianReal 0 1) =
      (n + 1 : ℝ) * s ^ 2 * ∫ x : ℝ, (s * x) ^ n ∂(gaussianReal 0 1) := by
  simp only [mul_pow]
  rw [integral_const_mul, integral_const_mul, integral_pow_add_two_gaussianReal]
  ring

/-- Scaled Gaussian moments of odd order vanish. -/
theorem integral_pow_scaled_gaussianReal_of_odd (s : ℝ) {m : ℕ} (hm : Odd m) :
    ∫ x : ℝ, (s * x) ^ m ∂(gaussianReal 0 1) = 0 := by
  apply Nat.eq_zero_of_odd_of_two_step_mul
    (a := fun n => ∫ x : ℝ, (s * x) ^ n ∂gaussianReal 0 1)
    (c := fun n => (n + 1 : ℝ) * s ^ 2) ?_ ?_ hm
  · simp only [pow_one]
    rw [integral_const_mul, integral_id_gaussianReal, mul_zero]
  · exact integral_pow_add_two_scaled_gaussianReal s

/-- The square-root and variance-power presentations of a Gaussian moment agree.
Odd moments vanish, so the integer division in the variance power causes no loss. -/
theorem integral_pow_sqrt_mul_gaussianReal {v : ℝ} (hv : 0 ≤ v) (n : ℕ) :
    (∫ x : ℝ, (Real.sqrt v * x) ^ n ∂gaussianReal 0 1) =
      (∫ x : ℝ, x ^ n ∂gaussianReal 0 1) * v ^ (n / 2) := by
  rcases Nat.even_or_odd n with he | ho
  · obtain ⟨k, rfl⟩ := he
    simp only [mul_pow, integral_const_mul]
    rw [show (k + k) / 2 = k by omega, show k + k = 2 * k by omega,
      pow_mul, Real.sq_sqrt hv, mul_comm]
  · rw [integral_pow_scaled_gaussianReal_of_odd _ ho]
    have hz := integral_pow_scaled_gaussianReal_of_odd (1 : ℝ) ho
    simp only [one_mul] at hz
    rw [hz, zero_mul]

/-- The second moment of `√v` times a standard Gaussian variable is `v`. -/
theorem integral_sq_sqrt_mul_gaussianReal {v : ℝ} (hv : 0 ≤ v) :
    ∫ x : ℝ, (√v * x) ^ 2 ∂gaussianReal 0 1 = v := by
  simpa [Real.sq_sqrt hv] using integral_pow_add_two_scaled_gaussianReal √v 0

/-- A product of Gaussian moments in which one factor is a second moment and the others are of
order zero is the variance. -/
theorem prod_integral_sqrt_mul_pow_ite_gaussianReal {K : Type*} [Fintype K] [DecidableEq K]
    (k₀ : K) {v : ℝ} (hv : 0 ≤ v) :
    ∏ k : K, ∫ z : ℝ, (√v * z) ^ (if k₀ = k then 2 else 0) ∂gaussianReal 0 1 = v := by
  rw [Finset.prod_eq_single k₀ (fun k _ hk => by simp [hk.symm]) (by simp), ite_eq_left rfl,
    integral_sq_sqrt_mul_gaussianReal hv]

/-- **Gaussian reference for a two-factor recurrence, for a coefficient of any sign.** Let `P`
select the factors that carry a class `label`. Suppose that for every selected `p`, every partner
`u` of the same class (whenever one exists) and every parameter the moment `F s` equals
`(class size - 1) * c / (N + 1)` times `F ((s.erase p).erase u)`, up to a prescribed error.
Then, for every finite factor set `s`, `F s` is within `K / (N+1)^((card s + 1) / 2)` of the
product over classes `k` of `(∫ x ^ (class size) dγ) (c / (N+1)) ^ (class size / 2)` times `F` of
the unselected factors. The constant `K` precedes the parameter and `N`. The moments take values
in any real normed space. The recurrence is only needed on the subsets of the given set `s`. -/
theorem exists_gaussian_class_moment_error_of_abs_smul
    {J ι Θ E : Type*} [DecidableEq J] [DecidableEq ι] [Fintype ι] [NormedAddCommGroup E]
    [NormedSpace ℝ E] (P : J → Prop) [DecidablePred P]
    (label : J → ι) (valid : Θ → Prop) (F : Θ → ℕ → Finset J → E) (c : Θ → ℝ) (B : ℝ)
    (hc : ∀ θ, valid θ → |c θ| ≤ B)
    (s : Finset J) (hF : ∀ s' ⊆ s, ∀ p u : J, p ∈ s' → P p → u ∈ s' →
      (((s'.filter fun j => P j ∧ label j = label p).erase p).Nonempty →
        u ∈ (s'.filter fun j => P j ∧ label j = label p).erase p) →
      ∃ K : ℝ, 0 ≤ K ∧ ∀ θ, valid θ → ∀ N : ℕ,
        ‖F θ N s' - ((((s'.filter fun j => P j ∧ label j = label p).card - 1 : ℕ) : ℝ) *
          c θ / (N + 1 : ℝ)) • F θ N ((s'.erase p).erase u)‖ ≤
          K / (N + 1 : ℝ) ^ (((s'.card + 1 : ℕ) : ℝ) / 2)) :
    ∃ K : ℝ, 0 < K ∧ ∀ θ, valid θ → ∀ N : ℕ,
      ‖F θ N s - (∏ k : ι, (∫ x : ℝ, x ^ (s.filter fun j => P j ∧ label j = k).card
          ∂(gaussianReal 0 1)) *
            (c θ / (N + 1 : ℝ)) ^ ((s.filter fun j => P j ∧ label j = k).card / 2)) •
        F θ N (s.filter fun j => ¬P j)‖ ≤
        K / (N + 1 : ℝ) ^ (((s.card + 1 : ℕ) : ℝ) / 2) := by
  let cls : Finset J → J → Finset J := fun s p => s.filter fun j => P j ∧ label j = label p
  let u₀ : Finset J → J → J := fun s p =>
    if h : (cls s p).erase p |>.Nonempty then h.choose else p
  have hu₀ : ∀ s p, ((cls s p).erase p).Nonempty → u₀ s p ∈ (cls s p).erase p := fun s p h => by
    simp only [u₀, dite_eq_left h]
    exact h.choose_spec
  have hmem : ∀ s p, p ∈ s → u₀ s p ∈ s := by
    intro s p hp
    by_cases hne : ((cls s p).erase p).Nonempty
    · exact (Finset.mem_filter.mp (Finset.mem_erase.mp (hu₀ s p hne)).2).1
    · simp only [u₀, dite_eq_right hne]
      exact hp
  exact exists_finset_gaussian_class_moment_error_normalized_smul P label valid F c B hc
    (fun _ N => N + 1) (fun _ _ N => by positivity) u₀ s (fun s _ p _ _ => hu₀ s p)
    fun s hs p hp hP => hF s hs p (u₀ s p) hp hP (hmem s p hp) (hu₀ s p)

/-- **Gaussian reference for a two-factor recurrence,** for a nonnegative coefficient: the
reference is the product over classes of the Gaussian moments `∫ (√(c/(N+1)) x)^(class size) dγ`
(`exists_gaussian_class_moment_error_of_abs_smul`). The moments take values in any real normed
space. -/
theorem exists_gaussian_class_moment_error_smul
    {J ι Θ E : Type*} [DecidableEq J] [DecidableEq ι] [Fintype ι] [NormedAddCommGroup E]
    [NormedSpace ℝ E] (P : J → Prop) [DecidablePred P]
    (label : J → ι) (valid : Θ → Prop) (F : Θ → ℕ → Finset J → E) (c : Θ → ℝ) (B : ℝ)
    (hc0 : ∀ θ, valid θ → 0 ≤ c θ) (hc : ∀ θ, valid θ → |c θ| ≤ B)
    (s : Finset J) (hF : ∀ s' ⊆ s, ∀ p u : J, p ∈ s' → P p → u ∈ s' →
      (((s'.filter fun j => P j ∧ label j = label p).erase p).Nonempty →
        u ∈ (s'.filter fun j => P j ∧ label j = label p).erase p) →
      ∃ K : ℝ, 0 ≤ K ∧ ∀ θ, valid θ → ∀ N : ℕ,
        ‖F θ N s' - ((((s'.filter fun j => P j ∧ label j = label p).card - 1 : ℕ) : ℝ) *
          c θ / (N + 1 : ℝ)) • F θ N ((s'.erase p).erase u)‖ ≤
          K / (N + 1 : ℝ) ^ (((s'.card + 1 : ℕ) : ℝ) / 2)) :
    ∃ K : ℝ, 0 < K ∧ ∀ θ, valid θ → ∀ N : ℕ,
      ‖F θ N s - (∏ k : ι, ∫ x : ℝ,
          (Real.sqrt (c θ / (N + 1 : ℝ)) * x) ^
            (s.filter fun j => P j ∧ label j = k).card ∂(gaussianReal 0 1)) •
        F θ N (s.filter fun j => ¬P j)‖ ≤
        K / (N + 1 : ℝ) ^ (((s.card + 1 : ℕ) : ℝ) / 2) := by
  obtain ⟨K, hK0, hK⟩ := exists_gaussian_class_moment_error_of_abs_smul P label valid F c B hc s hF
  refine ⟨K, hK0, fun θ hθ N => ?_⟩
  have hv : 0 ≤ c θ / (N + 1 : ℝ) := div_nonneg (hc0 θ hθ) (by positivity)
  simp_rw [integral_pow_sqrt_mul_gaussianReal hv]
  exact hK θ hθ N

/-- **Gaussian moments from their recurrence, up to an error.** If a sequence `ν θ N` with values in
a real normed space satisfies `ν k = (k - 1) c / (N + 1) ν (k - 2) + O((N + 1) ^ (-(k + 1) / 2))`
for `k ≥ 1`, then `ν k` is the `k`-th moment of a centred Gaussian variable of variance
`c / (N + 1)`, times `ν 0`, up to an error of the same order. The constants are uniform in the
parameter `θ`. -/
theorem exists_gaussian_moment_error_smul_of_recurrence
    {Θ E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (valid : Θ → Prop)
    (ν : Θ → ℕ → ℕ → E) (c : Θ → ℝ) (B : ℝ) (hc0 : ∀ θ, valid θ → 0 ≤ c θ)
    (hc : ∀ θ, valid θ → |c θ| ≤ B)
    (hν : ∀ k, 0 < k → ∃ K : ℝ, 0 ≤ K ∧ ∀ θ, valid θ → ∀ N : ℕ,
      ‖ν θ N k - (((k - 1 : ℕ) : ℝ) * c θ / (N + 1 : ℝ)) • ν θ N (k - 2)‖ ≤
        K / (N + 1 : ℝ) ^ (((k + 1 : ℕ) : ℝ) / 2)) (k : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ θ, valid θ → ∀ N : ℕ,
      ‖ν θ N k - (∫ x : ℝ, (Real.sqrt (c θ / (N + 1 : ℝ)) * x) ^ k ∂(gaussianReal 0 1)) •
        ν θ N 0‖ ≤ K / (N + 1 : ℝ) ^ (((k + 1 : ℕ) : ℝ) / 2) := by
  obtain ⟨K, hK0, hK⟩ := exists_gaussian_class_moment_error_smul (J := ℕ) (ι := Unit)
    (fun _ => True) (fun _ => ()) valid (fun θ N s => ν θ N s.card) c B hc0 hc
    (Finset.range k) (fun s _ p u hp _ _ hu => by
      obtain ⟨K, hK0, hK⟩ := hν s.card (Finset.card_pos.2 ⟨p, hp⟩)
      refine ⟨K, hK0, fun θ hθ N => ?_⟩
      simp only [true_and, Finset.filter_true] at hu ⊢
      by_cases h1 : s.card = 1
      · simpa [h1] using hK θ hθ N
      · have hs : (s.erase p).card = s.card - 1 := Finset.card_erase_of_mem hp
        have hne : (s.erase p).Nonempty := Finset.card_pos.1 (by
          have := Finset.card_pos.2 ⟨p, hp⟩
          omega)
        rw [Finset.card_erase_of_mem (hu hne), hs, Nat.sub_sub]
        exact hK θ hθ N)
  refine ⟨K, hK0, fun θ hθ N => ?_⟩
  simpa using hK θ hθ N

end ProbabilityTheory
