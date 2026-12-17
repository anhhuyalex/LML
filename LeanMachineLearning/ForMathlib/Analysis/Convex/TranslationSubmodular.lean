/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Translation-submodular functions are midpoint convex

Let `C` be a set of real vectors `p : ι → ℝ`. A function `F` is translation submodular on `C` if
`F (max (p - a) q) + F (min p (q + a)) ≤ F p + F q` for `p, q ∈ C` and real numbers `0 ≤ a`, where
the maximum and the minimum are taken in each coordinate. In discrete convex analysis such functions
are called `L♮`-convex. This file proves that a continuous function with this property satisfies
`2 F ((p + q) / 2) ≤ F p + F q`. The proof applies the inequality again and again: the sum of the
two vectors does not change, and two applications with a suitable `a` halve the largest difference
of their coordinates.

The index type `ι` may be infinite, with the product topology on `ι → ℝ`.

## Main declarations

* `two_mul_midpoint_le_of_translationSubmodular`: midpoint convexity.
* `hasDerivWithinAt_le_sub_of_two_mul_midpoint_le`: midpoint convexity along a segment gives the
  supporting inequality `g' ≤ g 1 - g 0` for the one-sided derivative `g'` at `0`.

## References

* K. Murota, *Discrete Convex Analysis*, SIAM, 2003, Chapter 7.
-/

@[expose] public section

open Filter Topology Set

variable {ι : Type*} {F : (ι → ℝ) → ℝ} {C : Set (ι → ℝ)} {M : ℝ}

/-- One application of the translation-submodular inequality, with `a = M / 2`, gives two vectors
with the same sum, for which the upper bound `M` of `p - q` is replaced by `M / 2`. -/
private theorem exists_add_le_add_half
    (hC : ∀ p ∈ C, ∀ q ∈ C, ∀ a, 0 ≤ a → (fun i => max (p i - a) (q i)) ∈ C ∧
      (fun i => min (p i) (q i + a)) ∈ C ∧
      F (fun i => max (p i - a) (q i)) + F (fun i => min (p i) (q i + a)) ≤ F p + F q)
    {p q : ι → ℝ} (hp : p ∈ C) (hq : q ∈ C) {m : ℝ} (hm : 0 ≤ m)
    (hM : ∀ i, p i - q i ≤ m) (hM' : ∀ i, q i - p i ≤ M) (hmM : m / 2 ≤ M) :
    ∃ p' ∈ C, ∃ q' ∈ C, (∀ i, p' i + q' i = p i + q i) ∧ F p' + F q' ≤ F p + F q ∧
      (∀ i, p' i - q' i ≤ m / 2) ∧ ∀ i, q' i - p' i ≤ M := by
  obtain ⟨h1, h2, h3⟩ := hC p hp q hq (m / 2) (by linarith)
  refine ⟨_, h2, _, h1, fun i => ?_, by linarith, fun i => ?_, fun i => ?_⟩ <;>
    rcases le_total (p i) (q i + m / 2) with h | h
  · rw [min_eq_left h, max_eq_right (by linarith)]
  · rw [min_eq_right h, max_eq_left (by linarith)]
    ring
  · rw [min_eq_left h, max_eq_right (by linarith)]
    linarith
  · rw [min_eq_right h, max_eq_left (by linarith)]
    linarith
  · rw [min_eq_left h, max_eq_right (by linarith)]
    exact hM' i
  · rw [min_eq_right h, max_eq_left (by linarith)]
    linarith [hM i]

/-- **A continuous translation-submodular function is midpoint convex.** The set `C` need not be
convex, and only the midpoint of the two given vectors has to be in it. -/
theorem two_mul_midpoint_le_of_translationSubmodular (hF : ContinuousOn F C)
    (hC : ∀ p ∈ C, ∀ q ∈ C, ∀ a, 0 ≤ a → (fun i => max (p i - a) (q i)) ∈ C ∧
      (fun i => min (p i) (q i + a)) ∈ C ∧
      F (fun i => max (p i - a) (q i)) + F (fun i => min (p i) (q i + a)) ≤ F p + F q)
    {p q : ι → ℝ} (hp : p ∈ C) (hq : q ∈ C) (hpq : (fun i => (p i + q i) / 2) ∈ C)
    (hM : ∀ i, |p i - q i| ≤ M) (hM0 : 0 ≤ M) :
    2 * F (fun i => (p i + q i) / 2) ≤ F p + F q := by
  have key : ∀ n : ℕ, ∃ p' ∈ C, ∃ q' ∈ C, (∀ i, p' i + q' i = p i + q i) ∧
      F p' + F q' ≤ F p + F q ∧ ∀ i, |p' i - q' i| ≤ M / 2 ^ n := by
    intro n
    induction n with
    | zero => exact ⟨p, hp, q, hq, fun _ => rfl, le_rfl, fun i => by simpa using hM i⟩
    | succ n ih =>
      obtain ⟨p₁, hp₁, q₁, hq₁, hs₁, hF₁, hM₁⟩ := ih
      have h0 : 0 ≤ M / 2 ^ n := by positivity
      obtain ⟨p₂, hp₂, q₂, hq₂, hs₂, hF₂, ha₂, hb₂⟩ := exists_add_le_add_half hC hp₁ hq₁ h0
        (fun i => (abs_le.1 (hM₁ i)).2) (fun i => by linarith [(abs_le.1 (hM₁ i)).1])
        (half_le_self h0)
      obtain ⟨p₃, hp₃, q₃, hq₃, hs₃, hF₃, ha₃, hb₃⟩ := exists_add_le_add_half hC hq₂ hp₂ h0
        hb₂ ha₂ le_rfl
      refine ⟨p₃, hp₃, q₃, hq₃, fun i => by linarith [hs₁ i, hs₂ i, hs₃ i], by linarith,
        fun i => ?_⟩
      rw [pow_succ, ← div_div]
      exact abs_le.2 ⟨by linarith [hb₃ i], ha₃ i⟩
  choose P hP Q hQ hs hle hb using key
  have hlim : Tendsto (fun n : ℕ => M / 2 ^ n) atTop (𝓝 0) := by
    have := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num)
    simpa [div_eq_mul_inv, ← inv_pow] using this.const_mul M
  have hconv : ∀ R : ℕ → ι → ℝ, (∀ n, R n ∈ C) →
      (∀ n i, |R n i - (p i + q i) / 2| ≤ M / 2 ^ n) →
        Tendsto (fun n => F (R n)) atTop (𝓝 (F fun i => (p i + q i) / 2)) := fun R hR hRb =>
    (hF _ hpq).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨tendsto_pi_nhds.2 fun i =>
      tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg)
        (fun n => (Real.dist_eq _ _).trans_le (hRb n i)) hlim), .of_forall hR⟩)
  have h1 := hconv P hP fun n i => by
    have := abs_le.1 (hb n i)
    have h0 : 0 ≤ M / 2 ^ n := by positivity
    exact abs_le.2 ⟨by linarith [hs n i], by linarith [hs n i]⟩
  have h2 := hconv Q hQ fun n i => by
    have := abs_le.1 (hb n i)
    have h0 : 0 ≤ M / 2 ^ n := by positivity
    exact abs_le.2 ⟨by linarith [hs n i], by linarith [hs n i]⟩
  exact (two_mul _).trans_le (le_of_tendsto' (h1.add h2) hle)

/-- **A midpoint-convex function lies above its one-sided tangent.** Let `2 g (a / 2) ≤ g 0 + g a`
for `a ∈ [0, 1]`, and let `g'` be the right derivative of `g` at `0`. Then `g' ≤ g 1 - g 0`. -/
theorem hasDerivWithinAt_le_sub_of_two_mul_midpoint_le {g : ℝ → ℝ} {g' : ℝ}
    (hg : HasDerivWithinAt g g' (Icc 0 1) 0)
    (h : ∀ a ∈ Icc (0 : ℝ) 1, 2 * g (a / 2) ≤ g 0 + g a) : g' ≤ g 1 - g 0 := by
  have key : ∀ n : ℕ, g ((1 / 2) ^ n) - g 0 ≤ (1 / 2) ^ n * (g 1 - g 0) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have := h ((1 / 2) ^ n) ⟨by positivity, pow_le_one₀ (by norm_num) (by norm_num)⟩
      rw [pow_succ, mul_one_div]
      linarith
  have hlim : Tendsto (fun n : ℕ => ((1 : ℝ) / 2) ^ n) atTop (𝓝[Icc 0 1 \ {0}] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num),
      .of_forall fun n => ⟨⟨by positivity, pow_le_one₀ (by norm_num) (by norm_num)⟩,
        by simp⟩⟩
  refine le_of_tendsto' ((hasDerivWithinAt_iff_tendsto_slope.1 hg).comp hlim) fun n => ?_
  have hpos : (0 : ℝ) < (1 / 2) ^ n := by positivity
  rw [Function.comp_apply, slope_def_field, sub_zero, div_le_iff₀ hpos]
  linarith [key n]
