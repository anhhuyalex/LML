/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Analysis.Convex.HalfLine

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Basic.Real.Basic

/-!
# From minimax formulas for Laplace transforms to one level

Let `W` be a concave nondecreasing function of a level `r`, for example the normalized logarithm of
a distribution function. Its conjugate `κ ↦ sup_r (W r - κ r)` describes the Laplace transform.
Suppose that this conjugate is close to `sup_r (V r - κ r)` for `κ` in a compact interval, where
`V r = inf_q Φ q r` is an infimum over `0 ≤ q < r`. Then `W ρ` is close to `V ρ` at every level `ρ`
at which `V (ρ - γ)` is not too small. The two directions need different hypotheses: the lower bound
for `W` uses the concavity of `W`, and the upper bound uses the concavity of `V`.

The infimum can be `-∞` at some levels. So every hypothesis and conclusion is stated for the
function `Φ` and not for the infimum. The errors are explicit, and no limit is taken.

## Main results

* `exists_sub_le_of_forall_exists_sub_mul`: the lower bound for `W ρ`.
* `le_add_of_forall_exists_le_add_mul`: the upper bound for `W ρ`.
-/

public section

open Set

/-- **The lower bound at one level.** Let `W` be concave and nondecreasing on the upper set
`I ⊆ [0, ∞)`, the set where it is finite. Let the conjugate of `W` at every `κ ∈ [κ₀, κ₁]` be larger
than `v - κ r - e` for every lower bound `v` of `Φ · r` and every `r ≤ R`. The numbers `κ₀`, `κ₁`
are such that a supporting line of `W` at `ρ` has its slope in `[κ₀, κ₁]`: `b` is an upper bound for
`W ρ`, the function `Φ` is at least `b + 2` at a level `r₁ ≤ 1 / κ₀`, and it is at least `-B₀` at
the level `ρ - γ`, with `b + B₀ + 1 ≤ κ₁ γ`. Then `W ρ` is finite and at least `Φ q ρ - ε` for some
`q`. -/
theorem exists_sub_le_of_forall_exists_sub_mul {I : Set ℝ} {W : ℝ → ℝ} {Φ : ℝ → ℝ → ℝ}
    {κ₀ κ₁ b B₀ γ r₁ ρ R e ε : ℝ} (hW : ConcaveOn ℝ I W) (hmono : MonotoneOn W I)
    (hI : IsUpperSet I) (hI0 : I ⊆ Ici 0)
    (hb : ∀ r ∈ I, ρ ≤ r → W r - κ₁ * r ≤ b - κ₁ * ρ)
    (hS : ∀ κ ∈ Icc κ₀ κ₁, ∀ r v : ℝ, 0 < r → r ≤ R → (∀ q, 0 ≤ q → q < r → v ≤ Φ q r) →
      ∃ r' ∈ I, v - κ * r - e < W r' - κ * r')
    (hκ₀ : 0 ≤ κ₀) (hκκ : κ₀ ≤ κ₁) (hr₁ : 0 < r₁) (hr₁R : r₁ ≤ R) (hκr : κ₀ * r₁ ≤ 1)
    (he : e ≤ 1) (heε : e < ε) (hγ : 0 < γ) (hγρ : γ < ρ) (hρR : ρ ≤ R) (hκγ : b + B₀ + 1 ≤ κ₁ * γ)
    (h₁ : ∀ q, 0 ≤ q → q < r₁ → b + 2 ≤ Φ q r₁)
    (hB : ∀ q, 0 ≤ q → q < ρ - γ → -B₀ ≤ Φ q (ρ - γ)) :
    ρ ∈ I ∧ ∃ q, 0 ≤ q ∧ q < ρ ∧ Φ q ρ - ε ≤ W ρ := by
  have hρ : 0 < ρ := hγ.trans hγρ
  obtain ⟨hρI, hmain⟩ := hW.mem_and_le_of_forall_exists_sub_mul (B := b) (k₀ := κ₀)
    (k₁ := κ₁) (ρ := ρ) hmono hI hI0 hκ₀ hb (by
      obtain ⟨r, hr, h1⟩ := hS κ₀ (left_mem_Icc.2 hκκ) r₁ _ hr₁ hr₁R h₁
      exact ⟨r, hr, by linarith only [h1, hκr, he]⟩) (by
      obtain ⟨r, hr, h1⟩ := hS κ₁ (right_mem_Icc.2 hκκ) (ρ - γ) _ (sub_pos.2 hγρ)
        ((sub_le_self _ hγ.le).trans hρR) hB
      exact ⟨r, hr, by linarith only [h1, hκγ, he]⟩)
  refine ⟨hρI, ?_⟩
  by_contra! hcon
  have h1 := hmain (W ρ + ε - e) fun κ hκ => by
    obtain ⟨r, hr, h1⟩ := hS κ hκ ρ (W ρ + ε) hρ hρR fun q hq hqρ => by
      linarith only [hcon q hq hqρ]
    exact ⟨r, hr, by linarith only [h1]⟩
  linarith only [h1, heε]

/-- **The upper bound at one level.** Suppose that `V r = inf_q Φ q r` is concave and nondecreasing,
in the form `hC` of supporting lines. For every slope `m ∈ [κ₀, κ₁]` let there be a slope `κ` with
`|κ - m| ≤ η` and a number `F` such that `w ≤ F + κ ρ + e`, and such that `F + κ r - e` is a lower
bound of `Φ · r` at some level `r` with `|r - ρ| ≤ Q`. The hypotheses on `κ₀`, `κ₁` are those of the
lower bound, and they put the slope of `V` at `ρ` in `[κ₀, κ₁]`. Then `w ≤ Φ q ρ + ε` for every
`q`. -/
theorem le_add_of_forall_exists_le_add_mul {Φ : ℝ → ℝ → ℝ} {κ₀ κ₁ b B₀ γ r₁ ρ Q w e η ε : ℝ}
    (hC : ∀ q ρ : ℝ, 0 ≤ q → q < ρ → ∃ m : ℝ, 0 ≤ m ∧ ∀ r, 0 < r → ∃ q', 0 ≤ q' ∧ q' < r ∧
      Φ q' r ≤ Φ q ρ + m * (r - ρ))
    (hU : ∀ m ∈ Icc κ₀ κ₁, ∃ κ F : ℝ, |κ - m| ≤ η ∧ w ≤ F + κ * ρ + e ∧
      ∃ r, 0 < r ∧ |r - ρ| ≤ Q ∧ ∀ q, 0 ≤ q → q < r → F ≤ Φ q r - κ * r + e)
    (hr₁ : 0 < r₁) (hκr : κ₀ * r₁ ≤ 1) (hγ : 0 < γ) (hγρ : γ < ρ)
    (hκγ : b + B₀ + 1 ≤ κ₁ * γ) (hη : 0 ≤ η) (hε : η * Q + 2 * e < ε)
    (h₀ : Φ 0 ρ ≤ b)
    (h₁ : ∀ q, 0 ≤ q → q < r₁ → b + 2 ≤ Φ q r₁)
    (hB : ∀ q, 0 ≤ q → q < ρ - γ → -B₀ ≤ Φ q (ρ - γ)) {q : ℝ} (hq : 0 ≤ q) (hqρ : q < ρ) :
    w ≤ Φ q ρ + ε := by
  have hρ : 0 < ρ := hγ.trans hγρ
  -- a value `Φ q₁ ρ` which is almost the smallest one
  have hbdd : BddBelow ((fun q => Φ q ρ) '' Ico 0 ρ) := by
    refine ⟨-B₀, ?_⟩
    rintro _ ⟨q, hq, rfl⟩
    obtain ⟨m, hm, h⟩ := hC q ρ hq.1 hq.2
    obtain ⟨q', hq', hq'ρ, h1⟩ := h (ρ - γ) (sub_pos.2 hγρ)
    linarith only [hB q' hq' hq'ρ, h1, mul_nonneg hm hγ.le]
  set s := min 1 (ε - (η * Q + 2 * e)) with hs
  have hs0 : 0 < s := lt_min one_pos (sub_pos.2 hε)
  obtain ⟨_, ⟨q₁, hq₁, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt ((nonempty_Ico.2 hρ).image _)
    (lt_add_of_pos_right (sInf ((fun q => Φ q ρ) '' Ico 0 ρ)) hs0)
  have hmin (q : ℝ) (hq : 0 ≤ q) (hqρ : q < ρ) : Φ q₁ ρ ≤ Φ q ρ + s :=
    hlt.le.trans (add_le_add_left (csInf_le hbdd ⟨q, ⟨hq, hqρ⟩, rfl⟩) s)
  have hle : Φ q₁ ρ ≤ b + 1 := by
    linarith only [hmin 0 le_rfl hρ, h₀, min_le_left 1 (ε - (η * Q + 2 * e)), hs]
  -- the slope of the supporting line lies in `[κ₀, κ₁]`
  obtain ⟨m, hm, hline⟩ := hC q₁ ρ hq₁.1 hq₁.2
  have hmκ₁ : m ≤ κ₁ := by
    obtain ⟨q', hq', hq'ρ, h1⟩ := hline (ρ - γ) (sub_pos.2 hγρ)
    refine le_of_mul_le_mul_right (hκγ.trans' ?_) hγ
    linarith only [hB q' hq' hq'ρ, h1, hle]
  have hκ₀m : κ₀ ≤ m := by
    obtain ⟨q', hq', hq'ρ, h1⟩ := hline r₁ hr₁
    refine le_of_mul_le_mul_right (hκr.trans ?_) hr₁
    linarith only [h₁ q' hq' hq'ρ, h1, hle, mul_nonneg hm hρ.le]
  obtain ⟨κ, F, hκm, hw, r, hr, hrQ, hF⟩ := hU m ⟨hκ₀m, hmκ₁⟩
  obtain ⟨q', hq', hq'r, h1⟩ := hline r hr
  have h2 : (m - κ) * (r - ρ) ≤ η * Q := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul, abs_sub_comm]
    exact mul_le_mul hκm hrQ (abs_nonneg _) hη
  linarith only [hw, hF q' hq' hq'r, h1, h2, hmin q hq hqρ, hs,
    min_le_right 1 (ε - (η * Q + 2 * e))]
