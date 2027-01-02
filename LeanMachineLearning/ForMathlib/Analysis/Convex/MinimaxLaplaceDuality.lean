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

/-- **The upper bound at one level.** Suppose that `V r = inf_q Φ q r` is concave, in the form
`hC` that the set of the pairs `(r, y)` with `y ≤ V r` is convex. For every slope `m ∈ [κ₀, κ₁]`
let there be a slope `κ` with `|κ - m| ≤ η` and a number `F` such that `w ≤ F + κ ρ + e`, and such
that `F + κ r - e` is a lower bound of `Φ · r` at some level `r` with `|r - ρ| ≤ Q`. The hypotheses
on `κ₀`, `κ₁` are those of the lower bound, with `ρ ≤ r₁`, and they put the slope of `V` at `ρ` in
`[κ₀, κ₁]`. Then `w ≤ Φ q ρ + ε` for every `q`. -/
theorem le_add_of_forall_exists_le_add_mul {Φ : ℝ → ℝ → ℝ} {κ₀ κ₁ b B₀ γ r₁ ρ Q w e η ε : ℝ}
    (hC : Convex ℝ {p : ℝ × ℝ | 0 < p.1 ∧ ∀ q, 0 ≤ q → q < p.1 → p.2 ≤ Φ q p.1})
    (hU : ∀ m ∈ Icc κ₀ κ₁, ∃ κ F : ℝ, |κ - m| ≤ η ∧ w ≤ F + κ * ρ + e ∧
      ∃ r, 0 < r ∧ |r - ρ| ≤ Q ∧ ∀ q, 0 ≤ q → q < r → F ≤ Φ q r - κ * r + e)
    (hρr : ρ ≤ r₁) (hκr : κ₀ * r₁ ≤ 1) (hγ : 0 < γ) (hγρ : γ < ρ)
    (hκγ : b + B₀ + 1 ≤ κ₁ * γ) (hη : 0 ≤ η) (hε : η * Q + 2 * e ≤ ε)
    (h₀ : Φ 0 ρ ≤ b)
    (h₁ : ∀ q, 0 ≤ q → q < r₁ → b + 2 ≤ Φ q r₁)
    (hB : ∀ q, 0 ≤ q → q < ρ - γ → -B₀ ≤ Φ q (ρ - γ)) {q : ℝ} (hq : 0 ≤ q) (hqρ : q < ρ) :
    w ≤ Φ q ρ + ε := by
  have hρ : 0 < ρ := hγ.trans hγρ
  have hρr' : ρ < r₁ := hρr.lt_of_ne fun h => by linarith only [h₁ 0 le_rfl (h ▸ hρ), h ▸ h₀]
  have hl : (ρ - γ, -B₀) ∈ {p : ℝ × ℝ | 0 < p.1 ∧ ∀ q, 0 ≤ q → q < p.1 → p.2 ≤ Φ q p.1} :=
    ⟨sub_pos.2 hγρ, hB⟩
  have hr : (r₁, b + 2) ∈ {p : ℝ × ℝ | 0 < p.1 ∧ ∀ q, 0 ≤ q → q < p.1 → p.2 ≤ Φ q p.1} :=
    ⟨hρ.trans hρr', h₁⟩
  -- the infimum at `ρ`
  have hbdd : BddBelow ((fun q => Φ q ρ) '' Ico 0 ρ) := by
    obtain ⟨α, β, hα, hβ, hαβ, e⟩ : ρ ∈ segment ℝ (ρ - γ) r₁ := by
      rw [segment_eq_Icc ((sub_le_self ρ hγ.le).trans hρr)]
      exact ⟨sub_le_self ρ hγ.le, hρr⟩
    have h1 := (hC hl hr hα hβ hαβ).2
    simp only [Prod.smul_mk, Prod.mk_add_mk, e] at h1
    exact ⟨_, by rintro _ ⟨q, hq, rfl⟩; exact h1 q hq.1 hq.2⟩
  set v := sInf ((fun q => Φ q ρ) '' Ico 0 ρ) with hv
  have hmin (q : ℝ) (hq : 0 ≤ q) (hqρ : q < ρ) : v ≤ Φ q ρ := csInf_le hbdd ⟨q, ⟨hq, hqρ⟩, rfl⟩
  have hvb : v ≤ b := (hmin 0 le_rfl hρ).trans h₀
  -- the slope of the supporting line lies in `[κ₀, κ₁]`
  obtain ⟨m, hline⟩ := hC.exists_forall_snd_le_add_mul (ρ := ρ) (w := v)
    (fun y hy => le_csInf ((nonempty_Ico.2 hρ).image _) (by
      rintro _ ⟨q, hq, rfl⟩
      exact hy.2 q hq.1 hq.2)) ⟨_, hl, sub_lt_self ρ hγ⟩ ⟨_, hr, hρr'⟩
  have hmκ₁ : m ≤ κ₁ := by
    have h1 := hline _ hl
    refine le_of_mul_le_mul_right (hκγ.trans' ?_) hγ
    linarith only [h1, hvb]
  have hκ₀m : κ₀ ≤ m := by
    have h1 := hline _ hr
    have hm : 0 < m := (pos_iff_pos_of_mul_pos (b := r₁ - ρ)
      (by linarith only [h1, hvb])).2 (sub_pos.2 hρr')
    refine le_of_mul_le_mul_right (hκr.trans ?_) (hρ.trans hρr')
    linarith only [h1, hvb, mul_pos hm hρ]
  obtain ⟨κ, F, hκm, hw, r, hr, hrQ, hF⟩ := hU m ⟨hκ₀m, hmκ₁⟩
  have h1 := hline (r, F + κ * r - e) ⟨hr, fun q hq hqr => by linarith only [hF q hq hqr]⟩
  have h2 : (m - κ) * (r - ρ) ≤ η * Q := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul, abs_sub_comm]
    exact mul_le_mul hκm hrQ (abs_nonneg _) hη
  linarith only [hw, h1, h2, hmin q hq hqρ, hε]
