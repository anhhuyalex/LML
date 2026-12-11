/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.FreeEnergyFormulaW
public import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.FreeEnergyPairEstimate

/-!
# The formula for `W(α, q)` and (5.93), unconditionally

Talagrand, *Spin Glasses* Vol. I, Section 5.5, end of the proof of Proposition 5.5.6.  The
conditional theorems of `FreeEnergyFormulaW` take the pair-product estimate (5.102) as a
hypothesis `hpair`.  It is proved in `FreeEnergyPairEstimate`
(`exists_abs_pairProduct_sub_rAQ_le`), with the universal constant `4 e⁴` and an error constant
depending only on `u` and `D`; instantiating `hpair` with it gives unconditional statements.

## Main declarations

* `SpinGlasses.PairPotentialTwo.Wfun_eq`: for a symmetric `PairPotentialTwo` there is `c₀ ≥ 4 e⁴`
  such that for `0 ≤ α ≤ 2` with `c₀ α D ≤ 1` and `x ∈ [0, 1]`,
  `W(α, x) = (α² / 2) E u(z, z') + (1/2) ∫_x^1 r(α, t) dt`;
* `SpinGlasses.PairPotentialTwo.Wfun_eq_Wfun_one_add`: `W(α, q) = W(α, 1) + (1/2) ∫_q^1 r(α, x)`;
* `SpinGlasses.PairPotentialTwo.hasDerivAt_Wfun_q`: (5.93), `∂W/∂q (α, q) = -r(α, q) / 2`;
* `SpinGlasses.PairPotentialTwo.Wfun_eq_of_one_le`,
  `SpinGlasses.PairPotentialTwo.hasDerivAt_Wfun_q_of_one_le`: the same in the form of the book,
  with `D ≥ 1` in place of `α ≤ 2`.

The restriction `α ≤ 2` replaces the book's `D ≥ 1`: both are used only to bound `α`, since
`c₀ α D ≤ 1` and `D ≥ 1` give `α ≤ 1 / c₀ ≤ 1`.  The versions with `α ≤ 2` do not need `D ≥ 1`;
the `_of_one_le` versions are the statements of the book.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped SpinGlasses.FreeEnergyNotation SpinGlasses.FieldEnergyNotation

namespace SpinGlasses

local notation "γ" => gaussianReal 0 1

variable {u w w₁ w₂ w₁₁ w₁₂ w₂₂ : ℝ → ℝ → ℝ} {D : ℝ}

/-- The pair-product estimate (5.102) in the shape of the hypothesis `hpair` of
`PairPotentialTwo.Wfun_eq_of_pairProduct`: there is a universal `c₁ > 0` and, for each symmetric
`PairPotentialTwo`, a constant `K` such that the pair product is within `K / √(N + 1)` of
`r(M / (N + 1), t)` for all `t ∈ (0, 1)`.  It is `exists_abs_pairProduct_sub_rAQ_le` with
`α := M / (N + 1)` and `t ∈ [0, 1]` weakened to `t ∈ (0, 1)`. -/
theorem PairPotentialTwo.exists_pairProduct_hyp
    (hu : PairPotentialTwo u w w₁ w₂ w₁₁ w₁₂ w₂₂ D) (hsymm : ∀ x y, u x y = u y x) :
    ∃ c₁ K : ℝ, ∀ {N M : ℕ}, 3 ≤ M → c₁ * ((M : ℝ) / ((N : ℝ) + 1) * D) ≤ 1 →
      (M : ℝ) / ((N : ℝ) + 1) ≤ 2 → ∀ t ∈ Ioo (0 : ℝ) 1,
      |𝔼ξ₂⟨decoupledPairProduct N M w t z τ⟩[z, τ : Fin M;
        pairFieldEnergy (1 / ((N : ℝ) + 1)) u, t] - rAQ[u, (M : ℝ) / ((N : ℝ) + 1), t]| ≤
        K / √((N : ℝ) + 1) := by
  obtain ⟨c₀, -, H⟩ := exists_abs_pairProduct_sub_rAQ_le
  obtain ⟨Kc, -, H'⟩ := H hu hsymm
  exact ⟨c₀, Kc, fun hM hc hα2 t ht => H' hM rfl hc hα2 (Ioo_subset_Icc_self ht)⟩

/-- **The formula for `W` at the end of the proof of Proposition 5.5.6.**  For a symmetric
`PairPotentialTwo` there is `c₀ ≥ 4 e⁴` such that for every `0 ≤ α ≤ 2` with `c₀ α D ≤ 1` and every
`x ∈ [0, 1]`, `W(α, x) = (α² / 2) E u(z, z') + (1/2) ∫_x^1 r(α, t) dt`.  This is
`Wfun_eq_of_pairProduct` with the pair-product estimate (5.102) supplied by
`exists_pairProduct_hyp`. -/
theorem PairPotentialTwo.Wfun_eq
    (hu : PairPotentialTwo u w w₁ w₂ w₁₁ w₁₂ w₂₂ D) (hsymm : ∀ x y, u x y = u y x) :
    ∃ c₀ : ℝ, 4 * Real.exp 4 ≤ c₀ ∧ ∀ {α : ℝ}, 0 ≤ α → c₀ * (α * D) ≤ 1 → α ≤ 2 →
      ∀ x ∈ Icc (0 : ℝ) 1, Wfun[u, α, x] =
        α ^ 2 / 2 * ∫ z : ℝ, ∫ z' : ℝ, u z z' ∂γ ∂γ + 1 / 2 * ∫ t in x..1, rAQ[u, α, t] := by
  obtain ⟨c₁, K, hpair⟩ := hu.exists_pairProduct_hyp hsymm
  exact hu.Wfun_eq_of_pairProduct hsymm hpair

/-- **The formula for `W` in the form `W(α, q) = W(α, 1) + (1/2) ∫_q^1 r(α, x) dx`.** -/
theorem PairPotentialTwo.Wfun_eq_Wfun_one_add
    (hu : PairPotentialTwo u w w₁ w₂ w₁₁ w₁₂ w₂₂ D) (hsymm : ∀ x y, u x y = u y x) :
    ∃ c₀ : ℝ, 4 * Real.exp 4 ≤ c₀ ∧ ∀ {α : ℝ}, 0 ≤ α → c₀ * (α * D) ≤ 1 → α ≤ 2 →
      ∀ x ∈ Icc (0 : ℝ) 1,
        Wfun[u, α, x] = Wfun[u, α, 1] + 1 / 2 * ∫ t in x..1, rAQ[u, α, t] := by
  obtain ⟨c₁, K, hpair⟩ := hu.exists_pairProduct_hyp hsymm
  exact hu.Wfun_eq_Wfun_one_add_of_pairProduct hsymm hpair

/-- **Talagrand (5.93).**  For a symmetric `PairPotentialTwo` there is `c₀ ≥ 4 e⁴` such that for
`0 ≤ α ≤ 2` with `c₀ α D ≤ 1` and `q ∈ (0, 1)`, `∂W/∂q (α, q) = -r(α, q) / 2`. -/
theorem PairPotentialTwo.hasDerivAt_Wfun_q
    (hu : PairPotentialTwo u w w₁ w₂ w₁₁ w₁₂ w₂₂ D) (hsymm : ∀ x y, u x y = u y x) :
    ∃ c₀ : ℝ, 4 * Real.exp 4 ≤ c₀ ∧ ∀ {α : ℝ}, 0 ≤ α → c₀ * (α * D) ≤ 1 → α ≤ 2 →
      ∀ q ∈ Ioo (0 : ℝ) 1,
        HasDerivAt (fun q' : ℝ => Wfun[u, α, q']) (-(rAQ[u, α, q] / 2)) q := by
  obtain ⟨c₁, K, hpair⟩ := hu.exists_pairProduct_hyp hsymm
  exact hu.hasDerivAt_Wfun_q_of_pairProduct hsymm hpair

/-- The book's `D ≥ 1` and `c₀ α D ≤ 1` with `c₀ ≥ 2` give `α ≤ 2` (even `α ≤ 1 / 2`).  This is how
the book's hypothesis `D ≥ 1` bounds `α`, in place of the hypothesis `α ≤ 2` used here. -/
theorem le_two_of_mul_mul_le_one {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    {c α D : 𝕜} (hc : 2 ≤ c) (hα : 0 ≤ α) (hD : 1 ≤ D) (h : c * (α * D) ≤ 1) : α ≤ 2 := by
  have h1 : α ≤ α * D := le_mul_of_one_le_right hα hD
  have h2 : 2 * (α * D) ≤ c * (α * D) :=
    mul_le_mul_of_nonneg_right hc (hα.trans h1)
  linarith

/-- `4 e⁴ ≥ 2`. -/
theorem two_le_four_mul_exp_four : (2 : ℝ) ≤ 4 * Real.exp 4 := by
  have := Real.add_one_le_exp (4 : ℝ)
  linarith

/-- **The formula for `W` in the form of the book (Proposition 5.5.6).**  With `D ≥ 1` and
`c₀ α D ≤ 1` there is no further restriction on `α`: `α ≤ 2` follows. -/
theorem PairPotentialTwo.Wfun_eq_of_one_le
    (hu : PairPotentialTwo u w w₁ w₂ w₁₁ w₁₂ w₂₂ D) (hsymm : ∀ x y, u x y = u y x)
    (hD : 1 ≤ D) :
    ∃ c₀ : ℝ, 4 * Real.exp 4 ≤ c₀ ∧ ∀ {α : ℝ}, 0 ≤ α → c₀ * (α * D) ≤ 1 →
      ∀ x ∈ Icc (0 : ℝ) 1, Wfun[u, α, x] =
        α ^ 2 / 2 * ∫ z : ℝ, ∫ z' : ℝ, u z z' ∂γ ∂γ + 1 / 2 * ∫ t in x..1, rAQ[u, α, t] := by
  obtain ⟨c₀, hc₀, H⟩ := hu.Wfun_eq hsymm
  exact ⟨c₀, hc₀, fun hα hc =>
    H hα hc (le_two_of_mul_mul_le_one (two_le_four_mul_exp_four.trans hc₀) hα hD hc)⟩

/-- **Talagrand (5.93) in the form of the book (Proposition 5.5.6).** -/
theorem PairPotentialTwo.hasDerivAt_Wfun_q_of_one_le
    (hu : PairPotentialTwo u w w₁ w₂ w₁₁ w₁₂ w₂₂ D) (hsymm : ∀ x y, u x y = u y x)
    (hD : 1 ≤ D) :
    ∃ c₀ : ℝ, 4 * Real.exp 4 ≤ c₀ ∧ ∀ {α : ℝ}, 0 ≤ α → c₀ * (α * D) ≤ 1 →
      ∀ q ∈ Ioo (0 : ℝ) 1,
        HasDerivAt (fun q' : ℝ => Wfun[u, α, q']) (-(rAQ[u, α, q] / 2)) q := by
  obtain ⟨c₀, hc₀, H⟩ := hu.hasDerivAt_Wfun_q hsymm
  exact ⟨c₀, hc₀, fun hα hc =>
    H hα hc (le_two_of_mul_mul_le_one (two_le_four_mul_exp_four.trans hc₀) hα hD hc)⟩

end SpinGlasses
