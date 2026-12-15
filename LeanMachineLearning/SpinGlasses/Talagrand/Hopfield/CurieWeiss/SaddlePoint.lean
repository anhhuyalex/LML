/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.CurieWeiss.Pressure
public import Mathlib.Algebra.Order.Group.CompleteLattice
public import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.BinaryEntropyTanh

/-!
# The saddle point of the Curie--Weiss action

Krzakala--Zdeborová, Section 1.5, write the partition sum as a two-dimensional integral of
`exp (N g(m, m̂))` with the action (here with the rescaled field `h`, that is `βh` of the notes)

`g(m, m̂) = β m² / 2 + h m + m̂ m + log (2 cosh m̂)`,

and state that `lim N⁻¹ log Z_N = extr_{m, m̂} g`. The complex contour argument behind this is not
formalized; the exact large-`N` limit is already proved by counting (`SpinGlasses.Pressure`). What
is formalized is the content of the extremum:

* `SpinGlasses.tendsto_inv_card_mul_log_sum_exp_curieWeiss_eq_sSup_iInf`: the limit is
  `sup_{m ∈ [-1, 1]} inf_{m̂ ∈ ℝ} g(m, m̂)`. The extremum in `m̂` is an infimum, because `g` is
  convex in `m̂`; it is the dual representation of the entropy
  (`Real.binEntropy_eq_iInf_mul_add_log_two_mul_cosh`).
* `SpinGlasses.curieWeiss_action_critical_iff`: the two stationarity equations `∂g/∂m = 0` and
  `∂g/∂m̂ = 0` hold exactly when `m̂ = -(β m + h)` and `m = tanh (β m + h)`.
* `SpinGlasses.curieWeiss_action_eq_of_critical`: at such a point, `g` equals both
  `φ(m) = β m² / 2 + h m + binEntropy ((1 + m) / 2)` and the physicists' function
  `φ̃(m) = -β m² / 2 + log (2 cosh (β m + h))`.
-/

@[expose] public section

open Filter Topology Set

namespace SpinGlasses

/-- **The extremum of the action over `m̂` is the Curie--Weiss entropy function**: for
`m ∈ [-1, 1]`, `inf_{m̂} g(m, m̂) = β m² / 2 + h m + binEntropy ((1 + m) / 2)`. -/
theorem iInf_curieWeiss_action_eq {β h m : ℝ} (hm : |m| ≤ 1) :
    ⨅ y : ℝ, (β * m ^ 2 / 2 + h * m + (y * m + Real.log (2 * Real.cosh y))) =
      β * m ^ 2 / 2 + h * m + Real.binEntropy ((1 + m) / 2) := by
  have hbdd : BddBelow (Set.range fun y : ℝ => y * m + Real.log (2 * Real.cosh y)) :=
    ⟨_, by rintro _ ⟨y, rfl⟩; exact Real.binEntropy_le_mul_add_log_two_mul_cosh hm y⟩
  rw [← add_ciInf hbdd, ← Real.binEntropy_eq_iInf_mul_add_log_two_mul_cosh hm]

/-- **`lim |ι n|⁻¹ log Z(ι n) = extr g`** (Krzakala--Zdeborová, Section 1.5): for all real `β`
and `h` and any finite spin index types `ι n` whose cardinalities tend to infinity along a filter
(for instance `ι N = Fin N` along `atTop`), the free entropy of the Curie--Weiss model is the
supremum over `m ∈ [-1, 1]` of the infimum over `m̂` of the action
`g(m, m̂) = β m² / 2 + h m + m̂ m + log (2 cosh m̂)`. -/
theorem tendsto_inv_card_mul_log_sum_exp_curieWeiss_eq_sSup_iInf {κ : Type*} {l : Filter κ}
    {ι : κ → Type*} [∀ n, Fintype (ι n)] [∀ n, DecidableEq (ι n)]
    (hcard : Tendsto (fun n => Fintype.card (ι n)) l atTop) (β h : ℝ) :
    Tendsto (fun n => (Fintype.card (ι n) : ℝ)⁻¹ * Real.log (∑ σ : ι n → ℤˣ,
        Real.exp (β / (2 * Fintype.card (ι n)) * (∑ i, ((σ i : ℤ) : ℝ)) ^ 2 +
          h * ∑ i, ((σ i : ℤ) : ℝ)))) l
      (𝓝 (sSup ((fun m : ℝ => ⨅ y : ℝ,
        (β * m ^ 2 / 2 + h * m + (y * m + Real.log (2 * Real.cosh y)))) '' Icc (-1 : ℝ) 1))) := by
  have himage : (fun m : ℝ => ⨅ y : ℝ,
        (β * m ^ 2 / 2 + h * m + (y * m + Real.log (2 * Real.cosh y)))) '' Icc (-1 : ℝ) 1 =
      (fun t : ℝ => β * t ^ 2 / 2 + h * t + Real.binEntropy ((1 + t) / 2)) '' Icc (-1 : ℝ) 1 :=
    Set.image_congr fun m hm => iInf_curieWeiss_action_eq (abs_le.2 ⟨hm.1, hm.2⟩)
  rw [himage]
  exact tendsto_inv_card_mul_log_sum_exp_sq_add hcard β h

/-- **Stationary points of the action**: `∂g/∂m = β m + h + m̂` and `∂g/∂m̂ = m + tanh m̂` vanish
exactly when `m̂ = -(β m + h)` (the physicists' choice) and `m = tanh (β m + h)` (the mean-field
equation). Eliminating `m` instead gives `m = -tanh m̂`. -/
theorem curieWeiss_action_critical_iff {β h m y : ℝ} :
    (deriv (fun m' : ℝ => β * m' ^ 2 / 2 + h * m' + (y * m' + Real.log (2 * Real.cosh y))) m = 0 ∧
      deriv (fun y' : ℝ => β * m ^ 2 / 2 + h * m + (y' * m + Real.log (2 * Real.cosh y'))) y = 0)
      ↔ y = -(β * m + h) ∧ m = Real.tanh (β * m + h) := by
  have hm : HasDerivAt (fun m' : ℝ => β * m' ^ 2 / 2 + h * m' +
      (y * m' + Real.log (2 * Real.cosh y))) (β * m + h + y) m :=
    ((((hasDerivAt_pow 2 m).const_mul β).div_const 2).add ((hasDerivAt_id m).const_mul h)).add
      (((hasDerivAt_id m).const_mul y).add (hasDerivAt_const m _)) |>.congr_deriv
        (by simp; ring)
  have hlog : HasDerivAt (fun y' : ℝ => Real.log (2 * Real.cosh y')) (Real.tanh y) y :=
    ((Real.hasDerivAt_log_cosh y).const_add (Real.log 2)).congr_of_eventuallyEq
      (Eventually.of_forall fun y' => Real.log_two_mul_cosh y')
  have hy : HasDerivAt (fun y' : ℝ => β * m ^ 2 / 2 + h * m +
      (y' * m + Real.log (2 * Real.cosh y'))) (m + Real.tanh y) y :=
    (((hasDerivAt_id y).mul_const m).add hlog).const_add (β * m ^ 2 / 2 + h * m) |>.congr_deriv
      (by simp)
  rw [hm.deriv, hy.deriv]
  constructor
  · rintro ⟨h1, h2⟩
    have hy' : y = -(β * m + h) := by linarith
    refine ⟨hy', ?_⟩
    rw [hy', Real.tanh_neg] at h2
    linarith
  · rintro ⟨h1, h2⟩
    refine ⟨by linarith, ?_⟩
    rw [h1, Real.tanh_neg, ← h2]
    ring

/-- **The action at `m̂ = -(β m + h)`** is the physicists' function
`φ̃(m) = -β m² / 2 + log (2 cosh (β m + h))` (Krzakala--Zdeborová, Section 1.5, last display). -/
theorem curieWeiss_action_neg_field (β h m : ℝ) :
    β * m ^ 2 / 2 + h * m +
        (-(β * m + h) * m + Real.log (2 * Real.cosh (-(β * m + h)))) =
      -(β * m ^ 2 / 2) + Real.log (2 * Real.cosh (β * m + h)) := by
  rw [Real.cosh_neg]
  ring

/-- **The two substitutions give the same value**: at a stationary point of the action, `g` equals
the entropy function `φ(m) = β m² / 2 + h m + binEntropy ((1 + m) / 2)` (this needs
`m = tanh (β m + h)`) and `φ̃(m)` (this needs only `m̂ = -(β m + h)`). -/
theorem curieWeiss_action_eq_of_critical {β h m y : ℝ} (hy : y = -(β * m + h))
    (hm : m = Real.tanh (β * m + h)) :
    β * m ^ 2 / 2 + h * m + (y * m + Real.log (2 * Real.cosh y)) =
        β * m ^ 2 / 2 + h * m + Real.binEntropy ((1 + m) / 2) ∧
      β * m ^ 2 / 2 + h * m + (y * m + Real.log (2 * Real.cosh y)) =
        -(β * m ^ 2 / 2) + Real.log (2 * Real.cosh (β * m + h)) := by
  constructor
  · have hmy : m = -Real.tanh y := by rw [hy, Real.tanh_neg, neg_neg, ← hm]
    rw [Real.binEntropy_eq_mul_add_log_two_mul_cosh hmy]
  · rw [hy]
    exact curieWeiss_action_neg_field β h m

end SpinGlasses
