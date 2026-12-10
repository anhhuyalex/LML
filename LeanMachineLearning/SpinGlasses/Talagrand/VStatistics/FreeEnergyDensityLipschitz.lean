/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.FreeEnergyDensity
public import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.OverlapVarianceInequality

/-!
# Lipschitz dependence of the V-statistics pressure objects on the density `α`

Talagrand, *Spin Glasses* Vol. I, Section 5.5, proof of Proposition 5.5.6.  To pass from the
rational densities `α = M / (N + 1)` of (5.91) and (5.102) to an arbitrary density `α` one needs
that `W(α, q)` and `r(α, q) = α r*(q, γ_{α,q})` depend continuously on `α`, with a modulus that
does not depend on `N`.

## Main declarations

* `SpinGlasses.abs_Epress_le`: `|E log E_ξ exp γ_{α,q}(θ)| ≤ 1`, because `|γ_{α,q}| ≤ 1`;
* `SpinGlasses.abs_Wfun_sub_Wfun_le`: for `β ≤ α` in the contraction range,
  `|W(α, q) - W(β, q)| ≤ (α - β) + 2 D (α - β)²` (the integral (5.90) of a function bounded by
  `1`, together with the quadratic left-endpoint estimate `abs_sub_Wfun_sub_mul_le`);
* `SpinGlasses.PairPotential.abs_rAQ_sub_rAQ_le`: `|r(α, q) - r(β, q)| ≤ |α - β|`, the stability of
  `α r*` in `α` (`exists_abs_sub_mul_integral_sq_le`) combined with the uniqueness of the fixed
  point `γ_{β,q}`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped SpinGlasses.FreeEnergyNotation SpinGlasses.FieldEnergyNotation

namespace SpinGlasses

local notation "γ" => gaussianReal 0 1

variable {u : ℝ → ℝ → ℝ} {D : ℝ}

/-- **`E log E_ξ exp γ_{α,q}(θ)` is bounded by `1`** in absolute value: the selected field takes
values in `[-1, 1]`, so each `log E_ξ exp γ(θ)` does, and the average over `z` does too. -/
theorem abs_Epress_le (hu : ∀ t x, |u t x| ≤ D) (hum : ∀ x, Measurable (u · x))
    (huc : ∀ t, Continuous (u t)) {α : ℝ} (hα : 0 ≤ α) (hαD : 4 * Real.exp 4 * α * D ≤ 1)
    (q : ℝ) : |Epress[u, α, q]| ≤ 1 := by
  obtain ⟨hm, hb, -⟩ := fieldFixedPoint_spec hu hum huc hα hαD q
  refine abs_integral_le_of_forall_abs_le γ fun z => ?_
  refine abs_log_integral_exp_le_of_ae_abs_le (μ := γ) ?_ (ae_of_all γ fun ξ => hb _)
  exact (hm.comp (by fun_prop : Measurable fun ξ : ℝ => √q * z + √(1 - q) * ξ)).aemeasurable

/-- **`W(·, q)` is Lipschitz in the density**, with a quadratic correction.  For `0 ≤ β ≤ α`
with `4 e⁴ α D ≤ 1`, `|W(α, q) - W(β, q)| ≤ (α - β) + 2 D (α - β)²`: the left-endpoint
estimate `abs_sub_Wfun_sub_mul_le` is combined with `|E log E_ξ exp γ_{β,q}(θ)| ≤ 1`. -/
theorem abs_Wfun_sub_Wfun_le (hu : ∀ t x, |u t x| ≤ D) (hum : ∀ x, Measurable (u · x))
    (huc : ∀ t, Continuous (u t)) {α β : ℝ} (hβ : 0 ≤ β) (hβα : β ≤ α)
    (hαD : 4 * Real.exp 4 * α * D ≤ 1) (q : ℝ) :
    |Wfun[u, α, q] - Wfun[u, β, q]| ≤ (α - β) + 2 * D * (α - β) ^ 2 := by
  have hs : 4 * Real.exp 4 * β * D ≤ 1 := by
    have hD : 0 ≤ D := (abs_nonneg _).trans (hu 0 0)
    exact le_trans (by gcongr) hαD
  have h1 := abs_sub_Wfun_sub_mul_le hu hum huc hαD hβ hβα le_rfl q
  have h2 := abs_Epress_le hu hum huc hβ hs q
  have h3 : |(α - β) * Epress[u, β, q]| ≤ α - β := by
    rw [abs_mul, abs_of_nonneg (sub_nonneg.2 hβα)]
    exact mul_le_of_le_one_right (sub_nonneg.2 hβα) h2
  calc _ = |(Wfun[u, α, q] - Wfun[u, β, q] - (α - β) * Epress[u, β, q]) +
        (α - β) * Epress[u, β, q]| := by ring_nf
    _ ≤ _ := (abs_add_le _ _).trans (by linarith)

/-- **`r(α, q) = α r*(q, γ_{α,q})` is `1`-Lipschitz in the density `α`**, uniformly in the
overlap `q`, throughout the contraction range `4 e⁴ α D ≤ 1`.  By
`exists_abs_sub_mul_integral_sq_le` there is a measurable fixed point `g` at `β` with
`|α r*(γ_{α,q}) - β r*(g)| ≤ |α - β|`; it takes values in `[-1, 1]`, hence equals the unique
fixed point `γ_{β,q}` (`eq_of_tiltedFieldOperator_fixedPoint`). -/
theorem PairPotential.abs_rAQ_sub_rAQ_le {w w₁ : ℝ → ℝ → ℝ} (hu : PairPotential u w w₁ D)
    {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hαD : 4 * Real.exp 4 * α * D ≤ 1)
    (hβD : 4 * Real.exp 4 * β * D ≤ 1) (q : ℝ) :
    |rAQ[u, α, q] - rAQ[u, β, q]| ≤ |α - β| := by
  have hθ : Measurable (fun p : ℝ × ℝ => √q * p.1 + √(1 - q) * p.2) := by fun_prop
  have hum : ∀ x, Measurable (u · x) := fun x => (hu.lipschitzWith_fst x).continuous.measurable
  obtain ⟨hmα, -, hfα⟩ := fieldFixedPoint_spec hu.abs_le hum hu.continuous_snd hα hαD q
  obtain ⟨hmβ, hbβ, hfβ⟩ := fieldFixedPoint_spec hu.abs_le hum hu.continuous_snd hβ hβD q
  obtain ⟨g, hgm, hgfix, h⟩ := exists_abs_sub_mul_integral_sq_le (μ := γ) (ν := γ)
    (θ := fun p : ℝ × ℝ => √q * p.1 + √(1 - q) * p.2) hu hθ hα hβ
    (by rwa [mul_assoc] at hαD) (by rwa [mul_assoc] at hβD) hmα hfα
  have hg1 : ∀ y, |g y| ≤ 1 := fun y => by
    rw [hgfix y]
    refine (abs_tiltedFieldOperator_le hβ hu.abs_le g y).trans ?_
    have hD : 0 ≤ D := hu.D_nonneg
    nlinarith [mul_nonneg hβ hD, Real.add_one_le_exp (4 : ℝ)]
  have heq : g = fieldFixedPoint u β q :=
    eq_of_tiltedFieldOperator_fixedPoint hθ hu.abs_le hum hβ hβD hgm hmβ hg1 hbβ hgfix hfβ
  subst heq
  exact h

end SpinGlasses
