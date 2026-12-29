/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.FreeEnergyBase
import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.FreeEnergyDensity
import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.FreeEnergyFormula
import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.FreeEnergyPairEstimate
import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.FreeEnergyPressure
import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.OverlapVarianceInequality
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Iterated.IteratedBound
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.BoundedTilted
public import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.CavityModel
public import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.FieldFixedPointDerivative
public import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.FreeEnergyDerivativeQ
import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.FieldFixedPointContinuity

/-!
# The formulas for `p*_{N,M}(q)` and `W(α, q)`, (5.102) and (5.93)

Talagrand, *Spin Glasses* Vol. I, Section 5.5, end of the proof of Proposition 5.5.6.  The
repository's `N + 1` is the book's `N`, `c = 1 / (N + 1)` and `α = M / (N + 1)`.

The book combines three facts: (5.91), `|p*_{N,M} - W(α, q)| ≤ K / √N`
(`exists_abs_pStar_sub_Wfun_le`); the integrated (5.102),
`|p*_{N,M}(q) - p*_{N,M}(1) - (1/2) ∫_q^1 r(α, x) dx| ≤ K / √N`, which rests on the estimate that
the two-replica pair product of (5.101) is within `K / √N` of `r(α, x)`
(`exists_abs_pairProduct_sub_rAQ_le`); and the value (5.103) of `p*_{N,M}(1)`.  Letting
`N → ∞` along `M = ⌊α (N + 1)⌋` one gets
`W(α, q) = (α² / 2) E u(z, z') + (1/2) ∫_q^1 r(α, x) dx`.

The passage from `M / (N + 1)` to the real density `α` uses two Lipschitz estimates with
constants independent of `N`: on the contraction range `W(·, q)` is `(1 + 2 D)`-Lipschitz and
`r(·, q)`, `r(α, q) = α r*(q, γ_{α,q})`, is `1`-Lipschitz.

The estimate `exists_abs_pairProduct_sub_rAQ_le` also removes the hypothesis `hpair` of
`FreeEnergyFormula`, which gives (5.102) and its integrated form for `p*_{N,M}`.

## Main declarations

* `SpinGlasses.abs_Epress_le`: `|E log E_ξ exp γ_{α,q}(θ)| ≤ 1`, because `|γ_{α,q}| ≤ 1`;
* `SpinGlasses.abs_Wfun_sub_Wfun_le`: for `β ≤ α` in the contraction range,
  `|W(α, q) - W(β, q)| ≤ (α - β) + 2 D (α - β)²` (the integral (5.90) of a function bounded by
  `1`, together with the quadratic left-endpoint estimate `abs_sub_Wfun_sub_mul_le`);
* `SpinGlasses.PairPotential.abs_rAQ_sub_rAQ_le`: `|r(α, q) - r(β, q)| ≤ |α - β|`, the stability of
  `α r*` in `α` (`exists_abs_sub_mul_integral_sq_le`) combined with the uniqueness of the fixed
  point `γ_{β,q}`;
* `SpinGlasses.exists_hasDerivAt_pStar_q_add_le`: (5.102), `|∂_q p* + r(α, q)/2| ≤ K / √(N+1)`;
* `SpinGlasses.exists_abs_pStar_sub_formula_le`: the integrated form with the value (5.103) at
  `q = 1`, `|p*(q) - (α²/2 E u + (1/2) ∫_q^1 r(α, x) dx)| ≤ K / √(N+1)`;
* `SpinGlasses.PairPotentialTwo.abs_Wfun_sub_formula_le`: the quantitative estimate for fixed
  `N, M` with explicit error terms `ε₁` (for (5.91)) and `ε₂` (for (5.102));
* `SpinGlasses.exists_Wfun_eq`: the formula for `W`, with a universal constant `c₀`;
* `SpinGlasses.exists_Wfun_eq_Wfun_one_add`: the same in the form
  `W(α, q) = W(α, 1) + (1/2) ∫_q^1 r(α, x) dx`;
* `SpinGlasses.exists_hasDerivAt_Wfun_q`: (5.93), `∂W/∂q (α, q) = -r(α, q) / 2` on `(0, 1)`.

The hypotheses are those of the book: `D ≥ 1`, `c₀ α D ≤ 1` with a universal `c₀`, the symmetry
(5.2) of `u`, and `α ≥ 0`.  The restriction `α ≤ 2` of the estimates (5.91) and (5.102) is
derived from them (`le_two_of_mul_mul_le_one`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Function
open scoped SpinGlasses.FreeEnergyNotation SpinGlasses.FieldEnergyNotation
  SpinGlasses.StdGaussianNotation

namespace SpinGlasses

section DensityLipschitz

/-! ### Lipschitz dependence on the density -/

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
`exists_abs_sub_mul_integral_sq_le` there is a fixed point `g` at `β` with
`|α r*(γ_{α,q}) - β r*(g)| ≤ |α - β|`; it equals the unique fixed point `γ_{β,q}`
(`existsUnique_tiltedFieldOperator_fixedPoint`). -/
theorem PairPotential.abs_rAQ_sub_rAQ_le {w w₁ : ℝ → ℝ → ℝ} (hu : PairPotential u w w₁ D)
    {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hαD : 4 * Real.exp 4 * α * D ≤ 1)
    (hβD : 4 * Real.exp 4 * β * D ≤ 1) (q : ℝ) :
    |rAQ[u, α, q] - rAQ[u, β, q]| ≤ |α - β| := by
  have hθ : Measurable (fun p : ℝ × ℝ => √q * p.1 + √(1 - q) * p.2) := by fun_prop
  obtain ⟨-, -, hfα⟩ := fieldFixedPoint_spec hu.abs_le hu.measurable_fst hu.continuous_snd hα hαD q
  obtain ⟨-, -, hfβ⟩ := fieldFixedPoint_spec hu.abs_le hu.measurable_fst hu.continuous_snd hβ hβD q
  obtain ⟨g, hgfix, h⟩ := exists_abs_sub_mul_integral_sq_le (μ := γ) (ν := γ)
    (θ := fun p : ℝ × ℝ => √q * p.1 + √(1 - q) * p.2) hu hθ hα hβ
    (by rwa [mul_assoc] at hαD) (by rwa [mul_assoc] at hβD) hfα
  have heq : g = fieldFixedPoint u β q :=
    (existsUnique_tiltedFieldOperator_fixedPoint hθ hu.abs_le hu.measurable_fst hu.continuous_snd
      hβ hβD).unique hgfix hfβ
  subst heq
  exact h

end DensityLipschitz

/-! ### The `q`-derivative and the `q`-formula for `p*_{N,M}` -/

/-- **(5.102).** For `0 < q < 1`, `p*_{N,M}` is differentiable at `q` with
`|∂p*/∂q + r(α, q)/2| ≤ K / √(N+1)`, `α = M/(N+1)`. -/
theorem exists_hasDerivAt_pStar_q_add_le :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ {u w w₁ w₂ w₁₁ w₁₂ w₂₂ : ℝ → ℝ → ℝ} {D : ℝ},
      PairPotentialTwo u w w₁ w₂ w₁₁ w₁₂ w₂₂ D → (∀ x y, u x y = u y x) → 1 ≤ D →
      ∃ Kc : ℝ, 0 ≤ Kc ∧ ∀ {N M : ℕ} {α : ℝ}, α = M / ((N : ℝ) + 1) →
      c₀ * (α * D) ≤ 1 → ∀ {q : ℝ}, q ∈ Ioo (0 : ℝ) 1 →
      ∃ d : ℝ, HasDerivAt (fun q' : ℝ => pStar[N, M, u, q']) d q ∧
        |d + rAQ[u, α, q] / 2| ≤ Kc / √((N : ℝ) + 1) := by
  obtain ⟨c₀, hc₀, H⟩ := exists_abs_pairProduct_sub_rAQ_le
  refine ⟨max c₀ (4 * Real.exp 4), lt_max_of_lt_left hc₀,
    fun {u w w₁ w₂ w₁₁ w₁₂ w₂₂ D} hu hsymm hD1 => ?_⟩
  obtain ⟨Kc, hKc, H'⟩ := H hu hsymm hD1
  refine ⟨Kc / 2, by positivity, fun {N M α} hα hc {q} hq => ?_⟩
  have hD : 0 ≤ D := hu.toPairPotential.D_nonneg
  have hα0 : 0 ≤ α * D := mul_nonneg (by rw [hα]; positivity) hD
  have hc' : c₀ * (α * D) ≤ 1 := (mul_le_mul_of_nonneg_right (le_max_left _ _) hα0).trans hc
  obtain ⟨d, hd, hd'⟩ := exists_hasDerivAt_pStar_q_add_le_of_pairProduct hu.toPairPotential
    (α := α) hq (H' hα hc' (Ioo_subset_Icc_self hq))
  exact ⟨d, hd, hd'.trans_eq (by ring)⟩

/-- **The formula for `p*` in `q`, (5.102) integrated with (5.103).** For `q ∈ [0, 1]`,
`|p*_{N,M}(q) - (α²/2 E u(z, z') + (1/2) ∫_q^1 r(α, x) dx)| ≤ K / √(N+1)`, `α = M/(N+1)`. -/
theorem exists_abs_pStar_sub_formula_le :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ {u w w₁ w₂ w₁₁ w₁₂ w₂₂ : ℝ → ℝ → ℝ} {D : ℝ},
      PairPotentialTwo u w w₁ w₂ w₁₁ w₁₂ w₂₂ D → (∀ x y, u x y = u y x) → 1 ≤ D →
      ∃ Kc : ℝ, 0 ≤ Kc ∧ ∀ {N M : ℕ} {α : ℝ}, α = M / ((N : ℝ) + 1) →
      c₀ * (α * D) ≤ 1 → ∀ {q : ℝ}, q ∈ Icc (0 : ℝ) 1 →
      |pStar[N, M, u, q] - (α ^ 2 / 2 * ∫ z : ℝ, ∫ z' : ℝ, u z z' ∂γ ∂γ +
          1 / 2 * ∫ x in q..1, rAQ[u, α, x])| ≤ Kc / √((N : ℝ) + 1) := by
  obtain ⟨c₀, hc₀, H⟩ := exists_abs_pairProduct_sub_rAQ_le
  refine ⟨max c₀ (4 * Real.exp 4), lt_max_of_lt_left hc₀,
    fun {u w w₁ w₂ w₁₁ w₁₂ w₂₂ D} hu hsymm hD1 => ?_⟩
  obtain ⟨Kc, hKc, H'⟩ := H hu hsymm hD1
  have hP := hu.toPairPotential
  have hD : 0 ≤ D := hP.D_nonneg
  refine ⟨Kc / 2 + D, by positivity, fun {N M α} hα hc {q} hq => ?_⟩
  have hα0 : 0 ≤ α := by rw [hα]; positivity
  have hαD0 : 0 ≤ α * D := mul_nonneg hα0 hD
  have hc4' : 4 * Real.exp 4 * (α * D) ≤ 1 :=
    (mul_le_mul_of_nonneg_right (le_max_right _ _) hαD0).trans hc
  have hc4 : 4 * Real.exp 4 * α * D ≤ 1 := by rwa [mul_assoc]
  have hc' : c₀ * (α * D) ≤ 1 :=
    (mul_le_mul_of_nonneg_right (le_max_left _ _) hαD0).trans hc
  have hpair : ∀ x ∈ Ioo (0 : ℝ) 1,
      |𝔼ξ₂⟨decoupledPairProduct N M w x z τ⟩[z, τ : Fin M;
        pairFieldEnergy (1 / ((N : ℝ) + 1)) u, x] - rAQ[u, α, x]| ≤ Kc / √((N : ℝ) + 1) :=
    fun x hx => H' hα hc' (Ioo_subset_Icc_self hx)
  have h1 := hu.abs_pStar_sub_integral_rAQ_le hα0 hc4 hpair hq
  have hα2 : α ≤ 2 := le_two_of_mul_mul_le_one two_le_four_mul_exp_four hα0 hD1 hc4'
  have hone := abs_pStar_one_sub_le (N := N) (M := M) hP.measurable_uncurry hP.abs_le hα.ge hα2
  rw [← hα, sub_self α, mul_zero, zero_add] at hone
  have hs : 1 / ((N : ℝ) + 1) * D ≤ D / √((N : ℝ) + 1) := by
    rw [one_div_mul_eq_div]
    exact div_le_div_of_nonneg_left hD (Real.sqrt_pos.2 (by positivity))
      (Real.sqrt_le_self_iff.2 (Or.inr (le_add_of_nonneg_left N.cast_nonneg)))
  have e : (Kc / 2 + D) / √((N : ℝ) + 1) = 1 / 2 * (Kc / √((N : ℝ) + 1)) + D / √((N : ℝ) + 1) := by
    ring
  rw [e]
  rw [abs_le] at h1 hone ⊢
  constructor <;> linarith only [h1.1, h1.2, hone.1, hone.2, hs]

/-! ### The formula for `W` -/

variable {u w w₁ w₂ w₁₁ w₁₂ w₂₂ : ℝ → ℝ → ℝ} {D : ℝ}

/-- **Quantitative form of the end of the proof of Proposition 5.5.6, at fixed `N` and `M`.**
Let `β = M / (N + 1) ≤ α ≤ 2` with `4 e⁴ α D ≤ 1`.  If (5.91) holds at `(N, M, x)` with
error `ε₁` and the pair-product estimate (5.102) holds at all `t ∈ (0, 1)` with error `ε₂`, then
`W(α, x)` is within `(α - β) + 2 D (α - β)² + ε₁ + ε₂ / 2 + (2 (α - β) + 1 / (N + 1)) D +
(α - β) / 2` of `(α² / 2) E u(z, z') + (1/2) ∫_x^1 r(α, t) dt`.  The five terms are the
comparison `W(α, x)` with `W(β, x)` (`abs_Wfun_sub_Wfun_le`), (5.91), the integrated (5.102)
(`abs_pStar_sub_integral_rAQ_le`), the value (5.103) of `p*_{N,M}(1)` against `(α² / 2) E u`
(`abs_pStar_one_sub_le`), and the comparison of `∫_x^1 r(β, t) dt` with `∫_x^1 r(α, t) dt`
(`abs_rAQ_sub_rAQ_le`). -/
theorem PairPotentialTwo.abs_Wfun_sub_formula_le
    (hu : PairPotentialTwo u w w₁ w₂ w₁₁ w₁₂ w₂₂ D)
    {α : ℝ} (hα2 : α ≤ 2) (hαD : 4 * Real.exp 4 * α * D ≤ 1) {N M : ℕ}
    (hβα : (M : ℝ) / ((N : ℝ) + 1) ≤ α) {ε₁ ε₂ : ℝ} {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    (h91 : |pStar[N, M, u, x] - Wfun[u, (M : ℝ) / ((N : ℝ) + 1), x]| ≤ ε₁)
    (hpair : ∀ t ∈ Ioo (0 : ℝ) 1,
      |𝔼ξ₂⟨decoupledPairProduct N M w t z τ⟩[z, τ : Fin M;
        pairFieldEnergy (1 / ((N : ℝ) + 1)) u, t] - rAQ[u, (M : ℝ) / ((N : ℝ) + 1), t]| ≤ ε₂) :
    |Wfun[u, α, x] - (α ^ 2 / 2 * ∫ z : ℝ, ∫ z' : ℝ, u z z' ∂γ ∂γ +
        1 / 2 * ∫ t in x..1, rAQ[u, α, t])| ≤
      ((α - (M : ℝ) / ((N : ℝ) + 1)) + 2 * D * (α - (M : ℝ) / ((N : ℝ) + 1)) ^ 2) + ε₁ +
        ε₂ / 2 + (2 * (α - (M : ℝ) / ((N : ℝ) + 1)) + 1 / ((N : ℝ) + 1)) * D +
        (α - (M : ℝ) / ((N : ℝ) + 1)) / 2 := by
  have hP := hu.toPairPotential
  have hD : 0 ≤ D := hP.D_nonneg
  obtain ⟨β, hβ⟩ : ∃ β : ℝ, β = (M : ℝ) / ((N : ℝ) + 1) := ⟨_, rfl⟩
  rw [← hβ] at h91 hpair hβα ⊢
  have hβ0 : 0 ≤ β := by rw [hβ]; positivity
  have hβD : 4 * Real.exp 4 * β * D ≤ 1 :=
    le_trans (by gcongr) hαD
  have hα0 : 0 ≤ α := hβ0.trans hβα
  -- the five pieces
  have e1 := abs_Wfun_sub_Wfun_le hP.abs_le hP.measurable_fst hP.continuous_snd hβ0 hβα hαD x
  have e3 := hu.abs_pStar_sub_integral_rAQ_le hβ0 hβD hpair hx
  have hone := abs_pStar_one_sub_le (N := N) hP.measurable_uncurry hP.abs_le
    (by rw [← hβ]; exact hβα) hα2
  rw [← hβ] at hone
  -- the integral of `r`
  have hcrα := hu.continuousOn_rAQ hα0 hαD
  have hcrβ := hu.continuousOn_rAQ hβ0 hβD
  have hii : ∀ (a : ℝ), ContinuousOn (fun t : ℝ => rAQ[u, a, t]) (Icc 0 1) →
      IntervalIntegrable (fun t : ℝ => rAQ[u, a, t]) volume x 1 := fun a hca => by
    refine (hca.mono ?_).intervalIntegrable
    rw [uIcc_of_le hx.2]
    exact Icc_subset_Icc hx.1 le_rfl
  have hdiff : |(∫ t in x..1, rAQ[u, α, t]) - ∫ t in x..1, rAQ[u, β, t]| ≤ α - β := by
    rw [← intervalIntegral.integral_sub (hii α hcrα) (hii β hcrβ), ← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := α - β) fun t _ => ?_).trans ?_
    · rw [Real.norm_eq_abs]
      exact (hP.abs_rAQ_sub_rAQ_le hα0 hβ0 hαD hβD t).trans_eq
        (abs_of_nonneg (sub_nonneg.2 hβα))
    · have : |(1 : ℝ) - x| ≤ 1 := by
        rw [abs_of_nonneg (sub_nonneg.2 hx.2)]; linarith [hx.1]
      exact mul_le_of_le_one_right (sub_nonneg.2 hβα) this
  rw [abs_le] at e1 h91 e3 hone hdiff ⊢
  generalize (∫ z : ℝ, ∫ z' : ℝ, u z z' ∂γ ∂γ) = E at *
  generalize Wfun[u, α, x] = Wa at *
  generalize Wfun[u, β, x] = Wb at *
  generalize pStar[N, M, u, x] = P at *
  generalize pStar[N, M, u, 1] = P1 at *
  generalize (∫ t in x..1, rAQ[u, α, t]) = Ia at *
  generalize (∫ t in x..1, rAQ[u, β, t]) = Ib at *
  constructor <;>
    linarith only [e1.1, e1.2, h91.1, h91.2, e3.1, e3.2, hone.1, hone.2, hdiff.1, hdiff.2]

/-- The five error terms of `abs_Wfun_sub_formula_le` for a density within `1/m` of `α`, with the
errors `K₁/√m` and `K₂/√m` of (5.91) and (5.102), add up to `O(1/√m)`. -/
private theorem formula_error_le {D K₁ K₂ δ m : ℝ} (hD : 0 ≤ D) (hm : 1 ≤ m) (hδ0 : 0 ≤ δ)
    (hδ : δ ≤ 1 / m) :
    (δ + 2 * D * δ ^ 2) + K₁ / √m + K₂ / √m / 2 + (2 * δ + 1 / m) * D + δ / 2 ≤
      (1 + 2 * D + K₁ + K₂ / 2 + 3 * D + 1 / 2) / √m := by
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = 1 / √m := ⟨_, rfl⟩
  have hs : 1 ≤ √m := Real.one_le_sqrt.2 hm
  have hs0 : 0 < √m := zero_lt_one.trans_le hs
  have hmx : 1 / m ≤ x := hx ▸ one_div_le_one_div_of_le hs0
    (Real.sqrt_le_self_iff.2 (Or.inr hm))
  have hx1 : x ≤ 1 := by rw [hx, div_le_one hs0]; exact hs
  have hδx := hδ.trans hmx
  have h1 : D * δ ^ 2 ≤ D * x := mul_le_mul_of_nonneg_left (by nlinarith) hD
  have h2 := mul_le_mul_of_nonneg_left hδx hD
  have h3 := mul_le_mul_of_nonneg_left hmx hD
  have h4 (a : ℝ) : a / √m = a * x := by rw [hx, mul_one_div]
  simp only [h4]
  linarith

/-- **The formula for `W` at the end of the proof of Proposition 5.5.6.**  There is a universal
`c₀ ≥ 4 e⁴` such that for every symmetric `PairPotentialTwo` with `D ≥ 1`, every `α ≥ 0` with
`c₀ α D ≤ 1` and every `x ∈ [0, 1]`,
`W(α, x) = (α² / 2) E u(z, z') + (1/2) ∫_x^1 r(α, t) dt`.  The proof applies
`abs_Wfun_sub_formula_le` with `M = ⌊α (N + 1)⌋`, for which `α - M / (N + 1) ≤ 1 / (N + 1)`, with
(5.91) (`exists_abs_pStar_sub_Wfun_le`) and the pair-product estimate (5.102)
(`exists_abs_pairProduct_sub_rAQ_le`), and lets `N → ∞`.  The book's `D ≥ 1` gives `α ≤ 1 / 2`
through `le_two_of_mul_mul_le_one`, which is the restriction `α ≤ 2` of `abs_Wfun_sub_formula_le`.
The symmetry `u(s, t) = u(t, s)` is the book's (5.2). -/
theorem exists_Wfun_eq :
    ∃ c₀ : ℝ, 4 * Real.exp 4 ≤ c₀ ∧ ∀ {u w w₁ w₂ w₁₁ w₁₂ w₂₂ : ℝ → ℝ → ℝ} {D : ℝ},
      PairPotentialTwo u w w₁ w₂ w₁₁ w₁₂ w₂₂ D → (∀ x y, u x y = u y x) → 1 ≤ D →
      ∀ {α : ℝ}, 0 ≤ α → c₀ * (α * D) ≤ 1 → ∀ x ∈ Icc (0 : ℝ) 1, Wfun[u, α, x] =
        α ^ 2 / 2 * ∫ z : ℝ, ∫ z' : ℝ, u z z' ∂γ ∂γ + 1 / 2 * ∫ t in x..1, rAQ[u, α, t] := by
  obtain ⟨c₉, hc₉, H⟩ := exists_abs_pStar_sub_Wfun_le
  obtain ⟨c₁, hc₁, Hp⟩ := exists_abs_pairProduct_sub_rAQ_le
  refine ⟨max c₉ (max c₁ (4 * Real.exp 4)), le_max_of_le_right (le_max_right _ _), ?_⟩
  intro u w w₁ w₂ w₁₁ w₁₂ w₂₂ D hu hsymm hD1 α hα hc x hx
  have hP := hu.toPairPotential
  have hD : 0 ≤ D := hP.D_nonneg
  obtain ⟨Kc, hKc, H'⟩ := H hP.measurable_uncurry hP.abs_le hP.continuous_snd hsymm hD1
  obtain ⟨K, hK, Hp'⟩ := Hp hu hsymm hD1
  have hα2 : α ≤ 2 := le_two_of_mul_mul_le_one
    (two_le_four_mul_exp_four.trans (le_max_of_le_right (le_max_right _ _))) hα hD1 hc
  have hαD0 : 0 ≤ α * D := mul_nonneg hα hD
  have hcα : ∀ a : ℝ, a ≤ max c₉ (max c₁ (4 * Real.exp 4)) → a * (α * D) ≤ 1 := fun a ha =>
    (mul_le_mul_of_nonneg_right ha hαD0).trans hc
  have hc₉α := hcα c₉ (le_max_left _ _)
  have hαD : 4 * Real.exp 4 * α * D ≤ 1 := by
    rw [mul_assoc]
    exact hcα _ ((le_max_right _ _).trans' (le_max_right _ _))
  obtain ⟨C, hC⟩ : ∃ C : ℝ, C = 1 + 2 * D + Kc + K / 2 + 3 * D + 1 / 2 := ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G : ℝ, G = Wfun[u, α, x] - (α ^ 2 / 2 * ∫ z : ℝ, ∫ z' : ℝ, u z z' ∂γ ∂γ +
      1 / 2 * ∫ t in x..1, rAQ[u, α, t]) := ⟨_, rfl⟩
  have hbound (N : ℕ) : |G| ≤ C / √((N : ℝ) + 1) := by
    have hℓ : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    obtain ⟨M, hM⟩ : ∃ M : ℕ, M = ⌊α * ((N : ℝ) + 1)⌋₊ := ⟨_, rfl⟩
    have hβα : (M : ℝ) / ((N : ℝ) + 1) ≤ α :=
      (div_le_iff₀ hℓ).2 (hM ▸ Nat.floor_le (by positivity))
    have hδ : α - (M : ℝ) / ((N : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := by
      rw [sub_le_iff_le_add', ← add_div, le_div_iff₀ hℓ, hM]
      exact (Nat.lt_floor_add_one _).le
    have hcβ {a : ℝ} (ha : 0 ≤ a) (h : a ≤ max c₉ (max c₁ (4 * Real.exp 4))) :
        a * ((M : ℝ) / ((N : ℝ) + 1) * D) ≤ 1 :=
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hβα hD) ha).trans (hcα a h)
    have hmain := hu.abs_Wfun_sub_formula_le hα2 hαD (N := N) (M := M) hβα hx
      (H' (hcβ hc₉.le (le_max_left _ _)) x) fun t ht =>
        Hp' rfl (hcβ hc₁.le (le_max_of_le_right (le_max_left _ _))) (Ioo_subset_Icc_self ht)
    rw [← hG] at hmain
    refine hmain.trans ?_
    rw [hC]
    exact formula_error_le hD (le_add_of_nonneg_left N.cast_nonneg) (sub_nonneg.2 hβα) hδ
  have hlim : Filter.Tendsto (fun N : ℕ => C / √((N : ℝ) + 1)) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp
      (Filter.tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop))
  have hG0 : |G| ≤ 0 := ge_of_tendsto' hlim hbound
  rw [abs_nonpos_iff, hG] at hG0
  exact sub_eq_zero.1 hG0

/-- **The formula for `W` in the form `W(α, q) = W(α, 1) + (1/2) ∫_q^1 r(α, x) dx`.**  This is
`exists_Wfun_eq` at `q = 1`, where the integral vanishes, subtracted from itself at `x`. -/
theorem exists_Wfun_eq_Wfun_one_add :
    ∃ c₀ : ℝ, 4 * Real.exp 4 ≤ c₀ ∧ ∀ {u w w₁ w₂ w₁₁ w₁₂ w₂₂ : ℝ → ℝ → ℝ} {D : ℝ},
      PairPotentialTwo u w w₁ w₂ w₁₁ w₁₂ w₂₂ D → (∀ x y, u x y = u y x) → 1 ≤ D →
      ∀ {α : ℝ}, 0 ≤ α → c₀ * (α * D) ≤ 1 → ∀ x ∈ Icc (0 : ℝ) 1,
        Wfun[u, α, x] = Wfun[u, α, 1] + 1 / 2 * ∫ t in x..1, rAQ[u, α, t] := by
  obtain ⟨c₀, hc₀, H⟩ := exists_Wfun_eq
  refine ⟨c₀, hc₀, fun {u w w₁ w₂ w₁₁ w₁₂ w₂₂ D} hu hsymm hD1 {α} hα hc x hx => ?_⟩
  have h1 := H hu hsymm hD1 hα hc 1 ⟨zero_le_one, le_rfl⟩
  rw [intervalIntegral.integral_same, mul_zero, add_zero] at h1
  rw [H hu hsymm hD1 hα hc x hx, h1]

/-- **Talagrand (5.93).**  There is a universal `c₀ ≥ 4 e⁴` such that for every symmetric
`PairPotentialTwo` with `D ≥ 1`, every `α ≥ 0` with `c₀ α D ≤ 1` and `q ∈ (0, 1)`,
`∂W/∂q (α, q) = -r(α, q) / 2`.  Apply `hasDerivAt_Wfun_q_of_eq` to `exists_Wfun_eq`. -/
theorem exists_hasDerivAt_Wfun_q :
    ∃ c₀ : ℝ, 4 * Real.exp 4 ≤ c₀ ∧ ∀ {u w w₁ w₂ w₁₁ w₁₂ w₂₂ : ℝ → ℝ → ℝ} {D : ℝ},
      PairPotentialTwo u w w₁ w₂ w₁₁ w₁₂ w₂₂ D → (∀ x y, u x y = u y x) → 1 ≤ D →
      ∀ {α : ℝ}, 0 ≤ α → c₀ * (α * D) ≤ 1 → ∀ q ∈ Ioo (0 : ℝ) 1,
        HasDerivAt (fun q' : ℝ => Wfun[u, α, q']) (-(rAQ[u, α, q] / 2)) q := by
  obtain ⟨c₀, hc₀, H⟩ := exists_Wfun_eq
  refine ⟨c₀, hc₀, fun {u w w₁ w₂ w₁₁ w₁₂ w₂₂ D} hu hsymm hD1 {α} hα hc q hq => ?_⟩
  refine hu.hasDerivAt_Wfun_q_of_eq hα ?_ hq (H hu hsymm hD1 hα hc)
  rw [mul_assoc]
  exact le_trans (mul_le_mul_of_nonneg_right hc₀ (mul_nonneg hα hu.toPairPotential.D_nonneg)) hc

end SpinGlasses
