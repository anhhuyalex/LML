/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.FreeEnergyFormula
public import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.FreeEnergyPressure
public import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.FreeEnergyDensityLipschitz

/-!
# The formula for `W(α, q)` and (5.93), given the pair-product estimate (5.102)

Talagrand, *Spin Glasses* Vol. I, Section 5.5, end of the proof of Proposition 5.5.6.  The
repository's `N + 1` is the book's `N`, `c = 1 / (N + 1)` and `α = M / (N + 1)`.

The book combines three facts: (5.91), `|p*_{N,M} - W(α, q)| ≤ K / √N`; the integrated (5.102),
`|p*_{N,M}(q) - p*_{N,M}(1) - (1/2) ∫_q^1 r(α, x) dx| ≤ K / √N` (this needs the estimate that the
two-replica pair product of (5.101) is within `K / √N` of `r(α, x)`, which is *not* proved in this
file and is taken as the hypothesis `hpair`); and the value (5.103) of `p*_{N,M}(1)`.  Letting
`N → ∞` along `M = ⌊α (N + 1)⌋` one gets
`W(α, q) = (α² / 2) E u(z, z') + (1/2) ∫_q^1 r(α, x) dx`.

The passage from `M / (N + 1)` to the real density `α` uses two Lipschitz estimates with
constants independent of `N` (`FreeEnergyDensityLipschitz`): `W(·, q)` is `(1 + 2 D)`-Lipschitz and
`r(·, q)` is `1`-Lipschitz on the contraction range.

## Main declarations

* `SpinGlasses.PairPotentialTwo.abs_Wfun_sub_formula_le`: the quantitative estimate for fixed
  `N, M` with explicit error terms, from (5.91) and (5.102) as hypotheses;
* `SpinGlasses.PairPotentialTwo.Wfun_eq_of_pairProduct`: the formula for `W` (the hypothesis `hW`
  of `PairPotentialTwo.hasDerivAt_Wfun_q_of_eq`), for `α ≤ 2` and `c₀ α D ≤ 1`, given (5.102) at
  the densities `M / (N + 1)`, `M ≥ 3`;
* `SpinGlasses.PairPotentialTwo.Wfun_eq_Wfun_one_add_of_pairProduct`: the same in the form
  `W(α, q) = W(α, 1) + (1/2) ∫_q^1 r(α, x) dx`;
* `SpinGlasses.PairPotentialTwo.hasDerivAt_Wfun_q_of_pairProduct`: (5.93),
  `∂W/∂q (α, q) = -r(α, q) / 2` on `(0, 1)`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Function
open scoped SpinGlasses.FreeEnergyNotation SpinGlasses.FieldEnergyNotation

namespace SpinGlasses

local notation "γ" => gaussianReal 0 1

variable {u w w₁ w₂ w₁₁ w₁₂ w₂₂ : ℝ → ℝ → ℝ} {D : ℝ}

/-- **Quantitative form of the end of the proof of Proposition 5.5.6, at fixed `N` and `M`.**
Let `β = M / (N + 1) ≤ α ≤ 2` with `4 e⁴ α D ≤ 1` and `M ≥ 1`.  If (5.91) holds at `(N, M, x)` with
error `ε₁` and the pair-product estimate (5.102) holds at all `t ∈ (0, 1)` with error `ε₂`, then
`W(α, x)` is within `(α - β) + 2 D (α - β)² + ε₁ + ε₂ / 2 + (2 (α - β) + 1 / (N + 1)) D +
(α - β) / 2` of `(α² / 2) E u(z, z') + (1/2) ∫_x^1 r(α, t) dt`.  The five terms are the
comparison `W(α, x)` with `W(β, x)` (`abs_Wfun_sub_Wfun_le`), (5.91), the integrated (5.102)
(`abs_pStar_sub_integral_rAQ_le`), the value (5.103) of `p*_{N,M}(1)` (`pStar_one`) against
`(α² / 2) E u`, and the comparison of `∫_x^1 r(β, t) dt` with `∫_x^1 r(α, t) dt`
(`abs_rAQ_sub_rAQ_le`). -/
theorem PairPotentialTwo.abs_Wfun_sub_formula_le
    (hu : PairPotentialTwo u w w₁ w₂ w₁₁ w₁₂ w₂₂ D)
    {α : ℝ} (hα2 : α ≤ 2) (hαD : 4 * Real.exp 4 * α * D ≤ 1) {N M : ℕ} (hM : 1 ≤ M)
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
  have hℓ : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  obtain ⟨β, hβ⟩ : ∃ β : ℝ, β = (M : ℝ) / ((N : ℝ) + 1) := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = 1 / ((N : ℝ) + 1) := ⟨_, rfl⟩
  rw [← hβ] at h91 hpair hβα ⊢
  rw [← hc]
  have hβ0 : 0 ≤ β := by rw [hβ]; positivity
  have hc0 : 0 ≤ c := by rw [hc]; positivity
  have hβ2 : β ≤ 2 := hβα.trans hα2
  have hβD : 4 * Real.exp 4 * β * D ≤ 1 :=
    le_trans (by gcongr) hαD
  have hα0 : 0 ≤ α := hβ0.trans hβα
  have hαD' : 4 * Real.exp 4 * α * D ≤ 1 := hαD
  have hβD' : 4 * Real.exp 4 * β * D ≤ 1 := hβD
  have hum : ∀ t, Measurable (u · t) := fun t =>
    (hP.lipschitzWith_fst t).continuous.measurable
  -- the five pieces
  have e1 := abs_Wfun_sub_Wfun_le hP.abs_le hum hP.continuous_snd hβ0 hβα hαD x
  have e3 := hu.abs_pStar_sub_integral_rAQ_le hβ0 hβD hpair hx
  -- value at q = 1
  have hint : Integrable (uncurry u) (Measure.prod γ γ) :=
    Integrable.of_bound hP.measurable_uncurry.aestronglyMeasurable D
      (ae_of_all _ fun p => (Real.norm_eq_abs _).trans_le (hP.abs_le p.1 p.2))
  have h1 := pStar_one (N := N) (M := M) (u := u) hint
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = ∫ z : ℝ, ∫ z' : ℝ, u z z' ∂γ ∂γ := ⟨_, rfl⟩
  have hEp : ∫ p, u p.1 p.2 ∂(Measure.prod γ γ) = E := by
    rw [hE]
    exact integral_prod (fun p : ℝ × ℝ => u p.1 p.2) hint
  have hEb : |E| ≤ D := by
    rw [hE]
    exact abs_integral_le_of_forall_abs_le γ fun z =>
      abs_integral_le_of_forall_abs_le γ fun z' => hP.abs_le z z'
  have hcoef : (↑(M * (M - 1)) : ℝ) / (2 * ((N : ℝ) + 1) ^ 2) = β * (β - c) / 2 := by
    rw [Nat.cast_mul, Nat.cast_sub hM, hβ, hc]
    push_cast
    field_simp
  rw [hcoef, hEp] at h1
  have hone : |pStar[N, M, u, 1] - α ^ 2 / 2 * E| ≤ (2 * (α - β) + c) * D := by
    rw [h1, ← sub_mul, abs_mul]
    refine mul_le_mul ?_ hEb (abs_nonneg _) (by positivity)
    have hn : 0 ≤ (α - β) * (α + β) + β * c := by
      nlinarith [mul_nonneg hβ0 hc0, mul_nonneg (sub_nonneg.2 hβα) hα0,
        mul_nonneg (sub_nonneg.2 hβα) hβ0]
    have hd : β * (β - c) / 2 - α ^ 2 / 2 = -(((α - β) * (α + β) + β * c) / 2) := by ring
    rw [hd, abs_neg, abs_of_nonneg (by positivity)]
    have : β * c ≤ 2 * c := mul_le_mul_of_nonneg_right hβ2 hc0
    nlinarith [mul_nonneg (sub_nonneg.2 hβα) hα0, mul_nonneg (sub_nonneg.2 hβα) hβ0,
      mul_nonneg (sub_nonneg.2 hβα) (sub_nonneg.2 hα2)]
  -- the integral of `r`
  have hcrα := hu.continuousOn_rAQ hα0 hαD'
  have hcrβ := hu.continuousOn_rAQ hβ0 hβD'
  have hii : ∀ (a : ℝ), ContinuousOn (fun t : ℝ => rAQ[u, a, t]) (Icc 0 1) →
      IntervalIntegrable (fun t : ℝ => rAQ[u, a, t]) volume x 1 := fun a hca => by
    refine (hca.mono ?_).intervalIntegrable
    rw [uIcc_of_le hx.2]
    exact Icc_subset_Icc hx.1 le_rfl
  have hdiff : |(∫ t in x..1, rAQ[u, α, t]) - ∫ t in x..1, rAQ[u, β, t]| ≤ α - β := by
    rw [← intervalIntegral.integral_sub (hii α hcrα) (hii β hcrβ), ← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := α - β) fun t _ => ?_).trans ?_
    · rw [Real.norm_eq_abs]
      exact (hP.abs_rAQ_sub_rAQ_le hα0 hβ0 hαD' hβD' t).trans_eq
        (abs_of_nonneg (sub_nonneg.2 hβα))
    · have : |(1 : ℝ) - x| ≤ 1 := by
        rw [abs_of_nonneg (sub_nonneg.2 hx.2)]; linarith [hx.1]
      exact mul_le_of_le_one_right (sub_nonneg.2 hβα) this
  rw [← hE]
  rw [abs_le] at e1 h91 e3 hone hdiff ⊢
  generalize Wfun[u, α, x] = Wa at *
  generalize Wfun[u, β, x] = Wb at *
  generalize pStar[N, M, u, x] = P at *
  generalize pStar[N, M, u, 1] = P1 at *
  generalize (∫ t in x..1, rAQ[u, α, t]) = Ia at *
  generalize (∫ t in x..1, rAQ[u, β, t]) = Ib at *
  constructor <;> linarith [e1.1, e1.2, h91.1, h91.2, e3.1, e3.2, hone.1, hone.2, hdiff.1, hdiff.2]

/-- **The formula for `W` at the end of the proof of Proposition 5.5.6**, given the pair-product
estimate (5.102).  The hypothesis `hpair` says: for every `N`, every `M ≥ 3` with
`α_M = M / (N + 1) ≤ 2` and `c₁ α_M D ≤ 1`, and every `t ∈ (0, 1)`, the two-replica pair product of
(5.101) is within `K / √(N + 1)` of `r(α_M, t)`; this is the book's estimate (5.102) before
integration, and it is not proved here.  The conclusion: there is a constant `c₀ ≥ 4 e⁴`,
depending only on `c₁` and the universal constant of (5.91), such that for every `0 ≤ α ≤ 2`
with `c₀ α D ≤ 1` and every `x ∈ [0, 1]`,
`W(α, x) = (α² / 2) E u(z, z') + (1/2) ∫_x^1 r(α, t) dt`.  This is the hypothesis `hW` of
`PairPotentialTwo.hasDerivAt_Wfun_q_of_eq`.  The proof applies `abs_Wfun_sub_formula_le` with
`M = ⌊α (N + 1)⌋`, for which `α - M / (N + 1) ≤ 1 / (N + 1) ≤ 1 / √(N + 1)`, and lets
`N → ∞`.  The symmetry `u(s, t) = u(t, s)` is needed for (5.91); the restriction `α ≤ 2` is that
of (5.91), and `c₀ α D ≤ 1` the contraction condition of Lemma 5.4.2. -/
theorem PairPotentialTwo.Wfun_eq_of_pairProduct
    (hu : PairPotentialTwo u w w₁ w₂ w₁₁ w₁₂ w₂₂ D) (hsymm : ∀ x y, u x y = u y x)
    {c₁ K : ℝ}
    (hpair : ∀ {N M : ℕ}, 3 ≤ M → c₁ * ((M : ℝ) / ((N : ℝ) + 1) * D) ≤ 1 →
      (M : ℝ) / ((N : ℝ) + 1) ≤ 2 → ∀ t ∈ Ioo (0 : ℝ) 1,
      |𝔼ξ₂⟨decoupledPairProduct N M w t z τ⟩[z, τ : Fin M;
        pairFieldEnergy (1 / ((N : ℝ) + 1)) u, t] - rAQ[u, (M : ℝ) / ((N : ℝ) + 1), t]| ≤
        K / √((N : ℝ) + 1)) :
    ∃ c₀ : ℝ, 4 * Real.exp 4 ≤ c₀ ∧ ∀ {α : ℝ}, 0 ≤ α → c₀ * (α * D) ≤ 1 → α ≤ 2 →
      ∀ x ∈ Icc (0 : ℝ) 1, Wfun[u, α, x] =
        α ^ 2 / 2 * ∫ z : ℝ, ∫ z' : ℝ, u z z' ∂γ ∂γ + 1 / 2 * ∫ t in x..1, rAQ[u, α, t] := by
  have hP := hu.toPairPotential
  have hD : 0 ≤ D := hP.D_nonneg
  obtain ⟨c₉, hc₉, H⟩ := exists_abs_pStar_sub_Wfun_le
  obtain ⟨Kc, hKc, H'⟩ := H hP.measurable_uncurry hP.abs_le hP.continuous_snd hsymm
  have he4 : (0 : ℝ) < 4 * Real.exp 4 := by positivity
  refine ⟨max c₉ (max c₁ (4 * Real.exp 4)), le_max_of_le_right (le_max_right _ _), ?_⟩
  intro α hα hc hα2 x hx
  rcases hα.eq_or_lt with rfl | hαpos
  · simp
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
  have hbound : ∀ N : ℕ, 3 ≤ α * ((N : ℝ) + 1) → |G| ≤ C / √((N : ℝ) + 1) := by
    intro N hN
    have hℓ : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    have hs1 : (1 : ℝ) ≤ √((N : ℝ) + 1) :=
      Real.one_le_sqrt.2 (by linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)])
    have hsq : √((N : ℝ) + 1) * √((N : ℝ) + 1) = (N : ℝ) + 1 := Real.mul_self_sqrt hℓ.le
    obtain ⟨s, hs⟩ : ∃ s : ℝ, s = √((N : ℝ) + 1) := ⟨_, rfl⟩
    rw [← hs] at hs1 hsq ⊢
    obtain ⟨M, hM⟩ : ∃ M : ℕ, M = ⌊α * ((N : ℝ) + 1)⌋₊ := ⟨_, rfl⟩
    have hM3 : 3 ≤ M := by
      rw [hM]
      exact Nat.le_floor (by exact_mod_cast hN)
    have hMle : (M : ℝ) ≤ α * ((N : ℝ) + 1) := by
      rw [hM]; exact Nat.floor_le (by positivity)
    have hMlt : α * ((N : ℝ) + 1) < M + 1 := by
      rw [hM]; exact Nat.lt_floor_add_one _
    have hβα : (M : ℝ) / ((N : ℝ) + 1) ≤ α := by
      rw [div_le_iff₀ hℓ]; exact hMle
    have hδ : α - (M : ℝ) / ((N : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := by
      have : α - (M : ℝ) / ((N : ℝ) + 1) = (α * ((N : ℝ) + 1) - M) / ((N : ℝ) + 1) := by
        field_simp
      rw [this]
      exact div_le_div_of_nonneg_right (by linarith) hℓ.le
    have hβ2 : (M : ℝ) / ((N : ℝ) + 1) ≤ 2 := hβα.trans hα2
    have hcβ : c₉ * ((M : ℝ) / ((N : ℝ) + 1) * D) ≤ 1 :=
      le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hβα hD) hc₉.le) hc₉α
    have hcβ₁ : c₁ * ((M : ℝ) / ((N : ℝ) + 1) * D) ≤ 1 := by
      have hc₁α := hcα c₁ (le_max_of_le_right (le_max_left _ _))
      rcases le_total 0 c₁ with h0 | h0
      · exact le_trans (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hβα hD) h0) hc₁α
      · exact (mul_nonpos_of_nonpos_of_nonneg h0 (by positivity)).trans zero_le_one
    have h91 := H' hcβ hβ2 x
    have hmain := hu.abs_Wfun_sub_formula_le hα2 hαD (N := N) (M := M) (by omega) hβα hx
      h91 (fun t ht => hpair hM3 hcβ₁ hβ2 t ht)
    rw [← hG, ← hs] at hmain
    obtain ⟨δ, hδdef⟩ : ∃ δ : ℝ, δ = α - (M : ℝ) / ((N : ℝ) + 1) := ⟨_, rfl⟩
    rw [← hδdef] at hmain hδ
    have hδ0 : 0 ≤ δ := by rw [hδdef]; exact sub_nonneg.2 hβα
    have hcs : 1 / ((N : ℝ) + 1) ≤ 1 / s := by
      rw [← hsq]
      exact one_div_le_one_div_of_le (by linarith) (by nlinarith)
    have hδs : δ ≤ 1 / s := hδ.trans hcs
    have hu1 : 1 / s ≤ 1 := by rw [div_le_one (by linarith)]; exact hs1
    have hδ1 : δ ≤ 1 := hδs.trans hu1
    have h1 : D * δ ^ 2 ≤ D * (1 / s) :=
      mul_le_mul_of_nonneg_left (by nlinarith) hD
    have h2 : D * δ ≤ D * (1 / s) := mul_le_mul_of_nonneg_left hδs hD
    have h3 : D * (1 / ((N : ℝ) + 1)) ≤ D * (1 / s) := mul_le_mul_of_nonneg_left hcs hD
    have e1 : Kc / s = Kc * (1 / s) := by ring
    have e2 : K / s = K * (1 / s) := by ring
    have e3 : C / s = C * (1 / s) := by ring
    rw [e1, e2] at hmain
    rw [e3, hC]
    refine hmain.trans ?_
    nlinarith
  have hlim : Filter.Tendsto (fun N : ℕ => C / √((N : ℝ) + 1)) Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun N : ℕ => (N : ℝ) + 1) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
    exact tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp h1)
  have hev : ∀ᶠ N : ℕ in Filter.atTop, |G| ≤ C / √((N : ℝ) + 1) := by
    refine Filter.eventually_atTop.2 ⟨⌈3 / α⌉₊, fun N hN => hbound N ?_⟩
    have h3 : 3 / α ≤ (N : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hN)
    rw [div_le_iff₀ hαpos] at h3
    nlinarith
  have hG0 : |G| ≤ 0 := ge_of_tendsto hlim hev
  rw [abs_nonpos_iff, hG] at hG0
  exact sub_eq_zero.1 hG0

/-- **The formula for `W` in the form `W(α, q) = W(α, 1) + (1/2) ∫_q^1 r(α, x) dx`.**  This is
`Wfun_eq_of_pairProduct` at `q = 1`, where the integral vanishes, subtracted from itself at `x`. -/
theorem PairPotentialTwo.Wfun_eq_Wfun_one_add_of_pairProduct
    (hu : PairPotentialTwo u w w₁ w₂ w₁₁ w₁₂ w₂₂ D) (hsymm : ∀ x y, u x y = u y x)
    {c₁ K : ℝ}
    (hpair : ∀ {N M : ℕ}, 3 ≤ M → c₁ * ((M : ℝ) / ((N : ℝ) + 1) * D) ≤ 1 →
      (M : ℝ) / ((N : ℝ) + 1) ≤ 2 → ∀ t ∈ Ioo (0 : ℝ) 1,
      |𝔼ξ₂⟨decoupledPairProduct N M w t z τ⟩[z, τ : Fin M;
        pairFieldEnergy (1 / ((N : ℝ) + 1)) u, t] - rAQ[u, (M : ℝ) / ((N : ℝ) + 1), t]| ≤
        K / √((N : ℝ) + 1)) :
    ∃ c₀ : ℝ, 4 * Real.exp 4 ≤ c₀ ∧ ∀ {α : ℝ}, 0 ≤ α → c₀ * (α * D) ≤ 1 → α ≤ 2 →
      ∀ x ∈ Icc (0 : ℝ) 1,
        Wfun[u, α, x] = Wfun[u, α, 1] + 1 / 2 * ∫ t in x..1, rAQ[u, α, t] := by
  obtain ⟨c₀, hc₀, H⟩ := hu.Wfun_eq_of_pairProduct hsymm hpair
  refine ⟨c₀, hc₀, fun hα hc hα2 x hx => ?_⟩
  rw [H hα hc hα2 x hx, H hα hc hα2 1 ⟨zero_le_one, le_rfl⟩, intervalIntegral.integral_same,
    mul_zero, add_zero]

/-- **Talagrand (5.93), given the pair-product estimate (5.102).**  Under the hypothesis `hpair`
of `Wfun_eq_of_pairProduct` there is `c₀ ≥ 4 e⁴` such that for `0 ≤ α ≤ 2` with `c₀ α D ≤ 1` and
`q ∈ (0, 1)`, `∂W/∂q (α, q) = -r(α, q) / 2`.  Apply `hasDerivAt_Wfun_q_of_eq` to the formula
for `W`. -/
theorem PairPotentialTwo.hasDerivAt_Wfun_q_of_pairProduct
    (hu : PairPotentialTwo u w w₁ w₂ w₁₁ w₁₂ w₂₂ D) (hsymm : ∀ x y, u x y = u y x)
    {c₁ K : ℝ}
    (hpair : ∀ {N M : ℕ}, 3 ≤ M → c₁ * ((M : ℝ) / ((N : ℝ) + 1) * D) ≤ 1 →
      (M : ℝ) / ((N : ℝ) + 1) ≤ 2 → ∀ t ∈ Ioo (0 : ℝ) 1,
      |𝔼ξ₂⟨decoupledPairProduct N M w t z τ⟩[z, τ : Fin M;
        pairFieldEnergy (1 / ((N : ℝ) + 1)) u, t] - rAQ[u, (M : ℝ) / ((N : ℝ) + 1), t]| ≤
        K / √((N : ℝ) + 1)) :
    ∃ c₀ : ℝ, 4 * Real.exp 4 ≤ c₀ ∧ ∀ {α : ℝ}, 0 ≤ α → c₀ * (α * D) ≤ 1 → α ≤ 2 →
      ∀ q ∈ Ioo (0 : ℝ) 1,
        HasDerivAt (fun q' : ℝ => Wfun[u, α, q']) (-(rAQ[u, α, q] / 2)) q := by
  obtain ⟨c₀, hc₀, H⟩ := hu.Wfun_eq_of_pairProduct hsymm hpair
  refine ⟨c₀, hc₀, fun hα hc hα2 q hq => ?_⟩
  refine hu.hasDerivAt_Wfun_q_of_eq hα ?_ hq (H hα hc hα2)
  rw [mul_assoc]
  exact le_trans (mul_le_mul_of_nonneg_right hc₀ (mul_nonneg hα hu.toPairPotential.D_nonneg)) hc

end SpinGlasses
