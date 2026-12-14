/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.FreeEnergyPressureSharp
public import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.InterpOverlapPairProduct

/-!
# Theorem 5.5.8 at rate `K/N` (Exercise 5.5.9)

Talagrand, *Spin Glasses* Vol. I, Exercise 5.5.9: the bound (5.104) of Theorem 5.5.8,
`|p_{N,M} - RS(α)| ≤ K/√N`, improves to `K/N`. Both inputs of the proof of Theorem 5.5.8 are
sharpened: (5.91) at rate `K/N` (`exists_abs_pStar_sub_Wfun_le_mul`) and (5.105) at rate `K/N`
(`exists_abs_integral_interp_overlap_mul_pairProduct_sub_le`); the mean value step
`abs_pFree_sub_interpPressure_zero_add_le_of_abs_le` and `p_{N,M,0}` (`interpPressure_zero`)
are those of the book's proof.

The book's `K/√N` theorem `exists_abs_pFree_sub_rs_le_of_overlap` is kept: it formalizes the
book's own proof of Theorem 5.5.8, which needs neither the field transport nor (5.77) for the
interpolating system.

## Main declarations

* `SpinGlasses.exists_abs_pFree_sub_rs_le_mul`: (5.104) at rate `K/N`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Function
open scoped SpinGlasses.FreeEnergyNotation SpinGlasses.FieldEnergyNotation

namespace SpinGlasses

/-- **Theorem 5.5.8 at rate `K/N` (Exercise 5.5.9).** There is a universal `c₀ ≥ 4` such that for
every symmetric `PairPotentialTwo` with `D ≥ 1` there is `Kc ≥ 0` with
`|p_{N,M} - RS(α)| ≤ Kc/(N+1)`, `RS(α) = W(α, q) - (r/2)(1 - q) + E log ch(z √r) + log 2`,
for every solution `(q, r, γ)` of (5.46), (5.81), (5.82) at `α = M/(N+1)` with `c₀ α D ≤ 1`.

Hypotheses, against the book: exactly those of Theorem 5.5.8; `r ≥ 0` and `q ∈ [0, 1]` are
derived from (5.81), (5.82). There is no restriction on `M`.

Proof: the mean value step `abs_pFree_sub_interpPressure_zero_add_le_of_abs_le` with the bound
`K/(N+1)` of (5.105) from `exists_abs_integral_interp_overlap_mul_pairProduct_sub_le`,
`p_{N,M,0}` from `interpPressure_zero`, and (5.91) at rate `K/N`,
`exists_abs_pStar_sub_Wfun_le_mul`, to replace `p*_{N,M}` by `W(α, q)`. -/
theorem exists_abs_pFree_sub_rs_le_mul :
    ∃ c₀ : ℝ, 4 ≤ c₀ ∧ ∀ {u w w₁ w₂ w₁₁ w₁₂ w₂₂ : ℝ → ℝ → ℝ} {D : ℝ},
      PairPotentialTwo u w w₁ w₂ w₁₁ w₁₂ w₂₂ D → (∀ x y, u x y = u y x) → 1 ≤ D →
      ∃ Kc : ℝ, 0 ≤ Kc ∧ ∀ {N M : ℕ} {α q r : ℝ}, α = M / ((N : ℝ) + 1) →
      c₀ * (α * D) ≤ 1 → ∀ {fp : ℝ → ℝ}, Measurable fp →
      (∀ y, fp y = tiltedFieldOperator (gaussianReal 0 1) (gaussianReal 0 1)
        (fun p : ℝ × ℝ => √q * p.1 + √(1 - q) * p.2) α u fp y) →
      r = α * rStar[q, fp] → q = (∫ z, Real.tanh (z * √r) ^ 2 ∂gaussianReal 0 1) →
      |pFree[N, M, u] - (Wfun[u, α, q] - r / 2 * (1 - q) +
        ∫ z : ℝ, Real.log (Real.cosh (z * √r)) ∂gaussianReal 0 1 + Real.log 2)| ≤
        Kc / ((N : ℝ) + 1) := by
  obtain ⟨c₅, hc₅, H5⟩ := exists_abs_integral_interp_overlap_mul_pairProduct_sub_le
  obtain ⟨c₉, -, H1⟩ := exists_abs_pStar_sub_Wfun_le_mul
  refine ⟨max c₉ c₅, hc₅.trans (le_max_right _ _), ?_⟩
  intro u w w₁ w₂ w₁₁ w₁₂ w₂₂ D hu hsymm hD1
  obtain ⟨K5, hK5, H5'⟩ := H5 hu hsymm
  have hP := hu.toPairPotential
  have hD : 0 ≤ D := hP.D_nonneg
  obtain ⟨K1, hK1, H1'⟩ := H1 hP.measurable_uncurry hP.abs_le hP.continuous_snd hsymm hD1
  refine ⟨K1 + K5 / 2, by positivity, ?_⟩
  intro N M α q r hα hc fp hγm hγ hr hq
  have hα0 : 0 ≤ α := by rw [hα]; positivity
  have hαD0 : 0 ≤ α * D := mul_nonneg hα0 hD
  have hr0 : 0 ≤ r := by rw [hr]; exact mul_nonneg hα0 (rStar_nonneg q fp)
  have hq01 : q ∈ Icc (0 : ℝ) 1 := by rw [hq]; exact integral_tanh_sq_sqrt_mem_Icc r
  have hc9 : c₉ * (α * D) ≤ 1 :=
    (mul_le_mul_of_nonneg_right (le_max_left _ _) hαD0).trans hc
  have hc5 : c₅ * (α * D) ≤ 1 :=
    (mul_le_mul_of_nonneg_right (le_max_right _ _) hαD0).trans hc
  have h91 := H1' (N := N) (M := M) (by rw [← hα]; exact hc9) q
  rw [← hα] at h91
  have hV := hP.toField (M := M) (1 / ((N : ℝ) + 1))
  have hmain := abs_pFree_sub_interpPressure_zero_add_le_of_abs_le hu hsymm N M hq01 hr0
    (B := K5 / ((N : ℝ) + 1)) fun s hs => H5' hα hc5 hD1 hγm hγ hr hq ⟨hs.1.le, hs.2.le⟩
  rw [interpPressure_zero hV.measurable hV.abs_le q r] at hmain
  have e : pFree[N, M, u] - (Wfun[u, α, q] - r / 2 * (1 - q) +
      ∫ z : ℝ, Real.log (Real.cosh (z * √r)) ∂gaussianReal 0 1 + Real.log 2) =
      (pFree[N, M, u] - (Real.log 2 + (∫ z, Real.log (Real.cosh (z * √r)) ∂gaussianReal 0 1) +
        pStar[N, M, u, q]) + r / 2 * (1 - q)) + (pStar[N, M, u, q] - Wfun[u, α, q]) := by ring
  rw [e]
  refine (abs_add_le _ _).trans ((add_le_add hmain h91).trans_eq ?_)
  ring

end SpinGlasses
