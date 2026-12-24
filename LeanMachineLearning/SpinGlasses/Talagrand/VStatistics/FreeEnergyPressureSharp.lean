/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.FreeEnergyMeanField
public import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.FreeEnergyPressure
public import LeanMachineLearning.ForMathlib.Probability.Gibbs.SingleReplicaVariational

/-!
# The auxiliary pressure at rate `K/N` (Exercise 5.5.9, first half)

Talagrand, *Spin Glasses* Vol. I, Section 5.5, (5.100) and (5.91) with the rate `K/N` in place of
the printed `K/√N`. The repository's `N + 1` is the book's `N`, `c = 1 / (N + 1)` and
`α = M / (N + 1)`.

* `SpinGlasses.abs_pStar_increment_sub_Epress_le_mul`: (5.100) at rate `K/N`,
  `|(N+1)(p*_{N,M+1} - p*_{N,M}) - E log E_ξ exp γ_{α,q}(θ)| ≤ 18 e² D / (N+1)`;
* `SpinGlasses.exists_abs_pStar_sub_Wfun_le_mul`: (5.91) at rate `K/N`,
  `|p*_{N,M} - W(α, q)| ≤ K / (N+1)`.

The book bounds the interaction of the new constraint with the old system by the first absolute
moment of its distance to `γ_{α,q}`, hence by the square root of (5.98). Here it is compared
with the exact mean field `g_M` of the old system instead: the first-order term of the cavity
expansion averages out exactly, the second-order term is (5.98) itself
(`abs_integral_integral_log_integral_integral_exp_sub_le`), and `g_M` is within `14 c D` of
`γ_{α,q}` (`abs_meanField_sub_fieldFixedPoint_le`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset
open scoped SpinGlasses.FreeEnergyNotation SpinGlasses.StdGaussianNotation

namespace SpinGlasses

/-- **Talagrand (5.100) at rate `K/N`.** Adding the `(M+1)`-st constraint changes `(N+1) p*` by
`E log E_ξ exp γ_{α,q}(θ)` up to `18 e² D/(N+1)`, where `γ_{α,q}` is the selected fixed point at
density `α = M / (N+1)`, under the condition `4 e⁴ α D ≤ 1` of Lemma 5.4.2 and for every real `q`.
The book proves `K/√N`. -/
theorem abs_pStar_increment_sub_Epress_le_mul {N M : ℕ} {u : ℝ → ℝ → ℝ} {D : ℝ}
    (hum : Measurable (Function.uncurry u)) (hu : ∀ x y, |u x y| ≤ D)
    (huc : ∀ x, Continuous (u x)) (hsymm : ∀ x y, u x y = u y x) (q : ℝ)
    (hsmall : 4 * Real.exp 4 * ((M : ℝ) / ((N : ℝ) + 1)) * D ≤ 1) :
    |((N : ℝ) + 1) * (pStar[N, M + 1, u, q] - pStar[N, M, u, q]) -
      Epress[u, (M : ℝ) / ((N : ℝ) + 1), q]| ≤ 18 * Real.exp 2 * (1 / ((N : ℝ) + 1) * D) := by
  obtain ⟨c, hcN⟩ : ∃ c : ℝ, c = 1 / ((N : ℝ) + 1) := ⟨_, rfl⟩
  have hc : 0 ≤ c := by rw [hcN]; positivity
  have hcD : 0 ≤ c * D := mul_nonneg hc ((abs_nonneg _).trans (hu 0 0))
  have hmass : (M : ℝ) / ((N : ℝ) + 1) = c * M := by rw [hcN, one_div_mul_eq_div]
  rw [mul_sub_pStar_succ_eq_integral_log hu hum hsymm, hmass, ← hcN]
  rw [hmass] at hsmall
  obtain ⟨hψm, hψb, -⟩ := fieldFixedPoint_spec hu
    (fun x => hum.comp (measurable_id.prodMk measurable_const)) huc (by positivity) hsmall q
  rw [mul_assoc] at hsmall
  have hone : c * M * D ≤ 1 :=
    le_one_of_four_mul_exp_four_mul_le_one (by nlinarith [M.cast_nonneg (α := ℝ)]) hsmall
  obtain ⟨hgm, hgb⟩ := measurable_meanField_and_abs_le (m := M) hum hu hc q
  have hT : Measurable fun p : ℝ × ℝ => √q * p.1 + √(1 - q) * p.2 := by fun_prop
  -- the second-order cavity estimate against the exact mean field, the old Gibbs law as a kernel
  let κ : Kernel (Fin M → ℝ) (Fin M → ℝ) :=
    ⟨fun z => (Measure.pi fun _ : Fin M => γ).tilted fun ξ =>
      pairFieldEnergy c u fun k => √q * z k + √(1 - q) * ξ k, Measure.measurable_tilted _
        (measurable_pairFieldEnergy_mul_add_mul hum c √q √(1 - q))⟩
  have : IsMarkovKernel κ := ⟨fun z => isProbabilityMeasure_pi_tilted_pairFieldEnergy hum hu c q z⟩
  have hcav := abs_integral_integral_log_integral_integral_exp_sub_le (κ := κ)
    (P := Measure.pi fun _ : Fin M => γ) (ρ := γ) (ν := γ)
    (F := fun z a z' ξ' => c * ∑ k, u (√q * z k + √(1 - q) * a k) (√q * z' + √(1 - q) * ξ'))
    ((measurable_freshPairField hum c √q √(1 - q)).comp
      (f := fun p : (((Fin M → ℝ) × (Fin M → ℝ)) × ℝ) × ℝ =>
        ((p.1.1.1, p.1.2), (p.1.1.2, p.2))) (by fun_prop))
    (B := 1) (fun z a z' ξ' => le_trans (by
      simpa using abs_mul_sum_le_mul_card_mul_of_abs_le hc univ _ fun k _ =>
        hu (√q * z k + √(1 - q) * a k) (√q * z' + √(1 - q) * ξ')) hone)
    (G := fun z' ξ' => meanField[c, u, q, M] (√q * z' + √(1 - q) * ξ')) (fun _ _ => rfl)
    (S := 8 * (c * D)) fun _ _ => integral_integral_sq_sub_meanField_le hum hu huc hsymm hc q
      hsmall _
  -- the mean field against the fixed point
  have hdiff := abs_integral_log_integral_exp_sub_le (P := γ) (μ := γ)
    (E₁ := fun z' ξ' => meanField[c, u, q, M] (√q * z' + √(1 - q) * ξ'))
    (E₂ := fun z' ξ' => fieldFixedPoint u (c * M) q (√q * z' + √(1 - q) * ξ'))
    (hgm.comp hT) (hψm.comp hT) (B := 1) (fun _ _ => (hgb _).trans hone) (fun _ _ => hψb _)
    fun _ _ => abs_meanField_sub_fieldFixedPoint_le hum hu huc hsymm hc q hsmall M le_rfl _
  refine (abs_sub_le _ _ _).trans ((add_le_add hcav hdiff).trans ?_)
  have := mul_le_mul_of_nonneg_right (Real.one_le_exp (zero_le_two (α := ℝ))) hcD
  rw [mul_one]
  linarith

/-- **Talagrand (5.91) at rate `K/N` (Exercise 5.5.9).** There is a universal `c₀` such that for a
bounded symmetric measurable two-body potential `u`, continuous in its second argument, with
`D ≥ 1`, there is `Kc` with `|p*_{N,M} - W(α, q)| ≤ Kc / (N+1)` whenever `α = M/(N+1)` and
`c₀ α D ≤ 1`, for all real `q`. The increments (5.100) at rate `K/N`
(`abs_pStar_increment_sub_Epress_le_mul`) are telescoped by
`abs_pStar_sub_Wfun_le_of_increment`; there are `M ≤ 2 (N+1)` steps. -/
theorem exists_abs_pStar_sub_Wfun_le_mul :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ {u : ℝ → ℝ → ℝ} {D : ℝ}, Measurable (Function.uncurry u) →
      (∀ x y, |u x y| ≤ D) → (∀ x, Continuous (u x)) → (∀ x y, u x y = u y x) → 1 ≤ D →
      ∃ Kc : ℝ, 0 ≤ Kc ∧ ∀ {N M : ℕ}, c₀ * ((M : ℝ) / ((N : ℝ) + 1) * D) ≤ 1 → ∀ q : ℝ,
        |pStar[N, M, u, q] - Wfun[u, (M : ℝ) / ((N : ℝ) + 1), q]| ≤ Kc / ((N : ℝ) + 1) := by
  refine ⟨4 * Real.exp 4, by positivity, fun {u D} hum hu huc hsymm hD1 => ?_⟩
  refine ⟨2 * (18 * Real.exp 2 * D + 2 * D), by positivity, fun {N M} hcM q => ?_⟩
  let c := 1 / ((N : ℝ) + 1)
  have hAD : 4 * Real.exp 4 * ((M : ℝ) / ((N : ℝ) + 1)) * D ≤ 1 := by
    rw [mul_assoc]
    exact hcM
  have hf := abs_pStar_sub_Wfun_le_of_increment hum hu huc hAD q
    (R := 18 * Real.exp 2 * (c * D)) fun m hm =>
      abs_pStar_increment_sub_Epress_le_mul (N := N) (M := m) hum hu huc hsymm q
        (le_trans (by gcongr) hAD)
  have hMc : (M : ℝ) * c ≤ 2 := by
    have : (M : ℝ) * c = (M : ℝ) / ((N : ℝ) + 1) := by simp [c, div_eq_mul_inv]
    rw [this]
    exact le_two_of_mul_mul_le_one two_le_four_mul_exp_four (by positivity) hD1 hcM
  refine hf.trans ?_
  calc _ = ((M : ℝ) * c) * ((18 * Real.exp 2 * D + 2 * D) * c) := by ring
    _ ≤ 2 * ((18 * Real.exp 2 * D + 2 * D) * c) :=
      mul_le_mul_of_nonneg_right hMc (by positivity)
    _ = _ := by simp only [c]; ring

end SpinGlasses
