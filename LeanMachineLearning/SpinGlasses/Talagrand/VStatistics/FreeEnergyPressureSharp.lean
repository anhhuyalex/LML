/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.FreeEnergyMeanField
public import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.FreeEnergyPressure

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
  let P := Measure.pi fun _ : Fin M => γ
  let c := 1 / ((N : ℝ) + 1)
  let θ (z ξ : Fin M → ℝ) (i : Fin M) := √q * z i + √(1 - q) * ξ i
  let T (z' ξ' : ℝ) := √q * z' + √(1 - q) * ξ'
  have key := mul_sub_pStar_succ_eq_integral_log (N := N) (M := M) (q := q) hu hum hsymm
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hD : 0 ≤ D := (abs_nonneg _).trans (hu 0 0)
  have hmass : (M : ℝ) / ((N : ℝ) + 1) = c * M := by simp [c, div_eq_mul_inv, mul_comm]
  have hsmall' : 4 * Real.exp 4 * (c * M * D) ≤ 1 := by
    rw [hmass] at hsmall
    exact (le_of_eq (by ring)).trans hsmall
  have h4 : (1 : ℝ) ≤ 4 * Real.exp 4 := by linarith [Real.add_one_le_exp (4 : ℝ)]
  have hαD : c * M * D ≤ 1 := (le_mul_of_one_le_left (by positivity) h4).trans hsmall'
  have hum' : ∀ x, Measurable (u · x) := fun x => hum.comp (measurable_id.prodMk measurable_const)
  obtain ⟨hψm, hψb, -⟩ := fieldFixedPoint_spec hu hum' huc (by positivity)
    (by rwa [← mul_assoc] at hsmall') q (α := c * M)
  obtain ⟨hgm, hgb⟩ := measurable_meanField_and_abs_le (m := M) hum hu hc q
  have hg1 (t : ℝ) : |meanField[c, u, q, M] t| ≤ 1 := (hgb t).trans hαD
  have hT : Measurable fun p : ℝ × ℝ => T p.1 p.2 := by fun_prop
  -- the Gibbs laws of the old system as a kernel
  have hE : Measurable fun p : (Fin M → ℝ) × (Fin M → ℝ) => pairFieldEnergy c u (θ p.1 p.2) :=
    (measurable_pairFieldSum hum c univ measurable_pi_apply).comp
      (measurable_pi_iff.mpr fun i => by dsimp [θ]; fun_prop)
  let κ : Kernel (Fin M → ℝ) (Fin M → ℝ) :=
    ⟨fun z => P.tilted fun ξ => pairFieldEnergy c u (θ z ξ), Measure.measurable_tilted _ hE⟩
  have : IsMarkovKernel κ := ⟨fun z => isProbabilityMeasure_pi_tilted_pairFieldEnergy hum hu c q z⟩
  -- the second-order cavity estimate against the exact mean field
  have hF : Measurable fun p : (((Fin M → ℝ) × (Fin M → ℝ)) × ℝ) × ℝ =>
      c * ∑ i, u (θ p.1.1.1 p.1.1.2 i) (T p.1.2 p.2) := by
    refine (Finset.measurable_sum univ fun i _ => ?_).const_mul c
    exact hum.comp (Measurable.prodMk (by fun_prop) (by fun_prop))
  have hFb (z a : Fin M → ℝ) (z' ξ' : ℝ) : |c * ∑ i, u (θ z a i) (T z' ξ')| ≤ 1 := by
    have := Finset.abs_mul_sum_le_mul_card_mul_of_abs_le hc univ _ fun i _ =>
      hu (θ z a i) (T z' ξ')
    rw [card_univ, Fintype.card_fin] at this
    exact this.trans hαD
  have hcav := abs_integral_integral_log_integral_integral_exp_sub_le (κ := κ) (P := P)
    (ρ := γ) (ν := γ) (F := fun z a z' ξ' => c * ∑ i, u (θ z a i) (T z' ξ')) hF hFb
    (G := fun z' ξ' => meanField[c, u, q, M] (T z' ξ')) (fun _ _ => rfl) (S := 8 * (c * D))
    fun z' ξ' => integral_integral_sq_sub_meanField_le hum hu huc hsymm hc q hsmall' (T z' ξ')
  -- the mean field against the fixed point
  have hmf := abs_meanField_sub_fieldFixedPoint_le hum hu huc hsymm hc q hsmall' M le_rfl
  have hL (z' : ℝ) : |Real.log (∫ ξ', Real.exp (meanField[c, u, q, M] (T z' ξ')) ∂γ) -
      Real.log (∫ ξ', Real.exp (fieldFixedPoint u (c * M) q (T z' ξ')) ∂γ)| ≤
        Real.exp 2 * (14 * (c * D)) := by
    have hs : Measurable fun ξ' => T z' ξ' := hT.comp (measurable_const.prodMk measurable_id)
    refine (abs_log_integral_exp_sub_le_exp_mul_integral_abs_sub (hgm.comp hs).aemeasurable
      (hψm.comp hs).aemeasurable (B := 1) (ae_of_all _ fun _ => hg1 _)
      (ae_of_all _ fun _ => hψb _)).trans ?_
    rw [mul_one]
    gcongr
    simpa using integral_mono_of_nonneg (μ := γ) (ae_of_all _ fun _ => abs_nonneg _)
      (integrable_const _)
      (ae_of_all _ fun ξ' => hmf (T z' ξ'))
  have hLm {f : ℝ → ℝ} (hf : Measurable f) :
      Measurable fun z' => Real.log (∫ ξ', Real.exp (f (T z' ξ')) ∂γ) :=
    ((hf.comp hT).exp.stronglyMeasurable.integral_prod_right' (ν := γ)).measurable.log
  have hLb {f : ℝ → ℝ} (hf : Measurable f) (hb : ∀ t, |f t| ≤ 1) (z' : ℝ) :
      |Real.log (∫ ξ', Real.exp (f (T z' ξ')) ∂γ)| ≤ 1 :=
    abs_log_integral_exp_le_of_ae_abs_le (hf.comp (hT.comp (measurable_const.prodMk
      measurable_id))).aemeasurable (ae_of_all _ fun _ => hb _)
  have hdiff : |(∫ z', Real.log (∫ ξ', Real.exp (meanField[c, u, q, M] (T z' ξ')) ∂γ) ∂γ) -
      Epress[u, (M : ℝ) / ((N : ℝ) + 1), q]| ≤ Real.exp 2 * (14 * (c * D)) := by
    rw [hmass, ← integral_sub (integrable_of_measurable_bound (hLm hgm) (hLb hgm hg1))
      (integrable_of_measurable_bound (hLm hψm) (hLb hψm hψb))]
    exact abs_integral_le_of_forall_abs_le _ hL
  dsimp only at key
  rw [key]
  calc _ ≤ Real.exp (2 * 1) / 2 * (8 * (c * D)) + Real.exp 2 * (14 * (c * D)) :=
        (abs_sub_le _ _ _).trans (add_le_add hcav hdiff)
    _ = 18 * Real.exp 2 * (1 / ((N : ℝ) + 1) * D) := by rw [mul_one]; ring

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
  have hD : 0 ≤ D := (abs_nonneg _).trans (hu 0 0)
  refine ⟨2 * (18 * Real.exp 2 * D + 2 * D), by positivity, fun {N M} hcM q => ?_⟩
  let c := 1 / ((N : ℝ) + 1)
  have hc0 : 0 ≤ c := by dsimp only [c]; positivity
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
