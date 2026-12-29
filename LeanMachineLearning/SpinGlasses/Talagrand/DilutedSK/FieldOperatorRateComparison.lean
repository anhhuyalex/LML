/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Algebra.BigOperators.PiProdMarginal
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.WeightedSumExpRatioTilt
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.PoissonExtraClausesWeight
public import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.FunctionalOrderParameter
import LeanMachineLearning.ForMathlib.Algebra.BigOperators.HypercubeProduct
import LeanMachineLearning.ForMathlib.Algebra.BigOperators.HypercubeAverage
import LeanMachineLearning.ForMathlib.Data.Int.Order.Units
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.TransportCostContraction

/-!
# Comparing the operators `T_γ` and `T_{γ'}`: Talagrand's Exercise 6.3.6

Lemma 6.3.4 bounds the transport cost between the fixed points `μ_γ, μ_{γ'}` of the operators
`T_γ, T_{γ'}` of (6.51) by `4 |γ - γ'|`, using the crude bound `2` for the difference of two fields
in `[-1, 1]` on the event `r'' ≠ 0` of (6.61). Exercise 6.3.6 asks for the sharper bound
`4 |γ - γ'| E S exp 2 S`. Adding a clause multiplies `⟨Av ε ℰ⟩_X` and `⟨Av ℰ⟩_X` by `exp θ_j`,
which by Exercise 6.3.5 moves the ratio by at most `2 S_j exp 2 S_j`
(`abs_dilutedCavityField_succ_sub_le`); adding `r''` clauses one at a time moves it by at most
`∑_{k < r''} 2 S_{r + k} exp 2 S_{r + k}` (`abs_dilutedCavityField_add_sub_le`), which has
expectation `δ ∫ 2 S exp 2 S` for `r'' ~ Po(δ)` independent of the parameters (Wald,
`lintegral_sum_range_poissonClauses`).

## Main declarations

* `SpinGlasses.transportCost_dilutedFieldOperator_add_le_mul`: `T_γ` and `T_{γ + δ}` are at
  transport cost at most `δ ∫ 2 S exp 2 S`.
* `SpinGlasses.transportCost_fixedPoints_le_mul`,
  `SpinGlasses.transportCost_fixedPoints_le_abs_mul`: the exercise,
  `d(μ_γ, μ_{γ'}) ≤ 4 |γ - γ'| E S exp 2 S`.

## References

* [M. Talagrand, *Mean Field Models for Spin Glasses*, Vol. I, 2011], Exercises 6.3.5 and 6.3.6.
-/

@[expose] public section

open TauCeti

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

namespace SpinGlasses

variable {T : Type*} {q : ℕ}

/-- **One more clause moves the field little (Exercise 6.3.5 for (6.51)).** Adding the clause `r`
multiplies both `⟨Av ε ℰ_r⟩_X` and `⟨Av ℰ_r⟩_X` by `exp θ_r`, and `|θ_r| ≤ S_r`, so the ratio
`dilutedCavityField` moves by at most `2 S_r e^{2 S_r}`; the means `X` are the same. The sums over
`Fin (r + 1) × Fin q` are marginalized onto `Fin r × Fin q` for the first `r` clauses. -/
theorem abs_dilutedCavityField_succ_sub_le {θ : T → (Fin (q + 1) → ℤˣ) → ℝ} {Sθ : T → ℝ}
    (hθ : ∀ t x, |θ t x| ≤ Sθ t) (r : ℕ) (t : ℕ → T) {X : ℕ × ℕ → ℝ} (hX : ∀ i, |X i| ≤ 1) :
    |dilutedCavityField θ (r + 1) t X - dilutedCavityField θ r t X| ≤
      2 * Sθ (t r) * Real.exp (2 * Sθ (t r)) := by
  set x : Fin (r + 1) × Fin q → ℝ := fun i => X (i.1, i.2) with hx
  set e : Fin r × Fin q → Fin (r + 1) × Fin q := fun i => (i.1.castSucc, i.2) with he
  have hinj : Function.Injective e := fun i j h => by
    simp only [he, Prod.mk.injEq] at h
    exact Prod.ext (Fin.castSucc_injective _ h.1) h.2
  set P : (Fin (r + 1) × Fin q → ℤˣ) → ℝ := fun σ => ∏ i, (1 + x i * ((σ i : ℤ) : ℝ)) / 2
    with hP
  set E : (Fin r × Fin q → ℤˣ) → ℤˣ → ℝ := fun σ ε =>
    ∑ j : Fin r, θ (t j) (Fin.snoc (fun k => σ (j, k)) ε) with hE
  have hsum : ∀ i : Fin (r + 1) × Fin q, ∑ c : ℤˣ, (1 + x i * ((c : ℤ) : ℝ)) / 2 = 1 := by
    intro i
    rw [sum_units_int]
    push_cast
    ring
  have hmarg : ∀ F : (Fin r × Fin q → ℤˣ) → ℝ,
      ∑ σ : Fin (r + 1) × Fin q → ℤˣ, P σ * F (σ ∘ e) =
        ∑ σ : Fin r × Fin q → ℤˣ, (∏ i, (1 + X (i.1, i.2) * ((σ i : ℤ) : ℝ)) / 2) * F σ := by
    intro F
    rw [hP]
    exact Fintype.sum_pi_prod_mul_comp_injective (C := ℤˣ)
      (fun i (c : ℤˣ) => (1 + x i * ((c : ℤ) : ℝ)) / 2) hsum hinj F
  have hP0 : ∀ σ, 0 ≤ P σ := fun σ => prod_one_add_mul_div_two_nonneg (fun i => hX _) σ
  have hP1 : ∑ σ, P σ = 1 := sum_prod_one_add_mul_div_two x
  set W : (Fin (r + 1) × Fin q → ℤˣ) → ℤˣ → ℝ := fun σ ε =>
    θ (t r) (Fin.snoc (fun k => σ (Fin.last r, k)) ε) with hW
  have hEr : ∀ (σ : Fin (r + 1) × Fin q → ℤˣ) ε,
      ∑ j : Fin (r + 1), θ (t j) (Fin.snoc (fun k => σ (j, k)) ε) = E (σ ∘ e) ε + W σ ε := by
    intro σ ε
    rw [Fin.sum_univ_castSucc]
    simp [hE, he, hW]
  have key := abs_div_sum_mul_sum_mul_exp_add_sub_le P hP0 (by rw [hP1]; exact one_pos)
    (w := fun ε : ℤˣ => ((ε : ℤ) : ℝ)) Int.abs_units_cast_le_one
      (fun σ ε => E (σ ∘ e) ε) W (S := Sθ (t r)) (fun σ ε => hθ _ _)
  have h1 : dilutedCavityField θ (r + 1) t X =
      (∑ a, P a * ∑ ε : ℤˣ, ((ε : ℤ) : ℝ) * Real.exp (E (a ∘ e) ε + W a ε)) /
        (∑ a, P a * ∑ ε : ℤˣ, Real.exp (E (a ∘ e) ε + W a ε)) := by
    rw [dilutedCavityField]
    simp only [hEr]
    rfl
  have h2 : dilutedCavityField θ r t X =
      (∑ a, P a * ∑ ε : ℤˣ, ((ε : ℤ) : ℝ) * Real.exp (E (a ∘ e) ε)) /
        (∑ a, P a * ∑ ε : ℤˣ, Real.exp (E (a ∘ e) ε)) := by
    rw [hmarg (fun σ => ∑ ε : ℤˣ, ((ε : ℤ) : ℝ) * Real.exp (E σ ε)),
      hmarg (fun σ => ∑ ε : ℤˣ, Real.exp (E σ ε))]
    rfl
  rw [h1, h2]
  exact key

/-- **Adding `m` clauses.** The field with `r + m` clauses differs from the field with `r` clauses
by at most the sum of `2 S_j exp 2 S_j` over the added clauses `j = r, …, r + m - 1`. -/
theorem abs_dilutedCavityField_add_sub_le {θ : T → (Fin (q + 1) → ℤˣ) → ℝ} {Sθ : T → ℝ}
    (hθ : ∀ t x, |θ t x| ≤ Sθ t) (r m : ℕ) (t : ℕ → T) {X : ℕ × ℕ → ℝ} (hX : ∀ i, |X i| ≤ 1) :
    |dilutedCavityField θ (r + m) t X - dilutedCavityField θ r t X| ≤
      ∑ k ∈ range m, 2 * Sθ (t (r + k)) * Real.exp (2 * Sθ (t (r + k))) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h1 := abs_dilutedCavityField_succ_sub_le hθ (r + m) t hX
    have h3 := abs_sub_le (dilutedCavityField θ (r + m + 1) t X)
      (dilutedCavityField θ (r + m) t X) (dilutedCavityField θ r t X)
    rw [Finset.sum_range_succ, ← add_assoc]
    linarith


variable [MeasurableSpace T]

/-- **(6.61), sharpened by Exercise 6.3.5.** The operators `T_γ` and `T_{γ + δ}` are at transport
cost at most `δ ∫ 2 S e^{2S} dν` on every probability measure concentrated on `[-1, 1]`. -/
theorem transportCost_dilutedFieldOperator_add_le_mul {θ : T → (Fin (q + 1) → ℤˣ) → ℝ}
    {Sθ : T → ℝ} (hθm : Measurable (Function.uncurry θ)) (hθ : ∀ t x, |θ t x| ≤ Sθ t)
    (hSm : Measurable Sθ) (ν : Measure T) [IsProbabilityMeasure ν] (γ δ : ℝ≥0) (μ : Measure ℝ)
    [IsProbabilityMeasure μ] (hμ : μ (Set.Icc (-1 : ℝ) 1) = 1) :
    transportCost (fun z => edist z.1 z.2) (dilutedFieldOperator θ ν γ μ)
      (dilutedFieldOperator θ ν (γ + δ) μ) ≤
      δ * ∫⁻ t, ENNReal.ofReal (2 * Sθ t * Real.exp (2 * Sθ t)) ∂ν := by
  have hS0 : ∀ t, 0 ≤ Sθ t := fun t => (abs_nonneg _).trans (hθ t fun _ => 1)
  have hh : Measurable fun t => ENNReal.ofReal (2 * Sθ t * Real.exp (2 * Sθ t)) := by fun_prop
  refine (transportCost_dilutedFieldOperator_add_le_lintegral hθm ν γ δ μ hμ
    (fun ω => ∑ k ∈ range ω.1.2,
      ENNReal.ofReal (2 * Sθ (ω.2.1 (ω.1.1 + k)) * Real.exp (2 * Sθ (ω.2.1 (ω.1.1 + k)))))
    fun ω hω => ?_).trans_eq
    (lintegral_sum_range_poissonClauses hh ν (Measure.infinitePi fun _ : ℕ × ℕ => μ) γ δ)
  rw [edist_dist, Real.dist_eq, abs_sub_comm,
    ← ENNReal.ofReal_sum_of_nonneg fun k _ => by have := hS0 (ω.2.1 (ω.1.1 + k)); positivity]
  exact ENNReal.ofReal_le_ofReal
    (abs_dilutedCavityField_add_sub_le hθ ω.1.1 ω.1.2 ω.2.1 fun i => abs_le.2 (hω i))

/-- **Exercise 6.3.6, ordered form.** If `γ` satisfies (6.52), a fixed point `μ` of `T_γ` and a
fixed point `μ'` of `T_{γ + δ}` (probability measures concentrated on `[-1, 1]`) are at transport
cost at most `4 δ E S e^{2S}`. -/
theorem transportCost_fixedPoints_le_mul {θ : T → (Fin (q + 1) → ℤˣ) → ℝ} {Sθ : T → ℝ}
    (hθm : Measurable (Function.uncurry θ)) (hθ : ∀ t x, |θ t x| ≤ Sθ t) (hSm : Measurable Sθ)
    (ν : Measure T) [IsProbabilityMeasure ν] (γ δ : ℝ≥0)
    (hint : Integrable (fun t => Sθ t * Real.exp (2 * Sθ t)) ν)
    (h : 4 * γ * (q + 1) * ∫ t, Sθ t * Real.exp (2 * Sθ t) ∂ν ≤ 1)
    {μ μ' : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure μ']
    (hμ : μ (Set.Icc (-1 : ℝ) 1) = 1) (hμ' : μ' (Set.Icc (-1 : ℝ) 1) = 1)
    (hfix : dilutedFieldOperator θ ν γ μ = μ) (hfix' : dilutedFieldOperator θ ν (γ + δ) μ' = μ') :
    transportCost (fun z => edist z.1 z.2) μ μ' ≤
      4 * δ * ENNReal.ofReal (∫ t, Sθ t * Real.exp (2 * Sθ t) ∂ν) := by
  have hS0 : ∀ t, 0 ≤ Sθ t := fun t => (abs_nonneg _).trans (hθ t fun _ => 1)
  have := transportCost_fixedPoints_le_of_le hθm hθ hSm ν γ δ hint h hμ hμ' hfix hfix'
    (transportCost_dilutedFieldOperator_add_le_mul hθm hθ hSm ν γ δ μ' hμ')
  refine this.trans_eq ?_
  rw [lintegral_ofReal_two_mul_exp_eq hS0 ν hint,
    ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat]
  ring

/-- **Exercise 6.3.6.** If `γ` and `γ'` satisfy (6.52), the fixed points `μ_γ` and `μ_{γ'}` are at
transport cost at most `4 |γ - γ'| E S e^{2S}`. -/
theorem transportCost_fixedPoints_le_abs_mul {θ : T → (Fin (q + 1) → ℤˣ) → ℝ} {Sθ : T → ℝ}
    (hθm : Measurable (Function.uncurry θ)) (hθ : ∀ t x, |θ t x| ≤ Sθ t) (hSm : Measurable Sθ)
    (ν : Measure T) [IsProbabilityMeasure ν] (γ γ' : ℝ≥0)
    (hint : Integrable (fun t => Sθ t * Real.exp (2 * Sθ t)) ν)
    (h : 4 * γ * (q + 1) * ∫ t, Sθ t * Real.exp (2 * Sθ t) ∂ν ≤ 1)
    (h' : 4 * γ' * (q + 1) * ∫ t, Sθ t * Real.exp (2 * Sθ t) ∂ν ≤ 1)
    {μ μ' : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure μ']
    (hμ : μ (Set.Icc (-1 : ℝ) 1) = 1) (hμ' : μ' (Set.Icc (-1 : ℝ) 1) = 1)
    (hfix : dilutedFieldOperator θ ν γ μ = μ) (hfix' : dilutedFieldOperator θ ν γ' μ' = μ') :
    transportCost (fun z => edist z.1 z.2) μ μ' ≤
      4 * ENNReal.ofReal |(γ : ℝ) - γ'| * ENNReal.ofReal (∫ t, Sθ t * Real.exp (2 * Sθ t) ∂ν) := by
  rcases le_total γ γ' with hle | hle
  · obtain ⟨δ, rfl⟩ : ∃ δ, γ' = γ + δ := ⟨γ' - γ, (add_tsub_cancel_of_le hle).symm⟩
    have := transportCost_fixedPoints_le_mul hθm hθ hSm ν γ δ hint h hμ hμ' hfix hfix'
    rwa [show |(γ : ℝ) - ((γ + δ : ℝ≥0) : ℝ)| = δ by
      rw [NNReal.coe_add, sub_add_cancel_left, abs_neg, abs_of_nonneg (NNReal.coe_nonneg δ)],
      ENNReal.ofReal_coe_nnreal]
  · obtain ⟨δ, rfl⟩ : ∃ δ, γ = γ' + δ := ⟨γ - γ', (add_tsub_cancel_of_le hle).symm⟩
    have := transportCost_fixedPoints_le_mul hθm hθ hSm ν γ' δ hint h' hμ' hμ hfix' hfix
    rwa [transportCost_edist_comm, show |((γ' + δ : ℝ≥0) : ℝ) - γ'| = δ by
      rw [NNReal.coe_add, add_sub_cancel_left, abs_of_nonneg (NNReal.coe_nonneg δ)],
      ENNReal.ofReal_coe_nnreal]

end SpinGlasses
