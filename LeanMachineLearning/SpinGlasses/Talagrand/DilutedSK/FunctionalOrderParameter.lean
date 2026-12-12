/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.TransportCostContraction
public import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.TransportCostPoissonClauses
public import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.HypercubeExpRatio
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Poisson.SumCountable
public import LeanMachineLearning.ForMathlib.Probability.Independence.InfinitePiProdAe
public import Mathlib.Probability.ProductMeasure

/-!
# The functional order parameter of the diluted SK model

Talagrand's Section 6.3. Spins are `±1` and a clause has `p = q + 1` spins, so `p - 1 = q` spins
of the cavity and one new spin `ε`. For a Poisson number `r` of clauses, clause parameters
`t : ℕ → T` and cavity means `X : ℕ × ℕ → ℝ` in `[-1, 1]` (the mean of the `k`-th spin of the
`j`-th clause is `X (j, k)`), the random variable of (6.51) is

`⟨Av ε ℰ_r⟩_X / ⟨Av ℰ_r⟩_X`, with `ℰ_r(σ, ε) = exp ∑_{j < r} θ (t j) (σ (j, ·), ε)`,

where `⟨·⟩_X` is the average for the product measure on `{-1, 1}^{Fin r × Fin q}` with means `X`
(`dilutedCavityField`). The operator `T` of (6.51) maps a law `μ` on `[-1, 1]` of the means `X i`
to the law of this random variable for `r ~ Po(γ)`, `t_j ~ ν` and `X_{(j, k)} ~ μ`, all
independent (`dilutedFieldOperator`). The spin `ε` is the last argument of `θ`, as in (6.49).

## Main declarations

* `SpinGlasses.dilutedCavityField`, `SpinGlasses.dilutedFieldOperator`: (6.51).
* `SpinGlasses.abs_dilutedCavityField_sub_le`: (6.57), the Lipschitz bound, from Lemma 6.3.3
  (`abs_div_sum_prod_sum_mul_exp_sub_le`) with `c_i = S_j e^{2 S_j}`.
* `SpinGlasses.transportCost_dilutedFieldOperator_le`: the contraction estimate (6.59), (6.56).
* `SpinGlasses.existsUnique_dilutedFieldOperator_fixedPoint`: Theorem 6.3.1.
* `SpinGlasses.transportCost_dilutedFieldOperator_poisson_le`: (6.61).
* `SpinGlasses.transportCost_fixedPoints_le_abs`: Lemma 6.3.4.

## References

* [M. Talagrand, *Mean Field Models for Spin Glasses*, Vol. I, 2011], Section 6.3, (6.49)-(6.61).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

namespace SpinGlasses

variable {T : Type*} [MeasurableSpace T] {q : ℕ}

/-- The random variable of (6.51): for `r` clauses with parameters `t 0, …, t (r - 1)` and
cavity means `X (j, k)`, the ratio `⟨Av ε ℰ_r⟩_X / ⟨Av ℰ_r⟩_X`, where `⟨·⟩_X` averages over spins
`σ : Fin r × Fin q → ℤˣ` with the product weights `∏ (1 + X i σ i) / 2`, `Av` is the uniform average
over `ε = ±1`, and `ℰ_r(σ, ε) = exp ∑_{j < r} θ (t j) (σ (j, 0), …, σ (j, q - 1), ε)` as in (6.49).
The sums over `σ` and `ε` are written out and `Av` cancels in the ratio. -/
noncomputable def dilutedCavityField (θ : T → (Fin (q + 1) → ℤˣ) → ℝ) (r : ℕ) (t : ℕ → T)
    (X : ℕ × ℕ → ℝ) : ℝ :=
  (∑ σ : Fin r × Fin q → ℤˣ, (∏ i, (1 + X (i.1, i.2) * ((σ i : ℤ) : ℝ)) / 2) *
      ∑ ε : ℤˣ, ((ε : ℤ) : ℝ) *
        Real.exp (∑ j : Fin r, θ (t j) (Fin.snoc (fun k => σ (j, k)) ε))) /
    ∑ σ : Fin r × Fin q → ℤˣ, (∏ i, (1 + X (i.1, i.2) * ((σ i : ℤ) : ℝ)) / 2) *
      ∑ ε : ℤˣ, Real.exp (∑ j : Fin r, θ (t j) (Fin.snoc (fun k => σ (j, k)) ε))

/-- The operator `T = T_γ` of (6.51) on measures on `ℝ` (laws of means in `[-1, 1]`): the law of
`dilutedCavityField θ r t X` for `r ~ Po(γ)`, clause parameters `t j ~ ν` and cavity means
`X (j, k) ~ μ`, all independent. For a measure `μ` that is not a probability measure the infinite
product is the zero measure; the statements below assume `IsProbabilityMeasure μ`. -/
noncomputable def dilutedFieldOperator (θ : T → (Fin (q + 1) → ℤˣ) → ℝ) (ν : Measure T)
    (γ : ℝ≥0) (μ : Measure ℝ) : Measure ℝ :=
  ((poissonMeasure γ).prod ((Measure.infinitePi fun _ : ℕ => ν).prod
    (Measure.infinitePi fun _ : ℕ × ℕ => μ))).map
      fun p => dilutedCavityField θ p.1 p.2.1 p.2.2

/-- The field is measurable in the clause parameters and cavity means for a fixed number `r` of
clauses, when these are measurable functions of a disorder `ω`. -/
theorem measurable_dilutedCavityField_of_fixed {θ : T → (Fin (q + 1) → ℤˣ) → ℝ}
    (hθ' : ∀ x, Measurable fun t => θ t x) {Ω : Type*} [MeasurableSpace Ω] {t : Ω → ℕ → T}
    {X : Ω → ℕ × ℕ → ℝ} (ht : ∀ j, Measurable fun ω => t ω j)
    (hX : ∀ i, Measurable fun ω => X ω i) (r : ℕ) :
    Measurable fun ω => dilutedCavityField θ r (t ω) (X ω) := by
  have hE : ∀ (σ : Fin r × Fin q → ℤˣ) (ε : ℤˣ), Measurable fun ω =>
      Real.exp (∑ j : Fin r, θ (t ω j) (Fin.snoc (fun k => σ (j, k)) ε)) := fun σ ε => by
    refine Real.measurable_exp.comp (Finset.measurable_sum _ fun j _ => ?_)
    exact (hθ' _).comp (ht j)
  have hW : ∀ (σ : Fin r × Fin q → ℤˣ), Measurable fun ω =>
      ∏ i : Fin r × Fin q, (1 + X ω (i.1, i.2) * ((σ i : ℤ) : ℝ)) / 2 := fun σ =>
    Finset.measurable_prod _ fun i _ =>
      (measurable_const.add ((hX _).mul measurable_const)).div_const _
  simp only [dilutedCavityField]
  refine Measurable.div (Finset.measurable_sum _ fun σ _ => ?_)
    (Finset.measurable_sum _ fun σ _ => ?_)
  · exact (hW σ).mul (Finset.measurable_sum _ fun ε _ => measurable_const.mul (hE σ ε))
  · exact (hW σ).mul (Finset.measurable_sum _ fun ε _ => hE σ ε)

/-- The field is measurable in the number of terms, the clause parameters and the cavity means,
when these are measurable functions of a disorder `ω`. -/
theorem measurable_dilutedCavityField {θ : T → (Fin (q + 1) → ℤˣ) → ℝ}
    (hθ : Measurable (Function.uncurry θ)) {Ω : Type*} [MeasurableSpace Ω] {r : Ω → ℕ}
    {t : Ω → ℕ → T} {X : Ω → ℕ × ℕ → ℝ} (hr : Measurable r)
    (ht : ∀ j, Measurable fun ω => t ω j) (hX : ∀ i, Measurable fun ω => X ω i) :
    Measurable fun ω => dilutedCavityField θ (r ω) (t ω) (X ω) := by
  have hθ' : ∀ x, Measurable fun t => θ t x := fun x => hθ.comp measurable_prodMk_right
  have h : Measurable fun p : ℕ × Ω => dilutedCavityField θ p.1 (t p.2) (X p.2) := by
    refine measurable_from_prod_countable_right (f := fun p : ℕ × Ω =>
      dilutedCavityField θ p.1 (t p.2) (X p.2)) fun r => ?_
    exact measurable_dilutedCavityField_of_fixed hθ' ht hX r
  exact Measurable.comp (g := fun p : ℕ × Ω => dilutedCavityField θ p.1 (t p.2) (X p.2))
    (f := fun ω => (r ω, ω)) h (hr.prodMk measurable_id)

/-- The field is measurable in the disorder `(r, t, z)` and in a measurable transformation `g` of
the cavity coordinates `z`. -/
theorem measurable_dilutedCavityField_comp {θ : T → (Fin (q + 1) → ℤˣ) → ℝ}
    (hθ : Measurable (Function.uncurry θ)) {W : Type*} [MeasurableSpace W] {g : W → ℝ}
    (hg : Measurable g) :
    Measurable fun p : ℕ × ((ℕ → T) × (ℕ × ℕ → W)) =>
      dilutedCavityField θ p.1 p.2.1 fun i => g (p.2.2 i) :=
  measurable_dilutedCavityField hθ measurable_fst
    (fun j => (measurable_pi_apply j).comp (measurable_fst.comp measurable_snd))
    (fun i => hg.comp ((measurable_pi_apply i).comp (measurable_snd.comp measurable_snd)))

omit [MeasurableSpace T] in
/-- Changing one spin `η (i.1, i.2)` of the clause `i.1` changes the exponent of `ℰ_r` by at most
`2 S_{i.1}`: only the term `θ_{i.1}` of the exponent reads that spin. -/
theorem abs_sum_theta_update_sub_le {α : Type*} {θ : T → (Fin (q + 1) → α) → ℝ} {Sθ : T → ℝ}
    (hθ : ∀ t x, |θ t x| ≤ Sθ t) {r : ℕ} (t : ℕ → T) (i : Fin r × Fin q)
    (η : Fin r × Fin q → α) (a b ε : α) :
    |∑ j : Fin r, θ (t j) (Fin.snoc (fun k => Function.update η i a (j, k)) ε) -
      ∑ j : Fin r, θ (t j) (Fin.snoc (fun k => Function.update η i b (j, k)) ε)| ≤
      2 * Sθ (t i.1) := by
  rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i.1]
  · refine (abs_sub _ _).trans ?_
    linarith [hθ (t i.1) (Fin.snoc (fun k => Function.update η i a (i.1, k)) ε),
      hθ (t i.1) (Fin.snoc (fun k => Function.update η i b (i.1, k)) ε),
      abs_nonneg (θ (t i.1) (Fin.snoc (fun k => Function.update η i a (i.1, k)) ε))]
  · intro j _ hj
    have : ∀ c : α, (fun k => Function.update η i c (j, k)) = fun k => η (j, k) := fun c => by
      funext k
      exact Function.update_of_ne (fun h => hj (by rw [← h])) _ _
    rw [this a, this b, sub_self]
  · simp

omit [MeasurableSpace T] in
/-- **(6.57).** The field `dilutedCavityField` is Lipschitz in the cavity means, term by term. -/
theorem abs_dilutedCavityField_sub_le {θ : T → (Fin (q + 1) → ℤˣ) → ℝ} {Sθ : T → ℝ}
    (hθ : ∀ t x, |θ t x| ≤ Sθ t) (r : ℕ) (t : ℕ → T) {X Y : ℕ × ℕ → ℝ}
    (hX : ∀ i, |X i| ≤ 1) (hY : ∀ i, |Y i| ≤ 1) :
    |dilutedCavityField θ r t X - dilutedCavityField θ r t Y| ≤
      ∑ i : Fin r × Fin q, 2 * Sθ (t i.1) * Real.exp (2 * Sθ (t i.1)) *
        |X (i.1, i.2) - Y (i.1, i.2)| :=
  abs_div_sum_prod_sum_mul_exp_sub_le (κ := ℤˣ) (w := fun ε => ((ε : ℤ) : ℝ))
    (fun ε => by rcases Int.units_eq_one_or ε with h | h <;> simp [h])
    (E := fun σ ε => ∑ j : Fin r, θ (t j) (Fin.snoc (fun k => σ (j, k)) ε))
    (o := fun i : Fin r × Fin q => 2 * Sθ (t i.1))
    (fun i η a b ε => abs_sum_theta_update_sub_le hθ t i η a b ε)
    (x := fun i : Fin r × Fin q => X (i.1, i.2)) (y := fun i : Fin r × Fin q => Y (i.1, i.2))
    (fun i => hX _) (fun i => hY _)

/-- The operator `T` applied to the image of `π` under a measurable `g` is the image of the
field under `Po(γ) ⊗ ν^ℕ ⊗ π^{ℕ×ℕ}`, in which the cavity means are `g` of the `π`-coordinates. -/
theorem map_prod_infinitePi_dilutedCavityField {θ : T → (Fin (q + 1) → ℤˣ) → ℝ}
    (hθ : Measurable (Function.uncurry θ)) (ν : Measure T) [IsProbabilityMeasure ν] (γ : ℝ≥0)
    {W : Type*} [MeasurableSpace W] (π : Measure W) [IsProbabilityMeasure π] {g : W → ℝ}
    (hg : Measurable g) :
    ((poissonMeasure γ).prod ((Measure.infinitePi fun _ : ℕ => ν).prod
      (Measure.infinitePi fun _ : ℕ × ℕ => π))).map
        (fun p => dilutedCavityField θ p.1 p.2.1 fun i => g (p.2.2 i)) =
      dilutedFieldOperator θ ν γ (π.map g) :=
  map_poissonClauses_map_coords ν γ π hg
    (measurable_dilutedCavityField_comp hθ (g := id) measurable_id).aemeasurable

omit [MeasurableSpace T] in
/-- The field is `S e^{2S}`-Lipschitz in each cavity mean of its clause, for the extended
distance: the form (6.58) of (6.57) used in the contraction estimate. -/
theorem edist_dilutedCavityField_le {θ : T → (Fin (q + 1) → ℤˣ) → ℝ} {Sθ : T → ℝ}
    (hθ : ∀ t x, |θ t x| ≤ Sθ t) (r : ℕ) (t : ℕ → T) {X Y : ℕ × ℕ → ℝ}
    (hX : ∀ i, X i ∈ Set.Icc (-1 : ℝ) 1) (hY : ∀ i, Y i ∈ Set.Icc (-1 : ℝ) 1) :
    edist (dilutedCavityField θ r t X) (dilutedCavityField θ r t Y) ≤
      ∑ i : Fin r × Fin q, ENNReal.ofReal (2 * Sθ (t i.1) * Real.exp (2 * Sθ (t i.1))) *
        edist (X (i.1, i.2)) (Y (i.1, i.2)) := by
  have hS0 : ∀ t, 0 ≤ Sθ t := fun t => (abs_nonneg _).trans (hθ t fun _ => 1)
  have h := abs_dilutedCavityField_sub_le hθ r t (fun i => abs_le.2 (hX i))
    (fun i => abs_le.2 (hY i))
  rw [edist_dist, Real.dist_eq]
  refine (ENNReal.ofReal_le_ofReal h).trans ?_
  rw [ENNReal.ofReal_sum_of_nonneg fun i _ => by have := hS0 (t i.1); positivity]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [ENNReal.ofReal_mul (by have := hS0 (t i.1); positivity)]
  simp only [edist_dist, Real.dist_eq]
  exact le_rfl

/-- **The expected cost of the coupling, (6.59).** -/
theorem lintegral_dilutedCavityField_edist_le {θ : T → (Fin (q + 1) → ℤˣ) → ℝ} {Sθ : T → ℝ}
    (hθ : ∀ t x, |θ t x| ≤ Sθ t)
    (hSm : Measurable Sθ) (ν : Measure T) [IsProbabilityMeasure ν] (γ : ℝ≥0)
    (π : Measure (ℝ × ℝ)) [IsProbabilityMeasure π]
    (hπ : π (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1) 1) = 1) :
    ∫⁻ p, edist (dilutedCavityField θ p.1 p.2.1 fun i => (p.2.2 i).1)
        (dilutedCavityField θ p.1 p.2.1 fun i => (p.2.2 i).2)
      ∂((poissonMeasure γ).prod ((Measure.infinitePi fun _ : ℕ => ν).prod
        (Measure.infinitePi fun _ : ℕ × ℕ => π))) ≤
      γ * q * (∫⁻ t, ENNReal.ofReal (2 * Sθ t * Real.exp (2 * Sθ t)) ∂ν) *
        ∫⁻ w, edist w.1 w.2 ∂π :=
  lintegral_poissonClauses_edist_le (F := fun r t X => dilutedCavityField θ r t X)
    (by fun_prop) ν γ measurableSet_Icc (fun r t X X' hX hX' =>
      edist_dilutedCavityField_le hθ r t hX hX') π hπ

omit [MeasurableSpace T] in
/-- The field takes values in `[-1, 1]` when the cavity means do. -/
theorem abs_dilutedCavityField_le_one {θ : T → (Fin (q + 1) → ℤˣ) → ℝ} (r : ℕ) (t : ℕ → T)
    {X : ℕ × ℕ → ℝ} (hX : ∀ i, |X i| ≤ 1) : |dilutedCavityField θ r t X| ≤ 1 :=
  abs_div_sum_prod_sum_mul_exp_le_one (κ := ℤˣ) (w := fun ε => ((ε : ℤ) : ℝ))
    (fun ε => by rcases Int.units_eq_one_or ε with h | h <;> simp [h])
    (fun σ ε => ∑ j : Fin r, θ (t j) (Fin.snoc (fun k => σ (j, k)) ε))
    (x := fun i : Fin r × Fin q => X (i.1, i.2)) fun i => hX _

section Operator

variable {θ : T → (Fin (q + 1) → ℤˣ) → ℝ} (hθ : Measurable (Function.uncurry θ))
  (ν : Measure T) [IsProbabilityMeasure ν] (γ : ℝ≥0) (μ : Measure ℝ) [IsProbabilityMeasure μ]

/-- The operator `T` maps probability measures to probability measures. -/
instance isProbabilityMeasure_dilutedFieldOperator :
    IsProbabilityMeasure (dilutedFieldOperator θ ν γ μ) :=
  inferInstanceAs (IsProbabilityMeasure (Measure.map _ _))

include hθ in
/-- The operator `T` maps measures concentrated on `[-1, 1]` to measures concentrated on
`[-1, 1]`: the field (6.51) is a ratio of averages of bounded signs. -/
theorem dilutedFieldOperator_Icc (hμ : μ (Set.Icc (-1 : ℝ) 1) = 1) :
    dilutedFieldOperator θ ν γ μ (Set.Icc (-1 : ℝ) 1) = 1 := by
  have hae := Measure.ae_forall_mem_prod_prod_infinitePi (ι := ℕ × ℕ) (poissonMeasure γ)
    (Measure.infinitePi fun _ : ℕ => ν) μ measurableSet_Icc hμ
  refine (prob_compl_eq_zero_iff measurableSet_Icc).1 ?_
  have hmeas : Measurable fun p : ℕ × ((ℕ → T) × (ℕ × ℕ → ℝ)) =>
      dilutedCavityField θ p.1 p.2.1 p.2.2 :=
    measurable_dilutedCavityField_comp hθ (g := id) measurable_id
  rw [dilutedFieldOperator, Measure.map_apply hmeas
    measurableSet_Icc.compl]
  refine measure_mono_null (fun p hp => ?_) (ae_iff.1 hae)
  simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_Icc, not_and_or, not_le] at hp
  intro hall
  have := abs_dilutedCavityField_le_one (θ := θ) p.1 p.2.1 (X := p.2.2)
    fun i => abs_le.2 (hall i)
  rcases hp with h | h <;> linarith [(abs_le.1 this).1, (abs_le.1 this).2]

end Operator

/-- **The contraction estimate (6.56).** For probability measures `μ₁, μ₂` on `[-1, 1]`, the
transport cost between `T μ₁` and `T μ₂` is at most `γ (p - 1) ∫ 2 S e^{2S} dν` times the
transport cost between `μ₁` and `μ₂`, where `p = q + 1`. -/
theorem transportCost_dilutedFieldOperator_le {θ : T → (Fin (q + 1) → ℤˣ) → ℝ} {Sθ : T → ℝ}
    (hθm : Measurable (Function.uncurry θ)) (hθ : ∀ t x, |θ t x| ≤ Sθ t) (hSm : Measurable Sθ)
    (ν : Measure T) [IsProbabilityMeasure ν] (γ : ℝ≥0)
    (hA : ∫⁻ t, ENNReal.ofReal (2 * Sθ t * Real.exp (2 * Sθ t)) ∂ν ≠ ∞)
    (μ₁ μ₂ : Measure ℝ) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (h₁ : μ₁ (Set.Icc (-1 : ℝ) 1) = 1) (h₂ : μ₂ (Set.Icc (-1 : ℝ) 1) = 1) :
    transportCost (fun x y => edist x y) (dilutedFieldOperator θ ν γ μ₁)
        (dilutedFieldOperator θ ν γ μ₂) ≤
      γ * q * (∫⁻ t, ENNReal.ofReal (2 * Sθ t * Real.exp (2 * Sθ t)) ∂ν) *
        transportCost (fun x y => edist x y) μ₁ μ₂ := by
  refine transportCost_map_poissonClauses_le (F := fun r t X => dilutedCavityField θ r t X)
    (by fun_prop) ν γ measurableSet_Icc
    (fun _ _ _ => (measurable_dilutedCavityField_comp hθm (g := id) measurable_id).aemeasurable)
    (fun r t X X' hX hX' => edist_dilutedCavityField_le hθ r t hX hX') hA μ₁ μ₂ h₁ h₂

/-- Under (6.52), the contraction constant `2 γ (p - 1) E(S e^{2S})` of (6.56) is at most `1 / 2`
(here `p - 1 = q`, and `E(S e^{2S})` is written `E`). -/
theorem two_mul_mul_integral_le_half {γ E : ℝ} (q : ℕ) (hγ : 0 ≤ γ) (hE : 0 ≤ E)
    (h : 4 * γ * (q + 1) * E ≤ 1) : 2 * γ * q * E ≤ 1 / 2 := by
  nlinarith [mul_nonneg hγ hE, mul_nonneg (mul_nonneg hγ hE) (Nat.cast_nonneg (α := ℝ) q)]

/-- For a weight `Sθ ≥ 0` with `S e^{2S}` integrable, `∫ 2 S e^{2S} dν = 2 ∫ S e^{2S} dν` as an
integral of extended nonnegative reals. -/
theorem lintegral_ofReal_two_mul_exp_eq {Sθ : T → ℝ} (hS0 : ∀ t, 0 ≤ Sθ t) (ν : Measure T)
    (hint : Integrable (fun t => Sθ t * Real.exp (2 * Sθ t)) ν) :
    ∫⁻ t, ENNReal.ofReal (2 * Sθ t * Real.exp (2 * Sθ t)) ∂ν =
      ENNReal.ofReal (2 * ∫ t, Sθ t * Real.exp (2 * Sθ t) ∂ν) := by
  rw [← integral_const_mul, ofReal_integral_eq_lintegral_ofReal (hint.const_mul 2)
    (Filter.Eventually.of_forall fun t => by have := hS0 t; positivity)]
  simp only [mul_assoc]

/-- The contraction constant of (6.56) as an extended nonnegative real: for a weight `Sθ` with
`S e^{2S}` integrable, `γ q ∫ 2 S e^{2S} dν = 2 γ q ∫ S e^{2S} dν`. -/
theorem mul_natCast_mul_lintegral_ofReal_eq {Sθ : T → ℝ} (hS0 : ∀ t, 0 ≤ Sθ t) (ν : Measure T)
    (γ : ℝ≥0) (hint : Integrable (fun t => Sθ t * Real.exp (2 * Sθ t)) ν) :
    (γ : ℝ≥0∞) * q * ∫⁻ t, ENNReal.ofReal (2 * Sθ t * Real.exp (2 * Sθ t)) ∂ν =
      ENNReal.ofReal (2 * γ * q * ∫ t, Sθ t * Real.exp (2 * Sθ t) ∂ν) := by
  have hE0 : 0 ≤ ∫ t, Sθ t * Real.exp (2 * Sθ t) ∂ν :=
    integral_nonneg fun t => mul_nonneg (hS0 t) (Real.exp_pos _).le
  rw [lintegral_ofReal_two_mul_exp_eq hS0 ν hint, ← ENNReal.ofReal_coe_nnreal,
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ γ),
    ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ γ * q)]
  congr 1
  ring

/-- **Theorem 6.3.1.** Under (6.52), `4 γ p E(S e^{2S}) ≤ 1` with `p = q + 1`, the operator `T`
has a unique fixed point among the probability measures concentrated on `[-1, 1]`. -/
theorem existsUnique_dilutedFieldOperator_fixedPoint {θ : T → (Fin (q + 1) → ℤˣ) → ℝ}
    {Sθ : T → ℝ} (hθm : Measurable (Function.uncurry θ)) (hθ : ∀ t x, |θ t x| ≤ Sθ t)
    (hSm : Measurable Sθ) (ν : Measure T) [IsProbabilityMeasure ν] (γ : ℝ≥0)
    (hint : Integrable (fun t => Sθ t * Real.exp (2 * Sθ t)) ν)
    (h : 4 * γ * (q + 1) * ∫ t, Sθ t * Real.exp (2 * Sθ t) ∂ν ≤ 1) :
    ∃! μ : Measure ℝ, (IsProbabilityMeasure μ ∧ μ (Set.Icc (-1 : ℝ) 1) = 1) ∧
      dilutedFieldOperator θ ν γ μ = μ := by
  have hS0 : ∀ t, 0 ≤ Sθ t := fun t => (abs_nonneg _).trans (hθ t fun _ => 1)
  have hE0 : 0 ≤ ∫ t, Sθ t * Real.exp (2 * Sθ t) ∂ν :=
    integral_nonneg fun t => mul_nonneg (hS0 t) (Real.exp_pos _).le
  have hc := mul_natCast_mul_lintegral_ofReal_eq (q := q) hS0 ν γ hint
  have hq : (2 * γ * q * ∫ t, Sθ t * Real.exp (2 * Sθ t) ∂ν).toNNReal < 1 := by
    have := two_mul_mul_integral_le_half q γ.2 hE0 h
    simpa using (Real.toNNReal_lt_toNNReal_iff zero_lt_one).2
      (lt_of_le_of_lt this (by norm_num))
  refine existsUnique_isFixedPt_of_transportCost_contraction (K := Set.Icc (-1 : ℝ) 1)
    isCompact_Icc ⟨0, by simp⟩ hq ?_ ?_
  · intro μ hμ hK
    exact ⟨inferInstance, dilutedFieldOperator_Icc hθm ν γ μ hK⟩
  · intro μ₁ μ₂ _ _ h₁ h₂
    have hA : ∫⁻ t, ENNReal.ofReal (2 * Sθ t * Real.exp (2 * Sθ t)) ∂ν ≠ ∞ := by
      rw [lintegral_ofReal_two_mul_exp_eq hS0 ν hint]; exact ENNReal.ofReal_ne_top
    refine (transportCost_dilutedFieldOperator_le hθm hθ hSm ν γ hA μ₁ μ₂ h₁ h₂).trans_eq ?_
    rw [hc]
    rfl

/-- **Coupling the Poisson numbers of clauses, general form.** Couple `r ~ Po(γ)` with `r + r''`,
`r'' ~ Po(δ)` independent, on the same clause parameters and cavity means in `[-1, 1]`: if the
two fields differ by at most `b ω` on the cube, the operators `T_γ` and `T_{γ + δ}` are at transport
cost at most `∫ b` on every probability measure concentrated on `[-1, 1]`. -/
theorem transportCost_dilutedFieldOperator_add_le_lintegral {θ : T → (Fin (q + 1) → ℤˣ) → ℝ}
    (hθm : Measurable (Function.uncurry θ)) (ν : Measure T) [IsProbabilityMeasure ν]
    (γ δ : ℝ≥0) (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ (Set.Icc (-1 : ℝ) 1) = 1)
    (b : (ℕ × ℕ) × ((ℕ → T) × (ℕ × ℕ → ℝ)) → ℝ≥0∞)
    (hb : ∀ ω : (ℕ × ℕ) × ((ℕ → T) × (ℕ × ℕ → ℝ)), (∀ i, ω.2.2 i ∈ Set.Icc (-1 : ℝ) 1) →
      edist (dilutedCavityField θ ω.1.1 ω.2.1 ω.2.2)
        (dilutedCavityField θ (ω.1.1 + ω.1.2) ω.2.1 ω.2.2) ≤ b ω) :
    transportCost (fun x y => edist x y) (dilutedFieldOperator θ ν γ μ)
      (dilutedFieldOperator θ ν (γ + δ) μ) ≤
      ∫⁻ ω, b ω ∂(((poissonMeasure γ).prod (poissonMeasure δ)).prod
        ((Measure.infinitePi fun _ : ℕ => ν).prod (Measure.infinitePi fun _ : ℕ × ℕ => μ))) := by
  set R := (Measure.infinitePi fun _ : ℕ => ν).prod (Measure.infinitePi fun _ : ℕ × ℕ => μ)
    with hR
  set Q := ((poissonMeasure γ).prod (poissonMeasure δ)).prod R with hQ
  have hF : ∀ k : (ℕ × ℕ) × ((ℕ → T) × (ℕ × ℕ → ℝ)) → ℕ, Measurable k →
      Measurable fun ω : (ℕ × ℕ) × ((ℕ → T) × (ℕ × ℕ → ℝ)) =>
        dilutedCavityField θ (k ω) ω.2.1 ω.2.2 := fun k hk =>
    measurable_dilutedCavityField hθm hk
      (fun j => (measurable_pi_apply j).comp (measurable_fst.comp measurable_snd))
      (fun i => (measurable_pi_apply i).comp (measurable_snd.comp measurable_snd))
  have hF₁ := hF (fun ω => ω.1.1) (measurable_fst.comp measurable_fst)
  have hF₂ := hF (fun ω => ω.1.1 + ω.1.2)
    ((measurable_fst.comp measurable_fst).add (measurable_snd.comp measurable_fst))
  -- the two marginals
  have hmap : ∀ k : ℕ × ℕ → ℕ, Measurable k →
      Q.map (fun ω : (ℕ × ℕ) × ((ℕ → T) × (ℕ × ℕ → ℝ)) => (k ω.1, ω.2)) =
        (((poissonMeasure γ).prod (poissonMeasure δ)).map k).prod R := fun k hk => by
    have := Measure.map_prod_map ((poissonMeasure γ).prod (poissonMeasure δ)) R hk
      (measurable_id (α := (ℕ → T) × (ℕ × ℕ → ℝ)))
    rw [Measure.map_id] at this
    rw [this]
    rfl
  have hmeas : Measurable fun p : ℕ × ((ℕ → T) × (ℕ × ℕ → ℝ)) =>
      dilutedCavityField θ p.1 p.2.1 p.2.2 :=
    measurable_dilutedCavityField_comp hθm (g := id) measurable_id
  have hkm : ∀ k : ℕ × ℕ → ℕ, Measurable k → Measurable fun ω :
      (ℕ × ℕ) × ((ℕ → T) × (ℕ × ℕ → ℝ)) => (k ω.1, ω.2) := fun k hk =>
    (hk.comp measurable_fst).prodMk measurable_snd
  have e₁ : Q.map (fun ω : (ℕ × ℕ) × ((ℕ → T) × (ℕ × ℕ → ℝ)) =>
      dilutedCavityField θ ω.1.1 ω.2.1 ω.2.2) = dilutedFieldOperator θ ν γ μ := by
    have h1 : ((poissonMeasure γ).prod (poissonMeasure δ)).map Prod.fst = poissonMeasure γ :=
      Measure.fst_prod
    have := hmap Prod.fst measurable_fst
    rw [h1] at this
    rw [dilutedFieldOperator, ← this, Measure.map_map hmeas (hkm Prod.fst measurable_fst)]
    rfl
  have e₂ : Q.map (fun ω : (ℕ × ℕ) × ((ℕ → T) × (ℕ × ℕ → ℝ)) =>
      dilutedCavityField θ (ω.1.1 + ω.1.2) ω.2.1 ω.2.2) =
      dilutedFieldOperator θ ν (γ + δ) μ := by
    have h1 : ((poissonMeasure γ).prod (poissonMeasure δ)).map (fun x : ℕ × ℕ => x.1 + x.2) =
        poissonMeasure (γ + δ) := poissonMeasure_conv_poissonMeasure γ δ
    have hk : Measurable fun x : ℕ × ℕ => x.1 + x.2 := by fun_prop
    have := hmap (fun x => x.1 + x.2) hk
    rw [h1] at this
    rw [dilutedFieldOperator, ← this]
    exact (Measure.map_map hmeas (hkm _ hk)).symm
  set Γ : Measure (ℝ × ℝ) := Q.map fun ω =>
    (dilutedCavityField θ ω.1.1 ω.2.1 ω.2.2,
      dilutedCavityField θ (ω.1.1 + ω.1.2) ω.2.1 ω.2.2) with hΓ
  have hΓ₁ : Γ.fst = dilutedFieldOperator θ ν γ μ := by
    rw [hΓ, Measure.fst_map_prodMk₀ hF₁.aemeasurable hF₂.aemeasurable]; exact e₁
  have hΓ₂ : Γ.snd = dilutedFieldOperator θ ν (γ + δ) μ := by
    rw [hΓ, Measure.snd_map_prodMk₀ hF₁.aemeasurable hF₂.aemeasurable]; exact e₂
  refine (transportCost_le hΓ₁ hΓ₂).trans ?_
  rw [hΓ, lintegral_map (f := fun p : ℝ × ℝ => edist p.1 p.2) measurable_edist
    (hF₁.prodMk hF₂)]
  have hae : ∀ᵐ ω ∂Q, ∀ i : ℕ × ℕ, ω.2.2 i ∈ Set.Icc (-1 : ℝ) 1 :=
    Measure.ae_forall_mem_prod_prod_infinitePi _ _ μ measurableSet_Icc hμ
  exact lintegral_mono_ae (by filter_upwards [hae] with ω hω using hb ω hω)

/-- **(6.61).** Coupling a Poisson number `r` of mean `γ` with `r + r''`, where `r''` is an
independent Poisson number of mean `δ`: the operators `T_γ` and `T_{γ + δ}` are at transport cost
at most `2 δ` on every probability measure concentrated on `[-1, 1]`. -/
theorem transportCost_dilutedFieldOperator_poisson_le {θ : T → (Fin (q + 1) → ℤˣ) → ℝ}
    (hθm : Measurable (Function.uncurry θ)) (ν : Measure T) [IsProbabilityMeasure ν]
    (γ δ : ℝ≥0) (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ (Set.Icc (-1 : ℝ) 1) = 1) :
    transportCost (fun x y => edist x y) (dilutedFieldOperator θ ν γ μ)
      (dilutedFieldOperator θ ν (γ + δ) μ) ≤ 2 * δ := by
  have hmp : MeasurePreserving (fun ω : (ℕ × ℕ) × ((ℕ → T) × (ℕ × ℕ → ℝ)) => ω.1.2)
      (((poissonMeasure γ).prod (poissonMeasure δ)).prod
        ((Measure.infinitePi fun _ : ℕ => ν).prod (Measure.infinitePi fun _ : ℕ × ℕ => μ)))
      (poissonMeasure δ) :=
    (measurePreserving_snd (μ := poissonMeasure γ) (ν := poissonMeasure δ)).comp
      (measurePreserving_fst (μ := (poissonMeasure γ).prod (poissonMeasure δ))
        (ν := (Measure.infinitePi fun _ : ℕ => ν).prod
          (Measure.infinitePi fun _ : ℕ × ℕ => μ)))
  refine (transportCost_dilutedFieldOperator_add_le_lintegral hθm ν γ δ μ hμ
    (fun ω => ({0}ᶜ : Set ℕ).indicator (fun _ => (2 : ℝ≥0∞)) ω.1.2) ?_).trans ?_
  · intro ω hω
    by_cases h0 : ω.1.2 = 0
    · simp [h0]
    · rw [Set.indicator_of_mem (by simpa using h0), edist_dist, Real.dist_eq]
      have h1 := abs_dilutedCavityField_le_one (θ := θ) ω.1.1 ω.2.1 (X := ω.2.2)
        fun i => abs_le.2 (hω i)
      have h2 := abs_dilutedCavityField_le_one (θ := θ) (ω.1.1 + ω.1.2) ω.2.1 (X := ω.2.2)
        fun i => abs_le.2 (hω i)
      refine (ENNReal.ofReal_le_ofReal ((abs_sub _ _).trans (add_le_add h1 h2))).trans_eq ?_
      rw [one_add_one_eq_two, ENNReal.ofReal_ofNat]
  · rw [hmp.lintegral_comp (f := fun n : ℕ => ({0}ᶜ : Set ℕ).indicator (fun _ => (2 : ℝ≥0∞)) n)
      Measurable.of_discrete, lintegral_indicator_const (MeasurableSet.of_discrete)]
    exact mul_le_mul' le_rfl (poissonMeasure_ne_zero_le δ)

/-- **Lemma 6.3.4, abstract form.** Let `μ` be a fixed point of `T_γ` and `μ'` a fixed point of
`T_{γ + δ}`, both probability measures concentrated on `[-1, 1]`, and let `γ` satisfy (6.52). If the
operators `T_γ` and `T_{γ + δ}` are at transport cost at most `B` on `μ'`, then the transport cost
between `μ` and `μ'` is at most `2 B`: the contraction of `T_γ` by `1 / 2` gives
`d ≤ d / 2 + B` (6.60). -/
theorem transportCost_fixedPoints_le_of_le {θ : T → (Fin (q + 1) → ℤˣ) → ℝ} {Sθ : T → ℝ}
    (hθm : Measurable (Function.uncurry θ)) (hθ : ∀ t x, |θ t x| ≤ Sθ t) (hSm : Measurable Sθ)
    (ν : Measure T) [IsProbabilityMeasure ν] (γ δ : ℝ≥0)
    (hint : Integrable (fun t => Sθ t * Real.exp (2 * Sθ t)) ν)
    (h : 4 * γ * (q + 1) * ∫ t, Sθ t * Real.exp (2 * Sθ t) ∂ν ≤ 1)
    {μ μ' : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure μ']
    (hμ : μ (Set.Icc (-1 : ℝ) 1) = 1) (hμ' : μ' (Set.Icc (-1 : ℝ) 1) = 1)
    (hfix : dilutedFieldOperator θ ν γ μ = μ) (hfix' : dilutedFieldOperator θ ν (γ + δ) μ' = μ')
    {B : ℝ≥0∞} (hB : transportCost (fun x y => edist x y) (dilutedFieldOperator θ ν γ μ')
      (dilutedFieldOperator θ ν (γ + δ) μ') ≤ B) :
    transportCost (fun x y => edist x y) μ μ' ≤ 2 * B := by
  have hS0 : ∀ t, 0 ≤ Sθ t := fun t => (abs_nonneg _).trans (hθ t fun _ => 1)
  have hE0 : 0 ≤ ∫ t, Sθ t * Real.exp (2 * Sθ t) ∂ν :=
    integral_nonneg fun t => mul_nonneg (hS0 t) (Real.exp_pos _).le
  have hA : ∫⁻ t, ENNReal.ofReal (2 * Sθ t * Real.exp (2 * Sθ t)) ∂ν ≠ ∞ := by
    rw [lintegral_ofReal_two_mul_exp_eq hS0 ν hint]; exact ENNReal.ofReal_ne_top
  set d := transportCost (fun x y => edist x y) μ μ' with hd
  have hdfin : d ≠ ∞ := by
    refine ((transportCost_edist_le_ediam (K := Set.Icc (-1 : ℝ) 1) measurableSet_Icc μ μ' hμ
      hμ').trans_lt (lt_top_iff_ne_top.2 ?_)).ne
    exact Metric.isBounded_iff_ediam_ne_top.1 (Metric.isBounded_Icc (-1 : ℝ) 1)
  have tri := transportCost_edist_triangle (dilutedFieldOperator θ ν γ μ)
    (dilutedFieldOperator θ ν γ μ') (dilutedFieldOperator θ ν (γ + δ) μ')
  have e : transportCost (fun x y => edist x y) (dilutedFieldOperator θ ν γ μ)
      (dilutedFieldOperator θ ν (γ + δ) μ') = d := by rw [hfix, hfix']
  rw [e] at tri
  have h1 := transportCost_dilutedFieldOperator_le hθm hθ hSm ν γ hA μ μ' hμ hμ'
  have hc : (γ : ℝ≥0∞) * q * ∫⁻ t, ENNReal.ofReal (2 * Sθ t * Real.exp (2 * Sθ t)) ∂ν ≤ 2⁻¹ := by
    rw [mul_natCast_mul_lintegral_ofReal_eq hS0 ν γ hint]
    have := two_mul_mul_integral_le_half q γ.2 hE0 h
    calc ENNReal.ofReal _ ≤ ENNReal.ofReal (1 / 2) := ENNReal.ofReal_le_ofReal this
      _ = 2⁻¹ := by
        rw [one_div, ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]
  have h3 : d ≤ 2⁻¹ * d + B :=
    tri.trans (add_le_add (h1.trans (mul_le_mul' hc le_rfl)) hB)
  have hhalf : 2⁻¹ * d ≠ ∞ := ENNReal.mul_ne_top (by simp) hdfin
  have h4 : 2⁻¹ * d ≤ B := by
    have : 2⁻¹ * d + 2⁻¹ * d ≤ 2⁻¹ * d + B := by
      rwa [← add_mul, ENNReal.inv_two_add_inv_two, one_mul]
    exact (ENNReal.add_le_add_iff_left hhalf).1 this
  calc d = 2 * (2⁻¹ * d) := by rw [← mul_assoc, ENNReal.mul_inv_cancel (by simp) (by simp), one_mul]
    _ ≤ 2 * B := mul_le_mul' le_rfl h4

/-- **Lemma 6.3.4, ordered form.** Let `μ` be a fixed point of `T_γ` and `μ'` a fixed point of
`T_{γ + δ}`, both probability measures concentrated on `[-1, 1]`, and let `γ` satisfy (6.52).
Then the transport cost between `μ` and `μ'` is at most `4 δ`. -/
theorem transportCost_fixedPoints_le {θ : T → (Fin (q + 1) → ℤˣ) → ℝ} {Sθ : T → ℝ}
    (hθm : Measurable (Function.uncurry θ)) (hθ : ∀ t x, |θ t x| ≤ Sθ t) (hSm : Measurable Sθ)
    (ν : Measure T) [IsProbabilityMeasure ν] (γ δ : ℝ≥0)
    (hint : Integrable (fun t => Sθ t * Real.exp (2 * Sθ t)) ν)
    (h : 4 * γ * (q + 1) * ∫ t, Sθ t * Real.exp (2 * Sθ t) ∂ν ≤ 1)
    {μ μ' : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure μ']
    (hμ : μ (Set.Icc (-1 : ℝ) 1) = 1) (hμ' : μ' (Set.Icc (-1 : ℝ) 1) = 1)
    (hfix : dilutedFieldOperator θ ν γ μ = μ) (hfix' : dilutedFieldOperator θ ν (γ + δ) μ' = μ') :
    transportCost (fun x y => edist x y) μ μ' ≤ 4 * δ := by
  have := transportCost_fixedPoints_le_of_le hθm hθ hSm ν γ δ hint h hμ hμ' hfix hfix'
    (transportCost_dilutedFieldOperator_poisson_le hθm ν γ δ μ' hμ')
  calc _ ≤ 2 * (2 * (δ : ℝ≥0∞)) := this
    _ = 4 * δ := by rw [← mul_assoc]; norm_num

/-- **Lemma 6.3.4.** If `γ` and `γ'` satisfy (6.52), the fixed points `μ_γ` and `μ_{γ'}` of `T_γ`
and `T_{γ'}` (probability measures concentrated on `[-1, 1]`) are at transport cost at most
`4 |γ - γ'|`. -/
theorem transportCost_fixedPoints_le_abs {θ : T → (Fin (q + 1) → ℤˣ) → ℝ} {Sθ : T → ℝ}
    (hθm : Measurable (Function.uncurry θ)) (hθ : ∀ t x, |θ t x| ≤ Sθ t) (hSm : Measurable Sθ)
    (ν : Measure T) [IsProbabilityMeasure ν] (γ γ' : ℝ≥0)
    (hint : Integrable (fun t => Sθ t * Real.exp (2 * Sθ t)) ν)
    (h : 4 * γ * (q + 1) * ∫ t, Sθ t * Real.exp (2 * Sθ t) ∂ν ≤ 1)
    (h' : 4 * γ' * (q + 1) * ∫ t, Sθ t * Real.exp (2 * Sθ t) ∂ν ≤ 1)
    {μ μ' : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure μ']
    (hμ : μ (Set.Icc (-1 : ℝ) 1) = 1) (hμ' : μ' (Set.Icc (-1 : ℝ) 1) = 1)
    (hfix : dilutedFieldOperator θ ν γ μ = μ) (hfix' : dilutedFieldOperator θ ν γ' μ' = μ') :
    transportCost (fun x y => edist x y) μ μ' ≤ 4 * ENNReal.ofReal |(γ : ℝ) - γ'| := by
  rcases le_total γ γ' with hle | hle
  · obtain ⟨δ, rfl⟩ : ∃ δ, γ' = γ + δ := ⟨γ' - γ, (add_tsub_cancel_of_le hle).symm⟩
    have := transportCost_fixedPoints_le hθm hθ hSm ν γ δ hint h hμ hμ' hfix hfix'
    rwa [show |(γ : ℝ) - ((γ + δ : ℝ≥0) : ℝ)| = δ by
      rw [NNReal.coe_add, sub_add_cancel_left, abs_neg, abs_of_nonneg (NNReal.coe_nonneg δ)],
      ENNReal.ofReal_coe_nnreal]
  · obtain ⟨δ, rfl⟩ : ∃ δ, γ = γ' + δ := ⟨γ - γ', (add_tsub_cancel_of_le hle).symm⟩
    have := transportCost_fixedPoints_le hθm hθ hSm ν γ' δ hint h' hμ' hμ hfix' hfix
    rwa [transportCost_edist_comm, show |((γ' + δ : ℝ≥0) : ℝ) - γ'| = δ by
      rw [NNReal.coe_add, add_sub_cancel_left, abs_of_nonneg (NNReal.coe_nonneg δ)],
      ENNReal.ofReal_coe_nnreal]

end SpinGlasses
