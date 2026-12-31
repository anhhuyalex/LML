/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Analysis.RatioBound
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.Hyperbolic
import LeanMachineLearning.ForMathlib.Data.Int.Order.Units
import LeanMachineLearning.ForMathlib.MeasureTheory.Function.L1SectionIntegral
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.RelativePerturbation
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Units
import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaGibbsRatio
import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.CavityLaw
import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.PureStateTheorem
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.BoundedTilted
import TauCeti.MeasureTheory.Constructions.Pi
public import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.PropertyC
public import Mathlib.MeasureTheory.Measure.Tilted
import LeanMachineLearning.ForMathlib.Algebra.BigOperators.FinsetTelescope
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.IntegralRatio
import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaProduct
import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.PureState
import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.ReplicaSwap

/-!
# The diluted SK model: near-independence of the spins seen by one new site (Proposition 6.2.7)

Talagrand's Proposition 6.2.7 is the form of Property `C` used by the cavity method. Let `ι` be
the `N - 1` sites of the cavity system (`⟨·⟩₋`, the Gibbs measure
`G = (Measure.pi fun _ => η).tilted (dilutedEnergy p θ r t)` of the disorder `(r, t)`), and let the
new site `N` carry the spin `x ∈ X` with the a priori law `η` (`Av σ_N = ∫ · dη`). The clauses
through `N` involve the disjoint sets `J j ⊆ ι` of `p - 1` further sites (the book's
`I_j \ {N}`), with `W_j (ρ, x)` depending on `ρ` only through `ρ|_{J j}`, and `ℰ = exp ∑_j W_j`.
Put `f ρ = ∫ exp (∑_j W_j (ρ, x)) dη(x)` (`Av ℰ`) and `f' ρ = ∫ s x * exp (∑_j W_j (ρ, x)) dη(x)`
(`Av σ_N ℰ` for `s = id`). The product measure `μ` of (6.42) is realized, as in the book, by
`N - 1` independent replicas:
`⟨f⟩_• = ⟨f (σ₁¹, …, σ_{N-1}^{N-1})⟩₋ = ∫ f (fun j => τ j j) ∂(pi G)`, where `τ j` is the
configuration of replica `j`. The estimate (6.43) then reads
`E₋ |⟨f'⟩₋ / ⟨f⟩₋ - ⟨f'⟩_• / ⟨f⟩_•| ≤ 8 r (p - 1)² K₀ / (N - 1) ∑_j exp (2 S_j)`.

The proof is the book's: change the spins one at a time (the chain `⟨f_{i-1}⟩ → ⟨f_i⟩` of (6.44)),
and bound each step by Property `C` (applied twice, (6.45)). Here the chain is written with the
unnormalized replica integrals of Property `C`
(`DilutedPropertyC.integral_abs_replica_ratio_sub_le`), the telescoping over the sites is
`Finset.sum_filter_lt_sub_filter_le`, and the two ends are identified with `⟨f'⟩₋ / ⟨f⟩₋` and
`⟨f'⟩_• / ⟨f⟩_•` through the replica Gibbs ratio of
`ForMathlib/Probability/Gibbs/ReplicaGibbsRatio.lean`.

## Main declarations

* `SpinGlasses.integral_pi_tilted_dilutedEnergy_div_eq`: a Gibbs replica ratio of the diluted model
  as a ratio of the unnormalized integrals of Property `C`.
* `SpinGlasses.DilutedPropertyC.integral_abs_replica_ratio_sub_le`: one step of the chain.
* `SpinGlasses.DilutedPropertyC.integral_abs_gibbs_ratio_sub_diag_le`: the whole chain, for
  abstract `f`, `f'` and abstract step bounds `Q i`.
* `SpinGlasses.DilutedBanachPropertyC.integral_norm_gibbs_ratio_sub_diag_le_of_exp_sum`: the chain
  for a general observable `f'` dominated by the cavity average of `exp ∑_j W_j`.
* `SpinGlasses.DilutedPropertyC.integral_abs_gibbs_ratio_sub_diag_le_of_exp_sum`: Proposition 6.2.7
  for `f`, `f'` the cavity averages of `exp ∑_j W_j`, with the constants `B`, `B*` of `C` and the
  sharper bound `2 (k B + B*) / N ∑_j |J j| (e^{2 S_j} - 1)`, `k = ∑_j |J j|`.
* `SpinGlasses.DilutedPropertyC.integral_abs_gibbs_ratio_sub_diag_le_of_card_eq`: the printed
  form (6.43) with `B = B* = K₀` and `|J j| = p - 1`.
* `SpinGlasses.exists_integral_abs_gibbs_ratio_sub_diag_le`: (6.43) under (6.10), with the `K₀` of
  Theorem 6.2.2; `SpinGlasses.exists_integral_abs_gibbs_ratio_sub_diag_le_units`: for Ising spins.

## References

* [M. Talagrand, *Mean Field Models for Spin Glasses*, Vol. I, 2011], Section 6.2, (6.42)-(6.46),
  Proposition 6.2.7.
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal

namespace SpinGlasses

universe u v w w₁ w₂ w₃

variable {X T : Type*} [MeasurableSpace X] [MeasurableSpace T]

omit [MeasurableSpace T] in
/-- **The Gibbs replica ratio of the diluted model for a vector observable, in site-major layout.**
For a fixed disorder `(r, t)` of bounded random functions, `(∫ Yd)⁻¹ • ∫ Yn` for the `κ`-replica
average against the product of the Gibbs measures `(Measure.pi fun _ => η).tilted (dilutedEnergy p θ
r t)` is the same ratio of the unnormalized replica integrals of Property `C`. `Yn` is valued in a
real normed space and `Yd` is real. -/
theorem inv_smul_integral_pi_tilted_dilutedEnergy_eq {E : Type w} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {ι κ : Type*} [Fintype ι] [LinearOrder ι]
    [Fintype κ] (p : ℕ) {θ : T → (Fin p → X) → ℝ} (hθm : ∀ t, Measurable (θ t))
    {Sθ : T → ℝ} (hθ : ∀ t x, |θ t x| ≤ Sθ t) (η : Measure X) [IsProbabilityMeasure η]
    (r : {I : Finset ι // I.card = p} → ℕ) (t : {I : Finset ι // I.card = p} → ℕ → T)
    (Yn : (κ → ι → X) → E) (Yd : (κ → ι → X) → ℝ) :
    (∫ τ, Yd τ ∂Measure.pi fun _ : κ =>
        (Measure.pi fun _ : ι => η).tilted (dilutedEnergy p θ r t))⁻¹ •
      (∫ τ, Yn τ ∂Measure.pi fun _ : κ =>
        (Measure.pi fun _ : ι => η).tilted (dilutedEnergy p θ r t)) =
    (∫ σ : ι → κ → X, exp (∑ l, dilutedEnergy p θ r t fun j => σ j l) *
        Yd (fun l j => σ j l) ∂Measure.pi fun _ : ι => Measure.pi fun _ : κ => η)⁻¹ •
      ∫ σ : ι → κ → X, exp (∑ l, dilutedEnergy p θ r t fun j => σ j l) •
        Yn (fun l j => σ j l) ∂Measure.pi fun _ : ι => Measure.pi fun _ : κ => η := by
  have hEm := measurable_dilutedEnergy p hθm r t
  have hEbd : ∀ ρ : ι → X, dilutedEnergy p θ r t ρ ≤ ∑ I, ∑ k ∈ range (r I), Sθ (t I k) :=
    fun ρ => le_of_abs_le (abs_dilutedEnergy_le p θ r t hθ univ ρ)
  exact inv_smul_integral_pi_tilted_eq_inv_smul_integral_pi_pi _
    (integral_exp_pos_of_ae_le hEm.aemeasurable (ae_of_all _ hEbd)
      (μ := Measure.pi fun _ : ι => η)).ne' Yn Yd

omit [MeasurableSpace T] in
/-- **The Gibbs replica ratio of the diluted model in site-major layout.** For a fixed disorder
`(r, t)` of bounded random functions, the ratio of the averages of `Yn` and `Yd` over the `κ`
replicas of the Gibbs measure `(Measure.pi fun _ => η).tilted (dilutedEnergy p θ r t)` is the ratio
of the unnormalized replica integrals of Property `C`. No measurability of `Yn`, `Yd` is needed. -/
theorem integral_pi_tilted_dilutedEnergy_div_eq {ι κ : Type*} [Fintype ι] [LinearOrder ι]
    [Fintype κ] (p : ℕ) {θ : T → (Fin p → X) → ℝ} (hθm : ∀ t, Measurable (θ t))
    {Sθ : T → ℝ} (hθ : ∀ t x, |θ t x| ≤ Sθ t) (η : Measure X) [IsProbabilityMeasure η]
    (r : {I : Finset ι // I.card = p} → ℕ) (t : {I : Finset ι // I.card = p} → ℕ → T)
    (Yn Yd : (κ → ι → X) → ℝ) :
    (∫ τ, Yn τ ∂Measure.pi fun _ : κ =>
        (Measure.pi fun _ : ι => η).tilted (dilutedEnergy p θ r t)) /
      (∫ τ, Yd τ ∂Measure.pi fun _ : κ =>
        (Measure.pi fun _ : ι => η).tilted (dilutedEnergy p θ r t)) =
    (∫ σ : ι → κ → X, Yn (fun l j => σ j l) *
        exp (∑ l, dilutedEnergy p θ r t fun j => σ j l)
        ∂Measure.pi fun _ : ι => Measure.pi fun _ : κ => η) /
      (∫ σ : ι → κ → X, Yd (fun l j => σ j l) *
        exp (∑ l, dilutedEnergy p θ r t fun j => σ j l)
        ∂Measure.pi fun _ : ι => Measure.pi fun _ : κ => η) := by
  simpa only [smul_eq_mul, mul_comm (exp _), inv_mul_eq_div] using
    inv_smul_integral_pi_tilted_dilutedEnergy_eq p hθm hθ η r t Yn Yd

omit [MeasurableSpace X] [MeasurableSpace T] in
/-- For `i ∉ S`, swapping the replicas `a₀` and `i` at the site `i` exchanges the configurations
`j ↦ if j ∈ S then σ j j else σ j a₀` for `S` and for `S ∪ {i}`. -/
theorem ite_mem_update_swap_eq {ι : Type*} [DecidableEq ι] {S : Finset ι} {i : ι} (hiS : i ∉ S)
    (a₀ : ι) (σ : ι → ι → X) :
    (fun j => if j ∈ S then Function.update σ i (σ i ∘ Equiv.swap a₀ i) j j
        else Function.update σ i (σ i ∘ Equiv.swap a₀ i) j a₀) =
      (fun j => if j ∈ insert i S then σ j j else σ j a₀) ∧
    (fun j => if j ∈ insert i S then Function.update σ i (σ i ∘ Equiv.swap a₀ i) j j
        else Function.update σ i (σ i ∘ Equiv.swap a₀ i) j a₀) =
      fun j => if j ∈ S then σ j j else σ j a₀ := by
  constructor <;> funext j <;> rcases eq_or_ne j i with rfl | hji
  all_goals simp [*]

omit [MeasurableSpace T] in
/-- The configuration that reads the sites of `S` in their own replica and the others in the replica
`a₀` depends measurably on the replicas. -/
theorem measurable_ite_mem_apply {ι : Type*} (S : Finset ι) [DecidablePred (· ∈ S)] (a₀ : ι) :
    Measurable fun (σ : ι → ι → X) j => if j ∈ S then σ j j else σ j a₀ :=
  measurable_pi_iff.2 fun j => by by_cases hj : j ∈ S <;> simp only [hj, ite_true, ite_false] <;>
    fun_prop

/-- **Property `C` for the increment of an observable along the chain (6.45).** Let `f ≥ 0` and `F`
depend on the sites of `K`, let `i ∉ S`, and suppose that changing the spin at `i`
changes `F` by at most `Q f`. For the configuration `g_S σ = (j ↦ if j ∈ S then σ j j else σ j a₀)`,
swapping the replicas `a₀` and `i` at the site `i` changes the sign of `F ∘ g_S - F ∘ g_{S ∪ {i}}`,
so Property `C` bounds the mean of the ratio of its average and that of `f ∘ g_S`. -/
theorem DilutedBanachPropertyC.integral_norm_ratio_sub_insert_le {E : Type w}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {p : ℕ} {θ : T → (Fin p → X) → ℝ}
    {ν : Measure T} {η : Measure X} {N : ℕ}
    {γ₀ B B' : ℝ} (h : DilutedBanachPropertyC.{u, u, w} E p θ ν η N γ₀ B B')
    {ι : Type u} [Fintype ι] [LinearOrder ι] (hN : Fintype.card ι = N) (lam : ℝ≥0)
    (hlam : (lam : ℝ) * (N - 1).choose (p - 1) ≤ γ₀) (K : Finset ι) {S : Finset ι} {i : ι}
    (hiS : i ∉ S) (a₀ : ι) {f : (ι → X) → ℝ} {F : (ι → X) → E}
    (hfm : Measurable f) (hFm : StronglyMeasurable F) {M : ℝ} (hfb : ∀ ρ, f ρ ≤ M)
    (hf0 : ∀ ρ, 0 ≤ f ρ) (hfK : ∀ ρ ρ', (∀ j ∈ K, ρ j = ρ' j) → f ρ = f ρ')
    (hFK : ∀ ρ ρ', (∀ j ∈ K, ρ j = ρ' j) → F ρ = F ρ') {Q : ℝ} (hQ : 0 ≤ Q)
    (hstep : ∀ ρ ρ', (∀ j, j ≠ i → ρ j = ρ' j) → ‖F ρ - F ρ'‖ ≤ Q * f ρ) :
    ∫ ω, ‖(∫ σ : ι → ι → X, exp (∑ l, dilutedEnergy p θ (fun I => (ω I).1)
              (fun I => (ω I).2) fun j => σ j l) •
            f (fun j => if j ∈ S then σ j j else σ j a₀)
            ∂Measure.pi fun _ : ι => Measure.pi fun _ : ι => η)⁻¹ •
          ∫ σ : ι → ι → X, exp (∑ l, dilutedEnergy p θ (fun I => (ω I).1)
              (fun I => (ω I).2) fun j => σ j l) •
            (F (fun j => if j ∈ S then σ j j else σ j a₀) -
              F (fun j => if j ∈ insert i S then σ j j else σ j a₀))
            ∂Measure.pi fun _ : ι => Measure.pi fun _ : ι => η‖
      ∂dilutedDisorder ι p ν lam ≤ (K.card * B + B') * Q / N := by
  have hK (S' : Finset ι) (σ σ' : ι → ι → X) (hσ : ∀ j ∈ K, σ j = σ' j) (j) (hj : j ∈ K) :
      (if j ∈ S' then σ j j else σ j a₀) = if j ∈ S' then σ' j j else σ' j a₀ := by
    rw [hσ j hj]
  exact h ι hN ι lam hlam K i a₀ i (f := fun σ => f fun j => if j ∈ S then σ j j else σ j a₀)
    (f' := fun σ => F (fun j => if j ∈ S then σ j j else σ j a₀) -
      F (fun j => if j ∈ insert i S then σ j j else σ j a₀)) hQ
    (hfm.comp (measurable_ite_mem_apply S a₀)) ⟨M, fun σ => hfb _⟩ (fun σ => hf0 _)
    ((hFm.comp_measurable (measurable_ite_mem_apply S a₀)).sub
      (hFm.comp_measurable (measurable_ite_mem_apply _ a₀)))
    (fun σ σ' hσ => hfK _ _ (hK S σ σ' hσ))
    (fun σ σ' hσ => congrArg₂ (· - ·) (hFK _ _ (hK S σ σ' hσ)) (hFK _ _ (hK _ σ σ' hσ)))
    (fun σ => by
      simp only [(ite_mem_update_swap_eq hiS a₀ σ).1, (ite_mem_update_swap_eq hiS a₀ σ).2, neg_sub])
    fun σ => hstep _ _ fun j hj => by simp [hj]

omit [MeasurableSpace T] in
/-- A bounded observable of the replicas with values in a real normed space is integrable with the
unnormalized Gibbs weight of the replicas. -/
theorem integrable_exp_sum_dilutedEnergy_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι κ : Type*} [Fintype ι] [LinearOrder ι] [Fintype κ] (p : ℕ) {θ : T → (Fin p → X) → ℝ}
    (hθm : ∀ t, Measurable (θ t)) {Sθ : T → ℝ} (hθ : ∀ t x, |θ t x| ≤ Sθ t) (η : Measure X)
    [IsProbabilityMeasure η] (r : {I : Finset ι // I.card = p} → ℕ)
    (t : {I : Finset ι // I.card = p} → ℕ → T) {F : (ι → κ → X) → E} (hF : StronglyMeasurable F)
    {M : ℝ} (hFM : ∀ σ, ‖F σ‖ ≤ M) :
    Integrable (fun σ => exp (∑ l, dilutedEnergy p θ r t fun j => σ j l) • F σ)
      (Measure.pi fun _ : ι => Measure.pi fun _ : κ => η) :=
  integrable_smul_exp_sum_dilutedEnergy p hθm hθ r t (g := fun _ => 1) (c := M) (y := id)
    (integrable_const 1) hF.aestronglyMeasurable measurable_id fun σ => by simpa using hFM σ

/-- **One step of the chain (6.45), for `f'` valued in a real normed space `E`** (`E = ℝ` in the
book). Let `f ≥ 0` and `f'` with `‖f'‖ ≤ f` depend on the sites of `K`, and let `i ∉ S`. Let
`rat S` be the ratio of unnormalized replica integrals of Property `C` for the
configuration `σ ↦ (j ↦ if j ∈ S then σ j j else σ j a₀)` (the sites of `S` read their own replica
`j`, the others the base replica `a₀`). If changing the spin at `i` changes `f` and `f'` by at most
`Q f` (`hstep`), then `E ‖rat S - rat (S ∪ {i})‖ ≤ 2 (|K| B + B*) Q / N`.
The proof is the book's: `‖c⁻¹ v - a⁻¹ u‖ ≤ ‖a⁻¹ (u - v)‖ + |(a - c) / a|` for `‖v‖ ≤ c`
(`norm_inv_smul_sub_inv_smul_le_norm_add_abs`), and Property `C` for the two sign-changing functions
`f' ∘ g_S - f' ∘ g_{S ∪ {i}}` (valued in `E`) and `f ∘ g_S - f ∘ g_{S ∪ {i}}` (real: Property `C`
is assumed for `E` and for `ℝ`, with the same constants) (swapping the replicas `a₀` and `i` at the
site `i` exchanges `g_S` and `g_{S ∪ {i}}`). -/
theorem DilutedBanachPropertyC.integral_norm_replica_ratio_sub_le {E : Type w}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {p : ℕ} {θ : T → (Fin p → X) → ℝ}
    {ν : Measure T} [IsProbabilityMeasure ν] {η : Measure X} [IsProbabilityMeasure η] {N : ℕ}
    {γ₀ B B' : ℝ} (h : DilutedBanachPropertyC.{u, u, w} E p θ ν η N γ₀ B B')
    (hr : DilutedPropertyC.{u, u} p θ ν η N γ₀ B B')
    (hθm : Measurable (Function.uncurry θ)) {Sθ : T → ℝ} (hθ : ∀ t x, |θ t x| ≤ Sθ t)
    {ι : Type u} [Fintype ι] [LinearOrder ι] (hN : Fintype.card ι = N) (lam : ℝ≥0)
    (hlam : (lam : ℝ) * (N - 1).choose (p - 1) ≤ γ₀) {K S : Finset ι} {i : ι}
    (hiS : i ∉ S) (a₀ : ι) {f : (ι → X) → ℝ} {f' : (ι → X) → E}
    (hfm : Measurable f) (hf'm : StronglyMeasurable f') {M : ℝ} (hfb : ∀ ρ, f ρ ≤ M)
    (hf0 : ∀ ρ, 0 ≤ f ρ) (hf' : ∀ ρ, ‖f' ρ‖ ≤ f ρ)
    (hfK : ∀ ρ ρ', (∀ j ∈ K, ρ j = ρ' j) → f ρ = f ρ')
    (hf'K : ∀ ρ ρ', (∀ j ∈ K, ρ j = ρ' j) → f' ρ = f' ρ') {Q : ℝ} (hQ : 0 ≤ Q)
    (hstep : ∀ ρ ρ', (∀ j, j ≠ i → ρ j = ρ' j) →
      ‖f' ρ - f' ρ'‖ ≤ Q * f ρ ∧ |f ρ - f ρ'| ≤ Q * f ρ) :
    ∫ ω, ‖(∫ σ : ι → ι → X, exp (∑ l, dilutedEnergy p θ (fun I => (ω I).1)
              (fun I => (ω I).2) fun j => σ j l) •
            f (fun j => if j ∈ S then σ j j else σ j a₀)
            ∂Measure.pi fun _ : ι => Measure.pi fun _ : ι => η)⁻¹ •
          (∫ σ : ι → ι → X, exp (∑ l, dilutedEnergy p θ (fun I => (ω I).1)
              (fun I => (ω I).2) fun j => σ j l) •
            f' (fun j => if j ∈ S then σ j j else σ j a₀)
            ∂Measure.pi fun _ : ι => Measure.pi fun _ : ι => η) -
        (∫ σ : ι → ι → X, exp (∑ l, dilutedEnergy p θ (fun I => (ω I).1)
              (fun I => (ω I).2) fun j => σ j l) •
            f (fun j => if j ∈ insert i S then σ j j else σ j a₀)
            ∂Measure.pi fun _ : ι => Measure.pi fun _ : ι => η)⁻¹ •
          (∫ σ : ι → ι → X, exp (∑ l, dilutedEnergy p θ (fun I => (ω I).1)
              (fun I => (ω I).2) fun j => σ j l) •
            f' (fun j => if j ∈ insert i S then σ j j else σ j a₀)
            ∂Measure.pi fun _ : ι => Measure.pi fun _ : ι => η)‖
      ∂dilutedDisorder ι p ν lam ≤
      2 * (K.card * B + B') * Q / N := by
  have hθm' (t) : Measurable (θ t) := hθm.comp measurable_prodMk_left
  have hread (σ : ι → ι → X) (j) (hj : j ≠ i) : (if j ∈ S then σ j j else σ j a₀) =
      if j ∈ insert i S then σ j j else σ j a₀ := by simp [hj]
  have hm (S' : Finset ι) := measurable_ite_mem_apply (X := X) S' a₀
  have hstep' (ρ ρ') (hρ : ∀ j, j ≠ i → ρ j = ρ' j) : ‖f ρ - f ρ'‖ ≤ Q * f ρ := (hstep ρ ρ' hρ).2
  have hC1 := h.integral_norm_ratio_sub_insert_le hN lam hlam K hiS a₀ hfm hf'm hfb hf0 hfK hf'K hQ
    fun ρ ρ' hρ => (hstep ρ ρ' hρ).1
  have hr' := dilutedPropertyC_iff_dilutedBanachPropertyC_real.1 hr
  have hC2 := hr'.integral_norm_ratio_sub_insert_le
    hN lam hlam K hiS a₀ hfm hfm.stronglyMeasurable hfb hf0 hfK hfK hQ hstep'
  have hI1 := integrable_norm_gibbs_ratio p hθm (dilutedDisorder ι p ν lam)
    (Measure.pi fun _ : ι => Measure.pi fun _ : ι => η) hQ (hfm.comp (hm S))
    ((hf'm.comp_measurable (hm S)).sub (hf'm.comp_measurable (hm (insert i S))))
    fun σ => (hstep _ _ (hread σ)).1
  have hI2 := integrable_norm_gibbs_ratio p hθm (dilutedDisorder ι p ν lam)
    (Measure.pi fun _ : ι => Measure.pi fun _ : ι => η) hQ (hfm.comp (hm S))
    ((hfm.comp (hm S)).sub (hfm.comp (hm (insert i S)))).stronglyMeasurable
    fun σ => hstep' _ _ (hread σ)
  -- the integrals are finite for every disorder
  have hif (S' : Finset ι) (ω : {I : Finset ι // I.card = p} → ℕ × (ℕ → T)) :=
    integrable_exp_sum_dilutedEnergy_smul p hθm' hθ η (fun I => (ω I).1) (fun I => (ω I).2)
      (hfm.stronglyMeasurable.comp_measurable (hm S')) fun σ =>
        (Real.norm_of_nonneg (hf0 _)).trans_le (hfb _)
  have hif' (S' : Finset ι) (ω : {I : Finset ι // I.card = p} → ℕ × (ℕ → T)) :=
    integrable_exp_sum_dilutedEnergy_smul p hθm' hθ η (fun I => (ω I).1) (fun I => (ω I).2)
      (hf'm.comp_measurable (hm S')) fun σ => (hf' _).trans (hfb _)
  refine (integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) (hI1.add hI2)
    (ae_of_all _ fun ω => ?_)).trans
      ((integral_add hI1 hI2).trans_le ((add_le_add hC1 hC2).trans_eq (by ring)))
  have key := norm_inv_integral_smul_integral_sub_le (Q := 1 + Q)
    (hif S ω) (hif (insert i S) ω) (hif' S ω) (hif' (insert i S) ω)
    (ae_of_all _ fun σ => smul_nonneg (exp_pos _).le (hf0 _))
    (ae_of_all _ fun σ => by
      rw [norm_smul, Real.norm_of_nonneg (exp_pos _).le]
      exact mul_le_mul_of_nonneg_left (hf' _) (exp_pos _).le)
    (ae_of_all _ fun σ => by
      simp only [smul_eq_mul, Function.comp_apply]
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left (by linarith [(abs_le.1 (hstep _ _ (hread σ)).2).1])
        (exp_pos _).le)
  simpa only [← smul_sub, Pi.add_apply, Pi.sub_apply, Function.comp_apply] using key

/-- **One step of the chain (6.45).** The case `E = ℝ` of
`DilutedBanachPropertyC.integral_norm_replica_ratio_sub_le`. -/
theorem DilutedPropertyC.integral_abs_replica_ratio_sub_le {p : ℕ} {θ : T → (Fin p → X) → ℝ}
    {ν : Measure T} [IsProbabilityMeasure ν] {η : Measure X} [IsProbabilityMeasure η] {N : ℕ}
    {γ₀ B B' : ℝ} (h : DilutedPropertyC.{u, u} p θ ν η N γ₀ B B')
    (hθm : Measurable (Function.uncurry θ)) {Sθ : T → ℝ} (hθ : ∀ t x, |θ t x| ≤ Sθ t)
    {ι : Type u} [Fintype ι] [LinearOrder ι] (hN : Fintype.card ι = N) (lam : ℝ≥0)
    (hlam : (lam : ℝ) * (N - 1).choose (p - 1) ≤ γ₀) {K S : Finset ι} {i : ι}
    (hiS : i ∉ S) (a₀ : ι) {f f' : (ι → X) → ℝ} (hfm : Measurable f)
    (hf'm : Measurable f') {M : ℝ} (hfb : ∀ ρ, f ρ ≤ M) (hf0 : ∀ ρ, 0 ≤ f ρ)
    (hf' : ∀ ρ, |f' ρ| ≤ f ρ) (hfK : ∀ ρ ρ', (∀ j ∈ K, ρ j = ρ' j) → f ρ = f ρ')
    (hf'K : ∀ ρ ρ', (∀ j ∈ K, ρ j = ρ' j) → f' ρ = f' ρ') {Q : ℝ} (hQ : 0 ≤ Q)
    (hstep : ∀ ρ ρ', (∀ j, j ≠ i → ρ j = ρ' j) →
      |f' ρ - f' ρ'| ≤ Q * f ρ ∧ |f ρ - f ρ'| ≤ Q * f ρ) :
    ∫ ω, |(∫ σ : ι → ι → X, f' (fun j => if j ∈ S then σ j j else σ j a₀) *
            exp (∑ l, dilutedEnergy p θ (fun I => (ω I).1) (fun I => (ω I).2) fun j => σ j l)
            ∂Measure.pi fun _ : ι => Measure.pi fun _ : ι => η) /
          (∫ σ : ι → ι → X, f (fun j => if j ∈ S then σ j j else σ j a₀) *
            exp (∑ l, dilutedEnergy p θ (fun I => (ω I).1) (fun I => (ω I).2) fun j => σ j l)
            ∂Measure.pi fun _ : ι => Measure.pi fun _ : ι => η) -
        (∫ σ : ι → ι → X, f' (fun j => if j ∈ insert i S then σ j j else σ j a₀) *
            exp (∑ l, dilutedEnergy p θ (fun I => (ω I).1) (fun I => (ω I).2) fun j => σ j l)
            ∂Measure.pi fun _ : ι => Measure.pi fun _ : ι => η) /
          (∫ σ : ι → ι → X, f (fun j => if j ∈ insert i S then σ j j else σ j a₀) *
            exp (∑ l, dilutedEnergy p θ (fun I => (ω I).1) (fun I => (ω I).2) fun j => σ j l)
            ∂Measure.pi fun _ : ι => Measure.pi fun _ : ι => η)|
      ∂dilutedDisorder ι p ν lam ≤
      2 * (K.card * B + B') * Q / N := by
  have hb := dilutedPropertyC_iff_dilutedBanachPropertyC_real.1 h
  simpa only [smul_eq_mul, Real.norm_eq_abs, inv_mul_eq_div, mul_comm (exp _)] using
    hb.integral_norm_replica_ratio_sub_le h hθm hθ hN lam hlam hiS a₀ hfm
      hf'm.stronglyMeasurable hfb hf0 hf' hfK hf'K hQ hstep

/-- The distance of two Gibbs ratios `⟨f'⟩ / ⟨f⟩` and `⟨g'⟩ / ⟨g⟩` with `‖f'‖ ≤ f` and `‖g'‖ ≤ g` is
a bounded measurable function of the disorder, hence integrable. -/
theorem integrable_norm_gibbs_ratio_sub {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι κ : Type*} [Fintype ι] [LinearOrder ι] [Fintype κ] (p : ℕ) {θ : T → (Fin p → X) → ℝ}
    (hθm : Measurable (Function.uncurry θ))
    (P : Measure ({I : Finset ι // I.card = p} → ℕ × (ℕ → T))) [IsFiniteMeasure P]
    (μ : Measure (ι → κ → X)) [SFinite μ] {f g : (ι → κ → X) → ℝ} {f' g' : (ι → κ → X) → E}
    (hf : Measurable f) (hg : Measurable g) (hf'm : StronglyMeasurable f')
    (hg'm : StronglyMeasurable g') (hf' : ∀ σ, ‖f' σ‖ ≤ f σ) (hg' : ∀ σ, ‖g' σ‖ ≤ g σ) :
    Integrable (fun ω : {I : Finset ι // I.card = p} → ℕ × (ℕ → T) =>
      ‖(∫ σ, exp (∑ l, dilutedEnergy p θ (fun I => (ω I).1) (fun I => (ω I).2)
          fun j => σ j l) • f σ ∂μ)⁻¹ •
        ∫ σ, exp (∑ l, dilutedEnergy p θ (fun I => (ω I).1) (fun I => (ω I).2)
          fun j => σ j l) • f' σ ∂μ -
        (∫ σ, exp (∑ l, dilutedEnergy p θ (fun I => (ω I).1) (fun I => (ω I).2)
          fun j => σ j l) • g σ ∂μ)⁻¹ •
        ∫ σ, exp (∑ l, dilutedEnergy p θ (fun I => (ω I).1) (fun I => (ω I).2)
          fun j => σ j l) • g' σ ∂μ‖) P := by
  have hm {h : (ι → κ → X) → ℝ} {h' : (ι → κ → X) → E} (hh : Measurable h)
      (hh' : StronglyMeasurable h') :=
    ((stronglyMeasurable_integral_smul_exp_dilutedEnergy p hθm hh.stronglyMeasurable
      μ).measurable.inv.stronglyMeasurable).smul
      (stronglyMeasurable_integral_smul_exp_dilutedEnergy p hθm hh' μ)
  have hle {h : (ι → κ → X) → ℝ} {h' : (ι → κ → X) → E} (hh : ∀ σ, ‖h' σ‖ ≤ h σ)
      (ω : {I : Finset ι // I.card = p} → ℕ × (ℕ → T)) :=
    norm_gibbs_ratio_le p θ μ (fun I => (ω I).1) (fun I => (ω I).2) zero_le_one
      fun σ => (hh σ).trans_eq (one_mul _).symm
  exact Integrable.of_bound ((hm hf hf'm).sub (hm hg hg'm)).norm.aestronglyMeasurable (1 + 1)
    (ae_of_all _ fun ω => (norm_norm _).trans_le
      ((norm_sub_le _ _).trans (add_le_add (hle hf' ω) (hle hg' ω))))

/-- **The chain (6.44) of Proposition 6.2.7 for `f'` valued in a real normed space.** Let `ι` be a
nonempty finite linearly ordered site type of cardinality `N` for which Property `C` holds for `E`
and for `ℝ` (same constants), let `f ≥ 0` and `f'` with `‖f'‖ ≤ f` be functions of the configuration
that depend only on the sites of `K`, and suppose that changing the spin at a site `i ∈ K` changes
`f` and `f'` by at most `Q i * f`. Then the norm `‖⟨f⟩₋⁻¹ ⟨f'⟩₋ - ⟨f⟩_•⁻¹ ⟨f'⟩_•‖` is integrable in
the disorder and has expectation at most `∑_{i ∈ K} 2 (|K| B + B*) Q i / N`, where `⟨·⟩₋` is the
one-replica Gibbs average and `⟨g⟩_• = ⟨g (σ₁¹, …, σ_N^N)⟩₋` the average of (6.42) over `N`
independent replicas. -/
theorem DilutedBanachPropertyC.integral_norm_gibbs_ratio_sub_diag_le {E : Type w}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {p : ℕ} {θ : T → (Fin p → X) → ℝ}
    {ν : Measure T} [IsProbabilityMeasure ν] {η : Measure X} [IsProbabilityMeasure η] {N : ℕ}
    {γ₀ B B' : ℝ} (h : DilutedBanachPropertyC.{u, u, w} E p θ ν η N γ₀ B B')
    (hr : DilutedPropertyC.{u, u} p θ ν η N γ₀ B B')
    (hθm : Measurable (Function.uncurry θ)) {Sθ : T → ℝ} (hθ : ∀ t x, |θ t x| ≤ Sθ t)
    {ι : Type u} [Fintype ι] [LinearOrder ι] [Nonempty ι] (hN : Fintype.card ι = N) (lam : ℝ≥0)
    (hlam : (lam : ℝ) * (N - 1).choose (p - 1) ≤ γ₀) {K : Finset ι} {f : (ι → X) → ℝ}
    {f' : (ι → X) → E} (hfm : Measurable f) (hf'm : StronglyMeasurable f') {M : ℝ}
    (hfb : ∀ ρ, f ρ ≤ M) (hf0 : ∀ ρ, 0 ≤ f ρ) (hf' : ∀ ρ, ‖f' ρ‖ ≤ f ρ)
    (hfK : ∀ ρ ρ', (∀ j ∈ K, ρ j = ρ' j) → f ρ = f ρ')
    (hf'K : ∀ ρ ρ', (∀ j ∈ K, ρ j = ρ' j) → f' ρ = f' ρ') {Q : ι → ℝ} (hQ : ∀ i ∈ K, 0 ≤ Q i)
    (hstep : ∀ i ∈ K, ∀ ρ ρ', (∀ j, j ≠ i → ρ j = ρ' j) →
      ‖f' ρ - f' ρ'‖ ≤ Q i * f ρ ∧ |f ρ - f ρ'| ≤ Q i * f ρ) :
    Integrable (fun ω => ‖(∫ ρ, f ρ ∂(Measure.pi fun _ : ι => η).tilted
            (dilutedEnergy p θ (fun I => (ω I).1) (fun I => (ω I).2)))⁻¹ •
          (∫ ρ, f' ρ ∂(Measure.pi fun _ : ι => η).tilted
            (dilutedEnergy p θ (fun I => (ω I).1) (fun I => (ω I).2))) -
        (∫ τ : ι → ι → X, f (fun j => τ j j) ∂Measure.pi fun _ : ι =>
            (Measure.pi fun _ : ι => η).tilted
              (dilutedEnergy p θ (fun I => (ω I).1) (fun I => (ω I).2)))⁻¹ •
          (∫ τ : ι → ι → X, f' (fun j => τ j j) ∂Measure.pi fun _ : ι =>
            (Measure.pi fun _ : ι => η).tilted
              (dilutedEnergy p θ (fun I => (ω I).1) (fun I => (ω I).2)))‖)
      (dilutedDisorder ι p ν lam) ∧
    ∫ ω, ‖(∫ ρ, f ρ ∂(Measure.pi fun _ : ι => η).tilted
            (dilutedEnergy p θ (fun I => (ω I).1) (fun I => (ω I).2)))⁻¹ •
          (∫ ρ, f' ρ ∂(Measure.pi fun _ : ι => η).tilted
            (dilutedEnergy p θ (fun I => (ω I).1) (fun I => (ω I).2))) -
        (∫ τ : ι → ι → X, f (fun j => τ j j) ∂Measure.pi fun _ : ι =>
            (Measure.pi fun _ : ι => η).tilted
              (dilutedEnergy p θ (fun I => (ω I).1) (fun I => (ω I).2)))⁻¹ •
          (∫ τ : ι → ι → X, f' (fun j => τ j j) ∂Measure.pi fun _ : ι =>
            (Measure.pi fun _ : ι => η).tilted
              (dilutedEnergy p θ (fun I => (ω I).1) (fun I => (ω I).2)))‖
      ∂dilutedDisorder ι p ν lam ≤
      ∑ i ∈ K, 2 * (K.card * B + B') * Q i / N := by
  obtain ⟨a₀⟩ := ‹Nonempty ι›
  have hθm' (t) : Measurable (θ t) := hθm.of_uncurry_left
  have hm (S : Finset ι) := measurable_ite_mem_apply (X := X) S a₀
  let rat : Finset ι → ({I : Finset ι // I.card = p} → ℕ × (ℕ → T)) → E := fun S ω =>
    (∫ σ : ι → ι → X, exp (∑ l, dilutedEnergy p θ (fun I => (ω I).1)
              (fun I => (ω I).2) fun j => σ j l) •
        f (fun j => if j ∈ S then σ j j else σ j a₀)
        ∂Measure.pi fun _ : ι => Measure.pi fun _ : ι => η)⁻¹ •
      ∫ σ : ι → ι → X, exp (∑ l, dilutedEnergy p θ (fun I => (ω I).1)
              (fun I => (ω I).2) fun j => σ j l) •
        f' (fun j => if j ∈ S then σ j j else σ j a₀)
        ∂Measure.pi fun _ : ι => Measure.pi fun _ : ι => η
  have hsingle (ω) : (∫ ρ, f ρ ∂(Measure.pi fun _ : ι => η).tilted
            (dilutedEnergy p θ (fun I => (ω I).1) (fun I => (ω I).2)))⁻¹ •
          (∫ ρ, f' ρ ∂(Measure.pi fun _ : ι => η).tilted
            (dilutedEnergy p θ (fun I => (ω I).1) (fun I => (ω I).2))) = rat ∅ ω := by
    have := isProbabilityMeasure_tilted_dilutedEnergy_of_le hθm'
      (fun t x => le_of_abs_le (hθ t x)) η (fun I => (ω I).1) (fun I => (ω I).2)
    rw [← integral_pi_eval _ a₀ f' hf'm.aestronglyMeasurable,
      ← integral_pi_eval _ a₀ f hfm.aestronglyMeasurable,
      inv_smul_integral_pi_tilted_dilutedEnergy_eq p hθm' hθ η _ _ (fun τ => f' (τ a₀))
        (fun τ => f (τ a₀))]
    simp only [rat, notMem_empty, ite_false, smul_eq_mul]
  have hdiag (ω) : (∫ τ : ι → ι → X, f (fun j => τ j j) ∂Measure.pi fun _ : ι =>
            (Measure.pi fun _ : ι => η).tilted
              (dilutedEnergy p θ (fun I => (ω I).1) (fun I => (ω I).2)))⁻¹ •
          (∫ τ : ι → ι → X, f' (fun j => τ j j) ∂Measure.pi fun _ : ι =>
            (Measure.pi fun _ : ι => η).tilted
              (dilutedEnergy p θ (fun I => (ω I).1) (fun I => (ω I).2))) = rat K ω := by
    rw [inv_smul_integral_pi_tilted_dilutedEnergy_eq p hθm' hθ η _ _ (fun τ => f' (fun j => τ j j))
      (fun τ => f (fun j => τ j j))]
    have hd (σ : ι → ι → X) (j) (hj : j ∈ K) : (if j ∈ K then σ j j else σ j a₀) = σ j j := by
      simp [hj]
    simp only [rat, fun σ => hf'K _ _ (hd σ), fun σ => hfK _ _ (hd σ), smul_eq_mul]
  have hD (S S') : Integrable (fun ω => ‖rat S ω - rat S' ω‖) (dilutedDisorder ι p ν lam) :=
    integrable_norm_gibbs_ratio_sub p hθm _ _ (hfm.comp (hm S)) (hfm.comp (hm S'))
      (hf'm.comp_measurable (hm S)) (hf'm.comp_measurable (hm S')) (fun _ => hf' _) fun _ => hf' _
  simp only [hsingle, hdiag]
  refine ⟨hD _ _, ?_⟩
  calc _ ≤ ∫ ω, ∑ i ∈ K, ‖rat {x ∈ K | x < i} ω - rat {x ∈ K | x ≤ i} ω‖
        ∂dilutedDisorder ι p ν lam :=
        integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
          (integrable_finsetSum _ fun i _ => hD _ _) (ae_of_all _ fun ω =>
            (congrArg norm (Finset.sum_filter_lt_sub_filter_le (fun S => rat S ω) K).symm).trans_le
              (norm_sum_le _ _))
    _ = ∑ i ∈ K, ∫ ω, _ ∂dilutedDisorder ι p ν lam := integral_finsetSum _ fun i _ => hD _ _
    _ ≤ _ := sum_le_sum fun i hi => by
        rw [Finset.filter_le_eq_insert_filter_lt_of_mem hi]
        exact h.integral_norm_replica_ratio_sub_le hr hθm hθ hN lam hlam (by simp) a₀ hfm hf'm hfb
          hf0 hf' hfK hf'K (hQ i hi) (hstep i hi)

/-- **The chain (6.44) of Proposition 6.2.7 for abstract `f`, `f'`.** Let `ι` be a nonempty finite
linearly ordered site type of cardinality `N` for which Property `C` holds, let `f ≥ 0` and `f'`
with `|f'| ≤ f` be functions of the configuration that depend only on the sites of `K`, and
suppose that changing the spin at a site `i ∈ K` changes `f` and `f'` by at most `Q i * f`. Then
`E |⟨f'⟩₋ / ⟨f⟩₋ - ⟨f'⟩_• / ⟨f⟩_•| ≤ ∑_{i ∈ K} 2 (|K| B + B*) Q i / N`,
where `⟨·⟩₋` is the one-replica Gibbs average and `⟨g⟩_• = ⟨g (σ₁¹, …, σ_N^N)⟩₋` the average of
(6.42) over `N` independent replicas of the Gibbs measure. -/
theorem DilutedPropertyC.integral_abs_gibbs_ratio_sub_diag_le {p : ℕ} {θ : T → (Fin p → X) → ℝ}
    {ν : Measure T} [IsProbabilityMeasure ν] {η : Measure X} [IsProbabilityMeasure η] {N : ℕ}
    {γ₀ B B' : ℝ} (h : DilutedPropertyC.{u, u} p θ ν η N γ₀ B B')
    (hθm : Measurable (Function.uncurry θ)) {Sθ : T → ℝ} (hθ : ∀ t x, |θ t x| ≤ Sθ t)
    {ι : Type u} [Fintype ι] [LinearOrder ι] [Nonempty ι] (hN : Fintype.card ι = N) (lam : ℝ≥0)
    (hlam : (lam : ℝ) * (N - 1).choose (p - 1) ≤ γ₀) {K : Finset ι} {f f' : (ι → X) → ℝ}
    (hfm : Measurable f) (hf'm : Measurable f') {M : ℝ} (hfb : ∀ ρ, f ρ ≤ M)
    (hf0 : ∀ ρ, 0 ≤ f ρ) (hf' : ∀ ρ, |f' ρ| ≤ f ρ)
    (hfK : ∀ ρ ρ', (∀ j ∈ K, ρ j = ρ' j) → f ρ = f ρ')
    (hf'K : ∀ ρ ρ', (∀ j ∈ K, ρ j = ρ' j) → f' ρ = f' ρ') {Q : ι → ℝ} (hQ : ∀ i ∈ K, 0 ≤ Q i)
    (hstep : ∀ i ∈ K, ∀ ρ ρ', (∀ j, j ≠ i → ρ j = ρ' j) →
      |f' ρ - f' ρ'| ≤ Q i * f ρ ∧ |f ρ - f ρ'| ≤ Q i * f ρ) :
    ∫ ω, |(∫ ρ, f' ρ ∂(Measure.pi fun _ : ι => η).tilted
            (dilutedEnergy p θ (fun I => (ω I).1) (fun I => (ω I).2))) /
          (∫ ρ, f ρ ∂(Measure.pi fun _ : ι => η).tilted
            (dilutedEnergy p θ (fun I => (ω I).1) (fun I => (ω I).2))) -
        (∫ τ : ι → ι → X, f' (fun j => τ j j) ∂Measure.pi fun _ : ι =>
            (Measure.pi fun _ : ι => η).tilted
              (dilutedEnergy p θ (fun I => (ω I).1) (fun I => (ω I).2))) /
          (∫ τ : ι → ι → X, f (fun j => τ j j) ∂Measure.pi fun _ : ι =>
            (Measure.pi fun _ : ι => η).tilted
              (dilutedEnergy p θ (fun I => (ω I).1) (fun I => (ω I).2)))|
      ∂dilutedDisorder ι p ν lam ≤
      ∑ i ∈ K, 2 * (K.card * B + B') * Q i / N := by
  have hb := dilutedPropertyC_iff_dilutedBanachPropertyC_real.1 h
  have := (hb.integral_norm_gibbs_ratio_sub_diag_le h hθm hθ hN lam hlam hfm
    hf'm.stronglyMeasurable hfb hf0 (fun ρ => by simpa using hf' ρ) hfK hf'K hQ
    (fun i hi ρ ρ' hρ => by simpa only [Real.norm_eq_abs] using hstep i hi ρ ρ' hρ)).2
  simpa only [smul_eq_mul, Real.norm_eq_abs, inv_mul_eq_div] using this

omit [MeasurableSpace X] [MeasurableSpace T] in
/-- **A relative perturbation of the weight `exp ∑_j W j`.** If the sets `J j` are pairwise
disjoint, `W j` depends on `ρ` only through `ρ|_{J j}` and `|W j| ≤ S j`, changing the spin of `ρ`
at a site `i ∈ J j₀` multiplies `exp ∑_j W j ρ x` by at most `exp (2 S j₀)`: the change is at most
`(e^{2 S j₀} - 1) exp ∑_j W j ρ x`. -/
theorem abs_exp_sum_sub_exp_sum_le {Y R ι : Type*} [Fintype R] {J : R → Finset ι}
    (hJ : Pairwise (Function.onFun Disjoint J)) {W : R → (ι → X) → Y → ℝ}
    (hWJ : ∀ j ρ ρ' x, (∀ i ∈ J j, ρ i = ρ' i) → W j ρ x = W j ρ' x) {S : R → ℝ}
    (hWS : ∀ j ρ x, |W j ρ x| ≤ S j) (j₀ : R) {i : ι} (hi : i ∈ J j₀) (ρ ρ' : ι → X)
    (hρ : ∀ k, k ≠ i → ρ k = ρ' k) (x : Y) :
    |exp (∑ j, W j ρ x) - exp (∑ j, W j ρ' x)| ≤
      (exp (2 * S j₀) - 1) * exp (∑ j, W j ρ x) := by
  have hdiff : ∑ j, W j ρ' x - ∑ j, W j ρ x = W j₀ ρ' x - W j₀ ρ x := by
    rw [← sum_sub_distrib, sum_eq_single j₀ (fun u _ hu => ?_) (fun h => absurd (mem_univ _) h)]
    rw [hWJ u ρ' ρ x fun k hk => (hρ k fun hki => ?_).symm, sub_self]
    subst hki
    exact Finset.disjoint_left.1 (hJ hu) hk hi
  rw [abs_sub_comm]
  refine abs_exp_sub_exp_le_mul_exp_of_abs_sub_le (c := 2 * S j₀) ?_
  rw [hdiff]
  calc |W j₀ ρ' x - W j₀ ρ x| ≤ |W j₀ ρ' x| + |W j₀ ρ x| := abs_sub _ _
    _ ≤ 2 * S j₀ := by linarith [hWS j₀ ρ' x, hWS j₀ ρ x]

omit [MeasurableSpace X] [MeasurableSpace T] in
/-- Summing the weights `c j` of the sets `J j` containing each site of `⋃ J j` counts every `J j`
once with its cardinality. -/
theorem sum_biUnion_sum_ite_eq {R ι : Type*} [Fintype R] [DecidableEq ι] (J : R → Finset ι)
    (c : R → ℝ) :
    ∑ i ∈ Finset.univ.biUnion J, (∑ j, if i ∈ J j then c j else 0) =
      ∑ j, (J j).card * c j := by
  have hK : ∀ j, J j ⊆ Finset.univ.biUnion J := fun j =>
    subset_biUnion_of_mem J (mem_univ j)
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_ite_mem, inter_eq_right.2 (hK j), sum_const, nsmul_eq_mul]

omit [MeasurableSpace X] [MeasurableSpace T] in
/-- A site of the block `J j₀` of a family of pairwise disjoint blocks lies in no other block. -/
theorem sum_ite_mem_eq_of_mem {R ι : Type*} [Fintype R] [DecidableEq ι] {J : R → Finset ι}
    (hJ : Pairwise (Function.onFun Disjoint J)) (c : R → ℝ) {j₀ : R} {i : ι} (hi : i ∈ J j₀) :
    (∑ j, if i ∈ J j then c j else 0) = c j₀ := by
  rw [sum_eq_single j₀ (fun u _ hu => ?_) (fun h => absurd (mem_univ _) h)]
  · simp [hi]
  · rw [ite_eq_right_iff]
    exact fun hiu => absurd hi (Finset.disjoint_left.1 (hJ hu) hiu)

omit [MeasurableSpace X] [MeasurableSpace T] in
/-- The exponential of a finite sum of bounded measurable functions is integrable for a finite
measure. -/
theorem integrable_exp_sum_of_abs_le {R Y : Type*} [Fintype R] [MeasurableSpace Y] {μ : Measure Y}
    [IsFiniteMeasure μ] {w : R → Y → ℝ} (hw : ∀ j, Measurable (w j)) {S : R → ℝ}
    (hwS : ∀ j x, |w j x| ≤ S j) : Integrable (fun x => exp (∑ j, w j x)) μ :=
  integrable_exp_of_ae_le (Finset.measurable_sum _ fun j _ => hw j).aemeasurable
    (ae_of_all _ fun x => sum_le_sum fun j _ => (le_abs_self _).trans (hwS j x))

/-- **Proposition 6.2.7 (6.43) for a general observable, with the constants `B`, `B*` of Property
`C`.** The cavity system has the sites `ι` (spins in `X`, law `η`), the sets `J j ⊆ ι` are pairwise
disjoint, `W j (ρ, x)` depends on `ρ` only through `ρ|_{J j}` and is bounded by `S j`; put
`ℰ(ρ, x) = exp ∑_j W j (ρ, x)` and `f ρ = ∫ ℰ(ρ, x) dη'(x)`. Let `f'` be an observable with values
in a real normed space such that `‖f'‖ ≤ f`, and `‖f' ρ - f' ρ'‖ ≤ D f ρ` whenever
`|ℰ(ρ, ·) - ℰ(ρ', ·)| ≤ D ℰ(ρ, ·)`. Then
`E ‖⟨f'⟩₋ / ⟨f⟩₋ - ⟨f'⟩_• / ⟨f⟩_•‖ ≤ 2 (k B + B*) / N ∑_j |J j| (e^{2 S_j} - 1)`, `k = ∑_j |J j|`.
Observables of this kind are `f' = ∫ s ℰ(·, x) dη'(x)` with `|s| ≤ 1`, and the class of `ℰ(ρ, ·)`
in `L¹(η')`. -/
theorem DilutedBanachPropertyC.integral_norm_gibbs_ratio_sub_diag_le_of_exp_sum {E : Type w}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {p : ℕ} {θ : T → (Fin p → X) → ℝ}
    {ν : Measure T} [IsProbabilityMeasure ν] {η : Measure X} [IsProbabilityMeasure η]
    {Y : Type*} [MeasurableSpace Y] {η' : Measure Y} [IsProbabilityMeasure η'] {N : ℕ}
    {γ₀ B B' : ℝ} (h : DilutedBanachPropertyC.{u, u, w} E p θ ν η N γ₀ B B')
    (hr : DilutedPropertyC.{u, u} p θ ν η N γ₀ B B')
    (hθm : Measurable (Function.uncurry θ)) {Sθ : T → ℝ} (hθ : ∀ t x, |θ t x| ≤ Sθ t)
    {ι : Type u} [Fintype ι] [LinearOrder ι] [Nonempty ι] (hN : Fintype.card ι = N) (lam : ℝ≥0)
    (hlam : (lam : ℝ) * (N - 1).choose (p - 1) ≤ γ₀) {R : Type v} [Fintype R] {J : R → Finset ι}
    (hJ : Pairwise (Function.onFun Disjoint J)) {W : R → (ι → X) → Y → ℝ}
    (hWm : ∀ j, Measurable (Function.uncurry (W j)))
    (hWJ : ∀ j ρ ρ' x, (∀ i ∈ J j, ρ i = ρ' i) → W j ρ x = W j ρ' x) {S : R → ℝ}
    (hWS : ∀ j ρ x, |W j ρ x| ≤ S j) {f' : (ι → X) → E} (hf'm : StronglyMeasurable f')
    (hf' : ∀ ρ, ‖f' ρ‖ ≤ ∫ x, exp (∑ j, W j ρ x) ∂η')
    (hstep : ∀ ρ ρ' D, (∀ x, |exp (∑ j, W j ρ x) - exp (∑ j, W j ρ' x)| ≤
      D * exp (∑ j, W j ρ x)) → ‖f' ρ - f' ρ'‖ ≤ D * ∫ x, exp (∑ j, W j ρ x) ∂η') :
    Integrable (fun ω => ‖(∫ ρ, (∫ x, exp (∑ j, W j ρ x) ∂η') ∂(Measure.pi fun _ : ι => η).tilted
            (dilutedEnergy p θ (fun I => (ω I).1) (fun I => (ω I).2)))⁻¹ •
          (∫ ρ, f' ρ ∂(Measure.pi fun _ : ι => η).tilted
            (dilutedEnergy p θ (fun I => (ω I).1) (fun I => (ω I).2))) -
        (∫ τ : ι → ι → X, (∫ x, exp (∑ j, W j (fun k => τ k k) x) ∂η') ∂Measure.pi fun _ : ι =>
            (Measure.pi fun _ : ι => η).tilted
              (dilutedEnergy p θ (fun I => (ω I).1) (fun I => (ω I).2)))⁻¹ •
          (∫ τ : ι → ι → X, f' (fun j => τ j j) ∂Measure.pi fun _ : ι =>
            (Measure.pi fun _ : ι => η).tilted
              (dilutedEnergy p θ (fun I => (ω I).1) (fun I => (ω I).2)))‖)
      (dilutedDisorder ι p ν lam) ∧
    ∫ ω, ‖(∫ ρ, (∫ x, exp (∑ j, W j ρ x) ∂η') ∂(Measure.pi fun _ : ι => η).tilted
            (dilutedEnergy p θ (fun I => (ω I).1) (fun I => (ω I).2)))⁻¹ •
          (∫ ρ, f' ρ ∂(Measure.pi fun _ : ι => η).tilted
            (dilutedEnergy p θ (fun I => (ω I).1) (fun I => (ω I).2))) -
        (∫ τ : ι → ι → X, (∫ x, exp (∑ j, W j (fun k => τ k k) x) ∂η') ∂Measure.pi fun _ : ι =>
            (Measure.pi fun _ : ι => η).tilted
              (dilutedEnergy p θ (fun I => (ω I).1) (fun I => (ω I).2)))⁻¹ •
          (∫ τ : ι → ι → X, f' (fun j => τ j j) ∂Measure.pi fun _ : ι =>
            (Measure.pi fun _ : ι => η).tilted
              (dilutedEnergy p θ (fun I => (ω I).1) (fun I => (ω I).2)))‖
      ∂dilutedDisorder ι p ν lam ≤
      2 * ((∑ j, (J j).card) * B + B') / N * ∑ j, (J j).card * (exp (2 * S j) - 1) := by
  obtain ⟨x₀⟩ := nonempty_of_isProbabilityMeasure η
  obtain ⟨y₀⟩ := nonempty_of_isProbabilityMeasure η'
  have hS0 (j) : 0 ≤ S j := (abs_nonneg _).trans (hWS j (fun _ => x₀) y₀)
  have hAm : Measurable fun q : (ι → X) × Y => exp (∑ j, W j q.1 q.2) :=
    measurable_exp.comp (Finset.measurable_sum _ fun j _ => hWm j)
  have hAb (ρ x) : exp (∑ j, W j ρ x) ≤ exp (∑ j, S j) :=
    exp_le_exp.2 (sum_le_sum fun j _ => (le_abs_self _).trans (hWS j ρ x))
  have hAi (ρ) : Integrable (fun x => exp (∑ j, W j ρ x)) η' :=
    integrable_exp_sum_of_abs_le (fun j => (hWm j).comp measurable_prodMk_left) fun j => hWS j ρ
  -- the weights of two configurations that agree on the blocks are equal
  have hAK (ρ ρ' : ι → X) (hρ : ∀ k ∈ Finset.univ.biUnion J, ρ k = ρ' k) (x) :
      exp (∑ j, W j ρ x) = exp (∑ j, W j ρ' x) :=
    congrArg exp (sum_congr rfl fun j _ => hWJ j ρ ρ' x fun k hk =>
      hρ k (subset_biUnion_of_mem J (mem_univ j) hk))
  have hQ0 (i) : 0 ≤ ∑ j, if i ∈ J j then exp (2 * S j) - 1 else 0 :=
    sum_nonneg fun j _ => by
      split_ifs
      exacts [sub_nonneg.2 (one_le_exp (mul_nonneg zero_le_two (hS0 j))), le_rfl]
  refine (h.integral_norm_gibbs_ratio_sub_diag_le hr hθm hθ hN lam hlam
    (K := Finset.univ.biUnion J) (M := exp (∑ j, S j))
    (hAm.stronglyMeasurable.integral_prod_right' (ν := η')).measurable
    hf'm (fun ρ => (integral_mono (hAi ρ) (integrable_const _) (hAb ρ)).trans (by simp))
    (fun ρ => integral_nonneg fun x => (exp_pos _).le) hf'
    (fun ρ ρ' hρ => integral_congr_ae (ae_of_all _ (hAK ρ ρ' hρ)))
    (fun ρ ρ' hρ => sub_eq_zero.1 (norm_le_zero_iff.1 ((hstep ρ ρ' 0 fun x => by
      rw [hAK ρ ρ' hρ x, sub_self, abs_zero, zero_mul]).trans_eq (zero_mul _))))
    (Q := fun i => ∑ j, if i ∈ J j then exp (2 * S j) - 1 else 0) (fun i _ => hQ0 i)
    fun i hi ρ ρ' hρ => ?_).imp_right fun hb => hb.trans_eq ?_
  · obtain ⟨j₀, -, hj₀⟩ := mem_biUnion.1 hi
    rw [sum_ite_mem_eq_of_mem hJ (fun j => exp (2 * S j) - 1) hj₀]
    have hq := abs_exp_sum_sub_exp_sum_le hJ hWJ hWS j₀ hj₀ ρ ρ' hρ
    exact ⟨hstep ρ ρ' _ hq, abs_integral_sub_integral_le_of_abs_sub_le (hAi ρ) (hAi ρ') hq⟩
  · rw [← sum_div, ← mul_sum, sum_biUnion_sum_ite_eq J (fun j => exp (2 * S j) - 1),
      card_biUnion fun a _ b _ hab => hJ hab]
    push_cast
    ring

/-- **Proposition 6.2.7 (6.43), with the constants `B`, `B*` of Property `C`.** The cavity
system has the sites `ι` (spins in `X`, law `η`), the new spin lives in `Y` with law `η'`, the sets
`J j ⊆ ι` are pairwise disjoint, `W j (ρ, x)` depends on `ρ` only through `ρ|_{J j}` and is
bounded by `S j`, and `s` is a measurable observable of the new spin with `|s| ≤ 1` (`s = id` on
Ising spins). With
`f ρ = Av exp ∑_j W j (ρ, ·)` and `f' ρ = Av s exp ∑_j W j (ρ, ·)`,
`E₋ |⟨f'⟩₋ / ⟨f⟩₋ - ⟨f'⟩_• / ⟨f⟩_•| ≤ 2 (k B + B*) / N ∑_j |J j| (e^{2 S_j} - 1)`, `k = ∑_j |J j|`,
where `⟨g⟩_• = ⟨g (σ₁¹, …, σ_N^N)⟩₋` is the average of (6.42). -/
theorem DilutedPropertyC.integral_abs_gibbs_ratio_sub_diag_le_of_exp_sum {p : ℕ}
    {θ : T → (Fin p → X) → ℝ} {ν : Measure T} [IsProbabilityMeasure ν] {η : Measure X}
    [IsProbabilityMeasure η] {Y : Type*} [MeasurableSpace Y] {η' : Measure Y}
    [IsProbabilityMeasure η'] {N : ℕ} {γ₀ B B' : ℝ} (h : DilutedPropertyC.{u, u} p θ ν η N γ₀ B B')
    (hθm : Measurable (Function.uncurry θ)) {Sθ : T → ℝ} (hθ : ∀ t x, |θ t x| ≤ Sθ t)
    {ι : Type u} [Fintype ι] [LinearOrder ι] [Nonempty ι] (hN : Fintype.card ι = N) (lam : ℝ≥0)
    (hlam : (lam : ℝ) * (N - 1).choose (p - 1) ≤ γ₀) {R : Type v} [Fintype R] {J : R → Finset ι}
    (hJ : Pairwise (Function.onFun Disjoint J)) {W : R → (ι → X) → Y → ℝ}
    (hWm : ∀ j, Measurable (Function.uncurry (W j)))
    (hWJ : ∀ j ρ ρ' x, (∀ i ∈ J j, ρ i = ρ' i) → W j ρ x = W j ρ' x) {S : R → ℝ}
    (hWS : ∀ j ρ x, |W j ρ x| ≤ S j) {s : Y → ℝ} (hs : Measurable s) (hs1 : ∀ x, |s x| ≤ 1) :
    ∫ ω, |(∫ ρ, (∫ x, s x * exp (∑ j, W j ρ x) ∂η') ∂(Measure.pi fun _ : ι => η).tilted
            (dilutedEnergy p θ (fun I => (ω I).1) (fun I => (ω I).2))) /
          (∫ ρ, (∫ x, exp (∑ j, W j ρ x) ∂η') ∂(Measure.pi fun _ : ι => η).tilted
            (dilutedEnergy p θ (fun I => (ω I).1) (fun I => (ω I).2))) -
        (∫ τ : ι → ι → X, (∫ x, s x * exp (∑ j, W j (fun k => τ k k) x) ∂η')
            ∂Measure.pi fun _ : ι => (Measure.pi fun _ : ι => η).tilted
              (dilutedEnergy p θ (fun I => (ω I).1) (fun I => (ω I).2))) /
          (∫ τ : ι → ι → X, (∫ x, exp (∑ j, W j (fun k => τ k k) x) ∂η')
            ∂Measure.pi fun _ : ι => (Measure.pi fun _ : ι => η).tilted
              (dilutedEnergy p θ (fun I => (ω I).1) (fun I => (ω I).2)))|
      ∂dilutedDisorder ι p ν lam ≤
      2 * ((∑ j, (J j).card) * B + B') / N * ∑ j, (J j).card * (exp (2 * S j) - 1) := by
  have hAm : Measurable fun q : (ι → X) × Y => s q.2 * exp (∑ j, W j q.1 q.2) :=
    (hs.comp measurable_snd).mul (measurable_exp.comp (Finset.measurable_sum _ fun j _ => hWm j))
  have hAi (ρ) : Integrable (fun x => exp (∑ j, W j ρ x)) η' :=
    integrable_exp_sum_of_abs_le (fun j => (hWm j).comp measurable_prodMk_left) fun j => hWS j ρ
  have key := ((dilutedPropertyC_iff_dilutedBanachPropertyC_real.1
    h).integral_norm_gibbs_ratio_sub_diag_le_of_exp_sum h hθm hθ hN lam hlam hJ hWm hWJ hWS
    (f' := fun ρ => ∫ x, s x * exp (∑ j, W j ρ x) ∂η')
    hAm.stronglyMeasurable.integral_prod_right'
    (fun ρ => norm_integral_le_of_norm_le (hAi ρ) (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (exp_pos _)]
      exact mul_le_of_le_one_left (exp_pos _).le (hs1 x)))
    fun ρ ρ' D hD => abs_integral_mul_sub_integral_mul_le_of_abs_sub_le hs.aestronglyMeasurable hs1
      (hAi ρ) (hAi ρ') hD).2
  simpa only [smul_eq_mul, Real.norm_eq_abs, inv_mul_eq_div] using key

/-- **The arithmetic of the product approximation.** For `r` blocks of `m` sites and `0 ≤ K₀`,
`2 (r m K₀ + K₀) / N ∑_j m (e^{2 S_j} - 1) ≤ 8 r m² K₀ / N ∑_j e^{2 S_j}`. -/
theorem two_mul_card_mul_sum_exp_sub_one_le {R : Type*} [Fintype R] (m : ℕ) {S : R → ℝ}
    (hS0 : ∀ j, 0 ≤ S j) {K₀ N : ℝ} (hK₀ : 0 ≤ K₀) (hN : 0 < N) :
    2 * ((Fintype.card R : ℝ) * m * K₀ + K₀) / N * ∑ j, (m : ℝ) * (exp (2 * S j) - 1) ≤
      8 * Fintype.card R * (m : ℝ) ^ 2 * K₀ / N * ∑ j, exp (2 * S j) := by
  set r : ℝ := (Fintype.card R : ℝ)
  set m' : ℝ := (m : ℝ)
  have hm : 0 ≤ m' := Nat.cast_nonneg _
  have hT : ∀ j, 0 ≤ exp (2 * S j) - 1 := fun j => by
    linarith [one_le_exp (by linarith [hS0 j] : 0 ≤ 2 * S j)]
  rw [← mul_sum]
  set T' := ∑ j, (exp (2 * S j) - 1) with hTdef
  set U := ∑ j, exp (2 * S j)
  have hT0 : 0 ≤ T' := sum_nonneg fun j _ => hT j
  have hTU : T' ≤ U := sum_le_sum fun j _ => by linarith
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div]
  refine div_le_div_of_nonneg_right ?_ hN.le
  rcases Nat.eq_zero_or_pos (Fintype.card R * m) with h0 | hpos
  · rcases Nat.mul_eq_zero.1 h0 with hR | hp1
    · have hR' : IsEmpty R := Fintype.card_eq_zero_iff.1 hR
      have : T' = 0 := by simp [hTdef]
      have hr0 : r = 0 := by simp [r]
      rw [this, hr0]; simp
    · have : m' = 0 := by simp [m', hp1]
      rw [this]; simp
  · have hk : 1 ≤ r * m' := by
      have : (1 : ℝ) ≤ ((Fintype.card R * m : ℕ) : ℝ) := by exact_mod_cast hpos
      simpa [r, m'] using this
    have hA : r * m' * K₀ + K₀ ≤ 2 * (r * m' * K₀) := by nlinarith
    have h1 : 2 * (r * m' * K₀ + K₀) * (m' * T') ≤ 2 * (2 * (r * m' * K₀)) * (m' * T') :=
      mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg hm hT0)
    have h2 : 2 * (2 * (r * m' * K₀)) * (m' * T') ≤ 2 * (2 * (r * m' * K₀)) * (m' * U) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hTU hm) (by positivity)
    have h3 : 0 ≤ r * m' * K₀ * (m' * U) := by positivity
    nlinarith

/-- **Proposition 6.2.7** (Talagrand (6.43)). If Property `C(N, γ₀, K₀, K₀)` holds for the cavity
system of `N` sites (the book's `N - 1`), then for `r` pairwise disjoint sets `J j` of `p - 1`
sites,
`E₋ |⟨Av σ_N ℰ⟩₋ / ⟨Av ℰ⟩₋ - ⟨Av σ_N ℰ⟩_• / ⟨Av ℰ⟩_•| ≤ 8 r (p - 1)² K₀ / N ∑_j exp (2 S_j)`,
with `⟨·⟩_•` the average (6.42) over `N` replicas. The constant `8` is the book's; the proof gives
`2 (r (p - 1) + 1) (p - 1) K₀ / N ∑_j (e^{2 S_j} - 1)`. -/
theorem DilutedPropertyC.integral_abs_gibbs_ratio_sub_diag_le_of_card_eq {p : ℕ}
    {θ : T → (Fin p → X) → ℝ} {ν : Measure T} [IsProbabilityMeasure ν] {η : Measure X}
    [IsProbabilityMeasure η] {Y : Type*} [MeasurableSpace Y] {η' : Measure Y}
    [IsProbabilityMeasure η'] {N : ℕ} {γ₀ K₀ : ℝ} (hK₀ : 0 ≤ K₀)
    (h : DilutedPropertyC.{u, u} p θ ν η N γ₀ K₀ K₀)
    (hθm : Measurable (Function.uncurry θ)) {Sθ : T → ℝ} (hθ : ∀ t x, |θ t x| ≤ Sθ t)
    {ι : Type u} [Fintype ι] [LinearOrder ι] [Nonempty ι] (hN : Fintype.card ι = N) (lam : ℝ≥0)
    (hlam : (lam : ℝ) * (N - 1).choose (p - 1) ≤ γ₀) {R : Type v} [Fintype R] {J : R → Finset ι}
    (hJ : Pairwise (Function.onFun Disjoint J)) (hJc : ∀ j, (J j).card = p - 1)
    {W : R → (ι → X) → Y → ℝ} (hWm : ∀ j, Measurable (Function.uncurry (W j)))
    (hWJ : ∀ j ρ ρ' x, (∀ i ∈ J j, ρ i = ρ' i) → W j ρ x = W j ρ' x) {S : R → ℝ}
    (hWS : ∀ j ρ x, |W j ρ x| ≤ S j) {s : Y → ℝ} (hs : Measurable s) (hs1 : ∀ x, |s x| ≤ 1) :
    ∫ ω, |(∫ ρ, (∫ x, s x * exp (∑ j, W j ρ x) ∂η') ∂(Measure.pi fun _ : ι => η).tilted
            (dilutedEnergy p θ (fun I => (ω I).1) (fun I => (ω I).2))) /
          (∫ ρ, (∫ x, exp (∑ j, W j ρ x) ∂η') ∂(Measure.pi fun _ : ι => η).tilted
            (dilutedEnergy p θ (fun I => (ω I).1) (fun I => (ω I).2))) -
        (∫ τ : ι → ι → X, (∫ x, s x * exp (∑ j, W j (fun k => τ k k) x) ∂η')
            ∂Measure.pi fun _ : ι => (Measure.pi fun _ : ι => η).tilted
              (dilutedEnergy p θ (fun I => (ω I).1) (fun I => (ω I).2))) /
          (∫ τ : ι → ι → X, (∫ x, exp (∑ j, W j (fun k => τ k k) x) ∂η')
            ∂Measure.pi fun _ : ι => (Measure.pi fun _ : ι => η).tilted
              (dilutedEnergy p θ (fun I => (ω I).1) (fun I => (ω I).2)))|
      ∂dilutedDisorder ι p ν lam ≤
      8 * Fintype.card R * (p - 1 : ℕ) ^ 2 * K₀ / N * ∑ j, exp (2 * S j) := by
  refine (h.integral_abs_gibbs_ratio_sub_diag_le_of_exp_sum hθm hθ hN lam hlam hJ hWm hWJ hWS hs
    hs1).trans ?_
  simp only [hJc, sum_const, card_univ, nsmul_eq_mul]
  have hNpos : (0 : ℝ) < N := by
    rw [← hN]; exact_mod_cast Fintype.card_pos
  obtain ⟨x₀⟩ := nonempty_of_isProbabilityMeasure η
  obtain ⟨y₀⟩ := nonempty_of_isProbabilityMeasure η'
  have hS0 : ∀ j, 0 ≤ S j := fun j => (abs_nonneg _).trans (hWS j (fun _ => x₀) y₀)
  have := two_mul_card_mul_sum_exp_sub_one_le (R := R) (p - 1) hS0 hK₀ hNpos
  convert this using 3
  push_cast
  ring

/-- **Proposition 6.2.7 (6.43), unconditional.** Under the high-temperature condition (6.10)
`16 γ₀ p E S e^{4S} ≤ 1` on the random function `θ`, the estimate (6.43) holds with
`K₀ = max 1 (4 p γ₀ (p (1 + γ₀) + 1))` of Theorem 6.2.2, for every system of `N` sites with rate
`γ ≤ γ₀`. -/
theorem exists_integral_abs_gibbs_ratio_sub_diag_le (p : ℕ) (γ₀ : ℝ) :
    ∃ K₀ : ℝ, ∀ {X : Type w₁} {Y : Type w₃} {T : Type w₂} [MeasurableSpace X] [MeasurableSpace Y]
      [MeasurableSpace T]
      {θ : T → (Fin p → X) → ℝ}, Measurable (Function.uncurry θ) → ∀ {Sθ : T → ℝ},
      Measurable Sθ → (∀ t x, |θ t x| ≤ Sθ t) → ∀ (ν : Measure T) [IsProbabilityMeasure ν],
      Integrable (fun t => Sθ t * exp (4 * Sθ t)) ν → ∀ (η : Measure X) [IsProbabilityMeasure η]
        (η' : Measure Y) [IsProbabilityMeasure η'],
      16 * γ₀ * p * ∫ t, Sθ t * exp (4 * Sθ t) ∂ν ≤ 1 →
      ∀ {ι : Type u} [Fintype ι] [LinearOrder ι] [Nonempty ι] (lam : ℝ≥0),
        (lam : ℝ) * ((Fintype.card ι : ℕ) - 1).choose (p - 1) ≤ γ₀ →
      ∀ {R : Type v} [Fintype R] {J : R → Finset ι}, Pairwise (Function.onFun Disjoint J) →
        (∀ j, (J j).card = p - 1) → ∀ {W : R → (ι → X) → Y → ℝ},
        (∀ j, Measurable (Function.uncurry (W j))) →
        (∀ j ρ ρ' x, (∀ i ∈ J j, ρ i = ρ' i) → W j ρ x = W j ρ' x) → ∀ {S : R → ℝ},
        (∀ j ρ x, |W j ρ x| ≤ S j) → ∀ {s : Y → ℝ}, Measurable s → (∀ x, |s x| ≤ 1) →
        ∫ ω, |(∫ ρ, (∫ x, s x * exp (∑ j, W j ρ x) ∂η') ∂(Measure.pi fun _ : ι => η).tilted
                (dilutedEnergy p θ (fun I => (ω I).1) (fun I => (ω I).2))) /
              (∫ ρ, (∫ x, exp (∑ j, W j ρ x) ∂η') ∂(Measure.pi fun _ : ι => η).tilted
                (dilutedEnergy p θ (fun I => (ω I).1) (fun I => (ω I).2))) -
            (∫ τ : ι → ι → X, (∫ x, s x * exp (∑ j, W j (fun k => τ k k) x) ∂η')
                ∂Measure.pi fun _ : ι => (Measure.pi fun _ : ι => η).tilted
                  (dilutedEnergy p θ (fun I => (ω I).1) (fun I => (ω I).2))) /
              (∫ τ : ι → ι → X, (∫ x, exp (∑ j, W j (fun k => τ k k) x) ∂η')
                ∂Measure.pi fun _ : ι => (Measure.pi fun _ : ι => η).tilted
                  (dilutedEnergy p θ (fun I => (ω I).1) (fun I => (ω I).2)))|
          ∂dilutedDisorder ι p ν lam ≤
          8 * Fintype.card R * (p - 1 : ℕ) ^ 2 * K₀ / Fintype.card ι * ∑ j, exp (2 * S j) :=
  ⟨max 1 (4 * p * γ₀ * (p * (1 + γ₀) + 1)),
    fun hθm _ hSm hθ ν _ hU η _ _ _ h610 _ _ _ _ lam hlam _ _ _ hJ hJc _ hWm hWJ _ hWS _ hs hs1 =>
      (dilutedPropertyC_of_sixteen_mul_le_one p hθm hSm hθ ν hU η h610
        (Fintype.card _)).integral_abs_gibbs_ratio_sub_diag_le_of_card_eq (le_max_of_le_left
          zero_le_one) hθm hθ rfl lam hlam hJ hJc hWm hWJ hWS hs hs1⟩

/-- **Proposition 6.2.7 (6.43) for Ising spins.** On `ℤˣ` with the uniform probability measure
(`Av` is the average over `σ_N = ±1`), the functions `W_j` of the book are automatically
measurable (a function on a finite set), so only the measurability of `θ` and the integrability
of `S e^{4S}` remain. The observable `s` is `σ_N ↦ σ_N`. -/
theorem exists_integral_abs_gibbs_ratio_sub_diag_le_units (p : ℕ) (γ₀ : ℝ) :
    ∃ K₀ : ℝ, ∀ {T : Type w₂} [MeasurableSpace T] {θ : T → (Fin p → ℤˣ) → ℝ},
      Measurable (Function.uncurry θ) → ∀ {Sθ : T → ℝ},
      Measurable Sθ → (∀ t x, |θ t x| ≤ Sθ t) → ∀ (ν : Measure T) [IsProbabilityMeasure ν],
      Integrable (fun t => Sθ t * exp (4 * Sθ t)) ν →
      16 * γ₀ * p * ∫ t, Sθ t * exp (4 * Sθ t) ∂ν ≤ 1 →
      ∀ {ι : Type u} [Fintype ι] [LinearOrder ι] [Nonempty ι] (lam : ℝ≥0),
        (lam : ℝ) * ((Fintype.card ι : ℕ) - 1).choose (p - 1) ≤ γ₀ →
      ∀ {R : Type v} [Fintype R] {J : R → Finset ι}, Pairwise (Function.onFun Disjoint J) →
        (∀ j, (J j).card = p - 1) → ∀ {W : R → (ι → ℤˣ) → ℤˣ → ℝ},
        (∀ j ρ ρ' x, (∀ i ∈ J j, ρ i = ρ' i) → W j ρ x = W j ρ' x) → ∀ {S : R → ℝ},
        (∀ j ρ x, |W j ρ x| ≤ S j) →
        ∫ ω, |(∫ ρ, (∫ x, ((x : ℤ) : ℝ) * exp (∑ j, W j ρ x)
                ∂uniformOn (Set.univ : Set ℤˣ)) ∂(Measure.pi fun _ : ι =>
                  uniformOn (Set.univ : Set ℤˣ)).tilted
                (dilutedEnergy p θ (fun I => (ω I).1) (fun I => (ω I).2))) /
              (∫ ρ, (∫ x, exp (∑ j, W j ρ x) ∂uniformOn (Set.univ : Set ℤˣ))
                ∂(Measure.pi fun _ : ι => uniformOn (Set.univ : Set ℤˣ)).tilted
                (dilutedEnergy p θ (fun I => (ω I).1) (fun I => (ω I).2))) -
            (∫ τ : ι → ι → ℤˣ, (∫ x, ((x : ℤ) : ℝ) * exp (∑ j, W j (fun k => τ k k) x)
                ∂uniformOn (Set.univ : Set ℤˣ))
                ∂Measure.pi fun _ : ι => (Measure.pi fun _ : ι =>
                  uniformOn (Set.univ : Set ℤˣ)).tilted
                  (dilutedEnergy p θ (fun I => (ω I).1) (fun I => (ω I).2))) /
              (∫ τ : ι → ι → ℤˣ, (∫ x, exp (∑ j, W j (fun k => τ k k) x)
                ∂uniformOn (Set.univ : Set ℤˣ))
                ∂Measure.pi fun _ : ι => (Measure.pi fun _ : ι =>
                  uniformOn (Set.univ : Set ℤˣ)).tilted
                  (dilutedEnergy p θ (fun I => (ω I).1) (fun I => (ω I).2)))|
          ∂dilutedDisorder ι p ν lam ≤
          8 * Fintype.card R * (p - 1 : ℕ) ^ 2 * K₀ / Fintype.card ι * ∑ j, exp (2 * S j) := by
  obtain ⟨K₀, hK₀⟩ := exists_integral_abs_gibbs_ratio_sub_diag_le.{u, v, 0, w₂, 0} p γ₀
  refine ⟨K₀, fun hθm _ hSm hθ ν _ hU h610 _ _ _ _ lam hlam _ _ _ hJ hJc _ hWJ _ hWS => ?_⟩
  exact hK₀ hθm hSm hθ ν hU (uniformOn (Set.univ : Set ℤˣ)) (uniformOn (Set.univ : Set ℤˣ))
    h610 lam hlam hJ hJc
    (fun j => measurable_of_countable _) hWJ hWS (measurable_of_countable _)
    Int.abs_units_cast_le_one

/-- **Lemma 6.6.6** (Talagrand (6.156)), for a general spin space. The cavity system has the sites
`ι` (spins in `X`, law `η`), the removed spins live in `Y` with law `η'` (the book: `Y = ℝ^k`, `η' =
η^{⊗ k}`), the sets `J j ⊆ ι` are pairwise disjoint, `W j (ρ, x)` depends on `ρ` only through `ρ|_{J
j}` and is bounded by `S j`. Put `ℰ(ρ, x) = exp ∑_j W j (ρ, x)` and `f ρ = Av ℰ(ρ, ·)`. Then `E₋ Av
|⟨ℰ⟩₋ / ⟨Av ℰ⟩₋ - ⟨ℰ⟩_• / ⟨Av ℰ⟩_•| ≤ 2 (k B + B*) / N ∑_j |J j| (e^{2 S_j} - 1)`, `k = ∑_j |J j|`,
if Property `C` holds with constants `B, B*` for `ℝ` and for the Banach space `L¹(η')`: the
`L¹(η')`-valued observable `f' ρ = [ℰ(ρ, ·)]` has `‖f' ρ‖ = f ρ`, so it is Proposition 6.2.7 for `E
= L¹(η')`, and the `L¹` norm of the Gibbs average dominates `Av |·|`
(`integral_abs_sub_integral_le_norm_sub_integral_toL1`). The printed constant of (6.156) has an
undefined `k` (blueprint remark `rem:sg-tal:continuous-errata-6156`); `L¹(η')` must be separable. -/
theorem DilutedBanachPropertyC.integral_integral_abs_gibbs_ratio_sub_diag_le_of_exp_sum {p : ℕ}
    {θ : T → (Fin p → X) → ℝ} {ν : Measure T} [IsProbabilityMeasure ν] {η : Measure X}
    [IsProbabilityMeasure η] {Y : Type w₁} [MeasurableSpace Y] {η' : Measure Y}
    [IsProbabilityMeasure η'] [TopologicalSpace.SeparableSpace (Lp ℝ 1 η')] {N : ℕ}
    {γ₀ B B' : ℝ} (h : DilutedBanachPropertyC.{u, u, w₁} (Lp ℝ 1 η') p θ ν η N γ₀ B B')
    (hr : DilutedPropertyC.{u, u} p θ ν η N γ₀ B B')
    (hθm : Measurable (Function.uncurry θ)) {Sθ : T → ℝ} (hθ : ∀ t x, |θ t x| ≤ Sθ t)
    {ι : Type u} [Fintype ι] [LinearOrder ι] [Nonempty ι] (hN : Fintype.card ι = N) (lam : ℝ≥0)
    (hlam : (lam : ℝ) * (N - 1).choose (p - 1) ≤ γ₀) {R : Type v} [Fintype R] {J : R → Finset ι}
    (hJ : Pairwise (Function.onFun Disjoint J)) {W : R → (ι → X) → Y → ℝ}
    (hWm : ∀ j, Measurable (Function.uncurry (W j)))
    (hWJ : ∀ j ρ ρ' x, (∀ i ∈ J j, ρ i = ρ' i) → W j ρ x = W j ρ' x) {S : R → ℝ}
    (hWS : ∀ j ρ x, |W j ρ x| ≤ S j) :
    ∫ ω, ∫ x, |(∫ ρ, exp (∑ j, W j ρ x) ∂(Measure.pi fun _ : ι => η).tilted
            (dilutedEnergy p θ (fun I => (ω I).1) (fun I => (ω I).2))) /
          (∫ ρ, (∫ x, exp (∑ j, W j ρ x) ∂η') ∂(Measure.pi fun _ : ι => η).tilted
            (dilutedEnergy p θ (fun I => (ω I).1) (fun I => (ω I).2))) -
        (∫ τ : ι → ι → X, exp (∑ j, W j (fun k => τ k k) x)
            ∂Measure.pi fun _ : ι => (Measure.pi fun _ : ι => η).tilted
              (dilutedEnergy p θ (fun I => (ω I).1) (fun I => (ω I).2))) /
          (∫ τ : ι → ι → X, (∫ x, exp (∑ j, W j (fun k => τ k k) x) ∂η')
            ∂Measure.pi fun _ : ι => (Measure.pi fun _ : ι => η).tilted
              (dilutedEnergy p θ (fun I => (ω I).1) (fun I => (ω I).2)))| ∂η'
      ∂dilutedDisorder ι p ν lam ≤
      2 * ((∑ j, (J j).card) * B + B') / N * ∑ j, (J j).card * (exp (2 * S j) - 1) := by
  have hAm : Measurable fun q : (ι → X) × Y => exp (∑ j, W j q.1 q.2) :=
    measurable_exp.comp (Finset.measurable_sum _ fun j _ => hWm j)
  have hAb (ρ x) : |exp (∑ j, W j ρ x)| ≤ exp (∑ j, S j) := by
    rw [abs_of_pos (exp_pos _)]
    exact exp_le_exp.2 (sum_le_sum fun j _ => (le_abs_self _).trans (hWS j ρ x))
  have hAi (ρ) : Integrable (fun x => exp (∑ j, W j ρ x)) η' :=
    integrable_exp_sum_of_abs_le (fun j => (hWm j).comp measurable_prodMk_left) fun j => hWS j ρ
  have hf'm : StronglyMeasurable fun ρ => (hAi ρ).toL1 fun x => exp (∑ j, W j ρ x) :=
    stronglyMeasurable_toL1_section (F := fun q : (ι → X) × Y => exp (∑ j, W j q.1 q.2)) hAm hAi
  -- Proposition 6.2.7 for the `L¹`-valued observable `ρ ↦ [ℰ(ρ, ·)]`
  obtain ⟨hint, hbound⟩ := h.integral_norm_gibbs_ratio_sub_diag_le_of_exp_sum hr hθm hθ hN lam hlam
    hJ hWm hWJ hWS hf'm
    (fun ρ => by
      rw [L1.norm_of_fun_eq_integral_norm]
      exact (integral_congr_ae (ae_of_all _ fun x => Real.norm_of_nonneg (exp_pos _).le)).le)
    (fun ρ ρ' D hD => by
      rw [← Integrable.toL1_sub _ _ (hAi ρ) (hAi ρ'), L1.norm_of_fun_eq_integral_norm,
        ← integral_const_mul]
      exact integral_mono ((hAi ρ).sub (hAi ρ')).norm ((hAi ρ).const_mul _) hD)
  refine (integral_mono_of_nonneg (ae_of_all _ fun ω => integral_nonneg fun x => abs_nonneg _) hint
    (ae_of_all _ fun ω => ?_)).trans hbound
  -- the duality bound for a fixed disorder
  have := isProbabilityMeasure_tilted_dilutedEnergy_of_le (fun t => hθm.comp measurable_prodMk_left)
    (fun t x => le_of_abs_le (hθ t x)) η (fun I => (ω I).1) (fun I => (ω I).2)
  simpa only [div_eq_inv_mul] using
    integral_abs_sub_integral_comp_le_norm_sub_integral_toL1 (g := fun (τ : ι → ι → X) j => τ j j)
      (by fun_prop) (F := fun ρ x => exp (∑ j, W j ρ x)) hAm hAb hAi hf'm _ _

end SpinGlasses
