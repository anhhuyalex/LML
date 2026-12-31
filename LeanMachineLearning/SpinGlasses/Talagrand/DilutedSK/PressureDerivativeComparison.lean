/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.ClauseMagnetizationComparison
public import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.ReplicaSymmetricPressure
import LeanMachineLearning.ForMathlib.Probability.Gibbs.TiltedUniformPi
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.LogIntegral.LogIntegralBounds
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Moment.MulExpMoment
import LeanMachineLearning.ForMathlib.Data.Finset.SumBound
public import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.PropertyC
public import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.ReplicaSymmetricCost
import LeanMachineLearning.ForMathlib.Algebra.BigOperators.HypercubeAverageLipschitz
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.LogRatio
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Units
import LeanMachineLearning.ForMathlib.Probability.Gibbs.FreshFactorProduct
import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.FranzLeoneBound
import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.PureStateTheorem

/-!
# Lemma 6.4.12: the derivative of the free energy against the replica-symmetric pressure term

The derivative `p_N'(γ)` (Lemma 6.4.11, `hasDerivAt_dilutedPressure`) is within `K / N` of
`(1 / p) E log ⟨exp θ(σ_1, …, σ_p)⟩_X`, with `X` i.i.d. of law `μ_γ`, given Theorem 6.4.1 for `p`
sites (`hcost`) and Property `C` (Theorem 6.2.2): for each clause and each parameter `x` the Gibbs
average of `exp θ_x` on the clause is compared with its value for independent spins of means
`μ_γ` (`ClauseMagnetizationComparison`), and the bound is integrated against `ν`.
-/

@[expose] public section

open TauCeti

open Finset MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal

namespace SpinGlasses

variable {T : Type*} [MeasurableSpace T] {q : ℕ} {ι : Type} [Fintype ι] [LinearOrder ι]

/-- **The mean of `log ⟨exp θ_x⟩_y` over `y ~ μ^{⊗p}` is an integrable function of the mark `x`**
(for a law `μ` concentrated on `[-1, 1]`, it is bounded by `S_θ(x)`). -/
theorem integrable_integral_log_average_hypercube {θ : T → (Fin (q + 1) → ℤˣ) → ℝ}
    {ν : Measure T} (hθm' : ∀ s, Measurable fun x => θ x s) {Sθ : T → ℝ}
    (hθ : ∀ t x, |θ t x| ≤ Sθ t) (hSint : Integrable Sθ ν) {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (hμ : μ (Set.Icc (-1 : ℝ) 1) = 1) :
    Integrable (fun x => ∫ y : Fin (q + 1) → ℝ, log (∑ s : Fin (q + 1) → ℤˣ,
      (∏ ℓ, (1 + y ℓ * ((s ℓ : ℤ) : ℝ)) / 2) * exp (θ x s))
        ∂Measure.pi (fun _ : Fin (q + 1) => μ)) ν := by
  have hbox : ∀ᵐ y ∂(Measure.pi fun _ : Fin (q + 1) => μ), ∀ ℓ, |y ℓ| ≤ 1 := by
    rw [ae_all_iff]
    intro i
    have : ∀ᵐ x ∂μ, |x| ≤ 1 :=
      (ae_iff.2 ((prob_compl_eq_zero_iff measurableSet_Icc).2 hμ)).mono fun x hx => abs_le.2 hx
    exact (measurePreserving_eval (fun _ : Fin (q + 1) => μ) i).quasiMeasurePreserving.ae
      (p := fun x : ℝ => |x| ≤ 1) this
  set Gj : (Fin (q + 1) → ℝ) × T → ℝ := fun z => log (∑ s : Fin (q + 1) → ℤˣ,
    (∏ ℓ, (1 + z.1 ℓ * ((s ℓ : ℤ) : ℝ)) / 2) * exp (θ z.2 s)) with hGj
  have hGjm : Measurable Gj := by
    refine Real.measurable_log.comp (Finset.measurable_sum _ fun s _ => ?_)
    exact (Finset.measurable_prod _ fun ℓ _ => (measurable_const.add
      (((measurable_pi_apply ℓ).comp measurable_fst).mul measurable_const)).div_const _).mul
      (Real.measurable_exp.comp ((hθm' s).comp measurable_snd))
  set B : T → ℝ := fun x => ∫ y : Fin (q + 1) → ℝ, log (∑ s : Fin (q + 1) → ℤˣ,
    (∏ ℓ, (1 + y ℓ * ((s ℓ : ℤ) : ℝ)) / 2) * exp (θ x s))
      ∂Measure.pi (fun _ : Fin (q + 1) => μ) with hB
  have hBm : Measurable B := (hGjm.stronglyMeasurable.integral_prod_left').measurable
  have hBb : ∀ x, |B x| ≤ Sθ x := fun x => by
    have := norm_integral_le_of_norm_le_const (μ := Measure.pi fun _ : Fin (q + 1) => μ)
      (f := fun y => Gj (y, x)) (C := Sθ x) (hbox.mono fun y hy => by
        rw [Real.norm_eq_abs]
        obtain ⟨h1, h2⟩ := sum_prod_mul_mem_Icc (x := y) hy (g := fun s => exp (θ x s))
          (m := exp (-Sθ x)) (M := exp (Sθ x))
          (fun s => Real.exp_le_exp.2 (by linarith [(abs_le.1 (hθ x s)).1]))
          (fun s => Real.exp_le_exp.2 (by linarith [(abs_le.1 (hθ x s)).2]))
        exact Real.abs_log_le_of_exp_neg_le_of_le_exp h1 h2)
    simpa [Real.norm_eq_abs] using this
  exact Integrable.mono' hSint hBm.aestronglyMeasurable
    (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hBb x)

/-- **(6.113) for one clause, integrated over the mark.** Under Property `C(N, γ₀, K₀, K₀)` and a
bound `c₀` for the `ℓ¹` transport cost of the magnetizations on every set of `p = q + 1` sites,
`|E_ω ∫ log ⟨exp θ_x(σ_I)⟩ dν(x) - ∫ ∫ log ⟨exp θ_x⟩_y dμ^{⊗p}(y) dν(x)|
  ≤ (2 p (p + 1) K₀ / N + 2 c₀) ∫ e^{2 S_θ} dν`. -/
theorem abs_integral_integral_log_clause_sub_le [Nonempty ι] {θ : T → (Fin (q + 1) → ℤˣ) → ℝ}
    {ν : Measure T} [IsProbabilityMeasure ν] {N : ℕ} {γ₀ K₀ : ℝ}
    (h : DilutedPropertyC.{0, 0} (q + 1) θ ν (uniformOn (Set.univ : Set ℤˣ)) N γ₀ K₀ K₀)
    (hθm : Measurable (Function.uncurry θ)) {Sθ : T → ℝ} (hθ : ∀ t x, |θ t x| ≤ Sθ t)
    (hSm : Measurable Sθ) (hE : Integrable (fun t => exp (2 * Sθ t)) ν)
    (hN : Fintype.card ι = N) (lam : ℝ≥0) (hlam : (lam : ℝ) * (N - 1).choose q ≤ γ₀)
    (I : {I : Finset ι // I.card = q + 1}) {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : μ (Set.Icc (-1 : ℝ) 1) = 1) {c₀ : ℝ}
    (hc : ∀ e : Fin (q + 1) ↪ ι,
      (transportCost (fun z : (ι → ℝ) × (ι → ℝ) => ∑ i ∈ Finset.univ.map e, edist (z.1 i) (z.2 i))
        (magnetizationLaw q (ι := ι) θ ν lam) (Measure.pi fun _ : ι => μ)).toReal ≤ c₀) :
    |∫ ω, ∫ x, log (∑ σ : ι → ℤˣ,
          (exp (dilutedEnergy (q + 1) θ (fun I => (ω I).1) (fun I => (ω I).2) σ) /
            ∑ σ', exp (dilutedEnergy (q + 1) θ (fun I => (ω I).1) (fun I => (ω I).2) σ')) *
          exp (θ x (σ ∘ I.val.orderEmbOfFin I.property))) ∂ν
        ∂Measure.pi (fun _ : {I : Finset ι // I.card = q + 1} =>
          (poissonMeasure lam).prod (Measure.infinitePi fun _ : ℕ => ν)) -
      ∫ x, ∫ y : Fin (q + 1) → ℝ, log (∑ s : Fin (q + 1) → ℤˣ,
        (∏ ℓ, (1 + y ℓ * ((s ℓ : ℤ) : ℝ)) / 2) * exp (θ x s))
          ∂Measure.pi (fun _ : Fin (q + 1) => μ) ∂ν| ≤
      (2 * (q + 1) * (q + 2) * K₀ / N + 2 * c₀) * ∫ x, exp (2 * Sθ x) ∂ν := by
  set e : Fin (q + 1) ↪ ι := (I.val.orderEmbOfFin I.property).toEmbedding
  have hθm' : ∀ s, Measurable fun x => θ x s := fun s => hθm.comp measurable_prodMk_right
  have hS0 : ∀ x, 0 ≤ Sθ x := fun x => (abs_nonneg _).trans (hθ x fun _ => 1)
  have hSint : Integrable Sθ ν :=
    integrable_of_integrable_exp_mul hSm.aemeasurable (ae_of_all _ hS0) two_pos hE
  have hint := integrable_log_sum_gibbsWeight_mul_exp
    (P := Measure.pi fun _ : {I : Finset ι // I.card = q + 1} =>
      (poissonMeasure lam).prod (Measure.infinitePi fun _ : ℕ => ν))
    (measurable_dilutedEnergy_disorder (ι := ι) θ hθm')
    (ψ := fun x σ => θ x (σ ∘ e)) (fun σ => hθm' (σ ∘ e)) hSint fun x σ => hθ x _
  have hpt (x : T) := abs_integral_log_clause_gibbs_sub_le h hθm hθ hN lam hlam e
    (g := fun s => exp (θ x s)) (fun s => exp_le_exp.2 (neg_le_of_abs_le (hθ x s)))
    (fun s => exp_le_exp.2 (le_of_abs_le (hθ x s))) hμ (hc e)
  simp_rw [integral_tilted_pi_uniformOn_eq_sum] at hpt
  refine (congrArg abs ((congrArg (· - _) (integral_integral_swap hint)).trans
    (integral_sub hint.integral_prod_right
      (integrable_integral_log_average_hypercube hθm' hθ hSint hμ)).symm)).trans_le ?_
  rw [← integral_const_mul]
  exact abs_integral_le_integral_abs.trans (integral_mono_of_nonneg
    (ae_of_all _ fun _ => abs_nonneg _) (hE.const_mul _)
    (ae_of_all _ fun x => (hpt x).trans_eq (by ring)))

/-- **Lemma 6.4.12 (6.112), clause form, given Theorem 6.4.1 for `p` sites.** Under (6.62)
(`16 γ₀ p E S e^{4S} ≤ 1`), `γ ≤ γ₀`, a fixed point `μ` of `T_γ` on `[-1, 1]` and Theorem 6.4.1 for
`k = p` sites in the form `replicaSymmetricCost ≤ K₁ / N` (`hcost`, (6.65) with the constant of
(6.67)), the free energy `p_N` of the `N`-site system is differentiable at `γ` and
`|p_N'(γ) - (1/p) ∫ ∫ log ⟨exp θ_x⟩_y dμ^{⊗p}(y) dν(x)| ≤
 (2 p (p + 1) K₀ + 2 K₁) ∫ e^{2 S_θ} dν / (p N)`, with the `K₀` of Theorem 6.2.2. -/
theorem exists_hasDerivAt_dilutedPressure_sub_le {θ : T → (Fin (q + 1) → ℤˣ) → ℝ}
    {ν : Measure T} [IsProbabilityMeasure ν] (hθm : Measurable (Function.uncurry θ))
    {Sθ : T → ℝ} (hSm : Measurable Sθ) (hθ : ∀ t x, |θ t x| ≤ Sθ t)
    (hU : Integrable (fun t => Sθ t * exp (4 * Sθ t)) ν) {γ₀ : ℝ}
    (h610 : 16 * γ₀ * (q + 1 : ℕ) * ∫ t, Sθ t * exp (4 * Sθ t) ∂ν ≤ 1)
    (hqN : q + 1 ≤ Fintype.card ι) {γ : ℝ≥0} (hγ0 : 0 < γ) (hγ : (γ : ℝ) ≤ γ₀)
    {μ : Measure ℝ} [IsProbabilityMeasure μ] (hμ : μ (Set.Icc (-1 : ℝ) 1) = 1)
    (hfix : dilutedFieldOperator θ ν γ μ = μ) {K₁ : ℝ}
    (hcost : replicaSymmetricCost θ ν γ (Fintype.card ι) (q + 1) ≤ K₁ / Fintype.card ι) :
    ∃ d : ℝ, HasDerivAt (dilutedPressure ι (q + 1) θ ν) d γ ∧
      |d - ((q + 1 : ℕ) : ℝ)⁻¹ * ∫ x, ∫ y : Fin (q + 1) → ℝ, log (∑ s : Fin (q + 1) → ℤˣ,
          (∏ ℓ, (1 + y ℓ * ((s ℓ : ℤ) : ℝ)) / 2) * exp (θ x s))
            ∂Measure.pi (fun _ : Fin (q + 1) => μ) ∂ν| ≤
        ((q + 1 : ℕ) : ℝ)⁻¹ * ((2 * (q + 1) * (q + 2) *
          max 1 (4 * (q + 1 : ℕ) * γ₀ * ((q + 1 : ℕ) * (1 + γ₀) + 1)) + 2 * K₁) *
          ∫ x, exp (2 * Sθ x) ∂ν) / Fintype.card ι := by
  have hNpos : 0 < Fintype.card ι := by omega
  have : Nonempty ι := Fintype.card_pos_iff.1 hNpos
  have hθm' : ∀ s, Measurable fun x => θ x s := fun s => hθm.comp measurable_prodMk_right
  have hS0 : ∀ x, 0 ≤ Sθ x := fun x => (abs_nonneg _).trans (hθ x fun _ => 1)
  have hU2 : Integrable (fun t => Sθ t * exp (2 * Sθ t)) ν :=
    integrable_mul_exp_mul_of_le hSm.aemeasurable (ae_of_all _ hS0) (by norm_num) hU
  have hE : Integrable (fun t => exp (2 * Sθ t)) ν :=
    integrable_exp_mul_of_integrable_mul_exp hSm.aemeasurable (ae_of_all _ hS0) 2 hU2
  have hSint : Integrable Sθ ν :=
    integrable_of_integrable_mul_exp hSm.aemeasurable (ae_of_all _ hS0) zero_le_two hU2
  set C : ℝ := (((Fintype.card ι - 1).choose q : ℕ) : ℝ) with hC
  have hCpos : 0 < C := by
    rw [hC]; exact_mod_cast Nat.choose_pos (by omega)
  set lam : ℝ≥0 := ((γ : ℝ) / C).toNNReal with hlamdef
  have hlamC : (lam : ℝ) * C = γ := by
    rw [hlamdef, Real.coe_toNNReal _ (by positivity)]
    field_simp
  have hlam : (lam : ℝ) * (Fintype.card ι - 1).choose q = γ := hlamC
  have hlam' : (lam : ℝ) * (Fintype.card ι - 1).choose q ≤ γ₀ := hlam.trans_le hγ
  have hPC := dilutedPropertyC_of_sixteen_mul_le_one.{0, 0} (q + 1) hθm hSm hθ ν hU
    (uniformOn (Set.univ : Set ℤˣ)) h610 (Fintype.card ι)
  have hder := hasDerivAt_dilutedPressure (ι := ι) (θ := θ) (by omega) hqN ν Sθ hSint hθ hθm'
    (γ := (γ : ℝ)) (by exact_mod_cast hγ0)
  refine ⟨_, hder, ?_⟩
  have hc : ∀ e : Fin (q + 1) ↪ ι,
      (transportCost (fun z : (ι → ℝ) × (ι → ℝ) => ∑ i ∈ Finset.univ.map e, edist (z.1 i) (z.2 i))
        (magnetizationLaw q (ι := ι) θ ν lam) (Measure.pi fun _ : ι => μ)).toReal ≤
        K₁ / Fintype.card ι := fun e =>
    (toReal_transportCost_le_replicaSymmetricCost hθm rfl hlam
      (by simp : (Finset.univ.map e).card ≤ q + 1) hμ hfix).trans hcost
  have hcard : (Fintype.card {I : Finset ι // I.card = q + 1} : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.2 (by rw [Fintype.card_finset_len]; exact (Nat.choose_pos hqN).ne')
  have hsum := abs_sum_sub_card_mul_le_of_abs_sub_le _ _ _
    fun I : {I : Finset ι // I.card = q + 1} =>
      abs_integral_integral_log_clause_sub_le hPC hθm hθ hSm hE rfl lam hlam' I hμ (hc ·)
  have ha : 0 ≤ ((q + 1 : ℕ) : ℝ)⁻¹ * (Fintype.card {I : Finset ι // I.card = q + 1} : ℝ)⁻¹ := by
    positivity
  have e (x y : ℝ) : ((q + 1 : ℕ) : ℝ)⁻¹ * (Fintype.card {I : Finset ι // I.card = q + 1} : ℝ)⁻¹ *
      x - ((q + 1 : ℕ) : ℝ)⁻¹ * y = ((q + 1 : ℕ) : ℝ)⁻¹ *
        (Fintype.card {I : Finset ι // I.card = q + 1} : ℝ)⁻¹ *
          (x - Fintype.card {I : Finset ι // I.card = q + 1} * y) := by
    field_simp
  rw [e, abs_mul, abs_of_nonneg ha]
  refine (mul_le_mul_of_nonneg_left hsum ha).trans_eq ?_
  field_simp

end SpinGlasses
