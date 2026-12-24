/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.Function.LpMarginalDensity
public import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.CavityDensityProduct
public import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.GibbsAverageMeasurability
public import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.ContinuousSpinOperator
public import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.TransportCostMarginal

/-!
# The Gibbs densities of the spins and the cost `D(N, γ, k)` of Theorem 6.6.8

For continuous spins (a probability measure `η` on a spin space), the law of the spin `σ_i` under
the Gibbs measure of the diluted system has a density `Y_i` with respect to `η`, a probability
density in `L¹(η)` (`gibbsSiteDensity`, the marginal density of the Gibbs density `e^E / Z`). It is
measurable in the disorder (`measurable_gibbsSiteDensity`), and for a removed site `ℓ ∈ A` it is the
marginal of the density (6.154) of the removed spins
(`gibbsSiteDensity_eq_marginalDensity_cavityDensity`). `siteDensityLaw` is the law of the vector
`(Y_i)_i` and `continuousSpinCost γ N k` the supremum over all `N`-site systems of rate `γ`, all
sets of at most `k` sites and all fixed points `μ` of the operator `T_γ` of the `ℓ¹(L¹(η))`
transport cost between `(Y_i)_{i ∈ A}` and `μ^{⊗ A}` (Talagrand's (6.69) for continuous spins). As
for `replicaSymmetricCost` it is a supremum over all sets of at most `k` sites, so it is monotone
in `k` and no site exchangeability is needed to compare different sets.

## Main declarations

* `SpinGlasses.gibbsSiteDensity`, `SpinGlasses.gibbsSiteDensity_mem`,
  `SpinGlasses.map_tilted_dilutedEnergy_eq_withDensity`, `SpinGlasses.measurable_gibbsSiteDensity`.
* `SpinGlasses.siteDensityLaw`, `SpinGlasses.continuousSpinCost` and its basic properties.

## References

* [M. Talagrand, *Mean Field Models for Spin Glasses*, Vol. I, 2011], Section 6.6, (6.69), (6.154).
-/

@[expose] public section

open TauCeti

open Finset MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal

namespace SpinGlasses

variable {ι α T : Type*} [Fintype ι] [LinearOrder ι] [MeasurableSpace α]

/-- **The Gibbs density of one spin of the diluted model, as a class in `L¹(η)`** (Talagrand's
`Y_i`, Section 6.6): the density, with respect to the spin law `η`, of the law of `σ_i` under the
Gibbs measure `η^{⊗ ι} e^{E} / Z`. -/
noncomputable def gibbsSiteDensity (p : ℕ) (θ : T → (Fin p → α) → ℝ) (η : Measure α)
    (r : {I : Finset ι // I.card = p} → ℕ) (t : {I : Finset ι // I.card = p} → ℕ → T)
    (i : ι) : Lp ℝ 1 η :=
  marginalDensity η (fun σ : ι → α => exp (dilutedEnergy p θ r t σ) /
    ∫ σ', exp (dilutedEnergy p θ r t σ') ∂(Measure.pi fun _ : ι => η)) i

section Basic

variable {p : ℕ} {θ : T → (Fin p → α) → ℝ} {Sθ : T → ℝ} (η : Measure α) [IsProbabilityMeasure η]
  (r : {I : Finset ι // I.card = p} → ℕ) (t : {I : Finset ι // I.card = p} → ℕ → T)

/-- The Gibbs density `e^{E} / Z` is positive, bounded and measurable, hence integrable. -/
theorem integrable_gibbsDensity (hθm : ∀ t, Measurable (θ t)) (hθ : ∀ t x, θ t x ≤ Sθ t) :
    Integrable (fun σ : ι → α => exp (dilutedEnergy p θ r t σ) /
      ∫ σ', exp (dilutedEnergy p θ r t σ') ∂(Measure.pi fun _ : ι => η))
      (Measure.pi fun _ : ι => η) := by
  have hEm := measurable_dilutedEnergy p hθm r t
  refine Integrable.of_bound ((measurable_exp.comp hEm).div_const _).aestronglyMeasurable
    (exp (∑ I, ∑ k ∈ range (r I), Sθ (t I k)) /
      ∫ σ', exp (dilutedEnergy p θ r t σ') ∂(Measure.pi fun _ : ι => η))
    (ae_of_all _ fun σ => ?_)
  have hZ : 0 < ∫ σ', exp (dilutedEnergy p θ r t σ') ∂(Measure.pi fun _ : ι => η) :=
    integral_exp_pos_of_ae_le hEm.aemeasurable (ae_of_all _ fun σ =>
      dilutedEnergy_le_sum hθ r t σ)
  rw [Real.norm_eq_abs, abs_of_pos (div_pos (exp_pos _) hZ)]
  exact div_le_div_of_nonneg_right (exp_le_exp.2 (dilutedEnergy_le_sum hθ r t σ)) hZ.le

omit [IsProbabilityMeasure η] in
/-- The Gibbs density is nonnegative. -/
theorem gibbsDensity_nonneg (σ : ι → α) :
    0 ≤ exp (dilutedEnergy p θ r t σ) /
      ∫ σ', exp (dilutedEnergy p θ r t σ') ∂(Measure.pi fun _ : ι => η) :=
  div_nonneg (exp_pos _).le (integral_nonneg fun _ => (exp_pos _).le)

/-- The Gibbs density has integral one. -/
theorem integral_gibbsDensity (hθm : ∀ t, Measurable (θ t)) (hθ : ∀ t x, θ t x ≤ Sθ t) :
    ∫ σ, exp (dilutedEnergy p θ r t σ) /
      ∫ σ', exp (dilutedEnergy p θ r t σ') ∂(Measure.pi fun _ : ι => η)
      ∂(Measure.pi fun _ : ι => η) = 1 := by
  have hEm := measurable_dilutedEnergy p hθm r t
  have hZ : 0 < ∫ σ', exp (dilutedEnergy p θ r t σ') ∂(Measure.pi fun _ : ι => η) :=
    integral_exp_pos_of_ae_le hEm.aemeasurable (ae_of_all _ fun σ =>
      dilutedEnergy_le_sum hθ r t σ)
  rw [integral_div, div_self hZ.ne']

/-- **The Gibbs density of a spin is a probability density.** -/
theorem gibbsSiteDensity_mem (hθm : ∀ t, Measurable (θ t)) (hθ : ∀ t x, θ t x ≤ Sθ t) (i : ι) :
    0 ≤ᵐ[η] gibbsSiteDensity p θ η r t i ∧ ∫ y, gibbsSiteDensity p θ η r t i y ∂η = 1 :=
  ⟨marginalDensity_nonneg (integrable_gibbsDensity η r t hθm hθ) (gibbsDensity_nonneg η r t) i,
    integral_marginalDensity (integrable_gibbsDensity η r t hθm hθ)
      (integral_gibbsDensity η r t hθm hθ) i⟩

/-- **A test function against the Gibbs density of a spin.** -/
theorem integral_mul_gibbsSiteDensity (hθm : ∀ t, Measurable (θ t)) (hθ : ∀ t x, θ t x ≤ Sθ t)
    {g : α → ℝ} (hg : Measurable g) {M : ℝ} (hgM : ∀ y, |g y| ≤ M) (i : ι) :
    ∫ y, g y * gibbsSiteDensity p θ η r t i y ∂η =
      ∫ σ, g (σ i) ∂(Measure.pi fun _ : ι => η).tilted (dilutedEnergy p θ r t) := by
  rw [gibbsSiteDensity, integral_mul_marginalDensity (integrable_gibbsDensity η r t hθm hθ) hg hgM,
    integral_tilted]
  refine integral_congr_ae (ae_of_all _ fun σ => ?_)
  simp only [smul_eq_mul]
  ring

/-- **The law of one spin under the Gibbs measure has the density `gibbsSiteDensity`.** -/
theorem map_tilted_dilutedEnergy_eq_withDensity (hθm : ∀ t, Measurable (θ t))
    (hθ : ∀ t x, θ t x ≤ Sθ t) (i : ι) :
    ((Measure.pi fun _ : ι => η).tilted (dilutedEnergy p θ r t)).map (fun σ => σ i) =
      η.withDensity fun y => ENNReal.ofReal (gibbsSiteDensity p θ η r t i y) :=
  map_pi_withDensity_eval_eq_withDensity_marginalDensity (integrable_gibbsDensity η r t hθm hθ)
    (gibbsDensity_nonneg η r t) i

end Basic

section Measurability

variable {p : ℕ} {θ : T → (Fin p → α) → ℝ} {Sθ : T → ℝ} (η : Measure α) [IsProbabilityMeasure η]
  [MeasurableSpace T] [MeasurableSpace (Lp ℝ 1 η)] [BorelSpace (Lp ℝ 1 η)]
  [TopologicalSpace.SeparableSpace (Lp ℝ 1 η)]

/-- **The Gibbs densities of the spins are measurable in the disorder.** -/
theorem measurable_gibbsSiteDensity (hθm : Measurable (Function.uncurry θ))
    (hθ : ∀ t x, θ t x ≤ Sθ t) :
    Measurable fun ω : {I : Finset ι // I.card = p} → ℕ × (ℕ → T) => fun i : ι =>
      gibbsSiteDensity p θ η (fun I => (ω I).1) (fun I => (ω I).2) i := by
  have hθm' : ∀ t, Measurable (θ t) := fun t => hθm.comp measurable_prodMk_left
  refine measurable_pi_iff.2 fun i => ?_
  set Ω := {I : Finset ι // I.card = p} → ℕ × (ℕ → T)
  have hE : Measurable fun z : Ω × (ι → α) => dilutedEnergy p θ
      (fun I => (z.1 I).1) (fun I => (z.1 I).2) z.2 := measurable_dilutedEnergy_prod_disorder hθm
  have hZ : Measurable fun ω : Ω => ∫ σ', exp (dilutedEnergy p θ (fun I => (ω I).1)
      (fun I => (ω I).2) σ') ∂(Measure.pi fun _ : ι => η) := by
    simpa only [one_mul] using measurable_integral_mul_exp_dilutedEnergy_single p hθm
      (measurable_const (a := (1 : ℝ))) (Measure.pi fun _ : ι => η)
  obtain ⟨F, hF⟩ : ∃ F : Ω → (ι → α) → ℝ, ∀ ω σ, F ω σ = exp (dilutedEnergy p θ
      (fun I => (ω I).1) (fun I => (ω I).2) σ) / ∫ σ', exp (dilutedEnergy p θ
      (fun I => (ω I).1) (fun I => (ω I).2) σ') ∂(Measure.pi fun _ : ι => η) :=
    ⟨fun ω σ => _, fun _ _ => rfl⟩
  have hFm : Measurable fun z : Ω × (ι → α) => F z.1 z.2 := by
    simp only [hF]
    exact (measurable_exp.comp hE).div (hZ.comp measurable_fst)
  have hFi : ∀ ω, Integrable (F ω) (Measure.pi fun _ : ι => η) := fun ω => by
    have := integrable_gibbsDensity η (fun I => (ω I).1) (fun I => (ω I).2) hθm' hθ
    have hFω : F ω = fun σ => exp (dilutedEnergy p θ (fun I => (ω I).1)
        (fun I => (ω I).2) σ) / ∫ σ', exp (dilutedEnergy p θ (fun I => (ω I).1)
        (fun I => (ω I).2) σ') ∂(Measure.pi fun _ : ι => η) := funext (hF ω)
    rw [hFω]; exact this
  have key := measurable_marginalDensity (η := η) (F := F) hFm hFi i
  convert key using 2 with ω
  have hFω : F ω = fun σ => exp (dilutedEnergy p θ (fun I => (ω I).1)
      (fun I => (ω I).2) σ) / ∫ σ', exp (dilutedEnergy p θ (fun I => (ω I).1)
      (fun I => (ω I).2) σ') ∂(Measure.pi fun _ : ι => η) := funext (hF ω)
  rw [hFω]
  rfl

end Measurability

section Cavity

variable {p : ℕ} {θ : T → (Fin p → α) → ℝ} {Sθ : T → ℝ} (η : Measure α) [IsProbabilityMeasure η]

/-- **The Gibbs density of a removed spin is the marginal of the cavity density.** For `ℓ ∈ A`, the
density of `σ_ℓ` under the Gibbs measure of the whole system is the marginal at `ℓ` of the density
`⟨ℰ(·, ε)⟩₋ / ⟨Av ℰ⟩₋` of the removed spins (6.154), `⟨·⟩₋` the Gibbs average of the system on
the sites outside `A`. -/
theorem gibbsSiteDensity_eq_marginalDensity_cavityDensity (hθm : ∀ t, Measurable (θ t))
    (hθ : ∀ t x, |θ t x| ≤ Sθ t) (r : {I : Finset ι // I.card = p} → ℕ)
    (t : {I : Finset ι // I.card = p} → ℕ → T) (A : Finset ι) (ℓ : {j // ¬ j ∉ A}) :
    gibbsSiteDensity p θ η r t ℓ.val = marginalDensity η (cavityDensity p θ A η r t
      ((Measure.pi fun _ : {j // j ∉ A} => η).tilted
        (dilutedEnergy p θ (r ∘ restrictClause A) (t ∘ restrictClause A)))) ℓ := by
  have hG : IsProbabilityMeasure ((Measure.pi fun _ : {j // j ∉ A} => η).tilted
      (dilutedEnergy p θ (r ∘ restrictClause A) (t ∘ restrictClause A))) :=
    isProbabilityMeasure_tilted_dilutedEnergy_restrictClause hθm hθ A η fun I => (r I, t I)
  refine marginalDensity_eq_of_forall_integral_eq
    (integrable_gibbsDensity η r t hθm (fun t x => le_of_abs_le (hθ t x)))
    (integrable_cavityDensity hθm hθ A η r t _) fun s hs => ?_
  have h1 := integral_tilted_dilutedEnergy_comp_eq_integral_mul_cavityDensity p hθm hθ η r t A
    (s := fun ε : {j // ¬ j ∉ A} → α => s.indicator (fun _ => (1 : ℝ)) (ε ℓ))
    (measurable_const.indicator hs |>.comp (measurable_pi_apply ℓ)) (M := 1)
    (fun ε => by by_cases h : ε ℓ ∈ s <;> simp [h])
  rw [← h1, integral_tilted]
  refine integral_congr_ae (ae_of_all _ fun σ => ?_)
  simp only [smul_eq_mul]
  ring

end Cavity

section Law

variable {q : ℕ} (η : Measure α) [MeasurableSpace (Lp ℝ 1 η)] [MeasurableSpace T]

/-- **The law of the Gibbs densities `(Y_i)_i` of the spins** of the diluted system on the sites
`ι`, with clauses of `q + 1` sites and i.i.d. clause laws `Po(lam) ⊗ ν^ℕ`: a measure on
`ι → L¹(η)`. -/
noncomputable def siteDensityLaw (θ : T → (Fin (q + 1) → α) → ℝ) (ν : Measure T) (lam : ℝ≥0)
    (ι : Type*) [Fintype ι] [LinearOrder ι] : Measure (ι → Lp ℝ 1 η) :=
  (dilutedDisorder ι (q + 1) ν lam).map
    fun ω i => gibbsSiteDensity (q + 1) θ η (fun I => (ω I).1) (fun I => (ω I).2) i

variable {η} {θ : T → (Fin (q + 1) → α) → ℝ} {Sθ : T → ℝ} [IsProbabilityMeasure η]
  [BorelSpace (Lp ℝ 1 η)] [TopologicalSpace.SeparableSpace (Lp ℝ 1 η)]

/-- Reindexing the sites by a map `g : κ → ι`, for example the inclusion of a set of sites,
commutes with taking the law of the vector of Gibbs densities. -/
theorem map_comp_siteDensityLaw (hθm : Measurable (Function.uncurry θ))
    (hθ : ∀ t x, θ t x ≤ Sθ t) (ν : Measure T) (lam : ℝ≥0)
    {ι κ : Type*} [Fintype ι] [LinearOrder ι] (g : κ → ι) :
    (siteDensityLaw η θ ν lam ι).map (fun x k => x (g k)) =
      (dilutedDisorder ι (q + 1) ν lam).map
        (fun ω k => gibbsSiteDensity (q + 1) θ η (fun I => (ω I).1) (fun I => (ω I).2) (g k)) :=
  Measure.map_map (measurable_pi_iff.2 fun k => measurable_pi_apply (g k))
    (measurable_gibbsSiteDensity η hθm hθ)

/-- Evaluating the vector of Gibbs densities at one site commutes with taking its law. -/
theorem map_eval_siteDensityLaw (hθm : Measurable (Function.uncurry θ))
    (hθ : ∀ t x, θ t x ≤ Sθ t) (ν : Measure T) (lam : ℝ≥0)
    {ι : Type*} [Fintype ι] [LinearOrder ι] (i : ι) :
    (siteDensityLaw η θ ν lam ι).map (fun x => x i) =
      (dilutedDisorder ι (q + 1) ν lam).map
        (fun ω => gibbsSiteDensity (q + 1) θ η (fun I => (ω I).1) (fun I => (ω I).2) i) := by
  rw [siteDensityLaw,
    Measure.map_map (measurable_pi_apply i) (measurable_gibbsSiteDensity η hθm hθ)]
  rfl

/-- The law of the densities is a probability measure. -/
theorem isProbabilityMeasure_siteDensityLaw (hθm : Measurable (Function.uncurry θ))
    (hθ : ∀ t x, θ t x ≤ Sθ t) (ν : Measure T) [IsProbabilityMeasure ν] (lam : ℝ≥0)
    (ι : Type*) [Fintype ι] [LinearOrder ι] :
    IsProbabilityMeasure (siteDensityLaw η θ ν lam ι) :=
  (Measure.isProbabilityMeasure_map_iff
    (measurable_gibbsSiteDensity η hθm hθ).aemeasurable).2 inferInstance

/-- The Gibbs densities of the spins are probability densities: the law of the densities is
concentrated on `𝒟^ι`. -/
theorem ae_siteDensityLaw_mem (hθm : Measurable (Function.uncurry θ))
    (hθ : ∀ t x, θ t x ≤ Sθ t) (ν : Measure T) (lam : ℝ≥0)
    (ι : Type*) [Fintype ι] [LinearOrder ι] :
    ∀ᵐ x ∂(siteDensityLaw η θ ν lam ι), ∀ i,
      x i ∈ {f : Lp ℝ 1 η | 0 ≤ᵐ[η] f ∧ ∫ y, f y ∂η = 1} := by
  have hθm' : ∀ t, Measurable (θ t) := fun t => hθm.comp measurable_prodMk_left
  have hCm : MeasurableSet {f : Lp ℝ 1 η | 0 ≤ᵐ[η] f ∧ ∫ x, f x ∂η = 1} :=
    measurableSet_setOf_ae_nonneg_integral_eq_one η
  have hm : MeasurableSet {x : ι → Lp ℝ 1 η | ∀ i, x i ∈ {f : Lp ℝ 1 η |
      0 ≤ᵐ[η] f ∧ ∫ y, f y ∂η = 1}} := by
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun i => (measurable_pi_apply i) hCm
  exact (ae_map_iff (measurable_gibbsSiteDensity η hθm hθ).aemeasurable hm).2
    (ae_of_all _ fun ω i => gibbsSiteDensity_mem η _ _ hθm' hθ i)

variable [SecondCountableTopology (Lp ℝ 1 η)]

/-- **The trivial bound `2 |A|`.** For a probability measure `μ` concentrated on the densities, the
`ℓ¹(L¹(η))` transport cost on a set `A` of sites between the law of the Gibbs densities and
`μ^{⊗ ι}` is at most `2 |A|`. -/
theorem transportCost_siteDensityLaw_le (hθm : Measurable (Function.uncurry θ))
    (hθ : ∀ t x, θ t x ≤ Sθ t) (ν : Measure T) [IsProbabilityMeasure ν] (lam : ℝ≥0)
    (ι : Type*) [Fintype ι] [LinearOrder ι] (A : Finset ι) (μ : Measure (Lp ℝ 1 η))
    [IsProbabilityMeasure μ] (hμ : μ {f | 0 ≤ᵐ[η] f ∧ ∫ x, f x ∂η = 1} = 1) :
    transportCost (fun z : (ι → Lp ℝ 1 η) × (ι → Lp ℝ 1 η) => ∑ i ∈ A, edist (z.1 i) (z.2 i))
      (siteDensityLaw η θ ν lam ι) (Measure.pi fun _ : ι => μ) ≤ 2 * A.card := by
  have := isProbabilityMeasure_siteDensityLaw (η := η) hθm hθ ν lam ι
  have hfst : ((siteDensityLaw η θ ν lam ι).prod (Measure.pi fun _ : ι => μ)).fst =
      siteDensityLaw η θ ν lam ι := Measure.fst_prod
  have hsnd : ((siteDensityLaw η θ ν lam ι).prod (Measure.pi fun _ : ι => μ)).snd =
      Measure.pi fun _ : ι => μ := Measure.snd_prod
  refine (transportCost_le_lintegral ⟨hfst, hsnd⟩ _).trans ?_
  have hCm : MeasurableSet {f : Lp ℝ 1 η | 0 ≤ᵐ[η] f ∧ ∫ x, f x ∂η = 1} :=
    measurableSet_setOf_ae_nonneg_integral_eq_one η
  have h1 := ae_siteDensityLaw_mem (η := η) hθm hθ ν lam ι
  have h2 : ∀ᵐ y ∂(Measure.pi fun _ : ι => μ), ∀ i, y i ∈ {f : Lp ℝ 1 η |
      0 ≤ᵐ[η] f ∧ ∫ x, f x ∂η = 1} := by
    rw [ae_all_iff]
    intro i
    refine ae_of_ae_map (measurable_pi_apply i).aemeasurable ?_
    rw [(measurePreserving_eval (fun _ : ι => μ) i).map_eq]
    exact (ae_iff.2 ((prob_compl_eq_zero_iff hCm).2 hμ))
  have a1 : ∀ᵐ z ∂((siteDensityLaw η θ ν lam ι).prod (Measure.pi fun _ : ι => μ)),
      ∀ i, z.1 i ∈ {f : Lp ℝ 1 η | 0 ≤ᵐ[η] f ∧ ∫ x, f x ∂η = 1} :=
    (Measure.quasiMeasurePreserving_fst (μ := siteDensityLaw η θ ν lam ι)
      (ν := Measure.pi fun _ : ι => μ)).ae h1
  have a2 : ∀ᵐ z ∂((siteDensityLaw η θ ν lam ι).prod (Measure.pi fun _ : ι => μ)),
      ∀ i, z.2 i ∈ {f : Lp ℝ 1 η | 0 ≤ᵐ[η] f ∧ ∫ x, f x ∂η = 1} :=
    (Measure.quasiMeasurePreserving_snd (μ := siteDensityLaw η θ ν lam ι)
      (ν := Measure.pi fun _ : ι => μ)).ae h2
  have h3 : ∀ᵐ z ∂((siteDensityLaw η θ ν lam ι).prod (Measure.pi fun _ : ι => μ)),
      ∑ i ∈ A, edist (z.1 i) (z.2 i) ≤ 2 * A.card := by
    filter_upwards [a1, a2] with z hz1 hz2
    calc ∑ i ∈ A, edist (z.1 i) (z.2 i) ≤ ∑ _i ∈ A, (2 : ℝ≥0∞) := Finset.sum_le_sum fun i _ =>
          edist_le_two_of_ae_nonneg_of_integral_eq_one (hz1 i).1 (hz1 i).2 (hz2 i).1 (hz2 i).2
      _ = 2 * A.card := by simp [mul_comm]
  calc ∫⁻ z, ∑ i ∈ A, edist (z.1 i) (z.2 i) ∂((siteDensityLaw η θ ν lam ι).prod
        (Measure.pi fun _ : ι => μ))
      ≤ ∫⁻ _z, 2 * (A.card : ℝ≥0∞) ∂((siteDensityLaw η θ ν lam ι).prod
        (Measure.pi fun _ : ι => μ)) := lintegral_mono_ae h3
    _ = 2 * A.card := by simp

end Law

section Cost

variable {q : ℕ} {η : Measure α} [MeasurableSpace (Lp ℝ 1 η)] [MeasurableSpace T]

/-- **The quantity `c γ N k`** behind Talagrand's `D(N, γ₀, k)` of Section 6.6: the supremum, over
the `N`-site systems `ι` of rate `γ` (that is `lam · C(N - 1, q) = γ`), the sets `A` of at most `k`
sites and the fixed points `μ` of the operator `T_γ` among the probability measures on `L¹(η)`
concentrated on the densities, of the `ℓ¹(L¹(η))` transport cost between the law of the Gibbs
densities `(Y_i)_{i ∈ A}` of the spins and `μ^{⊗ A}`. -/
noncomputable def continuousSpinCost (η : Measure α) [MeasurableSpace (Lp ℝ 1 η)]
    (θ : T → (Fin (q + 1) → α) → ℝ) (ν : Measure T) (γ : ℝ≥0) (N k : ℕ) : ℝ :=
  sSup {x : ℝ | ∃ (ι : Type) (_ : Fintype ι) (_ : LinearOrder ι), Fintype.card ι = N ∧
    ∃ lam : ℝ≥0, (lam : ℝ) * (N - 1).choose q = γ ∧ ∃ A : Finset ι, A.card ≤ k ∧
    ∃ μ : Measure (Lp ℝ 1 η), IsProbabilityMeasure μ ∧
      μ {f | 0 ≤ᵐ[η] f ∧ ∫ x, f x ∂η = 1} = 1 ∧ continuousSpinOperator η θ ν γ μ = μ ∧
      x = (transportCost (fun z : (ι → Lp ℝ 1 η) × (ι → Lp ℝ 1 η) => ∑ i ∈ A, edist (z.1 i) (z.2 i))
        (siteDensityLaw η θ ν lam ι) (Measure.pi fun _ : ι => μ)).toReal}

variable {θ : T → (Fin (q + 1) → α) → ℝ} {ν : Measure T} {Sθ : T → ℝ}
  [IsProbabilityMeasure η] [BorelSpace (Lp ℝ 1 η)] [TopologicalSpace.SeparableSpace (Lp ℝ 1 η)]
  [SecondCountableTopology (Lp ℝ 1 η)]

omit [IsProbabilityMeasure η] [BorelSpace (Lp ℝ 1 η)] [TopologicalSpace.SeparableSpace (Lp ℝ 1 η)]
  [SecondCountableTopology (Lp ℝ 1 η)] in
/-- `c` is nonnegative. -/
theorem continuousSpinCost_nonneg (γ : ℝ≥0) (N k : ℕ) : 0 ≤ continuousSpinCost η θ ν γ N k := by
  refine Real.sSup_nonneg ?_
  rintro x ⟨ι, _, _, -, lam, -, A, -, μ, -, -, -, rfl⟩
  exact ENNReal.toReal_nonneg

/-- `c γ N k ≤ 2 k`. -/
theorem continuousSpinCost_le (hθm : Measurable (Function.uncurry θ))
    (hθ : ∀ t x, |θ t x| ≤ Sθ t) [IsProbabilityMeasure ν] (γ : ℝ≥0) (N k : ℕ) :
    continuousSpinCost η θ ν γ N k ≤ 2 * k := by
  refine Real.sSup_le ?_ (by positivity)
  rintro x ⟨ι, _, _, -, lam, -, A, hA, μ, hμp, hμ, -, rfl⟩
  have h := transportCost_siteDensityLaw_le (η := η) hθm (fun t x => le_of_abs_le (hθ t x)) ν
    lam ι A μ hμ
  have hfin := ne_top_of_le_ne_top (by finiteness) h
  have := (ENNReal.toReal_le_toReal hfin (by finiteness)).2 h
  refine this.trans ?_
  simp only [ENNReal.toReal_mul, ENNReal.toReal_ofNat, ENNReal.toReal_natCast]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast hA) (by norm_num)

/-- A cost of a system is at most `c`. -/
theorem toReal_transportCost_le_continuousSpinCost (hθm : Measurable (Function.uncurry θ))
    (hθ : ∀ t x, |θ t x| ≤ Sθ t) [IsProbabilityMeasure ν] {γ : ℝ≥0} {N k : ℕ} {ι : Type}
    [Fintype ι] [LinearOrder ι] (hN : Fintype.card ι = N) {lam : ℝ≥0}
    (hlam : (lam : ℝ) * (N - 1).choose q = γ) {A : Finset ι} (hA : A.card ≤ k)
    {μ : Measure (Lp ℝ 1 η)} [IsProbabilityMeasure μ]
    (hμ : μ {f | 0 ≤ᵐ[η] f ∧ ∫ x, f x ∂η = 1} = 1) (hfix : continuousSpinOperator η θ ν γ μ = μ) :
    (transportCost (fun z : (ι → Lp ℝ 1 η) × (ι → Lp ℝ 1 η) => ∑ i ∈ A, edist (z.1 i) (z.2 i))
        (siteDensityLaw η θ ν lam ι) (Measure.pi fun _ : ι => μ)).toReal ≤
      continuousSpinCost η θ ν γ N k := by
  refine le_csSup ⟨2 * k, ?_⟩ ⟨ι, inferInstance, inferInstance, hN, lam, hlam, A, hA, μ,
    inferInstance, hμ, hfix, rfl⟩
  rintro x ⟨ι', _, _, -, lam', -, A', hA', μ', hμp', hμ', -, rfl⟩
  have h := transportCost_siteDensityLaw_le (η := η) hθm (fun t x => le_of_abs_le (hθ t x)) ν
    lam' ι' A' μ' hμ'
  have hfin := ne_top_of_le_ne_top (by finiteness) h
  have := (ENNReal.toReal_le_toReal hfin (by finiteness)).2 h
  refine this.trans ?_
  simp only [ENNReal.toReal_mul, ENNReal.toReal_ofNat, ENNReal.toReal_natCast]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast hA') (by norm_num)

/-- `c γ N k` is monotone in `k`. -/
theorem continuousSpinCost_mono (hθm : Measurable (Function.uncurry θ))
    (hθ : ∀ t x, |θ t x| ≤ Sθ t) [IsProbabilityMeasure ν] (γ : ℝ≥0) (N : ℕ) {k k' : ℕ}
    (h : k ≤ k') : continuousSpinCost η θ ν γ N k ≤ continuousSpinCost η θ ν γ N k' := by
  refine Real.sSup_le ?_ (continuousSpinCost_nonneg γ N k')
  rintro x ⟨ι, _, _, hN, lam, hlam, A, hA, μ, hμp, hμ, hfix, rfl⟩
  exact toReal_transportCost_le_continuousSpinCost hθm hθ hN hlam (hA.trans h) hμ hfix

end Cost

end SpinGlasses
