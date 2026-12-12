/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.Function.LpProductAverageInjective
public import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.MapProdInfinitePiComp
public import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.TransportCostPartition
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.TransportCostPoissonMean
public import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.ContinuousSiteDensity
public import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.ReplicaSymmetricUnary

/-!
# Unary clauses, continuous spins: the Gibbs densities are independent

For `p = 1` (`q = 0`) the Gibbs measure of the diluted model is a product measure
(`tilted_pi_dilutedEnergy_unary`), so the Gibbs density of the spin `i` is the one-site density
`e^{g_i} / ∫ e^{g_i} dη` of the clause `{i}`, which is also the random density `fieldAt` of
(6.137) with no cavity spins (the cavity densities `X` play no role). The law of the Gibbs
densities is therefore the product of the law of the one-site density, which is `T μ` for every
`μ`, and the transport cost to `μ^{⊗ A}` for a fixed point `μ = T μ` vanishes.

## Main declarations

* `SpinGlasses.gibbsSiteDensity_unary`: the Gibbs density of a spin is `fieldAt` of its clause.
* `SpinGlasses.siteDensityLaw_unary`: the law of the Gibbs densities is `(T μ)^{⊗ ι}`.
* `SpinGlasses.continuousSpinCost_unary`: `continuousSpinCost η θ ν γ N k = 0` for `q = 0`.
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal SpinGlasses Topology

namespace SpinGlasses

variable {α T : Type*} [MeasurableSpace α] [MeasurableSpace T] (η : Measure α)
  {ι : Type*} [Fintype ι] [LinearOrder ι]

/-- **The Gibbs density of a spin with unary clauses is the field (6.137) of its clause.** -/
theorem gibbsSiteDensity_unary [IsProbabilityMeasure η] {θ : T → (Fin 1 → α) → ℝ}
    {Sθ : T → ℝ} (hθm : Measurable (Function.uncurry θ)) (hθ : ∀ t x, θ t x ≤ Sθ t)
    (r : {I : Finset ι // I.card = 1} → ℕ) (t : {I : Finset ι // I.card = 1} → ℕ → T)
    (X : ℕ × ℕ → Lp ℝ 1 η) (i : ι) :
    gibbsSiteDensity 1 θ η r t i =
      fieldAt[η, θ, 0, r (unaryClauseEquiv ι i), t (unaryClauseEquiv ι i), X] := by
  have hθm' : ∀ t, Measurable (θ t) := fun t => hθm.comp measurable_prodMk_left
  -- the one-site energies
  set g : ι → α → ℝ := fun j x => ∑ k ∈ range (r (unaryClauseEquiv ι j)),
    θ (t (unaryClauseEquiv ι j) k) (fun _ => x) with hg
  have hgm : ∀ j, Measurable (g j) := fun j =>
    Finset.measurable_sum _ fun k _ => (hθm' _).comp (measurable_pi_iff.2 fun _ => measurable_id)
  have hgS : ∀ j x, g j x ≤ ∑ k ∈ range (r (unaryClauseEquiv ι j)),
      Sθ (t (unaryClauseEquiv ι j) k) := fun j x => Finset.sum_le_sum fun k _ => hθ _ _
  have hint : ∀ j, Integrable (fun x => Real.exp (g j x)) η := fun j =>
    Integrable.of_bound ((Real.measurable_exp.comp (hgm j)).aestronglyMeasurable)
      (Real.exp (∑ k ∈ range (r (unaryClauseEquiv ι j)), Sθ (t (unaryClauseEquiv ι j) k)))
      (ae_of_all _ fun x => by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        exact Real.exp_le_exp.2 (hgS j x))
  have hprob : ∀ j, IsProbabilityMeasure (η.tilted (g j)) := fun j =>
    isProbabilityMeasure_tilted (hint j)
  -- the density of the one-spin marginal of the Gibbs measure
  have h1 := map_tilted_dilutedEnergy_eq_withDensity η r t hθm' hθ i
  rw [tilted_pi_dilutedEnergy_unary, (measurePreserving_eval (fun j => η.tilted (g j)) i).map_eq]
    at h1
  set D : α → ℝ := fun x => Real.exp (g i x) / ∫ y, Real.exp (g i y) ∂η with hD
  have hD0 : ∀ x, 0 ≤ D x := fun x => div_nonneg (Real.exp_pos _).le
    (integral_nonneg fun _ => (Real.exp_pos _).le)
  have hT : η.tilted (g i) = η.withDensity (fun x => ENNReal.ofReal (D x)) := rfl
  have hDm : Measurable D := ((Real.measurable_exp.comp (hgm i)).div_const _)
  have hfi : ∫⁻ x, ENNReal.ofReal (D x) ∂η ≠ ∞ := by
    have h := measure_univ (μ := η.tilted (g i))
    rw [hT, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h
    rw [h]
    exact ENNReal.one_ne_top
  have hYae : ⇑(gibbsSiteDensity 1 θ η r t i) =ᵐ[η] D := by
    have h2 := (withDensity_eq_iff (hDm.ennreal_ofReal.aemeasurable)
      (Lp.aestronglyMeasurable _).aemeasurable.ennreal_ofReal hfi).1 (hT.symm.trans h1)
    filter_upwards [h2, (gibbsSiteDensity_mem η r t hθm' hθ i).1] with x hx hx0
    exact ((ENNReal.ofReal_eq_ofReal_iff (hD0 x) hx0).1 hx).symm
  -- the field (6.137) with no cavity spins
  have hc := coeFn_normalizedProductAverage (η := η)
    (W := fun (σ : Fin (r (unaryClauseEquiv ι i)) × Fin 0 → α) ε =>
      Real.exp (∑ j : Fin (r (unaryClauseEquiv ι i)),
        θ (t (unaryClauseEquiv ι i) j) (Fin.snoc (fun k : Fin 0 => σ (j, k)) ε)))
    (X := fun i' => X (Prod.map Fin.val Fin.val i'))
    (measurable_cavityWeight hθm' _ _) (fun _ _ => Real.exp_pos _)
    (fun σ ε => cavityWeight_le_of_le hθ _ _ σ ε) (fun i' => isEmptyElim i')
    (fun i' => isEmptyElim i')
  refine Lp.ext ?_
  filter_upwards [hYae, hc] with x hx hcx
  rw [hx, hcx]
  have hP : IsProbabilityMeasure (Measure.pi fun i_1 :
      Fin (r (unaryClauseEquiv ι i)) × Fin 0 => η.withDensity fun x =>
        ENNReal.ofReal (X (Prod.map Fin.val Fin.val i_1) x)) := by
    rw [Measure.pi_of_empty]
    infer_instance
  have hs : ∀ x : α, ∑ j : Fin (r (unaryClauseEquiv ι i)),
      θ (t (unaryClauseEquiv ι i) j) (fun _ => x) = g i x := fun x =>
    Fin.sum_univ_eq_sum_range (fun k => θ (t (unaryClauseEquiv ι i) k) fun _ => x) _
  simp only [Fin.snoc_zero, integral_const, probReal_univ, one_smul, hD, hs]

variable [MeasurableSpace (Lp ℝ 1 η)]

/-- A unary clause has no cavity spins. Its field law only uses the count and marks. -/
theorem continuousSpinOperator_unary_eq_map {θ : T → (Fin 1 → α) → ℝ} (ν : Measure T)
    [IsProbabilityMeasure ν] (lam : ℝ≥0) (μ : Measure (Lp ℝ 1 η)) [IsProbabilityMeasure μ]
    {X : ℕ × ℕ → Lp ℝ 1 η}
    (hG : Measurable fun b : ℕ × (ℕ → T) => fieldAt[η, θ, 0, b.1, b.2, X]) :
    continuousSpinOperator η θ ν lam μ =
      ((poissonMeasure lam).prod (Measure.infinitePi fun _ : ℕ => ν)).map
        (fun b => fieldAt[η, θ, 0, b.1, b.2, X]) := by
  rw [continuousSpinOperator, ← Measure.map_prod_prod_comp_fst (poissonMeasure lam)
    (Measure.infinitePi fun _ : ℕ => ν) (Measure.infinitePi fun _ : ℕ × ℕ => μ) hG]
  exact congrArg (fun F => Measure.map F _)
    (funext fun p => normalizedProductAverage_of_isEmpty _ _ _)

/-- For unary clauses, the law of the cavity density is continuous in the Poisson rate.
The two operators can have different inputs since a unary clause uses no cavity spins. -/
theorem tendsto_transportCost_continuousSpinOperator_unary [IsProbabilityMeasure η]
    [BorelSpace (Lp ℝ 1 η)] [SecondCountableTopology (Lp ℝ 1 η)]
    [TopologicalSpace.SeparableSpace (Lp ℝ 1 η)]
    {θ : T → (Fin 1 → α) → ℝ} {Sθ : T → ℝ}
    (hθm : Measurable (Function.uncurry θ)) (hθ : ∀ t x, θ t x ≤ Sθ t)
    (ν : Measure T) [IsProbabilityMeasure ν] (μ : Measure (Lp ℝ 1 η)) [IsProbabilityMeasure μ]
    (ρ : ℕ → Measure (Lp ℝ 1 η)) [∀ n, IsProbabilityMeasure (ρ n)]
    {lam : ℕ → ℝ≥0} {γ : ℝ≥0} (hrate : Filter.Tendsto lam Filter.atTop (𝓝 γ)) :
    Filter.Tendsto (fun n =>
      transportCost edist (continuousSpinOperator η θ ν (lam n) μ)
        (continuousSpinOperator η θ ν γ (ρ n))) Filter.atTop (𝓝 0) := by
  obtain ⟨D, hD0, hD1⟩ := exists_ae_nonneg_integral_eq_one (η := η)
  let X : ℕ × ℕ → Lp ℝ 1 η := fun _ => D
  let F (b : ℕ × (ℕ → T)) : Lp ℝ 1 η := fieldAt[η, θ, 0, b.1, b.2, X]
  have hF : Measurable F := measurable_from_prod_countable_right fun r =>
    measurable_continuousSpinField_params_of_le hθm hθ r (X := X)
      (fun _ => hD0) (fun _ => hD1)
  have hmem (n : ℕ) (t : ℕ → T) :
      0 ≤ᵐ[η] F (n, t) ∧ ∫ x, F (n, t) x ∂η = 1 :=
    continuousSpinField_mem_of_le (η := η) (q := 0)
      (fun _ => hθm.comp measurable_prodMk_left) hθ n t (X := X)
      (fun _ => hD0) (fun _ => hD1)
  have hdiam (t : ℕ → T) (n m : ℕ) : edist (F (n, t)) (F (m, t)) ≤ 2 :=
    edist_le_two_of_ae_nonneg_of_integral_eq_one
      (hmem n t).1 (hmem n t).2 (hmem m t).1 (hmem m t).2
  have hmap (a : ℝ≥0) (P : Measure (Lp ℝ 1 η)) [IsProbabilityMeasure P] :
      continuousSpinOperator η θ ν a P =
        ((poissonMeasure a).prod (Measure.infinitePi fun _ : ℕ => ν)).map F :=
    continuousSpinOperator_unary_eq_map η ν a P (X := X) hF
  simpa only [hmap] using
    tendsto_transportCost_map_poissonMeasure_prod (Measure.infinitePi fun _ : ℕ => ν)
      hF ENNReal.ofNat_ne_top hdiam hrate

variable [BorelSpace (Lp ℝ 1 η)] [TopologicalSpace.SeparableSpace (Lp ℝ 1 η)]

/-- **The law of the Gibbs densities of unary clauses is a product measure**, the one-site law
being `continuousSpinOperator η θ ν lam μ` (which does not depend on `μ` when `q = 0`). -/
theorem siteDensityLaw_unary [IsProbabilityMeasure η] {θ : T → (Fin 1 → α) → ℝ} {Sθ : T → ℝ}
    (hθm : Measurable (Function.uncurry θ)) (hθ : ∀ t x, θ t x ≤ Sθ t) (ν : Measure T)
    [IsProbabilityMeasure ν] (lam : ℝ≥0) (μ : Measure (Lp ℝ 1 η)) [IsProbabilityMeasure μ] :
    siteDensityLaw η θ ν lam ι = Measure.pi fun _ : ι => continuousSpinOperator η θ ν lam μ := by
  obtain ⟨hX0, hX1⟩ := (exists_ae_nonneg_integral_eq_one (η := η)).choose_spec
  set X0 : ℕ × ℕ → Lp ℝ 1 η := fun _ => (exists_ae_nonneg_integral_eq_one (η := η)).choose
  have hG : Measurable fun b : ℕ × (ℕ → T) => fieldAt[η, θ, 0, b.1, b.2, X0] :=
    measurable_from_prod_countable_right fun r =>
      measurable_continuousSpinField_params_of_le hθm hθ r (X := X0) (fun _ => hX0) (fun _ => hX1)
  rw [siteDensityLaw]
  have h : (fun (ω : {I : Finset ι // I.card = 0 + 1} → ℕ × (ℕ → T)) (i : ι) =>
      gibbsSiteDensity (0 + 1) θ η (fun I => (ω I).1) (fun I => (ω I).2) i) =
      fun ω i => fieldAt[η, θ, 0, (ω (unaryClauseEquiv ι i)).1, (ω (unaryClauseEquiv ι i)).2, X0] :=
    funext fun ω => funext fun i => gibbsSiteDensity_unary η hθm hθ _ _ X0 i
  rw [h, map_dilutedDisorder_unary ν lam hG]
  refine congrArg _ (funext fun _ => ?_)
  exact (continuousSpinOperator_unary_eq_map η ν lam μ hG).symm

/-- **The cost of Theorem 6.6.8 for `p = 1` (unary clauses)**: `c γ N k` vanishes. Every fixed point
`μ = T μ` is the one-site law, which is the law of each Gibbs density, so the Gibbs densities of the
`N` sites are exactly i.i.d. of law `μ`. No condition (6.62) and no slot-symmetry of the law of `θ`
is needed. -/
theorem continuousSpinCost_unary [IsProbabilityMeasure η] {θ : T → (Fin 1 → α) → ℝ} {Sθ : T → ℝ}
    (hθm : Measurable (Function.uncurry θ)) (hθ : ∀ t x, |θ t x| ≤ Sθ t) (ν : Measure T)
    [IsProbabilityMeasure ν] (γ : ℝ≥0) (N k : ℕ) :
    continuousSpinCost η θ ν γ N k = 0 := by
  refine le_antisymm (Real.sSup_le ?_ le_rfl) (continuousSpinCost_nonneg γ N k)
  rintro x ⟨ι, _, _, -, lam, hlam, A, -, μ, hμp, -, hfix, rfl⟩
  have hl : lam = γ := by
    rw [Nat.choose_zero_right, Nat.cast_one, mul_one] at hlam
    exact_mod_cast hlam
  subst hl
  rw [siteDensityLaw_unary η hθm (fun t x => le_of_abs_le (hθ t x)) ν lam μ, hfix,
    transportCost_self_of_diag _ (fun x => by simp) _]
  rfl

/-- **Theorem 6.6.8 for `p = 1` (unary clauses)**: the Gibbs densities of the spins `Y` are coupled
with i.i.d. fixed-point densities `X` of law `μ = T μ` with `Y = X`, so that
`E ∑_{i ∈ s} ‖Y_i - X_i‖₁` vanishes: the coupling is the diagonal of `μ^{⊗ ι}`, which is the
law of the Gibbs densities. -/
theorem exists_coupling_siteDensities_unary [IsProbabilityMeasure η] {θ : T → (Fin 1 → α) → ℝ}
    {Sθ : T → ℝ} (hθm : Measurable (Function.uncurry θ)) (hθ : ∀ t x, |θ t x| ≤ Sθ t)
    (ν : Measure T) [IsProbabilityMeasure ν] {lam : ℝ≥0} (s : Finset ι) {μ : Measure (Lp ℝ 1 η)}
    [IsProbabilityMeasure μ] (hfix : continuousSpinOperator η θ ν lam μ = μ) :
    ∃ π : Measure ((ι → Lp ℝ 1 η) × (ι → Lp ℝ 1 η)),
      π.fst = siteDensityLaw η θ ν lam ι ∧ π.snd = Measure.pi (fun _ : ι => μ) ∧
      ∫⁻ p, ∑ i ∈ s, edist (p.1 i) (p.2 i) ∂π = 0 := by
  have hlaw : siteDensityLaw η θ ν lam ι = Measure.pi fun _ : ι => μ := by
    rw [siteDensityLaw_unary η hθm (fun t x => le_of_abs_le (hθ t x)) ν lam μ, hfix]
  have hd : Measurable fun x : ι → Lp ℝ 1 η => (x, x) := measurable_id.prodMk measurable_id
  refine ⟨(Measure.pi fun _ : ι => μ).map fun x => (x, x), ?_, ?_, ?_⟩
  · rw [Measure.fst, Measure.map_map measurable_fst hd, hlaw]
    exact Measure.map_id
  · rw [Measure.snd, Measure.map_map measurable_snd hd]
    exact Measure.map_id
  · rw [lintegral_map (by fun_prop) hd]
    simp

/-- For unary clauses the law of a chosen Gibbs density is the unary field law. -/
theorem map_gibbsSiteDensity_unary [IsProbabilityMeasure η] {θ : T → (Fin 1 → α) → ℝ}
    [SecondCountableTopology (Lp ℝ 1 η)]
    {Sθ : T → ℝ} (hθm : Measurable (Function.uncurry θ)) (hθ : ∀ t x, θ t x ≤ Sθ t)
    (ν : Measure T) [IsProbabilityMeasure ν] (lam : ℝ≥0) (μ : Measure (Lp ℝ 1 η))
    [IsProbabilityMeasure μ] (i : ι) :
    (dilutedDisorder ι 1 ν lam).map
      (fun ω => gibbsSiteDensity 1 θ η (fun I => (ω I).1) (fun I => (ω I).2) i) =
      continuousSpinOperator η θ ν lam μ := by
  rw [← map_eval_siteDensityLaw hθm hθ ν lam i, siteDensityLaw_unary η hθm hθ ν lam μ]
  exact (measurePreserving_eval (fun _ : ι => continuousSpinOperator η θ ν lam μ) i).map_eq

end SpinGlasses
