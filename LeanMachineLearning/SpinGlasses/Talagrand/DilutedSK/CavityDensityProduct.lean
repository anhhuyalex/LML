/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.BlockwiseProductDensity
public import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.PiUpdateL1Contraction
public import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.CavityGibbsAverage
public import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.CavityDensityApproximation

/-!
# The cavity density of the removed spins under a product measure

For the general-spin diluted model, with the removed sites `A`, the law of the removed spins
under the Gibbs measure has the density `cavityDensity` (6.153)-(6.154) with respect to `η^{⊗ A}`
(`integral_tilted_dilutedEnergy_comp_eq_integral_mul_cavityDensity`). Under a product measure of
the other spins, off the rare event, it is a product of one-site densities
(`cavityDensity_pi_eq_prod`, Talagrand's (6.162)), and a probability density is at `L¹` distance
from the product of its marginals at most `1 + |A|` times its distance to such a product density
(`integral_abs_cavityDensity_sub_prod_integral_update_le`).
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal

namespace SpinGlasses

variable {ι X T : Type*} [Fintype ι] [LinearOrder ι] [MeasurableSpace X]

omit [Fintype ι] in
/-- The glued configuration read along a clause only depends on the outside configuration through
the block `I ∖ A` of the clause. -/
theorem piEquivPiSubtypeProd_symm_comp_orderEmbOfFin_congr {p : ℕ} (A : Finset ι)
    (I : Finset ι) (hI : I.card = p)
    {ρ ρ' : {j // j ∉ A} → X} (ε : {j // ¬ j ∉ A} → X)
    (h : ∀ i ∈ I.subtype (· ∉ A), ρ i = ρ' i) :
    (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => X) (· ∉ A)).symm (ρ, ε) ∘
        I.orderEmbOfFin hI =
      (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => X) (· ∉ A)).symm (ρ', ε) ∘
        I.orderEmbOfFin hI := by
  funext a
  simp only [Function.comp_apply]
  by_cases ha : I.orderEmbOfFin hI a ∈ A
  · rw [piEquivPiSubtypeProd_symm_apply_of_mem A ρ ε ha,
      piEquivPiSubtypeProd_symm_apply_of_mem A ρ' ε ha]
  · have h1 := piEquivPiSubtypeProd_symm_comp_val (α := fun _ : ι => X) (· ∉ A) ρ ε ⟨_, ha⟩
    have h2 := piEquivPiSubtypeProd_symm_comp_val (α := fun _ : ι => X) (· ∉ A) ρ' ε ⟨_, ha⟩
    simp only at h1 h2
    rw [h1, h2]
    exact h ⟨_, ha⟩ (Finset.mem_subtype.2 (Finset.orderEmbOfFin_mem _ _ a))

/-- **The product structure (6.162).** Under a product measure `Measure.pi m` on the sites outside
`A`, and when every term `j` of the clauses meeting `A` reads exactly one removed site `lab j` and
terms with different labels have disjoint blocks `I_j ∖ A` (off the rare event `Ω`), the cavity
density is the product over the removed sites `ℓ` of the one-site densities
`U_ℓ(y) = ⟨ℰ_ℓ(·, y)⟩ / ⟨Av ℰ_ℓ⟩`, `ℰ_ℓ = exp ∑_{lab j = ℓ} W_j`. -/
theorem cavityDensity_pi_eq_prod (p : ℕ) {θ : T → (Fin p → X) → ℝ} (A : Finset ι) (η : Measure X)
    [IsProbabilityMeasure η] (hθm : ∀ t, Measurable (θ t))
    (r : {I : Finset ι // I.card = p} → ℕ) (t : {I : Finset ι // I.card = p} → ℕ → T)
    (lab : (Σ I : {I : {I : Finset ι // I.card = p} // ¬ Disjoint I.1 A}, Fin (r I.1)) →
      {j // ¬ j ∉ A})
    (hlab : ∀ j a, j.1.1.1.orderEmbOfFin j.1.1.2 a ∈ A → j.1.1.1.orderEmbOfFin j.1.1.2 a = lab j)
    (hdisj : ∀ j j', lab j ≠ lab j' → Disjoint (j.1.1.1.subtype (· ∉ A)) (j'.1.1.1.subtype (· ∉ A)))
    (m : {j // j ∉ A} → Measure X) [∀ i, IsProbabilityMeasure (m i)]
    (ε : {j // ¬ j ∉ A} → X) :
    cavityDensity p θ A η r t (Measure.pi m) ε =
      ∏ ℓ : {j // ¬ j ∉ A}, (∫ ρ, exp (∑ j ∈ univ.filter (lab · = ℓ),
          θ (t j.1.1 j.2) ((MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => X) (· ∉ A)).symm
            (ρ, fun _ => ε ℓ) ∘ j.1.1.1.orderEmbOfFin j.1.1.2)) ∂Measure.pi m) /
        ∫ ρ, ∫ y, exp (∑ j ∈ univ.filter (lab · = ℓ),
          θ (t j.1.1 j.2) ((MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => X) (· ∉ A)).symm
            (ρ, fun _ => y) ∘ j.1.1.1.orderEmbOfFin j.1.1.2)) ∂η ∂Measure.pi m := by
  set W : (Σ I : {I : {I : Finset ι // I.card = p} // ¬ Disjoint I.1 A}, Fin (r I.1)) →
      ({j // j ∉ A} → X) → X → ℝ := fun j ρ y => θ (t j.1.1 j.2)
        ((MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => X) (· ∉ A)).symm (ρ, fun _ => y) ∘
          j.1.1.1.orderEmbOfFin j.1.1.2) with hW
  have hterm : ∀ (ρ : {j // j ∉ A} → X) (ε : {j // ¬ j ∉ A} → X)
      (j : Σ I : {I : {I : Finset ι // I.card = p} // ¬ Disjoint I.1 A}, Fin (r I.1)),
      θ (t j.1.1 j.2) ((MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => X) (· ∉ A)).symm
        (ρ, ε) ∘ j.1.1.1.orderEmbOfFin j.1.1.2) = W j ρ (ε (lab j)) := by
    intro ρ ε j
    simp only [hW]
    congr 1
    funext a
    simp only [Function.comp_apply]
    by_cases ha : j.1.1.1.orderEmbOfFin j.1.1.2 a ∈ A
    · rw [piEquivPiSubtypeProd_symm_apply_of_mem A ρ ε ha,
        piEquivPiSubtypeProd_symm_apply_of_mem A ρ (fun _ => ε (lab j)) ha]
      have hl : (⟨j.1.1.1.orderEmbOfFin j.1.1.2 a, not_not.2 ha⟩ : {j // ¬ j ∉ A}) = lab j :=
        Subtype.ext (hlab j a ha)
      rw [hl]
    · have h1 := piEquivPiSubtypeProd_symm_comp_val (α := fun _ : ι => X) (· ∉ A) ρ ε ⟨_, ha⟩
      have h2 := piEquivPiSubtypeProd_symm_comp_val (α := fun _ : ι => X) (· ∉ A) ρ
        (fun _ => ε (lab j)) ⟨_, ha⟩
      simp only at h1 h2
      rw [h1, h2]
  have hWB : ∀ j ρ ρ' y, (∀ i ∈ j.1.1.1.subtype (· ∉ A), ρ i = ρ' i) → W j ρ y = W j ρ' y := by
    intro j ρ ρ' y hρ
    simp only [hW]
    rw [piEquivPiSubtypeProd_symm_comp_orderEmbOfFin_congr A _ j.1.1.2 _ hρ]
  have hWm : ∀ j, Measurable (Function.uncurry (W j)) := fun j =>
    (hθm _).comp (measurable_pi_iff.2 fun m => (measurable_pi_apply _).comp
      ((MeasurableEquiv.measurable _).comp (measurable_fst.prodMk
        (measurable_pi_iff.2 fun _ => measurable_snd))))
  have key := integral_exp_sum_div_integral_integral_exp_sum_eq_prod m η lab
    (fun j => j.1.1.1.subtype (· ∉ A)) hdisj W hWm hWB ε
  simp only [cavityDensity, dilutedEnergy_cavity_eq_sum_terms, hterm]
  exact key

/-- **The law of the removed spins under the Gibbs measure has the cavity density (6.153)-(6.154).**
For a bounded measurable observable `s` of the spins of the removed sites `A`, the Gibbs average of
`s (σ|_A)` for the whole system is `∫ s(ε) ⟨ℰ(·, ε)⟩₋ / ⟨Av ℰ⟩₋ dη^{⊗ A}(ε)`: the density of the law
of `(σ_a)_{a ∈ A}` with respect to `η^{⊗ A}` is `cavityDensity` for the Gibbs measure of the system
on the other sites. -/
theorem integral_tilted_dilutedEnergy_comp_eq_integral_mul_cavityDensity (p : ℕ)
    {θ : T → (Fin p → X) → ℝ} {Sθ : T → ℝ} (hθm : ∀ t, Measurable (θ t))
    (hθ : ∀ t x, |θ t x| ≤ Sθ t) (η : Measure X) [IsProbabilityMeasure η]
    (r : {I : Finset ι // I.card = p} → ℕ) (t : {I : Finset ι // I.card = p} → ℕ → T)
    (A : Finset ι) {s : ({j // ¬ j ∉ A} → X) → ℝ} (hs : Measurable s) {M : ℝ}
    (hsM : ∀ ε, |s ε| ≤ M) :
    ∫ σ, s (fun a => σ a.1) ∂(Measure.pi fun _ : ι => η).tilted (dilutedEnergy p θ r t) =
      ∫ ε, s ε * cavityDensity p θ A η r t
        ((Measure.pi fun _ : {j // j ∉ A} => η).tilted
          (dilutedEnergy p θ (r ∘ restrictClause A) (t ∘ restrictClause A))) ε
        ∂(Measure.pi fun _ : {j // ¬ j ∉ A} => η) := by
  have hGp : IsProbabilityMeasure ((Measure.pi fun _ : {j // j ∉ A} => η).tilted
      (dilutedEnergy p θ (r ∘ restrictClause A) (t ∘ restrictClause A))) :=
    isProbabilityMeasure_tilted_of_ae_le (measurable_dilutedEnergy p hθm _ _).aemeasurable
      (C := ∑ I, ∑ k ∈ range ((r ∘ restrictClause A) I), Sθ ((t ∘ restrictClause A) I k))
      (ae_of_all _ fun σ => le_of_abs_le (abs_dilutedEnergy_le p θ _ _ hθ univ σ))
  have hs' : Measurable fun σ : ι → X => s (fun a => σ a.1) :=
    hs.comp (measurable_pi_iff.2 fun a => measurable_pi_apply _)
  rw [integral_tilted_dilutedEnergy_eq_cavity_div p hθm hθ η r t A hs' (C := M) fun σ => hsM _,
    ← integral_mul_exp_div_eq_integral_mul_cavityDensity hθm hθ A η r t _ hs hsM]
  have hg : ∀ (ρ : {j // j ∉ A} → X) (τ : {j // ¬ j ∉ A} → X) (a : {j // ¬ j ∉ A}),
      (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => X) (· ∉ A)).symm (ρ, τ) a.1 = τ a :=
    fun ρ τ a => piEquivPiSubtypeProd_symm_apply_of_mem A ρ τ (not_not.1 a.2)
  simp only [hg]

/-- **(6.159), for a fixed disorder off the rare event.** Under the hypotheses of
`cavityDensity_pi_eq_prod`, with `G` a probability measure outside `A` and `V_ℓ` the one-site
marginal densities of the cavity density `Y*` under `G`, `‖Y* - ⊗ V_ℓ‖₁ ≤ (1 + k) ‖Y* - Y*_•‖₁`,
where
`Y*_•` is the cavity density under the product of the marginals of `G` (the book's `⊗ U_ℓ`). -/
theorem integral_abs_cavityDensity_sub_prod_integral_update_le (p : ℕ) {θ : T → (Fin p → X) → ℝ}
    {Sθ : T → ℝ} (hθm : ∀ t, Measurable (θ t)) (hθ : ∀ t x, |θ t x| ≤ Sθ t) (A : Finset ι)
    (η : Measure X) [IsProbabilityMeasure η]
    (r : {I : Finset ι // I.card = p} → ℕ) (t : {I : Finset ι // I.card = p} → ℕ → T)
    (lab : (Σ I : {I : {I : Finset ι // I.card = p} // ¬ Disjoint I.1 A}, Fin (r I.1)) →
      {j // ¬ j ∉ A})
    (hlab : ∀ j a, j.1.1.1.orderEmbOfFin j.1.1.2 a ∈ A → j.1.1.1.orderEmbOfFin j.1.1.2 a = lab j)
    (hdisj : ∀ j j', lab j ≠ lab j' → Disjoint (j.1.1.1.subtype (· ∉ A)) (j'.1.1.1.subtype (· ∉ A)))
    (G : Measure ({j // j ∉ A} → X)) [IsProbabilityMeasure G] :
    ∫ ε, |cavityDensity p θ A η r t G ε - ∏ ℓ : {j // ¬ j ∉ A},
        ∫ ε', cavityDensity p θ A η r t G (Function.update ε' ℓ (ε ℓ))
          ∂(Measure.pi fun _ : {j // ¬ j ∉ A} => η)| ∂(Measure.pi fun _ : {j // ¬ j ∉ A} => η) ≤
      (1 + Fintype.card {j // ¬ j ∉ A}) * ∫ ε, |cavityDensity p θ A η r t G ε -
        cavityDensity p θ A η r t (Measure.pi fun k : {j // j ∉ A} => G.map (fun σ => σ k)) ε|
          ∂(Measure.pi fun _ : {j // ¬ j ∉ A} => η) := by
  have hGm : ∀ k, IsProbabilityMeasure (G.map (fun σ : {j // j ∉ A} → X => σ k)) := fun k =>
    (Measure.isProbabilityMeasure_map_iff (measurable_pi_apply k).aemeasurable).2 inferInstance
  set m : {j // j ∉ A} → Measure X := fun k => G.map (fun σ => σ k) with hm
  have hprod := cavityDensity_pi_eq_prod p A η hθm r t lab hlab hdisj m
  -- the one-site factors, as probability densities
  set W : (Σ I : {I : {I : Finset ι // I.card = p} // ¬ Disjoint I.1 A}, Fin (r I.1)) →
      ({j // j ∉ A} → X) → X → ℝ := fun j ρ y => θ (t j.1.1 j.2)
        ((MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => X) (· ∉ A)).symm (ρ, fun _ => y) ∘
          j.1.1.1.orderEmbOfFin j.1.1.2) with hW
  have hWm : ∀ j, Measurable (Function.uncurry (W j)) := fun j =>
    (hθm _).comp (measurable_pi_iff.2 fun m => (measurable_pi_apply _).comp
      ((MeasurableEquiv.measurable _).comp (measurable_fst.prodMk
        (measurable_pi_iff.2 fun _ => measurable_snd))))
  obtain ⟨x₀⟩ := nonempty_of_isProbabilityMeasure η
  set F : {j // ¬ j ∉ A} → ({j // j ∉ A} → X) → X → ℝ := fun ℓ ρ y =>
    exp (∑ j ∈ univ.filter (lab · = ℓ), W j ρ y) with hF
  set S : ℝ := ∑ j : (Σ I : {I : {I : Finset ι // I.card = p} // ¬ Disjoint I.1 A},
    Fin (r I.1)), Sθ (t j.1.1 j.2) with hS
  have hS0 : ∀ j : (Σ I : {I : {I : Finset ι // I.card = p} // ¬ Disjoint I.1 A},
      Fin (r I.1)), 0 ≤ Sθ (t j.1.1 j.2) := fun j => (abs_nonneg _).trans (hθ _ fun _ => x₀)
  have hFb : ∀ ℓ ρ y, exp (-S) ≤ F ℓ ρ y ∧ F ℓ ρ y ≤ exp S := by
    intro ℓ ρ y
    have h1 : |∑ j ∈ univ.filter (lab · = ℓ), W j ρ y| ≤ S :=
      (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun j _ => hθ _ _).trans
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun j _ _ => hS0 j))
    exact ⟨exp_le_exp.2 (neg_le_of_abs_le h1), exp_le_exp.2 (le_of_abs_le h1)⟩
  have hFm : ∀ ℓ, Measurable (Function.uncurry (F ℓ)) := fun ℓ =>
    measurable_exp.comp (Finset.measurable_sum _ fun j _ => hWm j)
  obtain ⟨U, hU⟩ : ∃ U : {j // ¬ j ∉ A} → X → ℝ, ∀ ℓ y, U ℓ y =
      (∫ ρ, F ℓ ρ y ∂Measure.pi m) / ∫ ρ, ∫ y', F ℓ ρ y' ∂η ∂Measure.pi m :=
    ⟨_, fun _ _ => rfl⟩
  have hdens := fun ℓ => integral_div_integral_integral_eq_one (Measure.pi m) η (hFm ℓ)
    (exp_pos (-S)) (hFb ℓ)
  have hcd : ∀ ε, cavityDensity p θ A η r t (Measure.pi m) ε = ∏ ℓ, U ℓ (ε ℓ) := fun ε => by
    rw [hprod ε]
    exact Finset.prod_congr rfl fun ℓ _ => (hU ℓ (ε ℓ)).symm
  have hUf : ∀ ℓ, U ℓ = fun y => (∫ ρ, F ℓ ρ y ∂Measure.pi m) /
      ∫ ρ, ∫ y', F ℓ ρ y' ∂η ∂Measure.pi m := fun ℓ => funext (hU ℓ)
  have hmain := integral_abs_sub_prod_integral_update_le η (f := cavityDensity p θ A η r t G)
    (cavityDensity_nonneg A η r t G) (integrable_cavityDensity hθm hθ A η r t G)
    (integral_cavityDensity hθm hθ A η r t G) (U := U)
    (fun ℓ y => by
      rw [hU]
      exact div_nonneg (integral_nonneg fun ρ => (exp_pos _).le)
        (integral_nonneg fun ρ => integral_nonneg fun _ => (exp_pos _).le))
    (fun ℓ => by rw [hUf]; exact (hdens ℓ).1)
    (fun ℓ => by rw [hUf]; exact (hdens ℓ).2)
  have e1 : ∫ ε, |cavityDensity p θ A η r t G ε - cavityDensity p θ A η r t (Measure.pi m) ε|
      ∂(Measure.pi fun _ : {j // ¬ j ∉ A} => η) =
      ∫ ε, |cavityDensity p θ A η r t G ε - ∏ ℓ, U ℓ (ε ℓ)|
      ∂(Measure.pi fun _ : {j // ¬ j ∉ A} => η) :=
    integral_congr_ae (ae_of_all _ fun ε => by simp only [hcd ε])
  rw [e1]
  exact hmain

end SpinGlasses
