/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.Disorder
import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.PureState
import LeanMachineLearning.ForMathlib.MeasureTheory.Constructions.PiDiagonal
import LeanMachineLearning.ForMathlib.Probability.Gibbs.TiltedRatioMeasurable
import LeanMachineLearning.ForMathlib.MeasureTheory.Constructions.Pi
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.BoundedTilted
import Statlib.ForMathlib.MeasureTheory.Measure.Prod
public import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.Model
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Measure.Tilted
import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.ReplicaSwap

/-!
# The density of the removed spins under the Gibbs measure of the remaining system

Removing a set `A` of sites from the diluted model with spins in a measurable space `X` (a priori
law `η`), the density, with respect to `η^{⊗ A}`, of the spins `ε` of the removed sites is
`⟨ℰ(·, ε)⟩ / ⟨Av ℰ⟩` (Talagrand (6.154)), where `⟨·⟩` is the Gibbs average of the system on the
other sites and `ℰ = exp E_cav` the weight of the clauses meeting `A`. It is the general-spin
form of the ratio (6.77) (`SpinGlasses.cavityRatio` is its integral against `ε_ℓ`).

## Main declarations

* `SpinGlasses.cavityDensity`: the density, under an arbitrary measure `μ` on the other sites.
* `SpinGlasses.integral_cavityDensity`, `SpinGlasses.integrable_cavityDensity`,
  `SpinGlasses.integral_abs_cavityDensity_sub_le_two`: it is a probability density, and two such
  densities are at `L¹` distance at most `2`.
* `SpinGlasses.integral_mul_exp_div_eq_integral_mul_cavityDensity`: an observable of the removed
  spins against the density.
* `SpinGlasses.cavityDensity_congr`: it depends only on the clauses meeting `A`.
* `SpinGlasses.cavityDensity_pi_marginals`: under the product of the marginals of `G`, it is read on
  the diagonal of independent copies of `G`.
* `SpinGlasses.measurable_cavityDensity_tilted`,
  `SpinGlasses.measurable_cavityDensity_pi_marginals_tilted`,
  `SpinGlasses.measurable_integral_abs_cavityDensity_sub`,
  `SpinGlasses.integrable_integral_abs_cavityDensity_sub`: measurability in the disorder.

## References

* [M. Talagrand, *Mean Field Models for Spin Glasses*, Vol. I, 2011], Section 6.4, (6.72)-(6.77),
  and Section 6.6, (6.153)-(6.154).
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal

namespace SpinGlasses

variable {ι X T : Type*} [Fintype ι] [LinearOrder ι] [MeasurableSpace X]

/-- **The density (6.154) of the spins of the removed sites.** For counts `r` and parameters `t`,
the density, with respect to `η^{⊗ A}`, of the law of the spins `ε` of the sites of `A` when the
other sites are distributed as `μ`: `⟨ℰ(·, ε)⟩_μ / ⟨Av ℰ⟩_μ`, where `ℰ = exp E_cav` is the weight of
the clauses meeting `A`, evaluated at the glued configuration, and `Av = ∫ · dη^{⊗ A}`. For
`μ` the Gibbs measure of the system on the sites outside `A` this is the density of the removed
spins under the Gibbs measure of the whole system. -/
noncomputable def cavityDensity (p : ℕ) (θ : T → (Fin p → X) → ℝ) (A : Finset ι) (η : Measure X)
    (r : {I : Finset ι // I.card = p} → ℕ) (t : {I : Finset ι // I.card = p} → ℕ → T)
    (μ : Measure ({j // j ∉ A} → X)) (ε : {j // ¬ j ∉ A} → X) : ℝ :=
  (∫ ρ, exp (dilutedEnergy p θ (fun I => if Disjoint I.val A then 0 else r I) t
      ((MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => X) (· ∉ A)).symm (ρ, ε))) ∂μ) /
    ∫ ρ, ∫ ε', exp (dilutedEnergy p θ (fun I => if Disjoint I.val A then 0 else r I) t
      ((MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => X) (· ∉ A)).symm (ρ, ε')))
      ∂(Measure.pi fun _ : {j // ¬ j ∉ A} => η) ∂μ

section Congruence

variable {p : ℕ} {θ : T → (Fin p → X) → ℝ}

omit [Fintype ι] [MeasurableSpace X] in
/-- The cavity energy only depends on the counts and parameters of the clauses that meet `A`. -/
theorem dilutedEnergy_cavity_eq_of_meeting_eq [Fintype ι] (A : Finset ι)
    {r r' : {I : Finset ι // I.card = p} → ℕ} {t t' : {I : Finset ι // I.card = p} → ℕ → T}
    (hr : ∀ I : {I : Finset ι // I.card = p}, ¬ Disjoint I.val A → r I = r' I)
    (ht : ∀ I : {I : Finset ι // I.card = p}, ¬ Disjoint I.val A → ∀ k < r I, t I k = t' I k)
    (σ : ι → X) :
    dilutedEnergy p θ (fun I => if Disjoint I.val A then 0 else r I) t σ =
      dilutedEnergy p θ (fun I => if Disjoint I.val A then 0 else r' I) t' σ := by
  have hfun : (fun I : {I : Finset ι // I.card = p} => if Disjoint I.val A then 0 else r I) =
      fun I => if Disjoint I.val A then 0 else r' I := funext fun I => by
    by_cases h : Disjoint I.val A
    · simp [h]
    · simp [h, hr I h]
  rw [hfun]
  refine dilutedEnergy_congr_param p θ _ (fun I k hk => ?_) σ
  by_cases h : Disjoint I.val A
  · simp [h] at hk
  · simp only [h, ↓reduceIte] at hk
    exact ht I h k ((hr I h).symm ▸ hk)

omit [Fintype ι] in
/-- The cavity density only depends on the counts and parameters of the clauses that meet `A`. -/
theorem cavityDensity_congr [Fintype ι] (A : Finset ι) (η : Measure X)
    {r r' : {I : Finset ι // I.card = p} → ℕ} {t t' : {I : Finset ι // I.card = p} → ℕ → T}
    (hr : ∀ I : {I : Finset ι // I.card = p}, ¬ Disjoint I.val A → r I = r' I)
    (ht : ∀ I : {I : Finset ι // I.card = p}, ¬ Disjoint I.val A → ∀ k < r I, t I k = t' I k)
    (μ : Measure ({j // j ∉ A} → X)) :
    cavityDensity p θ A η r t μ = cavityDensity p θ A η r' t' μ := by
  funext ε
  simp only [cavityDensity, dilutedEnergy_cavity_eq_of_meeting_eq A hr ht]

end Congruence

section Normalization

variable {p : ℕ} {θ : T → (Fin p → X) → ℝ} {Sθ : T → ℝ}

/-- The cavity density is nonnegative. -/
theorem cavityDensity_nonneg (A : Finset ι) (η : Measure X)
    (r : {I : Finset ι // I.card = p} → ℕ) (t : {I : Finset ι // I.card = p} → ℕ → T)
    (μ : Measure ({j // j ∉ A} → X)) (ε : {j // ¬ j ∉ A} → X) :
    0 ≤ cavityDensity p θ A η r t μ ε :=
  div_nonneg (integral_nonneg fun _ => (exp_pos _).le)
    (integral_nonneg fun _ => integral_nonneg fun _ => (exp_pos _).le)

/-- The weight `ℰ(ρ, ε)` of the clauses that meet `A` is integrable for `μ ⊗ η^{⊗ A}`. -/
private theorem integrable_exp_cavityEnergy (hθm : ∀ t, Measurable (θ t))
    (hθ : ∀ t x, θ t x ≤ Sθ t) (A : Finset ι) (η : Measure X) [IsProbabilityMeasure η]
    (r : {I : Finset ι // I.card = p} → ℕ) (t : {I : Finset ι // I.card = p} → ℕ → T)
    (μ : Measure ({j // j ∉ A} → X)) [IsProbabilityMeasure μ] :
    Integrable (fun z : ({j // j ∉ A} → X) × ({j // ¬ j ∉ A} → X) =>
      exp (dilutedEnergy p θ (fun I => if Disjoint I.val A then 0 else r I) t
        ((MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => X) (· ∉ A)).symm z)))
      (μ.prod (Measure.pi fun _ : {j // ¬ j ∉ A} => η)) :=
  Integrable.of_bound (measurable_exp.comp ((measurable_dilutedEnergy p hθm _ t).comp
      (MeasurableEquiv.measurable _))).aestronglyMeasurable
    (exp (∑ I, ∑ k ∈ range (if Disjoint I.val A then 0 else r I), Sθ (t I k)))
    (ae_of_all _ fun z => by
      rw [Real.norm_of_nonneg (exp_pos _).le]
      exact exp_le_exp.2 (dilutedEnergy_le_sum hθ _ t _))

/-- **The density of the removed spins is a probability density** with respect to `η^{⊗ A}`: it is
nonnegative and integrates to `1`, for a probability measure `μ` outside `A`. -/
theorem integral_cavityDensity (hθm : ∀ t, Measurable (θ t)) (hθ : ∀ t x, θ t x ≤ Sθ t)
    (A : Finset ι) (η : Measure X) [IsProbabilityMeasure η]
    (r : {I : Finset ι // I.card = p} → ℕ) (t : {I : Finset ι // I.card = p} → ℕ → T)
    (μ : Measure ({j // j ∉ A} → X)) [IsProbabilityMeasure μ] :
    ∫ ε, cavityDensity p θ A η r t μ ε ∂(Measure.pi fun _ : {j // ¬ j ∉ A} => η) = 1 := by
  have hint := integrable_exp_cavityEnergy hθm hθ A η r t μ
  simp only [cavityDensity]
  rw [integral_div, ← integral_prod_symm _ hint, ← integral_prod _ hint,
    div_self (integral_exp_pos hint).ne']

/-- The cavity density is integrable when the marks are bounded above. -/
theorem integrable_cavityDensity (hθm : ∀ t, Measurable (θ t)) (hθ : ∀ t x, θ t x ≤ Sθ t)
    (A : Finset ι) (η : Measure X) [IsProbabilityMeasure η]
    (r : {I : Finset ι // I.card = p} → ℕ) (t : {I : Finset ι // I.card = p} → ℕ → T)
    (μ : Measure ({j // j ∉ A} → X)) [IsProbabilityMeasure μ] :
    Integrable (cavityDensity p θ A η r t μ) (Measure.pi fun _ : {j // ¬ j ∉ A} => η) :=
  (integrable_exp_cavityEnergy hθm hθ A η r t μ).integral_prod_right.div_const _

/-- Two cavity densities (probability densities with respect to `η^{⊗ A}`) are at `L¹` distance at
most `2`. -/
theorem integral_abs_cavityDensity_sub_le_two (hθm : ∀ t, Measurable (θ t))
    (hθ : ∀ t x, θ t x ≤ Sθ t) (A : Finset ι) (η : Measure X) [IsProbabilityMeasure η]
    (r : {I : Finset ι // I.card = p} → ℕ) (t : {I : Finset ι // I.card = p} → ℕ → T)
    (μ₁ μ₂ : Measure ({j // j ∉ A} → X)) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] :
    ∫ ε, |cavityDensity p θ A η r t μ₁ ε - cavityDensity p θ A η r t μ₂ ε|
      ∂(Measure.pi fun _ : {j // ¬ j ∉ A} => η) ≤ 2 := by
  have h1 := integrable_cavityDensity hθm hθ A η r t μ₁
  have h2 := integrable_cavityDensity hθm hθ A η r t μ₂
  calc _ ≤ ∫ ε, (cavityDensity p θ A η r t μ₁ ε + cavityDensity p θ A η r t μ₂ ε)
        ∂(Measure.pi fun _ : {j // ¬ j ∉ A} => η) :=
        integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _) (h1.add h2)
          (ae_of_all _ fun ε => by
            have a1 := cavityDensity_nonneg (θ := θ) A η r t μ₁ ε
            have a2 := cavityDensity_nonneg (θ := θ) A η r t μ₂ ε
            rw [abs_le]; constructor <;> linarith)
    _ = 2 := by
        rw [integral_add h1 h2, integral_cavityDensity hθm hθ A η r t μ₁,
          integral_cavityDensity hθm hθ A η r t μ₂]
        norm_num

/-- **An observable of the removed spins against the cavity density.** For a bounded measurable
observable `s` of the spins `ε` of `A`, the ratio `⟨Av s ℰ⟩_μ / ⟨Av ℰ⟩_μ` is the integral of `s`
against the cavity density: `∫ s ⟨ℰ(·, ε)⟩_μ / ⟨Av ℰ⟩_μ dη^{⊗ A}`. For Ising spins and
`s ε = ε_ℓ` this is the magnetization (6.77). -/
theorem integral_mul_exp_div_eq_integral_mul_cavityDensity (hθm : ∀ t, Measurable (θ t))
    (hθ : ∀ t x, θ t x ≤ Sθ t) (A : Finset ι) (η : Measure X) [IsProbabilityMeasure η]
    (r : {I : Finset ι // I.card = p} → ℕ) (t : {I : Finset ι // I.card = p} → ℕ → T)
    (μ : Measure ({j // j ∉ A} → X)) [IsProbabilityMeasure μ] {s : ({j // ¬ j ∉ A} → X) → ℝ}
    (hs : Measurable s) {M : ℝ} (hsM : ∀ ε, |s ε| ≤ M) :
    (∫ ρ, ∫ ε, s ε * exp (dilutedEnergy p θ (fun I => if Disjoint I.val A then 0 else r I) t
        ((MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => X) (· ∉ A)).symm (ρ, ε)))
        ∂(Measure.pi fun _ : {j // ¬ j ∉ A} => η) ∂μ) /
      (∫ ρ, ∫ ε', exp (dilutedEnergy p θ (fun I => if Disjoint I.val A then 0 else r I) t
        ((MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => X) (· ∉ A)).symm (ρ, ε')))
        ∂(Measure.pi fun _ : {j // ¬ j ∉ A} => η) ∂μ) =
    ∫ ε, s ε * cavityDensity p θ A η r t μ ε ∂(Measure.pi fun _ : {j // ¬ j ∉ A} => η) := by
  have hint := (integrable_exp_cavityEnergy hθm hθ A η r t μ).bdd_mul
    (hs.comp measurable_snd).aestronglyMeasurable (ae_of_all _ fun z => hsM z.2)
  simp only [cavityDensity, ← mul_div_assoc, ← integral_const_mul]
  rw [integral_div]
  exact congrArg (· / _) ((integral_prod _ hint).symm.trans (integral_prod_symm _ hint))

end Normalization

/-- The Gibbs measure of the system on the sites outside `A` is a probability measure. -/
theorem isProbabilityMeasure_tilted_dilutedEnergy_restrictClause {p : ℕ}
    {θ : T → (Fin p → X) → ℝ} {Sθ : T → ℝ}
    (hθm : ∀ t, Measurable (θ t)) (hθ : ∀ t x, |θ t x| ≤ Sθ t) (A : Finset ι) (η : Measure X)
    [IsProbabilityMeasure η] (ω : {I : Finset ι // I.card = p} → ℕ × (ℕ → T)) :
    IsProbabilityMeasure ((Measure.pi fun _ : {j // j ∉ A} => η).tilted (dilutedEnergy p θ
      (fun I => (ω (restrictClause A I)).1) (fun I => (ω (restrictClause A I)).2))) :=
  isProbabilityMeasure_tilted_of_ae_le (measurable_dilutedEnergy p hθm _ _).aemeasurable
    (C := ∑ I, ∑ k ∈ range (ω (restrictClause A I)).1, Sθ ((ω (restrictClause A I)).2 k))
    (ae_of_all _ fun σ => le_of_abs_le (abs_dilutedEnergy_le p θ _ _ hθ univ σ))

section Measurability

variable {p : ℕ} {θ : T → (Fin p → X) → ℝ} {Sθ : T → ℝ}

variable [MeasurableSpace T]

/-- **The cavity energy is measurable** as a function of the disorder `ω` of all the clauses and of
the configuration `ρ` outside `A` and the spins `ε` of `A` that are glued together, when `ω`, `ρ`
and `ε` are measurable functions on any measurable space. -/
theorem measurable_cavityEnergy (hθm : Measurable (Function.uncurry θ)) (A : Finset ι)
    {Λ : Type*} [MeasurableSpace Λ] {ω : Λ → {I : Finset ι // I.card = p} → ℕ × (ℕ → T)}
    (hω : Measurable ω) {ρ : Λ → {j // j ∉ A} → X} (hρ : Measurable ρ)
    {ε : Λ → {j // ¬ j ∉ A} → X} (hε : Measurable ε) :
    Measurable fun z : Λ =>
      dilutedEnergy p θ (fun I => if Disjoint I.val A then 0 else (ω z I).1) (fun I => (ω z I).2)
        ((MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => X) (· ∉ A)).symm (ρ z, ε z)) := by
  have hg : Measurable fun z : Λ =>
      ((fun I => if Disjoint I.val A then 0 else (ω z I).1, (fun I => (ω z I).2,
        (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => X) (· ∉ A)).symm (ρ z, ε z))) :
        ({I : Finset ι // I.card = p} → ℕ) ×
          (({I : Finset ι // I.card = p} → ℕ → T) × (ι → X))) := by
    refine Measurable.prodMk ?_ (Measurable.prodMk ?_ ?_)
    · refine measurable_pi_iff.2 fun I => ?_
      by_cases hI : Disjoint I.val A
      · simp [hI]
      · simp only [hI, ↓reduceIte]
        exact measurable_fst.comp ((measurable_pi_apply I).comp hω)
    · exact measurable_pi_iff.2 fun I => measurable_snd.comp ((measurable_pi_apply I).comp hω)
    · exact (MeasurableEquiv.measurable _).comp (hρ.prodMk hε)
  have h := (measurable_dilutedEnergy_uncurry (ι := ι) p hθm).comp hg
  exact h

omit [MeasurableSpace T] in
/-- The cavity density under the product of the marginals of `G` is the cavity density read on the
diagonal of independent copies of `G`. -/
theorem cavityDensity_pi_marginals (hθm : ∀ t, Measurable (θ t)) (A : Finset ι) (η : Measure X)
    (r : {I : Finset ι // I.card = p} → ℕ) (t : {I : Finset ι // I.card = p} → ℕ → T)
    (G : Measure ({j // j ∉ A} → X)) [IsFiniteMeasure G] (ε : {j // ¬ j ∉ A} → X)
    [IsProbabilityMeasure η] :
    cavityDensity p θ A η r t (Measure.pi fun k : {j // j ∉ A} => G.map (fun σ => σ k)) ε =
      (∫ τ : {j // j ∉ A} → {j // j ∉ A} → X, exp (dilutedEnergy p θ
          (fun I => if Disjoint I.val A then 0 else r I) t
          ((MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => X) (· ∉ A)).symm
            (fun k => τ k k, ε))) ∂Measure.pi fun _ : {j // j ∉ A} => G) /
        ∫ τ : {j // j ∉ A} → {j // j ∉ A} → X, ∫ ε', exp (dilutedEnergy p θ
          (fun I => if Disjoint I.val A then 0 else r I) t
          ((MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => X) (· ∉ A)).symm
            (fun k => τ k k, ε'))) ∂(Measure.pi fun _ : {j // ¬ j ∉ A} => η)
          ∂Measure.pi fun _ : {j // j ∉ A} => G := by
  have hem : Measurable fun z : ({j // j ∉ A} → X) × ({j // ¬ j ∉ A} → X) =>
      exp (dilutedEnergy p θ (fun I => if Disjoint I.val A then 0 else r I) t
        ((MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => X) (· ∉ A)).symm z)) :=
    measurable_exp.comp ((measurable_dilutedEnergy p hθm _ t).comp
      (MeasurableEquiv.measurable _))
  have h1 := integral_diag_pi G (Φ := fun ρ : {j // j ∉ A} → X =>
    exp (dilutedEnergy p θ (fun I => if Disjoint I.val A then 0 else r I) t
      ((MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => X) (· ∉ A)).symm (ρ, ε))))
    (hem.comp (measurable_id.prodMk measurable_const)).stronglyMeasurable
  have h2 := integral_diag_pi G (Φ := fun ρ : {j // j ∉ A} → X =>
    ∫ ε', exp (dilutedEnergy p θ (fun I => if Disjoint I.val A then 0 else r I) t
      ((MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => X) (· ∉ A)).symm (ρ, ε')))
      ∂(Measure.pi fun _ : {j // ¬ j ∉ A} => η))
    (hem.stronglyMeasurable.integral_prod_right' (ν := Measure.pi fun _ : {j // ¬ j ∉ A} => η))
  simp only [cavityDensity]
  rw [h1, h2]

/-- The energy of the system outside `A` is jointly measurable in the disorder of the whole system
and the spins outside `A`. -/
theorem measurable_dilutedEnergy_restrictClause_uncurry (hθm : Measurable (Function.uncurry θ))
    (A : Finset ι) :
    Measurable fun z : ({I : Finset ι // I.card = p} → ℕ × (ℕ → T)) × ({j // j ∉ A} → X) =>
      dilutedEnergy p θ (fun J => (z.1 (restrictClause A J)).1)
        (fun J => (z.1 (restrictClause A J)).2) z.2 :=
  measurable_dilutedEnergy_comp (ι := {j // j ∉ A}) p hθm
    (measurable_pi_iff.2 fun _ => (measurable_pi_apply _).comp measurable_fst) measurable_snd

/-- The cavity density under the Gibbs measure of the system outside `A` is jointly measurable in
the disorder and the spins of `A`. -/
theorem measurable_cavityDensity_tilted (hθm : Measurable (Function.uncurry θ)) (A : Finset ι)
    (η : Measure X) [IsProbabilityMeasure η] :
    Measurable fun q : ({I : Finset ι // I.card = p} → ℕ × (ℕ → T)) × ({j // ¬ j ∉ A} → X) =>
      cavityDensity p θ A η (fun I => (q.1 I).1) (fun I => (q.1 I).2)
        ((Measure.pi fun _ : {j // j ∉ A} => η).tilted (dilutedEnergy p θ
          (fun I => (q.1 (restrictClause A I)).1)
          (fun I => (q.1 (restrictClause A I)).2))) q.2 := by
  have hEcav := measurable_dilutedEnergy_restrictClause_uncurry (p := p) hθm A
  have hcost : Measurable fun z : ({I : Finset ι // I.card = p} → ℕ × (ℕ → T)) ×
      ({j // j ∉ A} → X) × ({j // ¬ j ∉ A} → X) => dilutedEnergy p θ
        (fun I => if Disjoint I.val A then 0 else (z.1 I).1) (fun I => (z.1 I).2)
        ((MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => X) (· ∉ A)).symm (z.2.1, z.2.2)) :=
    measurable_cavityEnergy hθm A measurable_fst (measurable_fst.comp measurable_snd)
      (measurable_snd.comp measurable_snd)
  have := measurable_tilted_exp_div (μ₀ := Measure.pi fun _ : {j // j ∉ A} => η)
    (E := fun (ω : {I : Finset ι // I.card = p} → ℕ × (ℕ → T)) (ρ : {j // j ∉ A} → X) =>
      dilutedEnergy p θ (fun J => (ω (restrictClause A J)).1)
      (fun J => (ω (restrictClause A J)).2) ρ)
    (W := fun (ω : {I : Finset ι // I.card = p} → ℕ × (ℕ → T)) (ρ : {j // j ∉ A} → X)
      (ε : {j // ¬ j ∉ A} → X) => dilutedEnergy p θ
          (fun I => if Disjoint I.val A then 0 else (ω I).1)
      (fun I => (ω I).2) ((MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => X) (· ∉ A)).symm
        (ρ, ε))) hEcav hcost (Measure.pi fun _ : {j // ¬ j ∉ A} => η)
  exact this

/-- The cavity density under the product of the marginals of the Gibbs measure of the system
outside `A` is jointly measurable in the disorder and the spins of `A`. -/
theorem measurable_cavityDensity_pi_marginals_tilted (hθm : Measurable (Function.uncurry θ))
    (hθ : ∀ t x, |θ t x| ≤ Sθ t) (A : Finset ι) (η : Measure X) [IsProbabilityMeasure η] :
    Measurable fun q : ({I : Finset ι // I.card = p} → ℕ × (ℕ → T)) × ({j // ¬ j ∉ A} → X) =>
      cavityDensity p θ A η (fun I => (q.1 I).1) (fun I => (q.1 I).2)
        (Measure.pi fun k : {j // j ∉ A} => ((Measure.pi fun _ : {j // j ∉ A} => η).tilted
          (dilutedEnergy p θ (fun I => (q.1 (restrictClause A I)).1)
            (fun I => (q.1 (restrictClause A I)).2))).map (fun σ => σ k)) q.2 := by
  have hEcav := measurable_dilutedEnergy_restrictClause_uncurry (p := p) hθm A
  have hcost : Measurable fun z : ({I : Finset ι // I.card = p} → ℕ × (ℕ → T)) ×
      ({j // j ∉ A} → X) × ({j // ¬ j ∉ A} → X) => dilutedEnergy p θ
        (fun I => if Disjoint I.val A then 0 else (z.1 I).1) (fun I => (z.1 I).2)
        ((MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => X) (· ∉ A)).symm (z.2.1, z.2.2)) :=
    measurable_cavityEnergy hθm A measurable_fst (measurable_fst.comp measurable_snd)
      (measurable_snd.comp measurable_snd)
  have hθm' : ∀ t, Measurable (θ t) := fun t => hθm.comp measurable_prodMk_left
  have hGp : ∀ ω : {I : Finset ι // I.card = p} → ℕ × (ℕ → T),
      IsProbabilityMeasure ((Measure.pi fun _ : {j // j ∉ A} => η).tilted (dilutedEnergy p θ
        (fun I => (ω (restrictClause A I)).1) (fun I => (ω (restrictClause A I)).2))) :=
    fun ω => isProbabilityMeasure_tilted_of_ae_le
      (measurable_dilutedEnergy p hθm' _ _).aemeasurable
      (C := ∑ I, ∑ k ∈ range (ω (restrictClause A I)).1, Sθ ((ω (restrictClause A I)).2 k))
      (ae_of_all _ fun σ => le_of_abs_le (abs_dilutedEnergy_le p θ _ _ hθ univ σ))
  have hh := measurable_pi_tilted_diag_exp_div (μ₀ := Measure.pi fun _ : {j // j ∉ A} => η)
    (E := fun (ω : {I : Finset ι // I.card = p} → ℕ × (ℕ → T)) (ρ : {j // j ∉ A} → X) =>
      dilutedEnergy p θ (fun J => (ω (restrictClause A J)).1)
      (fun J => (ω (restrictClause A J)).2) ρ)
    (W := fun (ω : {I : Finset ι // I.card = p} → ℕ × (ℕ → T)) (ρ : {j // j ∉ A} → X)
      (ε : {j // ¬ j ∉ A} → X) => dilutedEnergy p θ
        (fun I => if Disjoint I.val A then 0 else (ω I).1) (fun I => (ω I).2)
        ((MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => X) (· ∉ A)).symm (ρ, ε)))
    hEcav hcost (Measure.pi fun _ : {j // ¬ j ∉ A} => η)
  have heq : ∀ q : ({I : Finset ι // I.card = p} → ℕ × (ℕ → T)) × ({j // ¬ j ∉ A} → X),
      cavityDensity p θ A η (fun I => (q.1 I).1) (fun I => (q.1 I).2)
        (Measure.pi fun k : {j // j ∉ A} => ((Measure.pi fun _ : {j // j ∉ A} => η).tilted
          (dilutedEnergy p θ (fun I => (q.1 (restrictClause A I)).1)
            (fun I => (q.1 (restrictClause A I)).2))).map (fun σ => σ k)) q.2 =
      (∫ τ : {j // j ∉ A} → {j // j ∉ A} → X, exp (dilutedEnergy p θ
          (fun I => if Disjoint I.val A then 0 else (q.1 I).1) (fun I => (q.1 I).2)
          ((MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => X) (· ∉ A)).symm
            (fun k => τ k k, q.2)))
        ∂Measure.pi fun _ : {j // j ∉ A} => (Measure.pi fun _ : {j // j ∉ A} => η).tilted
          (dilutedEnergy p θ (fun I => (q.1 (restrictClause A I)).1)
            (fun I => (q.1 (restrictClause A I)).2))) /
        ∫ τ : {j // j ∉ A} → {j // j ∉ A} → X, ∫ ε', exp (dilutedEnergy p θ
          (fun I => if Disjoint I.val A then 0 else (q.1 I).1) (fun I => (q.1 I).2)
          ((MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => X) (· ∉ A)).symm
            (fun k => τ k k, ε'))) ∂(Measure.pi fun _ : {j // ¬ j ∉ A} => η)
          ∂Measure.pi fun _ : {j // j ∉ A} => (Measure.pi fun _ : {j // j ∉ A} => η).tilted
            (dilutedEnergy p θ (fun I => (q.1 (restrictClause A I)).1)
              (fun I => (q.1 (restrictClause A I)).2)) := fun q => by
    have := hGp q.1
    exact cavityDensity_pi_marginals hθm' A η _ _ _ q.2
  simp_rw [heq]
  exact hh

/-- **The distance between the two cavity densities is measurable in the disorder.** -/
theorem measurable_integral_abs_cavityDensity_sub (hθm : Measurable (Function.uncurry θ))
    (hθ : ∀ t x, |θ t x| ≤ Sθ t) (A : Finset ι) (η : Measure X) [IsProbabilityMeasure η] :
    Measurable fun ω : {I : Finset ι // I.card = p} → ℕ × (ℕ → T) =>
      ∫ ε, |cavityDensity p θ A η (fun I => (ω I).1) (fun I => (ω I).2)
          ((Measure.pi fun _ : {j // j ∉ A} => η).tilted (dilutedEnergy p θ
            (fun I => (ω (restrictClause A I)).1) (fun I => (ω (restrictClause A I)).2))) ε -
        cavityDensity p θ A η (fun I => (ω I).1) (fun I => (ω I).2)
          (Measure.pi fun k : {j // j ∉ A} => ((Measure.pi fun _ : {j // j ∉ A} => η).tilted
            (dilutedEnergy p θ (fun I => (ω (restrictClause A I)).1)
              (fun I => (ω (restrictClause A I)).2))).map (fun σ => σ k)) ε|
        ∂(Measure.pi fun _ : {j // ¬ j ∉ A} => η) :=
  (continuous_abs.measurable.comp ((measurable_cavityDensity_tilted hθm A η).sub
    (measurable_cavityDensity_pi_marginals_tilted hθm hθ A η))).stronglyMeasurable
    |>.integral_prod_right' (ν := Measure.pi fun _ : {j // ¬ j ∉ A} => η) |>.measurable

/-- **The distance between the two cavity densities is bounded by `2`, hence integrable** in the
disorder. -/
theorem integrable_integral_abs_cavityDensity_sub (hθm : Measurable (Function.uncurry θ))
    (hθ : ∀ t x, |θ t x| ≤ Sθ t) (A : Finset ι) (η : Measure X) [IsProbabilityMeasure η]
    (P : Measure ({I : Finset ι // I.card = p} → ℕ × (ℕ → T))) [IsFiniteMeasure P] :
    Integrable (fun ω : {I : Finset ι // I.card = p} → ℕ × (ℕ → T) =>
      ∫ ε, |cavityDensity p θ A η (fun I => (ω I).1) (fun I => (ω I).2)
          ((Measure.pi fun _ : {j // j ∉ A} => η).tilted (dilutedEnergy p θ
            (fun I => (ω (restrictClause A I)).1) (fun I => (ω (restrictClause A I)).2))) ε -
        cavityDensity p θ A η (fun I => (ω I).1) (fun I => (ω I).2)
          (Measure.pi fun k : {j // j ∉ A} => ((Measure.pi fun _ : {j // j ∉ A} => η).tilted
            (dilutedEnergy p θ (fun I => (ω (restrictClause A I)).1)
              (fun I => (ω (restrictClause A I)).2))).map (fun σ => σ k)) ε|
        ∂(Measure.pi fun _ : {j // ¬ j ∉ A} => η)) P := by
  have hθm' : ∀ t, Measurable (θ t) := fun t => hθm.comp measurable_prodMk_left
  refine Integrable.of_bound (measurable_integral_abs_cavityDensity_sub hθm hθ A η
    ).aestronglyMeasurable 2 (ae_of_all _ fun ω => ?_)
  have hGp := isProbabilityMeasure_tilted_dilutedEnergy_restrictClause hθm' hθ A η ω
  have hPp := isProbabilityMeasure_pi_map_eval ((Measure.pi fun _ : {j // j ∉ A} => η).tilted
    (dilutedEnergy p θ (fun I => (ω (restrictClause A I)).1)
      (fun I => (ω (restrictClause A I)).2)))
  rw [Real.norm_of_nonneg (integral_nonneg fun _ => abs_nonneg _)]
  exact integral_abs_cavityDensity_sub_le_two hθm' (fun _ _ => le_of_abs_le (hθ _ _)) A η _ _ _ _

end Measurability

end SpinGlasses
