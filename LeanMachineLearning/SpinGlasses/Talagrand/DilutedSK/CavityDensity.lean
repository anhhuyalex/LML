/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.Disorder
public import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.PureState
public import LeanMachineLearning.ForMathlib.MeasureTheory.Constructions.PiDiagonal
public import LeanMachineLearning.ForMathlib.Probability.Gibbs.TiltedRatioMeasurable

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
  (∫ ρ, exp (dilutedEnergy p θ (fun I => if Disjoint I.1 A then 0 else r I) t
      ((MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => X) (· ∉ A)).symm (ρ, ε))) ∂μ) /
    ∫ ρ, ∫ ε', exp (dilutedEnergy p θ (fun I => if Disjoint I.1 A then 0 else r I) t
      ((MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => X) (· ∉ A)).symm (ρ, ε')))
      ∂(Measure.pi fun _ : {j // ¬ j ∉ A} => η) ∂μ

section Congruence

variable {p : ℕ} {θ : T → (Fin p → X) → ℝ}

omit [Fintype ι] [MeasurableSpace X] in
/-- The cavity energy only depends on the counts and parameters of the clauses that meet `A`. -/
theorem dilutedEnergy_cavity_eq_of_meeting_eq [Fintype ι] (A : Finset ι)
    {r r' : {I : Finset ι // I.card = p} → ℕ} {t t' : {I : Finset ι // I.card = p} → ℕ → T}
    (hr : ∀ I : {I : Finset ι // I.card = p}, ¬ Disjoint I.1 A → r I = r' I)
    (ht : ∀ I : {I : Finset ι // I.card = p}, ¬ Disjoint I.1 A → ∀ k < r I, t I k = t' I k)
    (σ : ι → X) :
    dilutedEnergy p θ (fun I => if Disjoint I.1 A then 0 else r I) t σ =
      dilutedEnergy p θ (fun I => if Disjoint I.1 A then 0 else r' I) t' σ := by
  have hfun : (fun I : {I : Finset ι // I.card = p} => if Disjoint I.1 A then 0 else r I) =
      fun I => if Disjoint I.1 A then 0 else r' I := funext fun I => by
    by_cases h : Disjoint I.1 A
    · simp [h]
    · simp [h, hr I h]
  rw [hfun]
  refine dilutedEnergy_congr_param p θ _ (fun I k hk => ?_) σ
  by_cases h : Disjoint I.1 A
  · simp [h] at hk
  · simp only [h, ↓reduceIte] at hk
    exact ht I h k ((hr I h).symm ▸ hk)

omit [Fintype ι] in
/-- The cavity density only depends on the counts and parameters of the clauses that meet `A`. -/
theorem cavityDensity_congr [Fintype ι] (A : Finset ι) (η : Measure X)
    {r r' : {I : Finset ι // I.card = p} → ℕ} {t t' : {I : Finset ι // I.card = p} → ℕ → T}
    (hr : ∀ I : {I : Finset ι // I.card = p}, ¬ Disjoint I.1 A → r I = r' I)
    (ht : ∀ I : {I : Finset ι // I.card = p}, ¬ Disjoint I.1 A → ∀ k < r I, t I k = t' I k)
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

/-- **The density of the removed spins is a probability density** with respect to `η^{⊗ A}`: it is
nonnegative and integrates to `1`, for a probability measure `μ` outside `A`. -/
theorem integral_cavityDensity (hθm : ∀ t, Measurable (θ t)) (hθ : ∀ t x, |θ t x| ≤ Sθ t)
    (A : Finset ι) (η : Measure X) [IsProbabilityMeasure η]
    (r : {I : Finset ι // I.card = p} → ℕ) (t : {I : Finset ι // I.card = p} → ℕ → T)
    (μ : Measure ({j // j ∉ A} → X)) [IsProbabilityMeasure μ] :
    ∫ ε, cavityDensity p θ A η r t μ ε ∂(Measure.pi fun _ : {j // ¬ j ∉ A} => η) = 1 := by
  set e := fun z : ({j // j ∉ A} → X) × ({j // ¬ j ∉ A} → X) =>
    exp (dilutedEnergy p θ (fun I => if Disjoint I.1 A then 0 else r I) t
      ((MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => X) (· ∉ A)).symm z)) with he
  set C := ∑ I, ∑ k ∈ range (if Disjoint I.1 A then 0 else r I), Sθ (t I k) with hC
  have hem : Measurable e := measurable_exp.comp ((measurable_dilutedEnergy p hθm _ t).comp
    (MeasurableEquiv.measurable _))
  have heb : ∀ z, exp (-C) ≤ e z ∧ e z ≤ exp C := fun z => by
    have h := abs_dilutedEnergy_le p θ (fun I => if Disjoint I.1 A then 0 else r I) t hθ univ
      ((MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => X) (· ∉ A)).symm z)
    rw [abs_le] at h
    exact ⟨exp_le_exp.2 h.1, exp_le_exp.2 h.2⟩
  have hnorm : ∀ z, ‖e z‖ ≤ exp C := fun z => by
    rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]; exact (heb z).2
  set η' := Measure.pi fun _ : {j // ¬ j ∉ A} => η
  have hint : Integrable e (μ.prod η') :=
    Integrable.of_bound hem.aestronglyMeasurable (exp C) (ae_of_all _ hnorm)
  have hZ : ∫ ρ, ∫ ε', e (ρ, ε') ∂η' ∂μ = ∫ ε, ∫ ρ, e (ρ, ε) ∂μ ∂η' :=
    integral_integral_swap hint
  have hZpos : 0 < ∫ ρ, ∫ ε', e (ρ, ε') ∂η' ∂μ := by
    have : exp (-C) ≤ ∫ ρ, ∫ ε', e (ρ, ε') ∂η' ∂μ := by
      calc exp (-C) = ∫ _ : {j // j ∉ A} → X, exp (-C) ∂μ := by simp
        _ ≤ _ := integral_mono (integrable_const _) hint.integral_prod_left (fun ρ => by
          calc exp (-C) = ∫ _ : {j // ¬ j ∉ A} → X, exp (-C) ∂η' := by simp
            _ ≤ _ := integral_mono (integrable_const _)
              (Integrable.of_bound
                (hem.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
                (exp C) (ae_of_all _ fun ε' => hnorm (ρ, ε')))
              fun ε' => (heb (ρ, ε')).1)
    exact lt_of_lt_of_le (exp_pos _) this
  simp only [cavityDensity]
  change ∫ ε, (∫ ρ, e (ρ, ε) ∂μ) / ∫ ρ, ∫ ε', e (ρ, ε') ∂η' ∂μ ∂η' = 1
  rw [integral_div, ← hZ, div_self hZpos.ne']

/-- The cavity density is bounded by `exp (2 ∑ S)`, hence integrable. -/
theorem integrable_cavityDensity (hθm : ∀ t, Measurable (θ t)) (hθ : ∀ t x, |θ t x| ≤ Sθ t)
    (A : Finset ι) (η : Measure X) [IsProbabilityMeasure η]
    (r : {I : Finset ι // I.card = p} → ℕ) (t : {I : Finset ι // I.card = p} → ℕ → T)
    (μ : Measure ({j // j ∉ A} → X)) [IsProbabilityMeasure μ] :
    Integrable (cavityDensity p θ A η r t μ) (Measure.pi fun _ : {j // ¬ j ∉ A} => η) := by
  set e := fun z : ({j // j ∉ A} → X) × ({j // ¬ j ∉ A} → X) =>
    exp (dilutedEnergy p θ (fun I => if Disjoint I.1 A then 0 else r I) t
      ((MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => X) (· ∉ A)).symm z)) with he
  set C := ∑ I, ∑ k ∈ range (if Disjoint I.1 A then 0 else r I), Sθ (t I k) with hC
  have hem : Measurable e := measurable_exp.comp ((measurable_dilutedEnergy p hθm _ t).comp
    (MeasurableEquiv.measurable _))
  have heb : ∀ z, exp (-C) ≤ e z ∧ e z ≤ exp C := fun z => by
    have h := abs_dilutedEnergy_le p θ (fun I => if Disjoint I.1 A then 0 else r I) t hθ univ
      ((MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => X) (· ∉ A)).symm z)
    rw [abs_le] at h
    exact ⟨exp_le_exp.2 h.1, exp_le_exp.2 h.2⟩
  have hnorm : ∀ z, ‖e z‖ ≤ exp C := fun z => by
    rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]; exact (heb z).2
  set η' := Measure.pi fun _ : {j // ¬ j ∉ A} => η
  have hint : Integrable e (μ.prod η') :=
    Integrable.of_bound hem.aestronglyMeasurable (exp C) (ae_of_all _ hnorm)
  have hZ : exp (-C) ≤ ∫ ρ, ∫ ε', e (ρ, ε') ∂η' ∂μ := by
    calc exp (-C) = ∫ _ : {j // j ∉ A} → X, exp (-C) ∂μ := by simp
      _ ≤ _ := integral_mono (integrable_const _) hint.integral_prod_left (fun ρ => by
        calc exp (-C) = ∫ _ : {j // ¬ j ∉ A} → X, exp (-C) ∂η' := by simp
          _ ≤ _ := integral_mono (integrable_const _)
            (Integrable.of_bound
                (hem.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
              (exp C) (ae_of_all _ fun ε' => hnorm (ρ, ε')))
            fun ε' => (heb (ρ, ε')).1)
  have hN : ∀ ε, ∫ ρ, e (ρ, ε) ∂μ ≤ exp C := fun ε => by
    calc _ ≤ ∫ _ : {j // j ∉ A} → X, exp C ∂μ := integral_mono_of_nonneg
          (ae_of_all _ fun ρ => (exp_pos _).le) (integrable_const _)
          (ae_of_all _ fun ρ => (heb (ρ, ε)).2)
      _ = exp C := by simp
  have hmeas : Measurable fun ε => ∫ ρ, e (ρ, ε) ∂μ :=
    (hem.stronglyMeasurable.integral_prod_left' (μ := μ)).measurable
  refine Integrable.of_bound (C := exp C / exp (-C)) (hmeas.div_const _).aestronglyMeasurable
    (ae_of_all _ fun ε => ?_)
  simp only [cavityDensity]
  change ‖(∫ ρ, e (ρ, ε) ∂μ) / ∫ ρ, ∫ ε', e (ρ, ε') ∂η' ∂μ‖ ≤ _
  have h0 : 0 ≤ ∫ ρ, e (ρ, ε) ∂μ := integral_nonneg fun ρ => (exp_pos _).le
  rw [Real.norm_of_nonneg (div_nonneg h0 ((exp_pos _).le.trans hZ))]
  exact div_le_div₀ (exp_pos _).le (hN ε) (exp_pos _) hZ

/-- Two cavity densities (probability densities with respect to `η^{⊗ A}`) are at `L¹` distance at
most `2`. -/
theorem integral_abs_cavityDensity_sub_le_two (hθm : ∀ t, Measurable (θ t))
    (hθ : ∀ t x, |θ t x| ≤ Sθ t) (A : Finset ι) (η : Measure X) [IsProbabilityMeasure η]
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
    (hθ : ∀ t x, |θ t x| ≤ Sθ t) (A : Finset ι) (η : Measure X) [IsProbabilityMeasure η]
    (r : {I : Finset ι // I.card = p} → ℕ) (t : {I : Finset ι // I.card = p} → ℕ → T)
    (μ : Measure ({j // j ∉ A} → X)) [IsProbabilityMeasure μ] {s : ({j // ¬ j ∉ A} → X) → ℝ}
    (hs : Measurable s) {M : ℝ} (hsM : ∀ ε, |s ε| ≤ M) :
    (∫ ρ, ∫ ε, s ε * exp (dilutedEnergy p θ (fun I => if Disjoint I.1 A then 0 else r I) t
        ((MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => X) (· ∉ A)).symm (ρ, ε)))
        ∂(Measure.pi fun _ : {j // ¬ j ∉ A} => η) ∂μ) /
      (∫ ρ, ∫ ε', exp (dilutedEnergy p θ (fun I => if Disjoint I.1 A then 0 else r I) t
        ((MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => X) (· ∉ A)).symm (ρ, ε')))
        ∂(Measure.pi fun _ : {j // ¬ j ∉ A} => η) ∂μ) =
    ∫ ε, s ε * cavityDensity p θ A η r t μ ε ∂(Measure.pi fun _ : {j // ¬ j ∉ A} => η) := by
  set e := fun z : ({j // j ∉ A} → X) × ({j // ¬ j ∉ A} → X) =>
    exp (dilutedEnergy p θ (fun I => if Disjoint I.1 A then 0 else r I) t
      ((MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => X) (· ∉ A)).symm z)) with he
  set C := ∑ I, ∑ k ∈ range (if Disjoint I.1 A then 0 else r I), Sθ (t I k) with hC
  have hem : Measurable e := measurable_exp.comp ((measurable_dilutedEnergy p hθm _ t).comp
    (MeasurableEquiv.measurable _))
  have heb : ∀ z, e z ≤ exp C := fun z => by
    have h := abs_dilutedEnergy_le p θ (fun I => if Disjoint I.1 A then 0 else r I) t hθ univ
      ((MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => X) (· ∉ A)).symm z)
    exact exp_le_exp.2 (le_of_abs_le h)
  set η' := Measure.pi fun _ : {j // ¬ j ∉ A} => η
  have hint : Integrable (fun z : ({j // j ∉ A} → X) × ({j // ¬ j ∉ A} → X) => s z.2 * e z)
      (μ.prod η') :=
    Integrable.of_bound ((hs.comp measurable_snd).mul hem).aestronglyMeasurable (M * exp C)
      (ae_of_all _ fun z => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (exp_pos _)]
        exact mul_le_mul (hsM z.2) (heb z) (exp_pos _).le ((abs_nonneg _).trans (hsM z.2)))
  have hswap : ∫ ρ, ∫ ε, s ε * e (ρ, ε) ∂η' ∂μ = ∫ ε, ∫ ρ, s ε * e (ρ, ε) ∂μ ∂η' :=
    integral_integral_swap hint
  simp only [cavityDensity]
  change (∫ ρ, ∫ ε, s ε * e (ρ, ε) ∂η' ∂μ) / (∫ ρ, ∫ ε', e (ρ, ε') ∂η' ∂μ) =
    ∫ ε, s ε * ((∫ ρ, e (ρ, ε) ∂μ) / ∫ ρ, ∫ ε', e (ρ, ε') ∂η' ∂μ) ∂η'
  rw [hswap, ← integral_div]
  refine integral_congr_ae (ae_of_all _ fun ε => ?_)
  simp only
  rw [integral_const_mul, mul_div_assoc]

end Normalization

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
      dilutedEnergy p θ (fun I => if Disjoint I.1 A then 0 else (ω z I).1) (fun I => (ω z I).2)
        ((MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => X) (· ∉ A)).symm (ρ z, ε z)) := by
  have hg : Measurable fun z : Λ =>
      ((fun I => if Disjoint I.1 A then 0 else (ω z I).1, (fun I => (ω z I).2,
        (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => X) (· ∉ A)).symm (ρ z, ε z))) :
        ({I : Finset ι // I.card = p} → ℕ) ×
          (({I : Finset ι // I.card = p} → ℕ → T) × (ι → X))) := by
    refine Measurable.prodMk ?_ (Measurable.prodMk ?_ ?_)
    · refine measurable_pi_iff.2 fun I => ?_
      by_cases hI : Disjoint I.1 A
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
          (fun I => if Disjoint I.1 A then 0 else r I) t
          ((MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => X) (· ∉ A)).symm
            (fun k => τ k k, ε))) ∂Measure.pi fun _ : {j // j ∉ A} => G) /
        ∫ τ : {j // j ∉ A} → {j // j ∉ A} → X, ∫ ε', exp (dilutedEnergy p θ
          (fun I => if Disjoint I.1 A then 0 else r I) t
          ((MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => X) (· ∉ A)).symm
            (fun k => τ k k, ε'))) ∂(Measure.pi fun _ : {j // ¬ j ∉ A} => η)
          ∂Measure.pi fun _ : {j // j ∉ A} => G := by
  have hem : Measurable fun z : ({j // j ∉ A} → X) × ({j // ¬ j ∉ A} → X) =>
      exp (dilutedEnergy p θ (fun I => if Disjoint I.1 A then 0 else r I) t
        ((MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => X) (· ∉ A)).symm z)) :=
    measurable_exp.comp ((measurable_dilutedEnergy p hθm _ t).comp
      (MeasurableEquiv.measurable _))
  have h1 := integral_diag_pi G (Φ := fun ρ : {j // j ∉ A} → X =>
    exp (dilutedEnergy p θ (fun I => if Disjoint I.1 A then 0 else r I) t
      ((MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => X) (· ∉ A)).symm (ρ, ε))))
    (hem.comp (measurable_id.prodMk measurable_const)).stronglyMeasurable
  have h2 := integral_diag_pi G (Φ := fun ρ : {j // j ∉ A} → X =>
    ∫ ε', exp (dilutedEnergy p θ (fun I => if Disjoint I.1 A then 0 else r I) t
      ((MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => X) (· ∉ A)).symm (ρ, ε')))
      ∂(Measure.pi fun _ : {j // ¬ j ∉ A} => η))
    (hem.stronglyMeasurable.integral_prod_right' (ν := Measure.pi fun _ : {j // ¬ j ∉ A} => η))
  simp only [cavityDensity]
  rw [h1, h2]

/-- The cavity density under the Gibbs measure of the system outside `A` is jointly measurable in
the disorder and the spins of `A`. -/
theorem measurable_cavityDensity_tilted (hθm : Measurable (Function.uncurry θ)) (A : Finset ι)
    (η : Measure X) [IsProbabilityMeasure η] :
    Measurable fun q : ({I : Finset ι // I.card = p} → ℕ × (ℕ → T)) × ({j // ¬ j ∉ A} → X) =>
      cavityDensity p θ A η (fun I => (q.1 I).1) (fun I => (q.1 I).2)
        ((Measure.pi fun _ : {j // j ∉ A} => η).tilted (dilutedEnergy p θ
          (fun I => (q.1 (restrictClause A I)).1)
          (fun I => (q.1 (restrictClause A I)).2))) q.2 := by
  have hz : Measurable fun z : ({I : Finset ι // I.card = p} → ℕ × (ℕ → T)) ×
      ({j // j ∉ A} → X) =>
      ((fun J => (z.1 (restrictClause A J)).1, (fun J => (z.1 (restrictClause A J)).2, z.2)) :
        ({J : Finset {j // j ∉ A} // J.card = p} → ℕ) ×
          (({J : Finset {j // j ∉ A} // J.card = p} → ℕ → T) × ({j // j ∉ A} → X))) :=
    (measurable_pi_iff.2 fun J => measurable_fst.comp ((measurable_pi_apply _).comp
      measurable_fst)).prodMk ((measurable_pi_iff.2 fun J => measurable_snd.comp
        ((measurable_pi_apply _).comp measurable_fst)).prodMk measurable_snd)
  have hEcav : Measurable fun z : ({I : Finset ι // I.card = p} → ℕ × (ℕ → T)) ×
      ({j // j ∉ A} → X) => dilutedEnergy p θ (fun J => (z.1 (restrictClause A J)).1)
        (fun J => (z.1 (restrictClause A J)).2) z.2 :=
    (measurable_dilutedEnergy_uncurry (ι := {j // j ∉ A}) p hθm).comp hz
  have hcost : Measurable fun z : ({I : Finset ι // I.card = p} → ℕ × (ℕ → T)) ×
      ({j // j ∉ A} → X) × ({j // ¬ j ∉ A} → X) => dilutedEnergy p θ
        (fun I => if Disjoint I.1 A then 0 else (z.1 I).1) (fun I => (z.1 I).2)
        ((MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => X) (· ∉ A)).symm (z.2.1, z.2.2)) :=
    measurable_cavityEnergy hθm A measurable_fst (measurable_fst.comp measurable_snd)
      (measurable_snd.comp measurable_snd)
  have := measurable_tilted_exp_div (μ₀ := Measure.pi fun _ : {j // j ∉ A} => η)
    (E := fun (ω : {I : Finset ι // I.card = p} → ℕ × (ℕ → T)) (ρ : {j // j ∉ A} → X) =>
      dilutedEnergy p θ (fun J => (ω (restrictClause A J)).1)
      (fun J => (ω (restrictClause A J)).2) ρ)
    (W := fun (ω : {I : Finset ι // I.card = p} → ℕ × (ℕ → T)) (ρ : {j // j ∉ A} → X)
      (ε : {j // ¬ j ∉ A} → X) => dilutedEnergy p θ (fun I => if Disjoint I.1 A then 0 else (ω I).1)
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
  have hz : Measurable fun z : ({I : Finset ι // I.card = p} → ℕ × (ℕ → T)) ×
      ({j // j ∉ A} → X) =>
      ((fun J => (z.1 (restrictClause A J)).1, (fun J => (z.1 (restrictClause A J)).2, z.2)) :
        ({J : Finset {j // j ∉ A} // J.card = p} → ℕ) ×
          (({J : Finset {j // j ∉ A} // J.card = p} → ℕ → T) × ({j // j ∉ A} → X))) :=
    (measurable_pi_iff.2 fun J => measurable_fst.comp ((measurable_pi_apply _).comp
      measurable_fst)).prodMk ((measurable_pi_iff.2 fun J => measurable_snd.comp
        ((measurable_pi_apply _).comp measurable_fst)).prodMk measurable_snd)
  have hEcav : Measurable fun z : ({I : Finset ι // I.card = p} → ℕ × (ℕ → T)) ×
      ({j // j ∉ A} → X) => dilutedEnergy p θ (fun J => (z.1 (restrictClause A J)).1)
        (fun J => (z.1 (restrictClause A J)).2) z.2 :=
    (measurable_dilutedEnergy_uncurry (ι := {j // j ∉ A}) p hθm).comp hz
  have hcost : Measurable fun z : ({I : Finset ι // I.card = p} → ℕ × (ℕ → T)) ×
      ({j // j ∉ A} → X) × ({j // ¬ j ∉ A} → X) => dilutedEnergy p θ
        (fun I => if Disjoint I.1 A then 0 else (z.1 I).1) (fun I => (z.1 I).2)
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
        (fun I => if Disjoint I.1 A then 0 else (ω I).1) (fun I => (ω I).2)
        ((MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => X) (· ∉ A)).symm (ρ, ε)))
    hEcav hcost (Measure.pi fun _ : {j // ¬ j ∉ A} => η)
  have heq : ∀ q : ({I : Finset ι // I.card = p} → ℕ × (ℕ → T)) × ({j // ¬ j ∉ A} → X),
      cavityDensity p θ A η (fun I => (q.1 I).1) (fun I => (q.1 I).2)
        (Measure.pi fun k : {j // j ∉ A} => ((Measure.pi fun _ : {j // j ∉ A} => η).tilted
          (dilutedEnergy p θ (fun I => (q.1 (restrictClause A I)).1)
            (fun I => (q.1 (restrictClause A I)).2))).map (fun σ => σ k)) q.2 =
      (∫ τ : {j // j ∉ A} → {j // j ∉ A} → X, exp (dilutedEnergy p θ
          (fun I => if Disjoint I.1 A then 0 else (q.1 I).1) (fun I => (q.1 I).2)
          ((MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => X) (· ∉ A)).symm
            (fun k => τ k k, q.2)))
        ∂Measure.pi fun _ : {j // j ∉ A} => (Measure.pi fun _ : {j // j ∉ A} => η).tilted
          (dilutedEnergy p θ (fun I => (q.1 (restrictClause A I)).1)
            (fun I => (q.1 (restrictClause A I)).2))) /
        ∫ τ : {j // j ∉ A} → {j // j ∉ A} → X, ∫ ε', exp (dilutedEnergy p θ
          (fun I => if Disjoint I.1 A then 0 else (q.1 I).1) (fun I => (q.1 I).2)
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
  have hGp : IsProbabilityMeasure ((Measure.pi fun _ : {j // j ∉ A} => η).tilted
      (dilutedEnergy p θ (fun I => (ω (restrictClause A I)).1)
        (fun I => (ω (restrictClause A I)).2))) :=
    isProbabilityMeasure_tilted_of_ae_le (measurable_dilutedEnergy p hθm' _ _).aemeasurable
      (C := ∑ I, ∑ k ∈ range (ω (restrictClause A I)).1, Sθ ((ω (restrictClause A I)).2 k))
      (ae_of_all _ fun σ => le_of_abs_le (abs_dilutedEnergy_le p θ _ _ hθ univ σ))
  have hPp : IsProbabilityMeasure (Measure.pi fun k : {j // j ∉ A} =>
      ((Measure.pi fun _ : {j // j ∉ A} => η).tilted (dilutedEnergy p θ
        (fun I => (ω (restrictClause A I)).1) (fun I => (ω (restrictClause A I)).2))).map
          (fun σ => σ k)) := by
    have : ∀ k, IsProbabilityMeasure (((Measure.pi fun _ : {j // j ∉ A} => η).tilted
        (dilutedEnergy p θ (fun I => (ω (restrictClause A I)).1)
          (fun I => (ω (restrictClause A I)).2))).map (fun σ : {j // j ∉ A} → X => σ k)) :=
      fun k => (Measure.isProbabilityMeasure_map_iff (measurable_pi_apply k).aemeasurable).2
        inferInstance
    infer_instance
  rw [Real.norm_of_nonneg (integral_nonneg fun _ => abs_nonneg _)]
  exact integral_abs_cavityDensity_sub_le_two hθm' hθ A η _ _ _ _

end Measurability

end SpinGlasses
