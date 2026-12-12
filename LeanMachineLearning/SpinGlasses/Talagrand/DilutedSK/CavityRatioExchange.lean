/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.CavityRatioRegularization
public import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.SpinIndependenceSymmetric

/-!
# The exchange identity (6.208) as a statement on the cavity ratios

Talagrand writes the Gibbs average of the system with `N + 1` sites as the cavity ratio
`⟨f⟩' = ⟨Av f ℰ⟩ / ⟨Av ℰ⟩` (6.72) and applies the symmetry between the sites `1` and `N + 1` (6.207)
to the product `∏ ⟨f_s⟩'` to get (6.208). Here the system lives on any finite linearly ordered set
`ι` with a distinguished site `a` (the new spin `ε`): the disorder of all clauses is glued from the
data `ω₁` of the clauses through `a` and the disorder `ω₀` of the smaller system on the other sites
(`glueDisorder`), the Gibbs average is the ratio of the integrals of `F ℰ` and `ℰ` against the
cavity law, and the identity holds for the product of Gibbs averages of any observables.

## Main declarations

* `SpinGlasses.integral_dilutedGibbs_glueDisorder_eq_div`: the cavity formula for the glued
  disorder, pointwise.
* `SpinGlasses.integral_prod_integral_dilutedGibbs_eq_integral_prod_div`: the mean of a product
  of Gibbs averages as the mean, over the pair `(ω₁, ω₀)`, of the product of cavity ratios.
* `SpinGlasses.MarkLawSymmetric.integral_prod_div_eval_eq`: (6.208) for the sites `a` (the cavity
  spin) and `b` (a site of the smaller system), from (6.207).

## References

* [M. Talagrand, *Mean Field Models for Spin Glasses*, Vol. I, 2011], (6.72), (6.207)--(6.208).
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory Real Function
open scoped NNReal

namespace SpinGlasses

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {p : ℕ} {T : Type*} [MeasurableSpace T]
  {θ : T → (Fin p → ℝ) → ℝ}

omit [MeasurableSpace T] in
/-- **The cavity formula for the glued disorder.** For `ω = glueDisorder ω₀ ω₁`, the Gibbs
average of a bounded measurable `F` is the ratio of the integrals of `F ℰ` and `ℰ` against the
cavity law of the smaller system `ω₀`, `ℰ = exp` of the energy of the clauses through `A` with
the data `ω₁`. -/
theorem integral_dilutedGibbs_glueDisorder_eq_div (hθm : ∀ t, Measurable (θ t))
    (hθ0 : ∀ t s, θ t s ≤ 0) (w : ℝ≥0) (A : Finset ι)
    (ω₀ : {J : Finset {j // j ∉ A} // J.card = p} → ℕ × (ℕ → T))
    (ω₁ : {I : {I : Finset ι // I.card = p} // ¬ Disjoint I.1 A} → ℕ × (ℕ → T))
    {F : (ι → ℝ) → ℝ} (hF : Measurable F) {C : ℝ} (hC : ∀ σ, |F σ| ≤ C) :
    ∫ σ, F σ ∂dilutedGibbs p θ w (glueDisorder p A ω₀ ω₁) =
      (∫ σ, F σ * exp (dilutedEnergy p θ
          (fun I => if Disjoint I.1 A then 0 else (glueDisorder p A ω₀ ω₁ I).1)
          (fun I => (glueDisorder p A ω₀ ω₁ I).2) σ)
          ∂cavityLaw p θ (gaussianReal 0 w) A (fun J => (ω₀ J).1) (fun J => (ω₀ J).2)) /
        ∫ σ, exp (dilutedEnergy p θ
          (fun I => if Disjoint I.1 A then 0 else (glueDisorder p A ω₀ ω₁ I).1)
          (fun I => (glueDisorder p A ω₀ ω₁ I).2) σ)
          ∂cavityLaw p θ (gaussianReal 0 w) A (fun J => (ω₀ J).1) (fun J => (ω₀ J).2) := by
  have hr : (fun I => (glueDisorder p A ω₀ ω₁ I).1) ∘ restrictClause A = fun J => (ω₀ J).1 :=
    funext fun J => congrArg Prod.fst (congrFun (glueDisorder_restrictClause p A ω₀ ω₁) J)
  have ht : (fun I => (glueDisorder p A ω₀ ω₁ I).2) ∘ restrictClause A = fun J => (ω₀ J).2 :=
    funext fun J => congrArg Prod.snd (congrFun (glueDisorder_restrictClause p A ω₀ ω₁) J)
  have h := integral_tilted_dilutedEnergy_eq_integral_cavityLaw_div hθm hθ0 (gaussianReal 0 w) A
    (fun I => (glueDisorder p A ω₀ ω₁ I).1) (fun I => (glueDisorder p A ω₀ ω₁ I).2) hF hC
  rw [hr, ht] at h
  exact h

/-- **The mean of a product of Gibbs averages as the mean of a product of cavity ratios.** The
disorder of all clauses is the glued pair `(ω₁, ω₀)` of independent disorders. -/
theorem integral_prod_integral_dilutedGibbs_eq_integral_prod_div {J : Type*} [Fintype J]
    (hθm : Measurable (uncurry θ)) (hθ0 : ∀ t s, θ t s ≤ 0) (ν : Measure T)
    [IsProbabilityMeasure ν] (lam w : ℝ≥0) (A : Finset ι) {F : J → (ι → ℝ) → ℝ}
    (hF : ∀ j, Measurable (F j)) {C : ℝ} (hC : ∀ j σ, |F j σ| ≤ C) :
    ∫ ω, ∏ j, ∫ σ, F j σ ∂dilutedGibbs p θ w ω ∂dilutedDisorder ι p ν lam =
      ∫ z : ({I : {I : Finset ι // I.card = p} // ¬ Disjoint I.1 A} → ℕ × (ℕ → T)) ×
            ({J : Finset {j // j ∉ A} // J.card = p} → ℕ × (ℕ → T)),
        ∏ j, (∫ σ, F j σ * exp (dilutedEnergy p θ
            (fun I => if Disjoint I.1 A then 0 else (glueDisorder p A z.2 z.1 I).1)
            (fun I => (glueDisorder p A z.2 z.1 I).2) σ)
            ∂cavityLaw p θ (gaussianReal 0 w) A (fun J => (z.2 J).1) (fun J => (z.2 J).2)) /
          (∫ σ, exp (dilutedEnergy p θ
            (fun I => if Disjoint I.1 A then 0 else (glueDisorder p A z.2 z.1 I).1)
            (fun I => (glueDisorder p A z.2 z.1 I).2) σ)
            ∂cavityLaw p θ (gaussianReal 0 w) A (fun J => (z.2 J).1) (fun J => (z.2 J).2))
        ∂((Measure.pi fun _ : {I : {I : Finset ι // I.card = p} // ¬ Disjoint I.1 A} =>
            (poissonMeasure lam).prod (Measure.infinitePi fun _ : ℕ => ν)).prod
          (Measure.pi fun _ : {J : Finset {j // j ∉ A} // J.card = p} =>
            (poissonMeasure lam).prod (Measure.infinitePi fun _ : ℕ => ν))) := by
  have hθmeas : ∀ t, Measurable (θ t) := fun t => hθm.comp measurable_prodMk_left
  have hΦ := measurePreserving_glueDisorder p A ((poissonMeasure lam).prod
    (Measure.infinitePi fun _ : ℕ => ν))
  have hg : Measurable fun ω : {I : Finset ι // I.card = p} → ℕ × (ℕ → T) =>
      ∏ j, ∫ σ, F j σ ∂dilutedGibbs p θ w ω :=
    Finset.measurable_prod _ fun j _ => measurable_integral_dilutedGibbs hθm (hF j)
  change ∫ ω, ∏ j, ∫ σ, F j σ ∂dilutedGibbs p θ w ω ∂(Measure.pi fun _ : {I : Finset ι //
    I.card = p} => (poissonMeasure lam).prod (Measure.infinitePi fun _ : ℕ => ν)) = _
  rw [← hΦ.map_eq, integral_map hΦ.measurable.aemeasurable (hΦ.map_eq ▸ hg.aestronglyMeasurable)]
  refine integral_congr_ae (ae_of_all _ fun z => Finset.prod_congr rfl fun j _ => ?_)
  exact integral_dilutedGibbs_glueDisorder_eq_div hθmeas hθ0 w A z.2 z.1 (hF j) (hC j)

/-- **(6.208): the exchange identity for the cavity ratios.** Under the symmetry of the marks,
for observables `f_j` of one spin bounded by `C`, the mean of `∏_j ⟨f_j (σ_b) ℰ⟩ / ⟨ℰ⟩` over the
pair `(ω₁, ω₀)` equals that of `∏_j ⟨Av f_j (ε) ℰ⟩ / ⟨ℰ⟩`, where the cavity spin `ε` is the spin
at the site `a`, `A = {a}` and `b` is any site (the book takes `b = 1`; it is the symmetry (6.207)
of the system with `N + 1` sites, `∏ ⟨f_j (σ_b)⟩'` and `∏ ⟨f_j (ε)⟩'`, combined with the cavity
formula). -/
theorem MarkLawSymmetric.integral_prod_div_eval_eq {J : Type*} [Fintype J] {ν : Measure T}
    [IsProbabilityMeasure ν] (h : MarkLawSymmetric p θ ν) (hθm : Measurable (uncurry θ))
    (hθ0 : ∀ t s, θ t s ≤ 0) (lam w : ℝ≥0) (a b : ι) {f : J → ℝ → ℝ}
    (hf : ∀ j, Measurable (f j)) {C : ℝ} (hC : ∀ j y, |f j y| ≤ C) :
    ∫ z : ({I : {I : Finset ι // I.card = p} // ¬ Disjoint I.1 {a}} → ℕ × (ℕ → T)) ×
            ({J : Finset {j // j ∉ ({a} : Finset ι)} // J.card = p} → ℕ × (ℕ → T)),
        ∏ j, (∫ σ, f j (σ b) * exp (dilutedEnergy p θ
            (fun I => if Disjoint I.1 {a} then 0 else (glueDisorder p {a} z.2 z.1 I).1)
            (fun I => (glueDisorder p {a} z.2 z.1 I).2) σ)
            ∂cavityLaw p θ (gaussianReal 0 w) {a} (fun J => (z.2 J).1) (fun J => (z.2 J).2)) /
          (∫ σ, exp (dilutedEnergy p θ
            (fun I => if Disjoint I.1 {a} then 0 else (glueDisorder p {a} z.2 z.1 I).1)
            (fun I => (glueDisorder p {a} z.2 z.1 I).2) σ)
            ∂cavityLaw p θ (gaussianReal 0 w) {a} (fun J => (z.2 J).1) (fun J => (z.2 J).2))
        ∂((Measure.pi fun _ : {I : {I : Finset ι // I.card = p} // ¬ Disjoint I.1 {a}} =>
            (poissonMeasure lam).prod (Measure.infinitePi fun _ : ℕ => ν)).prod
          (Measure.pi fun _ : {J : Finset {j // j ∉ ({a} : Finset ι)} // J.card = p} =>
            (poissonMeasure lam).prod (Measure.infinitePi fun _ : ℕ => ν))) =
    ∫ z : ({I : {I : Finset ι // I.card = p} // ¬ Disjoint I.1 {a}} → ℕ × (ℕ → T)) ×
            ({J : Finset {j // j ∉ ({a} : Finset ι)} // J.card = p} → ℕ × (ℕ → T)),
        ∏ j, (∫ σ, f j (σ a) * exp (dilutedEnergy p θ
            (fun I => if Disjoint I.1 {a} then 0 else (glueDisorder p {a} z.2 z.1 I).1)
            (fun I => (glueDisorder p {a} z.2 z.1 I).2) σ)
            ∂cavityLaw p θ (gaussianReal 0 w) {a} (fun J => (z.2 J).1) (fun J => (z.2 J).2)) /
          (∫ σ, exp (dilutedEnergy p θ
            (fun I => if Disjoint I.1 {a} then 0 else (glueDisorder p {a} z.2 z.1 I).1)
            (fun I => (glueDisorder p {a} z.2 z.1 I).2) σ)
            ∂cavityLaw p θ (gaussianReal 0 w) {a} (fun J => (z.2 J).1) (fun J => (z.2 J).2))
        ∂((Measure.pi fun _ : {I : {I : Finset ι // I.card = p} // ¬ Disjoint I.1 {a}} =>
            (poissonMeasure lam).prod (Measure.infinitePi fun _ : ℕ => ν)).prod
          (Measure.pi fun _ : {J : Finset {j // j ∉ ({a} : Finset ι)} // J.card = p} =>
            (poissonMeasure lam).prod (Measure.infinitePi fun _ : ℕ => ν))) := by
  have hev : ∀ x : ι, Measurable fun σ : ι → ℝ => σ x := measurable_pi_apply
  rw [← integral_prod_integral_dilutedGibbs_eq_integral_prod_div hθm hθ0 ν lam w {a}
    (F := fun j σ => f j (σ b)) (fun j => (hf j).comp (hev b)) (fun j σ => hC j _),
    ← integral_prod_integral_dilutedGibbs_eq_integral_prod_div hθm hθ0 ν lam w {a}
    (F := fun j σ => f j (σ a)) (fun j => (hf j).comp (hev a)) (fun j σ => hC j _)]
  exact h.integral_prod_integral_eval_eq hθm lam w hf a b

end SpinGlasses
