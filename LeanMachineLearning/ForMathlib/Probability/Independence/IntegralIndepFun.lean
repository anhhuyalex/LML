/-
Copyright (c) 2026 LML contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML contributors
-/
module

public import Mathlib.Probability.Independence.Integration
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Probability.Independence.Process.Basic

/-!
# Integrals of functions of two independent variables

For independent random variables `X` and `Y`, the expectation of an integrable function
`H (X, Y)` is obtained by first integrating `y ↦ H (x, y)` against the law of `Y`, for fixed
`x = X ω`, and then integrating over `ω` (Fubini on the law of the pair, which is the product of
the marginal laws).

`iIndepFun.integral_finset_prod_fiber`: for a mutually independent family grouped into the fibers
of a map `b : ι → κ`, the expectation of a product of functions of distinct blocks is the product
of the expectations.
-/

@[expose] public section

open MeasureTheory

namespace ProbabilityTheory

variable {Ω α β E : Type*} [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace β]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → α} {Y : Ω → β}

/-- **Fubini for independent variables.** For independent a.e.-measurable `X, Y` and an integrand
`H` that is a.e.-strongly measurable for the product of the laws, `E H(X, Y)` is the iterated
integral `E_ω ∫ H(X ω, y) d(law Y)`. -/
theorem IndepFun.integral_comp_pair_eq_integral_integral_map' (hX : AEMeasurable X P)
    (hY : AEMeasurable Y P) (hind : IndepFun X Y P) {H : α → β → E}
    (hH : AEStronglyMeasurable (Function.uncurry H) ((P.map X).prod (P.map Y)))
    (hint : Integrable (fun ω => H (X ω) (Y ω)) P) :
    ∫ ω, H (X ω) (Y ω) ∂P = ∫ ω, ∫ y, H (X ω) y ∂(P.map Y) ∂P := by
  have hpair := (indepFun_iff_map_prod_eq_prod_map_map hX hY).1 hind
  have hXY : AEMeasurable (fun ω => (X ω, Y ω)) P := hX.prodMk hY
  rw [← hpair] at hH
  have hI : Integrable (Function.uncurry H) ((P.map X).prod (P.map Y)) := by
    rw [← hpair]
    exact (integrable_map_measure hH hXY).2 hint
  have h1 : ∫ ω, H (X ω) (Y ω) ∂P = ∫ p, Function.uncurry H p ∂(P.map X).prod (P.map Y) := by
    rw [← hpair, integral_map hXY hH]
    rfl
  rw [hpair] at hH
  have hm : AEStronglyMeasurable (fun x => ∫ y, Function.uncurry H (x, y) ∂(P.map Y))
      (P.map X) := hH.integral_prod_right'
  rw [h1, integral_prod _ hI, integral_map hX hm]
  rfl

/-- **Fubini for independent variables, measurable integrand.** -/
theorem IndepFun.integral_comp_pair_eq_integral_integral_map [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    (hind : IndepFun X Y P) {H : α → β → E} (hH : Measurable (Function.uncurry H))
    (hint : Integrable (fun ω => H (X ω) (Y ω)) P) :
    ∫ ω, H (X ω) (Y ω) ∂P = ∫ ω, ∫ y, H (X ω) y ∂(P.map Y) ∂P :=
  hind.integral_comp_pair_eq_integral_integral_map' hX hY hH.aestronglyMeasurable hint

/-- **Expectation of a product of functions of disjoint blocks.** Let `(X i)` be mutually
independent and group the indices into the fibers of `b : ι → κ`. For measurable functions
`F j` of the blocks `(X i)_{b i = j}`, the expectation of `∏_{j ∈ s} F j (block j)` is the product
of the expectations. Integrability is not needed, and the `F j` may take values in any `RCLike`
field. -/
theorem iIndepFun.integral_finset_prod_fiber {𝕜 Ω ι κ β : Type*} [RCLike 𝕜] [Countable ι]
    [MeasurableSpace Ω] {μ : Measure Ω} [MeasurableSpace β] {X : ι → Ω → β} (hX : iIndepFun X μ)
    (hm : ∀ i, AEMeasurable (X i) μ) (b : ι → κ) (F : (j : κ) → ({i // b i = j} → β) → 𝕜)
    (hF : ∀ j, Measurable (F j)) (s : Finset κ) :
    ∫ ω, ∏ j ∈ s, F j (fun i => X i ω) ∂μ = ∏ j ∈ s, ∫ ω, F j (fun i => X i ω) ∂μ := by
  classical
  have := hX.isProbabilityMeasure
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    rw [← ih]
    have hind := hX.indepFun_set₀ (I := {i | b i = a}) (J := {i | b i ∈ s})
      (Set.disjoint_left.2 fun i (hi : b i = a) (hi' : b i ∈ s) => ha (hi ▸ hi')) hm
    have hU : AEMeasurable (fun ω (i : {i | b i = a}) => X i ω) μ :=
      AEMeasurable.of_eval fun i => hm i
    have hV : AEMeasurable (fun ω (i : {i | b i ∈ s}) => X i ω) μ :=
      AEMeasurable.of_eval fun i => hm i
    let φ : ({i | b i = a} → β) → 𝕜 := fun u => F a fun i => u ⟨i.1, i.2⟩
    let ψ : ({i | b i ∈ s} → β) → 𝕜 := fun v =>
      ∏ j ∈ s.attach, F j.1 fun i => v ⟨i.1, show b i.1 ∈ s by rw [i.2]; exact j.2⟩
    have hφ : Measurable φ := (hF a).comp (Measurable.of_eval fun i => measurable_pi_apply _)
    have hψ : Measurable ψ := Finset.measurable_prod _ fun j _ =>
      (hF j.1).comp (Measurable.of_eval fun i => measurable_pi_apply _)
    have h := (hind.comp hφ hψ).integral_fun_mul_eq_mul_integral
      (hφ.comp_aemeasurable hU).aestronglyMeasurable (hψ.comp_aemeasurable hV).aestronglyMeasurable
    have e : ∀ ω, ψ (fun i => X i ω) = ∏ j ∈ s, F j (fun i => X i ω) := fun ω =>
      Finset.prod_attach s (fun j => F j fun i => X i ω)
    simpa only [Function.comp_apply, e] using h


end ProbabilityTheory
