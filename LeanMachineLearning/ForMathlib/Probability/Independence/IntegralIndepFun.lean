/-
Copyright (c) 2026 LML contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML contributors
-/
module

public import Mathlib.Probability.Distributions.Bernoulli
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
of the expectations. `iIndepFun.integral_finsetProd` is the case of single variables.

`IndepFun.integral_comp_of_hasLaw_bernoulliMeasure`: the case of a Bernoulli variable `X`, where the
outer integral is a sum of two terms.
-/

@[expose] public section

open MeasureTheory

namespace ProbabilityTheory

/-- Fubini for an observable of two independent random variables. The observable may
couple the variables. It holds for observables valued in any real Banach
space, almost everywhere measurable variables and any finite measure. -/
theorem IndepFun.integral_comp_prod
    {Ω S T E : Type*} [MeasurableSpace Ω] [MeasurableSpace S] [MeasurableSpace T]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : Measure Ω} [IsFiniteMeasure P] {Z : Ω → S} {G : Ω → T}
    (h : IndepFun Z G P) (hZ : AEMeasurable Z P) (hG : AEMeasurable G P)
    {H : S × T → E} (hH : Integrable H ((P.map Z).prod (P.map G))) :
    ∫ ω, H (Z ω, G ω) ∂P = ∫ z, ∫ g, H (z, g) ∂(P.map G) ∂(P.map Z) := by
  have hpair := (indepFun_iff_map_prod_eq_prod_map_map hZ hG).1 h
  calc
    ∫ ω, H (Z ω, G ω) ∂P = ∫ p, H p ∂(P.map fun ω => (Z ω, G ω)) :=
      (integral_map (hZ.prodMk hG) (hpair.symm ▸ hH.aestronglyMeasurable)).symm
    _ = ∫ p, H p ∂((P.map Z).prod (P.map G)) := by rw [hpair]
    _ = ∫ z, ∫ g, H (z, g) ∂(P.map G) ∂(P.map Z) := integral_prod H hH

/-- Joint integrability of an observable of independent variables is equivalent to
integrability on the product of their laws (observables valued in any normed group, almost
everywhere measurable variables, any finite measure). -/
theorem IndepFun.integrable_comp_prod_iff
    {Ω S T E : Type*} [MeasurableSpace Ω] [MeasurableSpace S] [MeasurableSpace T]
    [NormedAddCommGroup E]
    {P : Measure Ω} [IsFiniteMeasure P] {Z : Ω → S} {G : Ω → T}
    (h : IndepFun Z G P) (hZ : AEMeasurable Z P) (hG : AEMeasurable G P)
    {H : S × T → E}
    (hH : AEStronglyMeasurable H ((P.map Z).prod (P.map G))) :
    Integrable (fun ω => H (Z ω, G ω)) P ↔
      Integrable H ((P.map Z).prod (P.map G)) := by
  have hpair := (indepFun_iff_map_prod_eq_prod_map_map hZ hG).1 h
  rw [← hpair] at hH ⊢
  exact (integrable_map_measure hH (hZ.prodMk hG)).symm

variable {Ω α β E : Type*} [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace β]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → α} {Y : Ω → β}

/-- **Fubini for independent variables.** For independent a.e.-measurable `X, Y` and an integrand
`H` that is a.e.-strongly measurable for the product of the laws, `E H(X, Y)` is the iterated
integral `E_ω ∫ H(X ω, y) d(law Y)`. -/
theorem IndepFun.integral_comp_pair_eq_integral_integral_map (hX : AEMeasurable X P)
    (hY : AEMeasurable Y P) (hind : IndepFun X Y P) {H : α → β → E}
    (hH : AEStronglyMeasurable (Function.uncurry H) ((P.map X).prod (P.map Y)))
    (hint : Integrable (fun ω => H (X ω) (Y ω)) P) :
    ∫ ω, H (X ω) (Y ω) ∂P = ∫ ω, ∫ y, H (X ω) y ∂(P.map Y) ∂P := by
  exact (hind.integral_comp_prod hX hY ((hind.integrable_comp_prod_iff hX hY hH).1 hint)).trans
    (integral_map hX hH.integral_prod_right')

/-- **The mean of a function of a two-valued variable and an independent one.** If `U` takes the
value `x` with probability `p` and the value `y` with probability `1 - p`, and `V` is independent
of `U`, then `E h(U, V) = p E h(x, V) + (1 - p) E h(y, V)`. Only `h x` and `h y` have to be
integrable, and no joint measurability of `h` is needed. -/
theorem IndepFun.integral_comp_of_hasLaw_bernoulliMeasure [CompleteSpace E]
    [MeasurableSingletonClass α] {x y : α} {p : unitInterval} (hUV : IndepFun X Y P)
    (hX : HasLaw X Ber(x, y, p) P) (hY : AEMeasurable Y P) {h : α → β → E}
    (hx : Integrable (h x) (P.map Y)) (hy : Integrable (h y) (P.map Y)) :
    ∫ ω, h (X ω) (Y ω) ∂P =
      (p : ℝ) • ∫ b, h x b ∂P.map Y + (1 - p : ℝ) • ∫ b, h y b ∂P.map Y := by
  have hi {a : α} (ha : Integrable (h a) (P.map Y)) :
      Integrable (Function.uncurry h) ((Measure.dirac a).prod (P.map Y)) := by
    rw [Measure.dirac_prod]
    exact (MeasurableEmbedding.id.prodMk_left a).integrable_map_iff.2 ha
  have hint : Integrable (Function.uncurry h) ((P.map X).prod (P.map Y)) := by
    rw [hX.map_eq, bernoulliMeasure_def, Measure.add_prod]
    rw [Measure.prod_smul_left, Measure.prod_smul_left]
    exact ((hi hx).smul_measure ENNReal.coe_ne_top).add_measure
      ((hi hy).smul_measure ENNReal.coe_ne_top)
  refine (hUV.integral_comp_prod hX.aemeasurable hY hint).trans ?_
  rw [hX.map_eq, integral_bernoulliMeasure]
  simp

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
    let φ : ({i | b i = a} → β) → 𝕜 := fun u => F a fun i => u ⟨i.val, i.property⟩
    let ψ : ({i | b i ∈ s} → β) → 𝕜 := fun v =>
      ∏ j ∈ s.attach, F j.val fun i =>
          v ⟨i.val, show b i.val ∈ s by rw [i.property]; exact j.property⟩
    have hφ : Measurable φ := (hF a).comp (Measurable.of_eval fun i => measurable_pi_apply _)
    have hψ : Measurable ψ := Finset.measurable_prod _ fun j _ =>
      (hF j.val).comp (Measurable.of_eval fun i => measurable_pi_apply _)
    have h := (hind.comp hφ hψ).integral_fun_mul_eq_mul_integral
      (hφ.comp_aemeasurable hU).aestronglyMeasurable (hψ.comp_aemeasurable hV).aestronglyMeasurable
    have e : ∀ ω, ψ (fun i => X i ω) = ∏ j ∈ s, F j (fun i => X i ω) := fun ω =>
      Finset.prod_attach s (fun j => F j fun i => X i ω)
    simpa only [Function.comp_apply, e] using h

/-- The mean of a product of independent variables over a finite set of indices is the product
of the means. Only the variables of the product need to be measurable, and integrability is not
needed. -/
theorem iIndepFun.integral_finsetProd {𝕜 Ω ι : Type*} [RCLike 𝕜] [MeasurableSpace Ω]
    {μ : Measure Ω} {X : ι → Ω → 𝕜} (hX : iIndepFun X μ) (s : Finset ι)
    (hm : ∀ i ∈ s, AEMeasurable (X i) μ) :
    ∫ ω, ∏ i ∈ s, X i ω ∂μ = ∏ i ∈ s, ∫ ω, X i ω ∂μ := by
  simp only [← Finset.prod_coe_sort s]
  exact (hX.precomp (g := ((↑) : s → ι))
    Subtype.val_injective).integral_fun_prod_eq_prod_integral
      fun i ↦ (hm i i.property).aestronglyMeasurable

end ProbabilityTheory
