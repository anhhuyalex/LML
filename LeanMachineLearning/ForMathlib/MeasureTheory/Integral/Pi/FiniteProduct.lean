/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import TauCeti.MeasureTheory.Integral.Pi

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Finite products and sums under Bochner integration

Generic lemmas for integrating products of finite sums and products of coordinate functions.
Summand types and coordinate spaces may be dependent. No model-specific assumptions are used.

* `MeasureTheory.integrable_integral_of_finite`, `MeasureTheory.integral_integral_swap_of_finite`:
  an integral against a finite measure on a finite discrete space is a finite weighted sum, so it
  commutes with an outer integral as soon as each coordinate is integrable (no joint
  integrability needed).
* `MeasureTheory.integrable_and_integral_mul_prod_erase`: a product with one distinguished factor,
  for σ-finite measures.
* `MeasureTheory.integral_pi_mul_of_update_eq`: a function of one coordinate and a function that
  does not depend on this coordinate have the product of their means as mean.
* `MeasureTheory.integral_pi_mul_of_ne`: two distinct coordinates are independent.
-/

@[expose] public section

open MeasureTheory Finset

namespace MeasureTheory

/-- **The integral of a product with one distinguished factor.** With respect to a product of
σ-finite measures, `x ↦ F (x i) * ∏ j ≠ i, f j (x j)` is integrable if `F` and the functions `f j`
for `j ≠ i` are integrable, and its integral is the product of the integrals. -/
theorem integrable_and_integral_mul_prod_erase {ι 𝕜 : Type*} [Fintype ι] [DecidableEq ι]
    [RCLike 𝕜] {E : ι → Type*} [∀ i, MeasurableSpace (E i)] {μ : ∀ i, Measure (E i)}
    [∀ i, SigmaFinite (μ i)] (i : ι) {F : E i → 𝕜} {f : ∀ i, E i → 𝕜} (hF : Integrable F (μ i))
    (hf : ∀ j ≠ i, Integrable (f j) (μ j)) :
    Integrable (fun x => F (x i) * ∏ j ∈ univ.erase i, f j (x j)) (Measure.pi μ) ∧
      ∫ x, F (x i) * ∏ j ∈ univ.erase i, f j (x j) ∂Measure.pi μ =
        (∫ t, F t ∂μ i) * ∏ j ∈ univ.erase i, ∫ t, f j t ∂μ j := by
  have h1 : (fun x : ∀ i, E i => F (x i) * ∏ j ∈ univ.erase i, f j (x j)) =
      fun x => ∏ j, Function.update f i F j (x j) := by
    funext x
    rw [← mul_prod_erase _ _ (mem_univ i), Function.update_self]
    congr 1
    exact Finset.prod_congr rfl fun j hj => by rw [Function.update_of_ne (ne_of_mem_erase hj)]
  rw [h1]
  refine ⟨.fintype_prod_dep fun j => ?_, ?_⟩
  · obtain rfl | hj := eq_or_ne j i
    · rwa [Function.update_self]
    · rw [Function.update_of_ne hj]
      exact hf j hj
  · rw [integral_fintype_prod_eq_prod, ← mul_prod_erase _ _ (mem_univ i), Function.update_self]
    congr 1
    exact Finset.prod_congr rfl fun j hj => by rw [Function.update_of_ne (ne_of_mem_erase hj)]

/-- **Integrating out one coordinate of a product measure.** If `g` does not depend on the
coordinate `i`, then `∫ f (x i) * g x = (∫ f) * ∫ g`. No integrability is needed: if one factor is
not integrable, then both sides are `0`. -/
theorem integral_pi_mul_of_update_eq {ι 𝕜 : Type*} [Fintype ι] [DecidableEq ι] [RCLike 𝕜]
    {E : ι → Type*} [∀ i, MeasurableSpace (E i)] (μ : ∀ i, Measure (E i))
    [∀ i, IsProbabilityMeasure (μ i)] (i : ι) (f : E i → 𝕜) {g : (∀ i, E i) → 𝕜}
    (hg : ∀ x t, g (Function.update x i t) = g x) :
    ∫ x, f (x i) * g x ∂Measure.pi μ = (∫ t, f t ∂μ i) * ∫ x, g x ∂Measure.pi μ := by
  have c (j : ι) : E j := (μ j).nonempty_of_neZero.some
  have e := measurePreserving_piEquivPiSubtypeProd μ (· = i)
  set G : (∀ j : {j // ¬j = i}, E j) → 𝕜 := fun b =>
    g ((MeasurableEquiv.piEquivPiSubtypeProd E (· = i)).symm (fun j => c j, b)) with hG
  have hgG (x : ∀ i, E i) : g x = G (MeasurableEquiv.piEquivPiSubtypeProd E (· = i) x).2 := by
    rw [hG, ← hg x (c i)]
    congr 1
    ext j
    by_cases hj : j = i
    · subst hj
      simp [MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd]
    · simp [MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd, hj]
  have h1 := e.integral_comp' fun p => f (p.1 ⟨i, rfl⟩) * G p.2
  have h2 := e.integral_comp' fun p => G p.2
  simp only [← hgG] at h1 h2
  rw [h2, integral_fun_snd, probReal_univ, one_smul]
  refine h1.trans
    ((integral_prod_mul (fun a : ∀ j : {j // j = i}, E j => f (a ⟨i, rfl⟩)) G).trans ?_)
  congr 1
  rw [Subsingleton.elim (Subtype.fintype (· = i)) (Fintype.subtypeEq i)]
  exact (measurePreserving_piUnique fun j : {j // j = i} => μ j).integral_comp' f

/-- **Two distinct coordinates of a product measure are independent:** the mean of
`f (x i) * g (x j)` is the product of the means. The coordinates may have different laws, and `f`
and `g` need not be measurable. This is the case of probability measures of
`TauCeti.integral_comp_eval_mul_comp_eval`, where the masses of the other factors are `1`. -/
theorem integral_pi_mul_of_ne {ι 𝕜 : Type*} [Fintype ι] [RCLike 𝕜] {E : ι → Type*}
    [∀ i, MeasurableSpace (E i)] (μ : ∀ i, Measure (E i)) [∀ i, IsProbabilityMeasure (μ i)]
    {i j : ι} (hij : i ≠ j) (f : E i → 𝕜) (g : E j → 𝕜) :
    ∫ x, f (x i) * g (x j) ∂Measure.pi μ = (∫ t, f t ∂μ i) * ∫ t, g t ∂μ j := by
  classical
  simp [TauCeti.integral_comp_eval_mul_comp_eval μ hij]

section FiniteInner

variable {β Ω E : Type*} [MeasurableSpace β] [Finite β] [MeasurableSingletonClass β]
  [MeasurableSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (ν : Measure β)
  [IsFiniteMeasure ν]
  {P : Measure Ω} {Θ : β → Ω → E}

/-- An average against a finite measure on a finite space of coordinatewise integrable functions
is integrable. -/
theorem integrable_integral_of_finite (h : ∀ b, Integrable (Θ b) P) :
    Integrable (fun ω => ∫ b, Θ b ω ∂ν) P := by
  have := Fintype.ofFinite β
  simp_rw [fun ω => integral_fintype (μ := ν) (f := fun b => Θ b ω) Integrable.of_finite]
  exact integrable_finsetSum _ fun b _ => (h b).smul _

/-- **Fubini for a finite inner measure.** For a finite measure on a finite space, the outer
integral commutes with the inner one as soon as each coordinate is integrable. -/
theorem integral_integral_swap_of_finite (h : ∀ b, Integrable (Θ b) P) :
    ∫ ω, ∫ b, Θ b ω ∂ν ∂P = ∫ b, ∫ ω, Θ b ω ∂P ∂ν := by
  have := Fintype.ofFinite β
  simp_rw [fun ω => integral_fintype (μ := ν) (f := fun b => Θ b ω) Integrable.of_finite]
  rw [integral_finsetSum _ fun b _ => (h b).fun_smul _, integral_fintype (μ := ν)
    Integrable.of_finite]
  simp_rw [integral_smul]

end FiniteInner

/-- **Integral of a product of finite sums.** A product of finite linear combinations
integrates as a sum over multi-indices of the weighted products of integrals, provided
the weighted products are integrable. Summand types may depend on the factor. -/
theorem integral_prod_sum {Ω J 𝕜 : Type*} [MeasurableSpace Ω] [Fintype J] [DecidableEq J]
    [RCLike 𝕜] {M : J → Type*} [∀ j, Fintype (M j)] (μ : Measure Ω)
    (γ : (j : J) → M j → 𝕜) (F : (j : J) → M j → Ω → 𝕜)
    (h : ∀ t : (j : J) → M j,
      Integrable (fun ω => (∏ j, γ j (t j)) * ∏ j, F j (t j) ω) μ) :
    (∫ ω, ∏ j, ∑ m, γ j m * F j m ω ∂μ) =
      ∑ t : (j : J) → M j, (∏ j, γ j (t j)) * ∫ ω, ∏ j, F j (t j) ω ∂μ := by
  have hexp (ω : Ω) : (∏ j, ∑ m, γ j m * F j m ω) =
      ∑ t : (j : J) → M j, (∏ j, γ j (t j)) * ∏ j, F j (t j) ω := by
    rw [prod_univ_sum (fun _ => univ), Fintype.piFinset_univ]
    exact sum_congr rfl fun _ _ => prod_mul_distrib
  simp_rw [hexp]
  rw [integral_finsetSum _ fun t _ => h t]
  simp_rw [integral_const_mul]

/-- **Integrability of a product of coordinate functions with repeated indices.**
A product of coordinate functions is integrable against a product measure if each coordinate
function raised to the cardinality of its fiber is integrable. Valid for dependent coordinate
spaces and values in any normed commutative ring. -/
theorem integrable_prod_pi_dep_natCard {D J K : Type*} [Fintype D] [Fintype J]
    [NormedCommRing K] {X : D → Type*} [∀ d, MeasurableSpace (X d)]
    (μ : (d : D) → Measure (X d)) [∀ d, SigmaFinite (μ d)]
    (d : J → D) (f : (κ : D) → X κ → K)
    (h : ∀ κ, Integrable (fun x => f κ x ^ Nat.card {j // d j = κ}) (μ κ)) :
    Integrable (fun z : (κ : D) → X κ => ∏ j, f (d j) (z (d j))) (Measure.pi μ) := by
  classical
  have hcard : ∀ κ, (univ.filter fun j => d j = κ).card = Nat.card {j // d j = κ} := fun κ => by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have he (z : (κ : D) → X κ) : (∏ j, f (d j) (z (d j))) =
      ∏ κ, f κ (z κ) ^ Nat.card {j // d j = κ} := by
    simp_rw [← hcard]
    simpa only [prod_const] using
      (prod_fiberwise' (univ : Finset J) d (fun κ => f κ (z κ))).symm
  simp_rw [he]
  exact Integrable.fintype_prod_dep h

/-- **Integrability of a product of coordinate functions with repeated indices**, with the fiber
cardinalities written as finite sets. -/
theorem integrable_prod_pi_dep {D J K : Type*} [Fintype D] [DecidableEq D] [Fintype J]
    [NormedCommRing K] {X : D → Type*} [∀ d, MeasurableSpace (X d)]
    (μ : (d : D) → Measure (X d)) [∀ d, SigmaFinite (μ d)]
    (d : J → D) (f : (κ : D) → X κ → K)
    (h : ∀ κ, Integrable
      (fun x => f κ x ^ (univ.filter fun j => d j = κ).card) (μ κ)) :
    Integrable (fun z : (κ : D) → X κ => ∏ j, f (d j) (z (d j))) (Measure.pi μ) :=
  integrable_prod_pi_dep_natCard μ d f fun κ => by
    simpa only [Nat.card_eq_fintype_card, Fintype.card_subtype] using h κ

/-- **Integrability of a product of coordinate functions (homogeneous spaces).** -/
theorem integrable_prod_pi {D J K α : Type*} [Fintype D] [DecidableEq D] [Fintype J]
    [NormedCommRing K] [MeasurableSpace α]
    (μ : D → Measure α) [∀ d, SigmaFinite (μ d)]
    (d : J → D) (f : D → α → K)
    (h : ∀ κ, Integrable
      (fun x => f κ x ^ (univ.filter fun j => d j = κ).card) (μ κ)) :
    Integrable (fun z : D → α => ∏ j, f (d j) (z (d j))) (Measure.pi μ) :=
  integrable_prod_pi_dep μ d f h

/-- **Integral of a product of coordinate functions with repeated indices.** The coordinates are
independent, so the mean is the product over the coordinates of the means of the powers. -/
theorem integral_prod_pi {D J 𝕜 : Type*} [Fintype D] [DecidableEq D] [Fintype J] [RCLike 𝕜]
    {X : D → Type*} [∀ d, MeasurableSpace (X d)] (μ : (d : D) → Measure (X d))
    [∀ d, SigmaFinite (μ d)] (d : J → D) (f : (κ : D) → X κ → 𝕜) :
    ∫ z : (κ : D) → X κ, ∏ j, f (d j) (z (d j)) ∂Measure.pi μ =
      ∏ κ, ∫ x, f κ x ^ (univ.filter fun j => d j = κ).card ∂μ κ := by
  rw [← integral_fintype_prod_eq_prod]
  exact integral_congr_ae (ae_of_all _ fun z => by
    simpa only [prod_const] using (prod_fiberwise' univ d fun κ => f κ (z κ)).symm)

end MeasureTheory

