/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Algebra.BigOperators.Pi
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Logic.Equiv.Fintype

/-!
# Marginalizing a product weight along an injection of the coordinates

If the weights `a i c` of the coordinates sum to `1` over the values `c`, then summing a product
weight `∏_i a i (σ i)` against a function of the restriction `σ ∘ e` of `σ` along an injection
`e : ι₀ → ι` gives the same sum over `ι₀ → C` with the weights `a (e i)`: the coordinates
outside the range of `e` integrate out. For `C = {-1, 1}` and `a i c = (1 + x i c) / 2` this says
that the average of a function of the first `r` clauses under the product measure `λ_x` does not
see the remaining clauses (Talagrand, Section 6.3).

## Main declaration

* `Fintype.sum_pi_prod_mul_comp_injective`.
-/

@[expose] public section

open Finset

/-- **Marginalizing the coordinates outside an injection.** If `∑_c a i c = 1` for every `i`, then
`∑_σ (∏_i a i (σ i)) F (σ ∘ e) = ∑_{σ₀} (∏_i a (e i) (σ₀ i)) F σ₀` for an injection `e : ι₀ → ι`. -/
theorem Fintype.sum_pi_prod_mul_comp_injective {ι₀ ι C K : Type*} [Fintype ι₀] [DecidableEq ι₀]
    [Fintype ι] [DecidableEq ι] [Fintype C]
    [CommSemiring K] (a : ι → C → K) (ha : ∀ i, ∑ c, a i c = 1) {e : ι₀ → ι}
    (he : Function.Injective e) (F : (ι₀ → C) → K) :
    ∑ σ : ι → C, (∏ i, a i (σ i)) * F (σ ∘ e) =
      ∑ σ₀ : ι₀ → C, (∏ i, a (e i) (σ₀ i)) * F σ₀ := by
  classical
  set p : ι → Prop := fun i => i ∈ Set.range e with hp
  let e' : ι₀ ≃ {i // p i} := Equiv.ofInjective e he
  rw [← (Equiv.piEquivPiSubtypeProd p fun _ => C).symm.sum_comp]
  rw [Fintype.sum_prod_type]
  have hfac : ∀ (u : {i // p i} → C) (v : {i // ¬ p i} → C),
      (∏ i, a i ((Equiv.piEquivPiSubtypeProd p fun _ => C).symm (u, v) i)) =
        (∏ i : {i // p i}, a i (u i)) * ∏ i : {i // ¬ p i}, a i (v i) := by
    intro u v
    rw [← Fintype.prod_subtype_mul_prod_subtype p]
    congr 1
    · refine Finset.prod_congr rfl fun i _ => ?_
      simp [Equiv.piEquivPiSubtypeProd, i.property]
    · refine Finset.prod_congr rfl fun i _ => ?_
      simp [Equiv.piEquivPiSubtypeProd, i.property]
  have hF : ∀ (u : {i // p i} → C) (v : {i // ¬ p i} → C),
      (Equiv.piEquivPiSubtypeProd p fun _ => C).symm (u, v) ∘ e = u ∘ e' := by
    intro u v
    funext i
    have hpi : p (e i) := ⟨i, rfl⟩
    simp only [Function.comp_apply, Equiv.piEquivPiSubtypeProd, Equiv.coe_fn_symm_mk, hpi,
      ↓reduceDIte]
    rfl
  have hv : ∑ v : {i // ¬ p i} → C, ∏ i : {i // ¬ p i}, a i (v i) = 1 := by
    have := Finset.prod_univ_sum (fun i : {i // ¬ p i} => (Finset.univ : Finset C))
      (fun i c => a i c)
    rw [Fintype.piFinset_univ] at this
    rw [← this]
    exact Finset.prod_eq_one fun i _ => ha i
  simp only [hfac, hF]
  have : ∀ u : {i // p i} → C, ∑ v : {i // ¬ p i} → C,
      ((∏ i : {i // p i}, a i (u i)) * ∏ i : {i // ¬ p i}, a i (v i)) * F (u ∘ e') =
      (∏ i : {i // p i}, a i (u i)) * F (u ∘ e') := fun u => by
    rw [← Finset.sum_mul, ← Finset.mul_sum, hv, mul_one]
  simp only [this]
  rw [← (Equiv.arrowCongr e' (Equiv.refl C)).sum_comp]
  refine Fintype.sum_congr _ _ fun σ₀ => ?_
  have h1 : ((Equiv.arrowCongr e' (Equiv.refl C)) σ₀) ∘ e' = σ₀ := by
    funext i; simp [Equiv.arrowCongr]
  rw [h1]
  congr 1
  rw [← Fintype.prod_equiv e' (fun i => a (e i) (σ₀ i)) _ ?_]
  intro i
  simp [Equiv.arrowCongr, e']
  rfl
