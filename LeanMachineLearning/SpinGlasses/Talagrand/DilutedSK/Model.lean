/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Data.Finset.Sort
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.Card
public import Mathlib.Algebra.Order.Ring.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Powerset

/-!
# The diluted SK model: Hamiltonian and cavity decomposition

Talagrand's Hamiltonian (6.4) is a sum of a Poisson number of random functions `θ_k` of `p` spins
chosen at random. Following Exercise 6.2.3 we use the equivalent per-clause form: every
`p`-subset `I` of the sites (a *clause*) carries its own count `r I` and its own parameters
`t I j`, and

`-H(σ) = ∑_I ∑_{j < r I} θ (t I j) (σ_{I(1)}, …, σ_{I(p)})`,

where `I(1) < ⋯ < I(p)` are the elements of `I` in increasing order. The random function `θ` is a
fixed jointly measurable `θ : T → (Fin p → X) → ℝ` evaluated at a random parameter, so the spin
space `X` and the parameter space `T` are arbitrary (Ising spins: `X = ℤˣ`; the book's
`θ(σ₁, σ₂) = β g σ₁ σ₂`: `T = ℝ`; K-sat: `T = Fin p → ℤˣ`). The sites form any finite linearly
ordered type.

The cavity method removes a set `A` of sites. With this representation the decomposition (6.15) is
an exact identity: the clauses that avoid `A` form the diluted model on the remaining sites, with
the same counts and parameters, and the remaining clauses, those that meet `A`, form the diluted
model with the counts `if Disjoint I A then 0 else r I` (`dilutedEnergy_eq_restrict_add`).
No identity in law is needed.

## Main declarations

* `SpinGlasses.dilutedEnergy`: the energy `-H(σ)`.
* `SpinGlasses.dilutedEnergy_le_sum`, `SpinGlasses.dilutedEnergy_nonpos`: upper bounds.
* `SpinGlasses.restrictClause`: a clause of the remaining sites as a clause of all sites.
* `SpinGlasses.dilutedEnergy_eq_restrict_add`: the cavity decomposition (6.15)–(6.17), (6.20).

## References

* [M. Talagrand, *Mean Field Models for Spin Glasses*, Vol. I, 2011], (6.4), (6.15)–(6.17),
  Exercise 6.2.3.
-/

@[expose] public section

open Finset

namespace SpinGlasses

/-- A bijection of the sites maps the `p`-element clauses bijectively. -/
def clauseEquiv {ι ι' : Type*} {p : ℕ} (e : ι ≃ ι') :
    {I : Finset ι // I.card = p} ≃ {I : Finset ι' // I.card = p} :=
  e.finsetCongr.subtypeEquiv fun I => by simp [Equiv.finsetCongr_apply]


variable {ι X T : Type*} [LinearOrder ι]

/-- The energy `-H(σ)` of the diluted model (Talagrand (6.4), in the per-clause form of
Exercise 6.2.3): each `p`-subset `I` of the sites contributes `θ (t I j)` evaluated at the spins
of `I` in increasing order, for `j < r I`. -/
noncomputable def dilutedEnergy [Fintype ι] (p : ℕ) (θ : T → (Fin p → X) → ℝ)
    (r : {I : Finset ι // I.card = p} → ℕ) (t : {I : Finset ι // I.card = p} → ℕ → T)
    (σ : ι → X) : ℝ :=
  ∑ I, ∑ j ∈ range (r I), θ (t I j) (σ ∘ I.val.orderEmbOfFin I.property)

/-- Terms bounded above by `B t` give an energy bounded above by `∑_I ∑_{k < r_I} B (t_{I k})`. -/
theorem dilutedEnergy_le_sum [Fintype ι] {p : ℕ} {θ : T → (Fin p → X) → ℝ} {B : T → ℝ}
    (hθB : ∀ t x, θ t x ≤ B t)
    (r : {I : Finset ι // I.card = p} → ℕ) (t : {I : Finset ι // I.card = p} → ℕ → T)
    (σ : ι → X) : dilutedEnergy p θ r t σ ≤ ∑ I, ∑ k ∈ range (r I), B (t I k) :=
  Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => hθB _ _

/-- Non positive terms give a non positive energy. -/
theorem dilutedEnergy_nonpos [Fintype ι] {p : ℕ} {θ : T → (Fin p → X) → ℝ}
    (hθ0 : ∀ t x, θ t x ≤ 0) (r : {I : Finset ι // I.card = p} → ℕ)
    (t : {I : Finset ι // I.card = p} → ℕ → T) (σ : ι → X) : dilutedEnergy p θ r t σ ≤ 0 :=
  Finset.sum_nonpos fun _ _ => Finset.sum_nonpos fun _ _ => hθ0 _ _

/-- A clause of the sites outside `A` is a clause of all sites. -/
def restrictClause {p : ℕ} (A : Finset ι) (J : {J : Finset {j // j ∉ A} // J.card = p}) :
    {I : Finset ι // I.card = p} :=
  ⟨J.val.map (Function.Embedding.subtype _), by simp [J.property]⟩

omit [LinearOrder ι] in
theorem restrictClause_injective {p : ℕ} (A : Finset ι) :
    Function.Injective (restrictClause (p := p) A) := fun J J' h => by
  apply Subtype.ext
  have := congrArg Subtype.val h
  simpa [restrictClause, Finset.map_inj] using this

/-- The clauses of all sites that avoid `A` are exactly the restricted clauses. -/
theorem disjoint_iff_exists_restrictClause {p : ℕ} (A : Finset ι)
    (I : {I : Finset ι // I.card = p}) :
    Disjoint I.val A ↔ ∃ J, restrictClause A J = I := by
  constructor
  · intro h
    refine ⟨⟨I.val.subtype (· ∉ A), ?_⟩, ?_⟩
    · rw [card_subtype, filter_true_of_mem fun x hx => disjoint_left.1 h hx, I.property]
    · apply Subtype.ext
      simp only [restrictClause]
      rw [subtype_map, filter_true_of_mem fun x hx => disjoint_left.1 h hx]
  · rintro ⟨J, rfl⟩
    refine disjoint_left.2 fun x hx hA => ?_
    simp only [restrictClause, mem_map, Function.Embedding.coe_subtype] at hx
    obtain ⟨y, -, rfl⟩ := hx
    exact y.property hA

/-- Enumerating a restricted clause in increasing order is enumerating the clause and then
including the remaining sites. -/
theorem orderEmbOfFin_restrictClause {p : ℕ} (A : Finset ι)
    (J : {J : Finset {j // j ∉ A} // J.card = p}) :
    (restrictClause A J).val.orderEmbOfFin (restrictClause A J).property =
      (J.val.orderEmbOfFin J.property).trans (OrderEmbedding.subtype _) := by
  symm
  refine orderEmbOfFin_unique' _ fun k => ?_
  simp only [restrictClause, RelEmbedding.coe_trans, Function.comp_apply, mem_map,
    Function.Embedding.coe_subtype]
  exact ⟨_, orderEmbOfFin_mem _ _ k, rfl⟩

/-- **Cavity decomposition** (Talagrand (6.15)–(6.17) and (6.20)). Removing a set `A` of sites
splits the energy into the energy of the diluted model on the remaining sites, with the
restricted counts and parameters, and the *cavity energy*: the energy of the same model in which
only the clauses that meet `A` keep their terms. -/
theorem dilutedEnergy_eq_restrict_add [Fintype ι] (p : ℕ) (θ : T → (Fin p → X) → ℝ)
    (r : {I : Finset ι // I.card = p} → ℕ) (t : {I : Finset ι // I.card = p} → ℕ → T)
    (σ : ι → X) (A : Finset ι) :
    dilutedEnergy p θ r t σ =
      dilutedEnergy p θ (r ∘ restrictClause A) (t ∘ restrictClause A) (σ ∘ Subtype.val) +
        dilutedEnergy p θ (fun I => if Disjoint I.val A then 0 else r I) t σ := by
  rw [dilutedEnergy, ← sum_filter_add_sum_filter_not univ (fun I => Disjoint I.val A)]
  congr 1
  swap
  · rw [dilutedEnergy, sum_filter]
    refine sum_congr rfl fun I _ => ?_
    split_ifs <;> simp
  rw [dilutedEnergy]
  refine (sum_bij (fun J _ => restrictClause A J) (fun J _ => ?_)
    (fun J _ J' _ h => restrictClause_injective A h) (fun I hI => ?_) (fun J _ => ?_)).symm
  · simp only [mem_filter, mem_univ, true_and]
    exact (disjoint_iff_exists_restrictClause A _).2 ⟨J, rfl⟩
  · obtain ⟨J, hJ⟩ := (disjoint_iff_exists_restrictClause A I).1 (by simpa using hI)
    exact ⟨J, mem_univ _, hJ⟩
  · simp only [Function.comp_apply, orderEmbOfFin_restrictClause]
    rfl

/-- The energy only sees the parameters `t I k` with `k < r I`. -/
theorem dilutedEnergy_congr_param [Fintype ι] (p : ℕ) (θ : T → (Fin p → X) → ℝ)
    (r : {I : Finset ι // I.card = p} → ℕ) {t t' : {I : Finset ι // I.card = p} → ℕ → T}
    (h : ∀ I, ∀ k < r I, t I k = t' I k) (σ : ι → X) :
    dilutedEnergy p θ r t σ = dilutedEnergy p θ r t' σ :=
  sum_congr rfl fun I _ => sum_congr rfl fun k hk => by rw [h I k (mem_range.1 hk)]

/-- The energy only sees the spins of the clauses that carry a term. -/
theorem dilutedEnergy_congr_spin [Fintype ι] (p : ℕ) (θ : T → (Fin p → X) → ℝ)
    (r : {I : Finset ι // I.card = p} → ℕ) (t : {I : Finset ι // I.card = p} → ℕ → T)
    {σ σ' : ι → X} (h : ∀ I : {I : Finset ι // I.card = p}, r I ≠ 0 → ∀ j ∈ I.val, σ j = σ' j) :
    dilutedEnergy p θ r t σ = dilutedEnergy p θ r t σ' := by
  refine sum_congr rfl fun I _ => ?_
  by_cases hI : r I = 0
  · simp [hI]
  refine sum_congr rfl fun k _ => ?_
  congr 1
  funext m
  exact h I hI _ (orderEmbOfFin_mem _ _ m)

end SpinGlasses
