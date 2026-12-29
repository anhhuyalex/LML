/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# The random-cluster model and the Edwards-Sokal coupling

A finite family of bonds is a map `ends : ι → Sym2 V`. A set `A` of open bonds has the clusters of
the graph `fromEdgeSet (ends '' A)`, and the random-cluster weight
`(∏_{i ∈ A} p i) (∏_{i ∉ A} (1 - p i)) q ^ (number of clusters)` (Fortuin and Kasteleyn). The
family may contain loops and parallel bonds.

## Main results

* `RandomCluster.sum_mul_prod_bond`: the Edwards-Sokal expansion of a colouring sum with an
  observable.
* `RandomCluster.sum_weight_mul`: the Edwards-Sokal coupling for any function of the open bonds.
* `RandomCluster.sum_prod_bond`: the Potts partition function is the random-cluster partition
  function.
* `RandomCluster.sum_two_point_mul_prod_bond`: a two-point function of the Potts model is a
  connection probability of the random-cluster model.

## References

* C. M. Fortuin, P. W. Kasteleyn, *On the random-cluster model. I*, Physica 57 (1972), 536-564.
* R. G. Edwards, A. D. Sokal, *Generalization of the Fortuin-Kasteleyn-Swendsen-Wang
  representation and Monte Carlo algorithm*, Phys. Rev. D 38 (1988), 2009-2012.
* G. Grimmett, *The Random-Cluster Model*, Springer (2006), Theorems 1.10 and 1.16.

Tau Ceti has the partition function identity for weighted multigraphs
(`Graph.pottsPartition_eq_fkPartition`).
-/

public section

open Finset SimpleGraph

namespace RandomCluster

variable {V ι α : Type*}

/-- The graph of the open bonds `A`. -/
local notation "Γ[" ends ", " A "]" => SimpleGraph.fromEdgeSet (ends '' SetLike.coe A)

/-- The random-cluster weight of the set `A` of open bonds, with `q` the weight of a cluster. -/
noncomputable def weight [Fintype ι] [DecidableEq ι] (ends : ι → Sym2 V) (p : ι → ℝ) (q : ℝ)
    (A : Finset ι) : ℝ :=
  (∏ i ∈ A, p i) * (∏ i ∈ Aᶜ, (1 - p i)) * q ^ Nat.card Γ[ends, A].ConnectedComponent

theorem weight_def [Fintype ι] [DecidableEq ι] (ends : ι → Sym2 V) (p : ι → ℝ) (q : ℝ)
    (A : Finset ι) : weight ends p q A =
      (∏ i ∈ A, p i) * (∏ i ∈ Aᶜ, (1 - p i)) * q ^ Nat.card Γ[ends, A].ConnectedComponent :=
  (rfl)

theorem weight_nonneg [Fintype ι] [DecidableEq ι] {ends : ι → Sym2 V} {p : ι → ℝ} {q : ℝ}
    (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∀ i, p i ≤ 1) (hq : 0 ≤ q) (A : Finset ι) :
    0 ≤ weight ends p q A :=
  mul_nonneg (mul_nonneg (prod_nonneg fun i _ ↦ hp0 i)
    (prod_nonneg fun i _ ↦ sub_nonneg.2 (hp1 i))) (pow_nonneg hq _)

/-- A colouring is constant on the open bonds if and only if it is constant on the clusters. -/
theorem forall_isDiag_map_iff (ends : ι → Sym2 V) (A : Finset ι) (σ : V → α) :
    (∀ i ∈ A, ((ends i).map σ).IsDiag) ↔ ∀ u v, Γ[ends, A].Reachable u v → σ u = σ v := by
  constructor
  · intro h u v huv
    rw [reachable_iff_reflTransGen] at huv
    induction huv with
    | refl => rfl
    | tail _ hadj ih =>
      obtain ⟨⟨i, hi, he⟩, -⟩ := (fromEdgeSet_adj _).1 hadj
      have := h i hi
      rw [he, Sym2.map_mk, Sym2.mk_isDiag_iff] at this
      exact ih.trans this
  · intro h i hi
    obtain ⟨u, v, he⟩ : ∃ u v, ends i = s(u, v) :=
      Sym2.ind (fun u v ↦ ⟨u, v, rfl⟩) (ends i)
    rw [he, Sym2.map_mk, Sym2.mk_isDiag_iff]
    by_cases huv : u = v
    · rw [huv]
    exact h u v (Adj.reachable ((fromEdgeSet_adj _).2 ⟨⟨i, hi, he⟩, huv⟩))

/-- The colourings that are constant on the open bonds are the colourings of the clusters. -/
private noncomputable def coloringEquiv (ends : ι → Sym2 V) (A : Finset ι) :
    {σ : V → α // ∀ i ∈ A, ((ends i).map σ).IsDiag} ≃ (Γ[ends, A].ConnectedComponent → α) where
  toFun σ := Quot.lift σ.val ((forall_isDiag_map_iff ends A σ.val).1 σ.property)
  invFun c := ⟨fun v ↦ c (Γ[ends, A].connectedComponentMk v),
    (forall_isDiag_map_iff ends A _).2 fun _ _ h ↦ congrArg c (ConnectedComponent.sound h)⟩
  left_inv _ := rfl
  right_inv c := funext fun x ↦ by induction x using ConnectedComponent.ind; rfl

/-- **The Edwards-Sokal expansion**: a sum over colourings with bond factors `u i + v i [equal]` is
a sum over the sets of open bonds. -/
theorem sum_mul_prod_bond {R : Type*} [CommSemiring R] [Fintype V] [DecidableEq V] [Fintype ι]
    [DecidableEq ι] [Fintype α] [DecidableEq α] (ends : ι → Sym2 V) (u v : ι → R)
    (f : (V → α) → R) :
    ∑ σ : V → α, f σ * ∏ i, (v i * (if ((ends i).map σ).IsDiag then 1 else 0) + u i) =
      ∑ A : Finset ι, (∏ i ∈ A, v i) * (∏ i ∈ Aᶜ, u i) *
        ∑ σ with ∀ i ∈ A, ((ends i).map σ).IsDiag, f σ := by
  simp only [Fintype.prod_add, prod_mul_distrib, prod_boole, mul_sum, sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun A _ ↦ sum_congr rfl fun σ _ ↦ ?_
  split_ifs <;> ring

/-- A sum over the colourings that are constant on the open bonds is a sum over the colourings of
the clusters. -/
private lemma sum_filter_coloring {M : Type*} [AddCommMonoid M] [Fintype V] [DecidableEq V]
    [Fintype α] (ends : ι → Sym2 V) (A : Finset ι)
    [Fintype Γ[ends, A].ConnectedComponent] [DecidableEq Γ[ends, A].ConnectedComponent]
    [DecidablePred fun σ : V → α ↦ ∀ i ∈ A, ((ends i).map σ).IsDiag] (f : (V → α) → M) :
    ∑ σ with ∀ i ∈ A, ((ends i).map σ).IsDiag, f σ =
      ∑ c : Γ[ends, A].ConnectedComponent → α, f fun v ↦ c (Γ[ends, A].connectedComponentMk v) := by
  rw [sum_subtype (p := fun σ : V → α ↦ ∀ i ∈ A, ((ends i).map σ).IsDiag) _ (by simp) f]
  exact Fintype.sum_equiv (coloringEquiv ends A) _ _ fun σ ↦ congrArg f
    (congrArg Subtype.val ((coloringEquiv ends A).symm_apply_apply σ)).symm

/-- **The Edwards-Sokal coupling**: the random-cluster mean of any function of the open bonds is
obtained by colouring the vertices with the Potts weight and then opening, independently, the bonds
whose ends agree. -/
theorem sum_weight_mul [Fintype V] [DecidableEq V] [Fintype ι] [DecidableEq ι] [Fintype α]
    [DecidableEq α] (ends : ι → Sym2 V) (p : ι → ℝ) (F : Finset ι → ℝ) :
    ∑ A, weight ends p (Fintype.card α) A * F A =
      ∑ σ : V → α, (∏ i, (p i * (if ((ends i).map σ).IsDiag then 1 else 0) + (1 - p i))) *
        ∑ A : Finset ι, (∏ i ∈ A, p i * (if ((ends i).map σ).IsDiag then 1 else 0)) *
          (∏ i ∈ Aᶜ, (1 - p i * (if ((ends i).map σ).IsDiag then 1 else 0))) * F A := by
  classical
  have hbond (A : Finset ι) (σ : V → α) :
      (∏ i, (p i * (if ((ends i).map σ).IsDiag then 1 else 0) + (1 - p i))) *
        ((∏ i ∈ A, p i * (if ((ends i).map σ).IsDiag then 1 else 0)) *
          ∏ i ∈ Aᶜ, (1 - p i * (if ((ends i).map σ).IsDiag then 1 else 0))) =
      (∏ i ∈ A, p i) * (∏ i ∈ Aᶜ, (1 - p i)) *
        if ∀ i ∈ A, ((ends i).map σ).IsDiag then 1 else 0 := by
    have hopen : ∀ i ∈ A, (p i * (if ((ends i).map σ).IsDiag then 1 else 0) + (1 - p i)) *
        (p i * (if ((ends i).map σ).IsDiag then 1 else 0)) =
          p i * (if ((ends i).map σ).IsDiag then 1 else 0) := fun i _ ↦ by
      split_ifs <;> ring
    have hclosed : ∀ i ∈ Aᶜ, (p i * (if ((ends i).map σ).IsDiag then 1 else 0) + (1 - p i)) *
        (1 - p i * (if ((ends i).map σ).IsDiag then 1 else 0)) = 1 - p i := fun i _ ↦ by
      split_ifs <;> ring
    rw [← prod_mul_prod_compl A, mul_mul_mul_comm, ← prod_mul_distrib, ← prod_mul_distrib,
      prod_congr rfl hopen, prod_congr rfl hclosed, prod_mul_distrib, prod_boole, mul_right_comm]
    congr
  simp only [mul_sum, ← mul_assoc _ _ (F _)]
  rw [sum_comm]
  refine sum_congr rfl fun A _ ↦ ?_
  have := Fintype.ofFinite Γ[ends, A].ConnectedComponent
  have hcount : ∑ σ : V → α, (if ∀ i ∈ A, ((ends i).map σ).IsDiag then (1 : ℝ) else 0) =
      (Fintype.card α : ℝ) ^ Nat.card Γ[ends, A].ConnectedComponent := by
    rw [← sum_filter, sum_filter_coloring ends A, Nat.card_eq_fintype_card]
    simp
  simp only [hbond, ← sum_mul, ← mul_sum, hcount, weight_def]

/-- **The Potts partition function is the random-cluster partition function**. -/
theorem sum_prod_bond [Fintype V] [DecidableEq V] [Fintype ι] [DecidableEq ι] [Fintype α]
    [DecidableEq α] (ends : ι → Sym2 V) (p : ι → ℝ) :
    ∑ σ : V → α, ∏ i, (p i * (if ((ends i).map σ).IsDiag then 1 else 0) + (1 - p i)) =
      ∑ A : Finset ι, weight ends p (Fintype.card α) A := by
  classical
  have h := sum_mul_prod_bond (α := α) ends (fun i ↦ 1 - p i) p fun _ ↦ 1
  simp only [one_mul] at h
  refine h.trans (sum_congr rfl fun A _ ↦ ?_)
  have := Fintype.ofFinite Γ[ends, A].ConnectedComponent
  rw [sum_filter_coloring ends A, weight_def, Nat.card_eq_fintype_card]
  simp

/-- The number of colourings of the clusters in which two different clusters agree. -/
private lemma card_mul_sum_ite_eq {κ : Type*} [Fintype κ] [DecidableEq κ] [Fintype α]
    [DecidableEq α] {a b : κ} (hab : a ≠ b) :
    (Fintype.card α : ℝ) * ∑ c : κ → α, (if c a = c b then 1 else 0) =
      (Fintype.card α : ℝ) ^ Fintype.card κ := by
  have hsum (g : (κ → α) → ℝ) :
      ∑ c, g c = ∑ r : {j // j ≠ a} → α, ∑ t : α, g ((Equiv.funSplitAt a α).symm (t, r)) := by
    rw [sum_comm, ← Fintype.sum_prod_type' fun t r ↦ g ((Equiv.funSplitAt a α).symm (t, r))]
    exact ((Equiv.funSplitAt a α).symm.sum_comp g).symm
  have hcard : (Fintype.card α : ℝ) ^ Fintype.card κ =
      ∑ _r : {j // j ≠ a} → α, (Fintype.card α : ℝ) := by
    have h := Fintype.card_congr (Equiv.funSplitAt a α)
    rw [Fintype.card_prod, Fintype.card_fun] at h
    rw [sum_const, card_univ, nsmul_eq_mul, mul_comm]
    exact_mod_cast h
  rw [hsum, hcard, mul_sum]
  refine sum_congr rfl fun r _ ↦ ?_
  simp [Equiv.funSplitAt, Equiv.piSplitAt, hab.symm]

/-- **The two-point function of the Potts model is a connection probability** of the
random-cluster model. -/
theorem sum_two_point_mul_prod_bond [Fintype V] [DecidableEq V] [Fintype ι] [DecidableEq ι]
    [Fintype α] [DecidableEq α] (ends : ι → Sym2 V) (p : ι → ℝ) (x y : V)
    [DecidablePred fun A : Finset ι ↦ Γ[ends, A].Reachable x y] :
    ∑ σ : V → α, ((Fintype.card α : ℝ) * (if σ x = σ y then 1 else 0) - 1) *
        ∏ i, (p i * (if ((ends i).map σ).IsDiag then 1 else 0) + (1 - p i)) =
      ((Fintype.card α : ℝ) - 1) *
        ∑ A : Finset ι with Γ[ends, A].Reachable x y, weight ends p (Fintype.card α) A := by
  classical
  rw [sum_mul_prod_bond, mul_sum, sum_filter]
  refine sum_congr rfl fun A _ ↦ ?_
  have := Fintype.ofFinite Γ[ends, A].ConnectedComponent
  rw [sum_filter_coloring ends A, weight_def, Nat.card_eq_fintype_card]
  simp only [sum_sub_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fun, nsmul_eq_mul,
    mul_one, Nat.cast_pow]
  split_ifs with h
  · simp only [ConnectedComponent.sound h, ite_true, sum_const, card_univ, Fintype.card_fun,
      nsmul_eq_mul, mul_one, Nat.cast_pow]
    ring
  · rw [card_mul_sum_ite_eq fun h' ↦ h (ConnectedComponent.exact h'), sub_self, mul_zero]

end RandomCluster
