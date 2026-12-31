/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.RandomCluster.EdwardsSokal
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import TauCeti.Combinatorics.SetFamily.FourFunctions

/-!
# Positive association of the random-cluster model

The number of clusters is a supermodular function of the set of open bonds: it is the dimension of
the space of functions that are constant on the clusters, and dimensions of subspaces satisfy
`dim (U + W) + dim (U ∩ W) = dim U + dim W`. Hence for a cluster weight `q ≥ 1` the
random-cluster model satisfies the FKG inequality, and it increases stochastically with the bond
weights.

## Main results

* `RandomCluster.card_clusters_add_le`: the number of clusters is supermodular.
* `RandomCluster.weight_mul_weight_le`: the Holley condition for two vectors of bond weights.
* `RandomCluster.fkg`: increasing observables are positively correlated.
* `RandomCluster.sum_weight_mul_div_le_of_le`: monotonicity in the bond weights.

## References

* C. M. Fortuin, P. W. Kasteleyn, J. Ginibre, *Correlation inequalities on some partially ordered
  sets*, Comm. Math. Phys. 22 (1971), 89-103.
* R. Holley, *Remarks on the FKG inequalities*, Comm. Math. Phys. 36 (1974), 227-231.
* G. Grimmett, *The Random-Cluster Model*, Springer (2006), Theorems 3.8 and 3.21.
-/

public section

open Finset SimpleGraph Module

namespace RandomCluster

variable {V ι : Type*}

/-- The graph of the open bonds `A`. -/
local notation "Γ[" ends ", " A "]" => SimpleGraph.fromEdgeSet (ends '' SetLike.coe A)

/-- The functions that are constant on the clusters. -/
local notation "K[" ends ", " A "]" => LinearMap.range
  (LinearMap.funLeft ℚ ℚ (SimpleGraph.connectedComponentMk Γ[ends, A]))

private lemma mem_range_funLeft_iff (ends : ι → Sym2 V) (A : Finset ι) (f : V → ℚ) :
    f ∈ K[ends, A] ↔ ∀ i ∈ A, ((ends i).map f).IsDiag := by
  rw [forall_isDiag_map_iff]
  constructor
  · rintro ⟨c, rfl⟩ u v h
    exact congrArg c (ConnectedComponent.sound h)
  · exact fun h ↦ ⟨Quot.lift f h, rfl⟩

/-- **The number of clusters is supermodular** in the set of open bonds. -/
theorem card_clusters_add_le [Finite V] [DecidableEq ι] (ends : ι → Sym2 V) (A B : Finset ι) :
    Nat.card Γ[ends, A].ConnectedComponent + Nat.card Γ[ends, B].ConnectedComponent ≤
      Nat.card Γ[ends, A ∪ B].ConnectedComponent +
        Nat.card Γ[ends, A ∩ B].ConnectedComponent := by
  have hrank (C : Finset ι) : finrank ℚ K[ends, C] = Nat.card Γ[ends, C].ConnectedComponent := by
    have := Fintype.ofFinite Γ[ends, C].ConnectedComponent
    have := Fintype.ofFinite (Quot Γ[ends, C].Reachable)
    refine (LinearMap.finrank_range_of_inj
      (LinearMap.funLeft_injective_of_surjective ℚ ℚ _ Quot.mk_surjective)).trans ?_
    rw [finrank_pi, ← Nat.card_eq_fintype_card]
    rfl
  have hinf : K[ends, A] ⊓ K[ends, B] = K[ends, A ∪ B] := by
    ext f
    simp only [Submodule.mem_inf, mem_range_funLeft_iff, mem_union, or_imp, forall_and]
  have hsup : K[ends, A] ⊔ K[ends, B] ≤ K[ends, A ∩ B] := by
    refine sup_le (fun f hf ↦ ?_) fun f hf ↦ ?_ <;>
      rw [mem_range_funLeft_iff] at hf ⊢ <;> intro i hi
    exacts [hf i (mem_inter.1 hi).1, hf i (mem_inter.1 hi).2]
  have h := Submodule.finrank_sup_add_finrank_inf_eq K[ends, A] K[ends, B]
  rw [hinf, hrank, hrank, hrank] at h
  have hle := (Submodule.finrank_mono hsup).trans_eq (hrank _)
  omega

variable [Fintype ι] [DecidableEq ι]

/-- **The Holley condition**: two random-cluster weights with ordered bond weights. -/
theorem weight_mul_weight_le [Finite V] (ends : ι → Sym2 V) {p p' : ι → ℝ} {q : ℝ}
    (hp0 : ∀ i, 0 ≤ p i) (hpp : ∀ i, p i ≤ p' i) (hp1 : ∀ i, p' i ≤ 1) (hq : 1 ≤ q)
    (A B : Finset ι) :
    weight ends p q A * weight ends p' q B ≤
      weight ends p q (A ∩ B) * weight ends p' q (A ∪ B) := by
  have hprod (r : ι → ℝ) (C : Finset ι) : (∏ i ∈ C, r i) * ∏ i ∈ Cᶜ, (1 - r i) =
      ∏ i, if i ∈ C then r i else 1 - r i := by
    rw [prod_ite, filter_univ_mem, filter_notMem_eq_sdiff, ← compl_eq_univ_sdiff]
  have h1 (i : ι) : 0 ≤ 1 - p' i := sub_nonneg.2 (hp1 i)
  have h2 (i : ι) : 0 ≤ 1 - p i := sub_nonneg.2 ((hpp i).trans (hp1 i))
  have h0 (i : ι) : 0 ≤ p' i := (hp0 i).trans (hpp i)
  have hf (C : Finset ι) (i : ι) : 0 ≤ if i ∈ C then p i else 1 - p i := by
    split_ifs
    exacts [hp0 i, h2 i]
  have hf' (C : Finset ι) (i : ι) : 0 ≤ if i ∈ C then p' i else 1 - p' i := by
    split_ifs
    exacts [h0 i, h1 i]
  have hbond (i : ι) :
      (if i ∈ A then p i else 1 - p i) * (if i ∈ B then p' i else 1 - p' i) ≤
        (if i ∈ A ∩ B then p i else 1 - p i) * (if i ∈ A ∪ B then p' i else 1 - p' i) := by
    by_cases hA : i ∈ A <;> by_cases hB : i ∈ B <;>
      simp only [mem_inter, mem_union, hA, hB, and_self, and_true, and_false, or_self, or_true,
        or_false, ite_true, ite_false, le_refl]
    · nlinarith [hpp i]
  simp only [weight_def, hprod]
  rw [mul_mul_mul_comm, mul_mul_mul_comm (∏ i, if i ∈ A ∩ B then p i else 1 - p i),
    ← pow_add, ← pow_add, ← prod_mul_distrib, ← prod_mul_distrib]
  refine mul_le_mul (prod_le_prod₀ (fun i _ ↦ mul_nonneg (hf A i) (hf' B i)) fun i _ ↦ hbond i)
    (pow_le_pow_right₀ hq ?_) (by positivity)
    (prod_nonneg fun i _ ↦ mul_nonneg (hf _ i) (hf' _ i))
  exact (card_clusters_add_le ends A B).trans_eq (add_comm _ _)

/-- The partition function is at least `1` when `q ≥ 1`. -/
theorem one_le_sum_weight (ends : ι → Sym2 V) {p : ι → ℝ} {q : ℝ} (hp0 : ∀ i, 0 ≤ p i)
    (hp1 : ∀ i, p i ≤ 1) (hq : 1 ≤ q) : 1 ≤ ∑ A, weight ends p q A := by
  have h : ∑ A : Finset ι, (∏ i ∈ A, p i) * ∏ i ∈ Aᶜ, (1 - p i) = 1 := by
    rw [← Fintype.prod_add]
    simp
  refine h.symm.le.trans (sum_le_sum fun A _ ↦ ?_)
  rw [weight_def]
  exact le_mul_of_one_le_right (mul_nonneg (prod_nonneg fun i _ ↦ hp0 i)
    (prod_nonneg fun i _ ↦ sub_nonneg.2 (hp1 i))) (one_le_pow₀ hq)

/-- **The FKG inequality** for the random-cluster model with `q ≥ 1`. -/
theorem fkg [Finite V] (ends : ι → Sym2 V) {p : ι → ℝ} {q : ℝ} (hp0 : ∀ i, 0 ≤ p i)
    (hp1 : ∀ i, p i ≤ 1) (hq : 1 ≤ q) {f g : Finset ι → ℝ} (hf : Monotone f) (hg : Monotone g) :
    (∑ A, weight ends p q A * f A) * ∑ A, weight ends p q A * g A ≤
      (∑ A, weight ends p q A) * ∑ A, weight ends p q A * (f A * g A) :=
  TauCeti.fkg_of_monotone
    (fun A ↦ weight_nonneg hp0 hp1 (zero_le_one.trans hq) A) hf hg
    fun A B ↦ weight_mul_weight_le ends hp0 (fun _ ↦ le_rfl) hp1 hq A B

/-- **The random-cluster model increases with the bond weights**, for `q ≥ 1`. -/
theorem sum_weight_mul_div_le_of_le [Finite V] (ends : ι → Sym2 V) {p p' : ι → ℝ} {q : ℝ}
    (hp0 : ∀ i, 0 ≤ p i) (hpp : ∀ i, p i ≤ p' i) (hp1 : ∀ i, p' i ≤ 1) (hq : 1 ≤ q)
    {f : Finset ι → ℝ} (hf : Monotone f) :
    (∑ A, weight ends p q A * f A) / ∑ A, weight ends p q A ≤
      (∑ A, weight ends p' q A * f A) / ∑ A, weight ends p' q A := by
  have h0 (i : ι) : 0 ≤ p' i := (hp0 i).trans (hpp i)
  have h1 (i : ι) : p i ≤ 1 := (hpp i).trans (hp1 i)
  have hZ := zero_lt_one.trans_le (one_le_sum_weight ends hp0 h1 hq)
  have hZ' := zero_lt_one.trans_le (one_le_sum_weight ends h0 hp1 hq)
  have h := TauCeti.holley_of_monotone
    (f := fun A ↦ weight ends p q A / ∑ B, weight ends p q B)
    (g := fun A ↦ weight ends p' q A / ∑ B, weight ends p' q B) (μ := f)
    (fun A ↦ div_nonneg (weight_nonneg hp0 h1 (zero_le_one.trans hq) A) hZ.le)
    (fun A ↦ div_nonneg (weight_nonneg h0 hp1 (zero_le_one.trans hq) A) hZ'.le) hf
    (by rw [← sum_div, ← sum_div, div_self hZ.ne', div_self hZ'.ne']) fun A B ↦ by
      rw [div_mul_div_comm, div_mul_div_comm]
      exact div_le_div_of_nonneg_right (weight_mul_weight_le ends hp0 hpp hp1 hq A B)
        (mul_pos hZ hZ').le
  have hnorm (r : ι → ℝ) : (∑ A, weight ends r q A * f A) / ∑ A, weight ends r q A =
      ∑ A, (weight ends r q A / ∑ B, weight ends r q B) * f A := by
    rw [Finset.sum_div]
    exact sum_congr rfl fun A _ ↦ (div_mul_eq_mul_div _ _ _).symm
  rw [hnorm, hnorm]
  exact (sum_congr rfl fun _ _ ↦ mul_comm _ _).trans_le
    (h.trans_eq (sum_congr rfl fun _ _ ↦ mul_comm _ _))

end RandomCluster
