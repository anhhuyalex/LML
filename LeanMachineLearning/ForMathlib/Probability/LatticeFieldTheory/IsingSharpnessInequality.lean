/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Gibbs.IsingPairCorrelation
public import LeanMachineLearning.ForMathlib.Probability.LatticeFieldTheory.IsingGraphInequalities

/-!
# The differential inequality of Duminil-Copin and Tassion in a finite volume of a graph

Let `G` be a locally finite graph and `Λ` a finite set of its vertices. For the Ising model on `Λ`
with coupling `β` and field `h`, the magnetization `M` at `o` satisfies
`c (1 - M²) ≤ m ∂_β M + ∑_{x ∈ Λ} #(N x \ Λ) ⟨σ_x ; σ_o⟩`, where `m` bounds the magnetizations
and `c` bounds from below `∑_{x ∈ S} #(N x \ S) ⟨σ_o σ_x⟩_S` over the sets `o ∈ S ⊆ Λ`, the
correlation `⟨·⟩_S` being that of the model on `S` without field. The flux counts all the neighbours
of `x` outside `S`, in the whole graph: those outside `Λ` make up the boundary term.

## Main results

* `SimpleGraph.mul_one_sub_sq_le_mul_deriv_induce`: the inequality above.

## References

* H. Duminil-Copin, V. Tassion, *A new proof of the sharpness of the phase transition for Bernoulli
  percolation and the Ising model*, Comm. Math. Phys. 343 (2016), 725–745, Lemma 2.6.
-/

public section

open Finset MeasureTheory

namespace SimpleGraph

variable {α : Type*} [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj]

/-- The correlation `⟨σ_a σ_b⟩` of the model on the vertices of `S` without field. -/
local notation "⟪" a ", " b "⟫[" S ", " β "]" =>
  ∫ x, (((x a : ℤˣ) : ℤ) : ℝ) * (((x b : ℤˣ) : ℤ) : ℝ) ∂Measure.count.tilted
    (SimpleGraph.isingEnergy (SimpleGraph.induce (SetLike.coe (S : Finset α)) G) 0 fun _ => β)

/-- The correlation of the model inside a subset `S'` of the finite volume `Λ`, computed in `Λ` with
the couplings outside `S'` removed, is the correlation of the model on `S'`. -/
private lemma integral_inside_eq (Λ : Finset α) (S' : Finset (SetLike.coe Λ : Set α)) (β : ℝ)
    {a b : (SetLike.coe Λ : Set α)} (ha : a ∈ S') (hb : b ∈ S') :
    ∫ x, (((x a : ℤˣ) : ℤ) : ℝ) * (((x b : ℤˣ) : ℤ) : ℝ) ∂Measure.count.tilted
        ((G.induce (SetLike.coe Λ : Set α)).isingEnergy 0
          fun e ↦ if ∀ v ∈ e, v ∈ S' then β else 0) =
      ⟪⟨a, mem_map_of_mem (Function.Embedding.subtype _) ha⟩,
        ⟨b, mem_map_of_mem (Function.Embedding.subtype _) hb⟩⟫[S'.map
          (Function.Embedding.subtype _), β] := by
  classical
  set S := S'.map (Function.Embedding.subtype (· ∈ (SetLike.coe Λ : Set α))) with hS
  set H := G.induce (SetLike.coe Λ : Set α) with hH
  have hmem (v : (SetLike.coe S : Set α)) : ∃ w ∈ S', (w : α) = v := by
    obtain ⟨w, hw, h⟩ := mem_map.1 (mem_coe.1 v.property)
    exact ⟨w, hw, h⟩
  let τ : (SetLike.coe S : Set α) ≃ (SetLike.coe S' : Set (SetLike.coe Λ : Set α)) :=
    { toFun := fun v ↦ ⟨⟨v, by obtain ⟨w, -, h⟩ := hmem v; exact h ▸ w.property⟩, by
        obtain ⟨w, hw, h⟩ := hmem v
        exact mem_coe.2 ((Subtype.ext h : w = ⟨v.val, h ▸ w.property⟩) ▸ hw)⟩
      invFun := fun w ↦ ⟨w.val.val, mem_coe.2 (mem_map_of_mem _ (mem_coe.1 w.property))⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hind := H.integral_tilted_isingEnergy_induce S' (h := 0) (fun _ ↦ β) (fun _ _ ↦ rfl)
    (fun y ↦ (((y ⟨a, ha⟩ : ℤˣ) : ℤ) : ℝ) * (((y ⟨b, hb⟩ : ℤˣ) : ℤ) : ℝ))
  have hK : (fun e : Sym2 (SetLike.coe Λ : Set α) ↦ if e ∈ S'.sym2 then β else 0) =
      fun e ↦ if ∀ v ∈ e, v ∈ S' then β else 0 := funext fun e ↦ if_congr mem_sym2_iff rfl rfl
  rw [hK] at hind
  have hcomap := @integral_tilted_isingEnergy_comap _ _ _ _ τ
    (H.induce (SetLike.coe S' : Set _)) (H.induce (SetLike.coe S' : Set _)).fintypeEdgeSet
      (Fintype.ofFinite _) (fun _ ↦ 0) β
    s(⟨a, mem_coe.2 (mem_map_of_mem _ ha)⟩, ⟨b, mem_coe.2 (mem_map_of_mem _ hb)⟩)
  have hG : (H.induce (SetLike.coe S' : Set _)).comap τ = G.induce (SetLike.coe S : Set α) := rfl
  simp only [Sym2.map_mk, Sym2.mul_mk] at hcomap
  refine hind.trans (hcomap.trans ?_)
  rw [show (fun _ : (SetLike.coe S' : Set _) ↦ (0 : ℝ)) ∘ τ = 0 from rfl,
    isingEnergy_congr hG 0]

/-- The neighbours of `x` outside a part of `Λ` are those in `Λ` outside it, and those outside
`Λ`. -/
private lemma card_neighbor_sdiff [G.LocallyFinite] (Λ : Finset α)
    (S' : Finset (SetLike.coe Λ : Set α)) (x : (SetLike.coe Λ : Set α)) :
    #(G.neighborFinset x \ S'.map (Function.Embedding.subtype _)) =
      #{y ∈ S'ᶜ | (G.induce (SetLike.coe Λ : Set α)).Adj x y} + #(G.neighborFinset x \ Λ) := by
  rw [← card_map (Function.Embedding.subtype (· ∈ (SetLike.coe Λ : Set α)))
    (s := filter _ S'ᶜ), ← card_union_of_disjoint]
  · congr 1
    ext y
    by_cases hy : y ∈ Λ
    · simp [hy, and_comm]
    · simp [hy]
  · refine Finset.disjoint_left.2 fun y h1 h2 ↦ ?_
    obtain ⟨w, -, rfl⟩ := mem_map.1 h1
    exact (mem_sdiff.1 h2).right w.property

/-- The flux out of `S'` inside `Λ`, together with the boundary term, is the flux out of `S'` in the
whole graph. -/
private lemma flux_eq [G.LocallyFinite] (Λ : Finset α) (S' : Finset (SetLike.coe Λ : Set α))
    (o : (SetLike.coe Λ : Set α)) (hoS : o ∈ S') (β : ℝ) :
    let H := G.induce (SetLike.coe Λ : Set α)
    let ν := Measure.count.tilted (H.isingEnergy 0 fun e ↦ if ∀ v ∈ e, v ∈ S' then β else 0)
    let S := S'.map (Function.Embedding.subtype (· ∈ (SetLike.coe Λ : Set α)))
    (∑ x ∈ S', ∑ y ∈ S'ᶜ, if H.Adj x y then (1 : ℝ) *
          ∫ z, (((z o : ℤˣ) : ℤ) : ℝ) * (((z x : ℤˣ) : ℤ) : ℝ) ∂ν else 0) +
        ∑ x ∈ S', (#(G.neighborFinset x \ Λ) : ℝ) *
          ∫ z, (((z x : ℤˣ) : ℤ) : ℝ) * (((z o : ℤˣ) : ℤ) : ℝ) ∂ν =
      ∑ x : (SetLike.coe S : Set α), #(G.neighborFinset x \ S) *
        ⟪⟨o, mem_map_of_mem (Function.Embedding.subtype _) hoS⟩, x⟫[S, β] := by
  classical
  intro H ν S
  have hterm (x) (hx : x ∈ S') :
      (∑ y ∈ S'ᶜ, if H.Adj x y then (1 : ℝ) *
          ∫ z, (((z o : ℤˣ) : ℤ) : ℝ) * (((z x : ℤˣ) : ℤ) : ℝ) ∂Measure.count.tilted
            (H.isingEnergy 0 fun e ↦ if ∀ v ∈ e, v ∈ S' then β else 0) else 0) +
        (#(G.neighborFinset x \ Λ) : ℝ) *
          ∫ z, (((z x : ℤˣ) : ℤ) : ℝ) * (((z o : ℤˣ) : ℤ) : ℝ) ∂Measure.count.tilted
            (H.isingEnergy 0 fun e ↦ if ∀ v ∈ e, v ∈ S' then β else 0) =
        #(G.neighborFinset x \ S) * ⟪⟨o, mem_map_of_mem (Function.Embedding.subtype _) hoS⟩,
          ⟨x, mem_map_of_mem (Function.Embedding.subtype _) hx⟩⟫[S, β] := by
    rw [show (fun z : Set.Elem (SetLike.coe Λ) → ℤˣ ↦
        (((z x : ℤˣ) : ℤ) : ℝ) * (((z o : ℤˣ) : ℤ) : ℝ)) =
      fun z ↦ (((z o : ℤˣ) : ℤ) : ℝ) * (((z x : ℤˣ) : ℤ) : ℝ) from
        funext fun _ ↦ mul_comm _ _, integral_inside_eq G Λ S' β hoS hx,
      card_neighbor_sdiff G Λ S' x, Nat.cast_add, add_mul, sum_ite, sum_const_zero, add_zero,
      sum_const, nsmul_eq_mul, one_mul]
  rw [← sum_add_distrib]
  conv_lhs => rw [← sum_attach]
  rw [sum_congr rfl fun x (_ : x ∈ S'.attach) ↦ hterm x.val x.property]
  refine sum_bij (fun x _ ↦ ⟨x.val.val, mem_map_of_mem (Function.Embedding.subtype _) x.property⟩)
    (fun _ _ ↦ mem_univ _) (fun x _ y _ h ↦ ?_) (fun y _ ↦ ?_) fun _ _ ↦ rfl
  · exact Subtype.ext (Subtype.ext (congrArg (fun z ↦ (z.val : α)) h))
  · obtain ⟨w, hw, h⟩ := mem_map.1 (mem_coe.1 y.property)
    exact ⟨⟨w, hw⟩, mem_attach _ _, Subtype.ext h⟩

/-- **The differential inequality of Duminil-Copin and Tassion** in the finite volume `Λ` of a
locally finite graph (Lemma 2.6). -/
theorem mul_one_sub_sq_le_mul_deriv_induce [G.LocallyFinite] (Λ : Finset α) {o : α} (ho : o ∈ Λ)
    {β h c m : ℝ} (hβ : 0 ≤ β) (hh : 0 ≤ h)
    (hm : ∀ u : (SetLike.coe Λ : Set α), ∫ x, (((x u : ℤˣ) : ℤ) : ℝ) ∂Measure.count.tilted
      ((G.induce (SetLike.coe Λ : Set α)).isingEnergy (fun _ ↦ h) fun _ => β) ≤ m)
    (hc : ∀ S ⊆ Λ, ∀ ho : o ∈ S, c ≤ ∑ x : (SetLike.coe S : Set α),
      #(G.neighborFinset x \ S) * ⟪⟨o, ho⟩, x⟫[S, β]) :
    let E := fun b : ℝ ↦
      (G.induce (SetLike.coe Λ : Set α)).isingEnergy (fun _ ↦ h) fun _ => b
    let M := fun b : ℝ ↦ ∫ x, (((x ⟨o, ho⟩ : ℤˣ) : ℤ) : ℝ) ∂Measure.count.tilted (E b)
    c * (1 - M β ^ 2) ≤ m * deriv M β +
      ∑ x : (SetLike.coe Λ : Set α), #(G.neighborFinset x \ Λ) *
        ((∫ y, (((y x : ℤˣ) : ℤ) : ℝ) * (((y ⟨o, ho⟩ : ℤˣ) : ℤ) : ℝ)
            ∂Measure.count.tilted (E β)) -
          (∫ y, (((y x : ℤˣ) : ℤ) : ℝ) ∂Measure.count.tilted (E β)) * M β) := by
  classical
  intro E M
  set H := G.induce (SetLike.coe Λ : Set α) with hH
  have key := H.mul_one_sub_sq_le_mul_deriv_isingEnergy (h := fun _ ↦ h)
    (b := fun x ↦ (#(G.neighborFinset x \ Λ) : ℝ)) (J := fun _ ↦ β) (J' := fun _ ↦ 1)
    (c := c) (m := m) (fun _ ↦ hh) (fun _ _ ↦ hβ) (fun _ _ ↦ zero_le_one)
    (fun _ ↦ Nat.cast_nonneg _) ⟨o, ho⟩ (fun u _ _ _ ↦ hm u) fun S' hoS ↦ ?_
  · have hd : deriv (fun t : ℝ ↦ ∫ x, (((x ⟨o, ho⟩ : ℤˣ) : ℤ) : ℝ) ∂Measure.count.tilted
        (H.isingEnergy (fun _ ↦ h) ((fun _ ↦ β) + t • fun _ ↦ 1))) 0 = deriv M β := by
      have : (fun t : ℝ ↦ ∫ x, (((x ⟨o, ho⟩ : ℤˣ) : ℤ) : ℝ) ∂Measure.count.tilted
          (H.isingEnergy (fun _ ↦ h) ((fun _ ↦ β) + t • fun _ ↦ 1))) = fun t ↦ M (β + t) := by
        refine funext fun t ↦ ?_
        have hJ : ((fun _ ↦ β) + t • fun _ ↦ (1 : ℝ) : Sym2 (SetLike.coe Λ : Set α) → ℝ) =
            fun _ ↦ β + t := funext fun _ ↦ by simp
        rw [hJ]
      rw [this, deriv_comp_const_add, add_zero]
    rw [hd] at key
    exact key
  set S := S'.map (Function.Embedding.subtype (· ∈ (SetLike.coe Λ : Set α))) with hS
  have hSΛ : S ⊆ Λ := fun x hx ↦ by
    obtain ⟨w, -, rfl⟩ := mem_map.1 hx
    exact w.property
  have hoS' : o ∈ S := mem_map_of_mem (Function.Embedding.subtype _) hoS
  refine (hc S hSΛ hoS').trans_eq ?_
  exact (flux_eq G Λ S' ⟨o, ho⟩ hoS β).symm

end SimpleGraph
