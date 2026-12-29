/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Probability.Gibbs.IsingVolume
import LeanMachineLearning.ForMathlib.Probability.LatticeFieldTheory.IsingGraphInequalities
public import LeanMachineLearning.ForMathlib.Probability.Gibbs.IsingEnergy
public import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
# The differential inequality of Duminil-Copin and Tassion in a finite volume of a graph

Let `G` be a locally finite graph and `Λ` a finite set of its vertices. For the Ising model on `Λ`
with couplings `J` and fields `h`, let the couplings move along `J + t J'` and let `M` be the
magnetization at `o`. Then `c (1 - M²) ≤ m ∂ₜM + ∑_{x ∈ Λ} b_x ⟨σ_x ; σ_o⟩`, where `m` bounds the
magnetizations, `b_x = ∑_{y ∼ x, y ∉ Λ} J'_{xy}`, and `c` bounds from below
`∑_{x ∈ S} ∑_{y ∼ x, y ∉ S} J'_{xy} ⟨σ_o σ_x⟩_S` over the sets `o ∈ S ⊆ Λ`, the correlation
`⟨·⟩_S` being that of the model on `S` without field. The flux counts all the neighbours of `x`
outside `S`, in the whole graph: those outside `Λ` make up the boundary term.

## Main results

* `SimpleGraph.mul_one_sub_sq_le_mul_deriv_induce`: the inequality above.

## References

* H. Duminil-Copin, V. Tassion, *A new proof of the sharpness of the phase transition for Bernoulli
  percolation and the Ising model*, Comm. Math. Phys. 343 (2016), 725–745, Lemma 2.6, where
  `J + t J'` is `β J` and the field is constant.
-/

public section

open Finset MeasureTheory

namespace SimpleGraph

variable {α : Type*} [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj]

/-- The correlation `⟨σ_a σ_b⟩` of the model on the vertices of `S` without field. -/
local notation "⟪" a ", " b "⟫[" S ", " J "]" =>
  ∫ x, (((x a : ℤˣ) : ℤ) : ℝ) * (((x b : ℤˣ) : ℤ) : ℝ) ∂Measure.count.tilted
    (SimpleGraph.isingEnergy (SimpleGraph.induce (SetLike.coe (S : Finset α)) G) 0
      fun e ↦ (J : Sym2 α → ℝ) (Sym2.map Subtype.val e))

/-- The correlation of the model inside a subset `S'` of the finite volume `Λ`, computed in `Λ` with
the couplings outside `S'` removed, is the correlation of the model on `S'`. -/
theorem integral_spin_mul_spin_inside_eq (Λ : Finset α) (S' : Finset (SetLike.coe Λ : Set α))
    (J : Sym2 α → ℝ) {a b : (SetLike.coe Λ : Set α)} (ha : a ∈ S') (hb : b ∈ S') :
    ∫ x, (((x a : ℤˣ) : ℤ) : ℝ) * (((x b : ℤˣ) : ℤ) : ℝ) ∂Measure.count.tilted
        ((G.induce (SetLike.coe Λ : Set α)).isingEnergy 0
          fun e ↦ if ∀ v ∈ e, v ∈ S' then J (e.map Subtype.val) else 0) =
      ⟪⟨a, mem_map_of_mem (Function.Embedding.subtype _) ha⟩,
        ⟨b, mem_map_of_mem (Function.Embedding.subtype _) hb⟩⟫[S'.map
          (Function.Embedding.subtype _), J] := by
  classical
  set S := S'.map (Function.Embedding.subtype (· ∈ (SetLike.coe Λ : Set α))) with hS
  have hSΛ : S ⊆ Λ := fun x hx ↦ by
    obtain ⟨w, -, rfl⟩ := mem_map.1 hx
    exact w.property
  have hmem (v : Set.Elem (SetLike.coe Λ)) : v.val ∈ S ↔ v ∈ S' :=
    mem_map' (Function.Embedding.subtype _)
  have h := G.integral_tilted_isingEnergy_induce_of_subset hSΛ 0 J fun y ↦
    (((y ⟨a, mem_map_of_mem (Function.Embedding.subtype _) ha⟩ : ℤˣ) : ℤ) : ℝ) *
      (((y ⟨b, mem_map_of_mem (Function.Embedding.subtype _) hb⟩ : ℤˣ) : ℤ) : ℝ)
  simp only [Pi.zero_apply, ite_self, hmem] at h
  exact h

/-- The neighbours of `x` outside a part of `Λ` are those in `Λ` outside it, and those outside
`Λ`. -/
private lemma sum_neighbor_sdiff [G.LocallyFinite] (Λ : Finset α)
    (S' : Finset (SetLike.coe Λ : Set α)) (x : (SetLike.coe Λ : Set α)) (f : α → ℝ) :
    ∑ y ∈ G.neighborFinset x \ S'.map (Function.Embedding.subtype _), f y =
      (∑ y ∈ S'ᶜ with (G.induce (SetLike.coe Λ : Set α)).Adj x y, f y.val) +
        ∑ y ∈ G.neighborFinset x \ Λ, f y := by
  have hsplit : G.neighborFinset x \ S'.map (Function.Embedding.subtype _) =
      Max.max ((filter (fun y ↦ (G.induce (SetLike.coe Λ : Set α)).Adj x y) S'ᶜ).map
        (Function.Embedding.subtype (· ∈ (SetLike.coe Λ : Set α)))) (G.neighborFinset x \ Λ) := by
    ext y
    by_cases hy : y ∈ Λ
    · simp [hy, and_comm]
    · simp [hy]
  rw [hsplit, sum_union, sum_map]
  · rfl
  refine Finset.disjoint_left.2 fun y h1 h2 ↦ ?_
  obtain ⟨w, -, rfl⟩ := mem_map.1 h1
  exact (mem_sdiff.1 h2).right w.property

/-- The flux out of `S'` inside `Λ`, together with the boundary term, is the flux out of `S'` in the
whole graph. -/
private lemma flux_eq [G.LocallyFinite] (Λ : Finset α) (S' : Finset (SetLike.coe Λ : Set α))
    (o : (SetLike.coe Λ : Set α)) (hoS : o ∈ S') (J J' : Sym2 α → ℝ) :
    let H := G.induce (SetLike.coe Λ : Set α)
    let ν := Measure.count.tilted (H.isingEnergy 0
      fun e ↦ if ∀ v ∈ e, v ∈ S' then J (e.map Subtype.val) else 0)
    let S := S'.map (Function.Embedding.subtype (· ∈ (SetLike.coe Λ : Set α)))
    (∑ x ∈ S', ∑ y ∈ S'ᶜ, if H.Adj x y then J' s(x.val, y.val) *
          ∫ z, (((z o : ℤˣ) : ℤ) : ℝ) * (((z x : ℤˣ) : ℤ) : ℝ) ∂ν else 0) +
        ∑ x ∈ S', (∑ y ∈ G.neighborFinset x \ Λ, J' s(x.val, y)) *
          ∫ z, (((z x : ℤˣ) : ℤ) : ℝ) * (((z o : ℤˣ) : ℤ) : ℝ) ∂ν =
      ∑ x : (SetLike.coe S : Set α), (∑ y ∈ G.neighborFinset x \ S, J' s(x.val, y)) *
        ⟪⟨o, mem_coe.2 (mem_map_of_mem (Function.Embedding.subtype _) hoS)⟩, x⟫[S, J] := by
  classical
  intro H ν S
  have hterm (x) (hx : x ∈ S') :
      (∑ y ∈ S'ᶜ, if H.Adj x y then J' s(x.val, y.val) *
          ∫ z, (((z o : ℤˣ) : ℤ) : ℝ) * (((z x : ℤˣ) : ℤ) : ℝ) ∂ν else 0) +
        (∑ y ∈ G.neighborFinset x \ Λ, J' s(x.val, y)) *
          ∫ z, (((z x : ℤˣ) : ℤ) : ℝ) * (((z o : ℤˣ) : ℤ) : ℝ) ∂ν =
        (∑ y ∈ G.neighborFinset x \ S, J' s(x.val, y)) *
          ⟪⟨o, mem_coe.2 (mem_map_of_mem (Function.Embedding.subtype _) hoS)⟩,
            ⟨x, mem_coe.2 (mem_map_of_mem (Function.Embedding.subtype _) hx)⟩⟫[S, J] := by
    rw [show (fun z : Set.Elem (SetLike.coe Λ) → ℤˣ ↦
        (((z x : ℤˣ) : ℤ) : ℝ) * (((z o : ℤˣ) : ℤ) : ℝ)) =
      fun z ↦ (((z o : ℤˣ) : ℤ) : ℝ) * (((z x : ℤˣ) : ℤ) : ℝ) from
        funext fun _ ↦ mul_comm _ _, integral_spin_mul_spin_inside_eq G Λ S' J hoS hx,
      sum_neighbor_sdiff G Λ S' x fun y ↦ J' s(x.val, y), add_mul]
    congr 1
    rw [sum_filter, sum_mul]
    exact sum_congr rfl fun y _ ↦ by rw [ite_mul, zero_mul]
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
    {h : α → ℝ} {J J' : Sym2 α → ℝ} {c m : ℝ} (hh : ∀ v, 0 ≤ h v) (hJ : ∀ e ∈ G.edgeSet, 0 ≤ J e)
    (hJ' : ∀ e ∈ G.edgeSet, 0 ≤ J' e)
    (hm : ∀ u : (SetLike.coe Λ : Set α), ∫ x, (((x u : ℤˣ) : ℤ) : ℝ) ∂Measure.count.tilted
      ((G.induce (SetLike.coe Λ : Set α)).isingEnergy (fun v ↦ h v.val)
        fun e ↦ J (e.map Subtype.val)) ≤ m)
    (hc : ∀ S ⊆ Λ, ∀ ho : o ∈ S, c ≤ ∑ x : (SetLike.coe S : Set α),
      (∑ y ∈ G.neighborFinset x \ S, J' s(x.val, y)) * ⟪⟨o, ho⟩, x⟫[S, J]) :
    let E := fun t : ℝ ↦ (G.induce (SetLike.coe Λ : Set α)).isingEnergy (fun v ↦ h v.val)
      fun e ↦ J (e.map Subtype.val) + t * J' (e.map Subtype.val)
    let M := fun t : ℝ ↦ ∫ x, (((x ⟨o, ho⟩ : ℤˣ) : ℤ) : ℝ) ∂Measure.count.tilted (E t)
    c * (1 - M 0 ^ 2) ≤ m * deriv M 0 +
      ∑ x : (SetLike.coe Λ : Set α), (∑ y ∈ G.neighborFinset x \ Λ, J' s(x.val, y)) *
        ((∫ y, (((y x : ℤˣ) : ℤ) : ℝ) * (((y ⟨o, ho⟩ : ℤˣ) : ℤ) : ℝ)
            ∂Measure.count.tilted (E 0)) -
          (∫ y, (((y x : ℤˣ) : ℤ) : ℝ) ∂Measure.count.tilted (E 0)) * M 0) := by
  classical
  intro E M
  set H := G.induce (SetLike.coe Λ : Set α) with hH
  have hedge {K : Sym2 α → ℝ} (hK : ∀ e ∈ G.edgeSet, 0 ≤ K e) :
      ∀ e ∈ H.edgeSet, 0 ≤ K (e.map Subtype.val) := fun e he ↦ hK _ <| by
    induction e using Sym2.ind with
    | _ a b => exact he
  have hE0 : E 0 = H.isingEnergy (fun v ↦ h v.val) fun e ↦ J (e.map Subtype.val) := by
    simp only [E, zero_mul, add_zero]
    rfl
  have key := H.mul_one_sub_sq_le_mul_deriv_isingEnergy (h := fun v ↦ h v.val)
    (b := fun x ↦ ∑ y ∈ G.neighborFinset x \ Λ, J' s(x.val, y))
    (J := fun e ↦ J (e.map Subtype.val)) (J' := fun e ↦ J' (e.map Subtype.val)) (c := c) (m := m)
    (fun _ ↦ hh _) (hedge hJ) (hedge hJ')
    (fun x ↦ sum_nonneg fun y hy ↦ hJ' _ ((G.mem_neighborFinset _ _).1 (mem_sdiff.1 hy).left))
    ⟨o, ho⟩ (fun u _ _ _ ↦ hm u) fun S' hoS ↦ ?_
  · simp only [M, hE0]
    exact key
  set S := S'.map (Function.Embedding.subtype (· ∈ (SetLike.coe Λ : Set α))) with hS
  have hSΛ : S ⊆ Λ := fun x hx ↦ by
    obtain ⟨w, -, rfl⟩ := mem_map.1 hx
    exact w.property
  have hoS' : o ∈ S := mem_map_of_mem (Function.Embedding.subtype _) hoS
  refine (hc S hSΛ hoS').trans_eq ?_
  exact (flux_eq G Λ S' ⟨o, ho⟩ hoS J J').symm

end SimpleGraph
