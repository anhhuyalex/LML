/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Probability.LatticeFieldTheory.IsingSharpnessInequality
public import Mathlib.Combinatorics.SimpleGraph.Metric
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Units
public import LeanMachineLearning.ForMathlib.Probability.Gibbs.IsingEnergy
import LeanMachineLearning.ForMathlib.Probability.Gibbs.IsingVolume
import LeanMachineLearning.ForMathlib.Probability.LatticeFieldTheory.IsingGraphInequalities

/-!
# Exponential decay of Ising correlations from a finite set with small boundary flux

Suppose that around every site `a` of a locally finite graph there is a finite set `S a` of
radius less than `L` whose boundary flux `∑_{x ∈ S a} ∑_{y ∈ N x \\ S a} J_{xy} ⟨σ_a σ_x⟩_{S a}` is
at most `q`. Then in every finite volume, without field, `⟨σ_a σ_z⟩ ≤ q ^ n` for sites at
distance at least `n L`. This gives exponential decay when `q < 1`. The graph need not be
transitive.

## Main results

* `SimpleGraph.sum_integral_spin_mul_spin_le_div_induce`: the susceptibility is bounded.
* `SimpleGraph.integral_spin_mul_spin_le_pow_induce`: the decay.
* `SimpleGraph.integral_spin_le_div_induce`: in a field `h` the magnetization is at most
  `N h / (1 - q)`, where `N` bounds the number of sites of the sets and `q < 1`.

## References

* H. Duminil-Copin, V. Tassion, *A new proof of the sharpness of the phase transition for Bernoulli
  percolation and the Ising model*, Comm. Math. Phys. 343 (2016), 725–745, Lemma 2.3, which is for
  `ℤ^d` and weights `tanh J`.
* B. Simon, *Correlation inequalities and the decay of correlations in ferromagnets*, Comm. Math.
  Phys. 77 (1980), 111–126.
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

omit [DecidableEq α] in
/-- Without field, in a ferromagnet, a correlation of two spins lies between `0` and `1` and grows
with the volume. -/
private lemma corr_bounds {S Λ : Finset α} (hS : S ⊆ Λ) {J : Sym2 α → ℝ}
    (hJ : ∀ e ∈ G.edgeSet, 0 ≤ J e) (a b : (SetLike.coe S : Set α)) :
    0 ≤ ⟪a, b⟫[S, J] ∧ ⟪a, b⟫[S, J] ≤ 1 ∧
      ⟪a, b⟫[S, J] ≤ ⟪⟨a.val, hS a.property⟩, ⟨b.val, hS b.property⟩⟫[Λ, J] := by
  classical
  have hJS : ∀ e ∈ (G.induce (SetLike.coe S : Set α)).edgeSet, 0 ≤ J (e.map Subtype.val) :=
    fun e he ↦ hJ _ <| by
      induction e using Sym2.ind with
      | _ u v => exact he
  set ψ : (Set.Elem (SetLike.coe S : Set α) → ℤˣ) →* ℤˣ :=
    Pi.evalMonoidHom (fun _ ↦ ℤˣ) a * Pi.evalMonoidHom (fun _ ↦ ℤˣ) b with hψ
  have hψ' (x : Set.Elem (SetLike.coe S : Set α) → ℤˣ) :
      ((ψ x : ℤ) : ℝ) = ((x a : ℤ) : ℝ) * ((x b : ℤ) : ℝ) := by simp [hψ]
  have h0 := (G.induce (SetLike.coe S : Set α)).abs_integral_tilted_isingEnergy_le le_rfl
    (h := 0) (h' := 0) (J := fun e ↦ J (e.map Subtype.val))
    (J' := fun e ↦ J (e.map Subtype.val)) (fun _ ↦ by simp) hJS
    (fun e he ↦ (abs_of_nonneg (hJS e he)).le) ψ
  have hmono := G.integral_tilted_isingEnergy_induce_mono hS (h := 0) (fun _ ↦ le_rfl) hJ ψ
  simp only [hψ', Pi.zero_apply] at h0 hmono
  have : IsProbabilityMeasure (Measure.count.tilted
      ((G.induce (SetLike.coe S : Set α)).isingEnergy 0 fun e ↦ J (e.map Subtype.val))) :=
    isProbabilityMeasure_tilted .of_finite
  refine ⟨(abs_nonneg _).trans h0, ?_, hmono⟩
  refine (integral_mono .of_finite (integrable_const 1) fun x ↦ ?_).trans_eq (by simp)
  rcases Int.units_eq_one_or (x a) with h1 | h1 <;>
    rcases Int.units_eq_one_or (x b) with h2 | h2 <;> simp [h1, h2]

/-- The flux out of the part of `T` inside `Λ`, computed in `Λ`, is at most the flux out of `T`. -/
private lemma flux_le [G.LocallyFinite] (Λ T : Finset α) {J : Sym2 α → ℝ}
    (hJ : ∀ e ∈ G.edgeSet, 0 ≤ J e) (a : (SetLike.coe Λ : Set α)) (ha : a.val ∈ T) :
    let H := G.induce (SetLike.coe Λ : Set α)
    let S' : Finset (SetLike.coe Λ : Set α) := {x | x.val ∈ T}
    (∑ x ∈ S', (∫ z, (((z a : ℤˣ) : ℤ) : ℝ) * (((z x : ℤˣ) : ℤ) : ℝ) ∂Measure.count.tilted
          (H.isingEnergy 0 fun e ↦ if ∀ v ∈ e, v ∈ S' then J (e.map Subtype.val) else 0)) *
        ∑ y ∈ S'ᶜ, if H.Adj x y then J s(x.val, y.val) else 0) ≤
      ∑ x : (SetLike.coe T : Set α),
        (∑ y ∈ G.neighborFinset x \ T, J s(x.val, y)) * ⟪⟨a.val, ha⟩, x⟫[T, J] := by
  classical
  intro H S'
  have hJN (x : α) : ∀ y ∈ G.neighborFinset x \ T, 0 ≤ J s(x, y) := fun y hy ↦
    hJ _ ((G.mem_neighborFinset _ _).1 (mem_sdiff.1 hy).left)
  have hS'T {x : (SetLike.coe Λ : Set α)} (hx : x ∈ S') : x.val ∈ T := (mem_filter.1 hx).2
  have hsub : S'.map (Function.Embedding.subtype _) ⊆ T := fun x hx ↦ by
    obtain ⟨w, hw, rfl⟩ := mem_map.1 hx
    exact hS'T hw
  set f : α → ℝ := fun x ↦ if hx : x ∈ T then
    (∑ y ∈ G.neighborFinset x \ T, J s(x, y)) * ⟪⟨a.val, ha⟩, ⟨x, hx⟩⟫[T, J] else 0 with hf
  have hf0 (x : α) : 0 ≤ f x := by
    by_cases hx : x ∈ T
    · simp only [hf, dite_eq_left hx]
      exact mul_nonneg (sum_nonneg (hJN x)) (corr_bounds G (Subset.refl T) hJ _ _).1
    · simp [hf, hx]
  have hbound (x) (hx : x ∈ S') :
      (∫ z, (((z a : ℤˣ) : ℤ) : ℝ) * (((z x : ℤˣ) : ℤ) : ℝ) ∂Measure.count.tilted
          (H.isingEnergy 0 fun e ↦ if ∀ v ∈ e, v ∈ S' then J (e.map Subtype.val) else 0)) *
        (∑ y ∈ S'ᶜ, if H.Adj x y then J s(x.val, y.val) else 0) ≤ f x.val := by
    have haS : a ∈ S' := mem_filter.2 ⟨mem_univ _, ha⟩
    have hcorr := integral_spin_mul_spin_inside_eq G Λ S' J haS hx
    have hb := corr_bounds G hsub hJ ⟨a.val, mem_map_of_mem (Function.Embedding.subtype _) haS⟩
      ⟨x.val, mem_map_of_mem (Function.Embedding.subtype _) hx⟩
    rw [hcorr, mul_comm]
    simp only [hf, dite_eq_left (hS'T hx)]
    refine mul_le_mul ?_ hb.2.2 hb.1 (sum_nonneg (hJN _))
    have hm := sum_map (filter (fun y ↦ H.Adj x y) S'ᶜ)
      (Function.Embedding.subtype (· ∈ (SetLike.coe Λ : Set α))) fun y ↦ J s(x.val, y)
    simp only [Function.Embedding.subtype_apply] at hm
    rw [← sum_filter, ← hm]
    refine sum_le_sum_of_subset_of_nonneg (fun y hy ↦ ?_) fun y hy _ ↦ hJN _ y hy
    obtain ⟨w, hw, rfl⟩ := mem_map.1 hy
    obtain ⟨hwS, hadj⟩ := mem_filter.1 hw
    exact mem_sdiff.2 ⟨(G.mem_neighborFinset _ _).2 hadj,
      fun h ↦ mem_compl.1 hwS (mem_filter.2 ⟨mem_univ _, h⟩)⟩
  refine (sum_le_sum hbound).trans ?_
  have hm := sum_map S' (Function.Embedding.subtype (· ∈ (SetLike.coe Λ : Set α))) f
  simp only [Function.Embedding.subtype_apply] at hm
  rw [← hm]
  refine (sum_le_sum_of_subset_of_nonneg hsub fun x _ _ ↦ hf0 x).trans_eq ?_
  rw [← sum_attach]
  refine sum_congr rfl fun x _ ↦ ?_
  simp only [hf, dite_eq_left x.property]
  rfl

/-- A correlation computed with the couplings inside `T` only lies between `0` and `1`. -/
private lemma inside_corr_mem (Λ T : Finset α) {J : Sym2 α → ℝ} (hJ : ∀ e ∈ G.edgeSet, 0 ≤ J e)
    (a : (SetLike.coe Λ : Set α)) (ha : a.val ∈ T) :
    let H := G.induce (SetLike.coe Λ : Set α)
    let S' : Finset (SetLike.coe Λ : Set α) := {x | x.val ∈ T}
    ∀ x ∈ S', (∫ z, (((z a : ℤˣ) : ℤ) : ℝ) * (((z x : ℤˣ) : ℤ) : ℝ) ∂Measure.count.tilted
        (H.isingEnergy 0 fun e ↦ if ∀ v ∈ e, v ∈ S' then J (e.map Subtype.val) else 0)) ∈
      Set.Icc (0 : ℝ) 1 := by
  classical
  intro H S' x hx
  have haS : a ∈ S' := mem_filter.2 ⟨mem_univ _, ha⟩
  have h1 := corr_bounds G (Subset.refl (S'.map (Function.Embedding.subtype _))) hJ
    ⟨a.val, mem_map_of_mem (Function.Embedding.subtype _) haS⟩
    ⟨x.val, mem_map_of_mem (Function.Embedding.subtype _) hx⟩
  have e := integral_spin_mul_spin_inside_eq G Λ S' J haS hx
  exact ⟨h1.1.trans_eq e.symm, e.trans_le h1.2.1⟩

/-- **The boundary sum of the Simon-Lieb inequality** applied to a nonnegative quantity `M` that is
largest at the centre `b` of a set of flux at most `q` is at most `q * M b`. -/
private lemma sum_inside_mul_le [G.LocallyFinite] (Λ T : Finset α) {J : Sym2 α → ℝ}
    (hJ : ∀ e ∈ G.edgeSet, 0 ≤ J e) (b : (SetLike.coe Λ : Set α)) (hb : b.val ∈ T) {q : ℝ}
    (hq : ∑ x : (SetLike.coe T : Set α),
      (∑ y ∈ G.neighborFinset x \ T, J s(x.val, y)) * ⟪⟨b.val, hb⟩, x⟫[T, J] ≤ q)
    (M : Set.Elem (SetLike.coe Λ : Set α) → ℝ) (hM : ∀ y, M y ≤ M b) (hMb : 0 ≤ M b) :
    let H := G.induce (SetLike.coe Λ : Set α)
    let S' : Finset (SetLike.coe Λ : Set α) := {x | x.val ∈ T}
    ∑ x ∈ S', (∫ z, (((z b : ℤˣ) : ℤ) : ℝ) * (((z x : ℤˣ) : ℤ) : ℝ) ∂Measure.count.tilted
          (H.isingEnergy 0 fun e ↦ if ∀ v ∈ e, v ∈ S' then J (e.map Subtype.val) else 0)) *
        (∑ y ∈ S'ᶜ, if H.Adj x y then J s(x.val, y.val) * M y else 0) ≤ q * M b := by
  classical
  intro H S'
  rw [mul_comm q]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left ((flux_le G Λ T hJ b hb).trans hq) hMb)
  rw [mul_sum]
  refine sum_le_sum fun x hx ↦ ?_
  rw [mul_left_comm, mul_sum S'ᶜ _ (M b)]
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun y _ ↦ ?_)
    (inside_corr_mem G Λ T hJ b hb x hx).1
  split_ifs with hxy
  · rw [mul_comm (M b)]
    exact mul_le_mul_of_nonneg_left (hM y) <| hJ _ <| by exact hxy
  · rw [mul_zero]

/-- **Exponential decay from a finite set with small boundary flux.** Around every site `a` let
`S a` be a set of radius less than `L` with flux at most `q`. Then in every finite volume without
field, sites at distance at least `n L` have a correlation at most `q ^ n`. -/
theorem integral_spin_mul_spin_le_pow_induce [G.LocallyFinite] (Λ : Finset α) {J : Sym2 α → ℝ}
    (hJ : ∀ e ∈ G.edgeSet, 0 ≤ J e) {q : ℝ} {L : ℕ} (S : α → Finset α) (hmem : ∀ a, a ∈ S a)
    (hrad : ∀ a, ∀ x ∈ S a, G.edist a x < L)
    (hq : ∀ a, ∑ x : (SetLike.coe (S a) : Set α),
      (∑ y ∈ G.neighborFinset x \ S a, J s(x.val, y)) * ⟪⟨a, hmem a⟩, x⟫[S a, J] ≤ q)
    (n : ℕ) (a z : (SetLike.coe Λ : Set α)) (h : ((n * L : ℕ) : ℕ∞) ≤ G.edist a z) :
    ⟪a, z⟫[Λ, J] ≤ q ^ n := by
  classical
  induction n generalizing a with
  | zero => simpa using (corr_bounds G (Subset.refl Λ) hJ a z).2.1
  | succ n ih =>
    set H := G.induce (SetLike.coe Λ : Set α) with hH
    set S' : Finset (SetLike.coe Λ : Set α) := {x | x.val ∈ S a.val} with hS'
    have haS : a ∈ S' := mem_filter.2 ⟨mem_univ _, hmem _⟩
    have hzS : z ∉ S' := fun hz ↦ by
      have h1 := hrad _ _ (mem_filter.1 hz).2
      refine (h.trans_lt h1).not_ge (ENat.natCast_le_natCast.2 ?_)
      exact Nat.le_mul_of_pos_left L n.succ_pos
    have hq0 : 0 ≤ q := le_trans (sum_nonneg fun x _ ↦ mul_nonneg
      (sum_nonneg fun y hy ↦ hJ _ ((G.mem_neighborFinset _ _).1 (mem_sdiff.1 hy).left))
      (corr_bounds G (Subset.refl _) hJ _ _).1) (hq a.val)
    have hJH : ∀ e ∈ H.edgeSet, 0 ≤ J (e.map Subtype.val) := fun e he ↦ hJ _ <| by
      induction e using Sym2.ind with
      | _ u v => exact he
    have key := H.integral_spin_mul_spin_le_sum_boundary_isingEnergy (h := 0)
      (J := fun e ↦ J (e.map Subtype.val)) (fun _ ↦ le_rfl) hJH S' haS hzS
    simp only [Pi.zero_apply, zero_mul, zero_add] at key
    refine key.trans ?_
    rw [pow_succ]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      ((flux_le G Λ (S a.val) hJ a (hmem _)).trans (hq a.val)) (pow_nonneg hq0 n))
    rw [mul_sum]
    refine sum_le_sum fun x hx ↦ ?_
    rw [mul_left_comm (q ^ n), mul_sum S'ᶜ _ (q ^ n)]
    refine mul_le_mul_of_nonneg_left (sum_le_sum fun y _ ↦ ?_) ?_
    · split_ifs with hxy
      swap
      · simp
      rw [mul_comm (q ^ n)]
      refine mul_le_mul_of_nonneg_left (ih y ?_) (hJH s(x, y) hxy)
      have h1 : G.edist a y ≤ L := (G.edist_triangle (v := x.val)).trans <| by
        rw [(edist_eq_one_iff_adj (G := G)).2 (show G.Adj x.val y.val from hxy)]
        exact Order.add_one_le_of_lt (hrad _ _ (mem_filter.1 hx).2)
      have h2 := h.trans ((G.edist_triangle (v := y.val)).trans (add_le_add_left h1 _))
      rw [Nat.succ_mul, Nat.cast_add, add_comm (L : ℕ∞)] at h2
      exact (ENat.add_le_add_iff_right (ENat.natCast_ne_top L)).1 h2
    · rw [integral_spin_mul_spin_inside_eq G Λ S' J haS hx]
      exact (corr_bounds G (Subset.refl _) hJ _ _).1

/-- **Small flux bounds the magnetization linearly in the field.** Around every site `a` let `S a`
have at most `N` sites and flux at most `q < 1`. Then in every finite volume with a field `h ≥ 0`
every magnetization is at most `N h / (1 - q)`. -/
theorem integral_spin_le_div_induce [G.LocallyFinite] (Λ : Finset α) {J : Sym2 α → ℝ}
    (hJ : ∀ e ∈ G.edgeSet, 0 ≤ J e) {h q : ℝ} (hh : 0 ≤ h) (hq1 : q < 1) {N : ℕ}
    (S : α → Finset α) (hmem : ∀ a, a ∈ S a) (hcard : ∀ a, #(S a) ≤ N)
    (hq : ∀ a, ∑ x : (SetLike.coe (S a) : Set α),
      (∑ y ∈ G.neighborFinset x \ S a, J s(x.val, y)) * ⟪⟨a, hmem a⟩, x⟫[S a, J] ≤ q)
    (a : Set.Elem (SetLike.coe Λ : Set α)) :
    ∫ x, (((x a : ℤˣ) : ℤ) : ℝ) ∂Measure.count.tilted
      ((G.induce (SetLike.coe Λ : Set α)).isingEnergy (fun _ ↦ h) fun e ↦ J (e.map Subtype.val)) ≤
      N * h / (1 - q) := by
  classical
  set H := G.induce (SetLike.coe Λ : Set α) with hH
  have hJH : ∀ e ∈ H.edgeSet, 0 ≤ J (e.map Subtype.val) := fun e he ↦ hJ _ <| by
    induction e using Sym2.ind with
    | _ u v => exact he
  set M : Set.Elem (SetLike.coe Λ : Set α) → ℝ := fun y ↦ ∫ x, (((x y : ℤˣ) : ℤ) : ℝ)
    ∂Measure.count.tilted (H.isingEnergy (fun _ ↦ h) fun e ↦ J (e.map Subtype.val)) with hM
  have : Nonempty (SetLike.coe Λ : Set α) := ⟨a⟩
  obtain ⟨b, -, hb⟩ := exists_max_image univ M univ_nonempty
  have hMb0 : 0 ≤ M b := by
    refine (abs_nonneg _).trans (H.abs_integral_tilted_isingEnergy_le le_rfl (h := fun _ ↦ h)
      (h' := fun _ ↦ h) (J := fun e ↦ J (e.map Subtype.val))
      (J' := fun e ↦ J (e.map Subtype.val)) (fun _ ↦ (abs_of_nonneg hh).le) hJH
      (fun e he ↦ (abs_of_nonneg (hJH e he)).le) (Pi.evalMonoidHom (fun _ ↦ ℤˣ) b))
  set S' : Finset (SetLike.coe Λ : Set α) := {x | x.val ∈ S b.val} with hS'
  have hbS : b ∈ S' := mem_filter.2 ⟨mem_univ _, hmem _⟩
  have key := H.integral_spin_le_sum_boundary_isingEnergy (h := fun _ ↦ h)
    (J := fun e ↦ J (e.map Subtype.val)) (fun _ ↦ hh) hJH S' hbS
  have hstep : M b ≤ N * h + q * M b := by
    refine key.trans ?_
    have hT := inside_corr_mem G Λ (S b.val) hJ b (hmem _)
    simp only [mul_add, sum_add_distrib]
    refine add_le_add ?_ (sum_inside_mul_le G Λ (S b.val) hJ b (hmem _) (hq _) M
      (fun y ↦ hb y (mem_univ _)) hMb0)
    refine (sum_le_sum fun x hx ↦ mul_le_of_le_one_left hh (hT x hx).2).trans ?_
    rw [sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right (Nat.cast_le.2 ?_) hh
    exact (card_le_card_of_injOn Subtype.val (fun x hx ↦ (mem_filter.1 hx).2)
      Subtype.val_injective.injOn).trans (hcard _)
  refine (hb a (mem_univ _)).trans ?_
  rw [le_div_iff₀ (sub_pos.2 hq1)]
  linarith

/-- **Small flux bounds the susceptibility.** Around every site `a` let `S a` have at most `N`
sites and flux at most `q < 1`. Then in every finite volume without field the correlations of a
site with all sites add up to at most `N / (1 - q)`. -/
theorem sum_integral_spin_mul_spin_le_div_induce [G.LocallyFinite] (Λ : Finset α)
    {J : Sym2 α → ℝ} (hJ : ∀ e ∈ G.edgeSet, 0 ≤ J e) {q : ℝ} (hq1 : q < 1) {N : ℕ}
    (S : α → Finset α) (hmem : ∀ a, a ∈ S a) (hcard : ∀ a, #(S a) ≤ N)
    (hq : ∀ a, ∑ x : (SetLike.coe (S a) : Set α),
      (∑ y ∈ G.neighborFinset x \ S a, J s(x.val, y)) * ⟪⟨a, hmem a⟩, x⟫[S a, J] ≤ q)
    (a : (SetLike.coe Λ : Set α)) :
    ∑ z, ⟪a, z⟫[Λ, J] ≤ N / (1 - q) := by
  classical
  set H := G.induce (SetLike.coe Λ : Set α) with hH
  have hJH : ∀ e ∈ H.edgeSet, 0 ≤ J (e.map Subtype.val) := fun e he ↦ hJ _ <| by
    induction e using Sym2.ind with
    | _ u v => exact he
  set M : Set.Elem (SetLike.coe Λ : Set α) → ℝ := fun y ↦ ∑ z, ⟪y, z⟫[Λ, J] with hM
  obtain ⟨b, -, hb⟩ := exists_max_image univ M ⟨a, mem_univ _⟩
  have hMb0 : 0 ≤ M b := sum_nonneg fun z _ ↦ (corr_bounds G (Subset.refl Λ) hJ _ _).1
  set S' : Finset (SetLike.coe Λ : Set α) := {x | x.val ∈ S b.val} with hS'
  have hbS : b ∈ S' := mem_filter.2 ⟨mem_univ _, hmem _⟩
  set T : Set.Elem (SetLike.coe Λ : Set α) → ℝ := fun x ↦ ∫ z,
    (((z b : ℤˣ) : ℤ) : ℝ) * (((z x : ℤˣ) : ℤ) : ℝ) ∂Measure.count.tilted
      (H.isingEnergy 0 fun e ↦ if ∀ v ∈ e, v ∈ S' then J (e.map Subtype.val) else 0) with hT
  have hT0 (x) (hx : x ∈ S') : 0 ≤ T x := (inside_corr_mem G Λ (S b.val) hJ b (hmem _) x hx).1
  set B : Set.Elem (SetLike.coe Λ : Set α) → ℝ := fun z ↦ ∑ x ∈ S', T x *
    ∑ y ∈ S'ᶜ, if H.Adj x y then J s(x.val, y.val) * ⟪y, z⟫[Λ, J] else 0 with hB
  have hB0 (z) : 0 ≤ B z := sum_nonneg fun x hx ↦ mul_nonneg (hT0 x hx) <|
    sum_nonneg fun y _ ↦ by
      split_ifs with hxy
      · exact mul_nonneg (hJH s(x, y) hxy) (corr_bounds G (Subset.refl Λ) hJ _ _).1
      · exact le_rfl
  have hterm (z) : ⟪b, z⟫[Λ, J] ≤ (if z ∈ S' then 1 else 0) + B z := by
    split_ifs with hz
    · exact (corr_bounds G (Subset.refl Λ) hJ b z).2.1.trans (le_add_of_nonneg_right (hB0 z))
    · have key := H.integral_spin_mul_spin_le_sum_boundary_isingEnergy (h := 0)
        (J := fun e ↦ J (e.map Subtype.val)) (fun _ ↦ le_rfl) hJH S' hbS hz
      simp only [Pi.zero_apply, zero_mul, zero_add] at key
      rwa [zero_add]
  have hsum : ∑ z, B z ≤ q * M b := by
    have hswap : ∑ z, B z = ∑ x ∈ S', T x *
        ∑ y ∈ S'ᶜ, if H.Adj x y then J s(x.val, y.val) * M y else 0 := by
      rw [hB, sum_comm]
      refine sum_congr rfl fun x _ ↦ ?_
      rw [← mul_sum, sum_comm]
      refine congrArg _ (sum_congr rfl fun y _ ↦ ?_)
      split_ifs
      · rw [hM, mul_sum]
      · exact sum_const_zero
    rw [hswap]
    exact sum_inside_mul_le G Λ (S b.val) hJ b (hmem _) (hq _) M (fun y ↦ hb y (mem_univ _)) hMb0
  have hcardS : (#S' : ℝ) ≤ N := Nat.cast_le.2 <|
    (card_le_card_of_injOn Subtype.val (fun x hx ↦ (mem_filter.1 hx).2)
      Subtype.val_injective.injOn).trans (hcard _)
  have hstep : M b ≤ N + q * M b := by
    refine (sum_le_sum fun z _ ↦ hterm z).trans ?_
    rw [sum_add_distrib, sum_boole, filter_univ_mem]
    exact add_le_add hcardS hsum
  refine (hb a (mem_univ _)).trans ?_
  rw [le_div_iff₀ (sub_pos.2 hq1)]
  linarith

end SimpleGraph
