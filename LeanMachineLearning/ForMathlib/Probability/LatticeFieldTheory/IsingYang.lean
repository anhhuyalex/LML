/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.LatticeFieldTheory.IsingWidthLimit
public import LeanMachineLearning.ForMathlib.Probability.LatticeFieldTheory.IsingCriticalBeta
public import LeanMachineLearning.ForMathlib.Probability.LatticeFieldTheory.IsingDualBox
import LeanMachineLearning.ForMathlib.Probability.LatticeFieldTheory.IsingUniqueness
import Mathlib.Analysis.SpecialFunctions.Arsinh
import LeanMachineLearning.ForMathlib.LinearAlgebra.Matrix.PerronGrowth
import LeanMachineLearning.ForMathlib.LinearAlgebra.Matrix.TransferMatrix
public import LeanMachineLearning.ForMathlib.Probability.Gibbs.IsingEnergy
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Units

/-!
# Yang's value bounds the spontaneous magnetization of the square lattice from below

By Griffiths' inequalities, fixing to plus all spins outside two separated boxes of a ferromagnet
bounds the correlation of their centres by the product of the plus magnetizations of the boxes.
Applied to the cylinders of the transfer matrix, this bounds the row correlations by
`⟨σ₀⟩₊²`, hence Yang's value by the square of the spontaneous magnetization.

## Main results

* `SimpleGraph.integral_spin_mul_spin_le_mul_plus_box`: the finite-volume bound, from
  `SimpleGraph.integral_spin_mul_spin_le_mul_plus`.
* `TauCeti.rpow_le_sq_integral_spin_isPlusState`: `(1 - sinh⁻⁴ 2β) ^ (1 / 4) ≤ ⟨σ₀⟩₊²` above the
  critical inverse temperature.

## References

* R. B. Griffiths, *Correlations in Ising ferromagnets. I, II*, J. Math. Phys. 8 (1967), 478–489.
* C. N. Yang, *The spontaneous magnetization of a two-dimensional Ising model*, Phys. Rev. 85
  (1952), 808–816. Yang's value is the magnetization; only the lower bound is proved here.
-/

public section

open Finset Matrix Filter MeasureTheory SimpleGraph
open scoped Topology

namespace SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ}

/- The spin at `v`. -/
local notation "s[" x ", " v "]" => (((x v : ℤˣ) : ℤ) : ℝ)

/- The couplings `β` inside `S` and the fields `β` for each neighbor outside `S`: the model on `S`
with plus boundary condition. -/
local notation "J[" S ", " β "]" =>
  (Set.indicator (SetLike.coe (Finset.sym2 S)) fun _ ↦ (β : ℝ))
local notation "h[" S ", " β "]" =>
  (Set.indicator (SetLike.coe S) fun i ↦ ∑ _k ∈ neighborFinset G i with _k ∉ S, (β : ℝ))

/-- **A part of a graph that looks like a box of the lattice** carries the plus state of that box:
the plus model on `S` has the magnetizations of the lattice box `e(S)` with plus boundary
condition. -/
private lemma integral_spin_plus_eq_lattice_box (S : Finset V) (β : ℝ) (e : V ↪ TauCeti.Site d)
    (he : ∀ v ∈ S, (G.neighborFinset v).map e =
      (TauCeti.latticeGraph d).neighborFinset (e v)) {a : V} (ha : a ∈ S) :
    ∫ x, s[x, a] ∂Measure.count.tilted (G.isingEnergy h[S, β] J[S, β]) =
      ∫ σ, TauCeti.spin σ (e a)
        ∂(TauCeti.isingPotential d β 0).gibbsDistribution (S.map e) ⊥ := by
  have hφ : ∀ v : (S : Set V), e v ∈ S.map e := fun v ↦ mem_map_of_mem e v.property
  let φ : G.induce (S : Set V) ≃g
      (TauCeti.latticeGraph d).comap (Subtype.val : ↥(S.map e) → TauCeti.Site d) :=
    { toEquiv := Equiv.ofBijective (fun v ↦ ⟨e v, hφ v⟩)
        ⟨fun v w h ↦ Subtype.ext (e.injective (congrArg Subtype.val h)), fun ⟨y, hy⟩ ↦ by
          obtain ⟨v, hv, rfl⟩ := mem_map.1 hy
          exact ⟨⟨v, hv⟩, rfl⟩⟩
      map_rel_iff' := fun {v w} ↦ by
        change (TauCeti.latticeGraph d).Adj (e v) (e w) ↔ G.Adj v w
        rw [← mem_neighborFinset, ← he v v.property, mem_map' e, mem_neighborFinset] }
  have hbdry (v : V) (hv : v ∈ S) :
      (TauCeti.latticeGraph d).neighborFinset (e v) \ S.map e =
        ((G.neighborFinset v).filter (· ∉ S)).map e := by
    rw [← he v hv, sdiff_eq_filter, filter_map]
    simp only [Function.comp_def, mem_map' e]
  have hJ : J[S, β] = fun f ↦ if f ∈ S.sym2 then (fun _ ↦ β) f else 0 := by
    funext f
    simp only [Set.indicator_apply, mem_coe]
  rw [hJ, G.integral_tilted_isingEnergy_induce S (fun _ ↦ β)
    (fun v hv ↦ Set.indicator_of_notMem (mt mem_coe.1 hv) _)
    (fun y ↦ (((y ⟨a, ha⟩ : ℤˣ) : ℤ) : ℝ)),
    TauCeti.integral_gibbsDistribution_isingPotential_bot,
    (G.induce (S : Set V)).integral_tilted_isingEnergy_iso φ.symm]
  have hfield : (fun w ↦ (fun i : (S : Set V) ↦ h[S, β] i) (φ.symm w)) =
      fun w : ↥(S.map e) ↦
        0 + β * ((TauCeti.latticeGraph d).neighborFinset w.val \ S.map e).card := by
    funext w
    obtain ⟨v, rfl⟩ := φ.surjective w
    rw [φ.symm_apply_apply, zero_add]
    dsimp only
    rw [Set.indicator_of_mem (mem_coe.2 v.property)]
    change _ = β * (((TauCeti.latticeGraph d).neighborFinset (e v) \ S.map e).card : ℝ)
    rw [hbdry v v.property, card_map, sum_const, nsmul_eq_mul, mul_comm]
  have hcoup : (fun f : Sym2 ↥(S.map e) ↦ β) = fun f ↦ β := rfl
  rw [hfield]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  have hspin : TauCeti.spin (Function.updateFinset ⊥ (S.map e) fun v ↦ decide (y v = -1)) (e a) =
      (((y (φ ⟨a, ha⟩) : ℤˣ) : ℤ) : ℝ) := by
    have h : Function.updateFinset (⊥ : TauCeti.Site d → Bool) (S.map e)
        (fun v ↦ decide (y v = -1)) (e a) = decide (y (φ ⟨a, ha⟩) = -1) := by
      rw [Function.updateFinset_def]
      exact dite_eq_left (mem_map_of_mem e ha)
    rcases Int.units_eq_one_or (y (φ ⟨a, ha⟩)) with h' | h' <;>
      simp [h, h']
  dsimp only
  rw [hspin]
  rfl

omit [DecidableEq V] in
/-- **The correlation of two separated boxes.** In a ferromagnetic Ising model without field, let
`A` and `B` be disjoint sets of sites without edges between them, each of which looks like a box of
the lattice `ℤ^d`. Then the correlation of `a ∈ A` and `b ∈ B` is at most the product of the
magnetizations of these boxes with plus boundary condition. -/
theorem integral_spin_mul_spin_le_mul_plus_box {β : ℝ} (hβ : 0 ≤ β) {A B : Finset V}
    (hAB : Disjoint A B) (hadj : ∀ v ∈ A, ∀ w ∈ B, ¬G.Adj v w)
    (eA eB : V ↪ TauCeti.Site d)
    (heA : ∀ v ∈ A, (G.neighborFinset v).map eA =
      (TauCeti.latticeGraph d).neighborFinset (eA v))
    (heB : ∀ v ∈ B, (G.neighborFinset v).map eB =
      (TauCeti.latticeGraph d).neighborFinset (eB v))
    {a b : V} (ha : a ∈ A) (hb : b ∈ B) :
    ∫ x, s[x, a] * s[x, b] ∂Measure.count.tilted (G.isingEnergy 0 fun _ ↦ β) ≤
      (∫ σ, TauCeti.spin σ (eA a)
          ∂(TauCeti.isingPotential d β 0).gibbsDistribution (A.map eA) ⊥) *
        ∫ σ, TauCeti.spin σ (eB b)
          ∂(TauCeti.isingPotential d β 0).gibbsDistribution (B.map eB) ⊥ := by
  classical
  rw [← G.integral_spin_plus_eq_lattice_box A β eA heA ha,
    ← G.integral_spin_plus_eq_lattice_box B β eB heB hb]
  simpa only [Pi.zero_apply, zero_add] using
    G.integral_spin_mul_spin_le_mul_plus (h := 0) (J := fun _ ↦ β) (fun _ ↦ le_rfl)
      (fun _ _ ↦ hβ) hAB hadj ha hb

end SimpleGraph

/- The weight of a row, and the symmetric transfer matrix between rows. -/
local notation "𝔴[" β "]" =>
  (fun σ ↦ Real.exp (∑ j, β * (((σ j : ℤˣ) : ℤ) : ℝ) * (((σ (finRotate _ j) : ℤˣ) : ℤ) : ℝ)))
local notation "𝔎[" β "]" =>
  (_root_.Matrix.of fun σ τ ↦
    Real.exp (∑ i, β * (((σ i : ℤˣ) : ℤ) : ℝ) * (((τ i : ℤˣ) : ℤ) : ℝ)))

/- The box of radius `r` around the origin of the plane. -/
local notation "Λ[" r "]" =>
  (Fintype.piFinset fun _ : Fin 2 ↦ Finset.Icc (-(r : ℤ)) (r : ℤ))

namespace Ising

open SimpleGraph TauCeti TauCeti.LatticeFieldTheory

/- The bonds of the cylinder of `n + 1` rows of `L` periodic sites: along a row, and between
consecutive rows. -/
local notation "𝔟[" n ", " L "]" =>
  (Sum.elim (fun p : Fin (n + 1) × Fin L ↦ s(p, (Prod.fst p, finRotate L (Prod.snd p))))
    (fun p : Fin n × Fin L ↦
      s((Fin.castSucc (Prod.fst p), Prod.snd p), (Fin.succ (Prod.fst p), Prod.snd p))))

/-- The energy of a sum over the bonds of a cylinder of width at least three. -/
private lemma isingEnergy_fromEdgeSet_cylinder {n L : ℕ} (hL : 3 ≤ L) (β : ℝ)
    (x : Fin (n + 1) × Fin L → ℤˣ) [Fintype (fromEdgeSet (Set.range 𝔟[n, L])).edgeSet] :
    (fromEdgeSet (Set.range 𝔟[n, L])).isingEnergy 0 (fun _ ↦ β) x =
      (∑ t : Fin (n + 1), ∑ j, β * (x (t, j) : ℝ) * (x (t, finRotate L j) : ℝ)) +
        ∑ t : Fin n, ∑ j, β * (x (t.castSucc, j) : ℝ) * (x (t.succ, j) : ℝ) := by
  have hrot (j : Fin L) : finRotate L j ≠ j ∧ finRotate L (finRotate L j) ≠ j := by
    obtain ⟨k, rfl⟩ : ∃ k, L = k + 1 := ⟨L - 1, by omega⟩
    constructor <;> intro h <;> have := congrArg Fin.val h <;>
      simp only [finRotate_apply, Fin.val_add_one, Fin.ext_iff, Fin.val_last] at this <;>
      split_ifs at this <;> omega
  have hinj : Function.Injective 𝔟[n, L] := by
    rintro (⟨t, j⟩ | ⟨t, j⟩) (⟨t', j'⟩ | ⟨t', j'⟩) h <;>
      simp only [Sum.elim_inl, Sum.elim_inr, Sym2.eq_iff, Prod.mk.injEq] at h
    · rcases h with ⟨⟨rfl, rfl⟩, -⟩ | ⟨⟨rfl, rfl⟩, -, h⟩
      · rfl
      · exact absurd h (hrot j').2
    · exfalso
      rcases h with ⟨⟨h₁, -⟩, h₂, -⟩ | ⟨⟨h₁, -⟩, h₂, -⟩ <;>
        (have h₃ := congrArg Fin.val h₁; have h₄ := congrArg Fin.val h₂) <;>
        simp only [Fin.val_castSucc, Fin.val_succ] at h₃ h₄ <;> omega
    · exfalso
      rcases h with ⟨⟨h₁, -⟩, h₂, -⟩ | ⟨⟨h₁, -⟩, h₂, -⟩ <;>
        (have h₃ := congrArg Fin.val h₁; have h₄ := congrArg Fin.val h₂) <;>
        simp only [Fin.val_castSucc, Fin.val_succ] at h₃ h₄ <;> omega
    · rcases h with ⟨⟨h₁, rfl⟩, -⟩ | ⟨⟨h₁, -⟩, h₂, -⟩
      · rw [Fin.castSucc_injective _ h₁]
      · have h₃ := congrArg Fin.val h₁
        have h₄ := congrArg Fin.val h₂
        simp only [Fin.val_castSucc, Fin.val_succ] at h₃ h₄
        omega
  have hloop (i) : ¬(𝔟[n, L] i).IsDiag := by
    rcases i with ⟨t, j⟩ | ⟨t, j⟩
    · simpa [Prod.ext_iff] using (hrot j).1.symm
    · simpa [Prod.ext_iff] using (Fin.castSucc_lt_succ (i := t)).ne
  classical
  have hE : (fromEdgeSet (Set.range 𝔟[n, L])).edgeFinset = univ.image 𝔟[n, L] := by
    ext e
    simp only [mem_edgeFinset, edgeSet_fromEdgeSet, Set.mem_sdiff, Set.mem_range, mem_image,
      mem_univ, true_and, and_iff_left_iff_imp]
    rintro ⟨i, rfl⟩
    exact hloop i
  rw [isingEnergy_apply, hE, sum_image hinj.injOn, Fintype.sum_sum_type]
  simp only [Fintype.sum_prod_type, Pi.zero_apply, zero_mul, sum_const_zero, zero_add,
    Sum.elim_inl, Sum.elim_inr, Sym2.map_mk, Sym2.mul_mk, mul_assoc]

/-- The position of a site of the cylinder in the plane, with the site `(t₀, j₀)` at the origin. -/
private def cylinderSite (n L t₀ j₀ : ℕ) : Fin (n + 1) × Fin L ↪ Site 2 where
  toFun p := ![(p.2 : ℤ) - j₀, (p.1 : ℤ) - t₀]
  inj' p q h := by
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h0 h1
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))

private lemma cylinderSite_apply (n L t₀ j₀ : ℕ) (p : Fin (n + 1) × Fin L) :
    cylinderSite n L t₀ j₀ p = ![(p.2 : ℤ) - j₀, (p.1 : ℤ) - t₀] := rfl

/-- Away from the ends and from the seam, adjacency in the cylinder is adjacency in the plane. -/
private lemma adj_cylinder_iff_adj_lattice {n L : ℕ} (t₀ j₀ : ℕ) (v : Fin (n + 1) × Fin L)
    (ht : 1 ≤ (v.1 : ℕ)) (ht' : (v.1 : ℕ) + 1 ≤ n) (hj : 1 ≤ (v.2 : ℕ))
    (hj' : (v.2 : ℕ) + 2 ≤ L) (w : Fin (n + 1) × Fin L) :
    (fromEdgeSet (Set.range 𝔟[n, L])).Adj v w ↔
      (latticeGraph 2).Adj (cylinderSite n L t₀ j₀ v) (cylinderSite n L t₀ j₀ w) := by
  have hrot (j : Fin L) : ((finRotate L j : Fin L) : ℕ) =
      if (j : ℕ) + 1 = L then 0 else (j : ℕ) + 1 := by
    obtain ⟨k, rfl⟩ : ∃ k, L = k + 1 := ⟨L - 1, by omega⟩
    rw [finRotate_apply, Fin.val_add_one]
    simp only [Fin.ext_iff, Fin.val_last, Nat.add_right_cancel_iff]
  have hrhs : (latticeGraph 2).Adj (cylinderSite n L t₀ j₀ v) (cylinderSite n L t₀ j₀ w) ↔
      |((v.2 : ℕ) : ℤ) - (w.2 : ℕ)| + |((v.1 : ℕ) : ℤ) - (w.1 : ℕ)| = 1 := by
    rw [latticeGraph_adj, Fin.sum_univ_two]
    simp only [cylinderSite_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, sub_sub_sub_cancel_right]
  rw [hrhs, fromEdgeSet_adj]
  constructor
  · rintro ⟨⟨(⟨t, j⟩ | ⟨t, j⟩), h⟩, -⟩ <;>
      simp only [Sum.elim_inl, Sum.elim_inr, Sym2.eq_iff] at h <;>
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp only [hrot, Fin.val_castSucc, Fin.val_succ] at ht ht' hj hj' ⊢ <;>
      (try split_ifs at hj hj' ⊢) <;> push_cast <;> simp
    all_goals omega
  · intro h
    have hne : v ≠ w := by
      rintro rfl
      simp at h
    refine ⟨?_, hne⟩
    have hcases : ((v.1 : ℕ) = w.1 ∧ ((w.2 : ℕ) = v.2 + 1 ∨ (v.2 : ℕ) = w.2 + 1)) ∨
        ((v.2 : ℕ) = w.2 ∧ ((w.1 : ℕ) = v.1 + 1 ∨ (v.1 : ℕ) = w.1 + 1)) := by
      rcases abs_cases (((v.2 : ℕ) : ℤ) - (w.2 : ℕ)) with h₁ | h₁ <;>
        rcases abs_cases (((v.1 : ℕ) : ℤ) - (w.1 : ℕ)) with h₂ | h₂ <;> omega
    rcases hcases with ⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩
    · refine ⟨.inl v, congrArg (fun q ↦ s(v, q)) (Prod.ext (Fin.ext h1) (Fin.ext ?_))⟩
      change (finRotate L v.2 : ℕ) = w.2
      rw [hrot, ite_eq_right (by omega), h2]
    · refine ⟨.inl w, Sym2.eq_swap.trans (congrArg (fun q ↦ s(q, w))
        (Prod.ext (Fin.ext h1.symm) (Fin.ext ?_)))⟩
      change (finRotate L w.2 : ℕ) = v.2
      rw [hrot, ite_eq_right (by have := w.2.isLt; omega), h2]
    · have hv : (v.1 : ℕ) < n := by omega
      refine ⟨.inr (⟨v.1, hv⟩, v.2), congrArg (fun q ↦ s(v, q))
        (Prod.ext (Fin.ext ?_) (Fin.ext h1))⟩
      simp [h2]
    · have hw : (w.1 : ℕ) < n := by have := v.1.isLt; omega
      refine ⟨.inr (⟨w.1, hw⟩, w.2), Sym2.eq_swap.trans (congrArg₂ (fun q r ↦ s(q, r))
        (Prod.ext (Fin.ext ?_) (Fin.ext h1.symm)) rfl)⟩
      simp [h2]

/-- Away from the ends and from the seam, the neighbors in the cylinder are the neighbors in the
plane. -/
private lemma map_neighborFinset_cylinderSite {n L : ℕ} (t₀ j₀ : ℕ) (v : Fin (n + 1) × Fin L)
    (ht : 1 ≤ (v.1 : ℕ)) (ht' : (v.1 : ℕ) + 1 ≤ n) (hj : 1 ≤ (v.2 : ℕ))
    (hj' : (v.2 : ℕ) + 2 ≤ L) [DecidableRel (fromEdgeSet (Set.range 𝔟[n, L])).Adj] :
    ((fromEdgeSet (Set.range 𝔟[n, L])).neighborFinset v).map (cylinderSite n L t₀ j₀) =
      (latticeGraph 2).neighborFinset (cylinderSite n L t₀ j₀ v) := by
  have hadj := adj_cylinder_iff_adj_lattice t₀ j₀ v ht ht' hj hj'
  ext y
  simp only [Finset.mem_map, mem_neighborFinset, hadj]
  refine ⟨fun ⟨w, hw, hwy⟩ ↦ hwy ▸ hw, fun h ↦ ?_⟩
  obtain ⟨i, hi⟩ := latticeGraph_adj_iff_exists.1 h
  have hsurj : ∀ (a b : ℕ), a < L → b < n + 1 → y = ![(a : ℤ) - j₀, (b : ℤ) - t₀] →
      ∃ w, (latticeGraph 2).Adj (cylinderSite n L t₀ j₀ v) (cylinderSite n L t₀ j₀ w) ∧
        cylinderSite n L t₀ j₀ w = y := fun a b ha hb hy ↦ by
    have hw : cylinderSite n L t₀ j₀ (⟨b, hb⟩, ⟨a, ha⟩) = y := hy.symm
    exact ⟨_, hw.symm ▸ h, hw⟩
  have hv2 := v.2.isLt
  have hv1 := v.1.isLt
  fin_cases i <;> rcases hi with rfl | rfl
  · refine hsurj (v.2 + 1) v.1 (by omega) hv1 ?_
    ext k; fin_cases k <;> simp [cylinderSite_apply]
    ring
  · refine hsurj (v.2 - 1) v.1 (by omega) hv1 ?_
    ext k; fin_cases k <;> simp [cylinderSite_apply, Nat.cast_sub hj]
    ring
  · refine hsurj v.2 (v.1 + 1) hv2 (by omega) ?_
    ext k; fin_cases k <;> simp [cylinderSite_apply]
    ring
  · refine hsurj v.2 (v.1 - 1) hv2 (by omega) ?_
    ext k; fin_cases k <;> simp [cylinderSite_apply, Nat.cast_sub ht]
    ring

/-- **The middle row of a finite cylinder** of `2 M + 1` rows: the correlation of two of its spins
is an average against the square of the `M`-th power of the transfer matrix. -/
private lemma integral_cylinder_eq_sum {L M : ℕ} (hL : 3 ≤ L) (β : ℝ) (j k : Fin L)
    [Fintype (fromEdgeSet (Set.range 𝔟[2 * M, L])).edgeSet] :
    let A : Matrix (Fin L → ℤˣ) (Fin L → ℤˣ) ℝ :=
      .of fun σ τ ↦ √(𝔴[β] σ) * 𝔎[β] σ τ * √(𝔴[β] τ)
    let v := A ^ M *ᵥ fun σ ↦ √(𝔴[β] σ)
    ∫ x, (((x (⟨M, by omega⟩, j) : ℤˣ) : ℤ) : ℝ) * (((x (⟨M, by omega⟩, k) : ℤˣ) : ℤ) : ℝ)
        ∂Measure.count.tilted
          ((fromEdgeSet (Set.range 𝔟[2 * M, L])).isingEnergy 0 fun _ ↦ β) =
      (∑ σ, (((σ j : ℤˣ) : ℤ) : ℝ) * (((σ k : ℤˣ) : ℤ) : ℝ) * v σ ^ 2) / ∑ σ, v σ ^ 2 := by
  intro A v
  set E := (fromEdgeSet (Set.range 𝔟[2 * M, L])).isingEnergy 0 fun _ ↦ β with hE
  have hK : (𝔎[β] : Matrix (Fin L → ℤˣ) _ ℝ).IsSymm := by
    refine Matrix.IsSymm.ext fun σ τ ↦ ?_
    simp only [Matrix.of_apply]
    exact congrArg _ (sum_congr rfl fun i _ ↦ by ring)
  have hsum (g : (Fin L → ℤˣ) → ℝ) :
      ∑ x, Real.exp (E x) * g (Function.curry x ⟨M, by omega⟩) =
        ∑ σ, g σ * v σ ^ 2 := by
    set w : (Fin L → ℤˣ) → ℝ := 𝔴[β] with hw
    set K : Matrix (Fin L → ℤˣ) (Fin L → ℤˣ) ℝ := 𝔎[β] with hKdef
    have h := Matrix.sum_prod_mul_apply_eq_sum_pow_mulVec (α := Fin L → ℤˣ) (n := 2 * M) w
      (fun _ ↦ (Real.exp_pos _).le) K hK g ⟨M, by omega⟩
    have hM : 2 * M - M = M := by omega
    simp only [hM] at h
    have hv : ∑ σ, g σ * v σ ^ 2 = ∑ σ, g σ * v σ * v σ :=
      sum_congr rfl fun σ _ ↦ by ring
    rw [hv, ← h, ← (Equiv.curry (Fin (2 * M + 1)) (Fin L) ℤˣ).sum_comp]
    refine sum_congr rfl fun x _ ↦ ?_
    rw [hE, isingEnergy_fromEdgeSet_cylinder hL, Real.exp_add, Real.exp_sum, Real.exp_sum]
    rfl
  have h₁ := hsum fun σ ↦ (((σ j : ℤˣ) : ℤ) : ℝ) * (((σ k : ℤˣ) : ℤ) : ℝ)
  have h₂ := hsum fun _ ↦ 1
  simp only [mul_one, one_mul, Function.curry_apply] at h₁ h₂
  rw [integral_tilted, integral_count, integral_count, ← h₁, ← h₂, sum_div]
  exact sum_congr rfl fun x _ ↦ by rw [smul_eq_mul, div_mul_eq_mul_div]

/-- The sites of the cylinder in the box of radius `r` around `(M, j₀)` look like the box of radius
`r` of the plane. -/
private lemma cylinder_box {M L r j₀ : ℕ} (hM : r + 1 ≤ M) (hj : r + 1 ≤ j₀)
    (hL : j₀ + r + 2 ≤ L)
    [DecidableRel (fromEdgeSet (Set.range 𝔟[2 * M, L])).Adj] :
    let e := cylinderSite (2 * M) L M j₀
    let B := univ.filter fun p ↦ e p ∈ Λ[r]
    B.map e = Λ[r] ∧ ∀ v ∈ B,
      ((fromEdgeSet (Set.range 𝔟[2 * M, L])).neighborFinset v).map e =
        (latticeGraph 2).neighborFinset (e v) := by
  intro e B
  have hmem (p) : p ∈ B ↔ (-(r : ℤ) ≤ (p.2 : ℤ) - j₀ ∧ (p.2 : ℤ) - j₀ ≤ r) ∧
      (-(r : ℤ) ≤ (p.1 : ℤ) - M ∧ (p.1 : ℤ) - M ≤ r) := by
    simp only [B, e, mem_filter, mem_univ, true_and, Fintype.mem_piFinset, Finset.mem_Icc,
      Fin.forall_fin_two, cylinderSite_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
  constructor
  · refine Finset.Subset.antisymm (fun y hy ↦ ?_) fun y hy ↦ ?_
    · obtain ⟨p, hp, rfl⟩ := Finset.mem_map.1 hy
      exact (mem_filter.1 hp).2
    · have hy' := Fintype.mem_piFinset.1 hy
      have h0 := Finset.mem_Icc.1 (hy' 0)
      have h1 := Finset.mem_Icc.1 (hy' 1)
      have ha : (y 0 + j₀).toNat < L := by omega
      have hb : (y 1 + M).toNat < 2 * M + 1 := by omega
      have he : e (⟨_, hb⟩, ⟨_, ha⟩) = y := by
        ext i
        fin_cases i <;> simp [e, cylinderSite_apply] <;> omega
      exact Finset.mem_map.2 ⟨_, mem_filter.2 ⟨mem_univ _, he.symm ▸ hy⟩, he⟩
  · intro v hv
    have h := (hmem v).1 hv
    exact map_neighborFinset_cylinderSite M j₀ v (by omega) (by omega) (by omega) (by omega)

/-- **The row correlations of a finite cylinder are at most the square of the plus magnetization of
a box.** -/
private lemma integral_cylinder_le {β : ℝ} (hβ : 0 ≤ β) {M L r N : ℕ} (hM : r + 1 ≤ M)
    (hN : 2 * r + 2 ≤ N) (hL : N + 2 * r + 3 ≤ L)
    [Fintype (fromEdgeSet (Set.range 𝔟[2 * M, L])).edgeSet] :
    ∫ x, (((x (⟨M, by omega⟩, ⟨r + 1, by omega⟩) : ℤˣ) : ℤ) : ℝ) *
          (((x (⟨M, by omega⟩, ⟨r + 1 + N, by omega⟩) : ℤˣ) : ℤ) : ℝ)
        ∂Measure.count.tilted
          ((fromEdgeSet (Set.range 𝔟[2 * M, L])).isingEnergy 0 fun _ ↦ β) ≤
      (∫ σ, spin σ 0 ∂(isingPotential 2 β 0).gibbsDistribution Λ[r] ⊥) ^ 2 := by
  classical
  obtain ⟨hA, hNA⟩ := cylinder_box (L := L) (j₀ := r + 1) hM le_rfl (by omega)
  obtain ⟨hB, hNB⟩ := cylinder_box (L := L) (j₀ := r + 1 + N) hM (by omega) (by omega)
  set eA := cylinderSite (2 * M) L M (r + 1) with heA
  set eB := cylinderSite (2 * M) L M (r + 1 + N) with heB
  set A := univ.filter fun p ↦ eA p ∈ Λ[r] with hAdef
  set B := univ.filter fun p ↦ eB p ∈ Λ[r] with hBdef
  have hcol {j₀ : ℕ} {p : Fin (2 * M + 1) × Fin L} (hp : cylinderSite (2 * M) L M j₀ p ∈ Λ[r]) :
      -(r : ℤ) ≤ (p.2 : ℤ) - j₀ ∧ (p.2 : ℤ) - j₀ ≤ r := by
    simpa [cylinderSite_apply] using Fintype.mem_piFinset.1 hp 0
  have hsep : ∀ v ∈ A, ∀ w ∈ B, (v.2 : ℕ) + 2 ≤ (w.2 : ℕ) := fun v hv w hw ↦ by
    have h₁ := hcol (mem_filter.1 hv).2
    have h₂ := hcol (mem_filter.1 hw).2
    omega
  have hdisj : Disjoint A B :=
    Finset.disjoint_left.2 fun v hv hv' ↦ by have := hsep v hv v hv'; omega
  have hadj : ∀ v ∈ A, ∀ w ∈ B, ¬(fromEdgeSet (Set.range 𝔟[2 * M, L])).Adj v w := fun v hv w hw
    h ↦ by
    have hmem : eA w ∈ (latticeGraph 2).neighborFinset (eA v) := by
      rw [← hNA v hv]
      exact Finset.mem_map_of_mem eA (by simpa using h)
    rw [mem_neighborFinset, latticeGraph_adj, Fin.sum_univ_two] at hmem
    have h₂ := hsep v hv w hw
    simp only [heA, cylinderSite_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one] at hmem
    rcases abs_cases ((((v.2 : ℕ) : ℤ) - (r + 1 : ℕ)) - (((w.2 : ℕ) : ℤ) - (r + 1 : ℕ))) with
      h₃ | h₃ <;>
      rcases abs_cases ((((v.1 : ℕ) : ℤ) - M) - (((w.1 : ℕ) : ℤ) - M)) with h₄ | h₄ <;> omega
  have h0 {j₀ : ℕ} (hj : j₀ < L) :
      cylinderSite (2 * M) L M j₀ (⟨M, by omega⟩, ⟨j₀, hj⟩) = 0 := by
    ext i
    fin_cases i <;> simp [cylinderSite_apply]
  have hz : (0 : Site 2) ∈ Λ[r] :=
    Fintype.mem_piFinset.2 fun _ ↦ Finset.mem_Icc.2 (by simp)
  have h := (fromEdgeSet (Set.range 𝔟[2 * M, L])).integral_spin_mul_spin_le_mul_plus_box hβ
    hdisj hadj eA eB hNA hNB
    (a := (⟨M, by omega⟩, ⟨r + 1, by omega⟩))
    (b := (⟨M, by omega⟩, ⟨r + 1 + N, by omega⟩))
    (mem_filter.2 ⟨mem_univ _, (h0 _).symm ▸ hz⟩) (mem_filter.2 ⟨mem_univ _, (h0 _).symm ▸ hz⟩)
  rw [hA, hB, heA, heB, h0, h0, ← sq] at h
  convert h

end Ising

namespace TauCeti

open Ising SimpleGraph

/-- The plus magnetizations of the boxes around the origin tend to that of the plus state. -/
private lemma tendsto_integral_spin_box {d : ℕ} {β h : ℝ} {μ : Measure (IsingConfig d)}
    (hμ : IsPlusState d β h μ) :
    Tendsto (fun r : ℕ ↦ ∫ σ, spin σ 0 ∂(isingPotential d β h).gibbsDistribution
        (Fintype.piFinset fun _ ↦ Finset.Icc (-(r : ℤ)) (r : ℤ)) ⊥) atTop
      (𝓝 (∫ ω, spin ω.val 0 ∂μ)) := by
  refine hμ.tendsto_integral_spin (tendsto_atTop_finset_of_monotone (fun r s h ↦ ?_)
    fun x ↦ ⟨∑ i, (x i).natAbs, Fintype.mem_piFinset.2 fun i ↦ ?_⟩) 0
  · exact Fintype.piFinset_subset _ _ fun _ ↦ Finset.Icc_subset_Icc (by omega) (by omega)
  · have := single_le_sum (fun j _ ↦ Nat.zero_le (x j).natAbs) (mem_univ i)
    exact Finset.mem_Icc.2 (by omega)

/-- Above the critical inverse temperature `sinh 2β > 1`. -/
private lemma one_lt_sinh_two_mul {β : ℝ} (hβ : Real.log (1 + √2) / 2 < β) :
    1 < Real.sinh (2 * β) := by
  have h : Real.sinh (Real.log (1 + √2)) = 1 := by
    have := Real.sinh_arsinh 1
    rwa [Real.arsinh, one_pow, one_add_one_eq_two] at this
  rw [← h]
  exact Real.sinh_lt_sinh.2 (by linarith)

/-- **Yang's value bounds the spontaneous magnetization from below.** For the Ising model on `ℤ²`
without field, above the critical inverse temperature `log (1 + √2) / 2`, the plus state has
`(1 - sinh⁻⁴ 2β) ^ (1 / 4) ≤ ⟨σ₀⟩²`. -/
theorem rpow_le_sq_integral_spin_isPlusState {β : ℝ} (hβ : Real.log (1 + √2) / 2 < β)
    {μ : Measure (IsingConfig 2)} (hμ : IsPlusState 2 β 0 μ) :
    (1 - (Real.sinh (2 * β) ^ 4)⁻¹) ^ (1 / 4 : ℝ) ≤ (∫ ω, spin ω.val 0 ∂μ) ^ 2 := by
  have hβ0 : 0 < β := by
    refine lt_trans (div_pos (Real.log_pos ?_) two_pos) hβ
    linarith [Real.sqrt_pos.2 (two_pos (α := ℝ))]
  have hs := one_lt_sinh_two_mul hβ
  have hyang := tendsto_det_mcCoyWu_symbol hβ0 hβ0 (one_lt_mul_of_lt_of_le hs hs.le)
  rw [show (Real.sinh (2 * β) * Real.sinh (2 * β)) ^ 2 = Real.sinh (2 * β) ^ 4 by ring] at hyang
  obtain ⟨u, hu, hA, hlim⟩ := tendsto_row_correlation hβ0 hβ0
  refine ge_of_tendsto ((tendsto_integral_spin_box hμ).pow 2) (.of_forall fun r ↦ le_of_tendsto
    hyang ?_)
  filter_upwards [eventually_ge_atTop (2 * r + 2)] with N hN
  set i : (q : ℕ) → Fin (N + 1) → Fin (q + 1 + (q + 1)) := fun q k ↦
    if h : r + 1 + (k : ℕ) < q + 1 + (q + 1) then ⟨_, h⟩ else 0 with hi
  have hival (q : ℕ) (hq : N + 2 * r + 3 ≤ q) (k : Fin (N + 1)) :
      (i q k : ℕ) = r + 1 + k := by
    simp only [hi]
    rw [dite_eq_left (by omega)]
  have hcons : ∀ᶠ q in atTop, ∀ k : Fin N, i q k.castSucc ⋖ i q k.succ := by
    filter_upwards [eventually_ge_atTop (N + 2 * r + 3)] with q hq k
    rw [Fin.covBy_iff, Nat.covBy_iff_add_one_eq, hival q hq, hival q hq, Fin.val_castSucc,
      Fin.val_succ, add_assoc]
  refine le_of_tendsto (hlim N i hcons) ?_
  filter_upwards [eventually_ge_atTop (N + 2 * r + 3)] with q hq
  have h0 : i q 0 = ⟨r + 1, by omega⟩ := Fin.ext (by simp [hival q hq])
  have hN' : i q (Fin.last N) = ⟨r + 1 + N, by omega⟩ := Fin.ext (by simp [hival q hq])
  rw [h0, hN']
  obtain ⟨ρ, hρ⟩ := hA q
  classical
  have hw (σ : Fin (q + 1 + (q + 1)) → ℤˣ) : 0 < √(𝔴[β] σ) :=
    Real.sqrt_pos.2 (Real.exp_pos _)
  have hpos (σ τ : Fin (q + 1 + (q + 1)) → ℤˣ) :
      0 < (Matrix.of fun σ τ : Fin (q + 1 + (q + 1)) → ℤˣ ↦
        √(𝔴[β] σ) * 𝔎[β] σ τ * √(𝔴[β] τ)) σ τ :=
    mul_pos (mul_pos (hw σ) (Real.exp_pos _)) (hw τ)
  have hsymm : (Matrix.of fun σ τ : Fin (q + 1 + (q + 1)) → ℤˣ ↦
      √(𝔴[β] σ) * 𝔎[β] σ τ * √(𝔴[β] τ))ᵀ =
      .of fun σ τ ↦ √(𝔴[β] σ) * 𝔎[β] σ τ * √(𝔴[β] τ) := by
    ext σ τ
    simp only [Matrix.transpose_apply, Matrix.of_apply]
    rw [show (∑ i, β * (((τ i : ℤˣ) : ℤ) : ℝ) * (((σ i : ℤˣ) : ℤ) : ℝ)) =
      ∑ i, β * (((σ i : ℤˣ) : ℤ) : ℝ) * (((τ i : ℤˣ) : ℤ) : ℝ) from
      sum_congr rfl fun i _ ↦ by ring]
    ring
  refine le_of_tendsto (Matrix.tendsto_sum_mul_sq_pow_mulVec_div hpos hsymm (hu q) hρ hw
    fun σ ↦ (((σ ⟨r + 1, by omega⟩ : ℤˣ) : ℤ) : ℝ) *
      (((σ ⟨r + 1 + N, by omega⟩ : ℤˣ) : ℤ) : ℝ)) ?_
  filter_upwards [eventually_ge_atTop (r + 1)] with M hM
  refine le_trans (le_of_eq ?_)
    (integral_cylinder_le (L := q + 1 + (q + 1)) hβ0.le hM hN (by omega))
  exact (integral_cylinder_eq_sum (L := q + 1 + (q + 1)) (M := M) (by omega) β
    ⟨r + 1, by omega⟩ ⟨r + 1 + N, by omega⟩).symm

end TauCeti
