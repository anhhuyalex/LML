/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.LatticeFieldTheory.IsingWidthLimit
public import LeanMachineLearning.ForMathlib.Probability.LatticeFieldTheory.IsingCriticalBeta
public import LeanMachineLearning.ForMathlib.Probability.LatticeFieldTheory.IsingDualBox
public import LeanMachineLearning.ForMathlib.Probability.LatticeFieldTheory.IsingSquareFreePlus
import LeanMachineLearning.ForMathlib.Probability.LatticeFieldTheory.IsingPressureDerivative
import LeanMachineLearning.ForMathlib.Probability.LatticeFieldTheory.IsingUniqueness
import Mathlib.Analysis.SpecialFunctions.Arsinh
import TauCeti.Data.Pi.Interval
import LeanMachineLearning.ForMathlib.LinearAlgebra.Matrix.PerronGrowth
import LeanMachineLearning.ForMathlib.LinearAlgebra.Matrix.TransferMatrix
public import LeanMachineLearning.ForMathlib.Probability.Gibbs.IsingEnergy
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Units

/-!
# Yang's spontaneous magnetization of the square lattice

Below the critical temperature the square of the plus magnetization is
`(1 - (sinh 2K₀ sinh 2K₁)⁻²) ^ (1 / 4)`, for the couplings `K₀` and `K₁` of the two directions.

The row correlations of the cylinders of the transfer matrix tend to Toeplitz determinants, and
these tend to Yang's value by the strong Szegő theorem. Griffiths' inequalities place the cylinder
correlations between two quantities: the free correlations of a box inside the cylinder, and, for
two separated boxes, the product of their plus magnetizations. The second gives the lower bound.
For the upper bound, Onsager's formula and Lebowitz's theorem show that free and plus correlations
agree, and the plus correlation of two spins is at least the square of the magnetization.

## Main results

* `TauCeti.tendsto_sq_squareBoxMagnetization`: for couplings `K₀, K₁ > 0` with
  `sinh 2K₀ sinh 2K₁ > 1`, the squared plus magnetization of large boxes tends to
  `(1 - (sinh 2K₀ sinh 2K₁)⁻²) ^ (1 / 4)`.
* `TauCeti.sq_integral_spin_isPlusState_eq`: `⟨σ₀⟩₊² = (1 - sinh⁻⁴ 2β) ^ (1 / 4)`.
* `TauCeti.rpow_le_sq_integral_spin_isPlusState`: the lower bound alone.
* `SimpleGraph.integral_spin_mul_spin_le_mul_plus_box`: the finite-volume bound for two separated
  boxes.

## References

* R. B. Griffiths, *Correlations in Ising ferromagnets. I, II*, J. Math. Phys. 8 (1967), 478–489.
* J. L. Lebowitz, *Coexistence of phases in Ising ferromagnets*, J. Stat. Phys. 16 (1977),
  463-476.
* C. N. Yang, *The spontaneous magnetization of a two-dimensional Ising model*, Phys. Rev. 85
  (1952), 808–816.
-/

public section

open Finset Matrix Filter MeasureTheory SimpleGraph
open scoped Topology

namespace SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ}

/- The spin at `v`. -/
local notation "s[" x ", " v "]" => (((x v : ℤˣ) : ℤ) : ℝ)

/- The couplings `J` inside `S` and the fields for the neighbors outside `S`: the model on `S`
with plus boundary condition. -/
local notation "J[" S ", " J "]" => (Set.indicator (SetLike.coe (Finset.sym2 S)) J)
local notation "h[" S ", " J "]" =>
  (Set.indicator (SetLike.coe S) fun i ↦ ∑ k ∈ neighborFinset G i with k ∉ S, J s(i, k))

/- The plus magnetization at `x` of the volume `Δ` of the lattice with couplings `J'`. -/
local notation "m⁺[" Δ ", " J' ", " x "]" =>
  (∫ σ, (((σ x : ℤˣ) : ℤ) : ℝ) ∂Measure.count.tilted
    (SimpleGraph.isingEnergy (SimpleGraph.comap (Subtype.val : Δ → TauCeti.Site d)
        (TauCeti.latticeGraph d))
      (fun v ↦ ∑ w ∈ SimpleGraph.neighborFinset (TauCeti.latticeGraph d) v.val \ Δ,
        J' s(v.val, w)) fun f ↦ J' (f.map Subtype.val)))

/-- **A part of a graph that looks like a box of the lattice** carries the plus state of that box:
the plus model on `S` has the magnetizations of the lattice volume `e(S)` with plus boundary
condition, for couplings that correspond under `e`. -/
private lemma integral_spin_plus_eq_lattice_box (S : Finset V) {J : Sym2 V → ℝ}
    {J' : Sym2 (TauCeti.Site d) → ℝ} (e : V ↪ TauCeti.Site d)
    (he : ∀ v ∈ S, (G.neighborFinset v).map e =
      (TauCeti.latticeGraph d).neighborFinset (e v))
    (hJ : ∀ v ∈ S, ∀ w, G.Adj v w → J' s(e v, e w) = J s(v, w))
    {a : V} (ha : a ∈ S) :
    ∫ x, s[x, a] ∂Measure.count.tilted (G.isingEnergy h[S, J] J[S, J]) =
      m⁺[S.map e, J', ⟨e a, mem_map_of_mem e ha⟩] := by
  have hbdry (v : V) (hv : v ∈ S) :
      (TauCeti.latticeGraph d).neighborFinset (e v) \ S.map e =
        ((G.neighborFinset v).filter (· ∉ S)).map e := by
    rw [← he v hv, sdiff_eq_filter, filter_map]
    simp only [Function.comp_def, mem_map' e]
  have hadj : ∀ v ∈ S, ∀ w ∈ S,
      ((TauCeti.latticeGraph d).Adj (e v) (e w) ↔ G.Adj v w) := fun v hv w _ ↦ by
    rw [← mem_neighborFinset, ← he v hv, mem_map' e, mem_neighborFinset]
  -- The couplings of `G` away from its edges do not enter; take them from the lattice.
  have hE : G.isingEnergy h[S, J] J[S, J] =
      G.isingEnergy h[S, J] J[S, fun f ↦ J' (f.map e)] := by
    funext x
    simp only [isingEnergy_apply]
    refine congrArg _ (sum_congr rfl fun f hf ↦ congrArg (· * _) ?_)
    induction f using Sym2.ind with
    | _ v w =>
      simp only [Set.indicator_apply]
      refine ite_congr rfl (fun h ↦ ?_) fun _ ↦ rfl
      have hv : v ∈ S := (Finset.mk_mem_sym2_iff.1 h).1
      exact (hJ v hv w (mem_edgeFinset.1 hf)).symm
  rw [hE]
  refine G.integral_tilted_isingEnergy_indicator_eq_comap S (TauCeti.latticeGraph d) e hadj
    (T := S.map e) rfl (J := fun f ↦ J' (f.map e))
    (h' := fun w ↦ ∑ z ∈ (TauCeti.latticeGraph d).neighborFinset w \ S.map e, J' s(w, z))
    (J' := J') (fun v hv ↦ ?_) (fun _ _ ↦ rfl) _ _ fun x y hxy ↦ ?_
  · rw [hbdry v hv, sum_map]
    exact sum_congr rfl fun w hw ↦
      hJ v hv w ((mem_neighborFinset _ _ _).1 (mem_filter.1 hw).1)
  · rw [hxy a ha (mem_map_of_mem e ha)]

omit [DecidableEq V] in
/-- **The correlation of two separated boxes.** In a ferromagnetic Ising model without field, let
`A` and `B` be disjoint sets of sites without edges between them, each of which looks like a volume
of the lattice `ℤ^d`, with corresponding couplings. Then the correlation of `a ∈ A` and `b ∈ B` is
at most the product of the magnetizations of these volumes with plus boundary condition. -/
theorem integral_spin_mul_spin_le_mul_plus_box {J : Sym2 V → ℝ} {J' : Sym2 (TauCeti.Site d) → ℝ}
    (hJ : ∀ f, 0 ≤ J f) {A B : Finset V}
    (hAB : Disjoint A B) (hadj : ∀ v ∈ A, ∀ w ∈ B, ¬G.Adj v w)
    (eA eB : V ↪ TauCeti.Site d)
    (heA : ∀ v ∈ A, (G.neighborFinset v).map eA =
      (TauCeti.latticeGraph d).neighborFinset (eA v))
    (heB : ∀ v ∈ B, (G.neighborFinset v).map eB =
      (TauCeti.latticeGraph d).neighborFinset (eB v))
    (hJA : ∀ v ∈ A, ∀ w, G.Adj v w → J' s(eA v, eA w) = J s(v, w))
    (hJB : ∀ v ∈ B, ∀ w, G.Adj v w → J' s(eB v, eB w) = J s(v, w))
    {a b : V} (ha : a ∈ A) (hb : b ∈ B) :
    ∫ x, s[x, a] * s[x, b] ∂Measure.count.tilted (G.isingEnergy 0 J) ≤
      m⁺[A.map eA, J', ⟨eA a, mem_map_of_mem eA ha⟩] *
        m⁺[B.map eB, J', ⟨eB b, mem_map_of_mem eB hb⟩] := by
  classical
  rw [← G.integral_spin_plus_eq_lattice_box A eA heA hJA ha,
    ← G.integral_spin_plus_eq_lattice_box B eB heB hJB hb]
  simpa only [Pi.zero_apply, zero_add] using
    G.integral_spin_mul_spin_le_mul_plus (h := 0) (J := J) (fun _ ↦ le_rfl)
      (fun f _ ↦ hJ f) hAB hadj ha hb

end SimpleGraph

/- The weight of a row, and the symmetric transfer matrix between rows. -/
local notation "𝔴[" β "]" =>
  (fun σ ↦ Real.exp (∑ j, β * (((σ j : ℤˣ) : ℤ) : ℝ) * (((σ (finRotate _ j) : ℤˣ) : ℤ) : ℝ)))
local notation "𝔎[" β "]" =>
  (_root_.Matrix.of fun σ τ ↦
    Real.exp (∑ i, β * (((σ i : ℤˣ) : ℤ) : ℝ) * (((τ i : ℤˣ) : ℤ) : ℝ)))

/- The coupling of the cylinder: `K 0` along a row and `K 1` between rows. -/
set_option quotPrecheck false in
local notation "ℭ[" K "]" =>
  (Sym2.lift ⟨fun p q ↦ if Prod.fst p = Prod.fst q then K 0 else K 1,
    fun _ _ ↦ ite_congr (propext eq_comm) (fun _ ↦ rfl) fun _ ↦ rfl⟩)

/- The box of radius `r` around the origin of the plane. -/
local notation "Λ[" r "]" =>
  (Fintype.piFinset fun _ : Fin 2 ↦ Finset.Icc (-(r : ℤ)) (r : ℤ))

/- Yang's value. -/
local notation "yang[" K "]" =>
  ((1 - ((Real.sinh (2 * K 0) * Real.sinh (2 * K 1)) ^ 2)⁻¹) ^ (1 / 4 : ℝ))

namespace TauCeti

/-- The magnetization at the origin of the box of radius `r` of the square lattice with plus
boundary condition, for the couplings `K 0` and `K 1`. -/
noncomputable def squareBoxMagnetization (K : Fin 2 → ℝ) (r : ℕ) : ℝ :=
  ∫ σ, (((σ ⟨0, Fintype.mem_piFinset.2 fun _ ↦ Finset.mem_Icc.2 (by simp)⟩ : ℤˣ) : ℤ) : ℝ)
    ∂Measure.count.tilted (((latticeGraph 2).comap (Subtype.val : Λ[r] → Site 2)).isingEnergy
      (fun v ↦ ∑ w ∈ (latticeGraph 2).neighborFinset v.val \ Λ[r],
        LatticeFieldTheory.nearestNeighbourCoupling K s(v.val, w))
      fun f ↦ LatticeFieldTheory.nearestNeighbourCoupling K (f.map Subtype.val))

theorem squareBoxMagnetization_def (K : Fin 2 → ℝ) (r : ℕ) :
    squareBoxMagnetization K r =
      ∫ σ, (((σ ⟨0, Fintype.mem_piFinset.2 fun _ ↦ Finset.mem_Icc.2 (by simp)⟩ : ℤˣ) : ℤ) : ℝ)
        ∂Measure.count.tilted (((latticeGraph 2).comap (Subtype.val : Λ[r] → Site 2)).isingEnergy
          (fun v ↦ ∑ w ∈ (latticeGraph 2).neighborFinset v.val \ Λ[r],
            LatticeFieldTheory.nearestNeighbourCoupling K s(v.val, w))
          fun f ↦ LatticeFieldTheory.nearestNeighbourCoupling K (f.map Subtype.val)) := (rfl)

end TauCeti

local notation "m[" K ", " r "]" => TauCeti.squareBoxMagnetization K r

namespace Ising

open SimpleGraph TauCeti TauCeti.LatticeFieldTheory

/- The bonds of the cylinder of `n + 1` rows of `L` periodic sites: along a row, and between
consecutive rows. -/
local notation "𝔟[" n ", " L "]" =>
  (Sum.elim (fun p : Fin (n + 1) × Fin L ↦ s(p, (Prod.fst p, finRotate L (Prod.snd p))))
    (fun p : Fin n × Fin L ↦
      s((Fin.castSucc (Prod.fst p), Prod.snd p), (Fin.succ (Prod.fst p), Prod.snd p))))

/-- The energy of a sum over the bonds of a cylinder of width at least three. -/
private lemma isingEnergy_fromEdgeSet_cylinder {n L : ℕ} (hL : 3 ≤ L) (K : Fin 2 → ℝ)
    (x : Fin (n + 1) × Fin L → ℤˣ) [Fintype (fromEdgeSet (Set.range 𝔟[n, L])).edgeSet] :
    (fromEdgeSet (Set.range 𝔟[n, L])).isingEnergy 0 ℭ[K] x =
      (∑ t : Fin (n + 1), ∑ j, K 0 * (x (t, j) : ℝ) * (x (t, finRotate L j) : ℝ)) +
        ∑ t : Fin n, ∑ j, K 1 * (x (t.castSucc, j) : ℝ) * (x (t.succ, j) : ℝ) := by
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
    Sum.elim_inl, Sum.elim_inr, Sym2.map_mk, Sym2.mul_mk, Sym2.lift_mk, ite_true,
    (Fin.castSucc_lt_succ).ne, ite_false, mul_assoc]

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

/-- On the bonds of the cylinder that are bonds of the plane, the coupling of the plane is that of
the cylinder. -/
private lemma nearestNeighbourCoupling_cylinderSite (K : Fin 2 → ℝ) {n L : ℕ} (t₀ j₀ : ℕ)
    {v w : Fin (n + 1) × Fin L} (h : (latticeGraph 2).Adj (cylinderSite n L t₀ j₀ v)
      (cylinderSite n L t₀ j₀ w)) :
    nearestNeighbourCoupling K s(cylinderSite n L t₀ j₀ v, cylinderSite n L t₀ j₀ w) =
      ℭ[K] s(v, w) := by
  have hstep (x : Site 2) (i : Fin 2) :
      nearestNeighbourCoupling K s(x, x - Pi.single i 1) = K i := by
    rw [Sym2.eq_swap]
    have h := nearestNeighbourCoupling_add_single K (x - Pi.single i 1) i
    rwa [sub_add_cancel] at h
  rw [Sym2.lift_mk]
  change _ = ite (v.1 = w.1) (K 0) (K 1)
  obtain ⟨i, hi⟩ := latticeGraph_adj_iff_exists.1 h
  have hrow : v.1 = w.1 ↔ i = 0 := by
    have h1 : ((w.1 : ℕ) : ℤ) - t₀ = ((v.1 : ℕ) : ℤ) - t₀ ↔ i = 0 := by
      rcases hi with hi | hi <;> have := congrFun hi 1 <;>
        simp only [cylinderSite_apply, Matrix.cons_val_one, Matrix.cons_val_fin_one,
          Pi.add_apply, Pi.sub_apply, Pi.single_apply] at this <;>
        fin_cases i <;> simp_all
    rw [← h1, Fin.ext_iff]
    omega
  have hK : ite (v.1 = w.1) (K 0) (K 1) = K i := by
    fin_cases i
    · exact ite_eq_left (hrow.2 rfl)
    · exact ite_eq_right fun h ↦ by simpa using hrow.1 h
  rw [hK]
  rcases hi with hi | hi <;> rw [hi]
  · exact nearestNeighbourCoupling_add_single K _ i
  · exact hstep _ i

/-- A bond from a site of a set that looks like a box is a bond of the plane. -/
private lemma adj_of_mem_box {n L t₀ j₀ : ℕ} {S : Finset (Fin (n + 1) × Fin L)}
    [DecidableRel (fromEdgeSet (Set.range 𝔟[n, L])).Adj]
    (hS : ∀ v ∈ S, ((fromEdgeSet (Set.range 𝔟[n, L])).neighborFinset v).map
      (cylinderSite n L t₀ j₀) = (latticeGraph 2).neighborFinset (cylinderSite n L t₀ j₀ v))
    {v w : Fin (n + 1) × Fin L} (hv : v ∈ S) (hvw : (fromEdgeSet (Set.range 𝔟[n, L])).Adj v w) :
    (latticeGraph 2).Adj (cylinderSite n L t₀ j₀ v) (cylinderSite n L t₀ j₀ w) := by
  rw [← mem_neighborFinset, ← hS v hv]
  exact Finset.mem_map_of_mem _ ((mem_neighborFinset _ _ _).2 hvw)

/-- **The middle row of a finite cylinder** of `2 M + 1` rows: the correlation of two of its spins
is an average against the square of the `M`-th power of the transfer matrix. -/
private lemma integral_cylinder_eq_sum {L M : ℕ} (hL : 3 ≤ L) (K : Fin 2 → ℝ) (j k : Fin L)
    [Fintype (fromEdgeSet (Set.range 𝔟[2 * M, L])).edgeSet] :
    let A : Matrix (Fin L → ℤˣ) (Fin L → ℤˣ) ℝ :=
      .of fun σ τ ↦ √(𝔴[K 0] σ) * 𝔎[K 1] σ τ * √(𝔴[K 0] τ)
    let v := A ^ M *ᵥ fun σ ↦ √(𝔴[K 0] σ)
    ∫ x, (((x (⟨M, by omega⟩, j) : ℤˣ) : ℤ) : ℝ) * (((x (⟨M, by omega⟩, k) : ℤˣ) : ℤ) : ℝ)
        ∂Measure.count.tilted
          ((fromEdgeSet (Set.range 𝔟[2 * M, L])).isingEnergy 0 ℭ[K]) =
      (∑ σ, (((σ j : ℤˣ) : ℤ) : ℝ) * (((σ k : ℤˣ) : ℤ) : ℝ) * v σ ^ 2) / ∑ σ, v σ ^ 2 := by
  intro A v
  set E := (fromEdgeSet (Set.range 𝔟[2 * M, L])).isingEnergy 0 ℭ[K] with hE
  have hK : (𝔎[K 1] : Matrix (Fin L → ℤˣ) _ ℝ).IsSymm := by
    refine Matrix.IsSymm.ext fun σ τ ↦ ?_
    simp only [Matrix.of_apply]
    exact congrArg _ (sum_congr rfl fun i _ ↦ by ring)
  have hsum (g : (Fin L → ℤˣ) → ℝ) :
      ∑ x, Real.exp (E x) * g (Function.curry x ⟨M, by omega⟩) =
        ∑ σ, g σ * v σ ^ 2 := by
    set w : (Fin L → ℤˣ) → ℝ := 𝔴[K 0] with hw
    set T : Matrix (Fin L → ℤˣ) (Fin L → ℤˣ) ℝ := 𝔎[K 1] with hTdef
    have h := Matrix.sum_prod_mul_apply_eq_sum_pow_mulVec (α := Fin L → ℤˣ) (n := 2 * M) w
      (fun _ ↦ (Real.exp_pos _).le) T hK g ⟨M, by omega⟩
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

private lemma boxMagnetization_of_mem (K : Fin 2 → ℝ) (r : ℕ) (h : (0 : Site 2) ∈ Λ[r]) :
    m[K, r] = ∫ σ, (((σ ⟨0, h⟩ : ℤˣ) : ℤ) : ℝ) ∂Measure.count.tilted
      (((latticeGraph 2).comap (Subtype.val : Λ[r] → Site 2)).isingEnergy
        (fun v ↦ ∑ w ∈ (latticeGraph 2).neighborFinset v.val \ Λ[r],
          nearestNeighbourCoupling K s(v.val, w))
        fun f ↦ nearestNeighbourCoupling K (f.map Subtype.val)) := by
  rfl

/-- A part of the cylinder that looks like the box of radius `r` of the plane has the box
magnetization at its centre. -/
private lemma integral_spin_map_eq_squareBoxMagnetization (K : Fin 2 → ℝ) {V : Type*} {r : ℕ}
    (e : V ↪ Site 2) (T : Finset V) (hT : T.map e = Λ[r]) (a : V) (ha : a ∈ T) (hea : e a = 0) :
    ∫ σ, (((σ ⟨e a, mem_map_of_mem e ha⟩ : ℤˣ) : ℤ) : ℝ) ∂Measure.count.tilted
        (((latticeGraph 2).comap (Subtype.val : T.map e → Site 2)).isingEnergy
          (fun v ↦ ∑ w ∈ (latticeGraph 2).neighborFinset v.val \ T.map e,
            nearestNeighbourCoupling K s(v.val, w))
          fun f ↦ nearestNeighbourCoupling K (f.map Subtype.val)) = m[K, r] := by
  have key (U : Finset (Site 2)) (hU : U = Λ[r]) (x : U) (hx : x.val = 0) :
      ∫ σ, (((σ x : ℤˣ) : ℤ) : ℝ) ∂Measure.count.tilted
        (((latticeGraph 2).comap (Subtype.val : U → Site 2)).isingEnergy
          (fun v ↦ ∑ w ∈ (latticeGraph 2).neighborFinset v.val \ U,
            nearestNeighbourCoupling K s(v.val, w))
          fun f ↦ nearestNeighbourCoupling K (f.map Subtype.val)) = m[K, r] := by
    subst hU
    have hz : (0 : Site 2) ∈ Λ[r] :=
      Fintype.mem_piFinset.2 fun _ ↦ Finset.mem_Icc.2 (by simp)
    rw [show x = ⟨0, hz⟩ from Subtype.ext hx, boxMagnetization_of_mem]
  exact key _ hT _ hea

/-- Two boxes of the cylinder whose columns are separated are not adjacent. -/
private lemma not_adj_of_separated_columns {n L : ℕ} (t₀ j₀ : ℕ) {v w : Fin (n + 1) × Fin L}
    (hv : ((fromEdgeSet (Set.range 𝔟[n, L])).Adj v w →
      (latticeGraph 2).Adj (cylinderSite n L t₀ j₀ v) (cylinderSite n L t₀ j₀ w)))
    (hsep : (v.2 : ℕ) + 2 ≤ (w.2 : ℕ)) : ¬(fromEdgeSet (Set.range 𝔟[n, L])).Adj v w := by
  intro h
  have hmem := hv h
  rw [latticeGraph_adj, Fin.sum_univ_two] at hmem
  simp only [cylinderSite_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one] at hmem
  rcases abs_cases ((((v.2 : ℕ) : ℤ) - j₀) - (((w.2 : ℕ) : ℤ) - j₀)) with h₃ | h₃ <;>
    rcases abs_cases ((((v.1 : ℕ) : ℤ) - t₀) - (((w.1 : ℕ) : ℤ) - t₀)) with h₄ | h₄ <;> omega

/-- **The row correlations of a finite cylinder are at most the square of the plus magnetization of
a box.** -/
private lemma integral_cylinder_le {K : Fin 2 → ℝ} (hK : ∀ i, 0 ≤ K i) {M L r N : ℕ}
    (hM : r + 1 ≤ M)
    (hN : 2 * r + 2 ≤ N) (hL : N + 2 * r + 3 ≤ L)
    [Fintype (fromEdgeSet (Set.range 𝔟[2 * M, L])).edgeSet] :
    ∫ x, (((x (⟨M, by omega⟩, ⟨r + 1, by omega⟩) : ℤˣ) : ℤ) : ℝ) *
          (((x (⟨M, by omega⟩, ⟨r + 1 + N, by omega⟩) : ℤˣ) : ℤ) : ℝ)
        ∂Measure.count.tilted
          ((fromEdgeSet (Set.range 𝔟[2 * M, L])).isingEnergy 0 ℭ[K]) ≤
      m[K, r] ^ 2 := by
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
  have hadj : ∀ v ∈ A, ∀ w ∈ B, ¬(fromEdgeSet (Set.range 𝔟[2 * M, L])).Adj v w :=
    fun v hv w hw ↦ not_adj_of_separated_columns M (r + 1) (adj_of_mem_box hNA hv)
      (hsep v hv w hw)
  have h0 {j₀ : ℕ} (hj : j₀ < L) :
      cylinderSite (2 * M) L M j₀ (⟨M, by omega⟩, ⟨j₀, hj⟩) = 0 := by
    ext i
    fin_cases i <;> simp [cylinderSite_apply]
  have hz : (0 : Site 2) ∈ Λ[r] :=
    Fintype.mem_piFinset.2 fun _ ↦ Finset.mem_Icc.2 (by simp)
  have hC (f : Sym2 (Fin (2 * M + 1) × Fin L)) : 0 ≤ ℭ[K] f := by
    induction f using Sym2.ind with
    | _ p q =>
      rw [Sym2.lift_mk]
      dsimp only
      split_ifs
      exacts [hK 0, hK 1]
  have haA : (⟨M, by omega⟩, ⟨r + 1, by omega⟩) ∈ A :=
    mem_filter.2 ⟨mem_univ _, (h0 (j₀ := r + 1) (by omega)).symm ▸ hz⟩
  have hbB : (⟨M, by omega⟩, ⟨r + 1 + N, by omega⟩) ∈ B :=
    mem_filter.2 ⟨mem_univ _, (h0 (j₀ := r + 1 + N) (by omega)).symm ▸ hz⟩
  have h := (fromEdgeSet (Set.range 𝔟[2 * M, L])).integral_spin_mul_spin_le_mul_plus_box
    (J' := nearestNeighbourCoupling K) hC hdisj hadj eA eB hNA hNB
    (fun v hv w hvw ↦ nearestNeighbourCoupling_cylinderSite K M (r + 1)
      (adj_of_mem_box hNA hv hvw))
    (fun v hv w hvw ↦ nearestNeighbourCoupling_cylinderSite K M (r + 1 + N)
      (adj_of_mem_box hNB hv hvw))
    haA hbB
  rw [integral_spin_map_eq_squareBoxMagnetization K eA A hA _ haA (h0 (by omega)),
    integral_spin_map_eq_squareBoxMagnetization K eB B hB _ hbB (h0 (by omega)), ← sq] at h
  convert h

/-- **The row correlations of a finite cylinder are at least the free correlations of a box.** -/
private lemma le_integral_cylinder {K : Fin 2 → ℝ} (hK : ∀ i, 0 ≤ K i) {M L r N : ℕ}
    (hM : r + 1 ≤ M)
    (hN : N ≤ r) (hL : 2 * r + 3 ≤ L) [Fintype (fromEdgeSet (Set.range 𝔟[2 * M, L])).edgeSet]
    (h0 : (0 : Site 2) ∈ Λ[r]) (hy : ![(N : ℤ), 0] ∈ Λ[r]) :
    ∫ σ, (((σ ⟨0, h0⟩ : ℤˣ) : ℤ) : ℝ) * (((σ ⟨![(N : ℤ), 0], hy⟩ : ℤˣ) : ℤ) : ℝ)
        ∂Measure.count.tilted (((latticeGraph 2).comap
          (Subtype.val : Λ[r] → Site 2)).isingEnergy (fun _ ↦ 0)
            fun f ↦ nearestNeighbourCoupling K (f.map Subtype.val)) ≤
      ∫ x, (((x (⟨M, by omega⟩, ⟨r + 1, by omega⟩) : ℤˣ) : ℤ) : ℝ) *
          (((x (⟨M, by omega⟩, ⟨r + 1 + N, by omega⟩) : ℤˣ) : ℤ) : ℝ)
        ∂Measure.count.tilted
          ((fromEdgeSet (Set.range 𝔟[2 * M, L])).isingEnergy 0 ℭ[K]) := by
  classical
  obtain ⟨hS, hnbr⟩ := cylinder_box (L := L) (j₀ := r + 1) hM le_rfl (by omega)
  set e := cylinderSite (2 * M) L M (r + 1) with he
  set S := univ.filter fun p ↦ e p ∈ Λ[r] with hSdef
  set G := fromEdgeSet (Set.range 𝔟[2 * M, L]) with hG
  set a : Fin (2 * M + 1) × Fin L := (⟨M, by omega⟩, ⟨r + 1, by omega⟩) with ha
  set b : Fin (2 * M + 1) × Fin L := (⟨M, by omega⟩, ⟨r + 1 + N, by omega⟩) with hb
  have hea : e a = 0 := by
    ext i
    fin_cases i <;> simp [he, ha, cylinderSite_apply]
  have heb : e b = ![(N : ℤ), 0] := by
    ext i
    fin_cases i <;> simp [he, hb, cylinderSite_apply]
  have haS : a ∈ S := mem_filter.2 ⟨mem_univ _, hea ▸ h0⟩
  have hbS : b ∈ S := mem_filter.2 ⟨mem_univ _, heb ▸ hy⟩
  -- Replace the couplings of the cylinder by those of the plane on the box.
  set C : Sym2 (Fin (2 * M + 1) × Fin L) → ℝ := fun f ↦ nearestNeighbourCoupling K (f.map e)
  have hC0 (f) : 0 ≤ C f := nearestNeighbourCoupling_nonneg K hK _
  have hC (f : Sym2 (Fin (2 * M + 1) × Fin L)) (hf : f ∈ G.edgeSet) : 0 ≤ ℭ[K] f := by
    induction f using Sym2.ind with
    | _ p q =>
      rw [Sym2.lift_mk]
      dsimp only
      split_ifs
      exacts [hK 0, hK 1]
  have hcomp := G.abs_integral_tilted_isingEnergy_le (G' := G) (h := 0) (h' := Set.indicator S 0)
    (J := ℭ[K]) (J' := Set.indicator (SetLike.coe S.sym2) C) le_rfl
    (fun v ↦ by simp) hC
    (fun f hf ↦ by
      rw [abs_of_nonneg (Set.indicator_nonneg (fun _ _ ↦ hC0 _) f)]
      refine Set.indicator_apply_le' (fun h ↦ le_of_eq ?_) fun _ ↦ hC f hf
      induction f using Sym2.ind with
      | _ v w =>
        have hv : v ∈ S := (Finset.mk_mem_sym2_iff.1 h).1
        exact nearestNeighbourCoupling_cylinderSite K M (r + 1)
          (adj_of_mem_box hnbr hv ((SimpleGraph.mem_edgeSet _).1 hf)))
    (Pi.evalMonoidHom (fun _ ↦ ℤˣ) a * Pi.evalMonoidHom (fun _ ↦ ℤˣ) b)
  simp only [mul_apply, Pi.evalMonoidHom_apply, Units.val_mul, Int.cast_mul] at hcomp
  refine le_trans (le_of_eq ?_) ((le_abs_self _).trans (hcomp.trans_eq (by congr!)))
  refine (G.integral_tilted_isingEnergy_indicator_eq_comap S (latticeGraph 2) e
    (fun v hv w _ ↦ ?_) hS (h := 0) (J := C) (h' := fun _ ↦ 0)
    (J' := nearestNeighbourCoupling K) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) _ _ fun x y hxy ↦ ?_).symm
  · rw [← mem_neighborFinset, ← hnbr v hv, Finset.mem_map' e, mem_neighborFinset]
  · rw [← hxy a haS (hea ▸ h0), ← hxy b hbS (heb ▸ hy)]
    simp only [hea, heb]

/- The correlation of two spins in the middle row of the cylinder. -/
local notation "cyl[" β ", " M ", " q ", " j ", " k "]" =>
  (∫ x : Fin (2 * M + 1) × Fin (q + 1 + (q + 1)) → ℤˣ,
    (((x (⟨M, by omega⟩, j) : ℤˣ) : ℤ) : ℝ) * (((x (⟨M, by omega⟩, k) : ℤˣ) : ℤ) : ℝ)
    ∂Measure.count.tilted (SimpleGraph.isingEnergy
      (fromEdgeSet (Set.range 𝔟[2 * M, q + 1 + (q + 1)])) 0 ℭ[β]))

/-- **The row correlations of wide cylinders.** Below the critical temperature there are numbers
`D N` tending to Yang's value such that every closed set containing the correlations of two spins at
distance `N` in the middle of all large cylinders contains `D N`. -/
private lemma exists_row_limit {K : Fin 2 → ℝ} (hK : ∀ i, 0 < K i)
    (hs : 1 < Real.sinh (2 * K 0) * Real.sinh (2 * K 1)) :
    ∃ D : ℕ → ℝ, Tendsto D atTop (𝓝 (yang[K])) ∧
      ∀ (r N : ℕ) (S : Set ℝ), IsClosed S → (∀ M q : ℕ, ∀ _ : r + 1 ≤ M,
        ∀ _ : N + 2 * r + 3 ≤ q + 1 + (q + 1), cyl[K, M, q, ⟨r + 1, by omega⟩,
          ⟨r + 1 + N, by omega⟩] ∈ S) → D N ∈ S := by
  have hyang := tendsto_det_mcCoyWu_symbol (hK 0) (hK 1) hs
  obtain ⟨u, hu, hA, hlim⟩ := tendsto_row_correlation (hK 0) (hK 1)
  refine ⟨_, hyang, fun r N S hS hcyl ↦ ?_⟩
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
  refine hS.mem_of_tendsto (hlim N i hcons) ?_
  filter_upwards [eventually_ge_atTop (N + 2 * r + 3)] with q hq
  have h0 : i q 0 = ⟨r + 1, by omega⟩ := Fin.ext (by simp [hival q hq])
  have hN' : i q (Fin.last N) = ⟨r + 1 + N, by omega⟩ := Fin.ext (by simp [hival q hq])
  rw [h0, hN']
  obtain ⟨ρ, hρ⟩ := hA q
  classical
  have hw (σ : Fin (q + 1 + (q + 1)) → ℤˣ) : 0 < √(𝔴[K 0] σ) :=
    Real.sqrt_pos.2 (Real.exp_pos _)
  have hpos (σ τ : Fin (q + 1 + (q + 1)) → ℤˣ) :
      0 < (Matrix.of fun σ τ : Fin (q + 1 + (q + 1)) → ℤˣ ↦
        √(𝔴[K 0] σ) * 𝔎[K 1] σ τ * √(𝔴[K 0] τ)) σ τ :=
    mul_pos (mul_pos (hw σ) (Real.exp_pos _)) (hw τ)
  have hsymm : (Matrix.of fun σ τ : Fin (q + 1 + (q + 1)) → ℤˣ ↦
      √(𝔴[K 0] σ) * 𝔎[K 1] σ τ * √(𝔴[K 0] τ))ᵀ =
      .of fun σ τ ↦ √(𝔴[K 0] σ) * 𝔎[K 1] σ τ * √(𝔴[K 0] τ) := by
    ext σ τ
    simp only [Matrix.transpose_apply, Matrix.of_apply]
    rw [show (∑ i, K 1 * (((τ i : ℤˣ) : ℤ) : ℝ) * (((σ i : ℤˣ) : ℤ) : ℝ)) =
      ∑ i, K 1 * (((σ i : ℤˣ) : ℤ) : ℝ) * (((τ i : ℤˣ) : ℤ) : ℝ) from
      sum_congr rfl fun i _ ↦ by ring]
    ring
  refine hS.mem_of_tendsto (Matrix.tendsto_sum_mul_sq_pow_mulVec_div hpos hsymm (hu q) hρ hw
    fun σ ↦ (((σ ⟨r + 1, by omega⟩ : ℤˣ) : ℤ) : ℝ) *
      (((σ ⟨r + 1 + N, by omega⟩ : ℤˣ) : ℤ) : ℝ)) ?_
  filter_upwards [eventually_ge_atTop (r + 1)] with M hM
  rw [← integral_cylinder_eq_sum (L := q + 1 + (q + 1)) (M := M) (by omega) K
    ⟨r + 1, by omega⟩ ⟨r + 1 + N, by omega⟩]
  exact hcyl M q hM (by omega)

end Ising

namespace TauCeti

open Ising SimpleGraph TauCeti.LatticeFieldTheory

/-- The plus magnetizations of the boxes around the origin tend to that of the plus state. -/
private lemma tendsto_integral_spin_box {d : ℕ} {β h : ℝ} {μ : Measure (IsingConfig d)}
    (hμ : IsPlusState d β h μ) :
    Tendsto (fun r : ℕ ↦ ∫ σ, spin σ 0 ∂(isingPotential d β h).gibbsDistribution
        (Fintype.piFinset fun _ ↦ Finset.Icc (-(r : ℤ)) (r : ℤ)) ⊥) atTop
      (𝓝 (∫ ω, spin ω.val 0 ∂μ)) := by
  exact hμ.tendsto_integral_spin Pi.tendsto_Icc_neg_natCast_atTop 0

/-- Above the critical inverse temperature `log (1 + √2) / 2` of the square lattice,
`1 < sinh (2 β)`. -/
lemma one_lt_sinh_two_mul {β : ℝ} (hβ : Real.log (1 + √2) / 2 < β) :
    1 < Real.sinh (2 * β) := by
  have h : Real.sinh (Real.log (1 + √2)) = 1 := by
    have := Real.sinh_arsinh 1
    rwa [Real.arsinh, one_pow, one_add_one_eq_two] at this
  rw [← h]
  exact Real.sinh_lt_sinh.2 (by linarith)

private lemma squareBoxMagnetization_eq (K : Fin 2 → ℝ) (r : ℕ) (h : (0 : Site 2) ∈ Λ[r]) :
    squareBoxMagnetization K r = ∫ σ, (((σ ⟨0, h⟩ : ℤˣ) : ℤ) : ℝ) ∂Measure.count.tilted
      (((latticeGraph 2).comap (Subtype.val : Λ[r] → Site 2)).isingEnergy
        (fun v ↦ ∑ w ∈ (latticeGraph 2).neighborFinset v.val \ Λ[r],
          nearestNeighbourCoupling K s(v.val, w))
        fun f ↦ nearestNeighbourCoupling K (f.map Subtype.val)) := by
  rfl

/-- The plus magnetization at a site of a box is nonnegative, and does not increase when the box
grows. -/
private lemma integral_spin_box_plus_nonneg_and_anti {K : Fin 2 → ℝ} (hK : ∀ i, 0 ≤ K i)
    {S Δ : Finset (Site 2)} (hS : S ⊆ Δ) (a : S) :
    let m := fun (U : Finset (Site 2)) (x : U) ↦ ∫ σ, (((σ x : ℤˣ) : ℤ) : ℝ)
      ∂Measure.count.tilted (((latticeGraph 2).comap (Subtype.val : U → Site 2)).isingEnergy
        (fun v ↦ ∑ w ∈ (latticeGraph 2).neighborFinset v.val \ U,
          nearestNeighbourCoupling K s(v.val, w))
        fun f ↦ nearestNeighbourCoupling K (f.map Subtype.val))
    0 ≤ m Δ ⟨a, hS a.property⟩ ∧ m Δ ⟨a, hS a.property⟩ ≤ m S a := by
  intro m
  have hJ := nearestNeighbourCoupling_nonneg K hK
  refine ⟨?_, ?_⟩
  · exact integral_tilted_isingEnergy_nonneg _ (fun _ ↦ sum_nonneg fun _ _ ↦ hJ _)
      (fun _ _ ↦ hJ _) (Pi.evalMonoidHom (fun _ : Δ ↦ ℤˣ) ⟨a, hS a.property⟩)
  · have h := integral_spin_plus_anti (d := 2) (β := 1) (J := nearestNeighbourCoupling K)
      zero_le_one hJ le_rfl hS a
    simpa only [one_mul, add_zero] using h

/-- In a box containing `0` and `y`, the plus correlation is at least the square of the plus
magnetization of any box that contains this box and its translate to `y`. -/
private lemma sq_squareBoxMagnetization_le_correlation {K : Fin 2 → ℝ} (hK : ∀ i, 0 ≤ K i)
    {r s N : ℕ} (hs : r + N ≤ s) (h0 : (0 : Site 2) ∈ Λ[r]) (hy : ![(N : ℤ), 0] ∈ Λ[r]) :
    squareBoxMagnetization K s ^ 2 ≤
      ∫ σ, (((σ ⟨0, h0⟩ : ℤˣ) : ℤ) : ℝ) * (((σ ⟨![(N : ℤ), 0], hy⟩ : ℤˣ) : ℤ) : ℝ)
        ∂Measure.count.tilted (((latticeGraph 2).comap (Subtype.val : Λ[r] → Site 2)).isingEnergy
          (fun v ↦ ∑ w ∈ (latticeGraph 2).neighborFinset v.val \ Λ[r],
            nearestNeighbourCoupling K s(v.val, w))
          fun f ↦ nearestNeighbourCoupling K (f.map Subtype.val)) := by
  have hJ := nearestNeighbourCoupling_nonneg K hK
  have h0s : (0 : Site 2) ∈ Λ[s] := Fintype.mem_piFinset.2 fun _ ↦ Finset.mem_Icc.2 (by simp)
  have hsub : Λ[r] ⊆ Λ[s] := Fintype.piFinset_subset _ _ fun _ ↦
    Finset.Icc_subset_Icc (by omega) (by omega)
  have hms : squareBoxMagnetization K s ≤ squareBoxMagnetization K r := by
    rw [squareBoxMagnetization_eq K s h0s, squareBoxMagnetization_eq K r h0]
    exact (integral_spin_box_plus_nonneg_and_anti hK hsub ⟨0, h0⟩).2
  have hms0 : 0 ≤ squareBoxMagnetization K s := by
    rw [squareBoxMagnetization_eq K s h0s]
    exact (integral_spin_box_plus_nonneg_and_anti hK hsub ⟨0, h0⟩).1
  have hmr : squareBoxMagnetization K s ≤ ∫ σ, (((σ ⟨![(N : ℤ), 0], hy⟩ : ℤˣ) : ℤ) : ℝ)
      ∂Measure.count.tilted (((latticeGraph 2).comap (Subtype.val : Λ[r] → Site 2)).isingEnergy
        (fun v ↦ ∑ w ∈ (latticeGraph 2).neighborFinset v.val \ Λ[r],
          nearestNeighbourCoupling K s(v.val, w))
        fun f ↦ nearestNeighbourCoupling K (f.map Subtype.val)) := by
    -- The box of radius `s` translated to `y` contains the box of radius `r`.
    set U := (Λ[s] : Finset (Site 2)).map (addRightEmbedding ![(N : ℤ), 0]) with hU
    have hrU : Λ[r] ⊆ U := fun z hz ↦ by
      refine Finset.mem_map.2 ⟨z - ![(N : ℤ), 0], Fintype.mem_piFinset.2 fun i ↦
        Finset.mem_Icc.2 ?_, sub_add_cancel _ _⟩
      have := Finset.mem_Icc.1 (Fintype.mem_piFinset.1 hz i)
      fin_cases i <;> simp at this ⊢ <;> omega
    have h := (integral_spin_box_plus_nonneg_and_anti hK hrU ⟨_, hy⟩).2
    refine le_trans (le_of_eq ?_) h
    have ht := integral_spin_plus_translate (d := 2) (β := 1) (J := nearestNeighbourCoupling K)
      ![(N : ℤ), 0] (nearestNeighbourCoupling_map_add_right K _) 0 ⟨0, h0s⟩
    simp only [one_mul, zero_add, add_zero] at ht
    rw [squareBoxMagnetization_eq K s h0s, ht]
  rw [sq]
  refine (mul_le_mul (hms.trans_eq (squareBoxMagnetization_eq K r h0)) hmr hms0
    (hms0.trans (hms.trans_eq (squareBoxMagnetization_eq K r h0)))).trans ?_
  exact integral_spin_mul_integral_spin_le _ (fun _ ↦ sum_nonneg fun _ _ ↦ hJ _)
    (fun _ _ ↦ hJ _) _ _

/-- **Yang's spontaneous magnetization of the square lattice, for unequal couplings.** For
`K₀, K₁ > 0` with `sinh 2K₀ sinh 2K₁ > 1`, the square of the magnetization at the origin of large
boxes with plus boundary condition tends to `(1 - (sinh 2K₀ sinh 2K₁)⁻²) ^ (1 / 4)` (Yang 1952;
C. H. Chang, Phys. Rev. 88 (1952), 1422, for unequal couplings). -/
theorem tendsto_sq_squareBoxMagnetization {K : Fin 2 → ℝ} (hK : ∀ i, 0 < K i)
    (hs : 1 < Real.sinh (2 * K 0) * Real.sinh (2 * K 1)) :
    Tendsto (fun r ↦ squareBoxMagnetization K r ^ 2) atTop (𝓝 (yang[K])) := by
  have hK0 (i) : 0 ≤ K i := (hK i).le
  obtain ⟨D, hD, hmem⟩ := exists_row_limit hK hs
  have hlow (r : ℕ) : yang[K] ≤ squareBoxMagnetization K r ^ 2 := by
    refine le_of_tendsto hD ?_
    filter_upwards [eventually_ge_atTop (2 * r + 2)] with N hN
    exact hmem r N _ isClosed_Iic fun M q hM hq ↦ integral_cylinder_le hK0 hM hN hq
  refine tendsto_order.2 ⟨fun a ha ↦ .of_forall fun r ↦ ha.trans_le (hlow r), fun a ha ↦ ?_⟩
  obtain ⟨N, hN⟩ := (hD.eventually_lt_const (show yang[K] < (yang[K] + a) / 2 by linarith)).exists
  obtain ⟨r, hgap, hr⟩ := ((tendsto_sub_integral_spin_mul_spin_square_anisotropic K hK hs.ne'
    0 ![(N : ℤ), 0] ((a - yang[K]) / 2) (by linarith)).and (eventually_ge_atTop N)).exists
  have h0 : (0 : Site 2) ∈ Λ[r] := Fintype.mem_piFinset.2 fun _ ↦ Finset.mem_Icc.2 (by simp)
  have hy : ![(N : ℤ), 0] ∈ Λ[r] := Fintype.mem_piFinset.2 fun i ↦ Finset.mem_Icc.2 (by
    fin_cases i <;> simp; omega)
  filter_upwards [eventually_ge_atTop (r + N)] with s hs'
  have hplus := sq_squareBoxMagnetization_le_correlation hK0 hs' h0 hy
  have hfree := hmem r N _ (isClosed_Ici
      (a := squareBoxMagnetization K s ^ 2 - (a - yang[K]) / 2))
    fun M q hM hq ↦ le_trans (by linarith [hgap h0 hy])
      (le_integral_cylinder (L := q + 1 + (q + 1)) hK0 hM hr (by omega) h0 hy)
  linarith [Set.mem_Ici.1 hfree]

/-- The plus magnetizations of the boxes with equal couplings are those of the plus state. -/
private lemma tendsto_squareBoxMagnetization_const {β : ℝ} {μ : Measure (IsingConfig 2)}
    (hμ : IsPlusState 2 β 0 μ) :
    Tendsto (squareBoxMagnetization fun _ ↦ β) atTop (𝓝 (∫ ω, spin ω.val 0 ∂μ)) := by
  refine (tendsto_integral_spin_box hμ).congr fun r ↦ ?_
  have hz : (0 : Site 2) ∈ Λ[r] := Fintype.mem_piFinset.2 fun _ ↦ Finset.mem_Icc.2 (by simp)
  have h := integral_spin_isingKernel_plus (β := β) (h := 0) hz
  rw [integral_isingKernel, plusConfig_val] at h
  rw [h, squareBoxMagnetization_eq _ r hz]
  have hJ : (fun f : Sym2 Λ[r] ↦ nearestNeighbourCoupling (fun _ : Fin 2 ↦ β)
      (f.map Subtype.val)) = fun f ↦ if f ∈ ((latticeGraph 2).comap
        (Subtype.val : Λ[r] → Site 2)).edgeSet then β else
          nearestNeighbourCoupling (fun _ : Fin 2 ↦ β) (f.map Subtype.val) := by
    funext f
    split_ifs with hf
    · induction f using Sym2.ind with
      | _ v w => exact nearestNeighbourCoupling_const_of_adj β hf
    · rfl
  have hF : (fun v : Λ[r] ↦ ∑ w ∈ (latticeGraph 2).neighborFinset v.val \ Λ[r],
      nearestNeighbourCoupling (fun _ : Fin 2 ↦ β) s(v.val, w)) =
        fun v : Λ[r] ↦ 0 + β * #((latticeGraph 2).neighborFinset v.val \ Λ[r]) := by
    funext v
    rw [sum_congr rfl fun w hw ↦ nearestNeighbourCoupling_const_of_adj β
      ((mem_neighborFinset _ _ _).1 (mem_sdiff.1 hw).1), sum_const, nsmul_eq_mul, zero_add,
      mul_comm]
  have hE : ((latticeGraph 2).comap (Subtype.val : Λ[r] → Site 2)).isingEnergy
      (fun v ↦ 0 + β * #((latticeGraph 2).neighborFinset v.val \ Λ[r]))
      (fun f ↦ nearestNeighbourCoupling (fun _ : Fin 2 ↦ β) (f.map Subtype.val)) =
        ((latticeGraph 2).comap (Subtype.val : Λ[r] → Site 2)).isingEnergy
          (fun v ↦ 0 + β * #((latticeGraph 2).neighborFinset v.val \ Λ[r])) fun _ ↦ β := by
    funext σ
    rw [hJ]
    simp only [isingEnergy_apply]
    exact congrArg _ (sum_congr rfl fun f hf ↦ by rw [ite_eq_left (mem_edgeFinset.1 hf)])
  rw [hF, hE]

/-- **Yang's spontaneous magnetization of the square lattice.** For the Ising model on `ℤ²` without
field, above the critical inverse temperature `log (1 + √2) / 2`, the plus state has
`⟨σ₀⟩² = (1 - sinh⁻⁴ 2β) ^ (1 / 4)` (Yang 1952). -/
theorem sq_integral_spin_isPlusState_eq {β : ℝ} (hβ : Real.log (1 + √2) / 2 < β)
    {μ : Measure (IsingConfig 2)} (hμ : IsPlusState 2 β 0 μ) :
    (∫ ω, spin ω.val 0 ∂μ) ^ 2 = (1 - (Real.sinh (2 * β) ^ 4)⁻¹) ^ (1 / 4 : ℝ) := by
  have hβ0 : 0 < β := by
    refine lt_trans (div_pos (Real.log_pos ?_) two_pos) hβ
    linarith [Real.sqrt_pos.2 (two_pos (α := ℝ))]
  have hs := one_lt_sinh_two_mul hβ
  have h := tendsto_sq_squareBoxMagnetization (K := fun _ ↦ β) (fun _ ↦ hβ0)
    (one_lt_mul_of_lt_of_le hs hs.le)
  rw [show (Real.sinh (2 * β) * Real.sinh (2 * β)) ^ 2 = Real.sinh (2 * β) ^ 4 by ring] at h
  exact tendsto_nhds_unique ((tendsto_squareBoxMagnetization_const hμ).pow 2) h

/-- **Yang's value bounds the spontaneous magnetization from below**, above the critical inverse
temperature. -/
theorem rpow_le_sq_integral_spin_isPlusState {β : ℝ} (hβ : Real.log (1 + √2) / 2 < β)
    {μ : Measure (IsingConfig 2)} (hμ : IsPlusState 2 β 0 μ) :
    (1 - (Real.sinh (2 * β) ^ 4)⁻¹) ^ (1 / 4 : ℝ) ≤ (∫ ω, spin ω.val 0 ∂μ) ^ 2 :=
  (sq_integral_spin_isPlusState_eq hβ hμ).ge

end TauCeti
