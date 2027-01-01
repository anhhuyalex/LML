/-
Copyright (c) 2027 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.LatticeFieldTheory.IsingYang
import LeanMachineLearning.ForMathlib.Probability.Gibbs.IsingGauge
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Units

/-!
# Nearest-neighbour Ising models with couplings of either sign

The sign pattern `ε x = ∏ᵢ sᵢ ^ xᵢ`, where `sᵢ` is the sign of the coupling in direction `i`, turns
the nearest-neighbour model with couplings `K` into the ferromagnet with couplings `|K|`. Hence
Yang's theorem holds for all signs: with the boundary condition `ε`, which is staggered in the
antiferromagnetic directions, the magnetization at the origin has the same limit.

## Main results

* `TauCeti.tendsto_sq_staggered_magnetization_square`.

## References

* C. N. Yang, *The spontaneous magnetization of a two-dimensional Ising model*, Phys. Rev. 85
  (1952), 808–816.
* C. H. Chang, *The spontaneous magnetization of a two-dimensional rectangular Ising model*, Phys.
  Rev. 88 (1952), 1422.
-/

public section

open Filter Real Finset SimpleGraph MeasureTheory TauCeti.LatticeFieldTheory
open scoped Topology

namespace TauCeti

variable {d : ℕ}

set_option quotPrecheck false in
/-- The sign pattern that makes the couplings `K` ferromagnetic. -/
local notation "ε[" K "]" =>
  (fun z ↦ ∏ i, (if K i < 0 then (-1 : ℤˣ) else 1) ^ (z i : ℤ))

/-- Flipping the spins of the sign pattern of `K` turns the couplings `K` into `|K|`. -/
private lemma nearestNeighbourCoupling_mul_sign (K : Fin d → ℝ) (x y : Site d) :
    nearestNeighbourCoupling K s(x, y) *
        ((((ε[K] x : ℤˣ) : ℤ) : ℝ) * (((ε[K] y : ℤˣ) : ℤ) : ℝ)) =
      nearestNeighbourCoupling (fun i ↦ |K i|) s(x, y) := by
  classical
  rw [nearestNeighbourCoupling_apply, nearestNeighbourCoupling_apply, sum_mul]
  refine sum_congr rfl fun i _ ↦ ?_
  split_ifs with h
  swap
  · exact zero_mul _
  have hstep (z : Site d) : ε[K] (z + Pi.single i 1) =
      ε[K] z * if K i < 0 then (-1 : ℤˣ) else 1 := by
    simp only [Pi.add_apply, zpow_add, prod_mul_distrib]
    refine congrArg (_ * ·) ((prod_eq_single i (fun j _ hj ↦ ?_) (by simp)).trans ?_)
    · rw [Pi.single_eq_of_ne hj, zpow_zero]
    · rw [Pi.single_eq_same, zpow_one]
  have hsq : ε[K] x * ε[K] y = if K i < 0 then (-1 : ℤˣ) else 1 := by
    rcases h with h | h
    · rw [sub_eq_iff_eq_add'.1 h, hstep, ← mul_assoc, Int.units_mul_self, one_mul]
    · rw [sub_eq_iff_eq_add'.1 h, hstep, mul_right_comm, Int.units_mul_self, one_mul]
  rw [← Int.cast_mul, ← Units.val_mul, hsq]
  split_ifs with hK
  · simp [abs_of_neg hK]
  · simp [abs_of_nonneg (not_lt.1 hK)]

/-- **Yang's spontaneous magnetization for couplings of either sign.** On the square lattice, with
the boundary condition given by the sign pattern of the couplings, the square of the magnetization
at the origin tends to Yang's value. -/
theorem tendsto_sq_staggered_magnetization_square {K : Fin 2 → ℝ} (hK : ∀ i, K i ≠ 0)
    (hs : 1 < |sinh (2 * K 0) * sinh (2 * K 1)|) :
    Tendsto (fun r : ℕ ↦ (∫ σ, (((σ ⟨0, Fintype.mem_piFinset.2 fun _ ↦
        Finset.mem_Icc.2 (by simp)⟩ : ℤˣ) : ℤ) : ℝ)
        ∂Measure.count.tilted (((latticeGraph 2).comap (Subtype.val :
          (Fintype.piFinset fun _ : Fin 2 ↦ Finset.Icc (-(r : ℤ)) r) → Site 2)).isingEnergy
          (fun v ↦ ∑ w ∈ (latticeGraph 2).neighborFinset v.val \
              Fintype.piFinset fun _ : Fin 2 ↦ Finset.Icc (-(r : ℤ)) r,
            nearestNeighbourCoupling K s(v.val, w) * (((ε[K] w : ℤˣ) : ℤ) : ℝ))
          fun f ↦ nearestNeighbourCoupling K (f.map Subtype.val))) ^ 2) atTop
      (𝓝 ((1 - ((sinh (2 * K 0) * sinh (2 * K 1)) ^ 2)⁻¹) ^ (1 / 4 : ℝ))) := by
  have habs (i : Fin 2) : sinh (2 * |K i|) = |sinh (2 * K i)| := by
    rw [abs_sinh, abs_mul, abs_two]
  have hprod : sinh (2 * |K 0|) * sinh (2 * |K 1|) = |sinh (2 * K 0) * sinh (2 * K 1)| := by
    rw [habs, habs, abs_mul]
  have h := tendsto_sq_squareBoxMagnetization (K := fun i ↦ |K i|) (fun i ↦ abs_pos.2 (hK i))
    (hprod ▸ hs)
  rw [hprod, sq_abs] at h
  refine h.congr fun r ↦ congrArg (· ^ 2) ?_
  have h0 : ε[K] (0 : Site 2) = 1 := by simp
  have hJ (f : Sym2 (Fintype.piFinset fun _ : Fin 2 ↦ Finset.Icc (-(r : ℤ)) r)) :
      nearestNeighbourCoupling K (f.map Subtype.val) *
          (f.map fun v ↦ (((ε[K] v.val : ℤˣ) : ℤ) : ℝ)).mul =
        nearestNeighbourCoupling (fun i ↦ |K i|) (f.map Subtype.val) := by
    induction f using Sym2.ind with
    | _ a b =>
      simp only [Sym2.map_mk, Sym2.mul_mk]
      exact nearestNeighbourCoupling_mul_sign K a.val b.val
  have hh (v : Fintype.piFinset fun _ : Fin 2 ↦ Finset.Icc (-(r : ℤ)) r) :
      (∑ w ∈ (latticeGraph 2).neighborFinset v.val \
          Fintype.piFinset fun _ : Fin 2 ↦ Finset.Icc (-(r : ℤ)) r,
          nearestNeighbourCoupling K s(v.val, w) * (((ε[K] w : ℤˣ) : ℤ) : ℝ)) *
            (((ε[K] v.val : ℤˣ) : ℤ) : ℝ) =
        ∑ w ∈ (latticeGraph 2).neighborFinset v.val \
          Fintype.piFinset fun _ : Fin 2 ↦ Finset.Icc (-(r : ℤ)) r,
          nearestNeighbourCoupling (fun i ↦ |K i|) s(v.val, w) := by
    rw [sum_mul]
    refine sum_congr rfl fun w _ ↦ ?_
    rw [← nearestNeighbourCoupling_mul_sign K v.val w, mul_assoc,
      mul_comm (((ε[K] w : ℤˣ) : ℤ) : ℝ)]
  rw [squareBoxMagnetization_def, eq_comm,
    integral_tilted_isingEnergy_gauge _ fun v ↦ ε[K] v.val]
  simp only [hh, hJ, Pi.mul_apply, h0, one_mul]

end TauCeti
