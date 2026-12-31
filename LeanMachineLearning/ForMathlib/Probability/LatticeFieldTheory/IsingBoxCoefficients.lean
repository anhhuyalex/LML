/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Combinatorics.Matroid.Init
public import Mathlib.Analysis.Normed.Algebra.GelfandRadius
public import Mathlib.CategoryTheory.Category.Init
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import LeanMachineLearning.ForMathlib.Combinatorics.ClusterDecomposition
public import LeanMachineLearning.ForMathlib.Probability.LatticeFieldTheory.CayleyCluster
public import LeanMachineLearning.ForMathlib.Probability.LatticeFieldTheory.IsingExplicitSeries

/-!
# The cluster coefficients of a large box

The `m`-th coefficient of the logarithmic derivative of the partition polynomial of the cube of
side `n` with plus boundary condition, divided by `n ^ card ι`, converges to the cluster coefficient
of the periodic lattices. The cube is placed in a periodic lattice of side `2 n + 2 m + 3`,
which has no relation that either the cube or a cluster of size `m` can see.

## Main results

* `Ising.tendsto_coeff_logDeriv_box_div`
-/

public section

open Finset PowerSeries Filter
open scoped Topology

namespace Ising

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The cube `[-m, m]^ι`. -/
local notation "B " m:max => Fintype.piFinset fun _ : ι ↦ Icc (-((m : ℕ) : ℤ)) ((m : ℕ) : ℤ)

/-- The sites of the cube of side `n`. -/
local notation "Λ " n:max => Fintype.piFinset fun _ : ι ↦ Ico (0 : ℤ) ((n : ℕ) : ℤ)

/-- The partition polynomial of the sites `W` with the set weight `w`. -/
local notation "E[" w ", " W "]" =>
  ∑ S ∈ Finset.powerset W, PowerSeries.monomial (Finset.card S) (w S)

/-- The `m`-th coefficient of the logarithmic derivative of the partition polynomial. -/
local notation "H[" w ", " m ", " W "]" =>
  coeff m (X * d⁄dX (E[w, W] : ℝ⟦X⟧) * (E[w, W] : ℝ⟦X⟧)⁻¹)

/-- The Möbius transform of a set function. -/
local notation "μ̂[" f ", " U "]" =>
  ∑ T ∈ Finset.powerset U, ((-1 : ℤ) ^ Finset.card (U \ T)) • f T

/-- The cut weight on the sites `ℤ^ι`, with the bonds based in the cube of side `2 m + 1`. -/
local notation "w∞[" a ", " m ", " S "]" => ∏ i, ∏ x ∈ B m,
  ite (x ∈ S ↔ x + Pi.single i 1 ∈ S) (1 : ℝ) (a i)

/-- The cluster coefficient `c m` for the bond weights `a`. -/
local notation "C[" a ", " m "]" => ∑ U ∈ Finset.powerset (B (m - 1)) with 0 ∈ U,
  (μ̂[fun W ↦ H[(fun S ↦ w∞[a, m, S]), m, W], U] : ℝ) / Finset.card U

omit [Fintype ι] in
/-- The cube of side `n` embeds in a periodic lattice of side at least `n`, with the directions of
the cube labelled by any equivalent index type. -/
lemma injOn_box_periodic {κ : Type*} [Fintype κ] [DecidableEq κ] (σ : κ ≃ ι) {n k : ℕ}
    (hk : n ≤ k + 3) :
    Set.InjOn (fun x : κ → ℤ ↦ ∑ i, x i • (Pi.single (σ i) 1 : ι → ZMod (k + 3)))
      (Fintype.piFinset fun _ : κ ↦ Ico (0 : ℤ) n : Finset (κ → ℤ)) := fun x hx y hy h ↦ by
  funext i
  have hx' := mem_Ico.1 (Fintype.mem_piFinset.1 hx i)
  have hy' := mem_Ico.1 (Fintype.mem_piFinset.1 hy i)
  have hi := congrFun h (σ i)
  simp only [Finset.sum_apply, zsmul_eq_mul, Pi.mul_apply, Pi.intCast_apply, Pi.single_apply,
    σ.injective.eq_iff, mul_ite, mul_one, mul_zero, sum_ite_eq, mem_univ, ite_true] at hi
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at hi
  have h0 := Int.eq_zero_of_abs_lt_dvd hi (abs_lt.2 (by lia))
  lia

/-- On a periodic lattice of side larger than `2 n + 2`, the partition polynomial of the image of
the cube of side `n` is that of the cube with plus boundary condition. -/
lemma partition_image_box_periodic (a : ι → ℝ) {n k : ℕ} (hk : 2 * (n + 1) < k + 3) :
    E[(fun S : Finset (ι → ZMod (k + 3)) ↦ ∏ i, ∏ x : ι → ZMod (k + 3),
        ite (x ∈ S ↔ x + Pi.single i 1 ∈ S) (1 : ℝ) (a i)),
      (Λ n).image fun x ↦ ∑ i, x i • (Pi.single i 1 : ι → ZMod (k + 3))] =
      E[(fun S ↦ w∞[a, n + 1, S]), Λ n] := by
  have hinj := injOn_box_periodic (Equiv.refl ι) (show n ≤ k + 3 by lia)
  refine partition_image hinj fun S hS ↦ ?_
  refine cut_image (fun i ↦ (Pi.single i 1 : ι → ZMod (k + 3))) a n.succ_pos
    (fun v hv h ↦ relation_periodic (k := k) (n := n + 1) (by lia) v hv h)
    (hS.trans fun x hx ↦ Fintype.mem_piFinset.2 fun i ↦ mem_Icc.2 ?_)
  have := mem_Ico.1 (Fintype.mem_piFinset.1 hx i)
  lia

/-- The coefficient of the cube of side `n` differs from its volume times the cluster coefficient
by at most a multiple of the number of sites within distance `m` of its boundary. -/
private lemma abs_coeff_logDeriv_box_sub_le (a : ι → ℝ) {m n : ℕ} (hm : 0 < m) (hn : 2 * m ≤ n) :
    |H[(fun S ↦ w∞[a, n + 1, S]), m, Λ n] - (n : ℝ) ^ Fintype.card ι * C[a, m]| ≤
      2 * ((n : ℝ) ^ Fintype.card ι - ((n - 2 * m : ℕ) : ℝ) ^ Fintype.card ι) *
        ∑ U ∈ (B (m - 1)).powerset with 0 ∈ U,
          |(μ̂[fun W ↦ H[(fun S ↦ w∞[a, m, S]), m, W], U] : ℝ) / #U| := by
  set k := 2 * n + 2 * m with hk
  set g : ι → ι → ZMod (k + 3) := fun i ↦ Pi.single i 1 with hg
  set π : (ι → ℤ) → ι → ZMod (k + 3) := fun x ↦ ∑ i, x i • g i with hπ
  have hπ_add (x y : ι → ℤ) : π (x + y) = π x + π y := by
    simp only [hπ, Pi.add_apply, add_smul, sum_add_distrib]
  have hrel (r : ℕ) (hr : 2 * r < k + 3) (v : ι → ℤ) (hv : ∀ i, |v i| ≤ 2 * r)
      (h : ∑ i, v i • g i = 0) : v = 0 := relation_periodic hr v hv h
  have hinj : Set.InjOn π (Λ n : Finset (ι → ℤ)) :=
    injOn_box_periodic (Equiv.refl ι) (show n ≤ k + 3 by lia)
  have hbox : H[(fun S ↦ ∏ i, ∏ x : ι → ZMod (k + 3), ite (x ∈ S ↔ x + g i ∈ S) (1 : ℝ) (a i)),
      m, (Λ n).image π] = H[(fun S ↦ w∞[a, n + 1, S]), m, Λ n] := by
    rw [partition_image_box_periodic a (by lia)]
  have hcard : #((Λ n).image π) = n ^ Fintype.card ι := by
    simp [card_image_of_injOn hinj]
  have hbad : #{x ∈ (Λ n).image π | ¬((B (m - 1)).image fun v ↦ x + ∑ i, v i • g i) ⊆
      (Λ n).image π} + (n - 2 * m) ^ Fintype.card ι ≤ n ^ Fintype.card ι := by
    set I := Fintype.piFinset fun _ : ι ↦ Ico (m : ℤ) ((n : ℤ) - m) with hI
    have hIsub : I ⊆ Λ n := Fintype.piFinset_subset _ _ fun _ ↦ Ico_subset_Ico (by lia) (by lia)
    have hIcard : #I = (n - 2 * m) ^ Fintype.card ι := by
      rw [hI, Fintype.card_piFinset, prod_const, Int.card_Ico, card_univ]
      congr 1
      lia
    have hsub : {x ∈ (Λ n).image π | ¬((B (m - 1)).image fun v ↦ x + ∑ i, v i • g i) ⊆
        (Λ n).image π} ⊆ (Λ n \ I).image π := fun x hx ↦ by
      obtain ⟨hx, hnot⟩ := mem_filter.1 hx
      obtain ⟨y, hy, rfl⟩ := mem_image.1 hx
      refine mem_image.2 ⟨y, mem_sdiff.2 ⟨hy, fun hyI ↦ hnot fun z hz ↦ ?_⟩, rfl⟩
      obtain ⟨v, hv, rfl⟩ := mem_image.1 hz
      refine mem_image.2 ⟨y + v, Fintype.mem_piFinset.2 fun i ↦ mem_Ico.2 ?_, hπ_add y v⟩
      have h1 := mem_Ico.1 (Fintype.mem_piFinset.1 hyI i)
      have h2 := mem_Icc.1 (Fintype.mem_piFinset.1 hv i)
      rw [Pi.add_apply]
      lia
    have h := (card_le_card hsub).trans card_image_le
    rw [card_sdiff_of_subset hIsub, hIcard] at h
    have hle := card_le_card hIsub
    simp only [hIcard, Fintype.card_piFinset, Int.card_Ico, sub_zero, Int.toNat_natCast,
      prod_const, card_univ] at h hle
    lia
  have h := abs_coeff_logDeriv_sub_card_mul_le g a hm (hrel m (by lia)) ((Λ n).image π)
  rw [hbox, hcard, Nat.cast_pow] at h
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (sum_nonneg fun _ _ ↦ abs_nonneg _))
  refine mul_le_mul_of_nonneg_left (le_sub_iff_add_le.2 ?_) zero_le_two
  exact_mod_cast hbad

/-- **The coefficients per site of a large box are the cluster coefficients.** The `m`-th
coefficient of the logarithmic derivative of the partition polynomial of the cube of side `n` with
plus boundary condition, divided by the number of its sites, tends to the cluster coefficient. -/
theorem tendsto_coeff_logDeriv_box_div (a : ι → ℝ) {m : ℕ} (hm : 0 < m) :
    Tendsto (fun n : ℕ ↦ H[(fun S ↦ w∞[a, n + 1, S]), m, Λ n] / (n : ℝ) ^ Fintype.card ι)
      atTop (𝓝 (C[a, m])) := by
  set D := ∑ U ∈ (B (m - 1)).powerset with 0 ∈ U,
    |(μ̂[fun W ↦ H[(fun S ↦ w∞[a, m, S]), m, W], U] : ℝ) / #U| with hD
  have hlim : Tendsto (fun n : ℕ ↦
      2 * (1 - (1 - 2 * (m : ℝ) / n) ^ Fintype.card ι) * D) atTop (𝓝 0) := by
    have h := (((tendsto_const_div_atTop_nhds_zero_nat (2 * (m : ℝ))).const_sub 1).pow
      (Fintype.card ι)).const_sub 1
    simpa using (h.const_mul 2).mul_const D
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _)
    ?_ hlim)
  filter_upwards [eventually_ge_atTop (2 * m)] with n hn
  have hpos : (0 : ℝ) < (n : ℝ) ^ Fintype.card ι := pow_pos (Nat.cast_pos.2 (by lia)) _
  have h := abs_coeff_logDeriv_box_sub_le a hm hn
  rw [Real.norm_eq_abs, div_sub' hpos.ne', abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
  refine h.trans_eq ?_
  have hsplit : ((n - 2 * m : ℕ) : ℝ) = n * (1 - 2 * (m : ℝ) / n) := by
    have : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by lia)
    rw [Nat.cast_sub hn]
    push_cast
    field_simp
  rw [hsplit, mul_pow, ← hD]
  ring

end Ising
