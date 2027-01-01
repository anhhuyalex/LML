/-
Copyright (c) 2026 Alex Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Nguyen
-/
module

public import Mathlib.Analysis.BoxIntegral.UnitPartition
import Mathlib.Analysis.Convex.Measure

/-!
# Riemann sums over a uniform grid of the unit cube

## Main results

* `tendsto_sum_fin_div_pow_integral`: the averages of a continuous function over the grid
  `{1/m, ..., m/m}^ι` tend to its integral over the cube `(0, 1]^ι`.
-/

public section

open Filter MeasureTheory Finset Module Bornology
open scoped Topology Pointwise

/-- The averages of a continuous function over the grid `{1/m, ..., m/m}^ι` tend to its integral
over the cube `(0, 1]^ι`. -/
theorem tendsto_sum_fin_div_pow_integral {ι : Type*} [Fintype ι] [DecidableEq ι] {F : (ι → ℝ) → ℝ}
    (hF : Continuous F) :
    Tendsto (fun m : ℕ ↦ (∑ k : ι → Fin m, F fun i ↦ ((k i : ℕ) + 1) / m) / m ^ Fintype.card ι)
      atTop (𝓝 (∫ x in Set.univ.pi fun _ : ι ↦ Set.Ioc (0 : ℝ) 1, F x)) := by
  set s : Set (ι → ℝ) := Set.univ.pi fun _ ↦ Set.Ioc (0 : ℝ) 1 with hs
  have h := tendsto_tsum_div_pow_atTop_integral s F hF
    (IsBounded.pi fun _ ↦ Metric.isBounded_Ioc 0 1) (.univ_pi fun _ ↦ measurableSet_Ioc)
    (Convex.addHaar_frontier volume (convex_pi fun _ _ ↦ convex_Ioc (0 : ℝ) 1))
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with m hm
  have hm' : (0 : ℝ) < m := Nat.cast_pos.2 hm
  congr 1
  set L := Submodule.span ℤ (Set.range (Pi.basisFun ℝ ι)) with hL
  have hmem (x : ι → ℝ) : x ∈ (m : ℝ)⁻¹ • (L : Set (ι → ℝ)) ↔ ∀ i, ∃ z : ℤ, (z : ℝ) = m * x i := by
    rw [Set.mem_inv_smul_set_iff₀ hm'.ne', hL, SetLike.mem_coe, Basis.mem_span_iff_repr_mem]
    simp
  have hk (k : ι → Fin m) : (fun i ↦ (((k i : ℕ) : ℝ) + 1) / m) ∈ s ∩ (m : ℝ)⁻¹ • (L : Set (ι → ℝ))
    := by
    refine ⟨fun i _ ↦ ⟨by positivity, (div_le_one hm').2 ?_⟩, (hmem _).2 fun i ↦
      ⟨(k i : ℕ) + 1, by push_cast; field_simp⟩⟩
    exact_mod_cast Nat.succ_le_of_lt (k i).isLt
  let e (k : ι → Fin m) : ↥(s ∩ (m : ℝ)⁻¹ • (L : Set (ι → ℝ))) := ⟨_, hk k⟩
  have he : Function.Bijective e := by
    refine ⟨fun k k' h ↦ funext fun i ↦ Fin.ext ?_, fun ⟨x, hxs, hxL⟩ ↦ ?_⟩
    · have := congrFun (congrArg Subtype.val h) i
      simpa [e, div_left_inj₀ hm'.ne'] using this
    choose z hz using (hmem x).1 hxL
    have hz0 (i : ι) : 0 < z i := by
      exact_mod_cast (hz i).symm ▸ mul_pos hm' (hxs i (Set.mem_univ _)).1
    have hzm (i : ι) : z i ≤ m := by
      have : (z i : ℝ) ≤ m := (hz i).le.trans
        (mul_le_of_le_one_right hm'.le (hxs i (Set.mem_univ _)).2)
      exact_mod_cast this
    refine ⟨fun i ↦ ⟨(z i - 1).toNat, by have := hz0 i; have := hzm i; lia⟩,
      Subtype.ext (funext fun i ↦ ?_)⟩
    have hcast : (((z i - 1).toNat : ℕ) : ℝ) + 1 = z i := by
      have := hz0 i
      exact_mod_cast (by lia : ((z i - 1).toNat : ℤ) + 1 = z i)
    change ((((z i - 1).toNat : ℕ) : ℝ) + 1) / m = x i
    rw [hcast, hz i, mul_div_cancel_left₀ _ hm'.ne']
  rw [← (Equiv.ofBijective e he).tsum_eq, tsum_fintype]
  rfl
