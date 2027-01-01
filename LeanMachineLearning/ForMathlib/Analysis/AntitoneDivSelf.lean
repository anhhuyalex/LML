/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Topology.Order.OrderClosed
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Topology.Algebra.Field
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.LeftRightNhds

/-!
# Functions `ψ` with `ψ x / x` nonincreasing

Such functions grow at most linearly. Nonnegative concave functions on `[0, ∞)` are examples. They
bound the suprema of empirical processes over the elements of size at most `x`, and the solution of
`α r² = ψ r` is then the scale of the error.

* `AntitoneOn.map_le_div_mul_map`, `AntitoneOn.map_le_one_add_div_mul_map`: growth bounds.
* `AntitoneOn.map_add_le_of_div`, `AntitoneOn.comp_div`: subadditivity and composition.
* `AntitoneOn.continuousOn_of_div`: a nondecreasing `ψ` is continuous on `(0, ∞)`.
* `AntitoneOn.existsUnique_mul_sq_eq`: the equation `α r² = ψ r` has one solution in `(0, 1]`.
* `AntitoneOn.sq_le_of_sq_le_mul_add`: the solution of a perturbed equation.

## References

* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities*, Oxford University Press
  (2013), Exercises 13.41 and 13.42.
-/

public section

open Set Filter Topology

namespace AntitoneOn

section OrderedField

variable {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] {ψ ρ : 𝕜 → 𝕜}
  {r s u v a b c : 𝕜}

/-- If `ψ x / x` is nonincreasing, then `ψ s ≤ (s / r) ψ r` for `0 < r ≤ s`. -/
theorem map_le_div_mul_map (hψ : AntitoneOn (fun x ↦ ψ x / x) (Ioi 0)) (hr : 0 < r)
    (hrs : r ≤ s) : ψ s ≤ s / r * ψ r := by
  have hs := hr.trans_le hrs
  have h : ψ s / s ≤ ψ r / r := hψ hr hs hrs
  calc ψ s = s * (ψ s / s) := by field_simp
    _ ≤ s * (ψ r / r) := by gcongr
    _ = s / r * ψ r := by ring

/-- If moreover `ψ` is nondecreasing and `0 ≤ ψ 0`, then `ψ s ≤ (1 + s / r) ψ r` for all `s ≥ 0` and
`r > 0`: the function lies below an affine one that is twice as large at `r`. -/
theorem map_le_one_add_div_mul_map (hψ : AntitoneOn (fun x ↦ ψ x / x) (Ioi 0))
    (hmono : MonotoneOn ψ (Ici 0)) (h0 : 0 ≤ ψ 0) (hr : 0 < r) (hs : 0 ≤ s) :
    ψ s ≤ (1 + s / r) * ψ r := by
  have hψr : 0 ≤ ψ r := h0.trans (hmono self_mem_Ici hr.le hr.le)
  rcases le_total s r with h | h
  · have h1 := hmono hs hr.le h
    have h2 : 0 ≤ s / r * ψ r := by positivity
    linarith
  · linarith [hψ.map_le_div_mul_map hr h]

/-- If `ψ x / x` is nonincreasing and `0 ≤ ψ 0`, then `ψ` is subadditive on `[0, ∞)`. -/
theorem map_add_le_of_div (hψ : AntitoneOn (fun x ↦ ψ x / x) (Ioi 0)) (h0 : 0 ≤ ψ 0)
    (hu : 0 ≤ u) (hv : 0 ≤ v) : ψ (u + v) ≤ ψ u + ψ v := by
  rcases hu.eq_or_lt with rfl | hu
  · simpa using h0
  rcases hv.eq_or_lt with rfl | hv
  · simpa using h0
  have h1 : ψ (u + v) / (u + v) ≤ ψ u / u := hψ hu (add_pos hu hv) (by linarith)
  have h2 : ψ (u + v) / (u + v) ≤ ψ v / v := hψ hv (add_pos hu hv) (by linarith)
  calc ψ (u + v) = u * (ψ (u + v) / (u + v)) + v * (ψ (u + v) / (u + v)) := by field_simp
    _ ≤ u * (ψ u / u) + v * (ψ v / v) := by gcongr
    _ = ψ u + ψ v := by field_simp

/-- The condition that `ψ x / x` is nonincreasing is preserved by composition, for nonnegative
functions with a nondecreasing inner function. -/
theorem comp_div (hψ : AntitoneOn (fun x ↦ ψ x / x) (Ioi 0))
    (hρ : AntitoneOn (fun x ↦ ρ x / x) (Ioi 0)) (hmono : MonotoneOn ρ (Ioi 0))
    (hρ0 : ∀ x, 0 < x → 0 ≤ ρ x)
    (hψ0 : ∀ x, 0 ≤ x → 0 ≤ ψ x) : AntitoneOn (fun x ↦ ψ (ρ x) / x) (Ioi 0) := by
  intro r hr s hs hrs
  have hr' : 0 < r := hr
  have hs' : 0 < s := hs
  have hρs := hmono hr hs hrs
  have h1 := hρ.map_le_div_mul_map hr' hrs
  refine (div_le_div_iff₀ hs' hr').2 ?_
  rcases (hρ0 r hr').eq_or_lt with h | h
  · have h2 : ρ s = 0 := le_antisymm (by simpa [← h] using h1) (hρ0 s hs')
    simpa only [← h, h2] using mul_le_mul_of_nonneg_left hrs (hψ0 0 le_rfl)
  · have h3 : ρ s * r ≤ s * ρ r := by
      calc ρ s * r ≤ s / r * ρ r * r := by gcongr
        _ = s * ρ r := by field_simp
    have h4 := hψ0 _ h.le
    calc ψ (ρ s) * r ≤ ρ s / ρ r * ψ (ρ r) * r := by gcongr; exact hψ.map_le_div_mul_map h hρs
      _ = ρ s * r * (ψ (ρ r) / ρ r) := by ring
      _ ≤ s * ρ r * (ψ (ρ r) / ρ r) := by gcongr
      _ = ψ (ρ r) * s := by field_simp

/-- **A perturbed fixed point.** Let `ψ x / x` and `ρ x / x` be nonincreasing, with `ψ r ≤ r²` and
`ρ r ≤ r²`. If `u² ≤ a ψ(u) + b ρ(u) + c` with `a ≥ 1` and `b, c ≥ 0`, then
`u² ≤ (a + b)² r² + 2 c`. -/
theorem sq_le_of_sq_le_mul_add (hψ : AntitoneOn (fun x ↦ ψ x / x) (Ioi 0))
    (hρ : AntitoneOn (fun x ↦ ρ x / x) (Ioi 0)) (ha : 1 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hr : 0 < r) (hψr : ψ r ≤ r ^ 2) (hρr : ρ r ≤ r ^ 2) (hu : 0 ≤ u)
    (huv : u ^ 2 ≤ a * ψ u + b * ρ u + c) :
    u ^ 2 ≤ (a + b) ^ 2 * r ^ 2 + 2 * c := by
  rcases le_total u r with h | h
  · have h1 : u ^ 2 ≤ r ^ 2 := by gcongr
    have h2 : 1 * r ^ 2 ≤ (a + b) ^ 2 * r ^ 2 := by gcongr; nlinarith
    linarith
  · have hb' {f : 𝕜 → 𝕜} (hf : AntitoneOn (fun x ↦ f x / x) (Ioi 0)) (hfr : f r ≤ r ^ 2) :
        f u ≤ u * r := by
      calc f u ≤ u / r * f r := hf.map_le_div_mul_map hr h
        _ ≤ u / r * r ^ 2 := by gcongr
        _ = u * r := by field_simp
    have h1 : a * ψ u ≤ a * (u * r) := by gcongr; exact hb' hψ hψr
    have h2 : b * ρ u ≤ b * (u * r) := by gcongr; exact hb' hρ hρr
    nlinarith [sq_nonneg (u - (a + b) * r)]

end OrderedField

variable {ψ : ℝ → ℝ} {α : ℝ}

/-- A nondecreasing function `ψ` with `ψ x / x` nonincreasing is continuous on `(0, ∞)`. -/
theorem continuousOn_of_div (hψ : AntitoneOn (fun x ↦ ψ x / x) (Ioi 0))
    (hmono : MonotoneOn ψ (Ioi 0)) : ContinuousOn ψ (Ioi 0) := by
  intro x hx
  refine ContinuousAt.continuousWithinAt ?_
  have hx' : x ≠ 0 := ne_of_gt hx
  have hid : Tendsto (fun y : ℝ ↦ y / x * ψ x) (𝓝 x) (𝓝 (ψ x)) := by
    have : ContinuousAt (fun y : ℝ ↦ y / x * ψ x) x := by fun_prop
    simpa [ContinuousAt, hx'] using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun y ↦ min (ψ x) (y / x * ψ x))
    (h := fun y ↦ max (ψ x) (y / x * ψ x)) ?_ ?_ ?_ ?_
  · simpa using (tendsto_const_nhds (x := ψ x)).min hid
  · simpa using (tendsto_const_nhds (x := ψ x)).max hid
  · filter_upwards [isOpen_Ioi.mem_nhds hx] with y hy
    rcases le_total x y with h | h
    · exact min_le_of_left_le (hmono hx hy h)
    · refine min_le_of_right_le ?_
      have h1 := hψ.map_le_div_mul_map hy h
      calc y / x * ψ x ≤ y / x * (x / y * ψ y) := by gcongr; exact (div_pos hy hx).le
        _ = ψ y := by have hy' : y ≠ 0 := (show (0 : ℝ) < y from hy).ne'; field_simp
  · filter_upwards [isOpen_Ioi.mem_nhds hx] with y hy
    rcases le_total x y with h | h
    · exact le_max_of_le_right (hψ.map_le_div_mul_map hx h)
    · exact le_max_of_le_left (hmono hy hx h)

/-- If `ψ` is nondecreasing, `ψ x / x` is nonincreasing and `0 < ψ 1 ≤ α`, then the equation
`α r² = ψ r` has exactly one solution in `(0, 1]`. -/
theorem existsUnique_mul_sq_eq (hψ : AntitoneOn (fun x ↦ ψ x / x) (Ioi 0))
    (hmono : MonotoneOn ψ (Ioi 0)) (h1 : 0 < ψ 1) (hα : ψ 1 ≤ α) :
    ∃! r, r ∈ Ioc (0 : ℝ) 1 ∧ α * r ^ 2 = ψ r := by
  have hα0 := h1.trans_le hα
  have hlow {r : ℝ} (hr : r ∈ Ioc (0 : ℝ) 1) : ψ 1 * r ≤ ψ r := by
    have h := hψ.map_le_div_mul_map hr.1 hr.2
    have h2 := mul_le_mul_of_nonneg_right h hr.1.le
    have h3 : 1 / r * ψ r * r = ψ r := by have := hr.1.ne'; field_simp
    linarith
  have hδ0 : 0 < ψ 1 / α := div_pos h1 hα0
  have hδ1 : ψ 1 / α ≤ 1 := (div_le_one hα0).2 hα
  have hcont : ContinuousOn (fun r ↦ α * r ^ 2 - ψ r) (Icc (ψ 1 / α) 1) :=
    (by fun_prop : ContinuousOn (fun r : ℝ ↦ α * r ^ 2) _).sub
      ((hψ.continuousOn_of_div hmono).mono fun x hx ↦ hδ0.trans_le hx.1)
  have hmem : (0 : ℝ) ∈ Icc (α * (ψ 1 / α) ^ 2 - ψ (ψ 1 / α)) (α * 1 ^ 2 - ψ 1) := by
    refine ⟨?_, by linarith⟩
    have h := hlow ⟨hδ0, hδ1⟩
    have h2 : α * (ψ 1 / α) ^ 2 = ψ 1 * (ψ 1 / α) := by field_simp
    linarith
  obtain ⟨r, hr, hr0⟩ := intermediate_value_Icc hδ1 hcont hmem
  have hrpos := hδ0.trans_le hr.1
  have key {x y : ℝ} (hx : 0 < x) (hxy : x < y) (ex : α * x ^ 2 = ψ x)
      (ey : α * y ^ 2 = ψ y) : False := by
    have h : ψ y / y ≤ ψ x / x := hψ hx (hx.trans hxy) hxy.le
    have hy := hx.trans hxy
    have h2 : α * y ≤ α * x := by
      calc α * y = ψ y / y := by rw [← ey]; field_simp
        _ ≤ ψ x / x := h
        _ = α * x := by rw [← ex]; field_simp
    nlinarith
  refine ⟨r, ⟨⟨hrpos, hr.2⟩, by linarith⟩, fun s hs ↦ ?_⟩
  rcases lt_trichotomy s r with h | h | h
  · exact (key hs.1.1 h hs.2 (by linarith)).elim
  · exact h
  · exact (key hrpos h (by linarith) hs.2).elim

end AntitoneOn

/-- The condition `ρ r ≤ r²` in `AntitoneOn.sq_le_of_sq_le_mul_add` cannot be dropped. For
`ψ x = min x 1` and `ρ x = 5 + x` the number `1` solves `r² = ψ (ρ r)`, and `3` solves
`u² = ψ (ρ u) + ρ u`, but `3² > 2 (1² + 1²) 1²`. -/
theorem exists_sq_eq_and_mul_sq_lt_sq :
    ∃ ψ ρ : ℝ → ℝ, Monotone ψ ∧ AntitoneOn (fun x ↦ ψ x / x) (Ioi 0) ∧ 1 ≤ ψ 1 ∧ Monotone ρ ∧
      AntitoneOn (fun x ↦ ρ x / x) (Ioi 0) ∧ 1 ≤ ρ 1 ∧ (1 : ℝ) ^ 2 = ψ (ρ 1) ∧
      (3 : ℝ) ^ 2 = 1 * ψ (ρ 3) + 1 * ρ 3 + 0 ∧
      2 * ((1 : ℝ) ^ 2 + 1 ^ 2) * 1 ^ 2 + 2 * 0 < 3 ^ 2 := by
  refine ⟨fun x ↦ min x 1, fun x ↦ 5 + x, fun x y h ↦ min_le_min_right 1 h, ?_, by norm_num,
    fun x y h ↦ by simpa using h, ?_, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro x hx y hy hxy
    have hx' : 0 < x := hx
    have hy' : 0 < y := hy
    refine (div_le_div_iff₀ hy' hx').2 ?_
    rw [min_mul_of_nonneg _ _ hx'.le, min_mul_of_nonneg _ _ hy'.le]
    exact min_le_min (mul_comm y x).le (by linarith)
  · intro x hx y hy hxy
    have hx' : 0 < x := hx
    have hy' : 0 < y := hy
    refine (div_le_div_iff₀ hy' hx').2 ?_
    linarith
