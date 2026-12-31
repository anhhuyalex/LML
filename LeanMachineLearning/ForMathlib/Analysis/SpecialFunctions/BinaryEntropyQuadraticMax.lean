/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.BinaryEntropyTanh
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.TanhFixedPoint
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Analysis.Convex.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Maximizers of `β t² / 2 + h t + binEntropy ((1 + t) / 2)` on `[-1, 1]`

For real `β` and `h` let `φ t = β t² / 2 + h t + binEntropy ((1 + t) / 2)` (this is `log 2` plus
the Curie--Weiss objective `F_{β,h}` of Talagrand, Section 4.1; the statements are pure
one-variable calculus). The Legendre identity for the entropy gives
the *maximization form* of (A.26) and shows that every maximizer of `φ` on `[-1, 1]` solves the
fixed-point equation `t = tanh (β t + h)`:

* `Real.sq_add_mul_add_binEntropy_le`: for all `s`,
  `φ t ≤ log 2 + (log cosh (β s + h) - β s² / 2) + β (t - s)² / 2` on `[-1, 1]`, with equality at
  `t = tanh (β s + h)` (`Real.sq_add_mul_add_binEntropy_tanh`);
* `Real.tanh_mul_add_eq_of_isMaxOn`: for `β ≥ 0` a maximizer `t` satisfies
  `tanh (β t + h) = t`, and it maximizes `s ↦ log cosh (β s + h) - β s² / 2` over `ℝ`;
* `Real.isMaxOn_sq_add_binEntropy_iff_of_pos`: for `β ≥ 0`, `h > 0`, the unique maximizer
  is the positive root; `Real.isMaxOn_sq_add_binEntropy_iff_of_le_one` and
  `Real.isMaxOn_sq_add_binEntropy_iff_of_one_lt` are the cases `h = 0`, `β ≤ 1` and
  `h = 0`, `β > 1`;
* `Real.concaveOn_sq_add_binEntropy_of_le_one`: for `β ≤ 1`, `φ` is concave on `[-1, 1]` (its
  second derivative is `β - (1 - t²)⁻¹ ≤ 0`).
-/

@[expose] public section

open Set

namespace Real

/-- **Upper bound for the objective** (Talagrand, (A.26)): for `t ∈ [-1, 1]` and every `s`,
`φ t ≤ log 2 + (log cosh (β s + h) - β s² / 2) + β (t - s)² / 2`. -/
theorem sq_add_mul_add_binEntropy_le (β h s : ℝ) {t : ℝ} (ht : |t| ≤ 1) :
    β * t ^ 2 / 2 + h * t + Real.binEntropy ((1 + t) / 2) ≤
      Real.log 2 + (Real.log (Real.cosh (β * s + h)) - β * s ^ 2 / 2) + β * (t - s) ^ 2 / 2 := by
  have := Real.mul_sub_log_cosh_le_log_two_sub_binEntropy ht (β * s + h)
  nlinarith [this]

/-- Equality in `sq_add_mul_add_binEntropy_le` at `t = tanh (β s + h)`. -/
theorem sq_add_mul_add_binEntropy_tanh (β h s : ℝ) :
    β * Real.tanh (β * s + h) ^ 2 / 2 + h * Real.tanh (β * s + h) +
        Real.binEntropy ((1 + Real.tanh (β * s + h)) / 2) =
      Real.log 2 + (Real.log (Real.cosh (β * s + h)) - β * s ^ 2 / 2) +
        β * (Real.tanh (β * s + h) - s) ^ 2 / 2 := by
  have := Real.log_two_sub_binEntropy_tanh (β * s + h)
  have hB : Real.binEntropy ((1 + Real.tanh (β * s + h)) / 2) =
      Real.log 2 - ((β * s + h) * Real.tanh (β * s + h) -
        Real.log (Real.cosh (β * s + h))) := by linarith
  rw [hB]
  ring

/-- Reflection: `φ (-t) = φ t - 2 h t`. -/
theorem sq_add_mul_add_binEntropy_neg (β h t : ℝ) :
    β * (-t) ^ 2 / 2 + h * (-t) + Real.binEntropy ((1 + -t) / 2) =
      β * t ^ 2 / 2 + h * t + Real.binEntropy ((1 + t) / 2) - 2 * h * t := by
  have : (1 + -t) / 2 = 1 - (1 + t) / 2 := by ring
  rw [this, Real.binEntropy_one_sub]
  ring

/-- The objective `φ` is continuous. -/
theorem continuous_sq_add_binEntropy (β h : ℝ) :
    Continuous fun t : ℝ => β * t ^ 2 / 2 + h * t + Real.binEntropy ((1 + t) / 2) := by
  fun_prop

/-- A maximizer exists on `[-1, 1]`. -/
theorem exists_isMaxOn_sq_add_binEntropy (β h : ℝ) :
    ∃ t ∈ Icc (-1 : ℝ) 1,
      IsMaxOn (fun t : ℝ => β * t ^ 2 / 2 + h * t + Real.binEntropy ((1 + t) / 2))
        (Icc (-1 : ℝ) 1) t :=
  isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 (by norm_num))
    (continuous_sq_add_binEntropy β h).continuousOn

/-- **A maximizer is a critical point**, for every real `β`: if `t ∈ [-1, 1]` maximizes
`φ t = β t² / 2 + h t + binEntropy ((1 + t) / 2)` on `[-1, 1]`, then `t = tanh (β t + h)`.
The proof needs no derivative: along the segment from `t` to `tanh (β t + h)`, concavity of the
entropy makes `φ` increase at first order unless the two points agree. -/
theorem eq_tanh_of_isMaxOn_sq_add_binEntropy {β h t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1)
    (hmax : IsMaxOn (fun t : ℝ => β * t ^ 2 / 2 + h * t + Real.binEntropy ((1 + t) / 2))
      (Icc (-1 : ℝ) 1) t) :
    t = Real.tanh (β * t + h) := by
  set s : ℝ := Real.tanh (β * t + h) with hs
  have hs1 : s ∈ Icc (-1 : ℝ) 1 := by
    have := abs_le.1 (Real.abs_tanh_lt_one (β * t + h)).le
    exact ⟨this.1, this.2⟩
  set ψ : ℝ → ℝ := fun x => (β * t + h) * x + Real.binEntropy ((1 + x) / 2) with hψ
  set D : ℝ := ψ s - ψ t with hD
  -- the first-order gain `D` is bounded by every small multiple of `|β| (s - t)² / 2`
  have hsmall : ∀ l ∈ Ioo (0 : ℝ) 1, D ≤ l * (|β| * (s - t) ^ 2 / 2) := by
    intro l hl
    set x : ℝ := (1 - l) * t + l * s with hx
    have hxm : x ∈ Icc (-1 : ℝ) 1 :=
      convex_Icc (-1 : ℝ) 1 ht hs1 (by linarith [hl.2]) hl.1.le (by ring)
    have hconc : (1 - l) * Real.binEntropy ((1 + t) / 2) +
        l * Real.binEntropy ((1 + s) / 2) ≤ Real.binEntropy ((1 + x) / 2) := by
      have h0 : ∀ y ∈ Icc (-1 : ℝ) 1, (1 + y) / 2 ∈ Icc (0 : ℝ) 1 := fun y hy =>
        ⟨by linarith [hy.1], by linarith [hy.2]⟩
      have := Real.strictConcave_binEntropy.concaveOn.2 (h0 t ht) (h0 s hs1)
        (show 0 ≤ 1 - l by linarith [hl.2]) hl.1.le (by ring)
      simp only [smul_eq_mul] at this
      refine this.trans_eq (congrArg _ ?_)
      rw [hx]
      ring
    have hle := isMaxOn_iff.1 hmax x hxm
    have hxt : x - t = l * (s - t) := by rw [hx]; ring
    have hquad : β * x ^ 2 / 2 + h * x =
        β * t ^ 2 / 2 + h * t + (β * t + h) * (x - t) + β * (x - t) ^ 2 / 2 := by ring
    rw [hquad, hxt] at hle
    have hlD : l * D ≤ l * (l * (-β * (s - t) ^ 2 / 2)) := by
      simp only [hD, hψ]
      nlinarith
    refine (le_of_mul_le_mul_left hlD hl.1).trans (mul_le_mul_of_nonneg_left ?_ hl.1.le)
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (neg_le_abs β) (sq_nonneg _)) zero_le_two
  have hD0 : D ≤ 0 := by
    have hlim : Filter.Tendsto (fun l : ℝ => l * (|β| * (s - t) ^ 2 / 2))
        (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
      have := (Filter.tendsto_id (x := nhds (0 : ℝ))).mul_const (|β| * (s - t) ^ 2 / 2)
      rw [zero_mul] at this
      exact this.mono_left nhdsWithin_le_nhds
    exact ge_of_tendsto hlim (Filter.mem_of_superset (Ioo_mem_nhdsGT one_pos) hsmall)
  -- `tanh` is the only maximizer of the linear-plus-entropy functional `ψ`
  refine Real.eq_tanh_of_mul_sub_log_cosh_eq (abs_le.2 ⟨ht.1, ht.2⟩) (le_antisymm ?_ ?_)
  · have := Real.mul_sub_log_cosh_le_log_two_sub_binEntropy (abs_le.2 ⟨ht.1, ht.2⟩) (β * t + h)
    linarith
  · have h1 := Real.log_two_sub_binEntropy_tanh (β * t + h)
    rw [← hs] at h1
    simp only [hD, hψ] at hD0
    linarith

/-- **Maximizers solve the fixed-point equation** (Talagrand, Section 4.1, (4.8), (4.9)). For
`β ≥ 0`, if `t ∈ [-1, 1]` maximizes `φ` on `[-1, 1]`, then `tanh (β t + h) = t`, the maximum is
`log 2 + (log cosh (β t + h) - β t² / 2)`, and `t` maximizes
`s ↦ log cosh (β s + h) - β s² / 2` on all of `ℝ` (the maximization form of (A.26)). -/
theorem tanh_mul_add_eq_of_isMaxOn {β h t : ℝ} (hβ : 0 ≤ β) (ht : t ∈ Icc (-1 : ℝ) 1)
    (hmax : IsMaxOn (fun t : ℝ => β * t ^ 2 / 2 + h * t + Real.binEntropy ((1 + t) / 2))
      (Icc (-1 : ℝ) 1) t) :
    Real.tanh (β * t + h) = t ∧
      β * t ^ 2 / 2 + h * t + Real.binEntropy ((1 + t) / 2) =
        Real.log 2 + (Real.log (Real.cosh (β * t + h)) - β * t ^ 2 / 2) ∧
      IsMaxOn (fun s : ℝ => Real.log (Real.cosh (β * s + h)) - β * s ^ 2 / 2) univ t := by
  have hmem : ∀ s : ℝ, Real.tanh (β * s + h) ∈ Icc (-1 : ℝ) 1 := fun s =>
    abs_le.1 (Real.abs_tanh_lt_one _).le |> fun h => ⟨h.1, h.2⟩
  have hle : ∀ s : ℝ, Real.log 2 + (Real.log (Real.cosh (β * s + h)) - β * s ^ 2 / 2) ≤
      β * Real.tanh (β * s + h) ^ 2 / 2 + h * Real.tanh (β * s + h) +
        Real.binEntropy ((1 + Real.tanh (β * s + h)) / 2) := fun s => by
    rw [sq_add_mul_add_binEntropy_tanh]
    have : 0 ≤ β * (Real.tanh (β * s + h) - s) ^ 2 / 2 := by positivity
    linarith
  have hupper := sq_add_mul_add_binEntropy_le β h t (abs_le.2 ⟨ht.1, ht.2⟩)
  have hu : β * Real.tanh (β * t + h) ^ 2 / 2 + h * Real.tanh (β * t + h) +
      Real.binEntropy ((1 + Real.tanh (β * t + h)) / 2) ≤
      β * t ^ 2 / 2 + h * t + Real.binEntropy ((1 + t) / 2) := hmax (hmem t)
  have hval : β * t ^ 2 / 2 + h * t + Real.binEntropy ((1 + t) / 2) =
      Real.log 2 + (Real.log (Real.cosh (β * t + h)) - β * t ^ 2 / 2) := by
    have := hle t
    linarith
  refine ⟨(eq_tanh_of_isMaxOn_sq_add_binEntropy ht hmax).symm, hval, isMaxOn_iff.2 fun s _ => ?_⟩
  · have := (hle s).trans (hmax (hmem s))
    simp only at this ⊢
    linarith

/-- For `β > 1` the function `s ↦ log cosh (β s) - β s² / 2` takes a positive value, so `0` is not
a maximizer of it. -/
theorem exists_pos_log_cosh_mul_sub_sq {β : ℝ} (hβ : 1 < β) :
    ∃ s : ℝ, 0 < Real.log (Real.cosh (β * s)) - β * s ^ 2 / 2 := by
  have hβ0 : 0 < β := by linarith
  refine ⟨√(β - 1) / β, ?_⟩
  have hx : β * (√(β - 1) / β) = √(β - 1) := mul_div_cancel₀ _ hβ0.ne'
  have hx2 : (β * (√(β - 1) / β)) ^ 2 = β - 1 := by
    rw [hx, Real.sq_sqrt (by linarith)]
  have hcosh : (β + 1) / 2 ≤ Real.cosh (β * (√(β - 1) / β)) := by
    have := Real.one_add_sq_div_two_le_cosh (β * (√(β - 1) / β))
    rw [hx2] at this
    linarith
  have hlog := Real.one_sub_inv_le_log_of_pos (show 0 < (β + 1) / 2 by linarith)
  have h1 : Real.log ((β + 1) / 2) ≤ Real.log (Real.cosh (β * (√(β - 1) / β))) :=
    Real.log_le_log (by linarith) hcosh
  have h2 : β * (√(β - 1) / β) ^ 2 / 2 = (β - 1) / (2 * β) := by
    have : β * (√(β - 1) / β) ^ 2 = (β * (√(β - 1) / β)) ^ 2 / β := by
      field_simp
    rw [this, hx2]
    field_simp
  have h3 : 1 - ((β + 1) / 2)⁻¹ = (β - 1) / (β + 1) := by field_simp; ring
  have h4 : (β - 1) / (2 * β) < (β - 1) / (β + 1) :=
    div_lt_div_of_pos_left (by linarith) (by linarith) (by linarith)
  linarith

/-- **The unique maximizer for `h > 0`** (Talagrand, Section 4.1, (4.9), (4.16)): for `β ≥ 0`,
`h > 0` and a positive root `m = tanh (β m + h)`, a point `t ∈ [-1, 1]` maximizes
`φ t = β t² / 2 + h t + binEntropy ((1 + t) / 2)` on `[-1, 1]` exactly when `t = m`. -/
theorem isMaxOn_sq_add_binEntropy_iff_of_pos {β h m t : ℝ} (hβ : 0 ≤ β) (hh : 0 < h)
    (hm : 0 < m) (hroot : Real.tanh (β * m + h) = m) (ht : t ∈ Icc (-1 : ℝ) 1) :
    IsMaxOn (fun t : ℝ => β * t ^ 2 / 2 + h * t + Real.binEntropy ((1 + t) / 2))
      (Icc (-1 : ℝ) 1) t ↔ t = m := by
  have hfwd : ∀ t ∈ Icc (-1 : ℝ) 1,
      IsMaxOn (fun t : ℝ => β * t ^ 2 / 2 + h * t + Real.binEntropy ((1 + t) / 2))
        (Icc (-1 : ℝ) 1) t → t = m := by
    intro t ht hmax
    have hr := (tanh_mul_add_eq_of_isMaxOn hβ ht hmax).1
    rcases lt_trichotomy t 0 with h0 | h0 | h0
    · exfalso
      have h1 := isMaxOn_iff.1 hmax (-t)
        (show -t ∈ Icc (-1 : ℝ) 1 from ⟨by linarith [ht.2], by linarith [ht.1]⟩)
      rw [sq_add_mul_add_binEntropy_neg] at h1
      nlinarith
    · exfalso
      rw [h0, mul_zero, zero_add] at hr
      have := Real.tanh_strictMono hh
      rw [Real.tanh_zero] at this
      linarith
    · exact Real.eq_of_tanh_mul_add_eq_self_of_pos hh.le hm hroot h0 hr
  refine ⟨hfwd t ht, fun htm => ?_⟩
  obtain ⟨t₀, ht₀, hmax⟩ := exists_isMaxOn_sq_add_binEntropy β h
  rw [htm, ← hfwd t₀ ht₀ hmax]
  exact hmax

/-- **Maximizer without field, `β ≤ 1`** (Talagrand, Section 4.1, after (4.9)): for `0 ≤ β ≤ 1`
the only maximizer of `φ t = β t² / 2 + binEntropy ((1 + t) / 2)` on `[-1, 1]` is `0`. -/
theorem isMaxOn_sq_add_binEntropy_iff_of_le_one {β t : ℝ} (hβ : 0 ≤ β) (hβ1 : β ≤ 1)
    (ht : t ∈ Icc (-1 : ℝ) 1) :
    IsMaxOn (fun t : ℝ => β * t ^ 2 / 2 + 0 * t + Real.binEntropy ((1 + t) / 2))
      (Icc (-1 : ℝ) 1) t ↔ t = 0 := by
  have hfwd : ∀ t ∈ Icc (-1 : ℝ) 1,
      IsMaxOn (fun t : ℝ => β * t ^ 2 / 2 + 0 * t + Real.binEntropy ((1 + t) / 2))
        (Icc (-1 : ℝ) 1) t → t = 0 := fun t ht hmax => by
    have := (tanh_mul_add_eq_of_isMaxOn hβ ht hmax).1
    rw [add_zero] at this
    exact Real.eq_zero_of_tanh_mul_eq_self_of_le_one hβ1 this
  refine ⟨hfwd t ht, fun ht0 => ?_⟩
  obtain ⟨t₀, ht₀, hmax⟩ := exists_isMaxOn_sq_add_binEntropy β 0
  rw [ht0.trans (hfwd t₀ ht₀ hmax).symm]
  exact hmax

/-- **Maximizers without field, `β > 1`** (Talagrand, Section 4.1, (4.9)): for `β > 1` and a
positive root `m = tanh (β m)`, a point of `[-1, 1]` maximizes
`φ t = β t² / 2 + binEntropy ((1 + t) / 2)` exactly when it is `m` or `-m`. -/
theorem isMaxOn_sq_add_binEntropy_iff_of_one_lt {β m t : ℝ} (hβ : 1 < β) (hm : 0 < m)
    (hroot : Real.tanh (β * m) = m) (ht : t ∈ Icc (-1 : ℝ) 1) :
    IsMaxOn (fun t : ℝ => β * t ^ 2 / 2 + 0 * t + Real.binEntropy ((1 + t) / 2))
      (Icc (-1 : ℝ) 1) t ↔ t = m ∨ t = -m := by
  have hβ0 : 0 < β := by linarith
  have hfwd : ∀ t ∈ Icc (-1 : ℝ) 1,
      IsMaxOn (fun t : ℝ => β * t ^ 2 / 2 + 0 * t + Real.binEntropy ((1 + t) / 2))
        (Icc (-1 : ℝ) 1) t → t = m ∨ t = -m := fun t ht hmax => by
    obtain ⟨hr, -, hψ⟩ := tanh_mul_add_eq_of_isMaxOn hβ0.le ht hmax
    rw [add_zero] at hr
    rcases Real.eq_neg_or_eq_zero_or_eq_of_tanh_mul_eq_self hm hroot hr with h | h | h
    · exact Or.inr h
    · exfalso
      obtain ⟨s, hs⟩ := exists_pos_log_cosh_mul_sub_sq hβ
      have := isMaxOn_iff.1 hψ s (mem_univ s)
      simp only [h, mul_zero, add_zero, Real.cosh_zero, Real.log_one, ne_eq,
        OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, sub_zero] at this
      linarith
    · exact Or.inl h
  have hsymm : ∀ x : ℝ, β * (-x) ^ 2 / 2 + 0 * (-x) + Real.binEntropy ((1 + -x) / 2) =
      β * x ^ 2 / 2 + 0 * x + Real.binEntropy ((1 + x) / 2) := fun x => by
    rw [sq_add_mul_add_binEntropy_neg]; ring
  refine ⟨hfwd t ht, fun htm => ?_⟩
  obtain ⟨t₀, ht₀, hmax⟩ := exists_isMaxOn_sq_add_binEntropy β 0
  have hval : β * t ^ 2 / 2 + 0 * t + Real.binEntropy ((1 + t) / 2) =
      β * t₀ ^ 2 / 2 + 0 * t₀ + Real.binEntropy ((1 + t₀) / 2) := by
    rcases hfwd t₀ ht₀ hmax with h0 | h0 <;> rcases htm with h1 | h1 <;> rw [h0, h1]
    · exact hsymm m
    · exact (hsymm m).symm
  exact isMaxOn_iff.2 fun x hx => (isMaxOn_iff.1 hmax x hx).trans_eq hval.symm

/-- Reflection of the field: if `u` maximizes `φ` at the field `h`, then `-u` maximizes it at the
field `-h`. -/
private theorem isMaxOn_sq_add_binEntropy_neg {β h u : ℝ}
    (hu : IsMaxOn (fun t : ℝ => β * t ^ 2 / 2 + h * t + Real.binEntropy ((1 + t) / 2))
      (Icc (-1 : ℝ) 1) u) :
    IsMaxOn (fun t : ℝ => β * t ^ 2 / 2 + -h * t + Real.binEntropy ((1 + t) / 2))
      (Icc (-1 : ℝ) 1) (-u) := fun s hs => by
  have key (x : ℝ) : β * x ^ 2 / 2 + -h * x + Real.binEntropy ((1 + x) / 2) =
      β * (-x) ^ 2 / 2 + h * (-x) + Real.binEntropy ((1 + -x) / 2) := by
    rw [sq_add_mul_add_binEntropy_neg]
    ring
  simp only [Set.mem_ofPred_eq, key, neg_neg]
  exact hu ⟨neg_le_neg hs.2, neg_le.1 hs.1⟩

/-- At a positive field the maximizer of `φ` is unique. -/
private theorem eq_of_isMaxOn_sq_add_binEntropy_of_pos {β h u v : ℝ} (hβ : 0 ≤ β) (hh : 0 < h)
    (hu : u ∈ Icc (-1 : ℝ) 1) (hv : v ∈ Icc (-1 : ℝ) 1)
    (hmu : IsMaxOn (fun t : ℝ => β * t ^ 2 / 2 + h * t + Real.binEntropy ((1 + t) / 2))
      (Icc (-1 : ℝ) 1) u)
    (hmv : IsMaxOn (fun t : ℝ => β * t ^ 2 / 2 + h * t + Real.binEntropy ((1 + t) / 2))
      (Icc (-1 : ℝ) 1) v) : v = u := by
  have hroot := (tanh_mul_add_eq_of_isMaxOn hβ hu hmu).1
  have hsym : β * (-u) ^ 2 / 2 + h * (-u) + Real.binEntropy ((1 + -u) / 2) ≤
      β * u ^ 2 / 2 + h * u + Real.binEntropy ((1 + u) / 2) :=
    hmu ⟨neg_le_neg hu.2, neg_le.1 hu.1⟩
  rw [sq_add_mul_add_binEntropy_neg] at hsym
  have hu0 : 0 ≤ u := nonneg_of_mul_nonneg_right (by linarith) hh
  have hne : u ≠ 0 := fun h0 => by
    rw [h0, mul_zero, zero_add] at hroot
    exact hh.ne' (Real.tanh_injective (hroot.trans Real.tanh_zero.symm))
  exact (isMaxOn_sq_add_binEntropy_iff_of_pos hβ hh (hu0.lt_of_ne' hne) hroot hv).1 hmv

/-- For `β ≥ 0` the maximizer of `φ` is unique up to the symmetry at zero field: two maximizers
are equal, or `h = 0` and they are opposite. -/
theorem eq_or_eq_neg_of_isMaxOn_sq_add_binEntropy {β h t₁ t₂ : ℝ} (hβ : 0 ≤ β)
    (ht₁ : t₁ ∈ Icc (-1 : ℝ) 1) (ht₂ : t₂ ∈ Icc (-1 : ℝ) 1)
    (h₁ : IsMaxOn (fun t : ℝ => β * t ^ 2 / 2 + h * t + Real.binEntropy ((1 + t) / 2))
      (Icc (-1 : ℝ) 1) t₁)
    (h₂ : IsMaxOn (fun t : ℝ => β * t ^ 2 / 2 + h * t + Real.binEntropy ((1 + t) / 2))
      (Icc (-1 : ℝ) 1) t₂) :
    t₂ = t₁ ∨ h = 0 ∧ t₂ = -t₁ := by
  rcases lt_trichotomy h 0 with hh | rfl | hh
  · -- negative field: reflect `t ↦ -t`
    exact .inl (neg_injective (eq_of_isMaxOn_sq_add_binEntropy_of_pos hβ (neg_pos.2 hh)
      ⟨neg_le_neg ht₁.2, neg_le.1 ht₁.1⟩ ⟨neg_le_neg ht₂.2, neg_le.1 ht₂.1⟩
      (isMaxOn_sq_add_binEntropy_neg h₁) (isMaxOn_sq_add_binEntropy_neg h₂)))
  · -- zero field: the objective is even, and `|t|` is the same for all maximizers
    have habs : ∀ u ∈ Icc (-1 : ℝ) 1, IsMaxOn (fun t : ℝ => β * t ^ 2 / 2 + 0 * t +
          Real.binEntropy ((1 + t) / 2)) (Icc (-1 : ℝ) 1) u →
        |u| ∈ Icc (-1 : ℝ) 1 ∧ IsMaxOn (fun t : ℝ => β * t ^ 2 / 2 + 0 * t +
          Real.binEntropy ((1 + t) / 2)) (Icc (-1 : ℝ) 1) |u| := fun u hu hmu => by
      rcases abs_choice u with h | h <;> rw [h]
      · exact ⟨hu, hmu⟩
      · exact ⟨⟨neg_le_neg hu.2, neg_le.1 hu.1⟩,
          by simpa only [neg_zero] using isMaxOn_sq_add_binEntropy_neg hmu⟩
    have hkey : ∀ a b : ℝ, a ∈ Icc (-1 : ℝ) 1 → b ∈ Icc (-1 : ℝ) 1 → 0 ≤ a → 0 < b →
        IsMaxOn (fun t : ℝ => β * t ^ 2 / 2 + 0 * t + Real.binEntropy ((1 + t) / 2))
          (Icc (-1 : ℝ) 1) a →
        IsMaxOn (fun t : ℝ => β * t ^ 2 / 2 + 0 * t + Real.binEntropy ((1 + t) / 2))
          (Icc (-1 : ℝ) 1) b → a = b := fun a b ha hb ha0 hb0 hma hmb => by
      have hroot := (tanh_mul_add_eq_of_isMaxOn hβ hb hmb).1
      rw [add_zero] at hroot
      have hβ1 : 1 < β := by
        by_contra hle
        exact hb0.ne' ((isMaxOn_sq_add_binEntropy_iff_of_le_one hβ (not_lt.1 hle) hb).1 hmb)
      rcases (isMaxOn_sq_add_binEntropy_iff_of_one_lt hβ1 hb0 hroot ha).1 hma with h | h
      exacts [h, absurd ha0 (not_le.2 (h ▸ neg_neg_of_pos hb0))]
    obtain ⟨ha, hma⟩ := habs t₁ ht₁ h₁
    obtain ⟨hb, hmb⟩ := habs t₂ ht₂ h₂
    have heq : |t₂| = |t₁| := by
      rcases (abs_nonneg t₂).eq_or_lt with h20 | h20
      · rcases (abs_nonneg t₁).eq_or_lt with h10 | h10
        · rw [← h10, ← h20]
        · exact hkey _ _ hb ha (abs_nonneg _) h10 hmb hma
      · exact (hkey _ _ ha hb (abs_nonneg _) h20 hma hmb).symm
    exact (abs_eq_abs.1 heq).imp id fun h => ⟨rfl, h⟩
  · exact .inl (eq_of_isMaxOn_sq_add_binEntropy_of_pos hβ hh ht₁ ht₂ h₁ h₂)

/-- For `β ≤ 1`, `t ↦ β t² / 2 + h t + binEntropy ((1 + t) / 2)` has second derivative
`β - (1 - t²)⁻¹ ≤ 0` on `(-1, 1)`, hence is concave on `[-1, 1]`. -/
theorem concaveOn_sq_add_binEntropy_of_le_one {β h : ℝ} (hβ : β ≤ 1) :
    ConcaveOn ℝ (Icc (-1 : ℝ) 1)
      (fun t : ℝ => β * t ^ 2 / 2 + h * t + Real.binEntropy ((1 + t) / 2)) := by
  let φ : ℝ → ℝ := fun t => β * t ^ 2 / 2 + h * t + Real.binEntropy ((1 + t) / 2)
  let φ' : ℝ → ℝ := fun t => β * t + h + (Real.log (1 - t) - Real.log (1 + t)) / 2
  let φ'' : ℝ → ℝ := fun t => β - (1 - t ^ 2)⁻¹
  refine concaveOn_of_hasDerivWithinAt2_nonpos (convex_Icc (-1 : ℝ) 1)
    (continuous_sq_add_binEntropy β h).continuousOn (f' := φ') (f'' := φ'') ?_ ?_ ?_
  · intro t ht
    rw [interior_Icc] at ht
    have h1m : 0 < 1 - t := sub_pos.2 ht.2
    have h1p : 0 < 1 + t := by linarith [ht.1]
    have hp0 : (1 + t) / 2 ≠ 0 := by linarith
    have hp1 : (1 + t) / 2 ≠ 1 := by linarith
    have hquad : HasDerivAt (fun x : ℝ => β * x ^ 2 / 2 + h * x) (β * t + h) t := by
      convert (((hasDerivAt_pow 2 t).const_mul β).div_const 2).add
        ((hasDerivAt_id' t).const_mul h) using 1
      ring
    have hent : HasDerivAt (fun x : ℝ => Real.binEntropy ((1 + x) / 2))
        ((Real.log (1 - t) - Real.log (1 + t)) / 2) t := by
      have hc := (Real.hasDerivAt_binEntropy hp0 hp1).comp t
        (((hasDerivAt_id' t).const_add 1).div_const 2)
      refine hc.congr_deriv ?_
      have hsub_eq : 1 - (1 + t) / 2 = (1 - t) / 2 := by ring
      rw [hsub_eq, Real.log_div h1m.ne' two_ne_zero, Real.log_div h1p.ne' two_ne_zero]
      ring
    exact (hquad.add hent).hasDerivWithinAt
  · intro t ht
    rw [interior_Icc] at ht
    have h1m : 0 < 1 - t := sub_pos.2 ht.2
    have h1p : 0 < 1 + t := by linarith [ht.1]
    have h1t2 : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
    have hlin : HasDerivAt (fun x : ℝ => β * x + h) β t := by
      convert ((hasDerivAt_id' t).const_mul β).add_const h using 1
      ring
    have hm : HasDerivAt (fun x : ℝ => Real.log (1 - x)) (-(1 - t)⁻¹) t := by
      convert ((hasDerivAt_id' t).const_sub 1).log h1m.ne' using 1
      ring
    have hp : HasDerivAt (fun x : ℝ => Real.log (1 + x)) (1 + t)⁻¹ t := by
      convert ((hasDerivAt_id' t).const_add 1).log h1p.ne' using 1
      ring
    have hdiff : HasDerivAt (fun x : ℝ => (Real.log (1 - x) - Real.log (1 + x)) / 2)
        (-(1 - t ^ 2)⁻¹) t := by
      refine ((hm.sub hp).div_const 2).congr_deriv ?_
      field_simp [h1m.ne', h1p.ne', h1t2.ne']
      ring
    exact (hlin.add hdiff).hasDerivWithinAt
  · intro t ht
    rw [interior_Icc] at ht
    have h1t2 : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
    have hinv : 1 ≤ (1 - t ^ 2)⁻¹ := (one_le_inv₀ h1t2).2 (by linarith [sq_nonneg t])
    dsimp only [φ'']
    linarith

end Real
