/-
Copyright (c) 2027 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The distance moved by a curve with a decreasing potential

Let `w` be a curve in a normed space and let `Ψ` be a function of time with `‖w'(t)‖ ≤ -Ψ'(t)`.
Then the distance between the endpoints of the curve is at most the decrease of `Ψ`. The main
example is a dissipative curve, where a nonnegative quantity `D` has the derivative `-‖w'‖²`. If
also `c D ≤ ‖w'‖²`, as for gradient flow under a Polyak–Łojasiewicz inequality, then
`Ψ = 2 √(D / c)` works. So the curve has finite length, also for an infinite time.

* `norm_sub_le_sub_of_hasDerivAt`: the distance is at most the decrease of `Ψ`.
* `sqrt_mul_norm_sub_le_of_dissipation`: `√c * ‖w b - w a‖ ≤ 2 * (√(D a) - √(D b))`.

The derivatives are only needed in the open interval.
-/

public section

open Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {w w' : ℝ → E} {a b : ℝ}

/-- **The distance moved by a curve is at most the decrease of a potential.** Let `w` and `Ψ` be
continuous on `[a, b]` and differentiable in `(a, b)` with `‖w' t‖ ≤ -Ψ' t`. Then
`‖w b - w a‖ ≤ Ψ a - Ψ b`. -/
theorem norm_sub_le_sub_of_hasDerivAt {Ψ Ψ' : ℝ → ℝ} (hab : a ≤ b) (hw : ContinuousOn w (Icc a b))
    (hΨ : ContinuousOn Ψ (Icc a b)) (hw' : ∀ t ∈ Ioo a b, HasDerivAt w (w' t) t)
    (hΨ' : ∀ t ∈ Ioo a b, HasDerivAt Ψ (Ψ' t) t) (h : ∀ t ∈ Ioo a b, ‖w' t‖ ≤ -Ψ' t) :
    ‖w b - w a‖ ≤ Ψ a - Ψ b := by
  obtain ⟨φ, hφ, hφe⟩ := exists_dual_vector'' ℝ (w b - w a)
  have hanti : AntitoneOn (fun t ↦ φ (w t) + Ψ t) (Icc a b) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc a b)
      ((φ.continuous.comp_continuousOn hw).add hΨ) (f' := fun t ↦ φ (w' t) + Ψ' t)
      (fun t ht ↦ ?_) fun t ht ↦ ?_
    all_goals rw [interior_Icc] at ht
    · exact ((φ.hasFDerivAt.comp_hasDerivAt t (hw' t ht)).add (hΨ' t ht)).hasDerivWithinAt
    · have h₁ : φ (w' t) ≤ 1 * ‖w' t‖ := (le_abs_self _).trans (φ.le_of_opNorm_le hφ _)
      linarith [h t ht]
  have hba := hanti (left_mem_Icc.2 hab) (right_mem_Icc.2 hab) hab
  simp only [map_sub, RCLike.ofReal_real_eq_id, id_eq] at hba hφe
  linarith

/-- The bound for a dissipative curve with `D > 0` in the open interval. -/
private theorem sqrt_mul_norm_sub_le_of_pos {D D' : ℝ → ℝ} {c : ℝ} (hab : a ≤ b)
    (hw : ContinuousOn w (Icc a b)) (hD : ContinuousOn D (Icc a b))
    (hw' : ∀ t ∈ Ioo a b, HasDerivAt w (w' t) t) (hD' : ∀ t ∈ Ioo a b, HasDerivAt D (D' t) t)
    (hdis : ∀ t ∈ Ioo a b, D' t ≤ -‖w' t‖ ^ 2) (hc : ∀ t ∈ Ioo a b, c * D t ≤ ‖w' t‖ ^ 2)
    (h0 : ∀ t ∈ Ioo a b, 0 < D t) : √c * ‖w b - w a‖ ≤ 2 * (√(D a) - √(D b)) := by
  have h := norm_sub_le_sub_of_hasDerivAt (w := fun t ↦ √c • w t) (Ψ := fun t ↦ 2 * √(D t))
    (Ψ' := fun t ↦ 2 * (D' t / (2 * √(D t)))) hab (hw.const_smul _) (hD.sqrt.const_mul 2)
    (fun t ht ↦ (hw' t ht).const_smul _)
    (fun t ht ↦ ((hD' t ht).sqrt (h0 t ht).ne').const_mul 2) fun t ht ↦ ?_
  · rwa [← smul_sub, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg c), ← mul_sub] at h
  have hD0 : 0 < √(D t) := Real.sqrt_pos.2 (h0 t ht)
  have hle : √c * √(D t) ≤ ‖w' t‖ := by
    rw [← Real.sqrt_mul' c (h0 t ht).le]
    exact Real.sqrt_le_iff.2 ⟨norm_nonneg _, hc t ht⟩
  have hd := hdis t ht
  calc ‖√c • w' t‖ = √c * ‖w' t‖ := by
        rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg c)]
    _ ≤ -D' t / √(D t) := by
        rw [le_div_iff₀ hD0]
        linarith [mul_le_mul_of_nonneg_right hle (norm_nonneg (w' t))]
    _ = -(2 * (D' t / (2 * √(D t)))) := by field_simp

/-- **The distance moved by a dissipative curve.** Let `D ≥ 0` be continuous on `[a, b]`, with
`D' t ≤ -‖w' t‖ ^ 2` and `c * D t ≤ ‖w' t‖ ^ 2` in `(a, b)`. Then
`√c * ‖w b - w a‖ ≤ 2 * (√(D a) - √(D b))`. -/
theorem sqrt_mul_norm_sub_le_of_dissipation {D D' : ℝ → ℝ} {c : ℝ} (hab : a ≤ b)
    (hw : ContinuousOn w (Icc a b)) (hD : ContinuousOn D (Icc a b))
    (hw' : ∀ t ∈ Ioo a b, HasDerivAt w (w' t) t) (hD' : ∀ t ∈ Ioo a b, HasDerivAt D (D' t) t)
    (hD0 : ∀ t ∈ Icc a b, 0 ≤ D t) (hdis : ∀ t ∈ Ioo a b, D' t ≤ -‖w' t‖ ^ 2)
    (hc : ∀ t ∈ Ioo a b, c * D t ≤ ‖w' t‖ ^ 2) :
    √c * ‖w b - w a‖ ≤ 2 * (√(D a) - √(D b)) := by
  have hpos {s : ℝ} (hs : s ∈ Icc a b) (h0 : ∀ t ∈ Ioo a s, 0 < D t) :
      √c * ‖w s - w a‖ ≤ 2 * (√(D a) - √(D s)) := by
    have hsub : Ioo a s ⊆ Ioo a b := Ioo_subset_Ioo_right hs.2
    have hsub' : Icc a s ⊆ Icc a b := Icc_subset_Icc_right hs.2
    exact sqrt_mul_norm_sub_le_of_pos hs.1 (hw.mono hsub') (hD.mono hsub')
      (fun t ht ↦ hw' t (hsub ht)) (fun t ht ↦ hD' t (hsub ht)) (fun t ht ↦ hdis t (hsub ht))
      (fun t ht ↦ hc t (hsub ht)) h0
  by_cases h0 : ∀ t ∈ Ioo a b, 0 < D t
  · exact hpos (right_mem_Icc.2 hab) h0
  push Not at h0
  obtain ⟨t₀, ht₀, hDt₀⟩ := h0
  have hanti : AntitoneOn D (Icc a b) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc a b) hD (f' := D') (fun t ht ↦ ?_)
      fun t ht ↦ ?_
    all_goals rw [interior_Icc] at ht
    · exact (hD' t ht).hasDerivWithinAt
    · exact (hdis t ht).trans (neg_nonpos.2 (sq_nonneg _))
  -- The first zero `s` of `D`. The curve is constant after `s`.
  obtain ⟨s, ⟨hs, hDs⟩, hleast⟩ :=
    (isCompact_Icc.of_isClosed_subset (hD.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic)
      inter_subset_left).exists_isLeast ⟨t₀, Ioo_subset_Icc_self ht₀, hDt₀⟩
  have hzero {t : ℝ} (ht : t ∈ Icc s b) : D t = 0 :=
    (((hanti hs ⟨hs.1.trans ht.1, ht.2⟩ ht.1).trans hDs).antisymm (hD0 t ⟨hs.1.trans ht.1, ht.2⟩))
  have hconst : ‖w b - w s‖ ≤ 0 - 0 := by
    refine norm_sub_le_sub_of_hasDerivAt (Ψ := fun _ ↦ 0) (Ψ' := fun _ ↦ 0) hs.2
      (hw.mono (Icc_subset_Icc_left hs.1)) continuousOn_const
      (fun t ht ↦ hw' t ⟨hs.1.trans_lt ht.1, ht.2⟩) (fun t _ ↦ hasDerivAt_const t 0) fun t ht ↦ ?_
    have htab : t ∈ Ioo a b := ⟨hs.1.trans_lt ht.1, ht.2⟩
    have hmin : IsLocalMin D t := by
      filter_upwards [Ioo_mem_nhds htab.1 htab.2] with u hu
      exact (hzero (Ioo_subset_Icc_self ht)).le.trans (hD0 u (Ioo_subset_Icc_self hu))
    have h := hdis t htab
    rw [hmin.hasDerivAt_eq_zero (hD' t htab)] at h
    nlinarith [norm_nonneg (w' t)]
  have hws : w b = w s := by simpa [sub_eq_zero] using hconst
  rw [hws, hzero (right_mem_Icc.2 hs.2), ← hzero (left_mem_Icc.2 hs.2)]
  exact hpos hs fun t ht ↦ lt_of_not_ge fun h ↦
    ht.2.not_ge (hleast ⟨⟨ht.1.le, ht.2.le.trans hs.2⟩, h⟩)
