/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.TanhFixedPoint
public import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.TanhRootField
public import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.ReplicaSymmetricFreeEnergy

/-!
# The replica-symmetric solutions of the Hopfield model at all fields above a given one

If the load `α` is admissible at the field `h₁ ≥ 0`, it is admissible at every field `h ≥ h₁`,
because the root `m(h)` of `m = tanh (β m + h)` increases with `h`. So the solutions of the
replica-symmetric equations form a curve over `[h₁, ∞)`. Along this curve the replica-symmetric free
energy `J` has the derivative `μ`, and `J(h) - h → β (1 + α) / 2`. This gives `J` as an integral of
`1 - μ`.

## Main results

* `SpinGlasses.exists_const_hopfieldRS_field_curve`: the curve and the properties of `J`.
* `SpinGlasses.exists_const_hopfieldRSFreeEnergy_eq_integral`:
  `J(h₁) = h₁ + β (1 + α) / 2 + ∫_{h₁}^∞ (1 - μ(h)) dh`.

## References

* M. Talagrand, *Mean Field Models for Spin Glasses*, Volume II, Section 10.8.
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace SpinGlasses

/-- **The curve of replica-symmetric solutions over the fields `h ≥ h₁`.** Let `β > 1`, `h₁ ≥ 0` and
let `m₁` be the positive root of `m₁ = tanh (β m₁ + h₁)`. If the load `α` lies in the region (10.1)
at `m₁`, there are functions `m` and `x = (μ, q, r)` on `[h₁, ∞)` such that `m h` is the positive
root at the field `h` and `x h` is the only solution of the replica-symmetric equations near it. The
free energy `J(h)` of `x h` is continuous at `h₁`, has the derivative `μ(h)` at every `h > h₁`, and
`J(h) - h → β (1 + α) / 2`. The case `h₁ = 0` is included. -/
theorem exists_const_hopfieldRS_field_curve :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ {β h₁ m₁ α : ℝ}, 1 < β → 0 ≤ h₁ → 0 < m₁ → Real.tanh (β * m₁ + h₁) = m₁ →
      0 ≤ α → (β ≤ 2 ∧ α ≤ m₁ ^ 4 / L ∨ 2 ≤ β ∧ α ≤ 1 / (L * Real.log β)) →
      ∃ (m : ℝ → ℝ) (x : ℝ → ℝ × ℝ × ℝ), m h₁ = m₁ ∧
        (∀ h ∈ Ici h₁, m₁ ≤ m h ∧ Real.tanh (β * m h + h) = m h ∧
          IsHopfieldRSSolution α β β h (m h) (x h).1 (x h).2.1 (x h).2.2 ∧
          ∀ y : ℝ × ℝ × ℝ, IsHopfieldRSSolution α β β h (m h) y.1 y.2.1 y.2.2 → y = x h) ∧
        ContinuousWithinAt (fun h => hopfieldRSFreeEnergy α β β h (x h).1 (x h).2.1 (x h).2.2)
          (Ici h₁) h₁ ∧
        (∀ h ∈ Ioi h₁, HasDerivAt
          (fun h => hopfieldRSFreeEnergy α β β h (x h).1 (x h).2.1 (x h).2.2) (x h).1 h) ∧
        Tendsto (fun h => hopfieldRSFreeEnergy α β β h (x h).1 (x h).2.1 (x h).2.2 - h) atTop
          (𝓝 (β * (1 + α) / 2)) := by
  obtain ⟨Λ, hΛ, τ, hτ, H⟩ := exists_const_hopfieldRSMap_contraction
  refine ⟨Λ, hΛ, fun {β h₁ m₁ α} hβ hh₁ hm₁ hroot₁ hα hadm => ?_⟩
  have hβ0 : 0 < β := by linarith
  have hΛ0 : 0 < Λ := by linarith
  -- the root at each field
  have hexm (h : ℝ) : ∃ m : ℝ, h ∈ Ici h₁ → 0 < m ∧ Real.tanh (β * m + h) = m := by
    by_cases hh : h ∈ Ici h₁
    · obtain ⟨m, h1, -, h2⟩ := Real.exists_pos_tanh_mul_add_eq_self (β := β) (h := h) (by
        rcases (hh₁.trans hh).eq_or_lt with h0 | h0
        · exact Or.inr ⟨h0.symm, hβ⟩
        · exact Or.inl h0)
      exact ⟨m, fun _ => ⟨h1, h2⟩⟩
    · exact ⟨0, fun h => absurd h hh⟩
  choose m hm using hexm
  have hle (h : ℝ) (hh : h ∈ Ici h₁) := Real.root_le_root_of_field_le hh₁ hh hroot₁ (hm h hh).1
    (hm h hh).2
  have hm1 (h : ℝ) (hh : h ∈ Ici h₁) : m h ≤ 1 := (hm h hh).2 ▸ (Real.tanh_lt_one _).le
  -- the contraction at each field
  have hC (h : ℝ) (hh : h ∈ Ici h₁) : IsHopfieldRSContraction α β β h (m h) (τ β (m h)) := by
    refine (H β h (m h) hβ (hh₁.trans hh) (hm h hh).1 (hm h hh).2).2.2 α hα (hadm.imp_left
      fun h1 => ⟨h1.1, h1.2.trans ?_⟩) β ⟨hβ0.le, le_rfl⟩
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ hm₁.le (hle h hh) 4) hΛ0.le
  have hτ0 (h : ℝ) (hh : h ∈ Ici h₁) : 0 ≤ τ β (m h) :=
    le_trans (mul_nonneg (Real.sqrt_nonneg _) (hm h hh).1.le)
      (H β h (m h) hβ (hh₁.trans hh) (hm h hh).1 (hm h hh).2).1
  have hexx (h : ℝ) : ∃ x : ℝ × ℝ × ℝ, h ∈ Ici h₁ →
      IsHopfieldRSSolution α β β h (m h) x.1 x.2.1 x.2.2 ∧
        ∀ y : ℝ × ℝ × ℝ, IsHopfieldRSSolution α β β h (m h) y.1 y.2.1 y.2.2 → y = x := by
    by_cases hh : h ∈ Ici h₁
    · obtain ⟨x, h1, h2⟩ :=
        (hC h hh).existsUnique_isHopfieldRSSolution (hm h hh).1 (hm1 h hh) (hτ0 h hh)
      exact ⟨x, fun _ => ⟨h1, h2⟩⟩
    · exact ⟨0, fun h => absurd h hh⟩
  choose x hx using hexx
  have hderiv {h : ℝ} (hh : h ∈ Ici h₁) : HasDerivWithinAt
      (fun h => hopfieldRSFreeEnergy α β β h (x h).1 (x h).2.1 (x h).2.2) (x h).1 (Ici h₁) h := by
    have hmt : ContinuousWithinAt m (Ici h₁) h := Real.tendsto_root_field (Ici_subset_Ici.2 hh₁) hh
      (fun h hh => (hm h hh).1) fun h hh => (hm h hh).2
    exact (hasDerivWithinAt_hopfieldRSFreeEnergy (H := id) (b := fun _ => β) hα hβ
      (fun h hh => (hm h hh).1) hC (fun h hh => (hx h hh).1) hh hmt
      ((hτ β).continuousAt.comp_continuousWithinAt hmt) (hasDerivWithinAt_id h _)
      (hasDerivWithinAt_const h _ β)).congr_deriv (by simp)
  refine ⟨m, x, ?_, fun h hh => ⟨hle h hh, (hm h hh).2, hx h hh⟩,
    (hderiv self_mem_Ici).continuousWithinAt,
    fun h hh => (hderiv (Ioi_subset_Ici_self hh)).hasDerivAt (Ici_mem_nhds hh),
    tendsto_hopfieldRSFreeEnergy_sub_atTop hβ0.le (c := h₁) (fun h hh => (hx h hh).1)
      fun h hh => ⟨(hx h hh).1.variance_nonneg hα, ?_⟩⟩
  · exact le_antisymm (Real.root_le_root_of_field_le hh₁ le_rfl (hm h₁ self_mem_Ici).2 hm₁ hroot₁)
      (hle h₁ self_mem_Ici)
  · exact ((hC h hh).isFixedPt_of_isHopfieldRSSolution (hx h hh).1).1.2.2.trans
      (H β h (m h) hβ (hh₁.trans hh) (hm h hh).1 (hm h hh).2).2.1

/-- **The replica-symmetric free energy as an integral over the field.** For `β > 1`, `h₁ ≥ 0`,
the positive root `m₁` at `h₁` and a load in the region (10.1), let `m h` be the positive root at
the field `h` and let `(μ h, q h, r h)` solve the replica-symmetric equations near it. Then the free
energy at `h₁` is `h₁ + β (1 + α) / 2 + ∫_{h₁}^∞ (1 - μ(h)) dh`. -/
theorem exists_const_hopfieldRSFreeEnergy_eq_integral :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ {β h₁ α : ℝ} {m μ q r : ℝ → ℝ}, 1 < β → 0 ≤ h₁ → 0 ≤ α →
      (β ≤ 2 ∧ α ≤ m h₁ ^ 4 / L ∨ 2 ≤ β ∧ α ≤ 1 / (L * Real.log β)) →
      (∀ h ∈ Ici h₁, 0 < m h) → (∀ h ∈ Ici h₁, Real.tanh (β * m h + h) = m h) →
      (∀ h ∈ Ici h₁, IsHopfieldRSSolution α β β h (m h) (μ h) (q h) (r h)) →
      hopfieldRSFreeEnergy α β β h₁ (μ h₁) (q h₁) (r h₁) =
        h₁ + β * (1 + α) / 2 + ∫ h in Ioi h₁, (1 - μ h) := by
  obtain ⟨L, hL, H⟩ := exists_const_hopfieldRS_field_curve
  refine ⟨L, hL, fun {β h₁ α m μ q r} hβ hh₁ hα hadm hm hroot hS => ?_⟩
  obtain ⟨m', x, -, hx, hcont, hder, hlim⟩ :=
    H hβ hh₁ (hm h₁ self_mem_Ici) (hroot h₁ self_mem_Ici) hα hadm
  have heq (h : ℝ) (hh : h ∈ Ici h₁) : (μ h, q h, r h) = x h := by
    obtain ⟨h1, h2, -, h4⟩ := hx h hh
    have hm' : 0 < m' h := (hm h₁ self_mem_Ici).trans_le h1
    have : m' h = m h := le_antisymm
      (Real.root_le_root_of_field_le (hh₁.trans hh) le_rfl h2 (hm h hh) (hroot h hh))
      (Real.root_le_root_of_field_le (hh₁.trans hh) le_rfl (hroot h hh) hm' h2)
    exact h4 (μ h, q h, r h) (this ▸ hS h hh)
  have hle (h : ℝ) (hh : h ∈ Ici h₁) : (x h).1 ≤ 1 := by
    rw [← (hx h hh).2.2.1.magnetization_eq]
    refine (le_abs_self _).trans ?_
    simpa using MeasureTheory.norm_integral_le_of_norm_le_const
      (μ := ProbabilityTheory.gaussianReal 0 1) (C := 1)
      (f := fun z => Real.tanh (β * √(x h).2.2 * z + (β * (x h).1 + h)))
      (MeasureTheory.ae_of_all _ fun z => (Real.abs_tanh_lt_one _).le)
  have key := MeasureTheory.integral_Ioi_of_hasDerivAt_of_nonneg
    (g := fun h => h - hopfieldRSFreeEnergy α β β h (x h).1 (x h).2.1 (x h).2.2)
    (g' := fun h => 1 - (x h).1) (a := h₁) (l := -(β * (1 + α) / 2))
    (continuousWithinAt_id.sub hcont) (fun h hh => (hasDerivAt_id h).sub (hder h hh))
    (fun h hh => sub_nonneg.2 (hle h (Ioi_subset_Ici_self hh)))
    (hlim.neg.congr fun h => neg_sub _ _)
  have hint : ∫ h in Ioi h₁, (1 - μ h) = ∫ h in Ioi h₁, (1 - (x h).1) :=
    MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun h hh => by
      simp only [← heq h (Ioi_subset_Ici_self hh)]
  rw [hint, key]
  simp only [← heq h₁ self_mem_Ici]
  ring

end SpinGlasses
