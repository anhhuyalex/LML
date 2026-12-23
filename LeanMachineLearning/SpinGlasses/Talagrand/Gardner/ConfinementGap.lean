/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.HardConstraintConfinement
import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.HardConstraintExistence

public import LeanMachineLearning.SpinGlasses.Talagrand.Gardner.CriticalDensity

/-!
# The critical radius near the confinement of the sphere

For a load `α` below the critical density there is a confinement `κ` whose critical squared radius
is one. A slightly larger confinement gives a critical squared radius that is a little less than
one. This file states both facts uniformly for `α` in a compact interval: with one step `s > 0`,
the critical squared radius at `κ + s` is at most `1 - g` for a fixed `g > 0`, and at `κ + 3 s` it
is still at least `1 - η`.

The Gardner formula on the sphere uses this for the confinement `κ + 2 s`. Under the Gaussian
measure of this confinement, restricted by the constraints, the squared radius lies in a thin
shell inside the sphere, up to an exponentially small part.

## Main results

* `SpinGlasses.exists_confinement_critical_radius_gap`: the uniform statement.

## References

* M. Talagrand, *Mean Field Models for Spin Glasses*, Volume II, Springer, 2011, Section 8.4.
-/

public section

open MeasureTheory ProbabilityTheory Set

namespace SpinGlasses

/-- A selection of the critical points that depends continuously on the load and the confinement. -/
private theorem exists_critical_selection {α₀ τ : ℝ} (hτ : 0 ≤ τ) (hα2 : α₀ < 2) :
    ∃ p : ℝ → ℝ → ℝ × ℝ, (∀ α κ, 0 ≤ α → α < 2 → 0 < κ → 0 ≤ (p α κ).1 ∧ (p α κ).1 < (p α κ).2 ∧
      HasDerivWithinAt (fun q' => shcherbinaTirozziHardFunctional α κ 0 τ q' (p α κ).2) 0 (Ici 0)
        (p α κ).1 ∧
      HasDerivAt (fun ρ' => shcherbinaTirozziHardFunctional α κ 0 τ (p α κ).1 ρ') 0 (p α κ).2) ∧
      ∀ κ₁ c : ℝ, 0 ≤ c → c ≤ 1 → ContinuousOn (fun x : ℝ × ℝ => (p x.1 (x.2 + c)).2)
        (Icc 0 α₀ ×ˢ Icc (1 / 2) κ₁) := by
  have hex (α κ : ℝ) : ∃ p : ℝ × ℝ, 0 ≤ α → α < 2 → 0 < κ → 0 ≤ p.1 ∧ p.1 < p.2 ∧
      HasDerivWithinAt (fun q' => shcherbinaTirozziHardFunctional α κ 0 τ q' p.2) 0 (Ici 0) p.1 ∧
      HasDerivAt (fun ρ' => shcherbinaTirozziHardFunctional α κ 0 τ p.1 ρ') 0 p.2 := by
    by_cases h : 0 ≤ α ∧ α < 2 ∧ 0 < κ
    · obtain ⟨p, hp, -⟩ := existsUnique_shcherbinaTirozziHardFunctional_critical (h := 0)
        h.1 h.2.1 h.2.2 hτ
      exact ⟨p, fun _ _ _ => hp⟩
    · exact ⟨0, fun h1 h2 h3 => absurd ⟨h1, h2, h3⟩ h⟩
  choose p hp using hex
  refine ⟨p, hp, fun κ₁ c hc hc1 => ?_⟩
  refine (continuousOn_shcherbinaTirozziHardFunctional_critical_branch
    (s := Icc 0 α₀ ×ˢ Icc (1 / 2) κ₁) (α := fun x : ℝ × ℝ => x.1) (κ := fun x => x.2 + c)
    (h := fun _ => 0)
    (q := fun x => (p x.1 (x.2 + c)).1) (ρ := fun x => (p x.1 (x.2 + c)).2)
    (κ₀ := 1 / 2) (κ₁ := κ₁ + 1) (α₀ := α₀) (h₀ := 0) one_half_pos hα2 hτ
    continuousOn_fst (continuousOn_snd.add continuousOn_const) continuousOn_const
    (fun x hx => ⟨hx.1.1, hx.1.2, le_add_of_le_of_nonneg hx.2.1 hc, add_le_add hx.2.2 hc1,
      abs_zero.le⟩) fun x hx => hp _ _ hx.1.1 (hx.1.2.trans_lt hα2) ?_).snd
  linarith only [hx.2.1, hc]

/-- **A uniform gap of the critical radius.** Let `α₀` be less than the critical density of `τ ≥ 0`.
There is `κ₁` such that for every `η > 0` there are a step `0 < s ≤ min 1 η` and `g > 0` for which
every load `0 ≤ α ≤ α₀` has a confinement `1 / 2 ≤ κ ≤ κ₁` with critical squared radius one, and
critical points at `κ + s`, `κ + 2 s` and `κ + 3 s`, the first with squared radius at most `1 - g`,
the last with squared radius at least `1 - η`. -/
theorem exists_confinement_critical_radius_gap {α₀ τ : ℝ} (hτ : 0 ≤ τ)
    (hα₀ : α₀ < gardnerCriticalDensity τ) :
    ∃ κ₁ : ℝ, ∀ η > 0, ∃ s g : ℝ, 0 < s ∧ s ≤ min 1 η ∧ 0 < g ∧ ∀ α, 0 ≤ α → α ≤ α₀ →
      ∃ κ : ℝ, 1 / 2 ≤ κ ∧ κ ≤ κ₁ ∧ ∃ q ρ : ℕ → ℝ, ρ 0 = 1 ∧ ρ 1 ≤ 1 - g ∧ 1 - η ≤ ρ 3 ∧
        ∀ j : ℕ, 0 ≤ q j ∧ q j < ρ j ∧
          HasDerivWithinAt (fun q' => shcherbinaTirozziHardFunctional α (κ + j * s) 0 τ q' (ρ j)) 0
            (Ici 0) (q j) ∧
          HasDerivAt (fun ρ' => shcherbinaTirozziHardFunctional α (κ + j * s) 0 τ (q j) ρ') 0
            (ρ j) := by
  have hα2 : α₀ < 2 := hα₀.trans_le (gardnerCriticalDensity_le_two hτ)
  obtain ⟨p, hp, hcont⟩ := exists_critical_selection hτ hα2
  obtain ⟨κ₁, hcrit⟩ := exists_confinement_critical_of_lt_gardnerCriticalDensity hτ one_pos
    (by simpa using hα₀)
  refine ⟨κ₁, fun η hη => ?_⟩
  obtain ⟨δ, hδ, hclose⟩ := uniform_close_shcherbinaTirozziHardFunctional_critical
    (1 / 2) (κ₁ + 3) α₀ 0 τ η one_half_pos hα2 hτ hη
  set s : ℝ := min (min 1 η) (δ / 3) with hs
  have hs0 : 0 < s := by positivity
  have hs1 : s ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have hsδ : 3 * s ≤ δ := by linarith only [min_le_right (min 1 η) (δ / 3)]
  obtain ⟨g, hg, hgap⟩ := (isCompact_Icc.prod isCompact_Icc).exists_forall_le'
    ((hcont κ₁ 0 le_rfl zero_le_one).sub (hcont κ₁ s hs0.le hs1)) (a := 0) (fun x hx => by
      have hα := hx.1.1
      have hα' := hx.1.2.trans_lt hα2
      have hκ : 0 < x.2 := one_half_pos.trans_le hx.2.1
      obtain ⟨a1, a2, a3, a4⟩ := hp x.1 (x.2 + 0) hα hα' (by linarith only [hκ])
      obtain ⟨b1, b2, b3, b4⟩ := hp x.1 (x.2 + s) hα hα' (by linarith only [hκ, hs0])
      exact sub_pos.2 (shcherbinaTirozziHardFunctional_critical_radius_strictAnti hα hτ
        (by linarith only [hs0]) a1 a2 b1 b2 a3 a4 b3 b4))
  refine ⟨s, g, hs0, min_le_left _ _, hg, fun α hα hαα => ?_⟩
  obtain ⟨κ, q, hκ, hκ', hq, hq1, hcq, hcρ⟩ := hcrit α hα hαα
  rw [mul_one] at hκ
  have hα' := hαα.trans_lt hα2
  have hκ0 : 0 < κ := one_half_pos.trans_le hκ
  have hj (j : ℕ) : 0 < κ + j * s := by positivity
  have h0 : p α κ = (q, 1) := by
    refine (existsUnique_shcherbinaTirozziHardFunctional_critical hα hα' hκ0 hτ).unique
      (hp α κ hα hα' hκ0) ⟨hq, hq1, hcq, hcρ⟩
  refine ⟨κ, hκ, hκ', fun j => (p α (κ + j * s)).1, fun j => (p α (κ + j * s)).2, ?_, ?_, ?_,
    fun j => hp _ _ hα hα' (hj j)⟩
  · simp [h0]
  · have h1 : g ≤ (p α (κ + 0)).2 - (p α (κ + s)).2 := hgap (α, κ) ⟨⟨hα, hαα⟩, hκ, hκ'⟩
    rw [add_zero, h0] at h1
    simp only [Nat.cast_one, one_mul]
    linarith only [h1]
  · obtain ⟨b1, b2, b3, b4⟩ := hp α (κ + (3 : ℕ) * s) hα hα' (hj 3)
    push_cast at b1 b2 b3 b4 ⊢
    have h1 := (hclose α α κ (κ + 3 * s) 0 0 q 1 _ _ hα hαα hα hαα hκ (by linarith only [hκ'])
      (by linarith only [hκ, hs0]) (by linarith only [hκ', hs1]) abs_zero.le abs_zero.le
      (by simpa using hδ.le) (by
        rw [sub_add_cancel_left, abs_neg, abs_of_nonneg (by positivity)]; exact hsδ)
      (by simpa using hδ.le) hq hq1 hcq hcρ b1 b2 b3 b4).2
    linarith only [(abs_le.1 h1).2]

end SpinGlasses
