/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.RSFreeEnergyEnvelope
public import Mathlib.Analysis.Calculus.FDeriv.Extend

/-!
# The Shcherbina--Tirozzi model: the boundary `q = 0` of the replica-symmetric equations

Talagrand, *Spin Glasses*, Vol. I, Theorem 3.3.1 asserts uniqueness of the solutions of
`∂F/∂q = 0 = ∂F/∂ρ` with `0 ≤ q < ρ`, for the hard-constraint functional `F` of Eq. (3.121).
`HardConstraintUniqueness.lean` treats `0 < q`. This file computes the partial derivative of `F`
in `q`, including the one-sided derivative at `q = 0`, and deduces uniqueness on the whole domain.

Throughout, `mills v = p v / ℙ (ξ ≥ v)` is the inverse Mills ratio.

## Main declarations

* `SpinGlasses.hasDerivWithinAt_shcherbinaTirozziHardFunctional_overlap`: for `0 ≤ q < ρ`,
  `2 ∂F/∂q = q / (ρ - q)² - α 𝔼 mills(…)² / (ρ - q) - h²`.
* `SpinGlasses.shcherbinaTirozziHardFunctional_critical_iff`: a pair `0 ≤ q < ρ` is critical exactly
  if it solves the two replica-symmetric equations.
* `SpinGlasses.hasDerivWithinAt_shcherbinaTirozziHardFunctional_overlap_zero`: the right
  derivative at `q = 0` is `-(α mills (τ / √ρ)² / ρ + h²) / 2`.
* `SpinGlasses.eq_zero_of_hasDerivWithinAt_shcherbinaTirozziHardFunctional_overlap_zero`: a
  critical point on the boundary `q = 0` forces `α = h = 0`.
* `SpinGlasses.eq_of_hasDerivWithinAt_shcherbinaTirozziHardFunctional_zero`: Theorem 3.3.1,
  uniqueness on `0 ≤ q < ρ`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology

namespace SpinGlasses

/-- The hard functional is jointly continuous in all six arguments where `q < ρ`. -/
theorem _root_.ContinuousOn.shcherbinaTirozziHardFunctional {X : Type*} [TopologicalSpace X]
    {s : Set X} {α κ h τ q ρ : X → ℝ} (hα : ContinuousOn α s) (hκ : ContinuousOn κ s)
    (hh : ContinuousOn h s) (hτ : ContinuousOn τ s) (hq : ContinuousOn q s)
    (hρ : ContinuousOn ρ s) (hqρ : ∀ x ∈ s, q x < ρ x) :
    ContinuousOn (fun x => SpinGlasses.shcherbinaTirozziHardFunctional (α x) (κ x) (h x) (τ x)
      (q x) (ρ x)) s := by
  have hΔ : ContinuousOn (fun x => ρ x - q x) s := hρ.sub hq
  have h0 (x : X) (hx : x ∈ s) : ρ x - q x ≠ 0 := (sub_pos.2 (hqρ x hx)).ne'
  simp only [SpinGlasses.shcherbinaTirozziHardFunctional]
  exact ((((hα.mul (hτ.integral_log_gaussianTail_overlap hq hρ hqρ)).add
    (hq.div (continuousOn_const.mul hΔ) fun x hx => mul_ne_zero two_ne_zero (h0 x hx))).add
      ((hΔ.log h0).div_const 2)).sub (hκ.mul hρ)).add (((hh.pow 2).mul hΔ).div_const 2)

/-- **The derivative of the hard replica-symmetric functional in `q`,** for `0 ≤ q < ρ`; at `q = 0`
it is one-sided. -/
theorem hasDerivWithinAt_shcherbinaTirozziHardFunctional_overlap (α κ h τ : ℝ) {q ρ : ℝ}
    (hq : 0 ≤ q) (hqρ : q < ρ) :
    HasDerivWithinAt (fun r => shcherbinaTirozziHardFunctional α κ h τ r ρ)
      ((q / (ρ - q) ^ 2 - α * (∫ z, mills ((τ - Real.sqrt q * z) / Real.sqrt (ρ - q)) ^ 2
        ∂(gaussianReal 0 1)) / (ρ - q) - h ^ 2) / 2) (Ici 0) q := by
  have hd (r : ℝ) (hr : r ∈ Ioo 0 ρ) :=
    hasDerivAt_shcherbinaTirozziHardFunctional_overlap α κ h τ hr.1 hr.2
  have e (r z : ℝ) : τ / Real.sqrt (ρ - r) + -Real.sqrt r / Real.sqrt (ρ - r) * z =
      (τ - Real.sqrt r * z) / Real.sqrt (ρ - r) := by ring
  simp only [e] at hd
  rcases hq.eq_or_lt with rfl | hq0
  · have hc : ContinuousOn (fun r => shcherbinaTirozziHardFunctional α κ h τ r ρ) (Iio ρ) :=
      ContinuousOn.shcherbinaTirozziHardFunctional continuousOn_const continuousOn_const
        continuousOn_const continuousOn_const continuousOn_id continuousOn_const fun _ hr => hr
    have hI := ContinuousOn.integral_sq_gaussianPDFReal_div_measureReal_Ici_overlap (s := Iio ρ)
      (τ := fun _ => τ) (ρ := fun _ => ρ) continuousOn_const continuousOn_id continuousOn_const
      fun _ hr => hr
    have hne : ∀ r ∈ Iio ρ, ρ - r ≠ 0 := fun r hr => (sub_pos.2 hr).ne'
    have hgap : ContinuousOn (fun r : ℝ => ρ - r) (Iio ρ) := by fun_prop
    have hlim := (((continuousOn_id.div (hgap.pow 2) fun r hr => pow_ne_zero 2 (hne r hr)).sub
      (((continuousOn_const (c := α)).mul hI).div hgap hne)).sub
        (continuousOn_const (c := h ^ 2))).div_const 2
        |>.continuousAt (isOpen_Iio.mem_nhds hqρ)
        |>.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    exact hasDerivWithinAt_Ici_of_tendsto_deriv
      (fun r hr => (hd r hr).differentiableAt.differentiableWithinAt)
      ((hc 0 hqρ).mono fun _ hr => hr.2) (Ioo_mem_nhdsGT hqρ)
      (hlim.congr' (eventually_of_mem (Ioo_mem_nhdsGT hqρ) fun r hr => (hd r hr).deriv.symm))
  · exact (hd q ⟨hq0, hqρ⟩).hasDerivWithinAt

/-- **The right derivative of the hard replica-symmetric functional in `q` at the boundary
`q = 0`.** -/
theorem hasDerivWithinAt_shcherbinaTirozziHardFunctional_overlap_zero (α κ h τ : ℝ) {ρ : ℝ}
    (hρ : 0 < ρ) :
    HasDerivWithinAt (fun r => shcherbinaTirozziHardFunctional α κ h τ r ρ)
      (-(α * mills (τ / Real.sqrt ρ) ^ 2 / ρ + h ^ 2) / 2) (Ici 0) 0 := by
  refine (hasDerivWithinAt_shcherbinaTirozziHardFunctional_overlap α κ h τ le_rfl hρ).congr_deriv ?_
  simp only [Real.sqrt_zero, zero_mul, sub_zero, integral_const, probReal_univ, one_smul, zero_div]
  ring

/-- **The critical equations of the hard replica-symmetric functional.** For `0 ≤ q < ρ` the pair
`(q, ρ)` is a critical point (one-sided in `q` at `q = 0`) exactly if `q / (ρ - q)² = r + h²` and
`(ρ - q)⁻¹ = 2 κ + r - r̄`, where `r = α 𝔼 A(v)² / (ρ - q)`, `r̄ = α 𝔼 [v A(v)] / (ρ - q)`,
`v = (τ - √q z) / √(ρ - q)` and `A` is the inverse Mills ratio. -/
theorem shcherbinaTirozziHardFunctional_critical_iff {α κ h τ q ρ : ℝ} (hq : 0 ≤ q) (hqρ : q < ρ) :
    HasDerivWithinAt (fun r => shcherbinaTirozziHardFunctional α κ h τ r ρ) 0 (Ici 0) q ∧
        HasDerivAt (fun r => shcherbinaTirozziHardFunctional α κ h τ q r) 0 ρ ↔
      q / (ρ - q) ^ 2 = α * (∫ z, mills ((τ - Real.sqrt q * z) / Real.sqrt (ρ - q)) ^ 2
          ∂(gaussianReal 0 1)) / (ρ - q) + h ^ 2 ∧
        (ρ - q)⁻¹ = 2 * κ + α * (∫ z, mills ((τ - Real.sqrt q * z) / Real.sqrt (ρ - q)) ^ 2
          ∂(gaussianReal 0 1)) / (ρ - q) -
            α * (∫ z, (τ - Real.sqrt q * z) / Real.sqrt (ρ - q) *
              mills ((τ - Real.sqrt q * z) / Real.sqrt (ρ - q)) ∂(gaussianReal 0 1)) / (ρ - q) := by
  have h1 := hasDerivWithinAt_shcherbinaTirozziHardFunctional_overlap α κ h τ hq hqρ
  have h2 := hasDerivAt_shcherbinaTirozziHardFunctional_self_fixed α κ h τ hqρ
  constructor
  · rintro ⟨hc, hc'⟩
    have e1 := (uniqueDiffOn_Ici (0 : ℝ) q hq).eq_deriv _ h1 hc
    have e2 := h2.unique hc'
    exact ⟨by linarith only [e1], by linarith only [e1, e2]⟩
  · rintro ⟨e1, e2⟩
    exact ⟨h1.congr_deriv (by linarith only [e1]), h2.congr_deriv (by linarith only [e1, e2])⟩

/-- A critical point of the hard replica-symmetric functional in `q` on the boundary `q = 0`
exists only without constraints and external field: `α = h = 0`. -/
theorem eq_zero_of_hasDerivWithinAt_shcherbinaTirozziHardFunctional_overlap_zero (κ τ : ℝ)
    {α h ρ : ℝ} (hα : 0 ≤ α) (hρ : 0 < ρ)
    (hd : HasDerivWithinAt (fun r => shcherbinaTirozziHardFunctional α κ h τ r ρ) 0 (Ici 0) 0) :
    α = 0 ∧ h = 0 := by
  have heq := (uniqueDiffWithinAt_Ici (0 : ℝ)).eq_deriv _
    (hasDerivWithinAt_shcherbinaTirozziHardFunctional_overlap_zero α κ h τ hρ) hd
  have hmills : 0 < mills (τ / Real.sqrt ρ) :=
    div_pos (gaussianPDFReal_pos _ _ _ one_ne_zero) (measureReal_gaussianReal_Ici_pos _)
  have h1 : 0 ≤ α * mills (τ / Real.sqrt ρ) ^ 2 / ρ :=
    div_nonneg (mul_nonneg hα (sq_nonneg _)) hρ.le
  have h2 := sq_nonneg h
  have hA : α * mills (τ / Real.sqrt ρ) ^ 2 / ρ = 0 := by linarith
  have hh : h ^ 2 = 0 := by linarith
  refine ⟨?_, pow_eq_zero_iff two_ne_zero |>.1 hh⟩
  rcases (div_eq_zero_iff.1 hA) with h0 | h0
  · exact (mul_eq_zero.1 h0).resolve_right (pow_ne_zero 2 hmills.ne')
  · exact absurd h0 hρ.ne'

/-- **Talagrand, Theorem 3.3.1, uniqueness on `0 ≤ q < ρ`:** for `α ≥ 0` and `τ ≥ 0`, the
equations `∂F/∂q = 0 = ∂F/∂ρ` (the derivative in `q` being one-sided at `q = 0`) have at most one
solution. A solution with `q = 0` exists only if `α = h = 0`, and then `ρ = (2 κ)⁻¹`. -/
theorem eq_of_hasDerivWithinAt_shcherbinaTirozziHardFunctional_zero {α τ : ℝ} (κ h : ℝ)
    (hα : 0 ≤ α) (hτ : 0 ≤ τ) {q₁ ρ₁ q₂ ρ₂ : ℝ} (hq₁ : 0 ≤ q₁) (hρ₁ : q₁ < ρ₁) (hq₂ : 0 ≤ q₂)
    (hρ₂ : q₂ < ρ₂)
    (h1q : HasDerivWithinAt (fun q => shcherbinaTirozziHardFunctional α κ h τ q ρ₁) 0 (Ici 0) q₁)
    (h1ρ : HasDerivAt (fun ρ => shcherbinaTirozziHardFunctional α κ h τ q₁ ρ) 0 ρ₁)
    (h2q : HasDerivWithinAt (fun q => shcherbinaTirozziHardFunctional α κ h τ q ρ₂) 0 (Ici 0) q₂)
    (h2ρ : HasDerivAt (fun ρ => shcherbinaTirozziHardFunctional α κ h τ q₂ ρ) 0 ρ₂) :
    q₁ = q₂ ∧ ρ₁ = ρ₂ := by
  -- a solution on the boundary excludes every other overlap
  have key : ∀ {ρ q ρ' : ℝ}, 0 < ρ → 0 ≤ q → q < ρ' →
      HasDerivWithinAt (fun r => shcherbinaTirozziHardFunctional α κ h τ r ρ) 0 (Ici 0) 0 →
      HasDerivWithinAt (fun r => shcherbinaTirozziHardFunctional α κ h τ r ρ') 0 (Ici 0) q →
      α = 0 ∧ h = 0 ∧ q = 0 := fun {ρ q ρ'} hρ hq hqρ hb hd => by
    obtain ⟨hα0, hh0⟩ :=
      eq_zero_of_hasDerivWithinAt_shcherbinaTirozziHardFunctional_overlap_zero κ τ hα hρ hb
    refine ⟨hα0, hh0, ?_⟩
    rcases hq.eq_or_lt with h0 | h0
    · exact h0.symm
    have heq := (hd.hasDerivAt (Ici_mem_nhds h0)).unique
      (hasDerivAt_shcherbinaTirozziHardFunctional_overlap α κ h τ h0 hqρ)
    rw [hα0, hh0, zero_mul, zero_div, sub_zero, zero_pow two_ne_zero, sub_zero] at heq
    have hpos : 0 < q / (ρ' - q) ^ 2 := div_pos h0 (pow_pos (sub_pos.2 hqρ) 2)
    linarith
  -- at `q = α = h = 0` the equation in `ρ` determines `ρ`
  have hself : ∀ {ρ : ℝ}, 0 < ρ → α = 0 → h = 0 →
      HasDerivAt (fun r => shcherbinaTirozziHardFunctional α κ h τ 0 r) 0 ρ → ρ⁻¹ = 2 * κ :=
    fun {ρ} hρ hα0 hh0 hd => by
      have e : (fun r => shcherbinaTirozziHardFunctional α κ h τ 0 r) =
          fun r => Real.log r / 2 - κ * r := by
        funext r
        simp [shcherbinaTirozziHardFunctional, hα0, hh0]
      rw [e] at hd
      have h' := ((Real.hasDerivAt_log hρ.ne').div_const 2).sub ((hasDerivAt_id ρ).const_mul κ)
      have heq := hd.unique h'
      linarith
  rcases hq₁.eq_or_lt with h10 | h10
  · subst h10
    obtain ⟨hα0, hh0, h20⟩ := key hρ₁ hq₂ hρ₂ h1q h2q
    subst h20
    refine ⟨rfl, inv_injective ?_⟩
    rw [hself hρ₁ hα0 hh0 h1ρ, hself hρ₂ hα0 hh0 h2ρ]
  rcases hq₂.eq_or_lt with h20 | h20
  · subst h20
    obtain ⟨-, -, h10'⟩ := key hρ₂ hq₁ hρ₁ h2q h1q
    exact absurd h10' h10.ne'
  exact eq_of_hasDerivAt_shcherbinaTirozziHardFunctional_zero κ h hα hτ h10 hρ₁ h20 hρ₂
    (h1q.hasDerivAt (Ici_mem_nhds h10)) h1ρ (h2q.hasDerivAt (Ici_mem_nhds h20)) h2ρ

/-- A critical overlap is positive at positive load. -/
theorem pos_of_hasDerivWithinAt_shcherbinaTirozziHardFunctional_overlap {α κ h τ q ρ : ℝ}
    (hα : 0 < α) (hq : 0 ≤ q) (hqρ : q < ρ)
    (hc : HasDerivWithinAt (fun q' => shcherbinaTirozziHardFunctional α κ h τ q' ρ) 0 (Ici 0) q) :
    0 < q := by
  refine hq.lt_of_ne fun h0 => hα.ne' ?_
  subst h0
  exact (eq_zero_of_hasDerivWithinAt_shcherbinaTirozziHardFunctional_overlap_zero κ τ hα.le
    hqρ hc).1

/-- At positive load the positivity of `q` follows from criticality, so Lemma 3.3.6 applies
without assuming `0 < q`. -/
theorem hasDerivAt_shcherbinaTirozziHardFunctional_of_critical {κ h τ α₀ : ℝ} (hα₀ : 0 < α₀)
    (hτ : 0 ≤ τ) {q ρ : ℝ → ℝ}
    (hcrit : ∀ᶠ a in 𝓝 α₀, 0 ≤ q a ∧ q a < ρ a ∧
      HasDerivWithinAt (fun q' => shcherbinaTirozziHardFunctional a κ h τ q' (ρ a)) 0
        (Ici 0) (q a) ∧
      HasDerivAt (fun ρ' => shcherbinaTirozziHardFunctional a κ h τ (q a) ρ') 0 (ρ a)) :
    HasDerivAt (fun a => shcherbinaTirozziHardFunctional a κ h τ (q a) (ρ a))
      (∫ z, Real.log ((gaussianReal 0 1).real
          (Ici ((τ - Real.sqrt (q α₀) * z) / Real.sqrt (ρ α₀ - q α₀))))
        ∂(gaussianReal 0 1)) α₀ := by
  have hpos : ∀ᶠ a in 𝓝 α₀, 0 < q a := by
    filter_upwards [hcrit, eventually_gt_nhds hα₀] with a ha h0
    exact pos_of_hasDerivWithinAt_shcherbinaTirozziHardFunctional_overlap h0 ha.1 ha.2.1 ha.2.2.1
  refine hasDerivAt_shcherbinaTirozziHardFunctional_branch hα₀ hτ hpos (hcrit.mono fun _ h => h.2.1)
    ?_ (hcrit.mono fun _ h => h.2.2.2)
  filter_upwards [hcrit, hpos] with a ha h0
  exact ha.2.2.1.hasDerivAt (Ici_mem_nhds h0)

end SpinGlasses
