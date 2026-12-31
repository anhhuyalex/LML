/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Analysis.Calculus.SaddleEnvelope
public import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.Convexity
public import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.HardConstraintUniqueness
public import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.OverlapNotation
import LeanMachineLearning.ForMathlib.Analysis.Convex.SaddleContinuity
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Pi.Basic
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.StandardVector.InnerPowMoments
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Tilted.QuadraticTilt

/-!
# The Shcherbina--Tirozzi model: envelope derivative and zero-constraint free energy

For the hard-constraint replica-symmetric functional `F (q, ρ)` of Eq. (3.121) (`τ ≥ 0`), this file
formalizes:

* **Zero-load (`α = 0`) evaluation:** at `q₀ = h² / (4 κ²)`, `ρ₀ = (2 κ)⁻¹ + h² / (4 κ²)`, one has
  `0 ≤ q₀ < ρ₀` and `RS₀(0) = log (1 / (2 κ)) / 2 - 1 / 2 + h² / (4 κ)`
  (`shcherbinaTirozziHardFunctional_zero_load`).
* **Continuity of the critical branch:** critical points `(q a, ρ a)` of `F` with
  `0 < q a < ρ a` are continuous in the load `a`
  (`continuousWithinAt_shcherbinaTirozziHardFunctional_critical`).
* **Talagrand, Lemma 3.3.6 (Eq. (3.130)):** along any curve `(q a, ρ a)` of critical
  points of `F` with `0 < q a < ρ a` (two-sided at `α₀`, or one-sided within a convex set `A`), the
  composite `a ↦ F (a, q a, ρ a)` has derivative `𝔼 log ℙ_ξ (z √(q α₀) + ξ √(ρ α₀ - q α₀) ≥ τ)`
  (`hasDerivAt_shcherbinaTirozziHardFunctional_branch`,
  `hasDerivWithinAt_shcherbinaTirozziHardFunctional_branch`), deduced without assuming
  differentiability of `(q, ρ)` via `hasDerivWithinAt_saddle_envelope` and Corollary 3.3.12.
* **`M = 0` free-energy formula (first step of Theorem 3.3.2, Eq. (3.131)):**
  `N⁻¹ 𝔼 log ∫ exp (-H_{N,0}(σ)) dσ = log (π / κ) / 2 + h² / (4 κ) = RS₀(0) + log (2 e π) / 2`
  (`integral_log_integral_exp_neg_shcherbinaTirozziHamiltonian_zero`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology RealInnerProductSpace Real SpinGlasses.DisorderNotation
  SpinGlasses.ConstraintOverlaps

namespace SpinGlasses

private theorem mul_div_one_add_lt {u v : ℝ} (hu : 0 < u) (hv : 0 < v) : u * v / (1 + u) < v :=
  (div_lt_iff₀ (add_pos one_pos hu)).2 (by linarith only [hv, mul_comm u v, mul_one_add v u])

/-- **Critical points depend continuously on the load:** if `α₀ ∈ A ⊆ [0, ∞)` and, for `a ∈ A`
near `α₀`, `(q a, ρ a)` is a critical point of `F (a, ·, ·)` with `0 < q a < ρ a`, then `q` and `ρ`
are continuous within `A` at `α₀`. No regularity of the branch is assumed: the strict saddle
structure of Corollary 3.3.12 confines the critical points of nearby loads. -/
theorem continuousWithinAt_shcherbinaTirozziHardFunctional_critical {A : Set ℝ} {κ h τ α₀ : ℝ}
    (hA0 : ∀ a ∈ A, 0 ≤ a) (hα₀ : α₀ ∈ A) (hτ : 0 ≤ τ)
    {q ρ : ℝ → ℝ} {U : Set ℝ} (hU : U ∈ 𝓝 α₀)
    (hq_pos : ∀ a ∈ A ∩ U, 0 < q a) (hqρ : ∀ a ∈ A ∩ U, q a < ρ a)
    (hcq : ∀ a ∈ A ∩ U, HasDerivAt (fun q' => shcherbinaTirozziHardFunctional a κ h τ q' (ρ a))
      0 (q a))
    (hcρ : ∀ a ∈ A ∩ U, HasDerivAt (fun ρ' => shcherbinaTirozziHardFunctional a κ h τ (q a) ρ')
      0 (ρ a)) :
    ContinuousWithinAt q A α₀ ∧ ContinuousWithinAt ρ A α₀ := by
  -- in the variables `x = q / (ρ - q)` and `ρ` each critical point is a strict saddle point
  set x : ℝ → ℝ := fun a => q a / (ρ a - q a)
  set G : ℝ → ℝ → ℝ → ℝ := fun a u v =>
    shcherbinaTirozziHardFunctional a κ h τ (u * v / (1 + u)) v
  have hρ_pos : ∀ a ∈ A ∩ U, 0 < ρ a := fun a ha => (hq_pos a ha).trans (hqρ a ha)
  have hcrit : ∀ a ∈ A ∩ U, 0 < x a ∧ q a = x a * ρ a / (1 + x a) ∧
      HasDerivAt (fun u => G a u (ρ a)) 0 (x a) ∧ HasDerivAt (fun v => G a (x a) v) 0 (ρ a) :=
    fun a ha => shcherbinaTirozziHardFunctional_ratio_critical a κ h τ (hq_pos a ha)
      (hqρ a ha) (hcq a ha) (hcρ a ha) rfl
  have ha₀ : α₀ ∈ A ∩ U := ⟨hα₀, mem_of_mem_nhds hU⟩
  obtain ⟨hx0, hqx0, hdx0, hdρ0⟩ := hcrit α₀ ha₀
  have hρ0 := hρ_pos α₀ ha₀
  have hmem : ∀ᶠ a in 𝓝[A] α₀, a ∈ A ∩ U := inter_mem_nhdsWithin A hU
  have hG : ContinuousOn (fun p : ℝ × ℝ × ℝ => G p.1 p.2.1 p.2.2) (univ ×ˢ Ioi 0 ×ˢ Ioi 0) := by
    have h1 (p : ℝ × ℝ × ℝ) (hp : p ∈ univ ×ˢ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) : 1 + p.2.1 ≠ 0 :=
      (add_pos one_pos hp.2.1).ne'
    refine ContinuousOn.shcherbinaTirozziHardFunctional (by fun_prop) (by fun_prop) (by fun_prop)
      (by fun_prop) (by fun_prop (disch := exact h1)) (by fun_prop) fun p hp =>
      mul_div_one_add_lt hp.2.1 hp.2.2
  have hGc (b u v : ℝ) (hu : 0 < u) (hv : 0 < v) :
      ContinuousAt (fun p : ℝ × ℝ × ℝ => G p.1 p.2.1 p.2.2) (b, u, v) :=
    hG.continuousAt (prod_mem_nhds univ_mem (prod_mem_nhds (Ioi_mem_nhds hu) (Ioi_mem_nhds hv)))
  have hle (y : ℝ) : 𝓝[A] α₀ ×ˢ 𝓝 y ≤ 𝓝 (α₀, y) := by
    rw [nhds_prod_eq]; exact prod_mono_left _ nhdsWithin_le_nhds
  obtain ⟨hxc, hρc⟩ := tendsto_and_tendsto_of_saddle (G := G) (H := G α₀) (S := Ioi 0)
    (T := Ioi 0) (l := 𝓝[A] α₀) (x := x) (y := ρ) (Ioi_mem_nhds hx0) (Ioi_mem_nhds hρ0)
    (hmem.mono fun a ha => ⟨(hcrit a ha).1, hρ_pos a ha⟩)
    (hmem.mono fun a ha => ⟨shcherbinaTirozziHardFunctional_self_le_of_hasDerivAt_zero κ h
        (hA0 a ha.1) hτ (hcrit a ha).1.le (hρ_pos a ha) hρ0 (hcrit a ha).2.2.2,
      shcherbinaTirozziHardFunctional_ratio_le_of_hasDerivAt_zero κ h (hA0 a ha.1) hτ
        (hcrit a ha).1 (hρ_pos a ha) hx0 (hcrit a ha).2.2.1⟩)
    (hmem.mono fun a ha =>
      quasiconvexOn_shcherbinaTirozziHardFunctional_ratio κ h (hA0 a ha.1) hτ hρ0)
    (hmem.mono fun a ha =>
      (concaveOn_shcherbinaTirozziHardFunctional_self κ h (hA0 a ha.1) hτ hx0.le).quasiconcaveOn)
    (fun u hu => ((hGc α₀ u _ hu hρ0).comp (f := fun u => (α₀, u, ρ α₀))
      (by fun_prop)).continuousWithinAt)
    (fun v hv => ((hGc α₀ _ v hx0 hv).comp (f := fun v => (α₀, x α₀, v))
      (by fun_prop)).continuousWithinAt)
    (fun u hu => ((hGc α₀ u _ hu hρ0).comp (f := fun p : ℝ × ℝ => (p.1, p.2, ρ α₀))
      (x := (α₀, u)) (by fun_prop)).tendsto.mono_left (hle u))
    (fun v hv => ((hGc α₀ _ v hx0 hv).comp (f := fun p : ℝ × ℝ => (p.1, x α₀, p.2))
      (x := (α₀, v)) (by fun_prop)).tendsto.mono_left (hle v))
    (fun u hu hne => shcherbinaTirozziHardFunctional_ratio_lt_of_hasDerivAt_zero κ h
      (hA0 α₀ hα₀) hτ hx0 hρ0 hu hne hdx0)
    fun v hv hne => shcherbinaTirozziHardFunctional_self_lt_of_hasDerivAt_zero κ h
      (hA0 α₀ hα₀) hτ hx0.le hρ0 hv hne hdρ0
  rw [ContinuousWithinAt, hqx0]
  exact ⟨((hxc.mul hρc).div (hxc.const_add 1) (by positivity : 1 + x α₀ ≠ 0)).congr'
    (hmem.mono fun a ha => (hcrit a ha).2.1.symm), hρc⟩

/-- **Talagrand, Lemma 3.3.6 (Eq. (3.130)), along a critical branch on a load set `A`:**
if `A ⊆ [0, ∞)` with `α₀ ∈ A`, and `0 < q a < ρ a` with
`∂F/∂q (a, q a, ρ a) = 0 = ∂F/∂ρ (a, q a, ρ a)` for `a ∈ A` near `α₀`, then
`a ↦ F (a, q a, ρ a)` has derivative `𝔼 log ℙ_ξ (z √(q α₀) + ξ √(ρ α₀ - q α₀) ≥ τ)` within `A` at
`α₀`. Continuity of `(q, ρ)` follows from criticality; neither differentiability of `(q, ρ)` nor
second derivatives in `ρ` are needed. -/
theorem hasDerivWithinAt_shcherbinaTirozziHardFunctional_branch {A : Set ℝ} {κ h τ α₀ : ℝ}
    (hA0 : ∀ a ∈ A, 0 ≤ a) (hα₀ : α₀ ∈ A) (hτ : 0 ≤ τ)
    {q ρ : ℝ → ℝ} {U : Set ℝ} (hU : U ∈ 𝓝 α₀)
    (hq_pos : ∀ a ∈ A ∩ U, 0 < q a) (hqρ : ∀ a ∈ A ∩ U, q a < ρ a)
    (hcq : ∀ a ∈ A ∩ U, HasDerivAt (fun q' => shcherbinaTirozziHardFunctional a κ h τ q' (ρ a))
      0 (q a))
    (hcρ : ∀ a ∈ A ∩ U, HasDerivAt (fun ρ' => shcherbinaTirozziHardFunctional a κ h τ (q a) ρ')
      0 (ρ a)) :
    HasDerivWithinAt (fun a => shcherbinaTirozziHardFunctional a κ h τ (q a) (ρ a))
      (∫ z, Real.log ((gaussianReal 0 1).real
          (Ici ((τ - Real.sqrt (q α₀) * z) / Real.sqrt (ρ α₀ - q α₀))))
        ∂(gaussianReal 0 1)) A α₀ := by
  set x : ℝ → ℝ := fun a => q a / (ρ a - q a)
  set G : ℝ → ℝ → ℝ → ℝ := fun a u v =>
    shcherbinaTirozziHardFunctional a κ h τ (u * v / (1 + u)) v
  -- the load enters `G` affinely, with coefficient `I`
  set I : ℝ → ℝ → ℝ := fun u v => ∫ z, Real.log ((gaussianReal 0 1).real
    (Ici ((τ - Real.sqrt (u * v / (1 + u)) * z) / Real.sqrt (v - u * v / (1 + u)))))
      ∂(gaussianReal 0 1)
  have ha₀ : α₀ ∈ A ∩ U := ⟨hα₀, mem_of_mem_nhds hU⟩
  have hρ_pos : ∀ a ∈ A ∩ U, 0 < ρ a := fun a ha => (hq_pos a ha).trans (hqρ a ha)
  have hcrit : ∀ a ∈ A ∩ U, 0 < x a ∧ q a = x a * ρ a / (1 + x a) ∧
      HasDerivAt (fun u => G a u (ρ a)) 0 (x a) ∧ HasDerivAt (fun v => G a (x a) v) 0 (ρ a) :=
    fun a ha => shcherbinaTirozziHardFunctional_ratio_critical a κ h τ (hq_pos a ha)
      (hqρ a ha) (hcq a ha) (hcρ a ha) rfl
  have hx0 := (hcrit α₀ ha₀).1
  have hρ0 := hρ_pos α₀ ha₀
  obtain ⟨hq_cont, hρ_cont⟩ := continuousWithinAt_shcherbinaTirozziHardFunctional_critical
    hA0 hα₀ hτ hU hq_pos hqρ hcq hcρ
  have hd (b : ℝ) (_ : b ∈ U) (u : ℝ) (_ : u ∈ Ioi 0) (v : ℝ) (_ : v ∈ Ioi 0) :
      HasDerivAt (fun c => G c u v) (I u v) b :=
    ((((hasDerivAt_mul_const (I u v)).add_const _).add_const _).sub_const _).add_const _
  have hI : ContinuousOn (fun p : ℝ × ℝ × ℝ => I p.2.1 p.2.2) (univ ×ˢ Ioi 0 ×ˢ Ioi 0) := by
    have h1 (p : ℝ × ℝ × ℝ) (hp : p ∈ univ ×ˢ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) : 1 + p.2.1 ≠ 0 :=
      (add_pos one_pos hp.2.1).ne'
    exact ContinuousOn.integral_log_gaussianTail_overlap (by fun_prop)
      (by fun_prop (disch := exact h1)) (by fun_prop) fun p hp => mul_div_one_add_lt hp.2.1 hp.2.2
  have henv := hasDerivWithinAt_saddle_envelope (S := Ioi 0) (T := Ioi 0) (G' := fun _ => I)
    hα₀ hU (Ioi_mem_nhds hx0) (Ioi_mem_nhds hρ0) (fun a ha => ⟨(hcrit a ha).1, hρ_pos a ha⟩)
    (fun a ha u hu => shcherbinaTirozziHardFunctional_ratio_le_of_hasDerivAt_zero κ h (hA0 a ha.1)
      hτ (hcrit a ha).1 (hρ_pos a ha) hu (hcrit a ha).2.2.1)
    (fun a ha v hv => shcherbinaTirozziHardFunctional_self_le_of_hasDerivAt_zero κ h (hA0 a ha.1)
      hτ (hcrit a ha).1.le (hρ_pos a ha) hv (hcrit a ha).2.2.2)
    (hq_cont.div (hρ_cont.sub hq_cont) (sub_pos.2 (hqρ α₀ ha₀)).ne') hρ_cont hd
    (hI.continuousAt (prod_mem_nhds univ_mem (prod_mem_nhds (Ioi_mem_nhds hx0) (Ioi_mem_nhds hρ0))))
  have hGq : ∀ a ∈ A ∩ U, shcherbinaTirozziHardFunctional a κ h τ (q a) (ρ a) = G a (x a) (ρ a) :=
    fun a ha => congrArg (fun y => shcherbinaTirozziHardFunctional a κ h τ y (ρ a))
      (hcrit a ha).2.1
  refine (henv.congr_of_eventuallyEq ?_ (hGq α₀ ha₀)).congr_deriv ?_
  · filter_upwards [inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds hU)] using hGq
  · simp only [I, ← (hcrit α₀ ha₀).2.1]

/-- **Talagrand, Lemma 3.3.6 (Eq. (3.130)), two-sided interior form:** if `0 < α₀` and for `a`
near `α₀` one has `0 < q a < ρ a` and
`∂F/∂q (a, q a, ρ a) = 0 = ∂F/∂ρ (a, q a, ρ a)`, then `a ↦ F (a, q a, ρ a)` has derivative
`𝔼 log ℙ_ξ (z √(q α₀) + ξ √(ρ α₀ - q α₀) ≥ τ)` at `α₀`. -/
theorem hasDerivAt_shcherbinaTirozziHardFunctional_branch {κ h τ α₀ : ℝ}
    (hα₀ : 0 < α₀) (hτ : 0 ≤ τ) {q ρ : ℝ → ℝ}
    (hq_pos : ∀ᶠ a in 𝓝 α₀, 0 < q a) (hqρ : ∀ᶠ a in 𝓝 α₀, q a < ρ a)
    (hcq : ∀ᶠ a in 𝓝 α₀,
      HasDerivAt (fun q' => shcherbinaTirozziHardFunctional a κ h τ q' (ρ a)) 0 (q a))
    (hcρ : ∀ᶠ a in 𝓝 α₀,
      HasDerivAt (fun ρ' => shcherbinaTirozziHardFunctional a κ h τ (q a) ρ') 0 (ρ a)) :
    HasDerivAt (fun a => shcherbinaTirozziHardFunctional a κ h τ (q a) (ρ a))
      (∫ z, Real.log ((gaussianReal 0 1).real
          (Ici ((τ - Real.sqrt (q α₀) * z) / Real.sqrt (ρ α₀ - q α₀))))
        ∂(gaussianReal 0 1)) α₀ := by
  set U := {a | 0 < q a ∧ q a < ρ a ∧
    HasDerivAt (fun q' => shcherbinaTirozziHardFunctional a κ h τ q' (ρ a)) 0 (q a) ∧
    HasDerivAt (fun ρ' => shcherbinaTirozziHardFunctional a κ h τ (q a) ρ') 0 (ρ a)}
  have hUmem : U ∈ 𝓝 α₀ := hq_pos.and (hqρ.and (hcq.and hcρ))
  have hhd := hasDerivWithinAt_shcherbinaTirozziHardFunctional_branch (A := Ici 0)
    (fun _ ha => ha) hα₀.le hτ hUmem
    (fun a ha => ha.2.1) (fun a ha => ha.2.2.1) (fun a ha => ha.2.2.2.1) (fun a ha => ha.2.2.2.2)
  exact hhd.hasDerivAt (Ici_mem_nhds hα₀)

/-- **Zero-load (`α = 0`) value of the hard replica-symmetric functional** (first display in the
proof of Theorem 3.3.2): at `q₀ = h² / (4 κ²)`, `ρ₀ = (2 κ)⁻¹ + h² / (4 κ²)` (`κ > 0`), one has
`0 ≤ q₀ < ρ₀`, `F (0, q₀, ρ₀) = log ((2 κ)⁻¹) / 2 - 1 / 2 + h² / (4 κ)`, and
`F (0, q₀, ρ₀) + log (2 e π) / 2 = log (π / κ) / 2 + h² / (4 κ)`. -/
theorem shcherbinaTirozziHardFunctional_zero_load {κ : ℝ} (hκ : 0 < κ) (h τ : ℝ) {q₀ ρ₀ : ℝ}
    (hq : q₀ = h ^ 2 / (4 * κ ^ 2)) (hρ : ρ₀ = (2 * κ)⁻¹ + h ^ 2 / (4 * κ ^ 2)) :
    0 ≤ q₀ ∧ q₀ < ρ₀ ∧
      shcherbinaTirozziHardFunctional 0 κ h τ q₀ ρ₀ =
        Real.log (2 * κ)⁻¹ / 2 - 1 / 2 + h ^ 2 / (4 * κ) ∧
      shcherbinaTirozziHardFunctional 0 κ h τ q₀ ρ₀ + Real.log (2 * Real.exp 1 * π) / 2 =
        Real.log (π / κ) / 2 + h ^ 2 / (4 * κ) := by
  have hq₀ : 0 ≤ q₀ := by rw [hq]; positivity
  have hgap : ρ₀ - q₀ = (2 * κ)⁻¹ := by rw [hq, hρ]; ring
  have hqρ : q₀ < ρ₀ := sub_pos.1 (hgap ▸ inv_pos.2 (by positivity))
  have hval : shcherbinaTirozziHardFunctional 0 κ h τ q₀ ρ₀ =
      Real.log (2 * κ)⁻¹ / 2 - 1 / 2 + h ^ 2 / (4 * κ) := by
    simp only [shcherbinaTirozziHardFunctional_def, zero_mul, zero_add, hgap]
    rw [hq, hρ]
    have := hκ.ne'
    field_simp
    ring
  refine ⟨hq₀, hqρ, hval, ?_⟩
  have h1 : Real.log (2 * Real.exp 1 * Real.pi) = Real.log 2 + 1 + Real.log Real.pi := by
    rw [Real.log_mul (mul_ne_zero two_ne_zero (Real.exp_pos 1).ne') Real.pi_ne_zero,
      Real.log_mul two_ne_zero (Real.exp_pos 1).ne', Real.log_exp]
  simp only [hval, h1, Real.log_inv, Real.log_mul two_ne_zero hκ.ne',
    Real.log_div Real.pi_ne_zero hκ.ne']
  ring

/-- **Free energy at `M = 0` constraints** (first step of the proof of Theorem 3.3.2, Eq. (3.131)):
for `κ > 0` and `N ≥ 1`,
`N⁻¹ 𝔼 log ∫ exp (-H_{N,0}(σ)) dσ = log (π / κ) / 2 + h² / (4 κ)`. -/
theorem integral_log_integral_exp_neg_shcherbinaTirozziHamiltonian_zero {N : ℕ} (hN : 1 ≤ N)
    {κ : ℝ} (hκ : 0 < κ) (h : ℝ) (u : ℝ → ℝ) :
    Integrable (fun d : Dis[N, 0] => logZ[κ, h, fun _ => u, d]) law[N, 0] ∧
      free[N, 0, κ, h, fun _ => u] = Real.log (π / κ) / 2 + h ^ 2 / (4 * κ) := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hpiκ : 0 < π / κ := div_pos Real.pi_pos hκ
  -- evaluate the partition function explicitly for each disorder `d`
  have hZ (d : Dis[N, 0]) : logZ[κ, h, fun _ => u, d] =
      (N : ℝ) / 2 * Real.log (π / κ) + h ^ 2 / (4 * κ) * ∑ i, d.2 i ^ 2 := by
    have hH (σ : ℝ^N) : -shcherbinaTirozziHamiltonian κ h (fun _ => u) d.1 d.2 σ =
        -κ * ‖σ‖ ^ 2 + ⟪WithLp.toLp 2 fun i => h * d.2 i, σ⟫ := by
      simp only [neg_shcherbinaTirozziHamiltonian_eq, Finset.univ_eq_empty, Finset.sum_empty,
        zero_sub, neg_mul]
    simp only [hH]
    rw [integral_exp_neg_mul_sq_norm_add_inner hκ,
      Real.log_mul (Real.rpow_pos_of_pos hpiκ _).ne' (Real.exp_pos _).ne',
      Real.log_rpow hpiκ, Real.log_exp]
    simp only [finrank_euclideanSpace_fin, EuclideanSpace.real_norm_sq_eq, mul_pow,
      ← Finset.mul_sum]
    ring
  have hi (_ : Fin N) : Integrable (fun x : ℝ => x ^ 2) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal 2).integrable_sq
  have hs : Integrable (fun d : Dis[N, 0] => ∑ i, d.2 i ^ 2) law[N, 0] :=
    (integrable_sum_comp_eval hi).comp_snd _
  have hm : ∫ d : Dis[N, 0], ∑ i, d.2 i ^ 2 ∂law[N, 0] = N := by
    rw [integral_fun_snd (fun g : Fin N → ℝ => ∑ i, g i ^ 2), probReal_univ, one_smul,
      integral_sum_comp_eval hi]
    simp [integral_sq_gaussianReal_zero_one]
  simp only [hZ]
  refine ⟨(integrable_const _).add (hs.const_mul _), ?_⟩
  rw [integral_add (integrable_const _) (hs.const_mul _), integral_const_mul (h ^ 2 / _), hm]
  simp only [integral_const, probReal_univ, one_smul]
  field_simp

end SpinGlasses
