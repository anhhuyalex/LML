/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.PathConfinement

import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.GaussianSpinsRandomField
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Smoothing.LogSmoothingConcavity

/-!
# The free energy at the two ends of the interpolation path

At `θ = 0` the energy of the path is the energy of the Shcherbina–Tirozzi model. At `θ = (1, q, r)`
the spins are independent of the constraints, and the free energy is
`N⁻¹ ∑ k, P_k(q) + log (π / κ) / 2 + (h² + r) / (4 κ)`, where `P_k(q)` is the free energy of one
constraint with the variances `q` and `ρ - q`.

## Main results

* `SpinGlasses.path_freeEnergy_zero`
* `SpinGlasses.path_freeEnergy_one`
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped RealInnerProductSpace SpinGlasses.ConstraintOverlaps

namespace SpinGlasses

variable {N M : ℕ}

/-- The law of the disorder `(g, v, g₀)`, with independent standard Gaussian entries. -/
local notation "pathLaw[" N ", " M "]" => Measure.prod
  (Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin N => gaussianReal 0 1)
  (Measure.prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)
    (Measure.pi fun _ : Fin N => gaussianReal 0 1))

/-- The disorder `(g, v, g₀)` of the path. -/
local notation "PathDis[" N ", " M "]" => ((Fin M → Fin N → ℝ) × (Fin M → ℝ) × (Fin N → ℝ))

variable {h ρ D κ : ℝ} {u : Fin M → ℝ → ℝ} {Y : ℝ × ℝ × ℝ → PathDis[N, M] → ℝ^N → Fin M → ℝ}
  {e : ℝ × ℝ × ℝ → ℝ → PathDis[N, M] → ℝ^N → ℝ}

/-- **The free energy at the start of the path** is the free energy of the model. The path has the
field `√(h²) = |h|`, and the law of the field is symmetric. -/
theorem path_freeEnergy_zero (hκ : 0 < κ) (hu : ∀ k, Measurable (u k)) (hu0 : ∀ k y, u k y ≤ 0)
    (huD : ∀ k y, -D * (1 + |y|) ≤ u k y)
    (hY : ∀ θ ω σ k, Y θ ω σ k = (√N)⁻¹ * √(1 - θ.1) * ∑ i, ω.1 k i * σ i + √θ.2.1 * ω.2.1 k)
    (he : ∀ θ κ ω σ, e θ κ ω σ = (∑ k, Real.log (∫ ξ, Real.exp (u k (Y θ ω σ k +
      √(θ.1 * ρ - θ.2.1) * ξ)) ∂gaussianReal 0 1)) + √(h ^ 2 + θ.2.2) * ∑ i, ω.2.2 i * σ i -
        κ * ‖σ‖ ^ 2) :
    ∫ ω, Real.log (∫ σ, Real.exp (e 0 κ ω σ)) ∂pathLaw[N, M] =
      ∫ d : Dis[N, M], Real.log (∫ σ, Real.exp (-shcherbinaTirozziHamiltonian κ h u d.1 d.2 σ))
        ∂law[N, M] := by
  obtain ⟨s, hs, hsh⟩ : ∃ s : ℝ, MeasurePreserving (fun x : ℝ => s * x) (gaussianReal 0 1)
      (gaussianReal 0 1) ∧ |h| = h * s := by
    rcases le_total 0 h with h0 | h0
    · exact ⟨1, by simp only [one_mul]; exact MeasurePreserving.id _,
        by rw [mul_one, abs_of_nonneg h0]⟩
    · refine ⟨-1, ⟨by fun_prop, ?_⟩, by rw [mul_neg_one, abs_of_nonpos h0]⟩
      simp
  have hT : MeasurePreserving (fun ω : PathDis[N, M] => (ω.1, fun i => s * ω.2.2 i)) pathLaw[N, M]
      law[N, M] := (MeasurePreserving.id _).prod
    ((measurePreserving_pi _ _ fun _ => hs).comp measurePreserving_snd)
  have h1 (ω : PathDis[N, M]) (σ : ℝ^N) : e 0 κ ω σ =
      -shcherbinaTirozziHamiltonian κ h u ω.1 (fun i => s * ω.2.2 i) σ := by
    have h2 : √(h ^ 2 + 0) = h * s := by rw [add_zero, Real.sqrt_sq_eq_abs, hsh]
    simp only [he, hY, Prod.fst_zero, Prod.snd_zero, h2, shcherbinaTirozziHamiltonian]
    simp only [zero_mul, sub_zero, Real.sqrt_zero, Real.sqrt_one, mul_one, add_zero, zero_mul,
      integral_const, probReal_univ, one_smul, Real.log_exp, mul_assoc, ← Finset.mul_sum]
    simp only [mul_left_comm _ s]
    ring
  simp only [h1]
  have h3 := integral_map (f := fun d : Dis[N, M] => Real.log (∫ σ, Real.exp
    (-shcherbinaTirozziHamiltonian κ h u d.1 d.2 σ))) hT.aemeasurable (by
      rw [hT.map_eq]
      exact (integrable_log_integral_exp_neg_shcherbinaTirozziHamiltonian hκ hu hu0
        huD).aestronglyMeasurable)
  rw [hT.map_eq] at h3
  exact h3.symm

/-- **The free energy at the end of the path.** At `θ = (1, q, r)` the spins and the constraints are
independent, and the free energy is explicit. -/
theorem path_freeEnergy_one (hκ : 0 < κ) (hN : 0 < N) {l : NNReal} (hu : ∀ k, LipschitzWith l (u k))
    (hu0 : ∀ k y, u k y ≤ 0) (huD : ∀ k y, -D * (1 + |y|) ≤ u k y)
    (hY : ∀ θ ω σ k, Y θ ω σ k = (√N)⁻¹ * √(1 - θ.1) * ∑ i, ω.1 k i * σ i + √θ.2.1 * ω.2.1 k)
    (he : ∀ θ κ ω σ, e θ κ ω σ = (∑ k, Real.log (∫ ξ, Real.exp (u k (Y θ ω σ k +
      √(θ.1 * ρ - θ.2.1) * ξ)) ∂gaussianReal 0 1)) + √(h ^ 2 + θ.2.2) * ∑ i, ω.2.2 i * σ i -
        κ * ‖σ‖ ^ 2) (q : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    (N : ℝ)⁻¹ * ∫ ω, Real.log (∫ σ, Real.exp (e (1, q, r) κ ω σ)) ∂pathLaw[N, M] =
      (N : ℝ)⁻¹ * ∑ k, rowFree[u k, q, (ρ - q)] +
        (Real.log (Real.pi / κ) / 2 + (h ^ 2 + r) / (4 * κ)) := by
  have hN0 : (N : ℝ) ≠ 0 := (Nat.cast_pos.2 hN).ne'
  let W (k : Fin M) (z : ℝ) : ℝ :=
    Real.log (∫ ξ, Real.exp (u k (√q * z + √(ρ - q) * ξ)) ∂gaussianReal 0 1)
  let G (g : Fin N → ℝ) : ℝ :=
    Real.log (∫ σ : ℝ^N, Real.exp (√(h ^ 2 + r) * ∑ i, g i * σ i - κ * ‖σ‖ ^ 2))
  have hG := integrable_and_integral_log_integral_exp_mul_sum_sub_mul_sq_norm (ι := Fin N) hκ
    √(h ^ 2 + r)
  have hW (k) := (integrable_and_neg_mul_le_integral_log_integral_exp (hu k) (hu0 k) (huD k) √q
    √(ρ - q)).1
  have h1 (ω : PathDis[N, M]) : Real.log (∫ σ, Real.exp (e (1, q, r) κ ω σ)) =
      ∑ k, W k (ω.2.1 k) + G ω.2.2 := by
    have h2 (σ : ℝ^N) : e (1, q, r) κ ω σ = ∑ k, W k (ω.2.1 k) +
        (√(h ^ 2 + r) * ∑ i, ω.2.2 i * σ i - κ * ‖σ‖ ^ 2) := by
      simp only [he, hY, W, sub_self, Real.sqrt_zero, mul_zero, zero_mul, zero_add, one_mul]
      ring
    have h3 : 0 < ∫ σ : ℝ^N, Real.exp (√(h ^ 2 + r) * ∑ i, ω.2.2 i * σ i - κ * ‖σ‖ ^ 2) :=
      integral_exp_pos (integrable_exp_mul_sum_sub_mul_sq_norm hκ _ _)
    simp only [h2, Real.exp_add, integral_const_mul]
    rw [Real.log_mul (Real.exp_pos _).ne' h3.ne', Real.log_exp]
  have hWk (k : Fin M) : Integrable (fun v : Fin M → ℝ => W k (v k))
      (Measure.pi fun _ => gaussianReal 0 1) :=
    integrable_comp_eval (μ := fun _ : Fin M => gaussianReal 0 1) (i := k) (hW k)
  have hWs := integrable_finsetSum Finset.univ fun k _ => hWk k
  simp only [h1]
  rw [integral_fun_snd (μ := Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin N =>
      gaussianReal 0 1) (f := fun x : (Fin M → ℝ) × (Fin N → ℝ) => ∑ k, W k (x.1 k) + G x.2),
    probReal_univ, one_smul, integral_add (hWs.comp_fst _) (hG.1.comp_snd _),
    integral_fun_fst (f := fun v : Fin M → ℝ => ∑ k, W k (v k)), integral_fun_snd (f := G),
    probReal_univ, probReal_univ, one_smul, one_smul, hG.2, Fintype.card_fin,
    Real.sq_sqrt (by positivity), integral_finsetSum _ fun k _ => hWk k, mul_add,
    inv_mul_cancel_left₀ hN0]
  exact congrArg (_ * · + _) (Finset.sum_congr rfl fun k _ =>
    integral_comp_eval (μ := fun _ : Fin M => gaussianReal 0 1) (hW k).aestronglyMeasurable)

end SpinGlasses
