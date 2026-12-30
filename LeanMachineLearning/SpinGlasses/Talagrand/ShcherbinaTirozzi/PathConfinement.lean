/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Analysis.Calculus.AdaptivePath
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.AddConst
import LeanMachineLearning.ForMathlib.Probability.Gibbs.PrescribedSecondMoment
import LeanMachineLearning.ForMathlib.Probability.Gibbs.RandomConstraintContinuity
import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.ConfinementLowerBound

import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Pi.TripleProduct
public import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.DisorderNotation
public import Mathlib.MeasureTheory.Measure.Tilted
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Moments.GaussianMomentBound
import LeanMachineLearning.ForMathlib.Probability.Gibbs.GaussianSmoothedPotential
import LeanMachineLearning.ForMathlib.Probability.Gibbs.QuenchedConfinedContinuity
import Mathlib.Probability.Distributions.Gaussian.Fernique

/-!
# The confinement on the interpolation path of the Shcherbina–Tirozzi model

At the point `θ = (t, Q, r)` of the path the constraint `k` is
`u k (√((1 - t) / N) ∑ i, g k i σ i + √Q v k + √(t ρ - Q) ξ)`, where `ξ` is averaged inside the
partition function, and the spins have a Gaussian field of variance `h² + r` and the confinement
`κ ‖σ‖²`. For loads less than two there is, on the whole path, a confinement `κ(θ)` in a fixed
compact subset of `(0, ∞)` for which the mean self-overlap is `ρ`. It is continuous in `θ`, up to
the ends of the path, and it minimizes the mean free energy plus `κ ρ`.

For a fixed side information `v` the energy is the one of the model without a path, with other
potentials. So the bounds for the self-overlap follow from those for random potentials.

## Main results

* `SpinGlasses.ShcherbinaTirozzi.pathEnergy`: the energy on the path.
* `SpinGlasses.exists_confining_path`: the energy of the path is confined uniformly in `θ` and `κ`,
  and continuous in both.
* `SpinGlasses.exists_path_confinement`: the function `κ`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Function
open scoped SpinGlasses.ConstraintOverlaps SpinGlasses.DisorderNotation

namespace SpinGlasses

variable {N M : ℕ}

namespace ShcherbinaTirozzi

/-- The argument of the constraint `k` at the point `θ = (t, Q, r)` of the path, without the
variable that is averaged inside the partition function:
`√((1 - t) / N) ∑ i, g k i σ i + √Q v k`. -/
noncomputable def pathField (θ : ℝ × ℝ × ℝ) (ω : PathDis[N, M]) (σ : ℝ^N) (k : Fin M) :
    ℝ :=
  (√N)⁻¹ * √(1 - θ.1) * ∑ i, ω.1 k i * σ i + √θ.2.1 * ω.2.1 k

theorem pathField_def (θ : ℝ × ℝ × ℝ) (ω : PathDis[N, M]) (σ : ℝ^N) (k : Fin M) :
    pathField θ ω σ k =
      (√N)⁻¹ * √(1 - θ.1) * ∑ i, ω.1 k i * σ i + √θ.2.1 * ω.2.1 k := rfl

/-- **The energy on the path** from the model at `θ = 0` to independent spins and constraints at
`θ = (1, q, r)`: the potentials are averaged over a Gaussian variable of variance `t ρ - Q`, and the
spins have a Gaussian field of variance `h² + r` and the confinement `κ ‖σ‖²`. -/
noncomputable def pathEnergy (u : Fin M → ℝ → ℝ) (h ρ : ℝ) (θ : ℝ × ℝ × ℝ) (κ : ℝ)
    (ω : PathDis[N, M]) (σ : ℝ^N) : ℝ :=
  (∑ k, Real.log (∫ ξ, Real.exp (u k (pathField θ ω σ k + √(θ.1 * ρ - θ.2.1) * ξ))
    ∂gaussianReal 0 1)) + √(h ^ 2 + θ.2.2) * ∑ i, ω.2.2 i * σ i - κ * ‖σ‖ ^ 2

theorem pathEnergy_def (u : Fin M → ℝ → ℝ) (h ρ : ℝ) (θ : ℝ × ℝ × ℝ) (κ : ℝ)
    (ω : PathDis[N, M]) (σ : ℝ^N) : pathEnergy u h ρ θ κ ω σ =
      (∑ k, Real.log (∫ ξ, Real.exp (u k (pathField θ ω σ k + √(θ.1 * ρ - θ.2.1) * ξ))
        ∂gaussianReal 0 1)) + √(h ^ 2 + θ.2.2) * ∑ i, ω.2.2 i * σ i - κ * ‖σ‖ ^ 2 := rfl

end ShcherbinaTirozzi

open ShcherbinaTirozzi

/-- **Uniform confinement and continuity on the path.** The energy of the path, as a function of the
point `θ = (t, Q, r)` and of the confinement `κ ∈ [κ₀, κ₁]`, satisfies the hypotheses of the
continuity theorems for disorder averages of Gibbs averages. -/
theorem exists_confining_path (hN : 0 < N) {κ₀ κ₁ h ρ r₁ D : ℝ} (hκ₀ : 0 < κ₀) (hρ : 0 ≤ ρ)
    (hr₁ : 0 ≤ r₁) (hD : 0 ≤ D) {l : NNReal} {u : Fin M → ℝ → ℝ} (hu : ∀ k, LipschitzWith l (u k))
    (hu0 : ∀ k y, u k y ≤ 0) (huD : ∀ k y, -D * (1 + |y|) ≤ u k y) :
    ∃ (C : ℝ) (S : PathDis[N, M] → ℝ), 0 ≤ C ∧ (∀ ω, 1 ≤ S ω) ∧
      (∀ n : ℕ, Integrable (fun ω => S ω ^ n) pathLaw[N, M]) ∧
      (∀ θ κ, Measurable (uncurry (pathEnergy (N := N) u h ρ θ κ))) ∧
      (∀ p ∈ adaptiveRegion 0 ρ r₁ ×ˢ Icc κ₀ κ₁, ∀ (ω : PathDis[N, M]) σ,
        pathEnergy u h ρ p.1 p.2 ω σ ≤ C * S ω * ‖σ‖ - κ₀ * ‖σ‖ ^ 2) ∧
      (∀ p ∈ adaptiveRegion 0 ρ r₁ ×ˢ Icc κ₀ κ₁, ∀ (ω : PathDis[N, M]) σ,
        ‖σ‖ ≤ 1 → -(C * S ω) ≤ pathEnergy u h ρ p.1 p.2 ω σ) ∧
      ∀ (ω : PathDis[N, M]) σ, ContinuousOn (fun p : (ℝ × ℝ × ℝ) × ℝ =>
        pathEnergy u h ρ p.1 p.2 ω σ) (adaptiveRegion 0 ρ r₁ ×ˢ Icc κ₀ κ₁) := by
  have hN1 : (√N)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (Real.one_le_sqrt.2 (by exact_mod_cast hN))
  have b1 := Real.sqrt_nonneg ρ
  have b2 := Real.sqrt_nonneg (h ^ 2 + r₁)
  have hb (p : (ℝ × ℝ × ℝ) × ℝ) (hp : p ∈ adaptiveRegion 0 ρ r₁ ×ˢ Icc κ₀ κ₁) :
      |(√N)⁻¹ * √(1 - p.1.1)| ≤ 1 + √ρ + √(h ^ 2 + r₁) ∧
        |√p.1.2.1| ≤ 1 + √ρ + √(h ^ 2 + r₁) ∧
        |√(p.1.1 * ρ - p.1.2.1)| ≤ 1 + √ρ + √(h ^ 2 + r₁) ∧
        |√(h ^ 2 + p.1.2.2)| ≤ 1 + √ρ + √(h ^ 2 + r₁) := by
    obtain ⟨h1, h2, h3⟩ := mem_adaptiveRegion_zero.1 hp.1
    have h4 := mul_le_of_le_one_left hρ h1.2
    have h5 := Real.sqrt_le_sqrt (h2.2.trans h4)
    have h6 : √(p.1.1 * ρ - p.1.2.1) ≤ √ρ := Real.sqrt_le_sqrt (by linarith only [h4, h2.1])
    have h7 := Real.sqrt_le_sqrt
      (add_le_add_right (h3.2.trans (mul_le_of_le_one_left hr₁ h1.2)) (h ^ 2))
    have h8 := (mul_le_of_le_one_right (inv_nonneg.2 (Real.sqrt_nonneg (N : ℝ)))
      (Real.sqrt_le_one.2 (by linarith only [h1.1] : 1 - p.1.1 ≤ 1))).trans hN1
    rw [abs_of_nonneg (by positivity), abs_of_nonneg (Real.sqrt_nonneg _),
      abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg (Real.sqrt_nonneg _)]
    exact ⟨by linarith only [h8, b1, b2], by linarith only [h5, b2], by linarith only [h6, b2],
      by linarith only [h7, b1]⟩
  obtain ⟨C, S, hC, hS1, hSm, hem, hc, hl, hcont⟩ := exists_confining_random_constraints
    (T := (ℝ × ℝ × ℝ) × ℝ) (s := adaptiveRegion 0 ρ r₁ ×ˢ Icc κ₀ κ₁) (κ₀ := κ₀) (κ₁ := κ₁)
    (L := 1) (B := 1 + √ρ + √(h ^ 2 + r₁)) hκ₀ (by positivity) (X := fun i (σ : ℝ^N) => σ i)
    (by fun_prop) (fun i σ => PiLp.norm_apply_le σ i) (q := fun σ => ‖σ‖ ^ 2) (by fun_prop)
    (fun _ => le_rfl) (fun σ hσ => pow_le_one₀ (norm_nonneg _) hσ) hu hu0 hD huD
    (α := fun p => (√N)⁻¹ * √(1 - p.1.1)) (β := fun p => √p.1.2.1)
    (δ := fun p => √(p.1.1 * ρ - p.1.2.1)) (γ := fun p => √(h ^ 2 + p.1.2.2)) (κ := fun p => p.2)
    ⟨by fun_prop, fun p hp => (hb p hp).1⟩ ⟨by fun_prop, fun p hp => (hb p hp).2.1⟩
    ⟨by fun_prop, fun p hp => (hb p hp).2.2.1⟩ ⟨by fun_prop, fun p hp => (hb p hp).2.2.2⟩
    ⟨by fun_prop, fun p hp => hp.2⟩ (Y := fun p => pathField p.1)
    (fun p ω σ k => pathField_def p.1 ω σ k)
    (e := fun p => pathEnergy u h ρ p.1 p.2)
    fun p ω σ => pathEnergy_def u h ρ p.1 p.2 ω σ
  exact ⟨C, S, hC, hS1, hSm, fun θ κ => hem (θ, κ), hc, hl, hcont⟩

/-- **The self-overlap on the path is the self-overlap for random potentials.** For a fixed side
information `v` the potentials are `x ↦ log 𝔼 exp u k (√(1 - t) x + √Q v k + √(t ρ - Q) ξ)`. -/
private theorem integral_path_selfOverlap_eq {κ h ρ : ℝ} {θ : ℝ × ℝ × ℝ} {u : Fin M → ℝ → ℝ}
    {W : (Fin M → ℝ) → Fin M → ℝ → ℝ}
    (hW : ∀ v k x, W v k x = Real.log (∫ ξ, Real.exp (u k (√(1 - θ.1) * x + √θ.2.1 * v k +
      √(θ.1 * ρ - θ.2.1) * ξ)) ∂gaussianReal 0 1))
    (hi : Integrable (fun ω => ∫ σ, (N : ℝ)⁻¹ * ‖σ‖ ^ 2
      ∂volume.tilted (pathEnergy u h ρ θ κ ω)) pathLaw[N, M]) :
    ∫ ω, ∫ σ, (N : ℝ)⁻¹ * ‖σ‖ ^ 2 ∂volume.tilted (pathEnergy u h ρ θ κ ω)
        ∂pathLaw[N, M] =
      ∫ v, selfOverlap[N, M, κ, √(h ^ 2 + θ.2.2), W v]
        ∂(Measure.pi fun _ : Fin M => gaussianReal 0 1) := by
  rw [integral_prod _ hi, hi.integral_integral_prod_left_comm]
  refine integral_congr_ae (ae_of_all _ fun v => integral_congr_ae (ae_of_all _ fun d => ?_))
  have h1 : pathEnergy u h ρ θ κ (d.1, v, d.2) =
      fun σ => -shcherbinaTirozziHamiltonian κ √(h ^ 2 + θ.2.2) (W v) d.1 d.2 σ := by
    funext σ
    simp only [pathEnergy_def, pathField_def, shcherbinaTirozziHamiltonian, hW,
      mul_left_comm (√(1 - θ.1)), mul_assoc]
    ring
  simp only [h1]

/-- The hypotheses on the random potentials of the path. -/
private theorem path_potential_bounds {ρ D t Q : ℝ} (hD : 0 ≤ D) (hQ : Q ≤ ρ) (hw : t * ρ - Q ≤ ρ)
    (ht : 0 ≤ t) {l : NNReal} {u : Fin M → ℝ → ℝ} (hu : ∀ k, LipschitzWith l (u k))
    (hu0 : ∀ k y, u k y ≤ 0) (huD : ∀ k y, -D * (1 + |y|) ≤ u k y)
    {W : (Fin M → ℝ) → Fin M → ℝ → ℝ}
    (hW : ∀ v k x, W v k x = Real.log (∫ ξ, Real.exp (u k (√(1 - t) * x + √Q * v k +
      √(t * ρ - Q) * ξ)) ∂gaussianReal 0 1)) {b : (Fin M → ℝ) → Fin M → ℝ}
    (hb : ∀ v k, b v k = D * (1 + |√Q * v k| + |√(t * ρ - Q)|)) :
    (∀ k, Measurable fun z : (Fin M → ℝ) × ℝ => W z.1 k z.2) ∧ (∀ v k x, W v k x ≤ 0) ∧
      (∀ k, Integrable (fun v => b v k) (Measure.pi fun _ : Fin M => gaussianReal 0 1)) ∧
      (∀ k, ∫ v, b v k ∂(Measure.pi fun _ : Fin M => gaussianReal 0 1) ≤ D * (1 + 2 * √ρ)) ∧
      (∀ v k x, -b v k * (1 + |x|) ≤ W v k x) ∧
      ∀ v k, ((∀ y, 0 ≤ y → -D ≤ u k y) ∨ ∀ y, y ≤ 0 → -D ≤ u k y) →
        (∀ x, 0 ≤ x → -b v k ≤ W v k x) ∨ ∀ x, x ≤ 0 → -b v k ≤ W v k x := by
  have hs (v k) := neg_mul_le_log_integral_exp_comp_shift (hu k) (huD k) (Real.sqrt_nonneg (1 - t))
    (Real.sqrt_le_one.2 (by linarith only [ht])) hD (hb v k)
  simp only [← hW] at hs
  have hv (k : Fin M) : Integrable (fun v : Fin M → ℝ => |v k|)
      (Measure.pi fun _ => gaussianReal 0 1) :=
    integrable_comp_eval (μ := fun _ : Fin M => gaussianReal 0 1) (i := k) (f := fun x : ℝ => |x|)
      IsGaussian.integrable_id.abs
  have hbi (k) : Integrable (fun v => b v k) (Measure.pi fun _ : Fin M => gaussianReal 0 1) := by
    simp only [hb, abs_mul]
    exact (((integrable_const 1).add ((hv k).const_mul _)).add (integrable_const _)).const_mul D
  refine ⟨fun k => ?_, fun v k x => ?_, hbi, fun k => ?_, fun v k => (hs v k).1,
    fun v k => (hs v k).2⟩
  · simp only [hW]
    exact ((continuous_smoothedPotential (hu k)).1.comp (by fun_prop :
      Continuous fun z : (Fin M → ℝ) × ℝ =>
        (√(1 - t) * z.2 + √Q * z.1 k, √(t * ρ - Q)))).measurable
  · rw [hW]
    exact log_integral_exp_nonpos (ae_of_all _ fun ξ => hu0 k _)
  · have h1 : ∫ v : Fin M → ℝ, |v k| ∂(Measure.pi fun _ => gaussianReal 0 1) ≤ 1 :=
      (integral_comp_eval (μ := fun _ : Fin M => gaussianReal 0 1) (i := k)
        (f := fun x : ℝ => |x|) (by fun_prop)).trans_le integral_abs_gaussianReal_le_one
    have h2 (v : Fin M → ℝ) : b v k ≤ D * (1 + √ρ + √ρ * |v k|) := by
      rw [hb, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg (Real.sqrt_nonneg _)]
      refine mul_le_mul_of_nonneg_left ?_ hD
      linarith only [Real.sqrt_le_sqrt hw,
        mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hQ) (abs_nonneg (v k))]
    refine (integral_mono (hbi k) (((integrable_const (1 + √ρ)).add
      ((hv k).const_mul √ρ)).const_mul D) h2).trans ?_
    simp only [Pi.add_apply]
    rw [integral_const_mul, integral_const_add_of_isProbabilityMeasure _ _ _ ((hv k).const_mul _),
      integral_const_mul]
    exact mul_le_mul_of_nonneg_left (by
      linarith only [mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg ρ)]) hD

/-- The choice of the confinement for a fixed size, from bounds of the mean self-overlap at `κ₀` and
at `κ₁`. This is `exists_continuousOn_confinement_second_moment_eq` with the normalization `N⁻¹`. -/
private theorem exists_confinement_of_mean_bounds {κ₀ κ₁ ρ C : ℝ} {K : Set (ℝ × ℝ × ℝ)}
    {S : PathDis[N, M] → ℝ} {e : ℝ × ℝ × ℝ → ℝ → PathDis[N, M] → ℝ^N → ℝ} (hN : 0 < N)
    (hκ₀ : 0 < κ₀) (hκ : κ₀ ≤ κ₁) (hC : 0 ≤ C) (hS1 : ∀ ω, 1 ≤ S ω)
    (hS : Integrable S pathLaw[N, M]) (hS2 : Integrable (fun ω => S ω ^ 2) pathLaw[N, M])
    (hem : ∀ θ κ, Measurable (uncurry (e θ κ)))
    (hc : ∀ p ∈ K ×ˢ Icc κ₀ κ₁, ∀ ω σ, e p.1 p.2 ω σ ≤ C * S ω * ‖σ‖ - κ₀ * ‖σ‖ ^ 2)
    (hl : ∀ p ∈ K ×ˢ Icc κ₀ κ₁, ∀ ω σ, ‖σ‖ ≤ 1 → -(C * S ω) ≤ e p.1 p.2 ω σ)
    (hcont : ∀ ω σ, ContinuousOn (fun p : (ℝ × ℝ × ℝ) × ℝ => e p.1 p.2 ω σ) (K ×ˢ Icc κ₀ κ₁))
    (he0 : ∀ θ κ ω σ, e θ κ ω σ = e θ 0 ω σ - κ * ‖σ‖ ^ 2)
    (hc₀ : ∀ θ ∈ K, ρ ≤ ∫ ω, ∫ σ, (N : ℝ)⁻¹ * ‖σ‖ ^ 2 ∂volume.tilted (e θ κ₀ ω) ∂pathLaw[N, M])
    (hc₁ : ∀ θ ∈ K, ∫ ω, ∫ σ, (N : ℝ)⁻¹ * ‖σ‖ ^ 2 ∂volume.tilted (e θ κ₁ ω) ∂pathLaw[N, M] ≤ ρ) :
    ∃ κ : ℝ × ℝ × ℝ → ℝ, ContinuousOn κ K ∧ ∀ θ ∈ K, κ θ ∈ Icc κ₀ κ₁ ∧
      ∫ ω, ∫ σ, (N : ℝ)⁻¹ * ‖σ‖ ^ 2 ∂volume.tilted (e θ (κ θ) ω) ∂pathLaw[N, M] = ρ := by
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  have hc0 (ω σ) : ContinuousOn (fun θ : ℝ × ℝ × ℝ => e θ 0 ω σ) K := by
    have h1 : ContinuousOn (fun θ : ℝ × ℝ × ℝ => e θ κ₀ ω σ + κ₀ * ‖σ‖ ^ 2) K :=
      ((hcont ω σ).comp (f := fun θ => (θ, κ₀)) (by fun_prop)
        fun θ hθ => ⟨hθ, le_rfl, hκ⟩).add continuousOn_const
    exact h1.congr fun θ _ => by dsimp only; rw [he0 θ κ₀]; ring
  simp only [integral_const_mul, le_inv_mul_iff₀ hN0, inv_mul_le_iff₀ hN0] at hc₀ hc₁
  obtain ⟨κ, hκc, hκm⟩ := exists_continuousOn_confinement_second_moment_eq
    (μ := (volume : Measure (ℝ^N))) (P := pathLaw[N, M]) (s := K) (c := N * ρ)
    hκ₀ hκ hC hS1 hS hS2 (e₀ := fun θ => e θ 0)
    (fun θ _ => hem θ 0) (fun θ hθ κ hκ ω σ => (he0 θ κ ω σ).symm.trans_le (hc (θ, κ) ⟨hθ, hκ⟩ ω σ))
    (fun θ hθ κ hκ ω σ hσ => (hl (θ, κ) ⟨hθ, hκ⟩ ω σ hσ).trans_eq (he0 θ κ ω σ)) hc0
    (fun θ hθ => by simpa only [← he0] using hc₀ θ hθ)
    fun θ hθ => by simpa only [← he0] using hc₁ θ hθ
  refine ⟨κ, hκc, fun θ hθ => ⟨(hκm θ hθ).1, ?_⟩⟩
  have h1 := (hκm θ hθ).2.1
  simp only [← he0] at h1
  simp only [integral_const_mul]
  exact (inv_mul_eq_iff_eq_mul₀ hN0.ne').2 h1

/-- **A confinement with the self-overlap `ρ` minimizes the free energy plus `κ ρ`** over all
`κ > 0`, at every point of the path. This is the convexity in `κ`. -/
theorem path_freeEnergy_add_mul_le_of_selfOverlap_eq (hN : 0 < N) {h ρ r₁ D κ κ' : ℝ} (hρ : 0 ≤ ρ)
    (hr₁ : 0 ≤ r₁) (hD : 0 ≤ D) {l : NNReal} {u : Fin M → ℝ → ℝ} (hu : ∀ k, LipschitzWith l (u k))
    (hu0 : ∀ k y, u k y ≤ 0) (huD : ∀ k y, -D * (1 + |y|) ≤ u k y)
    {θ : ℝ × ℝ × ℝ} (hθ : θ ∈ adaptiveRegion 0 ρ r₁) (hκ : 0 < κ) (hκ' : 0 < κ')
    (hm : ∫ ω, ∫ σ, (N : ℝ)⁻¹ * ‖σ‖ ^ 2 ∂volume.tilted (pathEnergy u h ρ θ κ ω)
      ∂pathLaw[N, M] = ρ) :
    (N : ℝ)⁻¹ * (∫ ω, Real.log (∫ σ, Real.exp (pathEnergy u h ρ θ κ ω σ)) ∂pathLaw[N, M]) + κ * ρ ≤
      (N : ℝ)⁻¹ * (∫ ω, Real.log (∫ σ, Real.exp (pathEnergy u h ρ θ κ' ω σ)) ∂pathLaw[N, M]) +
        κ' * ρ := by
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  obtain ⟨C, S, hC, hS1, hSm, hem, hc, hl, -⟩ := exists_confining_path (κ₀ := min κ κ')
    (κ₁ := max κ κ') (h := h) hN (lt_min hκ hκ') hρ hr₁ hD hu hu0 huD
  have he0 (κ : ℝ) (ω : PathDis[N, M]) (σ : ℝ^N) : pathEnergy u h ρ θ κ ω σ =
      pathEnergy u h ρ θ 0 ω σ - κ * ‖σ‖ ^ 2 := by
    simp only [pathEnergy_def]; ring
  have key := (strictAntiOn_integral_second_moment_and_sub_mul_le
    (μ := (volume : Measure (ℝ^N))) (P := pathLaw[N, M])
    (s := Icc (min κ κ') (max κ κ')) (lt_min hκ hκ') hC hS1 (by simpa only [pow_one] using hSm 1)
    (hSm 2) (e₀ := pathEnergy u h ρ θ 0) (hem θ 0)
    (fun κ hκ ω σ => (he0 κ ω σ).symm.trans_le (hc (θ, κ) ⟨hθ, hκ⟩ ω σ))
    (fun κ hκ ω σ hσ => (hl (θ, κ) ⟨hθ, hκ⟩ ω σ hσ).trans_eq (he0 κ ω σ))).2 κ
    ⟨min_le_left _ _, le_max_left _ _⟩ κ' ⟨min_le_right _ _, le_max_right _ _⟩
  simp only [← he0] at key
  simp only [integral_const_mul] at hm
  rw [(inv_mul_eq_iff_eq_mul₀ hN0.ne').1 hm] at key
  have h1 := mul_le_mul_of_nonneg_left key (inv_pos.2 hN0).le
  have h2 : (N : ℝ)⁻¹ * ((κ - κ') * (N * ρ)) = (κ - κ') * ρ := by field_simp
  rw [h2] at h1
  linarith only [h1]

/-- **The confinement on the whole path.** Let the load be at most `a < 2`, and let the potentials
be Lipschitz with `-D (1 + |y|) ≤ u k y ≤ 0`. If `a` is not less than one, let `u k ≥ -D` on a
half-line. Then there are
`0 < κ₀ ≤ κ₁`, which depend only on `a`, `D`, `h₀`, `r₁`, `ρ₀` and `ρ₁`, such that for all large
`N`, all `ρ ∈ [ρ₀, ρ₁]` and all points `θ = (t, Q, r)` with `0 ≤ t ≤ 1`, `0 ≤ Q ≤ t ρ` and
`0 ≤ r ≤ t r₁` the mean self-overlap is `ρ` at some `κ θ ∈ [κ₀, κ₁]`. The function `κ` is
continuous, and `κ θ` minimizes the mean free energy plus `κ ρ` over all `κ > 0`. -/
theorem exists_path_confinement {a : ℝ} (ha : a < 2) {D : ℝ} (hD : 0 ≤ D) (h₀ ρ₁ : ℝ) {r₁ ρ₀ : ℝ}
    (hr₁ : 0 ≤ r₁) (hρ₀ : 0 < ρ₀) :
    ∃ κ₀ κ₁ : ℝ, 0 < κ₀ ∧ κ₀ ≤ κ₁ ∧ ∃ N₀ : ℕ, 0 < N₀ ∧ ∀ (N M : ℕ) (h ρ : ℝ) (l : NNReal)
      (u : Fin M → ℝ → ℝ),
      N₀ ≤ N → (M : ℝ) ≤ a * N → |h| ≤ h₀ → ρ ∈ Icc ρ₀ ρ₁ → (∀ k, LipschitzWith l (u k)) →
      (∀ k y, u k y ≤ 0) → (∀ k y, -D * (1 + |y|) ≤ u k y) →
      (a < 1 ∨ ∀ k, (∀ y, 0 ≤ y → -D ≤ u k y) ∨ ∀ y, y ≤ 0 → -D ≤ u k y) →
      ∃ κ : ℝ × ℝ × ℝ → ℝ, ContinuousOn κ (adaptiveRegion 0 ρ r₁) ∧
        ∀ θ ∈ adaptiveRegion 0 ρ r₁, κ θ ∈ Icc κ₀ κ₁ ∧
          ∫ ω, ∫ σ, (N : ℝ)⁻¹ * ‖σ‖ ^ 2 ∂volume.tilted (pathEnergy u h ρ θ (κ θ) ω)
            ∂pathLaw[N, M] = ρ ∧
          ∀ κ', 0 < κ' →
            (N : ℝ)⁻¹ * (∫ ω, Real.log (∫ σ, Real.exp (pathEnergy u h ρ θ (κ θ) ω σ))
              ∂pathLaw[N, M]) + κ θ * ρ ≤
            (N : ℝ)⁻¹ * (∫ ω, Real.log (∫ σ, Real.exp (pathEnergy u h ρ θ κ' ω σ)) ∂pathLaw[N, M]) +
              κ' * ρ := by
  obtain ⟨κ₀, κ₁, hκ₀, hκ, N₀, hN₀, H⟩ := exists_lt_integral_selfOverlap_lt.{0} ha
    (D := D * (1 + 2 * √ρ₁)) (by positivity) (√(h₀ ^ 2 + r₁)) ρ₁ hρ₀
  refine ⟨κ₀, κ₁, hκ₀, hκ, N₀, hN₀, fun N M h ρ l u hN hM hh hρ hu hu0 huD hu1 => ?_⟩
  have hN1 : 0 < N := hN₀.trans_le hN
  have hρ0 : 0 ≤ ρ := hρ₀.le.trans hρ.1
  obtain ⟨C, S, hC, hS1, hSm, hem, hc, hl, hcont⟩ := exists_confining_path (κ₁ := κ₁) hN1 hκ₀ hρ0
    hr₁ hD hu hu0 huD
  have hend (θ) (hθ : θ ∈ adaptiveRegion 0 ρ r₁) (κ) (hκ : κ ∈ Icc κ₀ κ₁) :
      ∫ ω, ∫ σ, (N : ℝ)⁻¹ * ‖σ‖ ^ 2 ∂volume.tilted (pathEnergy u h ρ θ κ ω) ∂pathLaw[N, M] =
        ∫ v, selfOverlap[N, M, κ, √(h ^ 2 + θ.2.2), fun k x => Real.log (∫ ξ, Real.exp
          (u k (√(1 - θ.1) * x + √θ.2.1 * v k + √(θ.1 * ρ - θ.2.1) * ξ)) ∂gaussianReal 0 1)]
          ∂(Measure.pi fun _ : Fin M => gaussianReal 0 1) :=
    integral_path_selfOverlap_eq (fun _ _ _ => rfl)
      (integrable_integral_tilted_of_confining (m := 2) (L := (N : ℝ)⁻¹) hκ₀ hC hS1 (hSm 2)
        (hem θ κ) (hc (θ, κ) ⟨hθ, hκ⟩) (hl (θ, κ) ⟨hθ, hκ⟩) (Y := fun _ σ => (N : ℝ)⁻¹ * ‖σ‖ ^ 2)
        (((measurable_snd.norm.pow_const 2).const_mul _).stronglyMeasurable) fun ω σ => by
          rw [Real.norm_of_nonneg (by positivity)]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
            (by linarith only) 2) (by positivity))
  have hends (θ) (hθ : θ ∈ adaptiveRegion 0 ρ r₁) := by
    obtain ⟨h1, h2, h3⟩ := mem_adaptiveRegion_zero.1 hθ
    have h4 := mul_le_of_le_one_left hρ0 h1.2
    have h5 : h ^ 2 ≤ h₀ ^ 2 := sq_le_sq' (abs_le.1 hh).1 (abs_le.1 hh).2
    obtain ⟨p1, p2, p3, p4, p5, p6⟩ := path_potential_bounds (t := θ.1) (Q := θ.2.1) hD
      (h2.2.trans h4) (by linarith only [h4, h2.1]) h1.1 hu hu0 huD
      (fun _ _ _ => rfl) fun _ _ => rfl
    exact H N M (√(h ^ 2 + θ.2.2)) (Fin M → ℝ) (Measure.pi fun _ => gaussianReal 0 1) _ _ hN hM
      (by
        rw [abs_of_nonneg (Real.sqrt_nonneg _)]
        exact Real.sqrt_le_sqrt (add_le_add h5 (h3.2.trans (mul_le_of_le_one_left hr₁ h1.2))))
      p1 p2 p3 (fun k => (p4 k).trans (mul_le_mul_of_nonneg_left (by
        linarith only [Real.sqrt_le_sqrt hρ.2]) hD)) p5 (hu1.imp_right fun h v k => p6 v k (h k))
  have hc₀ (θ) (hθ : θ ∈ adaptiveRegion 0 ρ r₁) :=
    (hend θ hθ κ₀ ⟨le_rfl, hκ⟩).symm ▸ (hends θ hθ).1
  have hc₁ (θ) (hθ : θ ∈ adaptiveRegion 0 ρ r₁) :=
    (hend θ hθ κ₁ ⟨hκ, le_rfl⟩).symm ▸ (hends θ hθ).2
  obtain ⟨κ, hκc, hκm⟩ := exists_confinement_of_mean_bounds hN1 hκ₀ hκ hC hS1
    (by simpa only [pow_one] using hSm 1) (hSm 2) hem hc hl hcont
    (fun θ κ ω σ => by simp only [pathEnergy_def]; ring) (fun θ hθ => hρ.2.trans (hc₀ θ hθ).le)
    fun θ hθ => (hc₁ θ hθ).le.trans hρ.1
  exact ⟨κ, hκc, fun θ hθ => ⟨(hκm θ hθ).1, (hκm θ hθ).2, fun κ' hκ' =>
    path_freeEnergy_add_mul_le_of_selfOverlap_eq hN1 hρ0 hr₁ hD hu hu0 huD hθ
      (hκ₀.trans_le (hκm θ hθ).1.1) hκ' (hκm θ hθ).2⟩⟩

end SpinGlasses
