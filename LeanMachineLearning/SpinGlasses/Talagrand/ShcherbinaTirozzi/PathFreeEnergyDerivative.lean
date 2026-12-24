/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Gibbs.RandomConstraintPathVariance

/-!
# The derivative of the free energy on the interpolation path of the Shcherbina–Tirozzi model

At the time `t` the constraint `k` of the path is
`u k (√((1 - t) / N) ∑ i, g k i σ i + √(Q t) v k + √(t ρ - Q t) ξ)`, where `ξ` is a Gaussian
variable which is averaged inside the partition function. The spins have a Gaussian field of
variance `h² + R t` and the confinement `κ ‖σ‖²`. The functions `Q` and `R` are the integrals of
the slopes of the path. This is the path of `exists_integral_path_overlaps_sub_sq_le_of_time`. The
theorem below is the sum rule in differential form: with `S₁₂ = N⁻¹ ∑ k, ⟨u'⟩ ⟨u'⟩` and
`S₁₁ = N⁻¹ ∑ k, ⟨u'' + u'²⟩`,

`F' = R' (ρ - Q') / 2 + 𝔼⟨(S₁₂ - R') (R₁₂ - Q')⟩ / 2 - 𝔼⟨S₁₁ (R₁₁ - ρ)⟩ / 2 + R' 𝔼(⟨R₁₁⟩ - ρ) / 2`.

## Main results

* `SpinGlasses.hasDerivAt_path_freeEnergy`: this formula.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped RealInnerProductSpace

namespace SpinGlasses

variable {N M : ℕ}

/-- The law of the disorder `(g, v, g₀)`, with independent standard Gaussian entries. -/
local notation "pathLaw[" N ", " M "]" => Measure.prod
  (Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin N => gaussianReal 0 1)
  (Measure.prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)
    (Measure.pi fun _ : Fin N => gaussianReal 0 1))

/-- **The derivative of the free energy on the interpolation path.** The potentials `u k` are
nonpositive with at most linear growth, and have two derivatives bounded by `D`. The time is
`t < 1`, the functions `Q` and `R` are continuously differentiable near `t`, and each of the
variances `Q`, `t ρ - Q` and `h² + R` is positive at `t` or vanishes near `t`. The functions `A k`
and `T k` are the means of `u k'` and `u k'' + (u k')²` over the variable `ξ`, and `G ω` is the
Gibbs measure at `t`. No convexity is used, and `κ > 0` does not depend on `t`. -/
theorem hasDerivAt_path_freeEnergy {κ h ρ D t : ℝ} (hN : 0 < N) (hκ : 0 < κ) (ht : t < 1)
    {u : Fin M → ℝ → ℝ} (hu : ∀ k, Differentiable ℝ (u k))
    (hu' : ∀ k, Differentiable ℝ (deriv (u k))) (hu0 : ∀ k y, u k y ≤ 0)
    (huD : ∀ k y, -D * (1 + |y|) ≤ u k y) (hD : ∀ k y, |deriv (u k) y| ≤ D)
    (hD₂ : ∀ k y, |deriv (deriv (u k)) y| ≤ D) {Q Q' R R' : ℝ → ℝ}
    (hQ : ∀ᶠ r in 𝓝 t, HasDerivAt Q (Q' r) r ∧ ContinuousAt Q' r)
    (hR : ∀ᶠ r in 𝓝 t, HasDerivAt R (R' r) r ∧ ContinuousAt R' r)
    (hQ0 : 0 < Q t ∨ ∀ᶠ r in 𝓝 t, Q r = 0) (hw0 : 0 < t * ρ - Q t ∨ ∀ᶠ r in 𝓝 t, r * ρ - Q r = 0)
    (hR0 : 0 < h ^ 2 + R t ∨ ∀ᶠ r in 𝓝 t, h ^ 2 + R r = 0) {A T : Fin M → ℝ → ℝ}
    (hA : ∀ k y, A k y = ∫ ξ, deriv (u k) (y + √(t * ρ - Q t) * ξ)
      ∂(gaussianReal 0 1).tilted fun ξ => u k (y + √(t * ρ - Q t) * ξ))
    (hT : ∀ k y, T k y = ∫ ξ, (deriv (deriv (u k)) (y + √(t * ρ - Q t) * ξ) +
        deriv (u k) (y + √(t * ρ - Q t) * ξ) ^ 2)
      ∂(gaussianReal 0 1).tilted fun ξ => u k (y + √(t * ρ - Q t) * ξ))
    {Y : ℝ → (Fin M → Fin N → ℝ) × (Fin M → ℝ) × (Fin N → ℝ) → EuclideanSpace ℝ (Fin N) →
      Fin M → ℝ}
    (hY : ∀ r ω σ k, Y r ω σ k = (√N)⁻¹ * √(1 - r) * ∑ i, ω.1 k i * σ i + √(Q r) * ω.2.1 k)
    {e : ℝ → (Fin M → Fin N → ℝ) × (Fin M → ℝ) × (Fin N → ℝ) → EuclideanSpace ℝ (Fin N) → ℝ}
    (he : ∀ r ω σ, e r ω σ = (∑ k, Real.log (∫ ξ, Real.exp (u k (Y r ω σ k + √(r * ρ - Q r) * ξ))
      ∂gaussianReal 0 1)) + √(h ^ 2 + R r) * ∑ i, ω.2.2 i * σ i - κ * ‖σ‖ ^ 2)
    {G : (Fin M → Fin N → ℝ) × (Fin M → ℝ) × (Fin N → ℝ) → Measure (EuclideanSpace ℝ (Fin N))}
    (hG : ∀ ω, G ω = volume.tilted (e t ω)) :
    HasDerivAt (fun r => (N : ℝ)⁻¹ * ∫ ω, Real.log (∫ σ, Real.exp (e r ω σ)) ∂pathLaw[N, M])
      (∫ ω, (R' t * (ρ - Q' t) / 2 +
        (1 / 2 * (∫ z, ((N : ℝ)⁻¹ * (∑ k, A k (Y t ω z.1 k) * A k (Y t ω z.2 k)) - R' t) *
            ((N : ℝ)⁻¹ * ⟪z.1, z.2⟫ - Q' t) ∂(G ω).prod (G ω)) -
          1 / 2 * (∫ σ, (N : ℝ)⁻¹ * (∑ k, T k (Y t ω σ k)) * ((N : ℝ)⁻¹ * ‖σ‖ ^ 2 - ρ) ∂G ω) +
          R' t / 2 * ((∫ σ, (N : ℝ)⁻¹ * ‖σ‖ ^ 2 ∂G ω) - ρ))) ∂pathLaw[N, M]) t := by
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have hY' (r ω σ k) : Y r ω σ k = √((1 - r) / N) * ∑ i, ω.1 k i * σ i + √(Q r) * ω.2.1 k := by
    rw [hY, Real.sqrt_div' _ hN'.le, div_eq_inv_mul]
  have key := hasDerivAt_integral_log_integral_exp_sum_rule
    (volume : Measure (EuclideanSpace ℝ (Fin N))) hκ (X := fun i σ => σ i) (by fun_prop)
    (fun i σ => PiLp.norm_apply_le σ i) (q := fun σ => κ * ‖σ‖ ^ 2) (by fun_prop)
    (fun _ => le_rfl) (L := κ)
    (fun σ hσ => mul_le_of_le_one_right hκ.le (pow_le_one₀ (norm_nonneg _) hσ)) hu hu' hu0 huD hD
    hD₂ (a := fun r => (1 - r) / N) (a' := fun _ => -(N : ℝ)⁻¹) (b := Q) (b' := Q')
    (w := fun r => r * ρ - Q r) (w' := fun r => ρ - Q' r) (s := fun r => h ^ 2 + R r) (s' := R')
    ⟨.inl (div_pos (sub_pos.2 ht) hN'), .of_forall fun r => ⟨?_, continuousAt_const⟩⟩
    ⟨hQ0, hQ⟩ ⟨hw0, hQ.mono fun r hr => ⟨?_, continuousAt_const.sub hr.2⟩⟩
    ⟨hR0, hR.mono fun r hr => ⟨hr.1.const_add _, hr.2⟩⟩ hA hT hY' he hG rfl (add_sub_cancel _ _)
  · refine key.congr_deriv (integral_congr_ae (ae_of_all _ fun ω => ?_))
    simp only [EuclideanSpace.real_norm_sq_eq, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
      mul_comm]
  · exact (((hasDerivAt_id r).const_sub 1).div_const (N : ℝ)).congr_deriv (by
      rw [neg_div, one_div])
  · exact (((hasDerivAt_id r).mul_const ρ).sub hr.1).congr_deriv (by rw [one_mul])

end SpinGlasses
