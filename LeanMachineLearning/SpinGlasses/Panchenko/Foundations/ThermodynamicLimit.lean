/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Probability.Gibbs.ZeroTemperatureFreeEnergy
import LeanMachineLearning.SpinGlasses.Panchenko.Foundations.FreeEnergy
public import Mathlib.Topology.Order.OrderClosed
public import LeanMachineLearning.ForMathlib.MeasureTheory.Order.MeasurableArg
public import Mathlib.Probability.Distributions.Gaussian.Real
import LeanMachineLearning.SpinGlasses.Basic

/-!
# Monotonicity in the temperature and the zero-temperature limit

For a random energy `H` on the hypercube with partition function `Z(β) = ∑_σ exp (β H(σ))` and free
energy `F_N(β) = N⁻¹ 𝔼 log Z(β)` ([Panchenko, 2013, §1.1]):

* **Lyapunov monotonicity.**  `β ↦ β⁻¹ (F_N(β) - log 2)` is non-decreasing on `(0, ∞)`.  With the
  uniform probability measure `μ₀` on the configurations, `β⁻¹ (log Z(β) - N log 2)` is
  `log ‖exp H‖_{L^β(μ₀)}`, which increases with the exponent `β` (the power-mean inequality).
* **Thermodynamic limit.**  If `F_N(β) → F(β)` for every `β > 0`, the monotonicity passes to the
  limit, `β ↦ β⁻¹ (F(β) - log 2)` is non-decreasing, because a pointwise limit of monotone functions
  is monotone.
* **Zero-temperature limit** ([Panchenko, 2013, Eq. (1.10)]).  If `F_N(β) → F(β)` for every
  `β > 0`, then `N⁻¹ 𝔼 max_σ H(σ)` converges, and `β⁻¹ F(β)` converges to the same limit as
  `β → ∞`.  The ground-state energy is not assumed to converge: the estimate
  `|(N β)⁻¹ 𝔼 log Z(β) - N⁻¹ 𝔼 max_σ H(σ)| ≤ log 2 / β` of `FreeEnergy.lean` makes it a uniform
  limit, see `exists_tendsto_of_dist_le_of_tendsto`.

The existence of the limit `F_N(β) → F(β)` is the hypothesis `h_lim` of these results.  It is
discharged, for the SK model and for the mixed `p`-spin models with even `p` and `p = 1`, by the
Guerra–Toninelli superadditivity of `SpinGlasses/Panchenko/Foundations/GuerraToninelli.lean`
(`SpinGlasses.sk_tendsto_free_energy`, `SpinGlasses.mixedPSpin_tendsto_free_energy`).

No definition is introduced.  The statements for an energy on any finite set, deterministic or
random, are in `ForMathlib/Probability/Gibbs/ZeroTemperatureFreeEnergy.lean`.  This file treats the
hypercube and a *family* of hypercube models (indexed by any type `κ` with a filter `l`, e.g.
`κ = ℕ`, `l = atTop`, `ι N = Fin N`), whose measurability and integrability hypotheses are
discharged for the SK model with Gaussian disorder.

## Main declarations

* `SpinGlasses.monotoneOn_inv_mul_free_energy_sub_log_two`: the hypercube form.
* `SpinGlasses.monotoneOn_inv_mul_limit_sub_log_two`,
  `SpinGlasses.exists_tendsto_ground_state_energy`: the thermodynamic and zero-temperature limits
  for a family of hypercube models.
* `SpinGlasses.sk_monotoneOn_inv_mul_limit_sub_log_two`,
  `SpinGlasses.sk_exists_tendsto_ground_state_energy`: the SK instances.

## References

* [D. Panchenko, *The Sherrington-Kirkpatrick Model*, Springer, 2013], §1.1.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Matrix Topology

namespace SpinGlasses

section Hypercube

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {H : Ω → (ι → ℤˣ) → ℝ}

/-- **Monotonicity of the free energy in the temperature** ([Panchenko, 2013, §1.1]): for a
random energy on the hypercube with integrable coordinates, with `F_N(β) = N⁻¹ 𝔼 log Z(β)`,
`β ↦ β⁻¹ (F_N(β) - log 2)` is non-decreasing on `(0, ∞)`. -/
theorem monotoneOn_inv_mul_free_energy_sub_log_two
    (hint : ∀ σ, Integrable (fun ω => H ω σ) μ) :
    MonotoneOn (fun β => β⁻¹ * ((Fintype.card ι : ℝ)⁻¹ *
      ∫ ω, Real.log (∑ σ, Real.exp (β * H ω σ)) ∂μ - Real.log 2)) (Set.Ioi 0) := by
  rcases Nat.eq_zero_or_pos (Fintype.card ι) with h0 | hpos
  · intro β₁ (hβ₁ : 0 < β₁) β₂ _ hle
    simp only [h0, Nat.cast_zero, inv_zero, zero_mul, zero_sub, mul_neg, neg_le_neg_iff]
    exact mul_le_mul_of_nonneg_right (inv_anti₀ hβ₁ hle) (Real.log_pos one_lt_two).le
  have hN : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 hpos
  have key : ∀ β : ℝ, 0 < β → β⁻¹ * ((Fintype.card ι : ℝ)⁻¹ *
      ∫ ω, Real.log (∑ σ, Real.exp (β * H ω σ)) ∂μ - Real.log 2) = (Fintype.card ι : ℝ)⁻¹ *
        (β⁻¹ * (∫ ω, Real.log (∑ σ, Real.exp (β * H ω σ)) ∂μ -
          Real.log (Fintype.card (ι → ℤˣ)))) := fun β hβ => by
    rw [log_card_spin_configurations]
    field_simp
  intro β₁ hβ₁ β₂ hβ₂ hle
  simp only [key β₁ hβ₁, key β₂ hβ₂]
  exact mul_le_mul_of_nonneg_left
    (monotoneOn_inv_mul_integral_log_sum_exp_sub_log_card hint hβ₁ hβ₂ hle)
    (inv_nonneg.2 hN.le)

end Hypercube

section Limit

variable {κ : Type*} {l : Filter κ} [l.NeBot] {ι : κ → Type*} [∀ k, Fintype (ι k)]
  [∀ k, DecidableEq (ι k)] {Ω : κ → Type*} [∀ k, MeasurableSpace (Ω k)]
  {μ : ∀ k, Measure (Ω k)} [∀ k, IsProbabilityMeasure (μ k)] {H : ∀ k, Ω k → (ι k → ℤˣ) → ℝ}
  (hint : ∀ k σ, Integrable (fun ω => H k ω σ) (μ k))

include hint

/-- **Monotonicity survives the thermodynamic limit.** For a family of hypercube models `H k`
(e.g. `k = N → ∞` along `atTop`, `ι N = Fin N`), if the free energies
`F_k(β) = |ι k|⁻¹ 𝔼 log Z_k(β)` converge to `F(β)` for every `β > 0`, then
`β ↦ β⁻¹ (F(β) - log 2)` is non-decreasing on `(0, ∞)`. -/
theorem monotoneOn_inv_mul_limit_sub_log_two {F : ℝ → ℝ}
    (h_lim : ∀ β > 0, Tendsto (fun k => (Fintype.card (ι k) : ℝ)⁻¹ *
      ∫ ω, Real.log (∑ σ, Real.exp (β * H k ω σ)) ∂(μ k)) l (𝓝 (F β))) :
    MonotoneOn (fun β => β⁻¹ * (F β - Real.log 2)) (Set.Ioi 0) :=
  monotoneOn_of_frequently_monotoneOn_of_tendsto
    (F := fun k β => β⁻¹ * ((Fintype.card (ι k) : ℝ)⁻¹ *
      ∫ ω, Real.log (∑ σ, Real.exp (β * H k ω σ)) ∂(μ k) - Real.log 2))
    (Eventually.of_forall fun k =>
      monotoneOn_inv_mul_free_energy_sub_log_two (hint k)).frequently
    fun β hβ => ((h_lim β hβ).sub_const _).const_mul _

/-- **The zero-temperature limit** ([Panchenko, 2013, Eq. (1.10)]). For a family of hypercube
models, if the free energies `F_k(β) = |ι k|⁻¹ 𝔼 log Z_k(β)` converge to `F(β)` for every
`β > 0`, then the ground-state energies `|ι k|⁻¹ 𝔼 max_σ H_k(σ)` converge to some `E₀`, and
`β⁻¹ F(β) → E₀` as `β → ∞`.  The convergence of the ground-state energies is not an assumption. -/
theorem exists_tendsto_ground_state_energy {F : ℝ → ℝ}
    (h_lim : ∀ β > 0, Tendsto (fun k => (Fintype.card (ι k) : ℝ)⁻¹ *
      ∫ ω, Real.log (∑ σ, Real.exp (β * H k ω σ)) ∂(μ k)) l (𝓝 (F β))) :
    ∃ E₀, Tendsto (fun k => (Fintype.card (ι k) : ℝ)⁻¹ * ∫ ω, (H k ω).max ∂(μ k)) l (𝓝 E₀) ∧
      Tendsto (fun β => β⁻¹ * F β) atTop (𝓝 E₀) :=
  exists_tendsto_mul_integral_max hint (fun _ => by positivity) (C := Real.log 2) (fun k => by
    rw [log_card_spin_configurations, ← mul_assoc]
    exact mul_le_of_le_one_left (Real.log_nonneg one_le_two) inv_mul_le_one) h_lim

end Limit

section SK

variable (H : ∀ N : ℕ, (Fin N → Fin N → ℝ) → (Fin N → ℤˣ) → ℝ)
  (hH : ∀ N G σ, H N G σ = (Real.sqrt N)⁻¹ *
    ((fun i => ((σ i : ℤ) : ℝ)) ⬝ᵥ (Matrix.of G *ᵥ fun i => ((σ i : ℤ) : ℝ))))
  {F : ℝ → ℝ}

include hH

/-- **Monotonicity survives the thermodynamic limit, SK model:** for the Hamiltonian
`H N G σ = (√N)⁻¹ * (σ ⬝ᵥ (G *ᵥ σ))` with standard Gaussian disorder `G`, if
`N⁻¹ 𝔼 log Z_N(β) → F(β)` for every `β > 0`, then `β ↦ β⁻¹ (F(β) - log 2)` is non-decreasing. -/
theorem sk_monotoneOn_inv_mul_limit_sub_log_two
    (h_lim : ∀ β > 0, Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * ∫ G, Real.log (∑ σ, Real.exp (β * H N G σ))
      ∂(Measure.pi fun _ : Fin N => Measure.pi fun _ : Fin N => gaussianReal 0 1)) atTop
      (𝓝 (F β))) :
    MonotoneOn (fun β => β⁻¹ * (F β - Real.log 2)) (Set.Ioi 0) :=
  monotoneOn_inv_mul_limit_sub_log_two (ι := fun N : ℕ => Fin N) (l := atTop) (H := H)
    (μ := fun N : ℕ => Measure.pi fun _ : Fin N => Measure.pi fun _ : Fin N => gaussianReal 0 1)
    (fun N σ => by simpa only [hH, Fintype.card_fin] using (sk_measurable_integrable σ).2)
    (fun β hβ => by simpa only [Fintype.card_fin] using h_lim β hβ)

/-- **The zero-temperature limit, SK model** ([Panchenko, 2013, Eq. (1.10)]): if
`N⁻¹ 𝔼 log Z_N(β) → F(β)` for every `β > 0`, then `N⁻¹ 𝔼 max_σ H_N(σ)` converges to some `E₀` and
`β⁻¹ F(β) → E₀` as `β → ∞`. -/
theorem sk_exists_tendsto_ground_state_energy
    (h_lim : ∀ β > 0, Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * ∫ G, Real.log (∑ σ, Real.exp (β * H N G σ))
      ∂(Measure.pi fun _ : Fin N => Measure.pi fun _ : Fin N => gaussianReal 0 1)) atTop
      (𝓝 (F β))) :
    ∃ E₀, Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * ∫ G, (H N G).max
      ∂(Measure.pi fun _ : Fin N => Measure.pi fun _ : Fin N => gaussianReal 0 1)) atTop
        (𝓝 E₀) ∧ Tendsto (fun β => β⁻¹ * F β) atTop (𝓝 E₀) := by
  simpa only [Fintype.card_fin] using
    exists_tendsto_ground_state_energy (ι := fun N : ℕ => Fin N) (l := atTop)
      (μ := fun N : ℕ => Measure.pi fun _ : Fin N => Measure.pi fun _ : Fin N => gaussianReal 0 1)
      (H := H)
      (fun N σ => by simpa only [hH, Fintype.card_fin] using (sk_measurable_integrable σ).2)
      (F := F) (fun β hβ => by simpa only [Fintype.card_fin] using h_lim β hβ)

end SK

end SpinGlasses
