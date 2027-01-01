/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Analysis.Convex.BoundedSupportingSlope
import LeanMachineLearning.ForMathlib.Analysis.Cesaro
import LeanMachineLearning.ForMathlib.LinearAlgebra.Matrix.PosSemidefPowerSeries
import LeanMachineLearning.SpinGlasses.Panchenko.Foundations.GuerraToninelli
import LeanMachineLearning.SpinGlasses.Panchenko.Foundations.MixedPSpin
import LeanMachineLearning.SpinGlasses.Panchenko.ParisiFormula.GuerraBound
public import LeanMachineLearning.SpinGlasses.Panchenko.ParisiFormula.OverlapLawFunctional
public import LeanMachineLearning.SpinGlasses.Panchenko.ParisiFormula.PerturbedIncrement
import LeanMachineLearning.SpinGlasses.Panchenko.ParisiFormula.PerturbedOverlapLaw
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.FiniteTilted
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Units
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.IntegrationByParts.GaussianVector
public import LeanMachineLearning.ForMathlib.MeasureTheory.Order.MeasurableArg
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
import LeanMachineLearning.ForMathlib.Analysis.Calculus.SeriesWithinSet
import LeanMachineLearning.ForMathlib.LinearAlgebra.Matrix.PosSemidef
import LeanMachineLearning.SpinGlasses.Basic
import LeanMachineLearning.SpinGlasses.Panchenko.Foundations.ThermodynamicLimit
import LeanMachineLearning.SpinGlasses.Panchenko.ParisiFormula.WeightedSetInterpolation

/-!
# The Parisi formula

Let `H N` be centered Gaussian Hamiltonians on `{-1, 1}^N` with the covariance `N ξ(R)`, where `R`
is the overlap and `ξ(x) = ∑ₚ a p x^p` with `a p ≥ 0`. Then `N⁻¹ 𝔼 log ∑_σ exp H_N(σ)` converges to
the infimum of the Parisi functional (Panchenko, Theorem 3.1). All `p ≥ 1` are allowed, odd and
even.

The upper bound is Guerra's bound. For the lower bound, the Hamiltonian is perturbed such that its
overlaps satisfy the Ghirlanda–Guerra identities in the limit. The increment of the perturbed free
energy is, up to `o(1)`, a continuous functional of the law of the overlap array
(Aizenman–Sims–Starr). This functional is at least the infimum of the Parisi functional on all laws
that satisfy the identities. So the increments are asymptotically at least the infimum, and their
averages are the free energies.

## Main declarations

* `SpinGlasses.exists_continuousMap_le_perturbed_increment`: the increments of the free energy are
  bounded below by a continuous functional of the law of the overlap array.
* `SpinGlasses.eventually_parisiInfimum_sub_le_inv_mul_integral_log_sum_exp`: the lower bound.
* `SpinGlasses.tendsto_inv_mul_integral_log_sum_exp_parisiInfimum`: the Parisi formula for every `ξ`
  that is convex on `[0, 1]` and for which the matrices in the argument are positive semidefinite.
* `SpinGlasses.tendsto_inv_mul_integral_log_sum_exp_parisiInfimum_of_tsum`: the Parisi formula for
  `ξ(x) = ∑ₚ a p x^p`.
* `SpinGlasses.mixedPSpin_tendsto_parisiInfimum`: the Parisi formula for the mixed `p`-spin
  Hamiltonian.
* `SpinGlasses.mixedPSpin_limsup_le_parisiFunctional`: Guerra's bound for this Hamiltonian.
* `SpinGlasses.mixedPSpin_tendsto_ground_state_energy`: the ground-state energy converges.

## References

* [D. Panchenko, *The Sherrington-Kirkpatrick Model*, Springer, 2013], Sections 3.1 and 3.6.
* [M. Talagrand, *The Parisi formula*, Ann. of Math. 163, 2006].
* [D. Panchenko, *The Parisi formula for mixed p-spin models*, Ann. Probab. 42, 2014].
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Set Function
open scoped Matrix

namespace SpinGlasses

open scoped IsingPerturbation

/-- **The increments of the free energy are bounded below by a functional of the overlaps**
(Panchenko, Section 3.6). Under the assumptions of the lower bound in the Parisi formula there is a
continuous functional `Φ` of the law of the overlap array with two properties. Its values at the
laws with the Ghirlanda–Guerra identities are at least the infimum of the Parisi functional. For the
Hamiltonians `H N` with a perturbation of the size `s N`, where `s (N + 1) ^ 2 - s N ^ 2 → 0`, the
increments of the mean free energy are eventually at least `Φ Λ - δ`, uniformly in the parameters
`y`. Here `Λ` is the law of the overlap array for a perturbed Gaussian Hamiltonian with the
covariance `(N + 1) ξ(N R / (N + 1))`. -/
theorem exists_continuousMap_le_perturbed_increment {ξ ξ' : ℝ → ℝ}
    (hξ : ∀ x ∈ Icc (-1 : ℝ) 1, HasDerivWithinAt ξ (ξ' x) (Icc (-1) 1) x)
    (hξ' : ContinuousOn ξ' (Icc (-1) 1))
    (hconv : ∀ a ∈ Icc (0 : ℝ) 1, ∀ b ∈ Icc (0 : ℝ) 1, ξ b + ξ' b * (a - b) ≤ ξ a)
    (h0 : ξ 0 = 0) (h0' : 0 ≤ ξ' 0)
    (hpsd : ∀ N : ℕ, (Matrix.of fun σ τ : Fin N → ℤˣ =>
      ((N : ℝ) + 1) * ξ (N * overlap[N, σ, τ] / (N + 1))).PosSemidef)
    (hpsd' : ∀ N : ℕ, (Matrix.of fun σ τ : Fin N → ℤˣ => ξ' overlap[N, σ, τ]).PosSemidef)
    (hpsdθ : ∀ N : ℕ, (Matrix.of fun σ τ : Fin N → ℤˣ =>
      overlap[N, σ, τ] * ξ' overlap[N, σ, τ] - ξ overlap[N, σ, τ]).PosSemidef)
    {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)] {μ : ∀ N, Measure (Ω N)}
    {H : ∀ N, Ω N → (Fin N → ℤˣ) → ℝ} (hH : ∀ N, 0 < N → HasGaussianLaw (fun ω σ => H N ω σ) (μ N))
    (hH0 : ∀ N, 0 < N → ∀ σ, ∫ ω, H N ω σ ∂μ N = 0)
    (hHc : ∀ N, 0 < N → ∀ σ τ, ∫ ω, H N ω σ * H N ω τ ∂μ N = N * ξ overlap[N, σ, τ]) :
    ∃ Φ : C(ProbabilityMeasure (ℕ → ℕ → ℝ), ℝ),
      (∀ Γ : ProbabilityMeasure (ℕ → ℕ → ℝ), IsGhirlandaGuerraOverlapLaw 1 Γ.toMeasure →
        parisiInfimum ξ' (fun x => x * ξ' x - ξ x) ≤ Φ Γ) ∧
      ∀ {s : ℕ → ℝ}, (∀ N, 0 ≤ s N) → Tendsto (fun N => s (N + 1) ^ 2 - s N ^ 2) atTop (𝓝 0) →
        ∀ δ > 0, ∀ᶠ N : ℕ in atTop, ∀ y : ℕ → ℝ, (∀ q, y q ∈ Icc (1 : ℝ) 2) →
          ∀ Λ : ProbabilityMeasure (ℕ → ℕ → ℝ), Λ.toMeasure =
            (((multivariateGaussian 0 (Matrix.of fun σ τ : Fin N → ℤˣ =>
              ((N : ℝ) + 1) * ξ (N * overlap[N, σ, τ] / (N + 1)))).prod tensorField[N]).bind
                fun ω => Measure.infinitePi fun _ : ℕ => Measure.count.tilted fun σ =>
                  ω.1 σ + perturbation[N, s N, y, σ, ω.2]).map
                    (fun σ k k' => overlap[N, σ k, σ k']) →
          Φ Λ - δ ≤ ∫ ω, Real.log (∑ σ, Real.exp (H (N + 1) ω.1 σ +
              perturbation[N + 1, s (N + 1), y, σ, ω.2])) ∂((μ (N + 1)).prod tensorField[N + 1]) -
            ∫ ω, Real.log (∑ σ, Real.exp (H N ω.1 σ + perturbation[N, s N, y, σ, ω.2]))
              ∂((μ N).prod tensorField[N]) := by
  have hcont : ContinuousOn ξ (Icc (-1) 1) := fun x hx => (hξ x hx).continuousWithinAt
  obtain ⟨Φ, hΦ, hΦ'⟩ := exists_continuousMap_eq_parisiFunctional (Cz := ξ')
    (Cy := fun x => x * ξ' x - ξ x) hξ' ((continuousOn_id.mul hξ').sub hcont)
    (monotoneOn_of_forall_add_mul_sub_le fun x hx y hy => hconv y hy x hx)
    (monotoneOn_mul_sub_of_forall_add_mul_sub_le (fun x hx y hy => hconv y hy x hx)
      fun x hx => hx.1) h0' (by simp [h0])
  have hR1 : ∀ {N : ℕ}, 0 < N → ∀ σ : Fin N → ℤˣ, overlap[N, σ, σ] = 1 := fun hN =>
    inv_mul_units_dotProduct_self (by simp) (by positivity)
  refine ⟨Φ, fun Γ hΓ => parisiInfimum_le hΦ' hΓ, fun {s} hs0 hs2 δ hδ => ?_⟩
  filter_upwards [eventually_abs_integral_log_sum_exp_perturbed_increment_sub_le
    (H := fun N σ ω => H N ω σ) hξ hξ' hs0 hs2 hH
    (fun N => hasGaussianLaw_ofLp_multivariateGaussian (Matrix.of fun σ τ : Fin N → ℤˣ =>
      ((N : ℝ) + 1) * ξ (N * overlap[N, σ, τ] / (N + 1))))
    (fun N => hasGaussianLaw_ofLp_multivariateGaussian (Matrix.of fun σ τ : Fin N → ℤˣ =>
      ξ' overlap[N, σ, τ]))
    (fun N => hasGaussianLaw_ofLp_multivariateGaussian (Matrix.of fun σ τ : Fin N → ℤˣ =>
      overlap[N, σ, τ] * ξ' overlap[N, σ, τ] - ξ overlap[N, σ, τ])) hH0
    (fun N => TauCeti.Probability.integral_eval_multivariateGaussian 0 _)
    (fun N => TauCeti.Probability.integral_eval_multivariateGaussian 0 _)
    (fun N => TauCeti.Probability.integral_eval_multivariateGaussian 0 _) hHc
    (fun N => integral_mul_eval_multivariateGaussian (hpsd N))
    (fun N => integral_mul_eval_multivariateGaussian (hpsd' N))
    (fun N => integral_mul_eval_multivariateGaussian (hpsdθ N)) hδ, eventually_gt_atTop 0]
    with N hN hN0 y hy Λ hΛ
  let G : (EuclideanSpace ℝ (Fin N → ℤˣ) × ∀ q : ℕ, (Fin (q + 1) → Fin N) → ℝ) →
      Measure (Fin N → ℤˣ) := fun ω =>
    Measure.count.tilted fun σ => ω.1 σ + perturbation[N, s N, y, σ, ω.2]
  have hGp : ∀ ω, IsProbabilityMeasure (G ω) := fun ω => isProbabilityMeasure_tilted .of_finite
  have hm : Measurable (uncurry fun (σ : Fin N → ℤˣ) (ω : EuclideanSpace ℝ (Fin N → ℤˣ)) =>
      ω σ) :=
    measurable_from_prod_countable_right fun σ => by simp only [uncurry]; fun_prop
  have h := hΦ (Fin N → ℤˣ) (fun σ τ => overlap[N, σ, τ]) (measurable_of_finite _)
    overlap_mem_Icc (hR1 hN0) _ _ G (measurable_count_tilted _ fun σ =>
      Measurable.add (by fun_prop) ((measurable_tsum_dotProduct _).comp measurable_snd))
    (EuclideanSpace ℝ (Fin N → ℤˣ)) _
    (fun σ ω => ω σ) (EuclideanSpace ℝ (Fin N → ℤˣ)) _
    (fun σ ω => ω σ) hm (hasGaussianLaw_ofLp_multivariateGaussian _).isGaussianProcess
    (TauCeti.Probability.integral_eval_multivariateGaussian 0 _)
    (integral_mul_eval_multivariateGaussian (hpsd' N)) hm
    (hasGaussianLaw_ofLp_multivariateGaussian _).isGaussianProcess
    (TauCeti.Probability.integral_eval_multivariateGaussian 0 _)
    (integral_mul_eval_multivariateGaussian (hpsdθ N)) Λ
    hΛ
  rw [h]
  exact (sub_eq_neg_add _ _).trans_le (le_sub_iff_add_le.1 (abs_le.1 (hN y hy)).1)

/-- **The lower bound in the Parisi formula** (Panchenko, Section 3.6). Let `ξ` be a function on
`[-1, 1]` with a continuous derivative `ξ'`, convex on `[0, 1]`, with `ξ(0) = 0` and `ξ'(0) ≥ 0`.
Suppose that for every `N` there are Gaussian fields on `{-1, 1}^N` with the covariances
`(N + 1) ξ(N R / (N + 1))`, `ξ'(R)` and `R ξ'(R) - ξ(R)`, that is, these matrices are positive
semidefinite. If `H N` are centered Gaussian Hamiltonians with the covariance `N ξ(R)`, then
eventually `N⁻¹ 𝔼 log ∑_σ exp H_N(σ)` is at least the infimum of the Parisi functional minus `ε`. -/
theorem eventually_parisiInfimum_sub_le_inv_mul_integral_log_sum_exp {ξ ξ' : ℝ → ℝ}
    (hξ : ∀ x ∈ Icc (-1 : ℝ) 1, HasDerivWithinAt ξ (ξ' x) (Icc (-1) 1) x)
    (hξ' : ContinuousOn ξ' (Icc (-1) 1))
    (hconv : ∀ a ∈ Icc (0 : ℝ) 1, ∀ b ∈ Icc (0 : ℝ) 1, ξ b + ξ' b * (a - b) ≤ ξ a)
    (h0 : ξ 0 = 0) (h0' : 0 ≤ ξ' 0)
    (hpsd : ∀ N : ℕ, (Matrix.of fun σ τ : Fin N → ℤˣ =>
      ((N : ℝ) + 1) * ξ (N * overlap[N, σ, τ] / (N + 1))).PosSemidef)
    (hpsd' : ∀ N : ℕ, (Matrix.of fun σ τ : Fin N → ℤˣ => ξ' overlap[N, σ, τ]).PosSemidef)
    (hpsdθ : ∀ N : ℕ, (Matrix.of fun σ τ : Fin N → ℤˣ =>
      overlap[N, σ, τ] * ξ' overlap[N, σ, τ] - ξ overlap[N, σ, τ]).PosSemidef)
    {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)] {μ : ∀ N, Measure (Ω N)}
    {H : ∀ N, Ω N → (Fin N → ℤˣ) → ℝ} (hH : ∀ N, 0 < N → HasGaussianLaw (fun ω σ => H N ω σ) (μ N))
    (hH0 : ∀ N, 0 < N → ∀ σ, ∫ ω, H N ω σ ∂μ N = 0)
    (hHc : ∀ N, 0 < N → ∀ σ τ, ∫ ω, H N ω σ * H N ω τ ∂μ N = N * ξ overlap[N, σ, τ])
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, parisiInfimum ξ' (fun x => x * ξ' x - ξ x) - ε ≤
      (N : ℝ)⁻¹ * ∫ ω, Real.log (∑ σ, Real.exp (H N ω σ)) ∂μ N := by
  obtain ⟨s, hs0, hst, hs4, hs2⟩ := exists_tendsto_atTop_and_tendsto_sq_sub_sq
  have hcont : ContinuousOn ξ (Icc (-1) 1) := fun x hx => (hξ x hx).continuousWithinAt
  obtain ⟨Φ, hΦ, hinc⟩ := exists_continuousMap_le_perturbed_increment hξ hξ' hconv h0 h0' hpsd hpsd'
    hpsdθ hH hH0 hHc
  obtain ⟨L, hL⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  have hR1 : ∀ {N : ℕ}, 0 < N → ∀ σ : Fin N → ℤˣ, overlap[N, σ, σ] = 1 := fun hN =>
    inv_mul_units_dotProduct_self (by simp) (by positivity)
  -- the mean free energy of the perturbed system, as a function of the parameters
  let u : ℕ → (ℕ → ℝ) → ℝ := fun N y => ∫ ω, Real.log (∑ σ, Real.exp (H N ω.1 σ +
    perturbation[N, s N, y, σ, ω.2])) ∂((μ N).prod tensorField[N])
  let F : ℕ → ℝ := fun N => ∫ ω, Real.log (∑ σ, Real.exp (H N ω σ)) ∂μ N
  have hu : ∀ {N : ℕ}, 0 < N → Integrable (u N) _ ∧ _ := fun {N} hN =>
    have := (hH N hN).isProbabilityMeasure
    integrable_and_integral_perturbed_free_energy_le hN (hs0 N) fun σ =>
      ((hH N hN).eval σ).integrable
  have key := eventually_le_integral_of_forall_isGhirlandaGuerraOverlapLaw (l := atTop)
    (P₀ := fun N : ℕ => multivariateGaussian 0 (Matrix.of fun σ τ : Fin N → ℤˣ =>
      ((N : ℝ) + 1) * ξ (N * overlap[N, σ, τ] / (N + 1))))
    (X := fun N ω σ => ω σ) (V := fun N : ℕ => ((N : ℝ) + 1) * L) (s := s)
    (c := fun N σ q => tensor[N, σ, q]) (K := fun N σ τ => overlap[N, σ, τ])
    (fun N => hasGaussianLaw_ofLp_multivariateGaussian _) (fun N σ => by fun_prop)
    (fun N σ => by
      simp only [sq]
      rw [integral_mul_eval_multivariateGaussian (hpsd N)]
      have hN : (0 : ℝ) < N + 1 := by positivity
      refine mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hL _ ?_)) hN.le
      have := overlap_mem_Icc σ σ
      exact ⟨(le_div_iff₀ hN).2 (by nlinarith [this.1]),
        (div_le_iff₀ hN).2 (by nlinarith [this.2])⟩)
    (fun _ _ => 0) hst (by simpa [mul_div_right_comm] using hs4.mul_const L)
    (fun N => tensor_dotProduct_tensor) ((eventually_gt_atTop 0).mono fun N hN => hR1 hN)
    (fun _ _ _ => rfl) (Φ := Φ) hΦ
    (A := fun N y => u (N + 1) y - u N y) ((eventually_gt_atTop 0).mono fun N hN =>
      (hu N.succ_pos).1.sub (hu hN).1) (fun δ hδ => (hinc hs0 hs2 δ hδ).mono fun N h y hy Λ hΛ =>
      h y hy Λ (hΛ.trans (by simp only [add_zero]))) (half_pos (half_pos hε))
  have h1 := Eventually.sub_le_inv_mul_of_le_sub
    (u := fun N => ∫ y, u N y ∂uniformParameters[ℕ])
    ((key.and (eventually_gt_atTop 0)).mono fun N hN => hN.1.trans_eq
      (integral_sub (hu N.succ_pos).1 (hu hN.2).1)) (half_pos (half_pos hε))
  have h2 := (Tendsto.div_natCast_of_tendsto_sub (u := fun N => s N ^ 2)
    hs2).eventually_le_const (half_pos hε)
  filter_upwards [h1, h2, eventually_gt_atTop 0] with N hN1 hN2 hN
  have h3 := mul_le_mul_of_nonneg_left (hu hN).2 (show 0 ≤ (N : ℝ)⁻¹ by positivity)
  rw [mul_add, inv_mul_eq_div _ (s N ^ 2)] at h3
  linarith

/-- The number `parisiInfimum` is the greatest lower bound of the values of the Parisi functional:
the set of the values is nonempty and bounded below. -/
theorem isGLB_parisiInfimum {Cz Cy : ℝ → ℝ}
    (hCz : ContinuousOn Cz (Icc (-1) 1)) (hCy : ContinuousOn Cy (Icc (-1) 1))
    (hzm : MonotoneOn Cz (Icc 0 1)) (hym : MonotoneOn Cy (Icc 0 1)) (hz0 : 0 ≤ Cz 0)
    (hy0 : Cy 0 = 0) :
    IsGLB {x | ∃ (r : ℕ) (ζ q : ℕ → ℝ), (∀ p < r, 0 < ζ p) ∧ (∀ p < r, ζ p < 1) ∧
      StrictMonoOn ζ (Iio r) ∧ StrictMonoOn q (Iic r) ∧ q 0 = 0 ∧ q r = 1 ∧
      x = parisiFunctional Cz Cy r ζ q} (parisiInfimum Cz Cy) := by
  obtain ⟨Φ, -, hΦ⟩ := exists_continuousMap_eq_parisiFunctional hCz hCy hzm hym hz0 hy0
  exact isGLB_csInf (nonempty_parisiFunctional _ _) (bddBelow_parisiFunctional hΦ)

/-- **The Parisi formula for a general covariance function** `ξ`. The hypotheses on `ξ` are those of
`eventually_parisiInfimum_sub_le_inv_mul_integral_log_sum_exp`. They hold for every power series
with nonnegative coefficients `a p` such that `a 0 = 0` and `∑ p a p < ∞`. -/
theorem tendsto_inv_mul_integral_log_sum_exp_parisiInfimum {ξ ξ' : ℝ → ℝ}
    (hξ : ∀ x ∈ Icc (-1 : ℝ) 1, HasDerivWithinAt ξ (ξ' x) (Icc (-1) 1) x)
    (hξ' : ContinuousOn ξ' (Icc (-1) 1))
    (hconv : ∀ a ∈ Icc (0 : ℝ) 1, ∀ b ∈ Icc (0 : ℝ) 1, ξ b + ξ' b * (a - b) ≤ ξ a)
    (h0 : ξ 0 = 0) (h0' : 0 ≤ ξ' 0)
    (hpsd : ∀ N : ℕ, (Matrix.of fun σ τ : Fin N → ℤˣ =>
      ((N : ℝ) + 1) * ξ (N * overlap[N, σ, τ] / (N + 1))).PosSemidef)
    (hpsd' : ∀ N : ℕ, (Matrix.of fun σ τ : Fin N → ℤˣ => ξ' overlap[N, σ, τ]).PosSemidef)
    (hpsdθ : ∀ N : ℕ, (Matrix.of fun σ τ : Fin N → ℤˣ =>
      overlap[N, σ, τ] * ξ' overlap[N, σ, τ] - ξ overlap[N, σ, τ]).PosSemidef)
    {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)] {μ : ∀ N, Measure (Ω N)}
    {H : ∀ N, Ω N → (Fin N → ℤˣ) → ℝ} (hH : ∀ N, 0 < N → HasGaussianLaw (fun ω σ => H N ω σ) (μ N))
    (hH0 : ∀ N, 0 < N → ∀ σ, ∫ ω, H N ω σ ∂μ N = 0)
    (hHc : ∀ N, 0 < N → ∀ σ τ, ∫ ω, H N ω σ * H N ω τ ∂μ N = N * ξ overlap[N, σ, τ]) :
    Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * ∫ ω, Real.log (∑ σ, Real.exp (H N ω σ)) ∂μ N) atTop
      (𝓝 (parisiInfimum ξ' fun x => x * ξ' x - ξ x)) := by
  obtain ⟨L, hL⟩ := isCompact_Icc.exists_bound_of_continuousOn hξ'
  have hL0 : 0 ≤ L := (norm_nonneg _).trans (hL 0 (by norm_num))
  have hξL : ∀ x ∈ Icc (-1 : ℝ) 0, -ξ x ≤ L * -x := fun x hx => by
    have h := (convex_Icc (-1 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le hξ hL
      (x := 0) (y := x) (by norm_num) ⟨hx.1, hx.2.trans zero_le_one⟩
    simp only [h0, sub_zero, Real.norm_eq_abs, abs_of_nonpos hx.2] at h
    exact (neg_le_abs _).trans h
  refine tendsto_order.2 ⟨fun m hm => ?_, fun m hm => ?_⟩
  · have h := eventually_parisiInfimum_sub_le_inv_mul_integral_log_sum_exp hξ hξ' hconv h0 h0' hpsd
      hpsd' hpsdθ hH hH0 hHc (half_pos (sub_pos.2 hm))
    filter_upwards [h] with N hN
    linarith
  · obtain ⟨_, ⟨r, ζ, q, hζ0, hζ1, hmono, hq, hq0, hqr, rfl⟩, hlt⟩ :=
      exists_lt_of_csInf_lt (nonempty_parisiFunctional _ _) hm
    obtain ⟨N₀, hN₀⟩ := exists_forall_inv_card_mul_integral_log_sum_exp_le_parisiFunctional_add.{0}
      (half_pos (sub_pos.2 hlt)) hL0
    filter_upwards [eventually_ge_atTop N₀, eventually_gt_atTop 0] with N hN hN0
    have h := hN₀ hζ0 hζ1 hmono hq.monotoneOn hq0 hqr hconv h0 h0' hξL (ι := Fin N)
      (by simpa using hN)      (H := fun σ ω => H N ω σ) (hH N hN0) (hH0 N hN0)
    simp only [Fintype.card_fin] at h
    linarith [h (hHc N hN0)]

/-- A power series with nonnegative coefficients in the overlap is a positive semidefinite
matrix. -/
theorem posSemidef_tsum_mul_overlap_pow {u : ℕ → ℝ} (h0 : ∀ p, 0 ≤ u p) (h : Summable u)
    (m : ℕ → ℕ) (N : ℕ) :
    (Matrix.of fun σ τ : Fin N → ℤˣ => ∑' p, u p * overlap[N, σ, τ] ^ m p).PosSemidef :=
  (Matrix.posSemidef_of_const_mul_dotProduct (fun (σ : Fin N → ℤˣ) i => ((σ i : ℤ) : ℝ))
    (c := (N : ℝ)⁻¹) (by positivity)).map_tsum_mul_pow h0 m fun σ τ =>
      summable_mul_pow_of_mem_Icc h.abs (overlap_mem_Icc σ τ) _

/-- The covariance of a mixed `p`-spin model is a positive semidefinite matrix. -/
theorem posSemidef_natCast_mul_tsum_overlap {u : ℕ → ℝ} (h0 : ∀ p, 0 ≤ u p) (h : Summable u)
    (N : ℕ) : (Matrix.of fun σ τ : Fin N → ℤˣ =>
      (N : ℝ) * ∑' p, u p * overlap[N, σ, τ] ^ p).PosSemidef :=
  (posSemidef_tsum_mul_overlap_pow h0 h id N).smul (N.cast_nonneg (α := ℝ))

/-- The covariance `(N + d) ξ(N R / (N + d))` of the energy of the first `N` spins in a system with
`N + d` spins is a positive semidefinite matrix, where `ξ(x) = ∑ₚ a p x^p`. -/
theorem posSemidef_add_mul_tsum_overlap_div {a : ℕ → ℝ} (ha : ∀ p, 0 ≤ a p) (hs : Summable a)
    (N : ℕ) {d : ℝ} (hd : 0 < d) : (Matrix.of fun σ τ : Fin N → ℤˣ =>
      ((N : ℝ) + d) * ∑' p, a p * (N * overlap[N, σ, τ] / (N + d)) ^ p).PosSemidef := by
  have hN : (0 : ℝ) < N + d := by positivity
  have h1 : ∀ p, ((N : ℝ) + d) * (N / (N + d)) ^ p * a p ≤ (N + d) * a p := fun p =>
    mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hN.le (pow_le_one₀ (by positivity)
      ((div_le_one hN).2 (by linarith)))) (ha p)
  have h0 : ∀ p, 0 ≤ ((N : ℝ) + d) * (N / (N + d)) ^ p * a p := fun p =>
    mul_nonneg (by positivity) (ha p)
  convert posSemidef_tsum_mul_overlap_pow h0 (.of_nonneg_of_le h0 h1 (hs.mul_left _)) id N using 1
  ext σ τ
  simp only [Matrix.of_apply, id, ← tsum_mul_left]
  exact tsum_congr fun p => by rw [mul_div_right_comm, mul_pow]; ring

/-- The covariances of the cavity method are positive semidefinite matrices: the covariance
`(N + 1) ξ(N R / (N + 1))` of the Hamiltonian `H'_N`, and the covariances `ξ'(R)` and
`R ξ'(R) - ξ(R)` of the processes in the Aizenman–Sims–Starr representation, where
`ξ(x) = ∑ₚ a p x^p`. -/
theorem posSemidef_cavity_covariances {a : ℕ → ℝ} (ha : ∀ p, 0 ≤ a p) (ha0 : a 0 = 0)
    (hs : Summable fun p : ℕ => p * a p) (N : ℕ) :
    (Matrix.of fun σ τ : Fin N → ℤˣ =>
      ((N : ℝ) + 1) * ∑' p, a p * (N * overlap[N, σ, τ] / (N + 1)) ^ p).PosSemidef ∧
    (Matrix.of fun σ τ : Fin N → ℤˣ =>
      ∑' p : ℕ, (p : ℝ) * a p * overlap[N, σ, τ] ^ (p - 1)).PosSemidef ∧
    (Matrix.of fun σ τ : Fin N → ℤˣ =>
      overlap[N, σ, τ] * (∑' p : ℕ, (p : ℝ) * a p * overlap[N, σ, τ] ^ (p - 1)) -
        ∑' p, a p * overlap[N, σ, τ] ^ p).PosSemidef := by
  have hsa := summable_of_summable_natCast_mul ha hs
  refine ⟨posSemidef_add_mul_tsum_overlap_div ha hsa N one_pos, posSemidef_tsum_mul_overlap_pow
    (fun p => mul_nonneg p.cast_nonneg (ha p)) hs (fun p => p - 1) N, ?_⟩
  · convert posSemidef_tsum_mul_overlap_pow (u := fun p : ℕ => p * a p - a p) (fun p => ?_)
      (hs.sub hsa) id N using 1
    · ext σ τ
      simp only [Matrix.of_apply, id, sub_mul]
      rw [← tsum_mul_left]
      refine (congrArg₂ _ (tsum_congr fun p => ?_) rfl).trans ((summable_mul_pow_of_mem_Icc hs.abs
        (overlap_mem_Icc σ τ) id).tsum_sub (summable_mul_pow_of_mem_Icc hsa.abs
          (overlap_mem_Icc σ τ) id)).symm
      rcases p with _ | p
      · simp
      · simp only [Nat.add_sub_cancel, id, pow_succ]
        ring
    · rcases p with _ | p
      · simp [ha0]
      · push_cast
        nlinarith [ha (p + 1), mul_nonneg p.cast_nonneg (ha (p + 1))]

/-- **The Parisi formula** (Panchenko, Theorem 3.1).  Let `ξ(x) = ∑ₚ a p x^p` with `a p ≥ 0`,
`a 0 = 0` and `∑ₚ p a p < ∞`. For any centered Gaussian Hamiltonians `H N` on `{-1, 1}^N` with the
covariance `N ξ(R)`,

`lim N⁻¹ 𝔼 log ∑_σ exp H_N(σ) = inf 𝓟(ζ, q)`,

where the infimum is over all `r` and all parameters `0 < ζ 0 < … < ζ (r - 1) < 1` and
`0 = q 0 < … < q r = 1` of the Parisi functional `𝓟`. -/
theorem tendsto_inv_mul_integral_log_sum_exp_parisiInfimum_of_tsum {a : ℕ → ℝ} (ha : ∀ p, 0 ≤ a p)
    (ha0 : a 0 = 0) (hs : Summable fun p : ℕ => p * a p) {Ω : ℕ → Type*}
    [∀ N, MeasurableSpace (Ω N)] {μ : ∀ N, Measure (Ω N)} {H : ∀ N, Ω N → (Fin N → ℤˣ) → ℝ}
    (hH : ∀ N, 0 < N → HasGaussianLaw (fun ω σ => H N ω σ) (μ N))
    (hH0 : ∀ N, 0 < N → ∀ σ, ∫ ω, H N ω σ ∂μ N = 0)
    (hHc : ∀ N, 0 < N → ∀ σ τ, ∫ ω, H N ω σ * H N ω τ ∂μ N =
      N * ∑' p, a p * overlap[N, σ, τ] ^ p) :
    Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * ∫ ω, Real.log (∑ σ, Real.exp (H N ω σ)) ∂μ N) atTop
      (𝓝 (parisiInfimum (fun x => ∑' p : ℕ, p * a p * x ^ (p - 1))
        fun x => x * (∑' p : ℕ, p * a p * x ^ (p - 1)) - ∑' p, a p * x ^ p)) := by
  have hs' : Summable fun p : ℕ => (p : ℝ) * |a p| := by simpa only [abs_of_nonneg (ha _)] using hs
  have hpsd := posSemidef_cavity_covariances ha ha0 hs
  obtain ⟨hc, -, -, -, h0, h00⟩ := continuousOn_and_monotoneOn_mixed_pSpin ha ha0 hs
  exact tendsto_inv_mul_integral_log_sum_exp_parisiInfimum (ξ := fun x => ∑' p, a p * x ^ p)
    (fun x hx => hasDerivWithinAt_tsum_mul_pow hs' hx) hc
    (fun x hx y hy => tsum_mul_pow_add_mul_sub_le ha hs hx hy)
    (by rwa [zero_mul, zero_sub, neg_eq_zero] at h00) h0
    (fun N => (hpsd N).1) (fun N => (hpsd N).2.1) (fun N => (hpsd N).2.2) hH hH0 hHc

/-- **The Parisi formula for the mixed `p`-spin model** (Panchenko, Theorem 3.1). The Hamiltonian is
`H_N(σ) = ∑ₚ β_p N^{-(p - 1)/2} ∑ g_{i₁…i_p} σ_{i₁} ⋯ σ_{i_p}` with independent standard Gaussian
coefficients, and `ξ(x) = ∑ₚ β_p² x^p`. All `p ≥ 1` are allowed. The coefficients satisfy
`∑ |β_p| < ∞` and `∑ p β_p² < ∞`; the condition `∑ 2^p β_p² < ∞` of the book implies both. -/
theorem mixedPSpin_tendsto_parisiInfimum {β : ℕ → ℝ} (hβ0 : β 0 = 0)
    (hβ : Summable fun p => |β p|) (hβ2 : Summable fun p : ℕ => p * β p ^ 2)
    {H : ∀ N : ℕ, (∀ p : ℕ, (Fin p → Fin N) → ℝ) → (Fin N → ℤˣ) → ℝ}
    (hH : ∀ N g σ, H N g σ = ∑' p, β p * ((√N)⁻¹ ^ (p - 1) *
      ∑ idx, g p idx * ∏ k, ((σ (idx k) : ℤ) : ℝ))) :
    Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * ∫ g, Real.log (∑ σ, Real.exp (H N g σ))
        ∂(Measure.infinitePi fun p : ℕ => Measure.pi fun _ : Fin p → Fin N => gaussianReal 0 1))
      atTop (𝓝 (parisiInfimum (fun x => ∑' p : ℕ, p * β p ^ 2 * x ^ (p - 1))
        fun x => x * (∑' p : ℕ, p * β p ^ 2 * x ^ (p - 1)) - ∑' p, β p ^ 2 * x ^ p)) := by
  have h := fun (N : ℕ) (hN : 0 < N) =>
    mixedPSpin_hasGaussianLaw_and_covariance hN hβ0 hβ (hH N) rfl
  exact tendsto_inv_mul_integral_log_sum_exp_parisiInfimum_of_tsum (fun p => sq_nonneg (β p))
    (by simp [hβ0]) hβ2 (fun N hN => (h N hN).1) (fun N hN => (h N hN).2.1)
    fun N hN => (h N hN).2.2

/-- **Guerra's bound for the mixed `p`-spin model** (Panchenko, Theorem 3.5): the upper limit of the
free energy is at most the Parisi functional, for all parameters `ζ`, `q`. All `p ≥ 1` are allowed.
-/
theorem mixedPSpin_limsup_le_parisiFunctional {β : ℕ → ℝ} (hβ0 : β 0 = 0)
    (hβ : Summable fun p => |β p|) (hβ2 : Summable fun p : ℕ => p * β p ^ 2)
    {H : ∀ N : ℕ, (∀ p : ℕ, (Fin p → Fin N) → ℝ) → (Fin N → ℤˣ) → ℝ}
    (hH : ∀ N g σ, H N g σ = ∑' p, β p * ((√N)⁻¹ ^ (p - 1) *
      ∑ idx, g p idx * ∏ k, ((σ (idx k) : ℤ) : ℝ)))
    {r : ℕ} {ζ q : ℕ → ℝ} (hζ0 : ∀ p < r, 0 < ζ p) (hζ1 : ∀ p < r, ζ p < 1)
    (hmono : StrictMonoOn ζ (Iio r)) (hq : MonotoneOn q (Iic r)) (hq0 : q 0 = 0) (hqr : q r = 1) :
    limsup (fun N : ℕ => (N : ℝ)⁻¹ * ∫ g, Real.log (∑ σ, Real.exp (H N g σ))
        ∂(Measure.infinitePi fun p : ℕ => Measure.pi fun _ : Fin p → Fin N => gaussianReal 0 1))
      atTop ≤ parisiFunctional (fun x => ∑' p : ℕ, p * β p ^ 2 * x ^ (p - 1))
        (fun x => x * (∑' p : ℕ, p * β p ^ 2 * x ^ (p - 1)) - ∑' p, β p ^ 2 * x ^ p) r ζ q := by
  have h := fun (N : ℕ) (hN : 0 < N) =>
    mixedPSpin_hasGaussianLaw_and_covariance hN hβ0 hβ (hH N) rfl
  have ha : ∀ p, 0 ≤ β p ^ 2 := fun p => sq_nonneg _
  have hs' : Summable fun p : ℕ => (p : ℝ) * |β p ^ 2| := by
    simpa only [abs_of_nonneg (ha _)] using hβ2
  obtain ⟨hc, -, -, -, h0, h00⟩ := continuousOn_and_monotoneOn_mixed_pSpin ha (by simp [hβ0]) hβ2
  rw [zero_mul, zero_sub, neg_eq_zero] at h00
  obtain ⟨L, hL⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  refine limsup_inv_mul_integral_log_sum_exp_le_parisiFunctional
    (ξ := fun x => ∑' p, β p ^ 2 * x ^ p) (L := L) hζ0 hζ1 hmono hq hq0 hqr
    (fun x hx y hy => tsum_mul_pow_add_mul_sub_le ha hβ2 hx hy) h00 h0
    (fun x hx => ?_) (fun N hN => (h N hN).1) (fun N hN => (h N hN).2.1)
    fun N hN => (h N hN).2.2
  have h1 := (convex_Icc (-1 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x hx => hasDerivWithinAt_tsum_mul_pow hs' hx) hL
    (x := 0) (y := x) (by norm_num) ⟨hx.1, hx.2.trans zero_le_one⟩
  simp only [h00, sub_zero, Real.norm_eq_abs, abs_of_nonpos hx.2] at h1
  exact (neg_le_abs _).trans h1

/-- **The Parisi formula at every inverse temperature** `t`: the coefficients are `t β_p`. -/
theorem mixedPSpin_tendsto_parisiInfimum_mul {β : ℕ → ℝ} (hβ0 : β 0 = 0)
    (hβ : Summable fun p => |β p|) (hβ2 : Summable fun p : ℕ => p * β p ^ 2)
    {H : ∀ N : ℕ, (∀ p : ℕ, (Fin p → Fin N) → ℝ) → (Fin N → ℤˣ) → ℝ}
    (hH : ∀ N g σ, H N g σ = ∑' p, β p * ((√N)⁻¹ ^ (p - 1) *
      ∑ idx, g p idx * ∏ k, ((σ (idx k) : ℤ) : ℝ))) (t : ℝ) :
    Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * ∫ g, Real.log (∑ σ, Real.exp (t * H N g σ))
        ∂(Measure.infinitePi fun p : ℕ => Measure.pi fun _ : Fin p → Fin N => gaussianReal 0 1))
      atTop (𝓝 (parisiInfimum (fun x => ∑' p : ℕ, p * (t * β p) ^ 2 * x ^ (p - 1))
        fun x => x * (∑' p : ℕ, p * (t * β p) ^ 2 * x ^ (p - 1)) -
          ∑' p, (t * β p) ^ 2 * x ^ p)) := by
  refine mixedPSpin_tendsto_parisiInfimum (β := fun p => t * β p) (H := fun N g σ => t * H N g σ)
    (by simp [hβ0]) (by simpa only [abs_mul] using hβ.mul_left |t|)
    ((hβ2.mul_left (t ^ 2)).congr fun p => by ring) fun N g σ => ?_
  rw [hH, ← tsum_mul_left]
  exact tsum_congr fun p => by ring

/-- **The ground-state energy of the mixed `p`-spin model converges** (Panchenko, Eq. (1.10)):
`N⁻¹ 𝔼 max_σ H_N(σ)` has a limit. All `p ≥ 1` are allowed, because the limits of the free energies
are given by the Parisi formula. -/
theorem mixedPSpin_tendsto_ground_state_energy {β : ℕ → ℝ} (hβ0 : β 0 = 0)
    (hβ : Summable fun p => |β p|) (hβ2 : Summable fun p : ℕ => p * β p ^ 2)
    {H : ∀ N : ℕ, (∀ p : ℕ, (Fin p → Fin N) → ℝ) → (Fin N → ℤˣ) → ℝ}
    (hH : ∀ N g σ, H N g σ = ∑' p, β p * ((√N)⁻¹ ^ (p - 1) *
      ∑ idx, g p idx * ∏ k, ((σ (idx k) : ℤ) : ℝ))) :
    ∃ E₀, Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * ∫ g, (H N g).max
      ∂(Measure.infinitePi fun p : ℕ => Measure.pi fun _ : Fin p → Fin N => gaussianReal 0 1))
        atTop (𝓝 E₀) := by
  have := exists_tendsto_ground_state_energy (ι := fun N : ℕ => Fin N) (l := atTop)
    (Ω := fun N : ℕ => ∀ p : ℕ, (Fin p → Fin N) → ℝ)
    (μ := fun N : ℕ => Measure.infinitePi fun p : ℕ => Measure.pi fun _ : Fin p → Fin N =>
      gaussianReal 0 1)
    (H := H)
    (fun N σ => by
      rcases N.eq_zero_or_pos with rfl | hN
      · have : ∀ g, H 0 g σ = 0 := fun g => by
          rw [hH]
          refine (tsum_congr fun p => ?_).trans tsum_zero
          rcases p with _ | p <;> simp [hβ0]
        simp only [this]
        exact integrable_const _
      · exact ((mixedPSpin_hasGaussianLaw_and_covariance hN hβ0 hβ (hH N) rfl).1.eval σ).integrable)
    (fun t _ => by
      simpa only [Fintype.card_fin] using mixedPSpin_tendsto_parisiInfimum_mul hβ0 hβ hβ2 hH t)
  simpa only [Fintype.card_fin] using this.imp fun _ h => h.1

end SpinGlasses
