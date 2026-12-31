/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.Haar.EuclideanSpaceLast
import LeanMachineLearning.ForMathlib.Analysis.InnerProductSpace.EuclideanDrift
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.ProductTiltedMarginal
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Moments.ExpSq
import LeanMachineLearning.ForMathlib.Probability.Gibbs.LogConcaveCoordinateMoment
import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaTransport
import LeanMachineLearning.ForMathlib.Probability.Moments.LogConcave.Concentration
public import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.CavityEndpoint
import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.OverlapConcentration
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.MeasurePreservingSymmetry
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.BoundedTilted
import Mathlib.Analysis.Complex.ExponentialBounds
import LeanMachineLearning.ForMathlib.Analysis.Convex.ConcaveSum
import LeanMachineLearning.ForMathlib.Analysis.Convex.Measurable
import LeanMachineLearning.ForMathlib.Analysis.Convex.Strong
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Tilted.QuadraticTilt
import LeanMachineLearning.ForMathlib.Probability.Moments.SubGaussian.Symmetrization

/-!
# The Shcherbina--Tirozzi model: the exponential tail of the last spin

For the cavity path (3.61) the last spin `ε` satisfies `ν_t (exp (ε² / K)) ≤ K` uniformly in
`t ∈ [0, 1]` (Talagrand, *Spin Glasses*, Vol. I, Lemma 3.2.6). Maurey's inequality controls
`ε - ⟨ε⟩`; the law of `ε` is log-concave, which bounds `⟨ε⟩` by the external field and by
`f' (0)`, where `f` is the logarithm of the partition function of the other spins; and `f' (0)`
is a Gaussian linear form in the couplings of the last spin.

All statements are for one potential `u k` per constraint. Lemma 3.2.6 is the case in which the
`u k` are equal, and Eq. (3.100), for the auxiliary Hamiltonian (3.99) in which one constraint is
smoothed, is another case.

## Main results

* `SpinGlasses.integral_exp_sq_shcherbinaTirozziCavity_sub_le_four`: Eq. (3.87).
* `SpinGlasses.abs_integral_shcherbinaTirozziCavityGibbs_last_le`: Eq. (3.86).
* `SpinGlasses.exists_integral_exp_sq_shcherbinaTirozziCavity_last_le`: Lemma 3.2.6.

## References

* M. Talagrand, *Mean Field Models for Spin Glasses*, Vol. I, Section 3.2.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace NNReal SpinGlasses.DisorderNotation

namespace SpinGlasses

variable {N M : ℕ}

/-- The cavity Hamiltonian is jointly measurable in the field `y`, the disorder and the
configuration. -/
theorem measurable_shcherbinaTirozziCavityHamiltonian (κ h r rBar t : ℝ) {u : Fin M → ℝ → ℝ}
    (hu : ∀ k, Measurable (u k)) :
    Measurable fun p : (ℝ × ((Fin M → Fin (N + 1) → ℝ) × (Fin (N + 1) → ℝ))) × ℝ^(N + 1) =>
      shcherbinaTirozziCavityHamiltonian κ h r rBar t p.1.1 u p.1.2.1 p.1.2.2 p.2 := by
  have hσ : ∀ i : Fin (N + 1), Measurable fun p :
      (ℝ × ((Fin M → Fin (N + 1) → ℝ) × (Fin (N + 1) → ℝ))) × ℝ^(N + 1) => p.2 i := fun i =>
    ((PiLp.continuous_apply 2 (fun _ : Fin (N + 1) => ℝ) i).measurable).comp measurable_snd
  have hg : ∀ (k : Fin M) (i : Fin (N + 1)), Measurable fun p :
      (ℝ × ((Fin M → Fin (N + 1) → ℝ) × (Fin (N + 1) → ℝ))) × ℝ^(N + 1) => p.1.2.1 k i :=
    fun k i => (measurable_pi_apply i).comp ((measurable_pi_apply k).comp
      (measurable_fst.comp (measurable_snd.comp measurable_fst)))
  have hg₀ : ∀ i : Fin (N + 1), Measurable fun p :
      (ℝ × ((Fin M → Fin (N + 1) → ℝ) × (Fin (N + 1) → ℝ))) × ℝ^(N + 1) => p.1.2.2 i :=
    fun i => (measurable_pi_apply i).comp
      (measurable_snd.comp (measurable_snd.comp measurable_fst))
  have hfield : ∀ k : Fin M, Measurable fun p :
      (ℝ × ((Fin M → Fin (N + 1) → ℝ) × (Fin (N + 1) → ℝ))) × ℝ^(N + 1) =>
      u k ((Real.sqrt (N + 1))⁻¹ * ((∑ i : Fin N, p.1.2.1 k i.castSucc * p.2 i.castSucc) +
        Real.sqrt t * (p.1.2.1 k (Fin.last N) * p.2 (Fin.last N)))) := fun k =>
    (hu k).comp (((Finset.measurable_sum _ fun i _ => (hg k _).mul (hσ _)).add
      (((hg k _).mul (hσ _)).const_mul _)).const_mul _)
  have hsum := Finset.measurable_sum Finset.univ fun k _ => hfield k
  have hlin := (Finset.measurable_sum Finset.univ fun i _ => (hg₀ i).mul (hσ i)).const_mul h
  have hq : Measurable fun p :
      (ℝ × ((Fin M → Fin (N + 1) → ℝ) × (Fin (N + 1) → ℝ))) × ℝ^(N + 1) => κ * ‖p.2‖ ^ 2 :=
    (measurable_snd.norm.pow_const 2).const_mul κ
  have hy : Measurable fun p :
      (ℝ × ((Fin M → Fin (N + 1) → ℝ) × (Fin (N + 1) → ℝ))) × ℝ^(N + 1) =>
      p.2 (Fin.last N) * (Real.sqrt (1 - t) * p.1.1) :=
    (hσ _).mul ((measurable_fst.comp measurable_fst).const_mul _)
  have hlast : Measurable fun p :
      (ℝ × ((Fin M → Fin (N + 1) → ℝ) × (Fin (N + 1) → ℝ))) × ℝ^(N + 1) =>
      (1 - t) * (r - rBar) * p.2 (Fin.last N) ^ 2 / 2 :=
    (((hσ _).pow_const 2).const_mul _).div_const _
  exact (((hq.sub hsum).sub hlin).sub hy).add hlast

/-- The cavity Hamiltonian, split into the energy of the first `N` spins, at the value `ε` of the
last one, and a one-dimensional quadratic energy. -/
theorem neg_shcherbinaTirozziCavityHamiltonian_split (κ h r rBar t y : ℝ) (u : Fin M → ℝ → ℝ)
    (g : Fin M → Fin (N + 1) → ℝ) (g₀ : Fin (N + 1) → ℝ) (σ : ℝ^(N + 1)) :
    -shcherbinaTirozziCavityHamiltonian κ h r rBar t y u g g₀ σ =
      ((∑ k, u k ((Real.sqrt (N + 1))⁻¹ * (∑ i : Fin N, g k i.castSucc * σ i.castSucc) +
            (Real.sqrt (N + 1))⁻¹ * (Real.sqrt t * g k (Fin.last N)) * σ (Fin.last N))) +
          (h * (∑ i : Fin N, g₀ i.castSucc * σ i.castSucc) -
            κ * ∑ i : Fin N, σ i.castSucc ^ 2)) +
        (-((κ + (1 - t) * (r - rBar) / 2) * σ (Fin.last N) ^ 2) +
          (h * g₀ (Fin.last N) + Real.sqrt (1 - t) * y) * σ (Fin.last N)) := by
  have hnorm : ‖σ‖ ^ 2 = (∑ i : Fin N, σ i.castSucc ^ 2) + σ (Fin.last N) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_castSucc]
  have hfield : ∀ k : Fin M,
      (Real.sqrt (N + 1))⁻¹ * ((∑ i : Fin N, g k i.castSucc * σ i.castSucc) +
          Real.sqrt t * (g k (Fin.last N) * σ (Fin.last N))) =
        (Real.sqrt (N + 1))⁻¹ * (∑ i : Fin N, g k i.castSucc * σ i.castSucc) +
          (Real.sqrt (N + 1))⁻¹ * (Real.sqrt t * g k (Fin.last N)) * σ (Fin.last N) :=
    fun k => by ring
  simp only [shcherbinaTirozziCavityHamiltonian_def, hfield, hnorm,
    Fin.sum_univ_castSucc (fun i => g₀ i * σ i)]
  ring

/-- The cavity Hamiltonian is measurable in the configuration. -/
theorem measurable_shcherbinaTirozziCavityHamiltonian_apply (κ h r rBar t y : ℝ)
    {u : Fin M → ℝ → ℝ} (hu : ∀ k, Measurable (u k)) (g : Fin M → Fin (N + 1) → ℝ)
    (g₀ : Fin (N + 1) → ℝ) :
    Measurable fun σ : ℝ^(N + 1) =>
      shcherbinaTirozziCavityHamiltonian κ h r rBar t y u g g₀ σ := by
  have hm : Measurable fun σ : ℝ^(N + 1) => ((y, (g, g₀)), σ) := measurable_prodMk_left
  have h1 := (measurable_shcherbinaTirozziCavityHamiltonian κ h r rBar t hu).comp hm
  simpa only [Function.comp_def] using h1

/-- For `κ > 0`, `u k ≤ 0` and `(1 - t) (r - r̄) ≥ 0` the cavity Boltzmann weight is
integrable. -/
theorem integrable_exp_neg_shcherbinaTirozziCavityHamiltonian {κ h r rBar t y : ℝ} (hκ : 0 < κ)
    (hq : 0 ≤ (1 - t) * (r - rBar)) {u : Fin M → ℝ → ℝ} (hu : ∀ k, Measurable (u k))
    (hu0 : ∀ k x, u k x ≤ 0) (g : Fin M → Fin (N + 1) → ℝ) (g₀ : Fin (N + 1) → ℝ) :
    Integrable fun σ : ℝ^(N + 1) =>
      Real.exp (-shcherbinaTirozziCavityHamiltonian κ h r rBar t y u g g₀ σ) := by
  obtain ⟨U, hU⟩ : ∃ U : ℝ^(N + 1) → ℝ, ∀ σ, U σ =
      (∑ k, u k ((Real.sqrt (N + 1))⁻¹ * ((∑ i : Fin N, g k i.castSucc * σ i.castSucc) +
          Real.sqrt t * (g k (Fin.last N) * σ (Fin.last N))))) -
        (1 - t) * (r - rBar) * σ (Fin.last N) ^ 2 / 2 := ⟨_, fun _ => rfl⟩
  have hσ : ∀ i : Fin (N + 1), Measurable fun σ : ℝ^(N + 1) => σ i := fun i =>
    (PiLp.continuous_apply 2 (fun _ : Fin (N + 1) => ℝ) i).measurable
  have hUm : Measurable U := by
    rw [show U = _ from funext hU]
    exact (Finset.measurable_sum _ fun k _ => (hu k).comp
      (((Finset.measurable_sum _ fun i _ => (hσ i.castSucc).const_mul _).add
        (((hσ (Fin.last N)).const_mul _).const_mul _)).const_mul _)).sub
      ((((hσ (Fin.last N)).pow_const 2).const_mul _).div_const _)
  have hU0 : ∀ σ, U σ ≤ 0 := fun σ => by
    have h1 : 0 ≤ (1 - t) * (r - rBar) * σ (Fin.last N) ^ 2 / 2 :=
      div_nonneg (mul_nonneg hq (sq_nonneg _)) two_pos.le
    rw [hU]
    exact (sub_le_self _ h1).trans (Finset.sum_nonpos fun k _ => hu0 k _)
  refine (integrable_exp_add_neg_mul_sq_norm_add_inner hUm hU0 hκ
    (WithLp.toLp 2 fun i => h * g₀ i + if i = Fin.last N then Real.sqrt (1 - t) * y else 0)).congr
    (ae_of_all _ fun σ => congrArg Real.exp ?_)
  rw [hU, EuclideanSpace.inner_toLp_mul_add_ite, shcherbinaTirozziCavityHamiltonian_def]
  ring

/-- The cavity Gibbs measure is a probability measure whenever `κ > 0`, `r̄ ≤ r`, `t ≤ 1`,
the `u k` are measurable and `u k ≤ 0`. -/
theorem isProbabilityMeasure_shcherbinaTirozziCavityGibbs {κ h r rBar t y : ℝ} (hκ : 0 < κ)
    (hrr : rBar ≤ r) (ht1 : t ≤ 1) {u : Fin M → ℝ → ℝ} (hu : ∀ k, Measurable (u k))
    (hu0 : ∀ k x, u k x ≤ 0)
    (g : Fin M → Fin (N + 1) → ℝ) (g₀ : Fin (N + 1) → ℝ) :
    IsProbabilityMeasure ((volume : Measure (ℝ^(N + 1))).tilted fun σ =>
      -shcherbinaTirozziCavityHamiltonian κ h r rBar t y u g g₀ σ) :=
  isProbabilityMeasure_tilted (integrable_exp_neg_shcherbinaTirozziCavityHamiltonian hκ
    (mul_nonneg (sub_nonneg.2 ht1) (sub_nonneg.2 hrr)) hu hu0 g g₀)

/-- The cavity Hamiltonian is uniformly midpoint convex when the `u k` are concave and
`(1 - t) (r - r̄) ≥ 0`. -/
theorem shcherbinaTirozziCavityHamiltonian_midpoint_gap (κ h : ℝ) {r rBar t : ℝ} (y : ℝ)
    (hq : 0 ≤ (1 - t) * (r - rBar)) {u : Fin M → ℝ → ℝ} (hu : ∀ k, ConcaveOn ℝ Set.univ (u k))
    (g : Fin M → Fin (N + 1) → ℝ) (g₀ : Fin (N + 1) → ℝ) (x z : ℝ^(N + 1)) :
    κ * ‖(1 / 2 : ℝ) • (x - z)‖ ^ 2 ≤
      (shcherbinaTirozziCavityHamiltonian κ h r rBar t y u g g₀ x +
          shcherbinaTirozziCavityHamiltonian κ h r rBar t y u g g₀ z) / 2 -
        shcherbinaTirozziCavityHamiltonian κ h r rBar t y u g g₀ ((1 / 2 : ℝ) • (x + z)) := by
  obtain ⟨m, hm⟩ : ∃ m : ℝ^(N + 1), m = (1 / 2 : ℝ) • (x + z) := ⟨_, rfl⟩
  rw [← hm]
  have hmi : ∀ i, m i = (x i + z i) / 2 := fun i => by
    rw [hm, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]; ring
  obtain ⟨S, hS⟩ : ∃ S : ℝ^(N + 1) → Fin M → ℝ, ∀ σ k, S σ k =
      (Real.sqrt (N + 1))⁻¹ * ((∑ i : Fin N, g k i.castSucc * σ i.castSucc) +
        Real.sqrt t * (g k (Fin.last N) * σ (Fin.last N))) := ⟨_, fun _ _ => rfl⟩
  have hH : ∀ σ : ℝ^(N + 1), shcherbinaTirozziCavityHamiltonian κ h r rBar t y u g g₀ σ =
      κ * ‖σ‖ ^ 2 - (∑ k, u k (S σ k)) -
      h * (∑ i, g₀ i * σ i) - σ (Fin.last N) * (Real.sqrt (1 - t) * y) +
      (1 - t) * (r - rBar) * σ (Fin.last N) ^ 2 / 2 := fun σ => by
    simp only [shcherbinaTirozziCavityHamiltonian_def, hS]
  have hsum : ∑ i, g₀ i * m i = ((∑ i, g₀ i * x i) + ∑ i, g₀ i * z i) / 2 := by
    rw [← Finset.sum_add_distrib, Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ => by rw [hmi]; ring
  have hSm : ∀ k, S m k = (1 / 2) * S x k + (1 / 2) * S z k := fun k => by
    have h1 : ∑ i : Fin N, g k i.castSucc * m i.castSucc =
        ((∑ i : Fin N, g k i.castSucc * x i.castSucc) +
          ∑ i : Fin N, g k i.castSucc * z i.castSucc) / 2 := by
      rw [← Finset.sum_add_distrib, Finset.sum_div]
      exact Finset.sum_congr rfl fun i _ => by rw [hmi]; ring
    have h2 := hS m k
    rw [h1, hmi] at h2
    rw [h2, hS, hS]; ring
  have hconc : ∑ k, (u k (S x k) + u k (S z k)) / 2 ≤ ∑ k, u k (S m k) :=
    Finset.sum_le_sum fun k _ => by
      rw [hSm]
      have := (hu k).2 (Set.mem_univ (S x k)) (Set.mem_univ (S z k))
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      simp only [smul_eq_mul] at this
      linarith
  rw [← Finset.sum_div, Finset.sum_add_distrib] at hconc
  have hpar : ‖(1 / 2 : ℝ) • (x - z)‖ ^ 2 = (‖x‖ ^ 2 + ‖z‖ ^ 2) / 2 - ‖m‖ ^ 2 := by
    rw [hm]
    exact norm_half_smul_sub_sq_eq x z
  have hsq : m (Fin.last N) ^ 2 ≤ (x (Fin.last N) ^ 2 + z (Fin.last N) ^ 2) / 2 := by
    rw [hmi]; nlinarith [sq_nonneg (x (Fin.last N) - z (Fin.last N))]
  have hquad := mul_le_mul_of_nonneg_left hsq hq
  simp only [hH, hpar, hsum, hmi (Fin.last N)] at hquad ⊢
  linear_combination hconc + hquad / 2

/-- **Eq. (3.87), with one potential per constraint:** Maurey's inequality for the last spin of the
cavity system, `⟨exp (κ (ε - ⟨ε⟩)² / 8)⟩ ≤ 4`. -/
theorem integral_exp_sq_shcherbinaTirozziCavity_sub_le_four {κ h r rBar t y : ℝ}
    (hκ : 0 < κ)
    (hq : 0 ≤ (1 - t) * (r - rBar)) {u : Fin M → ℝ → ℝ}
    (hu : ∀ k, ConcaveOn ℝ Set.univ (u k))
    (g : Fin M → Fin (N + 1) → ℝ) (g₀ : Fin (N + 1) → ℝ) :
    ∀ G : Measure (ℝ^(N + 1)),
      G = volume.tilted (fun σ => -shcherbinaTirozziCavityHamiltonian κ h r rBar t y u g g₀ σ) →
      Integrable (fun σ => Real.exp (κ / 8 * (σ (Fin.last N) -
          ∫ τ, τ (Fin.last N) ∂G) ^ 2)) G ∧
        ∫ σ, Real.exp (κ / 8 * (σ (Fin.last N) - ∫ τ, τ (Fin.last N) ∂G) ^ 2) ∂G ≤ 4 := by
  intro G hG
  have hlip : ∀ x z : ℝ^(N + 1), |x (Fin.last N) - z (Fin.last N)| ≤ 1 * ‖x - z‖ :=
    fun x z => by rw [one_mul, ← Real.norm_eq_abs]; exact PiLp.norm_apply_le (x - z) (Fin.last N)
  have key := integral_exp_sq_sub_integral_le_four (μ₀ := volume) (C := Set.univ)
    (H := fun σ : ℝ^(N + 1) => shcherbinaTirozziCavityHamiltonian κ h r rBar t y u g g₀ σ)
    convex_univ
    (fun x _ z _ => shcherbinaTirozziCavityHamiltonian_midpoint_gap κ h y hq hu g g₀ x z)
    hκ
    (f := fun σ => σ (Fin.last N)) one_pos (fun x _ z _ => hlip x z)
  simp only [Measure.restrict_univ, one_pow, mul_one] at key
  rw [hG]
  exact key

/-- **Eq. (3.86), with one potential per constraint:** the mean of the last spin is controlled by
its external field and by the derivative at `0` of the logarithm of the partition function of the
other spins: `|⟨ε⟩| ≤ (2 κ)^{-1/2} + |f' (0) + h g_N + √(1 - t) y| / (2 κ)`, where
`f' (0) = ∑ k, (N + 1)^{-1/2} √t g_{N k} ⟨u' (S_{k, 0})⟩`. The average in `f' (0)` is for the
Gibbs measure `ν` of the first `N` spins. -/
theorem abs_integral_shcherbinaTirozziCavityGibbs_last_le {κ h r rBar t y D : ℝ} (hκ : 0 < κ)
    (hq : 0 ≤ (1 - t) * (r - rBar)) {u : Fin M → ℝ → ℝ}
    (hu : ∀ k, ConcaveOn ℝ Set.univ (u k)) (hu0 : ∀ k x, u k x ≤ 0)
    (hud : ∀ k, Differentiable ℝ (u k)) (hD : ∀ k x, |deriv (u k) x| ≤ D)
    (g : Fin M → Fin (N + 1) → ℝ) (g₀ : Fin (N + 1) → ℝ) {ν : Measure (Fin N → ℝ)}
    (hν : ν = volume.tilted fun ρ =>
      (∑ k, u k ((Real.sqrt (N + 1))⁻¹ * ∑ i : Fin N, g k i.castSucc * ρ i)) +
        (h * (∑ i : Fin N, g₀ i.castSucc * ρ i) - κ * ∑ i, ρ i ^ 2)) :
    |∫ σ, σ (Fin.last N) ∂((volume : Measure (ℝ^(N + 1))).tilted fun σ =>
          -shcherbinaTirozziCavityHamiltonian κ h r rBar t y u g g₀ σ)| ≤
        Real.sqrt (2 * κ)⁻¹ +
          |(∑ k, (Real.sqrt (N + 1))⁻¹ * (Real.sqrt t * g k (Fin.last N)) *
              ∫ ρ, deriv (u k) ((Real.sqrt (N + 1))⁻¹ * ∑ i : Fin N, g k i.castSucc * ρ i) ∂ν) +
            (h * g₀ (Fin.last N) + Real.sqrt (1 - t) * y)| / (2 * κ) := by
  have hum (k : Fin M) : Measurable (u k) := (hu k).measurable_of_univ
  -- the energy of the first `N` spins without the constraints
  obtain ⟨V, hV⟩ : ∃ V : (Fin N → ℝ) → ℝ, ∀ ρ, V ρ =
      h * (∑ i : Fin N, g₀ i.castSucc * ρ i) - κ * ∑ i, ρ i ^ 2 := ⟨_, fun _ => rfl⟩
  have hVc : ConcaveOn ℝ Set.univ V := by
    refine (((h • ∑ i : Fin N, g₀ i.castSucc • (LinearMap.proj i : (Fin N → ℝ) →ₗ[ℝ] ℝ)).concaveOn
      convex_univ).sub ((ConvexOn.sum convex_univ
      (f := fun i (ρ : Fin N → ℝ) => ρ i ^ 2) Finset.univ fun i _ =>
        (even_two.convexOn_pow (𝕜 := ℝ)).comp_linearMap
          (LinearMap.proj i : (Fin N → ℝ) →ₗ[ℝ] ℝ)).smul hκ.le)).congr
      fun ρ _ => ?_
    simp [hV]
  have hVi : Integrable fun ρ => Real.exp (V ρ) := by
    have h1 := integrable_exp_neg_mul_sq_norm_add_inner (E := ℝ^N) hκ
      (WithLp.toLp 2 fun i : Fin N => h * g₀ i.castSucc)
    refine (((PiLp.volume_preserving_toLp (Fin N)).integrable_comp_emb
      (MeasurableEquiv.toLp 2 (Fin N → ℝ)).measurableEmbedding).2 h1).congr
      (ae_of_all _ fun ρ => congrArg Real.exp ?_)
    simp only [hV, EuclideanSpace.inner_toLp_const_mul_eq, EuclideanSpace.real_norm_sq_eq]
    ring
  obtain ⟨a, ha⟩ : ∃ a : Fin M → (Fin N → ℝ) →ₗ[ℝ] ℝ, ∀ k ρ, a k ρ =
      (√(N + 1))⁻¹ * ∑ i : Fin N, g k i.castSucc * ρ i :=
    ⟨fun k => (√(N + 1))⁻¹ • ∑ i : Fin N, g k i.castSucc • LinearMap.proj i,
      fun k ρ => by simp⟩
  have hκκ : κ ≤ κ + (1 - t) * (r - rBar) / 2 := le_add_of_nonneg_right (div_nonneg hq two_pos.le)
  have key := abs_integral_fst_tilted_prod_le_of_concaveOn (μ := volume) hu hu0 hud hD a
    (fun k => (√(N + 1))⁻¹ * (√t * g k (Fin.last N))) hVc hVi (hκ.trans_le hκκ)
    (h * g₀ (Fin.last N) + √(1 - t) * y)
  obtain ⟨e, hmp, he1, he2⟩ := EuclideanSpace.exists_measurableEquiv_last N
  have hE : Measurable fun p : ℝ × (Fin N → ℝ) => (∑ k, u k (a k p.2 +
      (√(N + 1))⁻¹ * (√t * g k (Fin.last N)) * p.1)) + V p.2 +
        ((h * g₀ (Fin.last N) + √(1 - t) * y) * p.1 -
          (κ + (1 - t) * (r - rBar) / 2) * p.1 ^ 2) := by
    simp only [ha, hV]
    exact ((Finset.measurable_sum _ fun k _ => (hum k).comp (by fun_prop)).add (by fun_prop)).add
      (by fun_prop)
  rw [← integral_tilted_comp_of_map_eq e.measurable hmp.map_eq hE measurable_fst] at key
  simp only [Function.comp_def, he1, he2, ha, hV, ← hν] at key
  simp only [neg_shcherbinaTirozziCavityHamiltonian_split, neg_add_eq_sub]
  have h2κ : 2 * κ ≤ 2 * (κ + (1 - t) * (r - rBar) / 2) := by linarith only [hκκ]
  exact key.trans (add_le_add (Real.sqrt_le_sqrt (inv_anti₀ (by positivity) h2κ))
    (div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) h2κ))

/-- `𝔼 exp (l (∑ k, w k g_{k, N+1})²) ≤ 2` when the coefficients `w k` depend measurably on the
disorder other than the couplings of the last spin and `l ∑ k, w k² ≤ 1 / 4`. -/
private theorem integral_exp_sq_lastColumn_le_two
    {w : (Fin M → Fin N → ℝ) × (Fin (N + 1) → ℝ) → Fin M → ℝ}
    (hwm : ∀ k, Measurable fun q => w q k) {l : ℝ} (hlw : ∀ q, l * ∑ k, w q k ^ 2 ≤ 1 / 4) :
    Integrable (fun d => Real.exp (l *
        (∑ k, w (fun k i => d.1 k i.castSucc, d.2) k * d.1 k (Fin.last N)) ^ 2)) law[N + 1, M] ∧
      ∫ d, Real.exp (l *
        (∑ k, w (fun k i => d.1 k i.castSucc, d.2) k * d.1 k (Fin.last N)) ^ 2)
          ∂law[N + 1, M] ≤ 2 := by
  set γ1 := Measure.pi fun _ : Fin M => gaussianReal 0 1
  set γ2 := (Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin N => gaussianReal 0 1).prod
    (Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1)
  set split : (Fin M → Fin (N + 1) → ℝ) × (Fin (N + 1) → ℝ) →
      (Fin M → ℝ) × ((Fin M → Fin N → ℝ) × (Fin (N + 1) → ℝ)) := fun d =>
    (fun k => d.1 k (Fin.last N), (fun k i => d.1 k i.castSucc, d.2))
  have hmp : MeasurePreserving split law[N + 1, M] (γ1.prod γ2) := by
    have h1 : MeasurePreserving
        (fun g : Fin M → Fin (N + 1) → ℝ => fun k =>
          MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) (Fin.last N) (g k))
        (Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1)
        (Measure.pi fun _ : Fin M => (gaussianReal 0 1).prod
          (Measure.pi fun _ : Fin N => gaussianReal 0 1)) :=
      measurePreserving_pi _ _ fun _ => measurePreserving_piFinSuccAbove
        (fun _ : Fin (N + 1) => gaussianReal 0 1) (Fin.last N)
    have h2 := measurePreserving_arrowProdEquivProdArrow ℝ (Fin N → ℝ) (Fin M)
      (fun _ => gaussianReal 0 1) (fun _ => Measure.pi fun _ : Fin N => gaussianReal 0 1)
    have h3 := ((h2.comp h1).prod (MeasurePreserving.id
      (Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1)))
    have h4 := (measurePreserving_prodAssoc γ1
      (Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin N => gaussianReal 0 1)
      (Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1)).comp h3
    have e : split = MeasurableEquiv.prodAssoc ∘ Prod.map
        (MeasurableEquiv.arrowProdEquivProdArrow ℝ (Fin N → ℝ) (Fin M) ∘ fun g k =>
          MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) (Fin.last N) (g k)) id := by
      funext d
      exact Prod.ext (funext fun k => rfl) (Prod.ext (funext fun k => funext fun i =>
        congrArg (d.1 k) (Fin.succAbove_last_apply i).symm) rfl)
    rw [e]
    exact h4
  obtain ⟨hFi, hFle⟩ := integral_exp_mul_sq_sum_pi_gaussianReal_prod_le_two γ2 hwm hlw
  exact ⟨hmp.integrable_comp_of_integrable hFi,
    (hmp.integral_comp_of_aestronglyMeasurable hFi.aestronglyMeasurable).trans_le hFle⟩

/-- **The Gaussian exponential moment of `f' (0)`** in Eq. (3.86): the derivative at `0` of the
logarithm of the partition function of the first `N` spins is linear in the couplings of the last
spin, with coefficients whose squares have the sum at most `11 D²`. -/
private theorem integral_exp_sq_deriv_log_partition_le_two {κ h t D l : ℝ} (ht0 : 0 ≤ t)
    (ht1 : t ≤ 1) (hM : M ≤ 11 * (N + 1)) (hl : 0 ≤ l) (hlD : 44 * (l * D ^ 2) ≤ 1)
    {u : Fin M → ℝ → ℝ} (hu : ∀ k, Measurable (u k)) (hD : ∀ k x, |deriv (u k) x| ≤ D)
    {W : Dis[N + 1, M] → ℝ} (hW : ∀ d, W d = ∑ k, (√(N + 1))⁻¹ * (√t * d.1 k (Fin.last N)) *
      ∫ ρ, deriv (u k) ((√(N + 1))⁻¹ * ∑ i : Fin N, d.1 k i.castSucc * ρ i)
        ∂((volume : Measure (Fin N → ℝ)).tilted fun ρ =>
          (∑ k, u k ((√(N + 1))⁻¹ * ∑ i : Fin N, d.1 k i.castSucc * ρ i)) +
            (h * (∑ i : Fin N, d.2 i.castSucc * ρ i) - κ * ∑ i, ρ i ^ 2))) :
    Integrable (fun d => Real.exp (l * W d ^ 2)) law[N + 1, M] ∧
      ∫ d, Real.exp (l * W d ^ 2) ∂law[N + 1, M] ≤ 2 := by
  -- the coefficients of the couplings of the last spin
  obtain ⟨w, hw⟩ : ∃ w : (Fin M → Fin N → ℝ) × (Fin (N + 1) → ℝ) → Fin M → ℝ, ∀ q k, w q k =
      (√(N + 1))⁻¹ * √t * ∫ ρ, deriv (u k) ((√(N + 1))⁻¹ * ∑ i, q.1 k i * ρ i)
        ∂((volume : Measure (Fin N → ℝ)).tilted fun ρ =>
          (∑ k, u k ((√(N + 1))⁻¹ * ∑ i, q.1 k i * ρ i)) +
            (h * (∑ i : Fin N, q.2 i.castSucc * ρ i) - κ * ∑ i, ρ i ^ 2)) := ⟨_, fun _ _ => rfl⟩
  have hwm (k : Fin M) : Measurable fun q => w q k := by
    simp only [hw]
    exact (measurable_integral_tilted_dep
      (e := fun (q : (Fin M → Fin N → ℝ) × (Fin (N + 1) → ℝ)) (ρ : Fin N → ℝ) =>
        (∑ j, u j ((√(N + 1))⁻¹ * ∑ i, q.1 j i * ρ i)) +
          (h * (∑ i : Fin N, q.2 i.castSucc * ρ i) - κ * ∑ i, ρ i ^ 2))
      (Y := fun q ρ => deriv (u k) ((√(N + 1))⁻¹ * ∑ i, q.1 k i * ρ i))
      ((Finset.measurable_sum _ fun j _ => (hu j).comp (by fun_prop)).add (by fun_prop))
      ((measurable_deriv (u k)).comp (by fun_prop))).const_mul _
  have hwk (q : (Fin M → Fin N → ℝ) × (Fin (N + 1) → ℝ)) (k : Fin M) :
      w q k ^ 2 ≤ D ^ 2 / (N + 1) := by
    have hI := (norm_integral_le_of_norm_le_const (μ := (volume : Measure (Fin N → ℝ)).tilted
      fun ρ => (∑ k, u k ((√(N + 1))⁻¹ * ∑ i, q.1 k i * ρ i)) +
        (h * (∑ i : Fin N, q.2 i.castSucc * ρ i) - κ * ∑ i, ρ i ^ 2)) (ae_of_all _ fun ρ =>
          (Real.norm_eq_abs _).trans_le (hD k ((√(N + 1))⁻¹ * ∑ i, q.1 k i * ρ i)))).trans
      (mul_le_of_le_one_right ((abs_nonneg _).trans (hD k 0)) measureReal_le_one)
    simp only [hw, mul_pow, inv_pow, Real.sq_sqrt ht0]
    rw [Real.sq_sqrt (by positivity), div_eq_inv_mul]
    exact mul_le_mul (mul_le_of_le_one_right (by positivity) ht1) (sq_le_sq' (abs_le.1 hI).1
      (abs_le.1 hI).2) (sq_nonneg _) (by positivity)
  have hwsq (q : (Fin M → Fin N → ℝ) × (Fin (N + 1) → ℝ)) : ∑ k, w q k ^ 2 ≤ 11 * D ^ 2 := by
    refine (Finset.sum_le_sum fun k _ => hwk q k).trans ?_
    rw [Fin.sum_const, nsmul_eq_mul, mul_div_assoc', div_le_iff₀ (by positivity)]
    have hM' : (M : ℝ) ≤ 11 * (N + 1) := by exact_mod_cast hM
    exact (mul_le_mul_of_nonneg_right hM' (sq_nonneg D)).trans_eq (by ring)
  have h := integral_exp_sq_lastColumn_le_two hwm (l := l) fun q =>
    (mul_le_mul_of_nonneg_left (hwsq q) hl).trans (by linarith only [hlD])
  have e (d : Dis[N + 1, M]) :
      ∑ k, w (fun k i => d.1 k i.castSucc, d.2) k * d.1 k (Fin.last N) = W d := by
    rw [hW]
    exact Finset.sum_congr rfl fun k _ => by rw [hw]; ring
  simpa only [e] using h

/-- The Gibbs average of `exp (ε² / K)` is bounded through `W = f' (0)` and the external field:
Eqs. (3.86) and (3.87) combined. -/
private theorem integral_exp_sq_last_le_of_coeff {κ₀ κ h r rBar t y D K W : ℝ}
    (hκ₀ : 0 < κ₀) (hκ : κ₀ ≤ κ) (hK0 : 0 < K) (hK : 16 ≤ κ₀ * K)
    (hq : 0 ≤ (1 - t) * (r - rBar)) {u : Fin M → ℝ → ℝ}
    (hu : ∀ k, ConcaveOn ℝ Set.univ (u k)) (hu0 : ∀ k x, u k x ≤ 0)
    (hud : ∀ k, Differentiable ℝ (u k)) (hD : ∀ k x, |deriv (u k) x| ≤ D)
    (g : Fin M → Fin (N + 1) → ℝ) (g₀ : Fin (N + 1) → ℝ)
    (hW : W = ∑ k, (√(N + 1))⁻¹ * (√t * g k (Fin.last N)) *
      ∫ ρ, deriv (u k) ((√(N + 1))⁻¹ * ∑ i : Fin N, g k i.castSucc * ρ i)
        ∂((volume : Measure (Fin N → ℝ)).tilted fun ρ =>
          (∑ k, u k ((√(N + 1))⁻¹ * ∑ i : Fin N, g k i.castSucc * ρ i)) +
            (h * (∑ i : Fin N, g₀ i.castSucc * ρ i) - κ * ∑ i, ρ i ^ 2))) :
    ∫ σ, Real.exp (σ (Fin.last N) ^ 2 / K) ∂((volume : Measure (ℝ^(N + 1))).tilted fun σ =>
        -shcherbinaTirozziCavityHamiltonian κ h r rBar t y u g g₀ σ) ≤
      8 * Real.exp (3 / (2 * κ₀ ^ 2 * K) *
        (W ^ 2 + (h * g₀ (Fin.last N) + √(1 - t) * y) ^ 2)) := by
  have hκ0 : 0 < κ := hκ₀.trans_le hκ
  have h386 := abs_integral_shcherbinaTirozziCavityGibbs_last_le (h := h) (y := y) hκ0 hq
    hu hu0 hud hD g g₀ rfl
  rw [← hW] at h386
  obtain ⟨hi, hle⟩ := integral_exp_sq_shcherbinaTirozziCavity_sub_le_four (h := h) (y := y) hκ0 hq
    hu g g₀ _ rfl
  have hκK : 2 ≤ κ / 8 * K := by
    linarith only [hK, mul_le_mul_of_nonneg_right hκ hK0.le]
  refine (integral_exp_sq_div_le_of_integral_exp_mul_sub_sq_le hK0 hκK hi hle).trans ?_
  set m : ℝ := ∫ τ, τ (Fin.last N) ∂((volume : Measure (ℝ^(N + 1))).tilted fun σ =>
    -shcherbinaTirozziCavityHamiltonian κ h r rBar t y u g g₀ σ)
  set b : ℝ := h * g₀ (Fin.last N) + √(1 - t) * y
  have h2 : |m| ≤ √(2 * κ₀)⁻¹ + (|W| / (2 * κ₀) + |b| / (2 * κ₀)) := by
    rw [← add_div]
    refine h386.trans (add_le_add (Real.sqrt_le_sqrt (inv_anti₀ (by positivity)
      (by linarith only [hκ]))) ?_)
    exact div_le_div₀ (by positivity) (abs_add_le _ _) (by positivity) (by linarith only [hκ])
  have h3 : m ^ 2 ≤ 3 * ((2 * κ₀)⁻¹ + W ^ 2 / (2 * κ₀) ^ 2 + b ^ 2 / (2 * κ₀) ^ 2) := by
    have h4 (x y z : ℝ) : (x + (y + z)) ^ 2 ≤ 3 * (x ^ 2 + y ^ 2 + z ^ 2) := by
      linarith only [sq_nonneg (x - y), sq_nonneg (y - z), sq_nonneg (z - x)]
    have h5 := (pow_le_pow_left₀ (abs_nonneg _) h2 2).trans (h4 _ _ _)
    rwa [sq_abs, Real.sq_sqrt (by positivity), div_pow, div_pow, sq_abs, sq_abs] at h5
  have h4 : 2 * m ^ 2 / K ≤ 3 / (κ₀ * K) + 3 / (2 * κ₀ ^ 2 * K) * (W ^ 2 + b ^ 2) := by
    refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h3 two_pos.le)
      hK0.le).trans_eq ?_
    field_simp
    ring
  have h5 : 3 / (κ₀ * K) ≤ Real.log 2 :=
    (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hK).trans
      (by linarith only [Real.log_two_gt_d9])
  refine (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (h4.trans (add_le_add_left h5 _)))
    four_pos.le).trans_eq ?_
  rw [Real.exp_add, Real.exp_log two_pos]
  ring

/-- `e^{x + z} ≤ (e^{2x} + e^{2z}) / 2`. -/
private theorem exp_add_le_half (x z : ℝ) :
    Real.exp (x + z) ≤ (Real.exp (2 * x) + Real.exp (2 * z)) / 2 := by
  have e1 : Real.exp (2 * x) = Real.exp x ^ 2 := by rw [sq, ← Real.exp_add, two_mul]
  have e2 : Real.exp (2 * z) = Real.exp z ^ 2 := by rw [sq, ← Real.exp_add, two_mul]
  rw [Real.exp_add, e1, e2]
  nlinarith [sq_nonneg (Real.exp x - Real.exp z)]

/-- Separation of the three Gaussian variables in the exponential bound. -/
private theorem exp_mul_sq_add_sq_le {L h₀ h t y g W : ℝ} (hL : 0 ≤ L) (hh : |h| ≤ h₀)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    Real.exp (L * (W ^ 2 + (h * g + Real.sqrt (1 - t) * y) ^ 2)) ≤
      (Real.exp (2 * L * W ^ 2) +
        (Real.exp (8 * L * h₀ ^ 2 * g ^ 2) + Real.exp (8 * L * y ^ 2)) / 2) / 2 := by
  set b : ℝ := h * g + Real.sqrt (1 - t) * y with hb
  have hb2 : b ^ 2 ≤ 2 * h₀ ^ 2 * g ^ 2 + 2 * y ^ 2 := by
    have h3 : b ^ 2 ≤ 2 * (h * g) ^ 2 + 2 * (Real.sqrt (1 - t) * y) ^ 2 := by
      rw [hb]
      nlinarith [sq_nonneg (h * g - Real.sqrt (1 - t) * y)]
    have h4 : h ^ 2 ≤ h₀ ^ 2 := by
      rw [← sq_abs h]
      exact pow_le_pow_left₀ (abs_nonneg _) hh 2
    have h5 : (Real.sqrt (1 - t) * y) ^ 2 ≤ y ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (sub_nonneg.2 ht1)]
      exact mul_le_of_le_one_left (sq_nonneg _) (by linarith)
    have h6 := mul_le_mul_of_nonneg_right h4 (sq_nonneg g)
    rw [mul_pow] at h3
    linarith
  have h5 : Real.exp (2 * (L * b ^ 2)) ≤
      (Real.exp (8 * L * h₀ ^ 2 * g ^ 2) + Real.exp (8 * L * y ^ 2)) / 2 := by
    have h6 := mul_le_mul_of_nonneg_left hb2 (mul_nonneg two_pos.le hL)
    refine (Real.exp_le_exp.2 (show 2 * (L * b ^ 2) ≤
      4 * L * h₀ ^ 2 * g ^ 2 + 4 * L * y ^ 2 by linarith)).trans
      ((exp_add_le_half _ _).trans_eq ?_)
    ring_nf
  rw [mul_add]
  refine (exp_add_le_half _ _).trans (div_le_div_of_nonneg_right
    (add_le_add (le_of_eq (by rw [mul_assoc])) h5) two_pos.le)

/-- The majorant in the proof of Lemma 3.2.6: if the exponential moments `a`, `b`, `c` have
means at most `2`, then `C (c + (a + b) / 2) / 2` has mean at most `2 C` for the product law. -/
private theorem integrable_and_integral_cavity_majorant_le {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {μ : Measure α} {ν : Measure β} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {a c : β → ℝ} {b : α → ℝ}
    (ha : Integrable a ν ∧ ∫ d, a d ∂ν ≤ 2) (hb : Integrable b μ ∧ ∫ y, b y ∂μ ≤ 2)
    (hc : Integrable c ν ∧ ∫ d, c d ∂ν ≤ 2) {C : ℝ} (hC : 0 ≤ C) :
    Integrable (fun p : α × β => C * ((c p.2 + (a p.2 + b p.1) / 2) / 2)) (μ.prod ν) ∧
      ∫ p, C * ((c p.2 + (a p.2 + b p.1) / 2) / 2) ∂(μ.prod ν) ≤ 2 * C := by
  have hi1 := ha.1.comp_snd μ
  have hi2 := hb.1.comp_fst ν
  have hi3 := hc.1.comp_snd μ
  have h12 : Integrable (fun p : α × β => (a p.2 + b p.1) / 2) (μ.prod ν) :=
    (hi1.add hi2).div_const 2
  have e12 := (integral_div 2 _).trans (congrArg (· / 2) (integral_add hi1 hi2))
  refine ⟨((hi3.add h12).div_const 2).const_mul C, ?_⟩
  rw [integral_const_mul, integral_div, integral_add hi3 h12, e12]
  simp only [integral_fun_snd, integral_fun_fst, probReal_univ, one_smul]
  exact (mul_le_mul_of_nonneg_left (by linarith only [ha.2, hb.2, hc.2]) hC).trans_eq
    (mul_comm C 2)

/-- **Lemma 3.2.6, with one potential per constraint:** for concave potentials
`u k` with `u k ≤ 0`, `|(u k)'| ≤ D` and `M ≤ 11 * (N + 1)`,
`𝔼 ⟨exp (ε² / K)⟩ ≤ K` uniformly in `t ∈ [0, 1]`. -/
theorem exists_integral_exp_sq_shcherbinaTirozziCavity_last_le (κ₀ h₀ D R : ℝ)
    (hκ₀ : 0 < κ₀) :
    ∃ K : ℝ, 0 < K ∧ 16 / κ₀ ≤ K ∧ ∀ (N M : ℕ) (κ h t rBar : ℝ) (r : ℝ≥0) (u : Fin M → ℝ → ℝ),
      κ₀ ≤ κ → |h| ≤ h₀ → 0 ≤ t → t ≤ 1 → rBar ≤ r → (r : ℝ) ≤ R → M ≤ 11 * (N + 1) →
      (∀ k, ConcaveOn ℝ Set.univ (u k)) → (∀ k x, u k x ≤ 0) →
      (∀ k, Differentiable ℝ (u k)) → (∀ k x, |deriv (u k) x| ≤ D) →
      Integrable (fun d => ∫ σ, Real.exp (σ (Fin.last N) ^ 2 / K)
          ∂((volume : Measure (ℝ^(N + 1))).tilted fun σ =>
            -shcherbinaTirozziCavityHamiltonian κ h r rBar t d.1 u d.2.1 d.2.2 σ))
          cavLaw[N, M, r] ∧
        ∫ d, ∫ σ, Real.exp (σ (Fin.last N) ^ 2 / K)
          ∂((volume : Measure (ℝ^(N + 1))).tilted fun σ =>
            -shcherbinaTirozziCavityHamiltonian κ h r rBar t d.1 u d.2.1 d.2.2 σ)
          ∂cavLaw[N, M, r] ≤ K := by
  set S : ℝ := 1 + h₀ ^ 2 + max R 0 + D ^ 2 with hS
  have hR0 := le_max_right R 0
  set K : ℝ := 16 + 16 / κ₀ + 132 * S / κ₀ ^ 2 with hK
  have h16 : 0 ≤ 16 / κ₀ := by positivity
  have h132 : 0 ≤ 132 * S / κ₀ ^ 2 := by positivity
  have hK0 : 0 < K := by positivity
  set L : ℝ := 3 / (2 * κ₀ ^ 2 * K) with hL
  have hL0 : 0 < L := by positivity
  have hLS : 88 * (L * S) ≤ 1 := by
    have h1 : 132 * S ≤ κ₀ ^ 2 * K :=
      (div_le_iff₀' (pow_pos hκ₀ 2)).1 (by linarith only [hK, h16])
    have e : 88 * (L * S) = 132 * S / (κ₀ ^ 2 * K) := by rw [hL]; field_simp; ring
    exact e.trans_le ((div_le_one (by positivity)).2 h1)
  have hκK : 16 ≤ κ₀ * K := (div_le_iff₀' hκ₀).1 (by linarith only [hK, h132])
  -- each parameter of the disorder has at most the weight `L S`
  have hLh : 0 ≤ L * h₀ ^ 2 := by positivity
  have hLR : 0 ≤ L * max R 0 := by positivity
  have hLD : 0 ≤ L * D ^ 2 := by positivity
  simp only [hS, mul_add, mul_one] at hLS
  refine ⟨K, hK0, by linarith only [hK, h132],
    fun N M κ h t rBar r u hκ hh ht0 ht1 hrr hrR hM huc hu0 hud hD => ?_⟩
  have hq : 0 ≤ (1 - t) * ((r : ℝ) - rBar) := mul_nonneg (sub_nonneg.2 ht1) (sub_nonneg.2 hrr)
  have hum (k : Fin M) : Measurable (u k) := (huc k).measurable_of_univ
  -- the exponential moments of `f' (0)` and of the two external fields
  have hB := integral_exp_sq_deriv_log_partition_le_two (κ := κ) (h := h) (l := 2 * L) ht0 ht1 hM
    (by positivity) (by linarith only [hLS, hLh, hLR, hL0]) hum hD
    fun _ => rfl
  have hA1 := integral_exp_mul_sq_gaussianReal_le_two (l := 8 * L * h₀ ^ 2) (v := 1) (by
    rw [NNReal.coe_one]
    linarith only [hLS, hLD, hLR, hL0])
  have hA2 := integral_exp_mul_sq_gaussianReal_le_two (l := 8 * L) (v := r) (by
    linarith only [hLS, hLD, hLh, hL0,
      mul_le_mul_of_nonneg_left (hrR.trans (le_max_left R 0)) hL0.le])
  have hev : MeasurePreserving (fun d : Dis[N + 1, M] => d.2 (Fin.last N)) law[N + 1, M]
      (gaussianReal 0 1) :=
    (measurePreserving_eval (fun _ : Fin (N + 1) => gaussianReal 0 1) (Fin.last N)).comp
      measurePreserving_snd
  obtain ⟨hHi, hHle⟩ := integrable_and_integral_cavity_majorant_le (μ := gaussianReal 0 r)
    (ν := law[N + 1, M]) ⟨hev.integrable_comp_of_integrable hA1.1,
      (hev.integral_comp_of_aestronglyMeasurable hA1.1.1).trans_le hA1.2⟩ hA2 hB
        (by norm_num : (0 : ℝ) ≤ 8)
  have hpt (d : CavDis[N, M]) := (integral_exp_sq_last_le_of_coeff (h := h) (y := d.1) hκ₀ hκ hK0
    hκK hq huc hu0 hud hD d.2.1 d.2.2 rfl).trans (mul_le_mul_of_nonneg_left
      (exp_mul_sq_add_sq_le (g := d.2.2 (Fin.last N)) hL0.le hh ht0 ht1) (by norm_num))
  have hFi := hHi.mono' (measurable_integral_tilted
    (measurable_shcherbinaTirozziCavityHamiltonian κ h r rBar t hum).neg
    (by fun_prop : Measurable fun σ : ℝ^(N + 1) =>
      Real.exp (σ (Fin.last N) ^ 2 / K))).aestronglyMeasurable (ae_of_all _ fun d =>
        (Real.norm_of_nonneg (integral_nonneg fun _ => (Real.exp_pos _).le)).trans_le (hpt d))
  exact ⟨hFi, (integral_mono hFi hHi hpt).trans (hHle.trans (by linarith only [hK, h16, h132]))⟩

end SpinGlasses
