/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.GaussianIntegralPenalty
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.StandardVector.InnerPowMoments
import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.HardConstraintExistence
import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.HardConstraintLowerBound
import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.HardConstraintUpperBound
import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.HardFunctionalLowerBound

import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.AddConst
import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.ConfinementMonotonicity
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.LogIntegral.LogIntegralExp
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Moment.CauchySchwarz
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Pi.Basic
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.BoundedTilted
import TauCeti.Probability.Distributions.Gaussian.Symmetry
public import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.Convexity
public import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.OverlapNotation
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaConfined
import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.FreeEnergyConcentration
import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.FreeEnergyIncrement

/-!
# The confinement which gives a prescribed self-overlap, for loads less than two

In the Shcherbina--Tirozzi model with one potential `u k ≤ 0` per constraint, let the load be
`M / N ≤ a < 2` and let `u k x ≥ -b k (1 + |x|)`, with `u k ≥ -b k` on `[0, ∞)` or on `(-∞, 0]`.
This holds for monotone potentials. The potentials may be random and independent of the constraints,
for instance because they contain the side information of an interpolation path. Only the means of
the constants `b k` enter. Then the mean self-overlap `𝔼⟨R₁₁⟩` takes every value `ρ` in a compact
subset of `(0, ∞)` at some confinement `κ ∈ [κ₀, κ₁]`, where `κ₀ > 0` and `κ₁` do not depend on `N`.

The lower bound `κ₀` uses the load. The half-spaces on which the potentials are bounded below have
a common cone, and outside an exponentially unlikely event the Gaussian measure of this cone is at
least `exp (-C N)`. This measure does not change under dilations, so the mean free energy `F(κ)`
is at least `log (1 / κ) / 2 - C'` for small `κ`. A lower bound for `F(κ) - F(1)` is a lower bound
for the self-overlap at `κ`. On the unlikely event a bound with the norm of the disorder is used,
and the Cauchy--Schwarz inequality. All bounds are affine in the mean of the constants `b k`, so
they can be integrated over random potentials.

## Main results

* `SpinGlasses.exists_measureReal_stdGaussian_cone_lt_exp_le`: the Gaussian measure of the random
  cone.
* `SpinGlasses.exists_le_shcherbinaTirozzi_freeEnergy_of_load_lt_two`: the free energy at small
  confinement.
* `SpinGlasses.le_shcherbinaTirozzi_freeEnergy_of_quadratic`: the same for loads less than one,
  without a condition on a half-line.
* `SpinGlasses.le_shcherbinaTirozzi_freeEnergy`: a lower bound of the free energy for every load.
* `SpinGlasses.exists_le_selfOverlap_of_load_lt_two` and `SpinGlasses.mul_selfOverlap_le`: bounds of
  the self-overlap for fixed potentials.
* `SpinGlasses.exists_lt_integral_selfOverlap_lt`: the self-overlap at a small and at a large
  confinement, for random potentials.
* `SpinGlasses.exists_confinement_integral_selfOverlap_eq`: the confinement with a prescribed
  self-overlap.

## References

* M. Talagrand, *Mean Field Models for Spin Glasses*, Volume II, Springer, 2011, Section 8.3.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped Real SpinGlasses.ConstraintOverlaps SpinGlasses.DisorderNotation

namespace SpinGlasses

/-- The mean of the constants of the potentials, divided by the dimension. -/
local notation "avg[" N ", " b "]" => ((N : ℝ)⁻¹ * ∑ k, b k)

variable {N M : ℕ} {κ h : ℝ} {u : Fin M → ℝ → ℝ} {b : Fin M → ℝ}

/-- **The Gaussian measure of the intersection of `M` random half-spaces is at least
`exp (-C N)`,** outside an event of probability at most `K exp (-N / K)`, if `M ≤ a N` with
`a < 2`. The constants depend only on `a`. -/
theorem exists_measureReal_stdGaussian_cone_lt_exp_le {a : ℝ} (ha : a < 2) :
    ∃ C K : ℝ, 0 ≤ C ∧ 0 < K ∧ ∀ N M : ℕ, (M : ℝ) ≤ a * N →
      law[N, M].real {d | (stdGaussian (ℝ^N)).real {σ : ℝ^N | ∀ k, 0 ≤ ∑ i, d.1 k i * σ i} <
        Real.exp (-(C * N))} ≤ K * Real.exp (-N / K) := by
  have ha' : max a 0 < 2 := max_lt ha two_pos
  obtain ⟨C, hC, hRS⟩ := exists_neg_le_shcherbinaTirozziHardFunctional (1 / 2) (1 / 2) (max a 0) 0 0
    one_half_pos ha' le_rfl
  obtain ⟨K, hK, H⟩ := exists_measureReal_shcherbinaTirozzi_hardPartition_lt_exp_le (κ₀ := 1 / 2)
    (κ₁ := 1 / 2) (h₀ := 0) one_half_pos ha' le_rfl one_pos
  refine ⟨C + 1, K, by positivity, hK, fun N M hM => ?_⟩
  replace hM : (M : ℝ) ≤ max a 0 * N :=
    hM.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) N.cast_nonneg)
  have hα : (M : ℝ) / N ≤ max a 0 := div_le_of_le_mul₀ N.cast_nonneg (le_max_right _ _) hM
  obtain ⟨q, ρ, hq, hqρ, hcq, hcρ⟩ := exists_shcherbinaTirozziHardFunctional_critical (h := 0)
    (by positivity : (0 : ℝ) ≤ M / N) (hα.trans_lt ha') one_half_pos (le_refl 0)
  have h1 := hRS (M / N) (1 / 2) 0 q ρ (by positivity) hα le_rfl le_rfl abs_zero.le hq hqρ hcq hcρ
  refine (measureReal_mono fun d hd => ?_).trans (H N M (1 / 2) 0 q ρ le_rfl le_rfl abs_zero.le hM
    hq hqρ hcq hcρ (fun _ => 0) (fun _ => le_rfl) _ rfl)
  have e : {σ : ℝ^N | ∀ k, 0 ≤ (Real.sqrt N)⁻¹ * ∑ i, d.1 k i * σ i} =
      {σ : ℝ^N | ∀ k, 0 ≤ ∑ i, d.1 k i * σ i} := by
    ext σ
    refine forall_congr' fun k => ?_
    rcases N.eq_zero_or_pos with rfl | hN
    · simp
    · exact mul_nonneg_iff_of_pos_left (by positivity)
  simp only [mem_ofPred_eq, zero_mul, Real.exp_zero, setIntegral_const, smul_eq_mul, mul_one, e,
    mul_one_div_cancel (two_ne_zero' ℝ), Real.sqrt_one, inv_one, one_smul, Measure.map_id'] at hd ⊢
  refine hd.trans_le (Real.exp_le_exp.2 ?_)
  rw [mul_one_div_cancel (two_ne_zero' ℝ)] at h1
  nlinarith only [h1, (N.cast_nonneg : (0 : ℝ) ≤ N)]

/-- The Gaussian measure of the cone does not change under a dilation. -/
private theorem map_smul_stdGaussian_real_cone {c : ℝ} (hc : 0 < c) (g : Fin M → Fin N → ℝ) :
    ((stdGaussian (ℝ^N)).map fun x => c • x).real
      {σ : ℝ^N | ∀ k, 0 ≤ (Real.sqrt N)⁻¹ * ∑ i, g k i * σ i} =
        (stdGaussian (ℝ^N)).real {σ : ℝ^N | ∀ k, 0 ≤ ∑ i, g k i * σ i} := by
  rw [map_measureReal_apply (by fun_prop)]
  · congr 1
    ext σ
    refine forall_congr' fun k => ?_
    have e : ∑ i, g k i * (c • σ) i = c * ∑ i, g k i * σ i := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by simp only [PiLp.smul_apply, smul_eq_mul]; ring
    rw [e]
    rcases N.eq_zero_or_pos with rfl | hN
    · simp
    · rw [mul_nonneg_iff_of_pos_left (by positivity), mul_nonneg_iff_of_pos_left hc]
  · simp only [ofPred_forall]
    exact MeasurableSet.iInter fun k => measurableSet_le measurable_const (by fun_prop)

/-- The partition function without external field is bounded below by the measure of the cone, if
`u k ≥ -b k` on `[0, ∞)`. -/
private theorem le_log_partition_of_cone (hκ : 0 < κ) (hu : ∀ k, Measurable (u k))
    (hu0 : ∀ k x, u k x ≤ 0) (hu1 : ∀ k x, 0 ≤ x → -b k ≤ u k x) {d : Dis[N, M]} {L : ℝ}
    (hL : Real.exp (-L) ≤ (stdGaussian (ℝ^N)).real {σ : ℝ^N | ∀ k, 0 ≤ ∑ i, d.1 k i * σ i}) :
    N / 2 * Real.log (π / κ) - ∑ k, b k - L ≤ logZ[κ, 0, u, d] := by
  set v : Fin M → ℝ → ℝ := fun k x => min (u k x + b k) 0 with hv
  have hvm (k) : Measurable (v k) := ((hu k).add_const (b k)).min measurable_const
  have hv0 (k x) : v k x ≤ 0 := min_le_right _ _
  have h1 := setIntegral_exp_gaussian_le_shcherbinaTirozzi_partition (h := 0) (τ := fun _ => 0) hκ
    hvm hv0 (fun k x hx => min_eq_right (by linarith only [hu1 k x hx])) d.1 d.2
  simp only [zero_mul, Real.exp_zero, setIntegral_const, smul_eq_mul, mul_one] at h1
  rw [map_smul_stdGaussian_real_cone (by positivity)] at h1
  have hi := integrable_exp_neg_shcherbinaTirozziHamiltonian (h := 0) hκ hvm hv0 d.1 d.2
  have hZ := integral_exp_pos hi
  have h2 := (Real.le_log_iff_exp_le (by positivity)).2 (hL.trans h1)
  rw [Real.log_mul (by positivity) hZ.ne', Real.log_rpow (by positivity)] at h2
  have h3 : logZ[κ, 0, v, d] ≤ logZ[κ, 0, u, d] + ∑ k, b k := by
    refine log_integral_exp_le_log_integral_exp_add hi
      (integrable_exp_neg_shcherbinaTirozziHamiltonian hκ hu hu0 d.1 d.2)
      (ae_of_all _ fun σ => ?_)
    have h4 := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) =>
      min_le_left (u k ((Real.sqrt N)⁻¹ * ∑ i, d.1 k i * σ i) + b k) 0
    simp only [Finset.sum_add_distrib] at h4
    simp only [shcherbinaTirozziHamiltonian, hv]
    linarith only [h4]
  rw [← inv_div κ π, Real.log_inv]
  linarith only [h2, h3]

/-- The mean of the squared norm of one constraint. -/
private theorem integrable_and_integral_sum_sq (k : Fin M) :
    Integrable (fun d : Dis[N, M] => ∑ i, d.1 k i ^ 2) law[N, M] ∧
      ∫ d : Dis[N, M], ∑ i, d.1 k i ^ 2 ∂law[N, M] = N := by
  have hmp : MeasurePreserving (fun d : Dis[N, M] => d.1 k) law[N, M]
      (Measure.pi fun _ : Fin N => gaussianReal 0 1) :=
    (measurePreserving_eval (fun _ : Fin M => Measure.pi fun _ : Fin N => gaussianReal 0 1)
      k).comp measurePreserving_fst
  have hi (_ : Fin N) : Integrable (fun x : ℝ => x ^ 2) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal 2).integrable_sq
  refine ⟨hmp.integrable_comp_of_integrable (integrable_sum_comp_eval hi), ?_⟩
  have h := integral_map (f := fun x : Fin N → ℝ => ∑ i, x i ^ 2) hmp.aemeasurable
    (Measurable.aestronglyMeasurable (by fun_prop))
  rw [hmp.map_eq, integral_sum_comp_eval hi] at h
  simpa only [integral_sq_gaussianReal_zero_one, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one] using h.symm

/-- The mean of the normalized norm of one constraint on an event `B`. -/
private theorem integrable_and_integral_indicator_mul_sqrt_le (hκ : 0 < κ) (hN : 0 < N)
    {B : Set Dis[N, M]} (hB : MeasurableSet B) (k : Fin M) :
    Integrable (fun d => B.indicator (fun _ => (1 : ℝ)) d * √((κ * N)⁻¹ * ∑ i, d.1 k i ^ 2))
        law[N, M] ∧
      ∫ d, B.indicator (fun _ => (1 : ℝ)) d * √((κ * N)⁻¹ * ∑ i, d.1 k i ^ 2) ∂law[N, M] ≤
        √(law[N, M].real B / κ) := by
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.2 hN
  obtain ⟨hSi, hSe⟩ := integrable_and_integral_sum_sq (N := N) k
  have hsq (d : Dis[N, M]) : √((κ * N)⁻¹ * ∑ i, d.1 k i ^ 2) ^ 2 =
      (κ * N)⁻¹ * ∑ i, d.1 k i ^ 2 := Real.sq_sqrt (by positivity)
  have hm : Measurable fun d : Dis[N, M] => √((κ * N)⁻¹ * ∑ i, d.1 k i ^ 2) := by fun_prop
  have hX : MemLp (B.indicator fun _ => (1 : ℝ)) 2 law[N, M] :=
    (memLp_const 1).indicator hB.nullMeasurableSet
  have hY : MemLp (fun d : Dis[N, M] => √((κ * N)⁻¹ * ∑ i, d.1 k i ^ 2)) 2 law[N, M] := by
    refine (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).2 ?_
    simp only [hsq]
    exact hSi.const_mul _
  refine ⟨hX.integrable_mul hY, ?_⟩
  refine ((le_abs_self _).trans (abs_integral_mul_le_of_integral_sq_le hX hY
    (Real.sqrt_nonneg (law[N, M].real B)) (Real.sqrt_nonneg κ⁻¹) ?_ ?_)).trans_eq ?_
  · rw [Real.sq_sqrt measureReal_nonneg]
    have e (d) : B.indicator (fun _ => (1 : ℝ)) d ^ 2 = B.indicator 1 d := by
      by_cases hd : d ∈ B <;> simp [hd]
    simp only [e]
    exact (integral_indicator_one hB).le
  · rw [Real.sq_sqrt (by positivity)]
    simp only [hsq]
    rw [integral_const_mul, hSe]
    exact le_of_eq (by field_simp)
  · rw [← Real.sqrt_mul measureReal_nonneg, div_eq_mul_inv]

/-- The constants of the potentials are nonnegative, and their sum is a common constant. -/
private theorem nonneg_and_neg_sum_mul_le (hu0 : ∀ k x, u k x ≤ 0)
    (hub : ∀ k x, -b k * (1 + |x|) ≤ u k x) :
    (∀ k, 0 ≤ b k) ∧ ∀ k x, -(∑ k, b k) * (1 + |x|) ≤ u k x := by
  have h0 (k) : 0 ≤ b k := by
    have h1 := (hub k 0).trans (hu0 k 0)
    simp only [abs_zero, add_zero, mul_one] at h1
    linarith only [h1]
  exact ⟨h0, fun k x => (mul_le_mul_of_nonneg_right (neg_le_neg
    (Finset.single_le_sum (fun k _ => h0 k) (Finset.mem_univ k))) (by positivity)).trans (hub k x)⟩

/-- **A lower bound for the free energy from a lower bound outside an event `B`.** On `B` the
growth of the potentials gives a bound with the norm of the disorder. By the Cauchy--Schwarz
inequality, the event costs at most `√(P(B) / κ)` times the mean of the constants. -/
private theorem le_freeEnergy_of_forall_notMem (hκ : 0 < κ) (hN : 0 < N)
    (hu : ∀ k, Measurable (u k)) (hu0 : ∀ k x, u k x ≤ 0)
    (hub : ∀ k x, -b k * (1 + |x|) ≤ u k x)
    {B : Set Dis[N, M]} (hB : MeasurableSet B) {L : ℝ} (hL : 0 ≤ L)
    (H : ∀ d ∉ B, N / 2 * Real.log (π / κ) - ∑ k, b k - L * N ≤ logZ[κ, h, u, d]) :
    Real.log (π / κ) / 2 - L - avg[N, b] * (1 + √(law[N, M].real B / κ)) ≤
      free[N, M, κ, h, u] := by
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.2 hN
  obtain ⟨hb0, huD⟩ := nonneg_and_neg_sum_mul_le hu0 hub
  have hY := integrable_and_integral_indicator_mul_sqrt_le hκ hN hB
  have hpt (d) : N / 2 * Real.log (π / κ) - ∑ k, b k - L * N - ∑ k, b k *
      (B.indicator (fun _ => (1 : ℝ)) d * √((κ * N)⁻¹ * ∑ i, d.1 k i ^ 2)) ≤ logZ[κ, h, u, d] := by
    by_cases hd : d ∈ B
    · have hZ := integral_exp_pos
        (integrable_exp_neg_shcherbinaTirozziHamiltonian (h := h) hκ hu hu0 d.1 d.2)
      have h2 := Real.log_le_log (inv_pos.2 hZ)
        (inv_integral_exp_neg_shcherbinaTirozziHamiltonian_le_sum hκ hu hu0 hub d.1 d.2)
      have h1 : Real.log (κ / π) = -Real.log (π / κ) := by rw [← Real.log_inv, inv_div]
      rw [Real.log_inv, Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp,
        Real.log_rpow (by positivity)] at h2
      simp only [h1, mul_add, mul_one, Finset.sum_add_distrib] at h2
      simp only [indicator_of_mem hd, one_mul]
      linarith only [h2, mul_nonneg hL hN0.le]
    · simp only [indicator_of_notMem hd, zero_mul, mul_zero, Finset.sum_const_zero, sub_zero]
      exact H d hd
  have hint := integrable_finsetSum Finset.univ fun k _ => (hY k).1.const_mul (b k)
  have h3 := integral_mono ((integrable_const _).sub hint)
    (integrable_log_integral_exp_neg_shcherbinaTirozziHamiltonian (N := N) (h := h) hκ hu hu0 huD)
    hpt
  simp only [Pi.sub_apply] at h3
  rw [integral_const_sub_of_isProbabilityMeasure _ _ _ hint,
    integral_finsetSum _ fun k _ => (hY k).1.const_mul (b k)] at h3
  simp only [integral_const_mul] at h3
  have h4 := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) =>
    mul_le_mul_of_nonneg_left (hY k).2 (hb0 k)
  rw [← Finset.sum_mul] at h4
  rw [le_inv_mul_iff₀ hN0]
  refine le_trans (le_of_eq ?_) ((sub_le_sub_left h4 _).trans h3)
  field_simp
  ring

/-- The free energy does not change if some of the potentials are reflected. -/
private theorem integral_log_partition_comp_sign {D : ℝ} (hκ : 0 < κ)
    (hu : ∀ k, Measurable (u k)) (hu0 : ∀ k x, u k x ≤ 0)
    (huD : ∀ k x, -D * (1 + |x|) ≤ u k x) {s : Fin M → ℝ} (hs : ∀ k, s k = 1 ∨ s k = -1) :
    ∫ d : Dis[N, M], logZ[κ, h, fun k x => u k (s k * x), d] ∂law[N, M] =
      ∫ d : Dis[N, M], logZ[κ, h, u, d] ∂law[N, M] := by
  have hs1 (k : Fin M) : MeasurePreserving (fun x => s k * x) (gaussianReal 0 1)
      (gaussianReal 0 1) := by
    refine ⟨by fun_prop, ?_⟩
    rcases hs k with h | h <;> simp [h]
  have hmp : MeasurePreserving (fun d : Dis[N, M] => (fun k i => s k * d.1 k i, d.2)) law[N, M]
      law[N, M] :=
    (measurePreserving_pi _ _ fun k => measurePreserving_pi _ _ fun _ => hs1 k).prod
      (MeasurePreserving.id _)
  have h1 := integral_map hmp.aemeasurable (by
    rw [hmp.map_eq]
    exact (integrable_log_integral_exp_neg_shcherbinaTirozziHamiltonian (N := N) (h := h) hκ hu hu0
      huD).aestronglyMeasurable)
  rw [hmp.map_eq] at h1
  rw [h1]
  refine integral_congr_ae (ae_of_all _ fun d => ?_)
  simp only [shcherbinaTirozziHamiltonian, mul_assoc, ← Finset.mul_sum]
  simp only [mul_left_comm (s _)]

/-- **The free energy at small confinement, for loads less than two.** Let `M ≤ a N` with `a < 2`,
let `u k x ≥ -b k (1 + |x|)`, and let `u k ≥ -b k` on `[0, ∞)` or on `(-∞, 0]`. Then
`F(κ) ≥ log (π / κ) / 2 - C - β (1 + √(K exp (-N / K) / κ))` with `β = N⁻¹ ∑ k, b k`, where `C` and
`K` depend only on `a`. -/
theorem exists_le_shcherbinaTirozzi_freeEnergy_of_load_lt_two {a : ℝ} (ha : a < 2) :
    ∃ C K : ℝ, 0 ≤ C ∧ 0 < K ∧ ∀ (N M : ℕ) (κ h : ℝ) (u : Fin M → ℝ → ℝ) (b : Fin M → ℝ), 0 < N →
      (M : ℝ) ≤ a * N → 0 < κ → (∀ k, Measurable (u k)) → (∀ k x, u k x ≤ 0) →
      (∀ k x, -b k * (1 + |x|) ≤ u k x) →
      (∀ k, (∀ x, 0 ≤ x → -b k ≤ u k x) ∨ ∀ x, x ≤ 0 → -b k ≤ u k x) →
      Real.log (π / κ) / 2 - C - avg[N, b] * (1 + √(K * Real.exp (-N / K) / κ)) ≤
        free[N, M, κ, h, u] := by
  obtain ⟨C, K, hC, hK, H⟩ := exists_measureReal_stdGaussian_cone_lt_exp_le ha
  refine ⟨C, K, hC, hK, fun N M κ h u b hN hM hκ hu hu0 hub hu1 => ?_⟩
  obtain ⟨hb0, huD⟩ := nonneg_and_neg_sum_mul_le hu0 hub
  have hs (k : Fin M) : ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ ∀ x, 0 ≤ x → -b k ≤ u k (s * x) := by
    rcases hu1 k with h | h
    · exact ⟨1, .inl rfl, fun x hx => by simpa using h x hx⟩
    · exact ⟨-1, .inr rfl, fun x hx => h _ (by linarith only [hx])⟩
  choose s hs hs1 using hs
  have habs (k : Fin M) (x : ℝ) : |s k * x| = |x| := by rcases hs k with h | h <;> simp [h]
  set B : Set Dis[N, M] := {d | (stdGaussian (ℝ^N)).real
    {σ : ℝ^N | ∀ k, 0 ≤ ∑ i, d.1 k i * σ i} < Real.exp (-(C * N))} with hB
  have h1 := le_freeEnergy_of_forall_notMem (h := 0) (u := fun k x => u k (s k * x)) hκ hN
    (fun k => (hu k).comp (measurable_const_mul _)) (fun k x => hu0 k _)
    (fun k x => by simpa only [habs] using hub k (s k * x))
    (measurableSet_toMeasurable law[N, M] B) hC fun d hd =>
    le_log_partition_of_cone hκ (fun k => (hu k).comp (measurable_const_mul _))
      (fun k x => hu0 k _) hs1 (not_lt.1 fun h => hd (subset_toMeasurable _ _ h))
  rw [integral_log_partition_comp_sign hκ hu hu0 huD hs, measureReal_def, measure_toMeasurable,
    ← measureReal_def] at h1
  have hβ : 0 ≤ avg[N, b] := mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ => hb0 k)
  have h3 := mul_le_mul_of_nonneg_left (add_le_add_right (Real.sqrt_le_sqrt
    (div_le_div_of_nonneg_right (H N M hM) hκ.le)) 1) hβ
  have h4 := mul_le_mul_of_nonneg_left
    (integral_log_shcherbinaTirozziPartition_zero_field_le (N := N) (h := h) hκ hu hu0 huD)
    (inv_nonneg.2 (N.cast_nonneg : (0 : ℝ) ≤ N))
  linarith only [h1, h3, h4]

/-- A quadratic function below a function with linear decrease: `1 + |y| ≤ (3 + y²) / 2`. -/
private theorem neg_quadratic_le {n c : ℝ} (hn : 0 < n) (hc : 0 ≤ c) (S : ℝ) :
    -(c / (2 * n) * S ^ 2) - 3 / 2 * c ≤ -c * (1 + |(√n)⁻¹ * S|) := by
  have e : c / (2 * n) * S ^ 2 = c * (|(√n)⁻¹ * S| ^ 2 / 2) := by
    rw [sq_abs, mul_pow, inv_pow, Real.sq_sqrt hn.le]
    field_simp
  rw [e]
  linarith only [mul_nonneg hc (sq_nonneg (|(√n)⁻¹ * S| - 1))]

/-- **The free energy at small confinement, for loads less than one.** Let `u k x ≥ -b k (1 + |x|)`,
without a condition on a half-line. Then `F(κ) ≥ log π / 2 - (1 - M / N) log κ / 2 - 2 β` for
`κ ≤ 1`, with `β = N⁻¹ ∑ k, b k`. The potentials are at least `-b k (3 + x²) / 2`, and the partition
function for these quadratic potentials is a Gaussian integral. -/
theorem le_shcherbinaTirozzi_freeEnergy_of_quadratic (hκ : 0 < κ) (hκ1 : κ ≤ 1) (hN : 0 < N)
    (hu : ∀ k, Measurable (u k)) (hu0 : ∀ k x, u k x ≤ 0)
    (hub : ∀ k x, -b k * (1 + |x|) ≤ u k x) :
    Real.log π / 2 - (1 - M / N) * Real.log κ / 2 - 2 * avg[N, b] ≤ free[N, M, κ, h, u] := by
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.2 hN
  obtain ⟨hb0, huD⟩ := nonneg_and_neg_sum_mul_le hu0 hub
  have hS (k : Fin M) := integrable_and_integral_sum_sq (N := N) k
  have hpt (d : Dis[N, M]) : (N * Real.log π - (N - M) * Real.log κ) / 2 - 3 / 2 * ∑ k, b k -
      ∑ k, b k / (4 * N) * ∑ i, d.1 k i ^ 2 ≤ logZ[κ, 0, u, d] := by
    have h1 := le_log_integral_exp_neg_mul_sq_norm_sub_sum_sq hκ
      (Matrix.of fun k i => √(b k / (2 * N)) * d.1 k i)
    have e1 (k : Fin M) : √(b k / (2 * N)) ^ 2 = b k / (2 * N) :=
      Real.sq_sqrt (div_nonneg (hb0 k) (by positivity))
    simp only [Matrix.of_apply, mul_pow, e1, Fintype.card_fin, ← Finset.mul_sum, mul_assoc] at h1
    have hZ := integrable_exp_neg_shcherbinaTirozziHamiltonian (h := 0) hκ hu hu0 d.1 d.2
    have h2 : Real.log (∫ σ : ℝ^N, Real.exp (-(κ * ‖σ‖ ^ 2 +
        ∑ k, b k / (2 * N) * (∑ i, d.1 k i * σ i) ^ 2))) ≤ logZ[κ, 0, u, d] + 3 / 2 * ∑ k, b k := by
      refine log_integral_exp_le_log_integral_exp_add ?_ hZ (ae_of_all _ fun σ => ?_)
      · refine integrable_exp_of_confining hκ (by fun_prop) (A := 0) (B := 0) fun σ => ?_
        have := Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) =>
          mul_nonneg (div_nonneg (hb0 k) (by positivity : 0 ≤ 2 * (N : ℝ)))
            (sq_nonneg (∑ i, d.1 k i * σ i))
        linarith only [this]
      · have h3 (k : Fin M) : -(b k / (2 * N) * (∑ i, d.1 k i * σ i) ^ 2) - 3 / 2 * b k ≤
            u k ((√N)⁻¹ * ∑ i, d.1 k i * σ i) :=
          (neg_quadratic_le hN0 (hb0 k) _).trans (hub k _)
        have h4 := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => h3 k
        rw [Finset.sum_sub_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum] at h4
        simp only [shcherbinaTirozziHamiltonian]
        linarith only [h4]
    have h5 : ∑ k, b k / (4 * N) * ∑ i, d.1 k i ^ 2 =
        (∑ k, b k / (2 * N) * ∑ i, d.1 k i ^ 2) / 2 := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun k _ => by ring
    have h6 := mul_nonneg (sub_nonneg.2 hκ1) (Nat.cast_nonneg (α := ℝ) M)
    rw [h5]
    linarith only [h1, h2, h6]
  have hint := integrable_finsetSum Finset.univ fun k _ => (hS k).1.const_mul (b k / (4 * N))
  have h1 := (integral_mono ((integrable_const _).sub hint)
    (integrable_log_integral_exp_neg_shcherbinaTirozziHamiltonian (N := N) (h := 0) hκ hu hu0 huD)
    hpt).trans (integral_log_shcherbinaTirozziPartition_zero_field_le (h := h) hκ hu hu0 huD)
  simp only [Pi.sub_apply] at h1
  rw [integral_const_sub_of_isProbabilityMeasure _ _ _ hint,
    integral_finsetSum _ fun k _ => (hS k).1.const_mul _] at h1
  have h2 (k : Fin M) : b k / (4 * N) * N = b k / 4 := by field_simp
  simp only [integral_const_mul, (hS _).2, h2, ← Finset.sum_div] at h1
  rw [le_inv_mul_iff₀ hN0]
  refine le_trans (le_of_sub_nonneg ?_) h1
  have h3 := Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) => hb0 k
  have e : (N : ℝ) * (Real.log π / 2 - (1 - M / N) * Real.log κ / 2 - 2 * avg[N, b]) =
      (N * Real.log π - (N - M) * Real.log κ) / 2 - 2 * ∑ k, b k := by field_simp
  rw [e]
  linarith only [h3]

/-- **The self-overlap at a small confinement is large**, for fixed potentials, if the load is less
than one, or if it is less than two and every potential is bounded below on a half-line:
`𝔼⟨R₁₁⟩ ≥ c log (1 / κ) - C - 2 β - h² / 4` with `β = N⁻¹ ∑ k, b k`, for all `κ ≤ 1` with
`K exp (-N / K) ≤ κ`. The constants depend only on `a`. -/
theorem exists_le_selfOverlap_of_load_lt_two {a : ℝ} (ha : a < 2) :
    ∃ c C K : ℝ, 0 < c ∧ 0 ≤ C ∧ 0 < K ∧ ∀ (N M : ℕ) (κ h : ℝ) (u : Fin M → ℝ → ℝ)
      (b : Fin M → ℝ), 0 < N → (M : ℝ) ≤ a * N → 0 < κ → κ ≤ 1 → K * Real.exp (-N / K) ≤ κ →
      (∀ k, Measurable (u k)) → (∀ k x, u k x ≤ 0) → (∀ k x, -b k * (1 + |x|) ≤ u k x) →
      (a < 1 ∨ ∀ k, (∀ x, 0 ≤ x → -b k ≤ u k x) ∨ ∀ x, x ≤ 0 → -b k ≤ u k x) →
      c * -Real.log κ - C - 2 * avg[N, b] - h ^ 2 / 4 ≤ selfOverlap[N, M, κ, h, u] := by
  obtain ⟨C, K, hC, hK, H⟩ := exists_le_shcherbinaTirozzi_freeEnergy_of_load_lt_two ha
  obtain ⟨c, hc, hc1, hca⟩ : ∃ c : ℝ, 0 < c ∧ c ≤ 1 / 2 ∧ (a < 1 → c ≤ (1 - a) / 2) := by
    by_cases h : a < 1
    · exact ⟨min (1 / 2) ((1 - a) / 2), lt_min one_half_pos (by linarith only [h]),
        min_le_left _ _, fun _ => min_le_right _ _⟩
    · exact ⟨1 / 2, one_half_pos, le_rfl, fun h' => (h h').elim⟩
  refine ⟨c, C, K, hc, hC, hK, fun N M κ h u b hN hM hκ hκ1 hκK hu hu0 hub hu1 => ?_⟩
  obtain ⟨hb0, huD⟩ := nonneg_and_neg_sum_mul_le hu0 hub
  have hl : 0 ≤ -Real.log κ := neg_nonneg.2 (Real.log_nonpos hκ.le hκ1)
  have hF : Real.log π / 2 + c * -Real.log κ - C - 2 * avg[N, b] ≤ free[N, M, κ, h, u] := by
    rcases hu1 with h1 | h1
    · refine le_trans ?_ (le_shcherbinaTirozzi_freeEnergy_of_quadratic hκ hκ1 hN hu hu0 hub)
      have h2 : (M : ℝ) / N ≤ a := (div_le_iff₀ (Nat.cast_pos.2 hN)).2 hM
      have h3 := mul_le_mul_of_nonneg_right
        ((hca h1).trans (by linarith only [h2] : (1 - a) / 2 ≤ (1 - M / N) / 2)) hl
      linarith only [h3, hC]
    · refine le_trans ?_ (H N M κ h u b hN hM hκ hu hu0 hub h1)
      have hβ : 0 ≤ avg[N, b] := mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ => hb0 k)
      have h5 := mul_le_mul_of_nonneg_left (add_le_add_right
        (Real.sqrt_le_one.2 ((div_le_one hκ).2 hκK)) 1) hβ
      rw [Real.log_div Real.pi_ne_zero hκ.ne']
      linarith only [h5, mul_le_mul_of_nonneg_right hc1 hl]
  have h2 := shcherbinaTirozzi_freeEnergy_le (h := h) one_pos hN hu hu0 huD
  have h3 := sub_mul_selfOverlap_le_freeEnergy_sub (h := h) hκ one_pos hN
    (le_ten_mul_of_le_mul ha hM) hu hu0 huD
  have h4 : 0 ≤ selfOverlap[N, M, κ, h, u] :=
    integral_nonneg fun _ => integral_nonneg fun _ => by positivity
  rw [div_one, mul_one] at h2
  linarith only [hF, h2, h3, mul_nonneg hκ.le h4]

/-- **A lower bound for the free energy at every confinement and every load:**
`F(κ) ≥ log (π / κ) / 2 - β (1 + √(1 / κ))` with `β = N⁻¹ ∑ k, b k`. -/
theorem le_shcherbinaTirozzi_freeEnergy (hκ : 0 < κ) (hN : 0 < N) (hu : ∀ k, Measurable (u k))
    (hu0 : ∀ k x, u k x ≤ 0) (hub : ∀ k x, -b k * (1 + |x|) ≤ u k x) :
    Real.log (π / κ) / 2 - avg[N, b] * (1 + √(1 / κ)) ≤ free[N, M, κ, h, u] := by
  simpa only [probReal_univ, sub_zero] using le_freeEnergy_of_forall_notMem (h := h) hκ hN hu hu0
    hub MeasurableSet.univ (le_refl 0) fun d hd => (hd (mem_univ d)).elim

/-- **An upper bound for the self-overlap at every confinement**, for fixed potentials and loads up
to ten: `κ 𝔼⟨R₁₁⟩ / 2 ≤ log 2 / 2 + h² / (2 κ) + β (1 + √(1 / κ))` with `β = N⁻¹ ∑ k, b k`. -/
theorem mul_selfOverlap_le (hκ : 0 < κ) (hN : 0 < N) (hM : M ≤ 10 * N)
    (hu : ∀ k, Measurable (u k)) (hu0 : ∀ k x, u k x ≤ 0)
    (hub : ∀ k x, -b k * (1 + |x|) ≤ u k x) :
    κ / 2 * selfOverlap[N, M, κ, h, u] ≤
      Real.log 2 / 2 + h ^ 2 / (2 * κ) + avg[N, b] * (1 + √(1 / κ)) := by
  obtain ⟨hb0, huD⟩ := nonneg_and_neg_sum_mul_le hu0 hub
  have h1 := le_shcherbinaTirozzi_freeEnergy (h := h) hκ hN hu hu0 hub
  have h2 := shcherbinaTirozzi_freeEnergy_le (h := h) (half_pos hκ) hN hu hu0 huD
  have h3 := sub_mul_selfOverlap_le_freeEnergy_sub (h := h) hκ (half_pos hκ) hN hM hu hu0 huD
  have h6 : 4 * (κ / 2) = 2 * κ := by ring
  have h7 : Real.log (π / (κ / 2)) = Real.log 2 + Real.log (π / κ) := by
    rw [← Real.log_mul two_ne_zero (by positivity)]
    congr 1
    field_simp
  rw [h6, h7] at h2
  linarith only [h1, h2, h3]

/-- An exponentially small quantity is eventually at most a given positive number. -/
private theorem exists_forall_mul_exp_neg_div_le {K ε : ℝ} (hK : 0 < K) (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → K * Real.exp (-N / K) ≤ ε := by
  have h : Filter.Tendsto (fun N : ℕ => K * Real.exp (-((N : ℝ) / K))) Filter.atTop (nhds 0) := by
    simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_natCast_atTop_atTop.atTop_div_const hK)).const_mul K
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.1 (h.eventually_le_const hε)
  exact ⟨N₀, fun N hN => by simpa only [neg_div] using hN₀ N hN⟩

section RandomPotentials

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : Ω → Fin M → ℝ → ℝ}

/-- The energy is measurable in the potentials, the disorder and the spins. -/
private theorem measurable_neg_hamiltonian_of_random (κ h : ℝ)
    (hW : ∀ k, Measurable fun z : Ω × ℝ => W z.1 k z.2) :
    Measurable fun q : (Ω × Dis[N, M]) × ℝ^N =>
      -shcherbinaTirozziHamiltonian κ h (W q.1.1) q.1.2.1 q.1.2.2 q.2 := by
  simp only [shcherbinaTirozziHamiltonian]
  have h2 (k : Fin M) : Measurable fun q : (Ω × Dis[N, M]) × ℝ^N =>
      W q.1.1 k ((Real.sqrt N)⁻¹ * ∑ i, q.1.2.1 k i * q.2 i) :=
    (hW k).comp (f := fun q : (Ω × Dis[N, M]) × ℝ^N =>
      (q.1.1, (Real.sqrt N)⁻¹ * ∑ i, q.1.2.1 k i * q.2 i)) (by fun_prop)
  fun_prop

/-- The mean self-overlap is measurable in the potentials. -/
private theorem stronglyMeasurable_selfOverlap (κ h : ℝ)
    (hW : ∀ k, Measurable fun z : Ω × ℝ => W z.1 k z.2) :
    StronglyMeasurable fun ω => selfOverlap[N, M, κ, h, W ω] :=
  (measurable_integral_tilted (μ := (volume : Measure (ℝ^N)))
    (e := fun (p : Ω × Dis[N, M]) σ => -shcherbinaTirozziHamiltonian κ h (W p.1) p.2.1 p.2.2 σ)
    (Y := fun σ => (N : ℝ)⁻¹ * ‖σ‖ ^ 2) (measurable_neg_hamiltonian_of_random κ h hW)
    (by fun_prop)).stronglyMeasurable.integral_prod_right'

/-- The mean free energy is integrable over the law of the potentials. -/
theorem integrable_freeEnergy_of_random [IsFiniteMeasure P] (hκ : 0 < κ) (hN : 0 < N)
    (hW : ∀ k, Measurable fun z : Ω × ℝ => W z.1 k z.2) (hW0 : ∀ ω k x, W ω k x ≤ 0)
    {b : Ω → Fin M → ℝ} (hb : ∀ k, Integrable (fun ω => b ω k) P)
    (hWb : ∀ ω k x, -b ω k * (1 + |x|) ≤ W ω k x) :
    Integrable (fun ω => free[N, M, κ, h, W ω]) P := by
  have hWm (ω) (k) : Measurable (W ω k) := (hW k).comp measurable_prodMk_left
  have h1 : StronglyMeasurable fun ω => free[N, M, κ, h, W ω] :=
    ((measurable_neg_hamiltonian_of_random κ h hW).exp.stronglyMeasurable.integral_prod_right'
      (ν := (volume : Measure (ℝ^N)))).measurable.log.stronglyMeasurable.integral_prod_right'
      |>.const_mul _
  refine integrable_of_le_of_le h1.aestronglyMeasurable (ae_of_all _ fun ω =>
    le_freeEnergy_of_forall_notMem (h := h) hκ hN (hWm ω) (hW0 ω) (hWb ω) MeasurableSet.univ
      (le_refl 0) fun d hd => (hd (mem_univ d)).elim) (ae_of_all _ fun ω =>
    shcherbinaTirozzi_freeEnergy_le (h := h) hκ hN (hWm ω) (hW0 ω)
      (nonneg_and_neg_sum_mul_le (hW0 ω) (hWb ω)).2) ?_ (integrable_const _)
  exact (integrable_const _).sub
    (((integrable_finsetSum Finset.univ fun k _ => hb k).const_mul (N : ℝ)⁻¹).mul_const _)

/-- The self-overlap is integrable over the law of the potentials. -/
theorem integrable_selfOverlap_of_random [IsFiniteMeasure P] (hκ : 0 < κ) (hN : 0 < N)
    (hM : M ≤ 10 * N) (hW : ∀ k, Measurable fun z : Ω × ℝ => W z.1 k z.2)
    (hW0 : ∀ ω k x, W ω k x ≤ 0) {b : Ω → Fin M → ℝ} (hb : ∀ k, Integrable (fun ω => b ω k) P)
    (hWb : ∀ ω k x, -b ω k * (1 + |x|) ≤ W ω k x) :
    Integrable (fun ω => selfOverlap[N, M, κ, h, W ω]) P := by
  refine (((integrable_const (Real.log 2 / 2 + h ^ 2 / (2 * κ))).add
    (((integrable_finsetSum Finset.univ fun k _ => hb k).const_mul (N : ℝ)⁻¹).mul_const
      (1 + √(1 / κ)))).const_mul (κ / 2)⁻¹).mono'
    (stronglyMeasurable_selfOverlap κ h hW).aestronglyMeasurable (ae_of_all _ fun ω => ?_)
  rw [Real.norm_of_nonneg (integral_nonneg fun _ => integral_nonneg fun _ => by positivity),
    le_inv_mul_iff₀ (half_pos hκ)]
  exact mul_selfOverlap_le hκ hN hM (fun k => (hW k).comp measurable_prodMk_left) (hW0 ω) (hWb ω)

/-- The mean of the constants is at most `a D`, if the mean of each constant is at most `D`. -/
private theorem integral_avg_le {a D : ℝ} (hD : 0 ≤ D) (hN : 0 < N) (hM : (M : ℝ) ≤ a * N)
    {b : Ω → Fin M → ℝ} (hb : ∀ k, Integrable (fun ω => b ω k) P)
    (hbD : ∀ k, ∫ ω, b ω k ∂P ≤ D) : ∫ ω, avg[N, b ω] ∂P ≤ a * D := by
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.2 hN
  rw [integral_const_mul, integral_finsetSum _ fun k _ => hb k, inv_mul_le_iff₀ hN0]
  refine (Finset.sum_le_card_nsmul _ _ D fun k _ => hbD k).trans ?_
  rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  linarith only [mul_le_mul_of_nonneg_right hM hD]

/-- **The self-overlap at a small and at a large confinement**, uniformly in `N`, for loads less
than two and random potentials which are independent of the constraints. The potentials satisfy
`-b k (1 + |x|) ≤ W k x ≤ 0`, where the constants `b k` are random with means at most `D`. If the
load is not less than one, then `W k ≥ -b k` on `[0, ∞)` or on `(-∞, 0]`. The numbers `κ₀`, `κ₁`
and `N₀` depend only on `a`, `D`, `h₀`, `ρ₀` and `ρ₁`. -/
theorem exists_lt_integral_selfOverlap_lt.{v} {a : ℝ} (ha : a < 2) {D : ℝ} (hD : 0 ≤ D)
    (h₀ ρ₁ : ℝ) {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀) :
    ∃ κ₀ κ₁ : ℝ, 0 < κ₀ ∧ κ₀ ≤ κ₁ ∧ ∃ N₀ : ℕ, 0 < N₀ ∧ ∀ (N M : ℕ) (h : ℝ) (Ω : Type v)
      [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (W : Ω → Fin M → ℝ → ℝ)
      (b : Ω → Fin M → ℝ), N₀ ≤ N → (M : ℝ) ≤ a * N → |h| ≤ h₀ →
      (∀ k, Measurable fun z : Ω × ℝ => W z.1 k z.2) → (∀ ω k x, W ω k x ≤ 0) →
      (∀ k, Integrable (fun ω => b ω k) P) → (∀ k, ∫ ω, b ω k ∂P ≤ D) →
      (∀ ω k x, -b ω k * (1 + |x|) ≤ W ω k x) →
      (a < 1 ∨ ∀ ω k, (∀ x, 0 ≤ x → -b ω k ≤ W ω k x) ∨ ∀ x, x ≤ 0 → -b ω k ≤ W ω k x) →
      ρ₁ < ∫ ω, selfOverlap[N, M, κ₀, h, W ω] ∂P ∧
        ∫ ω, selfOverlap[N, M, κ₁, h, W ω] ∂P < ρ₀ := by
  obtain ⟨c, C, K, hc, hC, hK, H⟩ := exists_le_selfOverlap_of_load_lt_two ha
  set A : ℝ := C + 2 * (|a| * D) + h₀ ^ 2 / 4 + |ρ₁| + 1 with hA
  have hA0 : 0 < A := by positivity
  set κ₀ := Real.exp (-(A / c)) with hκ₀
  have hκ₀0 : 0 < κ₀ := Real.exp_pos _
  have hκ₀1 : κ₀ ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity))
  obtain ⟨N₀, hN₀⟩ := exists_forall_mul_exp_neg_div_le hK hκ₀0
  set A' : ℝ := Real.log 2 / 2 + h₀ ^ 2 / 2 + 2 * (|a| * D) + 1 with hA'
  have hA'0 : 0 < A' := by positivity
  have hκ₁1 : 1 ≤ 1 + 2 * A' / ρ₀ := le_add_of_nonneg_right (by positivity)
  refine ⟨κ₀, 1 + 2 * A' / ρ₀, hκ₀0, hκ₀1.trans hκ₁1, max N₀ 1, by positivity,
    fun N M h Ω _ P _ W b hN hM hh hW hW0 hb hbD hWb hW1 => ?_⟩
  have hN1 : 0 < N := (le_max_right _ _).trans hN
  have hM' := le_ten_mul_of_le_mul ha hM
  have hh2 : h ^ 2 ≤ h₀ ^ 2 := sq_le_sq' (abs_le.1 hh).1 (abs_le.1 hh).2
  have hWm (ω) (k) : Measurable (W ω k) := (hW k).comp measurable_prodMk_left
  have hbi := (integrable_finsetSum Finset.univ fun k _ => hb k).const_mul (N : ℝ)⁻¹
  have hβ := (integral_avg_le hD hN1 hM hb hbD).trans
    (mul_le_mul_of_nonneg_right (le_abs_self a) hD)
  constructor
  · have h1 := integral_mono ((integrable_const (c * -Real.log κ₀ - C - h ^ 2 / 4)).sub
      (hbi.const_mul 2)) (integrable_selfOverlap_of_random (h := h) hκ₀0 hN1 hM' hW hW0 hb hWb)
      fun ω => (le_of_eq (by simp only [Pi.sub_apply]; ring)).trans (H N M κ₀ h (W ω) (b ω) hN1 hM
        hκ₀0 hκ₀1 (hN₀ N ((le_max_left _ _).trans hN)) (hWm ω) (hW0 ω) (hWb ω)
        (hW1.imp_right fun h => h ω))
    simp only [Pi.sub_apply] at h1
    have h2 : c * -Real.log κ₀ = A := by rw [hκ₀, Real.log_exp, neg_neg, mul_div_cancel₀ _ hc.ne']
    rw [integral_const_sub_of_isProbabilityMeasure _ _ _ (hbi.const_mul 2), integral_const_mul]
      at h1
    linarith only [h1, h2, hh2, hβ, hA, le_abs_self ρ₁]
  · set κ₁ := 1 + 2 * A' / ρ₀ with hκ₁
    have hκ₁0 : 0 < κ₁ := one_pos.trans_le hκ₁1
    have h5 : √(1 / κ₁) ≤ 1 := Real.sqrt_le_one.2 ((div_le_one hκ₁0).2 hκ₁1)
    have h6 : h ^ 2 / (2 * κ₁) ≤ h₀ ^ 2 / 2 :=
      div_le_div₀ (sq_nonneg _) hh2 two_pos (by linarith only [hκ₁1])
    have h1 := integral_mono ((integrable_selfOverlap_of_random (h := h) hκ₁0 hN1 hM' hW hW0 hb
      hWb).const_mul (κ₁ / 2)) ((integrable_const (Real.log 2 / 2 + h₀ ^ 2 / 2)).add
      (hbi.const_mul 2)) fun ω => (mul_selfOverlap_le hκ₁0 hN1 hM' (hWm ω) (hW0 ω) (hWb ω)).trans
        (by
          have h7 := mul_le_mul_of_nonneg_left h5 (mul_nonneg (by positivity)
            (Finset.sum_nonneg fun k _ => (nonneg_and_neg_sum_mul_le (hW0 ω) (hWb ω)).1 k) :
              0 ≤ avg[N, b ω])
          simp only [Pi.add_apply]
          linarith only [h6, h7])
    simp only [Pi.add_apply] at h1
    rw [integral_const_add_of_isProbabilityMeasure _ _ _ (hbi.const_mul 2), integral_const_mul 2,
      integral_const_mul] at h1
    have h8 : 2 * A' < κ₁ * ρ₀ := (div_lt_iff₀ hρ₀).1 (lt_one_add _ : 2 * A' / ρ₀ < κ₁)
    refine lt_of_mul_lt_mul_left ?_ hκ₁0.le
    linarith only [h1, hβ, h8, hA']

/-- **The mean self-overlap is continuous in the confinement**, for random potentials. -/
theorem continuousOn_integral_selfOverlap_of_random [IsFiniteMeasure P] (hN : 0 < N)
    (hM : M ≤ 10 * N) (hW : ∀ k, Measurable fun z : Ω × ℝ => W z.1 k z.2)
    (hW0 : ∀ ω k x, W ω k x ≤ 0) {b : Ω → Fin M → ℝ} (hb : ∀ k, Integrable (fun ω => b ω k) P)
    (hWb : ∀ ω k x, -b ω k * (1 + |x|) ≤ W ω k x) :
    ContinuousOn (fun κ => ∫ ω, selfOverlap[N, M, κ, h, W ω] ∂P) (Ioi 0) := by
  intro κ hκ
  have hκ2 : 0 < κ / 2 := half_pos hκ
  have hWm (ω) (k) : Measurable (W ω k) := (hW k).comp measurable_prodMk_left
  suffices H : ContinuousOn (fun κ => ∫ ω, selfOverlap[N, M, κ, h, W ω] ∂P) (Ici (κ / 2)) from
    (H.continuousAt (Ici_mem_nhds (half_lt_self hκ))).continuousWithinAt
  refine continuousOn_of_dominated
    (fun κ' _ => (stronglyMeasurable_selfOverlap κ' h hW).aestronglyMeasurable)
    (fun κ' hκ' => ae_of_all _ fun ω => ?_)
    (integrable_selfOverlap_of_random (h := h) hκ2 hN hM hW hW0 hb hWb) (ae_of_all _ fun ω =>
      (continuousOn_selfOverlap hN hM (hWm ω) (hW0 ω)
        (nonneg_and_neg_sum_mul_le (hW0 ω) (hWb ω)).2).mono fun κ' hκ' => hκ2.trans_le hκ')
  rw [Real.norm_of_nonneg (integral_nonneg fun _ => integral_nonneg fun _ => by positivity)]
  exact antitoneOn_selfOverlap hN hM (hWm ω) (hW0 ω)
    (nonneg_and_neg_sum_mul_le (hW0 ω) (hWb ω)).2 hκ2 (hκ2.trans_le hκ') hκ'

end RandomPotentials

/-- **The confinement which gives a prescribed self-overlap.** Let the load be at most `a < 2`. The
potentials are random and independent of the constraints, with `-b k (1 + |x|) ≤ W k x ≤ 0` and
`W k ≥ -b k` on `[0, ∞)` or on `(-∞, 0]`; for monotone potentials the last condition follows from
the first, and for `a < 1` it is not needed. The constants `b k` are random with means at most `D`.
Then there are `0 < κ₀ ≤ κ₁` such that for all large `N` every `ρ ∈ [ρ₀, ρ₁]` is the mean
self-overlap at some `κ ∈ [κ₀, κ₁]`, and this `κ` minimizes the mean free energy plus `κ ρ` over
`(0, ∞)`. The bounds `κ₀, κ₁` and the threshold for `N` do not depend on `N`, `M`, `h` or the
potentials. Fixed potentials are the case of a one-point space. -/
theorem exists_confinement_integral_selfOverlap_eq.{v} {a : ℝ} (ha : a < 2) {D : ℝ} (hD : 0 ≤ D)
    (h₀ ρ₁ : ℝ) {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀) :
    ∃ κ₀ κ₁ : ℝ, 0 < κ₀ ∧ κ₀ ≤ κ₁ ∧ ∃ N₀ : ℕ, 0 < N₀ ∧ ∀ (N M : ℕ) (h : ℝ) (Ω : Type v)
      [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (W : Ω → Fin M → ℝ → ℝ)
      (b : Ω → Fin M → ℝ), N₀ ≤ N → (M : ℝ) ≤ a * N → |h| ≤ h₀ →
      (∀ k, Measurable fun z : Ω × ℝ => W z.1 k z.2) → (∀ ω k x, W ω k x ≤ 0) →
      (∀ k, Integrable (fun ω => b ω k) P) → (∀ k, ∫ ω, b ω k ∂P ≤ D) →
      (∀ ω k x, -b ω k * (1 + |x|) ≤ W ω k x) →
      (a < 1 ∨ ∀ ω k, (∀ x, 0 ≤ x → -b ω k ≤ W ω k x) ∨ ∀ x, x ≤ 0 → -b ω k ≤ W ω k x) →
      ∀ ρ ∈ Icc ρ₀ ρ₁, ∃ κ ∈ Icc κ₀ κ₁, ∫ ω, selfOverlap[N, M, κ, h, W ω] ∂P = ρ ∧
        ∀ κ', 0 < κ' → (∫ ω, free[N, M, κ, h, W ω] ∂P) + κ * ρ ≤
          (∫ ω, free[N, M, κ', h, W ω] ∂P) + κ' * ρ := by
  obtain ⟨κ₀, κ₁, hκ₀, hκ, N₀, hN₀, H⟩ := exists_lt_integral_selfOverlap_lt.{v} ha hD h₀ ρ₁ hρ₀
  refine ⟨κ₀, κ₁, hκ₀, hκ, N₀, hN₀, fun N M h Ω _ P _ W b hN hM hh hW hW0 hb hbD hWb hW1 ρ hρ => ?_⟩
  obtain ⟨h1, h2⟩ := H N M h Ω P W b hN hM hh hW hW0 hb hbD hWb hW1
  have hN1 := hN₀.trans_le hN
  have hM' := le_ten_mul_of_le_mul ha hM
  obtain ⟨κ, hκ, hκρ⟩ := intermediate_value_Icc' hκ
    ((continuousOn_integral_selfOverlap_of_random hN1 hM' hW hW0 hb hWb).mono
      fun κ hκ => hκ₀.trans_le hκ.1) ⟨h2.le.trans hρ.1, hρ.2.trans h1.le⟩
  refine ⟨κ, hκ, hκρ, fun κ' hκ' => ?_⟩
  have hκ0 := hκ₀.trans_le hκ.1
  have hf {κ : ℝ} (hκ : 0 < κ) := integrable_freeEnergy_of_random (h := h) hκ hN1 hW hW0 hb hWb
  have h3 := integral_mono ((integrable_selfOverlap_of_random (h := h) hκ0 hN1 hM' hW hW0 hb
    hWb).const_mul (κ - κ')) ((hf hκ').sub (hf hκ0)) fun ω =>
      sub_mul_selfOverlap_le_freeEnergy_sub (h := h) hκ0 hκ' hN1 hM'
        (fun k => (hW k).comp measurable_prodMk_left) (hW0 ω)
        (nonneg_and_neg_sum_mul_le (hW0 ω) (hWb ω)).2
  dsimp only at hκρ
  simp only [Pi.sub_apply] at h3
  rw [integral_const_mul, integral_sub (hf hκ') (hf hκ0), hκρ] at h3
  linarith only [h3]

/-- A monotone or antitone potential satisfies the condition on a half-line. -/
theorem forall_neg_le_or_of_monotone_or_antitone {D : ℝ} {u : ℝ → ℝ} (h0 : -D ≤ u 0)
    (hu : Monotone u ∨ Antitone u) :
    (∀ x, 0 ≤ x → -D ≤ u x) ∨ ∀ x, x ≤ 0 → -D ≤ u x :=
  hu.imp (fun h _ hx => h0.trans (h hx)) fun h _ hx => h0.trans (h hx)

end SpinGlasses
