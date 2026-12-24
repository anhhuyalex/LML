/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.StandardVector.InnerPowMoments
import LeanMachineLearning.ForMathlib.Probability.Gibbs.CentredFieldFreeEnergy

public import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.FreeEnergyConcentration
public import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.FreeEnergyIncrement
public import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.OverlapNotation

/-!
# The self-overlap as a function of the confinement

Let `F(κ) = N⁻¹ 𝔼 log Z(κ)` be the mean free energy of the Shcherbina--Tirozzi model with one
potential `u k ≤ 0` per constraint. Formally `F' = -𝔼⟨R₁₁⟩`, where `R₁₁ = ‖σ‖² / N`. This file
proves the integrated form `(κ - κ') 𝔼⟨R₁₁⟩_κ ≤ F(κ') - F(κ)` for all `κ, κ' > 0`, which holds for
measurable potentials. Hence the mean self-overlap is nonincreasing in `κ`. It is also continuous.

The file also has an upper bound for `F(κ)`, which holds for every number `M` of constraints, and
the fact that the Gaussian external field does not decrease `F`. A lower bound for loads less than
two is in `ConfinementLowerBound.lean`.

## Main results

* `SpinGlasses.sub_mul_selfOverlap_le_freeEnergy_sub`: the integrated derivative.
* `SpinGlasses.antitoneOn_selfOverlap` and `SpinGlasses.continuousOn_selfOverlap`.
* `SpinGlasses.integral_log_shcherbinaTirozziPartition_zero_field_le`: removal of the field.
* `SpinGlasses.shcherbinaTirozzi_freeEnergy_le`: the upper bound for the free energy.

## References

* M. Talagrand, *Mean Field Models for Spin Glasses*, Volume I, Springer, 2011, Section 3.1.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped Real SpinGlasses.ConstraintOverlaps

namespace SpinGlasses

/-- The logarithm of the partition function at the disorder `d`. -/
local notation "logZ[" κ ", " h ", " u ", " d "]" =>
  Real.log (∫ σ, Real.exp (-shcherbinaTirozziHamiltonian κ h u (Prod.fst d) (Prod.snd d) σ))

/-- The mean free energy. -/
local notation "free[" N ", " M ", " κ ", " h ", " u "]" =>
  (N : ℝ)⁻¹ * ∫ d : Dis[N, M], logZ[κ, h, u, d] ∂law[N, M]

variable {N M : ℕ} {κ κ' h D : ℝ} {u : Fin M → ℝ → ℝ}

/-- The confinement enters the energy through one term. -/
private theorem neg_shcherbinaTirozziHamiltonian_eq_add (κ κ' h : ℝ) (u : Fin M → ℝ → ℝ)
    (g : Fin M → Fin N → ℝ) (g₀ : Fin N → ℝ) (σ : ℝ^N) :
    -shcherbinaTirozziHamiltonian κ' h u g g₀ σ =
      -shcherbinaTirozziHamiltonian κ h u g g₀ σ + (κ - κ') * ‖σ‖ ^ 2 := by
  simp only [shcherbinaTirozziHamiltonian]
  ring

/-- The Gibbs average of the self-overlap is integrable in the disorder. -/
theorem integrable_integral_selfOverlap (hκ : 0 < κ) (hN : 0 < N) (hM : M ≤ 10 * N)
    (hu : ∀ k, Measurable (u k)) (hu0 : ∀ k x, u k x ≤ 0) (huD : ∀ k x, -D * (1 + |x|) ≤ u k x) :
    Integrable (fun d : Dis[N, M] => ∫ σ : ℝ^N, (N : ℝ)⁻¹ * ‖σ‖ ^ 2 ∂gibbs[κ, h, u, d])
      law[N, M] := by
  obtain ⟨K, -, H⟩ := exists_integral_integral_sq_norm_pow_shcherbinaTirozziGibbs_le κ |h| D hκ
  have h1 := (H N M 1 κ h u le_rfl le_rfl hM (by omega) hu hu0 huD).1
  simp only [mul_one] at h1
  simpa only [integral_const_mul] using h1.const_mul (N : ℝ)⁻¹

/-- **The derivative of the free energy in the confinement, integrated form:**
`(κ - κ') 𝔼⟨R₁₁⟩_κ ≤ F(κ') - F(κ)`. Both signs of `κ - κ'` are allowed. -/
theorem sub_mul_selfOverlap_le_freeEnergy_sub (hκ : 0 < κ) (hκ' : 0 < κ') (hN : 0 < N)
    (hM : M ≤ 10 * N) (hu : ∀ k, Measurable (u k)) (hu0 : ∀ k x, u k x ≤ 0)
    (huD : ∀ k x, -D * (1 + |x|) ≤ u k x) :
    (κ - κ') * selfOverlap[N, M, κ, h, u] ≤ free[N, M, κ', h, u] - free[N, M, κ, h, u] := by
  have hl {κ : ℝ} (hκ : 0 < κ) := integrable_log_integral_exp_neg_shcherbinaTirozziHamiltonian
    (N := N) (h := h) hκ hu hu0 huD
  have hR := integrable_integral_selfOverlap (h := h) hκ hN hM hu hu0 huD
  rw [← mul_sub, ← integral_sub (hl hκ') (hl hκ), ← integral_const_mul, ← integral_const_mul]
  refine integral_mono (hR.const_mul _) (((hl hκ').sub (hl hκ)).const_mul _) fun d => ?_
  have h1 := integral_tilted_le_log_integral_exp_add_sub_log_integral_exp
    (integrable_exp_neg_shcherbinaTirozziHamiltonian (h := h) hκ hu hu0 d.1 d.2)
    (a := fun σ => (κ - κ') * ‖σ‖ ^ 2)
    (by simpa only [← neg_shcherbinaTirozziHamiltonian_eq_add] using
      integrable_exp_neg_shcherbinaTirozziHamiltonian (h := h) hκ' hu hu0 d.1 d.2)
    ((memLp_id_shcherbinaTirozziGibbs hκ hu hu0 d.1 d.2).norm.integrable_sq.const_mul _)
  simp only [← neg_shcherbinaTirozziHamiltonian_eq_add, integral_const_mul] at h1
  simp only [integral_const_mul]
  calc _ = (N : ℝ)⁻¹ * ((κ - κ') * ∫ σ : ℝ^N, ‖σ‖ ^ 2 ∂gibbs[κ, h, u, d]) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h1 (by positivity)

/-- **The mean self-overlap is nonincreasing in the confinement.** -/
theorem antitoneOn_selfOverlap (hN : 0 < N) (hM : M ≤ 10 * N) (hu : ∀ k, Measurable (u k))
    (hu0 : ∀ k x, u k x ≤ 0) (huD : ∀ k x, -D * (1 + |x|) ≤ u k x) :
    AntitoneOn (fun κ => selfOverlap[N, M, κ, h, u]) (Ioi 0) := by
  intro κ hκ κ' hκ' hle
  rcases hle.eq_or_lt with rfl | hlt
  · exact le_rfl
  have h1 := sub_mul_selfOverlap_le_freeEnergy_sub (h := h) hκ hκ' hN hM hu hu0 huD
  have h2 := sub_mul_selfOverlap_le_freeEnergy_sub (h := h) hκ' hκ hN hM hu hu0 huD
  refine le_of_mul_le_mul_left ?_ (sub_pos.2 hlt)
  linarith only [h1, h2]

/-- The Gibbs average of the self-overlap is continuous in the confinement, at fixed disorder. -/
private theorem continuousOn_integral_selfOverlap {κ₀ : ℝ} (hκ₀ : 0 < κ₀)
    (hu : ∀ k, Measurable (u k)) (hu0 : ∀ k x, u k x ≤ 0) (d : Dis[N, M]) :
    ContinuousOn (fun κ => ∫ σ : ℝ^N, (N : ℝ)⁻¹ * ‖σ‖ ^ 2 ∂gibbs[κ, h, u, d]) (Ici κ₀) := by
  have hprob (κ : ℝ) (hκ : κ ∈ Ici κ₀) : IsProbabilityMeasure gibbs[κ, h, u, d] :=
    isProbabilityMeasure_shcherbinaTirozziGibbs (hκ₀.trans_le hκ) hu hu0 d.1 d.2
  have h1 := continuousOn_integral_pi_tilted_of_confining (R := Fin 1) (s := Ici κ₀)
    (μ := (volume : Measure (ℝ^N))) hκ₀
    (e := fun κ σ => -shcherbinaTirozziHamiltonian κ h u d.1 d.2 σ) (A := 0)
    (B := ‖WithLp.toLp 2 fun i => h * d.2 i‖) (Ψ := fun _ σ => (N : ℝ)⁻¹ * ‖σ 0‖ ^ 2)
    (C := (N : ℝ)⁻¹) (m := 2)
    (fun κ _ => (measurable_shcherbinaTirozziHamiltonian_apply κ h hu d.1 d.2).neg)
    (fun κ hκ σ => ?_) (fun σ => ?_) (fun _ _ =>
      (((measurable_pi_apply 0).norm.pow_const 2).const_mul _).aestronglyMeasurable)
    (fun _ _ σ => ?_)
    (fun _ => continuousOn_const)
  · refine h1.congr fun κ hκ => ?_
    have := hprob κ hκ
    have hmp := measurePreserving_eval (fun _ : Fin 1 => gibbs[κ, h, u, d]) 0
    conv_lhs => rw [← hmp.map_eq]
    exact integral_map hmp.aemeasurable (by fun_prop)
  · have h1 := Finset.sum_nonpos fun k (_ : k ∈ Finset.univ) =>
      hu0 k ((Real.sqrt N)⁻¹ * ∑ i, d.1 k i * σ i)
    have h2 := real_inner_le_norm (WithLp.toLp 2 fun i => h * d.2 i) σ
    have h3 := mul_le_mul_of_nonneg_right (mem_Ici.1 hκ) (sq_nonneg ‖σ‖)
    rw [neg_shcherbinaTirozziHamiltonian_eq]
    linarith only [h1, h2, h3]
  · simp only [shcherbinaTirozziHamiltonian]
    fun_prop
  · rw [Fin.prod_univ_one, Real.norm_of_nonneg (by positivity)]
    gcongr
    linarith only

/-- **The mean self-overlap is continuous in the confinement.** -/
theorem continuousOn_selfOverlap (hN : 0 < N) (hM : M ≤ 10 * N) (hu : ∀ k, Measurable (u k))
    (hu0 : ∀ k x, u k x ≤ 0) (huD : ∀ k x, -D * (1 + |x|) ≤ u k x) :
    ContinuousOn (fun κ => selfOverlap[N, M, κ, h, u]) (Ioi 0) := by
  intro κ hκ
  have hκ2 : 0 < κ / 2 := half_pos hκ
  suffices H : ContinuousOn (fun κ => selfOverlap[N, M, κ, h, u]) (Ici (κ / 2)) from
    (H.continuousAt (Ici_mem_nhds (half_lt_self hκ))).continuousWithinAt
  obtain ⟨K, -, hmom⟩ := exists_integral_sq_norm_pow_shcherbinaTirozziGibbs_le (κ / 2) |h| D hκ2
  have hB := (integral_shcherbinaTirozzi_radius_pow_le_of_load_le hM 1).1
  simp only [pow_one] at hB
  refine continuousOn_of_dominated (fun κ' hκ' => (integrable_integral_selfOverlap
    (hκ2.trans_le hκ') hN hM hu hu0 huD).aestronglyMeasurable)
    (fun κ' hκ' => ae_of_all _ fun d => ?_)
    ((hB.const_mul K).const_mul (N : ℝ)⁻¹)
    (ae_of_all _ fun d => continuousOn_integral_selfOverlap hκ2 hu hu0 d)
  have h1 := (hmom N M 1 κ' h u d.1 d.2 hκ' le_rfl hM (by omega) hu hu0 huD).2
  simp only [mul_one, pow_one] at h1
  rw [Real.norm_of_nonneg (integral_nonneg fun _ => by positivity), integral_const_mul]
  exact mul_le_mul_of_nonneg_left h1 (by positivity)

/-- **The external field does not decrease the mean of the logarithm of the partition function.**
The field is Gaussian with mean zero and independent of the constraints. -/
theorem integral_log_shcherbinaTirozziPartition_zero_field_le (hκ : 0 < κ)
    (hu : ∀ k, Measurable (u k)) (hu0 : ∀ k x, u k x ≤ 0)
    (huD : ∀ k x, -D * (1 + |x|) ≤ u k x) :
    ∫ d : Dis[N, M], logZ[κ, 0, u, d] ∂law[N, M] ≤
      ∫ d : Dis[N, M], logZ[κ, h, u, d] ∂law[N, M] := by
  have hl (h : ℝ) := integrable_log_integral_exp_neg_shcherbinaTirozziHamiltonian
    (N := N) (h := h) hκ hu hu0 huD
  rw [integral_prod _ (hl 0), integral_prod _ (hl h)]
  refine integral_mono_ae (hl 0).integral_prod_left (hl h).integral_prod_left ?_
  filter_upwards [(hl h).prod_right_ae] with g hg
  have e0 (g₀ : Fin N → ℝ) (σ : ℝ^N) : -shcherbinaTirozziHamiltonian κ 0 u g g₀ σ =
      -shcherbinaTirozziHamiltonian κ 0 u g 0 σ := by simp [shcherbinaTirozziHamiltonian]
  have e1 (g₀ : Fin N → ℝ) (σ : ℝ^N) : -shcherbinaTirozziHamiltonian κ h u g g₀ σ =
      -shcherbinaTirozziHamiltonian κ 0 u g 0 σ + h * ∑ i, g₀ i * σ i := by
    simp only [shcherbinaTirozziHamiltonian]
    ring
  have hG := isProbabilityMeasure_shcherbinaTirozziGibbs (h := 0) hκ hu hu0 g 0
  simp only [e0, integral_const, probReal_univ, one_smul]
  simp only [e1] at hg ⊢
  have hi (i : Fin N) : Integrable (fun g₀ : Fin N → ℝ => g₀ i)
      (Measure.pi fun _ => gaussianReal 0 1) :=
    integrable_comp_eval (μ := fun _ : Fin N => gaussianReal 0 1) (i := i)
      (f := fun x : ℝ => x) ((memLp_id_gaussianReal 1).integrable le_rfl)
  refine log_integral_exp_le_integral_log_integral_exp_add
    (integrable_exp_neg_shcherbinaTirozziHamiltonian hκ hu hu0 g 0)
    (ae_of_all _ fun g₀ => ?_) ?_ (ae_of_all _ fun σ => ?_) hg
  · simpa only [← e1] using integrable_exp_neg_shcherbinaTirozziHamiltonian hκ hu hu0 g g₀
  · refine (integrable_finsetSum _ fun i _ => Integrable.mul_prod
      (f := fun g₀ : Fin N → ℝ => g₀ i) (g := fun σ : ℝ^N => σ i) (hi i) ?_).const_mul h
    exact ((memLp_id_shcherbinaTirozziGibbs hκ hu hu0 g 0).integrable one_le_two).mono
      (by fun_prop) (ae_of_all _ fun σ => PiLp.norm_apply_le σ i)
  · have h0 (i : Fin N) : ∫ g₀ : Fin N → ℝ, g₀ i ∂(Measure.pi fun _ => gaussianReal 0 1) = 0 :=
      (integral_comp_eval (μ := fun _ : Fin N => gaussianReal 0 1) (f := fun x : ℝ => x)
        (by fun_prop)).trans integral_id_gaussianReal
    rw [integral_const_mul, integral_finsetSum _ fun i _ => (hi i).mul_const _]
    simp [integral_mul_const, h0]

/-- **Upper bound for the free energy:** `F(κ) ≤ log (π / κ) / 2 + h² / (4 κ)`. -/
theorem shcherbinaTirozzi_freeEnergy_le (hκ : 0 < κ) (hN : 0 < N) (hu : ∀ k, Measurable (u k))
    (hu0 : ∀ k x, u k x ≤ 0) (huD : ∀ k x, -D * (1 + |x|) ≤ u k x) :
    free[N, M, κ, h, u] ≤ Real.log (π / κ) / 2 + h ^ 2 / (4 * κ) := by
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have hmp (i : Fin N) : MeasurePreserving (fun d : Dis[N, M] => d.2 i) law[N, M]
      (gaussianReal 0 1) :=
    (measurePreserving_eval (fun _ : Fin N => gaussianReal 0 1) i).comp measurePreserving_snd
  have hi (i : Fin N) : Integrable (fun d : Dis[N, M] => d.2 i ^ 2) law[N, M] :=
    (hmp i).integrable_comp_of_integrable (g := fun x : ℝ => x ^ 2)
      (memLp_id_gaussianReal 2).integrable_sq
  have h1 (i : Fin N) : ∫ d : Dis[N, M], d.2 i ^ 2 ∂law[N, M] = 1 := by
    have h := integral_map (f := fun x : ℝ => x ^ 2) (hmp i).aemeasurable (by fun_prop)
    rw [(hmp i).map_eq] at h
    exact h.symm.trans integral_sq_gaussianReal_zero_one
  have hi' := ((integrable_finsetSum Finset.univ fun i _ => hi i).const_mul (h ^ 2)).div_const
    (4 * κ)
  have h2 := integral_mono
    (integrable_log_integral_exp_neg_shcherbinaTirozziHamiltonian (N := N) (h := h) hκ hu hu0 huD)
    ((integrable_const (N / 2 * Real.log (π / κ))).add hi')
    fun d => log_integral_exp_neg_shcherbinaTirozziHamiltonian_le hκ hu hu0 d.1 d.2
  refine (mul_le_mul_of_nonneg_left h2 (inv_nonneg.2 hN0.le)).trans_eq ?_
  simp only [Pi.add_apply]
  rw [integral_add (integrable_const _) hi', integral_const, integral_div, integral_const_mul,
    integral_finsetSum _ fun i _ => hi i]
  simp only [h1, probReal_univ, one_smul, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one]
  field_simp

end SpinGlasses
