/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.AMPStateEvolution
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.AmpDenoiser
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.SpikeStateEvolution

/-!
# State evolution of Bayes-optimal approximate message passing

With the posterior-mean denoisers of the scalar Gaussian channel, the state evolution of the
message passing iteration is the recursion `m ↦ q (lam m)` for the overlap.

## Main results

* `ProbabilityTheory.tendsto_measureReal_ampField_denoiser`: the empirical averages of the
  Bayes-optimal iteration.

## References

* L. Zdeborová and F. Krzakala, *Statistical physics of inference*, equations (9.43)-(9.45).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal

namespace ProbabilityTheory

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {R lam : ℝ}

/-- The Bayes-optimal denoiser of the step `k`: the posterior mean of the scalar channel at
signal-to-noise ratio `lam m k`, where `m (k+1) = q (lam m k)` and `m 0 = 0`. The first step
ignores its argument. -/
def ampBayesDenoiser (μ : Measure ℝ) (lam : ℝ) (k : ℕ) (x : ℝ) : ℝ :=
  η[μ, (lam * (fun m => scalarChannelOverlap μ (lam * m))^[k] 0),
    (if k = 0 then 0 else √lam * x)]

/-- Unfolding lemma for `ampBayesDenoiser`. -/
theorem ampBayesDenoiser_def (μ : Measure ℝ) (lam : ℝ) (k : ℕ) (x : ℝ) :
    ampBayesDenoiser μ lam k x =
      η[μ, (lam * (fun m => scalarChannelOverlap μ (lam * m))^[k] 0),
        (if k = 0 then 0 else √lam * x)] := (rfl)

/-- The overlaps of state evolution stay in `[0, R²]`. -/
private theorem iterate_overlap_mem (hμ : ∀ᵐ x ∂μ, |x| ≤ R) (hlam : 0 ≤ lam) (k : ℕ) :
    (fun m => scalarChannelOverlap μ (lam * m))^[k] 0 ∈ Icc 0 (R ^ 2) := by
  have h : MapsTo (fun m => scalarChannelOverlap μ (lam * m)) (Icc 0 (R ^ 2)) (Icc 0 (R ^ 2)) :=
    fun _ hm => scalarChannelOverlap_mem_Icc hμ (mul_nonneg hlam hm.1)
  exact h.iterate k ⟨le_rfl, sq_nonneg R⟩

/-- With the Bayes-optimal denoisers, state evolution is `(μ, τ) = (√lam m, √m)`. -/
theorem ampStateEvolution_ampBayesDenoiser (hμ : ∀ᵐ x ∂μ, |x| ≤ R) (hlam : 0 ≤ lam) (k : ℕ) :
    ampStateEvolution μ lam (ampBayesDenoiser μ lam) (k + 1) =
      (√lam * (fun m => scalarChannelOverlap μ (lam * m))^[k + 1] 0,
        √((fun m => scalarChannelOverlap μ (lam * m))^[k + 1] 0)) := by
  induction k with
  | zero =>
    have h0 (y : ℝ) : postMean[μ, 0, y] = η[μ, 0, 0] := by
      rw [← denoiser_sqrt_mul_eq_postMean, Real.sqrt_zero, zero_mul]
    have hη : η[μ, 0, 0] = ∫ x, x ∂μ := by simp
    have hq : scalarChannelOverlap μ 0 = (∫ x, x ∂μ) ^ 2 := by
      simp only [scalarChannelOverlap_def, h0, hη]
      simp
    have hf (x : ℝ) : ampBayesDenoiser μ lam 0 x = ∫ x, x ∂μ := by
      simp only [ampBayesDenoiser_def, Function.iterate_zero, id_eq, mul_zero, ↓reduceIte, hη]
    rw [ampStateEvolution_succ, zero_add, Function.iterate_one, mul_zero, hq]
    simp [hf, integral_fun_fst (fun x : ℝ => x), integral_mul_const, sq]
  | succ k ih =>
    set m := (fun m => scalarChannelOverlap μ (lam * m))^[k + 1] 0 with hm
    have hm0 : 0 ≤ m := (iterate_overlap_mem hμ hlam (k + 1)).1
    set s := lam * m with hs
    have hs0 : 0 ≤ s := mul_nonneg hlam hm0
    have hnext : (fun m => scalarChannelOverlap μ (lam * m))^[k + 1 + 1] 0 =
        scalarChannelOverlap μ s := Function.iterate_succ_apply' _ _ _
    have hf (p : ℝ × ℝ) : ampBayesDenoiser μ lam (k + 1) (√lam * m * p.1 + √m * p.2) =
        postMean[μ, s, (√s * p.1 + p.2)] := by
      have harg : √lam * (√lam * m * p.1 + √m * p.2) = √s * (√s * p.1 + p.2) := by
        rw [mul_add (√s), ← mul_assoc (√s), Real.mul_self_sqrt hs0, hs, Real.sqrt_mul hlam]
        linear_combination m * p.1 * Real.mul_self_sqrt hlam
      rw [ampBayesDenoiser_def, ite_eq_right k.succ_ne_zero, ← hm, harg,
        denoiser_sqrt_mul_eq_postMean]
    rw [ampStateEvolution_succ, ih, hnext]
    simp only [hf]
    rw [integral_mul_scalarChannelPosteriorMean_eq_overlap hμ hs0, ← scalarChannelOverlap_def]

/-- **State evolution of Bayes-optimal approximate message passing** (Zdeborová, (9.45)): the
empirical average of a test function of the iterate `k + 1` and the signal converges in
probability to its expectation under `√lam m V + √m Z`, where `m = m (k+1)` follows
`m (k+1) = q (lam m k)`. -/
theorem tendsto_measureReal_ampField_denoiser (hμ : ∀ᵐ x ∂μ, |x| ≤ R) (hlam : 0 ≤ lam) (k : ℕ)
    {ψ : ℝ × ℝ → ℝ} (hψm : Measurable ψ) {C : ℝ} (hψC : ∀ p, |ψ p| ≤ C) {Lψ : ℝ≥0}
    (hψL : ∀ v, LipschitzWith Lψ fun t => ψ (t, v)) {ε : ℝ} (hε : 0 < ε) :
    let m := (fun m => scalarChannelOverlap μ (lam * m))^[k + 1] 0
    let f' := fun j x => (if j = 0 then 0 else √lam) * variance id (μ.tilted fun a =>
      (if j = 0 then 0 else √lam * x) * a -
        lam * (fun m => scalarChannelOverlap μ (lam * m))^[j] 0 * a ^ 2 / 2)
    Tendsto (fun n : ℕ => (((Measure.pi fun _ : Fin n => μ).map (WithLp.toLp 2)).prod
        (stdGaussian (EuclideanSpace ℝ (Fin n × Fin n)))).real
          {p | ε ≤ |(n : ℝ)⁻¹ * ∑ i, ψ (ampField lam (ampBayesDenoiser μ lam) f'
              (goeAction p.2) p.1 (k + 1) i, p.1 i) -
            ∫ q, ψ (√lam * m * q.1 + √m * q.2, q.1) ∂μ.prod (gaussianReal 0 1)|})
      atTop (𝓝 0) := by
  intro m f'
  have hR : 0 ≤ R := by
    obtain ⟨x, hx⟩ := hμ.exists
    exact (abs_nonneg x).trans hx
  have hf (j : ℕ) (x : ℝ) : HasDerivAt (ampBayesDenoiser μ lam j) (f' j x) x := by
    rcases eq_or_ne j 0 with rfl | hj
    · simp only [f', ↓reduceIte, zero_mul]
      exact hasDerivAt_const x (η[μ, (lam * 0), 0])
    have h := (hasDerivAt_denoiser_right hμ
      (lam * (fun m => scalarChannelOverlap μ (lam * m))^[j] 0) (√lam * x)).comp x
      ((hasDerivAt_id x).const_mul √lam)
    simp only [f', ite_eq_right hj]
    refine (h.congr_of_eventuallyEq (.of_forall fun y => ?_)).congr_deriv (by ring)
    simp [ampBayesDenoiser_def, hj]
  have hvar (j : ℕ) (x : ℝ) := variance_denoiser_mem_Icc hμ
    (lam * (fun m => scalarChannelOverlap μ (lam * m))^[j] 0)
    (if j = 0 then 0 else √lam * x)
  have hc (j : ℕ) : 0 ≤ (if j = 0 then 0 else √lam) ∧ (if j = 0 then 0 else √lam) ≤ √lam := by
    split_ifs <;> simp [Real.sqrt_nonneg]
  have hL (j : ℕ) (x : ℝ) : |f' j x| ≤ √lam * R ^ 2 := by
    rw [abs_mul, abs_of_nonneg (hc j).1, abs_of_nonneg (hvar j x).1]
    exact mul_le_mul (hc j).2 (hvar j x).2 (hvar j x).1 (Real.sqrt_nonneg _)
  have hM (j : ℕ) : LipschitzWith (Real.toNNReal (lam * (2 * R ^ 3))) (f' j) := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [Real.coe_toNNReal _ (by positivity), Real.dist_eq, Real.dist_eq]
    rcases eq_or_ne j 0 with rfl | hj
    · simp only [f', ↓reduceIte, zero_mul, sub_self, abs_zero]
      positivity
    simp only [f', ite_eq_right hj, ← mul_sub]
    rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    refine (mul_le_mul_of_nonneg_left (abs_variance_denoiser_sub_le hμ _ (√lam * y) (√lam * x))
      (Real.sqrt_nonneg _)).trans_eq ?_
    rw [← mul_sub √lam, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    linear_combination 2 * R ^ 3 * |x - y| * Real.mul_self_sqrt hlam
  have h := tendsto_measureReal_ampField_goeAction (lam := lam) (f := ampBayesDenoiser μ lam)
    (f' := f') (B := fun _ => ⟨R, hR⟩) (L := fun _ => ⟨√lam * R ^ 2, by positivity⟩)
    (M := fun _ => Real.toNNReal (lam * (2 * R ^ 3))) hμ
    (fun j x => abs_denoiser_le hμ _ _) hf hL hM (k + 1) hψm hψC hψL hε
  rwa [ampStateEvolution_ampBayesDenoiser hμ hlam] at h

end ProbabilityTheory
