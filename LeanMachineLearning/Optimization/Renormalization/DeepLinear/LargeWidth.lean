/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.Optimization.Renormalization.DeepLinear.ScaleMixture
public import LeanMachineLearning.ForMathlib.Probability.Moments.ProdSampleMeanExpansion
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.StandardVector.InnerPowMoments

/-!
# The leading finite-width correction to the prior

For a network with positively homogeneous activation, `μ = ∫ σ² dN(0,1) ≠ 0` and
`τ = ∫ (σ²/μ - 1)² dN(0,1)`, the characteristic function of the prior at `t` is
`exp (-a) (1 + a² τ s / 2)` up to `O(s²)`, where `a = C_W^d μ^(d-1) ‖x‖² ‖t‖² / (2 dIn)` and `s` is
the sum of the inverse hidden widths. The constant does not depend on the depth.

## Main results

* `exists_norm_charFun_map_eval_sub_le`: the expansion with its error bound.
* `integral_sq_linear_sq_sub_one`, `integral_sq_relu_sq_sub_one`: `τ = 2` for linear networks and
  `τ = 5` for ReLU networks, the factors `1/4` and `5/4` of thesis (2.21).

## References

* J. Zavatone-Veth, *Statistical mechanics of Bayesian inference and learning in neural networks*,
  PhD thesis, Harvard University, 2024, (2.21), a formal Edgeworth series for the density. Here the
  same correction is proved for the characteristic function, with an error bound.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace NeuralNetwork.DeepLinear

local notation "γ[" ι "]" => Measure.pi fun _ : ι => gaussianReal 0 1

/-- The fourth power of a positively homogeneous activation, normalized, is square integrable. -/
private lemma memLp_four_sq_div {σ : ℝ → ℝ} (hσ : PosHomogeneous σ) (μ : ℝ) :
    MemLp (fun t => σ t ^ 2 / μ) 4 (gaussianReal 0 1) := by
  have hmeas := hσ.measurable
  have h8 : MemLp σ 8 (gaussianReal 0 1) :=
    (memLp_id_gaussianReal 8).of_le_mul (c := |σ 1| + |σ (-1)|) hmeas.aestronglyMeasurable
      (ae_of_all _ fun t => hσ.abs_le t)
  have h : MemLp (fun t => σ t ^ 2) 4 (gaussianReal 0 1) := by
    have : ENNReal.HolderTriple 8 8 4 := ⟨by
      rw [show (8 : ENNReal) = 2 * 4 by norm_num, ENNReal.mul_inv (by norm_num) (by norm_num),
        ← add_mul, ENNReal.inv_two_add_inv_two, one_mul]⟩
    simp_rw [pow_two]
    exact h8.fun_mul h8
  simpa only [div_eq_inv_mul] using h.const_mul μ⁻¹

/-- The characteristic function of the prior in terms of a product of sample means. -/
private lemma charFun_map_eval_eq_integral_exp_prod {dIn dOut : ℕ} (S : MLPShape dIn dOut)
    (Cw : ℝ≥0) {σ : ℝ → ℝ} (hσ : PosHomogeneous σ) {μ : ℝ} (hμ : μ ≠ 0) (x : Fin dIn → ℝ)
    (t : EuclideanSpace ℝ (Fin dOut)) :
    charFun (((S.gaussianInit (S.deepLinearHyperparams Cw)).map fun θ => S.eval σ θ x).map
        (WithLp.toLp 2)) t =
      (∫ h, Real.exp (-((Cw : ℝ) ^ (S.hiddenWidths.length + 1) * normalizedEnergy x
          * μ ^ S.hiddenWidths.length * (‖t‖ ^ 2 / 2) *
          ∏ ℓ, (Fintype.card (Fin (S.hiddenWidths.get ℓ)) : ℝ)⁻¹ * ∑ i, σ (h ℓ i) ^ 2 / μ))
        ∂(Measure.pi fun ℓ : Fin S.hiddenWidths.length => γ[Fin (S.hiddenWidths.get ℓ)]) : ℝ) := by
  rw [charFun_map_eval_gaussianInit_eq_integral S Cw hσ, ← integral_complex_ofReal]
  refine integral_congr_ae (ae_of_all _ fun h => ?_)
  have hfac : ∀ ℓ : Fin S.hiddenWidths.length, normalizedEnergy (σ ∘ h ℓ) =
      μ * ((Fintype.card (Fin (S.hiddenWidths.get ℓ)) : ℝ)⁻¹ * ∑ i, σ (h ℓ i) ^ 2 / μ) :=
    fun ℓ => by
      rw [normalizedEnergy_def, ← Finset.sum_div, mul_left_comm, mul_div_cancel₀ _ hμ]
      rfl
  simp only [hfac, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]
  congr 3
  ring

/-- **The leading finite-width correction to the prior** (thesis (2.21)). The constant depends only
on the activation and on a bound `A` for the infinite-width exponent `a`: it is uniform in the
depth, the widths, the dimensions, the input, the weight variance and the frequency. -/
theorem exists_norm_charFun_map_eval_sub_le {σ : ℝ → ℝ} (hσ : PosHomogeneous σ) {μ τ : ℝ}
    (hμ : μ = ∫ t, σ t ^ 2 ∂gaussianReal 0 1) (hμ0 : μ ≠ 0)
    (hτ : τ = ∫ t, (σ t ^ 2 / μ - 1) ^ 2 ∂gaussianReal 0 1) (A : ℝ) :
    ∃ C : ℝ, ∀ {dIn dOut : ℕ} (S : MLPShape dIn dOut) (Cw : ℝ≥0) (x : Fin dIn → ℝ)
      (t : EuclideanSpace ℝ (Fin dOut)) (a s : ℝ),
      a = (Cw : ℝ) ^ (S.hiddenWidths.length + 1) * normalizedEnergy x
        * μ ^ S.hiddenWidths.length * (‖t‖ ^ 2 / 2) →
      s = (S.hiddenWidths.map fun n : ℕ => (n : ℝ)⁻¹).sum →
      (∀ n ∈ S.hiddenWidths, 0 < n) → s ≤ 1 → a ≤ A →
      ‖charFun (((S.gaussianInit (S.deepLinearHyperparams Cw)).map fun θ => S.eval σ θ x).map
          (WithLp.toLp 2)) t - (Real.exp (-a) * (1 + a ^ 2 * τ * s / 2) : ℝ)‖ ≤ C * s ^ 2 := by
  have hmeas := hσ.measurable
  have hμpos : 0 ≤ μ := hμ ▸ integral_nonneg fun t => sq_nonneg _
  have h1 : ∫ t, σ t ^ 2 / μ ∂gaussianReal 0 1 = 1 := by
    rw [integral_div, ← hμ, div_self hμ0]
  obtain ⟨C, hC⟩ := exists_abs_integral_exp_neg_mul_prod_sampleMean_sub_le
    (ν := gaussianReal 0 1) (f := fun t => σ t ^ 2 / μ) (by fun_prop)
    (fun t => div_nonneg (sq_nonneg _) hμpos) (memLp_four_sq_div hσ μ) h1 A
  refine ⟨C, fun {dIn dOut} S Cw x t a s ha hs hpos hs1 haA => ?_⟩
  have hsum : ∑ ℓ : Fin S.hiddenWidths.length,
      (Fintype.card (Fin (S.hiddenWidths.get ℓ)) : ℝ)⁻¹ = s := by
    simp only [Fintype.card_fin]
    rw [hs, ← Fin.sum_univ_fun_getElem]
    rfl
  have : ∀ ℓ : Fin S.hiddenWidths.length, Nonempty (Fin (S.hiddenWidths.get ℓ)) := fun ℓ =>
    Fin.pos_iff_nonempty.1 (hpos _ (List.get_mem _ ℓ))
  have ha0 : 0 ≤ a := by
    have := normalizedEnergy_nonneg x
    rw [ha]
    positivity
  have h := hC (Fin S.hiddenWidths.length) (fun ℓ => Fin (S.hiddenWidths.get ℓ))
    (hsum.trans_le hs1) a ⟨ha0, haA⟩
  rw [hsum, ← hτ] at h
  rw [charFun_map_eval_eq_integral_exp_prod S Cw hσ hμ0, ← ha, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs]
  exact h

/-- For linear networks the variance of the normalized squared activation is `2`. -/
lemma integral_sq_linear_sq_sub_one :
    ∫ t, linear 1 t ^ 2 ∂gaussianReal 0 1 = 1 ∧
      ∫ t, (linear 1 t ^ 2 / 1 - 1) ^ 2 ∂gaussianReal 0 1 = 2 := by
  have h2 : ∫ t : ℝ, t ^ 2 ∂gaussianReal 0 1 = 1 := by
    have h := variance_of_integral_eq_zero (μ := gaussianReal 0 1) (X := id) aemeasurable_id
      integral_id_gaussianReal
    simpa [variance_id_gaussianReal] using h.symm
  have hi : ∀ k : ℕ, Integrable (fun t : ℝ => t ^ k) (gaussianReal 0 1) := fun k =>
    ((memLp_id_gaussianReal k).integrable_norm_pow').mono' (by fun_prop)
      (ae_of_all _ fun t => (norm_pow _ _).le)
  have hl : ∀ t : ℝ, linear 1 t = t := fun t => by simp [linear]
  simp only [hl, div_one]
  refine ⟨h2, ?_⟩
  have e : ∀ t : ℝ, (t ^ 2 - 1) ^ 2 = t ^ 4 - 2 * t ^ 2 + 1 := fun t => by ring
  simp_rw [e]
  rw [integral_add ((hi 4).sub' ((hi 2).const_mul 2)) (integrable_const _),
    integral_sub (hi 4) ((hi 2).const_mul 2), integral_const_mul,
    integral_pow_four_gaussianReal_zero_one, h2]
  norm_num

/-- For ReLU networks `μ = 1/2` and the variance of the normalized squared activation is `5`. -/
lemma integral_sq_relu_sq_sub_one :
    ∫ t, relu t ^ 2 ∂gaussianReal 0 1 = 1 / 2 ∧
      ∫ t, (relu t ^ 2 / (1 / 2) - 1) ^ 2 ∂gaussianReal 0 1 = 5 := by
  have hi : ∀ k : ℕ, Integrable (fun t : ℝ => t ^ k) (gaussianReal 0 1) := fun k =>
    ((memLp_id_gaussianReal k).integrable_norm_pow').mono' (by fun_prop)
      (ae_of_all _ fun t => (norm_pow _ _).le)
  have hm : Measurable relu := posHomogeneous_relu.measurable
  have hir : ∀ k : ℕ, Integrable (fun t => relu t ^ k) (gaussianReal 0 1) := fun k =>
    (hi k).norm.mono' (by fun_prop) (ae_of_all _ fun t => by
      rw [norm_pow, norm_pow]
      refine pow_le_pow_left₀ (norm_nonneg _) ?_ _
      simp only [relu, Real.norm_eq_abs]
      rw [abs_of_nonneg (le_max_right _ _)]
      exact max_le (le_abs_self _) (abs_nonneg _))
  have hsym : MeasurePreserving (fun u : ℝ => -u) (gaussianReal 0 1) (gaussianReal 0 1) :=
    ⟨measurable_neg, by rw [gaussianReal_map_neg, neg_zero]⟩
  have hhalf : ∀ m : ℕ, m ≠ 0 → ∫ t, relu t ^ (2 * m) ∂gaussianReal 0 1 =
      (∫ t : ℝ, t ^ (2 * m) ∂gaussianReal 0 1) / 2 := fun m hm0 => by
    have hneg : ∫ t, relu (-t) ^ (2 * m) ∂gaussianReal 0 1 =
        ∫ t, relu t ^ (2 * m) ∂gaussianReal 0 1 :=
      hsym.integral_comp (MeasurableEquiv.neg ℝ).measurableEmbedding fun t => relu t ^ (2 * m)
    have hadd : ∀ t : ℝ, relu t ^ (2 * m) + relu (-t) ^ (2 * m) = t ^ (2 * m) := fun t => by
      have h0 : (0 : ℝ) ^ (2 * m) = 0 := zero_pow (mul_ne_zero two_ne_zero hm0)
      rcases le_total 0 t with h | h
      · simp [relu, max_eq_left h, max_eq_right (neg_nonpos.2 h), h0]
      · rw [relu, relu, max_eq_right h, max_eq_left (neg_nonneg.2 h), h0, zero_add,
          Even.neg_pow (even_two_mul m)]
    have hin : Integrable (fun t => relu (-t) ^ (2 * m)) (gaussianReal 0 1) :=
      hsym.integrable_comp_of_integrable (hir _)
    have h := integral_add (hir (2 * m)) hin
    simp only [hadd, hneg] at h
    linarith
  have h2 : ∫ t : ℝ, t ^ 2 ∂gaussianReal 0 1 = 1 := by
    have h := variance_of_integral_eq_zero (μ := gaussianReal 0 1) (X := id) aemeasurable_id
      integral_id_gaussianReal
    simpa [variance_id_gaussianReal] using h.symm
  have hr2 : ∫ t, relu t ^ 2 ∂gaussianReal 0 1 = 1 / 2 := by
    have h := hhalf 1 one_ne_zero
    rwa [mul_one, h2] at h
  have hr4 : ∫ t, relu t ^ 4 ∂gaussianReal 0 1 = 3 / 2 := by
    have h := hhalf 2 two_ne_zero
    rwa [show 2 * 2 = 4 from rfl, integral_pow_four_gaussianReal_zero_one] at h
  refine ⟨hr2, ?_⟩
  have e : ∀ t : ℝ, (relu t ^ 2 / (1 / 2) - 1) ^ 2 = 4 * relu t ^ 4 - 4 * relu t ^ 2 + 1 :=
    fun t => by ring
  simp_rw [e]
  rw [integral_add (((hir 4).const_mul 4).sub' ((hir 2).const_mul 4)) (integrable_const _),
    integral_sub ((hir 4).const_mul 4) ((hir 2).const_mul 4), integral_const_mul,
    integral_const_mul, hr4, hr2]
  norm_num

end NeuralNetwork.DeepLinear
