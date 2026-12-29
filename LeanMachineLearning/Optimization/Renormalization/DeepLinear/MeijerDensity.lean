/-
Copyright (c) 2026 Anh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anh Nguyen
-/
module

import LeanMachineLearning.Optimization.Renormalization.DeepLinear.HomogeneousScaleMixture
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.ScaleMixtureDensity
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.ScaleMixtureMellin
import LeanMachineLearning.ForMathlib.Probability.Distributions.GammaComplexMoments
public import TauCeti.Analysis.SpecialFunctions.Pow.Complex
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.StandardVector.StdGaussianRadial
public import LeanMachineLearning.Optimization.Renormalization.DeepLinear.Basic
public import Mathlib.Analysis.MellinTransform

/-!
# The Meijer `G`-function density of the prior of a deep linear network

With hidden widths `n_1, …, n_L`, `L + 1 = d` layers, `m` outputs and input `x`, put
`κ = C_W ^ d (‖x‖² / dIn) / ∏ n_ℓ`. The output of the network at Gaussian weights has the density
`(∏ Γ(n_ℓ/2))⁻¹ (2 ^ d π κ) ^ (-m/2) (2 π i)⁻¹ ∫ (‖y‖² / (2 ^ d κ)) ^ (-s) Γ(s)
∏ Γ((n_ℓ - m)/2 + s) ds`, the integral running over a vertical line to the right of all poles.
The integral is the Mellin--Barnes integral that defines the Meijer function `G^{d,0}_{0,d}`.

## Main results

* `NeuralNetwork.DeepLinear.map_eval_linear_eq_withDensity_mellinBarnes`: thesis (2.14).
* `NeuralNetwork.DeepLinear.charFun_eval_linear_eq_mellinBarnes`: thesis (2.13).

## References

* J. Zavatone-Veth, *Statistical mechanics of Bayesian inference and learning in neural networks*,
  PhD thesis, Harvard University, 2024, (2.12) and (2.14).
-/

public section

open MeasureTheory ProbabilityTheory Complex
open scoped BigOperators ENNReal NNReal Real

namespace NeuralNetwork.DeepLinear

local notation "γ[" ι "]" => Measure.pi fun _ : ι => gaussianReal 0 1

/-- Rescaling the argument of an inverse Mellin transform. -/
private lemma mellinInv_const_mul_cpow (σ : ℝ) (A : ℂ) {B u : ℝ} (hB : 0 < B) (hu : 0 < u)
    (G : ℂ → ℂ) :
    mellinInv σ (fun s => A * (B : ℂ) ^ s * G s) u = A * mellinInv σ G (u / B) := by
  have h : ∀ s : ℂ, (u : ℂ) ^ (-s) * (A * (B : ℂ) ^ s * G s)
      = A * (((u / B : ℝ) : ℂ) ^ (-s) * G s) := fun s => by
    have hB' : (B : ℂ).arg ≠ π := by
      rw [arg_ofReal_of_nonneg hB.le]
      exact Real.pi_ne_zero.symm
    rw [div_eq_mul_inv, ofReal_mul, ofReal_inv, ofReal_mul_cpow hu.le,
      inv_cpow _ _ hB', cpow_neg (B : ℂ), inv_inv]
    ring
  simp only [mellinInv, smul_eq_mul, h, integral_const_mul]
  rw [mul_smul_comm]

/-- The random variance is almost surely positive. -/
private lemma ae_layerVariance_pos {L : ℕ} (w : Fin L → ℕ) (hw : ∀ ℓ, 0 < w ℓ) {κ : ℝ}
    (hκ : 0 < κ) :
    ∀ᵐ h ∂(Measure.pi fun ℓ : Fin L => γ[Fin (w ℓ)]), 0 < κ * ∏ ℓ, ∑ i, h ℓ i ^ 2 := by
  have h1 : ∀ ℓ, ∀ᵐ h ∂(Measure.pi fun ℓ : Fin L => γ[Fin (w ℓ)]), 0 < ∑ i, h ℓ i ^ 2 :=
    fun ℓ => by
      have : Nonempty (Fin (w ℓ)) := Fin.pos_iff_nonempty.1 (hw ℓ)
      exact (measurePreserving_eval (fun ℓ : Fin L => γ[Fin (w ℓ)]) ℓ).quasiMeasurePreserving.ae
        (ae_sum_sq_pos_pi_gaussianReal (ι := Fin (w ℓ)))
  filter_upwards [ae_all_iff.2 h1] with h hh
  exact mul_pos hκ (Finset.prod_pos fun ℓ _ => hh ℓ)

/-- The moments of the random variance `κ ∏ ℓ, ∑ i, g ℓ i ^ 2`. -/
private lemma integral_cpow_layerVariance {L : ℕ} (w : Fin L → ℕ) (hw : ∀ ℓ, 0 < w ℓ) {κ : ℝ}
    (hκ : 0 ≤ κ) {z : ℂ} (hz : ∀ ℓ, -((w ℓ : ℝ) / 2) < z.re) :
    ∫ h, ((κ * ∏ ℓ, ∑ i, h ℓ i ^ 2 : ℝ) : ℂ) ^ z
        ∂(Measure.pi fun ℓ : Fin L => γ[Fin (w ℓ)])
      = (κ : ℂ) ^ z * ∏ ℓ, (2 : ℂ) ^ z * Gamma (w ℓ / 2 + z) / Gamma (w ℓ / 2) := by
  have h : ∀ h : (ℓ : Fin L) → Fin (w ℓ) → ℝ, ((κ * ∏ ℓ, ∑ i, h ℓ i ^ 2 : ℝ) : ℂ) ^ z
      = (κ : ℂ) ^ z * ∏ ℓ, ((∑ i, h ℓ i ^ 2 : ℝ) : ℂ) ^ z := fun h => by
    rw [ofReal_mul, ofReal_mul_cpow hκ,
      TauCeti.ofReal_prod_cpow _ fun ℓ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _]
  simp_rw [h]
  rw [integral_const_mul, integral_fintype_prod_eq_prod
    (fun ℓ (g : Fin (w ℓ) → ℝ) => ((∑ i, g i ^ 2 : ℝ) : ℂ) ^ z)]
  congr 1
  refine Finset.prod_congr rfl fun ℓ _ => ?_
  have : Nonempty (Fin (w ℓ)) := Fin.pos_iff_nonempty.1 (hw ℓ)
  simpa using integral_cpow_sum_sq_pi_gaussianReal (ι := Fin (w ℓ)) (z := z) (by simpa using hz ℓ)

/-- The real moments of the random variance are finite. -/
private lemma integrable_rpow_layerVariance {L : ℕ} (w : Fin L → ℕ) (hw : ∀ ℓ, 0 < w ℓ) {κ : ℝ}
    (hκ : 0 ≤ κ) {t : ℝ} (ht : ∀ ℓ, -((w ℓ : ℝ) / 2) < t) :
    Integrable (fun h : (ℓ : Fin L) → Fin (w ℓ) → ℝ => (κ * ∏ ℓ, ∑ i, h ℓ i ^ 2) ^ t)
      (Measure.pi fun ℓ : Fin L => γ[Fin (w ℓ)]) := by
  have h : ∀ h : (ℓ : Fin L) → Fin (w ℓ) → ℝ, (κ * ∏ ℓ, ∑ i, h ℓ i ^ 2) ^ t
      = κ ^ t * ∏ ℓ, (∑ i, h ℓ i ^ 2) ^ t := fun h => by
    rw [Real.mul_rpow hκ (Finset.prod_nonneg fun ℓ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _),
      Real.finsetProd_rpow _ _ fun ℓ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _]
  simp_rw [h]
  refine (Integrable.fintype_prod_dep (f := fun ℓ (g : Fin (w ℓ) → ℝ) => (∑ i, g i ^ 2) ^ t)
    fun ℓ => ?_).const_mul _
  have : Nonempty (Fin (w ℓ)) := Fin.pos_iff_nonempty.1 (hw ℓ)
  have hw' : (0 : ℝ) < w ℓ := by exact_mod_cast hw ℓ
  refine Integrable.of_integral_ne_zero ?_
  have h2 := integral_sumSq_rpow_pi_gaussianReal (ι := Fin (w ℓ)) (a := 2 * t)
    (by rw [Fintype.card_fin]; linarith [ht ℓ])
  rw [show 2 * t / 2 = t by ring] at h2
  rw [h2, Fintype.card_fin]
  have h1 : 0 < Real.Gamma (((w ℓ : ℝ) + 2 * t) / 2) := Real.Gamma_pos_of_pos (by linarith [ht ℓ])
  have h2 : 0 < Real.Gamma ((w ℓ : ℝ) / 2) := Real.Gamma_pos_of_pos (by positivity)
  positivity

/-- The radial density of the deep linear prior as a Mellin--Barnes integral. -/
private lemma radialDensity_layerVariance_eq {L m : ℕ} (w : Fin L → ℕ) (hw : ∀ ℓ, 0 < w ℓ)
    {κ σ u : ℝ} (hκ : 0 < κ) (hσ : 0 < σ) (hσw : ∀ ℓ, ((m : ℝ) - w ℓ) / 2 < σ) (hu : 0 < u) :
    ((∫ h, (2 * π * (κ * ∏ ℓ, ∑ i, h ℓ i ^ 2)) ^ (-((m : ℝ) / 2))
        * Real.exp (-u / (2 * (κ * ∏ ℓ, ∑ i, h ℓ i ^ 2)))
        ∂(Measure.pi fun ℓ : Fin L => γ[Fin (w ℓ)]) : ℝ) : ℂ)
      = (∏ ℓ, Gamma (w ℓ / 2))⁻¹
        * ((2 ^ (L + 1) * π * κ : ℝ) : ℂ) ^ (-((m : ℂ) / 2))
        * mellinInv σ (fun s => Gamma s * ∏ ℓ, Gamma (((w ℓ : ℂ) - m) / 2 + s))
          (u / (2 ^ (L + 1) * κ)) := by
  have hz : ∀ ℓ, -((w ℓ : ℝ) / 2) < σ - (m : ℝ) / 2 := fun ℓ => by linarith [hσw ℓ]
  rw [scaleMixtureRadialDensity_eq_mellinInv (by fun_prop) (ae_layerVariance_pos w hw hκ)
    (by positivity) hσ
    (integrable_rpow_layerVariance w hw hκ.le hz) hu]
  rw [← mellinInv_const_mul_cpow σ _ (by positivity) hu]
  unfold mellinInv
  congr 1
  refine integral_congr_ae (.of_forall fun t => ?_)
  set s : ℂ := σ + t * I with hs
  have hre : (s - ((m : ℝ) / 2 : ℝ)).re = σ - (m : ℝ) / 2 := by simp [hs]
  simp only
  rw [integral_cpow_layerVariance w hw hκ.le (z := s - ((m : ℝ) / 2 : ℝ))
    (fun ℓ => by rw [hre]; exact hz ℓ)]
  have hΓ : ∀ ℓ, Gamma ((w ℓ : ℂ) / 2 + (s - ((m : ℝ) / 2 : ℝ)))
      = Gamma (((w ℓ : ℂ) - m) / 2 + s) := fun ℓ => by
    congr 1
    push_cast
    ring
  have h2 : (2 : ℂ) ≠ 0 := two_ne_zero
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hκ' : (κ : ℂ) ≠ 0 := by exact_mod_cast hκ.ne'
  have hpow : ∀ z : ℂ, ((2 ^ (L + 1) : ℝ) : ℂ) ^ z = ((2 : ℂ) ^ z) ^ (L + 1) := fun z => by
    simpa using TauCeti.ofReal_prod_cpow (Finset.range (L + 1)) (f := fun _ => (2 : ℝ)) (by simp) z
  have e1 : ((2 ^ (L + 1) * π * κ : ℝ) : ℂ) ^ (-((m : ℂ) / 2))
      = ((2 : ℂ) ^ (-((m : ℂ) / 2))) ^ (L + 1) * (π : ℂ) ^ (-((m : ℂ) / 2))
        * (κ : ℂ) ^ (-((m : ℂ) / 2)) := by
    rw [ofReal_mul, ofReal_mul_cpow (by positivity), ofReal_mul, ofReal_mul_cpow (by positivity),
      hpow]
  have e2 : ((2 ^ (L + 1) * κ : ℝ) : ℂ) ^ s = ((2 : ℂ) ^ s) ^ (L + 1) * (κ : ℂ) ^ s := by
    rw [ofReal_mul, ofReal_mul_cpow (by positivity), hpow]
  have e3 : (2 : ℂ) ^ (s - ((m : ℝ) / 2 : ℝ)) = (2 : ℂ) ^ s * (2 : ℂ) ^ (-((m : ℂ) / 2)) := by
    rw [← cpow_add _ _ h2]
    congr 1
    push_cast
    ring
  have e4 : (κ : ℂ) ^ (s - ((m : ℝ) / 2 : ℝ)) = (κ : ℂ) ^ s * (κ : ℂ) ^ (-((m : ℂ) / 2)) := by
    rw [← cpow_add _ _ hκ']
    congr 1
    push_cast
    ring
  simp only [hΓ, Finset.prod_div_distrib, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, ← hs, smul_eq_mul]
  rw [e1, e2, e3, e4]
  push_cast
  ring

/-- The powers of `2` and of `κ` collected into the rescaling of (2.13). -/
private lemma two_cpow_mul_layer_eq {κ : ℝ} (hκ : 0 < κ) (L : ℕ) (s : ℂ) :
    (2 : ℂ) ^ s * ((κ : ℂ) ^ (-s) * ((2 : ℂ) ^ (-s)) ^ L)
      = ((((2 : ℝ) ^ L / 2 * κ)⁻¹ : ℝ) : ℂ) ^ s := by
  have h : ((2 : ℝ) ^ L / 2 * κ)⁻¹ = 2 * κ⁻¹ * ((2 : ℝ)⁻¹) ^ L := by
    rw [inv_pow]
    field_simp
  have harg : ∀ r : ℝ, 0 ≤ r → (r : ℂ).arg ≠ π := fun r hr => by
    rw [arg_ofReal_of_nonneg hr]
    exact Real.pi_ne_zero.symm
  have hpow : ((((2 : ℝ)⁻¹) ^ L : ℝ) : ℂ) ^ s = (((2 : ℂ) ^ (-s))) ^ L := by
    have := TauCeti.ofReal_prod_cpow (Finset.range L) (f := fun _ => (2 : ℝ)⁻¹)
      (fun _ _ => by positivity) s
    simp only [Finset.prod_const, Finset.card_range] at this
    rw [this, ofReal_inv, ofReal_ofNat, inv_cpow _ _ (by
      simpa using harg 2 two_pos.le), ← cpow_neg]
  rw [h, ofReal_mul, ofReal_mul_cpow (by positivity), ofReal_mul, ofReal_mul_cpow two_pos.le,
    hpow, ofReal_inv, inv_cpow _ _ (harg κ hκ.le), ← cpow_neg, ofReal_ofNat]
  ring

/-- **The Meijer `G`-function density of the deep linear prior**, Zavatone-Veth (2.14). -/
theorem map_eval_linear_eq_withDensity_mellinBarnes {dIn dOut : ℕ} (S : MLPShape dIn dOut)
    (Cw : ℝ≥0) (x : Fin dIn → ℝ) (hOut : 0 < dOut) {σ : ℝ} (hσ : 0 < σ)
    (hw : ∀ n ∈ S.hiddenWidths, 0 < n ∧ ((dOut : ℝ) - n) / 2 < σ)
    (hx : 0 < (Cw : ℝ) ^ (S.hiddenWidths.length + 1) * (𝔼 i, x i ^ 2)) :
    let κ := (Cw : ℝ) ^ (S.hiddenWidths.length + 1) * (𝔼 i, x i ^ 2)
      / ∏ ℓ, (S.hiddenWidths.get ℓ : ℝ)
    let d := S.hiddenWidths.length + 1
    (S.gaussianInit (S.layerwiseHyperparams fun _ => ⟨0, Cw⟩)).map (fun θ => S.eval id θ x) =
      volume.withDensity fun y : Fin dOut → ℝ => ENNReal.ofReal
        ((∏ ℓ, Gamma ((S.hiddenWidths.get ℓ : ℂ) / 2))⁻¹
          * ((2 ^ d * π * κ : ℝ) : ℂ) ^ (-((dOut : ℂ) / 2))
          * mellinInv σ (fun s => Gamma s
              * ∏ ℓ, Gamma (((S.hiddenWidths.get ℓ : ℂ) - dOut) / 2 + s))
            ((∑ i, y i ^ 2) / (2 ^ d * κ))).re := by
  intro κ d
  have hwpos : ∀ ℓ, 0 < S.hiddenWidths.get ℓ := fun ℓ => (hw _ (List.get_mem _ ℓ)).1
  have hκ : 0 < κ := div_pos hx (Finset.prod_pos fun ℓ _ => by exact_mod_cast hwpos ℓ)
  set μ := Measure.pi fun ℓ : Fin S.hiddenWidths.length => γ[Fin (S.hiddenWidths.get ℓ)] with hμ
  set V := fun h : (ℓ : Fin S.hiddenWidths.length) → Fin (S.hiddenWidths.get ℓ) → ℝ =>
    κ * ∏ ℓ, ∑ i, h ℓ i ^ 2 with hV
  have hVm : Measurable V := by fun_prop
  have hVpos : ∀ᵐ h ∂μ, 0 < V h := ae_layerVariance_pos _ hwpos hκ
  have hscale : ∀ h : (ℓ : Fin S.hiddenWidths.length) → Fin (S.hiddenWidths.get ℓ) → ℝ,
      (Cw : ℝ) ^ (S.hiddenWidths.length + 1) * (𝔼 i, x i ^ 2) * ∏ ℓ, (𝔼 i, id (h ℓ i) ^ 2)
        = V h := fun h => by
    simp only [hV, κ, id, Fintype.expect_eq_sum_div_card (ι := Fin (S.hiddenWidths.get _)),
      Fintype.card_fin, Finset.prod_div_distrib]
    ring
  rw [map_eval_gaussianInit_eq_map_scaleMixture S Cw posHomogeneous_id x]
  simp only [hscale]
  rw [map_sqrt_mul_pi_gaussianReal_eq_withDensity μ hVm hVpos]
  refine withDensity_congr_ae ?_
  have : Nonempty (Fin dOut) := Fin.pos_iff_nonempty.1 hOut
  have hy : ∀ᵐ y : Fin dOut → ℝ, 0 < ∑ i, y i ^ 2 := by
    filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0 : Fin dOut → ℝ))] with y hy
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hy
    exact lt_of_lt_of_le (sq_pos_of_ne_zero hi)
      (Finset.single_le_sum (fun j _ => sq_nonneg (y j)) (Finset.mem_univ i))
  filter_upwards [hy] with y hy
  have hker : ∀ᵐ h ∂μ, ∏ i, gaussianPDF 0 (V h).toNNReal (y i) = ENNReal.ofReal
      ((2 * π * V h) ^ (-((dOut : ℝ) / 2)) * Real.exp (-(∑ i, y i ^ 2) / (2 * V h))) := by
    filter_upwards [hVpos] with h hh
    rw [prod_gaussianPDF_eq_ofReal hh, Fintype.card_fin, Real.sqrt_eq_rpow,
      ← Real.rpow_neg (by positivity), ← Real.rpow_mul_natCast (by positivity),
      show -(1 / 2 : ℝ) * (dOut : ℝ) = -((dOut : ℝ) / 2) by ring]
  have key := radialDensity_layerVariance_eq (m := dOut) (fun ℓ => S.hiddenWidths.get ℓ) hwpos
    hκ hσ (fun ℓ => (hw _ (List.get_mem _ ℓ)).2) hy
  rw [lintegral_congr_ae hker, ← ofReal_integral_eq_lintegral_ofReal]
  · rw [← key, ofReal_re]
  · exact integrable_scaleMixtureKernel hVm hVpos (by positivity) hy
  · exact hVpos.mono fun h hh => by positivity

/-- **The Meijer `G`-function characteristic function of the deep linear prior**, Zavatone-Veth
(2.13). -/
theorem charFun_eval_linear_eq_mellinBarnes {dIn dOut : ℕ} (S : MLPShape dIn dOut)
    (Cw : ℝ≥0) (x : Fin dIn → ℝ) {σ : ℝ} (hσ : 0 < σ)
    (hw : ∀ n ∈ S.hiddenWidths, 0 < n ∧ σ < n / 2)
    (hx : 0 < (Cw : ℝ) ^ (S.hiddenWidths.length + 1) * (𝔼 i, x i ^ 2))
    {t : EuclideanSpace ℝ (Fin dOut)} (ht : t ≠ 0) :
    let κ := (Cw : ℝ) ^ (S.hiddenWidths.length + 1) * (𝔼 i, x i ^ 2)
      / ∏ ℓ, (S.hiddenWidths.get ℓ : ℝ)
    let B := (2 : ℝ) ^ S.hiddenWidths.length / 2 * κ
    charFun (((S.gaussianInit (S.layerwiseHyperparams fun _ => ⟨0, Cw⟩)).map
        fun θ => S.eval id θ x).map (WithLp.toLp 2)) t
      = (∏ ℓ, Gamma ((S.hiddenWidths.get ℓ : ℂ) / 2))⁻¹
        * mellinInv σ (fun s => Gamma s * ∏ ℓ, Gamma ((S.hiddenWidths.get ℓ : ℂ) / 2 - s))
          (B * ‖t‖ ^ 2) := by
  intro κ B
  have hwpos : ∀ ℓ, 0 < S.hiddenWidths.get ℓ := fun ℓ => (hw _ (List.get_mem _ ℓ)).1
  have hκ : 0 < κ := div_pos hx (Finset.prod_pos fun ℓ _ => by exact_mod_cast hwpos ℓ)
  have hz : ∀ ℓ, -((S.hiddenWidths.get ℓ : ℝ) / 2) < -σ := fun ℓ =>
    neg_lt_neg (hw _ (List.get_mem _ ℓ)).2
  have hu : 0 < ‖t‖ ^ 2 := by positivity
  have hchar : charFun (((S.gaussianInit (S.layerwiseHyperparams fun _ => ⟨0, Cw⟩)).map
        fun θ => S.eval id θ x).map (WithLp.toLp 2)) t
      = ((∫ h, Real.exp (-(‖t‖ ^ 2 * (κ * ∏ ℓ, ∑ i, h ℓ i ^ 2)) / 2)
          ∂(Measure.pi fun ℓ : Fin S.hiddenWidths.length => γ[Fin (S.hiddenWidths.get ℓ)])
          : ℝ) : ℂ) := by
    rw [charFun_map_eval_gaussianInit_eq_integral S Cw posHomogeneous_id x t,
      ← integral_complex_ofReal]
    refine integral_congr_ae (.of_forall fun h => ?_)
    dsimp only
    congr 3
    simp only [κ, id, Fintype.expect_eq_sum_div_card (ι := Fin (S.hiddenWidths.get _)),
      Fintype.card_fin, Finset.prod_div_distrib]
    ring
  rw [hchar, integral_exp_neg_mul_eq_mellinInv (by fun_prop) (ae_layerVariance_pos _ hwpos hκ)
    hσ (integrable_rpow_layerVariance _ hwpos hκ.le hz) hu]
  have hB : 0 < B := by positivity
  have key := mellinInv_const_mul_cpow σ (∏ ℓ, Gamma ((S.hiddenWidths.get ℓ : ℂ) / 2))⁻¹
    (B := B⁻¹) (inv_pos.2 hB) hu
    (fun s => Gamma s * ∏ ℓ, Gamma ((S.hiddenWidths.get ℓ : ℂ) / 2 - s))
  rw [show ‖t‖ ^ 2 / B⁻¹ = B * ‖t‖ ^ 2 by rw [div_inv_eq_mul, mul_comm]] at key
  rw [← key]
  unfold mellinInv
  congr 1
  refine integral_congr_ae (.of_forall fun y => ?_)
  set s : ℂ := σ + y * I with hs
  have hre : (-s).re = -σ := by simp [hs]
  dsimp only
  rw [integral_cpow_layerVariance _ hwpos hκ.le (z := -s) (fun ℓ => by rw [hre]; exact hz ℓ)]
  have hpow : (2 : ℂ) ^ s * ((κ : ℂ) ^ (-s) * ((2 : ℂ) ^ (-s)) ^ S.hiddenWidths.length)
      = (((B⁻¹ : ℝ)) : ℂ) ^ s :=
    two_cpow_mul_layer_eq hκ S.hiddenWidths.length s
  simp only [← sub_eq_add_neg, Finset.prod_div_distrib, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  rw [← hs, ← hpow]
  ring

end NeuralNetwork.DeepLinear
