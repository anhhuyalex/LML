/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Algebra.BigOperators.HypercubeProduct
import LeanMachineLearning.ForMathlib.MeasureTheory.Constructions.Pi
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.FiniteTilted
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Units
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.StandardVector.PiStdGaussian
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.StandardVector.GaussianPiExp
import LeanMachineLearning.ForMathlib.Probability.Gibbs.TemperatureDerivative
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.FiniteFreeEnergy
import Mathlib.Analysis.Convex.Deriv
import TauCeti.Probability.Distributions.Gaussian.Pi
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Replica.FiniteReplicaTilted
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Replica.FiniteReplicaTiltedUnits
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.Tanh
import LeanMachineLearning.SpinGlasses.Basic
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.LogCoshTemperature
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.LayerSymmetry
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.OverlapSecondMoment
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.ReplicaSymmetryCurvature
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.FreeEnergyLimit

/-!
# The sharp transition of the overlaps for two layers of signs

Consider `N` visible signs `σ i` and `M` hidden signs `τ a` with the Gibbs weight
`exp (β N^{-1/2} ∑ a i, x a i * σ i * τ a)`, where the entries of `x` are independent standard
Gaussian variables and `M / N → α`. For two samples let `R` and `Q` be the overlaps in the visible
and in the hidden layer. This file proves that `𝔼 ⟨R²⟩ → 0`, and also `𝔼 ⟨R Q⟩ → 0`, if and only if
`α β⁴ ≤ 1`. No perturbation is added to the model.

For `α β⁴ ≤ 1` this is the second moment method, in `OverlapSecondMoment.lean`. For `α β⁴ > 1` the
derivative of the mean free energy in `β` is `β M (1 - 𝔼 ⟨R Q⟩)`. The mean free energy is convex in
`β`, so its derivative is at most the slope to any larger `b`. In the limit this slope is smaller
than the slope of the annealed value, by `perceptronParisiValue_log_cosh_le_add`.

## Main results

* `SpinGlasses.hasDerivAt_integral_perceptronFreeEnergy_log_cosh`: the derivative in `β`.
* `SpinGlasses.eventually_lt_integral_twoLayerGibbs_overlap_mul_overlap`: an explicit lower bound
  for `𝔼 ⟨R Q⟩` in terms of the limit of the free energy.
* `SpinGlasses.tendsto_integral_sq_overlap_log_cosh_iff`,
  `SpinGlasses.tendsto_integral_twoLayerGibbs_overlap_mul_overlap_iff`: the sharp transition.

## References

* A. Barra, G. Genovese, F. Guerra, *Equilibrium statistical mechanics of bipartite spin systems*,
  2011, arXiv:1012.1261, for the model and the region `α β⁴ ≤ 1` of the annealed free energy.

No source was found for the transition of the overlaps. For the SK model without a field see
`SpinGlasses.tendsto_integral_sq_sk_overlap_zero_field`.
-/

public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Matrix

namespace SpinGlasses

open scoped IsingPerturbation

/-- The Gibbs measure of two layers of signs `σ i` and `τ a` with the energy
`β N^{-1/2} ∑ a i, x a i * σ i * τ a`, as a measure on the pairs `(σ, τ)`. -/
local notation "twoLayerGibbs[" N ", " M ", " β ", " x "]" =>
  Measure.count.tilted fun p : (Fin N → ℤˣ) × (Fin M → ℤˣ) =>
    ∑ a, ((Prod.snd p a : ℤ) : ℝ) * (β * patternField[N, Prod.fst p, x a])

variable {N M : ℕ} {α β : ℝ}

/-- The energy of two layers of signs as a sum over the entries of the matrix `x`. -/
theorem sum_mul_units_mul_units_eq (β : ℝ) (x : Fin M → Fin N → ℝ) (σ : Fin N → ℤˣ)
    (τ : Fin M → ℤˣ) :
    ∑ k : Fin M × Fin N, x k.1 k.2 * (β * ((√(N : ℝ))⁻¹ * ((σ k.2 : ℤ) : ℝ) * ((τ k.1 : ℤ) : ℝ))) =
      ∑ a, ((τ a : ℤ) : ℝ) * (β * patternField[N, σ, x a]) := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [dotProduct, Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- **The free energy of two layers of signs** is the free energy of the perceptron with the
activation `log cosh (β x)`, up to the number `2 ^ (N + M)` of configurations. -/
theorem log_integral_count_exp_two_layers (β : ℝ) (x : Fin M → Fin N → ℝ) :
    Real.log (∫ p : (Fin N → ℤˣ) × (Fin M → ℤˣ),
      Real.exp (∑ a, ((p.2 a : ℤ) : ℝ) * (β * patternField[N, p.1, x a])) ∂Measure.count) =
      perceptronFreeEnergy (fun y => Real.log (Real.cosh (β * y))) x + (N + M) * Real.log 2 := by
  have h0 : 0 < ∑ σ : Fin N → ℤˣ,
      Real.exp (∑ a, Real.log (Real.cosh (β * patternField[N, σ, x a]))) :=
    Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty
  rw [integral_count, Fintype.sum_prod_type]
  simp only [Real.sum_exp_sum_units_mul_eq_exp_sum_log_cosh, ← Finset.mul_sum, Fintype.card_fin]
  rw [perceptronFreeEnergy_def, Real.log_mul (by positivity) h0.ne',
    Real.log_mul (by positivity) h0.ne']
  simp only [Real.log_inv, Real.log_pow]
  ring

/-- The sum over the entries of the matrix of the mean Gibbs variances of `N^{-1/2} σ i τ a` is
`M (1 - 𝔼 ⟨R Q⟩)`, where `R` and `Q` are the overlaps in the two layers. -/
theorem sum_integral_sub_sq_two_layers (hN : N ≠ 0) (β : ℝ) :
    ∑ k : Fin M × Fin N, ∫ x, (∫ p, ((√(N : ℝ))⁻¹ * ((p.1 k.2 : ℤ) : ℝ) * ((p.2 k.1 : ℤ) : ℝ)) ^ 2
        ∂twoLayerGibbs[N, M, β, x] -
        (∫ p, (√(N : ℝ))⁻¹ * ((p.1 k.2 : ℤ) : ℝ) * ((p.2 k.1 : ℤ) : ℝ)
          ∂twoLayerGibbs[N, M, β, x]) ^ 2) ∂patternLaw[M, N] =
      M * (1 - ∫ x, ∫ p, ∫ p', overlap[N, p.1, p'.1] * overlap[M, p.2, p'.2]
        ∂twoLayerGibbs[N, M, β, x]
        ∂twoLayerGibbs[N, M, β, x] ∂patternLaw[M, N]) := by
  have hN' : (0 : ℝ) < N := by positivity
  set G : (Fin M → Fin N → ℝ) → Measure ((Fin N → ℤˣ) × (Fin M → ℤˣ)) := fun x =>
    twoLayerGibbs[N, M, β, x] with hG
  have hGp (x) : IsProbabilityMeasure (G x) := isProbabilityMeasure_tilted .of_finite
  set X : Fin M × Fin N → (Fin N → ℤˣ) × (Fin M → ℤˣ) → ℝ := fun k p =>
    (√(N : ℝ))⁻¹ * ((p.1 k.2 : ℤ) : ℝ) * ((p.2 k.1 : ℤ) : ℝ) with hX
  have hs : (√(N : ℝ))⁻¹ * (√(N : ℝ))⁻¹ = (N : ℝ)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt hN'.le]
  have hu (e : ℤˣ) : ((e : ℤ) : ℝ) * ((e : ℤ) : ℝ) = 1 := by
    rcases Int.units_eq_one_or e with rfl | rfl <;> simp
  have hsq (k p) : X k p ^ 2 = (N : ℝ)⁻¹ := by
    calc X k p ^ 2 = (√(N : ℝ))⁻¹ * (√(N : ℝ))⁻¹ * (((p.1 k.2 : ℤ) : ℝ) * ((p.1 k.2 : ℤ) : ℝ)) *
          (((p.2 k.1 : ℤ) : ℝ) * ((p.2 k.1 : ℤ) : ℝ)) := by simp only [hX]; ring
      _ = _ := by simp only [hs, hu, mul_one]
  have hprod (p p' : (Fin N → ℤˣ) × (Fin M → ℤˣ)) :
      ∑ k, X k p * X k p' = M * (overlap[N, p.1, p'.1] * overlap[M, p.2, p'.2]) := by
    rcases M.eq_zero_or_pos with rfl | hM
    · simp
    calc ∑ k, X k p * X k p' = ∑ a, ∑ i, (N : ℝ)⁻¹ * (((p.2 a : ℤ) : ℝ) * ((p'.2 a : ℤ) : ℝ)) *
          (((p.1 i : ℤ) : ℝ) * ((p'.1 i : ℤ) : ℝ)) := by
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun i _ => ?_
          rw [← hs]; simp only [hX]; ring
      _ = _ := by
          simp only [dotProduct, ← Finset.mul_sum, ← Finset.sum_mul]
          field_simp
  have hsum (x) : ∑ k, (∫ p, X k p ∂G x) ^ 2 =
      M * ∫ p, ∫ p', overlap[N, p.1, p'.1] * overlap[M, p.2, p'.2] ∂G x ∂G x := by
    simp only [sq, ← integral_const_mul, ← hprod]
    simp only [integral_finsetSum _ fun _ _ => Integrable.of_finite, integral_const_mul,
      integral_mul_const]
  have hm (k) : Integrable (fun x => (∫ p, X k p ∂G x) ^ 2) patternLaw[M, N] := by
    refine Integrable.of_bound (C := (N : ℝ)⁻¹) (Measurable.aestronglyMeasurable ?_)
      (.of_forall fun x => ?_)
    · simp only [hG, integral_count_tilted_smul]
      fun_prop
    · have h := norm_integral_le_of_norm_le_const (μ := G x) (f := X k)
        (.of_forall fun p => Real.abs_le_sqrt (hsq k p).le)
      rw [probReal_univ, mul_one] at h
      rw [Real.norm_of_nonneg (sq_nonneg _), ← Real.sq_sqrt (inv_nonneg.2 hN'.le), ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) h 2
  suffices h : ∑ k, ∫ x, (∫ p, X k p ^ 2 ∂G x - (∫ p, X k p ∂G x) ^ 2) ∂patternLaw[M, N] =
      M * (1 - ∫ x, ∫ p, ∫ p', overlap[N, p.1, p'.1] * overlap[M, p.2, p'.2] ∂G x ∂G x
        ∂patternLaw[M, N]) from h
  simp only [hsq, integral_const, probReal_univ, one_smul]
  simp only [integral_sub (integrable_const _) (hm _), Finset.sum_sub_distrib]
  rw [← integral_finsetSum _ fun k _ => hm k]
  simp only [hsum, integral_const_mul, integral_const, probReal_univ, one_smul, Finset.sum_const,
    Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul]
  field_simp

/-- **The derivative of the mean free energy of two layers of signs in the inverse temperature.** It
is `β M (1 - 𝔼 ⟨R Q⟩)`, where `R` and `Q` are the overlaps of two samples `(σ, τ)`, `(σ', τ')` from
the Gibbs measure in the visible and in the hidden layer. -/
theorem hasDerivAt_integral_perceptronFreeEnergy_log_cosh (hN : N ≠ 0) (β : ℝ) :
    HasDerivAt (fun b => ∫ x, perceptronFreeEnergy (fun y => Real.log (Real.cosh (b * y))) x
        ∂patternLaw[M, N])
      (β * (M * (1 - ∫ x, ∫ p, ∫ p', overlap[N, p.1, p'.1] * overlap[M, p.2, p'.2]
        ∂twoLayerGibbs[N, M, β, x]
        ∂twoLayerGibbs[N, M, β, x] ∂patternLaw[M, N]))) β := by
  have hN' : (0 : ℝ) < N := by positivity
  have hmp := measurePreserving_curry_symm fun (_ : Fin M) (_ : Fin N) => gaussianReal 0 1
  have hg : HasGaussianLaw (fun (x : Fin M → Fin N → ℝ) (k : Fin M × Fin N) => x k.1 k.2)
      patternLaw[M, N] := by
    refine ⟨hmp.measurable.aemeasurable, ?_⟩
    exact hmp.map_eq.symm ▸ inferInstance
  have hmean (k : Fin M × Fin N) : ∫ x, x k.1 k.2 ∂patternLaw[M, N] = 0 :=
    (hmp.integral_comp' (f := MeasurableEquiv.symm _) fun y => y k).trans
      (integral_pi_gaussianReal_coord k)
  have hcov (k l : Fin M × Fin N) : ∫ x, x k.1 k.2 * x l.1 l.2 ∂patternLaw[M, N] =
      if k = l then 1 else 0 :=
    (hmp.integral_comp' (f := MeasurableEquiv.symm _) fun y => y k * y l).trans
      (integral_pi_gaussianReal_coord_mul k l)
  have h := hasDerivAt_integral_log_partition_temperature
    (μ := (Measure.count : Measure ((Fin N → ℤˣ) × (Fin M → ℤˣ)))) (P := patternLaw[M, N])
    (g := fun k x => x k.1 k.2) (B := 1)
    (X := fun (k : Fin M × Fin N) p => (√(N : ℝ))⁻¹ * ((p.1 k.2 : ℤ) : ℝ) * ((p.2 k.1 : ℤ) : ℝ))
    (fun k => measurable_of_finite _) (fun k p => by
      simp only [abs_mul, abs_unit_intCast, mul_one]
      rw [abs_of_nonneg (by positivity)]
      exact inv_le_one_of_one_le₀ (Real.one_le_sqrt.2 (Nat.one_le_cast.2 (Nat.pos_of_ne_zero hN))))
    hg hmean hcov β
  simp only [sum_mul_units_mul_units_eq, log_integral_count_exp_two_layers] at h
  have hF (b : ℝ) : ∫ x, (perceptronFreeEnergy (fun y => Real.log (Real.cosh (b * y))) x +
      (N + M) * Real.log 2) ∂patternLaw[M, N] =
        ∫ x, perceptronFreeEnergy (fun y => Real.log (Real.cosh (b * y))) x ∂patternLaw[M, N] +
          (N + M) * Real.log 2 := by
    rw [integral_add (integrable_perceptronFreeEnergy_of_integrable (by
      simpa using integrable_log_cosh_affine_gaussianReal b 0) N M) (integrable_const _)]
    simp
  simp only [hF] at h
  refine ((hasDerivAt_add_const_iff _).1 h).congr_deriv (congrArg (β * ·) ?_)
  exact sum_integral_sub_sq_two_layers hN β

/-- The visible layer of the Gibbs measure of two layers is the Gibbs measure of the perceptron with
the activation `log cosh (β x)`. -/
theorem integral_twoLayerGibbs_sq_overlap (β : ℝ) (x : Fin M → Fin N → ℝ) :
    ∫ p, ∫ p', overlap[N, p.1, p'.1] ^ 2 ∂twoLayerGibbs[N, M, β, x] ∂twoLayerGibbs[N, M, β, x] =
      ∫ σ, ∫ σ', overlap[N, σ, σ'] ^ 2
        ∂(Measure.count.tilted fun σ : Fin N → ℤˣ =>
          ∑ a, Real.log (Real.cosh (β * patternField[N, σ, x a])))
        ∂(Measure.count.tilted fun σ : Fin N → ℤˣ =>
          ∑ a, Real.log (Real.cosh (β * patternField[N, σ, x a]))) := by
  have hG : IsProbabilityMeasure twoLayerGibbs[N, M, β, x] := isProbabilityMeasure_tilted .of_finite
  have h := integral_pi_count_tilted_add_sum_units_mul (R := Fin 2) (fun _ : Fin N → ℤˣ => 0)
    (fun a σ => β * patternField[N, σ, x a]) fun σ => overlap[N, σ 0, σ 1] ^ 2
  simp only [zero_add] at h
  rw [integral_pi_fin_two _ fun p p' : (Fin N → ℤˣ) × (Fin M → ℤˣ) =>
    overlap[N, p.1, p'.1] ^ 2] at h
  exact h.trans (integral_pi_fin_two _ fun σ σ' : Fin N → ℤˣ => overlap[N, σ, σ'] ^ 2)

/-- The mean of the product of the overlaps in the two layers does not depend on the sign of `β`,
because the signs of the hidden layer can be reversed in both samples. -/
theorem integral_twoLayerGibbs_neg (β : ℝ) (x : Fin M → Fin N → ℝ) :
    ∫ p, ∫ p', overlap[N, p.1, p'.1] * overlap[M, p.2, p'.2]
        ∂twoLayerGibbs[N, M, -β, x] ∂twoLayerGibbs[N, M, -β, x] =
      ∫ p, ∫ p', overlap[N, p.1, p'.1] * overlap[M, p.2, p'.2]
        ∂twoLayerGibbs[N, M, β, x] ∂twoLayerGibbs[N, M, β, x] := by
  set e : (Fin N → ℤˣ) × (Fin M → ℤˣ) ≃ (Fin N → ℤˣ) × (Fin M → ℤˣ) :=
    (Equiv.refl _).prodCongr (Equiv.neg _) with he
  have h1 : (fun p => ∑ a, (((e p).2 a : ℤ) : ℝ) * (-β * patternField[N, (e p).1, x a])) =
      fun p => ∑ a, ((p.2 a : ℤ) : ℝ) * (β * patternField[N, p.1, x a]) := by
    funext p; simp [he]
  rw [integral_count_tilted_equiv e, h1]
  refine integral_congr_ae (.of_forall fun p => ?_)
  beta_reduce
  rw [integral_count_tilted_equiv e, h1]
  simp [he, dotProduct]

/-- A mean over two samples from the Gibbs measure of two layers is an integrable function of the
matrix. -/
theorem integrable_integral_twoLayerGibbs (β : ℝ)
    (φ : (Fin N → ℤˣ) × (Fin M → ℤˣ) → (Fin N → ℤˣ) × (Fin M → ℤˣ) → ℝ) :
    Integrable (fun x => ∫ p, ∫ p', φ p p' ∂twoLayerGibbs[N, M, β, x] ∂twoLayerGibbs[N, M, β, x])
      patternLaw[M, N] := by
  have hG (x : Fin M → Fin N → ℝ) : IsProbabilityMeasure twoLayerGibbs[N, M, β, x] :=
    isProbabilityMeasure_tilted .of_finite
  obtain ⟨C, hC⟩ := Finite.exists_le
    fun q : Fin 2 → (Fin N → ℤˣ) × (Fin M → ℤˣ) => |φ (q 0) (q 1)|
  have h := integrable_integral_pi_count_tilted_of_bound (R := Fin 2) (μ := patternLaw[M, N])
    (fun x (p : (Fin N → ℤˣ) × (Fin M → ℤˣ)) =>
      ∑ a, ((p.2 a : ℤ) : ℝ) * (β * patternField[N, p.1, x a])) (fun p => by fun_prop)
    (fun _ q => φ (q 0) (q 1)) (fun _ => measurable_const) C fun _ => hC
  simpa only [integral_pi_fin_two] using h

/-- **The product of the overlaps is controlled by the overlap of the visible layer:** for `t > 0`,
`𝔼 ⟨|R Q|⟩ ≤ (t + 𝔼 ⟨R²⟩ / t) / 2`, because `|Q| ≤ 1`. -/
theorem abs_integral_twoLayerGibbs_overlap_mul_overlap_le (β : ℝ) {t : ℝ} (ht : 0 < t) :
    |∫ x, ∫ p, ∫ p', overlap[N, p.1, p'.1] * overlap[M, p.2, p'.2]
        ∂twoLayerGibbs[N, M, β, x] ∂twoLayerGibbs[N, M, β, x] ∂patternLaw[M, N]| ≤
      (t + (∫ x, ∫ p, ∫ p', overlap[N, p.1, p'.1] ^ 2 ∂twoLayerGibbs[N, M, β, x]
        ∂twoLayerGibbs[N, M, β, x] ∂patternLaw[M, N]) / t) / 2 := by
  have hG (x : Fin M → Fin N → ℝ) : IsProbabilityMeasure twoLayerGibbs[N, M, β, x] :=
    isProbabilityMeasure_tilted .of_finite
  have hpt (p p' : (Fin N → ℤˣ) × (Fin M → ℤˣ)) :
      |overlap[N, p.1, p'.1] * overlap[M, p.2, p'.2]| ≤
        (t + overlap[N, p.1, p'.1] ^ 2 / t) / 2 := by
    have h1 : |overlap[M, p.2, p'.2]| ≤ 1 := abs_le.2 (overlap_mem_Icc p.2 p'.2)
    rw [abs_mul]
    refine (mul_le_of_le_one_right (abs_nonneg _) h1).trans ?_
    generalize overlap[N, p.1, p'.1] = r
    rw [← sq_abs r, le_div_iff₀ two_pos, ← sub_le_iff_le_add', le_div_iff₀ ht]
    nlinarith [sq_nonneg (|r| - t)]
  have h1 (x : Fin M → Fin N → ℝ) :
      ∫ p, ∫ p', (t + overlap[N, p.1, p'.1] ^ 2 / t) / 2 ∂twoLayerGibbs[N, M, β, x]
        ∂twoLayerGibbs[N, M, β, x] = (t + (∫ p, ∫ p', overlap[N, p.1, p'.1] ^ 2
          ∂twoLayerGibbs[N, M, β, x] ∂twoLayerGibbs[N, M, β, x]) / t) / 2 := by
    simp only [integral_div, integral_add (integrable_const t) Integrable.of_finite, integral_const,
      probReal_univ, one_smul]
  refine abs_integral_le_integral_abs.trans ((integral_mono
    (integrable_integral_twoLayerGibbs β _).abs
    (integrable_integral_twoLayerGibbs β fun p p' => (t + overlap[N, p.1, p'.1] ^ 2 / t) / 2)
      fun x => ?_).trans_eq ?_)
  · refine abs_integral_le_integral_abs.trans (integral_mono .of_finite .of_finite fun p => ?_)
    exact abs_integral_le_integral_abs.trans (integral_mono .of_finite .of_finite (hpt p))
  · simp only [h1]
    rw [integral_div, integral_add (integrable_const t)
      ((integrable_integral_twoLayerGibbs β _).div_const t), integral_div]
    simp

/-- For `y < 2 d² / (α β²)` the bound of the slope from `β` to `b` in terms of `d` is smaller than
`β α (1 - y)` if `b > β` is close to `β`. -/
private theorem exists_gt_slope_bound_lt {d y : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hy : y < 2 * d ^ 2 / (α * β ^ 2)) :
    ∃ b > β, α * (b + β) / 2 - (b + β) * d ^ 2 / b ^ 2 < β * (α * (1 - y)) := by
  have hc : ContinuousAt (fun b => α * (b + β) / 2 - (b + β) * d ^ 2 / b ^ 2) β := by
    have : β ^ 2 ≠ 0 := by positivity
    fun_prop (disch := assumption)
  have h0 : α * (β + β) / 2 - (β + β) * d ^ 2 / β ^ 2 < β * (α * (1 - y)) := by
    rw [lt_div_iff₀ (by positivity)] at hy
    have h1 : (β + β) * d ^ 2 / β ^ 2 = 2 * d ^ 2 / β := by field_simp; ring
    rw [h1]
    have h2 : y * (α * β) < 2 * d ^ 2 / β := by
      rw [lt_div_iff₀ hβ]; linarith
    linarith
  obtain ⟨b, h1, h2⟩ := ((hc.eventually_lt_const h0).filter_mono nhdsWithin_le_nhds
    |>.and self_mem_nhdsWithin : ∀ᶠ b in 𝓝[>] β, _ ∧ b ∈ Ioi β).exists
  exact ⟨b, h2, h1⟩

/-- **A lower bound for the overlaps in terms of the free energy.** Let `M N / N → α > 0`, `β > 0`,
and let `x = (α β² / 2 - P) / (α β²)`, where `P` is the limit of the free energy per spin of two
layers of signs. Then `liminf 𝔼 ⟨R Q⟩ ≥ 2 x² / (α β²)` for the overlaps `R` and `Q` of two samples
in the two layers. -/
theorem eventually_lt_integral_twoLayerGibbs_overlap_mul_overlap {M : ℕ → ℕ} {y : ℝ} (hα : 0 < α)
    (hβ : 0 < β) (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α))
    (hy : y < 2 * ((α * β ^ 2 / 2 -
      perceptronParisiValue (fun x => Real.log (Real.cosh (β * x))) α) / (α * β ^ 2)) ^ 2 /
        (α * β ^ 2)) :
    ∀ᶠ N : ℕ in atTop, y < ∫ x, ∫ p, ∫ p', overlap[N, p.1, p'.1] * overlap[M N, p.2, p'.2]
      ∂twoLayerGibbs[N, M N, β, x] ∂twoLayerGibbs[N, M N, β, x] ∂patternLaw[M N, N] := by
  set d := (α * β ^ 2 / 2 - perceptronParisiValue (fun x => Real.log (Real.cosh (β * x))) α) /
    (α * β ^ 2) with hd
  set P : ℝ → ℝ := fun b => perceptronParisiValue (fun x => Real.log (Real.cosh (b * x))) α with hP
  have hO := Real.lipschitzWith_log_cosh.isBigO_one_add_abs
  obtain ⟨b, hb, hb2⟩ := exists_gt_slope_bound_lt hα hβ hy
  have hlim (b : ℝ) : Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * ∫ x, perceptronFreeEnergy
      (fun y => Real.log (Real.cosh (b * y))) x ∂patternLaw[M N, N]) atTop (𝓝 (P b)) :=
    tendsto_integral_perceptronFreeEnergy (by fun_prop) (isBigO_one_add_abs_comp_mul hO b) hM
  have hslope : (P b - P β) / (b - β) < β * (α * (1 - y)) := by
    refine lt_of_le_of_lt ?_ hb2
    have h1 := perceptronParisiValue_log_cosh_le_add hα hβ hb.le
    have hb0 : 0 < b := hβ.trans hb
    rw [div_le_iff₀ (sub_pos.2 hb)]
    have h2 : (α * (b + β) / 2 - (b + β) * d ^ 2 / b ^ 2) * (b - β) =
        α * (b ^ 2 - β ^ 2) / 2 - (1 - β ^ 2 / b ^ 2) * d ^ 2 := by field_simp; ring
    rw [h2]
    linarith
  have h3 := ((hlim b).sub (hlim β)).div_const (b - β)
  have h4 := (hM.mul_const (1 - y)).const_mul β
  filter_upwards [h3.eventually_lt h4 hslope, eventually_ne_atTop 0] with N hN hN0
  have hN' : (0 : ℝ) < N := by positivity
  have h5 := (convexOn_integral_perceptronFreeEnergy_comp_mul (N := N) (M := M N)
    Real.convexOn_log_cosh hO).le_slope_of_hasDerivAt (mem_univ β) (mem_univ b) hb
      (hasDerivAt_integral_perceptronFreeEnergy_log_cosh hN0 β)
  rw [slope_def_field, le_div_iff₀ (sub_pos.2 hb)] at h5
  rw [div_lt_iff₀ (sub_pos.2 hb), ← mul_sub, inv_mul_lt_iff₀ hN'] at hN
  have h6 := h5.trans_lt hN
  by_contra hle
  refine h6.not_ge ?_
  have h7 : (N : ℝ) * (β * (M N / N * (1 - y)) * (b - β)) =
      β * (M N * (1 - y)) * (b - β) := by field_simp
  rw [h7]
  have := sub_pos.2 hb
  gcongr
  exact not_lt.1 hle

/-- **Above the critical line the overlaps of two layers of signs do not vanish.** Let `M N / N →
α` and `α β⁴ > 1`. Then `𝔼 ⟨R Q⟩` is bounded below by a positive number for all large `N`, where
`R` and `Q` are the overlaps of two samples in the visible and in the hidden layer. -/
theorem exists_pos_eventually_le_integral_twoLayerGibbs {M : ℕ → ℕ}
    (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α)) (hαβ : 1 < α * β ^ 4) :
    ∃ c > 0, ∀ᶠ N : ℕ in atTop, c ≤ ∫ x, ∫ p, ∫ p', overlap[N, p.1, p'.1] * overlap[M N, p.2, p'.2]
      ∂twoLayerGibbs[N, M N, β, x] ∂twoLayerGibbs[N, M N, β, x] ∂patternLaw[M N, N] := by
  wlog hβ : 0 < β generalizing β
  · have hβ0 : β ≠ 0 := by rintro rfl; norm_num at hαβ
    have h := this (β := -β) (by rwa [(show Even 4 by decide).neg_pow])
      (neg_pos.2 (lt_of_le_of_ne (not_lt.1 hβ) hβ0))
    simpa only [integral_twoLayerGibbs_neg] using h
  have hα : 0 < α := pos_of_mul_pos_left (one_pos.trans hαβ) (by positivity)
  have hP : perceptronParisiValue (fun x => Real.log (Real.cosh (β * x))) α < α * β ^ 2 / 2 := by
    refine lt_of_le_of_ne (perceptronParisiValue_log_cosh_le hα.le β) fun h => hαβ.not_ge
      ((perceptronParisiValue_log_cosh_eq_iff hα.le).1 (h.trans (mul_div_assoc _ _ _)))
  have hd := sub_pos.2 hP
  obtain ⟨c, h0, hc⟩ := exists_between (a₁ := 0) (a₂ := 2 * ((α * β ^ 2 / 2 - perceptronParisiValue
    (fun x => Real.log (Real.cosh (β * x))) α) / (α * β ^ 2)) ^ 2 / (α * β ^ 2)) (by positivity)
  exact ⟨c, h0, (eventually_lt_integral_twoLayerGibbs_overlap_mul_overlap hα hβ hM hc).mono
    fun _ h => h.le⟩

/-- **The sharp transition of the overlap for two layers of signs, visible layer.** Let
`M N / N → α`. The overlap `R` of two samples from the Gibbs measure of the perceptron with the
activation `log cosh (β x)`, which is the visible layer of a machine with two layers of signs,
satisfies `𝔼 ⟨R²⟩ → 0` if and only if `α β⁴ ≤ 1`. No perturbation is added to the model. -/
theorem tendsto_integral_sq_overlap_log_cosh_iff {M : ℕ → ℕ}
    (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α)) :
    Tendsto (fun N : ℕ => ∫ x, ∫ σ, ∫ σ', overlap[N, σ, σ'] ^ 2
      ∂(Measure.count.tilted fun σ : Fin N → ℤˣ =>
        ∑ a, Real.log (Real.cosh (β * patternField[N, σ, x a])))
      ∂(Measure.count.tilted fun σ : Fin N → ℤˣ =>
        ∑ a, Real.log (Real.cosh (β * patternField[N, σ, x a])))
      ∂patternLaw[M N, N]) atTop (𝓝 0) ↔ α * β ^ 4 ≤ 1 := by
  refine ⟨fun h => ?_, tendsto_integral_sq_overlap_log_cosh_of_mul_le_one hM⟩
  by_contra! hαβ
  obtain ⟨c, hc, h1⟩ := exists_pos_eventually_le_integral_twoLayerGibbs hM hαβ
  obtain ⟨N, h1, h2⟩ := (h1.and (h.eventually_lt_const (by positivity : 0 < c ^ 2))).exists
  have h3 := (le_abs_self _).trans (abs_integral_twoLayerGibbs_overlap_mul_overlap_le (N := N)
    (M := M N) β hc)
  simp only [integral_twoLayerGibbs_sq_overlap] at h3
  rw [sq, ← div_lt_iff₀ hc] at h2
  linarith

/-- **The sharp transition of the overlaps for two layers of signs, both layers.** Let `M N / N →
α`. For the overlaps `R` and `Q` of two samples in the visible and in the hidden layer, `𝔼 ⟨R Q⟩ →
0` if and only if `α β⁴ ≤ 1`. -/
theorem tendsto_integral_twoLayerGibbs_overlap_mul_overlap_iff {M : ℕ → ℕ}
    (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α)) :
    Tendsto (fun N : ℕ => ∫ x, ∫ p, ∫ p', overlap[N, p.1, p'.1] * overlap[M N, p.2, p'.2]
      ∂twoLayerGibbs[N, M N, β, x] ∂twoLayerGibbs[N, M N, β, x] ∂patternLaw[M N, N]) atTop (𝓝 0) ↔
      α * β ^ 4 ≤ 1 := by
  refine ⟨fun h => ?_, fun hαβ => ?_⟩
  · by_contra! hαβ
    obtain ⟨c, hc, h1⟩ := exists_pos_eventually_le_integral_twoLayerGibbs hM hαβ
    exact hc.not_ge (ge_of_tendsto h h1)
  · refine Metric.tendsto_atTop'.2 fun ε hε => ?_
    have h := tendsto_integral_sq_overlap_log_cosh_of_mul_le_one hM hαβ
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (h.eventually_lt_const (by positivity : 0 < ε ^ 2))
    refine ⟨N₀, fun N hN => ?_⟩
    have h3 := abs_integral_twoLayerGibbs_overlap_mul_overlap_le (N := N) (M := M N) β hε
    simp only [integral_twoLayerGibbs_sq_overlap] at h3
    have h2 := (div_lt_iff₀ hε).2 ((hN₀ N hN.le).trans_eq (sq ε))
    rw [Real.dist_eq, sub_zero]
    linarith

end SpinGlasses
