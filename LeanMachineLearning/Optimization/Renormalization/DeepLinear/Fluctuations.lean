/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.Optimization.Renormalization.DeepLinear.Moments

/-!
# Connected correlators and energy fluctuations

Low-order results are stated as consequences of the general amplitude API.  This keeps the
probability proofs independent of an enumeration of the three or fifteen Wick pairings.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal

namespace NeuralNetwork.DeepLinear

/-- The two-point amplitude at the observed output layer. -/
def twoPointAmplitude (Cw : ℝ≥0) (q : ℝ) (widths : List ℕ) : ℝ :=
  (Cw : ℝ) ^ (widths.length + 1) * q

/-- The defining formula of `twoPointAmplitude`, for rewriting. -/
theorem twoPointAmplitude_def (Cw : ℝ≥0) (q : ℝ) (widths : List ℕ) :
    twoPointAmplitude Cw q widths =
      (Cw : ℝ) ^ (widths.length + 1) * q := rfl

/-- The fourth correlator amplitude is the squared two-point amplitude times the width
correction.

Informal proof: unfold `correlatorAmplitude` at `m=2`; no probabilistic argument remains.  Then
use `widthMomentFactor_two` in every list factor.  Source: `docs/Renormalization.md`, equation
`eq:deep-linear-four-point-solution`.
-/
theorem fourPointAmplitude_eq (Cw : ℝ≥0) (q : ℝ) (widths : List ℕ) :
    correlatorAmplitude Cw q 2 widths =
      hiddenWidthCorrection 2 widths * twoPointAmplitude Cw q widths ^ 2 := by
  simp only [correlatorAmplitude_def, twoPointAmplitude_def]
  ring

/-- Second moments of the outputs: distinct coordinates are uncorrelated, and each coordinate has
the two-point amplitude as its second moment. -/
theorem integral_mul_outputLaw {dIn dOut : ℕ} (S : MLPShape dIn dOut)
    (Cw : ℝ≥0) (x : Fin dIn → ℝ) (i j : Fin dOut)
    (hIn : 0 < dIn) (hWidths : ∀ n ∈ S.hiddenWidths, 0 < n) :
    ∫ z, z i * z j ∂S.deepLinearOutputLaw Cw x =
      (if i = j then 1 else 0) *
        twoPointAmplitude Cw (NeuralNetwork.normalizedEnergy x) S.hiddenWidths := by
  have h : ∫ z, (∏ r : Fin 2, z (![i, j] r)) ∂S.deepLinearOutputLaw Cw x = _ :=
    jointMoment_outputLaw_even S Cw x 1 ![i, j] hIn hWidths
  rw [pairingTensor_fin_two, correlatorAmplitude_def,
    hiddenWidthCorrection_one, pow_one, mul_one] at h
  simpa [Fin.prod_univ_two, twoPointAmplitude_def] using h

/-- Fourth moments of the outputs. -/
theorem integral_mul_mul_mul_outputLaw {dIn dOut : ℕ} (S : MLPShape dIn dOut)
    (Cw : ℝ≥0) (x : Fin dIn → ℝ) (a : Fin 4 → Fin dOut)
    (hIn : 0 < dIn) (hWidths : ∀ n ∈ S.hiddenWidths, 0 < n) :
    ∫ z, z (a 0) * z (a 1) * z (a 2) * z (a 3) ∂S.deepLinearOutputLaw Cw x =
      pairingTensor (m := 2) a * (hiddenWidthCorrection 2 S.hiddenWidths *
        twoPointAmplitude Cw (NeuralNetwork.normalizedEnergy x) S.hiddenWidths ^ 2) := by
  rw [← fourPointAmplitude_eq, ← jointMoment_outputLaw_even S Cw x 2 a hIn hWidths]
  exact integral_congr_ae (ae_of_all _ fun z => (Fin.prod_univ_four fun r => z (a r)).symm)

/-- Exact connected four-point output tensor.

Informal proof: apply `Renormalization.jointCumulant_four_of_centered`, substitute the exact
second and fourth moment formulas, and factor the common three-pairing Kronecker tensor.  This
leaves `C₂(widths)-1`.  Source: `docs/Renormalization.md`, equations
`eq:deep-linear-four-point-connected` and `eq:deep-linear-four-point-solution`.
-/
theorem jointCumulant_four_outputLaw {dIn dOut : ℕ} (S : MLPShape dIn dOut)
    (Cw : ℝ≥0) (x : Fin dIn → ℝ) (a : Fin 4 → Fin dOut)
    (hIn : 0 < dIn) (hWidths : ∀ n ∈ S.hiddenWidths, 0 < n) :
    Renormalization.jointCumulant (S.deepLinearOutputLaw Cw x) (fun r z => z (a r)) =
      pairingTensor (m := 2) a * (hiddenWidthCorrection 2 S.hiddenWidths - 1) *
        twoPointAmplitude Cw (NeuralNetwork.normalizedEnergy x) S.hiddenWidths ^ 2 := by
  have hcenter (i : Fin 4) : ∫ z, z (a i) ∂S.deepLinearOutputLaw Cw x = 0 := by
    simpa using jointMoment_outputLaw_odd S Cw x 0 fun _ => a i
  rw [Renormalization.jointCumulant_four_of_centered _ hcenter,
    integral_mul_mul_mul_outputLaw S Cw x a hIn hWidths]
  simp only [integral_mul_outputLaw S Cw x _ _ hIn hWidths]
  rw [pairingTensor_fin_four]
  ring

/-- Distinct output neurons have correlated squares at finite hidden width.

Informal proof: expand covariance as `E[z_j²z_k²]-E[z_j²]E[z_k²]`.  For `j≠k`, exactly one of the
three fourth-order Kronecker pairings survives, while each second moment is the two-point
amplitude.  Source: `docs/Renormalization.md`, equation `eq:deep-linear-scale`.
-/
theorem covariance_sq_coordinates {dIn dOut : ℕ} (S : MLPShape dIn dOut)
    (Cw : ℝ≥0) (x : Fin dIn → ℝ) (j k : Fin dOut) (hjk : j ≠ k)
    (hIn : 0 < dIn) (hWidths : ∀ n ∈ S.hiddenWidths, 0 < n) :
    covariance (fun z => z j ^ 2) (fun z => z k ^ 2) (S.deepLinearOutputLaw Cw x) =
      (hiddenWidthCorrection 2 S.hiddenWidths - 1) *
        twoPointAmplitude Cw (NeuralNetwork.normalizedEnergy x) S.hiddenWidths ^ 2 := by
  have hsq (i : Fin dOut) : MemLp (fun z : Fin dOut → ℝ => z i ^ 2) 2
      (S.deepLinearOutputLaw Cw x) := by
    refine (memLp_two_iff_integrable_sq ((continuous_apply i).pow 2).aestronglyMeasurable).2 ?_
    refine (integrable_monomial_outputLaw S Cw x 2 (fun _ => i) hIn hWidths).congr ?_
    exact ae_of_all _ fun z => by simp [← pow_mul]
  have : IsProbabilityMeasure (S.deepLinearOutputLaw Cw x) :=
    (S.deepLinearOutputProbabilityMeasure Cw x).property
  have h4 := integral_mul_mul_mul_outputLaw S Cw x ![j, j, k, k] hIn hWidths
  rw [pairingTensor_fin_four] at h4
  have h2 (i : Fin dOut) := integral_mul_outputLaw S Cw x i i hIn hWidths
  rw [covariance_eq_sub (hsq j) (hsq k)]
  simp [hjk, mul_assoc] at h4 h2
  simp only [Pi.mul_apply, sq, mul_assoc, h4, h2]
  ring

/-- Every power of the normalized output energy is integrable, and its integral is known exactly.

Proof: induction over the shape. The last layer is
`integral_normalizedEnergy_pow_randomLayerKernel`; a further first layer replaces the energy of
the input by the energy of the first hidden layer, whose powers are integrated by the same
theorem. -/
theorem integrable_and_integral_normalizedEnergy_pow {dIn dOut : ℕ} (S : MLPShape dIn dOut)
    (Cw : ℝ≥0) (m : ℕ) (hOut : 0 < dOut) (hWidths : ∀ n ∈ S.hiddenWidths, 0 < n)
    (x : Fin dIn → ℝ) :
    Integrable (fun z => NeuralNetwork.normalizedEnergy z ^ m) (S.deepLinearOutputLaw Cw x) ∧
      ∫ z, NeuralNetwork.normalizedEnergy z ^ m ∂S.deepLinearOutputLaw Cw x =
        correlatorAmplitude Cw (NeuralNetwork.normalizedEnergy x) m S.hiddenWidths *
          widthMomentFactor m dOut := by
  induction S with
  | output =>
    refine ⟨integrable_normalizedEnergy_pow_oneLayerOutputLaw Cw x m (by simpa using hOut), ?_⟩
    refine (integral_normalizedEnergy_pow_randomLayerKernel Cw x m (by simpa using hOut)).trans ?_
    simp [correlatorAmplitude_def, MLPShape.hiddenWidths, MLPShape.widths]
  | @hidden dIn dOut k tail ih =>
    rw [hidden_hiddenWidths_cons] at hWidths ⊢
    have hk : 0 < Fintype.card (Fin k) := by simpa using hWidths k (by simp)
    have ih := ih hOut fun n hn => hWidths n (List.mem_cons_of_mem k hn)
    have hmeas : Measurable fun z : Fin dOut → ℝ => NeuralNetwork.normalizedEnergy z ^ m := by
      fun_prop
    have hamp (y : Fin k → ℝ) :
        correlatorAmplitude Cw (NeuralNetwork.normalizedEnergy y) m tail.hiddenWidths *
            widthMomentFactor m dOut =
          ((Cw : ℝ) ^ (tail.hiddenWidths.length + 1)) ^ m *
            hiddenWidthCorrection m tail.hiddenWidths * widthMomentFactor m dOut *
              NeuralNetwork.normalizedEnergy y ^ m := by
      rw [correlatorAmplitude_def]
      ring
    have hint : Integrable (fun z => NeuralNetwork.normalizedEnergy z ^ m)
        ((MLPShape.hidden tail : MLPShape dIn dOut).deepLinearOutputLaw Cw x) := by
      rw [deepLinearOutputLaw_hidden_eq_bind]
      refine (Measure.integrable_comp_iff (κ := ⟨_, measurable_deepLinearOutputLaw_kernel tail Cw⟩)
        hmeas.aestronglyMeasurable).2 ⟨ae_of_all _ fun y => (ih y).1, ?_⟩
      have hnorm (z : Fin dOut → ℝ) : ‖NeuralNetwork.normalizedEnergy z ^ m‖ =
          NeuralNetwork.normalizedEnergy z ^ m :=
        Real.norm_of_nonneg (pow_nonneg (NeuralNetwork.normalizedEnergy_nonneg z) m)
      simp only [hnorm, Kernel.coe_mk, (ih _).2, hamp]
      exact (integrable_normalizedEnergy_pow_oneLayerOutputLaw Cw x m hk).const_mul _
    refine ⟨hint, ?_⟩
    rw [deepLinearOutputLaw_hidden_eq_bind] at hint ⊢
    refine (Measure.integral_comp
      (κ := ⟨_, measurable_deepLinearOutputLaw_kernel tail Cw⟩) hint).trans ?_
    simp only [Kernel.coe_mk, (ih _).2, hamp]
    rw [integral_const_mul, integral_normalizedEnergy_pow_randomLayerKernel Cw x m hk,
      correlatorAmplitude_def, hiddenWidthCorrection_cons, List.length_cons, Fintype.card_fin]
    ring

/-- Exact variance of normalized output energy.

Informal proof: use `variance_eq_sub` and the scalar energy moments for orders one and two.  The
order-two correction includes the observed width, hence `widthMomentFactor 2 dOut` multiplies the
hidden correction.  Source: `docs/Renormalization.md`, Section `sec:fluctuations_DLN`.
-/
theorem variance_normalizedEnergy {dIn dOut : ℕ} (S : MLPShape dIn dOut)
    (Cw : ℝ≥0) (x : Fin dIn → ℝ) (hOut : 0 < dOut)
    (hWidths : ∀ n ∈ S.hiddenWidths, 0 < n) :
    variance NeuralNetwork.normalizedEnergy (S.deepLinearOutputLaw Cw x) =
      (hiddenWidthCorrection 2 S.hiddenWidths * widthMomentFactor 2 dOut - 1) *
        twoPointAmplitude Cw (NeuralNetwork.normalizedEnergy x) S.hiddenWidths ^ 2 := by
  have : IsProbabilityMeasure (S.deepLinearOutputLaw Cw x) :=
    (S.deepLinearOutputProbabilityMeasure Cw x).property
  have h1 := (integrable_and_integral_normalizedEnergy_pow S Cw 1 hOut hWidths x).2
  have h2 := integrable_and_integral_normalizedEnergy_pow S Cw 2 hOut hWidths x
  simp only [pow_one, widthMomentFactor_one, mul_one] at h1
  rw [variance_eq_sub ((memLp_two_iff_integrable_sq (by fun_prop)).2 h2.1), h1]
  simp only [Pi.pow_apply, h2.2, fourPointAmplitude_eq]
  rw [correlatorAmplitude_def, hiddenWidthCorrection_one, twoPointAmplitude_def]
  ring

/-- Equal-width specialization of the exact normalized-energy variance.

Informal proof: every factor `widthMomentFactor 2 n` is `1+2/n`; multiplying the hidden factors
and the observed-width factor gives the power `L`.  This is finite-product algebra after
`variance_normalizedEnergy`.  Source: `docs/Renormalization.md`, final formula of Section
`sec:fluctuations_DLN`.
-/
theorem variance_normalizedEnergy_equalWidth (dIn width hiddenDepth : ℕ)
    (Cw : ℝ≥0) (x : Fin dIn → ℝ) (hWidth : 0 < width) :
    variance NeuralNetwork.normalizedEnergy
        ((MLPShape.constantHiddenShape dIn width width hiddenDepth).deepLinearOutputLaw Cw x) =
      ((1 + 2 / (width : ℝ)) ^ (hiddenDepth + 1) - 1) *
        ((Cw : ℝ) ^ (hiddenDepth + 1) * NeuralNetwork.normalizedEnergy x) ^ 2 := by
  have hW : (MLPShape.constantHiddenShape dIn width width hiddenDepth).hiddenWidths =
      List.replicate hiddenDepth width :=
    hiddenWidths_constantHiddenShape dIn width width hiddenDepth
  rw [variance_normalizedEnergy _ Cw x hWidth fun n hn => by
    rw [hW] at hn
    rwa [List.eq_of_mem_replicate hn], hW, twoPointAmplitude_def, List.length_replicate,
    hiddenWidthCorrection_replicate, widthMomentFactor_two, ← pow_succ]

/-- Exact sixth correlator amplitude.

Informal proof: unfold the general amplitude at `m=3` and apply
`widthMomentFactor_three` in each hidden width.  Source: `docs/Renormalization.md`, equation
`eq:deep-linear-six-point-solution`.
-/
theorem sixPointAmplitude_eq (Cw : ℝ≥0) (q : ℝ) (widths : List ℕ) :
    correlatorAmplitude Cw q 3 widths =
      hiddenWidthCorrection 3 widths * twoPointAmplitude Cw q widths ^ 3 := by
  simp only [correlatorAmplitude_def, twoPointAmplitude_def]
  ring

/-- Coefficient of the connected sixth-order Kronecker tensor.

Informal proof: the moment-cumulant relation at order six has one sixth moment, fifteen products
of a fourth and a second moment, and thirty products of three second moments.  After factoring the
fifteen-pairing tensor, the amplitude is `C₃-3C₂+2`.  Source:
`docs/Renormalization.md`, Section `sec:solution_DLN`, and the general
moment-cumulant relation at <https://en.wikipedia.org/wiki/Cumulant#Joint_cumulants>.
-/
theorem sixthCumulantAmplitude_eq (Cw : ℝ≥0) (q : ℝ) (widths : List ℕ) :
    correlatorAmplitude Cw q 3 widths
        - 3 * hiddenWidthCorrection 2 widths * twoPointAmplitude Cw q widths ^ 3
        + 2 * twoPointAmplitude Cw q widths ^ 3 =
      (hiddenWidthCorrection 3 widths - 3 * hiddenWidthCorrection 2 widths + 2) *
        twoPointAmplitude Cw q widths ^ 3 := by
  rw [sixPointAmplitude_eq]
  ring

/-- Appending one hidden width gives the public general correlator recurrence.

Informal proof: unfold the list product, use `List.prod_append`, and split the power of `Cw` at
the new list length.  Source: `docs/Renormalization.md`, equation
`eq:deep-linear-recursion-relation-2m`.
-/
theorem correlatorAmplitude_append (Cw : ℝ≥0) (q : ℝ) (m n : ℕ)
    (widths : List ℕ) :
    correlatorAmplitude Cw q m (widths ++ [n]) =
      (Cw : ℝ) ^ m * widthMomentFactor m n * correlatorAmplitude Cw q m widths := by
  simp only [correlatorAmplitude, hiddenWidthCorrection, List.map_append, List.map_cons,
    List.map_nil, List.prod_append, List.prod_cons, List.prod_nil, List.length_append,
    List.length_singleton, mul_one]
  rw [show widths.length + 1 + 1 = 1 + (widths.length + 1) by omega, pow_add, mul_pow]
  ring

end NeuralNetwork.DeepLinear

end

end
