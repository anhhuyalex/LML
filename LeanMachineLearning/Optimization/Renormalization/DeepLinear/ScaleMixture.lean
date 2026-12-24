/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.Optimization.Renormalization.DeepLinear.Moments
public import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# The prior of a deep linear network is a Gaussian scale mixture

For a bias-free deep linear network with i.i.d. Gaussian weights and any fixed input `x`, the
output has the law of a standard Gaussian vector multiplied by an independent random scale: the
square root of `C_W^d ‖x‖²/dIn` times one normalized chi-squared variable per hidden layer. This
holds at every finite depth and every finite widths, with no positivity assumption on the widths.

## Main results

* `deepLinearOutputLaw_eq_map_scaleMixture`: the representation, as an identity of measures.

## References

* J. Zavatone-Veth, *Statistical mechanics of Bayesian inference and learning in neural networks*,
  PhD thesis, Harvard University, 2024, Chapter 2, which derives the prior through its
  characteristic function and Meijer `G`-functions. The representation here is not stated there.
-/

public section

open MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal NNReal

namespace NeuralNetwork.DeepLinear

local notation "γ[" ι "]" => Measure.pi fun _ : ι => gaussianReal 0 1

/-- The normalized energy is homogeneous of degree two. -/
lemma normalizedEnergy_const_mul {ι : Type*} [Fintype ι] (c : ℝ) (g : ι → ℝ) :
    normalizedEnergy (fun i => c * g i) = c ^ 2 * normalizedEnergy g := by
  simp only [normalizedEnergy_def, mul_pow, ← Finset.mul_sum]
  ring

@[fun_prop]
lemma measurable_normalizedEnergy {ι : Type*} [Fintype ι] :
    Measurable (normalizedEnergy : (ι → ℝ) → ℝ) := by
  unfold normalizedEnergy
  fun_prop

/-- Integrating against one layer is integrating a rescaled standard Gaussian vector. -/
lemma lintegral_oneLayerOutputLaw {ι κ : Type*} [Fintype ι] [Fintype κ] (Cw : ℝ≥0) (x : ι → ℝ)
    {F : (κ → ℝ) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ y, F y ∂oneLayerOutputLaw (κ := κ) Cw x =
      ∫⁻ g, F (fun i => √(Cw * normalizedEnergy x) * g i) ∂γ[κ] := by
  rw [oneLayerOutputLaw_eq_pi_gaussianReal, pi_gaussianReal_zero_eq_map_smul,
    lintegral_map hF (by fun_prop)]
  rfl

/-- The hidden widths of a network with one more hidden layer. -/
lemma hiddenWidths_hidden {m n k : ℕ} (tail : MLPShape k n) :
    (MLPShape.hidden tail : MLPShape m n).hiddenWidths = k :: tail.hiddenWidths := by
  have h : ∀ {a b : ℕ} (S : MLPShape a b), ∃ c l, S.widths = a :: c :: l := by
    intro a b S
    induction S with
    | output => exact ⟨_, [], rfl⟩
    | hidden t ih =>
      obtain ⟨c, l, hcl⟩ := ih
      exact ⟨_, c :: l, congrArg _ hcl⟩
  obtain ⟨c, l, hcl⟩ := h tail
  change tail.widths.dropLast = k :: tail.widths.tail.dropLast
  rw [hcl]
  rfl

/-- Integrating over one block of Gaussians per entry of `k :: L` is integrating the first block
and then the remaining ones. -/
lemma lintegral_pi_pi_cons (k : ℕ) (L : List ℕ)
    {F : ((ℓ : Fin (k :: L).length) → Fin ((k :: L).get ℓ) → ℝ) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ h, F h ∂(Measure.pi fun ℓ : Fin (k :: L).length => γ[Fin ((k :: L).get ℓ)]) =
      ∫⁻ g, ∫⁻ h, F (Fin.cons (α := fun ℓ => Fin ((k :: L).get ℓ) → ℝ) g h)
        ∂(Measure.pi fun ℓ : Fin L.length => γ[Fin (L.get ℓ)]) ∂γ[Fin k] := by
  have e := (measurePreserving_piFinSuccAbove (n := L.length)
    (fun ℓ : Fin (L.length + 1) => γ[Fin ((k :: L).get ℓ)]) 0).symm
  refine (e.lintegral_comp hF).symm.trans ?_
  refine (lintegral_prod _ (by fun_prop)).trans ?_
  refine lintegral_congr fun g => lintegral_congr fun h => congrArg F ?_
  simp only [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_zero]
  rfl

/-- The scale-mixture representation, tested against a nonnegative function. -/
lemma lintegral_deepLinearOutputLaw {dIn dOut : ℕ} (S : MLPShape dIn dOut) (Cw : ℝ≥0)
    (x : Fin dIn → ℝ) {F : (Fin dOut → ℝ) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ y, F y ∂S.deepLinearOutputLaw Cw x =
      ∫⁻ h, ∫⁻ g, F (fun i => √((Cw : ℝ) ^ (S.hiddenWidths.length + 1) * normalizedEnergy x
          * ∏ ℓ, normalizedEnergy (h ℓ)) * g i) ∂γ[Fin dOut]
        ∂(Measure.pi fun ℓ : Fin S.hiddenWidths.length => γ[Fin (S.hiddenWidths.get ℓ)]) := by
  induction S with
  | output =>
    rename_i m n
    have h0 : (MLPShape.output : MLPShape m n).hiddenWidths = [] := by
      simp [MLPShape.hiddenWidths, MLPShape.widths]
    have h1 : (MLPShape.output : MLPShape m n).deepLinearOutputLaw Cw x =
        oneLayerOutputLaw Cw x := rfl
    rw [h1, h0, lintegral_oneLayerOutputLaw Cw x hF]
    simp
  | @hidden m n k tail ih =>
    have hm : Measurable fun y => ∫⁻ z, F z ∂tail.deepLinearOutputLaw Cw y :=
      (Measure.measurable_lintegral hF).comp (measurable_deepLinearOutputLaw_kernel tail Cw)
    rw [deepLinearOutputLaw_hidden_eq_bind, Measure.lintegral_bind
      (measurable_deepLinearOutputLaw_kernel tail Cw).aemeasurable hF.aemeasurable,
      lintegral_oneLayerOutputLaw Cw x hm]
    simp_rw [ih _ hF]
    rw [hiddenWidths_hidden, lintegral_pi_pi_cons k tail.hiddenWidths (by fun_prop)]
    refine lintegral_congr fun g => lintegral_congr fun h => lintegral_congr fun z =>
      congrArg F (funext fun i => ?_)
    have hq : (0 : ℝ) ≤ Cw * normalizedEnergy x :=
      mul_nonneg Cw.coe_nonneg (normalizedEnergy_nonneg x)
    erw [Fin.prod_univ_succ]
    simp only [List.length_cons, normalizedEnergy_const_mul, Real.sq_sqrt hq]
    change √((Cw : ℝ) ^ (tail.hiddenWidths.length + 1) * (Cw * normalizedEnergy x
          * normalizedEnergy g) * ∏ ℓ, normalizedEnergy (h ℓ)) * z i =
      √((Cw : ℝ) ^ (tail.hiddenWidths.length + 1 + 1) * normalizedEnergy x
          * (normalizedEnergy g * ∏ ℓ, normalizedEnergy (h ℓ))) * z i
    congr 2
    ring

/-- **The prior of a deep linear network is a Gaussian scale mixture.** -/
theorem deepLinearOutputLaw_eq_map_scaleMixture {dIn dOut : ℕ} (S : MLPShape dIn dOut)
    (Cw : ℝ≥0) (x : Fin dIn → ℝ) :
    S.deepLinearOutputLaw Cw x =
      ((Measure.pi fun ℓ : Fin S.hiddenWidths.length => γ[Fin (S.hiddenWidths.get ℓ)]).prod
        γ[Fin dOut]).map fun p i =>
          √((Cw : ℝ) ^ (S.hiddenWidths.length + 1) * normalizedEnergy x
            * ∏ ℓ, normalizedEnergy (p.1 ℓ)) * p.2 i := by
  refine Measure.ext_of_lintegral _ fun F hF => ?_
  rw [lintegral_deepLinearOutputLaw S Cw x hF, lintegral_map hF (by fun_prop),
    lintegral_prod _ (by fun_prop)]

end NeuralNetwork.DeepLinear
