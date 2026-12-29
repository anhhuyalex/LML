/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.MapProdFiberLaw
import LeanMachineLearning.ForMathlib.Probability.Distributions.ChiSquaredMean
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.StandardVector.PiStdGaussian
import LeanMachineLearning.Optimization.Renormalization.DeepLinear.GaussianLayer
public import TauCeti.Probability.ProductMeasure
public import LeanMachineLearning.Optimization.Renormalization.DeepLinear.Basic
public import TauCeti.Probability.Distributions.ChiSquared.Basic

/-!
# The output of a deep linear network is a Gaussian vector with a random variance

Fix one input `x`. Given the hidden layers, the output of a deep linear network with Gaussian
weights and biases is a Gaussian vector with independent coordinates of equal variance. This
variance is an explicit function of independent variables `r l`, one for each hidden layer, where
`r l` has the law `χ²_n / n` for the width `n` of the layer. The representation is exact at every
finite width.

## Main definitions

* `NeuralNetwork.layerFactorLaw`: the law of independent variables `r l` with law `χ²_n / n`.
* `NeuralNetwork.layerVariance`: the variance of a preactivation of layer `l`, given the variables
  `r 0, r 1, …`.

## Main results

* `NeuralNetwork.layerVariance_eq_prod`: without biases the variance is
  `(∏ i ≤ l, C_W i) (‖x‖² / m) ∏ i < l, r i`.
* `NeuralNetwork.MLPShape.map_eval_linear_gaussianInit`: the law of the output is the law of
  `√V • g`, where `g` is a standard Gaussian vector independent of the variance `V`.
* `NeuralNetwork.MLPShape.map_meanSq_eval_linear_gaussianInit`: the law of the mean square of the
  output.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped NNReal

namespace NeuralNetwork

/-- The law of independent variables `r l`, where `r l` has the law `χ²_{w l} / w l`. This is the
law of the mean square of `w l` independent standard Gaussian variables. -/
def layerFactorLaw (w : ℕ → ℕ) : Measure (ℕ → ℝ) :=
  Measure.infinitePi fun l => (chiSquaredMeasure (w l)).map (· / (w l : ℝ))

theorem layerFactorLaw_def (w : ℕ → ℕ) :
    layerFactorLaw w =
      Measure.infinitePi fun l => (chiSquaredMeasure (w l)).map (· / (w l : ℝ)) := rfl

instance (w : ℕ → ℕ) : IsProbabilityMeasure (layerFactorLaw w) := by
  rw [layerFactorLaw_def]
  infer_instance

/-- The first factor and the other factors are independent. -/
theorem map_zero_succ_layerFactorLaw (w : ℕ → ℕ) :
    (layerFactorLaw w).map (fun r => (r 0, fun l => r (l + 1))) =
      ((chiSquaredMeasure (w 0)).map (· / (w 0 : ℝ))).prod (layerFactorLaw fun l => w (l + 1)) :=
  TauCeti.MeasureTheory.Measure.infinitePi_map_zero_succ _

/-- The factors are nonnegative. -/
theorem ae_nonneg_layerFactorLaw (w : ℕ → ℕ) : ∀ᵐ r ∂layerFactorLaw w, ∀ l, 0 ≤ r l := by
  refine ae_all_iff.2 fun l => ?_
  have h := (measurePreserving_eval_infinitePi
    (fun l => (chiSquaredMeasure (w l)).map (· / (w l : ℝ))) l).quasiMeasurePreserving.ae
    (p := fun x => 0 ≤ x) ?_
  · exact h
  · refine (ae_map_iff (by fun_prop) measurableSet_Ici).2 ?_
    filter_upwards [ae_nonneg_chiSquaredMeasure (w l)] with x hx
    positivity

/-- The factors of layers of positive width are positive. -/
theorem ae_pos_layerFactorLaw (w : ℕ → ℕ) :
    ∀ᵐ r ∂layerFactorLaw w, ∀ j, 0 < w j → 0 < r j := by
  refine ae_all_iff.2 fun j => ?_
  by_cases hj : 0 < w j
  · have h := (measurePreserving_eval_infinitePi
      (fun l => (chiSquaredMeasure (w l)).map (· / (w l : ℝ))) j).quasiMeasurePreserving.ae
      (p := fun x => 0 < x) ((ae_map_iff (by fun_prop) measurableSet_Ioi).2
        (ae_pos_div_chiSquaredMeasure (Nat.cast_pos.2 hj)))
    filter_upwards [h] with r hr _ using hr
  · exact ae_of_all _ fun r h => absurd h hj

/-- The variance of a preactivation of layer `l`, when the input has mean square `q` and `r i` is
the mean square of the outputs of layer `i` divided by their variance. -/
def layerVariance (p : ℕ → InitHyperparams) (q : ℝ) (r : ℕ → ℝ) : ℕ → ℝ
  | 0 => (p 0).biasVariance + (p 0).weightVariance * q
  | l + 1 => (p (l + 1)).biasVariance + (p (l + 1)).weightVariance * (layerVariance p q r l * r l)

section LayerVariance

variable (p : ℕ → InitHyperparams) (q : ℝ) (r : ℕ → ℝ)

theorem layerVariance_zero :
    layerVariance p q r 0 = (p 0).biasVariance + (p 0).weightVariance * q := rfl

theorem layerVariance_succ (l : ℕ) :
    layerVariance p q r (l + 1) =
      (p (l + 1)).biasVariance + (p (l + 1)).weightVariance * (layerVariance p q r l * r l) := rfl

/-- The variances after the first layer are those of the network without its first layer. -/
theorem layerVariance_succ_eq_layerVariance (l : ℕ) :
    layerVariance p q r (l + 1) =
      layerVariance (fun i => p (i + 1)) (layerVariance p q r 0 * r 0) (fun i => r (i + 1)) l := by
  induction l with
  | zero => rfl
  | succ l ih => rw [layerVariance_succ, ih, layerVariance_succ]

variable {p q r} in
theorem layerVariance_nonneg (hq : 0 ≤ q) (l : ℕ) (hr : ∀ i < l, 0 ≤ r i) :
    0 ≤ layerVariance p q r l := by
  induction l with
  | zero => rw [layerVariance_zero]; positivity
  | succ l ih =>
    have h1 := ih fun i hi => hr i (hi.trans l.lt_succ_self)
    have h2 := hr l l.lt_succ_self
    rw [layerVariance_succ]
    positivity

variable {p} in
/-- **The variance without biases** is the product of the weight variances, of the mean square of
the input and of the factors of the hidden layers. -/
theorem layerVariance_eq_prod (l : ℕ) (hp : ∀ i ≤ l, (p i).biasVariance = 0) :
    layerVariance p q r l = (∏ i ∈ Finset.range (l + 1), ((p i).weightVariance : ℝ)) * q *
      ∏ i ∈ Finset.range l, r i := by
  induction l with
  | zero => simp [layerVariance_zero, hp 0 le_rfl]
  | succ l ih =>
    rw [layerVariance_succ, ih fun i hi => hp i (hi.trans l.le_succ), hp _ le_rfl]
    simp only [Finset.prod_range_succ _ (l + 1), Finset.prod_range_succ r]
    push_cast
    ring

@[fun_prop]
theorem measurable_layerVariance (l : ℕ) :
    Measurable fun z : ℝ × (ℕ → ℝ) => layerVariance p z.1 z.2 l := by
  induction l with
  | zero => simp only [layerVariance_zero]; fun_prop
  | succ l ih => simp only [layerVariance_succ]; fun_prop

end LayerVariance

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- The mean square of the outputs of one Gaussian layer is their variance times `χ²_n / n`. -/
theorem map_meanSq_preactivation_layerGaussianInit (p : InitHyperparams) (x : ι → ℝ) :
    (layerGaussianInit p ι κ).map
        (fun q => (∑ j, (DenseLayer.ofParams q).preactivation x j ^ 2) / Fintype.card κ) =
      ((chiSquaredMeasure (Fintype.card κ)).map (· / (Fintype.card κ : ℝ))).map fun r =>
        ((p.biasVariance : ℝ) + p.weightVariance * ((∑ i, x i ^ 2) / Fintype.card ι)) * r := by
  have h := congrArg (fun μ => μ.map fun y : κ → ℝ => (∑ j, y j ^ 2 : ℝ) / Fintype.card κ)
    (map_preactivation_layerGaussianInit (κ := κ) p x)
  rw [Measure.map_map (by fun_prop) (by fun_prop), map_sum_sq_div_card_pi_gaussianReal] at h
  rw [Measure.map_map (by fun_prop) (by fun_prop)]
  refine h.trans ?_
  congr 1
  ext r
  simp [Real.norm_eq_abs, sq_abs]

namespace MLPShape

/-- Peeling off the first layer: if the law of a function `F` of the output of the remaining network
depends on its input only through the mean square, then the first layer only contributes a factor
`χ²_k / k`. -/
theorem map_eval_linear_hidden {m n k : ℕ} (tail : MLPShape k n) (p : ℕ → InitHyperparams)
    (x : Fin m → ℝ) {β Z : Type*} [MeasurableSpace β] [MeasurableSpace Z] {P : Measure Z}
    [SFinite P] {F : (Fin n → ℝ) → β} (hF : Measurable F) {Φ : ℝ × Z → β} (hΦ : Measurable Φ)
    (h : ∀ y : Fin k → ℝ, (tail.gaussianInit (tail.layerwiseHyperparams fun l => p (l + 1))).map
      (fun θ => F (tail.eval id θ y)) = P.map fun z => Φ ((∑ i, y i ^ 2) / k, z)) :
    ((hidden tail).gaussianInit ((hidden tail).layerwiseHyperparams p)).map
        (fun θ => F ((hidden tail).eval id θ x)) =
      (((chiSquaredMeasure k).map (· / (k : ℝ))).prod P).map fun z =>
        Φ (((p 0).biasVariance + (p 0).weightVariance * ((∑ i, x i ^ 2) / m)) * z.1, z.2) := by
  have hlaw := map_meanSq_preactivation_layerGaussianInit (κ := Fin k) (p 0) x
  simp only [Fintype.card_fin] at hlaw
  have hev : Measurable fun θ : LayerParams (Fin m) (Fin k) × tail.Params =>
      F (tail.eval id θ.2 ((DenseLayer.ofParams θ.1).preactivation x)) :=
    hF.comp ((tail.measurable_eval measurable_id).comp
      (measurable_snd.prodMk ((measurable_preactivation_ofParams x).comp measurable_fst)))
  have hsq : Measurable fun q : LayerParams (Fin m) (Fin k) =>
      (∑ j, (DenseLayer.ofParams q).preactivation x j ^ 2) / (k : ℝ) := by fun_prop
  have h2 := Measure.map_prod_eq_bind_map (layerGaussianInit (p 0) (Fin m) (Fin k)) P
    (G := fun q => Φ ((∑ j, (DenseLayer.ofParams q.1).preactivation x j ^ 2) / k, q.2))
    (hΦ.comp ((hsq.comp measurable_fst).prodMk measurable_snd))
  rw [map_eval_linear_gaussianInit_hidden tail p (fun _ : Unit => x) (fun y => F (y ())),
    Measure.map_prod_eq_bind_map _ _ hev]
  simp only [h]
  rw [← h2]
  have h3 := Measure.map_prod_map (layerGaussianInit (p 0) (Fin m) (Fin k)) P
    (f := fun q => (∑ j, (DenseLayer.ofParams q).preactivation x j ^ 2) / (k : ℝ))
    hsq measurable_id
  have h4 := Measure.map_prod_map ((chiSquaredMeasure k).map (· / (k : ℝ))) P
    (f := fun r => ((p 0).biasVariance + (p 0).weightVariance * ((∑ i, x i ^ 2) / m) : ℝ) * r)
    (by fun_prop) measurable_id
  rw [hlaw, h4] at h3
  have h5 := congrArg (Measure.map Φ) h3
  rw [Measure.map_map hΦ (by fun_prop), Measure.map_map hΦ (by fun_prop)] at h5
  exact h5.symm

/-- **The law of the output of a deep linear network on one input.** Let `w l` be the width of the
hidden layer `l`, let `r l` be independent variables with law `χ²_{w l} / w l`, and let `g` be an
independent standard Gaussian vector. The output has the law of `√V • g`, where `V` is the variance
`layerVariance p (‖x‖² / m) r` of the last layer. The widths may be zero. -/
theorem map_eval_linear_gaussianInit {m n : ℕ} (S : MLPShape m n) (p : ℕ → InitHyperparams)
    (x : Fin m → ℝ) (w : ℕ → ℕ)
    (hw : ∀ (l : ℕ) (hl : l < S.hiddenWidths.length), S.hiddenWidths[l] = w l) :
    (S.gaussianInit (S.layerwiseHyperparams p)).map (fun θ => S.eval id θ x) =
      ((layerFactorLaw w).prod (Measure.pi fun _ : Fin n => gaussianReal 0 1)).map fun z j =>
        √(layerVariance p ((∑ i, x i ^ 2) / m) z.1 S.hiddenWidths.length) * z.2 j := by
  induction S generalizing p w with
  | @output m n =>
    have h1 := map_preactivation_layerGaussianInit (κ := Fin n) (p 0) x
    rw [TauCeti.Probability.pi_gaussianReal_zero_eq_map_smul] at h1
    refine ((map_eval_linear_gaussianInit_output p (fun _ : Unit => x) (fun y => y ())).trans
      h1).trans ?_
    have h2 : (fun (z : (ℕ → ℝ) × (Fin n → ℝ)) (j : Fin n) =>
        √(layerVariance p ((∑ i, x i ^ 2) / m) z.1 0) * z.2 j) =
        (fun z j => √((p 0).biasVariance + (p 0).weightVariance * ((∑ i, x i ^ 2) / m)) * z j) ∘
          Prod.snd := rfl
    simp only [hiddenWidths_output, List.length_nil]
    rw [h2, ← Measure.map_map (by fun_prop) (by fun_prop), Measure.map_snd_prod]
    simp [Real.norm_eq_abs, sq_abs]
    rfl
  | @hidden m n k tail ih =>
    obtain rfl : k = w 0 := hw 0 (by simp)
    have hw' (l : ℕ) (hl : l < tail.hiddenWidths.length) : tail.hiddenWidths[l] = w (l + 1) := by
      simpa using hw (l + 1) (by simpa using hl)
    rw [map_eval_linear_hidden tail p x (F := fun y => y) measurable_id
      (Φ := fun (z : ℝ × (ℕ → ℝ) × (Fin n → ℝ)) j =>
      √(layerVariance (fun l => p (l + 1)) z.1 z.2.1 tail.hiddenWidths.length) * z.2.2 j)
      (by fun_prop) fun y => ih _ y _ hw']
    rw [← Measure.prodAssoc_prod, ← map_zero_succ_layerFactorLaw,
      Measure.map_map (by fun_prop) (by fun_prop)]
    have h2 := Measure.map_prod_map (layerFactorLaw w)
      (Measure.pi fun _ : Fin n => gaussianReal 0 1) (f := fun r => (r 0, fun l => r (l + 1)))
      (by fun_prop) measurable_id
    rw [Measure.map_id] at h2
    rw [h2, Measure.map_map (by fun_prop) (by fun_prop)]
    congr 1
    ext z j
    simp [layerVariance_succ_eq_layerVariance, layerVariance_zero, MeasurableEquiv.prodAssoc]

/-- **The law of the mean square of the output of a deep linear network.** The last factor belongs
to the output layer. -/
theorem map_meanSq_eval_linear_gaussianInit {m n : ℕ} (S : MLPShape m n) (p : ℕ → InitHyperparams)
    (x : Fin m → ℝ) (w : ℕ → ℕ)
    (hw : ∀ (l : ℕ) (hl : l < S.hiddenWidths.length), S.hiddenWidths[l] = w l)
    (hn : w S.hiddenWidths.length = n) :
    (S.gaussianInit (S.layerwiseHyperparams p)).map
        (fun θ => (∑ j, S.eval id θ x j ^ 2) / (n : ℝ)) =
      (layerFactorLaw w).map fun r =>
        layerVariance p ((∑ i, x i ^ 2) / m) r S.hiddenWidths.length * r S.hiddenWidths.length := by
  induction S generalizing p w with
  | @output m n =>
    obtain rfl : w 0 = n := hn
    have h1 := map_meanSq_preactivation_layerGaussianInit (κ := Fin (w 0)) (p 0) x
    simp only [Fintype.card_fin] at h1
    refine ((map_eval_linear_gaussianInit_output p (fun _ : Unit => x)
      (fun y => (∑ j, y () j ^ 2) / (w 0 : ℝ))).trans h1).trans ?_
    have h2 := (measurePreserving_eval_infinitePi
      (fun l => (chiSquaredMeasure (w l)).map (· / (w l : ℝ))) 0).map_eq
    rw [← h2, Measure.map_map (by fun_prop) (by fun_prop)]
    rfl
  | @hidden m n k tail ih =>
    obtain rfl : k = w 0 := hw 0 (by simp)
    have hw' (l : ℕ) (hl : l < tail.hiddenWidths.length) : tail.hiddenWidths[l] = w (l + 1) := by
      simpa using hw (l + 1) (by simpa using hl)
    rw [map_eval_linear_hidden tail p x (F := fun y => (∑ j, y j ^ 2) / (n : ℝ)) (by fun_prop)
      (Φ := fun z : ℝ × (ℕ → ℝ) => layerVariance (fun l => p (l + 1)) z.1 z.2
        tail.hiddenWidths.length * z.2 tail.hiddenWidths.length)
      (by fun_prop) fun y => ih _ y _ hw' (by simpa using hn)]
    rw [← map_zero_succ_layerFactorLaw, Measure.map_map (by fun_prop) (by fun_prop)]
    congr 1
    ext z
    simp [layerVariance_succ_eq_layerVariance, layerVariance_zero]

end MLPShape

end NeuralNetwork

end

end
