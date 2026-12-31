/-
Copyright (c) 2026 Anh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anh Nguyen
-/
module

import LeanMachineLearning.Optimization.Renormalization.DeepLinear.BatchCovariance
import LeanMachineLearning.Optimization.Renormalization.DeepLinear.LayerKernelMoments
import LeanMachineLearning.Optimization.Renormalization.DeepLinear.Moments
public import TauCeti.Data.ENNReal.Holder
public import LeanMachineLearning.Optimization.Renormalization.DeepLinear.ScaleMixture

/-!
# Exact second moments of the kernels of deep linear networks

For a bias-free deep linear network with Gaussian weights of variance `Cw / fan-in`, the second
moments of the output kernel `K` over any batch of inputs have a closed form at every width:
`E[K_ab K_cd] = Cw^(2L) (α G_ab G_cd + β (G_ac G_bd + G_ad G_bc))` with `α = (s + 2δ) / 3`,
`β = (s - δ) / 3`, `s = ∏ (1 + 2 / n)` and `δ = ∏ (1 - 1 / n)` over the hidden and output widths.

J. Zavatone-Veth, *Statistical mechanics of Bayesian inference and learning in neural networks*
(2024), Eqs. (D.91) and (D.94), states the recursion, calls it in principle exactly solvable and
keeps the leading order (D.95). The covariance to order `1 / n` is a case of S. Yaida,
*Non-Gaussian processes and neural networks at finite widths* (2020). The solution is obtained by
splitting the recursion into its two eigendirections.

## Main results

* `NeuralNetwork.DeepLinear.integral_normalizedGram_eval_linear`: the mean kernel (D.87), here for
  arbitrary weight and bias variances in every layer.
* `NeuralNetwork.DeepLinear.integral_normalizedGram_mul_normalizedGram_eval_linear`: the second
  moments, bias free.
* `NeuralNetwork.DeepLinear.integral_normalizedGram_mul_integral_normalizedGram_eval_linear`:
  the cross layer covariance (D.88).
-/

public section

open MeasureTheory ProbabilityTheory Matrix
open scoped NNReal

namespace NeuralNetwork.DeepLinear

/-- **The mean kernel at any depth and width**, Eq. (D.87): it follows the covariance recursion,
for arbitrary weight and bias variances. -/
theorem integral_normalizedGram_eval_linear {A : Type*} {m n : ℕ} (S : MLPShape m n)
    (p : ℕ → InitHyperparams) (hS : ∀ k ∈ S.hiddenWidths, 0 < k) (hn : 0 < n)
    (D : A → Fin m → ℝ) (a b : A) :
    ∫ θ, normalizedGram (fun z => S.eval id θ (D z)) a b
        ∂S.gaussianInit (S.layerwiseHyperparams p) =
      layerVariance p (normalizedGram D a b) 1 S.hiddenWidths.length := by
  simp only [normalizedGram_apply (fun z => S.eval id _ (D z))]
  rw [integral_div, integral_finsetSum _ fun i _ =>
    S.integrable_mul_eval_linear p (D a) (D b) i i]
  simp only [S.integral_mul_eval_linear_batch p hS D a b, ite_true, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 hn.ne')

private lemma integrable_normalizedGram_mul_normalizedGram {A : Type*} {m n : ℕ}
    (S : MLPShape m n) (p : ℕ → InitHyperparams) (D : A → Fin m → ℝ) (a b c d : A) :
    Integrable (fun θ => normalizedGram (fun z => S.eval id θ (D z)) a b
        * normalizedGram (fun z => S.eval id θ (D z)) c d)
      (S.gaussianInit (S.layerwiseHyperparams p)) := by
  have h4 : ∀ (e : A) (i : Fin n), MemLp (fun θ => S.eval id θ (D e) i) 4
      (S.gaussianInit (S.layerwiseHyperparams p)) := fun e i => by
    have hm : Measurable fun θ => S.eval id θ (D e) i := (measurable_pi_apply i).comp
      ((S.measurable_eval measurable_id).comp (measurable_id.prodMk measurable_const))
    refine (integrable_norm_rpow_iff hm.aestronglyMeasurable (by norm_num) (by norm_num)).1 ?_
    refine (S.integrable_prod_eval_linear p (D e) fun _ : Fin 4 => i).congr
      (.of_forall fun θ => ?_)
    norm_num [Finset.prod_const, Real.norm_eq_abs, Even.pow_abs (show Even 4 by decide)]
  have h2 : ∀ e f : A, MemLp (fun θ => normalizedGram (fun z => S.eval id θ (D z)) e f) 2
      (S.gaussianInit (S.layerwiseHyperparams p)) := fun e f => by
    simp only [normalizedGram_apply (fun z => S.eval id _ (D z)), div_eq_inv_mul]
    exact (memLp_finsetSum _ fun i _ => (h4 e i).fun_mul (h4 f i)).const_mul _
  exact (h2 a b).integrable_mul (h2 c d)

/-- The second moments after one bias-free layer, as integrals over its parameters. -/
private lemma integral_normalizedGram_mul_normalizedGram_layer {A : Type*} {m n : ℕ} (Cw : ℝ≥0)
    (hn : 0 < n) (D : A → Fin m → ℝ) (a b c d : A) :
    ∫ q : LayerParams (Fin m) (Fin n),
        normalizedGram (fun z => (DenseLayer.ofParams q).preactivation (D z)) a b
          * normalizedGram (fun z => (DenseLayer.ofParams q).preactivation (D z)) c d
        ∂layerGaussianInit ⟨0, Cw⟩ (Fin m) (Fin n) =
      (Cw : ℝ) ^ 2 * (normalizedGram D a b * normalizedGram D c d
        + (normalizedGram D a c * normalizedGram D b d
          + normalizedGram D a d * normalizedGram D b c) / n) := by
  have hpre : Measurable fun (q : LayerParams (Fin m) (Fin n)) (e : A) =>
      (DenseLayer.ofParams q).preactivation (D e) :=
    Measurable.of_eval fun _ =>
      DenseLayer.measurable_preactivation.comp (measurable_id.prodMk measurable_const)
  have h := (integral_normalizedGram_layer Cw D hn a b c d).2
  rwa [integral_map hpre.aemeasurable] at h
  simp only [normalizedGram_apply]
  exact (by fun_prop : Measurable _).aestronglyMeasurable

/-- **The second moments of the kernels of a deep linear network at any width**, the exact solution
of Eqs. (D.91) and (D.94). The kernel is that of the output layer, so hidden layer kernels are
those of the truncated networks. -/
theorem integral_normalizedGram_mul_normalizedGram_eval_linear {A : Type*} {m n : ℕ}
    (S : MLPShape m n) (Cw : ℝ≥0) (hS : ∀ k ∈ S.hiddenWidths, 0 < k) (hn : 0 < n)
    (D : A → Fin m → ℝ) (a b c d : A) :
    let G := normalizedGram D
    let s := ((S.hiddenWidths ++ [n]).map fun k : ℕ => 1 + 2 / (k : ℝ)).prod
    let δ := ((S.hiddenWidths ++ [n]).map fun k : ℕ => 1 - 1 / (k : ℝ)).prod
    ∫ θ, normalizedGram (fun z => S.eval id θ (D z)) a b
          * normalizedGram (fun z => S.eval id θ (D z)) c d
        ∂S.gaussianInit (S.layerwiseHyperparams fun _ => ⟨0, Cw⟩) =
      (Cw : ℝ) ^ (2 * S.depth) * ((s + 2 * δ) / 3 * (G a b * G c d)
        + (s - δ) / 3 * (G a c * G b d + G a d * G b c)) := by
  induction S generalizing a b c d with
  | @output m n =>
    intro G s δ
    refine (integral_normalizedGram_mul_normalizedGram_layer Cw hn D a b c d).trans ?_
    have h0 : (MLPShape.output : MLPShape m n).hiddenWidths = [] := rfl
    simp only [s, δ, G, h0, List.nil_append, List.map_cons, List.map_nil, List.prod_cons,
      List.prod_nil, mul_one, MLPShape.depth]
    ring
  | @hidden m n k tail ih =>
    intro G s δ
    have hk : 0 < k := hS k (by simp)
    have htail : ∀ l ∈ tail.hiddenWidths, 0 < l := fun l hl => hS l (List.mem_cons_of_mem k hl)
    have hint := integrable_normalizedGram_mul_normalizedGram (MLPShape.hidden tail)
      (fun _ => ⟨0, Cw⟩) D a b c d
    refine (integral_prod (μ := layerGaussianInit ⟨0, Cw⟩ (Fin m) (Fin k))
      (ν := tail.gaussianInit (tail.layerwiseHyperparams fun _ => ⟨0, Cw⟩)) _ hint).trans ?_
    refine (integral_congr_ae (ae_of_all _ fun q => ih htail hn
      (fun z => (DenseLayer.ofParams q).preactivation (D z)) a b c d)).trans ?_
    have hi : ∀ e f g h : A, Integrable (fun q : LayerParams (Fin m) (Fin k) =>
        normalizedGram (fun z => (DenseLayer.ofParams q).preactivation (D z)) e f
          * normalizedGram (fun z => (DenseLayer.ofParams q).preactivation (D z)) g h)
        (layerGaussianInit ⟨0, Cw⟩ (Fin m) (Fin k)) := fun e f g h =>
      integrable_normalizedGram_mul_normalizedGram (MLPShape.output : MLPShape m k)
        (fun _ => ⟨0, Cw⟩) D e f g h
    rw [integral_const_mul, integral_add ((hi _ _ _ _).const_mul _)
      (((hi _ _ _ _).fun_add (hi _ _ _ _)).const_mul _), integral_const_mul,
      integral_const_mul, integral_add (hi _ _ _ _) (hi _ _ _ _)]
    simp only [integral_normalizedGram_mul_normalizedGram_layer Cw hk,
      (normalizedGram_symm D).apply b c, (normalizedGram_symm D).apply c d,
      (normalizedGram_symm D).apply b d]
    simp only [s, δ, G, MLPShape.hiddenWidths_hidden, List.cons_append, List.map_cons,
      List.prod_cons, MLPShape.depth]
    ring

/-- **The covariance of the kernels of two layers**, Eq. (D.88). `S` is the network up to the
earlier layer and `T` the layers after it: conditionally on the earlier layer, the later kernel has
mean `Cw ^ T.depth` times the earlier one. -/
theorem integral_normalizedGram_mul_integral_normalizedGram_eval_linear {A : Type*}
    {m k n : ℕ} (S : MLPShape m k) (T : MLPShape k n) (Cw : ℝ≥0)
    (hT : ∀ l ∈ T.hiddenWidths, 0 < l) (hn : 0 < n) (D : A → Fin m → ℝ) (a b c d : A) :
    ∫ θ, normalizedGram (fun z => S.eval id θ (D z)) a b *
          ∫ θ', normalizedGram (fun z => T.eval id θ' (S.eval id θ (D z))) c d
            ∂T.gaussianInit (T.layerwiseHyperparams fun _ => ⟨0, Cw⟩)
        ∂S.gaussianInit (S.layerwiseHyperparams fun _ => ⟨0, Cw⟩) =
      (Cw : ℝ) ^ T.depth * ∫ θ, normalizedGram (fun z => S.eval id θ (D z)) a b
        * normalizedGram (fun z => S.eval id θ (D z)) c d
          ∂S.gaussianInit (S.layerwiseHyperparams fun _ => ⟨0, Cw⟩) := by
  have h : ∀ y : A → Fin k → ℝ, ∫ θ', normalizedGram (fun z => T.eval id θ' (y z)) c d
      ∂T.gaussianInit (T.layerwiseHyperparams fun _ => ⟨0, Cw⟩) =
        (Cw : ℝ) ^ T.depth * normalizedGram y c d := fun y => by
    rw [integral_normalizedGram_eval_linear T _ hT hn,
      layerVariance_eq_prod _ _ _ (fun _ _ => rfl), T.depth_eq_length_hiddenWidths_add_one]
    simp
  simp only [h, mul_left_comm (normalizedGram _ a b), integral_const_mul]

end NeuralNetwork.DeepLinear
