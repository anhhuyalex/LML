/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.ProductMeasure
public import LeanMachineLearning.Optimization.Renormalization.DeepLinear.ScaleMixture
public import LeanMachineLearning.Optimization.Renormalization.Gaussian

/-!
# Moments of the output of a deep linear network

The output on one input is `√V • g` with a random variance `V` and an independent standard Gaussian
vector `g` (`MLPShape.map_eval_linear_gaussianInit`). Hence every joint moment is a sum over
pairings times a moment of `V`. Without biases the moments of `V` are explicit products over the
hidden layers.

## Main definitions

* `NeuralNetwork.widthMomentFactor`: the moment of order `m` of `χ²_n / n`.
* `NeuralNetwork.pairingTensor`: Wick's sum over pairings for the Kronecker covariance.

## Main results

* `NeuralNetwork.MLPShape.integral_prod_eval_linear_even`: the joint moments of even order.
* `NeuralNetwork.MLPShape.integral_prod_eval_linear_even_of_biasVariance_eq_zero`: the explicit
  formula without biases.
* `NeuralNetwork.integral_layerVariance_succ_pow`: the recursion for the moments of the variance
  with biases.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped NNReal

namespace NeuralNetwork

/-- The moment of order `m` of `χ²_n / n`, for `n > 0`. -/
def widthMomentFactor (m n : ℕ) : ℝ :=
  ∏ s ∈ Finset.range m, (1 + 2 * s / (n : ℝ))

theorem widthMomentFactor_def (m n : ℕ) :
    widthMomentFactor m n = ∏ s ∈ Finset.range m, (1 + 2 * s / (n : ℝ)) := rfl

/-- Every width factor is positive, also for `n = 0`, where `2 * s / n = 0`. -/
theorem widthMomentFactor_pos (m n : ℕ) : 0 < widthMomentFactor m n := by
  rw [widthMomentFactor_def]
  exact Finset.prod_pos fun s _ => by positivity

@[simp] theorem widthMomentFactor_zero (n : ℕ) : widthMomentFactor 0 n = 1 := by
  simp [widthMomentFactor_def]

@[simp] theorem widthMomentFactor_one (n : ℕ) : widthMomentFactor 1 n = 1 := by
  simp [widthMomentFactor_def]

theorem widthMomentFactor_two (n : ℕ) : widthMomentFactor 2 n = 1 + 2 / (n : ℝ) := by
  norm_num [widthMomentFactor_def, Finset.prod_range_succ]

theorem widthMomentFactor_three (n : ℕ) :
    widthMomentFactor 3 n = (1 + 2 / (n : ℝ)) * (1 + 4 / (n : ℝ)) := by
  norm_num [widthMomentFactor_def, Finset.prod_range_succ]

section LayerFactorLaw

variable (w : ℕ → ℕ)

/-- A moment of the product of the first `h` factors is a product of moments. -/
theorem integral_prod_pow_layerFactorLaw (m h : ℕ) (hw : ∀ l < h, 0 < w l) :
    ∫ r, ∏ l ∈ Finset.range h, r l ^ m ∂layerFactorLaw w =
      ∏ l ∈ Finset.range h, widthMomentFactor m (w l) := by
  rw [layerFactorLaw_def, integral_prod_infinitePi _ _ (φ := fun _ x => x ^ m)
    fun _ => by fun_prop]
  refine Finset.prod_congr rfl fun l hl => ?_
  rw [integral_map (by fun_prop) (by fun_prop), widthMomentFactor_def]
  exact integral_div_pow_chiSquaredMeasure (Nat.cast_pos.2 (hw l (Finset.mem_range.1 hl))) m

/-- A real moment of the product of the first `h` factors is a product of quotients of values of the
Gamma function, for every order `s` above `-w l / 2`. -/
theorem integral_prod_rpow_layerFactorLaw (s : ℝ) (h : ℕ) (hw : ∀ l < h, 0 < w l)
    (hs : ∀ l < h, -((w l : ℝ) / 2) < s) :
    ∫ r, ∏ l ∈ Finset.range h, r l ^ s ∂layerFactorLaw w = ∏ l ∈ Finset.range h,
      (2 / (w l : ℝ)) ^ s * Real.Gamma (w l / 2 + s) / Real.Gamma (w l / 2) := by
  rw [layerFactorLaw_def, integral_prod_infinitePi _ _ (φ := fun _ x => x ^ s)
    fun _ => by fun_prop]
  refine Finset.prod_congr rfl fun l hl => ?_
  rw [integral_map (by fun_prop) (by fun_prop)]
  exact integral_div_rpow_chiSquaredMeasure (Nat.cast_pos.2 (hw l (Finset.mem_range.1 hl)))
    (hs l (Finset.mem_range.1 hl))

/-- Every factor has moments of all orders. -/
theorem integrable_apply_pow_layerFactorLaw (l k : ℕ) :
    Integrable (fun r => r l ^ k) (layerFactorLaw w) := by
  refine (measurePreserving_eval_infinitePi (fun l => (chiSquaredMeasure (w l)).map
    (· / (w l : ℝ))) l).integrable_comp_of_integrable (g := fun x => x ^ k) ?_
  exact (integrable_map_measure (by fun_prop) (by fun_prop)).2
    (integrable_div_pow_chiSquaredMeasure (Nat.cast_nonneg _) k)

theorem integral_apply_pow_layerFactorLaw (l k : ℕ) (hl : 0 < w l) :
    ∫ r, r l ^ k ∂layerFactorLaw w = widthMomentFactor k (w l) := by
  have h := (measurePreserving_eval_infinitePi
    (fun l => (chiSquaredMeasure (w l)).map (· / (w l : ℝ))) l).hasLaw.integral_comp
      (f := fun x => x ^ k) (by fun_prop)
  rw [integral_map (by fun_prop) (by fun_prop),
    integral_div_pow_chiSquaredMeasure (Nat.cast_pos.2 hl)] at h
  exact h

variable (p : ℕ → InitHyperparams) (q : ℝ)

/-- The variance of layer `l` only depends on the factors of the layers before `l`. -/
theorem layerVariance_congr {r r' : ℕ → ℝ} (l : ℕ) (h : ∀ i < l, r i = r' i) :
    layerVariance p q r l = layerVariance p q r' l := by
  induction l with
  | zero => rfl
  | succ l ih =>
    rw [layerVariance_succ, layerVariance_succ, ih fun i hi => h i (hi.trans l.lt_succ_self),
      h l l.lt_succ_self]

/-- The variance of layer `l` and the factor of layer `l` are independent. -/
theorem indepFun_layerVariance (l : ℕ) :
    IndepFun (fun r => layerVariance p q r l) (fun r => r l) (layerFactorLaw w) := by
  have h : iIndepFun (fun (i : ℕ) (r : ℕ → ℝ) => r i) (layerFactorLaw w) :=
    iIndepFun_infinitePi (X := fun _ x => x) fun _ => measurable_id
  have h2 := h.indepFun_finset (Finset.range l) {l} (by simp) fun i => measurable_pi_apply i
  let e : (Finset.range l → ℝ) → ℕ → ℝ := fun y i =>
    if hi : i ∈ Finset.range l then y ⟨i, hi⟩ else 0
  have he : Measurable e := by
    refine measurable_pi_iff.2 fun i => ?_
    by_cases hi : i ∈ Finset.range l <;> simp only [e, hi, dite_true, dite_false] <;> fun_prop
  have hl : Measurable fun y : ({l} : Finset ℕ) → ℝ => y ⟨l, Finset.mem_singleton_self l⟩ :=
    measurable_pi_apply _
  have h3 := h2.comp (φ := fun y => layerVariance p q (e y) l)
    (ψ := fun y => y ⟨l, Finset.mem_singleton_self l⟩)
    ((measurable_layerVariance p l).comp (measurable_const.prodMk he)) hl
  convert h3 using 1
  · ext r
    exact layerVariance_congr p q l fun i hi => by simp [e, hi]
  · rfl

/-- Powers of the variance of layer `l` and of the factor of layer `l` are independent. -/
theorem indepFun_layerVariance_pow (l k : ℕ) :
    IndepFun (fun r => layerVariance p q r l ^ k) (fun r => r l ^ k) (layerFactorLaw w) :=
  (indepFun_layerVariance w p q l).comp (φ := (· ^ k)) (ψ := (· ^ k)) (by fun_prop) (by fun_prop)

theorem layerVariance_succ_pow (r : ℕ → ℝ) (l k : ℕ) :
    layerVariance p q r (l + 1) ^ k = ∑ i ∈ Finset.range (k + 1),
      ((p (l + 1)).biasVariance : ℝ) ^ (k - i) * ((p (l + 1)).weightVariance : ℝ) ^ i *
        k.choose i * (layerVariance p q r l ^ i * r l ^ i) := by
  rw [layerVariance_succ, add_comm, add_pow]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- The variance of every layer has moments of all orders. -/
theorem integrable_layerVariance_pow (l k : ℕ) :
    Integrable (fun r => layerVariance p q r l ^ k) (layerFactorLaw w) := by
  induction l generalizing k with
  | zero => simpa only [layerVariance_zero] using integrable_const _
  | succ l ih =>
    simp only [layerVariance_succ_pow]
    exact integrable_finsetSum _ fun i _ => ((indepFun_layerVariance_pow w p q l i).integrable_mul
      (ih i) (integrable_apply_pow_layerFactorLaw w l i)).const_mul _

/-- **The recursion for the moments of the variance**, with a bias in every layer. -/
theorem integral_layerVariance_succ_pow (l k : ℕ) (hl : 0 < w l) :
    ∫ r, layerVariance p q r (l + 1) ^ k ∂layerFactorLaw w =
      ∑ i ∈ Finset.range (k + 1), ((p (l + 1)).biasVariance : ℝ) ^ (k - i) *
        ((p (l + 1)).weightVariance : ℝ) ^ i * k.choose i *
          ((∫ r, layerVariance p q r l ^ i ∂layerFactorLaw w) * widthMomentFactor i (w l)) := by
  have hint (i : ℕ) : Integrable (fun r => layerVariance p q r l ^ i * r l ^ i)
      (layerFactorLaw w) :=
    (indepFun_layerVariance_pow w p q l i).integrable_mul (integrable_layerVariance_pow w p q l i)
      (integrable_apply_pow_layerFactorLaw w l i)
  simp only [layerVariance_succ_pow]
  rw [integral_finsetSum _ fun i _ => (hint i).const_mul _]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_const_mul, ← integral_apply_pow_layerFactorLaw w l i hl]
  congr 1
  exact (indepFun_layerVariance_pow w p q l i).integral_fun_mul_eq_mul_integral
    (integrable_layerVariance_pow w p q l i).aestronglyMeasurable
    (integrable_apply_pow_layerFactorLaw w l i).aestronglyMeasurable

/-- **The moments of the variance without biases.** -/
theorem integral_layerVariance_pow (l k : ℕ) (hp : ∀ i ≤ l, (p i).biasVariance = 0)
    (hw : ∀ i < l, 0 < w i) :
    ∫ r, layerVariance p q r l ^ k ∂layerFactorLaw w =
      ((∏ i ∈ Finset.range (l + 1), ((p i).weightVariance : ℝ)) * q) ^ k *
        ∏ i ∈ Finset.range l, widthMomentFactor k (w i) := by
  simp only [layerVariance_eq_prod _ _ l hp, mul_pow _ (∏ i ∈ Finset.range l, _),
    ← Finset.prod_pow]
  rw [integral_const_mul, integral_prod_pow_layerFactorLaw w k l hw]

end LayerFactorLaw

/-! ### Gaussian monomials -/

section Pairing

variable {κ : Type*}

/-- Wick's sum over pairings for the Kronecker covariance on a list of output indices. -/
def pairingTensor [DecidableEq κ] {m : ℕ} (a : Fin (2 * m) → κ) : ℝ :=
  Renormalization.wick (fun r s => if a r = a s then 1 else 0) Finset.univ

theorem pairingTensor_def [DecidableEq κ] {m : ℕ} (a : Fin (2 * m) → κ) :
    pairingTensor a =
      Renormalization.wick (fun r s => if a r = a s then 1 else 0) Finset.univ := rfl

/-- The pairing tensor of two indices is their Kronecker delta. -/
theorem pairingTensor_fin_two [DecidableEq κ] (a : Fin 2 → κ) :
    pairingTensor (m := 1) a = if a 0 = a 1 then 1 else 0 :=
  Renormalization.wick_pair (fun r s : Fin 2 => if a r = a s then (1 : ℝ) else 0)
    (fun i j => by simp only [eq_comm]) (a := 0) (b := 1) (by decide)

/-- The pairing tensor of four indices is the sum over the three pairings. -/
theorem pairingTensor_fin_four [DecidableEq κ] (a : Fin 4 → κ) :
    pairingTensor (m := 2) a =
      (if a 0 = a 1 then 1 else 0) * (if a 2 = a 3 then 1 else 0) +
        (if a 0 = a 2 then 1 else 0) * (if a 1 = a 3 then 1 else 0) +
          (if a 0 = a 3 then 1 else 0) * (if a 1 = a 2 then 1 else 0) :=
  Renormalization.wick_four (fun r s : Fin 4 => if a r = a s then (1 : ℝ) else 0)
    (fun i j => by simp only [eq_comm]) (a := 0) (b := 1) (c := 2) (d := 3)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

variable [Fintype κ]

/-- Monomials in independent standard Gaussian variables are integrable. -/
theorem integrable_prod_pi_gaussianReal {n : ℕ} (a : Fin n → κ) :
    Integrable (fun g => ∏ r, g (a r)) (Measure.pi fun _ : κ => gaussianReal 0 1) := by
  classical
  have h (g : κ → ℝ) : ∏ r, g (a r) = ∏ j, g j ^ (Finset.univ.filter fun r => a r = j).card := by
    rw [← Finset.prod_fiberwise Finset.univ a]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [← Finset.prod_const]
    exact Finset.prod_congr rfl fun r hr => by rw [(Finset.mem_filter.1 hr).2]
  simp only [h]
  exact Integrable.fintype_prod fun j => TauCeti.integrable_pow_gaussianReal 0 1 _

/-- **Wick's theorem** for monomials in independent standard Gaussian variables. -/
theorem integral_prod_pi_gaussianReal_eq_pairingTensor [DecidableEq κ] {m : ℕ}
    (a : Fin (2 * m) → κ) :
    ∫ g, ∏ r, g (a r) ∂Measure.pi (fun _ : κ => gaussianReal 0 1) = pairingTensor a := by
  have hw := Renormalization.integral_prod_multivariateGaussian_centered_eq_wick
    (0 : EuclideanSpace ℝ κ) (1 : Matrix κ κ ℝ) Matrix.PosSemidef.one a
  have hmap := integral_map (μ := Measure.pi fun _ : κ => gaussianReal 0 1)
    (φ := WithLp.toLp 2) (by fun_prop) (f := fun x : EuclideanSpace ℝ κ => ∏ r, x (a r))
    (Continuous.aestronglyMeasurable (by fun_prop))
  rw [map_pi_eq_stdGaussian, ← multivariateGaussian_zero_one] at hmap
  refine hmap.symm.trans ?_
  simpa [Renormalization.jointMoment, Renormalization.blockMoment, Matrix.one_apply,
    pairingTensor_def] using hw

omit [Fintype κ] in
/-- The pairing tensor of equal indices is the double factorial `(2 m - 1)‼`. -/
theorem pairingTensor_const [DecidableEq κ] (m : ℕ) (j : κ) :
    pairingTensor (fun _ : Fin (2 * m) => j) = (2 * m - 1).doubleFactorial := by
  have h := integral_prod_pi_gaussianReal_eq_pairingTensor (κ := Unit) fun _ : Fin (2 * m) => ()
  have h1 := (measurePreserving_eval (fun _ : Unit => gaussianReal 0 1) ()).hasLaw.integral_comp
    (f := fun x => x ^ (2 * m)) (by fun_prop)
  have h2 := Renormalization.integral_pow_gaussianReal_even 1 m
  have h3 : ((2 * m).factorial : ℝ) =
      (2 * m - 1).doubleFactorial * ((2 : ℝ) ^ m * m.factorial) := by
    rcases m with _ | m
    · simp
    · have h4 := Nat.factorial_eq_mul_doubleFactorial (2 * m + 1)
      have h5 := Nat.doubleFactorial_two_mul (m + 1)
      rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring] at h5 ⊢
      rw [h4, h5, Nat.add_sub_cancel]
      push_cast
      ring
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h
  rw [pairingTensor_def] at h ⊢
  simp only [ite_true] at h ⊢
  rw [← h]
  refine h1.trans (h2.trans ?_)
  rw [h3]
  field_simp
  simp

end Pairing

/-! ### Joint moments of the output -/

/-- The variance of every layer is almost surely nonnegative. -/
theorem ae_nonneg_layerVariance (w : ℕ → ℕ) (p : ℕ → InitHyperparams) {q : ℝ} (hq : 0 ≤ q) (l : ℕ) :
    ∀ᵐ r ∂layerFactorLaw w, 0 ≤ layerVariance p q r l := by
  filter_upwards [ae_nonneg_layerFactorLaw w] with r hr
  exact layerVariance_nonneg hq l fun i _ => hr i

/-- Powers of the standard deviation of every layer are integrable. -/
theorem integrable_sqrt_layerVariance_pow (w : ℕ → ℕ) (p : ℕ → InitHyperparams) (q : ℝ)
    (l k : ℕ) : Integrable (fun r => √(layerVariance p q r l) ^ k) (layerFactorLaw w) := by
  refine ((integrable_const (1 : ℝ)).add (integrable_layerVariance_pow w p q l k).norm).mono'
    (Measurable.aestronglyMeasurable (by fun_prop)) (ae_of_all _ fun r => ?_)
  have h0 := Real.sqrt_nonneg (layerVariance p q r l)
  rw [Real.norm_of_nonneg (pow_nonneg h0 k), Pi.add_apply, norm_pow, Real.norm_eq_abs]
  rcases le_total (√(layerVariance p q r l)) 1 with h1 | h1
  · linarith [pow_le_one₀ h0 h1 (n := k), pow_nonneg (abs_nonneg (layerVariance p q r l)) k]
  · have h2 : √(layerVariance p q r l) ≤ |layerVariance p q r l| :=
      (le_mul_of_one_le_left h0 h1).trans (by
        rcases le_total 0 (layerVariance p q r l) with h3 | h3
        · rw [Real.mul_self_sqrt h3, abs_of_nonneg h3]
        · simp [Real.sqrt_eq_zero_of_nonpos h3])
    linarith [pow_le_pow_left₀ h0 h2 k]

namespace MLPShape

variable {m n : ℕ} (S : MLPShape m n) (p : ℕ → InitHyperparams) (x : Fin m → ℝ)

/-- All monomials in the coordinates of the output are integrable. -/
theorem integrable_prod_eval_linear {k : ℕ} (a : Fin k → Fin n) :
    Integrable (fun θ => ∏ r, S.eval id θ x (a r))
      (S.gaussianInit (S.layerwiseHyperparams p)) := by
  have hmap := S.map_eval_linear_gaussianInit p x (fun l => S.hiddenWidths.getD l 0)
    fun l hl => (List.getD_eq_getElem _ _ hl).symm
  have heval : Measurable fun θ => S.eval id θ x :=
    (S.measurable_eval measurable_id).comp (measurable_id.prodMk measurable_const)
  refine (integrable_map_measure (g := fun z : Fin n → ℝ => ∏ r, z (a r))
    (Continuous.aestronglyMeasurable (by fun_prop)) heval.aemeasurable).1 ?_
  rw [hmap, integrable_map_measure (Continuous.aestronglyMeasurable (by fun_prop)) (by fun_prop)]
  simp only [Function.comp_def, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]
  exact (integrable_sqrt_layerVariance_pow _ p _ _ k).mul_prod (integrable_prod_pi_gaussianReal a)

/-- **The joint moments of even order of the output** are a sum over pairings times a moment of the
random variance. -/
theorem integral_prod_eval_linear_even (w : ℕ → ℕ)
    (hw : ∀ (l : ℕ) (hl : l < S.hiddenWidths.length), S.hiddenWidths[l] = w l) {k : ℕ}
    (a : Fin (2 * k) → Fin n) :
    ∫ θ, ∏ r, S.eval id θ x (a r) ∂S.gaussianInit (S.layerwiseHyperparams p) =
      pairingTensor a * ∫ r, layerVariance p ((∑ i, x i ^ 2) / m) r S.hiddenWidths.length ^ k
        ∂layerFactorLaw w := by
  have hmap := S.map_eval_linear_gaussianInit p x w hw
  have heval : Measurable fun θ => S.eval id θ x :=
    (S.measurable_eval measurable_id).comp (measurable_id.prodMk measurable_const)
  rw [← integral_map (f := fun z : Fin n → ℝ => ∏ r, z (a r)) heval.aemeasurable
    (Continuous.aestronglyMeasurable (by fun_prop)), hmap,
    integral_map (by fun_prop) (Continuous.aestronglyMeasurable (by fun_prop))]
  simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  refine (integral_prod_mul (fun r => √(layerVariance p ((∑ i, x i ^ 2) / m) r
    S.hiddenWidths.length) ^ (2 * k)) fun g : Fin n → ℝ => ∏ r, g (a r)).trans ?_
  rw [integral_prod_pi_gaussianReal_eq_pairingTensor, mul_comm]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [ae_nonneg_layerVariance w p (q := (∑ i, x i ^ 2) / m) (by positivity)
    S.hiddenWidths.length] with r hr
  rw [pow_mul, Real.sq_sqrt hr]

/-- The even moments of one output coordinate: the Gaussian factor `(2 k - 1)‼` times the moment of
order `k` of the random variance. -/
theorem integral_eval_linear_pow_even (w : ℕ → ℕ)
    (hw : ∀ (l : ℕ) (hl : l < S.hiddenWidths.length), S.hiddenWidths[l] = w l) (k : ℕ)
    (j : Fin n) :
    ∫ θ, S.eval id θ x j ^ (2 * k) ∂S.gaussianInit (S.layerwiseHyperparams p) =
      (2 * k - 1).doubleFactorial *
        ∫ r, layerVariance p ((∑ i, x i ^ 2) / m) r S.hiddenWidths.length ^ k
          ∂layerFactorLaw w := by
  simpa [pairingTensor_const] using
    S.integral_prod_eval_linear_even p x w hw fun _ : Fin (2 * k) => j

/-- A product over the first hidden layers in terms of the list of hidden widths. -/
theorem prod_range_hiddenWidths (f : ℕ → ℝ) :
    ∏ l ∈ Finset.range S.hiddenWidths.length, f (S.hiddenWidths.getD l 0) =
      (S.hiddenWidths.map f).prod := by
  induction S.hiddenWidths with
  | nil => simp
  | cons a L ih =>
    rw [List.length_cons, Finset.prod_range_succ', List.map_cons, List.prod_cons, ← ih, mul_comm]
    simp only [List.getD_cons_zero, List.getD_cons_succ]

/-- **The joint moments of even order without biases:** the moment of order `2 k` is a sum over
pairings, times the `k`-th power of the variance at infinite width, times one factor
`∏ s < k, (1 + 2 s / n)` for every hidden layer of width `n`. -/
theorem integral_prod_eval_linear_even_of_biasVariance_eq_zero
    (hp : ∀ l < S.depth, (p l).biasVariance = 0) (hS : ∀ n ∈ S.hiddenWidths, 0 < n) {k : ℕ}
    (a : Fin (2 * k) → Fin n) :
    ∫ θ, ∏ r, S.eval id θ x (a r) ∂S.gaussianInit (S.layerwiseHyperparams p) =
      pairingTensor a * (((∏ l ∈ Finset.range S.depth, ((p l).weightVariance : ℝ)) *
        ((∑ i, x i ^ 2) / m)) ^ k * (S.hiddenWidths.map (widthMomentFactor k)).prod) := by
  have hd := S.depth_eq_length_hiddenWidths_add_one
  rw [S.integral_prod_eval_linear_even p x (fun l => S.hiddenWidths.getD l 0)
    fun l hl => (List.getD_eq_getElem _ _ hl).symm,
    integral_layerVariance_pow _ _ _ _ _ (fun i hi => hp i (by omega)) fun i hi => by
      rw [List.getD_eq_getElem _ _ hi]
      exact hS _ (List.getElem_mem hi), prod_range_hiddenWidths S (widthMomentFactor k), hd]

end MLPShape

end NeuralNetwork

end

end
