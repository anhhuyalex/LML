/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.ComplexProdOneAdd
public import LeanMachineLearning.Optimization.Renormalization.DeepLinear.Asymptotics
public import LeanMachineLearning.Optimization.Renormalization.DeepLinear.BatchCovariance
public import LeanMachineLearning.Optimization.Renormalization.DeepLinear.Fluctuations

/-!
# Moments of deep linear networks when the depth and the width grow

For `h` hidden layers of equal width `w` and no biases, the joint moment of order `2 k` of the
output is a sum over pairings, times `K ^ k`, times `c ^ h`, where `K` is the variance at infinite
width and `c = ∏ s < k, (1 + 2 s / w)`. If `w → ∞` and `h / w → r`, then `c ^ h` tends to
`exp (k (k - 1) r)`. The case `r = 0` contains every fixed depth. At a fixed width the moments of
order at least four diverge with the depth, also when `K` is constant.

The covariance with constant hyperparameters has three phases: it converges for `C_W < 1`, grows
linearly for `C_W = 1` and diverges for `C_W > 1`.

## Main results

* `NeuralNetwork.tendsto_prod_widthMomentFactor`: the limit of the product of the width factors when
  the widths `n` tend to infinity with `∑ 1 / n → r`.
* `NeuralNetwork.tendsto_thirdCumulant_layerVariance`: the limit of the third cumulant of the
  random variance.
* `NeuralNetwork.MLPShape.tendsto_integral_prod_eval_linear_even`: the limit of the joint moments.
* `NeuralNetwork.MLPShape.tendsto_jointCumulant_four_eval_linear`: the limit of the fourth cumulant.
* `NeuralNetwork.MLPShape.tendsto_covariance_eval_linear_of_lt_one`,
  `NeuralNetwork.MLPShape.covariance_eval_linear_of_weightVariance_eq_one` and
  `NeuralNetwork.MLPShape.tendsto_abs_covariance_eval_linear_of_one_lt`: the three phases.
* `NeuralNetwork.MLPShape.tendsto_integral_prod_eval_linear_depth_atTop`: divergence of the moments
  with the depth.
* `NeuralNetwork.MLPShape.tendsto_integral_eval_linear_pow_width_and_depth`: the limits of width and
  depth do not commute.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal Topology

namespace NeuralNetwork

variable {I : Type*} {l : Filter I}

/-- The width factor tends to one as the width grows. -/
theorem tendsto_widthMomentFactor_atTop (k : ℕ) :
    Tendsto (widthMomentFactor k) atTop (𝓝 1) := by
  have h (s : ℕ) : Tendsto (fun n : ℕ => 1 + 2 * s / (n : ℝ)) atTop (𝓝 1) := by
    simpa using (tendsto_const_div_atTop_nhds_zero_nat (2 * s : ℝ)).const_add 1
  simpa only [← widthMomentFactor_def, Finset.prod_const_one] using
    tendsto_finsetProd (Finset.range k) fun s _ => h s

/-- For moments of order at least four, the width factor is strictly larger than one. -/
theorem one_lt_widthMomentFactor {k n : ℕ} (hk : 2 ≤ k) (hn : 0 < n) :
    1 < widthMomentFactor k n := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  induction k, hk using Nat.le_induction with
  | base =>
    rw [widthMomentFactor_two]
    linarith [div_pos two_pos hn']
  | succ k _ ih =>
    rw [widthMomentFactor_def, Finset.prod_range_succ, ← widthMomentFactor_def]
    exact one_lt_mul_of_lt_of_le ih (le_add_of_nonneg_right (by positivity))

/-- The first-order coefficient of the width factor. -/
theorem tendsto_mul_widthMomentFactor_sub_one (k : ℕ) :
    Tendsto (fun n : ℕ => (n : ℝ) * (widthMomentFactor k n - 1)) atTop
      (𝓝 ((k : ℝ) * (k - 1 : ℕ))) := by
  have hrem : Tendsto (fun n : ℕ => (n : ℝ) * (widthMomentFactor k n -
      (1 + ((k : ℝ) * (k - 1 : ℕ)) / (n : ℝ)))) atTop (𝓝 0) := by
    have h := (Asymptotics.isBigO_refl (fun n : ℕ => (n : ℝ)) atTop).mul
      (widthMomentFactor_sub_linear_isBigO k)
    refine h.trans_tendsto (tendsto_inv_atTop_nhds_zero_nat.congr' ?_)
    filter_upwards [eventually_ne_atTop 0] with n hn
    have : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn
    field_simp
  refine (zero_add ((k : ℝ) * (k - 1 : ℕ)) ▸ hrem.add_const _).congr' ?_
  filter_upwards [eventually_ne_atTop 0] with n hn
  have : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn
  field_simp
  ring

/-- If the entries of the lists `L i` tend to infinity uniformly and the sums of their inverses
converge to `r`, then `∏ (1 + c / n)` over the entries `n` converges to `exp (c r)`. -/
theorem tendsto_prod_one_add_div_of_tendsto_sum_inv {L : I → List ℕ} {r : ℝ} (c : ℝ)
    (hL : ∀ N, ∀ᶠ i in l, ∀ n ∈ L i, N ≤ n)
    (hr : Tendsto (fun i => ((L i).map fun n : ℕ => (n : ℝ)⁻¹).sum) l (𝓝 r)) :
    Tendsto (fun i => ((L i).map fun n : ℕ => 1 + c / (n : ℝ)).prod) l (𝓝 (Real.exp (c * r))) := by
  have hr' : Tendsto (fun i => ∑ j : Fin (L i).length, ((L i)[j.val] : ℝ)⁻¹) l (𝓝 r) :=
    hr.congr fun i => (Fin.sum_univ_fun_getElem (L i) fun n : ℕ => (n : ℝ)⁻¹).symm
  have hsq : Tendsto (fun i => ∑ j : Fin (L i).length, ((L i)[j.val] : ℝ)⁻¹ ^ 2) l (𝓝 0) := by
    refine tendsto_order.2 ⟨fun a ha => Eventually.of_forall fun i => ha.trans_le (by positivity),
      fun a ha => ?_⟩
    have hN : Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * (r + 1)) atTop (𝓝 0) := by
      simpa using tendsto_inv_atTop_nhds_zero_nat.mul_const (r + 1)
    obtain ⟨N, haN, hN0⟩ := ((hN.eventually_lt_const ha).and (eventually_gt_atTop 0)).exists
    filter_upwards [hL N, hr'.eventually_lt_const (lt_add_one r)] with i hi hri
    calc ∑ j : Fin (L i).length, ((L i)[j.val] : ℝ)⁻¹ ^ 2
        ≤ ∑ j : Fin (L i).length, (N : ℝ)⁻¹ * ((L i)[j.val] : ℝ)⁻¹ := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [sq]
          have : (N : ℝ) ≤ (L i)[j.val] := Nat.cast_le.2 (hi _ (List.getElem_mem _))
          gcongr
      _ ≤ (N : ℝ)⁻¹ * (r + 1) := by
          rw [← Finset.mul_sum]
          gcongr
      _ < a := haN
  have h := Complex.tendsto_prod_one_add_exp (L := ((c * r : ℝ) : ℂ))
    (z := fun i (j : Fin (L i).length) => ((c * ((L i)[j.val] : ℝ)⁻¹ : ℝ) : ℂ))
    (by simpa only [← Complex.ofReal_sum, ← Finset.mul_sum, Function.comp_def] using
      (Complex.continuous_ofReal.tendsto _).comp (hr'.const_mul c))
    (by simpa only [Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow, ← Finset.mul_sum,
      mul_zero] using hsq.const_mul (c ^ 2))
  refine ((Complex.continuous_re.tendsto _).comp h).congr' (Eventually.of_forall fun i => ?_)
    |>.trans (by rw [← Complex.ofReal_exp, Complex.ofReal_re])
  simp only [Function.comp_apply, ← Complex.ofReal_one, ← Complex.ofReal_add, ← Complex.ofReal_prod,
    Complex.ofReal_re, ← div_eq_mul_inv]
  exact Fin.prod_univ_fun_getElem (L i) fun n : ℕ => 1 + c / (n : ℝ)

/-- **The joint limit of depth and width.** If the hidden widths `n` tend to infinity uniformly and
`∑ 1 / n → r`, then the product of the width factors tends to `exp (k (k - 1) r)`. -/
theorem tendsto_prod_widthMomentFactor (k : ℕ) {L : I → List ℕ} {r : ℝ}
    (hL : ∀ N, ∀ᶠ i in l, ∀ n ∈ L i, N ≤ n)
    (hr : Tendsto (fun i => ((L i).map fun n : ℕ => (n : ℝ)⁻¹).sum) l (𝓝 r)) :
    Tendsto (fun i => ((L i).map (widthMomentFactor k)).prod) l
      (𝓝 (Real.exp ((k : ℝ) * (k - 1 : ℕ) * r))) := by
  have h := tendsto_finsetProd (Finset.range k) fun s _ =>
    tendsto_prod_one_add_div_of_tendsto_sum_inv (2 * s) hL hr
  have hsum : ∑ s ∈ Finset.range k, 2 * (s : ℝ) = (k : ℝ) * (k - 1 : ℕ) := by
    rw [← Finset.mul_sum, mul_comm]
    rw [← Nat.cast_sum, ← Nat.cast_ofNat, ← Nat.cast_mul, Finset.sum_range_id_mul_two, Nat.cast_mul]
  rw [← Real.exp_sum, ← Finset.sum_mul, hsum] at h
  refine h.congr fun i => ?_
  induction L i with
  | nil => simp
  | cons n L ih => simp [Finset.prod_mul_distrib, ih, widthMomentFactor_def]

/-- Hidden layers of equal width: if the width `w` tends to infinity and the number `h` of hidden
layers satisfies `h / w → r`, then the product of the width factors tends to
`exp (k (k - 1) r)`. -/
theorem tendsto_widthMomentFactor_pow (k : ℕ) {h w : I → ℕ} {r : ℝ} (hw : Tendsto w l atTop)
    (hr : Tendsto (fun i => (h i : ℝ) / w i) l (𝓝 r)) :
    Tendsto (fun i => widthMomentFactor k (w i) ^ h i) l
      (𝓝 (Real.exp ((k : ℝ) * (k - 1 : ℕ) * r))) := by
  simpa using tendsto_prod_widthMomentFactor k (L := fun i => List.replicate (h i) (w i))
    (fun N => (hw.eventually_ge_atTop N).mono fun i hi n hn => by
      rwa [List.eq_of_mem_replicate hn]) (by simpa [div_eq_mul_inv] using hr)

/-- The third cumulant of the random variance in the joint limit of depth and width, for `h i`
hidden layers of widths `w i 0, w i 1, …`. -/
theorem tendsto_thirdCumulant_layerVariance {h : I → ℕ} {w : I → ℕ → ℕ} {r v : ℝ}
    (hw : ∀ N, ∀ᶠ i in l, ∀ j < h i, N ≤ w i j)
    (hr : Tendsto (fun i => ∑ j ∈ Finset.range (h i), (w i j : ℝ)⁻¹) l (𝓝 r))
    (p : I → ℕ → InitHyperparams) (q : I → ℝ) (hp : ∀ i, ∀ j ≤ h i, (p i j).biasVariance = 0)
    (hv : Tendsto (fun i => (∏ j ∈ Finset.range (h i + 1), ((p i j).weightVariance : ℝ)) * q i) l
      (𝓝 v)) :
    Tendsto (fun i => ∫ ρ, layerVariance (p i) (q i) ρ (h i) ^ 3 ∂layerFactorLaw (w i) -
        3 * (∫ ρ, layerVariance (p i) (q i) ρ (h i) ^ 2 ∂layerFactorLaw (w i)) *
          ∫ ρ, layerVariance (p i) (q i) ρ (h i) ∂layerFactorLaw (w i) +
        2 * (∫ ρ, layerVariance (p i) (q i) ρ (h i) ∂layerFactorLaw (w i)) ^ 3) l
      (𝓝 ((Real.exp (6 * r) - 3 * Real.exp (2 * r) + 2) * v ^ 3)) := by
  have hL (N : ℕ) : ∀ᶠ i in l, ∀ n ∈ (List.range (h i)).map (w i), N ≤ n := by
    filter_upwards [hw N] with i hi n hn
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hn
    exact hi j (List.mem_range.1 hj)
  have hprod (f : ℕ → ℝ) (i : I) : (((List.range (h i)).map (w i)).map f).prod =
      ∏ j ∈ Finset.range (h i), f (w i j) := by
    induction h i with
    | zero => simp
    | succ k ih => simp [List.range_succ, Finset.prod_range_succ, ← ih]
  have hr' : Tendsto (fun i => (((List.range (h i)).map (w i)).map fun n : ℕ => (n : ℝ)⁻¹).sum) l
      (𝓝 r) := hr.congr fun i => by
    induction h i with
    | zero => simp
    | succ k ih => simp [List.range_succ, Finset.sum_range_succ, ih]
  have h2 := tendsto_prod_one_add_div_of_tendsto_sum_inv 2 hL hr'
  have h4 := tendsto_prod_one_add_div_of_tendsto_sum_inv 4 hL hr'
  simp only [hprod] at h2 h4
  have h6 := h2.mul h4
  rw [← Real.exp_add, ← add_mul] at h6
  norm_num at h6
  refine (((h6.sub (h2.const_mul 3)).add_const 2).mul (hv.pow 3)).congr' ?_
  filter_upwards [hw 1] with i hi
  rw [thirdCumulant_layerVariance (w i) (p i) (q i) (h i) (hp i) hi, Finset.prod_mul_distrib]

namespace MLPShape

variable {m : I → ℕ} {n : ℕ} (S : ∀ i, MLPShape (m i) n) (p : I → ℕ → InitHyperparams)
  (x : ∀ i, Fin (m i) → ℝ) {r v : ℝ}
  (hp : ∀ i, ∀ j < (S i).depth, (p i j).biasVariance = 0)
  (hS : ∀ N, ∀ᶠ i in l, ∀ k ∈ (S i).hiddenWidths, N ≤ k)
  (hr : Tendsto (fun i => ((S i).hiddenWidths.map fun k : ℕ => (k : ℝ)⁻¹).sum) l (𝓝 r))
  (hv : Tendsto (fun i => (∏ j ∈ Finset.range (S i).depth, ((p i j).weightVariance : ℝ)) *
    ((∑ j, x i j ^ 2) / m i)) l (𝓝 v))

include hp hS hr hv

/-- **The joint moments in the joint limit of depth and width.** The hidden widths `k` tend to
infinity with `∑ 1 / k → r`, and the variance at infinite width converges to `v`. For `r = 0` the
limit is the moment of independent Gaussian variables of variance `v`. -/
theorem tendsto_integral_prod_eval_linear_even {k : ℕ} (a : Fin (2 * k) → Fin n) :
    Tendsto (fun i => ∫ θ, ∏ s, (S i).eval id θ (x i) (a s)
        ∂(S i).gaussianInit ((S i).layerwiseHyperparams (p i))) l
      (𝓝 (pairingTensor a * (v ^ k * Real.exp ((k : ℝ) * (k - 1 : ℕ) * r)))) := by
  refine (((hv.pow k).mul (tendsto_prod_widthMomentFactor k hS hr)).const_mul _).congr' ?_
  filter_upwards [hS 1] with i hi
  exact ((S i).integral_prod_eval_linear_even_of_biasVariance_eq_zero (p i) (x i) (hp i) hi a).symm

/-- **The joint fourth cumulant in the joint limit of depth and width.** It vanishes in the limit if
and only if `r = 0` or `v = 0` or the pairing sum is zero. -/
theorem tendsto_jointCumulant_four_eval_linear (a : Fin 4 → Fin n) :
    Tendsto (fun i => Renormalization.jointCumulant
        ((S i).gaussianInit ((S i).layerwiseHyperparams (p i)))
        (fun s θ => (S i).eval id θ (x i) (a s))) l
      (𝓝 (pairingTensor (m := 2) a * ((Real.exp (2 * r) - 1) * v ^ 2))) := by
  refine ((((tendsto_prod_one_add_div_of_tendsto_sum_inv 2 hS hr).sub_const 1).mul
    (hv.pow 2)).const_mul _).congr' ?_
  filter_upwards [hS 1] with i hi
  exact ((S i).jointCumulant_four_eval_linear_of_biasVariance_eq_zero (p i) (x i) (hp i) hi a).symm

end MLPShape

/-! ### Depth tending to infinity -/

/-- The covariance recursion with constant hyperparameters, `C_W ≠ 1`. Its fixed point is
`C_b / (1 - C_W)`. -/
theorem layerVariance_const_of_ne_one (q : InitHyperparams) (hq : (q.weightVariance : ℝ) ≠ 1)
    (g : ℝ) (h : ℕ) :
    layerVariance (fun _ => q) g 1 h =
      (q.weightVariance : ℝ) ^ (h + 1) * (g - q.biasVariance / (1 - q.weightVariance)) +
        q.biasVariance / (1 - q.weightVariance) := by
  have hq' : (1 : ℝ) - q.weightVariance ≠ 0 := sub_ne_zero.2 hq.symm
  induction h with
  | zero =>
    rw [layerVariance_zero]
    field_simp
    ring
  | succ h ih =>
    rw [layerVariance_succ, ih, Pi.one_apply]
    field_simp
    ring

/-- The covariance recursion with constant hyperparameters, `C_W = 1`. It grows linearly with the
depth. -/
theorem layerVariance_const_of_eq_one (q : InitHyperparams) (hq : (q.weightVariance : ℝ) = 1)
    (g : ℝ) (h : ℕ) :
    layerVariance (fun _ => q) g 1 h = (h + 1) * q.biasVariance + g := by
  induction h with
  | zero => simp [layerVariance_zero, hq]
  | succ h ih =>
    rw [layerVariance_succ, ih, Pi.one_apply, hq]
    push_cast
    ring

namespace MLPShape

variable {m n : ℕ} (S : I → MLPShape m n) (q : InitHyperparams)

/-- **The ordered phase.** For `C_W < 1` the covariance of two outputs tends to `C_b / (1 - C_W)`
as the depth grows, for every pair of inputs. In particular it tends to zero without biases. -/
theorem tendsto_covariance_eval_linear_of_lt_one (hS : ∀ i, ∀ k ∈ (S i).hiddenWidths, 0 < k)
    (hd : Tendsto (fun i => (S i).depth) l atTop) (hq : (q.weightVariance : ℝ) < 1) {A : Type*}
    (D : A → Fin m → ℝ) (a b : A) (j : Fin n) :
    Tendsto (fun i => cov[fun θ => (S i).eval id θ (D a) j, fun θ => (S i).eval id θ (D b) j;
        (S i).gaussianInit ((S i).layerwiseHyperparams fun _ => q)]) l
      (𝓝 (q.biasVariance / (1 - q.weightVariance))) := by
  have h := (((tendsto_pow_atTop_nhds_zero_of_lt_one q.weightVariance.coe_nonneg hq).comp
    hd).mul_const (normalizedGram D a b - q.biasVariance / (1 - q.weightVariance))).add_const
      ((q.biasVariance : ℝ) / (1 - q.weightVariance))
  rw [zero_mul, zero_add] at h
  refine h.congr fun i => ?_
  rw [(S i).covariance_eval_linear _ (hS i), ite_eq_left rfl, layerVariance_const_of_ne_one q hq.ne,
    Function.comp_apply, (S i).depth_eq_length_hiddenWidths_add_one]

/-- **The critical line `C_W = 1`.** The covariance of two outputs is the normalized Gram matrix of
the inputs plus the depth times the bias variance. -/
theorem covariance_eval_linear_of_weightVariance_eq_one (S : MLPShape m n)
    (hS : ∀ k ∈ S.hiddenWidths, 0 < k) (hq : (q.weightVariance : ℝ) = 1) {A : Type*}
    (D : A → Fin m → ℝ) (a b : A) (j : Fin n) :
    cov[fun θ => S.eval id θ (D a) j, fun θ => S.eval id θ (D b) j;
        S.gaussianInit (S.layerwiseHyperparams fun _ => q)] =
      S.depth * q.biasVariance + normalizedGram D a b := by
  rw [S.covariance_eval_linear _ hS, ite_eq_left rfl, layerVariance_const_of_eq_one q hq,
    S.depth_eq_length_hiddenWidths_add_one]
  push_cast
  rfl

/-- **The unstable phase.** For `C_W > 1` the absolute covariance of two outputs tends to infinity
as the depth grows, unless the Gram entry of the inputs is the fixed point `C_b / (1 - C_W)`. -/
theorem tendsto_abs_covariance_eval_linear_of_one_lt
    (hS : ∀ i, ∀ k ∈ (S i).hiddenWidths, 0 < k) (hd : Tendsto (fun i => (S i).depth) l atTop)
    (hq : 1 < (q.weightVariance : ℝ)) {A : Type*} (D : A → Fin m → ℝ) (a b : A) (j : Fin n)
    (hab : normalizedGram D a b ≠ q.biasVariance / (1 - q.weightVariance)) :
    Tendsto (fun i => |cov[fun θ => (S i).eval id θ (D a) j, fun θ => (S i).eval id θ (D b) j;
        (S i).gaussianInit ((S i).layerwiseHyperparams fun _ => q)]|) l atTop := by
  have h := ((tendsto_pow_atTop_atTop_of_one_lt hq).comp hd).atTop_mul_const
    (abs_pos.2 (sub_ne_zero.2 hab))
  refine tendsto_atTop_mono (fun i => ?_) (tendsto_atTop_add_const_right l
    (-|(q.biasVariance : ℝ) / (1 - q.weightVariance)|) h)
  rw [(S i).covariance_eval_linear _ (hS i), ite_eq_left rfl,
    layerVariance_const_of_ne_one q hq.ne', Function.comp_apply,
    (S i).depth_eq_length_hiddenWidths_add_one]
  have h1 := abs_sub_abs_le_abs_sub ((q.weightVariance : ℝ) ^ ((S i).hiddenWidths.length + 1) *
    (normalizedGram D a b - q.biasVariance / (1 - q.weightVariance)))
      (-((q.biasVariance : ℝ) / (1 - q.weightVariance)))
  rw [abs_mul, abs_pow, NNReal.abs_eq, abs_neg, sub_neg_eq_add] at h1
  exact h1

/-- The even joint moments for `h` hidden layers of equal width `w`, with constant weight variance
and without biases. -/
theorem integral_prod_eval_linear_even_constantHiddenShape (hq : q.biasVariance = 0) {w : ℕ}
    (hw : 0 < w) (h : ℕ) (x : Fin m → ℝ) {k : ℕ} (a : Fin (2 * k) → Fin n) :
    ∫ θ, ∏ s, (constantHiddenShape m n w h).eval id θ x (a s)
        ∂(constantHiddenShape m n w h).gaussianInit
          ((constantHiddenShape m n w h).layerwiseHyperparams fun _ => q) =
      ((q.weightVariance : ℝ) ^ k * widthMomentFactor k w) ^ h *
        (pairingTensor a * ((q.weightVariance : ℝ) * ((∑ i, x i ^ 2) / m)) ^ k) := by
  rw [integral_prod_eval_linear_even_of_biasVariance_eq_zero _ _ x (fun _ _ => hq) fun k hk => by
    rw [hiddenWidths_constantHiddenShape] at hk
    rwa [List.eq_of_mem_replicate hk]]
  simp only [depth_constantHiddenShape, Finset.prod_const, Finset.card_range,
    hiddenWidths_constantHiddenShape, List.map_replicate, List.prod_replicate]
  ring

/-- **Large depth at fixed width.** A joint moment of order `2 k` tends to infinity with the depth
if `C_W ^ k ∏ s < k, (1 + 2 s / w) > 1`. For `k ≥ 2` this contains the critical value `C_W = 1`,
see `NeuralNetwork.one_lt_widthMomentFactor`. -/
theorem tendsto_integral_prod_eval_linear_depth_atTop (hq : q.biasVariance = 0) {w : ℕ}
    (hw : 0 < w) {x : Fin m → ℝ} (hx : 0 < (∑ i, x i ^ 2) / (m : ℝ)) {k : ℕ}
    {a : Fin (2 * k) → Fin n} (ha : 0 < pairingTensor a)
    (hk : 1 < (q.weightVariance : ℝ) ^ k * widthMomentFactor k w) :
    Tendsto (fun h => ∫ θ, ∏ s, (constantHiddenShape m n w h).eval id θ x (a s)
        ∂(constantHiddenShape m n w h).gaussianInit
          ((constantHiddenShape m n w h).layerwiseHyperparams fun _ => q)) atTop atTop := by
  simp only [integral_prod_eval_linear_even_constantHiddenShape q hq hw]
  refine (tendsto_pow_atTop_atTop_of_one_lt hk).atTop_mul_const (mul_pos ha ?_)
  have hne : (q.weightVariance : ℝ) ^ k ≠ 0 := fun h0 => by
    rw [h0, zero_mul] at hk
    exact absurd hk (by norm_num)
  rw [mul_pow]
  exact mul_pos (lt_of_le_of_ne (by positivity) hne.symm) (pow_pos hx k)

/-- A joint moment of order `2 k` tends to zero with the depth if
`C_W ^ k ∏ s < k, (1 + 2 s / w) < 1`. -/
theorem tendsto_integral_prod_eval_linear_depth_zero (hq : q.biasVariance = 0) {w : ℕ}
    (hw : 0 < w) (x : Fin m → ℝ) {k : ℕ} (a : Fin (2 * k) → Fin n)
    (hk : (q.weightVariance : ℝ) ^ k * widthMomentFactor k w < 1) :
    Tendsto (fun h => ∫ θ, ∏ s, (constantHiddenShape m n w h).eval id θ x (a s)
        ∂(constantHiddenShape m n w h).gaussianInit
          ((constantHiddenShape m n w h).layerwiseHyperparams fun _ => q)) atTop (𝓝 0) := by
  simp only [integral_prod_eval_linear_even_constantHiddenShape q hq hw]
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
    (mul_nonneg (pow_nonneg q.weightVariance.coe_nonneg k) (widthMomentFactor_pos _ _).le)
      hk).mul_const (pairingTensor a * ((q.weightVariance : ℝ) * ((∑ i, x i ^ 2) / m)) ^ k)

/-- **The limits of width and depth do not commute.** At `C_W = 1` without biases, the moment of
order `2 k ≥ 4` of an output coordinate tends to its Gaussian value when the width grows at a fixed
depth, and to infinity when the depth grows at a fixed width. -/
theorem tendsto_integral_eval_linear_pow_width_and_depth (hq : q.biasVariance = 0)
    (hq1 : (q.weightVariance : ℝ) = 1) {x : Fin m → ℝ} (hx : 0 < (∑ i, x i ^ 2) / (m : ℝ)) {k : ℕ}
    (hk : 2 ≤ k) (j : Fin n) :
    (∀ h, Tendsto (fun w => ∫ θ, (constantHiddenShape m n w h).eval id θ x j ^ (2 * k)
        ∂(constantHiddenShape m n w h).gaussianInit
          ((constantHiddenShape m n w h).layerwiseHyperparams fun _ => q)) atTop
      (𝓝 ((2 * k - 1).doubleFactorial * ((∑ i, x i ^ 2) / m) ^ k))) ∧
    ∀ w, 0 < w → Tendsto (fun h => ∫ θ, (constantHiddenShape m n w h).eval id θ x j ^ (2 * k)
        ∂(constantHiddenShape m n w h).gaussianInit
          ((constantHiddenShape m n w h).layerwiseHyperparams fun _ => q)) atTop atTop := by
  refine ⟨fun h => ?_, fun w hw => ?_⟩
  · have hlim := (((tendsto_widthMomentFactor_atTop k).pow h).mul_const
      (pairingTensor (fun _ : Fin (2 * k) => j) * ((∑ i, x i ^ 2) / m) ^ k))
    rw [one_pow, one_mul, pairingTensor_const] at hlim
    refine hlim.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with w hw
    have := integral_prod_eval_linear_even_constantHiddenShape q hq hw h x
      fun _ : Fin (2 * k) => j
    simpa [hq1, pairingTensor_const] using this.symm
  · have := tendsto_integral_prod_eval_linear_depth_atTop q hq hw hx
      (a := fun _ : Fin (2 * k) => j) (by rw [pairingTensor_const]; positivity)
      (by simpa [hq1] using one_lt_widthMomentFactor hk hw)
    simpa using this

end MLPShape

end NeuralNetwork

end

end
