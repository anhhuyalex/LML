/-
Copyright (c) 2027 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import TauCeti.Combinatorics.SetFamily.VCDimSet
public import TauCeti.Geometry.Neuromanifold.MLP.Parameters
import LeanMachineLearning.ForMathlib.Analysis.MvPolynomial.SignPatternCount
import LeanMachineLearning.ForMathlib.Combinatorics.VCDimComposition
import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.Algebra.MvPolynomial.Degrees

/-!
# The VC dimension of networks with piecewise polynomial activations

Consider a multilayer perceptron with `p` parameters and `L` layers, whose activations are
polynomials of degree at most `r` on each of the half-lines `t < 0` and `0 ≤ t`. An example is the
ReLU `max t 0`, with `r = 1`. The activation pattern on a sample consists of the signs of the inputs
of all neurons for all points of the sample. For a fixed pattern in the first layers, the input of a
neuron of the next layer is a polynomial in the parameters. So the number of sign patterns of
polynomials bounds the number of activation patterns, one layer after the other.

For the ReLU the input of a neuron in the layer `i` is a polynomial of degree `i` in the parameters.
There are at most `(n * w * L + 2) ^ (p * L)` activation patterns on a sample of size `n`, where
`w` is the largest width. It follows that the VC dimension is at most `6 * (p L) * log (p L)`.

## Main results

* `NeuralNetwork.encard_range_activationPattern_le`: the number of activation patterns.
* `NeuralNetwork.vcDimSet_setOf_nonneg_realize_le`: the VC dimension for activations which are
  affine on both half-lines.
* `NeuralNetwork.vcDimSet_setOf_nonneg_realize_relu_le`: the case of the ReLU.

## References

* M. Telgarsky, *Deep learning theory lecture notes* (2021), Theorem 17.4.
* P. L. Bartlett, N. Harvey, C. Liaw and A. Mehrabian, *Nearly-tight VC-dimension and
  pseudodimension bounds for piecewise linear neural networks*, Journal of Machine Learning Research
  20 (2019), Theorem 6.
-/

public section

open Finset Matrix MvPolynomial Set TauCeti TauCeti.Neuromanifold

namespace NeuralNetwork

variable {L : ℕ} {κ : Type*} (A : MLPSpec ℝ L) (x : κ → Fin (A.width 0) → ℝ)

/-- The neurons of the layer `i` and points of the sample for which the input of the neuron is
nonnegative. -/
private def signSet (i : Fin L) (v : A.ParameterIndex → ℝ) : Set (κ × Fin (A.width i.succ)) :=
  {k | 0 ≤ ((A.parameterEquiv v i).1 *ᵥ A.evalPrefix (A.parameterEquiv v) (x k.1) i.castSucc) k.2 +
    (A.parameterEquiv v i).2 k.2}

/-- The polynomial for the input of a neuron, if the outputs of the previous layer are given by the
polynomials `Q`. -/
private noncomputable def inputPolynomial (i : Fin L)
    (Q : Fin (A.width i.castSucc) → MvPolynomial A.ParameterIndex ℝ) (o : Fin (A.width i.succ)) :
    MvPolynomial A.ParameterIndex ℝ :=
  ∑ a, X ⟨i, .inl (o, a)⟩ * Q a + X ⟨i, .inr o⟩

private theorem totalDegree_inputPolynomial_le {i : Fin L}
    {Q : Fin (A.width i.castSucc) → MvPolynomial A.ParameterIndex ℝ} {D : ℕ}
    (hQ : ∀ a, (Q a).totalDegree ≤ D) (o : Fin (A.width i.succ)) :
    (inputPolynomial A i Q o).totalDegree ≤ D + 1 := by
  refine (totalDegree_add _ _).trans (max_le (totalDegree_finsetSum_le fun a _ ↦ ?_) ?_)
  · refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_X, add_comm]
    exact Nat.add_le_add_right (hQ a) 1
  · rw [totalDegree_X]
    omega

private theorem eval_inputPolynomial {i : Fin L}
    {Q : Fin (A.width i.castSucc) → MvPolynomial A.ParameterIndex ℝ} {v : A.ParameterIndex → ℝ}
    {h : Fin (A.width i.castSucc) → ℝ} (hQ : ∀ a, eval v (Q a) = h a) (o : Fin (A.width i.succ)) :
    eval v (inputPolynomial A i Q o) =
      ((A.parameterEquiv v i).1 *ᵥ h) o + (A.parameterEquiv v i).2 o := by
  simp [inputPolynomial, hQ, Matrix.mulVec, dotProduct]

variable {A} {r : ℕ}

/-- For a fixed pattern in the layers before `i`, the outputs of the layer `i` are polynomials in
the parameters. -/
private theorem exists_polynomial_evalPrefix
    (hA : ∀ j, ∃ P Q : Polynomial ℝ, P.natDegree ≤ r ∧ Q.natDegree ≤ r ∧
      ∀ t, A.activation j t = if 0 ≤ t then P.eval t else Q.eval t)
    (v₀ : A.ParameterIndex → ℝ) (i : Fin (L + 1)) (hi : i.val < L) :
    ∃ Q : κ → Fin (A.width i) → MvPolynomial A.ParameterIndex ℝ,
      (∀ k o, (Q k o).totalDegree ≤ ∑ j ∈ Finset.range i, r ^ (j + 1)) ∧
      ∀ v, (∀ j : Fin L, j.castSucc < i → signSet A x j v = signSet A x j v₀) →
        ∀ k o, eval v (Q k o) = A.evalPrefix (A.parameterEquiv v) (x k) i o := by
  classical
  induction i using Fin.induction with
  | zero => exact ⟨fun k o ↦ C (x k o), by simp, by simp⟩
  | succ i ih =>
    obtain ⟨Q, hQdeg, hQ⟩ := ih (by simp)
    have hi' : i.val + 1 < L := by simpa using hi
    obtain ⟨P₁, P₂, hP₁, hP₂, hP⟩ := hA ⟨i.val, by omega⟩
    refine ⟨fun k o ↦ Polynomial.aeval (inputPolynomial A i (Q k) o)
      (if (k, o) ∈ signSet A x i v₀ then P₁ else P₂), fun k o ↦ ?_, fun v hv k o ↦ ?_⟩
    · refine (_root_.MvPolynomial.totalDegree_polynomial_aeval_le _ _).trans ?_
      have hdeg : (if (k, o) ∈ signSet A x i v₀ then P₁ else P₂).natDegree ≤ r := by
        split_ifs <;> assumption
      refine (Nat.mul_le_mul hdeg (totalDegree_inputPolynomial_le A (hQdeg k) o)).trans_eq ?_
      rw [Fin.val_succ, Finset.sum_range_succ', Fin.val_castSucc, mul_add, Finset.mul_sum]
      simp only [pow_succ', pow_zero]
    · have hprefix := hQ v (fun j hj ↦ hv j (hj.trans i.castSucc_lt_succ)) k
      have hinput := eval_inputPolynomial A hprefix o
      have hmem : (k, o) ∈ signSet A x i v₀ ↔ 0 ≤ eval v (inputPolynomial A i (Q k) o) := by
        rw [← hv i i.castSucc_lt_succ, hinput]
        rfl
      have heval (P : Polynomial ℝ) (q : MvPolynomial A.ParameterIndex ℝ) :
          eval v (Polynomial.aeval q P) = P.eval (eval v q) := by
        simpa [MvPolynomial.coe_aeval_eq_eval, Polynomial.coe_aeval_eq_eval] using
          (Polynomial.aeval_algHom_apply (MvPolynomial.aeval v) q P).symm
      rw [heval, A.evalPrefix_succ]
      beta_reduce
      rw [A.layerActivation_of_lt i hi', hP, ← hinput]
      by_cases h : (k, o) ∈ signSet A x i v₀
      · rw [ite_eq_left h, ite_eq_left (hmem.1 h)]
      · rw [ite_eq_right h, ite_eq_right fun h' ↦ h (hmem.2 h')]

/-- **The number of activation patterns.** Let the activation of each hidden layer be given by two
polynomials of degree at most `r` on the half-lines `0 ≤ t` and `t < 0`. Consider the signs of the
inputs of all neurons, also of the output neurons, for a sample of `n` points. For all parameters
together there are at most `∏ i, (n * w i * (1 + r + ⋯ + r ^ i) + 2) ^ p` patterns, where `p` is the
number of parameters and `w i` is the width of the layer after the `i`-th affine map, for
`i = 0, …, L - 1`. -/
theorem encard_range_activationPattern_le [Fintype κ]
    (hA : ∀ j, ∃ P Q : Polynomial ℝ, P.natDegree ≤ r ∧ Q.natDegree ≤ r ∧
      ∀ t, A.activation j t = if 0 ≤ t then P.eval t else Q.eval t) :
    (range fun (θ : A.Parameters) (i : Fin L) ↦ {k : κ × Fin (A.width i.succ) |
      0 ≤ ((θ i).1 *ᵥ A.evalPrefix θ (x k.1) i.castSucc) k.2 + (θ i).2 k.2}).encard ≤
      ((∏ i : Fin L, (Fintype.card κ * A.width i.succ * ∑ j ∈ Finset.range (i + 1), r ^ j + 2) ^
        Fintype.card A.ParameterIndex : ℕ) : ℕ∞) := by
  rw [← A.parameterEquiv.surjective.range_comp]
  refine encard_range_pi_le_prod (z := signSet A x) fun i v₀ ↦ ?_
  obtain ⟨Q, hQdeg, hQ⟩ := exists_polynomial_evalPrefix x hA v₀ i.castSucc i.isLt
  have hdeg (k : κ × Fin (A.width i.succ)) :
      (inputPolynomial A i (Q k.1) k.2).totalDegree ≤ ∑ j ∈ Finset.range (i + 1), r ^ j := by
    refine (totalDegree_inputPolynomial_le A (hQdeg k.1) k.2).trans_eq ?_
    rw [Finset.sum_range_succ', Fin.val_castSucc, pow_zero]
  have hcount := encard_range_setOf_nonneg_eval_le hdeg
  rw [Fintype.card_prod, Fintype.card_fin] at hcount
  refine (encard_le_encard ?_).trans hcount
  rintro _ ⟨v, hv, rfl⟩
  refine ⟨v, Set.ext fun k ↦ ?_⟩
  have hprefix := hQ v (fun j hj ↦ hv j (Fin.castSucc_lt_castSucc_iff.1 hj)) k.1
  have h := eval_inputPolynomial A hprefix k.2
  simp only [mem_ofPred_eq, signSet, h]

/-- An exponential function with the base two grows faster than the number of activation patterns.
-/
private theorem mul_add_two_pow_lt_two_pow {q a n : ℕ} (hq : 0 < q) (hqa : q ≤ a) (ha : 3 ≤ a)
    (hn : 6 * q * Real.log a < n) : (n * a + 2) ^ q < 2 ^ n := by
  have hq₀ : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hqa₀ : (q : ℝ) ≤ a := by exact_mod_cast hqa
  have ha₀ : (3 : ℝ) ≤ a := by exact_mod_cast ha
  have hlog2 := Real.log_two_gt_d9
  have hlog2' := Real.log_two_lt_d9
  have hloga : 1 < Real.log a :=
    (Real.lt_log_iff_exp_lt (by linarith)).2 (by linarith [Real.exp_one_lt_d9])
  have hlogq : Real.log q ≤ Real.log a := Real.log_le_log (by linarith) hqa₀
  have hlogc : Real.log (4 * q * a) = 2 * Real.log 2 + Real.log q + Real.log a := by
    have h4 : (4 : ℝ) * q * a = 2 ^ 2 * q * a := by norm_num
    rw [h4, Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by norm_num) (by positivity), Real.log_pow, Nat.cast_ofNat]
  have h1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (n * a + 2) / (4 * q * a) by positivity)
  rw [Real.log_div (by positivity) (by positivity), hlogc] at h1
  have h2 : q * ((n * a + 2) / (4 * q * a)) = (n : ℝ) / 4 + 1 / (2 * a) := by
    field_simp
    ring
  have h3 : 1 / (2 * (a : ℝ)) ≤ 1 / 6 := by
    gcongr
    linarith
  have h4 : q * Real.log (n * a + 2) ≤
      q * ((n * a + 2) / (4 * q * a)) + q * (2 * Real.log 2 + 2 * Real.log a - 1) := by
    rw [← mul_add]
    gcongr
    linarith
  have h5 : (q : ℝ) ≤ q * Real.log a := le_mul_of_one_le_right (by linarith) hloga.le
  have h6 : q * (2 * Real.log 2 + 2 * Real.log a - 1) ≤ 2 * (q * Real.log a) + 0.3863 * q := by
    nlinarith
  have h7 : (n : ℝ) * 0.6931 ≤ n * Real.log 2 := by
    gcongr
    linarith
  have h8 : q * Real.log (n * a + 2) < n * Real.log 2 := by linarith
  have h9 : ((n * a + 2 : ℝ)) ^ q < 2 ^ n := by
    rw [← Real.log_lt_log_iff (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    exact h8
  exact_mod_cast h9

/-- The width of a layer after the input is at most the number of parameters, because of the
biases. -/
private theorem width_succ_le_card_parameterIndex (A : MLPSpec ℝ L) (i : Fin L) :
    A.width i.succ ≤ Fintype.card A.ParameterIndex := by
  have h := Fintype.card_le_of_injective
    (fun o : Fin (A.width i.succ) ↦ (⟨i, .inr o⟩ : A.ParameterIndex)) fun o o' h ↦ by simpa using h
  rwa [Fintype.card_fin] at h

/-- **The VC dimension of networks with piecewise polynomial activations.** Consider a multilayer
perceptron with `L + 1` affine maps and `p` parameters, where `3 ≤ p * (L + 1)`. Let the activation
of each hidden layer be given by two polynomials of degree at most `r` on the half-lines `0 ≤ t` and
`t < 0`, where `1 ≤ r`. Then the sets on which an output of the network is nonnegative have VC
dimension at most `6 * (p * (L + 1)) * log (p * (L + 1) * r ^ L)`. -/
theorem vcDimSet_setOf_nonneg_realize_le {A : MLPSpec ℝ (L + 1)} (hr : 1 ≤ r)
    (hA : ∀ j, ∃ P Q : Polynomial ℝ, P.natDegree ≤ r ∧ Q.natDegree ≤ r ∧
      ∀ t, A.activation j t = if 0 ≤ t then P.eval t else Q.eval t)
    (hp : 3 ≤ Fintype.card A.ParameterIndex * (L + 1)) (o : Fin (A.width (Fin.last (L + 1)))) :
    (range fun θ : A.Parameters ↦ {x | 0 ≤ A.realize θ x o}).vcDimSet ≤
      ⌊6 * (Fintype.card A.ParameterIndex * (L + 1) : ℕ) *
        Real.log (Fintype.card A.ParameterIndex * (L + 1) * r ^ L : ℕ)⌋₊ := by
  generalize hpdef : Fintype.card A.ParameterIndex = p at hp ⊢
  generalize hd : ⌊6 * (p * (L + 1) : ℕ) * Real.log (p * (L + 1) * r ^ L : ℕ)⌋₊ = d
  refine vcDimSet_le_of_encard_lt fun z _ ↦ ?_
  have himage : (fun B : Set (Fin (A.width 0) → ℝ) ↦ z ⁻¹' B) ''
      (range fun θ : A.Parameters ↦ {x | 0 ≤ A.realize θ x o}) =
      (fun a : ∀ i : Fin (L + 1), Set (Fin (d + 1) × Fin (A.width i.succ)) ↦
        {k | (k, o) ∈ a (Fin.last L)}) ''
      range fun (θ : A.Parameters) (i : Fin (L + 1)) ↦ {k | 0 ≤
        ((θ i).1 *ᵥ A.evalPrefix θ (z k.1) i.castSucc) k.2 + (θ i).2 k.2} := by
    rw [← range_comp, ← range_comp]
    refine congrArg Set.range (funext fun θ ↦ Set.ext fun k ↦ ?_)
    simp only [Function.comp_apply, Set.mem_preimage, mem_ofPred_eq, A.realize_succ]
    rfl
  rw [himage]
  refine (encard_image_le _ _).trans_lt ((encard_range_activationPattern_le z hA).trans_lt ?_)
  rw [hpdef]
  have hsum (i : Fin (L + 1)) : ∑ j ∈ Finset.range (i + 1), r ^ j ≤ (L + 1) * r ^ L := by
    refine (Finset.sum_le_card_nsmul _ _ (r ^ L) fun j hj ↦ ?_).trans ?_
    · exact Nat.pow_le_pow_right hr (by have := Finset.mem_range.1 hj; omega)
    · rw [Finset.card_range, smul_eq_mul]
      exact Nat.mul_le_mul_right _ i.isLt
  have hcount : ∏ i : Fin (L + 1), (Fintype.card (Fin (d + 1)) * A.width i.succ *
      ∑ j ∈ Finset.range (i + 1), r ^ j + 2) ^ p ≤
      ((d + 1) * (p * (L + 1) * r ^ L) + 2) ^ (p * (L + 1)) := by
    refine (Finset.prod_le_pow_card _ _ (((d + 1) * (p * (L + 1) * r ^ L) + 2) ^ p)
      fun i _ ↦ ?_).trans_eq (by rw [Finset.card_univ, Fintype.card_fin, pow_mul])
    rw [Fintype.card_fin, mul_assoc, mul_assoc p]
    gcongr
    · exact (width_succ_le_card_parameterIndex A i).trans_eq hpdef
    · exact hsum i
  have hle : p * (L + 1) ≤ p * (L + 1) * r ^ L := Nat.le_mul_of_pos_right _ (by positivity)
  have hlt := mul_add_two_pow_lt_two_pow (n := d + 1) (by omega) hle (hp.trans hle)
    (by rw [← hd]; exact_mod_cast Nat.lt_floor_add_one _)
  exact_mod_cast hcount.trans_lt hlt

/-- **The VC dimension of ReLU networks.** Consider a ReLU network with `L + 1` affine maps and `p`
parameters, where `3 ≤ p * (L + 1)`. The sets on which an output of the network is nonnegative have
VC dimension at most `6 * (p * (L + 1)) * log (p * (L + 1))`. -/
theorem vcDimSet_setOf_nonneg_realize_relu_le {A : MLPSpec ℝ (L + 1)}
    (hA : ∀ j t, A.activation j t = max t 0)
    (hp : 3 ≤ Fintype.card A.ParameterIndex * (L + 1)) (o : Fin (A.width (Fin.last (L + 1)))) :
    (range fun θ : A.Parameters ↦ {x | 0 ≤ A.realize θ x o}).vcDimSet ≤
      ⌊6 * (Fintype.card A.ParameterIndex * (L + 1) : ℕ) *
        Real.log (Fintype.card A.ParameterIndex * (L + 1) : ℕ)⌋₊ := by
  have h := vcDimSet_setOf_nonneg_realize_le le_rfl (fun j ↦ ⟨Polynomial.X, 0,
    Polynomial.natDegree_X_le, by simp, fun t ↦ ?_⟩) hp o
  · simpa only [one_pow, mul_one] using h
  · rw [hA, Polynomial.eval_X, Polynomial.eval_zero]
    split_ifs with ht
    · exact max_eq_left ht
    · exact max_eq_right (not_le.1 ht).le

end NeuralNetwork
