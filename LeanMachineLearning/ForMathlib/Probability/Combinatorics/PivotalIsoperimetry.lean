/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Combinatorics.MargulisRusso
import LeanMachineLearning.ForMathlib.Probability.CubeIsoperimetry
import LeanMachineLearning.ForMathlib.Probability.Distributions.SetBernoulli
import LeanMachineLearning.ForMathlib.Probability.Moments.PaleyZygmund
import TauCeti.Probability.Distributions.Gaussian.Cdf
import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Probability.CDF
public import TauCeti.Probability.Distributions.Gaussian.IsoperimetricProfile
public import TauCeti.Probability.Distributions.Gaussian.Quantile

/-!
# Isoperimetric inequalities for families of random sets, and Margulis' theorem

Let `setBer(u, p)` be the law of the random subset `s` of a finite set `u` that contains each
element independently with probability `p`, and let `S` be a family of sets. An element `i` of `s`
is pivotal if exactly one of `s` and `s \ {i}` belongs to `S`. The number of pivotal elements of
`s` measures how exposed `s` is on the boundary of `S`. The inequality of Tillich and Zémor bounds
the mean of its square root from below by the Gaussian isoperimetric function `I = φ ∘ Φ⁻¹` at the
probability of `S`. With Russo's formula this gives sharp thresholds: if each boundary point has at
least `k` pivotal elements, then `Φ⁻¹(ℙ_p(S)) + √(2 k log (1 / p))` is nondecreasing in `p`.

## Main results

* `ProbabilityTheory.gaussianIsoperimetricProfile_setBernoulli_real_le`: the inequality with the
  mean of the square root of the number of pivotal elements.
* `ProbabilityTheory.setBernoulli_real_mul_one_sub_le`: the same with the variance of the indicator
  in place of the Gaussian isoperimetric function.
* `ProbabilityTheory.sq_gaussianIsoperimetricProfile_setBernoulli_real_le`: the inequality between
  the probability of the boundary and the total influence.
* `ProbabilityTheory.four_mul_sq_gaussianIsoperimetricProfile_setBernoulli_real_le`: the
  inequality for fair coins, with the boundary on both sides.
* `IsUpperSet.sqrt_mul_sub_le_quantile_sub_quantile`: the growth of `Φ⁻¹(ℙ_p(S))`.
* `IsUpperSet.sqrt_exp_one_mul_sub_le_quantile_sub_quantile`: the critical window has a width of
  order `1 / √k`.
* `IsUpperSet.setBernoulli_real_le_cdf`, `IsUpperSet.cdf_le_setBernoulli_real`: Margulis' theorem.
* `IsUpperSet.setBernoulli_real_le_cdf_of_sdiff`, `IsUpperSet.cdf_le_setBernoulli_real_of_sdiff`:
  the same for the outer boundary, with `1 - p` in place of `p`.

## References

* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities*, Oxford University Press
  (2013), Corollaries 10.7 and 10.10, Theorem 10.11, Remark 10.3 and Exercise 10.8.
-/

public section

open Finset Function MeasureTheory Set TauCeti.Probability unitInterval

namespace ProbabilityTheory

variable {ι : Type*} {u : Finset ι}

/-- The number of elements of `u` with a property, as a sum. -/
private theorem ncard_eq_sum_ite (A : ι → Prop) [DecidablePred A] :
    ({i | i ∈ u ∧ A i}.ncard : ℝ) = ∑ i : u, if A i then 1 else 0 := by
  have h : {i | i ∈ u ∧ A i} = (u.filter A : Set ι) := by simp
  rw [h, ncard_coe_finset, sum_coe_sort u fun i => if A i then (1 : ℝ) else 0, sum_boole]

variable [Countable ι]

/-- The mean of the number of elements of the random set with a property. -/
private theorem integral_ncard (A : ι → Set (Set ι)) (p : I) :
    ∫ s, ({i | i ∈ u ∧ s ∈ A i}.ncard : ℝ) ∂setBer((u : Set ι), p) =
      ∑ i ∈ u, setBer((u : Set ι), p).real (A i) := by
  classical
  simp only [ncard_eq_sum_ite]
  rw [integral_setBernoulli, integral_finsetSum _ fun i _ => .of_finite,
    ← sum_coe_sort u fun i => setBer((u : Set ι), p).real (A i)]
  refine sum_congr rfl fun i _ => ?_
  rw [setBernoulli_real_eq_integral_pi]
  exact integral_congr_ae (.of_forall fun q => by simp [indicator_apply])

/-- Cauchy–Schwarz for the number of elements of the random set with a property. -/
private theorem sq_integral_sqrt_ncard_le (A : ι → Set (Set ι)) (p : I) :
    (∫ s, √({i | i ∈ u ∧ s ∈ A i}.ncard : ℝ) ∂setBer((u : Set ι), p)) ^ 2 ≤
      setBer((u : Set ι), p).real {s | ∃ i ∈ u, s ∈ A i} *
        ∑ i ∈ u, setBer((u : Set ι), p).real (A i) := by
  rw [← integral_ncard, integral_setBernoulli, integral_setBernoulli,
    setBernoulli_real_eq_integral_pi]
  refine (sq_integral_le_measureReal_ne_zero_mul_integral_sq (.of_discrete)).trans_eq ?_
  simp only [Real.sq_sqrt (Nat.cast_nonneg _)]
  congr 1
  rw [← integral_indicator_one .of_discrete]
  refine integral_congr_ae (.of_forall fun q => ?_)
  have h (s : Set ι) : √({i | i ∈ u ∧ s ∈ A i}.ncard : ℝ) ≠ 0 ↔ ∃ i ∈ u, s ∈ A i := by
    have hfin : {i | i ∈ u ∧ s ∈ A i}.Finite := u.finite_toSet.subset fun i hi => hi.1
    rw [Real.sqrt_ne_zero (Nat.cast_nonneg _), Nat.cast_ne_zero, ← Nat.pos_iff_ne_zero,
      ncard_pos hfin]
    rfl
  simp only [h]
  rfl

/-- For a subset `s` of `u` the elements of `s` with a property are elements of `u`. -/
private theorem integral_comp_ncard (S : Set (Set ι)) (p : I) (g : ℝ → ℝ) :
    ∫ s, g ({i ∈ s | s ∈ pivotalSet S i}.ncard) ∂setBer((u : Set ι), p) =
      ∫ s, g ({i | i ∈ u ∧ s ∈ {t | i ∈ t} ∩ pivotalSet S i}.ncard) ∂setBer((u : Set ι), p) := by
  refine integral_congr_ae (setBernoulli_ae_subset.mono fun s hs => ?_)
  have h : {i ∈ s | s ∈ pivotalSet S i} = {i | i ∈ u ∧ s ∈ {t | i ∈ t} ∩ pivotalSet S i} :=
    Set.ext fun i => ⟨fun hi => ⟨hs hi.1, hi⟩, fun hi => hi.2⟩
  simp only [h]

/-- **The mean number of pivotal elements of the random set** is `p` times the total influence. -/
theorem integral_ncard_mem_pivotalSet (u : Finset ι) (S : Set (Set ι)) (p : I) :
    ∫ s, ({i ∈ s | s ∈ pivotalSet S i}.ncard : ℝ) ∂setBer((u : Set ι), p) =
      p * ∑ i ∈ u, setBer((u : Set ι), p).real (pivotalSet S i) := by
  rw [mul_sum]
  exact (integral_comp_ncard S p id).trans <| (integral_ncard _ p).trans
    (sum_congr rfl fun i hi => setBernoulli_real_mem_inter_pivotalSet hi S p)

/-- From functions of independent bits to families of sets. If `α` vanishes at `0` and `1`, then
only the pivotal elements of the random set contribute to the right-hand side of the inequality for
the indicator function. -/
private theorem apply_setBernoulli_real_le [DecidableEq ι] {α : ℝ → ℝ} (h0 : α 0 = 0)
    (h1 : α 1 = 0) {c : ℝ} (hc : 0 ≤ c) {p : I} (S : Set (Set ι))
    (h : ∀ f : (u → Bool) → ℝ, (∀ x, f x ∈ Icc (0 : ℝ) 1) →
      α (∫ x, f x ∂Measure.pi fun _ => Ber(true, false, p)) ≤
        ∫ x, √(α (f x) ^ 2 + ∑ i, if x i then c * (f x - f (update x i false)) ^ 2 else 0)
          ∂Measure.pi fun _ => Ber(true, false, p)) :
    α (setBer((u : Set ι), p).real S) ≤
      √c * ∫ s, √({i ∈ s | s ∈ pivotalSet S i}.ncard : ℝ) ∂setBer((u : Set ι), p) := by
  classical
  rw [integral_comp_ncard S p Real.sqrt, integral_setBernoulli, setBernoulli_real_eq_integral_pi,
    ← integral_const_mul]
  refine (h _ fun q => ?_).trans_eq (integral_congr_ae (.of_forall fun q => ?_))
  · by_cases h : Subtype.val '' {i | q i = true} ∈ S <;> simp [h]
  · have h2 : α (S.indicator 1 (Subtype.val '' {i | q i = true})) = 0 := by
      by_cases h : Subtype.val '' {i | q i = true} ∈ S <;> simp [h, h0, h1]
    dsimp only
    rw [h2, ← Real.sqrt_mul hc, ncard_eq_sum_ite]
    simp only [mul_sum, zero_pow two_ne_zero, zero_add]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    have hm : (i : ι) ∈ Subtype.val '' {j : u | q j = true} ↔ q i = true :=
      Subtype.val_injective.mem_set_image (a := i)
    rw [image_val_setOfPred_update_false]
    by_cases hq : q i = true
    · have hi : insert (i : ι) (Subtype.val '' {j : u | q j = true}) =
        Subtype.val '' {j : u | q j = true} := insert_eq_of_mem (hm.2 hq)
      simp only [hq, ite_true, mem_inter_iff, Set.mem_ofPred_eq, hm, mem_pivotalSet, hi, true_and]
      by_cases h1 : Subtype.val '' {j : u | q j = true} ∈ S <;>
        by_cases h2 : Subtype.val '' {j : u | q j = true} \ {(i : ι)} ∈ S <;> simp [h1, h2]
    · simp [hm, hq]

/-- **The isoperimetric inequality of Tillich and Zémor** (Boucheron, Lugosi and Massart,
Corollary 10.10, first part): the mean of the square root of the number of pivotal elements of the
random set is at least `I(ℙ_p(S)) / √(2 log (1 / p))`. In the book `S` is increasing; the proof does
not need this. -/
theorem gaussianIsoperimetricProfile_setBernoulli_real_le (u : Finset ι) (S : Set (Set ι))
    (p : I) :
    gaussianIsoperimetricProfile (setBer((u : Set ι), p).real S) ≤
      √(2 * Real.log (1 / p)) *
        ∫ s, √({i ∈ s | s ∈ pivotalSet S i}.ncard : ℝ) ∂setBer((u : Set ι), p) := by
  classical
  refine apply_setBernoulli_real_le gaussianIsoperimetricProfile_zero
    gaussianIsoperimetricProfile_one
    (mul_nonneg two_pos.le (by simpa using Real.log_nonpos p.property.1 p.property.2)) S
    fun f hf => ?_
  simpa only [bernoulliMeasure_real_apply_singleton_left _ (show true ≠ false by decide)] using
    gaussianIsoperimetricProfile_integral_pi_bool_le (fun _ : u => Ber(true, false, p)) hf

/-- **An isoperimetric inequality with the variance of the indicator** (Boucheron, Lugosi and
Massart, Exercise 10.8): the mean of the square root of the number of pivotal elements of the random
set is at least `√((1 + p) / (1 - p)) ℙ_p(S) (1 - ℙ_p(S))`. In the book `S` is increasing; the proof
does not need this. -/
theorem setBernoulli_real_mul_one_sub_le (u : Finset ι) (S : Set (Set ι)) (p : I) :
    setBer((u : Set ι), p).real S * (1 - setBer((u : Set ι), p).real S) ≤
      √((1 - p) / (1 + p)) *
        ∫ s, √({i ∈ s | s ∈ pivotalSet S i}.ncard : ℝ) ∂setBer((u : Set ι), p) := by
  classical
  refine apply_setBernoulli_real_le (α := fun x => x * (1 - x)) (by simp) (by simp)
    (div_nonneg (sub_nonneg.2 p.property.2) (by linarith only [p.property.1])) S fun f hf => ?_
  simpa only [bernoulliMeasure_real_apply_singleton_left _ (show true ≠ false by decide)] using
    mul_one_sub_integral_pi_bool_le (fun _ : u => Ber(true, false, p)) hf

/-- **The boundary and the total influence cannot both be small** (Boucheron, Lugosi and Massart,
Corollary 10.10, second part): the square of `I(ℙ_p(S))` is at most `2 p log (1 / p)` times the
probability that the random set has a pivotal element times the total influence. -/
theorem sq_gaussianIsoperimetricProfile_setBernoulli_real_le (u : Finset ι) (S : Set (Set ι))
    (p : I) :
    gaussianIsoperimetricProfile (setBer((u : Set ι), p).real S) ^ 2 ≤
      2 * p * Real.log (1 / p) * setBer((u : Set ι), p).real {s | ∃ i ∈ s, s ∈ pivotalSet S i} *
        ∑ i ∈ u, setBer((u : Set ι), p).real (pivotalSet S i) := by
  have hL : 0 ≤ 2 * Real.log (1 / (p : ℝ)) :=
    mul_nonneg two_pos.le (by simpa using Real.log_nonpos p.property.1 p.property.2)
  have h := pow_le_pow_left₀ (gaussianIsoperimetricProfile_nonneg _)
    (gaussianIsoperimetricProfile_setBernoulli_real_le u S p) 2
  rw [mul_pow, Real.sq_sqrt hL, integral_comp_ncard S p Real.sqrt] at h
  have h2 := sq_integral_sqrt_ncard_le (u := u) (fun i => {t | i ∈ t} ∩ pivotalSet S i) p
  rw [sum_congr rfl fun i hi => setBernoulli_real_mem_inter_pivotalSet hi S p, ← mul_sum] at h2
  have h3 : setBer((u : Set ι), p).real {s | ∃ i ∈ u, s ∈ {t | i ∈ t} ∩ pivotalSet S i} ≤
      setBer((u : Set ι), p).real {s | ∃ i ∈ s, s ∈ pivotalSet S i} :=
    measureReal_mono fun s ⟨i, _, hi⟩ => ⟨i, hi⟩
  have h4 : 0 ≤ p * ∑ i ∈ u, setBer((u : Set ι), p).real (pivotalSet S i) :=
    mul_nonneg p.property.1 (sum_nonneg fun i _ => measureReal_nonneg)
  calc _ ≤ _ := h
    _ ≤ 2 * Real.log (1 / p) * (setBer((u : Set ι), p).real {s | ∃ i ∈ s, s ∈ pivotalSet S i} *
        (p * ∑ i ∈ u, setBer((u : Set ι), p).real (pivotalSet S i))) :=
      mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_right h3 h4)) hL
    _ = _ := by ring

/-- **The boundary and the total influence for fair coins** (Boucheron, Lugosi and Massart,
Corollary 10.7): `4 I(ℙ(S))²` is at most the probability that some element of `u` is pivotal,
whether it belongs to the random set or not, times the total influence. The book has the constant
`2` in place of `4`. -/
theorem four_mul_sq_gaussianIsoperimetricProfile_setBernoulli_real_le (u : Finset ι)
    (S : Set (Set ι)) {p : I} (hp : (p : ℝ) = 1 / 2) :
    4 * gaussianIsoperimetricProfile (setBer((u : Set ι), p).real S) ^ 2 ≤
      setBer((u : Set ι), p).real {s | ∃ i ∈ u, s ∈ pivotalSet S i} *
        ∑ i ∈ u, setBer((u : Set ι), p).real (pivotalSet S i) := by
  classical
  have key : gaussianIsoperimetricProfile (setBer((u : Set ι), p).real S) ≤
      1 / 2 * ∫ s, √({i | i ∈ u ∧ s ∈ pivotalSet S i}.ncard : ℝ) ∂setBer((u : Set ι), p) := by
    rw [integral_setBernoulli, setBernoulli_real_eq_integral_pi, ← integral_const_mul]
    refine (gaussianIsoperimetricProfile_integral_pi_bool_le_of_uniform _
      (fun i => (bernoulliMeasure_real_apply_singleton_left _ (by decide)).trans hp)
      fun q => ?_).trans_eq (integral_congr_ae (.of_forall fun q => ?_))
    · by_cases h : Subtype.val '' {i | q i = true} ∈ S <;> simp [h]
    · have h0 : gaussianIsoperimetricProfile
          (S.indicator 1 (Subtype.val '' {i | q i = true})) = 0 := by
        by_cases h : Subtype.val '' {i | q i = true} ∈ S <;> simp [h]
      have h2 : (1 / 2 : ℝ) = √((1 / 2) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      dsimp only
      rw [h0, h2, ← Real.sqrt_mul (by positivity), ncard_eq_sum_ite]
      simp only [mul_sum, zero_pow two_ne_zero, zero_add]
      congr 1
      refine sum_congr rfl fun i _ => ?_
      have h1 := image_val_setOfPred_update_true q i
      have h0 := image_val_setOfPred_update_false q i
      have he := update_eq_self i q
      cases hq : q i <;> rw [hq] at he
      · rw [he] at h0
        simp only [Bool.not_false, h1, mem_pivotalSet, ← h0]
        by_cases a : Subtype.val '' {j : u | q j = true} ∈ S <;>
          by_cases b : insert (i : ι) (Subtype.val '' {j : u | q j = true}) ∈ S <;>
          simp [a, b, ← sq_abs (-1 / 2 : ℝ), abs_div]
      · rw [he] at h1
        simp only [Bool.not_true, h0, mem_pivotalSet, ← h1]
        by_cases a : Subtype.val '' {j : u | q j = true} ∈ S <;>
          by_cases b : Subtype.val '' {j : u | q j = true} \ {(i : ι)} ∈ S <;>
          simp [a, b, ← sq_abs (-1 / 2 : ℝ), abs_div]
  have h := pow_le_pow_left₀ (gaussianIsoperimetricProfile_nonneg _) key 2
  have h2 := sq_integral_sqrt_ncard_le (u := u) (pivotalSet S) p
  rw [mul_pow] at h
  linarith

/-- If each boundary point has at least `k` pivotal elements, then the derivative of `ℙ_p(S)` is at
least `√k / (p √(2 log (1 / p)))` times the Gaussian isoperimetric function. -/
theorem sqrt_mul_gaussianIsoperimetricProfile_le_mul_sum_pivotalSet (S : Set (Set ι)) {k : ℝ}
    (hk : ∀ s ⊆ (u : Set ι), ∀ i ∈ s, s ∈ pivotalSet S i →
      k ≤ {j ∈ s | s ∈ pivotalSet S j}.ncard) (p : I) :
    √k * gaussianIsoperimetricProfile (setBer((u : Set ι), p).real S) ≤
      √(2 * Real.log (1 / p)) *
        (p * ∑ i ∈ u, setBer((u : Set ι), p).real (pivotalSet S i)) := by
  have h : √k * ∫ s, √({i ∈ s | s ∈ pivotalSet S i}.ncard : ℝ) ∂setBer((u : Set ι), p) ≤
      ∫ s, ({i ∈ s | s ∈ pivotalSet S i}.ncard : ℝ) ∂setBer((u : Set ι), p) := by
    rw [← integral_const_mul, integral_setBernoulli, integral_setBernoulli]
    refine integral_mono .of_finite .of_finite fun q => ?_
    set s : Set ι := Subtype.val '' {i : u | q i = true}
    have hs : s ⊆ u := Subtype.coe_image_subset _ _
    rcases Set.eq_empty_or_nonempty {i ∈ s | s ∈ pivotalSet S i} with h0 | ⟨i, hi, hiS⟩
    · rw [h0]
      simp
    · calc _ ≤ √({i ∈ s | s ∈ pivotalSet S i}.ncard : ℝ) *
            √({i ∈ s | s ∈ pivotalSet S i}.ncard : ℝ) :=
          mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (hk s hs i hi hiS)) (Real.sqrt_nonneg _)
        _ = _ := Real.mul_self_sqrt (Nat.cast_nonneg _)
  rw [integral_ncard_mem_pivotalSet] at h
  calc _ ≤ √k * (√(2 * Real.log (1 / p)) *
        ∫ s, √({i ∈ s | s ∈ pivotalSet S i}.ncard : ℝ) ∂setBer((u : Set ι), p)) :=
      mul_le_mul_of_nonneg_left (gaussianIsoperimetricProfile_setBernoulli_real_le u S p)
        (Real.sqrt_nonneg _)
    _ = √(2 * Real.log (1 / p)) * (√k *
        ∫ s, √({i ∈ s | s ∈ pivotalSet S i}.ncard : ℝ) ∂setBer((u : Set ι), p)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg _)

/-- **The surface and the squares of the influences** (Boucheron, Lugosi and Massart, Remark 10.3):
`p` times the Euclidean norm of the vector of influences is at most the mean of the square root of
the number of pivotal elements of the random set. -/
theorem mul_sqrt_sum_sq_pivotalSet_le (u : Finset ι) (S : Set (Set ι)) (p : I) :
    p * √(∑ i ∈ u, setBer((u : Set ι), p).real (pivotalSet S i) ^ 2) ≤
      ∫ s, √({i ∈ s | s ∈ pivotalSet S i}.ncard : ℝ) ∂setBer((u : Set ι), p) := by
  classical
  rw [integral_comp_ncard S p Real.sqrt, integral_setBernoulli]
  set A : u → Set (Set ι) := fun i => {t | (i : ι) ∈ t} ∩ pivotalSet S i
  set F : (u → Bool) → EuclideanSpace ℝ u := fun q =>
    WithLp.toLp 2 fun i => (A i).indicator 1 (Subtype.val '' {j | q j = true}) with hF
  have h := norm_integral_le_integral_norm (μ := Measure.pi fun _ : u => Ber(true, false, p)) F
  have h1 (i : u) : (∫ q, F q ∂Measure.pi fun _ : u => Ber(true, false, p)) i =
      p * setBer((u : Set ι), p).real (pivotalSet S i) := by
    rw [← setBernoulli_real_mem_inter_pivotalSet i.property S p, setBernoulli_real_eq_integral_pi]
    exact ((EuclideanSpace.proj i : EuclideanSpace ℝ u →L[ℝ] ℝ).integral_comp_comm .of_finite).symm
  have h2 (q : u → Bool) : ‖F q‖ = √({i | i ∈ u ∧ Subtype.val '' {j | q j = true} ∈
      {t | i ∈ t} ∩ pivotalSet S i}.ncard : ℝ) := by
    rw [EuclideanSpace.norm_eq, ncard_eq_sum_ite]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    by_cases hi : Subtype.val '' {j | q j = true} ∈ A i
    · simp only [hF, indicator_of_mem hi, A] at hi ⊢
      simp [hi]
    · simp only [hF, indicator_of_notMem hi, A] at hi ⊢
      simp [hi]
  simp only [h2, EuclideanSpace.norm_eq, h1, Real.norm_eq_abs, sq_abs, mul_pow, ← mul_sum] at h
  rwa [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq p.property.1,
    sum_coe_sort u fun i => setBer((u : Set ι), p).real (pivotalSet S i) ^ 2] at h

/-- The differential inequality of Margulis' theorem as a bound for the derivative. -/
private theorem nonneg_of_sqrt_mul_le {k g t r J : ℝ} (hg : 0 < g) (ht : 0 < t) (hr : 0 < r)
    (h : √k * g ≤ √2 * r * (t * J)) : 0 ≤ g⁻¹ * J + √2 * √k * (-t⁻¹ / (2 * r)) := by
  have h2 : √(2 : ℝ) * √2 = 2 := Real.mul_self_sqrt zero_le_two
  have hc : √2 * √k * g ≤ J * (2 * t * r) := by
    calc _ = √2 * (√k * g) := mul_assoc _ _ _
      _ ≤ √2 * (√2 * r * (t * J)) := mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg 2)
      _ = √2 * √2 * r * (t * J) := by ring
      _ = _ := by rw [h2]; ring
  have he : √2 * √k / (2 * t * r) ≤ J / g := (div_le_div_iff₀ (by positivity) hg).2 hc
  calc (0 : ℝ) ≤ J / g - √2 * √k / (2 * t * r) := sub_nonneg.2 he
    _ = _ := by field_simp; ring

/-- **The growth of the Gaussian quantile of the probability of an increasing event.** If each
subset of `u` with a pivotal element has at least `k` of them, then `Φ⁻¹(ℙ_p(S))` grows between `p`
and `q` at least by `√(2 k) (√(log (1 / p)) - √(log (1 / q)))`. -/
theorem _root_.IsUpperSet.sqrt_mul_sub_le_quantile_sub_quantile {S : Set (Set ι)}
    (hS : IsUpperSet S) (hu : (u : Set ι) ∈ S) (h0 : ∅ ∉ S) {k : ℝ}
    (hk : ∀ s ⊆ (u : Set ι), ∀ i ∈ s, s ∈ pivotalSet S i →
      k ≤ {j ∈ s | s ∈ pivotalSet S j}.ncard)
    {p q : I} (hp : (0 : ℝ) < p) (hpq : p ≤ q) (hq : (q : ℝ) < 1) :
    √(2 * k) * (√(Real.log (1 / p)) - √(Real.log (1 / q))) ≤
      (gaussianReal 0 1).quantile (setBer((u : Set ι), q).real S) -
        (gaussianReal 0 1).quantile (setBer((u : Set ι), p).real S) := by
  set F : ℝ → ℝ := fun t => setBer((u : Set ι), projIcc 0 1 zero_le_one t).real S with hF
  set J : ℝ → ℝ := fun t =>
    ∑ i ∈ u, setBer((u : Set ι), projIcc 0 1 zero_le_one t).real (pivotalSet S i) with hJ
  have ht (t : ℝ) (h : t ∈ Icc (p : ℝ) q) : t ∈ Ioo (0 : ℝ) 1 :=
    ⟨hp.trans_le h.1, h.2.trans_lt hq⟩
  have hd (t : ℝ) (h : t ∈ Icc (p : ℝ) q) : HasDerivAt
      (fun t => (gaussianReal 0 1).quantile (F t) + √(2 * k) * √(-Real.log t))
      ((gaussianIsoperimetricProfile (F t))⁻¹ * J t +
        √(2 * k) * (-t⁻¹ / (2 * √(-Real.log t)))) t := by
    have h01 := ht t h
    have h1 : HasDerivAt F (J t) t := by
      have h2 := hS.hasDerivWithinAt_setBernoulli_real u ⟨t, Ioo_subset_Icc_self h01⟩
      simp only [hJ, projIcc_of_mem zero_le_one (Ioo_subset_Icc_self h01)]
      exact h2.hasDerivAt (Icc_mem_nhds h01.1 h01.2)
    have hFt : F t ∈ Ioo (0 : ℝ) 1 := by
      simp only [hF, projIcc_of_mem zero_le_one (Ioo_subset_Icc_self h01)]
      exact setBernoulli_real_mem_Ioo hu h0 h01
    have h2 := (hasDerivAt_quantile_gaussianReal 0 1 hFt).comp t h1
    rw [← gaussianIsoperimetricProfile_of_mem_Ioo hFt] at h2
    have h3 : HasDerivAt (fun t => -Real.log t) (-t⁻¹) t := (Real.hasDerivAt_log h01.1.ne').neg
    exact h2.add ((h3.sqrt (neg_pos.2 (Real.log_neg h01.1 h01.2)).ne').const_mul _)
  have hmono := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc (p : ℝ) q)
    (fun t h => (hd t h).continuousAt.continuousWithinAt)
    (fun t h => (hd t (interior_subset h)).hasDerivWithinAt) (fun t h => ?_)
    (left_mem_Icc.2 hpq) (right_mem_Icc.2 hpq) hpq
  · simp only [hF, projIcc_val] at hmono
    simp only [one_div, Real.log_inv, mul_sub]
    linarith
  · have h01 := ht t (interior_subset h)
    have hFt : F t ∈ Ioo (0 : ℝ) 1 := by
      simp only [hF, projIcc_of_mem zero_le_one (Ioo_subset_Icc_self h01)]
      exact setBernoulli_real_mem_Ioo hu h0 h01
    have hg := gaussianIsoperimetricProfile_pos_iff.2 hFt
    have hr : 0 < √(-Real.log t) := Real.sqrt_pos.2 (neg_pos.2 (Real.log_neg h01.1 h01.2))
    have hb := sqrt_mul_gaussianIsoperimetricProfile_le_mul_sum_pivotalSet (u := u) S hk
      (projIcc 0 1 zero_le_one t)
    rw [show ((projIcc 0 1 zero_le_one t : I) : ℝ) = t by
        rw [projIcc_of_mem zero_le_one (Ioo_subset_Icc_self h01)],
      one_div, Real.log_inv, Real.sqrt_mul zero_le_two] at hb
    rw [Real.sqrt_mul zero_le_two]
    exact nonneg_of_sqrt_mul_le hg h01.1 hr hb

/-- The function `√(log (1 / t)) + √(e / 2) t` is nonincreasing on `(0, 1)`. -/
private theorem sqrt_exp_one_div_two_mul_sub_le {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q) (hq : q < 1) :
    √(Real.exp 1 / 2) * (q - p) ≤ √(Real.log (1 / p)) - √(Real.log (1 / q)) := by
  have hmono := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc p q)
    (f := fun t => -√(-Real.log t) - √(Real.exp 1 / 2) * t)
    (f' := fun t => -(-t⁻¹ / (2 * √(-Real.log t))) - √(Real.exp 1 / 2) * 1)
  have hd (t : ℝ) (h : t ∈ Icc p q) : HasDerivAt
      (fun t => -√(-Real.log t) - √(Real.exp 1 / 2) * t)
      (-(-t⁻¹ / (2 * √(-Real.log t))) - √(Real.exp 1 / 2) * 1) t := by
    have h0 : 0 < t := hp.trans_le h.1
    have h3 : HasDerivAt (fun t => -Real.log t) (-t⁻¹) t := (Real.hasDerivAt_log h0.ne').neg
    exact (h3.sqrt (neg_pos.2 (Real.log_neg h0 (h.2.trans_lt hq))).ne').neg.sub
      ((hasDerivAt_id t).const_mul _)
  have h := hmono (fun t h => (hd t h).continuousAt.continuousWithinAt)
    (fun t h => (hd t (interior_subset h)).hasDerivWithinAt) (fun t h => ?_)
    (left_mem_Icc.2 hpq) (right_mem_Icc.2 hpq) hpq
  · simp only [one_div, Real.log_inv, mul_sub]
    linarith
  · have h0 : 0 < t := hp.trans_le (interior_subset h).1
    have hL : 0 < -Real.log t := neg_pos.2 (Real.log_neg h0 ((interior_subset h).2.trans_lt hq))
    have hlog := Real.log_le_sub_one_of_pos (inv_pos.2 (mul_pos (Real.exp_pos 1) (pow_pos h0 2)))
    rw [Real.log_inv, Real.log_mul (Real.exp_pos 1).ne' (pow_pos h0 2).ne', Real.log_exp,
      Real.log_pow] at hlog
    have hle : √(Real.exp 1 / 2) * (2 * t * √(-Real.log t)) ≤ 1 := by
      have he : √(Real.exp 1 / 2) * (2 * t * √(-Real.log t)) =
          √(Real.exp 1 / 2 * (2 * t) ^ 2 * -Real.log t) := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
          Real.sqrt_sq (by positivity)]
        ring
      rw [he, Real.sqrt_le_one]
      have h1 := mul_le_mul_of_nonneg_left hlog
        (mul_pos (Real.exp_pos 1) (pow_pos h0 2)).le
      rw [mul_sub, mul_inv_cancel₀ (mul_pos (Real.exp_pos 1) (pow_pos h0 2)).ne'] at h1
      push_cast at h1
      linarith
    have he : -(-t⁻¹ / (2 * √(-Real.log t))) = 1 / (2 * t * √(-Real.log t)) := by
      field_simp
    rw [he, sub_nonneg, le_div_iff₀ (by positivity), mul_one]
    exact hle

/-- **The width of the critical window.** If each subset of `u` with a pivotal element has at least
`k` of them, then `Φ⁻¹(ℙ_p(S))` grows between `p` and `q` at least by `√(e k) (q - p)`. So the
probability of `S` grows from `ε` to `1 - ε` in an interval of length at most
`2 Φ⁻¹(1 - ε) / √(e k)`. -/
theorem _root_.IsUpperSet.sqrt_exp_one_mul_sub_le_quantile_sub_quantile {S : Set (Set ι)}
    (hS : IsUpperSet S) (hu : (u : Set ι) ∈ S) (h0 : ∅ ∉ S) {k : ℝ}
    (hk : ∀ s ⊆ (u : Set ι), ∀ i ∈ s, s ∈ pivotalSet S i →
      k ≤ {j ∈ s | s ∈ pivotalSet S j}.ncard)
    {p q : I} (hp : (0 : ℝ) < p) (hpq : p ≤ q) (hq : (q : ℝ) < 1) :
    √(Real.exp 1 * k) * (q - p) ≤
      (gaussianReal 0 1).quantile (setBer((u : Set ι), q).real S) -
        (gaussianReal 0 1).quantile (setBer((u : Set ι), p).real S) := by
  refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left
    (sqrt_exp_one_div_two_mul_sub_le hp hpq hq) (Real.sqrt_nonneg _)).trans
      (hS.sqrt_mul_sub_le_quantile_sub_quantile hu h0 hk hp hpq hq))
  rw [← mul_assoc, mul_comm √(2 * k), ← Real.sqrt_mul (by positivity)]
  congr 2
  ring

omit [Countable ι] in
/-- For `p = 1` the random set is `u`. -/
private theorem setBernoulli_one_real_of_mem {S : Set (Set ι)} (hu : (u : Set ι) ∈ S) :
    setBer((u : Set ι), 1).real S = 1 := by
  simp [measureReal_def, hu]

/-- For `p = 0` the random set is empty. -/
private theorem setBernoulli_zero_real_of_notMem {S : Set (Set ι)} (h0 : ∅ ∉ S) :
    setBer((u : Set ι), 0).real S = 0 := by
  simp [measureReal_def, h0]

/-- An increasing event with probability `1 / 2` at some parameter is nontrivial, and the parameter
lies strictly between `0` and `1`. -/
private theorem mem_Ioo_of_setBernoulli_real_eq_half {S : Set (Set ι)} (hS : IsUpperSet S)
    {c : I} (hc : setBer((u : Set ι), c).real S = 1 / 2) :
    (u : Set ι) ∈ S ∧ ∅ ∉ S ∧ (c : ℝ) ∈ Ioo (0 : ℝ) 1 := by
  have hu : (u : Set ι) ∈ S := by
    by_contra h
    rw [setBernoulli_real_eq_zero hS h] at hc
    norm_num at hc
  have h0 : ∅ ∉ S := fun h => by
    rw [show S = Set.univ from eq_univ_of_forall fun s => hS (empty_subset s) h,
      probReal_univ] at hc
    norm_num at hc
  refine ⟨hu, h0, lt_of_le_of_ne c.property.1 fun h => ?_, lt_of_le_of_ne c.property.2 fun h => ?_⟩
  · rw [show c = 0 from Subtype.ext h.symm, setBernoulli_zero_real_of_notMem h0] at hc
    norm_num at hc
  · rw [show c = 1 from Subtype.ext h, setBernoulli_one_real_of_mem hu] at hc
    norm_num at hc

private theorem quantile_gaussianReal_half : (gaussianReal 0 1).quantile (1 / 2) = 0 := by
  have h := quantile_gaussianReal_one_sub 0 1 (u := 1 / 2) (by norm_num)
  norm_num at h ⊢
  linarith

/-- **Margulis' theorem, below the threshold** (Boucheron, Lugosi and Massart, Theorem 10.11). Let
the increasing event `S` have probability `1 / 2` at `c`, and let each subset of `u` with a pivotal
element have at least `k` of them. For `0 < p ≤ c` the probability of `S` is at most
`Φ (√(2 k) (√(log (1 / c)) - √(log (1 / p))))`. -/
theorem _root_.IsUpperSet.setBernoulli_real_le_cdf {S : Set (Set ι)} (hS : IsUpperSet S) {k : ℝ}
    (hk : ∀ s ⊆ (u : Set ι), ∀ i ∈ s, s ∈ pivotalSet S i →
      k ≤ {j ∈ s | s ∈ pivotalSet S j}.ncard)
    {p c : I} (hc : setBer((u : Set ι), c).real S = 1 / 2) (hp : (0 : ℝ) < p) (hpc : p ≤ c) :
    setBer((u : Set ι), p).real S ≤
      cdf (gaussianReal 0 1) (√(2 * k) * (√(Real.log (1 / c)) - √(Real.log (1 / p)))) := by
  obtain ⟨hu, h0, hc1⟩ := mem_Ioo_of_setBernoulli_real_eq_half hS hc
  have h := hS.sqrt_mul_sub_le_quantile_sub_quantile hu h0 hk hp hpc hc1.2
  rw [hc, quantile_gaussianReal_half] at h
  rw [← cdf_quantile_gaussianReal 0 one_ne_zero
    (setBernoulli_real_mem_Ioo hu h0 ⟨hp, lt_of_le_of_lt hpc hc1.2⟩)]
  exact monotone_cdf _ (by linarith)

/-- **Margulis' theorem, above the threshold** (Boucheron, Lugosi and Massart, Theorem 10.11). Let
the increasing event `S` have probability `1 / 2` at `c`, and let each subset of `u` with a pivotal
element have at least `k` of them. For `c ≤ p` the probability of `S` is at least
`Φ (√(2 k) (√(log (1 / c)) - √(log (1 / p))))`. -/
theorem _root_.IsUpperSet.cdf_le_setBernoulli_real {S : Set (Set ι)} (hS : IsUpperSet S) {k : ℝ}
    (hk : ∀ s ⊆ (u : Set ι), ∀ i ∈ s, s ∈ pivotalSet S i →
      k ≤ {j ∈ s | s ∈ pivotalSet S j}.ncard)
    {p c : I} (hc : setBer((u : Set ι), c).real S = 1 / 2) (hcp : c ≤ p) :
    cdf (gaussianReal 0 1) (√(2 * k) * (√(Real.log (1 / c)) - √(Real.log (1 / p)))) ≤
      setBer((u : Set ι), p).real S := by
  obtain ⟨hu, h0, hc1⟩ := mem_Ioo_of_setBernoulli_real_eq_half hS hc
  rcases p.property.2.eq_or_lt with hp | hp
  · rw [show p = 1 from Subtype.ext hp, setBernoulli_one_real_of_mem hu]
    exact cdf_le_one _ _
  · have h := hS.sqrt_mul_sub_le_quantile_sub_quantile hu h0 hk hc1.1 hcp hp
    rw [hc, quantile_gaussianReal_half] at h
    rw [← cdf_quantile_gaussianReal 0 one_ne_zero
      (setBernoulli_real_mem_Ioo hu h0 ⟨hc1.1.trans_le hcp, hp⟩)]
    exact monotone_cdf _ (by linarith)

omit [Countable ι] in
/-- The pivotal elements of the complement of a set. -/
private theorem sdiff_mem_pivotalSet_iff {S : Set (Set ι)} {s : Set ι} (hs : s ⊆ (u : Set ι))
    {i : ι} (hi : i ∈ s) :
    s ∈ pivotalSet {t | (u : Set ι) \ t ∉ S} i ↔ (u : Set ι) \ s ∈ pivotalSet S i := by
  have h1 : (u : Set ι) \ (s \ {i}) = insert i ((u : Set ι) \ s) := by
    ext j
    by_cases hj : j = i
    · simp [hj, hs hi]
    · simp [hj]
  have h2 : ((u : Set ι) \ s) \ {i} = (u : Set ι) \ s :=
    sdiff_singleton_eq_self fun h => h.2 hi
  have h3 : s \ {i} ∈ {t | (u : Set ι) \ t ∉ S} ↔ insert i ((u : Set ι) \ s) ∉ S := by
    rw [Set.mem_ofPred_eq, h1]
  rw [mem_pivotalSet, mem_pivotalSet, h2, insert_eq_of_mem hi, h3, Set.mem_ofPred_eq]
  tauto

omit [Countable ι] in
/-- The hypothesis of Margulis' theorem for the family of the complements. -/
private theorem isUpperSet_and_le_ncard_compl {S : Set (Set ι)} (hS : IsUpperSet S) {k : ℝ}
    (hk : ∀ s ⊆ (u : Set ι), ∀ i ∈ (u : Set ι) \ s, s ∈ pivotalSet S i →
      k ≤ {j ∈ (u : Set ι) \ s | s ∈ pivotalSet S j}.ncard) :
    IsUpperSet {t | (u : Set ι) \ t ∉ S} ∧
      ∀ s ⊆ (u : Set ι), ∀ i ∈ s, s ∈ pivotalSet {t | (u : Set ι) \ t ∉ S} i →
        k ≤ {j ∈ s | s ∈ pivotalSet {t | (u : Set ι) \ t ∉ S} j}.ncard := by
  refine ⟨fun s t hst hs ht => hs (hS (sdiff_subset_sdiff_right hst) ht), fun s hs i hi h => ?_⟩
  have hss : (u : Set ι) \ ((u : Set ι) \ s) = s := sdiff_sdiff_cancel_left hs
  have h' := hk _ sdiff_subset i (hss.symm ▸ hi) ((sdiff_mem_pivotalSet_iff hs hi).1 h)
  rw [hss] at h'
  refine h'.trans_eq (congrArg (fun t : Set ι => (t.ncard : ℝ)) (Set.ext fun j => ?_))
  exact and_congr_right fun hj => (sdiff_mem_pivotalSet_iff hs hj).symm

/-- **Margulis' theorem for the outer boundary, below the threshold.** Let the increasing event `S`
have probability `1 / 2` at `c`. Suppose that, if a subset `s` of `u` becomes an element of `S` by
adding one element, then this holds for at least `k` elements. For `p ≤ c` the probability of `S` is
at most `Φ (√(2 k) (√(log (1 / (1 - p))) - √(log (1 / (1 - c)))))`. This is
`IsUpperSet.cdf_le_setBernoulli_real` for the sets whose complements are not in `S`. -/
theorem _root_.IsUpperSet.setBernoulli_real_le_cdf_of_sdiff {S : Set (Set ι)} (hS : IsUpperSet S)
    {k : ℝ} (hk : ∀ s ⊆ (u : Set ι), ∀ i ∈ (u : Set ι) \ s, s ∈ pivotalSet S i →
      k ≤ {j ∈ (u : Set ι) \ s | s ∈ pivotalSet S j}.ncard)
    {p c : I} (hc : setBer((u : Set ι), c).real S = 1 / 2) (hpc : p ≤ c) :
    setBer((u : Set ι), p).real S ≤ cdf (gaussianReal 0 1)
      (√(2 * k) * (√(Real.log (1 / (1 - p))) - √(Real.log (1 / (1 - c))))) := by
  obtain ⟨hT, hkT⟩ := isUpperSet_and_le_ncard_compl hS hk
  have h := hT.cdf_le_setBernoulli_real hkT (p := σ p) (c := σ c)
    (by rw [setBernoulli_symm_real_setOf_sdiff_notMem, hc]; norm_num) (symm_le_symm.2 hpc)
  rw [setBernoulli_symm_real_setOf_sdiff_notMem, coe_symm_eq, coe_symm_eq, ← neg_sub (√_),
    mul_neg, TauCeti.Probability.cdf_gaussianReal_zero_one_neg] at h
  exact (sub_le_sub_iff_left 1).1 h

/-- **Margulis' theorem for the outer boundary, above the threshold**: for `c ≤ p < 1` the bound of
`IsUpperSet.setBernoulli_real_le_cdf_of_sdiff` is a lower bound. -/
theorem _root_.IsUpperSet.cdf_le_setBernoulli_real_of_sdiff {S : Set (Set ι)} (hS : IsUpperSet S)
    {k : ℝ} (hk : ∀ s ⊆ (u : Set ι), ∀ i ∈ (u : Set ι) \ s, s ∈ pivotalSet S i →
      k ≤ {j ∈ (u : Set ι) \ s | s ∈ pivotalSet S j}.ncard)
    {p c : I} (hc : setBer((u : Set ι), c).real S = 1 / 2) (hcp : c ≤ p) (hp : (p : ℝ) < 1) :
    cdf (gaussianReal 0 1) (√(2 * k) * (√(Real.log (1 / (1 - p))) - √(Real.log (1 / (1 - c))))) ≤
      setBer((u : Set ι), p).real S := by
  obtain ⟨hT, hkT⟩ := isUpperSet_and_le_ncard_compl hS hk
  have h := hT.setBernoulli_real_le_cdf hkT (p := σ p) (c := σ c)
    (by rw [setBernoulli_symm_real_setOf_sdiff_notMem, hc]; norm_num) (by simpa using hp)
    (symm_le_symm.2 hcp)
  rw [setBernoulli_symm_real_setOf_sdiff_notMem, coe_symm_eq, coe_symm_eq, ← neg_sub (√_),
    mul_neg, TauCeti.Probability.cdf_gaussianReal_zero_one_neg] at h
  exact (sub_le_sub_iff_left 1).1 h

end ProbabilityTheory
