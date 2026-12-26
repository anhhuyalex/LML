/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Moments.Variance

/-!
# The bounded part of a centered random variable

Let `x` have mean `0`, variance `1` and a third absolute moment at most `m`. For a large number `B`,
let `ν` be the law of `x` given `|x| ≤ B`, with mean `c`. Let `w` have the law of `x`, and let `v`
be independent of `w` with law `ν`. Then `x' = v` if `|w| ≤ B` and `x' = w` otherwise has the law of
`x`. So `x` is the sum of `z = c` or `z = w`, which is a function of `w` of mean `0`, and of a
variable that is bounded and centered for given `w`. If `|w| ≤ B`, the bounded variable `v - c` has
variance at least `1 / 2`.

## Main results

* `ProbabilityTheory.measurePreserving_ite_prod_cond`: replacing the value of a variable inside a
  set by an independent value of the conditional law does not change the law;
* `ProbabilityTheory.exists_boundedPart`: the decomposition with its moment bounds.
-/

public section

open MeasureTheory Set

namespace ProbabilityTheory

/-- **Resampling inside a set.** Let `w` have law `μ`, and let `v` be independent with the
conditional law of `μ` given `A`. If `w` is replaced by `v` when `w ∈ A`, the law does not
change. -/
theorem measurePreserving_ite_prod_cond {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] {A : Set X} [DecidablePred (· ∈ A)] (hA : MeasurableSet A)
    (hA0 : μ A ≠ 0) :
    MeasurePreserving (fun p : X × X => if p.1 ∈ A then p.2 else p.1) (μ.prod μ[|A]) μ := by
  have := cond_isProbabilityMeasure hA0
  have hm : Measurable fun p : X × X => if p.1 ∈ A then p.2 else p.1 :=
    Measurable.ite (measurable_fst hA) measurable_snd measurable_fst
  refine ⟨hm, Measure.ext fun S hS => ?_⟩
  rw [Measure.map_apply hm hS]
  have e : (fun p : X × X => if p.1 ∈ A then p.2 else p.1) ⁻¹' S = A ×ˢ S ∪ (S \ A) ×ˢ univ := by
    ext p
    by_cases h : p.1 ∈ A <;> simp [h]
  have hd : Disjoint (A ×ˢ S) ((S \ A) ×ˢ (univ : Set X)) :=
    disjoint_left.2 fun p h1 h2 => h2.1.2 h1.1
  rw [e, measure_union hd ((hS.diff hA).prod MeasurableSet.univ), Measure.prod_prod]
  rw [Measure.prod_prod, measure_univ, mul_one]
  rw [cond_apply hA, ← mul_assoc, ENNReal.mul_inv_cancel hA0 (measure_ne_top _ _)]
  rw [one_mul, inter_comm, measure_inter_add_sdiff S hA]

variable {μ : Measure ℝ} {m B : ℝ}

/-- A law with a finite third absolute moment is in `L ^ 3`. -/
theorem memLp_three_of_integrable_abs_pow_three (hμ : Integrable (fun x => |x| ^ 3) μ) :
    MemLp (fun x : ℝ => x) 3 μ := by
  refine (integrable_norm_rpow_iff (by fun_prop) (by norm_num) (by norm_num)).1 ?_
  simpa using hμ

/-- The parts of the moments outside `[-B, B]`. -/
private theorem setIntegral_compl_le (hμ : Integrable (fun x => |x| ^ 3) μ)
    (hμ3 : ∫ x, |x| ^ 3 ∂μ ≤ m) (hB : 0 < B) {k j : ℕ} (hkj : k + j = 3) :
    ∫ x in {x : ℝ | |x| ≤ B}ᶜ, |x| ^ k ∂μ ≤ m / B ^ j := by
  have hA : MeasurableSet {x : ℝ | |x| ≤ B} := measurableSet_le (by fun_prop) measurable_const
  rw [le_div_iff₀' (pow_pos hB j), ← integral_const_mul]
  refine le_trans ?_ ((setIntegral_le_integral (s := {x : ℝ | |x| ≤ B}ᶜ) hμ
    (.of_forall fun x => by positivity)).trans hμ3)
  have h1 (x : ℝ) (hx : x ∈ {x : ℝ | |x| ≤ B}ᶜ) : B ^ j * |x| ^ k ≤ |x| ^ 3 := by
    rw [← hkj, pow_add, mul_comm]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hB.le (not_le.1 hx).le j) (by positivity)
  refine integral_mono_of_nonneg (.of_forall fun x => by positivity) hμ.integrableOn ?_
  exact (ae_restrict_iff' hA.compl).2 (.of_forall h1)

/-- An integral for a conditional law. -/
private theorem integral_cond_eq {A : Set ℝ} (f : ℝ → ℝ) :
    ∫ x, f x ∂μ[|A] = (μ.real A)⁻¹ * ∫ x in A, f x ∂μ := by
  rw [ProbabilityTheory.cond, integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul]
  rfl

variable [IsProbabilityMeasure μ]

/-- The integral of a function that is constant on a set. -/
private theorem integral_ite_const {A : Set ℝ} [DecidablePred (· ∈ A)] (hA : MeasurableSet A)
    {f : ℝ → ℝ} (hf : Integrable f μ) (c : ℝ) :
    ∫ x, (if x ∈ A then c else f x) ∂μ = μ.real A * c + ∫ x in Aᶜ, f x ∂μ := by
  have h := integral_piecewise (μ := μ) hA (f := fun _ => c) (g := f)
    (integrable_const c).integrableOn hf.integrableOn
  rw [setIntegral_const, smul_eq_mul] at h
  exact h

/-- The mass and the first three moments of the part outside `[-B, B]`. -/
private theorem compl_moments_le (hμ : Integrable (fun x => |x| ^ 3) μ)
    (hμ3 : ∫ x, |x| ^ 3 ∂μ ≤ m) (hB1 : 1 ≤ B) (hB : 8 * m ≤ B) :
    7 / 8 ≤ μ.real {x : ℝ | |x| ≤ B} ∧ |∫ x in {x : ℝ | |x| ≤ B}ᶜ, x ∂μ| ≤ 1 / 8 ∧
      ∫ x in {x : ℝ | |x| ≤ B}ᶜ, x ^ 2 ∂μ ≤ 1 / 8 ∧
      ∫ x in {x : ℝ | |x| ≤ B}ᶜ, |x| ^ 3 ∂μ ≤ m := by
  have hB0 : 0 < B := one_pos.trans_le hB1
  have t (j : ℕ) (hj : 1 ≤ j) : m / B ^ j ≤ 1 / 8 := by
    rw [div_le_iff₀ (pow_pos hB0 j)]
    linarith [le_self_pow₀ hB1 (by omega : j ≠ 0)]
  have a0 := (setIntegral_compl_le hμ hμ3 hB0 (k := 0) (j := 3) rfl).trans (t 3 (by norm_num))
  have a1 := (setIntegral_compl_le hμ hμ3 hB0 (k := 1) (j := 2) rfl).trans (t 2 (by norm_num))
  have a2 := (setIntegral_compl_le hμ hμ3 hB0 (k := 2) (j := 1) rfl).trans (t 1 le_rfl)
  have a3 := setIntegral_compl_le hμ hμ3 hB0 (k := 3) (j := 0) rfl
  simp only [pow_zero, pow_one, sq_abs, setIntegral_const, smul_eq_mul, mul_one, div_one]
    at a0 a1 a2 a3
  have h := probReal_compl_eq_one_sub (μ := μ)
    (measurableSet_le (by fun_prop) measurable_const : MeasurableSet {x : ℝ | |x| ≤ B})
  exact ⟨by linarith, abs_integral_le_integral_abs.trans a1, a2, a3⟩

/-- A second moment of at least `1` forces a third absolute moment of at least `1`, by
`3 x² ≤ 1 + 2 |x|³`. -/
private theorem one_le_of_one_le_integral_sq (hμ : Integrable (fun x => |x| ^ 3) μ)
    (hμ' : Integrable (fun x : ℝ => x ^ 2) μ) (hμ2 : 1 ≤ ∫ x, x ^ 2 ∂μ)
    (hμ3 : ∫ x, |x| ^ 3 ∂μ ≤ m) : 1 ≤ m := by
  have h : ∫ x, 3 * x ^ 2 ∂μ ≤ ∫ x, (1 + 2 * |x| ^ 3) ∂μ :=
    integral_mono (hμ'.const_mul 3) ((integrable_const 1).add (hμ.const_mul 2)) fun x => by
      rw [← sq_abs]
      linarith [mul_nonneg (sq_nonneg (|x| - 1)) (by positivity : 0 ≤ 2 * |x| + 1)]
  rw [integral_const_mul, integral_add (integrable_const 1) (hμ.const_mul 2),
    integral_const_mul] at h
  simp only [integral_const, probReal_univ, smul_eq_mul, mul_one] at h
  linarith

/-- **The bounded part of a centered random variable.** Let `μ` have mean `0`, variance at least
`1` and third absolute moment at most `m`, and let `B ≥ 8 m`. Let `ν` be `μ` conditioned on
`[-B, B]`, with mean `c`. If the values of `μ` in `[-B, B]` are resampled with `ν`, the law is again
`μ`. The law `ν` has variance at least `1 / 2`. The variable with value `c` for `|w| ≤ B` and
`w` otherwise has mean `0`, second moment at most `1` and third absolute moment at most
`m + 1`. -/
theorem exists_boundedPart (hμ : Integrable (fun x => |x| ^ 3) μ) (hμ1 : ∫ x, x ∂μ = 0)
    (hμ2 : 1 ≤ ∫ x, x ^ 2 ∂μ) (hμ3 : ∫ x, |x| ^ 3 ∂μ ≤ m) (hB : 8 * m ≤ B) :
    ∃ (ν : Measure ℝ) (c : ℝ), IsProbabilityMeasure ν ∧
      MeasurePreserving (fun p : ℝ × ℝ => if |p.1| ≤ B then p.2 else p.1) (μ.prod ν) μ ∧
      (∀ᵐ v ∂ν, |v| ≤ B) ∧ |c| ≤ 1 / 4 ∧ ∫ v, v ∂ν = c ∧ 1 / 2 ≤ ∫ v, (v - c) ^ 2 ∂ν ∧
      ∫ w, (if |w| ≤ B then c else w) ∂μ = 0 ∧ ∫ w, (if |w| ≤ B then c else w) ^ 2 ∂μ ≤ 1 ∧
      ∫ w, |if |w| ≤ B then c else w| ^ 3 ∂μ ≤ m + 1 := by
  have hm3 := memLp_three_of_integrable_abs_pow_three hμ
  have i1 : Integrable (fun x : ℝ => x) μ := hm3.integrable (by norm_num)
  have i2 : Integrable (fun x : ℝ => x ^ 2) μ := (hm3.mono_exponent (by norm_num)).integrable_sq
  have hB1 : 1 ≤ B := by linarith [one_le_of_one_le_integral_sq hμ i2 hμ2 hμ3]
  set A : Set ℝ := {x | |x| ≤ B} with hAdef
  have hA : MeasurableSet A := measurableSet_le (by fun_prop) measurable_const
  obtain ⟨hp0, b1, a2, a3⟩ := compl_moments_le hμ hμ3 hB1 hB
  rw [← hAdef] at hp0 b1 a2 a3
  set p : ℝ := μ.real A with hp
  have hp1 : p ≤ 1 := measureReal_le_one
  have hμA : μ A ≠ 0 := fun h => by simp [hp, measureReal_def, h] at hp0; norm_num at hp0
  have s1 := integral_add_compl hA i1
  have s2 := integral_add_compl hA i2
  set c : ℝ := p⁻¹ * ∫ x in A, x ∂μ with hc
  have hpc : p * c = -∫ x in Aᶜ, x ∂μ := by
    rw [hc, mul_inv_cancel_left₀ (by linarith)]
    linarith
  have hc4 : |c| ≤ 1 / 4 := by
    have h : p * |c| ≤ 1 / 8 := by
      rwa [← abs_of_nonneg (by linarith : 0 ≤ p), ← abs_mul, hpc, abs_neg]
    linarith only [h, abs_nonneg c, mul_le_mul_of_nonneg_right hp0 (abs_nonneg c)]
  have hc2 : c ^ 2 ≤ 1 / 16 := by
    rw [← sq_abs]
    exact (pow_le_pow_left₀ (abs_nonneg c) hc4 2).trans_eq (by norm_num)
  have hν := cond_isProbabilityMeasure hμA
  have hνA : ∀ᵐ v ∂μ[|A], |v| ≤ B := ae_cond_mem hA
  have hν2 : 7 / 8 ≤ ∫ v, v ^ 2 ∂μ[|A] := by
    rw [integral_cond_eq]
    refine le_trans (by linarith : 7 / 8 ≤ ∫ x in A, x ^ 2 ∂μ) (le_mul_of_one_le_left
      (integral_nonneg fun x => sq_nonneg x) ((one_le_inv₀ (by linarith)).2 hp1))
  have hL : MemLp (fun x : ℝ => x) 2 μ[|A] := .of_bound aestronglyMeasurable_id B hνA
  have hite {f : ℝ → ℝ} (hf : Integrable f μ) (c : ℝ) :
      ∫ x, (if |x| ≤ B then c else f x) ∂μ = p * c + ∫ x in Aᶜ, f x ∂μ :=
    integral_ite_const hA hf c
  refine ⟨μ[|A], c, hν, measurePreserving_ite_prod_cond μ hA hμA, hνA, hc4, integral_cond_eq _, ?_,
    ?_, ?_, ?_⟩
  · have h := variance_eq_integral (μ := μ[|A]) (X := fun x : ℝ => x) aemeasurable_id
    have hνc : ∫ v, v ∂μ[|A] = c := integral_cond_eq _
    rw [hνc, variance_eq_sub hL, hνc] at h
    rw [← h]
    simp only [Pi.pow_apply]
    linarith
  · rw [hite i1, hpc, neg_add_cancel]
  · simp only [ite_pow]
    rw [hite i2]
    linarith [mul_le_of_le_one_left (sq_nonneg c) hp1]
  · simp only [apply_ite abs, ite_pow]
    rw [hite hμ]
    have h : |c| ^ 3 ≤ 1 := pow_le_one₀ (abs_nonneg c) (by linarith)
    linarith [(mul_le_of_le_one_left (pow_nonneg (abs_nonneg c) 3) hp1).trans h]

end ProbabilityTheory
