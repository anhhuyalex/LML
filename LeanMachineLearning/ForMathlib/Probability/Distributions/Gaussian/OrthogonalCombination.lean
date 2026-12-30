/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Orthogonal
public import Mathlib.Probability.Distributions.Gaussian.Basic
import LeanMachineLearning.ForMathlib.LinearAlgebra.Matrix.MulTranspose
import Mathlib.Probability.Distributions.Gaussian.Fernique

/-!
# Orthogonal combinations of independent copies of a Gaussian measure

Let `μ` be a centered Gaussian measure on a separable Banach space, and let `x` be a family of
independent points with the law `μ`. If `A Aᵀ = 1`, then the combinations `∑ i, A k i x i` are again
independent with the law `μ`. For `μ` standard Gaussian on `ℝ` this is
`ProbabilityTheory.map_pi_gaussianReal_mulVec`, and for two copies it is
`ProbabilityTheory.IsGaussian.measurePreserving_rotation`.

A measure on `ℝ^κ` that is invariant under orthogonal matrices has the same relation between its
fourth moments as the uniform law on a sphere: `(n + 2) ∫ ∑ a, y a ^ 4 = 3 ∫ (∑ a, y a ^ 2) ^ 2`,
where `n` is the dimension. This gives a bound for the fourth powers of the coordinates by the norm
of the vector, with the additional factor `3 / (n + 2)`. It also holds for the vector `L (x a)`, if
`L` is a continuous linear functional and the law of `x` is reweighted with a function that is
invariant under orthogonal combinations. An example is the Gibbs weight of an energy that depends
only on the numbers `∑ a, L (x a) ^ 2`.

## Main results

* `ProbabilityTheory.IsGaussian.measurePreserving_sum_smul_pi`: orthogonal combinations preserve the
  law of independent copies.
* `MeasureTheory.card_add_two_mul_integral_sum_pow_four`: fourth moments of a measure that is
  invariant under orthogonal matrices.
* `ProbabilityTheory.IsGaussian.card_add_two_mul_integral_mul_sum_pow_four`: the same for linear
  functionals of independent Gaussian points with an invariant weight.
* `ProbabilityTheory.IsGaussian.card_add_two_mul_integral_gibbs_sum_pow_four_le`: a bound under a
  Gibbs measure.

## References

No source was found for these statements in this form. The relation between the fourth moments is
the one for the uniform law on a sphere.
-/

public section

open MeasureTheory Matrix

namespace ProbabilityTheory

/-- **Orthogonal combinations of independent copies of a centered Gaussian measure.** Let `μ` be a
Gaussian measure with mean zero on a separable Banach space, and let `A Aᵀ = 1`. If the points `x i`
are independent with the law `μ`, then so are the points `∑ i, A k i x i`. The matrix need not be
square. -/
theorem IsGaussian.measurePreserving_sum_smul_pi {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [CompleteSpace E]
    [SecondCountableTopology E] {μ : Measure E} [IsGaussian μ] (hμ : μ[id] = 0)
    {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ] {A : Matrix κ ι ℝ} (hA : A * Aᵀ = 1) :
    MeasurePreserving (fun (x : ι → E) k => ∑ i, A k i • x i) (Measure.pi fun _ => μ)
      (Measure.pi fun _ => μ) := by
  classical
  have h0 (l : StrongDual ℝ E) : charFunDual μ l = Complex.exp (-(∫ x, l x ^ 2 ∂μ : ℝ) / 2) := by
    have h : μ[l] = 0 := by
      exact (l.integral_comp_comm (φ := id) IsGaussian.integrable_id).trans (by rw [hμ, map_zero])
    rw [IsGaussian.charFunDual_eq, variance_of_integral_eq_zero (by fun_prop) h,
      integral_complex_ofReal, h]
    simp [neg_div]
  let R : (ι → E) →L[ℝ] (κ → E) :=
    ContinuousLinearMap.pi fun k => ∑ i, A k i • ContinuousLinearMap.proj i
  have hR : ⇑R = fun x k => ∑ i, A k i • x i := by ext; simp [R]
  rw [← hR]
  refine ⟨by fun_prop, Measure.ext_of_charFunDual (funext fun l => ?_)⟩
  have hl (i : ι) (x : E) : (l.comp R).comp (.single ℝ _ i) x =
      ∑ k, A k i * l.comp (.single ℝ _ k) x := by
    have e : R (Pi.single i x) = ∑ k, A k i • Pi.single k x := by
      ext j
      simp [hR, Pi.single_apply, Finset.sum_apply]
    simp [e]
  rw [charFunDual_map, charFunDual_pi, charFunDual_pi]
  simp only [h0, ← Complex.exp_sum, hl]
  congr 1
  have hi (l : StrongDual ℝ E) : Integrable (fun x => l x ^ 2) μ :=
    (IsGaussian.memLp_dual μ l 2 (by simp)).integrable_sq
  simp only [← Finset.sum_div, Finset.sum_neg_distrib, ← Complex.ofReal_sum]
  rw [← integral_finsetSum _ fun i _ => ?_, ← integral_finsetSum _ fun i _ => hi _]
  · have h (v : κ → ℝ) : ∑ i, (∑ k, A k i * v k) ^ 2 = ∑ k, v k ^ 2 := by
      simpa [dotProduct, mulVec, ← sq] using
        mulVec_dotProduct_mulVec_of_transpose_mul_self Aᵀ (by simpa using hA) v v
    simp only [h]
  · simpa only [hl] using hi ((l.comp R).comp (.single ℝ (fun _ => E) i))

end ProbabilityTheory

namespace MeasureTheory

private theorem sum_pow_four_le_sq_sum_sq {κ : Type*} [Fintype κ] (y : κ → ℝ) :
    ∑ a, y a ^ 4 ≤ (∑ a, y a ^ 2) ^ 2 := by
  simpa only [← pow_mul] using
    Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ) fun a _ => sq_nonneg (y a)

/-- The rotation of two coordinates by 45 degrees gives
`𝔼 y a ^ 4 + 𝔼 y b ^ 4 = 6 𝔼 y a ^ 2 y b ^ 2` for `a ≠ b`. -/
private theorem integral_pow_four_add_eq_of_ne {κ : Type*} [Fintype κ] [DecidableEq κ]
    {ν : Measure (κ → ℝ)}
    (hν : ∀ A : Matrix κ κ ℝ, A * Aᵀ = 1 → MeasurePreserving (fun y => A *ᵥ y) ν ν) {a b : κ}
    (ha : Integrable (fun y : κ → ℝ => y a ^ 4) ν) (hb : Integrable (fun y : κ → ℝ => y b ^ 4) ν)
    (h2 : Integrable (fun y : κ → ℝ => y a ^ 2 * y b ^ 2) ν) (hab : a ≠ b) :
    ∫ y, y a ^ 4 ∂ν + ∫ y, y b ^ 4 ∂ν = 6 * ∫ y, y a ^ 2 * y b ^ 2 ∂ν := by
  set r : ℝ := (√2)⁻¹
  have hr : r ^ 2 = 1 / 2 := by simp [r]
  have hr4 : r ^ 4 = 1 / 4 := by
    rw [show 4 = 2 * 2 from rfl, pow_mul, hr]
    norm_num
  obtain ⟨A, hA, hAa, hAb⟩ := exists_mul_transpose_eq_one_mulVec_pair hab
    (show r ^ 2 + r ^ 2 = 1 by rw [hr]; norm_num)
  have h : ∫ y, (y a ^ 4 + y b ^ 4) ∂ν =
      ∫ y, (1 / 2 * (y a ^ 4 + y b ^ 4) + 3 * (y a ^ 2 * y b ^ 2)) ∂ν := by
    conv_lhs => rw [← (hν A hA).map_eq]
    rw [integral_map (hν A hA).aemeasurable (Continuous.aestronglyMeasurable (by fun_prop))]
    refine integral_congr_ae (.of_forall fun y => ?_)
    simp only [hAa, hAb, mul_pow, hr4, ← mul_add, ← mul_sub]
    ring
  rw [integral_add ((ha.fun_add hb).const_mul _) (h2.const_mul _),
    integral_const_mul, integral_const_mul, integral_add ha hb] at h
  linarith

/-- **Fourth moments of a measure that is invariant under orthogonal matrices.** In dimension `n`,
`(n + 2) ∫ ∑ a, y a ^ 4 = 3 ∫ (∑ a, y a ^ 2) ^ 2`. No integrability is needed: the two integrands
are integrable for the same measures. -/
theorem card_add_two_mul_integral_sum_pow_four {κ : Type*} [Fintype κ]
    [DecidableEq κ] {ν : Measure (κ → ℝ)}
    (hν : ∀ A : Matrix κ κ ℝ, A * Aᵀ = 1 → MeasurePreserving (fun y => A *ᵥ y) ν ν) :
    (Fintype.card κ + 2) * ∫ y, ∑ a, y a ^ 4 ∂ν = 3 * ∫ y, (∑ a, y a ^ 2) ^ 2 ∂ν := by
  have h0 (y : κ → ℝ) : 0 ≤ ∑ a, y a ^ 4 := Finset.sum_nonneg fun a _ => by positivity
  by_cases hi : Integrable (fun y : κ → ℝ => ∑ a, y a ^ 4) ν
  swap
  · rw [integral_undef hi, integral_undef fun h => hi (h.mono'
      (Continuous.aestronglyMeasurable (by fun_prop)) (.of_forall fun y => by
      rw [Real.norm_of_nonneg (h0 y)]; exact sum_pow_four_le_sq_sum_sq y))]
    simp
  have hi2 (a b : κ) : Integrable (fun y : κ → ℝ => y a ^ 2 * y b ^ 2) ν := by
    refine hi.mono' (by fun_prop) (.of_forall fun y => ?_)
    have hs (c : κ) := Finset.single_le_sum (f := fun c => y c ^ 4) (fun c _ => by positivity)
      (Finset.mem_univ c)
    rw [Real.norm_of_nonneg (by positivity)]
    nlinarith [hs a, hs b, sq_nonneg (y a ^ 2 - y b ^ 2)]
  have hi4 (a : κ) : Integrable (fun y : κ → ℝ => y a ^ 4) ν := by
    simpa only [← pow_add] using hi2 a a
  have key' (a b : κ) : ∫ y, y a ^ 4 ∂ν + ∫ y, y b ^ 4 ∂ν =
      6 * ∫ y, y a ^ 2 * y b ^ 2 ∂ν - if a = b then 4 * ∫ y, y a ^ 4 ∂ν else 0 := by
    split_ifs with h
    · subst h
      simp only [← pow_add]
      ring
    · rw [integral_pow_four_add_eq_of_ne hν (hi4 a) (hi4 b) (hi2 a b) h, sub_zero]
  have hQ : ∫ y, (∑ a, y a ^ 2) ^ 2 ∂ν = ∑ a, ∑ b, ∫ y, y a ^ 2 * y b ^ 2 ∂ν := by
    simp only [sq (∑ a, _ ^ 2), Finset.sum_mul_sum]
    rw [integral_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => hi2 a b]
    exact Finset.sum_congr rfl fun a _ => integral_finsetSum _ fun b _ => hi2 a b
  have hs := Finset.sum_congr rfl fun a (_ : a ∈ Finset.univ) =>
    Finset.sum_congr rfl fun b (_ : b ∈ Finset.univ) => key' a b
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.card_univ, nsmul_eq_mul, ← hQ] at hs
  rw [integral_finsetSum _ fun a _ => hi4 a]
  linarith

end MeasureTheory

namespace ProbabilityTheory

/-- **Fourth moments of a linear functional of independent Gaussian points, with an invariant
weight.** Let the points `x a` be independent with the centered Gaussian law `μ`, let `L` be a
continuous linear functional, and let `w ≥ 0` be a function of the points that does not change under
orthogonal combinations of the points. Then
`(n + 2) 𝔼 w ∑ a, L (x a) ^ 4 = 3 𝔼 w (∑ a, L (x a) ^ 2) ^ 2`, where `n` is the number of points. -/
theorem IsGaussian.card_add_two_mul_integral_mul_sum_pow_four {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [CompleteSpace E]
    [SecondCountableTopology E] {μ : Measure E} [IsGaussian μ] (hμ : μ[id] = 0)
    {κ : Type*} [Fintype κ] [DecidableEq κ] (L : StrongDual ℝ E) {w : (κ → E) → ℝ}
    (hw : Measurable w) (hw0 : ∀ x, 0 ≤ w x) (hwA : ∀ A : Matrix κ κ ℝ, A * Aᵀ = 1 →
      ∀ x, w (fun a => ∑ c, A a c • x c) = w x) :
    (Fintype.card κ + 2) * ∫ x, w x * ∑ a, L (x a) ^ 4 ∂(Measure.pi fun _ => μ) =
      3 * ∫ x, w x * (∑ a, L (x a) ^ 2) ^ 2 ∂(Measure.pi fun _ => μ) := by
  let P : Measure (κ → E) := Measure.pi fun _ => μ
  let Q := P.withDensity fun x => ENNReal.ofReal (w x)
  have hQ (A : Matrix κ κ ℝ) (hA : A * Aᵀ = 1) :
      MeasurePreserving (fun x a => ∑ c, A a c • x c) Q Q := by
    have h := IsGaussian.measurePreserving_sum_smul_pi hμ hA
    refine ⟨h.measurable, Measure.ext fun s hs => ?_⟩
    rw [Measure.map_apply h.measurable hs, withDensity_apply _ (h.measurable hs),
      withDensity_apply _ hs, ← h.setLIntegral_comp_preimage hs (by fun_prop)]
    simp only [hwA A hA, P]
  have hY : Measurable fun (x : κ → E) a => L (x a) := by fun_prop
  have hi {F : (κ → ℝ) → ℝ} (hF : Continuous F) :
      ∫ y, F y ∂(Q.map fun x a => L (x a)) = ∫ x, w x * F (fun a => L (x a)) ∂P := by
    rw [integral_map hY.aemeasurable hF.aestronglyMeasurable,
      integral_withDensity_eq_integral_toReal_smul (by fun_prop) (by simp)]
    simp only [ENNReal.toReal_ofReal (hw0 _), smul_eq_mul]
  have h := card_add_two_mul_integral_sum_pow_four (ν := Q.map fun x a => L (x a)) fun A hA => by
    have hm : Measurable fun y : κ → ℝ => A *ᵥ y := by fun_prop
    refine ⟨hm, ?_⟩
    conv_rhs => rw [← (hQ A hA).map_eq]
    rw [Measure.map_map hm hY, Measure.map_map hY (hQ A hA).measurable]
    refine congrArg (Q.map ·) (funext fun x => funext fun a => ?_)
    simp [mulVec, dotProduct]
  rwa [hi (by fun_prop), hi (by fun_prop)] at h

/-- **Fourth moments under a Gibbs measure whose energy depends only on sums of squares.** Let the
points `x a` be independent with the centered Gaussian law `μ`, let `L σ` be continuous linear
functionals for `σ` in a finite set, and let the energy of `σ` be a function `u σ` of
`∑ a, L σ (x a) ^ 2`. If `∑ a, L σ (x a) ^ 2 ≤ B x` for all `σ`, and `B ^ 2` is integrable, then the
Gibbs average satisfies `(n + 2) 𝔼 ⟨∑ a, L σ (x a) ^ 4⟩ ≤ 3 𝔼 B ^ 2`, where `n` is the number of
points. So one point contributes little to the sum of squares. -/
theorem IsGaussian.card_add_two_mul_integral_gibbs_sum_pow_four_le {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [CompleteSpace E]
    [SecondCountableTopology E] {μ : Measure E} [IsGaussian μ] (hμ : μ[id] = 0)
    {κ S : Type*} [Fintype κ] [Fintype S] (L : S → StrongDual ℝ E) {u : S → ℝ → ℝ}
    (hu : ∀ σ, Measurable (u σ)) {B : (κ → E) → ℝ}
    (hB : ∀ σ x, ∑ a, L σ (x a) ^ 2 ≤ B x)
    (hBi : Integrable (fun x => B x ^ 2) (Measure.pi fun _ => μ)) :
    Integrable (fun x : κ → E => ∑ σ, Real.exp (u σ (∑ a, L σ (x a) ^ 2)) /
      (∑ τ, Real.exp (u τ (∑ a, L τ (x a) ^ 2))) * ∑ a, L σ (x a) ^ 4) (Measure.pi fun _ => μ) ∧
    (Fintype.card κ + 2) * ∫ x : κ → E, ∑ σ, Real.exp (u σ (∑ a, L σ (x a) ^ 2)) /
      (∑ τ, Real.exp (u τ (∑ a, L τ (x a) ^ 2))) * ∑ a, L σ (x a) ^ 4 ∂(Measure.pi fun _ => μ) ≤
        3 * ∫ x, B x ^ 2 ∂(Measure.pi fun _ => μ) := by
  classical
  let w (σ : S) (x : κ → E) : ℝ := Real.exp (u σ (∑ a, L σ (x a) ^ 2)) /
    (∑ τ, Real.exp (u τ (∑ a, L τ (x a) ^ 2)))
  have hwm (σ : S) : Measurable (w σ) := by
    have := hu
    fun_prop
  have hw0 (σ : S) (x) : 0 ≤ w σ x := by positivity
  have hw1 (x) : ∑ σ, w σ x ≤ 1 := by
    simp only [w, ← Finset.sum_div]
    exact div_self_le_one _
  have hwA (σ : S) (A : Matrix κ κ ℝ) (hA : A * Aᵀ = 1) (x : κ → E) :
      w σ (fun a => ∑ c, A a c • x c) = w σ x := by
    have h (τ : S) : ∑ a, L τ (∑ c, A a c • x c) ^ 2 = ∑ a, L τ (x a) ^ 2 := by
      simpa [dotProduct, mulVec, ← sq] using mulVec_dotProduct_mulVec_of_transpose_mul_self A
        (mul_eq_one_comm.1 hA) (fun a => L τ (x a)) fun a => L τ (x a)
    simp only [w, h]
  have hs (σ : S) (x : κ → E) : (∑ a, L σ (x a) ^ 2) ^ 2 ≤ B x ^ 2 :=
    pow_le_pow_left₀ (Finset.sum_nonneg fun a _ => sq_nonneg _) (hB σ x) 2
  have hw1' (σ : S) (x) : w σ x ≤ 1 :=
    (Finset.single_le_sum (f := (w · x)) (fun σ _ => hw0 σ x) (Finset.mem_univ σ)).trans (hw1 x)
  have hi {F : S → (κ → E) → ℝ} (σ : S) (hF : Measurable (F σ)) (hF0 : ∀ x, 0 ≤ F σ x)
      (hF1 : ∀ x, F σ x ≤ B x ^ 2) :
      Integrable (fun x => w σ x * F σ x) (Measure.pi fun _ => μ) := by
    refine hBi.mono' (by have := hwm; fun_prop) (.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (hw0 σ x) (hF0 x))]
    exact (mul_le_of_le_one_left (hF0 x) (hw1' σ x)).trans (hF1 x)
  have hi4 (σ : S) := hi (F := fun σ x => ∑ a, L σ (x a) ^ 4) σ (by fun_prop)
    (fun x => Finset.sum_nonneg fun a _ => by positivity)
    fun x => (sum_pow_four_le_sq_sum_sq _).trans (hs σ x)
  have hi2 (σ : S) := hi (F := fun σ x => (∑ a, L σ (x a) ^ 2) ^ 2) σ (by fun_prop)
    (fun x => sq_nonneg _) (hs σ)
  refine ⟨integrable_finsetSum _ fun σ _ => hi4 σ, ?_⟩
  calc _ = ∑ σ, (Fintype.card κ + 2) *
          ∫ x, w σ x * ∑ a, L σ (x a) ^ 4 ∂(Measure.pi fun _ => μ) := by
        rw [← Finset.mul_sum, ← integral_finsetSum _ fun σ _ => hi4 σ]
    _ = 3 * ∫ x, ∑ σ, w σ x * (∑ a, L σ (x a) ^ 2) ^ 2 ∂(Measure.pi fun _ => μ) := by
        rw [integral_finsetSum _ fun σ _ => hi2 σ, Finset.mul_sum]
        exact Finset.sum_congr rfl fun σ _ =>
          IsGaussian.card_add_two_mul_integral_mul_sum_pow_four hμ (L σ) (hwm σ) (hw0 σ) (hwA σ)
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left (integral_mono (integrable_finsetSum _ fun σ _ => hi2 σ)
          hBi fun x => ?_) (by norm_num)
        refine (Finset.sum_le_sum fun σ _ => mul_le_mul_of_nonneg_left (hs σ x) (hw0 σ x)).trans ?_
        rw [← Finset.sum_mul]
        exact mul_le_of_le_one_left (sq_nonneg _) (hw1 x)

end ProbabilityTheory
