/-
Copyright (c) 2027 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import LeanMachineLearning.ForMathlib.MeasureTheory.Order.MeasurableArg
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.StandardVector.LinearInequalities
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Independence.CharacteristicFunction
import TauCeti.Analysis.Real.Sqrt
import TauCeti.MeasureTheory.Function.LpSeminorm.Comp
import TauCeti.Probability.Distributions.Chi.Gaussian
import TauCeti.Probability.Distributions.Gaussian.MixedMoments

/-!
# The largest norm of a signed sum of Gaussian vectors

Let `x i` be independent standard Gaussian vectors in a Euclidean space `E`, and let `T` be the
maximum of `‖∑ i, σ i • x i‖` over the signs `σ i = ±1`. If one vector `y` is added, then the best
signs for the old vectors and the better sign for `y` give
`T'² ≥ T² + ‖y‖² + 2 |⟪V, y⟫|`, where `‖V‖ = T`. So the mean of `T'²` exceeds the mean of `T²` by at
least `dim E + 2 √(2 / π) 𝔼 T`. By the Gaussian Poincaré inequality the variance of `T` is at most
the number of vectors.

## Main results

* `ProbabilityTheory.measurePreserving_ofLp_stdGaussian_pi`: the coordinates of a standard Gaussian
  vector in an `ℓ²` sum of Euclidean spaces are independent standard Gaussian vectors.
* `ProbabilityTheory.memLp_max_norm_signed_sum`,
  `ProbabilityTheory.integral_sq_max_norm_signed_sum_le`: the second moment of `T` is at most
  `(𝔼 T)²` plus the number of vectors.
* `ProbabilityTheory.integral_sq_max_norm_signed_sum_add_le`,
  `ProbabilityTheory.integral_sq_max_norm_signed_sum_add_sqrt_le`: the recursive inequality, and its
  form for the second moments alone.

No source was found for these statements in this form.
-/

public section

open MeasureTheory
open scoped RealInnerProductSpace NNReal

namespace ProbabilityTheory

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The coordinates of a standard Gaussian vector in an `ℓ²` sum of Euclidean spaces are
independent standard Gaussian vectors. -/
theorem measurePreserving_ofLp_stdGaussian_pi {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)]
    [∀ i, InnerProductSpace ℝ (E i)] [∀ i, FiniteDimensional ℝ (E i)]
    [∀ i, MeasurableSpace (E i)] [∀ i, BorelSpace (E i)] :
    MeasurePreserving (fun x : PiLp 2 E => x.ofLp) (stdGaussian (PiLp 2 E))
      (Measure.pi fun i => stdGaussian (E i)) := by
  refine ⟨by fun_prop, charFun_eq_pi_iff.1 fun t => ?_⟩
  rw [Measure.map_map (by fun_prop) (by fun_prop)]
  simp only [Function.comp_def, WithLp.toLp_ofLp, Measure.map_id', charFun_stdGaussian,
    ← Complex.exp_sum]
  rw [← Finset.sum_div, Finset.sum_neg_distrib, ← Complex.ofReal_pow, PiLp.norm_sq_eq_of_L2]
  push_cast
  rfl

variable [DecidableEq ι]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The largest norm of a signed sum of `n` vectors is a `√n`-Lipschitz function of the family in
the `ℓ²` norm. -/
private theorem lipschitzWith_max_norm_signed_sum :
    LipschitzWith (NNReal.sqrt (Fintype.card ι)) fun x : PiLp 2 fun _ : ι => E =>
      Function.max fun σ : ι → ℤˣ => ‖∑ i, ((σ i : ℤ) : ℝ) • x i‖ := by
  refine LipschitzWith.of_le_add_mul _ fun x y => ?_
  refine Finset.sup'_le _ _ fun σ _ => ?_
  have h1 : ‖∑ i, ((σ i : ℤ) : ℝ) • (x i - y i)‖ ≤ √(Fintype.card ι) * dist x y := by
    have h2 : ∀ i, ‖((σ i : ℤ) : ℝ) • (x i - y i)‖ = ‖x i - y i‖ := fun i => by
      rcases Int.units_eq_one_or (σ i) with h | h <;> simp [h, norm_sub_rev]
    refine (norm_sum_le _ _).trans ?_
    simp only [h2]
    rw [dist_eq_norm, PiLp.norm_eq_of_L2, ← Real.sqrt_mul (Nat.cast_nonneg _)]
    refine Real.le_sqrt_of_sq_le ?_
    simpa using sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i => ‖x i - y i‖)
  have h3 : ∑ i, ((σ i : ℤ) : ℝ) • x i =
      ∑ i, ((σ i : ℤ) : ℝ) • y i + ∑ i, ((σ i : ℤ) : ℝ) • (x i - y i) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [← smul_add, add_sub_cancel]
  rw [h3]
  refine (norm_add_le _ _).trans (add_le_add
    (Function.le_max (fun σ : ι → ℤˣ => ‖∑ i, ((σ i : ℤ) : ℝ) • y i‖) σ) ?_)
  simpa using h1

/-- The largest norm of a signed sum of independent standard Gaussian vectors has a finite second
moment. -/
theorem memLp_max_norm_signed_sum :
    MemLp (fun x : ι → E => Function.max fun σ : ι → ℤˣ => ‖∑ i, ((σ i : ℤ) : ℝ) • x i‖) 2
      (Measure.pi fun _ => stdGaussian E) := by
  have h := measurePreserving_ofLp_stdGaussian_pi (E := fun _ : ι => E)
  have he := (MeasurableEquiv.toLp 2 (ι → E)).symm.measurableEmbedding
  refine h.map_eq ▸ he.memLp_map_measure_iff.2 ?_
  exact (lipschitzWith_max_norm_signed_sum (ι := ι) (E := E)).comp_memLp_of_isFiniteMeasure
    IsGaussian.memLp_two_id

/-- **The second moment of the largest norm** of a signed sum of `n` independent standard Gaussian
vectors exceeds the square of its mean by at most `n`. -/
theorem integral_sq_max_norm_signed_sum_le :
    ∫ x : ι → E, (Function.max fun σ : ι → ℤˣ => ‖∑ i, ((σ i : ℤ) : ℝ) • x i‖) ^ 2
        ∂(Measure.pi fun _ => stdGaussian E) ≤
      (∫ x : ι → E, Function.max (fun σ : ι → ℤˣ => ‖∑ i, ((σ i : ℤ) : ℝ) • x i‖)
        ∂(Measure.pi fun _ => stdGaussian E)) ^ 2 + Fintype.card ι := by
  have h := measurePreserving_ofLp_stdGaussian_pi (E := fun _ : ι => E)
  have he := (MeasurableEquiv.toLp 2 (ι → E)).symm.measurableEmbedding
  rw [← h.integral_comp he, ← h.integral_comp he]
  simpa using (lipschitzWith_max_norm_signed_sum (ι := ι) (E := E)).integral_sq_stdGaussian_le.2

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- One more vector `y`, with the better of its two signs. -/
private theorem sq_max_norm_signed_sum_cons_ge {k : ℕ} (y : E) (x : Fin k → E) {σ : Fin k → ℤˣ}
    (hσ : ‖∑ i, ((σ i : ℤ) : ℝ) • x i‖ =
      Function.max fun σ : Fin k → ℤˣ => ‖∑ i, ((σ i : ℤ) : ℝ) • x i‖) :
    (Function.max fun σ : Fin k → ℤˣ => ‖∑ i, ((σ i : ℤ) : ℝ) • x i‖) ^ 2 + ‖y‖ ^ 2 +
        2 * |⟪∑ i, ((σ i : ℤ) : ℝ) • x i, y⟫| ≤
      (Function.max fun σ : Fin (k + 1) → ℤˣ =>
        ‖∑ i, ((σ i : ℤ) : ℝ) • (Fin.cons y x : Fin (k + 1) → E) i‖) ^ 2 := by
  rw [← hσ]
  set V := ∑ i, ((σ i : ℤ) : ℝ) • x i with hV
  have key (s : ℤˣ) : ‖V + ((s : ℤ) : ℝ) • y‖ ^ 2 ≤
      (Function.max fun σ : Fin (k + 1) → ℤˣ =>
        ‖∑ i, ((σ i : ℤ) : ℝ) • (Fin.cons y x : Fin (k + 1) → E) i‖) ^ 2 := by
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    have h := Function.le_max (fun σ : Fin (k + 1) → ℤˣ =>
      ‖∑ i, ((σ i : ℤ) : ℝ) • (Fin.cons y x : Fin (k + 1) → E) i‖) (Fin.cons s σ)
    simpa only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, ← hV, add_comm] using h
  have h1 := key 1
  have h2 := key (-1)
  simp only [Units.val_one, Int.cast_one, one_smul, Units.val_neg, Int.cast_neg, neg_smul,
    norm_add_sq_real, inner_neg_right, norm_neg] at h1 h2
  rcases abs_cases ⟪V, y⟫ with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> linarith

/-- **One more vector.** Let `T k` be the largest norm of a signed sum of `k` independent standard
Gaussian vectors in `E`. Then `𝔼 T (k + 1)² ≥ 𝔼 T k² + dim E + 2 √(2 / π) 𝔼 T k`. -/
theorem integral_sq_max_norm_signed_sum_add_le (k : ℕ) :
    ∫ x : Fin k → E, (Function.max fun σ : Fin k → ℤˣ => ‖∑ i, ((σ i : ℤ) : ℝ) • x i‖) ^ 2
        ∂(Measure.pi fun _ => stdGaussian E) + Module.finrank ℝ E +
      2 * √(2 / Real.pi) * ∫ x : Fin k → E,
        Function.max (fun σ : Fin k → ℤˣ => ‖∑ i, ((σ i : ℤ) : ℝ) • x i‖)
          ∂(Measure.pi fun _ => stdGaussian E) ≤
    ∫ x : Fin (k + 1) → E,
      (Function.max fun σ : Fin (k + 1) → ℤˣ => ‖∑ i, ((σ i : ℤ) : ℝ) • x i‖) ^ 2
        ∂(Measure.pi fun _ => stdGaussian E) := by
  have hT := memLp_max_norm_signed_sum (ι := Fin k) (E := E)
  have hT' := memLp_max_norm_signed_sum (ι := Fin (k + 1)) (E := E)
  have hmp := (measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) => stdGaussian E) 0).symm
  have hi := (hmp.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).2 hT'.integrable_sq
  have hcons (z : E × (Fin k → E)) :
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => E) 0).symm z = Fin.cons z.1 z.2 := by
    funext i
    cases i using Fin.cases <;> simp [MeasurableEquiv.piFinSuccAbove, Fin.insertNthEquiv]
  simp only [Function.comp_def, hcons] at hi
  rw [← hmp.integral_comp (MeasurableEquiv.measurableEmbedding _)]
  simp only [hcons]
  rw [integral_prod_symm _ hi]
  have hi1 := hT.integrable_sq
  have hi2 := (hT.integrable one_le_two).const_mul (2 * √(2 / Real.pi))
  have e : ∫ x : Fin k → E, ((Function.max fun σ : Fin k → ℤˣ =>
      ‖∑ i, ((σ i : ℤ) : ℝ) • x i‖) ^ 2 + Module.finrank ℝ E + 2 * √(2 / Real.pi) *
        Function.max (fun σ : Fin k → ℤˣ => ‖∑ i, ((σ i : ℤ) : ℝ) • x i‖))
          ∂(Measure.pi fun _ => stdGaussian E) = _ :=
    integral_add (hi1.add (integrable_const _)) hi2
  rw [integral_const_mul, integral_add hi1 (integrable_const _), integral_const] at e
  simp only [probReal_univ, one_smul] at e
  rw [← e]
  refine integral_mono_ae ((hi1.add (integrable_const _)).add hi2) hi.integral_prod_right ?_
  filter_upwards [hi.prod_left_ae] with x hx
  obtain ⟨σ, hσ⟩ := exists_argmax fun σ : Fin k → ℤˣ => ‖∑ i, ((σ i : ℤ) : ℝ) • x i‖
  have i1 : Integrable (fun y : E => ‖y‖ ^ 2) (stdGaussian E) :=
    (IsGaussian.memLp_two_id (μ := stdGaussian E)).integrable_norm_pow two_ne_zero
  have i2 : Integrable (fun y : E => |⟪∑ i, ((σ i : ℤ) : ℝ) • x i, y⟫|) (stdGaussian E) :=
    ((IsGaussian.integrable_id (μ := stdGaussian E)).const_inner _).abs
  have h := integral_mono (((integrable_const _).add i1).add (i2.const_mul 2)) hx fun y =>
    sq_max_norm_signed_sum_cons_ge y x hσ
  refine le_trans (le_of_eq ?_) h
  rw [integral_add' ((integrable_const _).add i1) (i2.const_mul 2),
    integral_add' (integrable_const _) i1, integral_const, integral_const_mul,
    TauCeti.Probability.integral_norm_sq_stdGaussian,
    TauCeti.Probability.integral_abs_inner_stdGaussian, hσ]
  simp only [probReal_univ, one_smul]
  ring

/-- **One more vector, for the second moments.** Let `R k` be the second moment of the largest norm
of a signed sum of `k` independent standard Gaussian vectors in `E`. Then
`R (k + 1) ≥ R k + dim E + 2 √(2 / π) (√(R k) - √k)`. -/
theorem integral_sq_max_norm_signed_sum_add_sqrt_le (k : ℕ) :
    ∫ x : Fin k → E, (Function.max fun σ : Fin k → ℤˣ => ‖∑ i, ((σ i : ℤ) : ℝ) • x i‖) ^ 2
        ∂(Measure.pi fun _ => stdGaussian E) + Module.finrank ℝ E +
      2 * √(2 / Real.pi) * (√(∫ x : Fin k → E,
        (Function.max fun σ : Fin k → ℤˣ => ‖∑ i, ((σ i : ℤ) : ℝ) • x i‖) ^ 2
          ∂(Measure.pi fun _ => stdGaussian E)) - √k) ≤
    ∫ x : Fin (k + 1) → E,
      (Function.max fun σ : Fin (k + 1) → ℤˣ => ‖∑ i, ((σ i : ℤ) : ℝ) • x i‖) ^ 2
        ∂(Measure.pi fun _ => stdGaussian E) := by
  have h2 := integral_sq_max_norm_signed_sum_le (ι := Fin k) (E := E)
  have h3 : 0 ≤ ∫ x : Fin k → E,
      Function.max (fun σ : Fin k → ℤˣ => ‖∑ i, ((σ i : ℤ) : ℝ) • x i‖)
        ∂(Measure.pi fun _ => stdGaussian E) :=
    integral_nonneg fun x => (norm_nonneg _).trans
      (Function.le_max (fun σ : Fin k → ℤˣ => ‖∑ i, ((σ i : ℤ) : ℝ) • x i‖) 1)
  rw [Fintype.card_fin] at h2
  have h4 := (Real.sqrt_le_sqrt h2).trans (Real.sqrt_add_le_add_sqrt _ _)
  rw [Real.sqrt_sq h3] at h4
  exact (add_le_add_right (mul_le_mul_of_nonneg_left (sub_le_iff_le_add.2 h4) (by positivity))
    _).trans (integral_sq_max_norm_signed_sum_add_le k)

end ProbabilityTheory
