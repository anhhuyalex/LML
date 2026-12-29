/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Probability.Moments.ReweightedMean
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Probability.Moments.Covariance
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Moment.CauchySchwarz
public import Mathlib.Probability.Moments.Variance

/-!
# Reweighting a measure by an independent random density

Let `μ` be a probability measure on `E` and let `w x : E → ℝ` be a random weight, where `x` has
law `ν` and is independent of everything that `μ` depends on. Reweighting `μ` by `w x` moves the
mean of `F` by `cov(F, w x) / ∫ w x`. The Cauchy--Schwarz inequality for each fixed `x` bounds the
square of the covariance by `Var F * Var (w x)`. The average over `x` is much smaller if the
functions `w x` point in many different directions: it is at most `Var F * V`, where `V` bounds the
variances of the mixtures `∫ g(x) w x dν(x)` with `∫ g² dν ≤ 1`.

If Lipschitz functions satisfy `Var G ≤ c * Lip(G)²` (for instance if `μ` is strongly log-concave),
then `V = c * Q`, where `Q` bounds the second moment of the gradient of `w x` in every fixed
direction. In dimension `d` the full square of the gradient can be `d` times larger than `Q`.

## Main results

* `MeasureTheory.integral_covariance_sq_le_variance_mul`: the bound for the average square of the
  covariance, by duality.
* `MeasureTheory.variance_integral_mul_le_of_lipschitz`: the bound `V = c * Q`.
* `MeasureTheory.integral_covariance_sq_le_of_lipschitz`: the two bounds together.
* `MeasureTheory.integral_sq_reweighted_mean_sub_le`: the mean square of the change of `∫ F dμ`.
* `MeasureTheory.integral_covariance_pow_four_le_of_lipschitz`,
  `MeasureTheory.integral_pow_four_reweighted_mean_sub_le`: the same for fourth moments.
* `MeasureTheory.norm_reweighted_mean_sub_sq_le`: the change of the mean of a Lipschitz map with
  values in an inner product space, for one weight.
* `MeasureTheory.integral_sq_norm_sq_reweighted_mean_sub_le`: the mean square of the change of
  `‖∫ T dμ‖²` for such a map `T`.

The random element `x` takes finitely many values, so no joint measurability is needed.
-/

@[expose] public section

open ProbabilityTheory
open scoped RealInnerProductSpace

namespace MeasureTheory

variable {X E : Type*} [MeasurableSpace X] [Finite X] [MeasurableSingletonClass X]
  {ν : Measure X} [IsFiniteMeasure ν] [MeasurableSpace E] {μ : Measure E}

/-- The covariance with a mixture is the mixture of the covariances. -/
theorem covariance_integral_mul_eq [IsFiniteMeasure μ] {F : E → ℝ} (hF : MemLp F 2 μ)
    {Φ : X → E → ℝ} (hΦ : ∀ x, MemLp (Φ x) 2 μ) (g : X → ℝ) :
    cov[F, fun z => ∫ x, g x * Φ x z ∂ν; μ] = ∫ x, g x * cov[F, Φ x; μ] ∂ν := by
  have := Fintype.ofFinite X
  simp only [integral_fintype .of_finite, smul_eq_mul]
  have h : (fun z => ∑ x, ν.real {x} * (g x * Φ x z)) =
      ∑ x, fun z => (ν.real {x} * g x) * Φ x z := by
    funext z; simp [Finset.sum_apply, mul_assoc]
  rw [h, covariance_sum_right (fun x => (hΦ x).const_mul _) hF]
  exact Finset.sum_congr rfl fun x _ => by rw [covariance_const_mul_right]; ring

/-- **The covariance with an independent random function, by duality.** If every mixture
`∫ g(x) Φ x dν(x)` has variance at most `V * ∫ g² dν`, then the average over `x` of `cov(F, Φ x)²`
is at most `Var F * V`. Take `g x = cov(F, Φ x)`: the average `S` is the covariance of `F` with the
mixture, so `S² ≤ Var F * V * S`. -/
theorem integral_covariance_sq_le_variance_mul [IsFiniteMeasure μ] {F : E → ℝ}
    (hF : MemLp F 2 μ) {Φ : X → E → ℝ} (hΦ : ∀ x, MemLp (Φ x) 2 μ) {V : ℝ} (hV : 0 ≤ V)
    (hmix : ∀ g : X → ℝ, Var[fun z => ∫ x, g x * Φ x z ∂ν; μ] ≤ V * ∫ x, g x ^ 2 ∂ν) :
    ∫ x, cov[F, Φ x; μ] ^ 2 ∂ν ≤ Var[F; μ] * V := by
  set S := ∫ x, cov[F, Φ x; μ] ^ 2 ∂ν with hS
  have hS0 : 0 ≤ S := integral_nonneg fun x => sq_nonneg _
  have hG : MemLp (fun z => ∫ x, cov[F, Φ x; μ] * Φ x z ∂ν) 2 μ := by
    have := Fintype.ofFinite X
    simp only [integral_fintype .of_finite, smul_eq_mul]
    exact memLp_finsetSum _ fun x _ => ((hΦ x).const_mul _).const_mul _
  have hcov : S = cov[F, fun z => ∫ x, cov[F, Φ x; μ] * Φ x z ∂ν; μ] := by
    rw [covariance_integral_mul_eq hF hΦ, hS]
    exact integral_congr_ae (.of_forall fun x => sq _)
  have hsq : S * S ≤ Var[F; μ] * V * S := by
    have h := pow_le_pow_left₀ (abs_nonneg _)
      (abs_covariance_le_sqrt_variance_mul_sqrt_variance hF hG) 2
    rw [← hcov, mul_pow, Real.sq_sqrt (variance_nonneg _ _)] at h
    rw [Real.sq_sqrt (variance_nonneg _ _), sq_abs, sq] at h
    calc S * S ≤ _ := h
      _ ≤ Var[F; μ] * (V * S) := mul_le_mul_of_nonneg_left (hmix _) (variance_nonneg _ _)
      _ = _ := by ring
  rcases hS0.eq_or_lt with h0 | hpos
  · rw [← h0]; exact mul_nonneg (variance_nonneg _ _) hV
  · exact le_of_mul_le_mul_right hsq hpos

variable [NormedAddCommGroup E]

/-- The constant of a Poincaré inequality for Lipschitz functions is nonnegative. -/
private lemma nonneg_of_variance_le {B : Set E} {c : ℝ}
    (hμ : ∀ (G : E → ℝ) (A : ℝ), 0 ≤ A → (∀ y ∈ B, ∀ z ∈ B, |G y - G z| ≤ A * ‖y - z‖) →
      Var[G; μ] ≤ c * A ^ 2) : 0 ≤ c := by
  simpa using (variance_nonneg (fun _ => (0 : ℝ)) μ).trans (hμ _ 1 zero_le_one (by simp))

variable [InnerProductSpace ℝ E]

/-- **Mixtures of random functions with a bounded second moment of the gradient in every
direction.** Let `B` be convex, let `Φ x` have gradient `d x z` at the points `z` of `B`, and let
`∫ ⟪d x z, v⟫² dν(x) ≤ Q ‖v‖²` for every direction `v`. If functions that are `A`-Lipschitz on `B`
have variance at most `c A²`, then `∫ g(x) Φ x dν(x)` has variance at most `c Q ∫ g² dν`. -/
theorem variance_integral_mul_le_of_lipschitz {B : Set E} (hB : Convex ℝ B) {c : ℝ}
    (hμ : ∀ (G : E → ℝ) (A : ℝ), 0 ≤ A → (∀ y ∈ B, ∀ z ∈ B, |G y - G z| ≤ A * ‖y - z‖) →
      Var[G; μ] ≤ c * A ^ 2)
    {Φ : X → E → ℝ} {d : X → E → E}
    (hd : ∀ x, ∀ z ∈ B, HasFDerivWithinAt (Φ x) (innerSL ℝ (d x z)) B z) {Q : ℝ} (hQ : 0 ≤ Q)
    (hdQ : ∀ z ∈ B, ∀ v, ∫ x, ⟪d x z, v⟫ ^ 2 ∂ν ≤ Q * ‖v‖ ^ 2) (g : X → ℝ) :
    Var[fun z => ∫ x, g x * Φ x z ∂ν; μ] ≤ c * Q * ∫ x, g x ^ 2 ∂ν := by
  have := Fintype.ofFinite X
  have hg0 : 0 ≤ ∫ x, g x ^ 2 ∂ν := integral_nonneg fun x => sq_nonneg _
  have hsum : ∀ f : X → ℝ, ∫ x, f x ∂ν = ∑ x, ν.real {x} * f x := fun f => by
    simp only [integral_fintype .of_finite, smul_eq_mul]
  have hder : ∀ z ∈ B, HasFDerivWithinAt (fun z => ∫ x, g x * Φ x z ∂ν)
      (∑ x, (ν.real {x} * g x) • innerSL ℝ (d x z)) B z := fun z hz => by
    simp only [hsum, ← mul_assoc]
    exact HasFDerivWithinAt.fun_sum fun x _ => (hd x z hz).const_mul _
  have hnorm : ∀ z ∈ B, ‖∑ x, (ν.real {x} * g x) • innerSL ℝ (d x z)‖ ≤
      √(Q * ∫ x, g x ^ 2 ∂ν) := fun z hz => by
    refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun v => ?_
    have happ : (∑ x, (ν.real {x} * g x) • innerSL ℝ (d x z)) v =
        ∫ x, g x * ⟪d x z, v⟫ ∂ν := by
      rw [hsum]; simp [mul_assoc]
    have hCS := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq (μ := ν) (f := g)
      (g := fun x => ⟪d x z, v⟫) .of_discrete .of_discrete
    rw [happ, Real.norm_eq_abs]
    refine abs_le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    calc _ ≤ _ := hCS
      _ ≤ (∫ x, g x ^ 2 ∂ν) * (Q * ‖v‖ ^ 2) := mul_le_mul_of_nonneg_left (hdQ z hz v) hg0
      _ = _ := by ring
  refine (hμ _ (√(Q * ∫ x, g x ^ 2 ∂ν)) (Real.sqrt_nonneg _) fun y hy z hz => ?_).trans_eq
    (by rw [Real.sq_sqrt (by positivity)]; ring)
  simpa only [Real.norm_eq_abs] using
    hB.norm_image_sub_le_of_norm_hasFDerivWithin_le hder hnorm hz hy

/-- **The covariance with an independent random function whose gradient has a bounded second
moment in every direction.** In the setting of `variance_integral_mul_le_of_lipschitz`, the average
over `x` of `cov(F, Φ x)²` is at most `Var F * (c Q)`. -/
theorem integral_covariance_sq_le_of_lipschitz [IsFiniteMeasure μ] {B : Set E} (hB : Convex ℝ B)
    {c : ℝ}
    (hμ : ∀ (G : E → ℝ) (A : ℝ), 0 ≤ A → (∀ y ∈ B, ∀ z ∈ B, |G y - G z| ≤ A * ‖y - z‖) →
      Var[G; μ] ≤ c * A ^ 2)
    {F : E → ℝ} (hF : MemLp F 2 μ) {Φ : X → E → ℝ} (hΦ : ∀ x, MemLp (Φ x) 2 μ) {d : X → E → E}
    (hd : ∀ x, ∀ z ∈ B, HasFDerivWithinAt (Φ x) (innerSL ℝ (d x z)) B z) {Q : ℝ} (hQ : 0 ≤ Q)
    (hdQ : ∀ z ∈ B, ∀ v, ∫ x, ⟪d x z, v⟫ ^ 2 ∂ν ≤ Q * ‖v‖ ^ 2) :
    ∫ x, cov[F, Φ x; μ] ^ 2 ∂ν ≤ Var[F; μ] * (c * Q) :=
  integral_covariance_sq_le_variance_mul hF hΦ (mul_nonneg (nonneg_of_variance_le hμ) hQ)
    (variance_integral_mul_le_of_lipschitz hB hμ hd hQ hdQ)

/-- **Reweighting by an independent random density.** Let `w x` be a random weight whose gradient
has second moment at most `Q` in every direction, and whose mean `∫ w x dμ` is at least `a > 0`.
If functions that are `A`-Lipschitz on the convex set `B` have variance at most `c A²`, then the
mean square of the change of `∫ F dμ` under the reweighting by `w x` is at most
`Var F * (c Q) / a²`. -/
theorem integral_sq_reweighted_mean_sub_le [IsProbabilityMeasure μ] {B : Set E}
    (hB : Convex ℝ B) {c : ℝ}
    (hμ : ∀ (G : E → ℝ) (A : ℝ), 0 ≤ A → (∀ y ∈ B, ∀ z ∈ B, |G y - G z| ≤ A * ‖y - z‖) →
      Var[G; μ] ≤ c * A ^ 2)
    {F : E → ℝ} (hF : MemLp F 2 μ) {w : X → E → ℝ} (hw : ∀ x, MemLp (w x) 2 μ) {d : X → E → E}
    (hd : ∀ x, ∀ z ∈ B, HasFDerivWithinAt (w x) (innerSL ℝ (d x z)) B z) {Q : ℝ} (hQ : 0 ≤ Q)
    (hdQ : ∀ z ∈ B, ∀ v, ∫ x, ⟪d x z, v⟫ ^ 2 ∂ν ≤ Q * ‖v‖ ^ 2) {a : ℝ} (ha : 0 < a)
    (hwa : ∀ x, a ≤ ∫ z, w x z ∂μ) :
    ∫ x, ((∫ z, F z * w x z ∂μ) / ∫ z, w x z ∂μ - ∫ z, F z ∂μ) ^ 2 ∂ν ≤
      Var[F; μ] * (c * Q) / a ^ 2 := by
  have hpt : ∀ x, ((∫ z, F z * w x z ∂μ) / ∫ z, w x z ∂μ - ∫ z, F z ∂μ) ^ 2 ≤
      cov[F, w x; μ] ^ 2 / a ^ 2 := fun x => by
    rw [integral_mul_div_integral_sub_integral_eq_covariance_div hF (hw x)
      (ha.trans_le (hwa x)), div_pow]
    gcongr
    exact hwa x
  calc _ ≤ ∫ x, cov[F, w x; μ] ^ 2 / a ^ 2 ∂ν := integral_mono .of_finite .of_finite hpt
    _ = (∫ x, cov[F, w x; μ] ^ 2 ∂ν) / a ^ 2 := integral_div _ _
    _ ≤ _ := div_le_div_of_nonneg_right
      (integral_covariance_sq_le_of_lipschitz hB hμ hF hw hd hQ hdQ) (by positivity)

/-- **The fourth moment of the covariance with an independent random function.** In the setting of
`integral_covariance_sq_le_of_lipschitz`, let `∫ ⟪d x z, v⟫⁴ dν(x) ≤ Q ‖v‖⁴`. Then the average over
`x` of `cov(F, Φ x)⁴` is at most `(c Var F)² Q`. This is the second-moment bound for the measure `ν`
with density `cov(F, Φ x)²`. -/
theorem integral_covariance_pow_four_le_of_lipschitz [IsFiniteMeasure μ] {B : Set E}
    (hB : Convex ℝ B) {c : ℝ}
    (hμ : ∀ (G : E → ℝ) (A : ℝ), 0 ≤ A → (∀ y ∈ B, ∀ z ∈ B, |G y - G z| ≤ A * ‖y - z‖) →
      Var[G; μ] ≤ c * A ^ 2)
    {F : E → ℝ} (hF : MemLp F 2 μ) {Φ : X → E → ℝ} (hΦ : ∀ x, MemLp (Φ x) 2 μ) {d : X → E → E}
    (hd : ∀ x, ∀ z ∈ B, HasFDerivWithinAt (Φ x) (innerSL ℝ (d x z)) B z) {Q : ℝ} (hQ : 0 ≤ Q)
    (hdQ : ∀ z ∈ B, ∀ v, ∫ x, ⟪d x z, v⟫ ^ 4 ∂ν ≤ Q * ‖v‖ ^ 4) :
    ∫ x, cov[F, Φ x; μ] ^ 4 ∂ν ≤ (c * Var[F; μ]) ^ 2 * Q := by
  set S := ∫ x, cov[F, Φ x; μ] ^ 4 ∂ν with hS
  have hS0 : 0 ≤ S := integral_nonneg fun x => by positivity
  let g : X → NNReal := fun x => ⟨cov[F, Φ x; μ] ^ 2, sq_nonneg _⟩
  have hfin : IsFiniteMeasure (ν.withDensity fun x => (g x : ENNReal)) := by
    have h := isFiniteMeasure_withDensity_ofReal (μ := ν) (f := fun x => cov[F, Φ x; μ] ^ 2)
      (Integrable.of_finite).2
    simp only [ENNReal.ofReal_eq_coe_nnreal (sq_nonneg _)] at h
    exact h
  have hint : ∀ f : X → ℝ, ∫ x, f x ∂ν.withDensity (fun x => (g x : ENNReal)) =
      ∫ x, cov[F, Φ x; μ] ^ 2 * f x ∂ν := fun f =>
    integral_withDensity_eq_integral_smul .of_discrete f
  have h := integral_covariance_sq_le_of_lipschitz (ν := ν.withDensity fun x => (g x : ENNReal))
    hB hμ hF hΦ hd (Real.sqrt_nonneg (S * Q)) fun z hz v => by
      have hCS := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq (μ := ν)
        (f := fun x => cov[F, Φ x; μ] ^ 2) (g := fun x => ⟪d x z, v⟫ ^ 2) .of_discrete .of_discrete
      simp only [← pow_mul] at hCS
      rw [hint]
      calc _ ≤ √(S * Q * (‖v‖ ^ 2) ^ 2) := Real.le_sqrt_of_sq_le (hCS.trans (by
            rw [← pow_mul, mul_assoc]
            exact mul_le_mul_of_nonneg_left (hdQ z hz v) hS0))
        _ = _ := by rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  rw [hint] at h
  simp only [← pow_add] at h
  rw [← hS, Real.sqrt_mul hS0] at h
  have h1 : √S * √S ≤ c * Var[F; μ] * √Q * √S := by
    rw [Real.mul_self_sqrt hS0]
    exact h.trans_eq (by ring)
  have h2 : √S ≤ c * Var[F; μ] * √Q := by
    rcases (Real.sqrt_nonneg S).eq_or_lt with h0 | hpos
    · rw [← h0]
      exact mul_nonneg (mul_nonneg (nonneg_of_variance_le hμ) (variance_nonneg _ _))
        (Real.sqrt_nonneg _)
    · exact le_of_mul_le_mul_right h1 hpos
  calc S = √S ^ 2 := (Real.sq_sqrt hS0).symm
    _ ≤ (c * Var[F; μ] * √Q) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h2 2
    _ = _ := by rw [mul_pow, Real.sq_sqrt hQ]

/-- **Reweighting by an independent random density, fourth moments.** In the setting of
`integral_sq_reweighted_mean_sub_le`, let the gradient of `w x` have fourth moment at most `Q` in
every direction. Then the fourth moment of the change of `∫ F dμ` under the reweighting by `w x` is
at most `(c Var F)² Q / a⁴`. -/
theorem integral_pow_four_reweighted_mean_sub_le [IsProbabilityMeasure μ] {B : Set E}
    (hB : Convex ℝ B) {c : ℝ}
    (hμ : ∀ (G : E → ℝ) (A : ℝ), 0 ≤ A → (∀ y ∈ B, ∀ z ∈ B, |G y - G z| ≤ A * ‖y - z‖) →
      Var[G; μ] ≤ c * A ^ 2)
    {F : E → ℝ} (hF : MemLp F 2 μ) {w : X → E → ℝ} (hw : ∀ x, MemLp (w x) 2 μ) {d : X → E → E}
    (hd : ∀ x, ∀ z ∈ B, HasFDerivWithinAt (w x) (innerSL ℝ (d x z)) B z) {Q : ℝ} (hQ : 0 ≤ Q)
    (hdQ : ∀ z ∈ B, ∀ v, ∫ x, ⟪d x z, v⟫ ^ 4 ∂ν ≤ Q * ‖v‖ ^ 4) {a : ℝ} (ha : 0 < a)
    (hwa : ∀ x, a ≤ ∫ z, w x z ∂μ) :
    ∫ x, ((∫ z, F z * w x z ∂μ) / ∫ z, w x z ∂μ - ∫ z, F z ∂μ) ^ 4 ∂ν ≤
      (c * Var[F; μ]) ^ 2 * Q / a ^ 4 := by
  have hpt : ∀ x, ((∫ z, F z * w x z ∂μ) / ∫ z, w x z ∂μ - ∫ z, F z ∂μ) ^ 4 ≤
      cov[F, w x; μ] ^ 4 / a ^ 4 := fun x => by
    rw [integral_mul_div_integral_sub_integral_eq_covariance_div hF (hw x)
      (ha.trans_le (hwa x)), div_pow]
    gcongr
    exact hwa x
  calc _ ≤ ∫ x, cov[F, w x; μ] ^ 4 / a ^ 4 ∂ν := integral_mono .of_finite .of_finite hpt
    _ = (∫ x, cov[F, w x; μ] ^ 4 ∂ν) / a ^ 4 := integral_div _ _
    _ ≤ _ := div_le_div_of_nonneg_right
      (integral_covariance_pow_four_le_of_lipschitz hB hμ hF hw hd hQ hdQ) (by positivity)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

omit [InnerProductSpace ℝ E] in
/-- **The change of the mean of a Lipschitz map under a reweighting.** If functions that are
`A`-Lipschitz on `B` have variance at most `c A²`, `T` is `A`-Lipschitz on `B` with values in an
inner product space, and `∫ w dμ > 0`, then the reweighted mean of `T` is within
`√(c A² Var w) / ∫ w dμ` of its mean. The dimension of the space does not appear. -/
theorem norm_reweighted_mean_sub_sq_le [IsProbabilityMeasure μ] {B : Set E} {c : ℝ}
    (hμ : ∀ (G : E → ℝ) (A : ℝ), 0 ≤ A → (∀ y ∈ B, ∀ z ∈ B, |G y - G z| ≤ A * ‖y - z‖) →
      Var[G; μ] ≤ c * A ^ 2)
    {T : E → H} (hT : MemLp T 2 μ) {A : ℝ} (hA : 0 ≤ A)
    (hlip : ∀ y ∈ B, ∀ z ∈ B, ‖T y - T z‖ ≤ A * ‖y - z‖) {w : E → ℝ} (hw : MemLp w 2 μ)
    (hpos : 0 < ∫ z, w z ∂μ) :
    ‖(∫ z, w z ∂μ)⁻¹ • ∫ z, w z • T z ∂μ - ∫ z, T z ∂μ‖ ^ 2 ≤
      c * A ^ 2 * Var[w; μ] / (∫ z, w z ∂μ) ^ 2 := by
  set D := (∫ z, w z ∂μ)⁻¹ • ∫ z, w z • T z ∂μ - ∫ z, T z ∂μ with hD
  have hTD : MemLp (fun z => ⟪D, T z⟫) 2 μ := hT.const_inner D
  have hwT : Integrable (fun z => w z • T z) μ := memLp_one_iff_integrable.1 (hw.smul hT)
  have hinner : ‖D‖ ^ 2 = cov[fun z => ⟪D, T z⟫, w; μ] / ∫ z, w z ∂μ := by
    rw [← integral_mul_div_integral_sub_integral_eq_covariance_div hTD hw hpos,
      integral_inner (hT.integrable (by norm_num)), ← real_inner_self_eq_norm_sq]
    conv_lhs => rw [hD, inner_sub_right, ← hD]
                rw [inner_smul_right, ← integral_inner hwT]
    simp only [inner_smul_right, mul_comm, div_eq_mul_inv]
  have hvar : Var[fun z => ⟪D, T z⟫; μ] ≤ c * A ^ 2 * ‖D‖ ^ 2 := by
    refine (hμ _ (‖D‖ * A) (by positivity) fun y hy z hz => ?_).trans_eq (by ring)
    rw [← inner_sub_right]
    calc |⟪D, T y - T z⟫| ≤ ‖D‖ * ‖T y - T z‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖D‖ * A * ‖y - z‖ := by
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hlip y hy z hz) (norm_nonneg _)
  have hsq : ‖D‖ ^ 2 * ‖D‖ ^ 2 ≤ c * A ^ 2 * Var[w; μ] / (∫ z, w z ∂μ) ^ 2 * ‖D‖ ^ 2 := by
    have h := pow_le_pow_left₀ (abs_nonneg _)
      (abs_covariance_le_sqrt_variance_mul_sqrt_variance hTD hw) 2
    rw [mul_pow, Real.sq_sqrt (variance_nonneg _ _), Real.sq_sqrt (variance_nonneg _ _),
      sq_abs] at h
    calc ‖D‖ ^ 2 * ‖D‖ ^ 2 = cov[fun z => ⟪D, T z⟫, w; μ] ^ 2 / (∫ z, w z ∂μ) ^ 2 := by
          rw [← sq, hinner, div_pow]
      _ ≤ c * A ^ 2 * ‖D‖ ^ 2 * Var[w; μ] / (∫ z, w z ∂μ) ^ 2 :=
        div_le_div_of_nonneg_right
          (h.trans (mul_le_mul_of_nonneg_right hvar (variance_nonneg _ _))) (by positivity)
      _ = _ := by ring
  rcases (sq_nonneg ‖D‖).eq_or_lt with h0 | h0
  · rw [← h0]
    exact div_nonneg (mul_nonneg (mul_nonneg (nonneg_of_variance_le hμ) (sq_nonneg _))
      (variance_nonneg _ _)) (sq_nonneg _)
  · exact le_of_mul_le_mul_right hsq h0

/-- **The change of the squared norm of a mean under an independent random reweighting.** Let `T`
be `A`-Lipschitz on `B` with `‖∫ T dμ‖ ≤ R`. Under the hypotheses of
`integral_sq_reweighted_mean_sub_le`, the mean square of the change of `‖∫ T dμ‖²` is at most
`8 c² A² R² Q / a² + 2 c² A⁴ S / a⁴`, where `S` bounds the mean of `(Var (w x))²`. The first term
comes from the scalar function `⟪∫ T dμ, T z⟫`. -/
theorem integral_sq_norm_sq_reweighted_mean_sub_le [IsProbabilityMeasure μ] {B : Set E}
    (hB : Convex ℝ B) {c : ℝ}
    (hμ : ∀ (G : E → ℝ) (A : ℝ), 0 ≤ A → (∀ y ∈ B, ∀ z ∈ B, |G y - G z| ≤ A * ‖y - z‖) →
      Var[G; μ] ≤ c * A ^ 2)
    {T : E → H} (hT : MemLp T 2 μ) {A R : ℝ} (hA : 0 ≤ A)
    (hlip : ∀ y ∈ B, ∀ z ∈ B, ‖T y - T z‖ ≤ A * ‖y - z‖) (hR : ‖∫ z, T z ∂μ‖ ≤ R)
    {w : X → E → ℝ} (hw : ∀ x, MemLp (w x) 2 μ) {d : X → E → E}
    (hd : ∀ x, ∀ z ∈ B, HasFDerivWithinAt (w x) (innerSL ℝ (d x z)) B z) {Q : ℝ} (hQ : 0 ≤ Q)
    (hdQ : ∀ z ∈ B, ∀ v, ∫ x, ⟪d x z, v⟫ ^ 2 ∂ν ≤ Q * ‖v‖ ^ 2) {a : ℝ} (ha : 0 < a)
    (hwa : ∀ x, a ≤ ∫ z, w x z ∂μ) {S : ℝ} (hS : ∫ x, Var[w x; μ] ^ 2 ∂ν ≤ S) :
    ∫ x, (‖(∫ z, w x z ∂μ)⁻¹ • ∫ z, w x z • T z ∂μ‖ ^ 2 - ‖∫ z, T z ∂μ‖ ^ 2) ^ 2 ∂ν ≤
      8 * c ^ 2 * A ^ 2 * R ^ 2 * Q / a ^ 2 + 2 * c ^ 2 * A ^ 4 * S / a ^ 4 := by
  have hc := nonneg_of_variance_le hμ
  set b := ∫ z, T z ∂μ with hb
  have hF : MemLp (fun z => ⟪b, T z⟫) 2 μ := hT.const_inner b
  have hvar : Var[fun z => ⟪b, T z⟫; μ] ≤ c * (R * A) ^ 2 := by
    have hR0 : 0 ≤ R := (norm_nonneg _).trans hR
    refine hμ _ _ (by positivity) fun y hy z hz => ?_
    rw [← inner_sub_right]
    calc |⟪b, T y - T z⟫| ≤ ‖b‖ * ‖T y - T z‖ := abs_real_inner_le_norm _ _
      _ ≤ R * (A * ‖y - z‖) := mul_le_mul hR (hlip y hy z hz) (norm_nonneg _) hR0
      _ = _ := by ring
  have h1 := (integral_sq_reweighted_mean_sub_le hB hμ hF hw hd hQ hdQ ha hwa).trans
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hvar (mul_nonneg hc hQ))
      (sq_nonneg a))
  have hpt : ∀ x, (‖(∫ z, w x z ∂μ)⁻¹ • ∫ z, w x z • T z ∂μ‖ ^ 2 - ‖b‖ ^ 2) ^ 2 ≤
      8 * ((∫ z, ⟪b, T z⟫ * w x z ∂μ) / ∫ z, w x z ∂μ - ∫ z, ⟪b, T z⟫ ∂μ) ^ 2 +
        2 * (c ^ 2 * A ^ 4 / a ^ 4 * Var[w x; μ] ^ 2) := fun x => by
    have hpos := ha.trans_le (hwa x)
    have hwT : Integrable (fun z => w x z • T z) μ := memLp_one_iff_integrable.1 ((hw x).smul hT)
    have hD := norm_reweighted_mean_sub_sq_le hμ hT hA hlip (hw x) hpos
    set D := (∫ z, w x z ∂μ)⁻¹ • ∫ z, w x z • T z ∂μ - b with hDdef
    have hsplit : (∫ z, w x z ∂μ)⁻¹ • ∫ z, w x z • T z ∂μ = b + D := by rw [hDdef]; abel
    have hlin : (∫ z, ⟪b, T z⟫ * w x z ∂μ) / ∫ z, w x z ∂μ - ∫ z, ⟪b, T z⟫ ∂μ = ⟪b, D⟫ := by
      rw [hDdef, inner_sub_right, inner_smul_right]
      rw [← integral_inner hwT, integral_inner (hT.integrable (by norm_num)), ← hb]
      simp only [inner_smul_right, mul_comm, div_eq_mul_inv]
    have hD4 : (‖D‖ ^ 2) ^ 2 ≤ c ^ 2 * A ^ 4 / a ^ 4 * Var[w x; μ] ^ 2 := by
      have hle : ‖D‖ ^ 2 ≤ c * A ^ 2 * Var[w x; μ] / a ^ 2 := hD.trans
        (div_le_div_of_nonneg_left (mul_nonneg (by positivity) (variance_nonneg _ _))
          (by positivity) (pow_le_pow_left₀ ha.le (hwa x) 2))
      exact (pow_le_pow_left₀ (sq_nonneg _) hle 2).trans_eq (by ring)
    rw [hlin, hsplit, norm_add_sq_real]
    linarith only [hD4, sq_nonneg (2 * ⟪b, D⟫ - ‖D‖ ^ 2)]
  calc _ ≤ ∫ x, (8 * ((∫ z, ⟪b, T z⟫ * w x z ∂μ) / ∫ z, w x z ∂μ - ∫ z, ⟪b, T z⟫ ∂μ) ^ 2 +
        2 * (c ^ 2 * A ^ 4 / a ^ 4 * Var[w x; μ] ^ 2)) ∂ν := integral_mono .of_finite .of_finite hpt
    _ = 8 * ∫ x, ((∫ z, ⟪b, T z⟫ * w x z ∂μ) / ∫ z, w x z ∂μ - ∫ z, ⟪b, T z⟫ ∂μ) ^ 2 ∂ν +
        2 * (c ^ 2 * A ^ 4 / a ^ 4 * ∫ x, Var[w x; μ] ^ 2 ∂ν) := by
      rw [integral_add .of_finite .of_finite, integral_const_mul, integral_const_mul,
        integral_const_mul]
    _ ≤ 8 * (c * (R * A) ^ 2 * (c * Q) / a ^ 2) + 2 * (c ^ 2 * A ^ 4 / a ^ 4 * S) := by gcongr
    _ = _ := by ring

end MeasureTheory
