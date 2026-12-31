/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Analysis.Calculus.QuadraticBounds
import LeanMachineLearning.ForMathlib.Probability.Gibbs.GaussianFieldDecoupling
import LeanMachineLearning.ForMathlib.Probability.Moments.Variance
import LeanMachineLearning.SpinGlasses.Talagrand.VectorSpins.FreeEnergy.Stationarity
public import LeanMachineLearning.SpinGlasses.Talagrand.VectorSpins.FreeEnergy.LogPartition
import LeanMachineLearning.SpinGlasses.Talagrand.VectorSpins.FixedPoint.Temperature
import LeanMachineLearning.ForMathlib.Algebra.Order.Ring.AbsMul
import LeanMachineLearning.ForMathlib.Data.Finset.SumBound
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.BoundedTilted
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.IntegrationByParts.GaussianVector
public import LeanMachineLearning.SpinGlasses.Talagrand.VectorSpins.FixedPoint.Existence
import LeanMachineLearning.ForMathlib.Probability.Gibbs.LogPartitionCavity
import LeanMachineLearning.SpinGlasses.Talagrand.VectorSpins.FixedPoint.PosSemidef
import LeanMachineLearning.SpinGlasses.Talagrand.VectorSpins.Geometry
import LeanMachineLearning.SpinGlasses.Talagrand.VectorSpins.Model.Disorder

/-!
# The replica-symmetric pressure (Talagrand Eq. (1.387))

`G(β, q, ρ) = -(β²/4) ∑ (ρ² - q²) + 𝔼 log ∫ ℰ dμ`, defined through the canonical Gaussian
realization of covariance `q`.  Its value does not depend on the realization.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset
open scoped BigOperators Matrix
namespace SpinGlasses

variable {α : Type*} [MeasurableSpace α]

/-- **The replica-symmetric pressure** `-(β²/4) ∑ᵤᵥ (ρᵤᵥ² - qᵤᵥ²) + 𝔼 log ∫ ℰ dμ` of Eq. (1.387),
as a function of `β` and the pair `z = (q, ρ)`; the Gaussian field has covariance `q` and enters
the exponent as `β X`. -/
noncomputable def skVectorPressure {d : ℕ} (μ : Measure α) (ξ : α → Fin d → ℝ) (β : ℝ)
    (z : (Fin d → Fin d → ℝ) × (Fin d → Fin d → ℝ)) : ℝ :=
  -(β ^ 2 / 4) * (∑ u, ∑ v, z.2 u v ^ 2 - ∑ u, ∑ v, z.1 u v ^ 2) +
    skVectorGaussianFreeEnergy μ ξ z.2 z.1 (skVectorGaussianLaw 1 z.1) (fun u y => y u) β

/-- The defining formula of `skVectorPressure`, for rewriting. -/
theorem skVectorPressure_def {d : ℕ} (μ : Measure α) (ξ : α → Fin d → ℝ) (β : ℝ)
    (z : (Fin d → Fin d → ℝ) × (Fin d → Fin d → ℝ)) :
    skVectorPressure μ ξ β z =
      -(β ^ 2 / 4) * (∑ u, ∑ v, z.2 u v ^ 2 - ∑ u, ∑ v, z.1 u v ^ 2) +
      skVectorGaussianFreeEnergy μ ξ z.2 z.1 (skVectorGaussianLaw 1 z.1) (fun u y => y u) β := rfl

/-- The log-partition function of the field model is measurable in the field. -/
theorem measurable_skVectorLogPartition {d : ℕ} (μ : Measure α) [IsProbabilityMeasure μ]
    (ξ : α → Fin d → ℝ) (hξ : ∀ u, Measurable (fun a => ξ a u)) (β : ℝ)
    (ρ q : Fin d → Fin d → ℝ) :
    Measurable fun y : Fin d → ℝ => Real.log (∫ a, Real.exp (β * ∑ u, y u * ξ a u +
      β ^ 2 / 2 * ∑ u, ∑ v, ξ a u * ξ a v * (ρ u v - q u v)) ∂μ) := by
  have hE : Measurable fun p : (Fin d → ℝ) × α => β * ∑ u, p.1 u * ξ p.2 u +
      β ^ 2 / 2 * ∑ u, ∑ v, ξ p.2 u * ξ p.2 v * (ρ u v - q u v) :=
    (measurable_const.mul (Finset.measurable_sum _ fun u _ =>
      ((measurable_pi_apply u).comp measurable_fst).mul ((hξ u).comp measurable_snd))).add
      (measurable_const.mul (Finset.measurable_sum _ fun u _ => Finset.measurable_sum _ fun v _ =>
        (((hξ u).comp measurable_snd).mul ((hξ v).comp measurable_snd)).mul measurable_const))
  exact ((Real.measurable_exp.comp hE).stronglyMeasurable.integral_prod_right').measurable.log

/-- **The free energy does not depend on the realization of the Gaussian field.** -/
theorem skVectorGaussianFreeEnergy_eq_canonical {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure α) [IsProbabilityMeasure μ] (ξ : α → Fin d → ℝ)
    (hξ : ∀ u, Measurable (fun a => ξ a u)) (ρ q : Fin d → Fin d → ℝ) {P : Measure Ω}
    {X : Fin d → Ω → ℝ} (hX : HasGaussianLaw (fun ω u => X u ω) P)
    (hXm : ∀ u, Measurable (X u)) (hX0 : ∀ u, ∫ ω, X u ω ∂P = 0)
    (hXc : ∀ u v, ∫ ω, X u ω * X v ω ∂P = q u v) (β : ℝ) :
    skVectorGaussianFreeEnergy μ ξ ρ q P X β =
      skVectorGaussianFreeEnergy μ ξ ρ q (skVectorGaussianLaw 1 q) (fun u y => y u) β := by
  have := hX.isProbabilityMeasure
  have hlaw : P.map (fun ω u => X u ω) = skVectorGaussianLaw 1 q :=
    map_eq_skVectorGaussianLaw 1 q hX hX0 (fun u v => by simpa using hXc u v)
  have hXv : Measurable fun ω u => X u ω := measurable_pi_iff.2 hXm
  simp only [skVectorGaussianFreeEnergy_def]
  have := integral_map (μ := P) (φ := fun ω u => X u ω) hXv.aemeasurable
    (f := fun y : Fin d → ℝ => Real.log (∫ a, Real.exp (β * ∑ u, y u * ξ a u +
      β ^ 2 / 2 * ∑ u, ∑ v, ξ a u * ξ a v * (ρ u v - q u v)) ∂μ))
    (measurable_skVectorLogPartition μ ξ hξ β ρ q).aestronglyMeasurable
  rw [hlaw] at this
  exact this.symm

/-- Scaling the canonical Gaussian field by `b` gives the Gaussian field of covariance `b² q`. -/
theorem integral_skVectorGaussianLaw_scale {d : ℕ} (b : ℝ) (q : Fin d → Fin d → ℝ)
    (hq : (Matrix.of q).PosSemidef) {g : (Fin d → ℝ) → ℝ} (hg : Measurable g) :
    ∫ y, g (fun u => b * y u) ∂(skVectorGaussianLaw 1 q) = ∫ y, g y ∂(skVectorGaussianLaw b q) := by
  have := isGaussian_skVectorGaussianLaw 1 q
  set P := skVectorGaussianLaw 1 q with hP
  have hZ : HasGaussianLaw (fun (y : Fin d → ℝ) (k : Fin d) => y k) P :=
    IsGaussian.hasGaussianLaw_id
  have hmean : ∀ k : Fin d, ∫ y : Fin d → ℝ, y k ∂P = 0 := fun k =>
    integral_skVectorGaussianLaw_coord 1 q k
  have hcov : ∀ x y : Fin d, ∫ ω : Fin d → ℝ, ω x * ω y ∂P = q x y := fun x y => by
    simpa using integral_skVectorGaussianLaw_mul 1 q hq x y
  have hlaw : P.map (fun (ω : Fin d → ℝ) (u : Fin d) => b * ω u) = skVectorGaussianLaw b q :=
    map_eq_skVectorGaussianLaw b q (hZ.mul (fun _ => b)) (fun u => by
      rw [integral_const_mul, hmean, mul_zero]) (fun u v => by
      have : ∫ ω : Fin d → ℝ, b * ω u * (b * ω v) ∂P = b ^ 2 * ∫ ω, ω u * ω v ∂P := by
        rw [← integral_const_mul]
        exact integral_congr_ae (Filter.Eventually.of_forall fun ω => by ring)
      rw [this, hcov])
  have hm : Measurable fun (ω : Fin d → ℝ) (u : Fin d) => b * ω u :=
    measurable_pi_iff.2 fun u => measurable_const.mul (measurable_pi_apply u)
  rw [← hlaw, integral_map hm.aemeasurable hg.aestronglyMeasurable]

/-- **The gradient of the pressure in `ρ` is `(β²/2)(T₂(q, ρ) - ρ)`** (Lemma 1.12.6 for `ρ`, in the
language of the fixed-point map): along `ρ(s) = ρ + s (ρ' - ρ)` the derivative of the pressure at
`s₀` is `(β²/2) ∑ᵤᵥ (ρ' - ρ)ᵤᵥ ((T(q, ρ(s₀))).2 - ρ(s₀))ᵤᵥ`. -/
theorem hasDerivAt_skVectorPressure_rho_segment {d : ℕ} (μ : Measure α) [IsProbabilityMeasure μ]
    (ξ : α → Fin d → ℝ) (hξ : ∀ u, Measurable (fun a => ξ a u))
    (hbound : ∀ a, ∑ u, ξ a u ^ 2 ≤ d) (b : ℝ) (q ρ ρ' : Fin d → Fin d → ℝ)
    (hq : (Matrix.of q).PosSemidef) (s₀ : ℝ) :
    HasDerivAt (fun s => skVectorPressure μ ξ b (q, fun u v => ρ u v + s * (ρ' u v - ρ u v)))
      (b ^ 2 / 2 * ∑ u, ∑ v, (ρ' u v - ρ u v) *
        ((skVectorFixedPointMap μ ξ b (q, fun u v => ρ u v + s₀ * (ρ' u v - ρ u v))).2 u v -
          (ρ u v + s₀ * (ρ' u v - ρ u v)))) s₀ := by
  have hr : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have := isGaussian_skVectorGaussianLaw 1 q
  set P := skVectorGaussianLaw 1 q with hP
  have hX : HasGaussianLaw (fun (y : Fin d → ℝ) (u : Fin d) => y u) P :=
      IsGaussian.hasGaussianLaw_id
  have hXm : ∀ u : Fin d, Measurable fun y : Fin d → ℝ => y u := fun u => measurable_pi_apply u
  have hX0 : ∀ u : Fin d, ∫ y : Fin d → ℝ, y u ∂P = 0 := fun u =>
    integral_skVectorGaussianLaw_coord 1
      q u
  have h := hasDerivAt_skVectorPressure_rho μ ξ hξ hbound ρ q (fun u v => ρ' u v - ρ u v)
    hX hX0 b s₀
  have hfun : (fun s => skVectorPressure μ ξ b
      (q, fun u v => ρ u v + s * (ρ' u v - ρ u v))) = fun s =>
      -(b ^ 2 / 4) * ∑ u, ∑ v, ((ρ u v + s * (fun u v => ρ' u v - ρ u v) u v) ^ 2 - q u v ^ 2) +
        skVectorGaussianFreeEnergy μ ξ (fun u v => ρ u v + s * (fun u v => ρ' u v - ρ u v) u v) q P
          (fun u y => y u) b := by
    funext s
    simp only [skVectorPressure_def]
    simp [Finset.sum_sub_distrib]
    rfl
  rw [hfun]
  refine h.congr_deriv ?_
  congr 1
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  congr 2
  -- identify the Gibbs mean with the fixed-point map
  set ρs : Fin d → Fin d → ℝ := fun u v => ρ u v + s₀ * (ρ' u v - ρ u v) with hρs
  have hmeasG : Measurable fun y : Fin d → ℝ =>
      ∫ a, ξ a u * ξ a v ∂(μ.tilted (skVectorFieldExponent ξ b ρs q y)) :=
    measurable_integral_tilted (e := fun y a => skVectorFieldExponent ξ b ρs q y a)
      (measurable_skVectorFieldExponent_joint ξ hξ b ρs q) ((hξ u).mul (hξ v))
  have hT : (skVectorFixedPointMap μ ξ b (q, ρs)).2 u v = ∫ y,
      ∫ a, ξ a u * ξ a v ∂(μ.tilted (skVectorFieldExponent ξ b ρs q y))
      ∂(skVectorGaussianLaw b q) := by
    simp only [skVectorFixedPointMap]
    exact integral_congr_ae (Filter.Eventually.of_forall fun y =>
      skVectorFieldAverage_diag μ ξ hξ hbound b ρs q u v y)
  rw [hT, ← integral_skVectorGaussianLaw_scale b q hq hmeasG]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  beta_reduce
  have heq : (fun a => b * ∑ w, y w * ξ a w +
      b ^ 2 / 2 * ∑ w, ∑ w', ξ a w * ξ a w' * (ρ w w' + s₀ * (ρ' w w' - ρ w w') - q w w')) =
      skVectorFieldExponent ξ b ρs q (fun u => b * y u) := by
    funext a
    simp only [skVectorFieldExponent_def]
    congr 1
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun w _ => by ring
  rw [heq]

/-- The gradient estimate behind the two legs of the pressure comparison: a direction with entries
at most `δ` against a gradient `(b²/2) y` with `|yᵤᵥ| ≤ K δ`. -/
private theorem abs_mul_sum_sum_mul_le {d : ℕ} (b : ℝ) {x y : Fin d → Fin d → ℝ} {δ K : ℝ}
    (hx : ∀ u v, |x u v| ≤ δ) (hy : ∀ u v, |y u v| ≤ K * δ) :
    |b ^ 2 / 2 * ∑ u, ∑ v, x u v * y u v| ≤ b ^ 2 / 2 * ((d : ℝ) * d * (K * δ * δ)) := by
  rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ b ^ 2 / 2)]
  refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_card_mul_of_abs_le _ fun u =>
    Finset.abs_sum_le_card_mul_of_abs_le _ fun v => abs_mul_le_mul_of_abs_le (hx u v)
      (hy u v)).trans_eq ?_) (by positivity)
  rw [Fintype.card_fin]
  ring

/-- A point of the segment from `x` to `y` is not farther from `y` than `x`. -/
private theorem abs_segment_sub_le {c x y δ : ℝ} (hc : c ∈ Set.Ioo (0 : ℝ) 1) (h : |x - y| ≤ δ) :
    |x + c * (y - x) - y| ≤ δ := by
  rw [show x + c * (y - x) - y = (1 - c) * (x - y) by ring, abs_mul,
    abs_of_pos (sub_pos.2 hc.2)]
  exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith only [hc.1])).trans h

/-- **Quadratic estimate in `ρ`.**  If `(q', ρ')` is a fixed point of `T_b` and `(q, ρ)` is within
`δ` of it (entrywise, with `q ⪰ 0`), moving `ρ` to `ρ'` changes the pressure by at most
`(b²/2) d² (1 + 18 b² d³) δ²`. -/
theorem abs_skVectorPressure_rho_sub_le {d : ℕ} (μ : Measure α) [IsProbabilityMeasure μ]
    (ξ : α → Fin d → ℝ) (hξ : ∀ u, Measurable (fun a => ξ a u))
    (hbound : ∀ a, ∑ u, ξ a u ^ 2 ≤ d) (b : ℝ) {q ρ q' ρ' : Fin d → Fin d → ℝ}
    (hq : (Matrix.of q).PosSemidef) (hq' : (Matrix.of q').PosSemidef)
    (hfix : skVectorFixedPointMap μ ξ b (q', ρ') = (q', ρ')) {δ : ℝ}
    (hqδ : ∀ u v, |q u v - q' u v| ≤ δ) (hρδ : ∀ u v, |ρ u v - ρ' u v| ≤ δ) :
    |skVectorPressure μ ξ b (q, ρ') - skVectorPressure μ ξ b (q, ρ)| ≤
      b ^ 2 / 2 * ((d : ℝ) * d * ((1 + 18 * b ^ 2 * (d : ℝ) ^ 3) * δ * δ)) := by
  have hder := hasDerivAt_skVectorPressure_rho_segment μ ξ hξ hbound b q ρ ρ' hq
  have h := abs_sub_le_of_forall_Ioo_exists_hasDerivAt
    (fun s _ => (hder s).continuousAt.continuousWithinAt) fun c hc => ⟨_, hder c,
      abs_mul_sum_sum_mul_le b (fun u v => (abs_sub_comm _ _).trans_le (hρδ u v)) fun u v =>
        (abs_skVectorFixedPointMap_apply_sub_self_le μ ξ hξ hbound b (x' := (q', ρ')) hq hq' hfix
          hqδ (fun u v => abs_segment_sub_le hc (hρδ u v)) u v).2⟩
  simpa using h

/-- The combination `c₁ Z¹ + c₀ Z²` of the two independent fields is centered. -/
theorem integral_skVectorGaussianPairField_combination {d : ℕ} (q' q : Fin d → Fin d → ℝ) (c₁ c₀ :
  ℝ) (u : Fin d) :
    ∫ ω, (c₁ * skVectorGaussianPairField (Sum.inl u) ω + c₀ * skVectorGaussianPairField (Sum.inr
      u) ω)
      ∂(skVectorGaussianPairLaw 1 q' q) = 0 := by
  have hZ := hasGaussianLaw_skVectorGaussianPairField (d := d) 1 q' q
  have hint : ∀ k : Fin d ⊕ Fin d, Integrable (skVectorGaussianPairField k)
    (skVectorGaussianPairLaw 1 q' q) :=
    fun k => (hZ.eval k).integrable
  rw [integral_add ((hint _).const_mul c₁) ((hint _).const_mul c₀)]
  simp only [integral_const_mul, integral_skVectorGaussianPairField, mul_zero, add_zero]

/-- Covariance of the combination `c₁ Z¹ + c₀ Z²` of the two independent fields. -/
theorem integral_skVectorGaussianPairField_combination_mul {d : ℕ} (q' q : Fin d → Fin d → ℝ)
    (hq' : (Matrix.of q').PosSemidef) (hq : (Matrix.of q).PosSemidef) (c₁ c₀ : ℝ) (u v : Fin d) :
    ∫ ω, (c₁ * skVectorGaussianPairField (Sum.inl u) ω + c₀ * skVectorGaussianPairField (Sum.inr
      u) ω) *
      (c₁ * skVectorGaussianPairField (Sum.inl v) ω + c₀ * skVectorGaussianPairField (Sum.inr v) ω)
      ∂(skVectorGaussianPairLaw 1 q' q) = c₁ ^ 2 * q' u v + c₀ ^ 2 * q u v := by
  have hL (Q : Matrix (Fin d) (Fin d) ℝ) (c : ℝ) (x : Fin d) :
      MemLp (fun z : EuclideanSpace ℝ (Fin d) => c * z x) 2 (multivariateGaussian 0 Q) :=
    ((hasGaussianLaw_ofLp_multivariateGaussian Q).eval x).memLp_two.const_mul c
  have h := integral_add_mul_add_prod
    (hL ((1 : ℝ) ^ 2 • Matrix.of q') c₁ u) (hL ((1 : ℝ) ^ 2 • Matrix.of q') c₁ v)
    (hL ((1 : ℝ) ^ 2 • Matrix.of q) c₀ u) (hL ((1 : ℝ) ^ 2 • Matrix.of q) c₀ v)
    (by rw [integral_const_mul, TauCeti.Probability.integral_eval_multivariateGaussian,
      PiLp.zero_apply, mul_zero])
    (by rw [integral_const_mul, TauCeti.Probability.integral_eval_multivariateGaussian,
      PiLp.zero_apply, mul_zero])
  simp only [mul_mul_mul_comm, integral_const_mul,
    integral_mul_eval_multivariateGaussian (hq'.smul (sq_nonneg (1 : ℝ))),
    integral_mul_eval_multivariateGaussian (hq.smul (sq_nonneg (1 : ℝ)))] at h
  simpa [skVectorGaussianPairLaw_def, skVectorGaussianPairField_def, sq] using h

/-- **A combination of the two independent fields is a Gaussian field with the combined
covariance.**
For `Z` the pair of fields of covariances `q'`, `q` (with `β = 1`) and real coefficients `c₁`, `c₀`,
the field `c₁ Z¹ + c₀ Z²` has law `skVectorGaussianLaw β Q` whenever `β² Q = c₁² q' + c₀² q`. -/
theorem map_skVectorGaussianPairField_combination {d : ℕ} (q' q : Fin d → Fin d → ℝ) (hq' :
  (Matrix.of
    q').PosSemidef)
    (hq : (Matrix.of q).PosSemidef) (c₁ c₀ β : ℝ) (Q : Fin d → Fin d → ℝ)
    (hQ : ∀ u v, β ^ 2 * Q u v = c₁ ^ 2 * q' u v + c₀ ^ 2 * q u v) :
    (skVectorGaussianPairLaw 1 q' q).map (fun ω (u : Fin d) =>
        c₁ * skVectorGaussianPairField (Sum.inl u) ω + c₀ * skVectorGaussianPairField (Sum.inr u)
          ω) =
      skVectorGaussianLaw β Q := by
  have hZ := hasGaussianLaw_skVectorGaussianPairField (d := d) 1 q' q
  refine map_eq_skVectorGaussianLaw β Q ?_ (integral_skVectorGaussianPairField_combination q' q c₁
    c₀) ?_
  · have := hZ.map_fun (L := (ContinuousLinearMap.pi fun u : Fin d =>
      c₁ • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ⊕ Fin d => ℝ) (Sum.inl u) +
      c₀ • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ⊕ Fin d => ℝ) (Sum.inr u)))
    convert this using 2 with ω
    ext u
    simp
  · intro u v
    rw [integral_skVectorGaussianPairField_combination_mul q' q hq' hq, hQ]

/-- A combination of the two independent fields is a Gaussian vector. -/
theorem hasGaussianLaw_skVectorGaussianPairField_combination {d : ℕ} (q' q : Fin d → Fin d → ℝ)
    (hq' : (Matrix.of q').PosSemidef) (hq : (Matrix.of q).PosSemidef) (c₁ c₀ β : ℝ)
    (Q : Fin d → Fin d → ℝ) (hQ : ∀ u v, β ^ 2 * Q u v = c₁ ^ 2 * q' u v + c₀ ^ 2 * q u v) :
    HasGaussianLaw (fun ω (u : Fin d) =>
      c₁ * skVectorGaussianPairField (Sum.inl u) ω + c₀ * skVectorGaussianPairField (Sum.inr u) ω)
      (skVectorGaussianPairLaw 1 q' q) where
  aemeasurable := (measurable_pi_iff.2 fun u => (measurable_const.mul
    (measurable_skVectorGaussianPairField (Sum.inl u))).add (measurable_const.mul
    (measurable_skVectorGaussianPairField (Sum.inr u)))).aemeasurable
  isGaussian_map := by
    rw [map_skVectorGaussianPairField_combination q' q hq' hq c₁ c₀ β Q hQ]
    exact isGaussian_skVectorGaussianLaw β Q

/-- **Continuity of the segment free energy**, including the endpoints `s = 0, 1`, where `√s`,
`√(1 - s)` are not differentiable. -/
theorem continuous_skVectorSegment_logPartition {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure α) [IsProbabilityMeasure μ] (ξ : α → Fin d → ℝ)
    (hξ : ∀ u, Measurable (fun a => ξ a u)) (hbound : ∀ a, ∑ u, ξ a u ^ 2 ≤ d)
    (ρ q₀ q₁ : Fin d → Fin d → ℝ) (b : ℝ) {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : Fin d ⊕ Fin d → Ω → ℝ} (hZi : ∀ l, Integrable (Z l) P) :
    Continuous (fun s : ℝ => ∫ ω, Real.log (∫ a, Real.exp (skVectorFieldExponent ξ b ρ
      (fun u v => s * q₁ u v + (1 - s) * q₀ u v)
      (fun u => b * (Real.sqrt s * Z (.inl u) ω + Real.sqrt (1 - s) * Z (.inr u) ω)) a) ∂μ) ∂P) :=
  continuous_integral_log_partition_cavity_path (X := fun k a => ξ a (Sum.elim id id k))
    (Xs := fun (j : Fin d × Fin d) a => ξ a j.1 * ξ a j.2) (Z := Z)
    (s := Sum.elim (fun _ s => b * Real.sqrt s) fun _ s => b * Real.sqrt (1 - s))
    (c := fun j s => b ^ 2 / 2 * (ρ j.1 j.2 - (s * q₁ j.1 j.2 + (1 - s) * q₀ j.1 j.2)))
    (fun _ => hξ _) (fun j => (hξ j.1).mul (hξ j.2))
    (fun _ => ⟨_, fun a => abs_spin_le ξ hbound a _⟩)
    (fun _ => ⟨_, fun a => abs_spin_mul_le ξ hbound a a _ _⟩) hZi
    (by rintro (u | u) <;> simp only [Sum.elim_inl, Sum.elim_inr] <;> fun_prop)
    (fun _ => by fun_prop) fun s ω a => by
      simp only [skVectorFieldExponent_eq_sum_prod, Fintype.sum_sum_type, Sum.elim_inl,
        Sum.elim_inr, id_eq, mul_add, add_mul, Finset.sum_add_distrib, mul_assoc]

/-- On the segment `q(s) = s q' + (1 - s) q` the free energy of the interpolated field is the
canonical free energy at `q(s)`. -/
theorem skVectorSegment_logPartition_eq {d : ℕ} (μ : Measure α) [IsProbabilityMeasure μ]
    (ξ : α → Fin d → ℝ) (hξ : ∀ u, Measurable (fun a => ξ a u)) (ρ q q' : Fin d → Fin d → ℝ)
    (hq : (Matrix.of q).PosSemidef) (hq' : (Matrix.of q').PosSemidef) (b : ℝ) {s : ℝ}
    (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    ∫ ω, Real.log (∫ a, Real.exp (skVectorFieldExponent ξ b ρ
        (fun u v => s * q' u v + (1 - s) * q u v)
        (fun u => b * (Real.sqrt s * skVectorGaussianPairField (Sum.inl u) ω +
          Real.sqrt (1 - s) * skVectorGaussianPairField (Sum.inr u) ω)) a)
        ∂μ) ∂(skVectorGaussianPairLaw 1 q' q) =
      skVectorGaussianFreeEnergy μ ξ ρ (fun u v => s * q' u v + (1 - s) * q u v)
        (skVectorGaussianLaw 1 (fun u v => s * q' u v + (1 - s) * q u v)) (fun u y => y u) b := by
  have hQ : ∀ u v, (1 : ℝ) ^ 2 * (s * q' u v + (1 - s) * q u v) =
      Real.sqrt s ^ 2 * q' u v + Real.sqrt (1 - s) ^ 2 * q u v := fun u v => by
    rw [Real.sq_sqrt hs.1, Real.sq_sqrt (by linarith [hs.2])]; ring
  have hX := hasGaussianLaw_skVectorGaussianPairField_combination q' q hq' hq (Real.sqrt s)
    (Real.sqrt (1 - s)) 1
    _ hQ
  have hXm : ∀ u : Fin d, Measurable fun ω => Real.sqrt s * skVectorGaussianPairField (Sum.inl u)
    ω +
      Real.sqrt (1 - s) * skVectorGaussianPairField (Sum.inr u) ω := fun u =>
    (measurable_const.mul (measurable_skVectorGaussianPairField _)).add
      (measurable_const.mul (measurable_skVectorGaussianPairField _))
  have hcanon := skVectorGaussianFreeEnergy_eq_canonical μ ξ hξ ρ
    (fun u v => s * q' u v + (1 - s) * q u v)
    (P := skVectorGaussianPairLaw 1 q' q) hX hXm (integral_skVectorGaussianPairField_combination
      q' q _ _)
    (fun u v => by
      rw [integral_skVectorGaussianPairField_combination_mul q' q hq' hq, ← hQ u v]; ring) b
  simp_rw [skVectorFieldExponent_mul_left]
  exact hcanon

/-- The Gibbs means along the segment are the fixed-point map at `q(t)`. -/
theorem skVectorSegment_gibbs_eq {d : ℕ} (μ : Measure α) [IsProbabilityMeasure μ]
    (ξ : α → Fin d → ℝ) (hξ : ∀ u, Measurable (fun a => ξ a u))
    (ρ q q' : Fin d → Fin d → ℝ)
    (hq : (Matrix.of q).PosSemidef) (hq' : (Matrix.of q').PosSemidef) (b : ℝ) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) (u v : Fin d) :
    ∫ ω, (∫ a, ξ a u ∂(μ.tilted (skVectorFieldExponent ξ b ρ
        (fun u v => t * q' u v + (1 - t) * q u v)
        (fun w => b * (Real.sqrt t * skVectorGaussianPairField (Sum.inl w) ω +
          Real.sqrt (1 - t) * skVectorGaussianPairField (Sum.inr w) ω))))) *
      (∫ a, ξ a v ∂(μ.tilted (skVectorFieldExponent ξ b ρ
        (fun u v => t * q' u v + (1 - t) * q u v)
        (fun w => b * (Real.sqrt t * skVectorGaussianPairField (Sum.inl w) ω +
          Real.sqrt (1 - t) * skVectorGaussianPairField (Sum.inr w) ω)))))
        ∂(skVectorGaussianPairLaw 1 q' q) =
      (skVectorFixedPointMap μ ξ b (fun u v => t * q' u v + (1 - t) * q u v, ρ)).1 u v := by
  have hQ : ∀ u v, b ^ 2 * (t * q' u v + (1 - t) * q u v) =
      (b * Real.sqrt t) ^ 2 * q' u v + (b * Real.sqrt (1 - t)) ^ 2 * q u v := fun u v => by
    rw [mul_pow, mul_pow, Real.sq_sqrt ht.1, Real.sq_sqrt (by linarith [ht.2])]; ring
  have hlaw := map_skVectorGaussianPairField_combination q' q hq' hq (b * Real.sqrt t) (b *
    Real.sqrt (1 - t)) b
    _ hQ
  have hYm : ∀ w : Fin d, Measurable fun ω => b * Real.sqrt t * skVectorGaussianPairField (Sum.inl
    w) ω +
      b * Real.sqrt (1 - t) * skVectorGaussianPairField (Sum.inr w) ω := fun w =>
    (measurable_const.mul (measurable_skVectorGaussianPairField _)).add
      (measurable_const.mul (measurable_skVectorGaussianPairField _))
  have hF : Measurable fun σ : Fin 2 → α => ξ (σ 0) u * ξ (σ 1) v :=
    ((hξ u).comp (measurable_pi_apply 0)).mul ((hξ v).comp (measurable_pi_apply 1))
  have key := integral_skVectorFieldAverage_realization μ ξ hξ b ρ
    (fun u v => t * q' u v + (1 - t) * q u v) _ hF hYm hlaw
  simp only [skVectorFixedPointMap]
  rw [← key]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
  beta_reduce
  rw [skVectorFieldAverage_pair μ ξ b ρ _ u v]
  have hdistr : (fun w => b * Real.sqrt t * skVectorGaussianPairField (Sum.inl w) ω +
      b * Real.sqrt (1 - t) * skVectorGaussianPairField (Sum.inr w) ω) =
    fun w => b * (Real.sqrt t * skVectorGaussianPairField (Sum.inl w) ω +
      Real.sqrt (1 - t) * skVectorGaussianPairField (Sum.inr w) ω) := by
    funext w; ring
  rw [hdistr]

/-- **Quadratic estimate in `q`.**  If `(q', ρ')` is a fixed point of `T_b` and `q` is within `δ`
of `q'`, moving `q` to `q'` (at fixed `ρ'`) changes the pressure by at most
`(b²/2) d² (1 + 18 b² d³) δ²`. -/
theorem abs_skVectorPressure_q_sub_le {d : ℕ} (μ : Measure α) [IsProbabilityMeasure μ]
    (ξ : α → Fin d → ℝ) (hξ : ∀ u, Measurable (fun a => ξ a u))
    (hbound : ∀ a, ∑ u, ξ a u ^ 2 ≤ d) (b : ℝ) {q q' ρ' : Fin d → Fin d → ℝ}
    (hq : (Matrix.of q).PosSemidef) (hq' : (Matrix.of q').PosSemidef)
    (hfix : skVectorFixedPointMap μ ξ b (q', ρ') = (q', ρ')) {δ : ℝ} (hδ : 0 ≤ δ)
    (hqδ : ∀ u v, |q u v - q' u v| ≤ δ) :
    |skVectorPressure μ ξ b (q', ρ') - skVectorPressure μ ξ b (q, ρ')| ≤
      b ^ 2 / 2 * ((d : ℝ) * d * ((1 + 18 * b ^ 2 * (d : ℝ) ^ 3) * δ * δ)) := by
  have hZ := hasGaussianLaw_skVectorGaussianPairField (d := d) 1 q' q
  have hqs {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
      (Matrix.of fun u v => s * q' u v + (1 - s) * q u v).PosSemidef := by
    convert (hq'.smul hs.1).add (hq.smul (sub_nonneg.2 hs.2)) using 1
    ext u v
    simp
  set φ : ℝ → ℝ := fun s => -(b ^ 2 / 4) * ∑ u, ∑ v,
      (ρ' u v ^ 2 - (s * q' u v + (1 - s) * q u v) ^ 2) +
      ∫ ω, Real.log (∫ a, Real.exp (skVectorFieldExponent ξ b ρ'
        (fun u v => s * q' u v + (1 - s) * q u v)
        (fun u => b * (Real.sqrt s * skVectorGaussianPairField (.inl u) ω +
          Real.sqrt (1 - s) * skVectorGaussianPairField (.inr u) ω)) a) ∂μ)
        ∂(skVectorGaussianPairLaw 1 q' q) with hφ
  have hφ_eq {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
      φ s = skVectorPressure μ ξ b (fun u v => s * q' u v + (1 - s) * q u v, ρ') := by
    simp only [hφ, skVectorPressure_def, skVectorSegment_logPartition_eq μ ξ hξ ρ' q q' hq hq' b hs,
      Finset.sum_sub_distrib]
  have hcont : Continuous φ := (by fun_prop : Continuous fun s : ℝ => -(b ^ 2 / 4) * ∑ u, ∑ v,
    (ρ' u v ^ 2 - (s * q' u v + (1 - s) * q u v) ^ 2)).add
      (continuous_skVectorSegment_logPartition μ ξ hξ hbound ρ' q q' b fun l =>
        (hZ.eval l).integrable)
  have h := abs_sub_le_of_forall_Ioo_exists_hasDerivAt hcont.continuousOn fun c hc =>
    ⟨_, hasDerivAt_skVectorPressure_segment μ ξ hξ hbound ρ' q q' hZ
      (integral_skVectorGaussianPairField (d := d) 1 q' q)
      (fun u v => by simpa using integral_skVectorGaussianPairField_inl_mul 1 q' q hq' u v)
      (fun u v => by simpa using integral_skVectorGaussianPairField_inr_mul 1 q' q hq u v)
      (integral_skVectorGaussianPairField_inl_inr_mul 1 q' q) hc.1 hc.2,
      abs_mul_sum_sum_mul_le b (fun u v => (abs_sub_comm _ _).trans_le (hqδ u v)) fun u v => by
        rw [skVectorSegment_gibbs_eq μ ξ hξ ρ' q q' hq hq' b (Set.Ioo_subset_Icc_self hc) u v,
          abs_sub_comm]
        exact (abs_skVectorFixedPointMap_apply_sub_self_le μ ξ hξ hbound b (x' := (q', ρ'))
          (hqs (Set.Ioo_subset_Icc_self hc)) hq' hfix (fun u v => by
            simpa only [show c * q' u v + (1 - c) * q u v = q u v + c * (q' u v - q u v) by ring]
              using abs_segment_sub_le hc (hqδ u v)) (fun u v => by simpa using hδ) u v).1⟩
  rw [hφ_eq ⟨zero_le_one, le_rfl⟩, hφ_eq ⟨le_rfl, zero_le_one⟩] at h
  simpa using h

/-- **The `β`-derivative of the pressure at a fixed point** (Eq. (1.393)): if `z = (q, ρ)` is a
fixed point of `T_β` (`q ⪰ 0`, any `β`) then `b ↦ G(b, z)` has derivative `(β/2) ∑ (ρ² - q²)` at
`β`. -/
theorem hasDerivAt_skVectorPressure_beta {d : ℕ} (μ : Measure α) [IsProbabilityMeasure μ]
    (ξ : α → Fin d → ℝ) (hξ : ∀ u, Measurable (fun a => ξ a u))
    (hbound : ∀ a, ∑ u, ξ a u ^ 2 ≤ d) {β : ℝ} {q ρ : Fin d → Fin d → ℝ}
    (hq : (Matrix.of q).PosSemidef) (hfix : skVectorFixedPointMap μ ξ β (q, ρ) = (q, ρ)) :
    HasDerivAt (fun b => skVectorPressure μ ξ b (q, ρ))
      (β / 2 * (∑ u, ∑ v, ρ u v ^ 2 - ∑ u, ∑ v, q u v ^ 2)) β := by
  have hr : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have := isGaussian_skVectorGaussianLaw 1 q
  set P := skVectorGaussianLaw 1 q with hP
  have hX : HasGaussianLaw (fun (y : Fin d → ℝ) (u : Fin d) => y u) P :=
      IsGaussian.hasGaussianLaw_id
  have hXm : ∀ u : Fin d, Measurable fun y : Fin d → ℝ => y u := fun u => measurable_pi_apply u
  have hX0 : ∀ u : Fin d, ∫ y : Fin d → ℝ, y u ∂P = 0 := fun u =>
    integral_skVectorGaussianLaw_coord 1
      q u
  have hXc : ∀ u v : Fin d, ∫ y : Fin d → ℝ, y u * y v ∂P = q u v := fun u v => by
    simpa using integral_skVectorGaussianLaw_mul 1 q hq u v
  -- the fixed-point equations in the form of `hasDerivAt_skVectorGaussianFreeEnergy`
  have hYg : HasGaussianLaw (fun (y : Fin d → ℝ) (u : Fin d) => β * y u) P := hX.mul (fun _ => β)
  have hYc : ∀ u v : Fin d, ∫ y : Fin d → ℝ, β * y u * (β * y v) ∂P = β ^ 2 * q u v := fun u v => by
    have : ∫ y : Fin d → ℝ, β * y u * (β * y v) ∂P = β ^ 2 * ∫ y, y u * y v ∂P := by
      rw [← integral_const_mul]
      exact integral_congr_ae (Filter.Eventually.of_forall fun y => by ring)
    rw [this, hXc]
  obtain ⟨hq', hρ'⟩ := (skVectorFixedPointMap_eq_iff_equations μ ξ hξ hbound β (q, ρ)
    (Y := fun (u : Fin d) (y : Fin d → ℝ) => β * y u) hYg
    (fun u => (measurable_const.mul (measurable_pi_apply u) : Measurable fun y : Fin d → ℝ =>
      β * y u))
    (fun u => by rw [integral_const_mul, hX0, mul_zero]) hYc).1 hfix
  have hd := hasDerivAt_skVectorGaussianFreeEnergy μ ξ hξ hbound ρ q hX hX0
    (fun u v => by simpa using hXc u v) hρ' hq'
  have hpoly : HasDerivAt (fun b : ℝ => -(b ^ 2 / 4) * (∑ u, ∑ v, ρ u v ^ 2 - ∑ u, ∑ v, q u v ^ 2))
      (-(β / 2) * (∑ u, ∑ v, ρ u v ^ 2 - ∑ u, ∑ v, q u v ^ 2)) β := by
    have := (((hasDerivAt_id β).pow 2).div_const 4).neg.mul_const
      (∑ u, ∑ v, ρ u v ^ 2 - ∑ u, ∑ v, q u v ^ 2)
    refine this.congr_deriv ?_
    simp only [Nat.cast_ofNat, id_eq]
    ring
  have hsum : ∑ u, ∑ v, (ρ u v ^ 2 - q u v ^ 2) = ∑ u, ∑ v, ρ u v ^ 2 - ∑ u, ∑ v, q u v ^ 2 := by
    simp only [Finset.sum_sub_distrib]
  refine (hpoly.add hd).congr_deriv ?_
  rw [← hsum]
  ring

/-- **The two quadratic legs together**: if `z' = (q', ρ')` is a fixed point of `T_b` and
`z = (q, ρ)` has `q ⪰ 0` and sup-distance at most `δ` from `z'`, then
`|G(b, z') - G(b, z)| ≤ b² d² (1 + 18 b² d³) δ²`. -/
theorem abs_skVectorPressure_sub_le {d : ℕ} (μ : Measure α) [IsProbabilityMeasure μ]
    (ξ : α → Fin d → ℝ) (hξ : ∀ u, Measurable (fun a => ξ a u))
    (hbound : ∀ a, ∑ u, ξ a u ^ 2 ≤ d) (b : ℝ)
    {z z' : (Fin d → Fin d → ℝ) × (Fin d → Fin d → ℝ)} (hz : (Matrix.of z.1).PosSemidef)
    (hz' : (Matrix.of z'.1).PosSemidef) (hfix : skVectorFixedPointMap μ ξ b z' = z') {δ : ℝ}
    (hδ : 0 ≤ δ) (hzδ : dist z z' ≤ δ) :
    |skVectorPressure μ ξ b z' - skVectorPressure μ ξ b z| ≤
      b ^ 2 * ((d : ℝ) * d * ((1 + 18 * b ^ 2 * (d : ℝ) ^ 3) * δ * δ)) := by
  have h1 : ∀ u v, |z.1 u v - z'.1 u v| ≤ δ := fun u v => by
    calc |z.1 u v - z'.1 u v| = dist (z.1 u v) (z'.1 u v) := (Real.dist_eq _ _).symm
      _ ≤ dist (z.1 u) (z'.1 u) := dist_le_pi_dist _ _ v
      _ ≤ dist z.1 z'.1 := dist_le_pi_dist _ _ u
      _ ≤ dist z z' := by rw [Prod.dist_eq]; exact le_max_left _ _
      _ ≤ δ := hzδ
  have h2 : ∀ u v, |z.2 u v - z'.2 u v| ≤ δ := fun u v => by
    calc |z.2 u v - z'.2 u v| = dist (z.2 u v) (z'.2 u v) := (Real.dist_eq _ _).symm
      _ ≤ dist (z.2 u) (z'.2 u) := dist_le_pi_dist _ _ v
      _ ≤ dist z.2 z'.2 := dist_le_pi_dist _ _ u
      _ ≤ dist z z' := by rw [Prod.dist_eq]; exact le_max_right _ _
      _ ≤ δ := hzδ
  have hz'fix : skVectorFixedPointMap μ ξ b (z'.1, z'.2) = (z'.1, z'.2) := hfix
  have hq := abs_skVectorPressure_q_sub_le μ ξ hξ hbound b (q := z.1) (q' := z'.1) (ρ' := z'.2)
    hz hz' hz'fix hδ h1
  have hρ := abs_skVectorPressure_rho_sub_le μ ξ hξ hbound b (q := z.1) (ρ := z.2) (q' := z'.1)
    (ρ' := z'.2) hz hz' hz'fix h1 h2
  have : skVectorPressure μ ξ b z' - skVectorPressure μ ξ b z =
      (skVectorPressure μ ξ b (z'.1, z'.2) - skVectorPressure μ ξ b (z.1, z'.2)) +
      (skVectorPressure μ ξ b (z.1, z'.2) - skVectorPressure μ ξ b (z.1, z.2)) := by
    simp
  rw [this]
  refine (abs_add_le _ _).trans ?_
  nlinarith [hq, hρ]

/-- **`F(β) = G(β, z(β))` is differentiable with derivative `(β/2) ∑ (ρ² - q²)`** for any family of
fixed points `z(b)` of `T_b` in the cone (proof of Theorem 1.12.3: the stationarity of `G` in `z`,
Lemma 1.12.6, makes the dependence of `z` on `β` second order). -/
theorem hasDerivAt_skVectorPressure_fixedPoint {d : ℕ} (μ : Measure α) [IsProbabilityMeasure μ]
    (ξ : α → Fin d → ℝ) (hξ : ∀ u, Measurable (fun a => ξ a u))
    (hbound : ∀ a, ∑ u, ξ a u ^ 2 ≤ d) {β β₁ : ℝ} (hβ : 0 < β) (hββ₁ : β < β₁)
    (hκ : 18 * β₁ ^ 2 * (d : ℝ) ^ 2 < 1)
    (z : ℝ → (Fin d → Fin d → ℝ) × (Fin d → Fin d → ℝ))
    (hz : ∀ b ∈ Set.Ioo (β / 2) β₁, z b ∈ skVectorFixedPointCone d ∧
      skVectorFixedPointMap μ ξ b (z b) = z b) :
    HasDerivAt (fun b => skVectorPressure μ ξ b (z b))
      (β / 2 * (∑ u, ∑ v, (z β).2 u v ^ 2 - ∑ u, ∑ v, (z β).1 u v ^ 2)) β := by
  have hβmem : β ∈ Set.Ioo (β / 2) β₁ := ⟨half_lt_self hβ, hββ₁⟩
  obtain ⟨hzβ, hfβ⟩ := hz β hβmem
  set L : ℝ := d * (β₁ * ((d : ℝ) * d * d * (4 * 2 * (2 + 1) * d * d) +
    (d : ℝ) * d * (2 * d) * (2 * (2 + 1) * d * d))) / (1 - 18 * β₁ ^ 2 * (d : ℝ) ^ 2) with hL
  have hL0 : 0 ≤ L := div_nonneg (by have := hβ.trans hββ₁; positivity) (sub_pos.2 hκ).le
  refine (hasDerivAt_skVectorPressure_beta μ ξ hξ hbound hzβ.1 hfβ).congr_of_norm_sub_le_mul_sq
    (C := β₁ ^ 2 * ((d : ℝ) * d * ((1 + 18 * β₁ ^ 2 * (d : ℝ) ^ 3) * L * L))) ?_
  filter_upwards [Ioo_mem_nhds hβmem.1 hβmem.2] with b hb
  have hb0 : 0 < b := (half_pos hβ).trans hb.1
  obtain ⟨hzb, hfb⟩ := hz b hb
  have hdist : dist (z β) (z b) ≤ L * |b - β| := by
    rw [abs_sub_comm]
    exact dist_skVectorFixedPoint_le μ ξ hξ hbound hβ hb0 hββ₁.le hb.2.le hκ hzβ hzb hfβ hfb
  refine (abs_skVectorPressure_sub_le μ ξ hξ hbound b hzβ.1 hzb.1 hfb (by positivity)
    hdist).trans ?_
  calc b ^ 2 * ((d : ℝ) * d * ((1 + 18 * b ^ 2 * (d : ℝ) ^ 3) * (L * |b - β|) * (L * |b - β|)))
      ≤ β₁ ^ 2 * ((d : ℝ) * d *
          ((1 + 18 * β₁ ^ 2 * (d : ℝ) ^ 3) * (L * |b - β|) * (L * |b - β|))) := by
        have := hb.2.le
        gcongr
    _ = _ := by rw [Real.norm_eq_abs]; ring

end SpinGlasses
