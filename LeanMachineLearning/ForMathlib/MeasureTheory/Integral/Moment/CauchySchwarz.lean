/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Analysis.Convex.Integral
public import Mathlib.Probability.Moments.Variance
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Moment.SqSub
public import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Iterated.IteratedHolder
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.AddPowEstimates

/-!
# Cauchy–Schwarz and AM-GM bounds for integrals

* `ProbabilityTheory.abs_integral_inner_le_weighted_add`,
  `ProbabilityTheory.integral_inner_le_half_add`,
  `ProbabilityTheory.abs_integral_inner_le_of_integral_norm_sq_le`,
  `ProbabilityTheory.sq_integral_inner_le_integral_norm_sq_mul_integral_norm_sq`,
  `ProbabilityTheory.abs_covariance_le_sqrt_variance_mul_sqrt_variance`: weighted AM-GM
  and Cauchy–Schwarz for vectors in a real inner product space; the real lemmas
  (`abs_integral_mul_le_weighted_add`, `integral_mul_le_half_add`,
  `abs_integral_mul_le_of_integral_sq_le`) are their special cases. The squared form for real
  functions is `TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq`.
* `ProbabilityTheory.sq_integral_mul_le_integral_sq_mul_variance`: the case of a centered variable.
* `ProbabilityTheory.integral_mul_le_mul_integral_add_sqrt_sqrt_mul`: splitting off a rare event,
  `E[F X] ≤ K₀ E F + (E χ)^{1/4} (E X⁴)^{1/4} (E F²)^{1/2}` when `X ≤ K₀` off `{χ = 1}`.
* `ProbabilityTheory.norm_setIntegral_le_mul_of_integral_sq_le`: Cauchy–Schwarz on a small set.
* `ProbabilityTheory.abs_integral_pow_mul_le`: a mixed-power Cauchy–Schwarz bound.
* `MeasureTheory.sq_integral_abs_rpow_half_le`: `(𝔼 |f| ^ (p / 2)) ^ 2 ≤ 𝔼 f ^ 2 𝔼 |f| ^ (p - 2)`.
* Nested integrals `∫ ∫ … ∂(G ω) ∂P`: `abs_integral_integral_inner_le_of_integral_norm_sq_le`,
  `norm_integral_integral_le_mul_sqrt_of_norm_le`,
  `integral_integral_norm_le_of_norm_sub_le_of_sq_le` (a first absolute moment from a second
  moment of an approximation), `integral_integral_mul_le_add_indicator_tail`,
  `abs_integral_integral_mul_mul_indicator_le`, ….
-/

@[expose] public section

namespace ProbabilityTheory

open MeasureTheory
open scoped Topology

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

section InnerCauchySchwarz

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Weighted AM-GM for square-integrable vectors in a real inner product space:
`|E⟪X, Y⟫| ≤ (l E‖X‖² + l⁻¹ E‖Y‖²) / 2` for every `l > 0`. -/
theorem abs_integral_inner_le_weighted_add {X Y : Ω → E} (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ)
    {l : ℝ} (hl : 0 < l) :
    |∫ ω, inner ℝ (X ω) (Y ω) ∂μ| ≤
      (l * ∫ ω, ‖X ω‖ ^ 2 ∂μ + l⁻¹ * ∫ ω, ‖Y ω‖ ^ 2 ∂μ) / 2 := by
  have hXi := hX.norm.integrable_sq
  have hYi := hY.norm.integrable_sq
  have hXY : Integrable (fun ω => inner ℝ (X ω) (Y ω)) μ :=
    (hX.norm.integrable_mul hY.norm).mono'
      (hX.aestronglyMeasurable.inner hY.aestronglyMeasurable)
      (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact abs_real_inner_le_norm _ _)
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add (hXi.const_mul l)
    (hYi.const_mul l⁻¹), ← integral_div]
  refine (abs_integral_le_integral_abs).trans (integral_mono hXY.abs
    (((hXi.const_mul l).add (hYi.const_mul l⁻¹)).div_const 2) fun ω => ?_)
  exact (abs_real_inner_le_norm _ _).trans
    (mul_le_half_mul_add_inv_mul (a := ‖X ω‖) (b := ‖Y ω‖) hl)

/-- AM-GM for square-integrable vectors in a real inner product space:
`E⟪X, Y⟫ ≤ (E‖X‖² + E‖Y‖²) / 2`. -/
theorem integral_inner_le_half_add {X Y : Ω → E} (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) :
    ∫ ω, inner ℝ (X ω) (Y ω) ∂μ ≤ (∫ ω, ‖X ω‖ ^ 2 ∂μ + ∫ ω, ‖Y ω‖ ^ 2 ∂μ) / 2 := by
  simpa using (le_abs_self _).trans (abs_integral_inner_le_weighted_add hX hY one_pos)

/-- **Cauchy-Schwarz with explicit scales** in a real inner product space: if `E‖X‖² ≤ α²` and
`E‖Y‖² ≤ γ²` with `α, γ ≥ 0`, then `|E⟪X, Y⟫| ≤ α γ`. -/
theorem abs_integral_inner_le_of_integral_norm_sq_le {X Y : Ω → E} (hX : MemLp X 2 μ)
    (hY : MemLp Y 2 μ) {α γ : ℝ} (hα : 0 ≤ α) (hγ : 0 ≤ γ) (hXb : ∫ ω, ‖X ω‖ ^ 2 ∂μ ≤ α ^ 2)
    (hYb : ∫ ω, ‖Y ω‖ ^ 2 ∂μ ≤ γ ^ 2) : |∫ ω, inner ℝ (X ω) (Y ω) ∂μ| ≤ α * γ := by
  -- prove the bound for positive scales, then let the slack tend to zero
  suffices h : ∀ α γ : ℝ, 0 < α → 0 < γ → ∫ ω, ‖X ω‖ ^ 2 ∂μ ≤ α ^ 2 →
      ∫ ω, ‖Y ω‖ ^ 2 ∂μ ≤ γ ^ 2 → |∫ ω, inner ℝ (X ω) (Y ω) ∂μ| ≤ α * γ by
    have hlim : Filter.Tendsto (fun δ : ℝ => (α + δ) * (γ + δ)) (𝓝[>] 0) (𝓝 (α * γ)) := by
      have : Continuous fun δ : ℝ => (α + δ) * (γ + δ) := by fun_prop
      simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
    refine ge_of_tendsto hlim (eventually_nhdsWithin_of_forall fun δ (hδ : 0 < δ) => ?_)
    exact h _ _ (add_pos_of_nonneg_of_pos hα hδ) (add_pos_of_nonneg_of_pos hγ hδ)
      (hXb.trans (pow_le_pow_left₀ hα (le_add_of_nonneg_right hδ.le) 2))
      (hYb.trans (pow_le_pow_left₀ hγ (le_add_of_nonneg_right hδ.le) 2))
  clear hα hγ hXb hYb α γ
  intro α γ hα hγ hXb hYb
  refine (abs_integral_inner_le_weighted_add hX hY (div_pos hγ hα)).trans ?_
  have h1 : γ / α * ∫ ω, ‖X ω‖ ^ 2 ∂μ ≤ γ / α * α ^ 2 :=
    mul_le_mul_of_nonneg_left hXb (div_pos hγ hα).le
  have h2 : (γ / α)⁻¹ * ∫ ω, ‖Y ω‖ ^ 2 ∂μ ≤ (γ / α)⁻¹ * γ ^ 2 :=
    mul_le_mul_of_nonneg_left hYb (inv_pos.2 (div_pos hγ hα)).le
  have h3 : γ / α * α ^ 2 = α * γ := by field_simp
  have h4 : (γ / α)⁻¹ * γ ^ 2 = α * γ := by field_simp
  linarith

/-- **Cauchy–Schwarz, squared form**, in a real inner product space:
`(E⟪X, Y⟫)² ≤ E‖X‖² E‖Y‖²`. -/
theorem sq_integral_inner_le_integral_norm_sq_mul_integral_norm_sq {X Y : Ω → E}
    (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) :
    (∫ ω, inner ℝ (X ω) (Y ω) ∂μ) ^ 2 ≤ (∫ ω, ‖X ω‖ ^ 2 ∂μ) * ∫ ω, ‖Y ω‖ ^ 2 ∂μ := by
  have hXi : 0 ≤ ∫ ω, ‖X ω‖ ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
  have hYi : 0 ≤ ∫ ω, ‖Y ω‖ ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
  have h := abs_integral_inner_le_of_integral_norm_sq_le hX hY (Real.sqrt_nonneg _)
    (Real.sqrt_nonneg _) (Real.sq_sqrt hXi).ge (Real.sq_sqrt hYi).ge
  simpa only [sq_abs, mul_pow, Real.sq_sqrt hXi, Real.sq_sqrt hYi] using
    pow_le_pow_left₀ (abs_nonneg _) h 2

end InnerCauchySchwarz

/-- On `ℝ`, the real inner product is multiplication; used to deduce the real Cauchy–Schwarz
lemmas from the inner-product ones. -/
private lemma real_inner_eq_mul' (x y : ℝ) : inner ℝ x y = x * y := by simp [mul_comm]

/-- Weighted AM-GM for square-integrable variables:
`|E[X Y]| ≤ (l E[X²] + l⁻¹ E[Y²]) / 2` for every `l > 0`. Real case of
`abs_integral_inner_le_weighted_add`. -/
theorem abs_integral_mul_le_weighted_add {X Y : Ω → ℝ} (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ)
    {l : ℝ} (hl : 0 < l) :
    |∫ ω, X ω * Y ω ∂μ| ≤ (l * ∫ ω, X ω ^ 2 ∂μ + l⁻¹ * ∫ ω, Y ω ^ 2 ∂μ) / 2 := by
  simpa only [real_inner_eq_mul', Real.norm_eq_abs, sq_abs] using
    abs_integral_inner_le_weighted_add hX hY hl

/-- AM-GM for square-integrable variables: `E[X Y] ≤ (E[X²] + E[Y²]) / 2`. Real case of
`integral_inner_le_half_add`. -/
theorem integral_mul_le_half_add {X Y : Ω → ℝ} (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) :
    ∫ ω, X ω * Y ω ∂μ ≤ (∫ ω, X ω ^ 2 ∂μ + ∫ ω, Y ω ^ 2 ∂μ) / 2 := by
  simpa only [real_inner_eq_mul', Real.norm_eq_abs, sq_abs] using integral_inner_le_half_add hX hY

/-- **Cauchy-Schwarz with explicit scales:** if `E[X²] ≤ α²` and `E[Y²] ≤ γ²` with `α, γ ≥ 0`,
then `|E[X Y]| ≤ α γ`. Real case of `abs_integral_inner_le_of_integral_norm_sq_le`. -/
theorem abs_integral_mul_le_of_integral_sq_le {X Y : Ω → ℝ} (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ)
    {α γ : ℝ} (hα : 0 ≤ α) (hγ : 0 ≤ γ) (hXb : ∫ ω, X ω ^ 2 ∂μ ≤ α ^ 2)
    (hYb : ∫ ω, Y ω ^ 2 ∂μ ≤ γ ^ 2) : |∫ ω, X ω * Y ω ∂μ| ≤ α * γ := by
  simpa only [real_inner_eq_mul', Real.norm_eq_abs, sq_abs] using
    abs_integral_inner_le_of_integral_norm_sq_le hX hY hα hγ
    (by simpa only [real_inner_eq_mul', Real.norm_eq_abs, sq_abs] using hXb)
    (by simpa only [real_inner_eq_mul', Real.norm_eq_abs, sq_abs] using hYb)

/-- **Cauchy–Schwarz for the covariance:** `|cov(X, Y)| ≤ √Var X √Var Y`. -/
theorem abs_covariance_le_sqrt_variance_mul_sqrt_variance [IsFiniteMeasure μ] {X Y : Ω → ℝ}
    (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) :
    |cov[X, Y; μ]| ≤ √(Var[X; μ]) * √(Var[Y; μ]) := by
  have hsq : ∀ Z : Ω → ℝ, MemLp Z 2 μ →
      ∫ ω, (Z ω - ∫ x, Z x ∂μ) ^ 2 ∂μ ≤ √(Var[Z; μ]) ^ 2 := fun Z hZ => by
    rw [Real.sq_sqrt (variance_nonneg _ _),
      variance_eq_integral hZ.aestronglyMeasurable.aemeasurable]
  exact abs_integral_mul_le_of_integral_sq_le (hX.sub (memLp_const _)) (hY.sub (memLp_const _))
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) (hsq X hX) (hsq Y hY)

/-- **Cauchy–Schwarz with a centered variable:** if `𝔼 X = 0`, then `(𝔼 X Y)² ≤ 𝔼 X² Var Y`. For a
standard Gaussian variable `X` and `Y = f(X)` this is a lower bound for the variance,
`(𝔼 f'(X))² ≤ Var f(X)`, by Stein's lemma. -/
theorem sq_integral_mul_le_integral_sq_mul_variance [IsFiniteMeasure μ] {X Y : Ω → ℝ}
    (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) (hX0 : ∫ ω, X ω ∂μ = 0) :
    (∫ ω, X ω * Y ω ∂μ) ^ 2 ≤ (∫ ω, X ω ^ 2 ∂μ) * Var[Y; μ] := by
  have h := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq
    (g := fun ω => Y ω - ∫ x, Y x ∂μ) hX (hY.sub (memLp_const _))
  rw [variance_eq_integral hY.aestronglyMeasurable.aemeasurable]
  have e : ∫ ω, X ω * (Y ω - ∫ x, Y x ∂μ) ∂μ = ∫ ω, X ω * Y ω ∂μ := by
    simp only [mul_sub]
    refine (integral_sub (hX.integrable_mul hY) ((hX.integrable one_le_two).mul_const _)).trans ?_
    rw [integral_mul_const, hX0, zero_mul, sub_zero]
    rfl
  rwa [e] at h

/-- Where `c < 1` the factor `x` is at most `K`, so `f x ≤ K f + f (c x)` for `f, x ≥ 0`. -/
private theorem mul_le_mul_add_mul_mul {f x c K : ℝ} (hf : 0 ≤ f) (hx : 0 ≤ x) (hc : 0 ≤ c)
    (hc1 : c ≤ 1) (hK : 0 ≤ K) (h : c < 1 → x ≤ K) : f * x ≤ K * f + f * (c * x) := by
  rcases hc1.lt_or_eq with h1 | rfl
  · rw [mul_comm K]
    exact (mul_le_mul_of_nonneg_left (h h1) hf).trans
      (le_add_of_nonneg_right (mul_nonneg hf (mul_nonneg hc hx)))
  · rw [one_mul]
    exact le_add_of_nonneg_left (mul_nonneg hK hf)

/-- **Splitting off a rare event by Cauchy–Schwarz twice.** Let `F, X ≥ 0` with `F` square
integrable and `X` in `L⁴` under a finite measure, and let `0 ≤ χ ≤ 1` (typically the
indicator of a rare event) be such that `X ≤ K₀` wherever `χ < 1`. Then
`E[F X] ≤ K₀ E F + (E χ)^{1/4} (E X⁴)^{1/4} (E F²)^{1/2}`. -/
theorem integral_mul_le_mul_integral_add_sqrt_sqrt_mul [IsFiniteMeasure μ] {F X χ : Ω → ℝ}
    (hF0 : ∀ ω, 0 ≤ F ω) (hX0 : ∀ ω, 0 ≤ X ω) (hχ0 : ∀ ω, 0 ≤ χ ω) (hχ1 : ∀ ω, χ ω ≤ 1)
    {K₀ : ℝ} (hK₀ : 0 ≤ K₀) (hXχ : ∀ ω, χ ω < 1 → X ω ≤ K₀) (hF : MemLp F 2 μ)
    (hX : MemLp X 4 μ) (hχ : AEStronglyMeasurable χ μ) :
    ∫ ω, F ω * X ω ∂μ ≤ K₀ * ∫ ω, F ω ∂μ +
      √(√(∫ ω, χ ω ∂μ)) * √(√(∫ ω, X ω ^ 4 ∂μ)) * √(∫ ω, F ω ^ 2 ∂μ) := by
  have hX2 : MemLp X 2 μ := hX.mono_exponent (by norm_num)
  have hχX : MemLp (fun ω => χ ω * X ω) 2 μ :=
    hX2.of_le (hχ.mul hX.aestronglyMeasurable) (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hχ0 ω)]
      exact mul_le_of_le_one_left (abs_nonneg _) (hχ1 ω))
  have hχ2 : MemLp (fun ω => χ ω ^ 2) 2 μ :=
    (memLp_const (1 : ℝ)).of_le (hχ.pow 2) (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_one, abs_of_nonneg (sq_nonneg _)]
      exact pow_le_one₀ (hχ0 ω) (hχ1 ω))
  have hXsq : MemLp (fun ω => X ω ^ 2) 2 μ := by
    refine (memLp_two_iff_integrable_sq (hX.aestronglyMeasurable.pow 2)).2 ?_
    refine (hX.integrable_norm_pow (by norm_num)).congr (ae_of_all _ fun ω => ?_)
    simp only [Real.norm_eq_abs, abs_of_nonneg (hX0 ω), Pi.pow_apply]
    ring
  have hFi : Integrable F μ := hF.integrable one_le_two
  have hχi : Integrable χ μ := .of_bound hχ 1 (ae_of_all _ fun ω => by
    rw [Real.norm_of_nonneg (hχ0 ω)]; exact hχ1 ω)
  have hpt (ω : Ω) := mul_le_mul_add_mul_mul (hF0 ω) (hX0 ω) (hχ0 ω) (hχ1 ω) hK₀ (hXχ ω)
  have hsplit : ∫ ω, F ω * X ω ∂μ ≤ K₀ * ∫ ω, F ω ∂μ + ∫ ω, F ω * (χ ω * X ω) ∂μ := by
    rw [← integral_const_mul K₀, ← integral_add (g := fun ω => F ω * (χ ω * X ω))
      (hFi.const_mul K₀) (hF.integrable_mul hχX)]
    exact integral_mono (hF.integrable_mul hX2) ((hFi.const_mul K₀).add
      (hF.integrable_mul hχX)) hpt
  have hI0 : 0 ≤ ∫ ω, χ ω ∂μ := integral_nonneg hχ0
  have hX40 : 0 ≤ ∫ ω, X ω ^ 4 ∂μ := integral_nonneg fun ω => by positivity
  -- `E (χ X)² ≤ (E χ)^{1/2} (E X⁴)^{1/2}`
  have hχX2 : ∫ ω, (χ ω * X ω) ^ 2 ∂μ ≤ (√(√(∫ ω, χ ω ∂μ)) * √(√(∫ ω, X ω ^ 4 ∂μ))) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt (Real.sqrt_nonneg _)]
    have h := abs_integral_mul_le_of_integral_sq_le hχ2 hXsq (Real.sqrt_nonneg _)
      (Real.sqrt_nonneg _) (α := √(∫ ω, χ ω ∂μ)) (γ := √(∫ ω, X ω ^ 4 ∂μ)) ?_ ?_
    · refine le_trans (le_of_eq ?_) ((le_abs_self _).trans h)
      exact integral_congr_ae (ae_of_all _ fun ω => by ring)
    · rw [Real.sq_sqrt hI0]
      refine integral_mono (hχ2.integrable_sq) hχi fun ω => ?_
      have h0 := hχ0 ω
      have h1 := hχ1 ω
      calc (χ ω ^ 2) ^ 2 = χ ω * χ ω ^ 3 := by ring
        _ ≤ χ ω * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ h0 h1) h0
        _ = χ ω := mul_one _
    · rw [Real.sq_sqrt hX40]
      exact le_of_eq (integral_congr_ae (ae_of_all _ fun ω => by ring))
  have hCS := abs_integral_mul_le_of_integral_sq_le hF hχX (Real.sqrt_nonneg _)
    (by positivity) (Real.sq_sqrt (integral_nonneg fun ω => sq_nonneg (F ω))).ge hχX2
  refine hsplit.trans (add_le_add_right ((le_abs_self _).trans (hCS.trans_eq ?_)) _)
  ring

/-- **Cauchy-Schwarz on a small set:** if `μ S ≤ α²` and `E[‖X‖²] ≤ γ²`, then
`‖∫_S X‖ ≤ α γ`. -/
theorem norm_setIntegral_le_mul_of_integral_sq_le {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {S : Set Ω} (hS : MeasurableSet S) (hSfin : μ S ≠ ⊤) {X : Ω → V}
    (hX : MemLp X 2 μ) {α γ : ℝ} (hα : 0 ≤ α) (hγ : 0 ≤ γ) (hSb : μ.real S ≤ α ^ 2)
    (hXb : ∫ ω, ‖X ω‖ ^ 2 ∂μ ≤ γ ^ 2) : ‖∫ ω in S, X ω ∂μ‖ ≤ α * γ := by
  have h1 : MemLp (S.indicator fun _ => (1 : ℝ)) 2 μ :=
    memLp_indicator_const 2 hS.nullMeasurableSet 1 (Or.inr hSfin)
  have hCS := integral_mul_norm_le_Lp_mul_Lq (μ := μ) (f := S.indicator fun _ => (1 : ℝ))
    (g := fun ω => ‖X ω‖) Real.HolderConjugate.two_two (by rwa [ENNReal.ofReal_ofNat])
    (by rw [ENNReal.ofReal_ofNat]; exact hX.norm)
  simp only [Real.rpow_two, norm_norm, ← Real.sqrt_eq_rpow] at hCS
  have h2 : ∫ ω, ‖S.indicator (fun _ => (1 : ℝ)) ω‖ ^ 2 ∂μ = μ.real S := by
    rw [← integral_indicator_one hS]
    exact integral_congr_ae (ae_of_all _ fun ω => by by_cases h : ω ∈ S <;> simp [h])
  have h3 : ‖∫ ω in S, X ω ∂μ‖ ≤ ∫ ω, ‖S.indicator (fun _ => (1 : ℝ)) ω‖ * ‖X ω‖ ∂μ := by
    refine (norm_integral_le_integral_norm _).trans_eq ?_
    rw [← integral_indicator hS]
    exact integral_congr_ae (ae_of_all _ fun ω => by by_cases h : ω ∈ S <;> simp [h])
  refine h3.trans (hCS.trans (mul_le_mul ?_ ?_ (Real.sqrt_nonneg _) hα))
  · rw [h2]
    exact Real.sqrt_le_iff.2 ⟨hα, hSb⟩
  · exact Real.sqrt_le_iff.2 ⟨hγ, hXb⟩

/-- A mixed-power Cauchy-Schwarz bound on an arbitrary measure: an order-`2p` moment for
`V` and an `L²` bound of order `ε⁴` for `Q` give order `ε^(p+2)` for `∫ V^p Q`. -/
theorem abs_integral_pow_mul_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {V Q : Ω → ℝ} (hV : AEStronglyMeasurable V P) (hQ : MemLp Q 2 P)
    {ε K C : ℝ} (hε : 0 ≤ ε) (hK : 0 ≤ K) (hC : 0 ≤ C) {p : ℕ}
    (hVi : Integrable (fun ω => V ω ^ (2 * p)) P) (hVb : ∫ ω, V ω ^ (2 * p) ∂P ≤ K * ε ^ (2 * p))
    (hQ2 : ∫ ω, Q ω ^ 2 ∂P ≤ C * ε ^ 4) :
    |∫ ω, V ω ^ p * Q ω ∂P| ≤ Real.sqrt (K * C) * ε ^ (p + 2) := by
  have hX : MemLp (fun ω => V ω ^ p) 2 P := by
    refine (memLp_two_iff_integrable_sq (hV.pow p)).2 ?_
    simpa only [Pi.pow_apply, ← pow_mul, mul_comm] using hVi
  have h := abs_integral_mul_le_of_integral_sq_le hX hQ (α := Real.sqrt K * ε ^ p)
    (γ := Real.sqrt C * ε ^ 2) (by positivity) (by positivity)
    (by
      simp only [← pow_mul, mul_comm p 2] at hVb ⊢
      rw [mul_pow, Real.sq_sqrt hK, ← pow_mul, mul_comm 2 p]
      simpa only [mul_comm p 2, ← pow_mul] using hVb)
    (by
      rw [mul_pow, Real.sq_sqrt hC, ← pow_mul]
      exact hQ2)
  refine h.trans (le_of_eq ?_)
  rw [Real.sqrt_mul hK]
  ring

/-! ### Nested integrals -/

/-- **Iterated Cauchy-Schwarz for a two-level expectation**, for vectors in a real inner product
space: if `U ω, V ω ∈ L²(μ ω)` for every `ω` and `ω ↦ ∫ ‖U‖² ∂(μ ω)` and `ω ↦ ∫ ‖V‖² ∂(μ ω)` are
integrable under `P` with expectations `≤ α²` and `≤ γ²` (`α, γ ≥ 0`), and
`ω ↦ ∫ ⟪U, V⟫ ∂(μ ω)` is a.e. strongly measurable, then `ω ↦ ∫ ⟪U, V⟫ ∂(μ ω)` is integrable and
`|∫ ω, ∫ ⟪U, V⟫ ∂(μ ω) ∂P| ≤ α * γ`. -/
theorem abs_integral_integral_inner_le_of_integral_norm_sq_le {Ω Γ E : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Γ] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {P : Measure Ω} {μ : Ω → Measure Γ}
    {U V : Ω → Γ → E} (hU2 : ∀ ω, MemLp (U ω) 2 (μ ω)) (hV2 : ∀ ω, MemLp (V ω) 2 (μ ω))
    (hUVm : AEStronglyMeasurable (fun ω => ∫ x, inner ℝ (U ω x) (V ω x) ∂(μ ω)) P)
    (hUi : Integrable (fun ω => ∫ x, ‖U ω x‖ ^ 2 ∂(μ ω)) P)
    (hVi : Integrable (fun ω => ∫ x, ‖V ω x‖ ^ 2 ∂(μ ω)) P)
    {α γ : ℝ} (hα : 0 ≤ α) (hγ : 0 ≤ γ)
    (hUb : ∫ ω, ∫ x, ‖U ω x‖ ^ 2 ∂(μ ω) ∂P ≤ α ^ 2)
    (hVb : ∫ ω, ∫ x, ‖V ω x‖ ^ 2 ∂(μ ω) ∂P ≤ γ ^ 2) :
    Integrable (fun ω => ∫ x, inner ℝ (U ω x) (V ω x) ∂(μ ω)) P ∧
      |∫ ω, ∫ x, inner ℝ (U ω x) (V ω x) ∂(μ ω) ∂P| ≤ α * γ := by
  have hsq {W : Ω → Γ → E} (hWi : Integrable (fun ω => ∫ x, ‖W ω x‖ ^ 2 ∂(μ ω)) P) :
      MemLp (fun ω => Real.sqrt (∫ x, ‖W ω x‖ ^ 2 ∂(μ ω))) 2 P := by
    refine (memLp_two_iff_integrable_sq (Continuous.comp_aestronglyMeasurable Real.continuous_sqrt
      hWi.aestronglyMeasurable)).2 ?_
    exact hWi.congr (ae_of_all _ fun ω =>
      (Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)).symm)
  set sU : Ω → ℝ := fun ω => Real.sqrt (∫ x, ‖U ω x‖ ^ 2 ∂(μ ω))
  set sV : Ω → ℝ := fun ω => Real.sqrt (∫ x, ‖V ω x‖ ^ 2 ∂(μ ω))
  have hsU2 : MemLp sU 2 P := hsq hUi
  have hsV2 : MemLp sV 2 P := hsq hVi
  have hpt : ∀ ω, |∫ x, inner ℝ (U ω x) (V ω x) ∂(μ ω)| ≤ sU ω * sV ω := fun ω =>
    abs_integral_inner_le_of_integral_norm_sq_le (hU2 ω) (hV2 ω) (Real.sqrt_nonneg _)
      (Real.sqrt_nonneg _) (Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)).ge
      (Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)).ge
  have hdom : Integrable (fun ω => sU ω * sV ω) P := hsU2.integrable_mul hsV2
  have hint : Integrable (fun ω => ∫ x, inner ℝ (U ω x) (V ω x) ∂(μ ω)) P :=
    hdom.mono' hUVm (ae_of_all _ fun ω => (Real.norm_eq_abs _).trans_le (hpt ω))
  refine ⟨hint, (abs_integral_le_integral_abs.trans
    (integral_mono hint.abs hdom hpt)).trans ?_⟩
  refine (le_abs_self _).trans (abs_integral_mul_le_of_integral_sq_le hsU2 hsV2 hα hγ ?_ ?_)
  · refine (integral_congr_ae (ae_of_all _ fun ω => ?_)).trans_le hUb
    exact Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)
  · refine (integral_congr_ae (ae_of_all _ fun ω => ?_)).trans_le hVb
    exact Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)

/-- **Iterated Cauchy-Schwarz for a two-level expectation:** if `U ω, V ω ∈ L²(μ ω)` for every `ω`
and `ω ↦ ∫ U² ∂(μ ω)` and `ω ↦ ∫ V² ∂(μ ω)` are integrable under `P` with expectations `≤ α²`
and `≤ γ²` (`α, γ ≥ 0`), and `ω ↦ ∫ U V ∂(μ ω)` is a.e. strongly measurable, then
`ω ↦ ∫ U V ∂(μ ω)` is integrable and `|∫ ω, ∫ U V ∂(μ ω) ∂P| ≤ α * γ`. Real case of
`abs_integral_integral_inner_le_of_integral_norm_sq_le`. -/
theorem abs_integral_integral_mul_le_of_integral_sq_le {Ω Γ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Γ] {P : Measure Ω} {μ : Ω → Measure Γ}
    {U V : Ω → Γ → ℝ} (hU2 : ∀ ω, MemLp (U ω) 2 (μ ω)) (hV2 : ∀ ω, MemLp (V ω) 2 (μ ω))
    (hUVm : AEStronglyMeasurable (fun ω => ∫ x, U ω x * V ω x ∂(μ ω)) P)
    (hUi : Integrable (fun ω => ∫ x, U ω x ^ 2 ∂(μ ω)) P)
    (hVi : Integrable (fun ω => ∫ x, V ω x ^ 2 ∂(μ ω)) P)
    {α γ : ℝ} (hα : 0 ≤ α) (hγ : 0 ≤ γ)
    (hUb : ∫ ω, ∫ x, U ω x ^ 2 ∂(μ ω) ∂P ≤ α ^ 2)
    (hVb : ∫ ω, ∫ x, V ω x ^ 2 ∂(μ ω) ∂P ≤ γ ^ 2) :
    Integrable (fun ω => ∫ x, U ω x * V ω x ∂(μ ω)) P ∧
      |∫ ω, ∫ x, U ω x * V ω x ∂(μ ω) ∂P| ≤ α * γ := by
  simpa only [real_inner_eq_mul', Real.norm_eq_abs, sq_abs] using
    abs_integral_integral_inner_le_of_integral_norm_sq_le hU2 hV2
      (by simpa only [real_inner_eq_mul'] using hUVm)
      (by simpa only [Real.norm_eq_abs, sq_abs] using hUi)
      (by simpa only [Real.norm_eq_abs, sq_abs] using hVi) hα hγ
      (by simpa only [Real.norm_eq_abs, sq_abs] using hUb)
      (by simpa only [Real.norm_eq_abs, sq_abs] using hVb)

/-- Two applications of Cauchy--Schwarz bound an iterated absolute product
by one second moment and two fourth moments. -/
theorem integral_integral_abs_mul_mul_le_of_memLp
    {Ω Γ : Type*} [MeasurableSpace Ω] [MeasurableSpace Γ]
    {P : Measure Ω} {μ : Ω → Measure Γ}
    {F U V : Ω → Γ → ℝ}
    (hF : ∀ ω, MemLp (F ω) 2 (μ ω))
    (hU : ∀ ω, MemLp (U ω) 4 (μ ω)) (hV : ∀ ω, MemLp (V ω) 4 (μ ω))
    (hUVm : AEStronglyMeasurable (fun ω => ∫ x, (U ω x * V ω x) ^ 2 ∂(μ ω)) P)
    (hFUVm : AEStronglyMeasurable (fun ω => ∫ x, |F ω x * U ω x * V ω x| ∂(μ ω)) P)
    (hFi : Integrable (fun ω => ∫ x, F ω x ^ 2 ∂(μ ω)) P)
    (hUi : Integrable (fun ω => ∫ x, U ω x ^ 4 ∂(μ ω)) P)
    (hVi : Integrable (fun ω => ∫ x, V ω x ^ 4 ∂(μ ω)) P) :
    Integrable (fun ω => ∫ x, |F ω x * U ω x * V ω x| ∂(μ ω)) P ∧
      (∫ ω, ∫ x, |F ω x * U ω x * V ω x| ∂(μ ω) ∂P) ≤
        Real.sqrt (∫ ω, ∫ x, F ω x ^ 2 ∂(μ ω) ∂P) *
          Real.sqrt (Real.sqrt (∫ ω, ∫ x, U ω x ^ 4 ∂(μ ω) ∂P) *
            Real.sqrt (∫ ω, ∫ x, V ω x ^ 4 ∂(μ ω) ∂P)) := by
  have hsquare {ω : Ω} {G : Γ → ℝ} (hG : MemLp G 4 (μ ω)) :
      MemLp (fun x => G x ^ 2) 2 (μ ω) := by
    change MemLp (G ^ 2) 2 (μ ω)
    simpa only [pow_two] using (hG.mul hG : MemLp (G * G) 2 (μ ω))
  have hU4₀ : 0 ≤ ∫ ω, ∫ x, U ω x ^ 4 ∂(μ ω) ∂P :=
    integral_nonneg fun _ => integral_nonneg fun _ => by positivity
  have hV4₀ : 0 ≤ ∫ ω, ∫ x, V ω x ^ 4 ∂(μ ω) ∂P :=
    integral_nonneg fun _ => integral_nonneg fun _ => by positivity
  have hF2₀ : 0 ≤ ∫ ω, ∫ x, F ω x ^ 2 ∂(μ ω) ∂P :=
    integral_nonneg fun _ => integral_nonneg fun _ => by positivity
  have hUM (ω : Ω) (x : Γ) : (U ω x ^ 2) ^ 2 = U ω x ^ 4 := by ring
  have hVM (ω : Ω) (x : Γ) : (V ω x ^ 2) ^ 2 = V ω x ^ 4 := by ring
  have hUV (ω : Ω) (x : Γ) : U ω x ^ 2 * V ω x ^ 2 = (U ω x * V ω x) ^ 2 :=
    (mul_pow _ _ _).symm
  have h := abs_integral_integral_mul_le_of_integral_sq_le
    (U := fun ω x => U ω x ^ 2) (V := fun ω x => V ω x ^ 2)
    (fun ω => hsquare (hU ω)) (fun ω => hsquare (hV ω))
    (by simpa only [hUV] using hUVm)
    (by simpa only [hUM] using hUi) (by simpa only [hVM] using hVi)
    (Real.sqrt_nonneg (∫ ω, ∫ x, U ω x ^ 4 ∂(μ ω) ∂P))
    (Real.sqrt_nonneg (∫ ω, ∫ x, V ω x ^ 4 ∂(μ ω) ∂P))
    (by simp only [hUM, Real.sq_sqrt hU4₀, le_refl])
    (by simp only [hVM, Real.sq_sqrt hV4₀, le_refl])
  simp only [hUV] at h
  have hUVLp (ω : Ω) : MemLp (fun x => |U ω x * V ω x|) 2 (μ ω) :=
    ((hU ω).mul (hV ω)).abs
  have hBound (ω : Ω) (x : Γ) : |F ω x| * |U ω x * V ω x| = |F ω x * U ω x * V ω x| := by
    rw [← abs_mul, mul_assoc]
  have hUV2 :
      (∫ ω, ∫ x, (U ω x * V ω x) ^ 2 ∂(μ ω) ∂P) ≤
        Real.sqrt (∫ ω, ∫ x, U ω x ^ 4 ∂(μ ω) ∂P) *
          Real.sqrt (∫ ω, ∫ x, V ω x ^ 4 ∂(μ ω) ∂P) :=
    (le_abs_self _).trans h.2
  have h' := abs_integral_integral_mul_le_of_integral_sq_le
    (U := fun ω x => |F ω x|) (V := fun ω x => |U ω x * V ω x|)
    (fun ω => (hF ω).abs) hUVLp
    (by simpa only [hBound] using hFUVm)
    (by simpa only [sq_abs] using hFi) (by simpa only [sq_abs] using h.1)
    (Real.sqrt_nonneg (∫ ω, ∫ x, F ω x ^ 2 ∂(μ ω) ∂P))
    (Real.sqrt_nonneg (Real.sqrt (∫ ω, ∫ x, U ω x ^ 4 ∂(μ ω) ∂P) *
      Real.sqrt (∫ ω, ∫ x, V ω x ^ 4 ∂(μ ω) ∂P)))
    (by simp only [sq_abs, Real.sq_sqrt hF2₀, le_refl])
    (by rw [Real.sq_sqrt (by positivity)]; simpa only [sq_abs] using hUV2)
  simp only [hBound] at h'
  exact ⟨h'.1, (le_abs_self _).trans h'.2⟩

/-- A bounded multiplier times a nonnegative integrand is controlled by the iterated
second moment of the integrand under laws that are zero or probability measures; the integrand
`F` takes values in any real normed space. No measurability of `w ↦ ∫ U w ∂μ w` is needed: the
bound goes through `∫ U ≤ (∫ U²)^{1/2}` for each `w` and concave Jensen for `P`. -/
theorem norm_integral_integral_le_mul_sqrt_of_norm_le {Ω Γ E : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Γ] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : Measure Ω} [IsZeroOrProbabilityMeasure P] {μ : Ω → Measure Γ}
    [∀ w, IsZeroOrProbabilityMeasure (μ w)] {F : Ω → Γ → E} {U : Ω → Γ → ℝ}
    (hU2 : ∀ w, MemLp (U w) 2 (μ w))
    (hUi : Integrable (fun w => ∫ x, U w x ^ 2 ∂μ w) P)
    {B A : ℝ} (hB : 0 ≤ B)
    (hUb : ∫ w, ∫ x, U w x ^ 2 ∂μ w ∂P ≤ A)
    (hF : ∀ w x, ‖F w x‖ ≤ B * U w x) :
    ‖∫ w, ∫ x, F w x ∂μ w ∂P‖ ≤ B * Real.sqrt A := by
  rcases eq_zero_or_isProbabilityMeasure P with h0 | hP
  · rw [h0]
    simpa using mul_nonneg hB (Real.sqrt_nonneg A)
  have hs0 : 0 ≤ᵐ[P] fun w => ∫ x, U w x ^ 2 ∂μ w :=
    ae_of_all _ fun _ => integral_nonneg fun _ => sq_nonneg _
  have hJ := integral_rpow_le_rpow_integral (p := 1 / 2) (by norm_num) (by norm_num) hs0 hUi
  simp only [← Real.sqrt_eq_rpow] at hJ
  have hpt : ∀ w, ‖∫ x, F w x ∂μ w‖ ≤ B * Real.sqrt (∫ x, U w x ^ 2 ∂μ w) := by
    intro w
    rcases eq_zero_or_isProbabilityMeasure (μ w) with h | h
    · simp [h]
    have hint := (hU2 w).integrable one_le_two
    have h1 : ‖∫ x, F w x ∂μ w‖ ≤ B * ∫ x, U w x ∂μ w := by
      rw [← integral_const_mul]
      exact norm_integral_le_of_norm_le (hint.const_mul B) (ae_of_all _ fun x => hF w x)
    have h2 : ∫ x, U w x ∂μ w ≤ Real.sqrt (∫ x, U w x ^ 2 ∂μ w) := by
      have := abs_integral_mul_le_of_integral_sq_le (hU2 w) (memLp_const (1 : ℝ))
        (Real.sqrt_nonneg _) zero_le_one
        (by rw [Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)])
        (by simp)
      simpa using (le_abs_self _).trans this
    exact h1.trans (mul_le_mul_of_nonneg_left h2 hB)
  refine (norm_integral_le_of_norm_le (hJ.1.const_mul B) (ae_of_all _ hpt)).trans ?_
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (hJ.2.trans (Real.sqrt_le_sqrt hUb)) hB

/-- A bounded multiplier times a nonnegative integrand is controlled by the iterated
second moment of the integrand under laws that are zero or probability measures. Real case of
`norm_integral_integral_le_mul_sqrt_of_norm_le`. -/
theorem abs_integral_integral_le_mul_sqrt_of_abs_le {Ω Γ : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Γ]
    {P : Measure Ω} [IsZeroOrProbabilityMeasure P] {μ : Ω → Measure Γ}
    [∀ w, IsZeroOrProbabilityMeasure (μ w)] {F U : Ω → Γ → ℝ}
    (hU2 : ∀ w, MemLp (U w) 2 (μ w))
    (hUi : Integrable (fun w => ∫ x, U w x ^ 2 ∂μ w) P)
    {B A : ℝ} (hB : 0 ≤ B)
    (hUb : ∫ w, ∫ x, U w x ^ 2 ∂μ w ∂P ≤ A)
    (hF : ∀ w x, |F w x| ≤ B * U w x) :
    |∫ w, ∫ x, F w x ∂μ w ∂P| ≤ B * Real.sqrt A := by
  simpa only [Real.norm_eq_abs] using norm_integral_integral_le_mul_sqrt_of_norm_le hU2 hUi
    hB hUb (F := F) (by simpa only [Real.norm_eq_abs] using hF)

/-- **A first moment from a second moment, for nested integrals.** For `f, g` with values in a
normed group, if `‖f − g‖ ≤ b ω` pointwise and `E ∫ ‖g‖² ∂(μ ω) ≤ ε²` with `ε > 0`, then
`E ∫ ‖f‖ ∂(μ ω) ≤ E b + ε`. The proof uses `2 ε ‖g‖ ≤ ε² + ‖g‖²` instead of the Cauchy–Schwarz
inequality, so no integrability of `f` is needed. -/
theorem integral_integral_norm_le_of_norm_sub_le_of_sq_le {Ω Γ E : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Γ] [NormedAddCommGroup E] {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : Ω → Measure Γ} [∀ ω, IsProbabilityMeasure (μ ω)] {f g : Ω → Γ → E} {b : Ω → ℝ} {ε : ℝ}
    (hε : 0 < ε) (hfg : ∀ ω x, ‖f ω x - g ω x‖ ≤ b ω)
    (hg : ∀ ω, Integrable (fun x => ‖g ω x‖ ^ 2) (μ ω))
    (hgi : Integrable (fun ω => ∫ x, ‖g ω x‖ ^ 2 ∂μ ω) P) (hb : Integrable b P)
    (hsq : ∫ ω, ∫ x, ‖g ω x‖ ^ 2 ∂μ ω ∂P ≤ ε ^ 2) :
    ∫ ω, ∫ x, ‖f ω x‖ ∂μ ω ∂P ≤ ∫ ω, b ω ∂P + ε := by
  have hpt : ∀ ω x, ‖f ω x‖ ≤ b ω + ε / 2 + (2 * ε)⁻¹ * ‖g ω x‖ ^ 2 := fun ω x => by
    have h1 : ‖f ω x‖ ≤ b ω + ‖g ω x‖ := by
      have := norm_sub_norm_le (f ω x) (g ω x)
      linarith [hfg ω x]
    have h2 : ‖g ω x‖ ≤ ε / 2 + (2 * ε)⁻¹ * ‖g ω x‖ ^ 2 := by
      rw [← sub_nonneg]
      have : ε / 2 + (2 * ε)⁻¹ * ‖g ω x‖ ^ 2 - ‖g ω x‖ = (2 * ε)⁻¹ * (‖g ω x‖ - ε) ^ 2 := by
        field_simp
        ring
      rw [this]
      positivity
    linarith
  have hin : ∀ ω, ∫ x, ‖f ω x‖ ∂μ ω ≤ b ω + ε / 2 + (2 * ε)⁻¹ * ∫ x, ‖g ω x‖ ^ 2 ∂μ ω :=
    fun ω => by
      calc ∫ x, ‖f ω x‖ ∂μ ω ≤ ∫ x, (b ω + ε / 2 + (2 * ε)⁻¹ * ‖g ω x‖ ^ 2) ∂μ ω :=
            integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
              ((integrable_const _).add ((hg ω).const_mul _)) (ae_of_all _ (hpt ω))
        _ = _ := by
            rw [integral_add (integrable_const _) ((hg ω).const_mul _), integral_const,
              integral_const_mul]
            simp
  have h1 : Integrable (fun ω => b ω + ε / 2) P := hb.add (integrable_const _)
  have h2 : Integrable (fun ω => (2 * ε)⁻¹ * ∫ x, ‖g ω x‖ ^ 2 ∂μ ω) P := hgi.const_mul _
  calc ∫ ω, ∫ x, ‖f ω x‖ ∂μ ω ∂P
      ≤ ∫ ω, (b ω + ε / 2 + (2 * ε)⁻¹ * ∫ x, ‖g ω x‖ ^ 2 ∂μ ω) ∂P :=
        integral_mono_of_nonneg (ae_of_all _ fun ω => integral_nonneg fun _ => norm_nonneg _)
          (h1.add h2) (ae_of_all _ hin)
    _ = ∫ ω, b ω ∂P + ε / 2 + (2 * ε)⁻¹ * ∫ ω, ∫ x, ‖g ω x‖ ^ 2 ∂μ ω ∂P := by
        rw [integral_add h1 h2, integral_add hb (integrable_const _), integral_const,
          integral_const_mul]
        simp
    _ ≤ ∫ ω, b ω ∂P + ε / 2 + (2 * ε)⁻¹ * ε ^ 2 := by gcongr
    _ = ∫ ω, b ω ∂P + ε := by
        field_simp
        ring

/-- **A rare event in a two-level expectation, by Cauchy-Schwarz twice.** If `𝔼 ⟨X^4⟩ ≤ C_X`,
`𝔼 ⟨1_S⟩ ≤ δ^4` and `𝔼 ⟨F^2⟩ ≤ A^2`, then `|𝔼 ⟨F X 1_S⟩| ≤ √(√C_X) δ A`. -/
theorem abs_integral_integral_mul_mul_indicator_le {Ω Γ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Γ] {P : Measure Ω} {μ : Ω → Measure Γ} [∀ ω, IsFiniteMeasure (μ ω)]
    {F X : Γ → ℝ} {S : Set Γ} (hS : MeasurableSet S) (hFm : Measurable F) (hXm : Measurable X)
    (hF2 : ∀ ω, MemLp F 2 (μ ω)) (hX4 : ∀ ω, MemLp X 4 (μ ω))
    {C_X δ A : ℝ} (hCX : 0 ≤ C_X) (hδ : 0 ≤ δ) (hA : 0 ≤ A)
    (hint_m : ∀ {Y : Γ → ℝ}, Measurable Y → AEStronglyMeasurable (fun ω => ∫ x, Y x ∂(μ ω)) P)
    (hF2i : Integrable (fun ω => ∫ x, F x ^ 2 ∂(μ ω)) P)
    (hF2b : ∫ ω, ∫ x, F x ^ 2 ∂(μ ω) ∂P ≤ A ^ 2)
    (hX4i : Integrable (fun ω => ∫ x, X x ^ 4 ∂(μ ω)) P)
    (hX4b : ∫ ω, ∫ x, X x ^ 4 ∂(μ ω) ∂P ≤ C_X)
    (hSi : Integrable (fun ω => ∫ x, S.indicator (fun _ => (1 : ℝ)) x ∂(μ ω)) P)
    (hSb : ∫ ω, ∫ x, S.indicator (fun _ => (1 : ℝ)) x ∂(μ ω) ∂P ≤ δ ^ 4) :
    (∀ ω, Integrable (fun x => F x * (S.indicator (fun _ => 1) x * X x)) (μ ω)) ∧
      Integrable (fun ω => ∫ x, F x * (S.indicator (fun _ => 1) x * X x) ∂(μ ω)) P ∧
        |∫ ω, ∫ x, F x * (S.indicator (fun _ => 1) x * X x) ∂(μ ω) ∂P| ≤
          √(√C_X) * δ * A := by
  obtain ⟨I, hI⟩ : ∃ I : Γ → ℝ, I = S.indicator fun _ => 1 := ⟨_, rfl⟩
  simp only [← hI] at hSi hSb ⊢
  have hIm : Measurable I := hI ▸ measurable_const.indicator hS
  have hI1 (x : Γ) : ‖I x‖ ≤ 1 := by rw [hI]; by_cases h : x ∈ S <;> simp [h]
  have hIsq (x : Γ) : I x ^ 2 = I x := by rw [hI]; by_cases h : x ∈ S <;> simp [h]
  have hsq (x : Γ) : (I x * X x) ^ 2 = X x ^ 2 * I x := by rw [mul_pow, hIsq, mul_comm]
  have hX4eq (x : Γ) : (X x ^ 2) ^ 2 = X x ^ 4 := by rw [← pow_mul]
  have hX2 (ω : Ω) : MemLp (fun x => X x ^ 2) 2 (μ ω) := by
    refine (memLp_two_iff_integrable_sq (hXm.pow_const 2).aestronglyMeasurable).2 ?_
    refine ((hX4 ω).integrable_norm_pow (by norm_num)).congr (ae_of_all _ fun x => ?_)
    simp only [hX4eq, Real.norm_eq_abs, (by decide : Even 4).pow_abs]
  have hIX (ω : Ω) : MemLp (fun x => I x * X x) 2 (μ ω) :=
    ((hX4 ω).mono_exponent (by norm_num)).of_le (hIm.mul hXm).aestronglyMeasurable
      (ae_of_all _ fun x => by
        rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (hI1 x))
  have h1 := abs_integral_integral_mul_le_of_integral_sq_le (α := √C_X) (γ := δ ^ 2)
    (U := fun _ x => X x ^ 2) (V := fun _ => I) hX2
    (fun ω => .of_bound hIm.aestronglyMeasurable 1 (ae_of_all _ hI1))
    (hint_m ((hXm.pow_const 2).mul hIm)) (by simpa only [hX4eq] using hX4i)
    (by simpa only [hIsq] using hSi) (Real.sqrt_nonneg C_X) (sq_nonneg δ)
    (by simpa only [hX4eq, Real.sq_sqrt hCX] using hX4b)
    (by simpa only [hIsq, ← pow_mul] using hSb)
  have h2 := abs_integral_integral_mul_le_of_integral_sq_le (α := A) (γ := √(√C_X) * δ)
    (U := fun _ => F) (V := fun _ x => I x * X x) hF2 hIX (hint_m (hFm.mul (hIm.mul hXm))) hF2i
    (by simpa only [hsq] using h1.1) hA (mul_nonneg (Real.sqrt_nonneg _) hδ) hF2b (by
      simp only [hsq, mul_pow, Real.sq_sqrt (Real.sqrt_nonneg _)]
      exact (le_abs_self _).trans h1.2)
  exact ⟨fun ω => (hF2 ω).integrable_mul (hIX ω), h2.1, h2.2.trans_eq (mul_comm _ _)⟩

/-- **Bounded-part and tail split for a two-level expectation** (model-free core of the calculation
before Eq. (3.105) in Talagrand): for `F, X ≥ 0` with `𝔼 ⟨X^4⟩ ≤ C_X`, `𝔼 ⟨1_{K₀ ≤ X}⟩ ≤ δ^4` and
`𝔼 ⟨F^2⟩ ≤ A^2` (`K₀, C_X, δ, A ≥ 0`), one has
`𝔼 ⟨F * X⟩ ≤ K₀ * 𝔼 ⟨F⟩ + √(√C_X) * δ * A`. -/
theorem integral_integral_mul_le_add_indicator_tail {Ω Γ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Γ] {P : Measure Ω} {μ : Ω → Measure Γ} [∀ ω, IsFiniteMeasure (μ ω)]
    {F X : Γ → ℝ} (hF0 : ∀ x, 0 ≤ F x) (hX0 : ∀ x, 0 ≤ X x)
    (hFm : Measurable F) (hXm : Measurable X)
    (hF2 : ∀ ω, MemLp F 2 (μ ω)) (hX4 : ∀ ω, MemLp X 4 (μ ω))
    {K₀ C_X δ A : ℝ} (hK₀ : 0 ≤ K₀) (hCX : 0 ≤ C_X) (hδ : 0 ≤ δ) (hA : 0 ≤ A)
    (hint_m : ∀ {Y : Γ → ℝ}, Measurable Y → AEStronglyMeasurable (fun ω => ∫ x, Y x ∂(μ ω)) P)
    (hF1i : Integrable (fun ω => ∫ x, F x ∂(μ ω)) P)
    (hF2i : Integrable (fun ω => ∫ x, F x ^ 2 ∂(μ ω)) P)
    (hF2b : ∫ ω, ∫ x, F x ^ 2 ∂(μ ω) ∂P ≤ A ^ 2)
    (hX4i : Integrable (fun ω => ∫ x, X x ^ 4 ∂(μ ω)) P)
    (hX4b : ∫ ω, ∫ x, X x ^ 4 ∂(μ ω) ∂P ≤ C_X)
    (hSi : Integrable
      (fun ω => ∫ x, ({y | K₀ ≤ X y}.indicator (fun _ => (1 : ℝ)) x) ∂(μ ω)) P)
    (hSb : ∫ ω, ∫ x, ({y | K₀ ≤ X y}.indicator (fun _ => (1 : ℝ)) x) ∂(μ ω) ∂P ≤ δ ^ 4) :
    Integrable (fun ω => ∫ x, F x * X x ∂(μ ω)) P ∧
      ∫ ω, ∫ x, F x * X x ∂(μ ω) ∂P ≤
        K₀ * (∫ ω, ∫ x, F x ∂(μ ω) ∂P) + Real.sqrt (Real.sqrt C_X) * δ * A := by
  obtain ⟨hi, hiP, hb⟩ := abs_integral_integral_mul_mul_indicator_le (S := {y | K₀ ≤ X y})
    (measurableSet_le measurable_const hXm) hFm hXm hF2 hX4 hCX hδ hA hint_m hF2i hF2b hX4i hX4b
    hSi hSb
  have hpt (x : Γ) : F x * X x ≤
      K₀ * F x + F x * ({y | K₀ ≤ X y}.indicator (fun _ => 1) x * X x) := by
    refine mul_le_mul_add_mul_mul (hF0 x) (hX0 x) (Set.indicator_nonneg (fun _ _ => zero_le_one) x)
      ?_ hK₀ fun h => ?_ <;> by_cases hx : x ∈ {y | K₀ ≤ X y}
    · simp [hx]
    · simp [hx]
    · simp [hx] at h
    · exact (not_le.1 hx).le
  have hF1 (ω : Ω) : Integrable (fun x => K₀ * F x) (μ ω) :=
    ((hF2 ω).integrable one_le_two).const_mul K₀
  have hptω (ω : Ω) : ∫ x, F x * X x ∂(μ ω) ≤ K₀ * (∫ x, F x ∂(μ ω)) +
      ∫ x, F x * ({y | K₀ ≤ X y}.indicator (fun _ => 1) x * X x) ∂(μ ω) := by
    rw [← integral_const_mul, ← integral_add (hF1 ω) (hi ω)]
    exact integral_mono_of_nonneg (ae_of_all _ fun x => mul_nonneg (hF0 x) (hX0 x))
      ((hF1 ω).add (hi ω)) (ae_of_all _ hpt)
  have hdom := (hF1i.const_mul K₀).add hiP
  have hFXi : Integrable (fun ω => ∫ x, F x * X x ∂(μ ω)) P :=
    hdom.mono' (hint_m (hFm.mul hXm)) (ae_of_all _ fun ω => by
      rw [Real.norm_of_nonneg (integral_nonneg fun x => mul_nonneg (hF0 x) (hX0 x))]
      exact hptω ω)
  refine ⟨hFXi, (integral_mono hFXi hdom hptω).trans ?_⟩
  rw [integral_add' (hF1i.const_mul K₀) hiP, integral_const_mul]
  exact add_le_add le_rfl ((le_abs_self _).trans hb)

end ProbabilityTheory

namespace MeasureTheory

open ProbabilityTheory

/-- **Covariance bound under a probability measure.** If `G` is square integrable and `Φ` is
dominated almost everywhere by a square-integrable `φ`, then
`|∫ Φ G - (∫ Φ)(∫ G)| ≤ (∫ φ²)^{1/2} (∫ G²)^{1/2}`: the covariance is at most the product of the
standard deviations (Cauchy-Schwarz for the centered functions), and a variance is at most the
second moment. -/
theorem abs_integral_mul_sub_integral_mul_integral_le {β : Type*} [MeasurableSpace β]
    {ν : Measure β} [IsProbabilityMeasure ν] {Φ φ G : β → ℝ} (hΦ : AEStronglyMeasurable Φ ν)
    (hφ : MemLp φ 2 ν) (hG : MemLp G 2 ν) (hΦφ : ∀ᵐ x ∂ν, |Φ x| ≤ φ x) :
    |(∫ x, Φ x * G x ∂ν) - (∫ x, Φ x ∂ν) * ∫ x, G x ∂ν| ≤
      √(∫ x, φ x ^ 2 ∂ν) * √(∫ x, G x ^ 2 ∂ν) := by
  have hΦ2 : MemLp Φ 2 ν := hφ.of_le hΦ (hΦφ.mono fun x hx => by
    simpa only [Real.norm_eq_abs] using hx.trans (le_abs_self _))
  have hΦsq : ∫ x, Φ x ^ 2 ∂ν ≤ ∫ x, φ x ^ 2 ∂ν :=
    integral_mono_ae hΦ2.integrable_sq hφ.integrable_sq (hΦφ.mono fun x hx => by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg (Φ x)) hx 2)
  have hcov := covariance_eq_sub hΦ2 hG
  simp only [Pi.mul_apply] at hcov
  rw [← hcov]
  exact (abs_covariance_le_sqrt_variance_mul_sqrt_variance hΦ2 hG).trans (mul_le_mul
    (Real.sqrt_le_sqrt ((variance_le_expectation_sq hΦ).trans hΦsq))
    (Real.sqrt_le_sqrt (variance_le_expectation_sq hG.aestronglyMeasurable))
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

/-- **A moment between two others.** By the inequality of Cauchy and Schwarz the square of
`𝔼 |f| ^ (p / 2)` is at most `𝔼 f ^ 2` times `𝔼 |f| ^ (p - 2)`. -/
theorem sq_integral_abs_rpow_half_le {X : Type*} [MeasurableSpace X] {P : Measure X} {f : X → ℝ}
    {p : ℝ} (hp : 2 ≤ p) (hf : MemLp f 2 P) (hfp : Integrable (fun x => |f x| ^ (p - 2)) P) :
    (∫ x, |f x| ^ (p / 2) ∂P) ^ 2 ≤ (∫ x, f x ^ 2 ∂P) * ∫ x, |f x| ^ (p - 2) ∂P := by
  have h1 (x : X) : (|f x| ^ (p / 2 - 1)) ^ 2 = |f x| ^ (p - 2) := by
    rw [← Real.rpow_mul_natCast (abs_nonneg _)]
    congr 1
    push_cast
    ring
  have h2 (x : X) : |f x| * |f x| ^ (p / 2 - 1) = |f x| ^ (p / 2) := by
    rw [← Real.rpow_one_add' (abs_nonneg _) (by linarith), add_sub_cancel]
  have h3 : MemLp (fun x => |f x| ^ (p / 2 - 1)) 2 P :=
    (memLp_two_iff_integrable_sq (hf.abs.aestronglyMeasurable.aemeasurable.pow_const
      _).aestronglyMeasurable).2 (by simpa only [Pi.abs_apply, h1] using hfp)
  have h := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq hf.abs h3
  simpa only [Pi.abs_apply, h1, h2, sq_abs] using h

end MeasureTheory
