/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Analysis.Calculus.IntervalDerivative
public import LeanMachineLearning.ForMathlib.Analysis.Convex.LogConcaveMarginal
public import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.SqrtSub
public import LeanMachineLearning.ForMathlib.Data.Finset.SumBound
public import LeanMachineLearning.ForMathlib.LinearAlgebra.DotProductBound
public import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.PiUpdate
public import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaConfinedPair
public import LeanMachineLearning.ForMathlib.Probability.Moments.GaussianPiExp
public import LeanMachineLearning.ForMathlib.Probability.Moments.GaussianStein
public import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Confined Gibbs states with an auxiliary Gaussian coordinate

For continuous-spin models on a finite-dimensional normed space `E` with an additive Haar measure
`μ`, consider a confined base energy `E₀ x ≤ B₀ ‖x‖ - κ ‖x‖²` (`κ > 0`) and an extended state
`(x, ξ) ∈ E × ℝ` carrying a standard Gaussian coordinate `ξ ~ 𝒩(0, 1)`. Tilting `μ × 𝒩(0, 1)` by
`E₀ x + u (S (x, ξ))` with `u ≤ 0` is confined with constant `min κ (1 / 2) > 0`.

## Main statements

* `MeasureTheory.prod_gaussian_exponent_confining`,
  `MeasureTheory.isProbabilityMeasure_tilted_prod_gaussianReal_of_confining`,
  `MeasureTheory.exists_integral_one_add_norm_pow_tilted_prod_gaussian_le`: confinement, the
  normalization and polynomial moment bounds of the extended state.
* `MeasureTheory.integral_snd_tilted_prod_gaussianReal_one`,
  `MeasureTheory.integral_snd_pi_tilted_prod_gaussianReal`: Gaussian integration by parts in the
  auxiliary coordinate `ξ` of one replica.
* Deterministic bounds on products of bounded factors and their derivatives
  (`abs_prod_le_one_add_pow`, `abs_deriv_mul_prod_erase_le`, `abs_tiltedDeriv_mul_prod_erase_le`)
  and on the `v`-derivative of the interpolating field (`abs_sqrt_path_deriv_le`), used by
  `Gibbs/ReplicaConfinedSteinCoord` and `Gibbs/ReplicaConfinedStein`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology BigOperators

namespace MeasureTheory

/-- **Single-replica Stein identity in the auxiliary Gaussian coordinate** of
`(μ.prod (gaussianReal 0 1)).tilted (fun p => E₀ p.1 + u (a p.1 + c * p.2))`, for any s-finite
measure `μ` and `g * exp E₀` integrable. -/
theorem integral_snd_tilted_prod_gaussianReal_one
    {α : Type*} [MeasurableSpace α] (μ : Measure α) [SFinite μ]
    {E₀ a : α → ℝ} (hE₀m : Measurable E₀) (ham : Measurable a)
    {g : α → ℝ} (hgm : Measurable g) (hgi : Integrable (fun x => g x * Real.exp (E₀ x)) μ)
    (c : ℝ) {u : ℝ → ℝ} (hu : Differentiable ℝ u) (hu0 : ∀ x, u x ≤ 0)
    {D₁ : ℝ} (hD₁ : ∀ x, |deriv u x| ≤ D₁)
    {ψ : ℝ → ℝ} (hψd : Differentiable ℝ ψ) {M₀ M₁ : ℝ}
    (hM₀ : ∀ x, |ψ x| ≤ M₀) (hM₁ : ∀ x, |deriv ψ x| ≤ M₁) :
    let S (p : α × ℝ) : ℝ := a p.1 + c * p.2
    let ν : Measure (α × ℝ) := (μ.prod (gaussianReal 0 1)).tilted (fun p => E₀ p.1 + u (S p))
    ∫ p : α × ℝ, g p.1 * p.2 * ψ (S p) ∂ν =
      c * ∫ p : α × ℝ, g p.1 * (deriv ψ (S p) + ψ (S p) * deriv u (S p)) ∂ν := by
  intro S ν
  set γ : Measure ℝ := gaussianReal 0 1
  have hum : Measurable u := hu.continuous.measurable
  have hdu : Measurable (deriv u) := measurable_deriv u
  have hψm : Measurable ψ := hψd.continuous.measurable
  have hdψm : Measurable (deriv ψ) := measurable_deriv ψ
  have hSm : Measurable S := (ham.comp measurable_fst).add (measurable_snd.const_mul c)
  have hx_abs : Integrable (fun x : α => |g x| * Real.exp (E₀ x)) μ :=
    hgi.norm.congr (ae_of_all _ fun x => by
      dsimp only
      rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (Real.exp_pos _).le])
  rw [integral_tilted_eq_div, integral_tilted_eq_div, mul_div_assoc']
  congr 1
  rw [← integral_const_mul]
  have h1_int : Integrable (fun p : α × ℝ => (g p.1 * p.2 * ψ (S p)) *
      Real.exp (E₀ p.1 + u (S p))) (μ.prod γ) := by
    have hdom : Integrable (fun p : α × ℝ => (|g p.1| * Real.exp (E₀ p.1)) *
        (|M₀| * |p.2|)) (μ.prod γ) :=
      hx_abs.mul_prod ((integrable_abs_id_gaussianReal (m := 0) (v := 1)).const_mul |M₀|)
    refine hdom.mono' ((((hgm.comp measurable_fst).mul measurable_snd).mul
      (hψm.comp hSm)).mul
      (((hE₀m.comp measurable_fst).add (hum.comp hSm)).exp)).aestronglyMeasurable
      (ae_of_all _ fun p => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), Real.exp_add]
    have hu1 : Real.exp (u (S p)) ≤ 1 := Real.exp_le_one_iff.2 (hu0 _)
    have hψ1 : |ψ (S p)| ≤ |M₀| := (hM₀ _).trans (le_abs_self _)
    calc |g p.1| * |p.2| * |ψ (S p)| * (Real.exp (E₀ p.1) * Real.exp (u (S p)))
        = (|g p.1| * Real.exp (E₀ p.1)) * (|ψ (S p)| * Real.exp (u (S p)) * |p.2|) := by ring
      _ ≤ (|g p.1| * Real.exp (E₀ p.1)) * (|M₀| * 1 * |p.2|) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right
              (mul_le_mul hψ1 hu1 (Real.exp_pos _).le (abs_nonneg _)) (abs_nonneg _))
            (by positivity)
      _ = (|g p.1| * Real.exp (E₀ p.1)) * (|M₀| * |p.2|) := by ring
  have h2_int : Integrable (fun p : α × ℝ => c * ((g p.1 *
      (deriv ψ (S p) + ψ (S p) * deriv u (S p))) * Real.exp (E₀ p.1 + u (S p)))) (μ.prod γ) := by
    set B_ψ : ℝ := |c| * (|M₁| + |M₀| * |D₁|)
    have hdom : Integrable (fun p : α × ℝ => (|g p.1| * Real.exp (E₀ p.1)) * B_ψ) (μ.prod γ) :=
      hx_abs.mul_prod (integrable_const B_ψ)
    refine hdom.mono' ((((hgm.comp measurable_fst).mul
      ((hdψm.comp hSm).add ((hψm.comp hSm).mul (hdu.comp hSm)))).mul
      (((hE₀m.comp measurable_fst).add (hum.comp hSm)).exp)).const_mul c).aestronglyMeasurable
      (ae_of_all _ fun p => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), Real.exp_add]
    have hu1 : Real.exp (u (S p)) ≤ 1 := Real.exp_le_one_iff.2 (hu0 _)
    have hd1 : |deriv ψ (S p) + ψ (S p) * deriv u (S p)| ≤ |M₁| + |M₀| * |D₁| := by
      refine (abs_add_le _ _).trans (add_le_add ((hM₁ _).trans (le_abs_self _)) ?_)
      rw [abs_mul]
      exact mul_le_mul ((hM₀ _).trans (le_abs_self _)) ((hD₁ _).trans (le_abs_self _))
        (abs_nonneg _) (abs_nonneg _)
    calc |c| * (|g p.1| * |deriv ψ (S p) + ψ (S p) * deriv u (S p)| *
            (Real.exp (E₀ p.1) * Real.exp (u (S p))))
        = (|g p.1| * Real.exp (E₀ p.1)) *
            (|c| * (|deriv ψ (S p) + ψ (S p) * deriv u (S p)| * Real.exp (u (S p)))) := by ring
      _ ≤ (|g p.1| * Real.exp (E₀ p.1)) * (|c| * ((|M₁| + |M₀| * |D₁|) * 1)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left
              (mul_le_mul hd1 hu1 (Real.exp_pos _).le (by positivity)) (abs_nonneg _))
            (by positivity)
      _ = (|g p.1| * Real.exp (E₀ p.1)) * B_ψ := by dsimp only [B_ψ]; ring
  rw [integral_prod _ h1_int, integral_prod _ h2_int]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  dsimp only
  have hpt1 : (fun ξ : ℝ => (g x * ξ * ψ (S (x, ξ))) * Real.exp (E₀ x + u (S (x, ξ)))) =
      fun ξ => (g x * Real.exp (E₀ x)) *
        (ξ * (ψ (a x + c * ξ) * Real.exp (u (a x + c * ξ)))) := by
    funext ξ; dsimp only [S]; rw [Real.exp_add]; ring
  have hpt2 : (fun ξ : ℝ => c * ((g x *
        (deriv ψ (S (x, ξ)) + ψ (S (x, ξ)) * deriv u (S (x, ξ)))) *
        Real.exp (E₀ x + u (S (x, ξ))))) =
      fun ξ => (g x * Real.exp (E₀ x)) * (c * ((deriv ψ (a x + c * ξ) +
        ψ (a x + c * ξ) * deriv u (a x + c * ξ)) * Real.exp (u (a x + c * ξ)))) := by
    funext ξ; dsimp only [S]; rw [Real.exp_add]; ring
  rw [hpt1, hpt2, integral_const_mul, integral_const_mul]
  congr 1
  rw [integral_const_mul]
  set H : ℝ → ℝ := fun ξ => ψ (a x + c * ξ) * Real.exp (u (a x + c * ξ))
  set H' : ℝ → ℝ := fun ξ => c * ((deriv ψ (a x + c * ξ) +
    ψ (a x + c * ξ) * deriv u (a x + c * ξ)) * Real.exp (u (a x + c * ξ)))
  have hHd : ∀ ξ, HasDerivAt H (H' ξ) ξ := fun ξ => by
    have hlin : HasDerivAt (fun t : ℝ => a x + c * t) c ξ := by
      simpa using ((hasDerivAt_id ξ).const_mul c).const_add (a x)
    have h1 := (hψd (a x + c * ξ)).hasDerivAt.comp ξ hlin
    have h2 := ((hu (a x + c * ξ)).hasDerivAt.comp ξ hlin).exp
    exact (h1.mul h2).congr_deriv (by dsimp only [H', Function.comp_def]; ring)
  have hHi1 : Integrable (fun ξ => ξ * H ξ) γ := by
    refine ((integrable_abs_id_gaussianReal (m := 0) (v := 1)).const_mul |M₀|).mono'
      (measurable_id.mul ((hψm.comp (by fun_prop)).mul
        ((hum.comp (by fun_prop)).exp))).aestronglyMeasurable
      (ae_of_all _ fun ξ => ?_)
    dsimp only [H]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), mul_comm |M₀|]
    exact mul_le_mul_of_nonneg_left
      ((mul_le_of_le_one_right (abs_nonneg _) (Real.exp_le_one_iff.2 (hu0 _))).trans
        ((hM₀ _).trans (le_abs_self _))) (abs_nonneg _)
  have hHi2 : Integrable H' γ := by
    refine Integrable.of_bound
      ((((hdψm.comp (by fun_prop)).add ((hψm.comp (by fun_prop)).mul (hdu.comp (by fun_prop)))).mul
        ((hum.comp (by fun_prop)).exp)).const_mul c).aestronglyMeasurable
      (|c| * (|M₁| + |M₀| * |D₁|)) (ae_of_all _ fun ξ => ?_)
    dsimp only [H']
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
    refine mul_le_mul_of_nonneg_left
      ((mul_le_of_le_one_right (abs_nonneg _) (Real.exp_le_one_iff.2 (hu0 _))).trans ?_)
      (abs_nonneg _)
    refine (abs_add_le _ _).trans (add_le_add ((hM₁ _).trans (le_abs_self _)) ?_)
    rw [abs_mul]
    exact mul_le_mul ((hM₀ _).trans (le_abs_self _)) ((hD₁ _).trans (le_abs_self _))
      (abs_nonneg _) (abs_nonneg _)
  have hst := integral_id_mul_gaussianReal_eq 1 hHd hHi1 hHi2
  simpa only [NNReal.coe_one, one_mul, H, H', integral_const_mul] using hst

section ConfinedExtended

variable {E K R : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem norm_prod_sq_le_add_sq (p : E × ℝ) : ‖p‖ ^ 2 ≤ ‖p.1‖ ^ 2 + p.2 ^ 2 := by
  rw [Prod.norm_def]
  rcases le_total ‖p.1‖ ‖p.2‖ with h | h
  · rw [max_eq_right h, Real.norm_eq_abs, sq_abs]; exact le_add_of_nonneg_left (sq_nonneg _)
  · rw [max_eq_left h]; exact le_add_of_nonneg_right (sq_nonneg _)

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Adding a nonpositive perturbation and the Gaussian weight of the auxiliary coordinate keeps a
confined energy confined on `E × ℝ`. -/
theorem prod_gaussian_exponent_confining {κ B₀ : ℝ} (hκ : 0 < κ) (hB₀ : 0 ≤ B₀)
    {E₀ : E → ℝ} (hE₀ : ∀ x, E₀ x ≤ B₀ * ‖x‖ - κ * ‖x‖ ^ 2)
    {u : ℝ → ℝ} (hu0 : ∀ x, u x ≤ 0) (S : E × ℝ → ℝ) (p : E × ℝ) :
    E₀ p.1 + u (S p) - p.2 ^ 2 / 2 ≤ 0 + B₀ * ‖p‖ - min κ (1 / 2) * ‖p‖ ^ 2 := by
  have h1 : ‖p.1‖ ≤ ‖p‖ := norm_fst_le p
  have h2 := norm_prod_sq_le_add_sq p
  have hm1 : min κ (1 / 2) ≤ κ := min_le_left _ _
  have hm2 : min κ (1 / 2) ≤ 1 / 2 := min_le_right _ _
  have hm0 : 0 ≤ min κ (1 / 2) := le_min hκ.le (by positivity)
  nlinarith [hu0 (S p), hE₀ p.1, sq_nonneg ‖p.1‖, sq_nonneg p.2,
    mul_le_mul_of_nonneg_left h1 hB₀, mul_le_mul_of_nonneg_left h2 hm0]

/-- If every `|ψ r|` is at most `M₀`, every sub-product of the `ψ r` is at most
`(1 + |M₀| + |M₁|) ^ |R|`. -/
theorem abs_prod_le_one_add_pow {R : Type*} [Fintype R] {ψ : R → ℝ → ℝ} {M₀ : ℝ}
    (hM₀ : ∀ r x, |ψ r x| ≤ M₀) (M₁ : ℝ) (s : Finset R) (x : R → ℝ) :
    |∏ r ∈ s, ψ r (x r)| ≤ (1 + |M₀| + |M₁|) ^ Fintype.card R :=
  (s.abs_prod_le_pow_card fun r _ => (hM₀ r _).trans
      ((le_abs_self _).trans (by linarith [abs_nonneg M₁]))).trans
    (pow_le_pow_right₀ (by linarith [abs_nonneg M₀, abs_nonneg M₁]) s.card_le_univ)

/-- Replacing the factor `ψ j` of a product by its derivative keeps the bound
`(1 + |M₀| + |M₁|) ^ |R|`. -/
theorem abs_deriv_mul_prod_erase_le {R : Type*} [Fintype R] [DecidableEq R]
    {ψ : R → ℝ → ℝ} {M₀ M₁ : ℝ} (hM₀ : ∀ r x, |ψ r x| ≤ M₀)
    (hM₁ : ∀ r x, |deriv (ψ r) x| ≤ M₁) (j : R) (x : R → ℝ) :
    |deriv (ψ j) (x j) * ∏ r ∈ Finset.univ.erase j, ψ r (x r)| ≤
      (1 + |M₀| + |M₁|) ^ Fintype.card R := by
  rw [abs_mul, ← Finset.card_univ, ← Finset.card_erase_add_one (Finset.mem_univ j), pow_succ']
  exact mul_le_mul ((hM₁ j _).trans ((le_abs_self _).trans (by linarith [abs_nonneg M₀])))
    ((Finset.univ.erase j).abs_prod_le_pow_card fun r _ => (hM₀ r _).trans
      ((le_abs_self _).trans (by linarith [abs_nonneg M₁])))
    (abs_nonneg _) (by positivity)

/-- The same bound for the derivative of the tilted factor `ψ j * exp u` times the other
factors, with an extra `1 + |D₁|` from `|u'| ≤ D₁`. -/
theorem abs_tiltedDeriv_mul_prod_erase_le {R : Type*} [Fintype R] [DecidableEq R]
    {ψ : R → ℝ → ℝ} {u : ℝ → ℝ} {M₀ M₁ D₁ : ℝ} (hM₀ : ∀ r x, |ψ r x| ≤ M₀)
    (hM₁ : ∀ r x, |deriv (ψ r) x| ≤ M₁) (hD₁ : ∀ x, |deriv u x| ≤ D₁) (j : R) (x : R → ℝ) :
    |(deriv (ψ j) (x j) + ψ j (x j) * deriv u (x j)) *
        ∏ r ∈ Finset.univ.erase j, ψ r (x r)| ≤
      (1 + |D₁|) * (1 + |M₀| + |M₁|) ^ Fintype.card R := by
  rw [add_mul, one_add_mul]
  refine (abs_add_le _ _).trans
    (add_le_add (abs_deriv_mul_prod_erase_le hM₀ hM₁ j x) ?_)
  rw [mul_right_comm, Finset.mul_prod_erase _ (fun r => ψ r (x r)) (Finset.mem_univ j), abs_mul]
  exact (mul_le_mul (abs_prod_le_one_add_pow hM₀ M₁ _ x) ((hD₁ _).trans (le_abs_self _))
    (abs_nonneg _) (by positivity)).trans_eq (mul_comm _ _)

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- A confined energy which is at least `-c₀` on the unit ball forces `0 ≤ c₀`. -/
theorem nonneg_of_confining_of_neg_le {κ B₀ c₀ : ℝ} {E₀ : E → ℝ}
    (hE₀_conf : ∀ x, E₀ x ≤ B₀ * ‖x‖ - κ * ‖x‖ ^ 2) (hE₀_low : ∀ x, ‖x‖ ≤ 1 → -c₀ ≤ E₀ x) :
    0 ≤ c₀ := by
  have h1 := hE₀_low 0 (by simp)
  have h2 : E₀ 0 ≤ 0 := by simpa using hE₀_conf 0
  linarith

/-- The Haar-product weight `exp (E₀ x + u (S (x, ξ)) - ξ² / 2)` of a Gaussian-extended confined
state is integrable. -/
theorem integrable_exp_prod_gaussian_exponent_of_confining {κ B₀ : ℝ} (hκ : 0 < κ)
    {E₀ : E → ℝ} (hE₀m : Measurable E₀) (hE₀ : ∀ x, E₀ x ≤ B₀ * ‖x‖ - κ * ‖x‖ ^ 2)
    {u : ℝ → ℝ} (hum : Measurable u) (hu0 : ∀ x, u x ≤ 0) {S : E × ℝ → ℝ} (hS : Measurable S) :
    Integrable (fun p => Real.exp (E₀ p.1 + u (S p) - p.2 ^ 2 / 2)) (μ.prod volume) :=
  integrable_exp_of_confining (μ := μ.prod volume) (lt_min hκ one_half_pos)
    (((hE₀m.comp measurable_fst).add (hum.comp hS)).sub
      ((measurable_snd.pow_const 2).div_const 2)).aestronglyMeasurable
    (prod_gaussian_exponent_confining hκ (abs_nonneg B₀)
      (fun x => (hE₀ x).trans (by gcongr; exact le_abs_self _)) hu0 S)

/-- The one-replica state `(μ × 𝒩(0, 1)).tilted (E₀ x + u (S (x, ξ)))`, with `E₀` confined and
`u ≤ 0`, is a probability measure. -/
theorem isProbabilityMeasure_tilted_prod_gaussianReal_of_confining {κ B₀ : ℝ} (hκ : 0 < κ)
    {E₀ : E → ℝ} (hE₀m : Measurable E₀) (hE₀ : ∀ x, E₀ x ≤ B₀ * ‖x‖ - κ * ‖x‖ ^ 2)
    {u : ℝ → ℝ} (hum : Measurable u) (hu0 : ∀ x, u x ≤ 0) {S : E × ℝ → ℝ} (hS : Measurable S) :
    IsProbabilityMeasure
      ((μ.prod (gaussianReal 0 1)).tilted fun p => E₀ p.1 + u (S p)) := by
  rw [tilted_prod_gaussianReal_zero_one μ]
  exact isProbabilityMeasure_tilted
    (integrable_exp_prod_gaussian_exponent_of_confining μ hκ hE₀m hE₀ hum hu0 hS)

/-- Under the one-replica state `(μ × 𝒩(0, 1)).tilted (E₀ x + u (S (x, ξ)))`, with `E₀ x ≤
B₀ ‖x‖ - κ ‖x‖²` and `u ≤ 0`, the Gaussian exponential moment `exp (a ‖x‖²)` is finite for every
`a < κ`. -/
theorem integrable_exp_mul_sq_norm_tilted_prod_gaussianReal_of_confining {κ B₀ a : ℝ}
    (hκ : 0 < κ) (ha : a < κ) {E₀ : E → ℝ} (hE₀m : Measurable E₀)
    (hE₀ : ∀ x, E₀ x ≤ B₀ * ‖x‖ - κ * ‖x‖ ^ 2) {u : ℝ → ℝ} (hum : Measurable u)
    (hu0 : ∀ x, u x ≤ 0) {S : E × ℝ → ℝ} (hS : Measurable S) :
    Integrable (fun p => Real.exp (a * ‖p.1‖ ^ 2))
      ((μ.prod (gaussianReal 0 1)).tilted fun p => E₀ p.1 + u (S p)) := by
  rw [tilted_prod_gaussianReal_zero_one μ, integrable_tilted_iff
    (integrable_exp_prod_gaussian_exponent_of_confining μ hκ hE₀m hE₀ hum hu0 hS)]
  refine (integrable_exp_prod_gaussian_exponent_of_confining μ (sub_pos.2 ha)
    (E₀ := fun x => E₀ x + a * ‖x‖ ^ 2) (B₀ := B₀)
    (hE₀m.add ((measurable_norm.pow_const 2).const_mul a))
    (fun x => by linarith [hE₀ x]) hum hu0 hS).congr (ae_of_all _ fun p => ?_)
  simp only [smul_eq_mul, ← Real.exp_add]
  ring_nf

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Away from the endpoints, the derivative in `v` of the field
`√v (X x ⬝ᵥ w) + √(1 - v) (Y ⬝ᵥ w + c_ξ ξ)` grows polynomially in `(x, ξ)`. -/
theorem abs_sqrt_path_deriv_le [Fintype K] {X : E → K → ℝ} {L_X : ℝ} {n_X : ℕ}
    (hXb : ∀ k x, |X x k| ≤ L_X * (1 + ‖x‖) ^ n_X) (Y w : K → ℝ) (c_ξ : ℝ) {δ v : ℝ}
    (hδ : 0 < δ) (h1 : δ ≤ v) (h2 : δ ≤ 1 - v) (p : E × ℝ) :
    |1 / (2 * Real.sqrt v) * (X p.1 ⬝ᵥ w) -
        1 / (2 * Real.sqrt (1 - v)) * (Y ⬝ᵥ w + c_ξ * p.2)| ≤
      1 / (2 * Real.sqrt δ) * (|L_X| * (∑ k, |w k|) + |Y ⬝ᵥ w| + |c_ξ|) *
        (1 + ‖p‖) ^ (n_X + 1) := by
  have hp : (1 : ℝ) ≤ 1 + ‖p‖ := le_add_of_nonneg_right (norm_nonneg _)
  have hX : |X p.1 ⬝ᵥ w| ≤ |L_X| * (∑ k, |w k|) * (1 + ‖p‖) ^ (n_X + 1) := by
    refine (abs_dotProduct_le_mul_sum_abs (M := |L_X| * (1 + ‖p‖) ^ (n_X + 1))
      (fun k => (hXb k p.1).trans ?_) w).trans_eq (by ring)
    exact mul_le_mul (le_abs_self _)
      ((pow_le_pow_left₀ (by positivity) (add_le_add_right (norm_fst_le p) 1) n_X).trans
        (pow_le_pow_right₀ hp (Nat.le_succ n_X))) (by positivity) (abs_nonneg _)
  have hY : |Y ⬝ᵥ w + c_ξ * p.2| ≤ (|Y ⬝ᵥ w| + |c_ξ|) * (1 + ‖p‖) ^ (n_X + 1) := by
    have hp2 : |p.2| ≤ (1 + ‖p‖) ^ (n_X + 1) :=
      ((norm_snd_le p).trans (le_add_of_nonneg_left zero_le_one)).trans
        (le_self_pow₀ hp (Nat.succ_ne_zero _))
    rw [add_mul]
    refine (abs_add_le _ _).trans (add_le_add
      (le_mul_of_one_le_right (abs_nonneg _) (one_le_pow₀ hp)) ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hp2 (abs_nonneg _)
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_mul]
  refine (add_le_add
    (mul_le_mul (Real.abs_one_div_two_mul_sqrt_le hδ h1) hX (abs_nonneg _) (by positivity))
    (mul_le_mul (Real.abs_one_div_two_mul_sqrt_le hδ h2) hY (abs_nonneg _)
      (by positivity))).trans_eq ?_
  ring

/-- Polynomial moment bound on `E × ℝ` for `(μ.prod (gaussianReal 0 1)).tilted (E₀ + u ∘ S)`,
growing polynomially in `B₀`, `c₀` and `∑ k, |w k|`. -/
theorem exists_integral_one_add_norm_pow_tilted_prod_gaussian_le [Fintype K]
    {κ : ℝ} (hκ : 0 < κ) (m : ℕ) :
    ∃ C_m : ℝ, 0 ≤ C_m ∧ ∀ (E₀ : E → ℝ), Measurable E₀ → ∀ B₀ c₀ : ℝ, 0 ≤ B₀ →
      (∀ x, E₀ x ≤ B₀ * ‖x‖ - κ * ‖x‖ ^ 2) → (∀ x, ‖x‖ ≤ 1 → -c₀ ≤ E₀ x) →
      ∀ (A : E → K → ℝ), (∀ k, Measurable fun x => A x k) →
      ∀ (s_A : ℝ), 0 ≤ s_A → (∀ k x, ‖x‖ ≤ 1 → |A x k| ≤ s_A) →
      ∀ (c_A : ℝ) (u : ℝ → ℝ) (D₁ : ℝ), Differentiable ℝ u → (∀ x, u x ≤ 0) →
      (∀ x, |deriv u x| ≤ D₁) → ∀ w : K → ℝ,
      ∫ p, (1 + ‖p‖) ^ m
        ∂((μ.prod (gaussianReal 0 1)).tilted fun p => E₀ p.1 + u (A p.1 ⬝ᵥ w + c_A * p.2)) ≤
        C_m * (1 + B₀ + (c₀ + (|u 0| + |D₁| * (s_A * (∑ k, |w k|) + |c_A|)) + 1 / 2)) ^ m := by
  have hκ' : 0 < min κ (1 / 2) := lt_min hκ (by positivity)
  obtain ⟨C_m, hCm0, hCm⟩ := exists_integral_one_add_norm_pow_tilted_le
    (E := E × ℝ) (μ.prod volume) hκ' m
  refine ⟨C_m, hCm0, fun E₀ hE₀m B₀ c₀ hB₀ hE₀_conf hE₀_low A hAm s_A hs_A hA_low
    c_A u D₁ hu hu0 hD₁ w => ?_⟩
  have hc₀ : 0 ≤ c₀ := nonneg_of_confining_of_neg_le hE₀_conf hE₀_low
  rw [tilted_prod_gaussianReal_zero_one]
  have hum : Measurable u := hu.continuous.measurable
  have hSm : Measurable fun p : E × ℝ => A p.1 ⬝ᵥ w + c_A * p.2 :=
    (Finset.measurable_sum _ fun j _ => ((hAm j).comp measurable_fst).mul_const (w j)).add
      (measurable_snd.const_mul c_A)
  have hem : Measurable fun p : E × ℝ => E₀ p.1 + u (A p.1 ⬝ᵥ w + c_A * p.2) - p.2 ^ 2 / 2 :=
    ((hE₀m.comp measurable_fst).add (hum.comp hSm)).sub ((measurable_snd.pow_const 2).div_const 2)
  set c_tot : ℝ := c₀ + (|u 0| + |D₁| * (s_A * (∑ k, |w k|) + |c_A|)) + 1 / 2
  have hc_tot : 0 ≤ c_tot := by
    have : 0 ≤ ∑ k, |w k| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    positivity
  refine hCm _ hem B₀ c_tot hB₀ hc_tot
    (fun p => by
      simpa only [zero_add] using prod_gaussian_exponent_confining hκ hB₀ hE₀_conf hu0
        (fun p => A p.1 ⬝ᵥ w + c_A * p.2) p)
    (fun p hp => ?_)
  have hp1 : ‖p.1‖ ≤ 1 := (norm_fst_le p).trans hp
  have hp2 : |p.2| ≤ 1 := (by simpa using norm_snd_le p : |p.2| ≤ ‖p‖).trans hp
  have hp2_sq : p.2 ^ 2 ≤ 1 := by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) hp2
  have hS_bd : |A p.1 ⬝ᵥ w + c_A * p.2| ≤ s_A * (∑ k, |w k|) + |c_A| := by
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [Finset.mul_sum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (hA_low k p.1 hp1) (abs_nonneg _)
    · rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) hp2
  have hlip : -(|u 0| + |D₁| * |A p.1 ⬝ᵥ w + c_A * p.2|) ≤ u (A p.1 ⬝ᵥ w + c_A * p.2) :=
    neg_le_of_abs_le (norm_le_norm_zero_add_of_norm_deriv_le hu
      (fun z => (hD₁ z).trans (le_abs_self D₁)) _)
  have hD_bd := mul_le_mul_of_nonneg_left hS_bd (abs_nonneg D₁)
  dsimp only [c_tot]
  linarith [hE₀_low p.1 hp1]

/-- **`R`-replica Stein identity in the auxiliary Gaussian coordinate `(σ i₀).2`** for a
polynomially growing observable `f` under a confined base energy `E₀`. -/
theorem integral_snd_pi_tilted_prod_gaussianReal [Fintype R] [DecidableEq R]
    {κ B₀ : ℝ} (hκ : 0 < κ) (hB₀ : 0 ≤ B₀)
    {E₀ a : E → ℝ} (hE₀m : Measurable E₀) (ham : Measurable a)
    (hE₀_conf : ∀ x, E₀ x ≤ B₀ * ‖x‖ - κ * ‖x‖ ^ 2)
    (c : ℝ) {u : ℝ → ℝ} (hu : Differentiable ℝ u) (hu0 : ∀ x, u x ≤ 0)
    {D₁ : ℝ} (hD₁ : ∀ x, |deriv u x| ≤ D₁)
    (ψ : R → ℝ → ℝ) (hψd : ∀ r, Differentiable ℝ (ψ r))
    {M₀ M₁ : ℝ} (hM₀ : ∀ r x, |ψ r x| ≤ M₀) (hM₁ : ∀ r x, |deriv (ψ r) x| ≤ M₁)
    {f : (R → E) → ℝ} (hf : Measurable f) {C_f : ℝ} {m_f : ℕ}
    (hfb : ∀ σ, |f σ| ≤ C_f * ∏ r, (1 + ‖σ r‖) ^ m_f)
    (i₀ : R) :
    let S (p : E × ℝ) : ℝ := a p.1 + c * p.2
    let ν : Measure (E × ℝ) := (μ.prod (gaussianReal 0 1)).tilted (fun p => E₀ p.1 + u (S p))
    ∫ σ : R → E × ℝ, f (fun r => (σ r).1) * (σ i₀).2 * ∏ r, ψ r (S (σ r))
        ∂(Measure.pi fun _ : R => ν) =
      c * ∫ σ : R → E × ℝ, f (fun r => (σ r).1) *
          (deriv (ψ i₀) (S (σ i₀)) + ψ i₀ (S (σ i₀)) * deriv u (S (σ i₀))) *
          ∏ r ∈ Finset.univ.erase i₀, ψ r (S (σ r))
        ∂(Measure.pi fun _ : R => ν) := by
  intro S ν
  have hum : Measurable u := hu.continuous.measurable
  have hdu : Measurable (deriv u) := measurable_deriv u
  have hSm : Measurable S := (ham.comp measurable_fst).add (measurable_snd.const_mul c)
  have hκ' : 0 < min κ (1 / 2) := lt_min hκ (by positivity)
  have hconf : ∀ p : E × ℝ, E₀ p.1 + u (S p) - p.2 ^ 2 / 2 ≤
      0 + B₀ * ‖p‖ - min κ (1 / 2) * ‖p‖ ^ 2 :=
    prod_gaussian_exponent_confining hκ hB₀ hE₀_conf hu0 S
  have : IsProbabilityMeasure ν :=
    isProbabilityMeasure_tilted_prod_gaussianReal_of_confining μ hκ hE₀m hE₀_conf hum hu0 hSm
  set C_ψ : ℝ := (1 + |M₀| + |M₁|) ^ Fintype.card R
  have hfb_p : ∀ σ : R → E × ℝ, |f (fun r => (σ r).1)| ≤ |C_f| * ∏ r, (1 + ‖σ r‖) ^ m_f :=
    abs_comp_le_prod_of_injective hfb norm_fst_le Function.injective_id
  have hLHS_i : Integrable (fun σ : R → E × ℝ =>
      f (fun r => (σ r).1) * (σ i₀).2 * ∏ r, ψ r (S (σ r))) (Measure.pi fun _ : R => ν) := by
    rw [show ν = _ from tilted_prod_gaussianReal_zero_one μ _]
    refine integrable_pi_tilted_of_confining (μ := μ.prod volume) hκ'
      (((hE₀m.comp measurable_fst).add (hum.comp hSm)).sub
        ((measurable_snd.pow_const 2).div_const 2)).aestronglyMeasurable hconf
      (((hf.comp (measurable_pi_iff.2 fun r => measurable_fst.comp (measurable_pi_apply r))).mul
        (measurable_snd.comp (measurable_pi_apply i₀))).mul
        (Finset.measurable_prod _ fun r _ =>
          (hψd r).continuous.measurable.comp
            (hSm.comp (measurable_pi_apply r)))).aestronglyMeasurable
      (C := |C_f| * (1 * C_ψ)) (m := m_f + 1) fun σ => ?_
    rw [Real.norm_eq_abs, mul_assoc]
    have h2 : |(σ i₀).2 * ∏ r, ψ r (S (σ r))| ≤ (1 * C_ψ) * ∏ r, (1 + ‖σ r‖) ^ 1 := by
      rw [abs_mul, mul_comm (1 : ℝ)]
      have hξ : |(σ i₀).2| ≤ 1 * ∏ r, (1 + ‖σ r‖) ^ 1 := by
        have h0 : |(σ i₀).2| ≤ 1 * (1 + ‖σ i₀‖) ^ 1 := by
          rw [one_mul, pow_one]
          exact ((by simpa using norm_snd_le (σ i₀) : |(σ i₀).2| ≤ ‖σ i₀‖)).trans
            (le_add_of_nonneg_left zero_le_one)
        exact h0.trans (mul_le_mul_of_nonneg_left (one_add_norm_pow_le_prod σ 1 i₀) zero_le_one)
      have hpr : |∏ r, ψ r (S (σ r))| ≤ C_ψ :=
        abs_prod_le_one_add_pow hM₀ M₁ _ fun r => S (σ r)
      exact (mul_le_mul hξ hpr (abs_nonneg _) (by positivity)).trans_eq (by ring)
    exact abs_mul_le_mul_prod_one_add_norm_pow (hfb_p σ) h2
  have hRHS_i : Integrable (fun σ : R → E × ℝ => c * (f (fun r => (σ r).1) *
      (deriv (ψ i₀) (S (σ i₀)) + ψ i₀ (S (σ i₀)) * deriv u (S (σ i₀))) *
      ∏ r ∈ Finset.univ.erase i₀, ψ r (S (σ r)))) (Measure.pi fun _ : R => ν) := by
    rw [show ν = _ from tilted_prod_gaussianReal_zero_one μ _]
    refine (integrable_pi_tilted_of_confining (μ := μ.prod volume) hκ'
      (((hE₀m.comp measurable_fst).add (hum.comp hSm)).sub
        ((measurable_snd.pow_const 2).div_const 2)).aestronglyMeasurable hconf
      (((hf.comp (measurable_pi_iff.2 fun r => measurable_fst.comp (measurable_pi_apply r))).mul
        (((measurable_deriv (ψ i₀)).comp (hSm.comp (measurable_pi_apply i₀))).add
          (((hψd i₀).continuous.measurable.comp (hSm.comp (measurable_pi_apply i₀))).mul
            (hdu.comp (hSm.comp (measurable_pi_apply i₀)))))).mul
        (Finset.measurable_prod _ fun r _ =>
          (hψd r).continuous.measurable.comp
            (hSm.comp (measurable_pi_apply r)))).aestronglyMeasurable
      (C := |C_f| * ((1 + |D₁|) * C_ψ)) (m := m_f + 0) fun σ => ?_).const_mul c
    rw [Real.norm_eq_abs, mul_assoc]
    have h2 : |(deriv (ψ i₀) (S (σ i₀)) + ψ i₀ (S (σ i₀)) * deriv u (S (σ i₀))) *
        ∏ r ∈ Finset.univ.erase i₀, ψ r (S (σ r))| ≤
        ((1 + |D₁|) * C_ψ) * ∏ r, (1 + ‖σ r‖) ^ 0 := by
      simp only [pow_zero, Finset.prod_const_one, mul_one]
      exact abs_tiltedDeriv_mul_prod_erase_le hM₀ hM₁ hD₁ i₀ fun r => S (σ r)
    exact abs_mul_le_mul_prod_one_add_norm_pow (hfb_p σ) h2
  rw [← integral_const_mul, integral_pi_eq_integral_update (fun _ : R => ν) i₀ hLHS_i,
    integral_pi_eq_integral_update (fun _ : R => ν) i₀ hRHS_i]
  refine integral_congr_ae (ae_of_all _ fun σ => ?_)
  dsimp only
  set g_σ : E → ℝ := fun x =>
    f (fun r => (update σ i₀ (x, 0) r).1) * ∏ r ∈ Finset.univ.erase i₀, ψ r (S (σ r))
  have hg_m : Measurable g_σ := by
    refine (hf.comp (measurable_pi_iff.2 fun r => ?_)).mul measurable_const
    by_cases hr : r = i₀
    · subst hr; simp only [update_self]; exact measurable_id
    · simp only [update_of_ne hr]; exact measurable_const
  have hg_i : Integrable (fun x => g_σ x * Real.exp (E₀ x)) μ := by
    set K_σ : ℝ := |C_f| * (∏ r ∈ Finset.univ.erase i₀, (1 + ‖(σ r).1‖) ^ m_f) *
      |∏ r ∈ Finset.univ.erase i₀, ψ r (S (σ r))|
    have hgb : ∀ x, |g_σ x| ≤ K_σ * (1 + ‖x‖) ^ m_f := fun x => by
      dsimp only [g_σ]
      rw [abs_mul]
      have hf1 : |f (fun r => (update σ i₀ (x, 0) r).1)| ≤
          |C_f| * ((1 + ‖x‖) ^ m_f * ∏ r ∈ Finset.univ.erase i₀, (1 + ‖(σ r).1‖) ^ m_f) := by
        refine (hfb _).trans (mul_le_mul (le_abs_self _) ?_
          (Finset.prod_nonneg fun _ _ => by positivity) (abs_nonneg _))
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
        simp only [update_self]
        refine mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun _ _ => by positivity)
          fun r hr => ?_) (by positivity)
        rw [update_of_ne (Finset.ne_of_mem_erase hr)]
      calc |f (fun r => (update σ i₀ (x, 0) r).1)| * |∏ r ∈ Finset.univ.erase i₀, ψ r (S (σ r))|
          ≤ (|C_f| * ((1 + ‖x‖) ^ m_f * ∏ r ∈ Finset.univ.erase i₀, (1 + ‖(σ r).1‖) ^ m_f)) *
              |∏ r ∈ Finset.univ.erase i₀, ψ r (S (σ r))| :=
            mul_le_mul_of_nonneg_right hf1 (abs_nonneg _)
        _ = K_σ * (1 + ‖x‖) ^ m_f := by dsimp only [K_σ]; ring
    have hdom : Integrable (fun x => K_σ * ((1 + ‖x‖) ^ m_f *
        Real.exp (B₀ * ‖x‖ - κ * ‖x‖ ^ 2))) μ :=
      (integrable_one_add_norm_pow_mul_exp (μ := μ) hκ B₀ m_f).const_mul K_σ
    refine hdom.mono' (hg_m.mul hE₀m.exp).aestronglyMeasurable (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact (mul_le_mul (hgb x) (Real.exp_le_exp.2 (hE₀_conf x)) (Real.exp_pos _).le
      (by positivity)).trans_eq (by ring)
  have hpt_L : ∀ p : E × ℝ,
      f (fun r => (update σ i₀ p r).1) * (update σ i₀ p i₀).2 *
        (∏ r, ψ r (S (update σ i₀ p r))) =
      g_σ p.1 * p.2 * ψ i₀ (S p) := fun p => by
    have hf_eq : (fun r => (update σ i₀ p r).1) = fun r => (update σ i₀ (p.1, 0) r).1 := by
      funext r; by_cases hr : r = i₀ <;> simp [hr]
    rw [hf_eq, update_self, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
    simp only [update_self]
    have hpr_eq : (∏ r ∈ Finset.univ.erase i₀, ψ r (S (update σ i₀ p r))) =
        ∏ r ∈ Finset.univ.erase i₀, ψ r (S (σ r)) :=
      Finset.prod_congr rfl fun r hr => by rw [update_of_ne (Finset.ne_of_mem_erase hr)]
    rw [hpr_eq]
    dsimp only [g_σ]; ring
  have hpt_R : ∀ p : E × ℝ,
      c * (f (fun r => (update σ i₀ p r).1) *
        (deriv (ψ i₀) (S (update σ i₀ p i₀)) +
          ψ i₀ (S (update σ i₀ p i₀)) * deriv u (S (update σ i₀ p i₀))) *
        ∏ r ∈ Finset.univ.erase i₀, ψ r (S (update σ i₀ p r))) =
      c * (g_σ p.1 * (deriv (ψ i₀) (S p) + ψ i₀ (S p) * deriv u (S p))) := fun p => by
    have hf_eq : (fun r => (update σ i₀ p r).1) = fun r => (update σ i₀ (p.1, 0) r).1 := by
      funext r; by_cases hr : r = i₀ <;> simp [hr]
    have hpr_eq : (∏ r ∈ Finset.univ.erase i₀, ψ r (S (update σ i₀ p r))) =
        ∏ r ∈ Finset.univ.erase i₀, ψ r (S (σ r)) :=
      Finset.prod_congr rfl fun r hr => by rw [update_of_ne (Finset.ne_of_mem_erase hr)]
    rw [hf_eq, update_self, hpr_eq]
    dsimp only [g_σ]; ring
  simp_rw [hpt_L, hpt_R, integral_const_mul]
  exact integral_snd_tilted_prod_gaussianReal_one μ hE₀m ham hg_m hg_i c hu hu0 hD₁
    (hψd i₀) (hM₀ i₀) (hM₁ i₀)

end ConfinedExtended

end MeasureTheory
