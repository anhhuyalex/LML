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
public import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaConfinedPair
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.StandardVector.GaussianPiExp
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
* Deterministic bounds on products of bounded factors and their derivatives
  (`abs_prod_le_one_add_pow`, `abs_deriv_mul_prod_erase_le`, `abs_tiltedDeriv_mul_prod_erase_le`),
  used by `Gibbs/ReplicaConfinedSteinCoord` and `Gibbs/ReplicaConfinedStein`.
* The field `√v (X x ⬝ᵥ w) + √(1 - v) (Y ⬝ᵥ w + c_ξ ξ)` as a linear form in `(w, ξ)`
  (`mul_dotProduct_add_mul_dotProduct_add`), the growth of its coefficients
  (`abs_mul_add_mul_le_mul_one_add_norm_pow`) and the covariance of its `v`-derivative with the
  field (`dotProduct_sqrt_path_deriv`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology BigOperators

namespace MeasureTheory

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
/-- A combination of the linear forms `x ⬝ᵥ w` and `y ⬝ᵥ w + c * ξ` is a linear form in
`(w, ξ)`. -/
theorem mul_dotProduct_add_mul_dotProduct_add [Fintype K] (x y w : K → ℝ) (a b c ξ : ℝ) :
    a * (x ⬝ᵥ w) + b * (y ⬝ᵥ w + c * ξ) = (fun k => a * x k + b * y k) ⬝ᵥ w + b * c * ξ := by
  simp only [dotProduct, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
  ring

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The coefficients of a combination of a field of polynomial growth and a constant field grow
polynomially, uniformly for bounded factors. -/
theorem abs_mul_add_mul_le_mul_one_add_norm_pow [Fintype K] {X : E → K → ℝ} {L_X : ℝ} {n_X : ℕ}
    (hXb : ∀ k x, |X x k| ≤ L_X * (1 + ‖x‖) ^ n_X) (Y : K → ℝ) {a b α β : ℝ} (ha : |a| ≤ α)
    (hb : |b| ≤ β) (k : K) (x : E) :
    |a * X x k + b * Y k| ≤ (α * |L_X| + β * ∑ j, |Y j|) * (1 + ‖x‖) ^ n_X := by
  have h1 : (1 : ℝ) ≤ (1 + ‖x‖) ^ n_X := one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg x))
  have hY : |Y k| ≤ (∑ j, |Y j|) * (1 + ‖x‖) ^ n_X :=
    (Finset.single_le_sum (f := fun j => |Y j|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ k)).trans (le_mul_of_one_le_right (by positivity) h1)
  exact (abs_add_le _ _).trans ((add_le_add (abs_mul_le_mul_of_abs_le ha ((hXb k x).trans
    (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))))
      (abs_mul_le_mul_of_abs_le hb hY)).trans_eq (by ring))

/-- The covariance of the `v`-derivative of the field `√v x + √(1 - v) Y` with the field
`√v y + √(1 - v) Y`, for `x` and `y` orthogonal to `Y`. -/
theorem dotProduct_sqrt_path_deriv [Fintype K] {x y Y : K → ℝ} (hx : x ⬝ᵥ Y = 0) (hy : y ⬝ᵥ Y = 0)
    {v : ℝ} (hv : v ∈ Ioo (0 : ℝ) 1) :
    (fun k => 1 / (2 * √v) * x k + -(1 / (2 * √(1 - v))) * Y k) ⬝ᵥ
      (fun k => √v * y k + √(1 - v) * Y k) = 1 / 2 * (x ⬝ᵥ y - Y ⬝ᵥ Y) := by
  have h1 := (Real.sqrt_pos.2 hv.1).ne'
  have h2 := (Real.sqrt_pos.2 (sub_pos.2 hv.2)).ne'
  change ((1 / (2 * √v)) • x + (-(1 / (2 * √(1 - v)))) • Y) ⬝ᵥ (√v • y + √(1 - v) • Y) = _
  simp only [add_dotProduct, smul_dotProduct, dotProduct_add, dotProduct_smul, smul_eq_mul, hx,
    dotProduct_comm Y y, hy, mul_zero]
  field_simp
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

end ConfinedExtended

end MeasureTheory
