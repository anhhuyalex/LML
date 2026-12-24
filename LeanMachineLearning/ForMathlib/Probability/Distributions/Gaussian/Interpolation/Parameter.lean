/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.AddPowEstimates
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.LogMeanExp.GaussianLogSumExpConcentration
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Interpolation.LogPartition
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.IntegrationByParts.GaussianVector
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.GaussianGram
public import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.SinCosEndpoint
public import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Gaussian interpolation with an extra smooth parameter

`ProbabilityTheory.hasDerivAt_integral_comp_trig` differentiates `s ↦ 𝔼 F (cos s X + sin s Y)` for a
functional `F` that does not depend on `s`. In Talagrand's cavity in `M` (Section 2.3) the
normalizer is a Gaussian smoothing whose variance depends on `s`. Here `F` also depends on a
parameter `τ(s)` in a normed space `T`, and the derivative acquires the explicit term
`𝔼 (∂_τ F)(τ s, Z_s) τ'(s)` besides the covariance-difference term.

* `hasDerivAt_integral_comp_trig_param`.

Its ingredients are stated separately, for any function `G` of exponential growth:

* `abs_comp_cos_mul_add_sin_mul_le`, `abs_neg_sin_mul_add_cos_mul_comp_le`: the growth of `G (Z_s)`
  and of the velocity `Z_s'` times `G (Z_s)`, uniformly in `s`.
* `hasDerivAt_comp_cos_mul_add_sin_mul`: the chain rule along the path.
* `integral_neg_sin_mul_add_cos_mul_comp_eq_sum`: Gaussian integration by parts of `Z_t'` against
  `G (Z_t)`.
-/

@[expose] public section

open MeasureTheory Finset
open scoped Real

namespace ProbabilityTheory

variable {κ Ω T : Type*} [Fintype κ] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  [NormedAddCommGroup T] [NormedSpace ℝ T] {X Y : κ → Ω → ℝ}

/-- The `ℓ¹` norm of the rotated vector `cos s a + sin s b` is at most that of `(a, b)`. -/
lemma sum_abs_cos_mul_add_sin_mul_le (s : ℝ) (v : κ ⊕ κ → ℝ) :
    ∑ l, |Real.cos s * v (Sum.inl l) + Real.sin s * v (Sum.inr l)| ≤ ∑ p, |v p| := by
  rw [Fintype.sum_sum_type]
  calc ∑ l, |Real.cos s * v (Sum.inl l) + Real.sin s * v (Sum.inr l)|
      ≤ ∑ l, (|v (Sum.inl l)| + |v (Sum.inr l)|) :=
        Finset.sum_le_sum fun l _ => (abs_add_le _ _).trans (add_le_add
          (by rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one s))
          (by rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) (Real.abs_sin_le_one s)))
    _ = _ := Finset.sum_add_distrib

/-- The velocity `-sin s a + cos s b` of the rotation is bounded coordinatewise by the `ℓ¹` norm
of `(a, b)`. -/
theorem abs_neg_sin_mul_add_cos_mul_le_sum_sum (s : ℝ) (v : κ ⊕ κ → ℝ) (l : κ) :
    |-Real.sin s * v (Sum.inl l) + Real.cos s * v (Sum.inr l)| ≤ ∑ p, |v p| := by
  rw [Fintype.sum_sum_type, ← Finset.sum_add_distrib]
  exact Real.abs_neg_sin_mul_add_cos_mul_le_sum (fun m => v (Sum.inl m))
    (fun m => v (Sum.inr m)) s l

/-- **Exponential growth along the rotation.** If `|G y| ≤ C exp (c ‖y‖₁)`, then
`v = (a, b) ↦ G (cos s a + sin s b)` grows at most like `C exp (|c| ‖v‖₁)`, uniformly in `s`. -/
theorem abs_comp_cos_mul_add_sin_mul_le {G : (κ → ℝ) → ℝ} {C c : ℝ}
    (hG : ∀ y, |G y| ≤ C * Real.exp (c * ∑ l, |y l|)) (s : ℝ) (v : κ ⊕ κ → ℝ) :
    |G fun m => Real.cos s * v (Sum.inl m) + Real.sin s * v (Sum.inr m)| ≤
      C * Real.exp (|c| * ∑ p, |v p|) :=
  (hG _).trans (Real.mul_exp_mul_le_mul_exp_mul le_rfl
    (by simpa using (abs_nonneg _).trans (hG 0)) (le_abs_self c) (abs_nonneg c)
    (Finset.sum_nonneg fun _ _ => abs_nonneg _) (sum_abs_cos_mul_add_sin_mul_le s v))

/-- **Exponential growth of the velocity times a function along the rotation.** If
`|G y| ≤ C exp (c ‖y‖₁)`, then the product of a coordinate of the velocity `-sin s a + cos s b` and
`G (cos s a + sin s b)` grows at most like `C exp ((|c| + 1) ‖(a, b)‖₁)`, uniformly in `s`. -/
theorem abs_neg_sin_mul_add_cos_mul_comp_le {G : (κ → ℝ) → ℝ} {C c : ℝ}
    (hG : ∀ y, |G y| ≤ C * Real.exp (c * ∑ l, |y l|)) (s : ℝ) (l : κ) (v : κ ⊕ κ → ℝ) :
    |(-Real.sin s * v (Sum.inl l) + Real.cos s * v (Sum.inr l)) *
      G fun m => Real.cos s * v (Sum.inl m) + Real.sin s * v (Sum.inr m)| ≤
      C * Real.exp ((|c| + 1) * ∑ p, |v p|) := by
  have hC : 0 ≤ C := by simpa using (abs_nonneg _).trans (hG 0)
  rw [abs_mul]
  calc _ ≤ (∑ p, |v p|) * (C * Real.exp (|c| * ∑ p, |v p|)) :=
        mul_le_mul (abs_neg_sin_mul_add_cos_mul_le_sum_sum s v l)
          (abs_comp_cos_mul_add_sin_mul_le hG s v) (abs_nonneg _)
          (Finset.sum_nonneg fun _ _ => abs_nonneg _)
    _ = C * ((∑ p, |v p|) * Real.exp (|c| * ∑ p, |v p|)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.mul_exp_mul_le_exp_add_one_mul _ _) hC

omit [Fintype κ] in
/-- Partial derivatives of a function of `(τ, y)` in the `y`-direction are those of the section
`y ↦ F (c, y)`. -/
theorem fderiv_section_apply [Finite κ] {F : T × (κ → ℝ) → ℝ} (hF : Differentiable ℝ F) (c : T)
    (y w : κ → ℝ) : fderiv ℝ (fun y => F (c, y)) y w = fderiv ℝ F (c, y) (0, w) := by
  have := Fintype.ofFinite κ
  have h1 : HasFDerivAt (fun y : κ → ℝ => (c, y))
      ((0 : (κ → ℝ) →L[ℝ] T).prod (ContinuousLinearMap.id ℝ (κ → ℝ))) y :=
    (hasFDerivAt_const c y).prodMk (hasFDerivAt_id y)
  have h2 := (hF (c, y)).hasFDerivAt.comp y h1
  have h3 : fderiv ℝ (fun y => F (c, y)) y = fderiv ℝ F (c, y) ∘L
      (ContinuousLinearMap.prod (0 : (κ → ℝ) →L[ℝ] T) (ContinuousLinearMap.id ℝ (κ → ℝ))) :=
    h2.fderiv
  rw [h3]
  rfl

variable [DecidableEq κ]

/-- **Chain rule along the rotation with an extra parameter:** the derivative of
`s ↦ F (τ s, cos s a + sin s b)` is the sum over `l` of the velocity `-sin s a l + cos s b l`
times `∂_l F`, plus the derivative of `F` in the direction `τ' s` of the parameter. -/
theorem hasDerivAt_comp_cos_mul_add_sin_mul {F : T × (κ → ℝ) → ℝ} (hF : Differentiable ℝ F)
    {τ : ℝ → T} {τ' : T} {s : ℝ} (hτ : HasDerivAt τ τ' s) (v : κ ⊕ κ → ℝ) :
    HasDerivAt
      (fun s => F (τ s, fun l => Real.cos s * v (Sum.inl l) + Real.sin s * v (Sum.inr l)))
      ((∑ l, (-Real.sin s * v (Sum.inl l) + Real.cos s * v (Sum.inr l)) *
        fderiv ℝ F (τ s, fun m => Real.cos s * v (Sum.inl m) + Real.sin s * v (Sum.inr m))
          (0, Pi.single l 1)) +
        fderiv ℝ F (τ s, fun m => Real.cos s * v (Sum.inl m) + Real.sin s * v (Sum.inr m))
          (τ', 0)) s := by
  have hpath : HasDerivAt (fun s => fun l => Real.cos s * v (Sum.inl l) +
      Real.sin s * v (Sum.inr l)) (fun l => -Real.sin s * v (Sum.inl l) +
      Real.cos s * v (Sum.inr l)) s :=
    hasDerivAt_pi.2 fun l => ((Real.hasDerivAt_cos s).mul_const _).add
      ((Real.hasDerivAt_sin s).mul_const _)
  refine ((hF _).hasFDerivAt.comp_hasDerivAt s (hτ.prodMk hpath)).congr_deriv ?_
  have hsplit : ((τ', fun l => -Real.sin s * v (Sum.inl l) + Real.cos s * v (Sum.inr l)) :
      T × (κ → ℝ)) = (τ', 0) + (0, fun l => -Real.sin s * v (Sum.inl l) +
        Real.cos s * v (Sum.inr l)) := by
    ext <;> simp
  rw [hsplit, map_add, ← fderiv_section_apply hF,
    apply_eq_sum_smul_apply_pi_single (fderiv ℝ (fun y => F (τ s, y)) _)]
  simp only [fderiv_section_apply hF, smul_eq_mul]
  ring

/-- **Gaussian integration by parts along the trigonometric path.** For centered jointly Gaussian
vectors `X`, `Y` with `𝔼 X Y = 0`, the velocity `-sin t X + cos t Y` of the path
`Z_t = cos t X + sin t Y` satisfies
`𝔼 (-sin t X_l + cos t Y_l) G (Z_t) = sin t cos t ∑_k (𝔼 Y_l Y_k - 𝔼 X_l X_k) 𝔼 ∂_k G (Z_t)`. -/
theorem integral_neg_sin_mul_add_cos_mul_comp_eq_sum
    (hXY : HasGaussianLaw (fun ω s => Sum.elim X Y s ω) P)
    (hX : ∀ l, ∫ ω, X l ω ∂P = 0) (hY : ∀ l, ∫ ω, Y l ω ∂P = 0)
    (h0 : ∀ l k, ∫ ω, X l ω * Y k ω ∂P = 0) {G : (κ → ℝ) → ℝ} (hG : Differentiable ℝ G)
    {C c : ℝ} (hG0 : ∀ y, |G y| ≤ C * Real.exp (c * ∑ l, |y l|)) {D d : κ → ℝ}
    (hG1 : ∀ k y, |fderiv ℝ G y (Pi.single k 1)| ≤ D k * Real.exp (d k * ∑ l, |y l|))
    (t : ℝ) (l : κ) :
    ∫ ω, (-Real.sin t * X l ω + Real.cos t * Y l ω) *
        G (fun m => Real.cos t * X m ω + Real.sin t * Y m ω) ∂P =
      Real.sin t * Real.cos t * ∑ k, ((∫ ω, Y l ω * Y k ω ∂P) - ∫ ω, X l ω * X k ω ∂P) *
        ∫ ω, fderiv ℝ G (fun m => Real.cos t * X m ω + Real.sin t * Y m ω) (Pi.single k 1) ∂P := by
  rw [integral_mul_comp_eq_sum_integral_mul_of_sum
    (W := fun a ω => -Real.sin t * X a ω + Real.cos t * Y a ω)
    (X := fun a ω => Real.cos t * X a ω + Real.sin t * Y a ω)
    (hasGaussianLaw_sumElim_lincomb hXY _ _ _ _) (i := l)
    (integral_lincomb_eq_zero hX hY (fun l => (hXY.eval (Sum.inl l)).integrable)
      (fun l => (hXY.eval (Sum.inr l)).integrable) _ _ l) hG hG0 hG1, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [integral_lincomb_mul_lincomb (fun i => (hXY.eval i).memLp_two) h0]
  ring

/-- **Derivative of a Gaussian functional along the trigonometric path with an extra parameter.**
For independent centered Gaussian vectors `X`, `Y` and a `C²` functional `F (τ, y)` with
exponentially bounded value and partial derivatives (uniformly in the parameter `τ`), and a
differentiable parameter path `τ(s)`, the derivative of `s ↦ 𝔼 F (τ s, cos s X + sin s Y)` at `t`
is the covariance-difference term of `hasDerivAt_integral_comp_trig` for `F (τ t, ·)` plus the
explicit term `𝔼 (∂_τ F)(τ t, Z_t) τ'(t)`. -/
theorem hasDerivAt_integral_comp_trig_param
    (hXY : HasGaussianLaw (fun ω s => Sum.elim X Y s ω) P)
    (hX : ∀ l, ∫ ω, X l ω ∂P = 0) (hY : ∀ l, ∫ ω, Y l ω ∂P = 0)
    (h0 : ∀ l k, ∫ ω, X l ω * Y k ω ∂P = 0) {F : T × (κ → ℝ) → ℝ} (hF : ContDiff ℝ 2 F)
    {τ τ' : ℝ → T} (hτ : ∀ s, HasDerivAt τ (τ' s) s)
    {C₀ c₀ : ℝ} (hF0 : ∀ c y, |F (c, y)| ≤ C₀ * Real.exp (c₀ * ∑ l, |y l|))
    {D : κ → ℝ} {c₁ : ℝ}
    (hF1 : ∀ c l y, |fderiv ℝ F (c, y) (0, Pi.single l 1)| ≤ D l * Real.exp (c₁ * ∑ l, |y l|))
    {Cτ cτ : ℝ}
    (hFτ : ∀ s y, |fderiv ℝ F (τ s, y) (τ' s, 0)| ≤ Cτ * Real.exp (cτ * ∑ l, |y l|))
    {D2 : κ → κ → ℝ} {c₂ : ℝ} (t : ℝ)
    (hF2 : ∀ k l y, |fderiv ℝ (fun y => fderiv ℝ (fun y => F (τ t, y)) y (Pi.single l 1)) y
      (Pi.single k 1)| ≤ D2 k l * Real.exp (c₂ * ∑ l, |y l|)) :
    HasDerivAt (fun s => ∫ ω, F (τ s, fun l => Real.cos s * X l ω + Real.sin s * Y l ω) ∂P)
      ((Real.sin t * Real.cos t * ∑ l, ∑ k, ((∫ ω, Y l ω * Y k ω ∂P) - ∫ ω, X l ω * X k ω ∂P) *
        ∫ ω, fderiv ℝ (fun y => fderiv ℝ (fun y => F (τ t, y)) y (Pi.single l 1))
          (fun m => Real.cos t * X m ω + Real.sin t * Y m ω) (Pi.single k 1) ∂P) +
        ∫ ω, fderiv ℝ F (τ t, fun m => Real.cos t * X m ω + Real.sin t * Y m ω)
          (τ' t, 0) ∂P) t := by
  have hFd : Differentiable ℝ F := hF.differentiable (by norm_num)
  have hsec : ∀ c y w, fderiv ℝ (fun y => F (c, y)) y w = fderiv ℝ F (c, y) (0, w) :=
    fun c y w => fderiv_section_apply hFd c y w
  have hD0 : ∀ l, 0 ≤ D l := fun l => by simpa using (abs_nonneg _).trans (hF1 (τ 0) l 0)
  have hCτ : 0 ≤ Cτ := by simpa using (abs_nonneg _).trans (hFτ 0 0)
  -- the bounds on the two parts of the derivative of the integrand
  have hby := fun s l v => abs_neg_sin_mul_add_cos_mul_comp_le (hF1 (τ s) l) s l v
  have hbτ := fun s v => abs_comp_cos_mul_add_sin_mul_le (hFτ s) s v
  have hmeas (w : T × (κ → ℝ)) : Continuous fun v : κ ⊕ κ → ℝ =>
      fderiv ℝ F (τ t, fun m => Real.cos t * v (Sum.inl m) + Real.sin t * v (Sum.inr m)) w :=
    ((hF.continuous_fderiv (by norm_num)).comp (continuous_const.prodMk (by fun_prop))).clm_apply
      continuous_const
  refine (hasDerivAt_integral_comp_of_exp_growth (X := Sum.elim X Y) hXY t
    (fun s => (hFd.continuous.comp (by fun_prop)).measurable)
    ((continuous_finsetSum _ fun l _ => (by fun_prop : Continuous _).mul (hmeas _)).add
      (hmeas _)).measurable (fun s v => hasDerivAt_comp_cos_mul_add_sin_mul hFd (hτ s) v)
    (C := (∑ l, D l) + Cτ) (c := |c₁| + 1 + |cτ|) (fun s v => ?_)
    (abs_comp_cos_mul_add_sin_mul_le (hF0 (τ t)) t)).congr_deriv ?_
  · have hS : (0 : ℝ) ≤ ∑ p, |v p| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    rw [add_mul, Finset.sum_mul]
    refine (abs_add_le _ _).trans (add_le_add ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun l _ => (hby s l v).trans ?_)) ((hbτ s v).trans ?_))
    · exact Real.mul_exp_mul_le_mul_exp_mul le_rfl (hD0 l) (by linarith [abs_nonneg cτ])
        (by positivity) hS le_rfl
    · exact Real.mul_exp_mul_le_mul_exp_mul le_rfl hCτ (by linarith [abs_nonneg c₁])
        (by positivity) hS le_rfl
  have hint : ∀ l, Integrable (fun ω => (-Real.sin t * X l ω + Real.cos t * Y l ω) *
      fderiv ℝ F (τ t, fun m => Real.cos t * X m ω + Real.sin t * Y m ω) (0, Pi.single l 1)) P :=
    fun l => integrable_comp_of_exp_growth (X := Sum.elim X Y) hXY
      ((by fun_prop : Continuous _).mul (hmeas _)).measurable (hby t l)
  have hintτ : Integrable (fun ω => fderiv ℝ F
      (τ t, fun m => Real.cos t * X m ω + Real.sin t * Y m ω) (τ' t, 0)) P :=
    integrable_comp_of_exp_growth (X := Sum.elim X Y) hXY (hmeas _).measurable (hbτ t)
  simp only [Sum.elim_inl, Sum.elim_inr]
  rw [integral_add (integrable_finsetSum _ fun l _ => hint l) hintτ,
    integral_finsetSum _ fun l _ => hint l, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun l _ => ?_
  -- Gaussian integration by parts for the `y`-derivative part
  have hFl : Differentiable ℝ (fun y => fderiv ℝ (fun y => F (τ t, y)) y (Pi.single l 1)) :=
    (((hF.comp (contDiff_const.prodMk contDiff_id)).fderiv_right (by norm_num)).clm_apply
      contDiff_const).differentiable one_ne_zero
  have h := integral_neg_sin_mul_add_cos_mul_comp_eq_sum hXY hX hY h0 hFl
    (fun y => by rw [hsec]; exact hF1 _ l y) (fun k y => hF2 k l y) t l
  simpa only [hsec] using h

end ProbabilityTheory
