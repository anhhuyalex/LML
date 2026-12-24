/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Moments.Variance
public import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.AddPowEstimates
public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Moment.MeanLeTail
public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Moment.ExpMoment

/-!
# Fluctuations of the derivative at zero of a random convex function

Talagrand, *Spin Glasses*, Lemma 4.5.2. A random function `φ` on `[0, λ₀]` whose derivative moves
by at most `C₁ x` (convexity and `φ'' ≤ C₁`), whose mean `φ̄` has the same property, and whose
values fluctuate by `C₂^{1/2}` around `φ̄`, has a derivative at `0` that fluctuates by about
`(C₁ C₂^{1/2})^{1/2}` around `φ̄' 0`. The proof compares each derivative with a secant slope.

* `norm_sub_slope_le_of_norm_deriv_sub_le`: the deterministic comparison of `f' 0` with the slope,
  for `f` valued in a normed space (`abs_sub_slope_le_of_abs_deriv_sub_le`: the real case).
* `integral_abs_pow_le_of_abs_le_on`: the moment bound for a random variable `D` that is controlled
  by `C t + (|X₀| + |Xₜ|) / t` on a good event and bounded by `2 C₀` everywhere.
* `integral_abs_pow_sub_deriv_le`: the moment bound for `φ' 0 - φ̄' 0`, for a random function `φ`
  and a deterministic function `φ̄`, using the secant slopes on `[0, t]` (Lemma 4.5.2, explicit
  step).
* `three_pow_mul_le_of_optimal_step`: the algebra of the optimal step `t = (σ / C₁)^{1/2}`.
* `DerivativeFluctuationData`: the hypotheses (4.135)–(4.137) of the lemma, with `φ` convex and
  its derivative `derivWithin`; `DerivativeFluctuationData.integral_pow_sub_le` is Lemma 4.5.2.
-/

@[expose] public section

open Set MeasureTheory

namespace ProbabilityTheory

/-- **Derivative at `0` versus the secant slope**, for a function valued in any real normed
space. If `f` has derivative `f'` on `[0, t]` and `‖f' x - f' 0‖ ≤ C x` there, then
`‖f' 0 - t⁻¹ • (f t - f 0)‖ ≤ C t / 2`. -/
theorem norm_sub_slope_le_of_norm_deriv_sub_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f f' : ℝ → E} {t C : ℝ} (ht : 0 < t)
    (hf : ∀ x ∈ Icc 0 t, HasDerivWithinAt f (f' x) (Icc 0 t) x)
    (h : ∀ x ∈ Icc 0 t, ‖f' x - f' 0‖ ≤ C * x) :
    ‖f' 0 - t⁻¹ • (f t - f 0)‖ ≤ C * t / 2 := by
  set g : ℝ → E := fun x => f x - f 0 - x • f' 0 with hg
  have hgc : ContinuousOn g (Icc 0 t) := by
    have hc : ContinuousOn f (Icc 0 t) := fun x hx => (hf x hx).continuousWithinAt
    exact ((hc.sub continuousOn_const).sub (continuousOn_id.smul continuousOn_const))
  have hgd : ∀ x ∈ Ico 0 t, HasDerivWithinAt g (f' x - f' 0) (Ici x) x := fun x hx => by
    have h1 : HasDerivWithinAt f (f' x) (Ici x) x :=
      (hf x (Ico_subset_Icc_self hx)).mono_of_mem_nhdsWithin
        (Filter.mem_of_superset (Icc_mem_nhdsGE hx.2) (Icc_subset_Icc hx.1 le_rfl))
    have h2 := (h1.sub_const (f 0)).sub ((hasDerivWithinAt_id x (Ici x)).smul_const (f' 0))
    exact h2.congr_of_mem (fun y _ => by simp [hg]) self_mem_Ici |>.congr_deriv (by simp)
  have hB : ∀ x, HasDerivAt (fun x : ℝ => C * x ^ 2 / 2) (C * x) x :=
    fun x => by
      have := ((hasDerivAt_pow 2 x).const_mul C).div_const 2
      convert this using 1; simp; ring
  have key := image_norm_le_of_norm_deriv_right_le_deriv_boundary (a := 0) (b := t) (f := g)
    (f' := fun x => f' x - f' 0) (B := fun x => C * x ^ 2 / 2) (B' := fun x => C * x) hgc hgd
    (by simp [hg]) hB (fun x hx => h x (Ico_subset_Icc_self hx))
    (right_mem_Icc.2 ht.le)
  have e : f' 0 - t⁻¹ • (f t - f 0) = -(t⁻¹ • g t) := by
    simp only [hg, smul_sub, smul_smul, inv_mul_cancel₀ ht.ne', one_smul]; abel
  rw [e, norm_neg, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos ht]
  calc t⁻¹ * ‖g t‖ ≤ t⁻¹ * (C * t ^ 2 / 2) := mul_le_mul_of_nonneg_left key (by positivity)
    _ = C * t / 2 := by field_simp

/-- **Derivative at `0` versus the secant slope.** If `f` has derivative `f'` on `[0, t]` and
`|f' x - f' 0| ≤ C x` there, then `|f' 0 - (f t - f 0) / t| ≤ C t / 2`. The real case of
`norm_sub_slope_le_of_norm_deriv_sub_le`. -/
theorem abs_sub_slope_le_of_abs_deriv_sub_le {f f' : ℝ → ℝ} {t C : ℝ} (ht : 0 < t)
    (hf : ∀ x ∈ Icc 0 t, HasDerivWithinAt f (f' x) (Icc 0 t) x)
    (h : ∀ x ∈ Icc 0 t, |f' x - f' 0| ≤ C * x) :
    |f' 0 - (f t - f 0) / t| ≤ C * t / 2 := by
  have := norm_sub_slope_le_of_norm_deriv_sub_le ht hf h
  rwa [Real.norm_eq_abs, smul_eq_mul, inv_mul_eq_div] at this

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- **Moment of a random variable controlled on a good event.** If `|D| ≤ a + (|X₀| + |Xₜ|) / t`
on an event `G`, and `|D| ≤ 2 C₀` everywhere, then
`E|D|^p ≤ 3^(p-1) (a^p + (E|X₀|^p + E|Xₜ|^p) / t^p) + (2 C₀)^p P(Gᶜ)`. -/
theorem integral_abs_pow_le_of_abs_le_on [IsProbabilityMeasure μ] {D X₀ Xt : Ω → ℝ} {G : Set Ω}
    {a t C₀ : ℝ} (ha : 0 ≤ a) (ht : 0 < t) {p : ℕ}
    (hp : 1 ≤ p) (hD : ∀ ω ∈ G, |D ω| ≤ a + (|X₀ ω| + |Xt ω|) / t)
    (hD' : ∀ ω, |D ω| ≤ 2 * C₀) (h₀ : Integrable (fun ω => |X₀ ω| ^ p) μ)
    (hT : Integrable (fun ω => |Xt ω| ^ p) μ) :
    ∫ ω, |D ω| ^ p ∂μ ≤ 3 ^ (p - 1) * (a ^ p + ((∫ ω, |X₀ ω| ^ p ∂μ) +
      ∫ ω, |Xt ω| ^ p ∂μ) / t ^ p) + (2 * C₀) ^ p * μ.real Gᶜ := by
  have i3 : Integrable (fun ω => (|X₀ ω| ^ p + |Xt ω| ^ p) / t ^ p) μ := (h₀.add hT).div_const _
  have hY : Integrable (fun ω => 3 ^ (p - 1) * (a ^ p + (|X₀ ω| ^ p + |Xt ω| ^ p) / t ^ p)) μ :=
    ((integrable_const (a ^ p)).add i3).const_mul _
  have hgood : ∀ ω ∉ Gᶜ, |D ω| ^ p ≤
      3 ^ (p - 1) * (a ^ p + (|X₀ ω| ^ p + |Xt ω| ^ p) / t ^ p) + 0 := fun ω hω => by
    rw [Set.notMem_compl_iff] at hω
    have h1 := pow_le_pow_left₀ (abs_nonneg _) (hD ω hω) p
    have h2 := add_add_pow_le ha (div_nonneg (abs_nonneg (X₀ ω)) ht.le)
      (div_nonneg (abs_nonneg (Xt ω)) ht.le) hp
    have e : a + (|X₀ ω| + |Xt ω|) / t = a + |X₀ ω| / t + |Xt ω| / t := by ring
    have e2 : (|X₀ ω| / t) ^ p + (|Xt ω| / t) ^ p = (|X₀ ω| ^ p + |Xt ω| ^ p) / t ^ p := by
      rw [div_pow, div_pow, add_div]
    rw [e] at h1
    calc |D ω| ^ p ≤ _ := h1.trans h2
      _ = _ := by rw [add_zero, ← e2]; ring
  have h := integral_le_integral_add_mul_measureReal hY
    (fun ω => by positivity) hgood
    (fun ω _ => pow_le_pow_left₀ (abs_nonneg _) (hD' ω) p) (fun ω _ => by positivity)
  rw [integral_const_mul, integral_add (integrable_const _) i3, integral_const, integral_div,
    integral_add h₀ hT] at h
  simpa [Measure.real] using h

/-- **Lemma 4.5.2 (explicit step).** Let `φ ω` be random functions with derivatives `φ' ω` on
`[0, t]`, and `φb` a deterministic function with derivative `φb'`. On an event `G` the
derivative of `φ ω` moves by at most `C₁ x` on `[0, t]`, as does that of `φb`, and
`|φ' ω 0 - φb' 0| ≤ 2 C₀` always. Then the `p`-th moment of the fluctuation of the derivative at
`0` is controlled by the moments of the fluctuations of the values at `0` and `t`:
`E|φ' 0 - φb' 0|^p ≤ 3^(p-1) ((C₁ t)^p + (E|φ 0 - φb 0|^p + E|φ t - φb t|^p) / t^p)
  + (2 C₀)^p P(Gᶜ)`. -/
theorem integral_abs_pow_sub_deriv_le [IsProbabilityMeasure μ] {φ φ' : Ω → ℝ → ℝ}
    {φb φb' : ℝ → ℝ} {G : Set Ω} {t C₁ C₀ : ℝ} (ht : 0 < t)
    (hC₁ : 0 ≤ C₁) {p : ℕ} (hp : 1 ≤ p)
    (hφ : ∀ ω ∈ G, ∀ x ∈ Icc 0 t, HasDerivWithinAt (φ ω) (φ' ω x) (Icc 0 t) x)
    (hφ' : ∀ ω ∈ G, ∀ x ∈ Icc 0 t, |φ' ω x - φ' ω 0| ≤ C₁ * x)
    (hφb : ∀ x ∈ Icc 0 t, HasDerivWithinAt φb (φb' x) (Icc 0 t) x)
    (hφb' : ∀ x ∈ Icc 0 t, |φb' x - φb' 0| ≤ C₁ * x)
    (hbd : ∀ ω, |φ' ω 0 - φb' 0| ≤ 2 * C₀)
    (h₀ : Integrable (fun ω => |φ ω 0 - φb 0| ^ p) μ)
    (hT : Integrable (fun ω => |φ ω t - φb t| ^ p) μ) :
    ∫ ω, |φ' ω 0 - φb' 0| ^ p ∂μ ≤ 3 ^ (p - 1) * ((C₁ * t) ^ p +
      ((∫ ω, |φ ω 0 - φb 0| ^ p ∂μ) + ∫ ω, |φ ω t - φb t| ^ p ∂μ) / t ^ p) +
      (2 * C₀) ^ p * μ.real Gᶜ := by
  have hb := abs_sub_slope_le_of_abs_deriv_sub_le ht hφb hφb'
  refine integral_abs_pow_le_of_abs_le_on (X₀ := fun ω => φ ω 0 - φb 0)
    (Xt := fun ω => φ ω t - φb t) (by positivity) ht hp ?_ hbd h₀ hT
  intro ω hω
  have ha := abs_sub_slope_le_of_abs_deriv_sub_le ht (hφ ω hω) (hφ' ω hω)
  have e : φ' ω 0 - φb' 0 = (φ' ω 0 - (φ ω t - φ ω 0) / t) -
      (φb' 0 - (φb t - φb 0) / t) + ((φ ω t - φb t) - (φ ω 0 - φb 0)) / t := by ring
  rw [e]
  calc _ ≤ |φ' ω 0 - (φ ω t - φ ω 0) / t - (φb' 0 - (φb t - φb 0) / t)| +
        |((φ ω t - φb t) - (φ ω 0 - φb 0)) / t| := abs_add_le _ _
    _ ≤ (|φ' ω 0 - (φ ω t - φ ω 0) / t| + |φb' 0 - (φb t - φb 0) / t|) +
        (|φ ω t - φb t| + |φ ω 0 - φb 0|) / t := by
        gcongr
        · exact abs_sub _ _
        · rw [abs_div, abs_of_pos ht]
          gcongr
          exact abs_sub _ _
    _ ≤ C₁ * t + (|φ ω 0 - φb 0| + |φ ω t - φb t|) / t := by
        have := add_le_add ha hb
        rw [add_comm (|φ ω t - φb t|)]
        linarith

omit [MeasurableSpace Ω] in
/-- The algebra of the optimal step: if `C₁ t² = σ` and the two endpoint moments are at most
`σ^(2k)`, then `3^(2k-1) ((C₁ t)^(2k) + (E₀ + Eₜ) / t^(2k)) ≤ 3^(2k) (C₁ σ)^k`. This holds in
any linearly ordered field. -/
theorem three_pow_mul_le_of_optimal_step {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {t C₁ σ E₀ Et : K} (ht : 0 < t) {k : ℕ} (hk : 1 ≤ k)
    (hσ : C₁ * t ^ 2 = σ) (h₀ : E₀ ≤ σ ^ (2 * k)) (hT : Et ≤ σ ^ (2 * k)) :
    3 ^ (2 * k - 1) * ((C₁ * t) ^ (2 * k) + (E₀ + Et) / t ^ (2 * k)) ≤
      3 ^ (2 * k) * (C₁ * σ) ^ k := by
  have hσt : σ = C₁ * t * t := by rw [← hσ]; ring
  have htp : (0 : K) < t ^ (2 * k) := by positivity
  have h1 : (E₀ + Et) / t ^ (2 * k) ≤ 2 * (C₁ * t) ^ (2 * k) := by
    rw [div_le_iff₀ htp]
    have e : (C₁ * t) ^ (2 * k) * t ^ (2 * k) = σ ^ (2 * k) := by
      rw [← mul_pow, hσt]
    nlinarith
  have e2 : (3 : K) ^ (2 * k - 1) * 3 = 3 ^ (2 * k) := by
    rw [← pow_succ]; congr 1; omega
  have e3 : (C₁ * t) ^ (2 * k) = (C₁ * σ) ^ k := by
    rw [pow_mul, mul_pow, ← hσ]; ring_nf
  calc 3 ^ (2 * k - 1) * ((C₁ * t) ^ (2 * k) + (E₀ + Et) / t ^ (2 * k))
      ≤ 3 ^ (2 * k - 1) * ((C₁ * t) ^ (2 * k) + 2 * (C₁ * t) ^ (2 * k)) := by gcongr
    _ = 3 ^ (2 * k) * (C₁ * σ) ^ k := by rw [← e2, e3]; ring

section Convex

/-- The hypotheses (4.135)–(4.137) of Talagrand's Lemma 4.5.2, in the form used by its proof.
The random function `φ ω` is convex and differentiable on `[0, lam₀]`, with derivative bounded by
`C₀`; the derivative `φb'` of the deterministic function `φb` is the mean of the derivatives of `φ`
and increases by at most `C₁ (y - x)` between `x ≤ y`; and on the event `G`, the
derivative of `φ ω` also increases by at most `C₁ (y - x)`. -/
structure DerivativeFluctuationData (μ : Measure Ω) (φ : Ω → ℝ → ℝ) (φb φb' : ℝ → ℝ)
    (lam₀ C₀ C₁ : ℝ) (G : Set Ω) : Prop where
  convex : ∀ ω, ConvexOn ℝ (Icc 0 lam₀) (φ ω)
  differentiable : ∀ ω, DifferentiableOn ℝ (φ ω) (Icc 0 lam₀)
  measurable_deriv : ∀ x ∈ Icc 0 lam₀,
    AEStronglyMeasurable (fun ω => derivWithin (φ ω) (Icc 0 lam₀) x) μ
  abs_deriv_le : ∀ ω, ∀ x ∈ Icc 0 lam₀, |derivWithin (φ ω) (Icc 0 lam₀) x| ≤ C₀
  hasDerivWithinAt : ∀ x ∈ Icc 0 lam₀, HasDerivWithinAt φb (φb' x) (Icc 0 lam₀) x
  deriv_eq_integral : ∀ x ∈ Icc 0 lam₀, φb' x = ∫ ω, derivWithin (φ ω) (Icc 0 lam₀) x ∂μ
  sub_le_mean : ∀ x ∈ Icc 0 lam₀, ∀ y ∈ Icc 0 lam₀, x ≤ y → φb' y - φb' x ≤ C₁ * (y - x)
  sub_le_on : ∀ ω ∈ G, ∀ x ∈ Icc 0 lam₀, ∀ y ∈ Icc 0 lam₀, x ≤ y →
    derivWithin (φ ω) (Icc 0 lam₀) y - derivWithin (φ ω) (Icc 0 lam₀) x ≤ C₁ * (y - x)

namespace DerivativeFluctuationData

variable {μ : Measure Ω} {φ : Ω → ℝ → ℝ} {φb φb' : ℝ → ℝ} {lam₀ C₀ C₁ : ℝ} {G : Set Ω}

/-- The derivative of a convex differentiable function increases. -/
theorem monotoneOn_deriv (h : DerivativeFluctuationData μ φ φb φb' lam₀ C₀ C₁ G) (ω : Ω) :
    MonotoneOn (derivWithin (φ ω) (Icc 0 lam₀)) (Icc 0 lam₀) :=
  (h.convex ω).monotoneOn_derivWithin (h.differentiable ω)

/-- The mean derivative `φb'` is bounded by `C₀`. -/
theorem abs_mean_deriv_le [IsProbabilityMeasure μ]
    (h : DerivativeFluctuationData μ φ φb φb' lam₀ C₀ C₁ G)
    {x : ℝ} (hx : x ∈ Icc 0 lam₀) : |φb' x| ≤ C₀ := by
  rw [h.deriv_eq_integral x hx]
  have := norm_integral_le_of_norm_le_const (μ := μ)
    (f := fun ω => derivWithin (φ ω) (Icc 0 lam₀) x) (C := C₀)
    (Filter.Eventually.of_forall fun ω => by simpa using h.abs_deriv_le ω x hx)
  simpa [Measure.real] using this

/-- The mean derivative `φb'` increases (an average of increasing functions). -/
theorem monotoneOn_mean [IsProbabilityMeasure μ]
    (h : DerivativeFluctuationData μ φ φb φb' lam₀ C₀ C₁ G) :
    MonotoneOn φb' (Icc 0 lam₀) := by
  intro x hx y hy hxy
  have hi : ∀ z ∈ Icc 0 lam₀,
      Integrable (fun ω => derivWithin (φ ω) (Icc 0 lam₀) z) μ := fun z hz =>
    Integrable.of_bound (h.measurable_deriv z hz) C₀
      (Filter.Eventually.of_forall fun ω => by simpa using h.abs_deriv_le ω z hz)
  rw [h.deriv_eq_integral x hx, h.deriv_eq_integral y hy]
  exact integral_mono (hi x hx) (hi y hy) fun ω => h.monotoneOn_deriv ω hx hy hxy

/-- **Lemma 4.5.2, explicit step.** In the setting of Talagrand's Lemma 4.5.2, for
`0 < t ≤ lam₀`,
`E|φ' 0 - φb' 0|^p ≤ 3^(p-1) ((C₁ t)^p + (E|φ 0 - φb 0|^p + E|φ t - φb t|^p) / t^p)
  + (2 C₀)^p P(Gᶜ)`. -/
theorem integral_abs_pow_sub_le [IsProbabilityMeasure μ]
    (h : DerivativeFluctuationData μ φ φb φb' lam₀ C₀ C₁ G) {t : ℝ} (ht : 0 < t)
    (htl : t ≤ lam₀) (hC₁ : 0 ≤ C₁) {p : ℕ} (hp : 1 ≤ p)
    (h₀ : Integrable (fun ω => |φ ω 0 - φb 0| ^ p) μ)
    (hT : Integrable (fun ω => |φ ω t - φb t| ^ p) μ) :
    ∫ ω, |derivWithin (φ ω) (Icc 0 lam₀) 0 - φb' 0| ^ p ∂μ ≤
      3 ^ (p - 1) * ((C₁ * t) ^ p + ((∫ ω, |φ ω 0 - φb 0| ^ p ∂μ) +
        ∫ ω, |φ ω t - φb t| ^ p ∂μ) / t ^ p) + (2 * (C₀)) ^ p * μ.real Gᶜ := by
  have hsub : Icc 0 t ⊆ Icc 0 lam₀ := Icc_subset_Icc_right htl
  have h0 : (0 : ℝ) ∈ Icc 0 lam₀ := ⟨le_rfl, ht.le.trans htl⟩
  refine integral_abs_pow_sub_deriv_le (φ' := fun ω x => derivWithin (φ ω) (Icc 0 lam₀) x)
    (φb' := φb') ht hC₁ hp ?_ ?_ ?_ ?_ ?_ h₀ hT
  · exact fun ω _ x hx => ((h.differentiable ω x (hsub hx)).hasDerivWithinAt).mono hsub
  · intro ω hω x hx
    refine _root_.abs_le.2 ⟨?_, ?_⟩
    · have := h.monotoneOn_deriv ω h0 (hsub hx) hx.1
      nlinarith [hx.1]
    · simpa using h.sub_le_on ω hω 0 h0 x (hsub hx) hx.1
  · exact fun x hx => (h.hasDerivWithinAt x (hsub hx)).mono hsub
  · intro x hx
    refine _root_.abs_le.2 ⟨?_, ?_⟩
    · have := h.monotoneOn_mean h0 (hsub hx) hx.1
      nlinarith [hx.1]
    · simpa using h.sub_le_mean 0 h0 x (hsub hx) hx.1
  · intro ω
    calc _ ≤ |derivWithin (φ ω) (Icc 0 lam₀) 0| + |φb' 0| := abs_sub _ _
      _ ≤ C₀ + C₀ := add_le_add (h.abs_deriv_le ω 0 h0) (h.abs_mean_deriv_le h0)
      _ = 2 * C₀ := by ring

/-- Lemma 4.5.2 if the moments of `φ - φb` vanish: the step tends to zero. -/
private theorem integral_abs_pow_sub_le_of_moment_eq_zero [IsProbabilityMeasure μ]
    (h : DerivativeFluctuationData μ φ φb φb' lam₀ C₀ C₁ G) (hlam : 0 < lam₀) (hC₁ : 0 ≤ C₁)
    {k : ℕ} (hk : 1 ≤ k) (hint : ∀ x ∈ Icc 0 lam₀, Integrable (fun ω => |φ ω x - φb x| ^ (2 * k)) μ)
    (hmom : ∀ x ∈ Icc 0 lam₀, ∫ ω, |φ ω x - φb x| ^ (2 * k) ∂μ ≤ 0) :
    ∫ ω, |derivWithin (φ ω) (Icc 0 lam₀) 0 - φb' 0| ^ (2 * k) ∂μ ≤
      (2 * C₀) ^ (2 * k) * μ.real Gᶜ := by
  have h0 : (0 : ℝ) ∈ Icc 0 lam₀ := ⟨le_rfl, hlam.le⟩
  have hbound : ∀ t ∈ Ioo (0 : ℝ) lam₀, ∫ ω, |derivWithin (φ ω) (Icc 0 lam₀) 0 - φb' 0| ^
      (2 * k) ∂μ ≤ 3 ^ (2 * k - 1) * (C₁ * t) ^ (2 * k) + (2 * C₀) ^ (2 * k) * μ.real Gᶜ := by
    intro t ht
    have hb := h.integral_abs_pow_sub_le ht.1 ht.2.le hC₁ (by omega : 1 ≤ 2 * k)
      (hint 0 h0) (hint t ⟨ht.1.le, ht.2.le⟩)
    have e0 := hmom 0 h0
    have et := hmom t ⟨ht.1.le, ht.2.le⟩
    have : ((∫ ω, |φ ω 0 - φb 0| ^ (2 * k) ∂μ) + ∫ ω, |φ ω t - φb t| ^ (2 * k) ∂μ) /
        t ^ (2 * k) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (pow_nonneg ht.1.le _)
    have h3 : (0 : ℝ) ≤ 3 ^ (2 * k - 1) := by positivity
    nlinarith
  have hlim : Filter.Tendsto (fun t : ℝ => 3 ^ (2 * k - 1) * (C₁ * t) ^ (2 * k) +
      (2 * C₀) ^ (2 * k) * μ.real Gᶜ) (nhdsWithin 0 (Ioi 0))
      (nhds ((2 * C₀) ^ (2 * k) * μ.real Gᶜ)) := by
    have hc : Continuous fun t : ℝ => 3 ^ (2 * k - 1) * (C₁ * t) ^ (2 * k) +
        (2 * C₀) ^ (2 * k) * μ.real Gᶜ := by fun_prop
    have := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    simpa [zero_pow (by omega : 2 * k ≠ 0)] using this
  exact ge_of_tendsto hlim (Filter.mem_of_superset (Ioo_mem_nhdsGT hlam) hbound)

/-- Lemma 4.5.2 with a positive bound `C₂` of the moments: the optimal step is
`t = (σ / C₁)^(1/2)` with `σ = C₂^(1/2)`. -/
private theorem integral_abs_pow_sub_le_of_moment_pos [IsProbabilityMeasure μ]
    (h : DerivativeFluctuationData μ φ φb φb' lam₀ C₀ C₁ G) (hlam : 0 < lam₀) (hC₁ : 0 ≤ C₁)
    {C₂ : ℝ} (hpos : 0 < C₂) {k : ℕ} (hk : 1 ≤ k)
    (hint : ∀ x ∈ Icc 0 lam₀, Integrable (fun ω => |φ ω x - φb x| ^ (2 * k)) μ)
    (hmom : ∀ x ∈ Icc 0 lam₀, ∫ ω, |φ ω x - φb x| ^ (2 * k) ∂μ ≤ C₂ ^ k)
    (hC₂ : C₂ ≤ lam₀ ^ 4 * C₁ ^ 2) :
    ∫ ω, |derivWithin (φ ω) (Icc 0 lam₀) 0 - φb' 0| ^ (2 * k) ∂μ ≤
      3 ^ (2 * k) * (C₁ * √C₂) ^ k + (2 * C₀) ^ (2 * k) * μ.real Gᶜ := by
  have h0 : (0 : ℝ) ∈ Icc 0 lam₀ := ⟨le_rfl, hlam.le⟩
  have hC₁pos : 0 < C₁ := by
    rcases hC₁.eq_or_lt with h1 | h1
    · subst h1; simp at hC₂; linarith
    · exact h1
  have hσ : 0 < √C₂ := Real.sqrt_pos.2 hpos
  set σ := √C₂ with hσdef
  set t := √(σ / C₁) with htdef
  have ht : 0 < t := Real.sqrt_pos.2 (div_pos hσ hC₁pos)
  have hσt : C₁ * t ^ 2 = σ := by
    rw [htdef, Real.sq_sqrt (div_pos hσ hC₁pos).le]; field_simp
  have htl : t ≤ lam₀ := by
    rw [htdef, Real.sqrt_le_iff]
    refine ⟨hlam.le, ?_⟩
    rw [div_le_iff₀ hC₁pos]
    have : σ ≤ lam₀ ^ 2 * C₁ := by
      calc σ = √C₂ := rfl
        _ ≤ √((lam₀ ^ 2 * C₁) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
        _ = lam₀ ^ 2 * C₁ := Real.sqrt_sq (by positivity)
    nlinarith
  have hσ2 : σ ^ (2 * k) = C₂ ^ k := by
    rw [pow_mul, hσdef, Real.sq_sqrt hpos.le]
  have hb := h.integral_abs_pow_sub_le ht htl hC₁ (by omega : 1 ≤ 2 * k)
    (hint 0 h0) (hint t ⟨ht.le, htl⟩)
  have := three_pow_mul_le_of_optimal_step (E₀ := ∫ ω, |φ ω 0 - φb 0| ^ (2 * k) ∂μ)
    (Et := ∫ ω, |φ ω t - φb t| ^ (2 * k) ∂μ) ht hk hσt (by rw [hσ2]; exact hmom 0 h0)
    (by rw [hσ2]; exact hmom t ⟨ht.le, htl⟩)
  linarith

/-- **Talagrand's Lemma 4.5.2.** Let `φ` be a random convex function on `[0, lam₀]` satisfying the
conditions (4.135)–(4.137) (`DerivativeFluctuationData`, with `P(Gᶜ) ≤ δ`) and, for every
`x ∈ [0, lam₀]`, `E (φ x - φb x)^(2k) ≤ C₂^k` (4.138). If `C₂ ≤ lam₀⁴ C₁²`, then
`E (φ' 0 - φb' 0)^(2k) ≤ 3^(2k) (C₁ C₂^(1/2))^k + (2 C₀)^(2k) δ`
(the book's (4.139) with `L^k` replaced by explicit constants). -/
theorem integral_pow_sub_le [IsProbabilityMeasure μ]
    (h : DerivativeFluctuationData μ φ φb φb' lam₀ C₀ C₁ G) (hlam : 0 < lam₀) (hC₁ : 0 ≤ C₁)
    {C₂ δ : ℝ} (hC₂₀ : 0 ≤ C₂) {k : ℕ} (hk : 1 ≤ k) (hδ : μ.real Gᶜ ≤ δ)
    (hint : ∀ x ∈ Icc 0 lam₀, Integrable (fun ω => (φ ω x - φb x) ^ (2 * k)) μ)
    (hmom : ∀ x ∈ Icc 0 lam₀, ∫ ω, (φ ω x - φb x) ^ (2 * k) ∂μ ≤ C₂ ^ k)
    (hC₂ : C₂ ≤ lam₀ ^ 4 * C₁ ^ 2) :
    ∫ ω, (derivWithin (φ ω) (Icc 0 lam₀) 0 - φb' 0) ^ (2 * k) ∂μ ≤
      3 ^ (2 * k) * (C₁ * √C₂) ^ k + (2 * C₀) ^ (2 * k) * δ := by
  have heven : Even (2 * k) := ⟨k, two_mul k⟩
  have hint' : ∀ x ∈ Icc 0 lam₀,
      Integrable (fun ω => |φ ω x - φb x| ^ (2 * k)) μ := fun x hx => by
    simpa [heven.pow_abs] using hint x hx
  have hmom' : ∀ x ∈ Icc 0 lam₀, ∫ ω, |φ ω x - φb x| ^ (2 * k) ∂μ ≤ C₂ ^ k := fun x hx => by
    simpa [heven.pow_abs] using hmom x hx
  have hGδ : (2 * C₀) ^ (2 * k) * μ.real Gᶜ ≤ (2 * C₀) ^ (2 * k) * δ :=
    mul_le_mul_of_nonneg_left hδ (heven.pow_nonneg _)
  have hL : ∫ ω, (derivWithin (φ ω) (Icc 0 lam₀) 0 - φb' 0) ^ (2 * k) ∂μ =
      ∫ ω, |derivWithin (φ ω) (Icc 0 lam₀) 0 - φb' 0| ^ (2 * k) ∂μ := by
    congr 1; funext ω; exact (heven.pow_abs _).symm
  rw [hL]
  rcases hC₂₀.eq_or_lt with hz | hpos
  · subst hz
    refine (h.integral_abs_pow_sub_le_of_moment_eq_zero hlam hC₁ hk hint' fun x hx =>
      (hmom' x hx).trans_eq (zero_pow (by omega))).trans (hGδ.trans (le_add_of_nonneg_left ?_))
    positivity
  · exact (h.integral_abs_pow_sub_le_of_moment_pos hlam hC₁ hpos hk hint' hmom' hC₂).trans
      (add_le_add le_rfl hGδ)

/-- The bound `|φ' 0 - φb' 0| ≤ 2 C₀` for the moments of the derivative. -/
theorem integral_pow_sub_le_four_mul_sq [IsProbabilityMeasure μ]
    (h : DerivativeFluctuationData μ φ φb φb' lam₀ C₀ C₁ G) (hlam : 0 < lam₀) (k : ℕ) :
    ∫ ω, (derivWithin (φ ω) (Icc 0 lam₀) 0 - φb' 0) ^ (2 * k) ∂μ ≤ (4 * C₀ ^ 2) ^ k := by
  have h0 : (0 : ℝ) ∈ Icc 0 lam₀ := ⟨le_rfl, hlam.le⟩
  have hpt : ∀ ω, ‖(derivWithin (φ ω) (Icc 0 lam₀) 0 - φb' 0) ^ (2 * k)‖ ≤ (4 * C₀ ^ 2) ^ k :=
    fun ω => by
      rw [Real.norm_eq_abs, abs_pow, pow_mul]
      refine pow_le_pow_left₀ (sq_nonneg _) ?_ k
      have := (abs_sub _ _).trans (add_le_add (h.abs_deriv_le ω 0 h0) (h.abs_mean_deriv_le h0))
      calc _ ≤ (C₀ + C₀) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) this 2
        _ = 4 * C₀ ^ 2 := by ring
  have hI := norm_integral_le_of_norm_le_const (μ := μ) (Filter.Eventually.of_forall hpt)
  rw [probReal_univ, mul_one, Real.norm_eq_abs] at hI
  exact (le_abs_self _).trans hI

/-- **Lemma 4.5.2 in the form `(K k / N) ^ (k / 2)`, for every `k ≥ 1`** (the argument of
Talagrand's Corollary 4.5.3). If the moments of `φ - φb` are at most `(c k / N) ^ k` and the
bad event has probability at most `D exp (-N / D)` with `D ≥ 1`, then
`E (φ' 0 - φb' 0) ^ (2 k) ≤ √(K k / N) ^ k` with `K` depending only on `c, C₀, C₁, λ₀, D`. When
`c k / N ≤ λ₀⁴ C₁²` this is `integral_pow_sub_le`, the bad-event term being absorbed by
`Real.exp_neg_le_sqrt_natCast_div_pow`; otherwise `|φ' 0 - φb' 0| ≤ 2 C₀` suffices. -/
theorem integral_pow_sub_le_sqrt_pow [IsProbabilityMeasure μ]
    (h : DerivativeFluctuationData μ φ φb φb' lam₀ C₀ C₁ G) (hlam : 0 < lam₀) (hC₁ : 0 < C₁)
    {c D N : ℝ} (hc : 0 ≤ c) (hD : 1 ≤ D) (hN : 0 < N)
    (hδ : μ.real Gᶜ ≤ D * Real.exp (-(N / D))) {k : ℕ} (hk : 1 ≤ k)
    (hint : ∀ x ∈ Icc 0 lam₀, Integrable (fun ω => (φ ω x - φb x) ^ (2 * k)) μ)
    (hmom : ∀ x ∈ Icc 0 lam₀, ∫ ω, (φ ω x - φb x) ^ (2 * k) ∂μ ≤ (c * k / N) ^ k) :
    ∫ ω, (derivWithin (φ ω) (Icc 0 lam₀) 0 - φb' 0) ^ (2 * k) ∂μ ≤
      √((2 * (81 * C₁ ^ 2 * c + 16 * C₀ ^ 4 * D ^ 3) + 16 * C₀ ^ 4 * c / (lam₀ ^ 4 * C₁ ^ 2)) *
        k / N) ^ k := by
  set K := 2 * (81 * C₁ ^ 2 * c + 16 * C₀ ^ 4 * D ^ 3) + 16 * C₀ ^ 4 * c / (lam₀ ^ 4 * C₁ ^ 2)
    with hK
  rcases le_or_gt (c * k / N) (lam₀ ^ 4 * C₁ ^ 2) with hC₂ | hC₂
  · have hb := h.integral_pow_sub_le hlam hC₁.le (C₂ := c * k / N) (by positivity) hk hδ hint hmom
      hC₂
    refine hb.trans ?_
    -- the main term
    have h1 : 3 ^ (2 * k) * (C₁ * √(c * k / N)) ^ k = √(81 * C₁ ^ 2 * c * k / N) ^ k := by
      rw [pow_mul, ← mul_pow]
      congr 1
      rw [show 81 * C₁ ^ 2 * c * k / N = (9 * C₁) ^ 2 * (c * k / N) by ring,
        Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
      ring
    -- the bad event
    have h2 : (2 * C₀) ^ (2 * k) * (D * Real.exp (-(N / D))) ≤
        √(16 * C₀ ^ 4 * D ^ 3 * k / N) ^ k := by
      have := Real.sq_pow_mul_exp_neg_le_sqrt_pow (2 * C₀) hD hN hk
      rwa [← pow_mul, show (2 * C₀) ^ 4 = 16 * C₀ ^ 4 by ring] at this
    rw [h1]
    refine (add_le_add le_rfl h2).trans ((pow_add_pow_le (Real.sqrt_nonneg _)
      (Real.sqrt_nonneg _) (by omega)).trans ?_)
    gcongr
    rw [Real.le_sqrt (by positivity) (by positivity)]
    have e1 := Real.sq_sqrt (show 0 ≤ 81 * C₁ ^ 2 * c * k / N by positivity)
    have e2 := Real.sq_sqrt (show 0 ≤ 16 * C₀ ^ 4 * D ^ 3 * k / N by positivity)
    have hlin : (2 * (81 * C₁ ^ 2 * c + 16 * C₀ ^ 4 * D ^ 3)) * k / N ≤ K * k / N := by
      gcongr; rw [hK]; linarith [show 0 ≤ 16 * C₀ ^ 4 * c / (lam₀ ^ 4 * C₁ ^ 2) by positivity]
    refine le_trans ?_ hlin
    rw [show 2 * (81 * C₁ ^ 2 * c + 16 * C₀ ^ 4 * D ^ 3) * k / N =
      2 * (81 * C₁ ^ 2 * c * k / N + 16 * C₀ ^ 4 * D ^ 3 * k / N) by ring]
    nlinarith [sq_nonneg (√(81 * C₁ ^ 2 * c * k / N) - √(16 * C₀ ^ 4 * D ^ 3 * k / N))]
  · -- large `k`: the deterministic bound `|φ' 0 - φb' 0| ≤ 2 C₀`
    refine (h.integral_pow_sub_le_four_mul_sq hlam k).trans ?_
    have hr : 1 ≤ c * k / N / (lam₀ ^ 4 * C₁ ^ 2) := by
      rw [le_div_iff₀ (by positivity)]; linarith
    calc (4 * C₀ ^ 2) ^ k = √(16 * C₀ ^ 4 * 1) ^ k := by
          congr 1
          rw [mul_one, show 16 * C₀ ^ 4 = (4 * C₀ ^ 2) ^ 2 by ring, Real.sqrt_sq (by positivity)]
      _ ≤ √(16 * C₀ ^ 4 * (c * k / N / (lam₀ ^ 4 * C₁ ^ 2))) ^ k := by gcongr
      _ ≤ √(K * k / N) ^ k := by
          gcongr
          rw [show 16 * C₀ ^ 4 * (c * k / N / (lam₀ ^ 4 * C₁ ^ 2)) =
            16 * C₀ ^ 4 * c / (lam₀ ^ 4 * C₁ ^ 2) * k / N by field_simp]
          gcongr
          rw [hK]; linarith [show 0 ≤ 2 * (81 * C₁ ^ 2 * c + 16 * C₀ ^ 4 * D ^ 3) by positivity]

end DerivativeFluctuationData

end Convex

end ProbabilityTheory
