/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Analysis.InnerProductSpace.QuadraticFormBound
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.QuadraticTilt
public import LeanMachineLearning.ForMathlib.Probability.Moments.LogConcave.Concentration
public import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.AveragedOverlaps
public import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.GaussianConvolution
public import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.LocalConcavityRegimes

/-!
# Curvature-to-concentration consumers for Hopfield overlaps

This module connects the Section 4.2 concavity theorems (`Theorem 4.2.2` for `β > 1` and
`Theorem 4.2.4` for `0 < β < 1`) to Talagrand's Section 3.1 Maurey moment inequality
(`MeasureTheory.integral_sub_integral_pow_le_of_lipschitz`) for the overlap-control tilts of
Section 4.5 and Exercise 4.1.3.

* `SpinGlasses.abs_norm_sq_linear_sub_le`: `|‖T x‖² - ‖T y‖²| ≤ (‖x‖ + ‖y‖) ‖x - y‖` for any
  linear contraction `T`.
* `SpinGlasses.integrable_exp_sum_log_cosh_add_linear_norm_sq`: integrability on the whole space
  when the quadratic tilt is dominated by `-a / 2 * ‖z‖²`.
* `SpinGlasses.concaveOn_sum_log_cosh_add_norm_sq_tilted_of_le`: adding a contractive quadratic
  tilt and a linear tilt preserves strong concavity with half margin (`(4.128)`).
* `SpinGlasses.concaveOn_sum_log_cosh_map`: strong concavity passes to the images of the rows under
  a linear contraction.
* `SpinGlasses.exists_const_not_concaveOn_closedBall_sqrt_le`: restricting Theorem 4.2.2 from the
  radius `m / (L (1 + log β))` in `(4.35)` to `m / (L √β)` in `(4.125)`.
* `SpinGlasses.exists_const_measureReal_not_maurey_closedBall_sqrt_le`: the Section 4.5 `(4.129)`
  Maurey moment bound on the tilted measure over the `(4.125)` ball.
* `SpinGlasses.sum_filter_ne_sq_le_norm_sq`, `SpinGlasses.abs_sum_filter_ne_sq_sub_le_of_norm_le`:
  `U_{1,1} ≤ ‖z‖²`, and `U_{1,1}` is `2 R`-Lipschitz on the ball of radius `R`.
* `SpinGlasses.measureReal_not_maurey_univ_le_of_beta_lt_one`: the Exercise 4.1.3 global
  concavity and Maurey moment bound on `Set.univ` for `0 < β < 1`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Metric Set
open scoped RealInnerProductSpace

namespace SpinGlasses

/-- An additive contraction `T` (`‖T z‖ ≤ ‖z‖`; for instance a linear map `E →ₗ[ℝ] F`) satisfies
`|‖T x‖² - ‖T y‖²| ≤ (‖x‖ + ‖y‖) ‖x - y‖`. Only additivity of `T` is used. -/
theorem abs_norm_sq_linear_sub_le {E F 𝓕 : Type*} [SeminormedAddCommGroup E]
    [SeminormedAddCommGroup F] [FunLike 𝓕 E F] [AddMonoidHomClass 𝓕 E F] (T : 𝓕)
    (hT : ∀ z : E, ‖T z‖ ≤ ‖z‖) (x y : E) :
    |‖T x‖ ^ 2 - ‖T y‖ ^ 2| ≤ (‖x‖ + ‖y‖) * ‖x - y‖ := by
  have h1 : |‖T x‖ - ‖T y‖| ≤ ‖x - y‖ := by
    calc |‖T x‖ - ‖T y‖| ≤ ‖T x - T y‖ := abs_norm_sub_norm_le _ _
      _ = ‖T (x - y)‖ := by rw [map_sub]
      _ ≤ ‖x - y‖ := hT (x - y)
  have h2 : 0 ≤ ‖T x‖ + ‖T y‖ := by positivity
  calc |‖T x‖ ^ 2 - ‖T y‖ ^ 2|
      = |(‖T x‖ - ‖T y‖) * (‖T x‖ + ‖T y‖)| := by ring_nf
    _ = |‖T x‖ - ‖T y‖| * (‖T x‖ + ‖T y‖) := by rw [abs_mul, abs_of_nonneg h2]
    _ ≤ ‖x - y‖ * (‖x‖ + ‖y‖) := mul_le_mul h1 (add_le_add (hT x) (hT y)) h2 (norm_nonneg _)
    _ = (‖x‖ + ‖y‖) * ‖x - y‖ := mul_comm _ _

private theorem continuous_hopfield_tilted_exponent {ι E F : Type*} [Fintype ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (η : ι → E) (β : ℝ) (h : ι → ℝ) (T : E →ₗ[ℝ] F) (hT : ∀ z : E, ‖T z‖ ≤ ‖z‖)
    (u : E) (a t : ℝ) :
    Continuous fun z : E => ∑ i, Real.log (Real.cosh (β * ⟪η i, z⟫ + h i)) -
      a / 2 * ‖z‖ ^ 2 + t * ‖T z‖ ^ 2 + ⟪u, z⟫ := by
  have hTc : Continuous T := AddMonoidHomClass.continuous_of_bound T 1 fun z => by simpa using hT z
  fun_prop

/-- **Global integrability of the tilted Hopfield density** when the quadratic tilt `t ‖T z‖²` has
`max t 0 < a / 2` (`0 ≤ t < a / 2` in applications). -/
theorem integrable_exp_sum_log_cosh_add_linear_norm_sq {ι E F : Type*} [Fintype ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F] {μ₀ : Measure E}
    [μ₀.IsAddHaarMeasure] (η : ι → E) (β : ℝ) (h : ι → ℝ) (T : E →ₗ[ℝ] F)
    (hT : ∀ z : E, ‖T z‖ ≤ ‖z‖) (u : E) {a t : ℝ} (ht : max t 0 < a / 2) :
    Integrable (fun z : E => Real.exp (∑ i, Real.log (Real.cosh (β * ⟪η i, z⟫ + h i)) -
        a / 2 * ‖z‖ ^ 2 + t * ‖T z‖ ^ 2 + ⟪u, z⟫)) μ₀ := by
  set κ : ℝ := a / 2 - max t 0 with hκdef
  have hκ : 0 < κ := sub_pos.2 ht
  set B : ℝ := (∑ i, |β| * ‖η i‖) + ‖u‖ with hBdef
  set C : ℝ := ∑ i, |h i| with hCdef
  have hbase : Integrable (fun z : E =>
      Real.exp C * ((1 + ‖z‖) ^ 0 * Real.exp (B * ‖z‖ - κ * ‖z‖ ^ 2))) μ₀ :=
    (integrable_one_add_norm_pow_mul_exp (μ := μ₀) hκ B 0).const_mul _
  refine hbase.mono' (Real.continuous_exp.comp
      (continuous_hopfield_tilted_exponent η β h T hT u a t)).aestronglyMeasurable
    (ae_of_all _ fun z => ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, pow_zero, one_mul, ← Real.exp_add,
    Real.exp_le_exp]
  have hsum : ∑ i, Real.log (Real.cosh (β * ⟪η i, z⟫ + h i)) ≤
      (∑ i, |β| * ‖η i‖) * ‖z‖ + C := by
    calc ∑ i, Real.log (Real.cosh (β * ⟪η i, z⟫ + h i))
        ≤ ∑ i, |β * ⟪η i, z⟫ + h i| := Finset.sum_le_sum fun i _ => Real.log_cosh_le_abs _
      _ ≤ ∑ i, (|β| * ‖η i‖ * ‖z‖ + |h i|) := Finset.sum_le_sum fun i _ => by
          calc |β * ⟪η i, z⟫ + h i| ≤ |β * ⟪η i, z⟫| + |h i| := abs_add_le _ _
            _ = |β| * |⟪η i, z⟫| + |h i| := by rw [abs_mul]
            _ ≤ |β| * (‖η i‖ * ‖z‖) + |h i| := by gcongr; exact abs_real_inner_le_norm _ _
            _ = |β| * ‖η i‖ * ‖z‖ + |h i| := by ring
      _ = (∑ i, |β| * ‖η i‖) * ‖z‖ + C := by
          rw [Finset.sum_add_distrib, ← Finset.sum_mul, hCdef]
  have hu : ⟪u, z⟫ ≤ ‖u‖ * ‖z‖ := real_inner_le_norm _ _
  have htT : t * ‖T z‖ ^ 2 ≤ max t 0 * ‖z‖ ^ 2 := by
    have htz : ‖T z‖ ^ 2 ≤ ‖z‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hT z) 2
    exact (mul_le_mul_of_nonneg_right (le_max_left t 0) (sq_nonneg _)).trans
      (mul_le_mul_of_nonneg_left htz (le_max_right t 0))
  rw [hBdef, hκdef]
  linarith

/-- **Local integrability on any bounded subset** for a finite-dimensional Haar measure. -/
theorem integrableOn_exp_sum_log_cosh_add_linear_norm_sq_of_subset_closedBall {ι E F : Type*}
    [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {μ₀ : Measure E} [μ₀.IsAddHaarMeasure] (η : ι → E) (β : ℝ) (h : ι → ℝ) (T : E →ₗ[ℝ] F)
    (hT : ∀ z : E, ‖T z‖ ≤ ‖z‖) (u : E) (a t : ℝ) {C : Set E} {c : E} {R : ℝ}
    (hCR : C ⊆ closedBall c R) :
    IntegrableOn (fun z : E => Real.exp (∑ i, Real.log (Real.cosh (β * ⟪η i, z⟫ + h i)) -
        a / 2 * ‖z‖ ^ 2 + t * ‖T z‖ ^ 2 + ⟪u, z⟫)) C μ₀ :=
  ((Real.continuous_exp.comp (continuous_hopfield_tilted_exponent η β h T hT u a t)).continuousOn
    |>.integrableOn_compact (isCompact_closedBall c R)).mono_set hCR

/-- **Tilted concavity stability `(4.128)`.** Adding a contractive quadratic term `t ‖T z‖²`
(`0 ≤ t ≤ δ`) and a linear term `⟪u, z⟫` to a strongly concave Hopfield log-weight keeps
concavity with margin `κ - δ`. -/
theorem concaveOn_sum_log_cosh_add_norm_sq_tilted_of_le {ι E F : Type*} [Fintype ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {C : Set E} (η : ι → E) (h : ι → ℝ) (T : E →ₗ[ℝ] F) (hT : ∀ z : E, ‖T z‖ ≤ ‖z‖)
    (u : E) {β a κ t δ : ℝ} (ht : 0 ≤ t) (htδ : t ≤ δ)
    (hconc : ConcaveOn ℝ C fun z : E =>
      ∑ i, Real.log (Real.cosh (β * ⟪η i, z⟫ + h i)) - a / 2 * ‖z‖ ^ 2 + κ * ‖z‖ ^ 2) :
    ConcaveOn ℝ C fun z : E =>
      (∑ i, Real.log (Real.cosh (β * ⟪η i, z⟫ + h i)) - a / 2 * ‖z‖ ^ 2 +
        t * ‖T z‖ ^ 2 + ⟪u, z⟫) + (κ - δ) * ‖z‖ ^ 2 := by
  have h1 := hconc.add_mul_norm_sq_linear_contractive T hT (ht.trans htδ) htδ
  have hlin : ConcaveOn ℝ C fun z : E => ⟪u, z⟫ :=
    ⟨hconc.1, fun x _ y _ p q _ _ _ => by
      simp only [inner_add_right, inner_smul_right, smul_eq_mul, le_refl]⟩
  have h2 := h1.add hlin
  convert h2 using 2 with z
  simp only [Pi.add_apply]
  ring

/-- **Strong concavity for the images of the rows under a contraction.** Let `A` be a linear
contraction whose adjoint maps the convex set `C'` into `C`. If the exponent for the rows `η i` plus
`κ ‖z‖²` is concave on `C`, with `κ ≤ a / 2`, then the exponent for the rows `A (η i)` plus
`κ ‖z‖²` is concave on `C'`. -/
theorem concaveOn_sum_log_cosh_map {ι E F : Type*} [Fintype ι] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [CompleteSpace F] {A : E →L[ℝ] F} (hA : ‖A‖ ≤ 1) {C : Set E} {C' : Set F}
    (hC' : Convex ℝ C') (hmaps : MapsTo A.adjoint C' C) (η : ι → E) (h : ι → ℝ) {β a κ : ℝ}
    (hκ : κ ≤ a / 2) (hconc : ConcaveOn ℝ C fun z : E =>
      ∑ i, Real.log (Real.cosh (β * ⟪η i, z⟫ + h i)) - a / 2 * ‖z‖ ^ 2 + κ * ‖z‖ ^ 2) :
    ConcaveOn ℝ C' fun z : F =>
      ∑ i, Real.log (Real.cosh (β * ⟪A (η i), z⟫ + h i)) - a / 2 * ‖z‖ ^ 2 + κ * ‖z‖ ^ 2 := by
  have h1 := ConcaveOn.comp_linear_contractive_sub_mul_norm_sq
    (g := fun z => ∑ i, Real.log (Real.cosh (β * ⟪η i, z⟫ + h i))) (t := a / 2 - κ)
    (by convert hconc using 2 with z; ring) (sub_nonneg.2 hκ) A.adjoint.toLinearMap
    (ContinuousLinearMap.norm_adjoint_apply_le_of_opNorm_le_one hA) hC' hmaps
  convert h1 using 2 with z
  simp only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.adjoint_inner_right]
  ring

/-- **Section 4.5 / (4.129) moment bound from tilted strong concavity on a convex set `C`.**
Applies `ConcaveOn.integral_sub_integral_pow_le_of_lipschitz` (`(3.17)`) to any convex measurable
set `C` with `μ₀ C ≠ 0` and integrable tilted density. -/
theorem integral_sub_integral_pow_le_tilted_of_concaveOn {ι E F : Type*} [Fintype ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F] {μ₀ : Measure E}
    [μ₀.IsAddHaarMeasure] {C : Set E} (hCm : MeasurableSet C) (hC0 : μ₀ C ≠ 0)
    (η : ι → E) (h : ι → ℝ) (T : E →ₗ[ℝ] F) (hT : ∀ z : E, ‖T z‖ ≤ ‖z‖) (u : E)
    {β a κ t δ : ℝ} (ht : 0 ≤ t) (htδ : t ≤ δ) (hδκ : δ < κ)
    (hconc : ConcaveOn ℝ C fun z : E =>
      ∑ i, Real.log (Real.cosh (β * ⟪η i, z⟫ + h i)) - a / 2 * ‖z‖ ^ 2 + κ * ‖z‖ ^ 2)
    (hint : IntegrableOn (fun z : E => Real.exp
      (∑ i, Real.log (Real.cosh (β * ⟪η i, z⟫ + h i)) - a / 2 * ‖z‖ ^ 2 +
        t * ‖T z‖ ^ 2 + ⟪u, z⟫)) C μ₀)
    {f : E → ℝ} {A : ℝ} (hA : 0 ≤ A) (hlip : ∀ x ∈ C, ∀ y ∈ C, |f x - f y| ≤ A * ‖x - y‖)
    (k : ℕ) :
    Integrable (fun x => (f x - ∫ y, f y ∂(μ₀.restrict C).tilted fun z =>
        ∑ i, Real.log (Real.cosh (β * ⟪η i, z⟫ + h i)) - a / 2 * ‖z‖ ^ 2 +
          t * ‖T z‖ ^ 2 + ⟪u, z⟫) ^ (2 * k))
      ((μ₀.restrict C).tilted fun z =>
        ∑ i, Real.log (Real.cosh (β * ⟪η i, z⟫ + h i)) - a / 2 * ‖z‖ ^ 2 +
          t * ‖T z‖ ^ 2 + ⟪u, z⟫) ∧
    ∫ x, (f x - ∫ y, f y ∂(μ₀.restrict C).tilted fun z =>
        ∑ i, Real.log (Real.cosh (β * ⟪η i, z⟫ + h i)) - a / 2 * ‖z‖ ^ 2 +
          t * ‖T z‖ ^ 2 + ⟪u, z⟫) ^ (2 * k)
      ∂((μ₀.restrict C).tilted fun z =>
        ∑ i, Real.log (Real.cosh (β * ⟪η i, z⟫ + h i)) - a / 2 * ‖z‖ ^ 2 +
          t * ‖T z‖ ^ 2 + ⟪u, z⟫) ≤ 4 * (8 * k * A ^ 2 / (κ - δ)) ^ k :=
  (concaveOn_sum_log_cosh_add_norm_sq_tilted_of_le η h T hT u ht htδ
    hconc).integral_sub_integral_pow_le_of_lipschitz hCm hC0
    hint (sub_pos.2 hδκ) hA hlip k

private theorem one_add_log_le_two_mul_sqrt {β : ℝ} (hβ : 0 < β) :
    1 + Real.log β ≤ 2 * Real.sqrt β := by
  have hs : 0 < Real.sqrt β := Real.sqrt_pos.2 hβ
  have hlog : Real.log β = 2 * Real.log (Real.sqrt β) := by
    calc Real.log β = Real.log (Real.sqrt β ^ 2) := by rw [Real.sq_sqrt hβ.le]
      _ = 2 * Real.log (Real.sqrt β) := by rw [Real.log_pow]; norm_num
  have h1 := Real.log_le_sub_one_of_pos hs
  linarith

universe u v w

/-- **Theorem 4.2.2 restricted to the Section 4.5 ball `(4.125)`** (`closedBall (m e_{k₀})
(m / (L √β))`), using `1 + log β ≤ 2 √β`. -/
theorem exists_const_not_concaveOn_closedBall_sqrt_le : ∃ L : ℝ, 1 ≤ L ∧ ∀ β : ℝ, 1 < β →
    ∃ κ' : ℝ, 0 < κ' ∧ ∀ h m : ℝ, 0 ≤ h → 0 < m → Real.tanh (β * m + h) = m →
    ∃ K : ℝ, 0 < K ∧ ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (ι : Type v) (κ : Type w) [Fintype ι] [Fintype κ] [DecidableEq κ] (k₀ : κ)
      (ζ : ι × κ → Ω → ℤˣ), (∀ i ω, ζ (i, k₀) ω = 1) →
      iIndepFun (fun (q : {p : ι × κ // p.2 ≠ k₀}) => ζ q.val) P →
      (∀ q : {p : ι × κ // p.2 ≠ k₀}, HasLaw (ζ q.val) (uniformOn (Set.univ : Set ℤˣ)) P) →
      (Fintype.card κ : ℝ) ≤ m ^ 4 / (L * β) * Fintype.card ι →
      P.real {ω | ¬ ConcaveOn ℝ
          (Metric.closedBall (m • EuclideanSpace.single k₀ (1 : ℝ)) (m / (L * Real.sqrt β)))
          fun z : EuclideanSpace ℝ κ =>
            ∑ i, Real.log (Real.cosh (β * ⟪(WithLp.toLp 2 fun k => ((ζ (i, k) ω : ℤ) : ℝ) :
                EuclideanSpace ℝ κ), z⟫ + h)) - β * Fintype.card ι / 2 * ‖z‖ ^ 2 +
              κ' * Fintype.card ι * ‖z‖ ^ 2} ≤ K * Real.exp (-((Fintype.card ι : ℝ) / K)) := by
  obtain ⟨L, hL0, hThm⟩ := exists_const_not_concaveOn_closedBall_le
  refine ⟨max 2 (2 * L), le_max_of_le_left one_le_two, fun β hβ => ?_⟩
  obtain ⟨κ', hκ', hrest⟩ := hThm β hβ
  refine ⟨κ', hκ', fun h m hh hm hroot => ?_⟩
  obtain ⟨K, hK0, hprob⟩ := hrest h m hh hm hroot
  refine ⟨K, hK0, fun Ω _ P _ ι κ _ _ _ k₀ ζ hpiv hind hlaw hload => ?_⟩
  set L' : ℝ := max 2 (2 * L) with hL'def
  have h2L : 2 * L ≤ L' := le_max_right _ _
  have hLL' : L ≤ L' := by linarith
  have hβ0 : 0 < β := zero_lt_one.trans hβ
  have hlog0 : 0 ≤ Real.log β := Real.log_nonneg hβ.le
  have hr : m / (L' * Real.sqrt β) ≤ m / (L * (1 + Real.log β)) := by
    refine div_le_div_of_nonneg_left hm.le (by positivity) ?_
    calc L * (1 + Real.log β) ≤ L * (2 * Real.sqrt β) :=
          mul_le_mul_of_nonneg_left (one_add_log_le_two_mul_sqrt hβ0) hL0.le
      _ = 2 * L * Real.sqrt β := by ring
      _ ≤ L' * Real.sqrt β := mul_le_mul_of_nonneg_right h2L (Real.sqrt_nonneg _)
  have hload' : (Fintype.card κ : ℝ) ≤ m ^ 4 / (L * β) * Fintype.card ι := by
    refine hload.trans ?_
    gcongr
  exact (measureReal_not_concaveOn_mono (convex_closedBall _ _)
    (Metric.closedBall_subset_closedBall hr) _).trans
    (hprob Ω P ι κ k₀ ζ hpiv hind hlaw hload')

/-- Projection of `EuclideanSpace ℝ κ` onto the coordinates `k ≠ k₀`, whose squared norm is
`U_{1,1}(z) = ∑ k ≠ k₀, z k ^ 2`. -/
def offPivotProj {κ : Type*} [DecidableEq κ] (k₀ : κ) :
    EuclideanSpace ℝ κ →ₗ[ℝ] EuclideanSpace ℝ κ where
  toFun z := WithLp.toLp 2 fun k => if k = k₀ then 0 else z k
  map_add' x y := by
    apply WithLp.ofLp_injective
    funext k
    by_cases hk : k = k₀ <;> simp [hk]
  map_smul' c x := by
    apply WithLp.ofLp_injective
    funext k
    by_cases hk : k = k₀ <;> simp [hk]

/-- The coordinates of the projection. -/
@[simp]
theorem offPivotProj_apply {κ : Type*} [DecidableEq κ] (k₀ : κ) (z : EuclideanSpace ℝ κ) (k : κ) :
    offPivotProj k₀ z k = if k = k₀ then 0 else z k := rfl

/-- The inner product of two projections is the overlap `U_{1,2}`. -/
theorem inner_offPivotProj_eq {κ : Type*} [Fintype κ] [DecidableEq κ] (k₀ : κ)
    (y z : EuclideanSpace ℝ κ) :
    ⟪offPivotProj k₀ y, offPivotProj k₀ z⟫ = ∑ k ∈ Finset.univ.filter (· ≠ k₀), y k * z k := by
  rw [PiLp.inner_apply, Finset.sum_filter]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases hk : k = k₀ <;> simp [hk, mul_comm]

/-- The projection does not increase the norm. -/
theorem norm_offPivotProj_le {κ : Type*} [Fintype κ] [DecidableEq κ] (k₀ : κ)
    (z : EuclideanSpace ℝ κ) : ‖offPivotProj k₀ z‖ ≤ ‖z‖ := by
  have hsq : ‖offPivotProj k₀ z‖ ^ 2 ≤ ‖z‖ ^ 2 := by
    simp only [offPivotProj, EuclideanSpace.norm_sq_eq, LinearMap.coe_mk, AddHom.coe_mk,
      Real.norm_eq_abs, sq_abs]
    refine Finset.sum_le_sum fun k _ => ?_
    by_cases hk : k = k₀ <;> simp [hk, sq_nonneg]
  exact le_of_sq_le_sq hsq (norm_nonneg z)

/-- The squared norm of the projection is `U_{1,1}`. -/
theorem norm_sq_offPivotProj_eq {κ : Type*} [Fintype κ] [DecidableEq κ] (k₀ : κ)
    (z : EuclideanSpace ℝ κ) :
    ‖offPivotProj k₀ z‖ ^ 2 = ∑ k ∈ Finset.univ.filter (· ≠ k₀), z k ^ 2 := by
  simp only [offPivotProj, EuclideanSpace.norm_sq_eq, LinearMap.coe_mk, AddHom.coe_mk,
    Real.norm_eq_abs, sq_abs]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k => k ≠ k₀)]
  have h0 : ∑ k ∈ Finset.univ.filter (fun k => ¬ k ≠ k₀),
      (if k = k₀ then (0 : ℝ) else z k) ^ 2 = 0 :=
    Finset.sum_eq_zero fun k hk => by
      have : k = k₀ := of_not_not (Finset.mem_filter.1 hk).2
      simp [this]
  rw [h0, add_zero]
  refine Finset.sum_congr rfl fun k hk => by simp [(Finset.mem_filter.1 hk).2]

/-- **Section 4.5 curvature and Maurey moment consumer of Theorem 4.2.2
`(4.125), (4.128)--(4.129)`.**
For `β > 1` and `M ≤ m⁴ N / (L β)` (`N > 0`), with overwhelming probability `1 - K exp (-N / K)`,
on the `(4.125)` ball `B = closedBall (m e_{k₀}) (m / (L √β))`, every tilt
`ψ z + λ N ∑_{k ≠ k₀} z_k² + ⟪u, z⟫` with `0 ≤ λ ≤ κ' / 2` and any `u` satisfies the `(4.129)`
`2 k`-moment bound
`∫ (f - ∫ f) ^ (2 k) ≤ 4 (16 k A² / (κ' N)) ^ k` for all `A`-Lipschitz `f` on `B` (in particular
for `U_{1,1}(z) = ∑_{k ≠ k₀} z_k²` with `A = 4`, giving `4 (256 k / (κ' N)) ^ k`). -/
theorem exists_const_measureReal_not_maurey_closedBall_sqrt_le :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ β : ℝ, 1 < β → ∃ κ' : ℝ, 0 < κ' ∧ ∀ h m : ℝ, 0 ≤ h → 0 < m →
      Real.tanh (β * m + h) = m → ∃ K : ℝ, 0 < K ∧ ∀ (Ω : Type u) [MeasurableSpace Ω]
      (P : Measure Ω) [IsProbabilityMeasure P] (ι : Type v) (κ : Type w) [Fintype ι] [Fintype κ]
      [DecidableEq κ] (k₀ : κ) (ζ : ι × κ → Ω → ℤˣ),
      0 < Fintype.card ι → (∀ i ω, ζ (i, k₀) ω = 1) →
      iIndepFun (fun (q : {p : ι × κ // p.2 ≠ k₀}) => ζ q.val) P →
      (∀ q : {p : ι × κ // p.2 ≠ k₀}, HasLaw (ζ q.val) (uniformOn (Set.univ : Set ℤˣ)) P) →
      (Fintype.card κ : ℝ) ≤ m ^ 4 / (L * β) * Fintype.card ι →
      P.real {ω | ¬ ∀ (t : ℝ), 0 ≤ t → t ≤ κ' / 2 →
        ∀ (u : EuclideanSpace ℝ κ) (f : EuclideanSpace ℝ κ → ℝ) (A : ℝ), 0 ≤ A →
        (∀ x ∈ hopfieldBall[L, β, m; k₀], ∀ y ∈ hopfieldBall[L, β, m; k₀],
          |f x - f y| ≤ A * ‖x - y‖) →
        ∀ (k : ℕ) (μ : Measure (EuclideanSpace ℝ κ)),
        μ = (volume.restrict hopfieldBall[L, β, m; k₀]).tilted (fun z =>
          ∑ i, Real.log (Real.cosh (β * ⟪(WithLp.toLp 2 fun j => ((ζ (i, j) ω : ℤ) : ℝ) :
            EuclideanSpace ℝ κ), z⟫ + h)) - β * Fintype.card ι / 2 * ‖z‖ ^ 2 +
            t * Fintype.card ι * ∑ j ∈ Finset.univ.filter (· ≠ k₀), z j ^ 2 + ⟪u, z⟫) →
        Integrable (fun x => (f x - ∫ y, f y ∂μ) ^ (2 * k)) μ ∧
          ∫ x, (f x - ∫ y, f y ∂μ) ^ (2 * k) ∂μ ≤
            4 * (16 * k * A ^ 2 / (κ' * Fintype.card ι)) ^ k} ≤
        K * Real.exp (-((Fintype.card ι : ℝ) / K)) := by
  obtain ⟨L, hL2, hThm⟩ := exists_const_not_concaveOn_closedBall_sqrt_le
  refine ⟨L, hL2, fun β hβ => ?_⟩
  obtain ⟨κ', hκ', hrest⟩ := hThm β hβ
  refine ⟨κ', hκ', fun h m hh hm hroot => ?_⟩
  obtain ⟨K, hK0, hprob⟩ := hrest h m hh hm hroot
  refine ⟨K, hK0, fun Ω _ P _ ι κ _ _ _ k₀ ζ hN hpiv hind hlaw hload => ?_⟩
  refine le_trans (measureReal_mono ?_ (measure_ne_top _ _))
    (hprob Ω P ι κ k₀ ζ hpiv hind hlaw hload)
  intro ω hω
  by_contra hgood
  rw [Set.mem_ofPred_eq, not_not] at hgood
  refine hω fun t ht htκ u f A hA hlip k _ hdef => ?_
  subst hdef
  set η : ι → EuclideanSpace ℝ κ := fun i => WithLp.toLp 2 fun j => ((ζ (i, j) ω : ℤ) : ℝ)
  set r : ℝ := m / (L * Real.sqrt β)
  set B : Set (EuclideanSpace ℝ κ) :=
    Metric.closedBall (m • EuclideanSpace.single k₀ (1 : ℝ)) r
  have hrpos : 0 < r := by positivity
  have hBmeas : MeasurableSet B := Metric.isClosed_closedBall.measurableSet
  have hBvol : volume B ≠ 0 := (Metric.measure_closedBall_pos volume _ hrpos).ne'
  have hNpos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 hN
  have hκN : 0 < κ' * Fintype.card ι := mul_pos hκ' hNpos
  have hint := integrableOn_exp_sum_log_cosh_add_linear_norm_sq_of_subset_closedBall
    (μ₀ := volume) η β (fun _ => h) (offPivotProj k₀) (norm_offPivotProj_le k₀) u
    (β * Fintype.card ι) (t * Fintype.card ι) (c := m • EuclideanSpace.single k₀ (1 : ℝ)) (R := r)
    Set.Subset.rfl
  have hkey := integral_sub_integral_pow_le_tilted_of_concaveOn (μ₀ := volume) hBmeas hBvol η
    (fun _ => h) (offPivotProj k₀) (norm_offPivotProj_le k₀) u
    (mul_nonneg ht (Nat.cast_nonneg _))
    (mul_le_mul_of_nonneg_right htκ (Nat.cast_nonneg _))
    (show κ' / 2 * Fintype.card ι < κ' * Fintype.card ι by nlinarith)
    (by simpa [mul_assoc] using hgood) hint hA hlip k
  simp only [norm_sq_offPivotProj_eq k₀] at hkey
  refine ⟨hkey.1, hkey.2.trans_eq ?_⟩
  congr 2
  have : κ' * (Fintype.card ι : ℝ) - κ' / 2 * Fintype.card ι = κ' * Fintype.card ι / 2 := by ring
  rw [this]
  field_simp
  ring

/-- `U_{1,1}(z) = ∑_{k ≠ k₀} z_k² ≤ ‖z‖²`. -/
theorem sum_filter_ne_sq_le_norm_sq {κ : Type*} [Fintype κ] [DecidableEq κ] (k₀ : κ)
    (z : EuclideanSpace ℝ κ) : ∑ j ∈ Finset.univ.filter (· ≠ k₀), z j ^ 2 ≤ ‖z‖ ^ 2 := by
  rw [← norm_sq_offPivotProj_eq k₀]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_offPivotProj_le k₀ z) 2

/-- The sum `∑_{k ≠ k₀} z_k²` is at most `‖z‖²` in absolute value. -/
theorem abs_sum_filter_ne_sq_le_norm_sq {κ : Type*} [Fintype κ] [DecidableEq κ] (k₀ : κ)
    (z : EuclideanSpace ℝ κ) : |∑ j ∈ Finset.univ.filter (· ≠ k₀), z j ^ 2| ≤ ‖z‖ ^ 2 :=
  (abs_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)).trans_le
    (sum_filter_ne_sq_le_norm_sq k₀ z)

/-- A coordinate is at most `1 + ‖z‖²` in absolute value. -/
theorem abs_apply_le_one_add_norm_sq {κ : Type*} [Fintype κ] (j : κ) (z : EuclideanSpace ℝ κ) :
    |z j| ≤ 1 + ‖z‖ ^ 2 :=
  (PiLp.norm_apply_le z j).trans (by nlinarith [sq_nonneg (‖z‖ - 1), norm_nonneg z])

/-- **`U_{1,1}` is `2 R`-Lipschitz on the ball of radius `R`:** if `‖x‖, ‖y‖ ≤ R` then
`|U_{1,1}(x) - U_{1,1}(y)| ≤ 2 R ‖x - y‖`, where `U_{1,1}(z) = ∑_{k ≠ k₀} z_k²`. -/
theorem abs_sum_filter_ne_sq_sub_le_of_norm_le {κ : Type*} [Fintype κ] [DecidableEq κ]
    (k₀ : κ) {R : ℝ} {x y : EuclideanSpace ℝ κ} (hx : ‖x‖ ≤ R) (hy : ‖y‖ ≤ R) :
    |∑ j ∈ Finset.univ.filter (· ≠ k₀), x j ^ 2 -
        ∑ j ∈ Finset.univ.filter (· ≠ k₀), y j ^ 2| ≤ 2 * R * ‖x - y‖ := by
  have hlin := abs_norm_sq_linear_sub_le (offPivotProj k₀) (norm_offPivotProj_le k₀) x y
  rw [norm_sq_offPivotProj_eq k₀, norm_sq_offPivotProj_eq k₀] at hlin
  exact hlin.trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))

/-- The ball `closedBall (m e_{k₀}) r` (the ball `(4.125)` for `r = m / (L √β)`) lies in
`closedBall 0 (|m| + r)`. -/
theorem closedBall_smul_single_subset_closedBall_zero {κ : Type*} [Fintype κ] [DecidableEq κ]
    (k₀ : κ) (m r : ℝ) :
    Metric.closedBall (m • EuclideanSpace.single k₀ (1 : ℝ)) r ⊆ Metric.closedBall 0 (|m| + r) :=
  Metric.closedBall_subset_closedBall' (by
    rw [dist_zero_right, norm_smul, PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs,
      add_comm])

/-- The points of the ball have norm at most two. -/
theorem norm_le_two_of_mem_hopfieldBall {κ : Type*} [Fintype κ] [DecidableEq κ] {L β m : ℝ}
    (hL : 1 ≤ L) (hβ : 1 ≤ β) (hm : 0 ≤ m) (hm1 : m ≤ 1) {k₀ : κ} {z : EuclideanSpace ℝ κ}
    (hz : z ∈ hopfieldBall[L, β, m; k₀]) : ‖z‖ ≤ 2 := by
  have h := closedBall_smul_single_subset_closedBall_zero k₀ m (m / (L * √β)) hz
  rw [mem_closedBall_zero_iff, abs_of_nonneg hm] at h
  have h1 : m / (L * √β) ≤ 1 := div_le_one_of_le₀
    (hm1.trans (one_le_mul_of_one_le_of_one_le hL (Real.one_le_sqrt.2 hβ))) (by positivity)
  linarith

/-- On a closed ball `closedBall (m e_{k₀}) r` with `|m| ≤ 1` and `r ≤ 1` (in particular the
`(4.125)` ball when `m < 1` and `L ≥ 2`, `β > 1`), `U_{1,1}(z) = ∑_{k ≠ k₀} z_k²` is `4`-Lipschitz
(Talagrand, Section 4.5, paragraph before `(4.129)`). -/
theorem abs_sum_filter_ne_sq_sub_le_of_mem_closedBall {κ : Type*} [Fintype κ] [DecidableEq κ]
    (k₀ : κ) {m r : ℝ} (hm : |m| ≤ 1) (hr : r ≤ 1)
    {x y : EuclideanSpace ℝ κ}
    (hx : x ∈ Metric.closedBall (m • EuclideanSpace.single k₀ (1 : ℝ)) r)
    (hy : y ∈ Metric.closedBall (m • EuclideanSpace.single k₀ (1 : ℝ)) r) :
    |∑ j ∈ Finset.univ.filter (· ≠ k₀), x j ^ 2 -
        ∑ j ∈ Finset.univ.filter (· ≠ k₀), y j ^ 2| ≤ 4 * ‖x - y‖ := by
  have hbound : ∀ z ∈ Metric.closedBall (m • EuclideanSpace.single k₀ (1 : ℝ)) r, ‖z‖ ≤ 2 :=
    fun z hz => (mem_closedBall_zero_iff.1
      (closedBall_smul_single_subset_closedBall_zero k₀ m r hz)).trans (by linarith)
  simpa [show (2 : ℝ) * 2 = 4 by norm_num] using
    abs_sum_filter_ne_sq_sub_le_of_norm_le k₀ (hbound x hx) (hbound y hy)

/-- **Exercise 4.1.3 curvature and Maurey moment consumer of Theorem 4.2.4 (`0 < β < 1`).**
For `0 < β < 1`, `M ≤ (1 - β)² N / 819200` and `N > 0`, except with probability at most
`(204800 / (1 - β)²) exp (-N (1 - β)² / 204800)`, every tilt
`ψ z + t N ∑_{k ≠ k₀} z_k² + ⟪u, z⟫` with `0 ≤ t ≤ β (1 - β)² / 4` has `(β (1 - β)² N / 2)`-
strongly concave log-weight (`(4.128)` on `Set.univ`), integrable exponential weight, and
satisfies Maurey's `(4.129)` `2 k`-moment bound on the whole space `EuclideanSpace ℝ κ` for every
`A`-Lipschitz function `f` (with `(4 * (16 k A² / (β (1 - β)² N / 2)) ^ k)`). At `t = 0, u = 0`,
`volume.tilted` equals the smoothed Hopfield Gibbs measure `Ḡ` by
`hopfield_gibbs_map_conv_gaussian_eq_withDensity`. -/
theorem measureReal_not_maurey_univ_le_of_beta_lt_one {Ω ι κ : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] [Fintype ι] [Fintype κ] [DecidableEq κ] (k₀ : κ)
    {ζ : ι × κ → Ω → ℤˣ} (hpiv : ∀ i ω, ζ (i, k₀) ω = 1)
    (hind : iIndepFun (fun (q : {p : ι × κ // p.2 ≠ k₀}) => ζ q.val) P)
    (hlaw : ∀ q : {p : ι × κ // p.2 ≠ k₀}, HasLaw (ζ q.val) (uniformOn (Set.univ : Set ℤˣ)) P)
    (hN : 0 < Fintype.card ι) (h : ι → ℝ) {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (hload : (Fintype.card κ : ℝ) ≤ (1 - β) ^ 2 / 819200 * Fintype.card ι) :
    P.real {ω | ¬ ∀ (t : ℝ), 0 ≤ t → t ≤ β * (1 - β) ^ 2 / 4 →
      ∀ (u : EuclideanSpace ℝ κ) (f : EuclideanSpace ℝ κ → ℝ) (A : ℝ), 0 ≤ A →
      (∀ x y : EuclideanSpace ℝ κ, |f x - f y| ≤ A * ‖x - y‖) →
      ∀ (k : ℕ) (g : EuclideanSpace ℝ κ → ℝ),
      (g = fun z => ∑ i, Real.log (Real.cosh (β * ⟪(WithLp.toLp 2 fun j =>
        ((ζ (i, j) ω : ℤ) : ℝ) : EuclideanSpace ℝ κ), z⟫ + h i)) -
          β * Fintype.card ι / 2 * ‖z‖ ^ 2 +
          t * Fintype.card ι * ∑ j ∈ Finset.univ.filter (· ≠ k₀), z j ^ 2 + ⟪u, z⟫) →
      Integrable (fun z => Real.exp (g z)) volume ∧
        Integrable (fun x => (f x - ∫ y, f y ∂volume.tilted g) ^ (2 * k)) (volume.tilted g) ∧
        ∫ x, (f x - ∫ y, f y ∂volume.tilted g) ^ (2 * k) ∂volume.tilted g ≤
          4 * (8 * k * A ^ 2 / (β * (1 - β) ^ 2 / 4 * Fintype.card ι)) ^ k} ≤
      204800 / (1 - β) ^ 2 * Real.exp (-((Fintype.card ι : ℝ) * (1 - β) ^ 2 / 204800)) := by
  refine le_trans (measureReal_mono ?_ (measure_ne_top _ _))
    (measureReal_not_concaveOn_univ_le_of_beta_lt_one k₀ hpiv hind hlaw h hβ0 hβ1 hload)
  intro ω hω
  by_contra hgood
  rw [Set.mem_ofPred_eq, not_not] at hgood
  refine hω fun t ht htκ u f A hA hlip k _ hdef => ?_
  subst hdef
  set η : ι → EuclideanSpace ℝ κ := fun i => WithLp.toLp 2 fun j => ((ζ (i, j) ω : ℤ) : ℝ)
  have hNpos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 hN
  have htlt : t * (Fintype.card ι : ℝ) < β * Fintype.card ι / 2 := by
    have h1 : (1 - β) ^ 2 ≤ 1 := by nlinarith
    have h2 : β * (1 - β) ^ 2 / 4 < β / 2 := by nlinarith
    exact (mul_lt_mul_of_pos_right (htκ.trans_lt h2) hNpos).trans_eq (by ring)
  have hint : Integrable (fun z : EuclideanSpace ℝ κ => Real.exp
      (∑ i, Real.log (Real.cosh (β * ⟪η i, z⟫ + h i)) - β * Fintype.card ι / 2 * ‖z‖ ^ 2 +
        t * Fintype.card ι * ‖offPivotProj k₀ z‖ ^ 2 + ⟪u, z⟫)) volume :=
    integrable_exp_sum_log_cosh_add_linear_norm_sq η β h (offPivotProj k₀)
      (norm_offPivotProj_le k₀) u (max_lt htlt (by positivity))
  have hκpos : 0 < β * (1 - β) ^ 2 / 2 * Fintype.card ι := by
    have : 0 < (1 - β) ^ 2 := sq_pos_of_pos (sub_pos.2 hβ1)
    positivity
  have hkey := integral_sub_integral_pow_le_tilted_of_concaveOn (μ₀ := volume)
    MeasurableSet.univ (Measure.measure_univ_pos.2 (NeZero.ne volume)).ne' η h
    (offPivotProj k₀) (norm_offPivotProj_le k₀) u (mul_nonneg ht (Nat.cast_nonneg _))
    (mul_le_mul_of_nonneg_right htκ (Nat.cast_nonneg _))
    (show β * (1 - β) ^ 2 / 4 * Fintype.card ι < β * (1 - β) ^ 2 / 2 * Fintype.card ι by
      nlinarith)
    (by simpa [mul_assoc] using hgood) hint.integrableOn hA (fun x _ y _ => hlip x y) k
  simp only [norm_sq_offPivotProj_eq k₀, mul_assoc, Measure.restrict_univ] at hint hkey ⊢
  refine ⟨hint, hkey.1, hkey.2.trans_eq ?_⟩
  congr 2
  have : β * (1 - β) ^ 2 / 2 * (Fintype.card ι : ℝ) -
      β * (1 - β) ^ 2 / 4 * Fintype.card ι = β * (1 - β) ^ 2 / 4 * Fintype.card ι := by ring
  rw [this]

end SpinGlasses
