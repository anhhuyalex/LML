/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Analysis.Convex.ConcaveSum
public import LeanMachineLearning.ForMathlib.Analysis.Convex.Measurable
public import LeanMachineLearning.ForMathlib.Analysis.Normed.PiLpLipschitz
public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.LogIntegral.JensenLog
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Tilted.QuadraticTilt
public import LeanMachineLearning.ForMathlib.Probability.Gibbs.RandomLogConcave

/-!
# Ridge potentials with Gaussian disorder

The state `x` and the disorder `ω` are in Euclidean spaces, and `ω` is a standard Gaussian vector.
The energy is

`e ω x = ∑ k, u k (Y k) + ⟪α ω, x⟫ - q x`, where `Y = B ω x + T x + b ω`.

Here `B`, `b`, `α` are linear in the disorder and `T` is a fixed linear map. Each `u k` is
nonpositive and concave with a bounded Lipschitz derivative, and the confinement `q` satisfies
`κ ‖x‖² ≤ q x ≤ ϑ κ ‖x‖²` and is at least as convex as `κ ‖x‖²`. The quadratic observables are given
by a linear map `S` with `‖S x‖ ≤ a ‖x‖`, and the disorder enters through `S x`:
`‖B v x‖ ≤ ‖v‖ ‖S x‖`.

The variance of the derivative of the energy in the disorder is at most `V ω ‖v‖²` with an explicit
`V` (`variance_ridge_deriv_le`), and `⟨‖x‖²⟩` has an explicit bound at each `ω`
(`integral_norm_sq_ridge_le`). With the general result on random log-concave measures, both
observables `‖S x‖²` and `⟪S x, S y⟫` have fluctuations of order `a²`
(`integral_integral_ridge_sub_sq_le`), where the constants depend only on bounds for the
parameters.

In a spin glass with constraints, `a² = 1 / N`, the matrix of the constraints is in `B`, and
Gaussian variables of the constraints which are integrated in the partition function are coordinates
of `x`. They enter through `T` and `q`.
-/

public section

open MeasureTheory ProbabilityTheory Module
open scoped RealInnerProductSpace

namespace ProbabilityTheory

variable {ι D E F : Type*} [Fintype ι]
  [NormedAddCommGroup D] [InnerProductSpace ℝ D] [FiniteDimensional ℝ D]
  [MeasurableSpace D] [BorelSpace D]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

local notation "ℝ^" ι:arg => EuclideanSpace ℝ ι

/-- The energy of the ridge potentials. -/
local notation "ridge[" u ", " B ", " T ", " b ", " α ", " q "]" => fun ω x =>
  (∑ k, u k ((B ω x + T x + b ω) k)) + ⟪α ω, x⟫ - q x

/-- The derivative of the energy in the direction `v` of the disorder. -/
local notation "ridgeDeriv[" u ", " B ", " T ", " b ", " α "]" => fun ω v x =>
  (∑ k, deriv (u k) ((B ω x + T x + b ω) k) * ((B v x + b v) k)) + ⟪α v, x⟫

variable {u : ι → ℝ → ℝ} {B : D →ₗ[ℝ] E →L[ℝ] ℝ^ι} {T : E →L[ℝ] ℝ^ι} {b : D →ₗ[ℝ] ℝ^ι}
  {α : D →ₗ[ℝ] E} {q : E → ℝ} {S : E →L[ℝ] F} {δ κ ϑ a β γ : ℝ}

/-- The gradients of the potentials form a vector of norm at most `δ √m`. -/
private theorem norm_toLp_deriv_le (hδ : 0 ≤ δ) (huδ : ∀ k x, |deriv (u k) x| ≤ δ) (y : ι → ℝ) :
    ‖(WithLp.toLp 2 fun k => deriv (u k) (y k) : ℝ^ι)‖ ≤ δ * √(Fintype.card ι) := by
  rw [EuclideanSpace.norm_eq]
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), mul_comm, ← nsmul_eq_mul]
  refine Finset.sum_le_card_nsmul _ _ _ fun k _ => ?_
  exact pow_le_pow_left₀ (norm_nonneg _) (huδ k _) 2

/-- The sum over the constraints is an inner product. -/
private theorem sum_deriv_mul_eq_inner (y z : ℝ^ι) :
    ∑ k, deriv (u k) (y k) * z k = ⟪(WithLp.toLp 2 fun k => deriv (u k) (y k) : ℝ^ι), z⟫ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, mul_comm]

omit [FiniteDimensional ℝ D] [MeasurableSpace D] [BorelSpace D] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] in
/-- The derivative of the energy in the disorder is Lipschitz in the state, with a constant which
depends on the state through `B v x + b v`. -/
private theorem abs_ridgeDeriv_sub_le (hδ : 0 ≤ δ) (huδ : ∀ k x, |deriv (u k) x| ≤ δ)
    (hul : ∀ k x y, |deriv (u k) x - deriv (u k) y| ≤ δ * |x - y|) (ω v : D) (x y : E) :
    |ridgeDeriv[u, B, T, b, α] ω v x - ridgeDeriv[u, B, T, b, α] ω v y| ≤
      (δ * ‖B ω + T‖ * ‖B v x + b v‖ + δ * √(Fintype.card ι) * ‖B v‖ + ‖α v‖) * ‖x - y‖ := by
  set Y : E → ℝ^ι := fun x => B ω x + T x + b ω
  set U : E → ℝ^ι := fun x => WithLp.toLp 2 fun k => deriv (u k) (Y x k)
  have hUl : ‖U x - U y‖ ≤ δ * (‖B ω + T‖ * ‖x - y‖) := by
    have h1 := (PiLp.lipschitzWith_toLp_comp (p := 2) (φ := fun k => deriv (u k))
      fun k => LipschitzWith.of_dist_le_mul (K := δ.toNNReal) fun a b => by
        rw [Real.coe_toNNReal _ hδ, Real.dist_eq, Real.dist_eq]
        exact hul k a b).dist_le_mul (Y x) (Y y)
    rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ hδ] at h1
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ hδ)
    have e : Y x - Y y = (B ω + T) (x - y) := by
      simp only [Y, map_sub, add_apply]
      abel
    rw [e]
    exact (B ω + T).le_opNorm _
  have e : ridgeDeriv[u, B, T, b, α] ω v x - ridgeDeriv[u, B, T, b, α] ω v y =
      ⟪U x - U y, B v x + b v⟫ + ⟪U y, B v (x - y)⟫ + ⟪α v, x - y⟫ := by
    have h1 (x : E) := sum_deriv_mul_eq_inner (u := u) (Y x) (B v x + b v)
    have h2 : B v (x - y) = (B v x + b v) - (B v y + b v) := by rw [map_sub]; abel
    simp only [Y] at h1
    simp only [h1, h2, inner_sub_left, inner_sub_right]
    ring
  rw [e]
  refine (abs_add_three _ _ _).trans ?_
  have h1 := (abs_real_inner_le_norm (U x - U y) (B v x + b v)).trans
    (mul_le_mul_of_nonneg_right hUl (norm_nonneg _))
  have h2 := (abs_real_inner_le_norm (U y) (B v (x - y))).trans
    (mul_le_mul (norm_toLp_deriv_le hδ huδ _) ((B v).le_opNorm _) (norm_nonneg _) (by positivity))
  have h3 := abs_real_inner_le_norm (α v) (x - y)
  linarith only [h1, h2, h3]

omit [FiniteDimensional ℝ D] [MeasurableSpace D] [BorelSpace D] in
/-- The structure of the energy: concavity, confinement and measurability. -/
private theorem ridge_regular (hu : ∀ k, ConcaveOn ℝ Set.univ (u k)) (hu0 : ∀ k x, u k x ≤ 0)
    (hq : ∀ x, κ * ‖x‖ ^ 2 ≤ q x)
    (hqc : ConcaveOn ℝ Set.univ fun x => κ * ‖x‖ ^ 2 - q x) (hqm : Measurable q) (ω : D) :
    ConcaveOn ℝ Set.univ (fun x => ridge[u, B, T, b, α, q] ω x + κ * ‖x‖ ^ 2) ∧
      Measurable (ridge[u, B, T, b, α, q] ω) ∧
      ∀ x, ridge[u, B, T, b, α, q] ω x ≤ 0 + ‖α ω‖ * ‖x‖ - κ * ‖x‖ ^ 2 := by
  refine ⟨?_, ?_, fun x => ?_⟩
  · have h1 (k : ι) : ConcaveOn ℝ Set.univ fun x : E => u k ((B ω x + T x + b ω) k) := by
      have h := (hu k).comp_affineMap
        (((EuclideanSpace.proj k : ℝ^ι →L[ℝ] ℝ).comp (B ω + T)).toLinearMap.toAffineMap +
          AffineMap.const ℝ E ((b ω) k))
      exact h
    have h2 : ConcaveOn ℝ Set.univ fun x : E => ⟪α ω, x⟫ :=
      (innerSL ℝ (α ω)).toLinearMap.concaveOn convex_univ
    refine (((ConcaveOn.sum convex_univ Finset.univ fun k _ => h1 k).add h2).add hqc).congr
      fun x _ => ?_
    simp only [Pi.add_apply]
    ring
  · have h1 (k : ι) : Measurable (u k) := (hu k).measurable_of_univ
    have h2 (k : ι) : Measurable fun x : E => (B ω x + T x + b ω) k := by fun_prop
    exact ((Finset.measurable_sum _ fun k _ => (h1 k).comp (h2 k)).add (by fun_prop)).sub hqm
  · have h1 := Finset.sum_nonpos fun k (_ : k ∈ Finset.univ) => hu0 k ((B ω x + T x + b ω) k)
    have h2 := real_inner_le_norm (α ω) x
    have h3 := hq x
    simp only
    linarith only [h1, h2, h3]

omit [FiniteDimensional ℝ D] [MeasurableSpace D] [BorelSpace D] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] in
/-- The energy has the derivative `ridgeDeriv` along lines of the disorder. -/
private theorem hasDerivAt_ridge (hud : ∀ k, Differentiable ℝ (u k)) (ω v : D) (x : E) :
    HasDerivAt (fun t : ℝ => ridge[u, B, T, b, α, q] (ω + t • v) x)
      (ridgeDeriv[u, B, T, b, α] ω v x) 0 := by
  have h1 (k : ι) : HasDerivAt (fun t : ℝ => (B (ω + t • v) x + T x + b (ω + t • v)) k)
      ((B v x + b v) k) 0 := by
    have h := ((hasDerivAt_id (0 : ℝ)).mul_const ((B v x + b v) k)).const_add
      ((B ω x + T x + b ω) k)
    rw [one_mul] at h
    refine h.congr_of_eventuallyEq (.of_forall fun t => ?_)
    simp only [map_add, map_smul, add_apply, smul_apply,
      PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, id]
    ring
  have h2 (k : ι) : HasDerivAt (fun t : ℝ => u k ((B (ω + t • v) x + T x + b (ω + t • v)) k))
      (deriv (u k) ((B ω x + T x + b ω) k) * (B v x + b v) k) 0 := by
    have h0 : (B (ω + (0 : ℝ) • v) x + T x + b (ω + (0 : ℝ) • v)) k = (B ω x + T x + b ω) k := by
      rw [zero_smul, add_zero]
    have h := (hud k ((B ω x + T x + b ω) k)).hasDerivAt
    rw [← h0] at h
    have h := h.comp 0 (h1 k)
    rw [h0] at h
    exact h
  have h3 : HasDerivAt (fun t : ℝ => ⟪α (ω + t • v), x⟫) ⟪α v, x⟫ 0 := by
    have h := ((hasDerivAt_id (0 : ℝ)).mul_const ⟪α v, x⟫).const_add ⟪α ω, x⟫
    rw [one_mul] at h
    refine h.congr_of_eventuallyEq (.of_forall fun t => ?_)
    simp only [map_add, map_smul, inner_add_left, real_inner_smul_left, id]
  exact ((HasDerivAt.fun_sum fun k _ => h2 k).add h3).sub_const (q x)

omit [FiniteDimensional ℝ D] [MeasurableSpace D] [BorelSpace D] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] in
/-- The operator norm of the disorder part of the constraints. -/
private theorem opNorm_le_of_le_observable (ha : 0 ≤ a) (hS : ∀ x, ‖S x‖ ≤ a * ‖x‖)
    (hB : ∀ v x, ‖B v x‖ ≤ ‖v‖ * ‖S x‖) (v : D) : ‖B v‖ ≤ a * ‖v‖ :=
  (B v).opNorm_le_bound (by positivity) fun x => (hB v x).trans
    ((mul_le_mul_of_nonneg_left (hS x) (norm_nonneg v)).trans_eq (by ring))

omit [FiniteDimensional ℝ D] [MeasurableSpace D] [BorelSpace D] in
/-- **The variance of the derivative of the energy in the disorder.** It is at most `V ω ‖v‖²`,
where `V` contains the second moment `⟨‖S x‖²⟩` and the squared norm of the linear map of the
constraints. -/
theorem variance_ridge_deriv_le {μ : Measure E} [μ.IsAddHaarMeasure] (hκ : 0 < κ) (hδ : 0 ≤ δ)
    (ha : 0 ≤ a) (hu : ∀ k, ConcaveOn ℝ Set.univ (u k)) (hu0 : ∀ k x, u k x ≤ 0)
    (huδ : ∀ k x, |deriv (u k) x| ≤ δ)
    (hul : ∀ k x y, |deriv (u k) x - deriv (u k) y| ≤ δ * |x - y|)
    (hq : ∀ x, κ * ‖x‖ ^ 2 ≤ q x) (hqc : ConcaveOn ℝ Set.univ fun x => κ * ‖x‖ ^ 2 - q x)
    (hqm : Measurable q) (hS : ∀ x, ‖S x‖ ≤ a * ‖x‖) (hB : ∀ v x, ‖B v x‖ ≤ ‖v‖ * ‖S x‖)
    (hb : ∀ v, ‖b v‖ ≤ β * ‖v‖) (hα : ∀ v, ‖α v‖ ≤ γ * ‖v‖) (ω v : D) :
    Var[ridgeDeriv[u, B, T, b, α] ω v; μ.tilted (ridge[u, B, T, b, α, q] ω)] ≤
      3 / (2 * κ) * (2 * δ ^ 2 * ‖B ω + T‖ ^ 2 *
        ((∫ x, ‖S x‖ ^ 2 ∂μ.tilted (ridge[u, B, T, b, α, q] ω)) + β ^ 2) +
          δ ^ 2 * (a ^ 2 * Fintype.card ι) + γ ^ 2) * ‖v‖ ^ 2 := by
  obtain ⟨hc, hm, hf⟩ := ridge_regular (B := B) (T := T) (b := b) (α := α) hu hu0 hq hqc hqm ω
  have hexp := integrable_exp_of_confining (μ := μ) hκ hm.aestronglyMeasurable hf
  have hG := isProbabilityMeasure_tilted hexp
  have hSi := integrable_norm_sq_tilted_of_confining (μ := μ) hκ hm.aestronglyMeasurable hf S
  set G := μ.tilted (ridge[u, B, T, b, α, q] ω)
  set L : E → ℝ := fun x =>
    δ * ‖B ω + T‖ * ‖B v x + b v‖ + δ * √(Fintype.card ι) * ‖B v‖ + ‖α v‖
  have hL (x : E) : L x ^ 2 ≤ 3 * ‖v‖ ^ 2 * (2 * δ ^ 2 * ‖B ω + T‖ ^ 2 * (‖S x‖ ^ 2 + β ^ 2) +
      δ ^ 2 * (a ^ 2 * Fintype.card ι) + γ ^ 2) := by
    have h1 : ‖B v x + b v‖ ^ 2 ≤ 2 * (‖v‖ * ‖S x‖) ^ 2 + 2 * (β * ‖v‖) ^ 2 := by
      have h2 := pow_le_pow_left₀ (norm_nonneg _) (hB v x) 2
      have h3 := pow_le_pow_left₀ (norm_nonneg _) (hb v) 2
      have h4 := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (B v x) (b v)) 2
      linarith only [h2, h3, h4, sq_nonneg (‖B v x‖ - ‖b v‖)]
    have h2 := mul_le_mul_of_nonneg_left h1 (sq_nonneg (δ * ‖B ω + T‖))
    have h3 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
      (opNorm_le_of_le_observable ha hS hB v) 2) (sq_nonneg (δ * √(Fintype.card ι)))
    have h4 := pow_le_pow_left₀ (norm_nonneg _) (hα v) 2
    have h5 (x y z : ℝ) : (x + y + z) ^ 2 ≤ 3 * (x ^ 2 + y ^ 2 + z ^ 2) := by
      linarith only [sq_nonneg (x - y), sq_nonneg (x - z), sq_nonneg (y - z)]
    refine (h5 _ _ _).trans ?_
    have h6 : (δ * √(Fintype.card ι)) ^ 2 = δ ^ 2 * Fintype.card ι := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    rw [h6] at h3
    rw [mul_pow (δ * ‖B ω + T‖) ‖B v x + b v‖, mul_pow (δ * √(Fintype.card ι)) ‖B v‖, h6]
    linarith only [h2, h3, h4]
  have hLc : Continuous L := by fun_prop
  have hi := ((((hSi.add (integrable_const (β ^ 2))).const_mul (2 * δ ^ 2 * ‖B ω + T‖ ^ 2)).add
    (integrable_const (δ ^ 2 * (a ^ 2 * Fintype.card ι)))).add
      (integrable_const (γ ^ 2))).const_mul (3 * ‖v‖ ^ 2)
  have hLi : Integrable (fun x => L x ^ 2) G := hi.mono' (by fun_prop) (.of_forall fun x => by
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hL x)
  have h1 := (hc.memLp_and_variance_tilted_le_integral_sq (μ₀ := μ) hκ hexp
    (f := ridgeDeriv[u, B, T, b, α] ω v) (L := fun p => L p.1) (by fun_prop)
    (fun p => by positivity) (abs_ridgeDeriv_sub_le hδ huδ hul ω v) hLi).2
  have h2 := h1.trans (mul_le_mul_of_nonneg_left (integral_mono hLi hi hL) (by positivity))
  refine h2.trans_eq ?_
  simp only [Pi.add_apply]
  rw [integral_const_mul, integral_add _ (integrable_const _), integral_add _ (integrable_const _),
    integral_const_mul, integral_add hSi (integrable_const _)]
  · simp only [integral_const, probReal_univ, one_smul]
    field_simp
  · exact (hSi.add (integrable_const _)).const_mul _
  · exact ((hSi.add (integrable_const _)).const_mul _).add (integrable_const _)

/-- A nonpositive potential with a quadratic lower bound changes the second moment of the Gaussian
weight `exp (-κ ‖x‖² + ⟪h, x⟫)` by at most the mean of the lower bound. -/
theorem integral_norm_sq_tilted_le_of_quadratic_lower_bound (hκ : 0 < κ) {U : E → ℝ}
    (hUm : Measurable U) (hU0 : ∀ x, U x ≤ 0) {c₀ c₁ : ℝ}
    (hUl : ∀ x, -(c₀ + c₁ * ‖x‖ ^ 2) ≤ U x) (h : E) :
    ∫ x, ‖x‖ ^ 2 ∂(volume : Measure E).tilted (fun x => U x - κ * ‖x‖ ^ 2 + ⟪h, x⟫) ≤
      2 / κ * (finrank ℝ E / 2 + ‖h‖ ^ 2 / (2 * κ) + (c₀ + c₁ * finrank ℝ E / (2 * κ))) := by
  have hm : Measurable fun x => U x - κ * ‖x‖ ^ 2 + ⟪h, x⟫ :=
    (hUm.sub (by fun_prop)).add (by fun_prop)
  have hf (x : E) : U x - κ * ‖x‖ ^ 2 + ⟪h, x⟫ ≤ 0 + ‖h‖ * ‖x‖ - κ * ‖x‖ ^ 2 := by
    linarith only [hU0 x, real_inner_le_norm h x]
  have hG := isProbabilityMeasure_tilted
    (integrable_exp_of_confining (μ := volume) hκ hm.aestronglyMeasurable hf)
  have hi := integrable_norm_sq_tilted_of_confining (μ := volume) hκ hm.aestronglyMeasurable hf
    (.id ℝ E)
  simp only [ContinuousLinearMap.id_apply] at hi
  have hcz (z : E) : ‖(√(2 * κ))⁻¹ • z‖ ^ 2 = (2 * κ)⁻¹ * ‖z‖ ^ 2 := by
    rw [norm_smul, mul_pow, Real.norm_of_nonneg (by positivity), inv_pow,
      Real.sq_sqrt (by positivity)]
  have hn2 : Integrable (fun z : E => ‖z‖ ^ 2) (stdGaussian E) :=
    (IsGaussian.memLp_id (stdGaussian E) 2 (by simp)).norm.integrable_sq
  have hli : Integrable (fun z : E => c₀ + c₁ * ((2 * κ)⁻¹ * ‖z‖ ^ 2)) (stdGaussian E) :=
    (integrable_const _).add ((hn2.const_mul _).const_mul _)
  have hUi : Integrable (fun z : E => U ((√(2 * κ))⁻¹ • z)) (stdGaussian E) :=
    hli.mono' (hUm.comp (by fun_prop)).aestronglyMeasurable (.of_forall fun z => by
      rw [Real.norm_of_nonpos (hU0 _), ← hcz]
      linarith only [hUl ((√(2 * κ))⁻¹ • z)])
  have hEU : -(c₀ + c₁ * ((2 * κ)⁻¹ * finrank ℝ E)) ≤
      ∫ z : E, U ((√(2 * κ))⁻¹ • z) ∂stdGaussian E := by
    have h1 := integral_mono (f := fun z : E => -(c₀ + c₁ * ((2 * κ)⁻¹ * ‖z‖ ^ 2))) hli.neg hUi
      fun z => (hcz z ▸ hUl ((√(2 * κ))⁻¹ • z) :)
    refine le_of_eq_of_le ?_ h1
    rw [integral_neg, integral_add (integrable_const _) ((hn2.const_mul _).const_mul _),
      integral_const_mul, integral_const_mul, TauCeti.Probability.integral_norm_sq_stdGaussian]
    simp
  obtain ⟨h1, h2⟩ := integral_exp_half_sq_norm_tilted_le_two_rpow hUm hU0 hκ h hUi
  have h3 := integral_log_le_log_of_integral_le (.of_forall fun x => Real.exp_pos _) h1
    (by simpa only [Real.log_exp] using hi.const_mul (κ / 2)) h2
  simp only [Real.log_exp] at h3
  rw [integral_const_mul, Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp,
    Real.log_rpow two_pos] at h3
  have h4 : (finrank ℝ E : ℝ) / 2 * Real.log 2 ≤ finrank ℝ E / 2 * 1 :=
    mul_le_mul_of_nonneg_left (Real.log_two_lt_d9.le.trans (by norm_num)) (by positivity)
  have h5 : c₁ * ((2 * κ)⁻¹ * finrank ℝ E) = c₁ * finrank ℝ E / (2 * κ) := by
    rw [div_eq_inv_mul]
    ring
  rw [div_mul_eq_mul_div, le_div_iff₀ hκ]
  linarith only [h3, h4, hEU, h5]

omit [FiniteDimensional ℝ D] [MeasurableSpace D] [BorelSpace D] in
/-- **The second moment at fixed disorder.** The bound has the dimension of the state, the number
of constraints and the squared norms of the coefficients. -/
theorem integral_norm_sq_ridge_le (hκ : 0 < κ) (hδ : 0 ≤ δ)
    (hu : ∀ k, ConcaveOn ℝ Set.univ (u k)) (hu0 : ∀ k x, u k x ≤ 0)
    (hub : ∀ k x, -δ * (1 + |x|) ≤ u k x)
    (hq : ∀ x, κ * ‖x‖ ^ 2 ≤ q x) (hqϑ : ∀ x, q x ≤ ϑ * κ * ‖x‖ ^ 2)
    (hqc : ConcaveOn ℝ Set.univ fun x => κ * ‖x‖ ^ 2 - q x) (hqm : Measurable q) (ω : D) :
    ∫ x, ‖x‖ ^ 2 ∂(volume : Measure E).tilted (ridge[u, B, T, b, α, q] ω) ≤
      2 / κ * (ϑ * finrank ℝ E / 2 + ‖α ω‖ ^ 2 / (2 * κ) + δ * (2 * Fintype.card ι +
        2 * ‖b ω‖ ^ 2 + ‖B ω + T‖ ^ 2 * finrank ℝ E / κ)) := by
  obtain ⟨-, hm, -⟩ := ridge_regular (B := B) (T := T) (b := b) (α := α) hu hu0 hq hqc hqm ω
  set U : E → ℝ := fun x => (∑ k, u k ((B ω x + T x + b ω) k)) - (q x - κ * ‖x‖ ^ 2)
  have hUm : Measurable U := by
    have h1 : Measurable fun x => ridge[u, B, T, b, α, q] ω x - ⟪α ω, x⟫ + κ * ‖x‖ ^ 2 :=
      (hm.sub (by fun_prop)).add (by fun_prop)
    convert h1 using 2 with x
    simp only [U]
    ring
  have hU0 (x : E) : U x ≤ 0 := by
    have h1 := Finset.sum_nonpos fun k (_ : k ∈ Finset.univ) => hu0 k ((B ω x + T x + b ω) k)
    linarith only [h1, hq x]
  have hUl (x : E) : -(δ * (2 * Fintype.card ι + 2 * ‖b ω‖ ^ 2) +
      (2 * δ * ‖B ω + T‖ ^ 2 + (ϑ - 1) * κ) * ‖x‖ ^ 2) ≤ U x := by
    have h1 (k : ι) (s : ℝ) : -(δ * (2 + s ^ 2)) ≤ u k s := by
      have h2 : 1 + |s| ≤ 2 + s ^ 2 := by
        linarith only [sq_nonneg (|s| - 1), sq_abs s, sq_nonneg s]
      linarith only [hub k s, mul_le_mul_of_nonneg_left h2 hδ]
    have h2 := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => h1 k ((B ω x + T x + b ω) k)
    rw [Finset.sum_neg_distrib, ← Finset.mul_sum, Finset.sum_add_distrib,
      ← EuclideanSpace.real_norm_sq_eq] at h2
    have h3 : ‖B ω x + T x + b ω‖ ^ 2 ≤ 2 * (‖B ω + T‖ * ‖x‖) ^ 2 + 2 * ‖b ω‖ ^ 2 := by
      have h4 := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (B ω x + T x) (b ω)) 2
      have h5 := pow_le_pow_left₀ (norm_nonneg _) ((B ω + T).le_opNorm x) 2
      rw [add_apply] at h5
      linarith only [h4, h5, sq_nonneg (‖B ω x + T x‖ - ‖b ω‖)]
    have h4 := mul_le_mul_of_nonneg_left h3 hδ
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h2
    simp only [U]
    linarith only [h2, h4, hqϑ x]
  have e : (fun x => U x - κ * ‖x‖ ^ 2 + ⟪α ω, x⟫) = ridge[u, B, T, b, α, q] ω := by
    funext x
    simp only [U]
    ring
  have h := integral_norm_sq_tilted_le_of_quadratic_lower_bound hκ hUm hU0 hUl (α ω)
  rw [e] at h
  refine h.trans_eq ?_
  field_simp
  ring

omit [FiniteDimensional ℝ D] [MeasurableSpace D] [BorelSpace D] in
/-- The second moment of the observable. -/
private theorem ridge_observable_le (hκ : 0 < κ) (hδ : 0 ≤ δ)
    (hu : ∀ k, ConcaveOn ℝ Set.univ (u k)) (hu0 : ∀ k x, u k x ≤ 0)
    (hub : ∀ k x, -δ * (1 + |x|) ≤ u k x)
    (hq : ∀ x, κ * ‖x‖ ^ 2 ≤ q x) (hqϑ : ∀ x, q x ≤ ϑ * κ * ‖x‖ ^ 2)
    (hqc : ConcaveOn ℝ Set.univ fun x => κ * ‖x‖ ^ 2 - q x) (hqm : Measurable q)
    (hS : ∀ x, ‖S x‖ ≤ a * ‖x‖) (ω : D) {m : ℝ}
    (hm : m = ∫ x, ‖S x‖ ^ 2 ∂(volume : Measure E).tilted (ridge[u, B, T, b, α, q] ω)) :
    m ≤ 2 / κ * (ϑ * (a ^ 2 * finrank ℝ E) / 2 + a ^ 2 * ‖α ω‖ ^ 2 / (2 * κ) +
      δ * (2 * (a ^ 2 * Fintype.card ι) + 2 * (a ^ 2 * ‖b ω‖ ^ 2) +
        ‖B ω + T‖ ^ 2 * (a ^ 2 * finrank ℝ E) / κ)) := by
  obtain ⟨-, hr, hf⟩ := ridge_regular (B := B) (T := T) (b := b) (α := α) hu hu0 hq hqc hqm ω
  have hi1 := integrable_norm_sq_tilted_of_confining (μ := volume) hκ hr.aestronglyMeasurable hf S
  have hi2 := integrable_norm_sq_tilted_of_confining (μ := volume) hκ hr.aestronglyMeasurable hf
    (.id ℝ E)
  have h1 := integral_mono hi1 (hi2.const_mul (a ^ 2)) fun x =>
    (pow_le_pow_left₀ (norm_nonneg _) (hS x) 2).trans_eq (mul_pow a ‖x‖ 2)
  rw [integral_const_mul] at h1
  rw [hm]
  refine (h1.trans (mul_le_mul_of_nonneg_left (integral_norm_sq_ridge_le hκ hδ hu hu0 hub hq hqϑ
    hqc hqm ω) (sq_nonneg a))).trans_eq ?_
  ring

omit [FiniteDimensional ℝ D] [MeasurableSpace D] [BorelSpace D] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] in
/-- The derivative of the energy in the disorder has linear growth in the state. -/
private theorem abs_ridgeDeriv_le (hδ : 0 ≤ δ) (huδ : ∀ k x, |deriv (u k) x| ≤ δ)
    (hS : ∀ x, ‖S x‖ ≤ a * ‖x‖) (hB : ∀ v x, ‖B v x‖ ≤ ‖v‖ * ‖S x‖)
    (hb : ∀ v, ‖b v‖ ≤ β * ‖v‖) (hα : ∀ v, ‖α v‖ ≤ γ * ‖v‖) (ω v : D) (x : E) :
    |ridgeDeriv[u, B, T, b, α] ω v x| ≤
      (δ * √(Fintype.card ι) * (|a| + |β|) + |γ|) * ‖v‖ * (1 + ‖x‖) ^ 1 := by
  simp only [sum_deriv_mul_eq_inner, pow_one]
  refine (abs_add_le _ _).trans ?_
  have hx := norm_nonneg x
  have h1 : ‖B v x + b v‖ ≤ (|a| + |β|) * ‖v‖ * (1 + ‖x‖) := by
    have h2 := (hB v x).trans (mul_le_mul_of_nonneg_left ((hS x).trans
      (mul_le_mul_of_nonneg_right (le_abs_self a) hx)) (norm_nonneg v))
    have h3 := (hb v).trans (mul_le_mul_of_nonneg_right (le_abs_self β) (norm_nonneg v))
    have h4 : 0 ≤ |a| * ‖v‖ := by positivity
    have h5 : 0 ≤ |β| * ‖v‖ * ‖x‖ := by positivity
    linarith only [norm_add_le (B v x) (b v), h2, h3, h4, h5]
  have h2 := (abs_real_inner_le_norm _ (B v x + b v)).trans (mul_le_mul
    (norm_toLp_deriv_le (u := u) hδ huδ (B ω x + T x + b ω)) h1 (norm_nonneg _) (by positivity))
  have h3 := (abs_real_inner_le_norm (α v) x).trans (mul_le_mul_of_nonneg_right ((hα v).trans
    (mul_le_mul_of_nonneg_right (le_abs_self γ) (norm_nonneg v))) hx)
  have h4 : 0 ≤ |γ| * ‖v‖ := by positivity
  refine (add_le_add h2 h3).trans ?_
  linarith only [h4]

omit [FiniteDimensional ℝ D] [MeasurableSpace D] [BorelSpace D] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] in
/-- A bound for the second moment of the observable by a multiple of one function `P` of the
disorder. -/
private theorem ridge_observable_le_mul {κ₀ lam C₁ : ℝ} (hκ₀ : 0 < κ₀) (hκ : κ₀ ≤ κ) (hδ : 0 ≤ δ)
    (hϑ0 : 0 ≤ ϑ) (hϑ : ϑ ≤ lam) (hn : a ^ 2 * finrank ℝ E ≤ lam)
    (hm : a ^ 2 * Fintype.card ι ≤ lam)
    (hC₁ : C₁ = 2 / κ₀ * (lam ^ 2 / 2 + 1 / (2 * κ₀) + δ * (2 * lam + 2 +
      2 * (1 + lam) * lam / κ₀)))
    (ω : D) {P m : ℝ} (hP : P = 1 + a ^ 2 * ‖α ω‖ ^ 2 + a ^ 2 * ‖b ω‖ ^ 2 + ‖B ω‖ ^ 2)
    (hP1 : 1 ≤ P) (hW : ‖B ω + T‖ ^ 2 ≤ 2 * (1 + lam) * P)
    (hmm : m ≤ 2 / κ * (ϑ * (a ^ 2 * finrank ℝ E) / 2 + a ^ 2 * ‖α ω‖ ^ 2 / (2 * κ) +
      δ * (2 * (a ^ 2 * Fintype.card ι) + 2 * (a ^ 2 * ‖b ω‖ ^ 2) +
        ‖B ω + T‖ ^ 2 * (a ^ 2 * finrank ℝ E) / κ))) :
    m ≤ C₁ * P := by
  have hκ1 := hκ₀.trans_le hκ
  have hlam : 0 ≤ lam := hϑ0.trans hϑ
  have hP0 : 0 ≤ P := zero_le_one.trans hP1
  refine hmm.trans ?_
  have h1 : ϑ * (a ^ 2 * finrank ℝ E) / 2 ≤ lam ^ 2 / 2 * P := by
    have h2 := mul_le_mul hϑ hn (by positivity) hlam
    have h3 := mul_le_mul_of_nonneg_left hP1 (sq_nonneg lam)
    linarith only [h2, h3]
  have h2 : a ^ 2 * ‖α ω‖ ^ 2 / (2 * κ) ≤ 1 / (2 * κ₀) * P := by
    rw [one_div_mul_eq_div]
    refine div_le_div₀ hP0 ?_ (by positivity) (by linarith only [hκ])
    rw [hP]
    linarith only [(by positivity : 0 ≤ 1 + a ^ 2 * ‖b ω‖ ^ 2 + ‖B ω‖ ^ 2)]
  have h3 : ‖B ω + T‖ ^ 2 * (a ^ 2 * finrank ℝ E) / κ ≤ 2 * (1 + lam) * lam / κ₀ * P := by
    rw [div_mul_eq_mul_div]
    refine div_le_div₀ (by positivity) ?_ hκ₀ hκ
    exact (mul_le_mul hW hn (by positivity) (by positivity)).trans_eq (by ring)
  have h4 : 2 * (a ^ 2 * Fintype.card ι) + 2 * (a ^ 2 * ‖b ω‖ ^ 2) ≤ (2 * lam + 2) * P := by
    have h5 := mul_le_mul_of_nonneg_left hP1 hlam
    have h6 : a ^ 2 * ‖b ω‖ ^ 2 ≤ P := by
      rw [hP]
      linarith only [(by positivity : 0 ≤ 1 + a ^ 2 * ‖α ω‖ ^ 2 + ‖B ω‖ ^ 2)]
    linarith only [h5, h6, hm]
  have h5 := mul_le_mul_of_nonneg_left (add_le_add h4 h3) hδ
  rw [hC₁, mul_assoc]
  refine mul_le_mul (div_le_div_of_nonneg_left zero_le_two hκ₀ hκ) ?_ (by positivity)
    (by positivity)
  linarith only [h1, h2, h5]

omit [FiniteDimensional ℝ D] [MeasurableSpace D] [BorelSpace D] in
/-- The bounds of the two previous theorems as powers of one function `P` of the disorder. -/
private theorem ridge_moment_le {κ₀ lam C₁ C₂ : ℝ} (hκ₀ : 0 < κ₀) (hκ : κ₀ ≤ κ) (hδ : 0 ≤ δ)
    (hu : ∀ k, ConcaveOn ℝ Set.univ (u k)) (hu0 : ∀ k x, u k x ≤ 0)
    (hub : ∀ k x, -δ * (1 + |x|) ≤ u k x)
    (hq : ∀ x, κ * ‖x‖ ^ 2 ≤ q x) (hqϑ : ∀ x, q x ≤ ϑ * κ * ‖x‖ ^ 2)
    (hqc : ConcaveOn ℝ Set.univ fun x => κ * ‖x‖ ^ 2 - q x) (hqm : Measurable q)
    (hS : ∀ x, ‖S x‖ ≤ a * ‖x‖) (hϑ0 : 0 ≤ ϑ) (hϑ : ϑ ≤ lam) (hn : a ^ 2 * finrank ℝ E ≤ lam)
    (hm : a ^ 2 * Fintype.card ι ≤ lam) (hT : ‖T‖ ^ 2 ≤ lam)
    (hC₁ : C₁ = 2 / κ₀ * (lam ^ 2 / 2 + 1 / (2 * κ₀) + δ * (2 * lam + 2 +
      2 * (1 + lam) * lam / κ₀)))
    (hC₂ : C₂ = 3 / (2 * κ₀) * (4 * δ ^ 2 * (1 + lam) * (C₁ + β ^ 2) + δ ^ 2 * lam + γ ^ 2))
    (ω : D) {P m V : ℝ} (hP : P = 1 + a ^ 2 * ‖α ω‖ ^ 2 + a ^ 2 * ‖b ω‖ ^ 2 + ‖B ω‖ ^ 2)
    (hmm : m = ∫ x, ‖S x‖ ^ 2 ∂(volume : Measure E).tilted (ridge[u, B, T, b, α, q] ω))
    (hV : V = 3 / (2 * κ) * (2 * δ ^ 2 * ‖B ω + T‖ ^ 2 * (m + β ^ 2) +
      δ ^ 2 * (a ^ 2 * Fintype.card ι) + γ ^ 2)) :
    0 ≤ m ∧ 0 ≤ V ∧ 0 ≤ C₁ ∧ 0 ≤ C₂ ∧ (1 + 2 * V) * m ≤ (1 + 2 * C₂) * C₁ * P ^ 3 := by
  have hκ1 := hκ₀.trans_le hκ
  have hlam : 0 ≤ lam := hϑ0.trans hϑ
  have hP1 : 1 ≤ P := by rw [hP]; linarith only [(by positivity : 0 ≤ a ^ 2 * ‖α ω‖ ^ 2 +
    a ^ 2 * ‖b ω‖ ^ 2 + ‖B ω‖ ^ 2)]
  have hP0 : 0 ≤ P := zero_le_one.trans hP1
  have hC₁0 : 0 ≤ C₁ := by rw [hC₁]; positivity
  have hC₂0 : 0 ≤ C₂ := by rw [hC₂]; positivity
  have hm0 : 0 ≤ m := by rw [hmm]; exact integral_nonneg fun _ => sq_nonneg _
  have hV0 : 0 ≤ V := by rw [hV]; positivity
  have hW : ‖B ω + T‖ ^ 2 ≤ 2 * (1 + lam) * P := by
    have h1 := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (B ω) T) 2
    have h2 : ‖B ω‖ ^ 2 ≤ P := by
      rw [hP]
      linarith only [(by positivity : 0 ≤ 1 + a ^ 2 * ‖α ω‖ ^ 2 + a ^ 2 * ‖b ω‖ ^ 2)]
    have h3 := mul_le_mul_of_nonneg_left hP1 hlam
    linarith only [h1, h2, h3, hT, sq_nonneg (‖B ω‖ - ‖T‖)]
  have hmP : m ≤ C₁ * P := ridge_observable_le_mul hκ₀ hκ hδ hϑ0 hϑ hn hm hC₁ ω hP hP1 hW
    (ridge_observable_le hκ1 hδ hu hu0 hub hq hqϑ hqc hqm hS ω hmm)
  have hVP : V ≤ C₂ * P ^ 2 := by
    have hPP : P ≤ P ^ 2 := by rw [sq]; exact le_mul_of_one_le_left hP0 hP1
    have h1 : ‖B ω + T‖ ^ 2 * (m + β ^ 2) ≤ 2 * (1 + lam) * P * ((C₁ + β ^ 2) * P) := by
      refine mul_le_mul hW ?_ (by positivity) (by positivity)
      linarith only [hmP, mul_le_mul_of_nonneg_left hP1 (sq_nonneg β)]
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 * δ ^ 2)
    have h3 := mul_le_mul_of_nonneg_left hm (sq_nonneg δ)
    have h4 := mul_le_mul_of_nonneg_left (hP1.trans hPP)
      (by positivity : 0 ≤ δ ^ 2 * lam + γ ^ 2)
    rw [hV, hC₂, mul_assoc (3 / (2 * κ₀))]
    refine mul_le_mul (div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (by linarith only [hκ])) ?_ (by positivity) (by positivity)
    linarith only [h2, h3, h4]
  refine ⟨hm0, hV0, hC₁0, hC₂0, ?_⟩
  have h1 : 1 + 2 * V ≤ (1 + 2 * C₂) * P ^ 2 := by
    linarith only [hVP, one_le_pow₀ hP1 (n := 2)]
  exact (mul_le_mul h1 hmP hm0 (by positivity)).trans_eq (by ring)

omit [FiniteDimensional ℝ D] [MeasurableSpace D] [BorelSpace D] in
/-- The derivative of the energy in the disorder is measurable in the state. -/
private theorem measurable_ridgeDeriv (ω v : D) : Measurable (ridgeDeriv[u, B, T, b, α] ω v) := by
  have h1 (k : ι) : Measurable fun x : E => (B ω x + T x + b ω) k := by fun_prop
  have h2 (k : ι) : Measurable fun x : E => (B v x + b v) k := by fun_prop
  exact (Finset.measurable_sum _ fun k _ =>
    ((measurable_deriv (u k)).comp (h1 k)).mul (h2 k)).add (by fun_prop)

omit [MeasurableSpace D] [BorelSpace D] in
/-- The second moment of the observable is continuous in the disorder. -/
private theorem continuous_ridge_observable (hκ : 0 < κ) (hu : ∀ k, ConcaveOn ℝ Set.univ (u k))
    (hu0 : ∀ k x, u k x ≤ 0) (hud : ∀ k, Differentiable ℝ (u k))
    (hq : ∀ x, κ * ‖x‖ ^ 2 ≤ q x) (hqc : ConcaveOn ℝ Set.univ fun x => κ * ‖x‖ ^ 2 - q x)
    (hqm : Measurable q) (S : E →L[ℝ] F) :
    Continuous fun ω => ∫ x, ‖S x‖ ^ 2 ∂(volume : Measure E).tilted
      (ridge[u, B, T, b, α, q] ω) := by
  have hreg := ridge_regular (B := B) (T := T) (b := b) (α := α) hu hu0 hq hqc hqm
  have hBc : Continuous B := B.continuous_of_finiteDimensional
  have hbc : Continuous b := b.continuous_of_finiteDimensional
  have hαc : Continuous α := α.continuous_of_finiteDimensional
  have hec (x : E) : Continuous fun ω => ridge[u, B, T, b, α, q] ω x := by
    have h1 (k : ι) : Continuous fun ω => (B ω x + T x + b ω) k := by fun_prop
    exact ((continuous_finsetSum _ fun k _ => (hud k).continuous.comp (h1 k)).add
      (by fun_prop)).sub continuous_const
  exact continuous_integral_tilted_of_confining hκ (fun ω => (hreg ω).2.1)
    (A := fun _ => 0) (B := fun ω => ‖α ω‖) continuous_const hαc.norm (fun ω => (hreg ω).2.2) hec
    (by fun_prop) (C := ‖S‖ ^ 2) (m := 2) fun x => by
      rw [Real.norm_of_nonneg (sq_nonneg _), ← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (S.le_of_opNorm_le_of_le le_rfl
        (by linarith only)) 2

/-- The weighted moments in the two concentration bounds. -/
private theorem integral_weighted_moment_le {m V P : D → ℝ} {K : ℝ} (hmc : Continuous m)
    (hVc : Continuous V) (hPi : Integrable (fun ω => P ω ^ 3) (stdGaussian D))
    (hm : ∀ ω, 0 ≤ m ω) (hV : ∀ ω, 0 ≤ V ω) (hle : ∀ ω, (1 + 2 * V ω) * m ω ≤ K * P ω ^ 3) :
    Integrable (fun ω => (1 + 2 * V ω) * m ω) (stdGaussian D) ∧
      Integrable (fun ω => (1 + V ω) * m ω) (stdGaussian D) ∧
      ∫ ω, (1 + V ω) * m ω ∂stdGaussian D ≤ ∫ ω, (1 + 2 * V ω) * m ω ∂stdGaussian D ∧
      0 ≤ ∫ ω, (1 + 2 * V ω) * m ω ∂stdGaussian D ∧
      ∫ ω, (1 + 2 * V ω) * m ω ∂stdGaussian D ≤ K * ∫ ω, P ω ^ 3 ∂stdGaussian D := by
  have h1 (ω : D) : 0 ≤ (1 + V ω) * m ω := mul_nonneg (by linarith only [hV ω]) (hm ω)
  have h2 (ω : D) : (1 + V ω) * m ω ≤ (1 + 2 * V ω) * m ω := by
    linarith only [mul_nonneg (hV ω) (hm ω)]
  have hi : Integrable (fun ω => (1 + 2 * V ω) * m ω) (stdGaussian D) :=
    (hPi.const_mul K).mono' (by fun_prop) (.of_forall fun ω => by
      rw [Real.norm_of_nonneg ((h1 ω).trans (h2 ω))]
      exact hle ω)
  have hi' : Integrable (fun ω => (1 + V ω) * m ω) (stdGaussian D) :=
    hi.mono' (by fun_prop) (.of_forall fun ω => by
      rw [Real.norm_of_nonneg (h1 ω)]
      exact h2 ω)
  refine ⟨hi, hi', integral_mono hi' hi h2, integral_nonneg fun ω => (h1 ω).trans (h2 ω), ?_⟩
  rw [← integral_const_mul]
  exact integral_mono hi (hPi.const_mul K) hle

/-- **Concentration of quadratic observables for ridge potentials with Gaussian disorder.** Let
`S` be a linear map with `‖S x‖ ≤ a ‖x‖`, and let `P ω` be `1` plus the squared norms of the
coefficients of the energy. Then the fluctuations of `‖S x‖²` and `⟪S x, S y⟫` around their means
over the disorder and the Gibbs measure are at most `(2 a² / κ₀) (1 + 2 C₂) C₁ 𝔼 P³`. The constants
`C₁` and `C₂` depend only on bounds for the parameters. -/
theorem integral_integral_ridge_sub_sq_le {κ₀ lam C₁ C₂ : ℝ} (hκ₀ : 0 < κ₀) (hκ : κ₀ ≤ κ)
    (hδ : 0 ≤ δ) (ha : 0 ≤ a) (hu : ∀ k, ConcaveOn ℝ Set.univ (u k)) (hu0 : ∀ k x, u k x ≤ 0)
    (hub : ∀ k x, -δ * (1 + |x|) ≤ u k x) (hud : ∀ k, Differentiable ℝ (u k))
    (huδ : ∀ k x, |deriv (u k) x| ≤ δ)
    (hul : ∀ k x y, |deriv (u k) x - deriv (u k) y| ≤ δ * |x - y|)
    (hq : ∀ x, κ * ‖x‖ ^ 2 ≤ q x) (hqϑ : ∀ x, q x ≤ ϑ * κ * ‖x‖ ^ 2)
    (hqc : ConcaveOn ℝ Set.univ fun x => κ * ‖x‖ ^ 2 - q x) (hqm : Measurable q)
    (hS : ∀ x, ‖S x‖ ≤ a * ‖x‖) (hB : ∀ v x, ‖B v x‖ ≤ ‖v‖ * ‖S x‖)
    (hb : ∀ v, ‖b v‖ ≤ β * ‖v‖) (hα : ∀ v, ‖α v‖ ≤ γ * ‖v‖)
    (hϑ0 : 0 ≤ ϑ) (hϑ : ϑ ≤ lam) (hn : a ^ 2 * finrank ℝ E ≤ lam)
    (hm : a ^ 2 * Fintype.card ι ≤ lam) (hT : ‖T‖ ^ 2 ≤ lam)
    (hC₁ : C₁ = 2 / κ₀ * (lam ^ 2 / 2 + 1 / (2 * κ₀) + δ * (2 * lam + 2 +
      2 * (1 + lam) * lam / κ₀)))
    (hC₂ : C₂ = 3 / (2 * κ₀) * (4 * δ ^ 2 * (1 + lam) * (C₁ + β ^ 2) + δ ^ 2 * lam + γ ^ 2))
    {P : D → ℝ}
    (hP : ∀ ω, P ω = 1 + a ^ 2 * ‖α ω‖ ^ 2 + a ^ 2 * ‖b ω‖ ^ 2 + ‖B ω‖ ^ 2)
    (hPi : Integrable (fun ω => P ω ^ 3) (stdGaussian D)) {G : D → Measure E}
    (hG : ∀ ω, G ω = (volume : Measure E).tilted (ridge[u, B, T, b, α, q] ω)) {c c' K : ℝ}
    (hc : c = ∫ ω, ∫ x, ‖S x‖ ^ 2 ∂G ω ∂stdGaussian D)
    (hc' : c' = ∫ ω, ∫ p, ⟪S p.1, S p.2⟫ ∂(G ω).prod (G ω) ∂stdGaussian D)
    (hK : K = 2 * a ^ 2 / κ₀ * ((1 + 2 * C₂) * C₁ * ∫ ω, P ω ^ 3 ∂stdGaussian D)) :
    (Integrable (fun ω => ∫ x, (‖S x‖ ^ 2 - c) ^ 2 ∂G ω) (stdGaussian D) ∧
      ∫ ω, ∫ x, (‖S x‖ ^ 2 - c) ^ 2 ∂G ω ∂stdGaussian D ≤ K) ∧
    (Integrable (fun ω => ∫ p, (⟪S p.1, S p.2⟫ - c') ^ 2 ∂(G ω).prod (G ω)) (stdGaussian D) ∧
      ∫ ω, ∫ p, (⟪S p.1, S p.2⟫ - c') ^ 2 ∂(G ω).prod (G ω) ∂stdGaussian D ≤ K) := by
  obtain rfl : G = fun ω => (volume : Measure E).tilted (ridge[u, B, T, b, α, q] ω) := funext hG
  subst hK
  have hκ1 := hκ₀.trans_le hκ
  have hreg := ridge_regular (B := B) (T := T) (b := b) (α := α) hu hu0 hq hqc hqm
  set m : D → ℝ := fun ω => ∫ x, ‖S x‖ ^ 2 ∂(volume : Measure E).tilted (ridge[u, B, T, b, α, q] ω)
  set V : D → ℝ := fun ω => 3 / (2 * κ) * (2 * δ ^ 2 * ‖B ω + T‖ ^ 2 * (m ω + β ^ 2) +
      δ ^ 2 * (a ^ 2 * Fintype.card ι) + γ ^ 2)
  have hbd (ω : D) := ridge_moment_le (β := β) (γ := γ) hκ₀ hκ hδ hu hu0 hub hq hqϑ hqc hqm hS hϑ0
    hϑ hn hm hT hC₁ hC₂ ω (hP ω) (m := m ω) rfl (V := V ω) rfl
  have hBc : Continuous B := B.continuous_of_finiteDimensional
  have hαc : Continuous α := α.continuous_of_finiteDimensional
  have hmc : Continuous m := continuous_ridge_observable hκ1 hu hu0 hud hq hqc hqm S
  have hVc : Continuous V := by fun_prop
  set L₀ := δ * √(Fintype.card ι) * (|a| + |β|) + |γ|
  have hXb (ω v : D) (x : E) : |ridgeDeriv[u, B, T, b, α] ω v x| ≤ L₀ * ‖v‖ * (1 + ‖x‖) ^ 1 :=
    abs_ridgeDeriv_le hδ huδ hS hB hb hα ω v x
  obtain ⟨hi, hi', hI, hI0, hle⟩ := integral_weighted_moment_le hmc hVc hPi
    (fun ω => (hbd ω).1) (fun ω => (hbd ω).2.1) fun ω => (hbd ω).2.2.2.2
  have ha2 : 2 * a ^ 2 / κ ≤ 2 * a ^ 2 / κ₀ :=
    div_le_div_of_nonneg_left (by positivity) hκ₀ hκ
  have hXV (ω v : D) := variance_ridge_deriv_le (T := T) (μ := volume) hκ1 hδ ha hu hu0 huδ hul hq
    hqc hqm hS hB hb hα ω v
  have hXm (ω v : D) : Measurable (ridgeDeriv[u, B, T, b, α] ω v) :=
    measurable_ridgeDeriv ω v
  have hR := integral_integral_norm_sq_tilted_sub_sq_le (μ := volume) hκ1 hκ1
    (fun ω => (hreg ω).1) (fun ω => (hreg ω).2.1) (A := fun _ => 0) continuous_const hαc.norm
    (L := fun _ => L₀) continuous_const hVc (fun _ => by positivity) (fun ω => (hbd ω).2.1)
    (fun ω => (hreg ω).2.2) (hasDerivAt_ridge hud) hXm hXb hXV S hS hi' hc
  have hQ := integral_integral_inner_tilted_sub_sq_le (μ := volume) hκ1 hκ1
    (fun ω => (hreg ω).1) (fun ω => (hreg ω).2.1) (A := fun _ => 0) continuous_const hαc.norm
    (L := fun _ => L₀) continuous_const hVc (fun _ => by positivity) (fun ω => (hbd ω).2.1)
    (fun ω => (hreg ω).2.2) (hasDerivAt_ridge hud) hXm hXb hXV S hS hi (fun _ => rfl) hc'
  refine ⟨⟨hR.1, hR.2.trans ?_⟩, ⟨hQ.1, hQ.2.trans ?_⟩⟩
  · exact (mul_le_mul_of_nonneg_left hI (by positivity)).trans
      (mul_le_mul ha2 hle hI0 (by positivity))
  · refine mul_le_mul (le_trans ?_ ha2) hle hI0 (by positivity)
    exact div_le_div_of_nonneg_right (by linarith only [sq_nonneg a]) hκ1.le

end ProbabilityTheory
