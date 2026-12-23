/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Data.Int.Order.Units
public import LeanMachineLearning.ForMathlib.Probability.Moments.EfronSteinBernoulliSum
public import Mathlib.Probability.CentralLimitTheorem
public import Mathlib.Probability.Independence.InfinitePi
public import LeanMachineLearning.ForMathlib.Probability.ExchangeableMixture
public import LeanMachineLearning.ForMathlib.Probability.IidCoordinates
public import Mathlib.Analysis.Calculus.MeanValue

/-!
# The Gaussian Poincaré inequality from the Rademacher bound and the central limit theorem

Krzakala--Zdeborová, Exercise 2.1, item 5.  For i.i.d. signs `ω_k` with `P (ω_k = ±1) = 1/2` on
the sequence space `ℕ → ℤˣ`, the Efron--Stein bound for a function of the first `m + 1` signs
(`variance_comp_sum_rademacher_le`) reads
`Var f(Z_{m+1}) ≤ (m+1)/4 𝔼 (f(Z_{m+1} - ω_m h + h) - f(Z_{m+1} - ω_m h - h))²`
with `Z_n = n^{-1/2} ∑_{k<n} ω_k` and `h = (m+1)^{-1/2}`.  If `f'` is bounded and Lipschitz, the
mean value theorem replaces the right side by `𝔼 f'(Z_{m+1})² + O(h)`
(`abs_sq_slope_sub_sq_deriv_le`), and the central limit theorem
(`tendstoInDistribution_inv_sqrt_mul_sum_rademacher`, from Mathlib) passes to the limit.

* `variance_gaussianReal_le_integral_sq_deriv_of_bounded`: `Var f(X) ≤ 𝔼 f'(X)²` for
  `X ∼ N(0, 1)` and `f` bounded with bounded Lipschitz derivative.

The direct and more general statement, for any locally Lipschitz function on a finite-dimensional
inner product space, is `memLp_and_variance_le_integral_norm_fderiv_sq_stdGaussian` in
`GaussianPoincare.lean`, and `memLp_and_variance_le_integral_sq_deriv_gaussianReal` is its
one-dimensional case. This file is the route of the notes. It is kept separate because it needs the
central limit theorem.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Function Filter Topology unitInterval
open scoped NNReal

namespace ProbabilityTheory

/-- The increment of a function with bounded Lipschitz derivative over a short interval is a
difference quotient of the derivative: if `|u - v| ≤ h`, then
`|(f (u + h) - f (u - h))² / (4 h²) - f'(v)²| ≤ 4 M L h`. -/
theorem abs_sq_slope_sub_sq_deriv_le {f : ℝ → ℝ} (hf : Differentiable ℝ f) {M L : ℝ≥0}
    (hM : ∀ x, |deriv f x| ≤ M) (hL : LipschitzWith L (deriv f)) {h : ℝ} (hh : 0 < h)
    {u v : ℝ} (huv : |u - v| ≤ h) :
    |(f (u + h) - f (u - h)) ^ 2 / (4 * h ^ 2) - deriv f v ^ 2| ≤ 4 * M * L * h := by
  obtain ⟨ξ, hξ, hξ'⟩ := exists_deriv_eq_slope f (show u - h < u + h by linarith)
    hf.continuous.continuousOn hf.differentiableOn
  have hslope : (f (u + h) - f (u - h)) ^ 2 / (4 * h ^ 2) = deriv f ξ ^ 2 := by
    rw [hξ', show u + h - (u - h) = 2 * h by ring, div_pow, mul_pow]
    norm_num
  rw [hslope]
  have hξv : |ξ - v| ≤ 2 * h := by
    rw [abs_le] at huv ⊢
    constructor <;> linarith [hξ.1, hξ.2, huv.1, huv.2]
  have h1 : |deriv f ξ - deriv f v| ≤ L * (2 * h) := by
    have := hL.dist_le_mul ξ v
    rw [Real.dist_eq, Real.dist_eq] at this
    exact this.trans (mul_le_mul_of_nonneg_left hξv L.val_nonneg)
  have h2 : |deriv f ξ + deriv f v| ≤ 2 * M := by
    have := abs_add_le (deriv f ξ) (deriv f v)
    linarith [hM ξ, hM v]
  calc |deriv f ξ ^ 2 - deriv f v ^ 2| = |deriv f ξ - deriv f v| * |deriv f ξ + deriv f v| := by
        rw [← abs_mul]; congr 1; ring
    _ ≤ (L * (2 * h)) * (2 * M) := mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
    _ = 4 * M * L * h := by ring

section Rademacher

/-- The Rademacher law on `ℤˣ`: `±1` with probability `1/2` each. -/
noncomputable def rademacher : Measure ℤˣ := Ber((1 : ℤˣ), -1, ⟨1 / 2, by norm_num, by norm_num⟩)

theorem rademacher_def :
    rademacher = Ber((1 : ℤˣ), -1, ⟨1 / 2, by norm_num, by norm_num⟩) := rfl

instance : IsProbabilityMeasure rademacher := by rw [rademacher_def]; infer_instance

@[simp]
theorem integral_rademacher (g : ℤˣ → ℝ) : ∫ u, g u ∂rademacher = (g 1 + g (-1)) / 2 := by
  rw [rademacher_def, integral_bernoulliMeasure]
  simp only [smul_eq_mul]
  simp
  ring

/-- The Rademacher law on `ℝ`, as an image of the law on `ℤˣ`, is a probability measure. -/
instance : IsProbabilityMeasure (rademacher.map fun u : ℤˣ => ((u : ℤ) : ℝ)) :=
  (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance

/-- The Rademacher law on `ℝ` is carried by `1` and `-1`. -/
theorem ae_map_rademacher_eq_or_eq_neg :
    ∀ᵐ x ∂rademacher.map fun u : ℤˣ => ((u : ℤ) : ℝ), x = 1 ∨ x = -1 := by
  refine (ae_map_iff (by fun_prop) ((measurableSet_singleton 1).union
    (measurableSet_singleton (-1)))).2 (ae_of_all _ fun u => ?_)
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

/-- The mean of a real function under the `±1`-valued Rademacher law on `ℝ` is the average of its
values at `±1`. The function is arbitrary, since `ℤˣ → ℝ` is a measurable embedding. -/
theorem integral_map_rademacher (g : ℝ → ℝ) :
    ∫ x, g x ∂(rademacher.map fun u : ℤˣ => ((u : ℤ) : ℝ)) = (g 1 + g (-1)) / 2 := by
  have he : MeasurableEmbedding fun u : ℤˣ => ((u : ℤ) : ℝ) :=
    .of_measurable_inverse (by fun_prop) (Set.toFinite _).measurableSet
      (g := fun x => if x = 1 then 1 else -1)
      (Measurable.ite (measurableSet_singleton 1) measurable_const measurable_const) fun u => by
        rcases Int.units_eq_one_or u with rfl | rfl <;> norm_num
  rw [he.integral_map, integral_rademacher fun u => g ((u : ℤ) : ℝ)]
  simp

/-- **Efron--Stein for the first `m + 1` signs of an infinite sequence** (Exercise 2.1, item 4,
on one probability space): `Var f(a S_{m+1}) ≤ (m+1)/4 𝔼 (f(a S_m + a) - f(a S_m - a))²`. -/
theorem variance_comp_sum_rademacher_le (f : ℝ → ℝ) (a : ℝ) (m : ℕ) :
    Var[fun ω => f (a * ∑ k ∈ Finset.range (m + 1), ((ω k : ℤ) : ℝ));
        Measure.infinitePi fun _ : ℕ => rademacher] ≤
      (m + 1) / 4 * ∫ ω, (f (a * ∑ k ∈ Finset.range m, ((ω k : ℤ) : ℝ) + a) -
        f (a * ∑ k ∈ Finset.range m, ((ω k : ℤ) : ℝ) - a)) ^ 2
          ∂Measure.infinitePi fun _ : ℕ => rademacher := by
  have h := variance_comp_sum_pi_bernoulli_le (p := ⟨1 / 2, by norm_num, by norm_num⟩) f a m
  change Var[_; Measure.pi fun _ : Fin (m + 1) => rademacher] ≤ _ * ∫ τ : Fin m → ℤˣ, _
    ∂Measure.pi fun _ : Fin m => rademacher at h
  rw [← (Measure.measurePreserving_prefixMap rademacher (m + 1)).map_eq,
    ← (Measure.measurePreserving_prefixMap rademacher m).map_eq, variance_map, integral_map] at h
  · convert h using 2
    · funext ω
      simp [Fin.sum_univ_eq_sum_range (fun i => ((ω i : ℤ) : ℝ)) (m + 1)]
    · norm_num; ring
    · refine integral_congr_ae (ae_of_all _ fun x => ?_)
      simp [Fin.sum_univ_eq_sum_range (fun i => ((x i : ℤ) : ℝ)) m]
  all_goals first
    | exact (Measurable.of_eval fun i => measurable_pi_apply _).aemeasurable
    | exact (measurable_of_finite _).aestronglyMeasurable
    | exact (measurable_of_finite _).aemeasurable

/-- A function of one sign has the Rademacher mean. -/
theorem integral_comp_eval_rademacher (g : ℝ → ℝ) (k : ℕ) :
    ∫ ω, g ((ω k : ℤ) : ℝ) ∂(Measure.infinitePi fun _ : ℕ => rademacher) =
      (g 1 + g (-1)) / 2 := by
  have h := (measurePreserving_eval_infinitePi (fun _ : ℕ => rademacher) k).map_eq
  have := integral_map (μ := Measure.infinitePi fun _ : ℕ => rademacher)
    (measurable_pi_apply k).aemeasurable
    (measurable_of_finite fun u : ℤˣ => g ((u : ℤ) : ℝ)).aestronglyMeasurable
  rw [h] at this
  rw [← this, integral_rademacher]
  simp

/-- **The central limit theorem for Rademacher sums:** `n^{-1/2} ∑_{k<n} ω_k → N(0, 1)` in
distribution. -/
theorem tendstoInDistribution_inv_sqrt_mul_sum_rademacher :
    MeasureTheory.TendstoInDistribution
      (fun (n : ℕ) (ω : ℕ → ℤˣ) => (√(n : ℝ))⁻¹ * ∑ k ∈ Finset.range n, ((ω k : ℤ) : ℝ))
      atTop (id : ℝ → ℝ)
      (fun _ => Measure.infinitePi fun _ : ℕ => rademacher) (gaussianReal 0 1) := by
  set P : Measure (ℕ → ℤˣ) := Measure.infinitePi fun _ : ℕ => rademacher with hP
  set X : ℕ → (ℕ → ℤˣ) → ℝ := fun k ω => ((ω k : ℤ) : ℝ) with hXdef
  have hXm : ∀ k, Measurable (X k) := fun k => by fun_prop
  have hX0 : ∫ ω, X 0 ω ∂P = 0 := by
    have := integral_comp_eval_rademacher id 0
    simpa [hXdef, hP] using this
  have hvar : Var[X 0; P] = 1 := by
    rw [variance_of_integral_eq_zero (hXm 0).aemeasurable hX0]
    have := integral_comp_eval_rademacher (fun x => x ^ 2) 0
    rw [hP]
    simp only [hXdef]
    rw [this]
    norm_num
  have hY : HasLaw (id : ℝ → ℝ) (gaussianReal 0 Var[X 0; P].toNNReal) (gaussianReal 0 1) := by
    rw [hvar]
    simp
  have hX : MemLp (X 0) 2 P :=
    MemLp.of_bound (hXm 0).aestronglyMeasurable 1
      (ae_of_all _ fun ω => by simp [hXdef, abs_unit_intCast])
  have hindep : iIndepFun X P :=
    iIndepFun_infinitePi (P := fun _ : ℕ => rademacher)
      (X := fun _ (u : ℤˣ) => ((u : ℤ) : ℝ)) fun _ => measurable_of_finite _
  have hident : ∀ i, IdentDistrib (X i) (X 0) P P := fun i =>
    identDistrib_comp_eval_infinitePi (f := fun u : ℤˣ => ((u : ℤ) : ℝ)) rademacher
      (measurable_of_finite _) i 0
  have := tendstoInDistribution_inv_sqrt_mul_sum_sub hY hX hindep hident
  have hfun : (fun (n : ℕ) (ω : ℕ → ℤˣ) =>
      (√(n : ℝ))⁻¹ * ∑ k ∈ Finset.range n, ((ω k : ℤ) : ℝ)) =
      fun (n : ℕ) (ω : ℕ → ℤˣ) =>
        (√(n : ℝ))⁻¹ * (∑ k ∈ Finset.range n, X k ω - n * ∫ x, X 0 x ∂P) := by
    funext n ω
    rw [hX0]
    simp [hXdef]
  rw [hfun]
  exact this

/-- Weak convergence of the normalized Rademacher sums, for bounded continuous test functions. -/
theorem tendsto_integral_comp_inv_sqrt_mul_sum_rademacher {g : ℝ → ℝ} (hg : Continuous g)
    {C : ℝ} (hC : ∀ x, |g x| ≤ C) :
    Tendsto (fun n : ℕ => ∫ ω, g ((√(n : ℝ))⁻¹ * ∑ k ∈ Finset.range n, ((ω k : ℤ) : ℝ))
        ∂Measure.infinitePi fun _ : ℕ => rademacher)
      atTop (𝓝 (∫ x, g x ∂gaussianReal 0 1)) := by
  have := (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ
    (fun n : ℕ => (show Measurable fun ω : ℕ → ℤˣ =>
        (√(n : ℝ))⁻¹ * ∑ k ∈ Finset.range n, ((ω k : ℤ) : ℝ) by
      fun_prop).aemeasurable) aemeasurable_id).1
    tendstoInDistribution_inv_sqrt_mul_sum_rademacher
    (BoundedContinuousFunction.ofNormedAddCommGroup g hg C fun x => by simpa using hC x)
  simpa using this

/-- The Gaussian Poincaré inequality from the Rademacher bound and the central limit theorem for
*bounded* `f`. If `f` is bounded and differentiable with a bounded Lipschitz derivative, then
`Var f(X) ≤ 𝔼 f'(X)²` for `X ∼ N(0, 1)`. The boundedness is removed by truncation in
`variance_gaussianReal_le_integral_sq_deriv`. -/
theorem variance_gaussianReal_le_integral_sq_deriv_of_bounded {f : ℝ → ℝ}
    (hf : Differentiable ℝ f) {B : ℝ} (hB : ∀ x, |f x| ≤ B) {M L : ℝ≥0} (hM : ∀ x, |deriv f x| ≤ M)
    (hL : LipschitzWith L (deriv f)) :
    Var[f; gaussianReal 0 1] ≤ ∫ x, deriv f x ^ 2 ∂gaussianReal 0 1 := by
  set P : Measure (ℕ → ℤˣ) := Measure.infinitePi fun _ : ℕ => rademacher with hP
  have hfc : Continuous f := hf.continuous
  have hdc : Continuous (deriv f) := hL.continuous
  set S : ℕ → (ℕ → ℤˣ) → ℝ := fun n ω => ∑ k ∈ Finset.range n, ((ω k : ℤ) : ℝ) with hSdef
  set Z : ℕ → (ℕ → ℤˣ) → ℝ := fun n ω => (√(n : ℝ))⁻¹ * S n ω with hZdef
  set h : ℕ → ℝ := fun m => (√((m + 1 : ℕ) : ℝ))⁻¹ with hh
  have hhpos : ∀ m, 0 < h m := fun m => by
    simp only [hh]; positivity
  have hhsq : ∀ m, h m ^ 2 = 1 / ((m : ℝ) + 1) := fun m => by
    simp only [hh, inv_pow]
    rw [Real.sq_sqrt (by positivity)]
    push_cast
    simp
  have hZ : ∀ m ω, Z (m + 1) ω = h m * S (m + 1) ω := fun m ω => rfl
  have hmS : ∀ k, Measurable (S k) := fun k => by simp only [hSdef]; fun_prop
  have hmZ : ∀ n, Measurable (Z n) := fun n => (hmS n).const_mul _
  -- the finite-`n` inequality
  have key : ∀ m, Var[fun ω => f (Z (m + 1) ω); P] ≤
      ∫ ω, deriv f (Z (m + 1) ω) ^ 2 ∂P + 4 * M * L * h m := by
    intro m
    have hv := variance_comp_sum_rademacher_le f (h m) m
    have hpt : ∀ ω, ((m : ℝ) + 1) / 4 *
        (f (h m * S m ω + h m) - f (h m * S m ω - h m)) ^ 2 ≤
        deriv f (Z (m + 1) ω) ^ 2 + 4 * M * L * h m := by
      intro ω
      have hS : S (m + 1) ω = S m ω + ((ω m : ℤ) : ℝ) := by
        simp [hSdef, Finset.sum_range_succ]
      have huv : |h m * S m ω - Z (m + 1) ω| ≤ h m := by
        rw [hZ, hS]
        calc |h m * S m ω - h m * (S m ω + ((ω m : ℤ) : ℝ))|
            = h m * |((ω m : ℤ) : ℝ)| := by
              rw [← mul_sub, abs_mul, abs_of_pos (hhpos m)]
              simp [abs_neg]
          _ = h m := by rw [abs_unit_intCast, mul_one]
          _ ≤ h m := le_rfl
      have h1 := abs_sq_slope_sub_sq_deriv_le hf hM hL (hhpos m) huv
      have e : ((m : ℝ) + 1) / 4 = 1 / (4 * h m ^ 2) := by
        rw [hhsq]; field_simp
      have h2 := (abs_le.1 h1).2
      calc ((m : ℝ) + 1) / 4 *
            (f (h m * S m ω + h m) - f (h m * S m ω - h m)) ^ 2
          = (f (h m * S m ω + h m) - f (h m * S m ω - h m)) ^ 2 / (4 * h m ^ 2) := by
            rw [e]; ring
        _ ≤ _ := by linarith
    have hmeas : ∀ c : ℝ, Measurable fun ω => f (h m * S m ω + c) :=
      fun c => hfc.measurable.comp (((hmS m).const_mul _).add_const _)
    have hmZm : Measurable fun ω => deriv f (Z (m + 1) ω) :=
      hdc.measurable.comp (hmZ _)
    have i1 : Integrable (fun ω => ((m : ℝ) + 1) / 4 *
        (f (h m * S m ω + h m) - f (h m * S m ω - h m)) ^ 2) P := by
      refine Integrable.of_bound (C := ((m : ℝ) + 1) / 4 * (2 * B) ^ 2)
        (measurable_const.mul
          (((hmeas _).sub (by simpa [sub_eq_add_neg] using hmeas (-h m))).pow_const 2)
            ).aestronglyMeasurable
        (ae_of_all _ fun ω => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity), abs_pow]
      refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) ?_ 2) (by positivity)
      calc _ ≤ |f (h m * S m ω + h m)| + |f (h m * S m ω - h m)| := abs_sub _ _
        _ ≤ 2 * B := by linarith [hB (h m * S m ω + h m), hB (h m * S m ω - h m)]
    have i3 : Integrable (fun ω => deriv f (Z (m + 1) ω) ^ 2) P :=
      Integrable.of_bound (C := (M : ℝ) ^ 2) (hmZm.pow_const 2).aestronglyMeasurable
        (ae_of_all _ fun ω => by
          rw [Real.norm_eq_abs, abs_pow]
          exact pow_le_pow_left₀ (abs_nonneg _) (hM _) 2)
    calc Var[fun ω => f (Z (m + 1) ω); P]
        ≤ ((m : ℝ) + 1) / 4 * ∫ ω, (f (h m * S m ω + h m) -
            f (h m * S m ω - h m)) ^ 2 ∂P := hv
      _ = ∫ ω, ((m : ℝ) + 1) / 4 * (f (h m * S m ω + h m) -
            f (h m * S m ω - h m)) ^ 2 ∂P := (integral_const_mul _ _).symm
      _ ≤ ∫ ω, (deriv f (Z (m + 1) ω) ^ 2 + 4 * M * L * h m) ∂P :=
          integral_mono i1 (i3.add (integrable_const _)) hpt
      _ = _ := by rw [integral_add i3 (integrable_const _)]; simp
  -- the limit
  have hshift : ∀ {g : ℝ → ℝ} (hg : Continuous g) {C : ℝ} (hC : ∀ x, |g x| ≤ C),
      Tendsto (fun m : ℕ => ∫ ω, g (Z (m + 1) ω) ∂P) atTop
        (𝓝 (∫ x, g x ∂gaussianReal 0 1)) := fun {_} hg {_} hC =>
    (tendsto_add_atTop_iff_nat 1).2 (tendsto_integral_comp_inv_sqrt_mul_sum_rademacher hg hC)
  have hA : Tendsto (fun m : ℕ => Var[fun ω => f (Z (m + 1) ω); P]) atTop
      (𝓝 Var[f; gaussianReal 0 1]) := by
    have e1 := hshift (g := fun x => f x ^ 2) (hfc.pow 2) (C := B ^ 2) fun x => by
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hB x) 2
    have e2 := hshift (g := f) hfc hB
    have hL2 {Ω : Type} [MeasurableSpace Ω] (Q : Measure Ω) [IsProbabilityMeasure Q] {Z : Ω → ℝ}
        (hZ : Measurable Z) : MemLp (fun ω => f (Z ω)) 2 Q :=
      MemLp.of_bound (hfc.measurable.comp hZ).aestronglyMeasurable B
        (ae_of_all _ fun _ => by simpa using hB _)
    rw [variance_eq_sub (X := f) (hL2 (gaussianReal 0 1) measurable_id)]
    refine (e1.sub (e2.pow 2)).congr fun m => ?_
    rw [variance_eq_sub (hL2 P (hmZ _))]
    rfl
  have hh0 : Tendsto h atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)))
  have hC : Tendsto (fun m : ℕ => ∫ ω, deriv f (Z (m + 1) ω) ^ 2 ∂P +
      4 * M * L * h m) atTop (𝓝 (∫ x, deriv f x ^ 2 ∂gaussianReal 0 1 + 0)) := by
    have e := hshift (g := fun x => deriv f x ^ 2) (hdc.pow 2) (C := (M : ℝ) ^ 2) fun x => by
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hM x) 2
    simpa using e.add (hh0.const_mul (4 * (M : ℝ) * L))
  rw [add_zero] at hC
  exact le_of_tendsto_of_tendsto' hA hC key

end Rademacher

end ProbabilityTheory
