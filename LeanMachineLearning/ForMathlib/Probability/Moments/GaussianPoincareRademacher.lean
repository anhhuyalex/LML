/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Moments.EfronSteinBernoulliSum
public import Mathlib.Probability.CentralLimitTheorem
public import Mathlib.Probability.Independence.InfinitePi
public import LeanMachineLearning.ForMathlib.Probability.IidCoordinates
public import Mathlib.Analysis.Calculus.MeanValue

/-!
# The Gaussian Poincaré inequality from the Rademacher bound and the central limit theorem

Krzakala--Zdeborová, Exercise 2.1, item 5.  For i.i.d. signs `ω_k` with `P (ω_k = ±1) = 1/2` on
the sequence space `ℕ → ℤˣ`, the Efron--Stein bound for a function of the first `m + 1` signs
(`variance_comp_signSum_le`) reads
`Var f(Z_{m+1}) ≤ (m+1)/4 𝔼 (f(Z_{m+1} - ω_m h + h) - f(Z_{m+1} - ω_m h - h))²`
with `Z_n = n^{-1/2} ∑_{k<n} ω_k` and `h = (m+1)^{-1/2}`.  If `f'` is bounded and Lipschitz, the
mean value theorem replaces the right side by `𝔼 f'(Z_{m+1})² + O(h)`
(`abs_sq_slope_sub_sq_deriv_le`), and the central limit theorem
(`tendstoInDistribution_normalizedSignSum`, from Mathlib) passes to the limit.

* `variance_gaussianReal_le_integral_sq_deriv_of_bounded`: `Var f(X) ≤ 𝔼 f'(X)²` for
  `X ∼ N(0, 1)` and `f` bounded with bounded Lipschitz derivative.
* `variance_gaussianReal_le_integral_sq_deriv`: the same for `f` of linear growth (bounded
  Lipschitz derivative), by truncation `R arctan (f / R)` and `R → ∞`.

The direct and more general statement (any locally Lipschitz function on a finite-dimensional
inner product space) is `memLp_and_variance_le_integral_norm_fderiv_sq_stdGaussian` in
`GaussianPoincare.lean`; this file is the route of the notes, and it is kept separate because it
needs the central limit theorem.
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
    exact this.trans (mul_le_mul_of_nonneg_left hξv L.2)
  have h2 : |deriv f ξ + deriv f v| ≤ 2 * M := by
    have := abs_add_le (deriv f ξ) (deriv f v)
    linarith [hM ξ, hM v]
  calc |deriv f ξ ^ 2 - deriv f v ^ 2| = |deriv f ξ - deriv f v| * |deriv f ξ + deriv f v| := by
        rw [← abs_mul]; congr 1; ring
    _ ≤ (L * (2 * h)) * (2 * M) := mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
    _ = 4 * M * L * h := by ring

section Rademacher

variable (ν : Measure ℤˣ) [IsProbabilityMeasure ν]

/-- The first `n` coordinates of an i.i.d. sequence are i.i.d. -/
theorem map_infinitePi_fin (n : ℕ) :
    (Measure.infinitePi fun _ : ℕ => ν).map (fun ω (i : Fin n) => ω i) =
      Measure.pi fun _ : Fin n => ν := by
  rw [Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : ℕ => ν) (f := ((↑) : Fin n → ℕ))
    Fin.val_injective, Measure.infinitePi_eq_pi]

/-- The Rademacher law on `ℤˣ`: `±1` with probability `1/2` each. -/
noncomputable def rademacher : Measure ℤˣ := Ber((1 : ℤˣ), -1, ⟨1 / 2, by norm_num, by norm_num⟩)

instance : IsProbabilityMeasure rademacher := by unfold rademacher; infer_instance

/-- The partial sum `∑_{k < n} ω_k` of a sequence of signs. -/
def signSum (n : ℕ) (ω : ℕ → ℤˣ) : ℝ := ∑ k ∈ Finset.range n, ((ω k : ℤ) : ℝ)

theorem measurable_signSum (n : ℕ) : Measurable (signSum n) := by
  unfold signSum
  exact Finset.measurable_sum _ fun k _ => (measurable_of_finite fun u : ℤˣ => ((u : ℤ) : ℝ)).comp
    (measurable_pi_apply k)

/-- **Efron--Stein for the first `m + 1` signs of an infinite sequence** (Exercise 2.1, item 4,
on one probability space): `Var f(a S_{m+1}) ≤ (m+1)/4 𝔼 (f(a S_m + a) - f(a S_m - a))²`. -/
theorem variance_comp_signSum_le (f : ℝ → ℝ) (a : ℝ) (m : ℕ) :
    Var[fun ω => f (a * signSum (m + 1) ω); Measure.infinitePi fun _ : ℕ => rademacher] ≤
      (m + 1) / 4 * ∫ ω, (f (a * signSum m ω + a) - f (a * signSum m ω - a)) ^ 2
        ∂Measure.infinitePi fun _ : ℕ => rademacher := by
  have h := variance_comp_sum_pi_bernoulli_le (p := ⟨1 / 2, by norm_num, by norm_num⟩) f a m
  change Var[_; Measure.pi fun _ : Fin (m + 1) => rademacher] ≤ _ * ∫ τ : Fin m → ℤˣ, _
    ∂Measure.pi fun _ : Fin m => rademacher at h
  rw [← map_infinitePi_fin rademacher (m + 1), ← map_infinitePi_fin rademacher m,
    variance_map, integral_map] at h
  · convert h using 2
    · funext ω
      simp [signSum, Fin.sum_univ_eq_sum_range (fun i => ((ω i : ℤ) : ℝ)) (m + 1)]
    · norm_num; ring
    · refine integral_congr_ae (ae_of_all _ fun x => ?_)
      simp [signSum, Fin.sum_univ_eq_sum_range (fun i => ((x i : ℤ) : ℝ)) m]
  all_goals first
    | exact (Measurable.of_eval fun i => measurable_pi_apply _).aemeasurable
    | exact (measurable_of_finite _).aestronglyMeasurable
    | exact (measurable_of_finite _).aemeasurable

/-- The `k`-th sign as a real random variable. -/
def signCoord (k : ℕ) (ω : ℕ → ℤˣ) : ℝ := ((ω k : ℤ) : ℝ)

/-- The normalized sum `Z_n = n^{-1/2} ∑_{k<n} ω_k`. -/
noncomputable def normalizedSignSum (n : ℕ) (ω : ℕ → ℤˣ) : ℝ := (√(n : ℝ))⁻¹ * signSum n ω

theorem measurable_signCoord (k : ℕ) : Measurable (signCoord k) :=
  (measurable_of_finite fun u : ℤˣ => ((u : ℤ) : ℝ)).comp (measurable_pi_apply k)

theorem measurable_normalizedSignSum (n : ℕ) : Measurable (normalizedSignSum n) :=
  measurable_const.mul (measurable_signSum n)

/-- A function of one sign has the Rademacher mean. -/
theorem integral_comp_signCoord (g : ℝ → ℝ) (k : ℕ) :
    ∫ ω, g (signCoord k ω) ∂(Measure.infinitePi fun _ : ℕ => rademacher) =
      (1 / 2) * g 1 + (1 / 2) * g (-1) := by
  have h := (measurePreserving_eval_infinitePi (fun _ : ℕ => rademacher) k).map_eq
  have := integral_map (μ := Measure.infinitePi fun _ : ℕ => rademacher)
    (measurable_pi_apply k).aemeasurable
    (measurable_of_finite fun u : ℤˣ => g ((u : ℤ) : ℝ)).aestronglyMeasurable
  rw [h] at this
  unfold signCoord
  rw [← this]
  simp only [rademacher, integral_bernoulliMeasure, smul_eq_mul]
  simp
  norm_num

theorem integral_signCoord (k : ℕ) :
    ∫ ω, signCoord k ω ∂(Measure.infinitePi fun _ : ℕ => rademacher) = 0 := by
  simpa using integral_comp_signCoord id k

theorem variance_signCoord (k : ℕ) :
    Var[signCoord k; Measure.infinitePi fun _ : ℕ => rademacher] = 1 := by
  rw [variance_of_integral_eq_zero (measurable_signCoord k).aemeasurable (integral_signCoord k)]
  have := integral_comp_signCoord (fun x => x ^ 2) k
  rw [this]
  norm_num

theorem abs_signCoord (k : ℕ) (ω : ℕ → ℤˣ) : |signCoord k ω| = 1 := by
  unfold signCoord
  rcases Int.units_eq_one_or (ω k) with h | h <;> simp [h]

/-- **The central limit theorem for Rademacher sums:** `n^{-1/2} ∑_{k<n} ω_k → N(0, 1)` in
distribution. -/
theorem tendstoInDistribution_normalizedSignSum :
    MeasureTheory.TendstoInDistribution normalizedSignSum atTop (id : ℝ → ℝ)
      (fun _ => Measure.infinitePi fun _ : ℕ => rademacher) (gaussianReal 0 1) := by
  set P : Measure (ℕ → ℤˣ) := Measure.infinitePi fun _ : ℕ => rademacher with hP
  have hY : HasLaw (id : ℝ → ℝ) (gaussianReal 0 Var[signCoord 0; P].toNNReal)
      (gaussianReal 0 1) := by
    rw [variance_signCoord]
    simp
  have hX : MemLp (signCoord 0) 2 P :=
    MemLp.of_bound (measurable_signCoord 0).aestronglyMeasurable 1
      (ae_of_all _ fun ω => by simp [abs_signCoord])
  have hindep : iIndepFun signCoord P :=
    iIndepFun_infinitePi (P := fun _ : ℕ => rademacher)
      (X := fun _ (u : ℤˣ) => ((u : ℤ) : ℝ)) fun _ => measurable_of_finite _
  have hident : ∀ i, IdentDistrib (signCoord i) (signCoord 0) P P := fun i =>
    identDistrib_comp_eval_infinitePi (f := fun u : ℤˣ => ((u : ℤ) : ℝ)) rademacher
      (measurable_of_finite _) i
  have := tendstoInDistribution_inv_sqrt_mul_sum_sub hY hX hindep hident
  have hfun : normalizedSignSum = fun (n : ℕ) (ω : ℕ → ℤˣ) =>
      (√(n : ℝ))⁻¹ * (∑ k ∈ Finset.range n, signCoord k ω - n * ∫ x, signCoord 0 x ∂P) := by
    funext n ω
    rw [integral_signCoord]
    simp [normalizedSignSum, signSum, signCoord]
  rw [hfun]
  exact this

/-- Weak convergence of the normalized Rademacher sums, for bounded continuous test functions. -/
theorem tendsto_integral_comp_normalizedSignSum {g : ℝ → ℝ} (hg : Continuous g) {C : ℝ}
    (hC : ∀ x, |g x| ≤ C) :
    Tendsto (fun n => ∫ ω, g (normalizedSignSum n ω) ∂Measure.infinitePi fun _ : ℕ => rademacher)
      atTop (𝓝 (∫ x, g x ∂gaussianReal 0 1)) := by
  have := (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ
    (fun n => (measurable_normalizedSignSum n).aemeasurable) aemeasurable_id).1
    tendstoInDistribution_normalizedSignSum
    (BoundedContinuousFunction.ofNormedAddCommGroup g hg C fun x => by simpa using hC x)
  simpa using this

/-- The variance of a bounded measurable function on a probability space. -/
theorem variance_eq_integral_sq_sub_sq {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω}
    [IsProbabilityMeasure Q] {φ : Ω → ℝ} (hφ : Measurable φ) {B : ℝ} (hB : ∀ x, |φ x| ≤ B) :
    Var[φ; Q] = ∫ x, φ x ^ 2 ∂Q - (∫ x, φ x ∂Q) ^ 2 := by
  have := variance_eq_sub (MemLp.of_bound (μ := Q) hφ.aestronglyMeasurable B
    (ae_of_all _ fun x => by simpa using hB x))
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
  set h : ℕ → ℝ := fun m => (√((m + 1 : ℕ) : ℝ))⁻¹ with hh
  have hhpos : ∀ m, 0 < h m := fun m => by
    simp only [hh]; positivity
  have hhsq : ∀ m, h m ^ 2 = 1 / ((m : ℝ) + 1) := fun m => by
    simp only [hh, inv_pow]
    rw [Real.sq_sqrt (by positivity)]
    push_cast
    simp
  have hZ : ∀ m ω, normalizedSignSum (m + 1) ω = h m * signSum (m + 1) ω := fun m ω => rfl
  have hmS : ∀ k, Measurable (signSum k) := measurable_signSum
  have hmZ : ∀ n, Measurable (normalizedSignSum n) := measurable_normalizedSignSum
  -- the finite-`n` inequality
  have key : ∀ m, Var[fun ω => f (normalizedSignSum (m + 1) ω); P] ≤
      ∫ ω, deriv f (normalizedSignSum (m + 1) ω) ^ 2 ∂P + 4 * M * L * h m := by
    intro m
    have hv := variance_comp_signSum_le f (h m) m
    have hpt : ∀ ω, ((m : ℝ) + 1) / 4 *
        (f (h m * signSum m ω + h m) - f (h m * signSum m ω - h m)) ^ 2 ≤
        deriv f (normalizedSignSum (m + 1) ω) ^ 2 + 4 * M * L * h m := by
      intro ω
      have hS : signSum (m + 1) ω = signSum m ω + signCoord m ω := by
        simp [signSum, signCoord, Finset.sum_range_succ]
      have huv : |h m * signSum m ω - normalizedSignSum (m + 1) ω| ≤ h m := by
        rw [hZ, hS]
        calc |h m * signSum m ω - h m * (signSum m ω + signCoord m ω)|
            = h m * |signCoord m ω| := by
              rw [← mul_sub, abs_mul, abs_of_pos (hhpos m)]
              simp [abs_neg]
          _ = h m := by rw [abs_signCoord, mul_one]
          _ ≤ h m := le_rfl
      have h1 := abs_sq_slope_sub_sq_deriv_le hf hM hL (hhpos m) huv
      have e : ((m : ℝ) + 1) / 4 = 1 / (4 * h m ^ 2) := by
        rw [hhsq]; field_simp
      have h2 := (abs_le.1 h1).2
      calc ((m : ℝ) + 1) / 4 *
            (f (h m * signSum m ω + h m) - f (h m * signSum m ω - h m)) ^ 2
          = (f (h m * signSum m ω + h m) - f (h m * signSum m ω - h m)) ^ 2 / (4 * h m ^ 2) := by
            rw [e]; ring
        _ ≤ _ := by linarith
    have hmeas : ∀ c : ℝ, Measurable fun ω => f (h m * signSum m ω + c) :=
      fun c => hfc.measurable.comp (((hmS m).const_mul _).add_const _)
    have hmZm : Measurable fun ω => deriv f (normalizedSignSum (m + 1) ω) :=
      hdc.measurable.comp (hmZ _)
    have i1 : Integrable (fun ω => ((m : ℝ) + 1) / 4 *
        (f (h m * signSum m ω + h m) - f (h m * signSum m ω - h m)) ^ 2) P := by
      refine Integrable.of_bound (C := ((m : ℝ) + 1) / 4 * (2 * B) ^ 2)
        (measurable_const.mul
          (((hmeas _).sub (by simpa [sub_eq_add_neg] using hmeas (-h m))).pow_const 2)
            ).aestronglyMeasurable
        (ae_of_all _ fun ω => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity), abs_pow]
      refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) ?_ 2) (by positivity)
      calc _ ≤ |f (h m * signSum m ω + h m)| + |f (h m * signSum m ω - h m)| := abs_sub _ _
        _ ≤ 2 * B := by linarith [hB (h m * signSum m ω + h m), hB (h m * signSum m ω - h m)]
    have i3 : Integrable (fun ω => deriv f (normalizedSignSum (m + 1) ω) ^ 2) P :=
      Integrable.of_bound (C := (M : ℝ) ^ 2) (hmZm.pow_const 2).aestronglyMeasurable
        (ae_of_all _ fun ω => by
          rw [Real.norm_eq_abs, abs_pow]
          exact pow_le_pow_left₀ (abs_nonneg _) (hM _) 2)
    calc Var[fun ω => f (normalizedSignSum (m + 1) ω); P]
        ≤ ((m : ℝ) + 1) / 4 * ∫ ω, (f (h m * signSum m ω + h m) -
            f (h m * signSum m ω - h m)) ^ 2 ∂P := hv
      _ = ∫ ω, ((m : ℝ) + 1) / 4 * (f (h m * signSum m ω + h m) -
            f (h m * signSum m ω - h m)) ^ 2 ∂P := (integral_const_mul _ _).symm
      _ ≤ ∫ ω, (deriv f (normalizedSignSum (m + 1) ω) ^ 2 + 4 * M * L * h m) ∂P :=
          integral_mono i1 (i3.add (integrable_const _)) hpt
      _ = _ := by rw [integral_add i3 (integrable_const _)]; simp
  -- the limit
  have hshift : ∀ {g : ℝ → ℝ} (hg : Continuous g) {C : ℝ} (hC : ∀ x, |g x| ≤ C),
      Tendsto (fun m : ℕ => ∫ ω, g (normalizedSignSum (m + 1) ω) ∂P) atTop
        (𝓝 (∫ x, g x ∂gaussianReal 0 1)) := fun {_} hg {_} hC =>
    (tendsto_add_atTop_iff_nat 1).2 (tendsto_integral_comp_normalizedSignSum hg hC)
  have hA : Tendsto (fun m : ℕ => Var[fun ω => f (normalizedSignSum (m + 1) ω); P]) atTop
      (𝓝 Var[f; gaussianReal 0 1]) := by
    have e1 := hshift (g := fun x => f x ^ 2) (hfc.pow 2) (C := B ^ 2) fun x => by
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hB x) 2
    have e2 := hshift (g := f) hfc hB
    rw [variance_eq_integral_sq_sub_sq hfc.measurable hB]
    refine (e1.sub (e2.pow 2)).congr fun m => ?_
    rw [variance_eq_integral_sq_sub_sq (φ := fun ω => f (normalizedSignSum (m + 1) ω))
      (hfc.measurable.comp (hmZ _)) (fun ω => hB _)]
  have hh0 : Tendsto h atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)))
  have hC : Tendsto (fun m : ℕ => ∫ ω, deriv f (normalizedSignSum (m + 1) ω) ^ 2 ∂P +
      4 * M * L * h m) atTop (𝓝 (∫ x, deriv f x ^ 2 ∂gaussianReal 0 1 + 0)) := by
    have e := hshift (g := fun x => deriv f x ^ 2) (hdc.pow 2) (C := (M : ℝ) ^ 2) fun x => by
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hM x) 2
    simpa using e.add (hh0.const_mul (4 * (M : ℝ) * L))
  rw [add_zero] at hC
  exact le_of_tendsto_of_tendsto' hA hC key

section Truncation

/-- The map `u ↦ (1 + u²)⁻¹` is `1`-Lipschitz. -/
lemma abs_inv_one_add_sq_sub_le (u v : ℝ) : |(1 + u ^ 2)⁻¹ - (1 + v ^ 2)⁻¹| ≤ |u - v| := by
  have h1 : 0 < 1 + u ^ 2 := by positivity
  have h2 : 0 < 1 + v ^ 2 := by positivity
  rw [inv_sub_inv h1.ne' h2.ne', abs_div, abs_of_pos (mul_pos h1 h2), div_le_iff₀ (mul_pos h1 h2),
    show (1 + v ^ 2) - (1 + u ^ 2) = (v - u) * (v + u) by ring, abs_mul, abs_sub_comm v u]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  have hu := sq_abs u
  have hv := sq_abs v
  nlinarith [abs_add_le v u, sq_nonneg (|u| - 1), sq_nonneg (|v| - 1), sq_nonneg (u * v),
    abs_nonneg u, abs_nonneg v]

/-- The derivative of the truncation `x ↦ R arctan (f x / R)` of a differentiable function. -/
lemma hasDerivAt_mul_arctan_div {f : ℝ → ℝ} (hf : Differentiable ℝ f) {R : ℝ} (hR : R ≠ 0)
    (x : ℝ) :
    HasDerivAt (fun x => R * Real.arctan (f x / R)) ((1 + (f x / R) ^ 2)⁻¹ * deriv f x) x := by
  refine ((((hf x).hasDerivAt).div_const R).arctan.const_mul R).congr_deriv ?_
  field_simp

/-- The truncation `x ↦ R arctan (f x / R)` of `f` has derivative bounded by that of `f` and
Lipschitz with constant `L + M² / R`. -/
lemma lipschitzWith_deriv_mul_arctan_div {f : ℝ → ℝ} (hf : Differentiable ℝ f) {M L : ℝ≥0}
    (hM : ∀ x, |deriv f x| ≤ M) (hL : LipschitzWith L (deriv f)) {R : ℝ≥0} (hR : R ≠ 0) :
    LipschitzWith (L + M * M / R) (deriv fun x => (R : ℝ) * Real.arctan (f x / R)) := by
  have hRpos : (0 : ℝ) < R := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hR)
  have hlip : LipschitzWith M f := lipschitzWith_of_nnnorm_deriv_le hf fun x => by
    rw [← NNReal.coe_le_coe, coe_nnnorm, Real.norm_eq_abs]
    exact hM x
  have hderiv : (deriv fun x => (R : ℝ) * Real.arctan (f x / R)) =
      fun x => (1 + (f x / R) ^ 2)⁻¹ * deriv f x :=
    funext fun x => (hasDerivAt_mul_arctan_div hf hRpos.ne' x).deriv
  rw [hderiv]
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  simp only [Real.dist_eq]
  have ha : ∀ x, |(1 + (f x / R) ^ 2)⁻¹| ≤ 1 := fun x => by
    rw [abs_of_pos (by positivity)]
    exact inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg (f x / R)])
  have haL : |(1 + (f x / R) ^ 2)⁻¹ - (1 + (f y / R) ^ 2)⁻¹| ≤ M / R * |x - y| := by
    refine (abs_inv_one_add_sq_sub_le _ _).trans ?_
    rw [← sub_div, abs_div, abs_of_pos hRpos, div_mul_eq_mul_div, mul_comm]
    refine div_le_div_of_nonneg_right ?_ hRpos.le
    have := hlip.dist_le_mul x y
    rwa [Real.dist_eq, Real.dist_eq, mul_comm] at this
  have hdL := hL.dist_le_mul x y
  rw [Real.dist_eq, Real.dist_eq] at hdL
  calc |(1 + (f x / R) ^ 2)⁻¹ * deriv f x - (1 + (f y / R) ^ 2)⁻¹ * deriv f y|
      = |(1 + (f x / R) ^ 2)⁻¹ * (deriv f x - deriv f y) +
          ((1 + (f x / R) ^ 2)⁻¹ - (1 + (f y / R) ^ 2)⁻¹) * deriv f y| := by ring_nf
    _ ≤ |(1 + (f x / R) ^ 2)⁻¹| * |deriv f x - deriv f y| +
          |(1 + (f x / R) ^ 2)⁻¹ - (1 + (f y / R) ^ 2)⁻¹| * |deriv f y| := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul]
    _ ≤ 1 * (L * |x - y|) + (M / R * |x - y|) * M := by
        gcongr
        · exact ha x
        · exact hM y
    _ = ((L + M * M / R : ℝ≥0) : ℝ) * |x - y| := by
        push_cast
        ring

/-- `R arctan (y / R) → y` as `R → ∞`. -/
lemma tendsto_mul_arctan_div (y : ℝ) :
    Tendsto (fun k : ℕ => ((k : ℝ) + 1) * Real.arctan (y / ((k : ℝ) + 1))) atTop (𝓝 y) := by
  rcases eq_or_ne y 0 with rfl | hy
  · simp
  have ht : Tendsto (fun k : ℕ => y / ((k : ℝ) + 1)) atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun k => ?_⟩
    · simpa using tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))
    · simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
      positivity
  have hs := ((Real.hasDerivAt_arctan 0).tendsto_slope_zero).comp ht
  have := hs.const_mul y
  simp only [zero_add, Real.arctan_zero, sub_zero, smul_eq_mul, Function.comp_apply] at this
  rw [show y * (1 / (1 + (0 : ℝ) ^ 2)) = y by norm_num] at this
  refine this.congr fun k => ?_
  field_simp

/-- **Gaussian Poincaré inequality via the central limit theorem, without boundedness of `f`.**
If `f` is differentiable with bounded Lipschitz derivative (so `f` has linear growth), then
`Var f(X) ≤ 𝔼 f'(X)²` for `X ∼ N(0, 1)`. The bounded case
(`variance_gaussianReal_le_integral_sq_deriv_of_bounded`) is applied to the truncations
`R arctan (f / R)`, which have the same derivative bound, and `R → ∞` is taken by dominated
convergence. -/
theorem variance_gaussianReal_le_integral_sq_deriv {f : ℝ → ℝ} (hf : Differentiable ℝ f)
    {M L : ℝ≥0} (hM : ∀ x, |deriv f x| ≤ M) (hL : LipschitzWith L (deriv f)) :
    Var[f; gaussianReal 0 1] ≤ ∫ x, deriv f x ^ 2 ∂gaussianReal 0 1 := by
  set γ : Measure ℝ := gaussianReal 0 1 with hγ
  have hlip : LipschitzWith M f := lipschitzWith_of_nnnorm_deriv_le hf fun x => by
    rw [← NNReal.coe_le_coe, coe_nnnorm, Real.norm_eq_abs]
    exact hM x
  have hfc : Continuous f := hf.continuous
  have hgrow : ∀ x, |f x| ≤ |f 0| + M * |x| := fun x => by
    have := hlip.dist_le_mul x 0
    rw [Real.dist_eq, Real.dist_eq, sub_zero] at this
    calc |f x| = |(f x - f 0) + f 0| := by ring_nf
      _ ≤ |f x - f 0| + |f 0| := abs_add_le _ _
      _ ≤ _ := by linarith
  have hmem : MemLp f 2 γ := by
    refine MemLp.of_le (g := fun x => |f 0| + M * |x|)
      ((memLp_const (|f 0|)).add ((memLp_id_gaussianReal (μ := 0) (v := 1) 2).norm.const_mul
        (M : ℝ))) hfc.aestronglyMeasurable (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
    exact hgrow x
  -- the truncations
  set R : ℕ → ℝ≥0 := fun k => (k : ℝ≥0) + 1 with hR
  have hRne : ∀ k, R k ≠ 0 := fun k => by simp [hR]
  have hRcoe : ∀ k, ((R k : ℝ≥0) : ℝ) = (k : ℝ) + 1 := fun k => by simp [hR]
  set g : ℕ → ℝ → ℝ := fun k x => (R k : ℝ) * Real.arctan (f x / R k) with hg
  have hRpos : ∀ k, (0 : ℝ) < R k := fun k => NNReal.coe_pos.2 (pos_iff_ne_zero.2 (hRne k))
  have hgderiv : ∀ k x, deriv (g k) x = (1 + (f x / R k) ^ 2)⁻¹ * deriv f x := fun k x =>
    (hasDerivAt_mul_arctan_div hf (hRpos k).ne' x).deriv
  have hgd : ∀ k, Differentiable ℝ (g k) := fun k x =>
    (hasDerivAt_mul_arctan_div hf (hRpos k).ne' x).differentiableAt
  have ha : ∀ k x, |(1 + (f x / R k) ^ 2)⁻¹| ≤ 1 := fun k x => by
    rw [abs_of_pos (by positivity)]
    exact inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg (f x / R k)])
  have hgM : ∀ k x, |deriv (g k) x| ≤ M := fun k x => by
    rw [hgderiv, abs_mul]
    calc _ ≤ 1 * (M : ℝ) := mul_le_mul (ha k x) (hM x) (abs_nonneg _) zero_le_one
      _ = M := one_mul _
  have hgbound : ∀ k x, |g k x| ≤ 2 * R k := fun k x => by
    simp only [hg]
    rw [abs_mul, abs_of_pos (hRpos k)]
    have h1 := Real.arctan_lt_pi_div_two (f x / R k)
    have h2 := Real.neg_pi_div_two_lt_arctan (f x / R k)
    have := Real.pi_le_four
    calc _ ≤ (R k : ℝ) * 2 := mul_le_mul_of_nonneg_left (abs_le.2 ⟨by linarith, by linarith⟩)
          (hRpos k).le
      _ = 2 * R k := mul_comm _ _
  have hgle : ∀ k x, |g k x| ≤ |f x| := fun k x => by
    simp only [hg]
    rw [abs_mul, abs_of_pos (hRpos k)]
    calc (R k : ℝ) * |Real.arctan (f x / R k)| ≤ R k * |f x / R k| :=
          mul_le_mul_of_nonneg_left Real.abs_arctan_le_abs (hRpos k).le
      _ = |f x| := by rw [abs_div, abs_of_pos (hRpos k), mul_div_cancel₀ _ (hRpos k).ne']
  have hgmem : ∀ k, MemLp (g k) 2 γ := fun k =>
    hmem.of_le (hgd k).continuous.aestronglyMeasurable
      (ae_of_all _ fun x => by simpa only [Real.norm_eq_abs] using hgle k x)
  have key : ∀ k, Var[g k; γ] ≤ ∫ x, deriv (g k) x ^ 2 ∂γ := fun k =>
    variance_gaussianReal_le_integral_sq_deriv_of_bounded (hgd k) (hgbound k)
      (hgM k) (lipschitzWith_deriv_mul_arctan_div hf hM hL (hRne k))
  -- the limit
  have hgpt : ∀ x, Tendsto (fun k => g k x) atTop (𝓝 (f x)) := fun x => by
    simpa only [hg, hRcoe] using tendsto_mul_arctan_div (f x)
  have hE1 : Tendsto (fun k => ∫ x, g k x ∂γ) atTop (𝓝 (∫ x, f x ∂γ)) :=
    tendsto_integral_of_dominated_convergence (fun x => |f x|)
      (fun k => (hgd k).continuous.aestronglyMeasurable)
      ((hmem.integrable (by norm_num)).abs)
      (fun k => ae_of_all _ fun x => by simpa only [Real.norm_eq_abs] using hgle k x)
      (ae_of_all _ hgpt)
  have hE2 : Tendsto (fun k => ∫ x, g k x ^ 2 ∂γ) atTop (𝓝 (∫ x, f x ^ 2 ∂γ)) :=
    tendsto_integral_of_dominated_convergence (fun x => f x ^ 2)
      (fun k => ((hgd k).continuous.pow 2).aestronglyMeasurable) hmem.integrable_sq
      (fun k => ae_of_all _ fun x => by
        rw [Real.norm_eq_abs, abs_pow, ← sq_abs (f x)]
        exact pow_le_pow_left₀ (abs_nonneg _) (hgle k x) 2)
      (ae_of_all _ fun x => (hgpt x).pow 2)
  have hVar : Tendsto (fun k => Var[g k; γ]) atTop (𝓝 Var[f; γ]) := by
    have e := hE2.sub (hE1.pow 2)
    rw [variance_eq_sub hmem]
    refine e.congr fun k => ?_
    rw [variance_eq_sub (hgmem k)]
    simp only [Pi.pow_apply]
  have hdiv : ∀ x, Tendsto (fun k : ℕ => f x / ((k : ℝ) + 1)) atTop (𝓝 0) := fun x =>
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  have hD : Tendsto (fun k => ∫ x, deriv (g k) x ^ 2 ∂γ) atTop (𝓝 (∫ x, deriv f x ^ 2 ∂γ)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => (M : ℝ) ^ 2)
      (fun k => ?_) (integrable_const _) (fun k => ae_of_all _ fun x => ?_)
      (ae_of_all _ fun x => ?_)
    · exact ((lipschitzWith_deriv_mul_arctan_div hf hM hL (hRne k)).continuous.pow
      2).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (hgM k x) 2
    · have h1 := ((tendsto_const_nhds (x := (1 : ℝ))).add ((hdiv x).pow 2)).inv₀
        (by norm_num)
      simp only [hgderiv]
      simpa [hRcoe] using (h1.mul_const (deriv f x)).pow 2
  exact le_of_tendsto_of_tendsto' hVar hD key

end Truncation


end Rademacher

end ProbabilityTheory
