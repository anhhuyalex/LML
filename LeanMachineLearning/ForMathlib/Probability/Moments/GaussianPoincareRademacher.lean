/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Distributions.RademacherProduct
public import LeanMachineLearning.ForMathlib.Probability.Moments.EfronSteinBernoulliSum
public import Mathlib.Probability.CentralLimitTheorem
public import Mathlib.Probability.Independence.InfinitePi
public import LeanMachineLearning.ForMathlib.Probability.ExchangeableMixture
public import LeanMachineLearning.ForMathlib.Probability.IidCoordinates
public import Mathlib.Analysis.Calculus.MeanValue

/-!
# The Gaussian Poincaré inequality from the Rademacher bound and the central limit theorem

Krzakala--Zdeborová, Exercise 2.1, item 5.  For i.i.d. signs `ω_k` with `P (ω_k = ±1) = 1/2` on
the sequence space `ℕ → ℝ`, the Efron--Stein bound for a function of the first `m + 1` signs
(`variance_comp_sum_rademacherMeasure_le`) reads
`Var f(Z_{m+1}) ≤ (m+1)/4 𝔼 (f(Z_{m+1} - ω_m h + h) - f(Z_{m+1} - ω_m h - h))²`
with `Z_n = n^{-1/2} ∑_{k<n} ω_k` and `h = (m+1)^{-1/2}`.  If `f'` is bounded and Lipschitz, the
mean value theorem replaces the right side by `𝔼 f'(Z_{m+1})² + O(h)`
(`abs_sq_slope_sub_sq_deriv_le`), and the central limit theorem
(`tendstoInDistribution_inv_sqrt_mul_sum_rademacherMeasure`, from Mathlib) passes to the limit.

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
open TauCeti.Probability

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

/-- The Bernoulli law on the units with parameter `1 / 2` is the Rademacher law, in `ℝ`. -/
private theorem map_coe_bernoulliMeasure_half :
    Ber((1 : ℤˣ), -1, ⟨1 / 2, by norm_num, by norm_num⟩).map (fun u : ℤˣ => ((u : ℤ) : ℝ)) =
      rademacherMeasure := by
  rw [map_bernoulliMeasure, rademacherMeasure_eq, bernoulliMeasure_def, add_comm]
  congr 2
  · ext
    norm_num
  · simp
  · simp

/-- **Efron--Stein for the first `m + 1` signs of an infinite sequence** (Exercise 2.1, item 4,
on one probability space): `Var f(a S_{m+1}) ≤ (m+1)/4 𝔼 (f(a S_m + a) - f(a S_m - a))²`. -/
theorem variance_comp_sum_rademacherMeasure_le {f : ℝ → ℝ} (hf : Measurable f) (a : ℝ) (m : ℕ) :
    Var[fun ω => f (a * ∑ k ∈ Finset.range (m + 1), ω k);
        Measure.infinitePi fun _ : ℕ => rademacherMeasure] ≤
      (m + 1) / 4 * ∫ ω, (f (a * ∑ k ∈ Finset.range m, ω k + a) -
        f (a * ∑ k ∈ Finset.range m, ω k - a)) ^ 2
          ∂Measure.infinitePi fun _ : ℕ => rademacherMeasure := by
  have h := variance_comp_sum_pi_bernoulli_le (p := ⟨1 / 2, by norm_num, by norm_num⟩) f a m
  have hmap (n : ℕ) : (Measure.pi fun _ : Fin n => Ber((1 : ℤˣ), -1,
      ⟨1 / 2, by norm_num, by norm_num⟩)).map (fun τ i => ((τ i : ℤ) : ℝ)) =
        (Measure.infinitePi fun _ : ℕ => rademacherMeasure).map fun ω (i : Fin n) => ω i := by
    rw [(Measure.measurePreserving_prefixMap rademacherMeasure n).map_eq]
    exact (measurePreserving_pi (f := fun _ (u : ℤˣ) => ((u : ℤ) : ℝ)) _ _ fun _ =>
      ⟨measurable_of_finite _, map_coe_bernoulliMeasure_half⟩).map_eq
  have h1 := variance_map (X := fun x : Fin (m + 1) → ℝ => f (a * ∑ i, x i))
    (μ := Measure.pi fun _ : Fin (m + 1) => Ber((1 : ℤˣ), -1, ⟨1 / 2, by norm_num, by norm_num⟩))
    (Y := fun τ i => ((τ i : ℤ) : ℝ)) (Measurable.aemeasurable (by fun_prop))
    (measurable_of_finite _).aemeasurable
  have h2 := integral_map (μ := Measure.pi fun _ : Fin m => Ber((1 : ℤˣ), -1,
    ⟨1 / 2, by norm_num, by norm_num⟩)) (φ := fun τ i => ((τ i : ℤ) : ℝ))
    (f := fun x : Fin m → ℝ => (f (a * ∑ i, x i + a) - f (a * ∑ i, x i - a)) ^ 2)
    (measurable_of_finite _).aemeasurable (Measurable.aestronglyMeasurable (by fun_prop))
  have hpre (n : ℕ) := (Measure.measurePreserving_prefixMap rademacherMeasure n).measurable
  rw [hmap, variance_map (Measurable.aemeasurable (by fun_prop)) (hpre _).aemeasurable] at h1
  rw [hmap, integral_map (hpre _).aemeasurable
    (Measurable.aestronglyMeasurable (by fun_prop))] at h2
  simp only [Function.comp_def, Fin.sum_univ_eq_sum_range] at h1 h2
  rw [h1, h2]
  rwa [show ((m : ℝ) + 1) / 4 = (m + 1) * (1 / 2 * (1 - 1 / 2)) by ring]

/-- **The central limit theorem for Rademacher sums:** `n^{-1/2} ∑_{k<n} ω_k → N(0, 1)` in
distribution. -/
theorem tendstoInDistribution_inv_sqrt_mul_sum_rademacherMeasure :
    MeasureTheory.TendstoInDistribution
      (fun (n : ℕ) (ω : ℕ → ℝ) => (√(n : ℝ))⁻¹ * ∑ k ∈ Finset.range n, ω k)
      atTop (id : ℝ → ℝ)
      (fun _ => Measure.infinitePi fun _ : ℕ => rademacherMeasure) (gaussianReal 0 1) := by
  set P : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ => rademacherMeasure with hP
  have hev := measurePreserving_eval_infinitePi (fun _ : ℕ => rademacherMeasure) 0
  have hX0 : ∫ ω, ω 0 ∂P = 0 := by
    have h := integral_map (μ := P) hev.measurable.aemeasurable (f := fun x : ℝ => x)
      aestronglyMeasurable_id
    rw [hev.map_eq, integral_id_rademacherMeasure] at h
    exact h.symm
  have hvar : Var[fun ω => ω 0; P] = 1 := by
    have h := variance_map (μ := P) (X := id) aemeasurable_id hev.measurable.aemeasurable
    rw [hev.map_eq, variance_id_rademacherMeasure] at h
    exact h.symm
  have hY : HasLaw (id : ℝ → ℝ) (gaussianReal 0 Var[fun ω => ω 0; P].toNNReal)
      (gaussianReal 0 1) := by
    rw [hvar]
    simp
  have hX : MemLp (fun ω => ω 0) 2 P := by
    refine MemLp.of_bound (measurable_pi_apply 0).aestronglyMeasurable 1 ?_
    filter_upwards [hev.quasiMeasurePreserving.ae ae_eq_one_or_eq_neg_one_rademacherMeasure]
      with ω hω
    rcases hω with h | h <;> simp [h]
  have hindep : iIndepFun (fun k (ω : ℕ → ℝ) => ω k) P :=
    iIndepFun_infinitePi (P := fun _ : ℕ => rademacherMeasure) (X := fun _ => id) fun _ =>
      measurable_id
  have hident (i : ℕ) : IdentDistrib (fun ω : ℕ → ℝ => ω i) (fun ω => ω 0) P P :=
    identDistrib_comp_eval_infinitePi (f := id) rademacherMeasure measurable_id i 0
  have h := tendstoInDistribution_inv_sqrt_mul_sum_sub (X := fun k (ω : ℕ → ℝ) => ω k) hY hX hindep
    hident
  simpa only [hX0, mul_zero, sub_zero] using h

/-- Weak convergence of the normalized Rademacher sums, for bounded continuous test functions. -/
theorem tendsto_integral_comp_inv_sqrt_mul_sum_rademacherMeasure {g : ℝ → ℝ} (hg : Continuous g)
    {C : ℝ} (hC : ∀ x, |g x| ≤ C) :
    Tendsto (fun n : ℕ => ∫ ω, g ((√(n : ℝ))⁻¹ * ∑ k ∈ Finset.range n, ω k)
        ∂Measure.infinitePi fun _ : ℕ => rademacherMeasure)
      atTop (𝓝 (∫ x, g x ∂gaussianReal 0 1)) := by
  have := (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ
    (fun n : ℕ => (show Measurable fun ω : ℕ → ℝ =>
        (√(n : ℝ))⁻¹ * ∑ k ∈ Finset.range n, ω k by
      fun_prop).aemeasurable) aemeasurable_id).1
    tendstoInDistribution_inv_sqrt_mul_sum_rademacherMeasure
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
  set P : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ => rademacherMeasure with hP
  have hfc : Continuous f := hf.continuous
  have hdc : Continuous (deriv f) := hL.continuous
  set S : ℕ → (ℕ → ℝ) → ℝ := fun n ω => ∑ k ∈ Finset.range n, ω k with hSdef
  set Z : ℕ → (ℕ → ℝ) → ℝ := fun n ω => (√(n : ℝ))⁻¹ * S n ω with hZdef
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
    have hv := variance_comp_sum_rademacherMeasure_le hfc.measurable (h m) m
    have hpt : ∀ᵐ ω ∂P, ((m : ℝ) + 1) / 4 *
        (f (h m * S m ω + h m) - f (h m * S m ω - h m)) ^ 2 ≤
        deriv f (Z (m + 1) ω) ^ 2 + 4 * M * L * h m := by
      filter_upwards [(measurePreserving_eval_infinitePi (fun _ : ℕ => rademacherMeasure)
        m).quasiMeasurePreserving.ae ae_eq_one_or_eq_neg_one_rademacherMeasure] with ω hω
      have hω : |ω m| = 1 := by rcases hω with h | h <;> simp [h]
      have hS : S (m + 1) ω = S m ω + ω m := by
        simp [hSdef, Finset.sum_range_succ]
      have huv : |h m * S m ω - Z (m + 1) ω| ≤ h m := by
        rw [hZ, hS]
        calc |h m * S m ω - h m * (S m ω + ω m)|
            = h m * |ω m| := by
              rw [← mul_sub, abs_mul, abs_of_pos (hhpos m)]
              simp [abs_neg]
          _ = h m := by rw [hω, mul_one]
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
          integral_mono_ae i1 (i3.add (integrable_const _)) hpt
      _ = _ := by rw [integral_add i3 (integrable_const _)]; simp
  -- the limit
  have hshift : ∀ {g : ℝ → ℝ} (hg : Continuous g) {C : ℝ} (hC : ∀ x, |g x| ≤ C),
      Tendsto (fun m : ℕ => ∫ ω, g (Z (m + 1) ω) ∂P) atTop
        (𝓝 (∫ x, g x ∂gaussianReal 0 1)) := fun {_} hg {_} hC =>
    (tendsto_add_atTop_iff_nat 1).2 (tendsto_integral_comp_inv_sqrt_mul_sum_rademacherMeasure hg hC)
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
