/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Probability.Gibbs.Gaussian.HalfspaceMassLowerBound
import LeanMachineLearning.ForMathlib.Probability.Moments.LipschitzConcentrationOverlap
import LeanMachineLearning.ForMathlib.Probability.Moments.LogConcave.SecondMoment
public import Mathlib.Analysis.Convex.Measure
import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.MeasureTheory.Measure.Tilted
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
import LeanMachineLearning.ForMathlib.Analysis.Convex.Strong
import LeanMachineLearning.ForMathlib.Probability.Moments.LogConcave.Concentration

/-!
# The mass of a random half-space for a uniformly log-concave measure

Let `G` be a probability measure on a Euclidean space for which Lipschitz functions concentrate at
scale one, with second moment of order `N` and spread `∫ ‖σ - m‖² dG` of order `N`. Then the mass
`G {σ | τ ≤ ⟪σ, g⟫ / √N}` of a half-space with standard Gaussian normal vector `g` is unlikely to be
small. This applies to the measures with density proportional to
`exp (U σ - κ ‖σ‖² + ⟪h, σ⟫)` on a convex set, with `U ≤ 0` concave.

## Main declarations

* `ProbabilityTheory.exists_forall_measureReal_stdGaussian_measureReal_le_le_of_exp_sq`: the
  statement under concentration of Lipschitz functions.
* `ProbabilityTheory.exists_forall_measureReal_stdGaussian_tilted_restrict_le_le`: the statement for
  uniformly log-concave measures.

## References

* M. Talagrand, *Mean Field Models for Spin Glasses*, Volume II, Section 8.2, Theorem 8.2.7. In the
  book the constant depends on an upper bound for `κ`; here it does not, and the bound holds for all
  `κ ≥ κ₀`.
-/

@[expose] public section

open MeasureTheory

namespace ProbabilityTheory

/-- If `K exp (-N / K) ≤ 1 / K` and `K ≥ 4`, then `N ≥ K`. -/
theorem le_of_mul_exp_neg_div_le_inv {K N : ℝ} (hK : 4 ≤ K)
    (h : K * Real.exp (-(N / K)) ≤ 1 / K) : K ≤ N := by
  by_contra hcon
  have hK0 : 0 < K := by linarith
  have h1 : Real.exp (-1) ≤ Real.exp (-(N / K)) :=
    Real.exp_le_exp.2 (neg_le_neg ((div_le_one hK0).2 (not_le.1 hcon).le))
  rw [le_div_iff₀ hK0] at h
  have h2 : 16 * Real.exp (-1) ≤ 1 := by
    refine (mul_le_mul (by nlinarith : (16 : ℝ) ≤ K * K) h1 (Real.exp_pos _).le
      (by positivity)).trans (le_trans (le_of_eq (by ring)) h)
  linarith [Real.exp_neg_one_gt_d9]

/-- The numerical inequality for the exceptional sets: if `d ≥ 6 / γ` and `N ≥ 6 / γ`, then
`12 exp (-γ N) ≤ exp (-N / d)`. -/
theorem twelve_mul_exp_neg_le_exp_neg_div {γ N d : ℝ} (hγ : 0 < γ) (hd : 6 / γ ≤ d)
    (hN : 6 / γ ≤ N) : 12 * Real.exp (-(γ * N)) ≤ Real.exp (-(N / d)) := by
  have hN0 : 0 < N := lt_of_lt_of_le (by positivity) hN
  have h1 : (12 : ℝ) ≤ Real.exp 3 := by
    have h2 : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_natCast_mul]; norm_num
    rw [h2]
    exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le 3)
  have h3 : N / d ≤ γ * N / 6 := by
    refine (div_le_div_of_nonneg_left hN0.le (by positivity) hd).trans_eq ?_
    field_simp
  have h4 := (div_le_iff₀ hγ).1 hN
  refine (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add]
  exact Real.exp_le_exp.2 (by linarith)

/-- The choice of the parameters `b` and `c` in the proof of Talagrand's Theorem 8.2.7. Here `S` is
the second moment, `V` the squared norm of the mean, and `t` the size of the deviations. -/
theorem gap_bounds_of_second_moment {β B D N S V d t δ : ℝ} (hβ : 0 < β) (hN : 0 < N)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hS0 : 0 ≤ S) (hS : S ≤ B * N) (hV : δ * N ≤ S - V)
    (hD : D = √B + 1) (ht : t = δ / (16 * D))
    (hd : d = D ^ 2 + 2 / δ + 6 / (β * t ^ 2) + 12 / (β * δ)) (hdN : d ≤ N) :
    √S + t * √N ≤ D * √N ∧ S - 3 / β - 2 * (t * √N) * √S ≤ d * N ∧
      N ≤ d * (S - 3 / β - 2 * (t * √N) * √S - (V + 2 * (t * √N) * (√S + t * √N))) := by
  have hB : 0 ≤ B := nonneg_of_mul_nonneg_left (hS0.trans hS) hN
  have hD1 : 1 ≤ D := by rw [hD]; linarith [Real.sqrt_nonneg B]
  have ht0 : 0 < t := by rw [ht]; positivity
  have ht1 : t ≤ 1 := by
    rw [ht, div_le_one (by positivity)]
    linarith
  have hsN : √N * √N = N := Real.mul_self_sqrt hN.le
  have h1 : √S + t * √N ≤ D * √N := by
    have h2 : √S ≤ √B * √N := (Real.sqrt_le_sqrt hS).trans_eq (Real.sqrt_mul hB N)
    rw [hD]
    linarith [mul_le_mul_of_nonneg_right ht1 (Real.sqrt_nonneg N)]
  have hd1 : D ^ 2 ≤ d := by rw [hd]; linarith [(by positivity : 0 ≤ 2 / δ),
    (by positivity : 0 ≤ 6 / (β * t ^ 2)), (by positivity : 0 ≤ 12 / (β * δ))]
  have hd2 : 2 / δ ≤ d := by rw [hd]; linarith [sq_nonneg D,
    (by positivity : 0 ≤ 6 / (β * t ^ 2)), (by positivity : 0 ≤ 12 / (β * δ))]
  have hd3 : 12 / (β * δ) ≤ d := by rw [hd]; linarith [sq_nonneg D,
    (by positivity : 0 ≤ 6 / (β * t ^ 2)), (by positivity : 0 ≤ 2 / δ)]
  have hBd : B ≤ d := by
    refine le_trans ?_ hd1
    rw [hD]
    linarith [Real.sq_sqrt hB, Real.sqrt_nonneg B, add_sq (√B) 1]
  have h3β : 3 / β ≤ δ * N / 4 := by
    have h2 := (div_le_iff₀ (by positivity)).1 (hd3.trans hdN)
    rw [div_le_iff₀ hβ]
    linarith
  have hr0 : 0 ≤ t * √N := by positivity
  refine ⟨h1, ?_, ?_⟩
  · linarith [mul_le_mul_of_nonneg_right hBd hN.le, (by positivity : 0 ≤ 3 / β),
      mul_nonneg hr0 (Real.sqrt_nonneg S)]
  · have h2 : 2 * (t * √N) * √S + 2 * (t * √N) * (√S + t * √N) ≤ δ * N / 4 := by
      have h4 := mul_le_mul_of_nonneg_left h1 hr0
      have h5 : t * √N * (D * √N) = δ * N / 16 := by
        rw [show t * √N * (D * √N) = t * D * (√N * √N) by ring, hsN, ht]
        field_simp
      linarith [mul_nonneg hr0 hr0]
    have h6 : δ * N / 2 ≤
        S - 3 / β - 2 * (t * √N) * √S - (V + 2 * (t * √N) * (√S + t * √N)) := by linarith
    have h7 : 2 / δ * (δ * N / 2) = N := by field_simp
    refine h7.symm.le.trans (mul_le_mul hd2 h6 (by positivity) (le_trans (by positivity) hd2))

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The random half-space bound under concentration of Lipschitz functions, with explicit
constants. -/
theorem measureReal_stdGaussian_measureReal_le_le_of_exp_sq {G : Measure E}
    [IsProbabilityMeasure G] {β B D N d t δ ε τ K : ℝ} (hβ : 0 < β) (hN : 0 < N)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hG : ∀ f : E → ℝ, LipschitzWith 1 f →
      Integrable (fun x => Real.exp (β * (f x - ∫ y, f y ∂G) ^ 2)) G ∧
        ∫ x, Real.exp (β * (f x - ∫ y, f y ∂G) ^ 2) ∂G ≤ 4)
    (hS : ∫ x, ‖x‖ ^ 2 ∂G ≤ B * N) (hV : δ * N ≤ ∫ x, ‖x - ∫ y, y ∂G‖ ^ 2 ∂G)
    (hD : D = √B + 1) (ht : t = δ / (16 * D))
    (hd : d = D ^ 2 + 2 / δ + 6 / (β * t ^ 2) + 12 / (β * δ)) (hK : K = 4 * Real.exp (768 * d ^ 4))
    (hε1 : K * Real.exp (-(N / K)) ≤ ε) (hε2 : ε ≤ Real.exp (-(K * τ ^ 2)) / K) :
    (stdGaussian E).real {g | G.real {σ | τ ≤ (√N)⁻¹ * inner ℝ σ g} ≤ ε} ≤ K * ε ^ (1 / K) := by
  have hD1 : 1 ≤ D := by rw [hD]; linarith [Real.sqrt_nonneg B]
  have ht0 : 0 < t := by rw [ht]; positivity
  have hd6 : 6 / (β * t ^ 2) ≤ d := by rw [hd]; linarith [sq_nonneg D,
    (by positivity : 0 ≤ 2 / δ), (by positivity : 0 ≤ 12 / (β * δ))]
  have hd1 : D ^ 2 ≤ d := by rw [hd]; linarith [(by positivity : 0 ≤ 2 / δ),
    (by positivity : 0 ≤ 6 / (β * t ^ 2)), (by positivity : 0 ≤ 12 / (β * δ))]
  have hd1' : 1 ≤ d := (one_le_pow₀ hD1).trans hd1
  have hK1 : 4 * (768 * d ^ 4 + 1) ≤ K := by
    rw [hK]; exact mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (by norm_num)
  have hdK : d ≤ K := by linarith [le_self_pow₀ hd1' (by norm_num : 4 ≠ 0)]
  have hK4 : 4 ≤ K := by linarith [one_le_pow₀ (n := 4) hd1']
  have hdN : d ≤ N := hdK.trans <| le_of_mul_exp_neg_div_le_inv hK4 <| (hε1.trans hε2).trans <|
    div_le_div_of_nonneg_right (Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity)))
      (by linarith)
  have hL := (memLp_two_and_integral_sq_sub_le_of_exp_sq hβ continuous_norm.aestronglyMeasurable
    (hG _ lipschitzWith_one_norm)).1
  rw [((memLp_norm_iff (by fun_prop)).1 hL :
    MemLp (fun x : E => x) 2 G).integral_norm_sub_integral_sq] at hV
  obtain ⟨h1, h2, h3⟩ := gap_bounds_of_second_moment hβ hN hδ hδ1
    (integral_nonneg fun _ => sq_nonneg _) hS hV hD ht hd hdN
  have hr : 0 < t * √N := by positivity
  have hrsq : β * (t * √N) ^ 2 = β * t ^ 2 * N := by
    rw [mul_pow, Real.sq_sqrt hN.le, mul_assoc]
  have hexc := twelve_mul_exp_neg_le_exp_neg_div (by positivity) hd6 (hd6.trans hdN)
  have hnorm := one_sub_le_measureReal_norm_sq_mem hβ (hG _ lipschitzWith_one_norm) hr.le
  have hover := one_sub_le_measureReal_prod_inner_le hβ hG hr
  rw [hrsq] at hnorm hover
  have hd0 : 0 < d := by linarith
  set b' := (∫ x, ‖x‖ ^ 2 ∂G) - 3 / β - 2 * (t * √N) * √(∫ x, ‖x‖ ^ 2 ∂G)
  set c' := ‖∫ x, x ∂G‖ ^ 2 + 2 * (t * √N) * (√(∫ x, ‖x‖ ^ 2 ∂G) + t * √N)
  have hbc : c' < b' := sub_pos.1 (pos_of_mul_pos_right (hN.trans_le h3) hd0.le)
  refine measureReal_stdGaussian_measureReal_le_le_const_mul_rpow (b := b' / N) (c := c' / N) hK hN
    (by positivity) (div_lt_div_of_pos_right hbc hN) ((div_le_iff₀ hN).2 h2) ?_ ?_ ?_ hε1 hε2
  · rwa [← sub_div, ← mul_div_assoc, one_le_div₀ hN]
  · refine le_trans ?_ (hnorm.trans (measureReal_mono fun σ hσ => ⟨?_, ?_⟩))
    · linarith [Real.exp_pos (-(β * t ^ 2 * N))]
    · rw [div_mul_cancel₀ _ hN.ne']
      exact hσ.1
    · refine (pow_le_pow_left₀ (norm_nonneg σ) (hσ.2.trans h1) 2).trans ?_
      rw [mul_pow, Real.sq_sqrt hN.le]
      exact mul_le_mul_of_nonneg_right hd1 hN.le
  · rw [div_mul_cancel₀ _ hN.ne']
    linarith

/-- A measure with density proportional to `exp (U σ - κ ‖σ‖² + ⟪h, σ⟫)` on a convex set `C`, with
`U` concave on `C`, is a probability measure for which Lipschitz functions concentrate. The set `C`
need not be a Borel set: its frontier is a null set, so `C` can be replaced by its interior. -/
theorem isProbabilityMeasure_and_exp_sq_tilted_restrict {C : Set E} {U : E → ℝ} {h : E} {κ : ℝ}
    (hU : ConcaveOn ℝ C U) (hκ : 0 < κ)
    (hZ : 0 < ∫ x in C, Real.exp (U x - κ * ‖x‖ ^ 2 + inner ℝ h x)) :
    IsProbabilityMeasure
        ((volume.restrict C).tilted fun x => U x - κ * ‖x‖ ^ 2 + inner ℝ h x) ∧
      ∀ f : E → ℝ, LipschitzWith 1 f →
        Integrable (fun x => Real.exp (κ / 8 * (f x - ∫ y, f y ∂(volume.restrict C).tilted
            fun x => U x - κ * ‖x‖ ^ 2 + inner ℝ h x) ^ 2))
          ((volume.restrict C).tilted fun x => U x - κ * ‖x‖ ^ 2 + inner ℝ h x) ∧
        ∫ x, Real.exp (κ / 8 * (f x - ∫ y, f y ∂(volume.restrict C).tilted
            fun x => U x - κ * ‖x‖ ^ 2 + inner ℝ h x) ^ 2)
          ∂(volume.restrict C).tilted (fun x => U x - κ * ‖x‖ ^ 2 + inner ℝ h x) ≤ 4 := by
  have hres : (volume : Measure E).restrict C = volume.restrict (interior C) :=
    (Measure.restrict_congr_set
      (interior_ae_eq_of_null_frontier (hU.1.addHaar_frontier volume))).symm
  rw [hres] at hZ ⊢
  replace hU := hU.subset interior_subset hU.1.interior
  set V := fun x => U x - κ * ‖x‖ ^ 2 + inner ℝ h x
  have hV : IntegrableOn (fun x => Real.exp (V x)) (interior C) := by
    by_contra hcon
    rw [integral_undef hcon] at hZ
    exact lt_irrefl _ hZ
  have hC0 : (volume : Measure E) (interior C) ≠ 0 := fun h0 => by
    rw [Measure.restrict_eq_zero.2 h0, integral_zero_measure] at hZ
    exact lt_irrefl _ hZ
  have hconc : ConcaveOn ℝ (interior C) fun x => V x + κ * ‖x‖ ^ 2 := by
    refine (hU.add ((innerSL ℝ h).toLinearMap.concaveOn hU.1)).congr fun x _ => ?_
    change U x + inner ℝ h x = U x - κ * ‖x‖ ^ 2 + inner ℝ h x + κ * ‖x‖ ^ 2
    ring
  have hV' : IntegrableOn (fun x => Real.exp (- -V x)) (interior C) := by
    simpa only [neg_neg] using hV
  constructor
  · simpa only [neg_neg] using isProbabilityMeasure_tilted_restrict hC0 hV'
  · intro f hf
    have key := integral_exp_sq_sub_integral_le_four (μ₀ := volume) hU.1
      (fun x hx y hy => hconc.midpoint_gap_le_neg hx hy) hκ (f := f) one_pos fun x _ y _ => by
        simpa [Real.dist_eq, dist_eq_norm] using hf.dist_le_mul x y
    simpa only [neg_neg, one_pow, mul_one] using key

universe u

/-- **A random half-space is unlikely to have small mass, under concentration.** For all `β > 0`,
`B` and `δ > 0` there is a constant `K` with the following property. Let `G` be a probability
measure on a Euclidean space, `N > 0`, and suppose that `∫ exp (β (f - ∫ f)²) dG ≤ 4` for every `f`
with Lipschitz constant `1`, that `∫ ‖σ‖² dG ≤ B N` and that `∫ ‖σ - m‖² dG ≥ δ N`, where
`m = ∫ σ dG`. If `K exp (-N / K) ≤ ε ≤ exp (-K τ²) / K`, then for a standard Gaussian vector `g`,
`G {σ | τ ≤ ⟪σ, g⟫ / √N} ≤ ε` with probability at most `K ε ^ (1 / K)`. -/
theorem exists_forall_measureReal_stdGaussian_measureReal_le_le_of_exp_sq {β δ : ℝ} (hβ : 0 < β)
    (hδ : 0 < δ) (B : ℝ) :
    ∃ K : ℝ, 1 < K ∧ ∀ (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (G : Measure E)
      [IsProbabilityMeasure G] (N ε τ : ℝ), 0 < N →
      (∀ f : E → ℝ, LipschitzWith 1 f →
        Integrable (fun x => Real.exp (β * (f x - ∫ y, f y ∂G) ^ 2)) G ∧
          ∫ x, Real.exp (β * (f x - ∫ y, f y ∂G) ^ 2) ∂G ≤ 4) →
      ∫ x, ‖x‖ ^ 2 ∂G ≤ B * N → δ * N ≤ ∫ x, ‖x - ∫ y, y ∂G‖ ^ 2 ∂G →
      K * Real.exp (-(N / K)) ≤ ε → ε ≤ Real.exp (-(K * τ ^ 2)) / K →
      (stdGaussian E).real {g | G.real {σ | τ ≤ (√N)⁻¹ * inner ℝ σ g} ≤ ε} ≤ K * ε ^ (1 / K) := by
  refine ⟨_, by linarith [Real.one_le_exp (by positivity : 0 ≤ 768 * ((√B + 1) ^ 2 +
    2 / min δ 1 + 6 / (β * (min δ 1 / (16 * (√B + 1))) ^ 2) + 12 / (β * min δ 1)) ^ 4)],
    fun E _ _ _ _ _ G _ N ε τ hN hG hS hV hε1 hε2 =>
    measureReal_stdGaussian_measureReal_le_le_of_exp_sq hβ hN (lt_min hδ one_pos)
      (min_le_right δ 1) hG hS ((mul_le_mul_of_nonneg_right (min_le_left δ 1) hN.le).trans hV)
      rfl rfl rfl rfl hε1 hε2⟩

/-- **Talagrand's Theorem 8.2.7.** For all `κ₀ > 0` and `a` there is a constant `K` with the
following property. Let `E` be a Euclidean space of dimension `N`, let `C ⊆ E` be
convex, let `U ≤ 0` be concave on `C`, let `κ ≥ κ₀` and `‖h‖² ≤ a² N`, and suppose that
`∫_C exp (U σ - κ ‖σ‖² + ⟪h, σ⟫) dσ ≥ exp (-a N)`. Let `G` be the probability measure on `C` with
density proportional to `exp (U σ - κ ‖σ‖² + ⟪h, σ⟫)`. If
`K exp (-N / K) ≤ ε ≤ exp (-K τ²) / K`, then for a standard Gaussian vector `g`,
`G {σ | τ ≤ ⟪σ, g⟫ / √N} ≤ ε` with probability at most `K ε ^ (1 / K)`. -/
theorem exists_forall_measureReal_stdGaussian_tilted_restrict_le_le {κ₀ : ℝ} (hκ₀ : 0 < κ₀)
    (a : ℝ) :
    ∃ K : ℝ, 1 < K ∧ ∀ (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (C : Set E) (U : E → ℝ)
      (h : E) (κ ε τ : ℝ), ConcaveOn ℝ C U → (∀ x ∈ C, U x ≤ 0) → κ₀ ≤ κ →
      ‖h‖ ^ 2 ≤ a ^ 2 * Module.finrank ℝ E →
      Real.exp (-(a * Module.finrank ℝ E)) ≤
        ∫ x in C, Real.exp (U x - κ * ‖x‖ ^ 2 + inner ℝ h x) →
      K * Real.exp (-(Module.finrank ℝ E / K)) ≤ ε → ε ≤ Real.exp (-(K * τ ^ 2)) / K →
      (stdGaussian E).real {g | ((volume.restrict C).tilted fun x =>
          U x - κ * ‖x‖ ^ 2 + inner ℝ h x).real
          {σ | τ ≤ (√(Module.finrank ℝ E))⁻¹ * inner ℝ σ g} ≤ ε} ≤ K * ε ^ (1 / K) := by
  obtain ⟨K, hK, hmain⟩ := exists_forall_measureReal_stdGaussian_measureReal_le_le_of_exp_sq.{u}
    (β := κ₀ / 8) (δ := (Real.pi * Real.exp (2 * a + a ^ 2 / (2 * κ₀) + 2))⁻¹) (by positivity)
    (by positivity) (2 / κ₀ * (a + a ^ 2 / κ₀ + Real.log (4 * Real.pi / κ₀) / 2))
  refine ⟨K, hK, fun E _ _ _ _ _ C U h κ ε τ hU hU0 hκ hh hZ hε1 hε2 => ?_⟩
  have hN : (0 : ℝ) < Module.finrank ℝ E := by
    refine lt_of_le_of_ne (Nat.cast_nonneg _) fun h0 => ?_
    rw [← h0, zero_div, neg_zero, Real.exp_zero, mul_one] at hε1
    have h1 : Real.exp (-(K * τ ^ 2)) / K ≤ 1 / K := div_le_div_of_nonneg_right
      (Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity))) (by linarith)
    linarith [(div_le_one (by linarith : 0 < K)).2 hK.le]
  -- the excess `κ - κ₀` is moved into the concave function
  have hU' : ConcaveOn ℝ C fun x => U x - (κ - κ₀) * ‖x‖ ^ 2 :=
    hU.sub (((convexOn_norm hU.1).pow (fun _ _ => norm_nonneg _) 2).smul (sub_nonneg.2 hκ))
  have hU0' : ∀ x ∈ C, U x - (κ - κ₀) * ‖x‖ ^ 2 ≤ 0 := fun x hx => by
    linarith [hU0 x hx, mul_nonneg (sub_nonneg.2 hκ) (sq_nonneg ‖x‖)]
  have hV : (fun x => U x - κ * ‖x‖ ^ 2 + inner ℝ h x) =
      fun x => U x - (κ - κ₀) * ‖x‖ ^ 2 - κ₀ * ‖x‖ ^ 2 + inner ℝ h x := by
    funext x
    ring
  rw [hV]
  rw [show (fun x => Real.exp (U x - κ * ‖x‖ ^ 2 + inner ℝ h x)) = fun x =>
    Real.exp (U x - (κ - κ₀) * ‖x‖ ^ 2 - κ₀ * ‖x‖ ^ 2 + inner ℝ h x) from
      funext fun x => congrArg Real.exp (congrFun hV x)] at hZ
  obtain ⟨hprob, hG⟩ :=
    isProbabilityMeasure_and_exp_sq_tilted_restrict hU' hκ₀ ((Real.exp_pos _).trans_le hZ)
  have hL := (memLp_two_and_integral_sq_sub_le_of_exp_sq (by positivity)
    continuous_norm.aestronglyMeasurable (hG _ lipschitzWith_one_norm)).1
  have hid := (memLp_norm_iff (f := fun x : E => x) (by fun_prop)).1 hL
  have hCm : NullMeasurableSet C := hU.1.nullMeasurableSet _
  refine hmain E _ _ ε τ hN hG
    (integral_norm_sq_tilted_restrict_le hCm hκ₀ hU0' hh hZ hL.integrable_sq) ?_ hε1 hε2
  rw [inv_mul_le_iff₀ (by positivity)]
  exact le_integral_norm_sub_sq_tilted_restrict hCm hκ₀ hU0' hh hZ _
    ((hid.sub (memLp_const _)).norm.integrable_sq)

end ProbabilityTheory
