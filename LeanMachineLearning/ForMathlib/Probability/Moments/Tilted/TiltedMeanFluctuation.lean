/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Moment.BoundedMoments
import LeanMachineLearning.ForMathlib.Probability.Moments.ConvexDerivative.DerivativeFluctuationCGF
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Moment.ExpMoment
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.BoundedTilted
public import Mathlib.MeasureTheory.Measure.Tilted
public import Mathlib.Probability.Moments.Basic
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Moment.MeanLeTail

/-!
# Fluctuations of the mean of a bounded observable under a random measure

Let `ν ω` be random probability measures and `g` an observable with `|g| ≤ M`. Suppose that off an
event of probability at most `K₀ exp (-N / K₀)`, the variance of `g` under `ν ω` tilted by `t N g`
is at most `4 c₀ / N` for `t ∈ [0, λ₀]`, and that the pressure `N⁻¹ log ∫ exp (t N g) d(ν ω)`
fluctuates by `√(c k / N)`. Then the mean `∫ g d(ν ω)` fluctuates by at most `(K k / N) ^ (1 / 4)`,
and so does `g` under the averaged measure. This is the argument of Talagrand, *Spin Glasses*,
Corollary 4.5.3 and Propositions 4.5.4–4.5.5, for any random measure.

* `ProbabilityTheory.integral_tilted_sub_le_of_integral_sq_le`: the increments of the tilted mean.
* `ProbabilityTheory.integral_integral_tilted_sub_le`: the increments of the averaged tilted mean.
* `ProbabilityTheory.integral_mean_sub_pow_le_sqrt_pow`: the fluctuations of the mean.
* `ProbabilityTheory.integral_integral_sub_pow_le_sqrt_pow`: the fluctuations of `g` around a
  constant, from those of the mean and from the moments of `g` around its mean.
-/

@[expose] public section

open Set MeasureTheory

namespace ProbabilityTheory

variable {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α] {P : Measure Ω}
  [IsProbabilityMeasure P] {ν : Ω → Measure α} [∀ ω, IsProbabilityMeasure (ν ω)] {g : α → ℝ}
  {M N c₀ lam₀ K₀ : ℝ} {S : Set Ω}

/-- If the variance of `g` under `μ` tilted by `t N g` is at most `V` for `t ∈ [x, y]`, then the
tilted mean of `g` increases by at most `N V (y - x)` between `x` and `y`. -/
theorem integral_tilted_sub_le_of_integral_sq_le {μ : Measure α} [IsFiniteMeasure μ] [NeZero μ]
    (hN : 0 < N) (hg : AEMeasurable g μ) (hM : ∀ᵐ a ∂μ, |g a| ≤ M) {x y V : ℝ} (hxy : x ≤ y)
    (hV : ∀ t ∈ Icc x y, ∫ a, (g a - ∫ b, g b ∂μ.tilted fun b => t * (N * g b)) ^ 2
      ∂μ.tilted (fun a => t * (N * g a)) ≤ V) :
    ∫ a, g a ∂μ.tilted (fun a => y * (N * g a)) - ∫ a, g a ∂μ.tilted (fun a => x * (N * g a)) ≤
      N * V * (y - x) := by
  have h := integral_tilted_mul_sub_le_of_integral_sq_le (X := fun a => N * g a) (C := N * M)
    (hg.const_mul N) (hM.mono fun a ha => by
      rw [abs_mul, abs_of_pos hN]; exact mul_le_mul_of_nonneg_left ha hN.le) hxy (V := N ^ 2 * V)
    fun t ht => by
      simp only [integral_const_mul, ← mul_sub, mul_pow]
      exact mul_le_mul_of_nonneg_left (hV t ht) (sq_nonneg N)
  simp only [integral_const_mul, ← mul_sub] at h
  exact le_of_mul_le_mul_left (h.trans_eq (by ring)) hN

/-- **Increments of the averaged tilted mean, Talagrand (4.133).** The variance bound `4 c₀ / N`
holds off an event of probability at most `K₀ exp (-N / K₀)`, and `4 M²` holds everywhere. -/
theorem integral_integral_tilted_sub_le (hN : 0 < N) (hc₀ : 0 ≤ c₀) (hK₀ : 0 < K₀)
    (hg : Measurable g) (hM : ∀ ω, ∀ᵐ a ∂(ν ω), |g a| ≤ M)
    (hmeas : ∀ t, AEStronglyMeasurable
      (fun ω => ∫ a, g a ∂((ν ω).tilted fun a => t * (N * g a))) P)
    (hS : P.real S ≤ K₀ * Real.exp (-(N / K₀)))
    (hvar : ∀ ω ∉ S, ∀ t ∈ Icc 0 lam₀, ∫ a, (g a - ∫ b, g b ∂(ν ω).tilted
      fun b => t * (N * g b)) ^ 2 ∂(ν ω).tilted (fun a => t * (N * g a)) ≤ 4 * c₀ / N)
    {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ lam₀) :
    ∫ ω, ∫ a, g a ∂((ν ω).tilted fun a => y * (N * g a)) ∂P -
        ∫ ω, ∫ a, g a ∂((ν ω).tilted fun a => x * (N * g a)) ∂P ≤
      (4 * c₀ + 4 * M ^ 2 * K₀ ^ 2) * (y - x) := by
  have hexp : ∀ ω t, Integrable (fun a => Real.exp (t * (N * g a))) (ν ω) := fun ω t =>
    integrable_exp_of_ae_le (C := |t * N| * M) ((hg.const_mul N).const_mul t).aemeasurable
      ((hM ω).mono fun a ha => by
        rw [← mul_assoc]
        exact (le_abs_self _).trans ((abs_mul _ _).trans_le
          (mul_le_mul_of_nonneg_left ha (abs_nonneg _))))
  have hI : ∀ t, Integrable (fun ω => ∫ a, g a ∂((ν ω).tilted fun a => t * (N * g a))) P :=
    fun t => Integrable.of_bound (hmeas t) M (ae_of_all _ fun ω =>
      norm_integral_tilted_le_of_ae_norm_le (hexp ω t) (hM ω))
  have hall : ∀ ω t, ∫ a, (g a - ∫ b, g b ∂(ν ω).tilted fun b => t * (N * g b)) ^ 2
      ∂(ν ω).tilted (fun a => t * (N * g a)) ≤ 4 * M ^ 2 := fun ω t => by
    have := isProbabilityMeasure_tilted (hexp ω t)
    have h := integral_sub_integral_pow_le_of_ae_mem_Icc
      (ν := (ν ω).tilted fun a => t * (N * g a)) hg.aestronglyMeasurable
      (tilted_absolutelyContinuous _ _ ((hM ω).mono fun a ha => abs_le.1 ha)) 1
    exact h.trans_eq (by ring)
  have hd : 0 ≤ y - x := sub_nonneg.2 hxy
  rw [← integral_sub (hI y) (hI x)]
  have hE := integral_le_integral_add_mul_measureReal_of_integrable (P := P) (B := S)
    (Y := fun _ => (0 : ℝ)) (c := 4 * c₀ * (y - x)) (M := N * (4 * M ^ 2) * (y - x))
    ((hI y).sub (hI x)) (integrable_const _)
    (fun ω hω => (integral_tilted_sub_le_of_integral_sq_le hN hg.aemeasurable (hM ω) hxy
      fun t ht => hvar ω hω t ⟨hx.trans ht.1, ht.2.trans hy⟩).trans_eq (by field_simp; ring))
    (fun ω _ => integral_tilted_sub_le_of_integral_sq_le hN hg.aemeasurable (hM ω) hxy
      fun t _ => hall ω t) (fun _ _ => by positivity)
  have hexpK := Real.exp_neg_le_natCast_div_pow (div_pos hN hK₀) 1
  rw [Nat.cast_one, pow_one, one_div_div, le_div_iff₀ hN] at hexpK
  rw [integral_zero, zero_add] at hE
  calc _ ≤ _ := hE
    _ ≤ 4 * c₀ * (y - x) + N * (4 * M ^ 2) * (y - x) * (K₀ * Real.exp (-(N / K₀))) := by gcongr
    _ = 4 * c₀ * (y - x) + 4 * M ^ 2 * (y - x) * K₀ * (Real.exp (-(N / K₀)) * N) := by ring
    _ ≤ 4 * c₀ * (y - x) + 4 * M ^ 2 * (y - x) * K₀ * K₀ := by gcongr
    _ = _ := by ring

/-- **Fluctuations of the mean of `g` under a random measure** (the argument of Talagrand,
Corollary 4.5.3). Let `|g| ≤ M`. Off an event of probability at most `K₀ exp (-N / K₀)` let the
variance of `g` under `ν ω` tilted by `t N g` be at most `4 c₀ / N` for `t ∈ [0, λ₀]`, and let the
`2 k`-th centred moment of the pressure `N⁻¹ log ∫ exp (t N g) d(ν ω)` be at most `(c k / N) ^ k`.
Then the `2 k`-th centred moment of `∫ g d(ν ω)` is at most `√(K k / N) ^ k`, with `K` depending
only on `M, c₀, λ₀, K₀, c`. -/
theorem integral_mean_sub_pow_le_sqrt_pow (hN : 0 < N) (hc₀ : 0 < c₀) (hlam : 0 < lam₀)
    (hK₀ : 0 < K₀) (hg : Measurable g) (hM : ∀ ω, ∀ᵐ a ∂(ν ω), |g a| ≤ M)
    (hcgf : ∀ t, AEStronglyMeasurable (fun ω => cgf (fun a => N * g a) (ν ω) t) P)
    (hmeas : ∀ t, AEStronglyMeasurable
      (fun ω => ∫ a, g a ∂((ν ω).tilted fun a => t * (N * g a))) P)
    (hS : P.real S ≤ K₀ * Real.exp (-(N / K₀)))
    (hvar : ∀ ω ∉ S, ∀ t ∈ Icc 0 lam₀, ∫ a, (g a - ∫ b, g b ∂(ν ω).tilted
      fun b => t * (N * g b)) ^ 2 ∂(ν ω).tilted (fun a => t * (N * g a)) ≤ 4 * c₀ / N)
    {c C₁ : ℝ} (hc : 0 ≤ c) (hC₁ : C₁ = 4 * c₀ + 4 * M ^ 2 * K₀ ^ 2) {k : ℕ} (hk : 1 ≤ k)
    (hint : ∀ x ∈ Icc 0 lam₀, Integrable (fun ω => (N⁻¹ * cgf (fun a => N * g a) (ν ω) x -
      ∫ ω', N⁻¹ * cgf (fun a => N * g a) (ν ω') x ∂P) ^ (2 * k)) P)
    (hmom : ∀ x ∈ Icc 0 lam₀, ∫ ω, (N⁻¹ * cgf (fun a => N * g a) (ν ω) x -
      ∫ ω', N⁻¹ * cgf (fun a => N * g a) (ν ω') x ∂P) ^ (2 * k) ∂P ≤ (c * k / N) ^ k) :
    ∫ ω, (∫ a, g a ∂(ν ω) - ∫ ω', ∫ a, g a ∂(ν ω') ∂P) ^ (2 * k) ∂P ≤
      √((2 * (81 * C₁ ^ 2 * c + 16 * M ^ 4 * max 1 K₀ ^ 3) +
        16 * M ^ 4 * c / (lam₀ ^ 4 * C₁ ^ 2)) * k / N) ^ k := by
  have hC₁0 : 0 < C₁ := by rw [hC₁]; positivity
  have e : ∀ ω t, N⁻¹ * ∫ a, N * g a ∂((ν ω).tilted fun a => t * (N * g a)) =
      ∫ a, g a ∂((ν ω).tilted fun a => t * (N * g a)) := fun ω t => by
    rw [integral_const_mul, inv_mul_cancel_left₀ hN.ne']
  have hNg : ∀ ω, ∀ᵐ a ∂(ν ω), |N * g a| ≤ N * M := fun ω => (hM ω).mono fun a ha => by
    rw [abs_mul, abs_of_pos hN]; exact mul_le_mul_of_nonneg_left ha hN.le
  have hd := DerivativeFluctuationData.of_cgf (P := P) (ν := ν) (X := fun a => N * g a)
    (w := N⁻¹) (G := Sᶜ) (C₁ := C₁) (hg.const_mul N) (inv_nonneg.2 hN.le) hlam hNg hcgf
    (fun t => by simpa only [integral_const_mul] using (hmeas t).const_mul N)
    (fun x hx y hy hxy => by
      simp only [e]
      rw [hC₁]
      exact integral_integral_tilted_sub_le hN hc₀.le hK₀ hg hM hmeas hS hvar hx.1 hxy hy.2)
    (fun ω hω x hx y hy hxy => by
      simp only [e]
      refine (integral_tilted_sub_le_of_integral_sq_le hN hg.aemeasurable (hM ω) hxy fun t ht =>
        hvar ω hω t ⟨hx.1.trans ht.1, ht.2.trans hy.2⟩).trans
          (mul_le_mul_of_nonneg_right ?_ (sub_nonneg.2 hxy))
      rw [mul_div_cancel₀ _ hN.ne', hC₁]
      exact le_add_of_nonneg_right (by positivity))
  rw [inv_mul_cancel_left₀ hN.ne'] at hd
  have hδ : P.real Sᶜᶜ ≤ max 1 K₀ * Real.exp (-(N / max 1 K₀)) := by
    rw [compl_compl]
    refine hS.trans (mul_le_mul (le_max_right _ _) (Real.exp_le_exp.2 (neg_le_neg ?_))
      (Real.exp_pos _).le (by positivity))
    exact div_le_div_of_nonneg_left hN.le hK₀ (le_max_right _ _)
  have hz : ∀ ω, (ν ω).tilted (fun a => 0 * (N * g a)) = ν ω := fun ω => by simp
  have hder : ∀ ω, derivWithin (fun t => N⁻¹ * cgf (fun a => N * g a) (ν ω) t) (Icc 0 lam₀) 0 =
      ∫ a, g a ∂(ν ω) := fun ω => by
    rw [(hasDerivAt_mul_cgf (hg.const_mul N).aemeasurable (hNg ω) N⁻¹ 0).hasDerivWithinAt
      |>.derivWithin (uniqueDiffOn_Icc hlam 0 ⟨le_rfl, hlam.le⟩), e, hz]
  have e0 : ∀ ω, N⁻¹ * ∫ a, N * g a ∂(ν ω) = ∫ a, g a ∂(ν ω) := fun ω => by
    rw [integral_const_mul, inv_mul_cancel_left₀ hN.ne']
  simpa only [hder, e0, hz] using
    hd.integral_pow_sub_le_sqrt_pow hlam hC₁0 hc (le_max_left 1 K₀) hN hδ hk hint hmom

/-- **Moments of `g` around a constant under a random measure** (the argument of Talagrand,
Proposition 4.5.4). Let `|g| ≤ M`, let the `2 k`-th centred moment of `g` under `ν ω` be at most
`4 (c₀ k / N) ^ k` off an event of probability at most `K₀ exp (-N / K₀)`, and let
`E (∫ g d(ν ω) - m) ^ (2 k) ≤ √(K₁ k / N) ^ k`. Then
`E ∫ (g - m) ^ (2 k) d(ν ω) ≤ √(16 max K₁ K₂ k / N) ^ k` with an explicit `K₂`. -/
theorem integral_integral_sub_pow_le_sqrt_pow (hN : 0 < N) (hc₀ : 0 ≤ c₀) (hK₀ : 0 < K₀)
    (hg : Measurable g) (hM : ∀ ω, ∀ᵐ a ∂(ν ω), |g a| ≤ M) {k : ℕ} (hk : 1 ≤ k) {m : ℝ}
    (hY : Integrable (fun ω => ∫ a, (g a - ∫ b, g b ∂(ν ω)) ^ (2 * k) ∂(ν ω)) P)
    (hU : Integrable (fun ω => (∫ a, g a ∂(ν ω) - m) ^ (2 * k)) P)
    (hS : P.real S ≤ K₀ * Real.exp (-(N / K₀)))
    (hgood : ∀ ω ∉ S, ∫ a, (g a - ∫ b, g b ∂(ν ω)) ^ (2 * k) ∂(ν ω) ≤ 4 * (c₀ * k / N) ^ k)
    {K₁ K₂ : ℝ} (hK₂ : K₂ = 2 * (4 * c₀ * (2 * M) ^ 2 + (2 * M) ^ 4 * max 1 K₀ ^ 3) +
      4 * c₀ * (2 * M) ^ 2)
    (h₁ : ∫ ω, (∫ a, g a ∂(ν ω) - m) ^ (2 * k) ∂P ≤ √(K₁ * k / N) ^ k) :
    ∫ ω, ∫ a, (g a - m) ^ (2 * k) ∂(ν ω) ∂P ≤ √(16 * max K₁ K₂ * k / N) ^ k := by
  have hIcc : ∀ ω, ∀ᵐ a ∂(ν ω), g a ∈ Icc (-M) M := fun ω => (hM ω).mono fun a ha => abs_le.1 ha
  have hYle : ∀ ω, ∫ a, (g a - ∫ b, g b ∂(ν ω)) ^ (2 * k) ∂(ν ω) ≤ ((2 * M) ^ 2) ^ k := fun ω =>
    (integral_sub_integral_pow_le_of_ae_mem_Icc hg.aestronglyMeasurable (hIcc ω) k).trans_eq
      (by ring)
  have hδ : P.real S ≤ max 1 K₀ * Real.exp (-(N / max 1 K₀)) := by
    refine hS.trans (mul_le_mul (le_max_right _ _) (Real.exp_le_exp.2 (neg_le_neg ?_))
      (Real.exp_pos _).le (by positivity))
    exact div_le_div_of_nonneg_left hN.le hK₀ (le_max_right _ _)
  have h4 : (4 : ℝ) * (c₀ * k / N) ^ k ≤ (4 * c₀ * k / N) ^ k := by
    have h : (4 : ℝ) ≤ 4 ^ k := le_self_pow₀ (by norm_num) (by omega)
    rw [mul_assoc 4, mul_div_assoc 4, mul_pow]
    exact mul_le_mul_of_nonneg_right h (by positivity)
  -- the expected centred moment: good event, bad event, and the deterministic bound
  have hEY : ∫ ω, ∫ a, (g a - ∫ b, g b ∂(ν ω)) ^ (2 * k) ∂(ν ω) ∂P ≤ √(K₂ * k / N) ^ k := by
    have hE := integral_le_integral_add_mul_measureReal_of_integrable (P := P) (B := S)
      (Y := fun _ => (0 : ℝ)) (c := (4 * c₀ * k / N) ^ k) hY (integrable_const _)
      (fun ω hω => by rw [zero_add]; exact (hgood ω hω).trans h4) (fun ω _ => hYle ω)
      (fun _ _ => by positivity)
    rw [integral_zero, zero_add] at hE
    rw [hK₂]
    exact Real.le_sqrt_pow_of_le_pow_add_sq_pow_mul_exp (by positivity) (le_max_left 1 K₀) hN hk
      (hE.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hδ (by positivity))))
      ((integral_mono hY (integrable_const _) hYle).trans_eq (by simp))
  have hmono : ∀ {K' : ℝ}, K' ≤ max K₁ K₂ → √(K' * k / N) ^ k ≤ √(max K₁ K₂ * k / N) ^ k :=
    fun hK' => by gcongr
  calc _ ≤ ∫ ω, 2 ^ (2 * k - 1) * (∫ a, (g a - ∫ b, g b ∂(ν ω)) ^ (2 * k) ∂(ν ω) +
          (∫ a, g a ∂(ν ω) - m) ^ (2 * k)) ∂P :=
        integral_mono_of_nonneg
          (ae_of_all _ fun ω => integral_nonneg fun a => (even_two_mul k).pow_nonneg _)
          ((hY.add hU).const_mul _) (ae_of_all _ fun ω =>
            integral_sub_pow_le_two_pow_mul_add hg.aestronglyMeasurable (hIcc ω) m k)
    _ ≤ 2 ^ (2 * k - 1) * (√(max K₁ K₂ * k / N) ^ k + √(max K₁ K₂ * k / N) ^ k) := by
        rw [integral_const_mul, integral_add hY hU]
        exact mul_le_mul_of_nonneg_left (add_le_add (hEY.trans (hmono (le_max_right _ _)))
          (h₁.trans (hmono (le_max_left _ _)))) (by positivity)
    _ = √(16 * max K₁ K₂ * k / N) ^ k := by
        rw [← two_mul, ← mul_assoc, ← pow_succ, show 2 * k - 1 + 1 = 2 * k by omega, pow_mul,
          ← mul_pow, show 16 * max K₁ K₂ * k / N = 4 ^ 2 * (max K₁ K₂ * k / N) by ring,
          Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
        norm_num

end ProbabilityTheory
