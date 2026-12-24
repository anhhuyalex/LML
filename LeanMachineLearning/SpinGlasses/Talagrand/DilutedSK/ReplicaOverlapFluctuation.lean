/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.ReplicaOverlapVariance
public import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.Disorder
public import LeanMachineLearning.ForMathlib.Data.Finset.SumBound
public import LeanMachineLearning.ForMathlib.Probability.Moments.Tilted.GibbsMeanFluctuation
public import Mathlib.Probability.Distributions.Poisson.Basic

/-!
# Lemma 6.7.7: the Gibbs overlap is nearly constant in the disorder (conditional form)

Talagrand's proof of Lemma 6.7.7 applies Lemma 4.5.2 to the random convex function
`φ (λ) = N⁻¹ log ∫ exp (-∑_l H_N(σ^l) - κ ∑ ‖σ^l‖² + λ N R)`, whose derivative at `0` is `⟨R⟩`.
Here the free energy is normalized by the Gibbs measure at `λ = 0` (`φ ω λ = N⁻¹ log ⟨exp (λ N R)⟩`;
the derivative at `0` is the same) and the Gaussian reference measure `𝒩(0, w)` carries the
confining quadratic. The curvature input is the variance bound of
`integral_sub_integral_sq_overlap_tilted_le` (concavity of (6.186)), which holds for every
realization of the disorder, so the good event is everything. The only input not proved here is
the fluctuation (4.138) of the free energy around its mean (`hmom`), which the book proves by the
martingale decomposition (6.188)-(6.191); this theorem is therefore *conditional* on it.

## Main declarations

* `SpinGlasses.integral_sq_sub_integral_gibbs_overlap_le`: `E (⟨R⟩ - E ⟨R⟩)² ≤ 9 K √C₂`, where
  `K = 2 w D^{2n} n` and `C₂` bounds the free energy fluctuation, given `C₂ ≤ lam₀⁴ K²`.

## References

* [M. Talagrand, *Mean Field Models for Spin Glasses*, Vol. I, 2011], Lemma 6.7.7, (6.184)-(6.191).
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory Real Set
open scoped NNReal

namespace SpinGlasses

universe u v

variable {ι κ : Type*} [Fintype ι] [LinearOrder ι] [Fintype κ]

/-- **Lemma 6.7.7, conditional form (6.184).** Let `θ t` be concave and non positive, jointly
measurable in `(t, s)`, `f_l` of class `C²` with `|f_l|, |f_l'|, |f_l''| ≤ D`, `w > 0` the variance
of the Gaussian reference measure, and `lam₀ > 0` with `lam₀ M w ≤ 1 / 2`, `M = D ^ n (n + 1)`. Let
`G ω` be the Gibbs measure of the `n` replicas for the disorder `ω = (r, t)`, `⟨R⟩_ω` the Gibbs
average of `R σ = N⁻¹ ∑_i ∏_l f_l (σ i l)`, and `φ ω x = N⁻¹ log ⟨exp (x N R)⟩_ω`. If
`E (φ x - E φ x)² ≤ C₂` for `x ∈ [0, lam₀]` (the fluctuation (4.138) of the free energy) and
`C₂ ≤ lam₀⁴ K²` for some `K ≥ 2 w D^{2n} n`, then `E (⟨R⟩ - E ⟨R⟩)² ≤ 9 K √C₂`. -/
theorem integral_sq_sub_integral_gibbs_overlap_le {T : Type v} [MeasurableSpace T] {p : ℕ}
    {θ : T → (Fin p → ℝ) → ℝ} (hθm : Measurable (Function.uncurry θ))
    (hθc : ∀ t, ConcaveOn ℝ Set.univ (θ t)) (hθ0 : ∀ t s, θ t s ≤ 0)
    (ν : Measure T) [IsProbabilityMeasure ν] (lam : ℝ≥0) {w : ℝ≥0} (hw : w ≠ 0)
    (hN : 0 < Fintype.card ι) (f : κ → ℝ → ℝ) {D : ℝ} (hf : ∀ l, ContDiff ℝ 2 (f l))
    (hb : ∀ l x, |f l x| ≤ D) (hd : ∀ l x, |deriv (f l) x| ≤ D)
    (hdd : ∀ l x, |deriv (deriv (f l)) x| ≤ D) {lam₀ : ℝ} (hlam₀ : 0 < lam₀)
    (hlam₀w : lam₀ * (D ^ Fintype.card κ * (Fintype.card κ + 1)) * w ≤ 1 / 2) {C₂ : ℝ}
    (hC₂0 : 0 ≤ C₂)
    (hmom : ∀ x ∈ Icc 0 lam₀, ∫ ω, ((Fintype.card ι : ℝ)⁻¹ * cgf (fun σ : ι → κ → ℝ =>
          ∑ i, ∏ l, f l (σ i l)) ((Measure.pi fun _ : ι => Measure.pi fun _ : κ =>
            gaussianReal 0 w).tilted fun σ => ∑ l, dilutedEnergy p θ (fun I => (ω I).1)
              (fun I => (ω I).2) fun j => σ j l) x -
        ∫ ω', (Fintype.card ι : ℝ)⁻¹ * cgf (fun σ : ι → κ → ℝ => ∑ i, ∏ l, f l (σ i l))
          ((Measure.pi fun _ : ι => Measure.pi fun _ : κ => gaussianReal 0 w).tilted
            fun σ => ∑ l, dilutedEnergy p θ (fun I => (ω' I).1) (fun I => (ω' I).2)
              fun j => σ j l) x
          ∂dilutedDisorder ι p ν lam) ^ 2
        ∂dilutedDisorder ι p ν lam ≤ C₂)
    {Kv : ℝ} (hKv : 2 * w * (D ^ (2 * Fintype.card κ) * Fintype.card κ) ≤ Kv)
    (hC₂ : C₂ ≤ lam₀ ^ 4 * Kv ^ 2) :
    ∫ ω, ((∫ σ, (Fintype.card ι : ℝ)⁻¹ * ∑ i, ∏ l, f l (σ i l)
          ∂(Measure.pi fun _ : ι => Measure.pi fun _ : κ => gaussianReal 0 w).tilted
            fun σ => ∑ l, dilutedEnergy p θ (fun I => (ω I).1) (fun I => (ω I).2)
              fun j => σ j l) -
        ∫ ω', ∫ σ, (Fintype.card ι : ℝ)⁻¹ * ∑ i, ∏ l, f l (σ i l)
          ∂(Measure.pi fun _ : ι => Measure.pi fun _ : κ => gaussianReal 0 w).tilted
            fun σ => ∑ l, dilutedEnergy p θ (fun I => (ω' I).1) (fun I => (ω' I).2)
              fun j => σ j l
          ∂dilutedDisorder ι p ν lam) ^ 2
      ∂dilutedDisorder ι p ν lam ≤
      9 * (Kv * √C₂) := by
  have hNpos : (0 : ℝ) < Fintype.card ι := by exact_mod_cast hN
  have hfm (l : κ) : Measurable (f l) := (hf l).continuous.measurable
  have hEm : Measurable (Function.uncurry fun (ω : {I : Finset ι // I.card = p} → ℕ × (ℕ → T))
      (σ : ι → κ → ℝ) => ∑ l, dilutedEnergy p θ (fun I => (ω I).1) (fun I => (ω I).2)
        fun j => σ j l) := Finset.measurable_sum _ fun l _ =>
    measurable_dilutedEnergy_comp p hθm measurable_fst (by fun_prop)
  have hE0 (ω : {I : Finset ι // I.card = p} → ℕ × (ℕ → T)) (σ : ι → κ → ℝ) :
      ∑ l, dilutedEnergy p θ (fun I => (ω I).1) (fun I => (ω I).2) (fun j => σ j l) ≤ 0 :=
    sum_nonpos fun l _ => dilutedEnergy_nonpos hθ0 _ _ _
  have hXb (σ : ι → κ → ℝ) : |∑ i, ∏ l, f l (σ i l)| ≤ Fintype.card ι * D ^ Fintype.card κ :=
    Finset.abs_sum_le_card_mul_of_abs_le _ fun _ => univ.abs_prod_le_pow_card fun l _ => hb l _
  have hD : 0 ≤ D ^ Fintype.card κ :=
    (abs_nonneg _).trans (univ.abs_prod_le_pow_card fun l _ => hb l 0)
  have hKv0 : 0 ≤ Kv := le_trans (by rw [pow_mul]; positivity) hKv
  have key := integral_sq_sub_integral_gibbs_mean_le (P := dilutedDisorder ι p ν lam) hEm hE0
    (X := fun σ : ι → κ → ℝ => ∑ i, ∏ l, f l (σ i l)) (by fun_prop) hXb (inv_nonneg.2 hNpos.le)
    hlam₀ (mul_nonneg hKv0 hNpos.le) (fun ω t ht => ?_) hC₂0 hmom
    (by rwa [mul_comm Kv, inv_mul_cancel_left₀ hNpos.ne'])
  · simp only [integral_const_mul] at key ⊢
    refine key.trans_eq ?_
    rw [mul_comm Kv, inv_mul_cancel_left₀ hNpos.ne']
    norm_num
  · rw [tilted_tilted (integrable_exp_of_ae_le hEm.of_uncurry_left.aemeasurable
      (ae_of_all _ (hE0 ω)))]
    have h := (integral_sub_integral_sq_overlap_tilted_le hθc hw (fun I => (ω I).1)
      (fun I => (ω I).2) f hf hb hd hdd ht.1 (le_trans (by gcongr; exact ht.2) hlam₀w) rfl).2
    simp only [integral_const_mul, ← mul_sub, mul_pow] at h
    have h' := mul_le_mul_of_nonneg_left h (sq_nonneg (Fintype.card ι : ℝ))
    have hcancel (x : ℝ) :
        (Fintype.card ι : ℝ) ^ 2 * ((Fintype.card ι : ℝ)⁻¹ ^ 2 * x) = x := by field_simp
    rw [hcancel] at h'
    refine h'.trans (le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right hKv hNpos.le))
    field_simp

end SpinGlasses
