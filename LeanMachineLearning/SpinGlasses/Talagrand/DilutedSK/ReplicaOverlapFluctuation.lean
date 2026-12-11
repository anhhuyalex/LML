/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.ReplicaOverlapVariance
public import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.Disorder
public import LeanMachineLearning.ForMathlib.Probability.Moments.GibbsMeanFluctuation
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

omit [LinearOrder ι] in
/-- A product of functions bounded by `D` is bounded by `D ^ n`. -/
theorem abs_prod_le_pow_card_of_abs_le {f : κ → ℝ → ℝ} {D : ℝ} (hb : ∀ l x, |f l x| ≤ D)
    (x : κ → ℝ) : |∏ l, f l (x l)| ≤ D ^ Fintype.card κ :=
  calc |∏ l, f l (x l)| = ∏ l, |f l (x l)| := abs_prod _ _
    _ ≤ ∏ _l : κ, D := prod_le_prod₀ (fun _ _ => abs_nonneg _) fun l _ => hb l _
    _ = D ^ Fintype.card κ := by simp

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
          ∂Measure.pi (fun _ : {I : Finset ι // I.card = p} =>
            (poissonMeasure lam).prod (Measure.infinitePi fun _ : ℕ => ν))) ^ 2
        ∂Measure.pi (fun _ : {I : Finset ι // I.card = p} =>
          (poissonMeasure lam).prod (Measure.infinitePi fun _ : ℕ => ν)) ≤ C₂)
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
          ∂Measure.pi (fun _ : {I : Finset ι // I.card = p} =>
            (poissonMeasure lam).prod (Measure.infinitePi fun _ : ℕ => ν))) ^ 2
      ∂Measure.pi (fun _ : {I : Finset ι // I.card = p} =>
        (poissonMeasure lam).prod (Measure.infinitePi fun _ : ℕ => ν)) ≤
      9 * (Kv * √C₂) := by
  classical
  set N : ℝ := (Fintype.card ι : ℝ) with hNdef
  have hNpos : 0 < N := by rw [hNdef]; exact_mod_cast hN
  set μ₀ : Measure (ι → κ → ℝ) :=
    Measure.pi fun _ : ι => Measure.pi fun _ : κ => gaussianReal 0 w with hμ₀
  set X : (ι → κ → ℝ) → ℝ := fun σ => ∑ i, ∏ l, f l (σ i l) with hX
  set E : ({I : Finset ι // I.card = p} → ℕ × (ℕ → T)) → (ι → κ → ℝ) → ℝ := fun ω σ =>
    ∑ l, dilutedEnergy p θ (fun I => (ω I).1) (fun I => (ω I).2) fun j => σ j l with hE
  have hfm : ∀ l, Measurable (f l) := fun l => (hf l).continuous.measurable
  have hXm : Measurable X := Finset.measurable_sum _ fun i _ => Finset.measurable_prod _ fun l _ =>
    (hfm l).comp ((measurable_pi_apply l).comp (measurable_pi_apply i))
  have hEm : Measurable (Function.uncurry E) := by
    refine Finset.measurable_sum _ fun l _ => ?_
    have hz : Measurable fun z : ({I : Finset ι // I.card = p} → ℕ × (ℕ → T)) × (ι → κ → ℝ) =>
        ((fun I => (z.1 I).1, (fun I => (z.1 I).2, fun j => z.2 j l)) :
          ({I : Finset ι // I.card = p} → ℕ) ×
            (({I : Finset ι // I.card = p} → ℕ → T) × (ι → ℝ))) := by
      refine Measurable.prodMk ?_ (Measurable.prodMk ?_ ?_)
      · exact measurable_pi_iff.2 fun I => measurable_fst.comp ((measurable_pi_apply I).comp
          measurable_fst)
      · exact measurable_pi_iff.2 fun I => measurable_snd.comp ((measurable_pi_apply I).comp
          measurable_fst)
      · exact measurable_pi_iff.2 fun j => (measurable_pi_apply l).comp
          ((measurable_pi_apply j).comp measurable_snd)
    exact (measurable_dilutedEnergy_uncurry p hθm).comp hz
  have hE0 : ∀ ω σ, E ω σ ≤ 0 := fun ω σ => Finset.sum_nonpos fun l _ =>
    Finset.sum_nonpos fun I _ => Finset.sum_nonpos fun k _ => hθ0 _ _
  have hXb : ∀ σ, |X σ| ≤ N * D ^ Fintype.card κ := fun σ => by
    calc |X σ| ≤ ∑ i, |∏ l, f l (σ i l)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : ι, D ^ Fintype.card κ :=
          Finset.sum_le_sum fun i _ => abs_prod_le_pow_card_of_abs_le hb (σ i)
      _ = N * D ^ Fintype.card κ := by simp [hNdef]
  have hEmω : ∀ ω, Measurable (E ω) := fun ω => hEm.of_uncurry_left
  have hintE : ∀ ω, Integrable (fun σ => Real.exp (E ω σ)) μ₀ := fun ω =>
    integrable_exp_of_ae_le (hEmω ω).aemeasurable (ae_of_all _ (hE0 ω))
  set M : ℝ := D ^ Fintype.card κ * (Fintype.card κ + 1) with hM
  have hM0 : 0 ≤ M := mul_nonneg (pow_card_nonneg_of_abs_le hb) (by positivity)
  set V : ℝ := Kv * N with hV
  have hDn2 : 0 ≤ D ^ (2 * Fintype.card κ) * Fintype.card κ := by
    rw [pow_mul]; positivity
  have hKv0 : 0 ≤ Kv := le_trans (by positivity) hKv
  have hV0 : 0 ≤ V := by positivity
  have hcmul : ∀ (G : Measure (ι → κ → ℝ)) (c : ℝ), c ≠ 0 →
      ∫ a, (X a - ∫ b, X b ∂G) ^ 2 ∂G =
        c ^ 2 * ∫ a, (c⁻¹ * X a - ∫ b, c⁻¹ * X b ∂G) ^ 2 ∂G := fun G c hc => by
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun a => ?_)
    simp only [integral_const_mul]
    field_simp
  have hVω : ∀ ω, ∀ t ∈ Icc 0 lam₀, ∫ a, (X a - ∫ b, X b ∂((μ₀.tilted (E ω)).tilted
        fun b => t * X b)) ^ 2 ∂((μ₀.tilted (E ω)).tilted fun a => t * X a) ≤ V := by
    intro ω t ht
    have hlamw : t * M * w ≤ 1 / 2 := by
      calc t * M * w ≤ lam₀ * M * w := by gcongr; exact ht.2
        _ ≤ 1 / 2 := hlam₀w
    have hle := (integral_sub_integral_sq_overlap_tilted_le hθc hw (fun I => (ω I).1)
      (fun I => (ω I).2) f hf hb hd hdd ht.1 hlamw
      (G := (μ₀.tilted (E ω)).tilted fun a => t * X a) (by
        rw [tilted_tilted (hintE ω)]; rfl)).2
    rw [hcmul _ N hNpos.ne']
    calc N ^ 2 * ∫ a, (N⁻¹ * X a - ∫ b, N⁻¹ * X b ∂((μ₀.tilted (E ω)).tilted
          fun a => t * X a)) ^ 2 ∂((μ₀.tilted (E ω)).tilted fun a => t * X a)
        ≤ N ^ 2 * (2 * w * (D ^ (2 * Fintype.card κ) * Fintype.card κ / N)) :=
          mul_le_mul_of_nonneg_left hle (by positivity)
      _ = 2 * w * (D ^ (2 * Fintype.card κ) * Fintype.card κ) * N := by field_simp
      _ ≤ V := by rw [hV]; exact mul_le_mul_of_nonneg_right hKv hNpos.le
  have key := integral_sq_sub_integral_gibbs_mean_le (P := Measure.pi (fun _ :
    {I : Finset ι // I.card = p} => (poissonMeasure lam).prod (Measure.infinitePi fun _ : ℕ => ν)))
    (μ₀ := μ₀) (E := E) hEm (B := 0) hE0 (X := X) hXm (C := N * D ^ Fintype.card κ) hXb
    (w := N⁻¹) (lam₀ := lam₀) (V := V) (C₂ := C₂) (inv_nonneg.2 hNpos.le) hlam₀ hV0 hVω hC₂0
    hmom (by
      have : N⁻¹ * V = Kv := by
        rw [hV]; field_simp
      rw [this]; exact hC₂)
  have hK : N⁻¹ * V = Kv := by
    rw [hV]; field_simp
  rw [hK, show (3 : ℝ) ^ 2 = 9 by norm_num] at key
  have e : ∀ ω, ∫ σ, N⁻¹ * X σ ∂(μ₀.tilted (E ω)) = N⁻¹ * ∫ σ, X σ ∂(μ₀.tilted (E ω)) :=
    fun ω => integral_const_mul _ _
  refine le_of_eq_of_le (integral_congr_ae (ae_of_all _ fun ω => ?_)) key
  change (∫ σ, N⁻¹ * X σ ∂(μ₀.tilted (E ω)) -
      ∫ ω', ∫ σ, N⁻¹ * X σ ∂(μ₀.tilted (E ω')) ∂_) ^ 2 = _
  simp only [e]

end SpinGlasses
