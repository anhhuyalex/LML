/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.ReplicaFreeEnergyVariance
import LeanMachineLearning.ForMathlib.Analysis.Normed.LipschitzGrowth
import LeanMachineLearning.ForMathlib.Data.Finset.SumBound
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Iterated.IteratedBound
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.BoundedTilted
import LeanMachineLearning.ForMathlib.Probability.Moments.Variance
public import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.Disorder
public import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.ReplicaFreeEnergyFluctuation
import LeanMachineLearning.ForMathlib.Probability.Moments.Tilted.GibbsMeanFluctuation
import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.ReplicaOverlapFluctuation
import Statlib.ForMathlib.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Lemma 6.7.7 and Proposition 6.7.5: fluctuations of the overlap

Talagrand's Lemma 6.7.7 (6.184) states `E (⟨R⟩ - E ⟨R⟩)² ≤ K / √N`. The conditional form, in
terms of the fluctuation (4.138) of the free energy, is in `ReplicaOverlapFluctuation.lean`, and
that fluctuation is bounded in `ReplicaFreeEnergyVariance.lean`. Here the two are combined
(`exists_integral_sq_sub_integral_gibbs_overlap_le_div_sqrt`): for `N` large the conditional form
applies with `lam₀ = 1 / (2 (w M + 1))`; for `N` small the bound `|⟨R⟩| ≤ D ^ n` gives
`E (⟨R⟩ - E ⟨R⟩)² ≤ D ^ {2 n}`, which is at most `K / √N` for the constant `K`.

Proposition 6.7.5 (6.181) follows (`exists_integral_integral_sq_sub_integral_overlap_le_div_sqrt`):
`⟨(R - E ⟨R⟩)²⟩ = ⟨(R - ⟨R⟩)²⟩ + (⟨R⟩ - E ⟨R⟩)²`, the first term is at most `w D^{2n} n / N` by
Lemma 6.7.6 and the expectation of the second is Lemma 6.7.7.
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory Real Function Set

universe u1 u2 u3 v

namespace SpinGlasses

variable {ι : Type u1} {κ : Type u2} {T : Type v} [Fintype ι] [LinearOrder ι] [Fintype κ]

open scoped NNReal

/-- **The Gibbs average of the overlap is bounded by `D ^ n`.** -/
theorem abs_integral_overlap_tilted_le {p : ℕ} {θ : T → (Fin p → ℝ) → ℝ} (hθ0 : ∀ t s, θ t s ≤ 0)
    {w : ℝ≥0} {f : κ → ℝ → ℝ} {D : ℝ} (hb : ∀ l x, |f l x| ≤ D) (hN : 0 < Fintype.card ι)
    (hθm : ∀ t, Measurable (θ t))
    (ω : {I : Finset ι // I.card = p} → ℕ × (ℕ → T)) :
    |∫ σ, (Fintype.card ι : ℝ)⁻¹ * ∑ i, ∏ l, f l (σ i l)
        ∂(Measure.pi fun _ : ι => Measure.pi fun _ : κ => gaussianReal 0 w).tilted
          (replicaEnergy p θ ω)| ≤ D ^ Fintype.card κ := by
  have hNr : (0 : ℝ) < Fintype.card ι := by exact_mod_cast hN
  have hp : IsProbabilityMeasure ((Measure.pi fun _ : ι => Measure.pi fun _ : κ =>
      gaussianReal 0 w).tilted (replicaEnergy p θ ω)) :=
    isProbabilityMeasure_tilted_of_ae_le (measurable_replicaEnergy hθm ω).aemeasurable
      (ae_of_all _ (replicaEnergy_nonpos hθ0 ω))
  refine abs_integral_le_of_forall_abs_le _ fun σ => ?_
  rw [abs_mul, abs_inv, abs_of_pos hNr, inv_mul_le_iff₀ hNr]
  exact Finset.abs_sum_le_card_mul_of_abs_le _ fun _ => univ.abs_prod_le_pow_card fun l _ => hb l _

/-- The Gibbs average of the overlap is a measurable function of the disorder. -/
theorem measurable_integral_overlap_tilted {p : ℕ} [MeasurableSpace T] {θ : T → (Fin p → ℝ) → ℝ}
    (hθm : Measurable (Function.uncurry θ)) (w : ℝ≥0) {f : κ → ℝ → ℝ}
    (hfm : ∀ l, Measurable (f l)) :
    Measurable fun ω : {I : Finset ι // I.card = p} → ℕ × (ℕ → T) =>
      ∫ σ, (Fintype.card ι : ℝ)⁻¹ * ∑ i, ∏ l, f l (σ i l)
        ∂(Measure.pi fun _ : ι => Measure.pi fun _ : κ => gaussianReal 0 w).tilted
          (replicaEnergy p θ ω) :=
  measurable_integral_tilted_disorder (measurable_replicaEnergy_uncurry hθm) (by fun_prop)

/-- **Lemma 6.7.7 (6.184), unconditional.** Let `θ t` be concave and non positive, `A`-Lipschitz
for the `ℓ¹` distance (6.173), `E θ(0)² < ∞` (6.178), `f_l` of class `C²` with
`|f_l^{(j)}| ≤ D` for `j ≤ 2` (6.179), `w ≠ 0` the variance of the Gaussian reference measure
(`w = 1 / (2 κ)`), and `lam binom(N - 1, p - 1) ≤ γ₀`. Then there is `K`, depending only on
`w, A, n, D, p, γ₀` and `E θ(0)²` but not on `N`, such that
`E (⟨R⟩ - E ⟨R⟩)² ≤ K / √N`. -/
theorem exists_integral_sq_sub_integral_gibbs_overlap_le_div_sqrt {p : ℕ} (hp : 1 ≤ p)
    [MeasurableSpace T] {θ : T → (Fin p → ℝ) → ℝ} {A : ℝ≥0} (hθm : Measurable (Function.uncurry θ))
    (hθc : ∀ t, ConcaveOn ℝ Set.univ (θ t))
    (hA : ∀ t (s s' : Fin p → ℝ), |θ t s - θ t s'| ≤ A * ∑ j, dist (s j) (s' j))
    (hθ0 : ∀ t s, θ t s ≤ 0) (ν : Measure T) [IsProbabilityMeasure ν]
    (hM : Integrable (fun t => θ t 0 ^ 2) ν) {w : ℝ≥0} (hw : w ≠ 0) {f : κ → ℝ → ℝ} {D : ℝ}
    (hf : ∀ l, ContDiff ℝ 2 (f l)) (hb : ∀ l x, |f l x| ≤ D) (hd : ∀ l x, |deriv (f l) x| ≤ D)
    (hdd : ∀ l x, |deriv (deriv (f l)) x| ≤ D) {γ₀ : ℝ} (hγ₀ : 0 ≤ γ₀) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (ι : Type u1) [Fintype ι] [LinearOrder ι], 0 < Fintype.card ι →
      ∀ lam : ℝ≥0, (lam : ℝ) * ((Fintype.card ι - 1).choose (p - 1) : ℝ) ≤ γ₀ →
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
        K / √(Fintype.card ι) := by
  have hL (l x y) : |f l x - f l y| ≤ D * |x - y| :=
    norm_sub_le_mul_norm_sub_of_norm_deriv_le ((hf l).differentiable two_ne_zero) (hd l) x y
  have hfm (l) : Measurable (f l) := (hf l).continuous.measurable
  have hθm' (t) : Measurable (θ t) := hθm.of_uncurry_left
  have hDn : 0 ≤ D ^ Fintype.card κ := pow_card_nonneg_of_abs_le hb
  have hD2 : 0 ≤ D ^ (2 * Fintype.card κ) := by rw [pow_mul]; positivity
  set M : ℝ := D ^ Fintype.card κ * (Fintype.card κ + 1)
  have hM0 : 0 ≤ M := by positivity
  set lam₀ : ℝ := 1 / (2 * (w * M + 1))
  have hlam₀0 : 0 < lam₀ := by positivity
  have hlam₀w : lam₀ * M * w ≤ 1 / 2 := by
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) two_pos]
    linarith
  set Kv : ℝ := 2 * w * (D ^ (2 * Fintype.card κ) * Fintype.card κ) + 1
  have hKv0 : 0 < Kv := by positivity
  obtain ⟨Kφ, hKφ0, hKφ⟩ := exists_integral_sq_sub_integral_replicaFreeEnergy_le hp hθm hA hθ0 ν
    hM hw hfm hb hL (lam₀ := lam₀) hγ₀
  refine ⟨9 * Kv * √Kφ + D ^ (2 * Fintype.card κ) * √(Kφ / (lam₀ ^ 4 * Kv ^ 2)), by positivity,
    fun ι _ _ hN lam hlam => ?_⟩
  have hNr : (0 : ℝ) < Fintype.card ι := by exact_mod_cast hN
  rcases le_or_gt (Kφ / (lam₀ ^ 4 * Kv ^ 2)) (Fintype.card ι) with hbig | hsmall
  · refine (integral_sq_sub_integral_gibbs_overlap_le hθm hθc hθ0 ν lam hw hN f hf hb hd hdd
      hlam₀0 hlam₀w (div_nonneg hKφ0 hNr.le) (fun x hx => hKφ ι hN lam hlam x hx)
      (le_add_of_nonneg_right zero_le_one) ((div_le_comm₀ (by positivity) hNr).1 hbig)).trans ?_
    rw [Real.sqrt_div hKφ0, add_div]
    exact (le_of_eq (by ring)).trans (le_add_of_nonneg_right (by positivity))
  · -- for few sites the bound `|⟨R⟩| ≤ D ^ n` is enough
    have h : ∀ ω, |(∫ σ, (Fintype.card ι : ℝ)⁻¹ * ∑ i, ∏ l, f l (σ i l)
        ∂(Measure.pi fun _ : ι => Measure.pi fun _ : κ => gaussianReal 0 w).tilted
          (replicaEnergy p θ ω) - 0) ^ 2| ≤ D ^ (2 * Fintype.card κ) := fun ω => by
      rw [sub_zero, abs_pow, mul_comm 2, pow_mul]
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_integral_overlap_tilted_le hθ0 hb hN hθm' ω) 2
    refine ((integral_sub_integral_sq_le_integral_sub_const_sq
      (measurable_integral_overlap_tilted hθm w hfm).aestronglyMeasurable 0).trans
        ((le_abs_self _).trans (abs_integral_le_of_forall_abs_le _ h))).trans ?_
    rw [le_div_iff₀ (Real.sqrt_pos.2 hNr)]
    exact (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hsmall.le) hD2).trans
      (le_add_of_nonneg_left (by positivity))

/-- **Proposition 6.7.5 (6.181).** Under the hypotheses of Lemma 6.7.7, with `R σ = N⁻¹ ∑_i ∏_l
f_l (σ i l)` the overlap of `n` replicas, `E ⟨(R - E ⟨R⟩)²⟩ ≤ K / √N`. -/
theorem exists_integral_integral_sq_sub_integral_overlap_le_div_sqrt {p : ℕ} (hp : 1 ≤ p)
    [MeasurableSpace T] {θ : T → (Fin p → ℝ) → ℝ} {A : ℝ≥0} (hθm : Measurable (Function.uncurry θ))
    (hθc : ∀ t, ConcaveOn ℝ Set.univ (θ t))
    (hA : ∀ t (s s' : Fin p → ℝ), |θ t s - θ t s'| ≤ A * ∑ j, dist (s j) (s' j))
    (hθ0 : ∀ t s, θ t s ≤ 0) (ν : Measure T) [IsProbabilityMeasure ν]
    (hM : Integrable (fun t => θ t 0 ^ 2) ν) {w : ℝ≥0} (hw : w ≠ 0) {f : κ → ℝ → ℝ} {D : ℝ}
    (hf : ∀ l, ContDiff ℝ 2 (f l)) (hb : ∀ l x, |f l x| ≤ D) (hd : ∀ l x, |deriv (f l) x| ≤ D)
    (hdd : ∀ l x, |deriv (deriv (f l)) x| ≤ D) {γ₀ : ℝ} (hγ₀ : 0 ≤ γ₀) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (ι : Type u1) [Fintype ι] [LinearOrder ι], 0 < Fintype.card ι →
      ∀ lam : ℝ≥0, (lam : ℝ) * ((Fintype.card ι - 1).choose (p - 1) : ℝ) ≤ γ₀ →
      ∫ ω, ∫ σ, ((Fintype.card ι : ℝ)⁻¹ * ∑ i, ∏ l, f l (σ i l) -
          ∫ ω', ∫ τ, (Fintype.card ι : ℝ)⁻¹ * ∑ i, ∏ l, f l (τ i l)
            ∂(Measure.pi fun _ : ι => Measure.pi fun _ : κ => gaussianReal 0 w).tilted
              (replicaEnergy p θ ω')
            ∂dilutedDisorder ι p ν lam) ^ 2
          ∂(Measure.pi fun _ : ι => Measure.pi fun _ : κ => gaussianReal 0 w).tilted
            (replicaEnergy p θ ω)
        ∂dilutedDisorder ι p ν lam ≤
        K / √(Fintype.card ι) := by
  have hL (l x y) : |f l x - f l y| ≤ D * |x - y| :=
    norm_sub_le_mul_norm_sub_of_norm_deriv_le ((hf l).differentiable two_ne_zero) (hd l) x y
  have hfm (l) : Measurable (f l) := (hf l).continuous.measurable
  have hθm' (t) : Measurable (θ t) := hθm.of_uncurry_left
  obtain ⟨K, hK0, hK⟩ := exists_integral_sq_sub_integral_gibbs_overlap_le_div_sqrt.{u1, u2, v} hp
    hθm hθc hA hθ0 ν hM hw hf hb hd hdd hγ₀
  have hD2 : 0 ≤ w * (D ^ (2 * Fintype.card κ) * Fintype.card κ) := by
    rw [pow_mul]; positivity
  refine ⟨w * (D ^ (2 * Fintype.card κ) * Fintype.card κ) + K, by positivity,
    fun ι _ _ hN lam hlam => ?_⟩
  have hNr : (0 : ℝ) < Fintype.card ι := by exact_mod_cast hN
  have hprob (ω) := isProbabilityMeasure_tilted_of_ae_le (μ := Measure.pi fun _ : ι =>
      Measure.pi fun _ : κ => gaussianReal 0 w) (measurable_replicaEnergy hθm' ω).aemeasurable
    (ae_of_all _ (replicaEnergy_nonpos hθ0 ω))
  have hRm : Measurable fun σ : ι → κ → ℝ => (Fintype.card ι : ℝ)⁻¹ * ∑ i, ∏ l, f l (σ i l) := by
    fun_prop
  have hRb (σ : ι → κ → ℝ) : |(Fintype.card ι : ℝ)⁻¹ * ∑ i, ∏ l, f l (σ i l)| ≤
      D ^ Fintype.card κ := by
    rw [abs_mul, abs_inv, abs_of_pos hNr, inv_mul_le_iff₀ hNr]
    exact Finset.abs_sum_le_card_mul_of_abs_le _ fun _ =>
      univ.abs_prod_le_pow_card fun l _ => hb l _
  have hdi := ((memLp_of_bounded (μ := dilutedDisorder ι p ν lam) (ae_of_all _ fun ω =>
    abs_le.1 (abs_integral_overlap_tilted_le hθ0 hb hN hθm' ω)) (measurable_integral_overlap_tilted
      (ι := ι) hθm w hfm).aestronglyMeasurable 2).sub (memLp_const (∫ ω', ∫ τ,
        (Fintype.card ι : ℝ)⁻¹ * ∑ i, ∏ l, f l (τ i l) ∂(Measure.pi fun _ : ι =>
          Measure.pi fun _ : κ => gaussianReal 0 w).tilted (replicaEnergy p θ ω')
        ∂dilutedDisorder ι p ν lam))).integrable_sq
  refine (integral_mono_of_nonneg (ae_of_all _ fun ω => integral_nonneg fun σ => sq_nonneg _)
    ((integrable_const (w * (D ^ (2 * Fintype.card κ) * Fintype.card κ / Fintype.card ι))).add hdi)
    (ae_of_all _ fun ω => ?_)).trans ?_
  · beta_reduce
    rw [integral_sub_sq_eq_variance_add (memLp_of_bounded (ae_of_all _ fun σ => abs_le.1 (hRb σ))
      hRm.aestronglyMeasurable 2), variance_eq_integral hRm.aemeasurable]
    exact add_le_add (integral_sub_integral_sq_overlap_le hθc hw (fun I => (ω I).1)
      (fun I => (ω I).2) f hb hL rfl).2 le_rfl
  · refine (integral_add (integrable_const _) hdi).trans_le ?_
    have hconst : ∫ _ω, w * (D ^ (2 * Fintype.card κ) * Fintype.card κ / Fintype.card ι)
        ∂dilutedDisorder ι p ν lam =
        w * (D ^ (2 * Fintype.card κ) * Fintype.card κ) / Fintype.card ι := by
      rw [integral_const, probReal_univ, one_smul, ← mul_div_assoc]
    rw [hconst, add_div]
    refine add_le_add (div_le_div_of_nonneg_left hD2 (Real.sqrt_pos.2 hNr) ?_) (hK ι hN lam hlam)
    exact Real.sqrt_le_self_iff.2 (.inr (by exact_mod_cast hN))

end SpinGlasses
