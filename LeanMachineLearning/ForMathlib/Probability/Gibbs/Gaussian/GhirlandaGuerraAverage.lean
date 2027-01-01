/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.DyadicIntervalBound
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Replica.FiniteReplicaTilted
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.LogMeanExp.GaussianLogSumExpVariance
import LeanMachineLearning.ForMathlib.Probability.Gibbs.Gaussian.GaussianPerturbation
import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaAverageContinuity
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Tilted
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Def

/-!
# The Ghirlanda–Guerra identities on average over the temperature

Let `g` be a centered Gaussian field on a finite set with `𝔼 g a ^ 2 = N` for every `a`, and let
`C a b = N⁻¹ 𝔼 (g a * g b)` be its normalized covariance, which is the overlap of the model. Let
`G t` be the Gibbs measure of the energy `h + t g`, with a fixed function `h`. No perturbation is
added to the energy: the free energy has fluctuations of the order `√N` only, and this forces the
Ghirlanda–Guerra identities for the overlap `C` on average over `t`, with an explicit rate of order
`N ^ (-1 / 4)`.

## Main results

* `ProbabilityTheory.continuous_gibbs_replica_defect`: the defect in the identities is a continuous
  function of `t`.
* `ProbabilityTheory.intervalIntegral_abs_gibbs_replica_defect_le_of_variance`: the bound for the
  average of the defect over `t ∈ [0, b]`.

## References

* [P. Contucci and C. Giardinà, *The Ghirlanda–Guerra identities*, J. Stat. Phys. 126 (2007),
  arXiv:math-ph/0505055], Theorem 1, has the limit without a rate.
* [D. Panchenko, *The Sherrington-Kirkpatrick Model*, Springer, 2013], Section 3.2, has the
  estimate for a perturbation of the energy that is used here.
-/

public section

open MeasureTheory Finset

namespace ProbabilityTheory

variable {α R Ω : Type*} [Finite α] [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α]
  [Fintype R] [DecidableEq R] [MeasurableSpace Ω] {P : Measure Ω} {g : α → Ω → ℝ}
  {C : α → α → ℝ} {h : α → ℝ}

omit [Nonempty α] [DecidableEq R] in
/-- The mean of a replica average is a continuous function of the coefficient of the field. -/
private theorem continuous_integral_integral_pi_gibbs [IsFiniteMeasure P]
    (hg : ∀ a, AEMeasurable (g a) P) (Θ : (R → α) → ℝ) :
    Continuous fun t : ℝ => ∫ ω, ∫ σ, Θ σ ∂(Measure.pi fun _ : R =>
      Measure.count.tilted fun a => h a + t * g a ω) ∂P := by
  rcases isEmpty_or_nonempty α with hα | hα
  · simp_rw [Subsingleton.elim (Measure.count.tilted _) (0 : Measure α)]
    exact continuous_const
  obtain ⟨M, hM⟩ := (Set.finite_range fun σ => |Θ σ|).bddAbove
  refine continuous_of_dominated (bound := fun _ => M) (fun t => ?_) (fun t => ae_of_all _ fun ω =>
    abs_integral_pi_count_tilted_le _ fun σ => hM ⟨σ, rfl⟩) (integrable_const M)
    (ae_of_all _ fun ω => continuous_integral_pi_count_tilted (by fun_prop) (by fun_prop))
  exact (integrable_integral_pi_count_tilted_det
    (fun a => ((hg a).const_mul t).const_add (h a)) Θ).aestronglyMeasurable

omit [Nonempty α] in
/-- **The defect in the Ghirlanda–Guerra identities** is a continuous function of the coefficient
`t` of the field. -/
theorem continuous_gibbs_replica_defect [IsFiniteMeasure P] (hg : ∀ a, AEMeasurable (g a) P)
    {G : ℝ → Ω → Measure α} (hG : ∀ t ω, G t ω = Measure.count.tilted fun a => h a + t * g a ω)
    (r₀ : R) (Φ : (R → α) → ℝ) :
    Continuous fun t => (∫ ω, ∫ τ, Φ (fun r => τ (some r)) *
          (∑ r ∈ univ.erase r₀, C (τ (some r₀)) (τ (some r)) -
            Fintype.card R * C (τ (some r₀)) (τ none)) ∂(Measure.pi fun _ : Option R => G t ω) ∂P) +
        (∫ ω, ∫ σ, Φ σ ∂(Measure.pi fun _ : R => G t ω) ∂P) *
        ∫ ω, ∫ τ, C (τ 0) (τ 1) ∂(Measure.pi fun _ : Fin 2 => G t ω) ∂P := by
  simp only [hG]
  exact (continuous_integral_integral_pi_gibbs hg _).add
    ((continuous_integral_integral_pi_gibbs hg _).mul (continuous_integral_integral_pi_gibbs hg _))

omit [Fintype R] [DecidableEq R] in
/-- The mean of a replica average has the bound of the function that is averaged. -/
private theorem abs_integral_integral_pi_gibbs_le [IsProbabilityMeasure P] {S : Type*} [Fintype S]
    (E : Ω → α → ℝ) {Θ : (S → α) → ℝ} {K : ℝ} (hΘ : ∀ σ, |Θ σ| ≤ K) :
    |∫ ω, ∫ σ, Θ σ ∂(Measure.pi fun _ : S => Measure.count.tilted (E ω)) ∂P| ≤ K := by
  have h := norm_integral_le_of_norm_le_const (μ := P) (C := K) (f := fun ω =>
    ∫ σ, Θ σ ∂(Measure.pi fun _ : S => Measure.count.tilted (E ω))) (ae_of_all _ fun ω =>
      abs_integral_pi_count_tilted_le (E ω) hΘ)
  simpa using h

/-- The defect in the identities for `n` replicas is at most `2 n` if the overlap and the function
of the replicas are at most `1`. -/
private theorem abs_gibbs_replica_defect_le_two_mul [IsProbabilityMeasure P]
    (hC : ∀ a b, |C a b| ≤ 1) {G : Ω → Measure α} {E : Ω → α → ℝ}
    (hG : ∀ ω, G ω = Measure.count.tilted (E ω)) (r₀ : R) {Φ : (R → α) → ℝ}
    (hΦ : ∀ σ, |Φ σ| ≤ 1) :
    |(∫ ω, ∫ τ, Φ (fun r => τ (some r)) *
          (∑ r ∈ univ.erase r₀, C (τ (some r₀)) (τ (some r)) -
            Fintype.card R * C (τ (some r₀)) (τ none)) ∂(Measure.pi fun _ : Option R => G ω) ∂P) +
        (∫ ω, ∫ σ, Φ σ ∂(Measure.pi fun _ : R => G ω) ∂P) *
        ∫ ω, ∫ τ, C (τ 0) (τ 1) ∂(Measure.pi fun _ : Fin 2 => G ω) ∂P| ≤ 2 * Fintype.card R := by
  obtain rfl := funext hG
  have hsum (τ : Option R → α) : |∑ r ∈ univ.erase r₀, C (τ (some r₀)) (τ (some r))| ≤
      Fintype.card R - 1 := by
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun r _ => hC _ _).trans_eq ?_)
    rw [sum_const, nsmul_one, card_erase_of_mem (mem_univ _)]
    exact Nat.cast_pred (Fintype.card_pos_iff.2 ⟨r₀⟩)
  have h1 := abs_integral_integral_pi_gibbs_le (P := P) E (K := 2 * Fintype.card R - 1)
    (Θ := fun τ => Φ (fun r => τ (some r)) * (∑ r ∈ univ.erase r₀, C (τ (some r₀)) (τ (some r)) -
      Fintype.card R * C (τ (some r₀)) (τ none))) fun τ => by
    rw [abs_mul]
    refine (mul_le_of_le_one_left (abs_nonneg _) (hΦ _)).trans ((abs_sub _ _).trans ?_)
    rw [abs_mul, Nat.abs_cast]
    have := mul_le_of_le_one_right (Nat.cast_nonneg (α := ℝ) (Fintype.card R))
      (hC (τ (some r₀)) (τ none))
    linarith [hsum τ]
  have h2 := mul_le_mul (abs_integral_integral_pi_gibbs_le (P := P) E hΦ)
    (abs_integral_integral_pi_gibbs_le (P := P) E (S := Fin 2) (K := 1)
      (Θ := fun τ => C (τ 0) (τ 1)) fun τ => hC _ _) (abs_nonneg _) zero_le_one
  rw [← abs_mul, one_mul] at h2
  refine (abs_add_le _ _).trans ?_
  linarith

/-- One dyadic scale, for a field of variance one. -/
private theorem intervalIntegral_abs_gibbs_replica_defect_dyadic_le
    (hg : HasGaussianLaw (fun ω a => g a ω) P) (hg0 : ∀ a, ∫ ω, g a ω ∂P = 0)
    (hC : ∀ a b, C a b = ∫ ω, g a ω * g b ω ∂P) (hC1 : ∀ a, C a a = 1) {G : ℝ → Ω → Measure α}
    (hG : ∀ t ω, G t ω = Measure.count.tilted fun a => h a + t * g a ω) (r₀ : R)
    {Φ : (R → α) → ℝ} (hΦ : ∀ σ, |Φ σ| ≤ 1) {s : ℝ} (hs : 5 ≤ s) :
    ∫ t in s..2 * s, |(∫ ω, ∫ τ, Φ (fun r => τ (some r)) *
          (∑ r ∈ univ.erase r₀, C (τ (some r₀)) (τ (some r)) -
            Fintype.card R * C (τ (some r₀)) (τ none)) ∂(Measure.pi fun _ : Option R => G t ω) ∂P) +
        (∫ ω, ∫ σ, Φ σ ∂(Measure.pi fun _ : R => G t ω) ∂P) *
        ∫ ω, ∫ τ, C (τ 0) (τ 1) ∂(Measure.pi fun _ : Fin 2 => G t ω) ∂P| ≤ 33 * √s := by
  have := Fintype.ofFinite α
  have := hg.isProbabilityMeasure
  have hs0 : 0 < s := by linarith
  have hsq := Real.sq_sqrt hs0.le
  have h5 : 2.236 ≤ √s := Real.le_sqrt_of_sq_le (by norm_num; linarith)
  have h3 : √(3 * s) ≤ 1.7321 * √s := by
    rw [Real.sqrt_mul zero_le_three]
    exact mul_le_mul_of_nonneg_right ((Real.sqrt_le_left (by norm_num)).2 (by norm_num))
      (Real.sqrt_nonneg _)
  have hdirac (F : Unit × Ω → ℝ) : ∫ z, F z ∂(Measure.dirac ()).prod P = ∫ ω, F ((), ω) ∂P := by
    rw [Measure.dirac_prod, (measurableEmbedding_prodMk_left ()).integral_map]
  have hv (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 3) : ∫ ω : Unit × Ω,
      |Real.log (∑ a, Real.exp (h a + x * (s * g a ω.2))) -
        ∫ ω' : Unit × Ω, Real.log (∑ a, Real.exp (h a + x * (s * g a ω'.2)))
          ∂((Measure.dirac ()).prod P)| ∂((Measure.dirac ()).prod P) ≤ 3 * s := by
    have hvar (a : α) : ∫ ω, (x * s * g a ω) ^ 2 ∂P ≤ (3 * s) ^ 2 := by
      simp only [mul_pow _ (g a _), integral_const_mul, sq (g a _), ← hC, hC1, mul_one]
      exact pow_le_pow_left₀ (mul_nonneg hx.1 hs0.le)
        (mul_le_mul_of_nonneg_right hx.2 hs0.le) 2
    have key := integral_abs_log_sum_exp_sub_le_sqrt_of_hasGaussianLaw
      (g := fun a ω => x * s * g a ω) (hg.fun_smul (x * s)) hvar h
    rw [Real.sqrt_sq (by positivity)] at key
    simp only [hdirac]
    simpa only [mul_assoc, add_comm (h _)] using key
  have key := intervalIntegral_abs_gibbs_replica_defect_le (P₀ := Measure.dirac ())
    (X := fun _ => h) (s := s) (v := 3 * s) (fun _ => aemeasurable_const) (integrable_const _)
    hg hg0 hC hC1 (by nlinarith) (fun _ _ => rfl) hv (G := fun x ω => G (x * s) ω.2)
    (fun x ω => by simp only [hG, mul_assoc]) r₀ hΦ
  simp only [hdirac] at key
  rw [intervalIntegral.integral_comp_mul_right (fun t => |(∫ ω, ∫ τ, Φ (fun r => τ (some r)) *
      (∑ r ∈ univ.erase r₀, C (τ (some r₀)) (τ (some r)) -
        Fintype.card R * C (τ (some r₀)) (τ none)) ∂(Measure.pi fun _ : Option R => G t ω) ∂P) +
      (∫ ω, ∫ σ, Φ σ ∂(Measure.pi fun _ : R => G t ω) ∂P) *
      ∫ ω, ∫ τ, C (τ 0) (τ 1) ∂(Measure.pi fun _ : Fin 2 => G t ω) ∂P|) hs0.ne', one_mul] at key
  rw [smul_eq_mul, inv_mul_eq_div, div_le_div_iff_of_pos_right hs0] at key
  exact key.trans (by linarith)

/-- **The Ghirlanda–Guerra identities on average over the temperature.** Let `g` be a centered
Gaussian field on a finite set with `𝔼 g a ^ 2 = N > 0`, and let `C a b = N⁻¹ 𝔼 (g a * g b)`. Let
`G t` be the Gibbs measure of the energy `h + t g` with a fixed `h`, and let `|Φ| ≤ 1` be a function
of `n = |R|` replicas. The defect
`𝔼⟨Φ (∑_{r ≠ r₀} C(σ^{r₀}, σʳ) - n C(σ^{r₀}, σ^{n+1}))⟩ + 𝔼⟨Φ⟩ 𝔼⟨C(σ¹, σ²)⟩`, integrated in
absolute value over `t ∈ [0, b]`, is at most `(20 n + 80 √(b √N)) / √N`, which is of the order
`N ^ (-1 / 4)`. -/
theorem intervalIntegral_abs_gibbs_replica_defect_le_of_variance
    (hg : HasGaussianLaw (fun ω a => g a ω) P) (hg0 : ∀ a, ∫ ω, g a ω ∂P = 0) {N : ℝ} (hN : 0 < N)
    (hC : ∀ a b, N * C a b = ∫ ω, g a ω * g b ω ∂P) (hC1 : ∀ a, C a a = 1) {G : ℝ → Ω → Measure α}
    (hG : ∀ t ω, G t ω = Measure.count.tilted fun a => h a + t * g a ω) (r₀ : R)
    {Φ : (R → α) → ℝ} (hΦ : ∀ σ, |Φ σ| ≤ 1) {b : ℝ} (hb : 0 ≤ b) :
    ∫ t in (0 : ℝ)..b, |(∫ ω, ∫ τ, Φ (fun r => τ (some r)) *
          (∑ r ∈ univ.erase r₀, C (τ (some r₀)) (τ (some r)) -
            Fintype.card R * C (τ (some r₀)) (τ none)) ∂(Measure.pi fun _ : Option R => G t ω) ∂P) +
        (∫ ω, ∫ σ, Φ σ ∂(Measure.pi fun _ : R => G t ω) ∂P) *
        ∫ ω, ∫ τ, C (τ 0) (τ 1) ∂(Measure.pi fun _ : Fin 2 => G t ω) ∂P| ≤
      (20 * Fintype.card R + 80 * √(b * √N)) / √N := by
  have := Fintype.ofFinite α
  have := hg.isProbabilityMeasure
  have hN0 : 0 < √N := Real.sqrt_pos.2 hN
  -- the field with variance one and its Gibbs measures
  let g' : α → Ω → ℝ := fun a ω => (√N)⁻¹ * g a ω
  let G' : ℝ → Ω → Measure α := fun t ω => Measure.count.tilted fun a => h a + t * g' a ω
  have hGG (t : ℝ) : G t = G' (t * √N) := by
    funext ω
    simp only [hG, G', g', mul_assoc, mul_inv_cancel_left₀ hN0.ne']
  have hg' : HasGaussianLaw (fun ω a => g' a ω) P :=
    (hg.fun_smul (√N)⁻¹ :)
  have hg0' (a : α) : ∫ ω, g' a ω ∂P = 0 := by simp only [g', integral_const_mul, hg0, mul_zero]
  have hC' (a a' : α) : C a a' = ∫ ω, g' a ω * g' a' ω ∂P := by
    simp only [g', mul_mul_mul_comm _ (g a _), integral_const_mul, ← hC]
    rw [← mul_inv, Real.mul_self_sqrt hN.le, inv_mul_cancel_left₀ hN.ne']
  set D : ℝ → ℝ := fun t => (∫ ω, ∫ τ, Φ (fun r => τ (some r)) *
      (∑ r ∈ univ.erase r₀, C (τ (some r₀)) (τ (some r)) -
        Fintype.card R * C (τ (some r₀)) (τ none)) ∂(Measure.pi fun _ : Option R => G' t ω) ∂P) +
      (∫ ω, ∫ σ, Φ σ ∂(Measure.pi fun _ : R => G' t ω) ∂P) *
      ∫ ω, ∫ τ, C (τ 0) (τ 1) ∂(Measure.pi fun _ : Fin 2 => G' t ω) ∂P with hD
  have hDc : Continuous fun t => |D t| := (continuous_gibbs_replica_defect
    (fun a => (hg'.eval a).aemeasurable) (fun _ _ => rfl) r₀ Φ).abs
  have hD2 (t : ℝ) : |D t| ≤ 2 * Fintype.card R := abs_gibbs_replica_defect_le_two_mul
    (abs_covariance_le_one_of_hasGaussianLaw hg' hC' hC1) (fun _ => rfl) r₀ hΦ
  have key := intervalIntegral_le_add_rpow_of_dyadic (r := 1 / 2) (s₀ := 5) (A := 33)
    (B := 20 * Fintype.card R) (fun _ _ => hDc.intervalIntegrable _ _) (by norm_num) (by norm_num)
    (by norm_num) (fun T hT => ?_) (fun s hs => ?_) (T := b * √N) (by positivity)
  · simp only [hGG]
    rw [intervalIntegral.integral_comp_mul_right (fun t => |D t|) hN0.ne', zero_mul, smul_eq_mul,
      inv_mul_eq_div]
    refine div_le_div_of_nonneg_right (key.trans ?_) hN0.le
    rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
    have h2 : 1.414 ≤ √2 := Real.le_sqrt_of_sq_le (by norm_num)
    gcongr
    rw [div_le_iff₀ (by linarith)]
    linarith
  · have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := T)
      (f := fun t => |D t|) (C := 2 * Fintype.card R) fun t _ => by
        rw [Real.norm_eq_abs, abs_abs]
        exact hD2 t
    rw [sub_zero, abs_of_nonneg hT.1] at h1
    refine (le_abs_self _).trans (h1.trans ?_)
    have := mul_le_mul_of_nonneg_left hT.2 (by positivity : 0 ≤ 2 * (Fintype.card R : ℝ))
    linarith
  · rw [← Real.sqrt_eq_rpow]
    exact intervalIntegral_abs_gibbs_replica_defect_dyadic_le hg' hg0' hC' hC1 (fun _ _ => rfl) r₀
      hΦ hs

end ProbabilityTheory
