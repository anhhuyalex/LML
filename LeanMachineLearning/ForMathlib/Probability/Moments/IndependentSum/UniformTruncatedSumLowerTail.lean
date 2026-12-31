/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Probability.Moments.IndependentSum.LowerTailBoundedSum
import LeanMachineLearning.ForMathlib.Probability.Moments.TruncatedSquare
import TauCeti.Analysis.Normed.Module.CoveringNumber
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Independence.Basic
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.TruncatedSquare
import Mathlib.Tactic.Positivity.Finset

/-!
# Uniform lower tail of a truncated sum over a ball

Talagrand, Proposition 4.3.8. Let `η i` be independent random vectors in a finite-dimensional real
inner product space and `Xᵢ(z) = min d ((⟪η i, z⟫² - c)²)`. On the event that the Gram bound
`∑ ⟪η i, w⟫² ≤ Λ ‖w‖²` holds, with probability at least `1 - exp (-t)`, simultaneously for all
`z` in a closed ball `B (z₀, ρ)` of points of norm at most `r`,
`∑ Xᵢ(z) ≥ (∑ E Xᵢ(z)) / 2 - dim E log (1 + ρ / ε) - t - (8 Λ + 4 N q) √d ε r`.
The proof applies the finite-family lower tail (`measureReal_exists_sum_le_le_exp`) to a
`2 ε`-net of the ball and transfers to every point by the two variation bounds of Lemma 4.3.10.
-/

@[expose] public section

open MeasureTheory Finset Module

open scoped RealInnerProductSpace

namespace ProbabilityTheory

variable {Ω E ι : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Fintype ι] {P : Measure Ω}

omit [MeasurableSpace E] [BorelSpace E] in
/-- A `2 ε`-net of the closed ball of center `z₀` and radius `ρ`, contained in this ball, with at
most `(1 + ρ / ε) ^ dim E` points. -/
private theorem exists_finset_net_closedBall (z₀ : E) {ρ ε : ℝ} (hρ : 0 ≤ ρ) (hε : 0 < ε) :
    ∃ A : Finset E, (∀ v ∈ A, v ∈ Metric.closedBall z₀ ρ) ∧
      (∀ z ∈ Metric.closedBall z₀ ρ, ∃ v ∈ A, ‖z - v‖ ≤ 2 * ε) ∧
        Real.log A.card ≤ finrank ℝ E * Real.log (1 + ρ / ε) := by
  obtain ⟨A, hAr, hAn, hAc⟩ := TauCeti.exists_finset_isCover_of_subset_closedBall (E := E) (x := z₀)
    (r := ⟨ρ, hρ⟩) (ε := ⟨2 * ε, by positivity⟩) (NNReal.coe_ne_zero.1 (mul_pos two_pos hε).ne')
    Set.Subset.rfl
  have hval : 1 + 2 * ρ / (2 * ε) = 1 + ρ / ε := by rw [mul_div_mul_left _ _ two_ne_zero]
  refine ⟨A, fun v hv => hAr hv, fun z hz => ?_, ?_⟩
  · obtain ⟨v, hv, hzv⟩ := hAn hz
    refine ⟨v, hv, ?_⟩
    have h : edist z v ≤ ENNReal.ofReal (2 * ε) := by
      rw [ENNReal.ofReal_eq_coe_nnreal (by positivity)]
      exact hzv
    rwa [edist_dist, ENNReal.ofReal_le_ofReal_iff (by positivity), dist_eq_norm] at h
  · obtain ⟨v, hv, -⟩ := hAn (Metric.mem_closedBall_self hρ)
    rw [← Real.log_pow, ← hval]
    exact Real.log_le_log (by exact_mod_cast card_pos.2 ⟨v, hv⟩) hAc

/-- **Uniform lower tail over a ball (Talagrand, Proposition 4.3.8).** Let `η i` be independent
random vectors with `E ⟪η i, w⟫² ≤ q ‖w‖²`, `0 ≤ d ≤ 1`, and suppose that `∑ ⟪η i ω, w⟫² ≤ Λ ‖w‖²`
for every `w` and every `ω ∈ G`. If all points of `closedBall z₀ ρ` have norm at most `r`, then the
probability that `ω ∈ G` and some `z` in the ball has
`∑ᵢ min d ((⟪η i ω, z⟫² - c)²) < (∑ᵢ E min d ((⟪η i, z⟫² - c)²)) / 2 - dim E log (1 + ρ / ε) - t -
  (8 √d ε r Λ + 4 √d ε r N q)` is at most `exp (-t)`. -/
theorem measureReal_exists_ball_sum_min_sq_lt_le_exp [IsProbabilityMeasure P] {η : ι → Ω → E}
    (hη : ∀ i, Measurable (η i)) (hind : iIndepFun η P) {d q Λ r ρ ε c t : ℝ} (z₀ : E)
    (hd : 0 ≤ d) (hd1 : d ≤ 1) (hq : 0 ≤ q) (hΛ : 0 ≤ Λ) (hρ : 0 ≤ ρ) (hε : 0 < ε)
    (hY : ∀ i (w : E), MemLp (fun ω => ⟪η i ω, w⟫) 2 P)
    (hq2 : ∀ i (w : E), ∫ ω, ⟪η i ω, w⟫ ^ 2 ∂P ≤ q * ‖w‖ ^ 2) {G : Set Ω}
    (hG : ∀ ω ∈ G, ∀ w : E, ∑ i, ⟪η i ω, w⟫ ^ 2 ≤ Λ * ‖w‖ ^ 2)
    (hr : ∀ z ∈ Metric.closedBall z₀ ρ, ‖z‖ ≤ r) :
    P.real {ω | ω ∈ G ∧ ∃ z ∈ Metric.closedBall z₀ ρ,
        ∑ i, min d ((⟪η i ω, z⟫ ^ 2 - c) ^ 2) <
          (∑ i, ∫ ω', min d ((⟪η i ω', z⟫ ^ 2 - c) ^ 2) ∂P) / 2 -
            finrank ℝ E * Real.log (1 + ρ / ε) - t -
            (8 * Real.sqrt d * ε * r * Λ + 4 * Real.sqrt d * ε * r * Fintype.card ι * q)} ≤
      Real.exp (-t) := by
  obtain ⟨A, hAr, hAn, hlog⟩ := exists_finset_net_closedBall z₀ hρ hε
  set X : E → ι → Ω → ℝ := fun v i ω => min d ((⟪η i ω, v⟫ ^ 2 - c) ^ 2) with hX
  have hg : ∀ v : E, Measurable fun x : E => min d ((⟪x, v⟫ ^ 2 - c) ^ 2) := fun v => by
    fun_prop
  have hmeas : ∀ v i, Measurable (X v i) := fun v i => (hg v).comp (hη i)
  have hind' : ∀ v, iIndepFun (X v) P := fun v =>
    hind.comp (fun _ x => min d ((⟪x, v⟫ ^ 2 - c) ^ 2)) fun _ => hg v
  have hnet := measureReal_exists_sum_le_le_exp A (X := X) hind'
    (fun v i => (hmeas v i).aemeasurable)
    (fun v i => ae_of_all _ fun ω => le_min hd (sq_nonneg _))
    (fun v i => ae_of_all _ fun ω => (min_le_left _ _).trans hd1) t
  refine le_trans (measureReal_mono ?_ (measure_ne_top _ _)) hnet
  rintro ω ⟨hωG, z, hz, hlt⟩
  obtain ⟨v, hvA, hzv⟩ := hAn z hz
  have hzr := hr z hz
  have hvr := hr v (hAr v hvA)
  refine ⟨v, hvA, ?_⟩
  -- variation of the sum
  have hVs := abs_sum_min_inner_sq_sub_le_of_gram (d := d) (fun i => η i ω) (hG ω hωG) c z v
  have hVs' : |∑ i, min d ((⟪η i ω, z⟫ ^ 2 - c) ^ 2) - ∑ i, min d ((⟪η i ω, v⟫ ^ 2 - c) ^ 2)| ≤
      8 * Real.sqrt d * ε * r * Λ := by
    refine hVs.trans ?_
    have h2 : ‖z‖ + ‖v‖ ≤ 2 * r := by linarith
    have hs0 : 0 ≤ 2 * Real.sqrt d * Λ := by positivity
    calc 2 * Real.sqrt d * Λ * ‖z - v‖ * (‖z‖ + ‖v‖)
        ≤ 2 * Real.sqrt d * Λ * (2 * ε) * (2 * r) := by gcongr
      _ = _ := by ring
  -- variation of the expectations
  have hVe : |∑ i, ∫ ω', min d ((⟪η i ω', z⟫ ^ 2 - c) ^ 2) ∂P -
      ∑ i, ∫ ω', min d ((⟪η i ω', v⟫ ^ 2 - c) ^ 2) ∂P| ≤
      8 * Real.sqrt d * ε * r * Fintype.card ι * q := by
    rw [← Finset.sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ i, |∫ ω', min d ((⟪η i ω', z⟫ ^ 2 - c) ^ 2) ∂P -
          ∫ ω', min d ((⟪η i ω', v⟫ ^ 2 - c) ^ 2) ∂P|
        ≤ ∑ _i : ι, 2 * Real.sqrt d * q * (2 * ε) * (2 * r) := sum_le_sum fun i _ => by
          refine (abs_integral_min_sq_sub_sq_sub_le (hY i) (hq2 i) c z v).trans ?_
          have h2 : ‖z‖ + ‖v‖ ≤ 2 * r := by linarith
          gcongr
      _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]; ring
  have hsum : ∑ i, X v i ω = ∑ i, min d ((⟪η i ω, v⟫ ^ 2 - c) ^ 2) := rfl
  rw [hsum]
  have hl := (abs_le.1 hVs').1
  have he := (abs_le.1 hVe).2
  have hEq : ∑ i, ∫ ω', X v i ω' ∂P = ∑ i, ∫ ω', min d ((⟪η i ω', v⟫ ^ 2 - c) ^ 2) ∂P := rfl
  simp only [hEq]
  linarith

end ProbabilityTheory
