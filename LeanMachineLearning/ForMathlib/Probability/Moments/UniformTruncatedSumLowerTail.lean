/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Analysis.Normed.UnitBallNet
public import LeanMachineLearning.ForMathlib.Probability.Moments.LowerTailBoundedSum
public import LeanMachineLearning.ForMathlib.Probability.Moments.TruncatedSquare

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
  classical
  obtain ⟨A₀, hA₀r, hA₀c, hA₀n⟩ := exists_finset_closedBall_net E hρ hε
  set A : Finset E := A₀.image (· + z₀) with hA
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
  have hz' : ‖z - z₀‖ ≤ ρ := by simpa [dist_eq_norm] using hz
  obtain ⟨a, ha, haz⟩ := hA₀n (z - z₀) hz'
  have hvA : a + z₀ ∈ A := Finset.mem_image_of_mem _ ha
  have hvB : a + z₀ ∈ Metric.closedBall z₀ ρ := by
    simpa [dist_eq_norm] using hA₀r a ha
  have hzv : ‖z - (a + z₀)‖ ≤ 2 * ε := by
    rwa [show z - (a + z₀) = z - z₀ - a by abel]
  have hzr := hr z hz
  have hvr := hr _ hvB
  have hr0 : 0 ≤ r := (norm_nonneg _).trans hzr
  refine ⟨a + z₀, hvA, ?_⟩
  set v := a + z₀ with hv
  -- the net has at most `(1 + ρ / ε) ^ dim E` points
  have hlog : Real.log A.card ≤ finrank ℝ E * Real.log (1 + ρ / ε) := by
    have hpos : (0 : ℝ) < A.card := by exact_mod_cast Finset.card_pos.2 ⟨v, hvA⟩
    have hle : (A.card : ℝ) ≤ (1 + ρ / ε) ^ finrank ℝ E :=
      (by exact_mod_cast Finset.card_image_le : (A.card : ℝ) ≤ A₀.card).trans hA₀c
    calc Real.log A.card ≤ Real.log ((1 + ρ / ε) ^ finrank ℝ E) := Real.log_le_log hpos hle
      _ = _ := Real.log_pow _ _
  -- variation of the sum
  have hVs := abs_sum_min_inner_sq_sub_le_of_gram hd hΛ (fun i => η i ω) (hG ω hωG) c z v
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
          refine (abs_integral_min_sq_sub_sq_sub_le hd hq (hY i) (hq2 i) c z v).trans ?_
          have h2 : ‖z‖ + ‖v‖ ≤ 2 * r := by linarith
          have hs0 : 0 ≤ 2 * Real.sqrt d * q := by positivity
          gcongr
      _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]; ring
  have hsum : ∑ i, X v i ω = ∑ i, min d ((⟪η i ω, v⟫ ^ 2 - c) ^ 2) := rfl
  rw [hsum]
  have hl := (abs_le.1 hVs').1
  have he := (abs_le.1 hVe).2
  have hlt' : ∑ i, min d ((⟪η i ω, z⟫ ^ 2 - c) ^ 2) <
      (∑ i, ∫ ω', min d ((⟪η i ω', z⟫ ^ 2 - c) ^ 2) ∂P) / 2 -
        finrank ℝ E * Real.log (1 + ρ / ε) - t -
        (8 * Real.sqrt d * ε * r * Λ + 4 * Real.sqrt d * ε * r * Fintype.card ι * q) := hlt
  have hEq : ∑ i, ∫ ω', X v i ω' ∂P = ∑ i, ∫ ω', min d ((⟪η i ω', v⟫ ^ 2 - c) ^ 2) ∂P := rfl
  simp only [hEq]
  linarith

end ProbabilityTheory
