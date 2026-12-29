/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Probability.Moments.IndependentSum.UniformTruncatedSumLowerTail
import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.PatternConcentration
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Units
public import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.PivotSignArray
import LeanMachineLearning.ForMathlib.Probability.Independence.InfinitePi

/-!
# Uniform lower tail of the truncated penalty for the Hopfield patterns

Talagrand, Section 4.3, Proposition 4.3.8, for the sign array `ζ : ι × κ → Ω → ℤˣ` whose column
`k₀` is identically one and whose other entries are independent uniform signs (4.20). With
`R z = E min d ((⟪row, z⟫² - c)²)` for a uniformly random sign row,
`SpinGlasses.measureReal_exists_ball_sum_min_sq_lt_le_exp_of_pivot` says: on the event that the Gram
bound `∑ ⟪row i, w⟫² ≤ Λ ‖w‖²` holds, with probability at least `1 - exp (-t)`, simultaneously for
all `z` in a ball of norm at most `r`,
`∑ᵢ min d ((⟪row i, z⟫² - c)²) ≥ N R z / 2 - |κ| log (1 + ρ / ε) - t - (8 Λ + 4 N) √d ε r`.
Everything depends only on the squared projections of the rows, which a flip of a row by the sign
of its pivot entry does not change, so the pivot array is transported to the fully independent
uniform array (`measureReal_array_mem_eq_of_pivot`) where the general theorem
`ProbabilityTheory.measureReal_exists_ball_sum_min_sq_lt_le_exp` applies.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Module
open scoped RealInnerProductSpace

namespace SpinGlasses

variable {Ω ι κ : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- **Proposition 4.3.8 for the Hopfield sign array.** -/
theorem measureReal_exists_ball_sum_min_sq_lt_le_exp_of_pivot [Fintype ι] [Fintype κ]
    (k₀ : κ) {ζ : ι × κ → Ω → ℤˣ} (hζ : IsPivotSignArray k₀ ζ P)
    {d Λ r ρ ε c t : ℝ} (z₀ : EuclideanSpace ℝ κ) (hd : 0 ≤ d) (hd1 : d ≤ 1) (hΛ : 0 ≤ Λ)
    (hρ : 0 ≤ ρ) (hε : 0 < ε) (hr : ∀ z ∈ Metric.closedBall z₀ ρ, ‖z‖ ≤ r) :
    P.real {ω | (∀ w : EuclideanSpace ℝ κ, ∑ i, ⟪(WithLp.toLp 2 fun k => ((ζ (i, k) ω : ℤ) : ℝ) :
          EuclideanSpace ℝ κ), w⟫ ^ 2 ≤ Λ * ‖w‖ ^ 2) ∧
      ∃ z ∈ Metric.closedBall z₀ ρ,
        ∑ i, min d ((⟪(WithLp.toLp 2 fun k => ((ζ (i, k) ω : ℤ) : ℝ) : EuclideanSpace ℝ κ), z⟫ ^ 2 -
            c) ^ 2) <
          Fintype.card ι * (∫ u : κ → ℤˣ, min d ((⟪(WithLp.toLp 2 fun k => ((u k : ℤ) : ℝ) :
            EuclideanSpace ℝ κ), z⟫ ^ 2 - c) ^ 2)
              ∂(Measure.pi fun _ : κ => uniformOn (Set.univ : Set ℤˣ))) / 2 -
            Fintype.card κ * Real.log (1 + ρ / ε) - t -
            (8 * Real.sqrt d * ε * r * Λ + 4 * Real.sqrt d * ε * r * Fintype.card ι)} ≤
      Real.exp (-t) := by
  set P₀ : Measure (ι × κ → ℤˣ) := Measure.pi fun _ => uniformOn (Set.univ : Set ℤˣ) with hP₀
  set Q : Measure (κ → ℤˣ) := Measure.pi fun _ => uniformOn (Set.univ : Set ℤˣ) with hQ
  let row : (ι × κ → ℤˣ) → ι → EuclideanSpace ℝ κ := fun a i =>
    WithLp.toLp 2 fun k => ((a (i, k) : ℤ) : ℝ)
  -- the event, as a set of arrays
  set E : Set (ι × κ → ℤˣ) := {a | (∀ w : EuclideanSpace ℝ κ, ∑ i, ⟪row a i, w⟫ ^ 2 ≤ Λ * ‖w‖ ^ 2) ∧
      ∃ z ∈ Metric.closedBall z₀ ρ,
        ∑ i, min d ((⟪row a i, z⟫ ^ 2 - c) ^ 2) <
          Fintype.card ι * (∫ u : κ → ℤˣ, min d ((⟪(WithLp.toLp 2 fun k => ((u k : ℤ) : ℝ) :
            EuclideanSpace ℝ κ), z⟫ ^ 2 - c) ^ 2) ∂Q) / 2 -
            Fintype.card κ * Real.log (1 + ρ / ε) - t -
            (8 * Real.sqrt d * ε * r * Λ + 4 * Real.sqrt d * ε * r * Fintype.card ι)} with hE
  -- the event is invariant under flipping rows by their pivot entry
  have hflip : {a : ι × κ → ℤˣ | (fun p => a (p.1, k₀) * a p) ∈ E} = E := by
    ext a
    simp only [hE, Set.mem_ofPred_eq, row, inner_sq_sign_row_flip k₀ a]
  have h1 := measureReal_array_mem_eq_of_pivot k₀ hζ E
  rw [hflip] at h1
  refine le_trans (le_of_eq h1) ?_
  -- the fully independent uniform array
  obtain ⟨hη, hηlaw⟩ := iIndepFun_hasLaw_eval_pi (fun _ : ι × κ => uniformOn (Set.univ : Set ℤˣ))
  have hmeas : ∀ i, Measurable fun a : ι × κ → ℤˣ => row a i := fun i => measurable_of_finite _
  have hrows : iIndepFun (fun i a => row a i) P₀ :=
    sign_rows_indep (fun p => measurable_pi_apply p) hη
  have hmom := fun i x => (sign_row_subgaussian_and_second_moment (fun p => measurable_pi_apply p)
    hη hηlaw i x).2
  -- the expectation of a function of one row is the expectation over a uniform sign row
  have hrowlaw : ∀ i, HasLaw (fun a : ι × κ → ℤˣ => fun k => a (i, k)) Q P₀ := fun i => by
    have hind' : iIndepFun (fun k (a : ι × κ → ℤˣ) => a (i, k)) P₀ :=
      hη.precomp (g := fun k : κ => (i, k)) fun a b h => (Prod.mk.inj h).2
    exact hind'.hasLaw_pi fun k => hηlaw (i, k)
  have hexp : ∀ (z : EuclideanSpace ℝ κ) i,
      ∫ a, min d ((⟪row a i, z⟫ ^ 2 - c) ^ 2) ∂P₀ =
        ∫ u : κ → ℤˣ, min d ((⟪(WithLp.toLp 2 fun k => ((u k : ℤ) : ℝ) : EuclideanSpace ℝ κ),
          z⟫ ^ 2 - c) ^ 2) ∂Q := fun z i =>
    (hrowlaw i).integral_comp (f := fun u : κ → ℤˣ => min d
      ((⟪(WithLp.toLp 2 fun k => ((u k : ℤ) : ℝ) : EuclideanSpace ℝ κ), z⟫ ^ 2 - c) ^ 2))
      (measurable_of_finite _).aestronglyMeasurable
  have hgen := measureReal_exists_ball_sum_min_sq_lt_le_exp (P := P₀) (η := fun i a => row a i)
    hmeas hrows (d := d) (q := 1) (Λ := Λ) (r := r) (ρ := ρ) (ε := ε) (c := c) (t := t) z₀ hd hd1
    zero_le_one hΛ hρ hε (fun i w => MemLp.of_discrete) (fun i w => by
      rw [hmom i w, real_inner_self_eq_norm_sq, one_mul])
    (G := {a | ∀ w : EuclideanSpace ℝ κ, ∑ i, ⟪row a i, w⟫ ^ 2 ≤ Λ * ‖w‖ ^ 2}) (fun a ha => ha) hr
  refine le_trans (le_of_eq ?_) hgen
  congr 1
  ext a
  simp only [hE, Set.mem_ofPred_eq, hexp, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_one, finrank_euclideanSpace]

end SpinGlasses
