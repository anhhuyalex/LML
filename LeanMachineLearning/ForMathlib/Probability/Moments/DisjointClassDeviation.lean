/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.UniformOn
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Classes of disjoint sets: small entropy, small variance and a large deviation

A class of pairwise disjoint sets has covering numbers of at most `3 / ε ²` in `L²(Q)`, for every
probability measure `Q`. The singletons of a space with `N` points of equal mass have variance at
most `1 / N`, but one observation already produces a deviation of `1 - 1 / N`.

So an entropy bound `H` and the variance factor `σ ²` alone do not bound the expected largest
deviation by a multiple of `σ √(H (σ / 2))`. The bound
`ProbabilityTheory.integral_iSup_abs_sum_sub_integral_le_of_entropy` needs its condition on `σ` and
the sample size.

## Main results

* `ProbabilityTheory.exists_finset_integral_sq_indicator_sub_le`: nets of a class of disjoint sets.
* `ProbabilityTheory.exists_mul_sqrt_log_lt_integral_iSup_indicator_sub`: the largest deviation is
  not bounded by a multiple of `σ √(log (3 / (σ / 2) ²))`.

## References

* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities*, Oxford University Press
  (2013), Exercises 13.15 and 13.16.
-/

public section

open Finset MeasureTheory Real

namespace ProbabilityTheory

/-- **Nets of a class of disjoint sets**: for every probability measure `Q` and `ε ∈ (0, 1]` at most
`3 / ε ²` of the sets form a net of radius `ε` in `L²(Q)`. -/
theorem exists_finset_integral_sq_indicator_sub_le {T Z : Type*} [Finite T] [Nonempty T]
    [MeasurableSpace Z] (Q : Measure Z) [IsProbabilityMeasure Q] {A : T → Set Z}
    (hm : ∀ t, MeasurableSet (A t)) (hd : Pairwise fun s t => Disjoint (A s) (A t)) {ε : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ G : Finset T, log #G ≤ log (3 / ε ^ 2) ∧ ∀ t, ∃ s ∈ G,
      ∫ x, ((A t).indicator 1 x - (A s).indicator 1 x) ^ 2 ∂Q ≤ ε ^ 2 := by
  classical
  have := Fintype.ofFinite T
  have hε2 : 0 < ε ^ 2 := by positivity
  let t₀ := Classical.arbitrary T
  -- the sets of large mass, and one more set
  let B := univ.filter fun t => ε ^ 2 / 2 < Q.real (A t)
  have hB : #B * (ε ^ 2 / 2) ≤ 1 := by
    rw [← nsmul_eq_mul]
    refine (card_nsmul_le_sum B (fun t => Q.real (A t)) _ fun t ht =>
      (mem_filter.1 ht).2.le).trans ?_
    rw [← measureReal_biUnion_finset (fun s _ t _ hst => hd hst) fun t _ => hm t]
    exact measureReal_le_one
  have hdist {s t : T} (hst : s ≠ t) :
      ∫ x, ((A t).indicator 1 x - (A s).indicator 1 x) ^ 2 ∂Q = Q.real (A t) + Q.real (A s) := by
    have h1 (x : Z) : ((A t).indicator (1 : Z → ℝ) x - (A s).indicator 1 x) ^ 2 =
        (A t).indicator 1 x + (A s).indicator 1 x := by
      by_cases ht : x ∈ A t
      · simp [ht, Set.disjoint_right.1 (hd hst) ht]
      · by_cases hs : x ∈ A s <;> simp [ht, hs]
    simp only [h1]
    have hi (r : T) : Integrable ((A r).indicator (1 : Z → ℝ)) Q :=
      (integrable_const 1).indicator (hm r)
    rw [integral_add (hi t) (hi s), integral_indicator_one (hm t), integral_indicator_one (hm s)]
  have hself (t : T) :
      ∫ x, ((A t).indicator (1 : Z → ℝ) x - (A t).indicator 1 x) ^ 2 ∂Q ≤ ε ^ 2 := by
    simpa using hε2.le
  by_cases h₀ : ∃ t, t ∉ B
  · obtain ⟨t₁, ht₁⟩ := h₀
    refine ⟨insert t₁ B, log_le_log (by simp) ?_, fun t => ?_⟩
    · rw [card_insert_of_notMem ht₁, le_div_iff₀ hε2]
      push_cast
      have : ε ^ 2 ≤ 1 := pow_le_one₀ hε.le hε1
      linarith
    by_cases ht : t ∈ B
    · exact ⟨t, mem_insert_of_mem ht, hself t⟩
    refine ⟨t₁, mem_insert_self _ _, ?_⟩
    rcases eq_or_ne t₁ t with rfl | hne
    · exact hself t₁
    rw [hdist hne]
    simp only [B, mem_filter_univ, not_lt] at ht ht₁
    linarith
  · push Not at h₀
    refine ⟨B, log_le_log (by exact_mod_cast card_pos.2 ⟨t₀, h₀ t₀⟩) ?_,
      fun t => ⟨t, h₀ t, hself t⟩⟩
    rw [le_div_iff₀ hε2]
    linarith

/-- **One observation of a small variance**: for every `K` there are a finite space with `N` points
of equal mass `σ ²` such that the largest deviation of the singletons for a single observation has
a mean above `K σ √(log (3 / (σ / 2) ²))`. By
`ProbabilityTheory.exists_finset_integral_sq_indicator_sub_le` the logarithm is a bound for the
uniform entropy of the singletons at the radius `σ / 2`. -/
theorem exists_mul_sqrt_log_lt_integral_iSup_indicator_sub (K : ℝ) :
    ∃ N : ℕ, 0 < N ∧ ∃ σ : ℝ, 0 < σ ∧
      (∀ t : Fin N, (uniformOn (Set.univ : Set (Fin N))).real {t} = σ ^ 2) ∧
      K * (σ * √(log (3 / (σ / 2) ^ 2))) < ∫ x, ⨆ t : Fin N, (Set.indicator {t} (1 : Fin N → ℝ) x -
        (uniformOn (Set.univ : Set (Fin N))).real {t}) ∂uniformOn (Set.univ : Set (Fin N)) := by
  have h1 : Filter.Tendsto (fun N : ℕ => K * √(12 * (log (12 * N) / (12 * N)))) Filter.atTop
      (nhds 0) := by
    have h2 : Filter.Tendsto (fun N : ℕ => (12 * N : ℝ)) Filter.atTop Filter.atTop :=
      tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num)
    have h3 := (isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp h2).const_mul 12
    simpa using (h3.sqrt).const_mul K
  obtain ⟨N, hN, hN2⟩ := ((h1.eventually_lt_const (show (0 : ℝ) < 1 / 2 by norm_num)).and
    (Filter.eventually_ge_atTop 2)).exists
  have hN0 : (0 : ℝ) < N := by exact_mod_cast two_pos.trans_le hN2
  have : Nonempty (Fin N) := ⟨⟨0, by lia⟩⟩
  have hμ (t : Fin N) : (uniformOn (Set.univ : Set (Fin N))).real {t} = (√N)⁻¹ ^ 2 := by
    rw [inv_pow, sq_sqrt hN0.le, measureReal_def, uniformOn_univ]
    simp
  refine ⟨N, by lia, (√N)⁻¹, by positivity, hμ, ?_⟩
  have h4 : K * ((√N)⁻¹ * √(log (3 / ((√N)⁻¹ / 2) ^ 2))) =
      K * √(12 * (log (12 * N) / (12 * N))) := by
    have h9 : 3 / ((√N)⁻¹ / 2) ^ 2 = 12 * N := by
      rw [div_pow, inv_pow, sq_sqrt hN0.le]
      field_simp
      norm_num
    rw [h9, ← sqrt_inv, ← sqrt_mul (by positivity)]
    congr 2
    field_simp
  rw [h4]
  refine hN.trans_le ?_
  have h5 : (1 / 2 : ℝ) ≤ 1 - (√N)⁻¹ ^ 2 := by
    have h6 : (2 : ℝ) ≤ N := by exact_mod_cast hN2
    have h7 := inv_anti₀ two_pos h6
    rw [inv_pow, sq_sqrt hN0.le]
    linarith
  have h8 := integral_mono (μ := uniformOn (Set.univ : Set (Fin N)))
    (integrable_const (1 / 2 : ℝ)) (.of_finite (f := fun x => ⨆ t : Fin N,
      (Set.indicator {t} (1 : Fin N → ℝ) x - (uniformOn (Set.univ : Set (Fin N))).real {t})))
      fun x => h5.trans ((by simp [hμ] : _ = _).trans_le (le_ciSup (f := fun t : Fin N =>
        Set.indicator {t} (1 : Fin N → ℝ) x - (uniformOn (Set.univ : Set (Fin N))).real {t})
          (Set.finite_range _).bddAbove x))
  simpa using h8

end ProbabilityTheory
