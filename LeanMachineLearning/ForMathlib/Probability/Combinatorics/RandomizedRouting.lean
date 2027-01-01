/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Combinatorics.HypercubeRouting
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Probability.UniformOn
public import TauCeti.Probability.Moments.Poisson.MGF
import LeanMachineLearning.ForMathlib.Probability.Concentration.LargestEventCount
import LeanMachineLearning.ForMathlib.Probability.Moments.PoissonMaximum
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Randomized routing on the hypercube

Each vertex `u` of the hypercube `ι → Bool` of dimension `n` sends a packet to `σ u`, where `σ` is a
permutation. If every packet takes the shortest path that changes the coordinates in increasing
order, then the congestion of an edge can be `2 ^ ⌈n / 2⌉`. In the scheme of Valiant and Brebner the
packet of `u` first goes to an intermediate vertex `W u`, and then from `W u` to `σ u`. The vertices
`W u` are independent and uniform. Then the expected maximal congestion is at most `5 n`.

The number of routes of each phase through a fixed edge is a sum of independent indicators with
mean `1`, so it has Poisson tails, and there are at most `n 2 ^ n` edges. The maximal congestion is
the largest number of independent events that occur together, so its variance is at most its mean.

## Main results

* `HypercubeRouting.hasPoissonUpperMGF_card_crosses`,
  `HypercubeRouting.hasPoissonUpperMGF_card_crosses_perm`: the congestion of one edge in each phase.
* `HypercubeRouting.integral_sup'_card_crosses_le`: the expected maximal congestion.
* `HypercubeRouting.variance_sup'_card_crosses_le`: its variance.

## References

* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities*, Oxford University Press
  (2013), Example 3.16 and Exercise 3.15.
* L. G. Valiant and G. J. Brebner, *Universal schemes for parallel communication*, Proc. 13th ACM
  Symposium on Theory of Computing (1981).
-/

open Finset MeasureTheory ProbabilityTheory Real TauCeti.Probability

public section

namespace HypercubeRouting

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {Ω : Type*} {mΩ : MeasurableSpace Ω}
  {μ : Measure Ω} {W : (ι → Bool) → Ω → ι → Bool}

/-- If exactly `2 ^ |ι|` pairs `(u, w)` have the property `P`, and the vertices `W u` are
independent and uniform, then the number of `u` with `P u (W u)` has Poisson tails with parameter
`1`. -/
private lemma hasPoissonUpperMGF_card_filter (hind : iIndepFun W μ)
    (hW : ∀ u, HasLaw (W u) (uniformOn .univ) μ) (P : (ι → Bool) → (ι → Bool) → Prop)
    [∀ u, DecidablePred (P u)] (hP : ∑ u, #{w | P u w} = 2 ^ Fintype.card ι) :
    HasPoissonUpperMGF (fun ω ↦ (#{u | P u (W u ω)} : ℝ)) 1 μ := by
  classical
  refine hasPoissonUpperMGF_card_filter_mem (A := fun u ↦ {w | P u w}) hind
    (fun u ↦ (hW u).aemeasurable) (fun u ↦ .of_discrete) ?_
  have h (u : ι → Bool) : μ.real (W u ⁻¹' {w | P u w}) = #{w | P u w} / 2 ^ Fintype.card ι := by
    rw [measureReal_def, ← Measure.map_apply_of_aemeasurable (hW u).aemeasurable .of_discrete,
      (hW u).map_eq]
    rw [uniformOn_univ, ← coe_filter_univ, Measure.count_apply_finset]
    simp
  rw [sum_congr rfl fun u _ ↦ h u, ← sum_div, ← Nat.cast_sum, hP]
  simp

/-- **The congestion of an edge in the first phase**, from `u` to `W u`, has Poisson tails with
parameter `1`. -/
theorem hasPoissonUpperMGF_card_crosses (hind : iIndepFun W μ)
    (hW : ∀ u, HasLaw (W u) (uniformOn .univ) μ) (i : ι) (x : ι → Bool) :
    HasPoissonUpperMGF (fun ω ↦ (#{u | Crosses u (W u ω) i x} : ℝ)) 1 μ :=
  hasPoissonUpperMGF_card_filter hind hW (fun u w ↦ Crosses u w i x) (sum_card_crosses i x)

/-- **The congestion of an edge in the second phase**, from `W u` to `σ u`, has Poisson tails with
parameter `1`. -/
theorem hasPoissonUpperMGF_card_crosses_perm (hind : iIndepFun W μ)
    (hW : ∀ u, HasLaw (W u) (uniformOn .univ) μ) (σ : Equiv.Perm (ι → Bool)) (i : ι)
    (x : ι → Bool) :
    HasPoissonUpperMGF (fun ω ↦ (#{u | Crosses (W u ω) (σ u) i x} : ℝ)) 1 μ := by
  refine hasPoissonUpperMGF_card_filter hind hW (fun u w ↦ Crosses w (σ u) i x) ?_
  rw [Equiv.sum_comp σ fun v ↦ #{w | Crosses w v i x}, ← sum_card_crosses i x]
  simp only [card_filter]
  exact sum_comm

/-- Every real function of finitely many random variables with finitely many values is integrable.
-/
private lemma integrable_comp {κ V : Type*} [Finite κ] [Finite V] [MeasurableSpace V]
    [MeasurableSingletonClass V] [IsFiniteMeasure μ] {Y : κ → Ω → V}
    (hY : ∀ u, AEMeasurable (Y u) μ) (F : (κ → V) → ℝ) : Integrable (fun ω ↦ F fun u ↦ Y u ω) μ :=
  have := Measure.isFiniteMeasure_map μ fun ω u ↦ Y u ω
  (Integrable.of_finite (f := F)).comp_aemeasurable (.of_eval hY)

/-- The maximal inequality for Poisson tails with parameter `1`, for one value per edge. -/
private lemma integral_sup'_le [Nonempty ι] [IsProbabilityMeasure μ]
    {Z : ι × (ι → Bool) → Ω → ℝ} (hZ : ∀ p, Integrable (Z p) μ)
    (h : ∀ p, HasPoissonUpperMGF (Z p) 1 μ) :
    ∫ ω, univ.sup' univ_nonempty (fun p ↦ Z p ω) ∂μ ≤ 5 / 2 * Fintype.card ι := by
  refine (integral_sup'_le_of_hasPoissonUpperMGF univ_nonempty (fun p _ ↦ hZ p) (fun p _ ↦ h p)
    one_pos).trans ?_
  have hn : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have h1 := log_le_sub_one_of_pos (one_pos.trans_le hn)
  have h2 := exp_one_lt_d9
  have h3 := log_two_lt_d9
  rw [div_one, card_univ, Fintype.card_prod]
  rw [Fintype.card_fun, Fintype.card_bool, Nat.cast_mul]
  rw [log_mul (by positivity) (by positivity), Nat.cast_pow, log_pow]
  rw [Nat.cast_ofNat]
  nlinarith

/-- **The expected maximal congestion of randomized routing is at most `5 n`** in dimension `n`. A
route that uses an edge in both phases is counted twice. -/
theorem integral_sup'_card_crosses_le [Nonempty ι] (hind : iIndepFun W μ)
    (hW : ∀ u, HasLaw (W u) (uniformOn .univ) μ) (σ : Equiv.Perm (ι → Bool)) :
    ∫ ω, univ.sup' univ_nonempty (fun p : ι × (ι → Bool) ↦
        (#{u | Crosses u (W u ω) p.1 p.2} : ℝ) +
          #{u | Crosses (W u ω) (σ u) p.1 p.2}) ∂μ ≤ 5 * Fintype.card ι := by
  have := hind.isProbabilityMeasure
  have hint := integrable_comp (μ := μ) fun u ↦ (hW u).aemeasurable
  have h1 := integral_sup'_le (fun p ↦ hint fun w ↦ (#{u | Crosses u (w u) p.1 p.2} : ℝ))
    fun p ↦ hasPoissonUpperMGF_card_crosses hind hW p.1 p.2
  have h2 := integral_sup'_le (fun p ↦ hint fun w ↦ (#{u | Crosses (w u) (σ u) p.1 p.2} : ℝ))
    fun p ↦ hasPoissonUpperMGF_card_crosses_perm hind hW σ p.1 p.2
  have hi1 := hint fun w ↦ univ.sup' univ_nonempty fun p : ι × (ι → Bool) ↦
    (#{u | Crosses u (w u) p.1 p.2} : ℝ)
  have hi2 := hint fun w ↦ univ.sup' univ_nonempty fun p : ι × (ι → Bool) ↦
    (#{u | Crosses (w u) (σ u) p.1 p.2} : ℝ)
  refine (integral_mono (hint fun w ↦ univ.sup' univ_nonempty fun p : ι × (ι → Bool) ↦
    (#{u | Crosses u (w u) p.1 p.2} : ℝ) + #{u | Crosses (w u) (σ u) p.1 p.2})
    (hi1.add hi2) fun ω ↦ sup'_le _ _ fun p hp ↦ add_le_add
      (le_sup' (fun p : ι × (ι → Bool) ↦ (#{u | Crosses u (W u ω) p.1 p.2} : ℝ)) hp)
      (le_sup' (fun p : ι × (ι → Bool) ↦
        (#{u | Crosses (W u ω) (σ u) p.1 p.2} : ℝ)) hp)).trans ?_
  rw [integral_add' hi1 hi2]
  linarith

/-- **The variance of the maximal congestion is at most its mean.** Here `Z` is the largest number
of packets whose route uses the same edge, in one of the two phases or in both. -/
theorem variance_sup'_card_crosses_le [Nonempty ι] (hind : iIndepFun W μ)
    (hW : ∀ u, HasLaw (W u) (uniformOn .univ) μ) (σ : Equiv.Perm (ι → Bool)) {Z : Ω → ℕ}
    (hZ : ∀ ω, Z ω = univ.sup' univ_nonempty fun p : ι × (ι → Bool) ↦
      #{u | Crosses u (W u ω) p.1 p.2 ∨ Crosses (W u ω) (σ u) p.1 p.2}) :
    Var[fun ω ↦ (Z ω : ℝ); μ] ≤ ∫ ω, (Z ω : ℝ) ∂μ ∧
      ∫ ω, (Z ω : ℝ) ∂μ ≤ 5 * Fintype.card ι := by
  have := hind.isProbabilityMeasure
  have hint := integrable_comp (μ := μ) fun u ↦ (hW u).aemeasurable
  simp only [hZ]
  refine ⟨variance_sup'_card_filter_mem_le_integral (s := (univ : Finset (ι × (ι → Bool)))) hind
    (fun u ↦ (hW u).aemeasurable) univ_nonempty
    (A := fun p u ↦ {w | Crosses u w p.1 p.2 ∨ Crosses w (σ u) p.1 p.2})
    fun _ _ _ ↦ .of_discrete, ?_⟩
  refine (integral_mono (hint fun w ↦ ((univ.sup' univ_nonempty fun p : ι × (ι → Bool) ↦
    #{u | Crosses u (w u) p.1 p.2 ∨ Crosses (w u) (σ u) p.1 p.2} : ℕ) : ℝ))
    (hint fun w ↦ univ.sup' univ_nonempty fun p : ι × (ι → Bool) ↦
      (#{u | Crosses u (w u) p.1 p.2} : ℝ) +
        #{u | Crosses (w u) (σ u) p.1 p.2}) fun ω ↦ ?_).trans
    (integral_sup'_card_crosses_le hind hW σ)
  obtain ⟨p, hp, h⟩ := exists_mem_eq_sup' (univ_nonempty (α := ι × (ι → Bool))) fun p ↦
    #{u | Crosses u (W u ω) p.1 p.2 ∨ Crosses (W u ω) (σ u) p.1 p.2}
  dsimp only
  rw [h, filter_or]
  refine le_trans ?_ (le_sup' (fun p : ι × (ι → Bool) ↦
    (#{u | Crosses u (W u ω) p.1 p.2} : ℝ) +
      #{u | Crosses (W u ω) (σ u) p.1 p.2}) hp)
  exact_mod_cast card_union_le _ _

end HypercubeRouting
