/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.TanhRootEstimates
public import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.LocalConvexity
public import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.RowSelection

/-!
# Local concavity of the Hopfield smoothed log-weight near the pattern

Talagrand, Section 4.2, proof of Theorem 4.2.2. For patterns `η : ι → E`, a direction `e` with
`⟪η i, e⟫ = 1` for all `i` (the pattern direction `e_{k₀}`), a root `m = tanh (β m + h)` and
`w = z - m e`, the second derivative of `ψ` at `z` involves the weights
`q i = 1 - tanh (β (m + ⟪η i, w⟫) + h) ^ 2`.

* `SpinGlasses.sum_mul_sq_inner_le_of_pointwise`: if `q i ≤ d` for the rows with
  `|⟪η i, w⟫| < s` and `q i ≤ d + e'` for all rows, then
  `∑ i, q i ⟪η i, v⟫ ^ 2 ≤ d ∑ i, ⟪η i, v⟫ ^ 2 + e' ∑ i ∈ {s ≤ |⟪η i, w⟫|}, ⟪η i, v⟫ ^ 2`.
* `SpinGlasses.concaveOn_closedBall_sum_log_cosh_of_selection`: concavity of `ψ + κ N ‖·‖ ^ 2` on a
  closed ball around `m e` from a full-array bound and a selection bound.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped RealInnerProductSpace

namespace SpinGlasses

/-- **Splitting the weighted sum into good and bad rows.** -/
theorem sum_mul_sq_inner_le_of_pointwise {E ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [Fintype ι] (η : ι → E) (q : ι → ℝ) {d e s : ℝ} (w v : E)
    (hgood : ∀ i, |⟪η i, w⟫| < s → q i ≤ d) (hall : ∀ i, q i ≤ d + e) :
    ∑ i, q i * ⟪η i, v⟫ ^ 2 ≤ d * ∑ i, ⟪η i, v⟫ ^ 2 +
      e * ∑ i ∈ Finset.univ.filter (fun i => s ≤ |⟪η i, w⟫|), ⟪η i, v⟫ ^ 2 := by
  have h1 : ∀ i, q i * ⟪η i, v⟫ ^ 2 ≤ d * ⟪η i, v⟫ ^ 2 +
      if s ≤ |⟪η i, w⟫| then e * ⟪η i, v⟫ ^ 2 else 0 := fun i => by
    by_cases hs : s ≤ |⟪η i, w⟫|
    · simp only [hs, ↓reduceIte]
      nlinarith [hall i, sq_nonneg ⟪η i, v⟫]
    · simp only [hs, ↓reduceIte]
      nlinarith [hgood i (not_le.1 hs), sq_nonneg ⟪η i, v⟫]
  calc ∑ i, q i * ⟪η i, v⟫ ^ 2
      ≤ ∑ i, (d * ⟪η i, v⟫ ^ 2 + if s ≤ |⟪η i, w⟫| then e * ⟪η i, v⟫ ^ 2 else 0) :=
        Finset.sum_le_sum fun i _ => h1 i
    _ = d * ∑ i, ⟪η i, v⟫ ^ 2 + e * ∑ i ∈ Finset.univ.filter (fun i => s ≤ |⟪η i, w⟫|),
          ⟪η i, v⟫ ^ 2 := by
        rw [Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_const_zero, add_zero,
          Finset.mul_sum, Finset.mul_sum]

/-- **Concavity on a ball around the pattern direction** (Talagrand, proof of Theorem 4.2.2).
Let `e` satisfy `⟪η i, e⟫ = 1` for all `i` and let `m` be a root `tanh (β m + h) = m` (not needed
here: only the pointwise bounds `hgood` and `hall` on the weights are used). Suppose
* rows with `|⟪η i, w⟫| < s` have weight at most `d`, and all rows have weight at most `d + e'`;
* `∑ i, ⟪η i, v⟫ ^ 2 ≤ N (1 + ρ) ‖v‖ ^ 2` for all `v`;
* `∑ i ∈ {b ‖w‖ ≤ |⟪η i, w⟫|}, ⟪η i, v⟫ ^ 2 ≤ A ‖v‖ ^ 2` for all `v` and `w ≠ 0`;
* `b r ≤ s`, and `β ^ 2 (d (1 + ρ) N + e' A) ≤ N (β - 2 κ)`.
Then `ψ + κ N ‖·‖ ^ 2` is concave on the closed ball of radius `r` around `m e`. -/
theorem concaveOn_closedBall_sum_log_cosh_of_selection {E ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [Fintype ι] (η : ι → E) (e : E) (he : ∀ i, ⟪η i, e⟫ = 1)
    {β h m d e' s b ρ A κ r : ℝ} (hs : 0 < s) (hb : 0 ≤ b) (hbr : b * r ≤ s) (hA : 0 ≤ A)
    (hgood : ∀ x : ℝ, |x| < s → 1 - Real.tanh (β * (m + x) + h) ^ 2 ≤ d)
    (hall : ∀ x : ℝ, 1 - Real.tanh (β * (m + x) + h) ^ 2 ≤ d + e')
    (hd : 0 ≤ d) (he' : 0 ≤ e')
    (hfull : ∀ v : E, ∑ i, ⟪η i, v⟫ ^ 2 ≤ Fintype.card ι * (1 + ρ) * ‖v‖ ^ 2)
    (hsel : ∀ w : E, w ≠ 0 → ∀ v : E,
      ∑ i ∈ Finset.univ.filter (fun i => b * ‖w‖ ≤ |⟪η i, w⟫|), ⟪η i, v⟫ ^ 2 ≤ A * ‖v‖ ^ 2)
    (hnum : β ^ 2 * (d * (1 + ρ) * Fintype.card ι + e' * A) ≤ Fintype.card ι * (β - 2 * κ)) :
    ConcaveOn ℝ (Metric.closedBall (m • e) r) fun z : E =>
      ∑ i, Real.log (Real.cosh (β * ⟪η i, z⟫ + h)) - β * Fintype.card ι / 2 * ‖z‖ ^ 2 +
        κ * Fintype.card ι * ‖z‖ ^ 2 := by
  have key := concaveOn_sum_log_cosh_sub_sq_norm η β (Fintype.card ι * (β - 2 * κ))
    (fun _ => h) (convex_closedBall (m • e) r) (fun z hz v => by
      set w := z - m • e with hw
      have hwr : ‖w‖ ≤ r := by rwa [mem_closedBall_iff_norm] at hz
      have hz' : ∀ i, ⟪η i, z⟫ = m + ⟪η i, w⟫ := fun i => by
        rw [hw, inner_sub_right, inner_smul_right, he i]; ring
      have hsplit := sum_mul_sq_inner_le_of_pointwise η
        (fun i => 1 - Real.tanh (β * ⟪η i, z⟫ + h) ^ 2) (s := s) (d := d) (e := e') w v
        (fun i hi => by rw [hz' i]; exact hgood _ hi) (fun i => by rw [hz' i]; exact hall _)
      have hbad : ∑ i ∈ Finset.univ.filter (fun i => s ≤ |⟪η i, w⟫|), ⟪η i, v⟫ ^ 2 ≤
          A * ‖v‖ ^ 2 := by
        by_cases hw0 : w = 0
        · have : Finset.univ.filter (fun i => s ≤ |⟪η i, w⟫|) = ∅ :=
            Finset.filter_eq_empty_iff.2 fun i _ => by simp [hw0, hs]
          rw [this, Finset.sum_empty]; positivity
        · refine (Finset.sum_le_sum_of_subset_of_nonneg ?_ fun i _ _ => sq_nonneg _).trans
            (hsel w hw0 v)
          intro i hi
          have := (Finset.mem_filter.1 hi).2
          exact Finset.mem_filter.2
            ⟨Finset.mem_univ _, le_trans (by nlinarith [norm_nonneg w]) this⟩
      calc ∑ i, β ^ 2 * ⟪η i, v⟫ ^ 2 * (1 - Real.tanh (β * ⟪η i, z⟫ + (fun _ => h) i) ^ 2)
          = β ^ 2 * ∑ i, (1 - Real.tanh (β * ⟪η i, z⟫ + h) ^ 2) * ⟪η i, v⟫ ^ 2 := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
        _ ≤ β ^ 2 * (d * (Fintype.card ι * (1 + ρ) * ‖v‖ ^ 2) + e' * (A * ‖v‖ ^ 2)) := by
            gcongr
            · exact hsplit.trans (add_le_add (mul_le_mul_of_nonneg_left (hfull v) hd)
                (mul_le_mul_of_nonneg_left hbad he'))
        _ = β ^ 2 * (d * (1 + ρ) * Fintype.card ι + e' * A) * ‖v‖ ^ 2 := by ring
        _ ≤ Fintype.card ι * (β - 2 * κ) * ‖v‖ ^ 2 := by gcongr)
  convert key using 2 with z
  ring

/-- **Local concavity with explicit failure probability** (Talagrand, proof of Theorem 4.2.2).
Let `ζ : ι × κ → Ω → ℤˣ` have the first pattern `k₀` identically one and the other entries
independent uniform signs. With the pointwise bounds on the weights of
`concaveOn_closedBall_sum_log_cosh_of_selection` (for `A = 801 N a ^ 2`), the loads
`M ≤ ρ ^ 2 N / 819200` and `M ≤ N a ^ 2`, and `b ≥ 100 √(log (2 / a))`,
`ψ + κ N ‖·‖ ^ 2` fails to be concave on the closed ball of radius `r` around `m e_{k₀}` with
probability at most `(204800 / ρ ^ 2) exp (-N ρ ^ 2 / 204800) + 4 exp (-N a ^ 2)`. -/
theorem measureReal_not_concaveOn_closedBall_le {Ω ι κ : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] [Fintype ι] [Fintype κ] [DecidableEq κ] (k₀ : κ)
    {ζ : ι × κ → Ω → ℤˣ} (hpiv : ∀ i ω, ζ (i, k₀) ω = 1)
    (hind : iIndepFun (fun (q : {p : ι × κ // p.2 ≠ k₀}) => ζ q.val) P)
    (hlaw : ∀ q : {p : ι × κ // p.2 ≠ k₀}, HasLaw (ζ q.val) (uniformOn (Set.univ : Set ℤˣ)) P)
    {β h m d e' s b ρ a κ' r : ℝ} (hs : 0 < s) (hbr : b * r ≤ s)
    (hgood : ∀ x : ℝ, |x| < s → 1 - Real.tanh (β * (m + x) + h) ^ 2 ≤ d)
    (hall : ∀ x : ℝ, 1 - Real.tanh (β * (m + x) + h) ^ 2 ≤ d + e')
    (hd : 0 ≤ d) (he' : 0 ≤ e') (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (ha0 : 0 < a) (ha1 : a < 1)
    (hb : 100 * Real.sqrt (Real.log (2 / a)) ≤ b)
    (hnum : β ^ 2 * (d * (1 + ρ) * Fintype.card ι + e' * (801 * (Fintype.card ι * a ^ 2))) ≤
      Fintype.card ι * (β - 2 * κ'))
    (hloadρ : (Fintype.card κ : ℝ) ≤ ρ ^ 2 / 819200 * Fintype.card ι)
    (hloada : (Fintype.card κ : ℝ) ≤ Fintype.card ι * a ^ 2) :
    P.real {ω | ¬ ConcaveOn ℝ (Metric.closedBall (m • EuclideanSpace.single k₀ (1 : ℝ)) r)
        fun z : EuclideanSpace ℝ κ =>
          ∑ i, Real.log (Real.cosh (β * ⟪(WithLp.toLp 2 fun k => ((ζ (i, k) ω : ℤ) : ℝ) :
              EuclideanSpace ℝ κ), z⟫ + h)) - β * Fintype.card ι / 2 * ‖z‖ ^ 2 +
            κ' * Fintype.card ι * ‖z‖ ^ 2} ≤
      204800 / ρ ^ 2 * Real.exp (-((Fintype.card ι : ℝ) * ρ ^ 2 / 204800)) +
        4 * Real.exp (-(Fintype.card ι * a ^ 2)) := by
  have hb0 : 0 ≤ b := le_trans (by positivity) hb
  refine le_trans (measureReal_mono (s₂ := {ω | ∃ v : EuclideanSpace ℝ κ,
      Fintype.card ι * (1 + ρ) * ‖v‖ ^ 2 <
        ∑ i, ⟪(WithLp.toLp 2 fun k => ((ζ (i, k) ω : ℤ) : ℝ) : EuclideanSpace ℝ κ), v⟫ ^ 2} ∪
    {ω | ∃ w : EuclideanSpace ℝ κ, w ≠ 0 ∧ ∃ v : EuclideanSpace ℝ κ,
        801 * (Fintype.card ι * a ^ 2) * ‖v‖ ^ 2 <
          ∑ i ∈ Finset.univ.filter (fun i => b * ‖w‖ ≤
              |⟪(WithLp.toLp 2 fun k => ((ζ (i, k) ω : ℤ) : ℝ) : EuclideanSpace ℝ κ), w⟫|),
            ⟪(WithLp.toLp 2 fun k => ((ζ (i, k) ω : ℤ) : ℝ) : EuclideanSpace ℝ κ), v⟫ ^ 2})
    ?_ (measure_ne_top _ _)) ?_
  · intro ω hω
    by_contra hnot
    rw [Set.mem_union, not_or, Set.mem_ofPred_eq, Set.mem_ofPred_eq, not_exists,
      not_exists] at hnot
    refine hω (concaveOn_closedBall_sum_log_cosh_of_selection
      (fun i => (WithLp.toLp 2 fun k => ((ζ (i, k) ω : ℤ) : ℝ) : EuclideanSpace ℝ κ))
      (EuclideanSpace.single k₀ (1 : ℝ))
      (fun i => by rw [EuclideanSpace.inner_single_right]; simp [hpiv]) hs hb0 hbr
      (by positivity) hgood hall hd he' (fun v => not_lt.1 (hnot.1 v)) (fun w hw v => ?_) hnum)
    exact not_lt.1 fun hlt => hnot.2 w ⟨hw, v, hlt⟩
  · refine (measureReal_union_le _ _).trans (add_le_add ?_ ?_)
    · exact measureReal_exists_sum_sq_inner_gt_le k₀ hpiv hind hlaw hρ0 hρ1 hloadρ
    · exact measureReal_exists_sum_sq_inner_filter_gt_le k₀ hpiv hind hlaw ha0 ha1 hb hloada

end SpinGlasses
