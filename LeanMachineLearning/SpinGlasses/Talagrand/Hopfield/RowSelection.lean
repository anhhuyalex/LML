/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.ExpLogInvBound
public import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.TwentyFivePowExp
public import LeanMachineLearning.ForMathlib.Data.Nat.ChooseLeExp
public import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.PatternConcentration

/-!
# Rows selected by a large projection

Talagrand, Section 4.2, Proposition 4.2.6. For rows `r i` and a direction `w`, let
`J(w) = {i | b ‖w‖ ≤ |⟪r i, w⟫|}`.

* `SpinGlasses.sum_sq_inner_filter_le_of_good`: the deterministic selection argument. If every
  `j`-subset `J` of rows satisfies `∑ i ∈ J, ⟪r i, v⟫ ^ 2 ≤ (j + t) ‖v‖ ^ 2` and
  `t < j (b ^ 2 - 1)`, then `∑ i ∈ J(w), ⟪r i, v⟫ ^ 2 ≤ (j + t) ‖v‖ ^ 2` for all `v` and `w ≠ 0`.
* `SpinGlasses.measureReal_exists_card_eq_sum_sq_inner_gt_le`: the bound of these quadratic forms
  for all `j`-subsets of sign rows, except with probability `4 exp (-A)`. The two theorems below use
  it with different sizes `j`.
* `SpinGlasses.measureReal_exists_sum_sq_inner_filter_gt_le`: Proposition 4.2.6.
* `SpinGlasses.measureReal_exists_card_le_sum_sq_inner_gt_le_of_load`: Proposition A.9.5.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

namespace SpinGlasses

/-- **Deterministic selection argument** (Proposition 4.2.6). If the quadratic forms of all
`j`-subsets of rows are bounded by `(j + t) ‖v‖ ^ 2` and `t < j (b ^ 2 - 1)`, then for `w ≠ 0` the
set `J(w)` of rows with `b ‖w‖ ≤ |⟪r i, w⟫|` has fewer than `j` elements, so the same bound holds
for the sum over `J(w)`. -/
theorem sum_sq_inner_filter_le_of_good {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Fintype ι] (r : ι → E) {j : ℕ} (hj : j ≤ Fintype.card ι) {t b : ℝ} (hb : 0 ≤ b)
    (hgood : ∀ J : Finset ι, J.card = j → ∀ v : E,
      ∑ i ∈ J, ⟪r i, v⟫ ^ 2 ≤ (j + t) * ‖v‖ ^ 2)
    (hjb : t < j * (b ^ 2 - 1)) {w : E} (hw : w ≠ 0) (v : E) :
    ∑ i ∈ Finset.univ.filter (fun i => b * ‖w‖ ≤ |⟪r i, w⟫|), ⟪r i, v⟫ ^ 2 ≤
      (j + t) * ‖v‖ ^ 2 := by
  set S := Finset.univ.filter (fun i => b * ‖w‖ ≤ |⟪r i, w⟫|) with hS
  have hw2 : 0 < ‖w‖ ^ 2 := by positivity
  by_cases hcard : j ≤ S.card
  · exfalso
    obtain ⟨J, hJS, hJc⟩ := Finset.exists_subset_card_eq hcard
    have h1 : ∑ i ∈ J, (b * ‖w‖) ^ 2 ≤ ∑ i ∈ J, ⟪r i, w⟫ ^ 2 :=
      Finset.sum_le_sum fun i hi => by
        have := (Finset.mem_filter.1 (hJS hi)).2
        rw [← sq_abs ⟪r i, w⟫]
        exact pow_le_pow_left₀ (by positivity) this 2
    have h2 := hgood J hJc w
    rw [Finset.sum_const, hJc, nsmul_eq_mul] at h1
    nlinarith
  · rw [not_le] at hcard
    obtain ⟨J, hSJ, hJc⟩ := Finset.exists_superset_card_eq hcard.le hj
    exact (Finset.sum_le_sum_of_subset_of_nonneg hSJ fun i _ _ => sq_nonneg _).trans
      (hgood J hJc v)

/-- **Uniform bound over all subsets of size `j`** (Talagrand, (A.60)). Let `ζ : ι × κ → Ω → ℤˣ`
have column `k₀` identically one and the other entries independent uniform signs, `N = |ι|` and
`M = |κ|`. If `C(N, j) ≤ exp A`, `M ≤ A` and `6 A ≤ min (s² / (1600 j)) (s / 16)`, then except with
probability at most `4 exp (-A)`, every subset `J` of `j` rows and every `v` satisfy
`∑ i ∈ J, ⟪η i, v⟫² ≤ (j + 8 s) ‖v‖²`. -/
theorem measureReal_exists_card_eq_sum_sq_inner_gt_le {Ω ι κ : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] [Fintype ι] [Fintype κ] (k₀ : κ)
    {ζ : ι × κ → Ω → ℤˣ} (hpiv : ∀ i ω, ζ (i, k₀) ω = 1)
    (hind : iIndepFun (fun (q : {p : ι × κ // p.2 ≠ k₀}) => ζ q.val) P)
    (hlaw : ∀ q : {p : ι × κ // p.2 ≠ k₀}, HasLaw (ζ q.val) (uniformOn (Set.univ : Set ℤˣ)) P)
    {j : ℕ} {A s : ℝ} (hchoose : ((Fintype.card ι).choose j : ℝ) ≤ Real.exp A)
    (hload : (Fintype.card κ : ℝ) ≤ A) (hs : 6 * A ≤ min (s ^ 2 / (1600 * j)) (s / 16)) :
    P.real {ω | ∃ J : Finset ι, J.card = j ∧ ∃ v : EuclideanSpace ℝ κ,
        (j + 8 * s) * ‖v‖ ^ 2 <
          ∑ i ∈ J, ⟪(WithLp.toLp 2 fun k => ((ζ (i, k) ω : ℤ) : ℝ) : EuclideanSpace ℝ κ), v⟫ ^ 2} ≤
      4 * Real.exp (-A) := by
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans
    ((measureReal_exists_card_opNorm_sum_rankOne_sub_id_gt_le_of_pivot k₀ hpiv hind hlaw
      Finset.univ j s).trans ?_)
  · rintro ω ⟨J, hJ, v, hv⟩
    refine ⟨J, Finset.subset_univ _, hJ, not_le.1 fun hle => hv.not_ge ?_⟩
    simpa only [hJ] using sum_sq_inner_le_of_norm_sum_rankOne_sub_id_le
      (fun i => (WithLp.toLp 2 fun k => ((ζ (i, k) ω : ℤ) : ℝ) : EuclideanSpace ℝ κ)) J hle v
  · rw [Finset.card_univ]
    have h25 : (25 : ℝ) ^ Fintype.card κ ≤ Real.exp (4 * A) :=
      (Real.twentyFive_pow_le_exp _).trans (Real.exp_le_exp.2 (by linarith))
    calc _ ≤ Real.exp A * (4 * Real.exp (4 * A) * Real.exp (-(6 * A))) := by gcongr
      _ = 4 * Real.exp (-A) := by
        rw [mul_left_comm, mul_assoc, ← Real.exp_add, ← Real.exp_add]
        congr 2; ring

/-- The index of Proposition 4.2.6. For `0 < a < 1`, `l = 4 (1 + log (1 / a))` and
`2 l ≤ A = N a ^ 2`, the integer `j = ⌊A / l⌋` satisfies `0 < j`, `A / (2 l) ≤ j ≤ A` and
`C(N, j) ≤ exp A`. -/
private theorem exists_selection_index {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) {N : ℕ}
    (hA : 2 * (4 * (1 + Real.log (1 / a))) ≤ N * a ^ 2) :
    ∃ j : ℕ, 0 < j ∧ N * a ^ 2 / (2 * (4 * (1 + Real.log (1 / a)))) ≤ j ∧
      (j : ℝ) ≤ N * a ^ 2 ∧ (N.choose j : ℝ) ≤ Real.exp (N * a ^ 2) := by
  have hu0 : 0 ≤ Real.log (1 / a) := Real.log_nonneg (by rw [le_div_iff₀ ha0]; linarith)
  set l : ℝ := 4 * (1 + Real.log (1 / a)) with hl
  have hl4 : 4 ≤ l := by rw [hl]; linarith
  have hl0 : 0 < l := by linarith
  have hA0 : 0 < (N : ℝ) * a ^ 2 := by linarith
  have hAl : 2 ≤ N * a ^ 2 / l := by rw [le_div_iff₀ hl0]; linarith
  have hj_le : (⌊N * a ^ 2 / l⌋₊ : ℝ) ≤ N * a ^ 2 / l := Nat.floor_le (by positivity)
  have hj_ge : N * a ^ 2 / l / 2 ≤ (⌊N * a ^ 2 / l⌋₊ : ℝ) := by
    have := Nat.lt_floor_add_one (N * a ^ 2 / l)
    linarith
  have hjpos : 0 < ⌊N * a ^ 2 / l⌋₊ := by
    have : (1 : ℝ) ≤ ⌊N * a ^ 2 / l⌋₊ := by linarith
    exact_mod_cast this
  have hjA : (⌊N * a ^ 2 / l⌋₊ : ℝ) ≤ N * a ^ 2 :=
    hj_le.trans (by rw [div_le_iff₀ hl0]; nlinarith)
  refine ⟨⌊N * a ^ 2 / l⌋₊, hjpos, by rwa [div_div, mul_comm l 2] at hj_ge, hjA, ?_⟩
  have hjpos' : (0 : ℝ) < ⌊N * a ^ 2 / l⌋₊ := Nat.cast_pos.2 hjpos
  have hN : (0 : ℝ) < N := by
    rcases Nat.eq_zero_or_pos N with h | h
    · subst h; simp at hA0
    · exact_mod_cast h
  refine Nat.cast_choose_le_exp_of_exp_one_mul_div_le N (l := l) ?_ ?_
  · refine le_trans ?_ (Real.two_mul_exp_one_mul_div_sq_le_exp ha0 ha1.le)
    rw [div_le_div_iff₀ hjpos' (by positivity)]
    have h2 := mul_le_mul_of_nonneg_right hj_ge (by positivity : (0 : ℝ) ≤ 2 * Real.exp 1 * l)
    have : N * a ^ 2 / l / 2 * (2 * Real.exp 1 * l) = Real.exp 1 * (N * a ^ 2) := by
      field_simp
    rw [this] at h2
    nlinarith [Real.exp_pos 1]
  · have := mul_le_mul_of_nonneg_right hj_le hl0.le
    rwa [div_mul_cancel₀ _ hl0.ne'] at this

/-- **Proposition 4.2.6** (Talagrand, Section 4.2). Let `ζ : ι × κ → Ω → ℤˣ` have the first
pattern `k₀` identically one and the other entries independent uniform signs, with rows
`ηᵢ = (ζ (i, k))ₖ`. Let `0 < a < 1`, `b ≥ 100 √(log (2 / a))` and `M ≤ N a ^ 2`
(`N = |ι|`, `M = |κ|`). Then with probability at least `1 - 4 exp (-N a ^ 2)`, for all `w ≠ 0` and
all `v`, `∑ i ∈ J(w), ⟪ηᵢ, v⟫ ^ 2 ≤ 801 N a ^ 2 ‖v‖ ^ 2`, where
`J(w) = {i | b ‖w‖ ≤ |⟪ηᵢ, w⟫|}`. -/
theorem measureReal_exists_sum_sq_inner_filter_gt_le {Ω ι κ : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] [Fintype ι] [Fintype κ] (k₀ : κ)
    {ζ : ι × κ → Ω → ℤˣ} (hpiv : ∀ i ω, ζ (i, k₀) ω = 1)
    (hind : iIndepFun (fun (q : {p : ι × κ // p.2 ≠ k₀}) => ζ q.val) P)
    (hlaw : ∀ q : {p : ι × κ // p.2 ≠ k₀}, HasLaw (ζ q.val) (uniformOn (Set.univ : Set ℤˣ)) P)
    {a b : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hb : 100 * Real.sqrt (Real.log (2 / a)) ≤ b)
    (hload : (Fintype.card κ : ℝ) ≤ Fintype.card ι * a ^ 2) :
    P.real {ω | ∃ w : EuclideanSpace ℝ κ, w ≠ 0 ∧ ∃ v : EuclideanSpace ℝ κ,
        801 * (Fintype.card ι * a ^ 2) * ‖v‖ ^ 2 <
          ∑ i ∈ Finset.univ.filter (fun i => b * ‖w‖ ≤
              |⟪(WithLp.toLp 2 fun k => ((ζ (i, k) ω : ℤ) : ℝ) : EuclideanSpace ℝ κ), w⟫|),
            ⟪(WithLp.toLp 2 fun k => ((ζ (i, k) ω : ℤ) : ℝ) : EuclideanSpace ℝ κ), v⟫ ^ 2} ≤
      4 * Real.exp (-(Fintype.card ι * a ^ 2)) := by
  set u := Real.log (1 / a) with hu
  have hu0 : 0 ≤ u := Real.log_nonneg (by rw [le_div_iff₀ ha0]; linarith)
  have hlog2 : Real.log (2 / a) = Real.log 2 + u := by
    rw [hu, ← Real.log_mul (by norm_num) (by positivity)]; congr 1; ring
  have hlog2' := Real.log_two_gt_d9
  have hb0 : 0 ≤ b := le_trans (by positivity) hb
  have hAN : (Fintype.card ι : ℝ) * a ^ 2 ≤ Fintype.card ι :=
    mul_le_of_le_one_right (Nat.cast_nonneg _) (by nlinarith)
  have hb2 : 10000 * (Real.log 2 + u) ≤ b ^ 2 := by
    have h1 : 0 ≤ Real.log (2 / a) := by rw [hlog2]; linarith
    have h2 := pow_le_pow_left₀ (by positivity) hb 2
    rw [mul_pow, Real.sq_sqrt h1, hlog2] at h2
    linarith
  by_cases hA : 2 * (4 * (1 + u)) ≤ Fintype.card ι * a ^ 2
  · obtain ⟨j, hjpos, hjlow, hjA, hjbin⟩ := exists_selection_index ha0 ha1 hA
    have hjN : j ≤ Fintype.card ι := by exact_mod_cast hjA.trans hAN
    have hj0 : (0 : ℝ) < j := Nat.cast_pos.2 hjpos
    have hjb : 8 * (100 * (Fintype.card ι * a ^ 2)) < j * (b ^ 2 - 1) := by
      have h1 := (div_le_iff₀ (by positivity)).1 hjlow
      linarith [mul_lt_mul_of_pos_left (by linarith : 1600 * (4 * (1 + u)) < b ^ 2 - 1) hj0]
    refine (measureReal_mono ?_ (measure_ne_top _ _)).trans
      (measureReal_exists_card_eq_sum_sq_inner_gt_le k₀ hpiv hind hlaw hjbin hload
        (s := 100 * (Fintype.card ι * a ^ 2)) (le_min ?_ (by linarith)))
    · intro ω ⟨w, hw, v, hv⟩
      by_contra hnot
      have := sum_sq_inner_filter_le_of_good
        (fun i => (WithLp.toLp 2 fun k => ((ζ (i, k) ω : ℤ) : ℝ) : EuclideanSpace ℝ κ)) hjN hb0
        (fun J hJ x => not_lt.1 fun hlt => hnot ⟨J, hJ, x, hlt⟩) hjb hw v
      linarith [mul_le_mul_of_nonneg_right hjA (sq_nonneg ‖v‖)]
    · rw [le_div_iff₀ (by positivity)]
      linarith [mul_le_mul_of_nonneg_left hjA (hj0.le.trans hjA),
        mul_self_nonneg (Fintype.card ι * a ^ 2)]
  · rw [not_le] at hA
    refine le_trans (measureReal_mono (s₂ := ∅) ?_ (measure_ne_top _ _)) ?_
    · intro ω ⟨w, hw, v, hv⟩
      have hempty : Finset.univ.filter (fun i => b * ‖w‖ ≤ |⟪(WithLp.toLp 2 fun k =>
          ((ζ (i, k) ω : ℤ) : ℝ) : EuclideanSpace ℝ κ), w⟫|) = ∅ :=
        Finset.filter_eq_empty_iff.2 fun i _ h => by
          have h1 := h.trans (abs_real_inner_le_norm _ w)
          have h2 : b ≤ ‖(WithLp.toLp 2 fun k => ((ζ (i, k) ω : ℤ) : ℝ) :
              EuclideanSpace ℝ κ)‖ := le_of_mul_le_mul_right h1 (norm_pos_iff.2 hw)
          have h3 := norm_sq_sign_row (fun k => ζ (i, k) ω)
          nlinarith
      rw [hempty, Finset.sum_empty] at hv
      have : 0 ≤ 801 * ((Fintype.card ι : ℝ) * a ^ 2) * ‖v‖ ^ 2 := by positivity
      linarith
    · rw [measureReal_empty]; positivity

/-- **Uniform bound over all subsets of size at most `N₀` (Proposition A.9.5, (A.60)).** Let
`ζ : ι × κ → Ω → ℤˣ` have column `k₀` identically one and the other entries independent uniform
signs. If `0 ≤ a`, `N₀ ≤ N`, `(0 < N₀ → N₀ * log (e N / N₀) ≤ N a²)` and `M ≤ N a²`, then
except with probability at most `4 exp (-N a²)`, every subset `J` with `J.card ≤ N₀` and every `v`
satisfy `∑ i ∈ J, ⟪η i, v⟫² ≤ (N₀ + 1280 max (N a²) (√(N N₀) a)) ‖v‖²`. -/
theorem measureReal_exists_card_le_sum_sq_inner_gt_le_of_load {Ω ι κ : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] [Fintype ι] [Fintype κ]
    (k₀ : κ) {ζ : ι × κ → Ω → ℤˣ} (hpiv : ∀ i ω, ζ (i, k₀) ω = 1)
    (hind : iIndepFun (fun (q : {p : ι × κ // p.2 ≠ k₀}) => ζ q.val) P)
    (hlaw : ∀ q : {p : ι × κ // p.2 ≠ k₀}, HasLaw (ζ q.val) (uniformOn (Set.univ : Set ℤˣ)) P)
    {a : ℝ} (ha : 0 ≤ a) {N₀ : ℕ} (hN₀N : N₀ ≤ Fintype.card ι)
    (hN₀ent : 0 < N₀ → (N₀ : ℝ) * Real.log (Real.exp 1 * Fintype.card ι / N₀) ≤
      Fintype.card ι * a ^ 2)
    (hload : (Fintype.card κ : ℝ) ≤ Fintype.card ι * a ^ 2) :
    P.real {ω | ∃ J : Finset ι, J.card ≤ N₀ ∧ ∃ v : EuclideanSpace ℝ κ,
        (N₀ + 1280 * max (Fintype.card ι * a ^ 2) (Real.sqrt (Fintype.card ι * N₀) * a)) *
            ‖v‖ ^ 2 <
          ∑ i ∈ J, ⟪(WithLp.toLp 2 fun k => ((ζ (i, k) ω : ℤ) : ℝ) : EuclideanSpace ℝ κ), v⟫ ^ 2} ≤
      4 * Real.exp (-(Fintype.card ι * a ^ 2)) := by
  rcases Nat.eq_zero_or_pos N₀ with rfl | hN₀pos
  · refine le_trans (measureReal_mono (s₂ := ∅) ?_ (measure_ne_top _ _))
      (by rw [measureReal_empty]; positivity)
    rintro ω ⟨J, hJ, v, hv⟩
    rw [Finset.card_eq_zero.1 (Nat.le_zero.1 hJ), Finset.sum_empty] at hv
    exact hv.not_ge (by positivity)
  set A : ℝ := Fintype.card ι * a ^ 2 with hAdef
  set B : ℝ := Real.sqrt (Fintype.card ι * N₀) * a with hBdef
  have hN : 0 < Fintype.card ι := hN₀pos.trans_le hN₀N
  have hA : 0 ≤ A := by positivity
  have hB : 0 ≤ B := by positivity
  have hB2 : B ^ 2 = A * N₀ := by
    rw [hBdef, mul_pow, Real.sq_sqrt (by positivity), hAdef]
    ring
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans
    (measureReal_exists_card_eq_sum_sq_inner_gt_le k₀ hpiv hind hlaw (j := N₀)
      (Nat.cast_choose_le_exp_of_exp_one_mul_div_le _ (Real.exp_log (by positivity)).symm.le
        (hN₀ent hN₀pos)) hload (s := 160 * max A B) (le_min ?_ ?_))
  · rintro ω ⟨J, hJ, v, hv⟩
    obtain ⟨J', hJJ', hJ'⟩ := Finset.exists_superset_card_eq hJ hN₀N
    refine ⟨J', hJ', v, lt_of_eq_of_lt (by ring) (hv.trans_le ?_)⟩
    exact Finset.sum_le_sum_of_subset_of_nonneg hJJ' fun i _ _ => sq_nonneg _
  · rw [le_div_iff₀ (by positivity)]
    have := pow_le_pow_left₀ hB (le_max_right A B) 2
    nlinarith [mul_nonneg hA (Nat.cast_nonneg (α := ℝ) N₀)]
  · linarith [le_max_left A B]

end SpinGlasses
