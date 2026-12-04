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
    have h3 : (j : ℝ) * (b * ‖w‖) ^ 2 ≤ (j + t) * ‖w‖ ^ 2 := h1.trans h2
    nlinarith
  · rw [not_le] at hcard
    obtain ⟨J, hSJ, hJc⟩ := Finset.exists_superset_card_eq hcard.le hj
    exact (Finset.sum_le_sum_of_subset_of_nonneg hSJ fun i _ _ => sq_nonneg _).trans
      (hgood J hJc v)

/-- Exponent arithmetic of Proposition 4.2.6: if `0 < j ≤ A`, `M ≤ A` and `C ≤ exp A`, then
`C * (4 * 25 ^ M * exp (-min ((100 A) ^ 2 / (1600 j)) (100 A / 16))) ≤ 4 exp (-A)`. -/
private theorem selection_exponent_le {A C : ℝ} {j M : ℕ} (hj : 0 < j) (hjA : (j : ℝ) ≤ A)
    (hM : (M : ℝ) ≤ A) (hC : C ≤ Real.exp A) :
    C * (4 * 25 ^ M * Real.exp (-min ((100 * A) ^ 2 / (1600 * (j : ℝ))) (100 * A / 16))) ≤
      4 * Real.exp (-A) := by
  have hj' : (0 : ℝ) < j := Nat.cast_pos.2 hj
  have hA0 : 0 < A := hj'.trans_le hjA
  have hmin : 25 / 4 * A ≤ min ((100 * A) ^ 2 / (1600 * (j : ℝ))) (100 * A / 16) := by
    refine le_min ?_ (by linarith)
    rw [le_div_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hjA hA0.le]
  have hM4 : Real.exp (4 * (M : ℝ)) ≤ Real.exp (4 * A) := Real.exp_le_exp.2 (by linarith)
  calc C * (4 * 25 ^ M * Real.exp (-min ((100 * A) ^ 2 / (1600 * (j : ℝ))) (100 * A / 16)))
      ≤ Real.exp A * (4 * Real.exp (4 * A) * Real.exp (-(25 / 4 * A))) := by
        gcongr
        exact (Real.twentyFive_pow_le_exp M).trans hM4
    _ = 4 * Real.exp (-(5 / 4 * A)) := by
        rw [mul_left_comm, mul_assoc, ← Real.exp_add, ← Real.exp_add]
        congr 2; ring
    _ ≤ 4 * Real.exp (-A) := by gcongr; linarith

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
  refine Nat.cast_choose_le_exp_of_exp_one_mul_div_le N hjpos (l := l) ?_ ?_
  · refine le_trans ?_ (Real.two_mul_exp_one_mul_div_sq_le_exp ha0 ha1.le)
    rw [div_le_div_iff₀ hjpos' (by positivity)]
    have h2 := mul_le_mul_of_nonneg_right hj_ge (by positivity : (0 : ℝ) ≤ 2 * Real.exp 1 * l)
    have : N * a ^ 2 / l / 2 * (2 * Real.exp 1 * l) = Real.exp 1 * (N * a ^ 2) := by
      field_simp
    rw [this] at h2
    nlinarith [Real.exp_pos 1]
  · have := mul_le_mul_of_nonneg_right hj_le hl0.le
    rwa [div_mul_cancel₀ _ hl0.ne'] at this

/-- A row of signs has squared norm the number of columns. -/
private theorem norm_sq_sign_row {κ : Type*} [Fintype κ] (u : κ → ℤˣ) :
    ‖(WithLp.toLp 2 fun k => ((u k : ℤ) : ℝ) : EuclideanSpace ℝ κ)‖ ^ 2 = Fintype.card κ := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs, sq_abs]
  have h1 : ∀ k, ((u k : ℤ) : ℝ) ^ 2 = 1 := fun k => by
    rcases Int.units_eq_one_or (u k) with h | h <;> simp [h]
  simp [h1]

/-- **Proposition 4.2.6** (Talagrand, Section 4.2). Let `ζ : ι × κ → Ω → ℤˣ` have the first
pattern `k₀` identically one and the other entries independent uniform signs, with rows
`ηᵢ = (ζ (i, k))ₖ`. Let `0 < a < 1`, `b ≥ 100 √(log (2 / a))` and `M ≤ N a ^ 2`
(`N = |ι|`, `M = |κ|`). Then with probability at least `1 - 4 exp (-N a ^ 2)`, for all `w ≠ 0` and
all `v`, `∑ i ∈ J(w), ⟪ηᵢ, v⟫ ^ 2 ≤ 801 N a ^ 2 ‖v‖ ^ 2`, where
`J(w) = {i | b ‖w‖ ≤ |⟪ηᵢ, w⟫|}`. -/
theorem measureReal_exists_sum_sq_inner_filter_gt_le {Ω ι κ : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] [Fintype ι] [Fintype κ] (k₀ : κ)
    {ζ : ι × κ → Ω → ℤˣ} (hpiv : ∀ i ω, ζ (i, k₀) ω = 1)
    (hind : iIndepFun (fun (q : {p : ι × κ // p.2 ≠ k₀}) => ζ q.1) P)
    (hlaw : ∀ q : {p : ι × κ // p.2 ≠ k₀}, HasLaw (ζ q.1) (uniformOn (Set.univ : Set ℤˣ)) P)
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
    have hjN : j ≤ Fintype.card ι := by
      have : (j : ℝ) ≤ Fintype.card ι := hjA.trans hAN
      exact_mod_cast this
    have hpv := measureReal_exists_card_opNorm_sum_rankOne_sub_id_gt_le_of_pivot k₀ hpiv hind hlaw
      Finset.univ j (100 * (Fintype.card ι * a ^ 2))
    rw [Finset.card_univ] at hpv
    refine le_trans (measureReal_mono ?_ (measure_ne_top _ _))
      (hpv.trans (selection_exponent_le hjpos hjA hload
        hjbin))
    have hA0 : 0 < (Fintype.card ι : ℝ) * a ^ 2 := by linarith
    have hjb : 8 * (100 * (Fintype.card ι * a ^ 2)) < j * (b ^ 2 - 1) := by
      have hbl : 1600 * (4 * (1 + u)) < b ^ 2 - 1 := by linarith
      have hpos : 0 < (Fintype.card ι : ℝ) * a ^ 2 / (2 * (4 * (1 + u))) := by positivity
      calc 8 * (100 * ((Fintype.card ι : ℝ) * a ^ 2))
          = (Fintype.card ι : ℝ) * a ^ 2 / (2 * (4 * (1 + u))) * (1600 * (4 * (1 + u))) := by
            field_simp; ring
        _ < (Fintype.card ι : ℝ) * a ^ 2 / (2 * (4 * (1 + u))) * (b ^ 2 - 1) :=
            mul_lt_mul_of_pos_left hbl hpos
        _ ≤ j * (b ^ 2 - 1) := mul_le_mul_of_nonneg_right hjlow (by linarith)
    intro ω ⟨w, hw, v, hv⟩
    by_contra hnot
    have hgood : ∀ J : Finset ι, J.card = j → ∀ x : EuclideanSpace ℝ κ,
        ∑ i ∈ J, ⟪(WithLp.toLp 2 fun k => ((ζ (i, k) ω : ℤ) : ℝ) : EuclideanSpace ℝ κ), x⟫ ^ 2 ≤
          (j + 8 * (100 * ((Fintype.card ι : ℝ) * a ^ 2))) * ‖x‖ ^ 2 := fun J hJ x => by
      have := ProbabilityTheory.sum_sq_inner_le_of_norm_sum_rankOne_sub_id_le
        (fun i => (WithLp.toLp 2 fun k => ((ζ (i, k) ω : ℤ) : ℝ) : EuclideanSpace ℝ κ)) J
        (t := 8 * (100 * ((Fintype.card ι : ℝ) * a ^ 2)))
        (not_lt.1 fun hlt => hnot ⟨J, Finset.subset_univ _, hJ, hlt⟩) x
      rwa [hJ] at this
    have := sum_sq_inner_filter_le_of_good
      (fun i => (WithLp.toLp 2 fun k => ((ζ (i, k) ω : ℤ) : ℝ) : EuclideanSpace ℝ κ)) hjN hb0
      hgood hjb hw v
    nlinarith [sq_nonneg ‖v‖]
  · rw [not_le] at hA
    have hMb : (Fintype.card κ : ℝ) < b ^ 2 := by linarith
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
    (hind : iIndepFun (fun (q : {p : ι × κ // p.2 ≠ k₀}) => ζ q.1) P)
    (hlaw : ∀ q : {p : ι × κ // p.2 ≠ k₀}, HasLaw (ζ q.1) (uniformOn (Set.univ : Set ℤˣ)) P)
    {a : ℝ} (ha : 0 ≤ a) {N₀ : ℕ} (hN₀N : N₀ ≤ Fintype.card ι)
    (hN₀ent : 0 < N₀ → (N₀ : ℝ) * Real.log (Real.exp 1 * Fintype.card ι / N₀) ≤
      Fintype.card ι * a ^ 2)
    (hload : (Fintype.card κ : ℝ) ≤ Fintype.card ι * a ^ 2) :
    P.real {ω | ∃ J : Finset ι, J.card ≤ N₀ ∧ ∃ v : EuclideanSpace ℝ κ,
        (N₀ + 1280 * max (Fintype.card ι * a ^ 2) (Real.sqrt (Fintype.card ι * N₀) * a)) *
            ‖v‖ ^ 2 <
          ∑ i ∈ J, ⟪(WithLp.toLp 2 fun k => ((ζ (i, k) ω : ℤ) : ℝ) : EuclideanSpace ℝ κ), v⟫ ^ 2} ≤
      4 * Real.exp (-(Fintype.card ι * a ^ 2)) := by
  rcases ha.eq_or_lt with rfl | ha0
  · refine le_trans (measureReal_mono (s₂ := ∅) ?_ (measure_ne_top _ _))
      (by rw [measureReal_empty]; positivity)
    rintro ω ⟨J, -, v, hv⟩
    have hM0 : Fintype.card κ = 0 :=
      Nat.le_zero.1 (by exact_mod_cast (by simpa using hload : (Fintype.card κ : ℝ) ≤ 0))
    have : IsEmpty κ := Fintype.card_eq_zero_iff.1 hM0
    have hv0 : v = 0 := Subsingleton.elim v 0
    simp [hv0] at hv
  · rcases Nat.eq_zero_or_pos N₀ with rfl | hN₀pos
    · refine le_trans (measureReal_mono (s₂ := ∅) ?_ (measure_ne_top _ _))
        (by rw [measureReal_empty]; positivity)
      rintro ω ⟨J, hJ, v, hv⟩
      rw [Nat.le_zero, Finset.card_eq_zero] at hJ
      subst hJ
      simp only [Finset.sum_empty, Nat.cast_zero, mul_zero, Real.sqrt_zero, zero_mul] at hv
      have : 0 ≤ (0 + 1280 * max (Fintype.card ι * a ^ 2) 0) * ‖v‖ ^ 2 := by positivity
      linarith
    · have hNpos : 0 < Fintype.card ι := hN₀pos.trans_le hN₀N
      set N : ℝ := (Fintype.card ι : ℝ) with hNdef
      set A : ℝ := N * a ^ 2 with hAdef
      set B : ℝ := Real.sqrt (N * N₀) * a with hBdef
      set s : ℝ := 160 * max A B with hsdef
      have hA0 : 0 ≤ A := by positivity
      have hB0 : 0 ≤ B := by positivity
      have hN₀' : (0 : ℝ) < N₀ := Nat.cast_pos.2 hN₀pos
      have hchoose : ((Fintype.card ι).choose N₀ : ℝ) ≤ Real.exp A :=
        Nat.cast_choose_le_exp_of_exp_one_mul_div_le _ hN₀pos
          (Real.exp_log (by positivity)).symm.le (hN₀ent hN₀pos)
      have hpiv_bound := measureReal_exists_card_opNorm_sum_rankOne_sub_id_gt_le_of_pivot k₀ hpiv
        hind hlaw Finset.univ N₀ s
      rw [Finset.card_univ] at hpiv_bound
      have hprob : ((Fintype.card ι).choose N₀ : ℝ) * (4 * 25 ^ Fintype.card κ *
          Real.exp (-min (s ^ 2 / (1600 * N₀)) (s / 16))) ≤ 4 * Real.exp (-A) := by
        have hmin : 10 * A ≤ min (s ^ 2 / (1600 * N₀)) (s / 16) := by
          refine le_min ?_ ?_
          · rw [le_div_iff₀ (by positivity)]
            have hB2 : B ^ 2 = A * N₀ := by
              rw [hBdef, mul_pow, Real.sq_sqrt (by positivity), hAdef]
              ring
            have hBs : 160 * B ≤ s := by rw [hsdef]; gcongr; exact le_max_right _ _
            have hBs2 : (160 * B) ^ 2 ≤ s ^ 2 := pow_le_pow_left₀ (by positivity) hBs 2
            nlinarith
          · have hAs : 160 * A ≤ s := by rw [hsdef]; gcongr; exact le_max_left _ _
            linarith
        have h25 : (25 : ℝ) ^ Fintype.card κ ≤ Real.exp (4 * A) :=
          (Real.twentyFive_pow_le_exp _).trans (Real.exp_le_exp.2 (by linarith [hload]))
        calc ((Fintype.card ι).choose N₀ : ℝ) * (4 * 25 ^ Fintype.card κ *
              Real.exp (-min (s ^ 2 / (1600 * N₀)) (s / 16)))
            ≤ Real.exp A * (4 * Real.exp (4 * A) * Real.exp (-(10 * A))) := by
              gcongr
          _ = 4 * Real.exp (-(5 * A)) := by
              rw [mul_left_comm, mul_assoc, ← Real.exp_add, ← Real.exp_add]
              congr 2; ring
          _ ≤ 4 * Real.exp (-A) := by gcongr; linarith
      refine le_trans (measureReal_mono ?_ (measure_ne_top _ _)) (hpiv_bound.trans hprob)
      intro ω ⟨J, hJ, v, hv⟩
      by_contra hnot
      obtain ⟨J', hJJ', hJ'c⟩ := Finset.exists_superset_card_eq hJ (by simpa using hN₀N)
      have hJ'norm : ‖∑ i ∈ J', ((innerSL ℝ (WithLp.toLp 2 fun k => ((ζ (i, k) ω : ℤ) : ℝ) :
          EuclideanSpace ℝ κ)).smulRight
          (WithLp.toLp 2 fun k => ((ζ (i, k) ω : ℤ) : ℝ) : EuclideanSpace ℝ κ) -
          ContinuousLinearMap.id ℝ (EuclideanSpace ℝ κ))‖ ≤ 8 * s :=
        not_lt.1 fun hlt => hnot ⟨J', Finset.subset_univ _, hJ'c, hlt⟩
      have hsq := ProbabilityTheory.sum_sq_inner_le_of_norm_sum_rankOne_sub_id_le
        (fun i => (WithLp.toLp 2 fun k => ((ζ (i, k) ω : ℤ) : ℝ) : EuclideanSpace ℝ κ))
        J' hJ'norm v
      rw [hJ'c] at hsq
      have hsub : ∑ i ∈ J, ⟪(WithLp.toLp 2 fun k => ((ζ (i, k) ω : ℤ) : ℝ) :
            EuclideanSpace ℝ κ), v⟫ ^ 2 ≤
          ∑ i ∈ J', ⟪(WithLp.toLp 2 fun k => ((ζ (i, k) ω : ℤ) : ℝ) :
            EuclideanSpace ℝ κ), v⟫ ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hJJ' fun i _ _ => sq_nonneg _
      have h8s : 8 * s = 1280 * max A B := by rw [hsdef]; ring
      rw [h8s] at hsq
      linarith

end SpinGlasses
