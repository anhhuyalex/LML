/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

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

/-- Arithmetic of Proposition 4.2.6. For `0 < a < 1`, `λ = 4 (1 + log (1/a))`, `A ≥ 2 λ`,
`j = ⌊A / λ⌋` and `s = 100 A`, with `M ≤ A`:
`C(N, j) * (4 * 25 ^ M * exp (-min (s ^ 2 / (1600 j)) (s / 16))) ≤ 4 exp (-A)`
where `A = N a ^ 2`. -/
private theorem selection_failure_bound {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) {N M : ℕ}
    (hA : 2 * (4 * (1 + Real.log (1 / a))) ≤ N * a ^ 2) (hM : (M : ℝ) ≤ N * a ^ 2) :
    (N.choose ⌊N * a ^ 2 / (4 * (1 + Real.log (1 / a)))⌋₊ : ℝ) *
      (4 * 25 ^ M * Real.exp (-min ((100 * (N * a ^ 2)) ^ 2 /
        (1600 * (⌊N * a ^ 2 / (4 * (1 + Real.log (1 / a)))⌋₊ : ℝ))) (100 * (N * a ^ 2) / 16))) ≤
      4 * Real.exp (-(N * a ^ 2)) := by
  set u := Real.log (1 / a) with hu
  have hu0 : 0 ≤ u := Real.log_nonneg (by rw [le_div_iff₀ ha0]; linarith)
  set A : ℝ := N * a ^ 2 with hAdef
  set lam : ℝ := 4 * (1 + u) with hlam
  have hlam4 : 4 ≤ lam := by rw [hlam]; linarith
  have hlam0 : 0 < lam := by linarith
  have hA0 : 0 < A := by linarith
  set j := ⌊A / lam⌋₊ with hj
  have hAl : 2 ≤ A / lam := by rw [le_div_iff₀ hlam0]; linarith
  have hj_le : (j : ℝ) ≤ A / lam := Nat.floor_le (by positivity)
  have hj_ge : A / lam / 2 ≤ (j : ℝ) := by
    have := Nat.lt_floor_add_one (A / lam)
    linarith
  have hj1 : (1 : ℝ) ≤ j := by linarith
  have hjpos : 0 < j := by exact_mod_cast hj1
  have hjA : (j : ℝ) ≤ A := hj_le.trans (by rw [div_le_iff₀ hlam0]; nlinarith)
  have hjpos' : (0 : ℝ) < j := by linarith
  have hN : (0 : ℝ) < N := by
    rcases Nat.eq_zero_or_pos N with h | h
    · subst h; simp [hAdef] at hA0
    · exact_mod_cast h
  have hexpu : Real.exp u = 1 / a := by rw [hu, Real.exp_log (by positivity)]
  have h1u : 1 + u ≤ 1 / a := by
    have := Real.add_one_le_exp u
    rw [hexpu] at this; linarith
  -- the binomial coefficient
  have hbin : (N.choose j : ℝ) ≤ Real.exp A := by
    refine (Nat.cast_choose_le_exp_one_mul_div_pow N hjpos).trans ?_
    have hpos : 0 < Real.exp 1 * N / j := by positivity
    have hle1 : 1 ≤ Real.exp 1 * N / j := by
      have : (j : ℝ) ≤ N := hjA.trans (by
        have : a ^ 2 ≤ 1 := by nlinarith
        rw [hAdef]; nlinarith)
      rw [le_div_iff₀ hjpos']
      have := Real.add_one_le_exp (1 : ℝ)
      nlinarith
    have hbound : Real.exp 1 * N / j ≤ Real.exp lam := by
      have e1 : Real.exp 1 * N / j ≤ 2 * Real.exp 1 * lam / a ^ 2 := by
        rw [div_le_div_iff₀ hjpos' (by positivity)]
        have : A / lam / 2 * (2 * Real.exp 1 * lam) = Real.exp 1 * A := by
          field_simp
        have h2 : (A / lam / 2) * (2 * Real.exp 1 * lam) ≤ j * (2 * Real.exp 1 * lam) :=
          mul_le_mul_of_nonneg_right hj_ge (by positivity)
        rw [this, hAdef] at h2
        nlinarith [Real.exp_pos 1]
      refine e1.trans ?_
      have hexplam : Real.exp lam = Real.exp 4 / a ^ 4 := by
        rw [hlam, mul_add, mul_one, Real.exp_add, show 4 * u = (4 : ℕ) * u by norm_num,
          Real.exp_nat_mul, hexpu]
        field_simp
      rw [hexplam, div_le_div_iff₀ (by positivity) (by positivity)]
      have h4 : 8 * Real.exp 1 ≤ Real.exp 4 := by
        have h3 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        have : Real.exp 4 = Real.exp 1 * Real.exp 1 ^ 3 := by
          rw [← Real.exp_nat_mul, ← Real.exp_add]; norm_num
        rw [this]
        nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) h3 3, Real.exp_pos 1]
      have h5 : lam * a ^ 2 ≤ 4 := by
        rw [hlam]
        have : (1 + u) * a ^ 2 ≤ 1 / a * a ^ 2 := mul_le_mul_of_nonneg_right h1u (sq_nonneg a)
        have h6 : 1 / a * a ^ 2 = a := by field_simp
        nlinarith
      have h7 : 2 * Real.exp 1 * lam * a ^ 2 ≤ 8 * Real.exp 1 := by
        have := mul_le_mul_of_nonneg_left h5 (by positivity : (0 : ℝ) ≤ 2 * Real.exp 1)
        nlinarith
      have h8 : 2 * Real.exp 1 * lam * a ^ 4 ≤ Real.exp 4 * a ^ 2 := by
        have := mul_le_mul_of_nonneg_right (h7.trans h4) (sq_nonneg a)
        nlinarith
      nlinarith
    calc (Real.exp 1 * N / j) ^ j ≤ Real.exp lam ^ j := pow_le_pow_left₀ hpos.le hbound j
      _ = Real.exp (j * lam) := by rw [← Real.exp_nat_mul]
      _ ≤ Real.exp A := Real.exp_le_exp.2 (by
          have := mul_le_mul_of_nonneg_right hj_le hlam0.le
          rwa [div_mul_cancel₀ _ hlam0.ne'] at this)
  sorry

end SpinGlasses
