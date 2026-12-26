/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Exchangeable.GhirlandaGuerra.Identities
public import Mathlib.Analysis.PSeries
public import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Consequences of the Ghirlanda–Guerra identities for the support of the overlaps

## Main declarations

* `ProbabilityTheory.GhirlandaGuerra.ae_exists_mem`: if `R 0 1 ∈ A` with positive probability, then
  almost surely `R 0 k ∈ A` for some `k ≥ 1`.
* `ProbabilityTheory.GhirlandaGuerra.pow_le_measure_forall_ne_mem`: the probability that all
  off-diagonal entries of the first `n + 1` rows and columns lie in `A` is at least
  `P (R 0 1 ∈ A) ^ n`.
* `ProbabilityTheory.GhirlandaGuerra.ae_nonneg`: Talagrand's positivity principle.

## References

* [D. Panchenko, *The Sherrington-Kirkpatrick Model*, Springer, 2013], Section 2.4.
-/

@[expose] public section

open MeasureTheory Filter Finset
open scoped ENNReal Topology

namespace ProbabilityTheory

section Array

variable {E : Type*} [MeasurableSpace E] {μ : Measure (ℕ → ℕ → E)} [IsProbabilityMeasure μ]

/-- By the Ghirlanda–Guerra identities, the probability that `R 0 1, …, R 0 (n + 1) ∉ A` is
`(n + a) / (n + 1)` times the one that `R 0 1, …, R 0 n ∉ A`, where `a = P (R 0 1 ∉ A)`. -/
private theorem GhirlandaGuerra.measureReal_forall_lt_succ_notMem (h : GhirlandaGuerra μ)
    {A : Set E} (hA : MeasurableSet A) (n : ℕ) :
    μ.real {R | ∀ k < n + 1, R 0 (k + 1) ∈ Aᶜ} = μ.real {R | ∀ k < n, R 0 (k + 1) ∈ Aᶜ} *
      ((n + μ.real {R | R 0 1 ∈ Aᶜ}) / (n + 1)) := by
  let s : Set ({p : Fin (n + 1) × Fin (n + 1) // p.1 ≠ p.2} → E) :=
    {x | ∀ (l : Fin (n + 1)) (hl : 0 ≠ l), x ⟨(0, l), hl⟩ ∈ Aᶜ}
  have hs : MeasurableSet s := by
    simp only [s, Set.ofPred_forall]
    exact MeasurableSet.iInter fun l => MeasurableSet.iInter fun hl =>
      measurable_pi_apply _ hA.compl
  have hsb : ∀ R : ℕ → ℕ → E, offDiag[n + 1, R] ∈ s ↔ ∀ k < n, R 0 (k + 1) ∈ Aᶜ := fun R => by
    refine ⟨fun hR k hk => hR ⟨k + 1, by omega⟩ (by simp [Fin.ext_iff]), fun hR l hl => ?_⟩
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero fun h0 => hl (Fin.ext h0.symm)
    have := hR k (by omega)
    simpa [hk] using this
  have key := congrArg ENNReal.toReal (h.measure_eq (0 : Fin (n + 1)) hs hA.compl)
  simp only [hsb] at key
  have hlast : ∀ R : ℕ → ℕ → E, ((∀ k < n, R 0 (k + 1) ∈ Aᶜ) ∧
      R ((0 : Fin (n + 1)) : ℕ) (n + 1) ∈ Aᶜ) ↔ ∀ k < n + 1, R 0 (k + 1) ∈ Aᶜ := fun R => by
    simp only [Nat.forall_lt_succ_right, Fin.val_zero]
  have hold : ∀ l ∈ univ.erase (0 : Fin (n + 1)), μ {R | (∀ k < n, R 0 (k + 1) ∈ Aᶜ) ∧
      R ((0 : Fin (n + 1)) : ℕ) l ∈ Aᶜ} = μ {R | ∀ k < n, R 0 (k + 1) ∈ Aᶜ} := fun l hl => by
    congr 1
    ext R
    refine and_iff_left_of_imp fun hR => ?_
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero fun h0 => ne_of_mem_erase hl (Fin.ext h0)
    have := hR k (by omega)
    simpa [hk] using this
  simp only [hlast] at key
  simp only [sum_congr rfl hold, sum_const, card_erase_of_mem (mem_univ _), card_univ,
    Fintype.card_fin, nsmul_eq_mul] at key
  rw [ENNReal.toReal_add (by finiteness) (by finiteness)] at key
  simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast, Nat.add_sub_cancel,
    ← measureReal_def] at key
  push_cast at key
  field_simp
  linarith

/-- By the Ghirlanda–Guerra identities, the new row leaves the set `A` at the place `j` with
probability `P (R 0 1 ∉ A) / n`, on the event that the entries off the diagonal of the first `n`
rows and columns are in `A`. -/
private theorem GhirlandaGuerra.mul_measure_forall_mem_and_notMem_eq (h : GhirlandaGuerra μ)
    {A : Set E} (hA : MeasurableSet A) {n : ℕ} (j : Fin n) :
    (n : ℝ≥0∞) * μ {R | (∀ l l' : Fin n, l ≠ l' → R l l' ∈ A) ∧ R j n ∈ Aᶜ} =
      μ {R | ∀ l l' : Fin n, l ≠ l' → R l l' ∈ A} * μ {R | R 0 1 ∈ Aᶜ} := by
  let s : Set ({p : Fin n × Fin n // p.1 ≠ p.2} → E) := {x | ∀ p, x p ∈ A}
  have hs : MeasurableSet s := by
    simp only [s, Set.ofPred_forall]
    exact MeasurableSet.iInter fun p => measurable_pi_apply _ hA
  have hsB (R : ℕ → ℕ → E) : offDiag[n, R] ∈ s ↔ ∀ l l' : Fin n, l ≠ l' → R l l' ∈ A :=
    ⟨fun hR l l' hl => hR ⟨(l, l'), hl⟩, fun hR p => hR _ _ p.property⟩
  have key := h.measure_eq j hs hA.compl
  simp only [hsB] at key
  rw [key, sum_eq_zero fun l hl => ?_, add_zero]
  refine (congrArg μ ?_).trans measure_empty
  ext R
  simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
  exact fun hR => not_not.2 (hR _ _ (ne_of_mem_erase hl).symm)

/-- **The computation in the proof of Lemma 2.7 (Panchenko).**  If the law of the array satisfies
the Ghirlanda–Guerra identities and `R 0 1 ∈ A` has positive probability, then almost surely some
entry `R 0 k`, `k ≥ 1`, lies in `A`.  With `a = P (R 0 1 ∉ A) < 1`, the probability that
`R 0 1, …, R 0 n ∉ A` is `∏_{k < n} (k + a) / (k + 1)`, which tends to zero. -/
theorem GhirlandaGuerra.ae_exists_mem (h : GhirlandaGuerra μ) {A : Set E} (hA : MeasurableSet A)
    (hpos : μ {R | R 0 1 ∈ A} ≠ 0) : ∀ᵐ R ∂μ, ∃ k, R 0 (k + 1) ∈ A := by
  let a : ℝ := μ.real {R | R 0 1 ∈ Aᶜ}
  let b : ℕ → ℝ := fun n => μ.real {R | ∀ k < n, R 0 (k + 1) ∈ Aᶜ}
  have ha : a < 1 := by
    have h1 : μ.real {R | R 0 1 ∈ A} + a = 1 :=
      probReal_add_probReal_compl (s := {R : ℕ → ℕ → E | R 0 1 ∈ A})
        ((show Measurable fun R : ℕ → ℕ → E => R 0 1 by fun_prop) hA)
    have h2 : 0 < μ.real {R | R 0 1 ∈ A} := ENNReal.toReal_pos hpos (measure_ne_top _ _)
    linarith
  have hrec : ∀ n, b (n + 1) = b n * ((n + a) / (n + 1)) :=
    h.measureReal_forall_lt_succ_notMem hA
  have hb0 : ∀ n, 0 ≤ b n := fun n => measureReal_nonneg
  have hb : ∀ n, b n ≤ Real.exp (-((1 - a) * ∑ i ∈ range n, 1 / ((i : ℝ) + 1))) := fun n => by
    induction n with
    | zero => simp [b]
    | succ n ih =>
      have e : Real.exp (-((1 - a) * ∑ i ∈ range (n + 1), 1 / ((i : ℝ) + 1))) =
          Real.exp (-((1 - a) * ∑ i ∈ range n, 1 / ((i : ℝ) + 1))) *
            Real.exp (-((1 - a) * (1 / ((n : ℝ) + 1)))) := by
        rw [sum_range_succ, mul_add, neg_add, Real.exp_add]
      rw [hrec, e]
      have h1 : (n + a) / (n + 1) ≤ Real.exp (-((1 - a) * (1 / ((n : ℝ) + 1)))) := by
        refine le_trans (le_of_eq ?_) (Real.add_one_le_exp _)
        field_simp
        ring
      exact mul_le_mul ih h1 (by positivity) (Real.exp_nonneg _)
  have hlim : Tendsto b atTop (𝓝 0) := by
    refine squeeze_zero hb0 hb (Real.tendsto_exp_neg_atTop_nhds_zero.comp ?_)
    exact Real.tendsto_sum_range_one_div_nat_succ_atTop.const_mul_atTop (by linarith)
  have hzero : μ.real {R | ∀ k, R 0 (k + 1) ∈ Aᶜ} ≤ 0 :=
    ge_of_tendsto' hlim fun n => measureReal_mono fun R hR k _ => hR k
  rw [ae_iff]
  have := (measureReal_eq_zero_iff).1 (le_antisymm hzero measureReal_nonneg)
  simpa using this

/-- **Cliques of overlaps in a set** (proof of Theorem 2.16 in Panchenko).  For a symmetric array
that satisfies the Ghirlanda–Guerra identities, all off-diagonal entries of the first `n + 1` rows
and columns lie in `A` with probability at least `P (R 0 1 ∈ A) ^ n`. -/
theorem GhirlandaGuerra.pow_le_measure_forall_ne_mem (h : GhirlandaGuerra μ)
    (hsymm : ∀ᵐ R ∂μ, ∀ l l', R l l' = R l' l) {A : Set E} (hA : MeasurableSet A) (n : ℕ) :
    μ {R | R 0 1 ∈ A} ^ n ≤ μ {R | ∀ l l' : Fin (n + 1), l ≠ l' → R l l' ∈ A} := by
  induction n with
  | zero => simp
  | succ n ih =>
    let B : Set (ℕ → ℕ → E) := {R | ∀ l l' : Fin (n + 1), l ≠ l' → R l l' ∈ A}
    have hcover : μ B ≤ μ {R | ∀ l l' : Fin (n + 1 + 1), l ≠ l' → R l l' ∈ A} +
        ∑ j : Fin (n + 1), μ {R | R ∈ B ∧ R j (n + 1) ∈ Aᶜ} := by
      refine (measure_mono_ae ?_).trans ((measure_union_le _ _).trans
        (add_le_add_right (measure_iUnion_fintype_le μ
          fun j : Fin (n + 1) => {R | R ∈ B ∧ R j (n + 1) ∈ Aᶜ}) _))
      filter_upwards [hsymm] with R hR hRB
      by_cases hnew : ∀ j : Fin (n + 1), R j (n + 1) ∈ A
      · refine Or.inl fun l l' hll' => ?_
        rcases Fin.eq_castSucc_or_eq_last l with ⟨i, rfl⟩ | rfl <;>
          rcases Fin.eq_castSucc_or_eq_last l' with ⟨i', rfl⟩ | rfl
        · exact hRB i i' fun h => hll' (congrArg _ h)
        · exact hnew i
        · rw [hR]
          exact hnew i'
        · exact absurd rfl hll'
      · push Not at hnew
        obtain ⟨j, hj⟩ := hnew
        exact Or.inr (Set.mem_iUnion.2 ⟨j, hRB, hj⟩)
    have hsum : ∑ j : Fin (n + 1), μ {R | R ∈ B ∧ R j (n + 1) ∈ Aᶜ} =
        μ B * μ {R | R 0 1 ∈ Aᶜ} := by
      have h0 : ((n + 1 : ℕ) : ℝ≥0∞) ≠ 0 := by simp
      have hj (j : Fin (n + 1)) : ((n + 1 : ℕ) : ℝ≥0∞) * μ {R | R ∈ B ∧ R j (n + 1) ∈ Aᶜ} =
          μ B * μ {R | R 0 1 ∈ Aᶜ} := h.mul_measure_forall_mem_and_notMem_eq hA j
      refine (ENNReal.mul_right_inj h0 (ENNReal.natCast_ne_top _)).1 ?_
      rw [mul_sum, sum_congr rfl fun j _ => hj j]
      simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hsplit : μ B = μ B * μ {R | R 0 1 ∈ A} + μ B * μ {R | R 0 1 ∈ Aᶜ} := by
      rw [← mul_add]
      have : μ {R | R 0 1 ∈ A} + μ {R | R 0 1 ∈ Aᶜ} = 1 :=
        prob_add_prob_compl (s := {R : ℕ → ℕ → E | R 0 1 ∈ A})
          ((show Measurable fun R : ℕ → ℕ → E => R 0 1 by fun_prop) hA)
      rw [this, mul_one]
    rw [hsum] at hcover
    conv_lhs at hcover => rw [hsplit]
    rw [pow_succ]
    exact (mul_le_mul_left ih _).trans
      ((ENNReal.add_le_add_iff_right (by finiteness)).1 hcover)

end Array

/-- **Talagrand's positivity principle** (Panchenko, Theorem 2.16).  Let `R` be a random array with
positive semidefinite finite blocks and bounded diagonal.  If its law satisfies the Ghirlanda–Guerra
identities, then `R 0 1 ≥ 0` almost surely.  Otherwise `R 0 1 ≤ -ε` with positive probability for
some `ε > 0`, and then with positive probability all off-diagonal entries of the first `n` rows and
columns are at most `-ε`, so their sum is at most `n C - n (n - 1) ε < 0` for large `n`. -/
theorem GhirlandaGuerra.ae_nonneg {μ : Measure (ℕ → ℕ → ℝ)} [IsProbabilityMeasure μ]
    (h : GhirlandaGuerra μ)
    (hpsd : ∀ᵐ R ∂μ, ∀ k : ℕ, (Matrix.of fun l l' : Fin k => R l l').PosSemidef) {C : ℝ}
    (hC : ∀ᵐ R ∂μ, ∀ l, R l l ≤ C) : ∀ᵐ R ∂μ, 0 ≤ R 0 1 := by
  have hsymm : ∀ᵐ R ∂μ, ∀ l l', R l l' = R l' l := hpsd.mono fun R hR l l' => by
    simpa using (hR (max l l' + 1)).isHermitian.apply ⟨l', by omega⟩ ⟨l, by omega⟩
  have hε : ∀ m : ℕ, μ {R | R 0 1 ∈ Set.Iic (-(1 / ((m : ℝ) + 1)))} = 0 := fun m => by
    by_contra hne
    have hε : 0 < 1 / ((m : ℝ) + 1) := by positivity
    obtain ⟨n, hn⟩ := exists_nat_gt (C / (1 / ((m : ℝ) + 1)))
    have hpos := (pos_iff_ne_zero.2 (pow_ne_zero n hne)).trans_le
      (h.pow_le_measure_forall_ne_mem hsymm measurableSet_Iic n)
    obtain ⟨R, hR, hRpsd, hRC⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hpos.ne'
      (ae_restrict_of_ae (hpsd.and hC))
    have h0 : 0 ≤ ∑ l : Fin (n + 1), ∑ l' : Fin (n + 1), R l l' := by
      have := (hRpsd (n + 1)).dotProduct_mulVec_nonneg (fun _ => 1)
      simpa [dotProduct, Matrix.mulVec] using this
    have h1 : ∀ l : Fin (n + 1), ∑ l' : Fin (n + 1), R l l' ≤ C - n * (1 / ((m : ℝ) + 1)) :=
      fun l => by
        rw [← add_sum_erase _ _ (mem_univ l), sub_eq_add_neg]
        refine add_le_add (hRC l) ((sum_le_card_nsmul _ _ _ fun l' hl' =>
          hR l l' (ne_of_mem_erase hl').symm).trans (le_of_eq ?_))
        rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin, nsmul_eq_mul]
        simp
    have h2 := h0.trans (sum_le_card_nsmul univ _ _ fun l _ => h1 l)
    rw [card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
    have h3 : C < n * (1 / ((m : ℝ) + 1)) := (div_lt_iff₀ hε).1 hn
    have h4 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    nlinarith
  filter_upwards [ae_all_iff.2 fun m => measure_eq_zero_iff_ae_notMem.1 (hε m)] with R hR
  by_contra hneg
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt (neg_pos.2 (not_le.1 hneg))
  exact hR m (by simpa using (lt_neg.1 hm).le)

end ProbabilityTheory
