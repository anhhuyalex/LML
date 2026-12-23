/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.AMPIteration

/-!
# One step of approximate message passing

The exact form of one step of the iteration written in the answers of the matrix, and the fact that
the queries do not depend on later noises.

## Main results

* `ProbabilityTheory.norm_ampMemField_succ_sub_div_le`: the Onsager term cancels the component of
  the noise along the earlier queries.
* `ProbabilityTheory.ampQuery_eq_of_recursion`: the queries do not look ahead.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory InnerProductSpace Finset Filter Topology
open scoped RealInnerProductSpace NNReal

namespace ProbabilityTheory

/-! ### One step of the iteration -/

section Step

variable {ι : Type*} [Fintype ι] {lam B : ℝ} {f : ∀ k, ι → (Fin k → ℝ) → ℝ}
  {f' : ∀ k, ι → (Fin k → ℝ) → Fin k → ℝ}

/-- A bounded denoiser gives a drive of norm at most `√N B`. -/
theorem norm_ampMemDrive_le {k : ℕ} (hB : ∀ i x, |f k i x| ≤ B)
    (h : ℕ → EuclideanSpace ℝ ι) : ‖ampMemDrive f h k‖ ≤ √(Fintype.card ι) * B := by
  rcases isEmpty_or_nonempty ι with _ | ⟨⟨i₀⟩⟩
  · simp [Subsingleton.elim (ampMemDrive f h k) 0]
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB i₀ 0)
  rw [EuclideanSpace.norm_eq, Real.sqrt_le_left (by positivity), mul_pow,
    Real.sq_sqrt (by positivity), ← nsmul_eq_mul]
  refine sum_le_card_nsmul _ _ _ fun i _ => ?_
  rw [Real.norm_eq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (hB _ _) 2

/-- The remainder of the decomposition of the noise is small when the fresh noises are almost
orthogonal to the queries. -/
private theorem norm_noise_remainder_le {q g : ℕ → EuclideanSpace ℝ ι} {r : ℕ → ℝ} {k : ℕ}
    (hq : ∀ j, ‖q j‖ ≤ 1) (hr : ∀ j ≤ k, |r j| ≤ B) :
    ‖∑ j ∈ range (k + 1), r j • ((√2 - 1) • ⟪q j, g j⟫ • q j -
          ∑ l ∈ range j, ⟪q l, g j⟫ • q l) -
        ∑ i ∈ range k, (∑ l ∈ range (i + 1), ⟪q l, g i⟫ * r l) • q i‖ ≤
      2 * B * ∑ j ∈ range (k + 1), ∑ l ∈ range (j + 1), |⟪q l, g j⟫| := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hr 0 (Nat.zero_le k))
  have hsmul (c : ℝ) (j : ℕ) : ‖c • q j‖ ≤ |c| := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg _) (hq j)
  have h2 : |√2 - 1| ≤ 1 := by
    rw [abs_le]
    constructor <;> nlinarith [Real.sqrt_nonneg 2, Real.sq_sqrt (zero_le_two (α := ℝ))]
  set S := fun j => ∑ l ∈ range (j + 1), |⟪q l, g j⟫| with hS
  have hfirst : ‖∑ j ∈ range (k + 1), r j • ((√2 - 1) • ⟪q j, g j⟫ • q j -
      ∑ l ∈ range j, ⟪q l, g j⟫ • q l)‖ ≤ ∑ j ∈ range (k + 1), B * S j := by
    refine norm_sum_le_of_le _ fun j hj => ?_
    rw [norm_smul, Real.norm_eq_abs]
    refine mul_le_mul (hr j (Nat.lt_succ_iff.1 (mem_range.1 hj))) ?_ (norm_nonneg _) hB0
    refine (norm_sub_le _ _).trans ?_
    rw [hS]
    simp only
    rw [sum_range_succ, add_comm (∑ l ∈ range j, |⟪q l, g j⟫|)]
    refine add_le_add ?_ (norm_sum_le_of_le _ fun l _ => hsmul _ _)
    rw [norm_smul, Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg _) h2).trans (hsmul _ _)
  have hsecond : ‖∑ i ∈ range k, (∑ l ∈ range (i + 1), ⟪q l, g i⟫ * r l) • q i‖ ≤
      ∑ j ∈ range (k + 1), B * S j := by
    refine (norm_sum_le_of_le (n := fun i => B * S i) _ fun i hi => ?_).trans
      (sum_le_sum_of_subset_of_nonneg (range_mono k.le_succ) fun _ _ _ =>
        mul_nonneg hB0 (sum_nonneg fun _ _ => abs_nonneg _))
    refine (hsmul _ _).trans ((abs_sum_le_sum_abs _ _).trans ?_)
    rw [hS]
    simp only [mul_sum]
    refine sum_le_sum fun l hl => ?_
    rw [abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right
      (hr l (by have := mem_range.1 hl; have := mem_range.1 hi; omega)) (abs_nonneg _)
  refine (norm_sub_le _ _).trans ((add_le_add hfirst hsecond).trans_eq ?_)
  rw [← mul_sum]
  ring

/-- A linear combination of the first `k` vectors of a sequence written in their orthonormalisation.
-/
theorem sum_smul_eq_sum_gramSchmidtNormed {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (m : ℕ → E) {k : ℕ} (b : Fin k → ℝ) :
    ∑ j : Fin k, b j • m j = ∑ i ∈ range k,
      (∑ j : Fin k, b j * ⟪gramSchmidtNormed ℝ m i, m j⟫) • gramSchmidtNormed ℝ m i := by
  have h (j : Fin k) : b j • m j = ∑ i ∈ range k,
      (b j * ⟪gramSchmidtNormed ℝ m i, m j⟫) • gramSchmidtNormed ℝ m i := by
    conv_lhs => rw [← sum_inner_gramSchmidtNormed_smul (f := m) (k := (j : ℕ)) (n := k) j.isLt]
    rw [smul_sum]
    exact sum_congr rfl fun i _ => smul_smul _ _ _
  simp only [h, sum_smul]
  exact sum_comm

/-- The exact form of one step of the iteration written in the answers: the Onsager term cancels
the component of the noise along the earlier queries. -/
private theorem ampMemField_succ_sub_eq {v : EuclideanSpace ℝ ι}
    {w g : ℕ → EuclideanSpace ℝ ι} {k : ℕ}
    (hw : ∀ j ≤ k, ampQuery lam f f' v w j ≠ 0 → w j = g j -
        ∑ l ∈ range j, ⟪ampQuery lam f f' v w l, g j⟫ • ampQuery lam f f' v w l +
      (√2 - 1) • ⟪ampQuery lam f f' v w j, g j⟫ • ampQuery lam f f' v w j +
      ∑ l ∈ range j, ⟪w l, ampQuery lam f f' v w j⟫ • ampQuery lam f f' v w l) :
    let q := ampQuery lam f f' v w
    let h := ampMemField lam f f' (answerAction w) v
    let m := fun j => ampMemDrive f h j
    let N : ℝ := Fintype.card ι
    let r := fun j => ⟪q j, m k⟫ / √N
    let b := fun j : Fin k => N⁻¹ * ∑ i, f' k i (fun a => h (a + 1) i) j
    h (k + 1) - ((√lam / N * ⟪v, m k⟫) • v + ∑ j ∈ range (k + 1), r j • g j) =
      (∑ i ∈ range k, (⟪g i, m k⟫ / N - ∑ j, b j * (⟪q i, m j⟫ / √N)) • (√N • q i)) +
      (√N)⁻¹ • (∑ j ∈ range (k + 1), ⟪q j, m k⟫ • ((√2 - 1) • ⟪q j, g j⟫ • q j -
          ∑ l ∈ range j, ⟪q l, g j⟫ • q l) -
        ∑ i ∈ range k, (∑ l ∈ range (i + 1), ⟪q l, g i⟫ * ⟪q l, m k⟫) • q i) := by
  intro q h m N r b
  have hq : q = gramSchmidtNormed ℝ m := rfl
  have hA : answerAction w k (ampMemHistory lam f f' (answerAction w) v k) =
      (√N)⁻¹ • ∑ j ∈ range (k + 1), ⟪q j, m k⟫ • w j := by
    have hdim : (Module.finrank ℝ (EuclideanSpace ℝ ι) : ℝ) = N := by rw [finrank_euclideanSpace]
    rw [smul_sum]
    refine sum_congr rfl fun j hj => ?_
    have hj' : j ≤ k := Nat.lt_succ_iff.1 (mem_range.1 hj)
    have h1 : gramSchmidtNormed ℝ (ampMemHistory lam f f' (answerAction w) v k) j = q j :=
      gramSchmidtNormed_congr fun i hi => ite_eq_left (hi.trans hj')
    have h2 : ampMemHistory lam f f' (answerAction w) v k k = m k := ite_eq_left le_rfl
    have h3 : (⟪q j, m k⟫ / √(Module.finrank ℝ (EuclideanSpace ℝ ι))) • w j =
        (√N)⁻¹ • ⟪q j, m k⟫ • w j := by
      rw [smul_smul, inv_mul_eq_div, hdim]
    exact (congrArg₂ (fun a b =>
      (⟪a, b⟫ / √(Module.finrank ℝ (EuclideanSpace ℝ ι))) • w j) h1 h2).trans h3
  have hons : ∑ j : Fin k, b j • m j =
      ∑ i ∈ range k, (∑ j : Fin k, b j * ⟪q i, m j⟫) • q i := sum_smul_eq_sum_gramSchmidtNormed m b
  have hdec := sum_inner_smul_answers (q := q) (g := g) (w := w) (m := m k) (k := k)
    (fun i j hij => inner_ampQuery_of_ne _ hij)
    (by rw [hq]; exact sum_inner_gramSchmidtNormed_smul k.lt_succ_self) hw
  have hstep : h (k + 1) = answerAction w k (ampMemHistory lam f f' (answerAction w) v k) +
      (√lam / N * ⟪v, m k⟫) • v - ∑ j : Fin k, b j • m j := ampMemField_succ k
  have hr : ∑ j ∈ range (k + 1), r j • g j =
      (√N)⁻¹ • ∑ j ∈ range (k + 1), ⟪q j, m k⟫ • g j := by
    rw [smul_sum]
    exact sum_congr rfl fun j _ => by rw [smul_smul, inv_mul_eq_div]
  have hs : ∑ i ∈ range k, (⟪g i, m k⟫ / N - ∑ j, b j * (⟪q i, m j⟫ / √N)) • (√N • q i) =
      (√N)⁻¹ • ∑ i ∈ range k, ⟪g i, m k⟫ • q i -
        ∑ i ∈ range k, (∑ j : Fin k, b j * ⟪q i, m j⟫) • q i := by
    rw [smul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    have hN : √N ≠ 0 ∨ q i = 0 := by
      rcases eq_or_ne (q i) 0 with h0 | h0
      · exact Or.inr h0
      · refine Or.inl fun hz => h0 ?_
        have : IsEmpty ι := Fintype.card_eq_zero_iff.1
          (by simpa [N, Real.sqrt_eq_zero (Nat.cast_nonneg _)] using hz)
        exact Subsingleton.elim _ _
    rcases hN with hN | h0
    · have hsq : N = √N * √N := (Real.mul_self_sqrt (Nat.cast_nonneg _)).symm
      have hb : ∑ j, b j * (⟪q i, m j⟫ / √N) = (∑ j, b j * ⟪q i, m j⟫) / √N := by
        rw [sum_div]
        exact sum_congr rfl fun j _ => (mul_div_assoc _ _ _).symm
      rw [hb, smul_smul, smul_smul, ← sub_smul]
      congr 1
      nth_rewrite 1 [hsq]
      field_simp
    · simp [h0]
  rw [hstep, hA, hons, hr, hs, hdec]
  module

/-- **One step of state evolution, deterministic form.** The normalised distance of the next
iterate to `c v + ∑ r j g j` is controlled by the error in the Onsager coefficients and by the
overlaps of the queries with the fresh noises. -/
theorem norm_ampMemField_succ_sub_div_le [Nonempty ι]
    {v : EuclideanSpace ℝ ι} {w g : ℕ → EuclideanSpace ℝ ι} {k : ℕ} (hBk : ∀ i x, |f k i x| ≤ B)
    (hw : ∀ j ≤ k, ampQuery lam f f' v w j ≠ 0 → w j = g j -
        ∑ l ∈ range j, ⟪ampQuery lam f f' v w l, g j⟫ • ampQuery lam f f' v w l +
      (√2 - 1) • ⟪ampQuery lam f f' v w j, g j⟫ • ampQuery lam f f' v w j +
      ∑ l ∈ range j, ⟪w l, ampQuery lam f f' v w j⟫ • ampQuery lam f f' v w l) :
    let q := ampQuery lam f f' v w
    let h := ampMemField lam f f' (answerAction w) v
    let m := fun j => ampMemDrive f h j
    let N : ℝ := Fintype.card ι
    ‖h (k + 1) - ((√lam / N * ⟪v, m k⟫) • v +
        ∑ j ∈ range (k + 1), (⟪q j, m k⟫ / √N) • g j)‖ / √N ≤
      (∑ i ∈ range k, |⟪g i, m k⟫ / N - ∑ j : Fin k,
          (N⁻¹ * ∑ i, f' k i (fun a => h (a + 1) i) j) * (⟪q i, m j⟫ / √N)|) +
      2 * B * ∑ j ∈ range (k + 1), ∑ l ∈ range (j + 1), |⟪q l, g j⟫ / √N| := by
  intro q h m N
  have hN : 0 < √N := by
    have : (0 : ℝ) < N := by simpa [N] using Fintype.card_pos
    positivity
  have hq (j : ℕ) : ‖q j‖ ≤ 1 := by
    exact norm_gramSchmidtNormed_le j
  have hmk : ‖m k‖ ≤ √N * B := norm_ampMemDrive_le hBk _
  have hr (j : ℕ) (_ : j ≤ k) : |⟪q j, m k⟫ / √N| ≤ B := by
    rw [abs_div, abs_of_pos hN, div_le_iff₀ hN, mul_comm B]
    exact (abs_real_inner_le_norm _ _).trans
      ((mul_le_of_le_one_left (norm_nonneg _) (hq j)).trans hmk)
  rw [ampMemField_succ_sub_eq hw, div_le_iff₀ hN]
  refine (norm_add_le _ _).trans ?_
  rw [add_mul, sum_mul]
  refine add_le_add (norm_sum_le_of_le _ fun i _ => ?_) ?_
  · rw [norm_smul, Real.norm_eq_abs, norm_smul, Real.norm_of_nonneg hN.le]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hN.le (hq i)) (abs_nonneg _)
  have h1 := norm_noise_remainder_le (q := q) (g := g) (k := k) hq hr
  have h2 : (√N)⁻¹ • (∑ j ∈ range (k + 1), ⟪q j, m k⟫ • ((√2 - 1) • ⟪q j, g j⟫ • q j -
          ∑ l ∈ range j, ⟪q l, g j⟫ • q l) -
        ∑ i ∈ range k, (∑ l ∈ range (i + 1), ⟪q l, g i⟫ * ⟪q l, m k⟫) • q i) =
      ∑ j ∈ range (k + 1), (⟪q j, m k⟫ / √N) • ((√2 - 1) • ⟪q j, g j⟫ • q j -
          ∑ l ∈ range j, ⟪q l, g j⟫ • q l) -
        ∑ i ∈ range k, (∑ l ∈ range (i + 1), ⟪q l, g i⟫ * (⟪q l, m k⟫ / √N)) • q i := by
    rw [smul_sub, smul_sum, smul_sum]
    congr 1
    · exact sum_congr rfl fun j _ => by rw [smul_smul, inv_mul_eq_div]
    · refine sum_congr rfl fun i _ => ?_
      rw [smul_smul, inv_mul_eq_div, sum_div]
      exact congrArg (· • q i) (sum_congr rfl fun l _ => by ring)
  have h3 : ∑ j ∈ range (k + 1), ∑ l ∈ range (j + 1), |⟪q l, g j⟫| =
      (∑ j ∈ range (k + 1), ∑ l ∈ range (j + 1), |⟪q l, g j⟫ / √N|) * √N := by
    simp only [sum_mul]
    exact sum_congr rfl fun j _ => sum_congr rfl fun l _ => by
      rw [abs_div, abs_of_pos hN, div_mul_cancel₀ _ hN.ne']
  rw [h2]
  refine h1.trans_eq ?_
  rw [h3]
  ring

end Step

/-! ### The queries do not look ahead -/

section Causality

variable {ι : Type*} [Fintype ι] {lam : ℝ} {f : ∀ k, ι → (Fin k → ℝ) → ℝ}
  {f' : ∀ k, ι → (Fin k → ℝ) → Fin k → ℝ} {v : EuclideanSpace ℝ ι}
  {w w' g g' : ℕ → EuclideanSpace ℝ ι}

/-- The query number `l` only depends on the noises of index smaller than `l`. -/
theorem ampQuery_eq_of_recursion {j : ℕ}
    (hw : ∀ i < j, ampQuery lam f f' v w i ≠ 0 → w i = g i -
        ∑ l ∈ range i, ⟪ampQuery lam f f' v w l, g i⟫ • ampQuery lam f f' v w l +
      (√2 - 1) • ⟪ampQuery lam f f' v w i, g i⟫ • ampQuery lam f f' v w i +
      ∑ l ∈ range i, ⟪w l, ampQuery lam f f' v w i⟫ • ampQuery lam f f' v w l)
    (hw' : ∀ i < j, ampQuery lam f f' v w' i ≠ 0 → w' i = g' i -
        ∑ l ∈ range i, ⟪ampQuery lam f f' v w' l, g' i⟫ • ampQuery lam f f' v w' l +
      (√2 - 1) • ⟪ampQuery lam f f' v w' i, g' i⟫ • ampQuery lam f f' v w' i +
      ∑ l ∈ range i, ⟪w' l, ampQuery lam f f' v w' i⟫ • ampQuery lam f f' v w' l)
    (hg : ∀ i < j, g i = g' i) :
    ∀ l ≤ j, ampQuery lam f f' v w l = ampQuery lam f f' v w' l := by
  intro l
  induction l using Nat.strong_induction_on with
  | _ l ih =>
    intro hl
    have hq (i : ℕ) (hi : i < l) := ih i hi (hi.le.trans hl)
    have hwi : ∀ i < l, ampQuery lam f f' v w i ≠ 0 → w i = w' i := by
      intro i
      induction i using Nat.strong_induction_on with
      | _ i ih' =>
        intro hi h0
        have hij := hi.trans_le hl
        rw [hw i hij h0, hw' i hij (hq i hi ▸ h0), hg i hij, hq i hi]
        refine congrArg₂ (· + ·) (congrArg (fun x => g' i - x + _) ?_) (sum_congr rfl ?_)
        · exact sum_congr rfl fun m hm => by rw [hq m ((mem_range.1 hm).trans hi)]
        · intro m hm
          have hmi := mem_range.1 hm
          have hml := hmi.trans hi
          rw [← hq m hml]
          rcases eq_or_ne (ampQuery lam f f' v w m) 0 with h | h
          · rw [h, smul_zero, smul_zero]
          · rw [ih' m hmi hml h]
    have hfield : ∀ i ≤ l, ampMemField lam f f' (answerAction w) v i =
        ampMemField lam f f' (answerAction w') v i := by
      refine ampMemField_congr fun n hn hih => ?_
      rw [← ampMemHistory_congr hih]
      refine sum_congr rfl fun i hi => ?_
      have hin : i ≤ n := Nat.lt_succ_iff.1 (mem_range.1 hi)
      have hqi : gramSchmidtNormed ℝ (ampMemHistory lam f f' (answerAction w) v n) i =
          ampQuery lam f f' v w i := by
        exact gramSchmidtNormed_congr fun a ha => ite_eq_left (ha.trans hin)
      rw [hqi]
      rcases eq_or_ne (ampQuery lam f f' v w i) 0 with h | h
      · rw [h, inner_zero_left, zero_div, zero_smul, zero_smul]
      · rw [hwi i (hin.trans_lt hn) h]
    exact gramSchmidtNormed_congr fun i hi =>
      ampMemDrive_congr fun a ha => hfield a (ha.trans hi)

/-- The recursion satisfied by finitely many answers, for their extension by zero. -/
theorem zeroExt_recursion {ι : Type*} [Fintype ι] {K : ℕ} {lam : ℝ}
    {f : ∀ k, ι → (Fin k → ℝ) → ℝ} {f' : ∀ k, ι → (Fin k → ℝ) → Fin k → ℝ}
    {v : EuclideanSpace ℝ ι} {z g : Fin K → EuclideanSpace ℝ ι}
    (h : ∀ k : Fin K, ampQuery lam f f' v (zeroExt z) k ≠ 0 → z k = g k -
      ∑ l ∈ range k, ⟪ampQuery lam f f' v (zeroExt z) l, g k⟫ • ampQuery lam f f' v (zeroExt z) l +
      (√2 - 1) • ⟪ampQuery lam f f' v (zeroExt z) k, g k⟫ • ampQuery lam f f' v (zeroExt z) k +
      ∑ l ∈ range k, ⟪zeroExt z l, ampQuery lam f f' v (zeroExt z) k⟫ •
        ampQuery lam f f' v (zeroExt z) l) (i : ℕ) (hi : i < K)
    (h0 : ampQuery lam f f' v (zeroExt z) i ≠ 0) : zeroExt z i = zeroExt g i -
      ∑ l ∈ range i, ⟪ampQuery lam f f' v (zeroExt z) l, zeroExt g i⟫ •
        ampQuery lam f f' v (zeroExt z) l +
      (√2 - 1) • ⟪ampQuery lam f f' v (zeroExt z) i, zeroExt g i⟫ •
        ampQuery lam f f' v (zeroExt z) i +
      ∑ l ∈ range i, ⟪zeroExt z l, ampQuery lam f f' v (zeroExt z) i⟫ •
        ampQuery lam f f' v (zeroExt z) l := by
  have h1 : zeroExt z i = z ⟨i, hi⟩ := zeroExt_apply z ⟨i, hi⟩
  have h2 : zeroExt g i = g ⟨i, hi⟩ := zeroExt_apply g ⟨i, hi⟩
  rw [h2]
  exact h1.trans (h ⟨i, hi⟩ h0)

end Causality

end ProbabilityTheory
