/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.GOEAdaptiveQueries
public import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho

/-!
# Approximate message passing for the spiked Gaussian matrix

The iteration `h (k+1) = A m k - b k • m (k-1)`, `m k = f k (h k)`, with `A` the spiked symmetric
Gaussian matrix, is rewritten through the answers of the matrix to the Gram-Schmidt
orthonormalisation of the iterates. This gives its law in terms of finitely many independent
Gaussian vectors, together with an exact decomposition of each iterate.

## Main results

* `ProbabilityTheory.sum_inner_smul_answers`: the exact decomposition of `A m` in the answers.
* `ProbabilityTheory.exists_ampField_representation`: the law of the iterates.

## References

* E. Bolthausen, *An iterative construction of solutions of the TAP equations for the
  Sherrington-Kirkpatrick model*, Comm. Math. Phys. 325 (2014).
* M. Bayati and A. Montanari, *The dynamics of message passing on dense graphs*, IEEE Trans.
  Inform. Theory 57 (2011).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory InnerProductSpace Finset
open scoped RealInnerProductSpace

namespace InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {f f' : ℕ → E}

/-- The Gram-Schmidt process only reads the vectors up to the current index. -/
theorem gramSchmidt_congr {n : ℕ} (h : ∀ i ≤ n, f i = f' i) :
    gramSchmidt ℝ f n = gramSchmidt ℝ f' n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rw [gramSchmidt_def, gramSchmidt_def, h n le_rfl]
    refine congrArg (f' n - ·) (Finset.sum_congr rfl fun i hi => ?_)
    have hi' := Finset.mem_Iio.1 hi
    rw [ih i hi' fun j hj => h j (hj.trans hi'.le)]

/-- The normalised Gram-Schmidt process only reads the vectors up to the current index. -/
theorem gramSchmidtNormed_congr {n : ℕ} (h : ∀ i ≤ n, f i = f' i) :
    gramSchmidtNormed ℝ f n = gramSchmidtNormed ℝ f' n := by
  simp only [gramSchmidtNormed, gramSchmidt_congr h]

/-- The Gram-Schmidt process is measurable in the family of vectors. -/
theorem measurable_gramSchmidtNormed {A : Type*} [MeasurableSpace A] [MeasurableSpace E]
    [BorelSpace E] [FiniteDimensional ℝ E] {F : A → ℕ → E} {n : ℕ}
    (hF : ∀ i ≤ n, Measurable fun a => F a i) :
    Measurable fun a => gramSchmidtNormed ℝ (F a) n := by
  have h (m : ℕ) : m ≤ n → Measurable fun a => gramSchmidt ℝ (F a) m := by
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro hm
      rw [show (fun a => gramSchmidt ℝ (F a) m) = fun a => F a m - ∑ i ∈ Finset.Iio m,
          (ℝ ∙ gramSchmidt ℝ (F a) i).starProjection (F a m) from
        funext fun a => gramSchmidt_def ℝ (F a) m]
      simp only [Submodule.starProjection_singleton, RCLike.ofReal_real_eq_id, id_eq]
      refine (hF m hm).sub (Finset.measurable_sum _ fun i hi => ?_)
      have hi' := Finset.mem_Iio.1 hi
      have h1 := ih i hi' (hi'.le.trans hm)
      have h2 := hF m hm
      fun_prop
  have h1 := h n le_rfl
  simp only [gramSchmidtNormed, RCLike.ofReal_real_eq_id, id_eq]
  fun_prop

/-- A vector of the span of the first vectors is the sum of its components along the normalised
Gram-Schmidt vectors. -/
theorem sum_inner_gramSchmidtNormed_smul {k n : ℕ} (hk : k < n) :
    ∑ j ∈ range n, ⟪gramSchmidtNormed ℝ f j, f k⟫ • gramSchmidtNormed ℝ f j = f k := by
  set q := gramSchmidtNormed ℝ f with hq
  have hon (i j : ℕ) (hij : i ≠ j) : ⟪q i, q j⟫ = 0 := by
    simp only [hq, gramSchmidtNormed, real_inner_smul_left, real_inner_smul_right,
      gramSchmidt_orthogonal ℝ f hij, mul_zero]
  have hself (i : ℕ) : ⟪q i, q i⟫ • q i = q i := by
    by_cases h : q i = 0
    · simp [h]
    rw [real_inner_self_eq_norm_sq, hq, gramSchmidtNormed_unit_length' h, one_pow, one_smul]
  have hspan : f k ∈ Submodule.span ℝ (q '' Set.Iio n) := by
    have h1 := mem_span_gramSchmidt ℝ f (le_refl k)
    have h2 : Submodule.span ℝ (gramSchmidt ℝ f '' Set.Iic k) ≤
        Submodule.span ℝ (q '' Set.Iio n) := by
      rw [hq, span_gramSchmidtNormed]
      exact Submodule.span_mono (Set.image_mono fun i hi => lt_of_le_of_lt hi hk)
    exact h2 h1
  refine Submodule.span_induction (p := fun x _ => ∑ j ∈ range n, ⟪q j, x⟫ • q j = x)
    ?_ ?_ ?_ ?_ hspan
  · rintro x ⟨i, hi, rfl⟩
    rw [Finset.sum_eq_single i (fun j _ hj => by rw [hon j i hj, zero_smul])
      (fun h => absurd (mem_range.2 hi) h), hself]
  · simp
  · intro x y _ _ hx hy
    simp only [inner_add_right, add_smul, sum_add_distrib, hx, hy]
  · intro c x _ hx
    simp only [real_inner_smul_right, mul_smul, ← smul_sum, hx]

/-- Parseval's identity: the inner product of a vector of the span of the first vectors with any
vector of the family. -/
theorem sum_inner_gramSchmidtNormed_mul_inner {k n : ℕ} (hk : k < n) (l : ℕ) :
    ∑ j ∈ range n, ⟪gramSchmidtNormed ℝ f j, f k⟫ * ⟪gramSchmidtNormed ℝ f j, f l⟫ =
      ⟪f k, f l⟫ := by
  have h := congrArg (fun x => ⟪x, f l⟫) (sum_inner_gramSchmidtNormed_smul (f := f) hk)
  simpa only [sum_inner, real_inner_smul_left] using h

/-- The normalised Gram-Schmidt vectors have norm at most one. -/
theorem norm_gramSchmidtNormed_le (n : ℕ) : ‖gramSchmidtNormed ℝ f n‖ ≤ 1 := by
  by_cases h : gramSchmidtNormed ℝ f n = 0
  · simp [h]
  · exact (gramSchmidtNormed_unit_length' h).le

end InnerProductSpace

namespace ProbabilityTheory

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The inner product of an answer with the part of `m` along the later queries. -/
private theorem sum_Ico_inner_answers {q g w : ℕ → E} {m : E} {k i : ℕ}
    (hon : ∀ i j, i ≠ j → ⟪q i, q j⟫ = 0)
    (hm : ∑ j ∈ range (k + 1), ⟪q j, m⟫ • q j = m)
    (hw : ∀ j ≤ k, q j ≠ 0 → w j = g j - ∑ l ∈ range j, ⟪q l, g j⟫ • q l +
      (√2 - 1) • ⟪q j, g j⟫ • q j + ∑ l ∈ range j, ⟪w l, q j⟫ • q l)
    (hi : i < k) (h0 : q i ≠ 0) :
    ∑ j ∈ Ico (i + 1) (k + 1), ⟪q j, m⟫ * ⟪w i, q j⟫ =
      ⟪g i, m⟫ - ∑ l ∈ range (i + 1), ⟪q l, g i⟫ * ⟪q l, m⟫ := by
  set p := ∑ j ∈ Ico (i + 1) (k + 1), ⟪q j, m⟫ • q j with hp
  have hpm : p = m - ∑ l ∈ range (i + 1), ⟪q l, m⟫ • q l := by
    rw [hp, sum_Ico_eq_sub _ (Nat.succ_le_succ hi.le), hm]
  have horth (l : ℕ) (hl : l ≤ i) : ⟪q l, p⟫ = 0 := by
    rw [hp, inner_sum, sum_eq_zero]
    intro j hj
    rw [real_inner_smul_right, hon l j (by have := (mem_Ico.1 hj).1; omega), mul_zero]
  have hwp : ⟪w i, p⟫ = ⟪g i, p⟫ := by
    have h (c : ℕ → ℝ) (s : Finset ℕ) (hs : ∀ l ∈ s, l ≤ i) :
        ⟪∑ l ∈ s, c l • q l, p⟫ = 0 := by
      rw [sum_inner]
      exact sum_eq_zero fun l hl => by rw [real_inner_smul_left, horth l (hs l hl), mul_zero]
    rw [hw i hi.le h0]
    simp only [inner_add_left, inner_sub_left, real_inner_smul_left, horth i le_rfl, mul_zero,
      add_zero]
    rw [h _ _ fun l hl => (mem_range.1 hl).le, h _ _ fun l hl => (mem_range.1 hl).le]
    ring
  have hlhs : ∑ j ∈ Ico (i + 1) (k + 1), ⟪q j, m⟫ * ⟪w i, q j⟫ = ⟪w i, p⟫ := by
    simp only [hp, inner_sum, real_inner_smul_right]
  rw [hlhs, hwp, hpm, inner_sub_right, inner_sum]
  refine congrArg (⟪g i, m⟫ - ·) (sum_congr rfl fun l _ => ?_)
  rw [real_inner_smul_right, real_inner_comm (q l), mul_comm]

/-- **The exact decomposition of `A m` through the answers.** Let `q` be pairwise orthogonal, each
of norm one or zero, let `m` lie in the span of `q 0, …, q k`, and let the answers `w j` satisfy
the recursion driven by `g` whenever `q j ≠ 0`. Then `∑ j ≤ k, ⟪q j, m⟫ • w j` is the Gaussian
combination `∑ j ≤ k, ⟪q j, m⟫ • g j`, plus `∑ i < k, ⟪g i, m⟫ • q i` which the Onsager term
cancels, plus terms that only involve the scalars `⟪q l, g j⟫`, `l ≤ j`. -/
theorem sum_inner_smul_answers {q g w : ℕ → E} {m : E} {k : ℕ}
    (hon : ∀ i j, i ≠ j → ⟪q i, q j⟫ = 0)
    (hm : ∑ j ∈ range (k + 1), ⟪q j, m⟫ • q j = m)
    (hw : ∀ j ≤ k, q j ≠ 0 → w j = g j - ∑ l ∈ range j, ⟪q l, g j⟫ • q l +
      (√2 - 1) • ⟪q j, g j⟫ • q j + ∑ l ∈ range j, ⟪w l, q j⟫ • q l) :
    ∑ j ∈ range (k + 1), ⟪q j, m⟫ • w j =
      ∑ j ∈ range (k + 1), ⟪q j, m⟫ • g j + ∑ i ∈ range k, ⟪g i, m⟫ • q i +
      ∑ j ∈ range (k + 1), ⟪q j, m⟫ • ((√2 - 1) • ⟪q j, g j⟫ • q j -
        ∑ l ∈ range j, ⟪q l, g j⟫ • q l) -
      ∑ i ∈ range k, (∑ l ∈ range (i + 1), ⟪q l, g i⟫ * ⟪q l, m⟫) • q i := by
  have hsplit : ∑ j ∈ range (k + 1), ⟪q j, m⟫ • w j =
      ∑ j ∈ range (k + 1), ⟪q j, m⟫ • g j +
      ∑ j ∈ range (k + 1), ⟪q j, m⟫ • ((√2 - 1) • ⟪q j, g j⟫ • q j -
        ∑ l ∈ range j, ⟪q l, g j⟫ • q l) +
      ∑ j ∈ range (k + 1), ∑ i ∈ range j, (⟪q j, m⟫ * ⟪w i, q j⟫) • q i := by
    rw [← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun j hj => ?_
    by_cases h0 : q j = 0
    · simp [h0]
    simp only [mul_smul, ← smul_sum, ← smul_add]
    rw [hw j (Nat.lt_succ_iff.1 (mem_range.1 hj)) h0]
    congr 1
    abel
  have hswap : ∑ j ∈ range (k + 1), ∑ i ∈ range j, (⟪q j, m⟫ * ⟪w i, q j⟫) • q i =
      ∑ i ∈ range k, (∑ j ∈ Ico (i + 1) (k + 1), ⟪q j, m⟫ * ⟪w i, q j⟫) • q i := by
    simp only [sum_smul]
    exact sum_comm' fun j i => by simp only [mem_range, mem_Ico]; omega
  have hcross : ∑ i ∈ range k, (∑ j ∈ Ico (i + 1) (k + 1), ⟪q j, m⟫ * ⟪w i, q j⟫) • q i =
      ∑ i ∈ range k, ⟪g i, m⟫ • q i -
        ∑ i ∈ range k, (∑ l ∈ range (i + 1), ⟪q l, g i⟫ * ⟪q l, m⟫) • q i := by
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun i hi => ?_
    rw [← sub_smul]
    by_cases h0 : q i = 0
    · simp [h0]
    exact congrArg (· • q i) (sum_Ico_inner_answers hon hm hw (mem_range.1 hi) h0)
  rw [hsplit, hswap, hcross]
  abel


/-! ### The iteration -/

variable {ι : Type*} [Fintype ι]

/-- The vector `m k = f k (h)`, the denoiser applied coordinatewise; each coordinate `i` has its
own denoiser `f k i`. -/
def ampDrive (f : ℕ → ι → ℝ → ℝ) (k : ℕ) (h : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 fun i => f k i (h i)

omit [Fintype ι] in
/-- Unfolding lemma for `ampDrive`. -/
theorem ampDrive_apply (f : ℕ → ι → ℝ → ℝ) (k : ℕ) (h : EuclideanSpace ℝ ι) (i : ι) :
    ampDrive f k h i = f k i (h i) := (rfl)

/-- The message passing iteration: `h 0 = v` and
`h (k+1) = A k m + (√lam / N) ⟪v, m k⟫ v - b k • m (k-1)`, where `m k = f k (h k)`,
`b k = N⁻¹ ∑ i, f' k i (h k i)`, and `A k m` is the noise part of the matrix applied to `m k`. -/
def ampField (lam : ℝ) (f f' : ℕ → ι → ℝ → ℝ)
    (A : ℕ → (ℕ → EuclideanSpace ℝ ι) → EuclideanSpace ℝ ι) (v : EuclideanSpace ℝ ι) :
    ℕ → EuclideanSpace ℝ ι
  | 0 => v
  | k + 1 =>
    let m : ℕ → EuclideanSpace ℝ ι := fun j =>
      if _h : j ≤ k then ampDrive f j (ampField lam f f' A v j) else 0
    A k m + (√lam / Fintype.card ι * ⟪v, m k⟫) • v -
      if k = 0 then 0
      else ((Fintype.card ι : ℝ)⁻¹ * ∑ i, f' k i (ampField lam f f' A v k i)) • m (k - 1)
  termination_by k => k
  decreasing_by all_goals omega

variable {lam : ℝ} {f f' : ℕ → ι → ℝ → ℝ}
  {A A' : ℕ → (ℕ → EuclideanSpace ℝ ι) → EuclideanSpace ℝ ι} {v : EuclideanSpace ℝ ι}

theorem ampField_zero : ampField lam f f' A v 0 = v := by
  rw [ampField]

/-- The history of the iteration passed to `A k`. -/
def ampHistory (lam : ℝ) (f f' : ℕ → ι → ℝ → ℝ)
    (A : ℕ → (ℕ → EuclideanSpace ℝ ι) → EuclideanSpace ℝ ι) (v : EuclideanSpace ℝ ι) (k : ℕ) :
    ℕ → EuclideanSpace ℝ ι :=
  fun j => if j ≤ k then ampDrive f j (ampField lam f f' A v j) else 0

/-- Unfolding lemma for `ampHistory`. -/
theorem ampHistory_apply (k j : ℕ) : ampHistory lam f f' A v k j =
    if j ≤ k then ampDrive f j (ampField lam f f' A v j) else 0 := (rfl)

theorem ampHistory_of_le {k j : ℕ} (h : j ≤ k) :
    ampHistory lam f f' A v k j = ampDrive f j (ampField lam f f' A v j) := by
  rw [ampHistory_apply, ite_eq_left h]

theorem ampField_succ (k : ℕ) : ampField lam f f' A v (k + 1) =
    A k (ampHistory lam f f' A v k) +
      (√lam / Fintype.card ι * ⟪v, ampDrive f k (ampField lam f f' A v k)⟫) • v -
      if k = 0 then 0
      else ((Fintype.card ι : ℝ)⁻¹ * ∑ i, f' k i (ampField lam f f' A v k i)) •
        ampDrive f (k - 1) (ampField lam f f' A v (k - 1)) := by
  have h : (fun j => if _h : j ≤ k then ampDrive f j (ampField lam f f' A v j) else 0) =
      ampHistory lam f f' A v k := by
    funext j
    rw [ampHistory_apply, dite_eq_ite]
  rw [ampField]
  simp only [h]
  simp only [le_refl, Nat.sub_le, ↓reduceDIte]

/-- Two iterations agree up to step `n` if their matrix parts agree on equal histories. -/
theorem ampField_congr {n : ℕ}
    (h : ∀ k < n, (∀ j ≤ k, ampField lam f f' A v j = ampField lam f f' A' v j) →
      A k (ampHistory lam f f' A v k) = A' k (ampHistory lam f f' A' v k)) :
    ∀ k ≤ n, ampField lam f f' A v k = ampField lam f f' A' v k := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk
    cases k with
    | zero => rw [ampField_zero, ampField_zero]
    | succ k =>
      have h' (j : ℕ) (hj : j ≤ k) := ih j (Nat.lt_succ_of_le hj) (by omega)
      rw [ampField_succ, ampField_succ, h k (Nat.lt_of_succ_le hk) h', h' k le_rfl,
        h' (k - 1) (Nat.sub_le k 1)]

/-- The noise part of the iteration with the matrix `(G + Gᵀ) / √(2 N)`. -/
def goeAction (G : EuclideanSpace ℝ (ι × ι)) (k : ℕ) (m : ℕ → EuclideanSpace ℝ ι) :
    EuclideanSpace ℝ ι :=
  (√(Fintype.card ι))⁻¹ • goeMul G (m k)

/-- Unfolding lemma for `goeAction`. -/
theorem goeAction_apply (G : EuclideanSpace ℝ (ι × ι)) (k : ℕ)
    (m : ℕ → EuclideanSpace ℝ ι) :
    goeAction G k m = (√(Fintype.card ι))⁻¹ • goeMul G (m k) := (rfl)

/-- The noise part of the iteration expressed through answers `w j` to the orthonormalised
history. -/
def answerAction (w : ℕ → EuclideanSpace ℝ ι) (k : ℕ) (m : ℕ → EuclideanSpace ℝ ι) :
    EuclideanSpace ℝ ι :=
  ∑ j ∈ range (k + 1), (⟪gramSchmidtNormed ℝ m j, m k⟫ / √(Fintype.card ι)) • w j

/-- Unfolding lemma for `answerAction`. -/
theorem answerAction_apply (w : ℕ → EuclideanSpace ℝ ι) (k : ℕ)
    (m : ℕ → EuclideanSpace ℝ ι) : answerAction w k m =
      ∑ j ∈ range (k + 1), (⟪gramSchmidtNormed ℝ m j, m k⟫ / √(Fintype.card ι)) • w j := (rfl)

/-- If the `w j` are the answers of `G` to the orthonormalised history, the iteration written in
the answers is the matrix iteration. -/
theorem ampField_answerAction_eq_goeAction {K : ℕ} {G : EuclideanSpace ℝ (ι × ι)}
    {w : ℕ → EuclideanSpace ℝ ι}
    (hw : ∀ j < K, w j = goeMul G (gramSchmidtNormed ℝ
      (fun i => ampDrive f i (ampField lam f f' (answerAction w) v i)) j)) :
    ∀ k ≤ K, ampField lam f f' (answerAction w) v k = ampField lam f f' (goeAction G) v k := by
  refine ampField_congr fun k hk h => ?_
  have hm : ampHistory lam f f' (answerAction w) v k = ampHistory lam f f' (goeAction G) v k := by
    funext j
    by_cases hj : j ≤ k
    · rw [ampHistory_of_le hj, ampHistory_of_le hj, h j hj]
    · rw [ampHistory_apply, ampHistory_apply, ite_eq_right hj, ite_eq_right hj]
  set m := ampHistory lam f f' (answerAction w) v k with hmdef
  have hq (j : ℕ) (hj : j < k + 1) : w j = goeMul G (gramSchmidtNormed ℝ m j) := by
    rw [hw j (by omega)]
    refine congrArg (goeMul G) (gramSchmidtNormed_congr fun i hi => ?_)
    rw [hmdef, ampHistory_of_le (by omega)]
  rw [← hm, answerAction_apply, goeAction_apply]
  conv_rhs => rw [← sum_inner_gramSchmidtNormed_smul (f := m) (Nat.lt_succ_self k)]
  rw [goeMul_sum_smul, smul_sum]
  refine sum_congr rfl fun j hj => ?_
  rw [hq j (mem_range.1 hj), smul_smul, div_eq_inv_mul]

/-- Answers indexed by `Fin K`, extended by zero. -/
def zeroExt {K : ℕ} (w : Fin K → EuclideanSpace ℝ ι) : ℕ → EuclideanSpace ℝ ι :=
  fun j => if h : j < K then w ⟨j, h⟩ else 0

omit [Fintype ι] in
/-- Unfolding lemma for `zeroExt`. -/
theorem zeroExt_def {K : ℕ} (w : Fin K → EuclideanSpace ℝ ι) (j : ℕ) :
    zeroExt w j = if h : j < K then w ⟨j, h⟩ else 0 := (rfl)

omit [Fintype ι] in
theorem zeroExt_apply {K : ℕ} (w : Fin K → EuclideanSpace ℝ ι) (j : Fin K) :
    zeroExt w j = w j := by
  rw [zeroExt_def, dite_eq_left j.isLt]

/-! ### Measurability -/

/-- The iteration is measurable in any parameter on which the denoisers, the signal and the
matrix part depend measurably. -/
theorem measurable_ampField {P : Type*} [MeasurableSpace P] {F F' : P → ℕ → ι → ℝ → ℝ}
    (hf : ∀ k i, Measurable fun q : P × ℝ => F q.1 k i q.2)
    (hf' : ∀ k i, Measurable fun q : P × ℝ => F' q.1 k i q.2)
    {B : P → ℕ → (ℕ → EuclideanSpace ℝ ι) → EuclideanSpace ℝ ι}
    {x : P → EuclideanSpace ℝ ι} (hx : Measurable x)
    (hB : ∀ (M : P → ℕ → EuclideanSpace ℝ ι), (∀ j, Measurable fun p => M p j) →
      ∀ k, Measurable fun p => B p k (M p)) (k : ℕ) :
    Measurable fun p => ampField lam (F p) (F' p) (B p) (x p) k := by
  have hd (j : ℕ) {h : P → EuclideanSpace ℝ ι} (hh : Measurable h) :
      Measurable fun p => ampDrive (F p) j (h p) :=
    (PiLp.continuous_toLp 2 _).measurable.comp (Measurable.of_eval fun i =>
      (hf j i).comp (measurable_id.prodMk ((PiLp.continuous_apply 2 _ i).measurable.comp hh)))
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    cases k with
    | zero => simpa only [ampField_zero] using hx
    | succ k =>
      have hm (j : ℕ) : Measurable fun p => ampHistory lam (F p) (F' p) (B p) (x p) k j := by
        simp only [ampHistory_apply]
        split_ifs with h
        · exact hd j (ih j (Nat.lt_succ_of_le h))
        · exact measurable_const
      have h1 : Measurable fun p => B p k (ampHistory lam (F p) (F' p) (B p) (x p) k) :=
        hB (fun p => ampHistory lam (F p) (F' p) (B p) (x p) k) hm k
      have h2 := hd k (ih k (Nat.lt_succ_self k))
      have h3 := hd (k - 1) (ih (k - 1) (by omega))
      have h4 : Measurable fun p => ∑ i, F' p k i (ampField lam (F p) (F' p) (B p) (x p) k i) :=
        Finset.measurable_sum _ fun i _ => (hf' k i).comp (measurable_id.prodMk
          ((PiLp.continuous_apply 2 _ i).measurable.comp (ih k (Nat.lt_succ_self k))))
      simp only [ampField_succ]
      have h5 : Measurable fun p => (√lam / Fintype.card ι *
          ⟪x p, ampDrive (F p) k (ampField lam (F p) (F' p) (B p) (x p) k)⟫) • x p := by
        have h6 : Measurable fun p =>
            ⟪x p, ampDrive (F p) k (ampField lam (F p) (F' p) (B p) (x p) k)⟫ :=
          Measurable.inner hx h2
        exact (h6.const_mul _).smul hx
      refine Measurable.sub (Measurable.add h1 h5) ?_
      split_ifs
      exacts [measurable_const, (h4.const_mul _).smul h3]

/-! ### The law of the iterates -/

/-- The orthonormalised history of the iteration written in the answers `w`. -/
def ampQuery (lam : ℝ) (f f' : ℕ → ι → ℝ → ℝ) (v : EuclideanSpace ℝ ι)
    (w : ℕ → EuclideanSpace ℝ ι) : ℕ → EuclideanSpace ℝ ι :=
  gramSchmidtNormed ℝ fun i => ampDrive f i (ampField lam f f' (answerAction w) v i)

/-- Unfolding lemma for `ampQuery`. -/
theorem ampQuery_def (w : ℕ → EuclideanSpace ℝ ι) : ampQuery lam f f' v w =
    gramSchmidtNormed ℝ fun i => ampDrive f i (ampField lam f f' (answerAction w) v i) := (rfl)

theorem inner_ampQuery_of_ne (w : ℕ → EuclideanSpace ℝ ι) {i j : ℕ} (h : i ≠ j) :
    ⟪ampQuery lam f f' v w i, ampQuery lam f f' v w j⟫ = 0 := by
  simp only [ampQuery_def, gramSchmidtNormed, real_inner_smul_left, real_inner_smul_right,
    gramSchmidt_orthogonal ℝ _ h, mul_zero]

theorem norm_ampQuery_of_ne_zero {w : ℕ → EuclideanSpace ℝ ι} {j : ℕ}
    (h : ampQuery lam f f' v w j ≠ 0) : ‖ampQuery lam f f' v w j‖ = 1 := by
  rw [ampQuery_def] at h ⊢
  exact gramSchmidtNormed_unit_length' h

/-- The queries only use the earlier answers. -/
theorem ampQuery_congr {w w' : ℕ → EuclideanSpace ℝ ι} {k : ℕ} (h : ∀ j < k, w j = w' j) :
    ampQuery lam f f' v w k = ampQuery lam f f' v w' k := by
  have hk : ∀ i ≤ k, ampField lam f f' (answerAction w) v i =
      ampField lam f f' (answerAction w') v i := by
    refine ampField_congr fun n hn hih => ?_
    have hm : ampHistory lam f f' (answerAction w) v n =
        ampHistory lam f f' (answerAction w') v n := by
      funext j
      by_cases hj : j ≤ n
      · rw [ampHistory_of_le hj, ampHistory_of_le hj, hih j hj]
      · rw [ampHistory_apply, ampHistory_apply, ite_eq_right hj, ite_eq_right hj]
    rw [hm, answerAction_apply, answerAction_apply]
    exact sum_congr rfl fun j hj => by rw [h j (by have := mem_range.1 hj; omega)]
  rw [ampQuery_def, ampQuery_def]
  exact gramSchmidtNormed_congr fun i hi => by rw [hk i hi]

omit [Fintype ι] in
private theorem measurable_zeroExt {P : Type*} [MeasurableSpace P] {K : ℕ}
    {w : P → Fin K → EuclideanSpace ℝ ι} (hw : Measurable w) (j : ℕ) :
    Measurable fun p => zeroExt (w p) j := by
  simp only [zeroExt_def]
  split_ifs
  exacts [(measurable_pi_apply _).comp hw, measurable_const]

/-- The iteration written in the answers is measurable in the parameter. -/
theorem measurable_ampField_answerAction {P : Type*} [MeasurableSpace P] {K : ℕ}
    {F F' : P → ℕ → ι → ℝ → ℝ} (hf : ∀ k i, Measurable fun q : P × ℝ => F q.1 k i q.2)
    (hf' : ∀ k i, Measurable fun q : P × ℝ => F' q.1 k i q.2)
    {x : P → EuclideanSpace ℝ ι} {w : P → Fin K → EuclideanSpace ℝ ι} (hx : Measurable x)
    (hw : Measurable w) (k : ℕ) :
    Measurable fun p => ampField lam (F p) (F' p) (answerAction (zeroExt (w p))) (x p) k := by
  refine measurable_ampField hf hf' hx (fun M hM k => ?_) k
  simp only [answerAction_apply]
  refine Finset.measurable_sum _ fun j _ => ?_
  have h1 := measurable_gramSchmidtNormed (F := M) (n := j) fun i _ => hM i
  have h2 := measurable_zeroExt hw j
  have h3 := hM k
  fun_prop

/-- The queries are measurable in the parameter. -/
theorem measurable_ampQuery {P : Type*} [MeasurableSpace P] {K : ℕ}
    {F F' : P → ℕ → ι → ℝ → ℝ} (hf : ∀ k i, Measurable fun q : P × ℝ => F q.1 k i q.2)
    (hf' : ∀ k i, Measurable fun q : P × ℝ => F' q.1 k i q.2)
    {x : P → EuclideanSpace ℝ ι} {w : P → Fin K → EuclideanSpace ℝ ι} (hx : Measurable x)
    (hw : Measurable w) (k : ℕ) :
    Measurable fun p => ampQuery lam (F p) (F' p) (x p) (zeroExt (w p)) k := by
  simp only [ampQuery_def]
  refine measurable_gramSchmidtNormed fun i _ => ?_
  exact (PiLp.continuous_toLp 2 _).measurable.comp (Measurable.of_eval fun j =>
    (hf i j).comp (measurable_id.prodMk ((PiLp.continuous_apply 2 _ j).measurable.comp
      (measurable_ampField_answerAction hf hf' hx hw i))))

/-- The recursion driven by independent noises has a measurable solution. -/
private theorem exists_simulation {P : Type*} [MeasurableSpace P] {K : ℕ}
    {F F' : P → ℕ → ι → ℝ → ℝ} (hf : ∀ k i, Measurable fun q : P × ℝ => F q.1 k i q.2)
    (hf' : ∀ k i, Measurable fun q : P × ℝ => F' q.1 k i q.2)
    {x : P → EuclideanSpace ℝ ι} (hx : Measurable x)
    (hQpred : ∀ s (k : Fin K) (w w' : Fin K → EuclideanSpace ℝ ι), (∀ j < k, w j = w' j) →
      ampQuery lam (F s) (F' s) (x s) (zeroExt w) k =
        ampQuery lam (F s) (F' s) (x s) (zeroExt w') k) :
    ∃ Z : P × (Fin K → EuclideanSpace ℝ ι) → Fin K → EuclideanSpace ℝ ι,
      Measurable Z ∧ ∀ s g k, Z (s, g) k =
        if ampQuery lam (F s) (F' s) (x s) (zeroExt (Z (s, g))) k = 0 then 0 else
          g k - ∑ j ∈ Finset.Iio k,
              ⟪ampQuery lam (F s) (F' s) (x s) (zeroExt (Z (s, g))) j, g k⟫ •
                ampQuery lam (F s) (F' s) (x s) (zeroExt (Z (s, g))) j +
            (√2 - 1) • ⟪ampQuery lam (F s) (F' s) (x s) (zeroExt (Z (s, g))) k, g k⟫ •
              ampQuery lam (F s) (F' s) (x s) (zeroExt (Z (s, g))) k +
            ∑ j ∈ Finset.Iio k,
              ⟪Z (s, g) j, ampQuery lam (F s) (F' s) (x s) (zeroExt (Z (s, g))) k⟫ •
                ampQuery lam (F s) (F' s) (x s) (zeroExt (Z (s, g))) j := by
  set Q := fun s w (k : Fin K) => ampQuery lam (F s) (F' s) (x s) (zeroExt w) k with hQ
  set Φ := fun (p : P × (Fin K → EuclideanSpace ℝ ι))
      (w : Fin K → EuclideanSpace ℝ ι) (k : Fin K) =>
    if Q p.1 w k = 0 then 0 else
      p.2 k - ∑ j ∈ Finset.Iio k, ⟪Q p.1 w j, p.2 k⟫ • Q p.1 w j +
        (√2 - 1) • ⟪Q p.1 w k, p.2 k⟫ • Q p.1 w k +
        ∑ j ∈ Finset.Iio k, ⟪w j, Q p.1 w k⟫ • Q p.1 w j with hΦ
  have hfix (p) : Function.IsFixedPt (Φ p) ((Φ p)^[K] 0) := by
    refine Function.isFixedPt_iterate_of_predictable (fun k w w' h => ?_) 0
    have hq : Q p.1 w k = Q p.1 w' k := hQpred _ k _ _ h
    have hj (j : Fin K) (hj : j ∈ Finset.Iio k) : Q p.1 w j = Q p.1 w' j :=
      hQpred _ j _ _ fun i hi => h i (hi.trans (Finset.mem_Iio.1 hj))
    have h1 : ∑ j ∈ Finset.Iio k, ⟪Q p.1 w j, p.2 k⟫ • Q p.1 w j =
        ∑ j ∈ Finset.Iio k, ⟪Q p.1 w' j, p.2 k⟫ • Q p.1 w' j :=
      sum_congr rfl fun j hj' => by rw [hj j hj']
    have h2 : ∑ j ∈ Finset.Iio k, ⟪w j, Q p.1 w k⟫ • Q p.1 w j =
        ∑ j ∈ Finset.Iio k, ⟪w' j, Q p.1 w' k⟫ • Q p.1 w' j :=
      sum_congr rfl fun j hj' => by rw [h j (Finset.mem_Iio.1 hj'), hq, hj j hj']
    simp only [hΦ]
    rw [h2, h1, hq]
  refine ⟨fun p => (Φ p)^[K] 0, Function.measurable_iterate_param ?_ 0 K,
    fun v g k => (congrFun (hfix (v, g)) k).symm⟩
  refine Measurable.of_eval fun k => ?_
  have hm : Measurable fun q : (P × (Fin K → EuclideanSpace ℝ ι)) ×
      (Fin K → EuclideanSpace ℝ ι) => q.1.1 := measurable_fst.comp measurable_fst
  have hF {G : P → ℕ → ι → ℝ → ℝ} (hG : ∀ k i, Measurable fun q : P × ℝ => G q.1 k i q.2)
      (k : ℕ) (i : ι) : Measurable fun q : ((P × (Fin K → EuclideanSpace ℝ ι)) ×
      (Fin K → EuclideanSpace ℝ ι)) × ℝ => G q.1.1.1 k i q.2 :=
    (hG k i).comp ((hm.comp measurable_fst).prodMk measurable_snd)
  have hqm (j : Fin K) : Measurable fun x : (P × (Fin K → EuclideanSpace ℝ ι)) ×
      (Fin K → EuclideanSpace ℝ ι) => Q x.1.1 x.2 j :=
    measurable_ampQuery (hF hf) (hF hf') (hx.comp hm) measurable_snd j
  have hg : Measurable fun x : (P × (Fin K → EuclideanSpace ℝ ι)) ×
      (Fin K → EuclideanSpace ℝ ι) => x.1.2 k :=
    (measurable_pi_apply k).comp (measurable_snd.comp measurable_fst)
  refine Measurable.ite (measurableSet_eq_fun (hqm k) measurable_const) measurable_const ?_
  refine ((hg.sub (Finset.measurable_sum _ fun j _ => ?_)).add ?_).add
    (Finset.measurable_sum _ fun j _ => ?_)
  · have h : Measurable fun x : (P × (Fin K → EuclideanSpace ℝ ι)) ×
        (Fin K → EuclideanSpace ℝ ι) => ⟪Q x.1.1 x.2 j, x.1.2 k⟫ := Measurable.inner (hqm j) hg
    exact h.smul (hqm j)
  · have h : Measurable fun x : (P × (Fin K → EuclideanSpace ℝ ι)) ×
        (Fin K → EuclideanSpace ℝ ι) => ⟪Q x.1.1 x.2 k, x.1.2 k⟫ := Measurable.inner (hqm k) hg
    have h' : Measurable fun x : (P × (Fin K → EuclideanSpace ℝ ι)) ×
        (Fin K → EuclideanSpace ℝ ι) => ⟪Q x.1.1 x.2 k, x.1.2 k⟫ • Q x.1.1 x.2 k := h.smul (hqm k)
    exact h'.const_smul (√2 - 1)
  · have h : Measurable fun x : (P × (Fin K → EuclideanSpace ℝ ι)) ×
        (Fin K → EuclideanSpace ℝ ι) => ⟪x.2 j, Q x.1.1 x.2 k⟫ :=
      Measurable.inner ((measurable_pi_apply j).comp measurable_snd) (hqm k)
    exact h.smul (hqm j)

/-- For a fixed signal, the law of the matrix iteration is that of the simulated one. -/
private theorem map_goeAction_eq {K : ℕ} (hf : ∀ k i, Measurable (f k i))
    (hf' : ∀ k i, Measurable (f' k i)) (v : EuclideanSpace ℝ ι)
    (hQpred : ∀ (k : Fin K) (w w' : Fin K → EuclideanSpace ℝ ι), (∀ j < k, w j = w' j) →
      ampQuery lam f f' v (zeroExt w) k = ampQuery lam f f' v (zeroExt w') k)
    (hQon : ∀ w : Fin K → EuclideanSpace ℝ ι,
      IsOrthonormalOrZero fun k : Fin K => ampQuery lam f f' v (zeroExt w) k)
    {Z : (Fin K → EuclideanSpace ℝ ι) → Fin K → EuclideanSpace ℝ ι} (hZm : Measurable Z)
    (hZ : ∀ g k, Z g k = if ampQuery lam f f' v (zeroExt (Z g)) k = 0 then 0 else
      g k - ∑ j ∈ Finset.Iio k, ⟪ampQuery lam f f' v (zeroExt (Z g)) j, g k⟫ •
          ampQuery lam f f' v (zeroExt (Z g)) j +
        (√2 - 1) • ⟪ampQuery lam f f' v (zeroExt (Z g)) k, g k⟫ •
          ampQuery lam f f' v (zeroExt (Z g)) k +
        ∑ j ∈ Finset.Iio k, ⟪Z g j, ampQuery lam f f' v (zeroExt (Z g)) k⟫ •
          ampQuery lam f f' v (zeroExt (Z g)) j) :
    (stdGaussian (EuclideanSpace ℝ (ι × ι))).map
        (fun G (k : Fin (K + 1)) => ampField lam f f' (goeAction G) v k) =
      (Measure.pi fun _ : Fin K => stdGaussian (EuclideanSpace ℝ ι)).map
        fun g (k : Fin (K + 1)) => ampField lam f f' (answerAction (zeroExt (Z g))) v k := by
  set Q := fun (w : Fin K → EuclideanSpace ℝ ι) (k : Fin K) =>
    ampQuery lam f f' v (zeroExt w) k with hQ
  have hF {g : ℕ → ι → ℝ → ℝ} (hg : ∀ k i, Measurable (g k i)) (k : ℕ) (i : ι) :
      Measurable fun q : (Fin K → EuclideanSpace ℝ ι) × ℝ => g k i q.2 :=
    (hg k i).comp measurable_snd
  have hQm : Measurable Q := Measurable.of_eval fun k =>
    measurable_ampQuery (F := fun _ => f) (F' := fun _ => f') (hF hf) (hF hf') measurable_const
      measurable_id k
  set R := fun G : EuclideanSpace ℝ (ι × ι) =>
    (fun (w : Fin K → EuclideanSpace ℝ ι) (k : Fin K) => goeMul G (Q w k))^[K] 0 with hR
  have hRG (G : EuclideanSpace ℝ (ι × ι)) (k : Fin K) : R G k = goeMul G (Q (R G) k) :=
    (congrFun (Function.isFixedPt_iterate_of_predictable
      (Φ := fun (w : Fin K → EuclideanSpace ℝ ι) (k : Fin K) => goeMul G (Q w k))
      (fun k w w' h => congrArg (goeMul G) (hQpred k w w' h)) 0) k).symm
  have hRm : Measurable R := by
    refine Function.measurable_iterate_param (Measurable.of_eval fun k => ?_) 0 K
    exact measurable_goeMul measurable_fst
      ((measurable_pi_apply k).comp (hQm.comp measurable_snd))
  have hlaw := map_goeMul_adaptive hQm hQpred hQon hRm hRG hZ
  set H := fun (w : Fin K → EuclideanSpace ℝ ι) (k : Fin (K + 1)) =>
    ampField lam f f' (answerAction (zeroExt w)) v k with hH
  have hHm : Measurable H := Measurable.of_eval fun k =>
    measurable_ampField_answerAction (F := fun _ => f) (F' := fun _ => f') (hF hf) (hF hf')
      measurable_const measurable_id k
  have hRH : (fun G (k : Fin (K + 1)) => ampField lam f f' (goeAction G) v k) = H ∘ R := by
    funext G k
    refine (ampField_answerAction_eq_goeAction (K := K) (fun j hj => ?_) k
      (Nat.lt_succ_iff.1 k.isLt)).symm
    rw [zeroExt_apply (R G) ⟨j, hj⟩, hRG]
    rfl
  rw [hRH, ← Measure.map_map hHm hRm, hlaw, Measure.map_map hHm hZm]
  rfl

/-- **The law of the message passing iterates.** The signal and the denoisers may depend
measurably on a parameter `s`. There are answers `Z (s, g)`, built from independent standard
Gaussian vectors `g k`, such that the iteration written in these answers has the law of the
iteration with a Gaussian matrix. -/
theorem exists_ampField_representation {P : Type*} [MeasurableSpace P]
    {F F' : P → ℕ → ι → ℝ → ℝ} (hf : ∀ k i, Measurable fun q : P × ℝ => F q.1 k i q.2)
    (hf' : ∀ k i, Measurable fun q : P × ℝ => F' q.1 k i q.2)
    {x : P → EuclideanSpace ℝ ι} (hx : Measurable x) (K : ℕ) :
    ∃ Z : P × (Fin K → EuclideanSpace ℝ ι) → Fin K → EuclideanSpace ℝ ι,
      Measurable Z ∧
      (∀ s g (k : Fin K), ampQuery lam (F s) (F' s) (x s) (zeroExt (Z (s, g))) k ≠ 0 →
        Z (s, g) k = g k -
          ∑ l ∈ range k, ⟪ampQuery lam (F s) (F' s) (x s) (zeroExt (Z (s, g))) l, g k⟫ •
            ampQuery lam (F s) (F' s) (x s) (zeroExt (Z (s, g))) l +
          (√2 - 1) • ⟪ampQuery lam (F s) (F' s) (x s) (zeroExt (Z (s, g))) k, g k⟫ •
            ampQuery lam (F s) (F' s) (x s) (zeroExt (Z (s, g))) k +
          ∑ l ∈ range k,
            ⟪zeroExt (Z (s, g)) l, ampQuery lam (F s) (F' s) (x s) (zeroExt (Z (s, g))) k⟫ •
              ampQuery lam (F s) (F' s) (x s) (zeroExt (Z (s, g))) l) ∧
      ∀ s, (stdGaussian (EuclideanSpace ℝ (ι × ι))).map
          (fun G (k : Fin (K + 1)) => ampField lam (F s) (F' s) (goeAction G) (x s) k) =
        (Measure.pi fun _ : Fin K => stdGaussian (EuclideanSpace ℝ ι)).map
          fun g (k : Fin (K + 1)) =>
            ampField lam (F s) (F' s) (answerAction (zeroExt (Z (s, g)))) (x s) k := by
  have hQpred (s) (k : Fin K) (w w' : Fin K → EuclideanSpace ℝ ι) (h : ∀ j < k, w j = w' j) :
      ampQuery lam (F s) (F' s) (x s) (zeroExt w) k =
        ampQuery lam (F s) (F' s) (x s) (zeroExt w') k := by
    refine ampQuery_congr fun j hj => ?_
    have hjK : j < K := hj.trans k.isLt
    rw [zeroExt_apply w ⟨j, hjK⟩ , zeroExt_apply w' ⟨j, hjK⟩]
    exact h _ hj
  have hQon (s) (w : Fin K → EuclideanSpace ℝ ι) : IsOrthonormalOrZero fun k : Fin K =>
      ampQuery lam (F s) (F' s) (x s) (zeroExt w) k := by
    refine (isOrthonormalOrZero_def _).2 ⟨fun j k h => inner_ampQuery_of_ne _
      (Fin.val_injective.ne h), fun k => or_iff_not_imp_left.2 norm_ampQuery_of_ne_zero⟩
  obtain ⟨Z, hZm, hZ⟩ := exists_simulation hf hf' hx hQpred
  refine ⟨Z, hZm, fun s g k h0 => ?_, fun s => ?_⟩
  · have hsum (a : ℕ → EuclideanSpace ℝ ι) : ∑ j ∈ Finset.Iio k, a j = ∑ l ∈ range k, a l := by
      rw [← Nat.Iio_eq_range, ← Fin.map_valEmbedding_Iio, sum_map]
      rfl
    have h := hZ s g k
    rw [ite_eq_right h0] at h
    simp only [← zeroExt_apply (Z (s, g))] at h
    rw [hsum fun l => ⟪ampQuery lam (F s) (F' s) (x s) (zeroExt (Z (s, g))) l, g k⟫ •
        ampQuery lam (F s) (F' s) (x s) (zeroExt (Z (s, g))) l,
      hsum fun l =>
        ⟪zeroExt (Z (s, g)) l, ampQuery lam (F s) (F' s) (x s) (zeroExt (Z (s, g))) k⟫ •
          ampQuery lam (F s) (F' s) (x s) (zeroExt (Z (s, g))) l, zeroExt_apply] at h
    exact h
  · have h (G : P → ℕ → ι → ℝ → ℝ) (hG : ∀ k i, Measurable fun q : P × ℝ => G q.1 k i q.2)
        (k : ℕ) (i : ι) : Measurable (G s k i) := (hG k i).comp measurable_prodMk_left
    exact map_goeAction_eq (h F hf) (h F' hf') (x s) (hQpred s) (hQon s)
      (hZm.comp measurable_prodMk_left) (hZ s)

end ProbabilityTheory
