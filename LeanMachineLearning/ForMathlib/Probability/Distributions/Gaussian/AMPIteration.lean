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

/-- `ampMemDrive f h k` is the vector `m k = f k (h 1, …, h k)`: the denoiser applied
coordinatewise to the history of the iterates; each coordinate `i` has its own denoiser
`f k i`. -/
scoped macro:max "ampMemDrive " f:term:max ppSpace h:term:max ppSpace k:term:max : term =>
  `(WithLp.toLp 2 fun i => $f $k i fun j : Fin $k => $h ((j : ℕ) + 1) i)

omit [Fintype ι] in
theorem ampMemDrive_congr {f : ∀ k, ι → (Fin k → ℝ) → ℝ} {h h' : ℕ → EuclideanSpace ℝ ι}
    {k : ℕ} (H : ∀ j ≤ k, h j = h' j) : ampMemDrive f h k = ampMemDrive f h' k :=
  congrArg _ (funext fun i => congrArg _ (funext fun j => by rw [H (j + 1) j.isLt]))

/-- The message passing iteration with memory: `h 0 = v` and
`h (k+1) = A k m + (√lam / N) ⟪v, m k⟫ v - ∑ j < k, b k j • m j`, where
`m k = f k (h 1, …, h k)`, `b k j = N⁻¹ ∑ i, f' k i (h 1 i, …, h k i) j` is the average of the
partial derivative in `h (j+1)`, and `A k m` is the noise part of the matrix applied to `m k`. -/
def ampMemField (lam : ℝ) (f : ∀ k, ι → (Fin k → ℝ) → ℝ)
    (f' : ∀ k, ι → (Fin k → ℝ) → Fin k → ℝ)
    (A : ℕ → (ℕ → EuclideanSpace ℝ ι) → EuclideanSpace ℝ ι) (v : EuclideanSpace ℝ ι) :
    ℕ → EuclideanSpace ℝ ι
  | 0 => v
  | k + 1 =>
    let h : ℕ → EuclideanSpace ℝ ι := fun j =>
      if _h : j ≤ k then ampMemField lam f f' A v j else 0
    A k (fun j => if j ≤ k then ampMemDrive f h j else 0) +
        (√lam / Fintype.card ι * ⟪v, ampMemDrive f h k⟫) • v -
      ∑ j : Fin k, ((Fintype.card ι : ℝ)⁻¹ * ∑ i, f' k i (fun a => h (a + 1) i) j) •
        ampMemDrive f h j
  termination_by k => k
  decreasing_by omega

variable {lam : ℝ} {f : ∀ k, ι → (Fin k → ℝ) → ℝ} {f' : ∀ k, ι → (Fin k → ℝ) → Fin k → ℝ}
  {A A' : ℕ → (ℕ → EuclideanSpace ℝ ι) → EuclideanSpace ℝ ι} {v : EuclideanSpace ℝ ι}

theorem ampMemField_zero : ampMemField lam f f' A v 0 = v := by
  rw [ampMemField]

/-- `ampMemHistory lam f f' A v k` is the history of the denoised iterates passed to `A k`. -/
scoped macro:max "ampMemHistory " lam:term:max ppSpace f:term:max ppSpace f':term:max
    ppSpace A:term:max ppSpace v:term:max ppSpace k:term:max : term =>
  `(fun j => ite (j ≤ $k) (ampMemDrive $f (ampMemField $lam $f $f' $A $v) j) 0)

theorem ampMemField_succ (k : ℕ) : ampMemField lam f f' A v (k + 1) =
    A k (ampMemHistory lam f f' A v k) +
      (√lam / Fintype.card ι * ⟪v, ampMemDrive f (ampMemField lam f f' A v) k⟫) • v -
      ∑ j : Fin k, ((Fintype.card ι : ℝ)⁻¹ *
          ∑ i, f' k i (fun a => ampMemField lam f f' A v (a + 1) i) j) •
        ampMemDrive f (ampMemField lam f f' A v) j := by
  set h : ℕ → EuclideanSpace ℝ ι := fun j =>
    if _h : j ≤ k then ampMemField lam f f' A v j else 0 with hh
  have h1 (j : ℕ) (hj : j ≤ k) : h j = ampMemField lam f f' A v j := dite_eq_left hj
  have h2 (j : ℕ) (hj : j ≤ k) : ampMemDrive f h j =
      ampMemDrive f (ampMemField lam f f' A v) j :=
    ampMemDrive_congr fun l hl => h1 l (hl.trans hj)
  rw [ampMemField]
  refine congrArg₂ (· - ·) (congrArg₂ (· + ·) (congrArg (A k) (funext fun j => ?_))
    (congrArg (fun z => (√lam / Fintype.card ι * ⟪v, z⟫) • v) (h2 k le_rfl)))
    (sum_congr rfl fun j _ => ?_)
  · split_ifs with hj
    exacts [h2 j hj, rfl]
  · refine congrArg₂ (· • ·) (congrArg _ (sum_congr rfl fun i _ =>
      congrArg (fun x => f' k i x j) (funext fun a => ?_))) (h2 j j.isLt.le)
    exact congrArg (fun z : EuclideanSpace ℝ ι => z i) (h1 _ a.isLt)

/-- Two iterations agree up to step `n` if their matrix parts agree on equal histories. -/
theorem ampMemField_congr {n : ℕ}
    (h : ∀ k < n, (∀ j ≤ k, ampMemField lam f f' A v j = ampMemField lam f f' A' v j) →
      A k (ampMemHistory lam f f' A v k) = A' k (ampMemHistory lam f f' A' v k)) :
    ∀ k ≤ n, ampMemField lam f f' A v k = ampMemField lam f f' A' v k := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk
    cases k with
    | zero => rw [ampMemField_zero, ampMemField_zero]
    | succ k =>
      have h' (j : ℕ) (hj : j ≤ k) := ih j (Nat.lt_succ_of_le hj) (by omega)
      have hd (j : ℕ) (hj : j ≤ k) : ampMemDrive f (ampMemField lam f f' A v) j =
          ampMemDrive f (ampMemField lam f f' A' v) j :=
        ampMemDrive_congr fun l hl => h' l (hl.trans hj)
      have hx (i : ι) : (fun a : Fin k => ampMemField lam f f' A v (a + 1) i) =
          fun a : Fin k => ampMemField lam f f' A' v (a + 1) i :=
        funext fun a => by rw [h' _ a.isLt]
      rw [ampMemField_succ, ampMemField_succ, h k (Nat.lt_of_succ_le hk) h', hd k le_rfl]
      simp only [hx]
      exact congrArg _ (sum_congr rfl fun j _ => by rw [hd j j.isLt.le])

/-- Equal fields up to `n` give equal histories up to `n`. -/
theorem ampMemHistory_congr {n : ℕ}
    (h : ∀ j ≤ n, ampMemField lam f f' A v j = ampMemField lam f f' A' v j) :
    ampMemHistory lam f f' A v n = ampMemHistory lam f f' A' v n := by
  funext j
  by_cases hj : j ≤ n
  · simp only [ite_eq_left hj]
    exact ampMemDrive_congr fun l hl => h l (hl.trans hj)
  · simp only [ite_eq_right hj]

/-! ### Iterations without memory -/

/-- `ampLast g u` is a denoiser of the last iterate as a denoiser of the history: `u` is the
initial iterate. -/
scoped macro:max "ampLast " g:term:max ppSpace u:term:max : term =>
  `(fun (k : ℕ) a (x : Fin k → ℝ) => $g k a (Fin.cons (α := fun _ => ℝ) ($u a) x (Fin.last k)))

/-- `ampLastDeriv g'` are the partial derivatives of `ampLast g u`: only the one in the last
iterate is nonzero. -/
scoped macro:max "ampLastDeriv " g':term:max : term =>
  `(fun (k : ℕ) a (x : Fin k → ℝ) (j : Fin k) => ite ((j : ℕ) + 1 = k) ($g' k a (x j)) 0)

/-- The last entry of a history with its initial value put in front. -/
theorem Fin.cons_apply_last {k : ℕ} (u : ℝ) (x : Fin (k + 1) → ℝ) :
    Fin.cons (α := fun _ => ℝ) u x (Fin.last (k + 1)) = x (Fin.last k) := by
  rw [← Fin.succ_last, Fin.cons_succ]

/-- `ampDrive f k h` is the vector `m k = f k (h)`, the denoiser applied coordinatewise; each
coordinate `i` has its own denoiser `f k i`. -/
scoped macro:max "ampDrive " f:term:max ppSpace k:term:max ppSpace h:term:max : term =>
  `(WithLp.toLp 2 fun i => $f $k i ($h i))

/-- `ampField lam f f' A v` is the message passing iteration without memory: `h 0 = v` and
`h (k+1) = A k m + (√lam / N) ⟪v, m k⟫ v - b k • m (k-1)`, where `m k = f k (h k)`,
`b k = N⁻¹ ∑ i, f' k i (h k i)`, and `A k m` is the noise part of the matrix applied to `m k`. It
is the case of `ampMemField` in which the denoisers only see the last iterate. -/
scoped macro:max "ampField " lam:term:max ppSpace f:term:max ppSpace f':term:max
    ppSpace A:term:max ppSpace v:term:max : term =>
  `(ampMemField $lam (ampLast $f $v) (ampLastDeriv $f') $A $v)

section Scalar

variable {f f' : ℕ → ι → ℝ → ℝ}

theorem ampField_zero : ampField lam f f' A v 0 = v :=
  ampMemField_zero

/-- The denoised iterates of the iteration without memory. -/
theorem ampMemDrive_ampLast (k : ℕ) :
    ampMemDrive (ampLast f v) (ampField lam f f' A v) k =
      ampDrive f k (ampField lam f f' A v k) := by
  refine congrArg _ (funext fun i => ?_)
  cases k with
  | zero => exact congrArg _ (by rw [ampField_zero]; rfl)
  | succ k => exact congrArg _ (Fin.cons_apply_last _ _)

/-- `ampHistory lam f f' A v k` is the history of the iteration passed to `A k`. -/
scoped macro:max "ampHistory " lam:term:max ppSpace f:term:max ppSpace f':term:max
    ppSpace A:term:max ppSpace v:term:max ppSpace k:term:max : term =>
  `(fun j => ite (j ≤ $k) (ampDrive $f j (ampField $lam $f $f' $A $v j)) 0)

theorem ampField_succ (k : ℕ) : ampField lam f f' A v (k + 1) =
    A k (ampHistory lam f f' A v k) +
      (√lam / Fintype.card ι * ⟪v, ampDrive f k (ampField lam f f' A v k)⟫) • v -
      if k = 0 then 0
      else ((Fintype.card ι : ℝ)⁻¹ * ∑ i, f' k i (ampField lam f f' A v k i)) •
        ampDrive f (k - 1) (ampField lam f f' A v (k - 1)) := by
  have hh : ampMemHistory lam (ampLast f v) (ampLastDeriv f') A v k =
      ampHistory lam f f' A v k := by
    funext j
    rw [ampMemDrive_ampLast]
  rw [ampMemField_succ, hh, ampMemDrive_ampLast]
  refine congrArg _ ?_
  cases k with
  | zero => simp
  | succ k =>
    rw [ite_eq_right k.succ_ne_zero, Nat.add_sub_cancel, sum_eq_single (Fin.last k)]
    · rw [ampMemDrive_ampLast]
      simp
    · intro j _ hj
      have h : (j : ℕ) ≠ k := fun h => hj (Fin.ext h)
      simp [h]
    · simp

end Scalar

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
theorem ampMemField_answerAction_eq_goeAction {K : ℕ} {G : EuclideanSpace ℝ (ι × ι)}
    {w : ℕ → EuclideanSpace ℝ ι}
    (hw : ∀ j < K, w j = goeMul G (gramSchmidtNormed ℝ
      (fun i => ampMemDrive f (ampMemField lam f f' (answerAction w) v) i) j)) :
    ∀ k ≤ K, ampMemField lam f f' (answerAction w) v k = ampMemField lam f f' (goeAction G) v k :=
        by
  refine ampMemField_congr fun k hk h => ?_
  have hm := ampMemHistory_congr h
  set m := ampMemHistory lam f f' (answerAction w) v k with hmdef
  have hq (j : ℕ) (hj : j < k + 1) : w j = goeMul G (gramSchmidtNormed ℝ m j) := by
    rw [hw j (by omega)]
    refine congrArg (goeMul G) (gramSchmidtNormed_congr fun i hi => ?_)
    exact (ite_eq_left (by omega)).symm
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
theorem measurable_ampMemField {P : Type*} [MeasurableSpace P]
    {F : P → ∀ k, ι → (Fin k → ℝ) → ℝ} {F' : P → ∀ k, ι → (Fin k → ℝ) → Fin k → ℝ}
    (hf : ∀ k i, Measurable fun q : P × (Fin k → ℝ) => F q.1 k i q.2)
    (hf' : ∀ k i, Measurable fun q : P × (Fin k → ℝ) => F' q.1 k i q.2)
    {B : P → ℕ → (ℕ → EuclideanSpace ℝ ι) → EuclideanSpace ℝ ι}
    {x : P → EuclideanSpace ℝ ι} (hx : Measurable x)
    (hB : ∀ (M : P → ℕ → EuclideanSpace ℝ ι), (∀ j, Measurable fun p => M p j) →
      ∀ k, Measurable fun p => B p k (M p)) (k : ℕ) :
    Measurable fun p => ampMemField lam (F p) (F' p) (B p) (x p) k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    cases k with
    | zero => simpa only [ampMemField_zero] using hx
    | succ k =>
      have hr (j : ℕ) (hj : j ≤ k) (i : ι) : Measurable fun p => fun a : Fin j =>
          ampMemField lam (F p) (F' p) (B p) (x p) (a + 1) i :=
        Measurable.of_eval fun a =>
          (PiLp.continuous_apply 2 _ i).measurable.comp (ih (a + 1) (by omega))
      have hd (j : ℕ) (hj : j ≤ k) : Measurable fun p =>
          ampMemDrive (F p) (ampMemField lam (F p) (F' p) (B p) (x p)) j :=
        (PiLp.continuous_toLp 2 _).measurable.comp (Measurable.of_eval fun i =>
          (hf j i).comp (measurable_id.prodMk (hr j hj i)))
      have hm (j : ℕ) : Measurable fun p => ampMemHistory lam (F p) (F' p) (B p) (x p) k j := by
        beta_reduce
        split_ifs with h
        exacts [hd j h, measurable_const]
      have h1 := hB (fun p => ampMemHistory lam (F p) (F' p) (B p) (x p) k) hm k
      have h3 : Measurable fun p => ⟪x p,
          ampMemDrive (F p) (ampMemField lam (F p) (F' p) (B p) (x p)) k⟫ :=
        Measurable.inner hx (hd k le_rfl)
      have h2 : Measurable fun p => (√lam / Fintype.card ι * ⟪x p,
          ampMemDrive (F p) (ampMemField lam (F p) (F' p) (B p) (x p)) k⟫) • x p :=
        (h3.const_mul _).smul hx
      have hb (j : Fin k) : Measurable fun p => (Fintype.card ι : ℝ)⁻¹ *
          ∑ i, F' p k i (fun a => ampMemField lam (F p) (F' p) (B p) (x p) (a + 1) i) j := by
        have h (i : ι) : Measurable fun p =>
            F' p k i (fun a => ampMemField lam (F p) (F' p) (B p) (x p) (a + 1) i) j :=
          (measurable_pi_apply j).comp ((hf' k i).comp (measurable_id.prodMk (hr k le_rfl i)))
        exact (Finset.measurable_sum _ fun i _ => h i).const_mul _
      rw [funext fun p => ampMemField_succ (lam := lam) (f := F p) (f' := F' p) (A := B p)
        (v := x p) k]
      exact (h1.add h2).sub (Finset.measurable_sum _ fun j _ => (hb j).smul (hd j j.isLt.le))

/-! ### The law of the iterates -/

/-- `ampQuery lam f f' v w` is the orthonormalised history of the iteration written in the
answers `w`. -/
scoped macro:max "ampQuery " lam:term:max ppSpace f:term:max ppSpace f':term:max
    ppSpace v:term:max ppSpace w:term:max : term =>
  `(gramSchmidtNormed ℝ fun i => ampMemDrive $f (ampMemField $lam $f $f' (answerAction $w) $v) i)

theorem inner_ampQuery_of_ne (w : ℕ → EuclideanSpace ℝ ι) {i j : ℕ} (h : i ≠ j) :
    ⟪ampQuery lam f f' v w i, ampQuery lam f f' v w j⟫ = 0 := by
  simp only [gramSchmidtNormed, real_inner_smul_left, real_inner_smul_right,
    gramSchmidt_orthogonal ℝ _ h, mul_zero]

theorem norm_ampQuery_of_ne_zero {w : ℕ → EuclideanSpace ℝ ι} {j : ℕ}
    (h : ampQuery lam f f' v w j ≠ 0) : ‖ampQuery lam f f' v w j‖ = 1 := by
  exact gramSchmidtNormed_unit_length' h

/-- The queries only use the earlier answers. -/
theorem ampQuery_congr {w w' : ℕ → EuclideanSpace ℝ ι} {k : ℕ} (h : ∀ j < k, w j = w' j) :
    ampQuery lam f f' v w k = ampQuery lam f f' v w' k := by
  have hk : ∀ i ≤ k, ampMemField lam f f' (answerAction w) v i =
      ampMemField lam f f' (answerAction w') v i := by
    refine ampMemField_congr fun n hn hih => ?_
    rw [ampMemHistory_congr hih, answerAction_apply, answerAction_apply]
    exact sum_congr rfl fun j hj => by rw [h j (by have := mem_range.1 hj; omega)]
  exact gramSchmidtNormed_congr fun i hi =>
    ampMemDrive_congr fun l hl => hk l (hl.trans hi)

omit [Fintype ι] in
private theorem measurable_zeroExt {P : Type*} [MeasurableSpace P] {K : ℕ}
    {w : P → Fin K → EuclideanSpace ℝ ι} (hw : Measurable w) (j : ℕ) :
    Measurable fun p => zeroExt (w p) j := by
  simp only [zeroExt_def]
  split_ifs
  exacts [(measurable_pi_apply _).comp hw, measurable_const]

/-- The iteration written in the answers is measurable in the parameter. -/
theorem measurable_ampMemField_answerAction {P : Type*} [MeasurableSpace P] {K : ℕ}
    {F : P → ∀ k, ι → (Fin k → ℝ) → ℝ}
    {F' : P → ∀ k, ι → (Fin k → ℝ) → Fin k → ℝ} (hf : ∀ k i, Measurable fun q : P × (Fin k → ℝ) =>
        F q.1 k i q.2)
    (hf' : ∀ k i, Measurable fun q : P × (Fin k → ℝ) => F' q.1 k i q.2)
    {x : P → EuclideanSpace ℝ ι} {w : P → Fin K → EuclideanSpace ℝ ι} (hx : Measurable x)
    (hw : Measurable w) (k : ℕ) :
    Measurable fun p => ampMemField lam (F p) (F' p) (answerAction (zeroExt (w p))) (x p) k := by
  refine measurable_ampMemField hf hf' hx (fun M hM k => ?_) k
  simp only [answerAction_apply]
  refine Finset.measurable_sum _ fun j _ => ?_
  have h1 := measurable_gramSchmidtNormed (F := M) (n := j) fun i _ => hM i
  have h2 := measurable_zeroExt hw j
  have h3 := hM k
  fun_prop

/-- The queries are measurable in the parameter. -/
theorem measurable_ampQuery {P : Type*} [MeasurableSpace P] {K : ℕ}
    {F : P → ∀ k, ι → (Fin k → ℝ) → ℝ}
    {F' : P → ∀ k, ι → (Fin k → ℝ) → Fin k → ℝ} (hf : ∀ k i, Measurable fun q : P × (Fin k → ℝ) =>
        F q.1 k i q.2)
    (hf' : ∀ k i, Measurable fun q : P × (Fin k → ℝ) => F' q.1 k i q.2)
    {x : P → EuclideanSpace ℝ ι} {w : P → Fin K → EuclideanSpace ℝ ι} (hx : Measurable x)
    (hw : Measurable w) (k : ℕ) :
    Measurable fun p => ampQuery lam (F p) (F' p) (x p) (zeroExt (w p)) k := by
  refine measurable_gramSchmidtNormed fun i _ => ?_
  exact (PiLp.continuous_toLp 2 _).measurable.comp (Measurable.of_eval fun j =>
    (hf i j).comp (measurable_id.prodMk (Measurable.of_eval fun a =>
      (PiLp.continuous_apply 2 _ j).measurable.comp
        (measurable_ampMemField_answerAction hf hf' hx hw (a + 1)))))

/-- The recursion driven by independent noises has a measurable solution. -/
private theorem exists_simulation {P : Type*} [MeasurableSpace P] {K : ℕ}
    {F : P → ∀ k, ι → (Fin k → ℝ) → ℝ}
    {F' : P → ∀ k, ι → (Fin k → ℝ) → Fin k → ℝ} (hf : ∀ k i, Measurable fun q : P × (Fin k → ℝ) =>
        F q.1 k i q.2)
    (hf' : ∀ k i, Measurable fun q : P × (Fin k → ℝ) => F' q.1 k i q.2)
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
  have hF (k : ℕ) (i : ι) : Measurable fun q : ((P × (Fin K → EuclideanSpace ℝ ι)) ×
      (Fin K → EuclideanSpace ℝ ι)) × (Fin k → ℝ) => F q.1.1.1 k i q.2 :=
    (hf k i).comp ((hm.comp measurable_fst).prodMk measurable_snd)
  have hF' (k : ℕ) (i : ι) : Measurable fun q : ((P × (Fin K → EuclideanSpace ℝ ι)) ×
      (Fin K → EuclideanSpace ℝ ι)) × (Fin k → ℝ) => F' q.1.1.1 k i q.2 :=
    (hf' k i).comp ((hm.comp measurable_fst).prodMk measurable_snd)
  have hqm (j : Fin K) : Measurable fun x : (P × (Fin K → EuclideanSpace ℝ ι)) ×
      (Fin K → EuclideanSpace ℝ ι) => Q x.1.1 x.2 j :=
    measurable_ampQuery hF hF' (hx.comp hm) measurable_snd j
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
        (fun G (k : Fin (K + 1)) => ampMemField lam f f' (goeAction G) v k) =
      (Measure.pi fun _ : Fin K => stdGaussian (EuclideanSpace ℝ ι)).map
        fun g (k : Fin (K + 1)) => ampMemField lam f f' (answerAction (zeroExt (Z g))) v k := by
  set Q := fun (w : Fin K → EuclideanSpace ℝ ι) (k : Fin K) =>
    ampQuery lam f f' v (zeroExt w) k with hQ
  have hF (k : ℕ) (i : ι) :
      Measurable fun q : (Fin K → EuclideanSpace ℝ ι) × (Fin k → ℝ) => f k i q.2 :=
    (hf k i).comp measurable_snd
  have hF' (k : ℕ) (i : ι) :
      Measurable fun q : (Fin K → EuclideanSpace ℝ ι) × (Fin k → ℝ) => f' k i q.2 :=
    (hf' k i).comp measurable_snd
  have hQm : Measurable Q := Measurable.of_eval fun k =>
    measurable_ampQuery (F := fun _ => f) (F' := fun _ => f') hF hF' measurable_const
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
    ampMemField lam f f' (answerAction (zeroExt w)) v k with hH
  have hHm : Measurable H := Measurable.of_eval fun k =>
    measurable_ampMemField_answerAction (F := fun _ => f) (F' := fun _ => f') hF hF'
      measurable_const measurable_id k
  have hRH : (fun G (k : Fin (K + 1)) => ampMemField lam f f' (goeAction G) v k) = H ∘ R := by
    funext G k
    refine (ampMemField_answerAction_eq_goeAction (K := K) (fun j hj => ?_) k
      (Nat.lt_succ_iff.1 k.isLt)).symm
    rw [zeroExt_apply (R G) ⟨j, hj⟩, hRG]
  rw [hRH, ← Measure.map_map hHm hRm, hlaw, Measure.map_map hHm hZm]
  rfl

/-- **The law of the message passing iterates.** The signal and the denoisers may depend
measurably on a parameter `s`. There are answers `Z (s, g)`, built from independent standard
Gaussian vectors `g k`, such that the iteration written in these answers has the law of the
iteration with a Gaussian matrix. -/
theorem exists_ampMemField_representation {P : Type*} [MeasurableSpace P]
    {F : P → ∀ k, ι → (Fin k → ℝ) → ℝ}
    {F' : P → ∀ k, ι → (Fin k → ℝ) → Fin k → ℝ} (hf : ∀ k i, Measurable fun q : P × (Fin k → ℝ) =>
        F q.1 k i q.2)
    (hf' : ∀ k i, Measurable fun q : P × (Fin k → ℝ) => F' q.1 k i q.2)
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
          (fun G (k : Fin (K + 1)) => ampMemField lam (F s) (F' s) (goeAction G) (x s) k) =
        (Measure.pi fun _ : Fin K => stdGaussian (EuclideanSpace ℝ ι)).map
          fun g (k : Fin (K + 1)) =>
            ampMemField lam (F s) (F' s) (answerAction (zeroExt (Z (s, g)))) (x s) k := by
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
  · exact map_goeAction_eq (fun k i => (hf k i).comp measurable_prodMk_left)
      (fun k i => (hf' k i).comp measurable_prodMk_left) (x s) (hQpred s) (hQon s)
      (hZm.comp measurable_prodMk_left) (hZ s)

end ProbabilityTheory
