/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Analysis.Convex.TranslationSubmodular
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.FieldSecondMomentOrder

/-!
# Concavity of the field functional of the Ising perceptron

The field functional `ℓ` is concave on step paths with a common partition, along the linear
interpolation of the values of the paths. The proof has four steps.

1. Let `ρ p` be the second moments of the derivatives. The derivative of `-ℓ` in the value `h p` is
   `(ζ p - ζ (p - 1)) ρ p / 2`. It decreases if a later value of the path increases, and it
   increases if all the values increase by the same number.
2. So `-ℓ` is submodular: `ℓ h + ℓ h' ≤ ℓ (max h h') + ℓ (min h h')`. For two values `i < j` this
   needs only the dependence of `ρ i` on `h j`. The general case is a sum over pairs of values.
3. Together with the second property, `-ℓ` is translation submodular, and so it is midpoint convex.
4. Midpoint concavity and the first variation give the supporting inequality.

The paper uses the matrix of the second derivatives of `ℓ` instead. The proof here needs no second
derivatives, and it includes paths with equal values and with the value `0`.

## Main declarations

* `SpinGlasses.isingFieldFunctional_add_le_add_max_min`: `ℓ` is supermodular.
* `SpinGlasses.isingFieldFunctional_le_sub_sum`: the supporting inequality.
* `SpinGlasses.isingFieldFunctional_concave_segment`: concavity.

## References

* OpenAI, *The free energy of the Ising random perceptron*, 2026, Theorem 3.5.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set

namespace SpinGlasses

variable {k : ℕ} {ζ h h' x x' y y' P Q : ℕ → ℝ}

/-- The field functional as a continuous function of the values of the path. -/
theorem isingFieldFunctional_eq_parisiRecursion_sub (hh : IsStepPath k ζ h) :
    isingFieldFunctional k ζ h = parisiRecursion (fun x => Real.log (Real.cosh x)) k ζ
      (fun p => √(h (p + 1) - h p)) 0 - h k / 2 := by
  have hL := Real.lipschitzWith_log_cosh
  rw [isingFieldFunctional_def, stepPathRecursion_log_cosh_sub hh le_rfl, sub_eq_add_neg,
    ← parisiRecursion_add_const hL.continuous.measurable hL.isBigO_one_add_abs]
  simp only [sub_eq_add_neg]

/-- The field functional depends only on the values `h 0, …, h k`. -/
theorem isingFieldFunctional_congr (hh : IsStepPath k ζ h) (hh' : IsStepPath k ζ h')
    (heq : ∀ p ≤ k, h p = h' p) : isingFieldFunctional k ζ h = isingFieldFunctional k ζ h' := by
  rw [isingFieldFunctional_eq_parisiRecursion_sub hh, isingFieldFunctional_eq_parisiRecursion_sub
    hh', heq k le_rfl, parisiRecursion_congr _ (fun _ _ => rfl) fun p hp => by
      rw [heq p hp.le, heq (p + 1) hp]]

/-- The maximum of two step paths with the same partition, taken at each value, is a step path. -/
theorem IsStepPath.max (hP : IsStepPath k ζ P) (hQ : IsStepPath k ζ Q) :
    IsStepPath k ζ fun p => max (P p) (Q p) where
  weight_zero := hP.weight_zero
  weight_last := hP.weight_last
  strictMonoOn_weight := hP.strictMonoOn_weight
  value_zero := by rw [hP.value_zero, hQ.value_zero, max_self]
  monotoneOn_value := fun _ hp _ hq hpq =>
    max_le_max (hP.monotoneOn_value hp hq hpq) (hQ.monotoneOn_value hp hq hpq)

/-- The minimum of two step paths with the same partition, taken at each value, is a step path. -/
theorem IsStepPath.min (hP : IsStepPath k ζ P) (hQ : IsStepPath k ζ Q) :
    IsStepPath k ζ fun p => min (P p) (Q p) where
  weight_zero := hP.weight_zero
  weight_last := hP.weight_last
  strictMonoOn_weight := hP.strictMonoOn_weight
  value_zero := by rw [hP.value_zero, hQ.value_zero, min_self]
  monotoneOn_value := fun _ hp _ hq hpq =>
    min_le_min (hP.monotoneOn_value hp hq hpq) (hQ.monotoneOn_value hp hq hpq)

/-- **Comparison of two increments of the field functional.** Let the path increase from `x` to `x'`
and from `y` to `y'` by the same amounts. If along the two segments the second moments for `y` are
at most the second moments for `x` at the values that change, then the increment of `ℓ` for `x` is
at most the increment for `y`. -/
private theorem isingFieldFunctional_sub_le_sub (hx : IsStepPath k ζ x) (hx' : IsStepPath k ζ x')
    (hy : IsStepPath k ζ y) (hy' : IsStepPath k ζ y') (hle : ∀ p < k, x (p + 1) ≤ x' (p + 1))
    (hd : ∀ p < k, y' (p + 1) - y (p + 1) = x' (p + 1) - x (p + 1))
    (hρ : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p < k, x (p + 1) ≠ x' (p + 1) →
      fieldDerivSecondMoment k ζ (fun p => y p + s * (y' p - y p)) (p + 1) ≤
        fieldDerivSecondMoment k ζ (fun p => x p + s * (x' p - x p)) (p + 1)) :
    isingFieldFunctional k ζ x' - isingFieldFunctional k ζ x ≤
      isingFieldFunctional k ζ y' - isingFieldFunctional k ζ y := by
  have h1 := fun (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) =>
    (hasDerivWithinAt_isingFieldFunctional_segment hy hy' hs).fun_sub
      (hasDerivWithinAt_isingFieldFunctional_segment hx hx' hs)
  have hm := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc (0 : ℝ) 1)
    (fun s hs => (h1 s hs).continuousWithinAt)
    (fun s hs => (h1 s (interior_subset hs)).mono interior_subset) (fun s hs => by
      rw [← sub_div, neg_sub_neg, ← Finset.sum_sub_distrib]
      refine div_nonneg (Finset.sum_nonneg fun p hp => ?_) two_pos.le
      have hp' := Finset.mem_range.1 hp
      rw [hd p hp', ← mul_sub]
      rcases eq_or_ne (x (p + 1)) (x' (p + 1)) with he | he
      · simp [he]
      · exact mul_nonneg (mul_nonneg (sub_nonneg.2 (hx.strictMonoOn_weight.monotoneOn
          (mem_Iic.2 hp'.le) (mem_Iic.2 hp') p.le_succ)) (sub_nonneg.2 (hle p hp')))
            (sub_nonneg.2 (hρ s (interior_subset hs) p hp' he)))
  have := hm (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) zero_le_one
  simp only [zero_mul, add_zero, one_mul, add_sub_cancel] at this
  linarith

/-! ### Supermodularity -/

/-- Supermodularity for two values `i < j` of the path: `x` has the two smaller values, `x'` the
larger value at `i`, `y` the larger value at `j`, and `y'` both larger values. -/
private theorem isingFieldFunctional_add_le_add_of_two_values (hx : IsStepPath k ζ x)
    (hx' : IsStepPath k ζ x') (hy : IsStepPath k ζ y) (hy' : IsStepPath k ζ y') {i j : ℕ}
    (hij : i < j) (hj : j ≤ k) (h1 : ∀ p, p ≠ i → x' p = x p) (h1i : x i ≤ x' i)
    (h2 : ∀ p, p ≠ j → y p = x p) (h2j : x j ≤ y j) (h3 : ∀ p, p ≠ i → y' p = y p)
    (h3i : y' i = x' i) :
    isingFieldFunctional k ζ x' + isingFieldFunctional k ζ y ≤
      isingFieldFunctional k ζ x + isingFieldFunctional k ζ y' := by
  have hd : ∀ p, y' p - y p = x' p - x p := fun p => by
    rcases eq_or_ne p i with rfl | hp
    · rw [h3i, h2 p hij.ne]
    · rw [h3 p hp, h1 p hp, sub_self, sub_self]
  have := isingFieldFunctional_sub_le_sub hx hx' hy hy' (fun p _ => by
    rcases eq_or_ne (p + 1) i with rfl | hp
    exacts [h1i, (h1 _ hp).ge]) (fun p _ => hd _) fun s hs p hp hne => by
      obtain rfl : p + 1 = i := by
        by_contra hpi
        exact hne (h1 _ hpi).symm
      exact fieldDerivSecondMoment_le_of_eq_off (hx.segment hx' hs) (hy.segment hy' hs) hj
        (fun q hq => by rw [hd, h2 q hq]) (by rw [hd]; linarith) hij
  linarith

/-- The path that takes the values of `P` from the index `a` on and the values of `Q` from the index
`b` on, and that has the larger value if both hold and the smaller value if none holds. -/
private noncomputable def gridPath (P Q : ℕ → ℝ) (a b p : ℕ) : ℝ :=
  if a ≤ p then if b ≤ p then max (P p) (Q p) else P p
  else if b ≤ p then Q p else min (P p) (Q p)

private theorem gridPath_swap (P Q : ℕ → ℝ) (a b : ℕ) : gridPath P Q a b = gridPath Q P b a := by
  funext p
  simp only [gridPath, max_comm (P p), min_comm (P p)]
  split_ifs <;> rfl

private theorem isStepPath_gridPath (hP : IsStepPath k ζ P) (hQ : IsStepPath k ζ Q) (a b : ℕ) :
    IsStepPath k ζ (gridPath P Q a b) where
  weight_zero := hP.weight_zero
  weight_last := hP.weight_last
  strictMonoOn_weight := hP.strictMonoOn_weight
  value_zero := by simp [gridPath, hP.value_zero, hQ.value_zero]
  monotoneOn_value := fun p hp q hq hpq => by
    have h1 := hP.monotoneOn_value hp hq hpq
    have h2 := hQ.monotoneOn_value hp hq hpq
    simp only [gridPath]
    split_ifs <;> first
      | omega
      | exact max_le_max h1 h2
      | exact min_le_min h1 h2
      | exact h1.trans (le_max_left _ _)
      | exact h2.trans (le_max_right _ _)
      | exact (min_le_left _ _).trans h1
      | exact (min_le_right _ _).trans h2
      | exact (min_le_left _ _).trans (h1.trans (le_max_left _ _))

private theorem gridPath_diagonal {a : ℕ} (h : P a ≤ Q a) :
    gridPath P Q (a + 1) a = gridPath P Q a a ∧
      gridPath P Q a (a + 1) = gridPath P Q (a + 1) (a + 1) := by
  constructor <;> funext p <;> simp only [gridPath] <;> rcases eq_or_ne p a with rfl | hp
  · simp [h]
  · split_ifs <;> first | omega | rfl
  · simp [h]
  · split_ifs <;> first | omega | rfl

/-- The inequality for one square of the grid: the corners `(a + 1, b)` and `(a, b + 1)` against the
corners `(a + 1, b + 1)` and `(a, b)`. -/
private theorem gridPath_square (hP : IsStepPath k ζ P) (hQ : IsStepPath k ζ Q) {a b : ℕ}
    (ha : a ≤ k) (hb : b ≤ k) :
    isingFieldFunctional k ζ (gridPath P Q (a + 1) b) +
        isingFieldFunctional k ζ (gridPath P Q a (b + 1)) ≤
      isingFieldFunctional k ζ (gridPath P Q (a + 1) (b + 1)) +
        isingFieldFunctional k ζ (gridPath P Q a b) := by
  have key : ∀ {P Q : ℕ → ℝ}, IsStepPath k ζ P → IsStepPath k ζ Q → ∀ {a b : ℕ}, a < b → b ≤ k →
      isingFieldFunctional k ζ (gridPath P Q a (b + 1)) +
          isingFieldFunctional k ζ (gridPath P Q (a + 1) b) ≤
        isingFieldFunctional k ζ (gridPath P Q (a + 1) (b + 1)) +
          isingFieldFunctional k ζ (gridPath P Q a b) := by
    intro P Q hP hQ a b hab hb
    refine isingFieldFunctional_add_le_add_of_two_values (isStepPath_gridPath hP hQ _ _)
      (isStepPath_gridPath hP hQ _ _) (isStepPath_gridPath hP hQ _ _)
      (isStepPath_gridPath hP hQ _ _) hab hb (fun p hp => ?_) ?_ (fun p hp => ?_) ?_
      (fun p hp => ?_) ?_ <;> simp only [gridPath]
    · split_ifs <;> first | omega | rfl
    · split_ifs <;> first | omega | exact min_le_left _ _
    · split_ifs <;> first | omega | rfl
    · split_ifs <;> first | omega | exact le_max_left _ _
    · split_ifs <;> first | omega | rfl
    · split_ifs <;> first | omega | rfl
  rcases lt_trichotomy a b with hab | rfl | hab
  · linarith [key hP hQ hab hb]
  · rcases le_total (P a) (Q a) with h | h
    · rw [(gridPath_diagonal h).1, (gridPath_diagonal h).2, add_comm]
    · rw [gridPath_swap P Q, gridPath_swap P Q, (gridPath_diagonal h).1, (gridPath_diagonal h).2,
        gridPath_swap P Q, gridPath_swap P Q]
  · rw [gridPath_swap P Q, gridPath_swap P Q, gridPath_swap P Q, gridPath_swap P Q]
    linarith [key hQ hP hab ha]

/-- **The field functional is supermodular:** `ℓ P + ℓ Q ≤ ℓ (max P Q) + ℓ (min P Q)`, where the
maximum and the minimum of the two paths are taken at each value. -/
theorem isingFieldFunctional_add_le_add_max_min (hP : IsStepPath k ζ P) (hQ : IsStepPath k ζ Q) :
    isingFieldFunctional k ζ P + isingFieldFunctional k ζ Q ≤
      isingFieldFunctional k ζ (fun p => max (P p) (Q p)) +
        isingFieldFunctional k ζ fun p => min (P p) (Q p) := by
  have key : ∀ n ≤ k, ∀ m ≤ k,
      isingFieldFunctional k ζ (gridPath P Q (n + 1) 1) +
          isingFieldFunctional k ζ (gridPath P Q 1 (m + 1)) ≤
        isingFieldFunctional k ζ (gridPath P Q (n + 1) (m + 1)) +
          isingFieldFunctional k ζ (gridPath P Q 1 1) := by
    intro n hn m
    induction m with
    | zero => exact fun _ => le_rfl
    | succ m ihm =>
      intro hm
      have h1 := ihm (by omega)
      have h2 : ∀ n ≤ k, isingFieldFunctional k ζ (gridPath P Q (n + 1) (m + 1)) +
          isingFieldFunctional k ζ (gridPath P Q 1 (m + 1 + 1)) ≤
            isingFieldFunctional k ζ (gridPath P Q (n + 1) (m + 1 + 1)) +
              isingFieldFunctional k ζ (gridPath P Q 1 (m + 1)) := by
        intro n
        induction n with
        | zero => exact fun _ => (add_comm _ _).le
        | succ n ihn =>
          intro hn
          linarith [ihn (by omega), gridPath_square hP hQ hn hm]
      linarith [h2 n hn]
  have h0 : P 0 = Q 0 := hP.value_zero.trans hQ.value_zero.symm
  have hg := isStepPath_gridPath hP hQ
  have e : ∀ {a b : ℕ} {R : ℕ → ℝ}, IsStepPath k ζ R → (∀ p ≤ k, gridPath P Q a b p = R p) →
      isingFieldFunctional k ζ (gridPath P Q a b) = isingFieldFunctional k ζ R := fun hR h =>
    isingFieldFunctional_congr (hg _ _) hR h
  have := key k le_rfl k le_rfl
  rw [e hQ fun p hp => ?_, e hP fun p hp => ?_, e (hP.min hQ) fun p hp => ?_,
    e (hP.max hQ) fun p hp => ?_] at this
  · linarith
  all_goals
    simp only [gridPath]
    rcases p.eq_zero_or_pos with rfl | hp0
    · simp [h0]
    · split_ifs <;> first | omega | rfl

/-! ### Concavity -/

/-- **The negative field functional is translation submodular:** for `0 ≤ a`, the sum of the values
at `P` and `Q` is at most the sum of the values at `max (P - a) Q` and `min P (Q + a)`. -/
private theorem isingFieldFunctional_add_le_add_translate (hP : IsStepPath k ζ P)
    (hQ : IsStepPath k ζ Q) {a : ℝ} (ha : 0 ≤ a) :
    IsStepPath k ζ (fun p => max (P p - a) (Q p)) ∧ IsStepPath k ζ (fun p => min (P p) (Q p + a)) ∧
      isingFieldFunctional k ζ P + isingFieldFunctional k ζ Q ≤
        isingFieldFunctional k ζ (fun p => max (P p - a) (Q p)) +
          isingFieldFunctional k ζ fun p => min (P p) (Q p + a) := by
  have hQ0 : ∀ p ≤ k, 0 ≤ Q p := fun p hp => hQ.value_nonneg hp
  let Z : ℕ → ℝ := fun p => if p = 0 then 0 else Q p + a
  have hZ : IsStepPath k ζ Z :=
    ⟨hQ.weight_zero, hQ.weight_last, hQ.strictMonoOn_weight, by simp [Z], fun p hp q hq hpq => by
      have := hQ.monotoneOn_value hp hq hpq
      simp only [Z]
      split_ifs <;> first | omega | linarith [hQ0 q hq]⟩
  have hR : IsStepPath k ζ fun p => max (P p - a) (Q p) :=
    ⟨hP.weight_zero, hP.weight_last, hP.strictMonoOn_weight, by
      simp [hP.value_zero, hQ.value_zero, ha], fun p hp q hq hpq =>
        max_le_max (sub_le_sub_right (hP.monotoneOn_value hp hq hpq) a)
          (hQ.monotoneOn_value hp hq hpq)⟩
  have hmin : (fun p => min (P p) (Q p + a)) = fun p => min (P p) (Z p) := by
    funext p
    rcases p.eq_zero_or_pos with rfl | hp
    · simp [Z, hP.value_zero, hQ.value_zero, ha]
    · simp [Z, hp.ne']
  have hmax : ∀ p, max (P p - a) (Q p) = max (P p) (Q p + a) - a := fun p => by
    rw [← max_sub_sub_right, add_sub_cancel_right]
  have h1 := isingFieldFunctional_add_le_add_max_min hP hZ
  have h2 := isingFieldFunctional_sub_le_sub hZ (hP.max hZ) hQ hR (fun p _ => le_max_right _ _)
    (fun p _ => by
      simp only [Z, p.succ_ne_zero, ite_false]
      rw [hmax]
      ring) fun s hs p hp _ =>
      fieldDerivSecondMoment_le_of_add_const (a := a) (hQ.segment hR hs) (hZ.segment (hP.max hZ) hs)
        ha (fun i hi => by
          simp only [Z, i.succ_ne_zero, ite_false, hmax]
          ring) hp
  refine ⟨hR, hmin ▸ hP.min hZ, ?_⟩
  rw [hmin]
  linarith

/-- The field functional is continuous in the values of the path. -/
theorem continuousOn_isingFieldFunctional (k : ℕ) (ζ : ℕ → ℝ) :
    ContinuousOn (isingFieldFunctional k ζ) {h | IsStepPath k ζ h} := by
  have hL := Real.lipschitzWith_log_cosh
  have h1 : Continuous fun h : ℕ → ℝ => parisiRecursion (fun x => Real.log (Real.cosh x)) k ζ
      (fun p => √(h (p + 1) - h p)) 0 :=
    (continuous_parisiRecursion (F := fun _ : ℕ → ℝ => fun x => Real.log (Real.cosh x))
      (hL.continuous.comp continuous_snd) (fun _ => hL) k ζ
      (δ := fun h p => √(h (p + 1) - h p)) (by fun_prop)).comp
        (by fun_prop : Continuous fun h : ℕ → ℝ => (h, (0 : ℝ)))
  exact (h1.sub ((continuous_apply k).div_const 2)).continuousOn.congr fun h hh =>
    isingFieldFunctional_eq_parisiRecursion_sub hh

/-- The field functional is midpoint concave. -/
private theorem isingFieldFunctional_add_le_two_mul_midpoint (hh : IsStepPath k ζ h)
    (hh' : IsStepPath k ζ h') :
    isingFieldFunctional k ζ h + isingFieldFunctional k ζ h' ≤
      2 * isingFieldFunctional k ζ fun p => (h p + h' p) / 2 := by
  have htr : ∀ {h : ℕ → ℝ}, IsStepPath k ζ h → IsStepPath k ζ fun p => h (min p k) := fun hh =>
    ⟨hh.weight_zero, hh.weight_last, hh.strictMonoOn_weight, by simp [hh.value_zero],
      fun p _ q _ hpq => hh.monotoneOn_value (mem_Iic.2 (min_le_right _ _))
        (mem_Iic.2 (min_le_right _ _)) (min_le_min_right k hpq)⟩
  have hmid : ∀ {h h' : ℕ → ℝ}, IsStepPath k ζ h → IsStepPath k ζ h' →
      IsStepPath k ζ fun p => (h p + h' p) / 2 := fun {h h'} hh hh' => by
    have := hh.segment hh' (a := 1 / 2) ⟨by norm_num, by norm_num⟩
    convert this using 2 with p
    ring
  have hb : ∀ p, |h (min p k) - h' (min p k)| ≤ h k + h' k := fun p => by
    have hp := min_le_right p k
    have h1 := hh.monotoneOn_value (mem_Iic.2 hp) (mem_Iic.2 le_rfl) hp
    have h2 := hh'.monotoneOn_value (mem_Iic.2 hp) (mem_Iic.2 le_rfl) hp
    have h3 := hh.value_nonneg hp
    have h4 := hh'.value_nonneg hp
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have key := two_mul_midpoint_le_of_translationSubmodular
    (F := fun h => -isingFieldFunctional k ζ h) (C := {h | IsStepPath k ζ h})
    (continuousOn_isingFieldFunctional k ζ).neg (fun P hP Q hQ a ha => by
      obtain ⟨h1, h2, h3⟩ := isingFieldFunctional_add_le_add_translate hP hQ ha
      exact ⟨h1, h2, by linarith⟩) (htr hh) (htr hh') (hmid (htr hh) (htr hh')) hb
    (add_nonneg (hh.value_nonneg le_rfl) (hh'.value_nonneg le_rfl))
  have e : ∀ {h : ℕ → ℝ}, IsStepPath k ζ h → isingFieldFunctional k ζ (fun p => h (min p k)) =
      isingFieldFunctional k ζ h := fun {h} hh =>
    isingFieldFunctional_congr (htr hh) hh fun p hp => by rw [min_eq_left hp]
  have e' := e (hmid hh hh')
  beta_reduce at key e'
  rw [e hh, e hh', e'] at key
  linarith

/-- **The supporting inequality for the field functional** (Theorem 3.5, Eq. (3.12)): for two step
paths `h` and `h'` with the same partition,
`ℓ h' ≤ ℓ h - ½ ∑ p < k, (ζ (p + 1) - ζ p) (h' (p + 1) - h (p + 1)) ρ (p + 1)`, with the second
moments `ρ` of the path `h`. Equal values and the value `0` are allowed. -/
theorem isingFieldFunctional_le_sub_sum (hh : IsStepPath k ζ h) (hh' : IsStepPath k ζ h') :
    isingFieldFunctional k ζ h' ≤ isingFieldFunctional k ζ h -
      (∑ p ∈ Finset.range k, (ζ (p + 1) - ζ p) * (h' (p + 1) - h (p + 1)) *
        fieldDerivSecondMoment k ζ h (p + 1)) / 2 := by
  have hd := (hasDerivWithinAt_isingFieldFunctional_segment hh hh'
    (left_mem_Icc.2 zero_le_one)).fun_neg
  have := hasDerivWithinAt_le_sub_of_two_mul_midpoint_le hd fun a ha => by
    have := isingFieldFunctional_add_le_two_mul_midpoint hh (hh.segment hh' ha)
    have e : (fun p => (h p + (h p + a * (h' p - h p))) / 2) =
        fun p => h p + a / 2 * (h' p - h p) := funext fun p => by ring
    rw [e] at this
    simp only [zero_mul, add_zero]
    linarith
  simp only [zero_mul, add_zero, one_mul, add_sub_cancel] at this
  linarith

/-- **The field functional is concave along the segment between two step paths** with the same
partition (Theorem 3.5). -/
theorem isingFieldFunctional_concave_segment (hh : IsStepPath k ζ h) (hh' : IsStepPath k ζ h')
    {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) :
    (1 - a) * isingFieldFunctional k ζ h + a * isingFieldFunctional k ζ h' ≤
      isingFieldFunctional k ζ fun p => h p + a * (h' p - h p) := by
  have hs := hh.segment hh' ha
  have h1 := mul_le_mul_of_nonneg_left (isingFieldFunctional_le_sub_sum hs hh)
    (sub_nonneg.2 ha.2)
  have h2 := mul_le_mul_of_nonneg_left (isingFieldFunctional_le_sub_sum hs hh') ha.1
  have h3 : (1 - a) * (∑ p ∈ Finset.range k, (ζ (p + 1) - ζ p) *
        (h (p + 1) - (h (p + 1) + a * (h' (p + 1) - h (p + 1)))) *
          fieldDerivSecondMoment k ζ (fun p => h p + a * (h' p - h p)) (p + 1)) +
      a * ∑ p ∈ Finset.range k, (ζ (p + 1) - ζ p) *
        (h' (p + 1) - (h (p + 1) + a * (h' (p + 1) - h (p + 1)))) *
          fieldDerivSecondMoment k ζ (fun p => h p + a * (h' p - h p)) (p + 1) = 0 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun p _ => by ring
  linarith

end SpinGlasses
