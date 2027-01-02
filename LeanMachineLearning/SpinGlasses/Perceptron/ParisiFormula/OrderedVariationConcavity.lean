/-
Copyright (c) 2026 Anh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anh Nguyen
-/
module

import LeanMachineLearning.ForMathlib.Analysis.Convex.TranslationSubmodular
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.StepPathFirstVariation
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.StepPathRecursion

/-!
# Concavity of a functional of step paths with ordered second moments

Let `L` be a functional of the values of step paths with a common partition. Suppose that along the
segment between two such paths it has the first variation
`- ½ ∑ p < k, (ζ (p + 1) - ζ p) (h' (p + 1) - h (p + 1)) ρ h (p + 1)`, where the numbers `ρ h p`
are bounded, decrease if a later value of the path increases, and increase if all the values of
the path increase by the same number. Then `L` is supermodular and concave. The proof has four
steps.

1. The derivative of `-L` in the value `h p` is `(ζ p - ζ (p - 1)) ρ p / 2`. It decreases if a
   later value of the path increases, and it increases if all the values increase by the same
   number.
2. So `-L` is submodular: `L h + L h' ≤ L (max h h') + L (min h h')`. For two values `i < j` this
   needs only the dependence of `ρ i` on `h j`. The general case is a sum over pairs of values.
3. Together with the second property, `-L` is translation submodular, and so it is midpoint convex.
4. Midpoint concavity and the first variation give the supporting inequality.

No second derivative of `L` is used, and paths with equal values and with the value `0` are allowed.

The assumptions are made for paths with values at most a number `K`, and concavity follows for paths
with values at most `K / 2`. So bounds that hold only for bounded paths can be used. In particular,
if a common shift `a` of the values increases the numbers `ρ h p` by at least `κ a`, then a multiple
of `∑ p < k, (ζ (p + 1) - ζ p) h (p + 1) ^ 2` can be added to `L`, and `L` is strongly concave.

## Main declarations

* `SpinGlasses.IsOrderedStepPathVariation`: the assumptions on `L` and `ρ`.
* `SpinGlasses.IsOrderedStepPathVariation.add_le_add_max_min`: `L` is supermodular.
* `SpinGlasses.IsOrderedStepPathVariation.le_sub_sum`: the supporting inequality.
* `SpinGlasses.IsOrderedStepPathVariation.concave_segment`: concavity.
* `SpinGlasses.IsOrderedStepPathVariation.le_sub_sum_sub_sum_sq`: the supporting inequality with a
  quadratic term, if the numbers `ρ h p` grow at least linearly in a common shift of the values.

## References

* OpenAI, *The free energy of the Ising random perceptron*, 2026, Theorem 3.5.
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace SpinGlasses

variable {k : ℕ} {ζ h h' x x' y y' P Q : ℕ → ℝ} {K κ : ℝ} {L : (ℕ → ℝ) → ℝ}
  {ρ : (ℕ → ℝ) → ℕ → ℝ}

/-- The maximum of two step paths with the same partition, taken at each value, is a step path. -/
protected theorem IsStepPath.max (hP : IsStepPath k ζ P) (hQ : IsStepPath k ζ Q) :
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

/-- **A functional of step paths whose first variation is given by ordered numbers.** For step paths
with values at most `K`, the functional `L` has along segments the first variation with the
coefficients `ρ`; these are bounded, decrease if a later value of the path increases, and increase
if all the values increase by the same number. A functional of all step paths has this property for
every `K`. -/
structure IsOrderedStepPathVariation (k : ℕ) (ζ : ℕ → ℝ) (K : ℝ) (L : (ℕ → ℝ) → ℝ)
    (ρ : (ℕ → ℝ) → ℕ → ℝ) : Prop where
  /-- The first variation along the segment between two step paths. -/
  hasDerivWithinAt_segment : ∀ {h h' : ℕ → ℝ}, IsStepPath k ζ h → IsStepPath k ζ h' → h k ≤ K →
    h' k ≤ K → ∀ a ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (fun a => L fun p => h p + a * (h' p - h p))
      (-(∑ p ∈ Finset.range k, (ζ (p + 1) - ζ p) * (h' (p + 1) - h (p + 1)) *
        ρ (fun p => h p + a * (h' p - h p)) (p + 1)) / 2) (Icc 0 1) a
  /-- The coefficients are bounded. -/
  exists_bound : ∃ C : ℝ, ∀ h, IsStepPath k ζ h → h k ≤ K → ∀ p < k, |ρ h (p + 1)| ≤ C
  /-- A coefficient decreases if a later value of the path increases. -/
  le_of_eq_off : ∀ {h h' : ℕ → ℝ}, IsStepPath k ζ h → IsStepPath k ζ h' → h' k ≤ K →
    ∀ {j p : ℕ}, j ≤ k → (∀ i, i ≠ j → h' i = h i) → h j ≤ h' j → p + 1 < j →
      ρ h' (p + 1) ≤ ρ h (p + 1)
  /-- The coefficients increase if all the values increase by the same number. -/
  le_of_add_const : ∀ {h h' : ℕ → ℝ}, IsStepPath k ζ h → IsStepPath k ζ h' → h' k ≤ K →
    ∀ {a : ℝ}, 0 ≤ a → (∀ i < k, h' (i + 1) = h (i + 1) + a) → ∀ p < k,
      ρ h (p + 1) ≤ ρ h' (p + 1)

/-- The last value along the segment between two paths is at most `K` if this holds at both ends. -/
private theorem segment_last_le (hK : h k ≤ K) (hK' : h' k ≤ K) {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) :
    h k + a * (h' k - h k) ≤ K := by
  linarith [mul_le_mul_of_nonneg_left hK' ha.1, mul_le_mul_of_nonneg_left hK (sub_nonneg.2 ha.2)]

namespace IsOrderedStepPathVariation

/-- **The functional is Lipschitz in the values of the path.** -/
theorem exists_abs_sub_le (H : IsOrderedStepPathVariation k ζ K L ρ) :
    ∃ C : ℝ, ∀ h h', IsStepPath k ζ h → IsStepPath k ζ h' → h k ≤ K → h' k ≤ K → |L h' - L h| ≤
      (∑ p ∈ Finset.range k, (ζ (p + 1) - ζ p) * |h' (p + 1) - h (p + 1)| * C) / 2 := by
  obtain ⟨C, hC⟩ := H.exists_bound
  refine ⟨C, fun h h' hh hh' hK hK' => ?_⟩
  have hb : ∀ a ∈ Icc (0 : ℝ) 1, ‖-(∑ p ∈ Finset.range k, (ζ (p + 1) - ζ p) *
      (h' (p + 1) - h (p + 1)) * ρ (fun p => h p + a * (h' p - h p)) (p + 1)) / 2‖ ≤
      (∑ p ∈ Finset.range k, (ζ (p + 1) - ζ p) * |h' (p + 1) - h (p + 1)| * C) / 2 := by
    intro a ha
    rw [Real.norm_eq_abs, abs_div, abs_neg, abs_two]
    refine div_le_div_of_nonneg_right ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun p hp => ?_)) two_pos.le
    have hp' := Finset.mem_range.1 hp
    rw [abs_mul, abs_mul, abs_of_nonneg (hh.weight_sub_nonneg hp')]
    exact mul_le_mul_of_nonneg_left (hC _ (hh.segment hh' ha) (segment_last_le hK hK' ha) p hp')
      (mul_nonneg (hh.weight_sub_nonneg hp') (abs_nonneg _))
  have := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (H.hasDerivWithinAt_segment hh hh' hK hK') hb (left_mem_Icc.2 zero_le_one)
    (right_mem_Icc.2 zero_le_one)
  simpa only [zero_mul, add_zero, one_mul, add_sub_cancel, sub_zero, norm_one, mul_one,
    Real.norm_eq_abs] using this

/-- The functional depends only on the values `h 0, …, h k`. -/
theorem congr (H : IsOrderedStepPathVariation k ζ K L ρ) (hh : IsStepPath k ζ h)
    (hh' : IsStepPath k ζ h') (hK : h k ≤ K) (heq : ∀ p ≤ k, h p = h' p) : L h = L h' := by
  obtain ⟨C, hC⟩ := H.exists_abs_sub_le
  have h0 : ∑ p ∈ Finset.range k, (ζ (p + 1) - ζ p) * |h' (p + 1) - h (p + 1)| * C = 0 :=
    Finset.sum_eq_zero fun p hp => by
      simp [heq (p + 1) (Finset.mem_range.1 hp)]
  have := hC h h' hh hh' hK (heq k le_rfl ▸ hK)
  rw [h0, zero_div, abs_nonpos_iff, sub_eq_zero] at this
  exact this.symm

/-- The functional is continuous in the values of the path. -/
theorem continuousOn (H : IsOrderedStepPathVariation k ζ K L ρ) :
    ContinuousOn L {h | IsStepPath k ζ h ∧ h k ≤ K} := by
  obtain ⟨C, hC⟩ := H.exists_abs_sub_le
  intro h ⟨hh, hK⟩
  set B : (ℕ → ℝ) → ℝ := fun h' =>
    (∑ p ∈ Finset.range k, (ζ (p + 1) - ζ p) * |h' (p + 1) - h (p + 1)| * C) / 2 with hB
  have hBc : Continuous B := by fun_prop
  have hB0 : B h = 0 := by simp [hB]
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (g := B)
    (Eventually.of_forall fun _ => norm_nonneg _) ?_ (hB0 ▸ hBc.continuousWithinAt))
  filter_upwards [self_mem_nhdsWithin] with h' hh'
  exact hC h h' hh hh'.1 hK hh'.2

/-- **Comparison of two increments.** Let the path increase from `x` to `x'` and from `y` to `y'`
by the same amounts. If along the two segments the coefficients for `y` are at most those for `x`
at the values that change, then the increment of `L` for `x` is at most the increment for `y`. -/
private theorem sub_le_sub (H : IsOrderedStepPathVariation k ζ K L ρ) (hx : IsStepPath k ζ x)
    (hx' : IsStepPath k ζ x') (hy : IsStepPath k ζ y) (hy' : IsStepPath k ζ y')
    (hxK : x k ≤ K) (hxK' : x' k ≤ K) (hyK : y k ≤ K) (hyK' : y' k ≤ K)
    (hle : ∀ p < k, x (p + 1) ≤ x' (p + 1))
    (hd : ∀ p < k, y' (p + 1) - y (p + 1) = x' (p + 1) - x (p + 1))
    (hρ : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p < k, x (p + 1) ≠ x' (p + 1) →
      ρ (fun p => y p + s * (y' p - y p)) (p + 1) ≤
        ρ (fun p => x p + s * (x' p - x p)) (p + 1)) :
    L x' - L x ≤ L y' - L y := by
  have h1 := fun (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) =>
    (H.hasDerivWithinAt_segment hy hy' hyK hyK' s hs).fun_sub
      (H.hasDerivWithinAt_segment hx hx' hxK hxK' s hs)
  have hm := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc (0 : ℝ) 1)
    (fun s hs => (h1 s hs).continuousWithinAt)
    (fun s hs => (h1 s (interior_subset hs)).mono interior_subset) (fun s hs => by
      rw [← sub_div, neg_sub_neg, ← Finset.sum_sub_distrib]
      refine div_nonneg (Finset.sum_nonneg fun p hp => ?_) two_pos.le
      have hp' := Finset.mem_range.1 hp
      rw [hd p hp', ← mul_sub]
      rcases eq_or_ne (x (p + 1)) (x' (p + 1)) with he | he
      · simp [he]
      · exact mul_nonneg (mul_nonneg (hx.weight_sub_nonneg hp') (sub_nonneg.2 (hle p hp')))
          (sub_nonneg.2 (hρ s (interior_subset hs) p hp' he)))
  have := hm (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) zero_le_one
  simp only [zero_mul, add_zero, one_mul, add_sub_cancel] at this
  linarith

/-! ### Supermodularity -/

/-- Supermodularity for two values `i < j` of the path: `x` has the two smaller values, `x'` the
larger value at `i`, `y` the larger value at `j`, and `y'` both larger values. -/
private theorem add_le_add_of_two_values (H : IsOrderedStepPathVariation k ζ K L ρ)
    (hx : IsStepPath k ζ x) (hx' : IsStepPath k ζ x') (hy : IsStepPath k ζ y)
    (hy' : IsStepPath k ζ y') (hxK : x k ≤ K) (hxK' : x' k ≤ K) (hyK : y k ≤ K) (hyK' : y' k ≤ K)
    {i j : ℕ} (hij : i < j) (hj : j ≤ k) (h1 : ∀ p, p ≠ i → x' p = x p)
    (h1i : x i ≤ x' i) (h2 : ∀ p, p ≠ j → y p = x p) (h2j : x j ≤ y j)
    (h3 : ∀ p, p ≠ i → y' p = y p) (h3i : y' i = x' i) : L x' + L y ≤ L x + L y' := by
  have hd : ∀ p, y' p - y p = x' p - x p := fun p => by
    rcases eq_or_ne p i with rfl | hp
    · rw [h3i, h2 p hij.ne]
    · rw [h3 p hp, h1 p hp, sub_self, sub_self]
  have := H.sub_le_sub hx hx' hy hy' hxK hxK' hyK hyK' (fun p _ => by
    rcases eq_or_ne (p + 1) i with rfl | hp
    exacts [h1i, (h1 _ hp).ge]) (fun p _ => hd _) fun s hs p hp hne => by
      obtain rfl : p + 1 = i := by
        by_contra hpi
        exact hne (h1 _ hpi).symm
      exact H.le_of_eq_off (hx.segment hx' hs) (hy.segment hy' hs)
        (segment_last_le hyK hyK' hs) hj
        (fun q hq => by rw [hd, h2 q hq]) (by rw [hd]; linarith) hij
  linarith

/-- The path that takes the values of `P` from the index `a` on and the values of `Q` from the index
`b` on, and that has the larger value if both hold and the smaller value if none holds. -/
private noncomputable def gridPath (P Q : ℕ → ℝ) (a b p : ℕ) : ℝ :=
  if a ≤ p then if b ≤ p then Max.max (P p) (Q p) else P p
  else if b ≤ p then Q p else Min.min (P p) (Q p)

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

private theorem gridPath_last_le (hP : P k ≤ K) (hQ : Q k ≤ K) (a b : ℕ) :
    gridPath P Q a b k ≤ K := by
  simp only [gridPath]
  split_ifs
  exacts [max_le hP hQ, hP, hQ, (min_le_left _ _).trans hP]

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
private theorem gridPath_square (H : IsOrderedStepPathVariation k ζ K L ρ) (hP : IsStepPath k ζ P)
    (hQ : IsStepPath k ζ Q) (hPK : P k ≤ K) (hQK : Q k ≤ K) {a b : ℕ} (ha : a ≤ k) (hb : b ≤ k) :
    L (gridPath P Q (a + 1) b) + L (gridPath P Q a (b + 1)) ≤
      L (gridPath P Q (a + 1) (b + 1)) + L (gridPath P Q a b) := by
  have key : ∀ {P Q : ℕ → ℝ}, IsStepPath k ζ P → IsStepPath k ζ Q → P k ≤ K → Q k ≤ K →
      ∀ {a b : ℕ}, a < b → b ≤ k →
      L (gridPath P Q a (b + 1)) + L (gridPath P Q (a + 1) b) ≤
        L (gridPath P Q (a + 1) (b + 1)) + L (gridPath P Q a b) := by
    intro P Q hP hQ hPK hQK a b hab hb
    refine H.add_le_add_of_two_values (isStepPath_gridPath hP hQ _ _)
      (isStepPath_gridPath hP hQ _ _) (isStepPath_gridPath hP hQ _ _)
      (isStepPath_gridPath hP hQ _ _) (gridPath_last_le hPK hQK _ _)
      (gridPath_last_le hPK hQK _ _) (gridPath_last_le hPK hQK _ _)
      (gridPath_last_le hPK hQK _ _) hab hb (fun p hp => ?_) ?_ (fun p hp => ?_) ?_
      (fun p hp => ?_) ?_ <;> simp only [gridPath]
    · split_ifs <;> first | omega | rfl
    · split_ifs <;> first | omega | exact min_le_left _ _
    · split_ifs <;> first | omega | rfl
    · split_ifs <;> first | omega | exact le_max_left _ _
    · split_ifs <;> first | omega | rfl
    · split_ifs <;> first | omega | rfl
  rcases lt_trichotomy a b with hab | rfl | hab
  · linarith [key hP hQ hPK hQK hab hb]
  · rcases le_total (P a) (Q a) with h | h
    · rw [(gridPath_diagonal h).1, (gridPath_diagonal h).2, add_comm]
    · simp only [gridPath_swap P Q]
      rw [(gridPath_diagonal h).1, (gridPath_diagonal h).2]
  · simp only [gridPath_swap P Q]
    linarith [key hQ hP hQK hPK hab ha]

/-- **The functional is supermodular:** `L P + L Q ≤ L (max P Q) + L (min P Q)`, where the maximum
and the minimum of the two paths are taken at each value. -/
theorem add_le_add_max_min (H : IsOrderedStepPathVariation k ζ K L ρ) (hP : IsStepPath k ζ P)
    (hQ : IsStepPath k ζ Q) (hPK : P k ≤ K) (hQK : Q k ≤ K) : L P + L Q ≤
      L (fun p => Max.max (P p) (Q p)) + L fun p => Min.min (P p) (Q p) := by
  have key : ∀ n ≤ k, ∀ m ≤ k, L (gridPath P Q (n + 1) 1) + L (gridPath P Q 1 (m + 1)) ≤
      L (gridPath P Q (n + 1) (m + 1)) + L (gridPath P Q 1 1) := by
    intro n hn m
    induction m with
    | zero => exact fun _ => le_rfl
    | succ m ihm =>
      intro hm
      have h1 := ihm (by omega)
      have h2 : ∀ n ≤ k, L (gridPath P Q (n + 1) (m + 1)) + L (gridPath P Q 1 (m + 1 + 1)) ≤
          L (gridPath P Q (n + 1) (m + 1 + 1)) + L (gridPath P Q 1 (m + 1)) := by
        intro n
        induction n with
        | zero => exact fun _ => (add_comm _ _).le
        | succ n ihn =>
          intro hn
          linarith [ihn (by omega), H.gridPath_square hP hQ hPK hQK hn hm]
      linarith [h2 n hn]
  have h0 : P 0 = Q 0 := hP.value_zero.trans hQ.value_zero.symm
  have hg := isStepPath_gridPath hP hQ
  have e : ∀ {a b : ℕ} {R : ℕ → ℝ}, IsStepPath k ζ R → (∀ p ≤ k, gridPath P Q a b p = R p) →
      L (gridPath P Q a b) = L R := fun hR h =>
    H.congr (hg _ _) hR (gridPath_last_le hPK hQK _ _) h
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

/-- **The negative functional is translation submodular:** for `0 ≤ a`, the sum of the values at
`P` and `Q` is at most the sum of the values at `max (P - a) Q` and `min P (Q + a)`. The values of
`P` and `Q` are at most `K / 2`, because the proof uses the path `Q + a` with `a ≤ P k`. -/
private theorem add_le_add_translate (H : IsOrderedStepPathVariation k ζ K L ρ)
    (hP : IsStepPath k ζ P) (hQ : IsStepPath k ζ Q) (hPK : 2 * P k ≤ K) (hQK : 2 * Q k ≤ K)
    {a : ℝ} (ha : 0 ≤ a) :
    IsStepPath k ζ (fun p => Max.max (P p - a) (Q p)) ∧
      IsStepPath k ζ (fun p => Min.min (P p) (Q p + a)) ∧
      L P + L Q ≤
        L (fun p => Max.max (P p - a) (Q p)) + L fun p => Min.min (P p) (Q p + a) := by
  have hQ0 : ∀ p ≤ k, 0 ≤ Q p := fun p hp => hQ.value_nonneg hp
  let Z : ℕ → ℝ := fun p => if p = 0 then 0 else Q p + a
  have hZ : IsStepPath k ζ Z :=
    ⟨hQ.weight_zero, hQ.weight_last, hQ.strictMonoOn_weight, by simp [Z], fun p hp q hq hpq => by
      have := hQ.monotoneOn_value hp hq hpq
      simp only [Z]
      split_ifs <;> first | omega | linarith [hQ0 q hq]⟩
  have hR : IsStepPath k ζ fun p => Max.max (P p - a) (Q p) :=
    ⟨hP.weight_zero, hP.weight_last, hP.strictMonoOn_weight, by
      simp [hP.value_zero, hQ.value_zero, ha], fun p hp q hq hpq =>
        max_le_max (sub_le_sub_right (hP.monotoneOn_value hp hq hpq) a)
          (hQ.monotoneOn_value hp hq hpq)⟩
  have hmin : (fun p => Min.min (P p) (Q p + a)) = fun p => Min.min (P p) (Z p) := by
    funext p
    rcases p.eq_zero_or_pos with rfl | hp
    · simp [Z, hP.value_zero, hQ.value_zero, ha]
    · simp [Z, hp.ne']
  refine ⟨hR, hmin ▸ hP.min hZ, ?_⟩
  have hPk := hP.value_nonneg le_rfl
  have hQk := hQ.value_nonneg le_rfl
  have hRK : Max.max (P k - a) (Q k) ≤ K := max_le (by linarith) (by linarith)
  rcases le_total (P k) a with hPa | hPa
  · -- a shift larger than all values changes nothing
    have h1 := H.congr hR hQ hRK fun p hp =>
      max_eq_right (by linarith [hP.value_le_last hp, hQ0 p hp])
    have h2 := H.congr hP (hP.min hZ) (by linarith) fun p hp => by
      rw [← congrFun hmin p, min_eq_left (by linarith [hP.value_le_last hp, hQ0 p hp])]
    rw [hmin, h1, h2, add_comm]
  have hZK : Z k ≤ K := by
    simp only [Z]
    split_ifs <;> linarith
  have hPZK : Max.max (P k) (Z k) ≤ K := max_le (by linarith) hZK
  have hmax : ∀ p, Max.max (P p - a) (Q p) = Max.max (P p) (Q p + a) - a := fun p => by
    rw [← max_sub_sub_right, add_sub_cancel_right]
  have h1 := H.add_le_add_max_min hP hZ (by linarith) hZK
  have h2 := H.sub_le_sub hZ (hP.max hZ) hQ hR hZK hPZK (by linarith) hRK
    (fun p _ => le_max_right _ _)
    (fun p _ => by
      simp only [Z, p.succ_ne_zero, ite_false]
      rw [hmax]
      ring) fun s hs p hp _ =>
      H.le_of_add_const (a := a) (hQ.segment hR hs) (hZ.segment (hP.max hZ) hs)
        (segment_last_le (h' := fun p => Max.max (P p) (Z p)) hZK hPZK hs) ha (fun i hi => by
          simp only [Z, i.succ_ne_zero, ite_false, hmax]
          ring) p hp
  rw [hmin]
  linarith

/-- The functional is midpoint concave on the paths with values at most `K / 2`. -/
private theorem add_le_two_mul_midpoint (H : IsOrderedStepPathVariation k ζ K L ρ)
    (hh : IsStepPath k ζ h) (hh' : IsStepPath k ζ h') (hK : 2 * h k ≤ K) (hK' : 2 * h' k ≤ K) :
    L h + L h' ≤ 2 * L fun p => (h p + h' p) / 2 := by
  have htr : ∀ {h : ℕ → ℝ}, IsStepPath k ζ h → IsStepPath k ζ fun p => h (Min.min p k) := fun hh =>
    ⟨hh.weight_zero, hh.weight_last, hh.strictMonoOn_weight, by simp [hh.value_zero],
      fun p _ q _ hpq => hh.monotoneOn_value (mem_Iic.2 (min_le_right _ _))
        (mem_Iic.2 (min_le_right _ _)) (min_le_min_right k hpq)⟩
  have hmid : ∀ {h h' : ℕ → ℝ}, IsStepPath k ζ h → IsStepPath k ζ h' →
      IsStepPath k ζ fun p => (h p + h' p) / 2 := fun {h h'} hh hh' => by
    have := hh.segment hh' (a := 1 / 2) ⟨by norm_num, by norm_num⟩
    convert this using 2 with p
    ring
  have hb : ∀ p, |h (Min.min p k) - h' (Min.min p k)| ≤ h k + h' k := fun p => by
    have hp := min_le_right p k
    have h1 := hh.value_le_last hp
    have h2 := hh'.value_le_last hp
    have h3 := hh.value_nonneg hp
    have h4 := hh'.value_nonneg hp
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have hcont : ContinuousOn (fun h => -L h) {h | IsStepPath k ζ h ∧ 2 * h k ≤ K} :=
    ContinuousOn.neg (H.continuousOn.mono fun h (hh : IsStepPath k ζ h ∧ 2 * h k ≤ K) =>
      ⟨hh.1, by linarith [hh.1.value_nonneg le_rfl, hh.2]⟩)
  have key := two_mul_midpoint_le_of_translationSubmodular (F := fun h => -L h)
    (C := {h | IsStepPath k ζ h ∧ 2 * h k ≤ K})
    hcont (fun P hP Q hQ a ha => by
      obtain ⟨h1, h2, h3⟩ := H.add_le_add_translate hP.1 hQ.1 hP.2 hQ.2 ha
      refine ⟨⟨h1, ?_⟩, ⟨h2, ?_⟩, by linarith⟩
      · beta_reduce
        rcases max_choice (P k - a) (Q k) with h | h <;> rw [h] <;> linarith [hP.2, hQ.2]
      · linarith [min_le_left (P k) (Q k + a), hP.2])
    ⟨htr hh, by simpa using hK⟩ ⟨htr hh', by simpa using hK'⟩
    ⟨hmid (htr hh) (htr hh'), by simp only [min_self]; linarith⟩ hb
    (add_nonneg (hh.value_nonneg le_rfl) (hh'.value_nonneg le_rfl))
  have e : ∀ {h : ℕ → ℝ}, IsStepPath k ζ h → h k ≤ K → L (fun p => h (Min.min p k)) = L h :=
    fun {h} hh hK => H.congr (htr hh) hh (by simpa using hK) fun p hp => by rw [min_eq_left hp]
  have h0 := hh.value_nonneg le_rfl
  have h0' := hh'.value_nonneg le_rfl
  have e' := e (hmid hh hh') (by linarith)
  beta_reduce at key e'
  rw [e hh (by linarith), e hh' (by linarith), e'] at key
  linarith

/-- **The supporting inequality:** for two step paths `h` and `h'` with the same partition,
`L h' ≤ L h - ½ ∑ p < k, (ζ (p + 1) - ζ p) (h' (p + 1) - h (p + 1)) ρ h (p + 1)`. -/
theorem le_sub_sum (H : IsOrderedStepPathVariation k ζ K L ρ) (hh : IsStepPath k ζ h)
    (hh' : IsStepPath k ζ h') (hK : 2 * h k ≤ K) (hK' : 2 * h' k ≤ K) : L h' ≤ L h -
      (∑ p ∈ Finset.range k, (ζ (p + 1) - ζ p) * (h' (p + 1) - h (p + 1)) * ρ h (p + 1)) / 2 := by
  have h0 := hh.value_nonneg le_rfl
  have h0' := hh'.value_nonneg le_rfl
  have hd := (H.hasDerivWithinAt_segment hh hh' (by linarith) (by linarith) 0
    (left_mem_Icc.2 zero_le_one)).fun_neg
  have := hasDerivWithinAt_le_sub_of_two_mul_midpoint_le hd fun a ha => by
    have hl := segment_last_le (k := k) (h := h) (h' := h') (K := K / 2) (by linarith)
      (by linarith) ha
    have := H.add_le_two_mul_midpoint hh (hh.segment hh' ha) hK (by linarith)
    have e : (fun p => (h p + (h p + a * (h' p - h p))) / 2) =
        fun p => h p + a / 2 * (h' p - h p) := funext fun p => by ring
    rw [e] at this
    simp only [zero_mul, add_zero]
    linarith
  simp only [zero_mul, add_zero, one_mul, add_sub_cancel] at this
  linarith

/-- **The functional is concave along the segment between two step paths** with the same
partition. -/
theorem concave_segment (H : IsOrderedStepPathVariation k ζ K L ρ) (hh : IsStepPath k ζ h)
    (hh' : IsStepPath k ζ h') (hK : 2 * h k ≤ K) (hK' : 2 * h' k ≤ K) {a : ℝ}
    (ha : a ∈ Icc (0 : ℝ) 1) :
    (1 - a) * L h + a * L h' ≤ L fun p => h p + a * (h' p - h p) := by
  have hs := hh.segment hh' ha
  have hl := segment_last_le (k := k) (h := h) (h' := h') (K := K / 2) (by linarith)
    (by linarith) ha
  have hsK : 2 * (h k + a * (h' k - h k)) ≤ K := by linarith
  have h1 := mul_le_mul_of_nonneg_left (H.le_sub_sum hs hh hsK hK) (sub_nonneg.2 ha.2)
  have h2 := mul_le_mul_of_nonneg_left (H.le_sub_sum hs hh' hsK hK') ha.1
  have h3 : (1 - a) * (∑ p ∈ Finset.range k, (ζ (p + 1) - ζ p) *
        (h (p + 1) - (h (p + 1) + a * (h' (p + 1) - h (p + 1)))) *
          ρ (fun p => h p + a * (h' p - h p)) (p + 1)) +
      a * ∑ p ∈ Finset.range k, (ζ (p + 1) - ζ p) *
        (h' (p + 1) - (h (p + 1) + a * (h' (p + 1) - h (p + 1)))) *
          ρ (fun p => h p + a * (h' p - h p)) (p + 1) = 0 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun p _ => by ring
  linarith

/-! ### Strong concavity -/

/-- **A quadratic term.** If the coefficients grow at least by `κ a` when all the values increase by
`a`, then the assumptions still hold after the term `κ/4 ∑ p < k, (ζ (p + 1) - ζ p) h (p + 1) ^ 2`
is added to the functional. -/
theorem add_sum_sq (H : IsOrderedStepPathVariation k ζ K L ρ)
    (hκ : ∀ {h h' : ℕ → ℝ}, IsStepPath k ζ h → IsStepPath k ζ h' → h' k ≤ K → ∀ {a : ℝ}, 0 ≤ a →
      (∀ i < k, h' (i + 1) = h (i + 1) + a) → ∀ p < k, ρ h (p + 1) + κ * a ≤ ρ h' (p + 1)) :
    IsOrderedStepPathVariation k ζ K
      (fun h => L h + κ / 4 * ∑ p ∈ Finset.range k, (ζ (p + 1) - ζ p) * h (p + 1) ^ 2)
      fun h p => ρ h p - κ * h p where
  hasDerivWithinAt_segment {h h'} hh hh' hK hK' a ha := by
    have h1 (p : ℕ) : HasDerivAt (fun a : ℝ =>
        (ζ (p + 1) - ζ p) * (h (p + 1) + a * (h' (p + 1) - h (p + 1))) ^ 2)
        ((ζ (p + 1) - ζ p) * (2 * (h (p + 1) + a * (h' (p + 1) - h (p + 1))) *
          (h' (p + 1) - h (p + 1)))) a := by
      have := ((((hasDerivAt_id a).mul_const (h' (p + 1) - h (p + 1))).const_add
        (h (p + 1))).fun_pow 2).const_mul (ζ (p + 1) - ζ p)
      simpa using this
    refine ((H.hasDerivWithinAt_segment hh hh' hK hK' a ha).fun_add
      ((HasDerivAt.fun_sum fun p _ => h1 p).const_mul (κ / 4)).hasDerivWithinAt).congr_deriv ?_
    rw [neg_div, neg_div, ← sub_eq_neg_add, sub_eq_iff_eq_add]
    rw [← sub_eq_neg_add, eq_sub_iff_add_eq]
    simp only [Finset.mul_sum, Finset.sum_div, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun p _ => by ring
  exists_bound := by
    obtain ⟨C, hC⟩ := H.exists_bound
    refine ⟨C + |κ| * K, fun h hh hK p hp => (abs_sub _ _).trans (add_le_add (hC h hh hK p hp) ?_)⟩
    rw [abs_mul, abs_of_nonneg (hh.value_nonneg hp)]
    exact mul_le_mul_of_nonneg_left ((hh.value_le_last hp).trans hK) (abs_nonneg κ)
  le_of_eq_off hh hh' hK _ _ hj heq hle hp := by
    rw [heq _ hp.ne]
    exact sub_le_sub_right (H.le_of_eq_off hh hh' hK hj heq hle hp) _
  le_of_add_const hh hh' hK a ha heq p hp := by
    rw [heq p hp]
    linarith [hκ hh hh' hK ha heq p hp]

/-- **The supporting inequality with a quadratic term.** If the coefficients grow at least by `κ a`
when all the values increase by `a`, then the functional lies below its first-order expansion at
`h` by at least `κ/4 ∑ p < k, (ζ (p + 1) - ζ p) (h' (p + 1) - h (p + 1)) ^ 2`. -/
theorem le_sub_sum_sub_sum_sq (H : IsOrderedStepPathVariation k ζ K L ρ)
    (hκ : ∀ {h h' : ℕ → ℝ}, IsStepPath k ζ h → IsStepPath k ζ h' → h' k ≤ K → ∀ {a : ℝ}, 0 ≤ a →
      (∀ i < k, h' (i + 1) = h (i + 1) + a) → ∀ p < k, ρ h (p + 1) + κ * a ≤ ρ h' (p + 1))
    (hh : IsStepPath k ζ h) (hh' : IsStepPath k ζ h') (hK : 2 * h k ≤ K) (hK' : 2 * h' k ≤ K) :
    L h' ≤ L h -
      (∑ p ∈ Finset.range k, (ζ (p + 1) - ζ p) * (h' (p + 1) - h (p + 1)) * ρ h (p + 1)) / 2 -
        κ / 4 * ∑ p ∈ Finset.range k, (ζ (p + 1) - ζ p) * (h' (p + 1) - h (p + 1)) ^ 2 := by
  have h1 := (H.add_sum_sq hκ).le_sub_sum hh hh' hK hK'
  have h2 : (∑ p ∈ Finset.range k, (ζ (p + 1) - ζ p) * (h' (p + 1) - h (p + 1)) *
        (ρ h (p + 1) - κ * h (p + 1))) / 2 =
      (∑ p ∈ Finset.range k, (ζ (p + 1) - ζ p) * (h' (p + 1) - h (p + 1)) * ρ h (p + 1)) / 2 +
        κ / 4 * (∑ p ∈ Finset.range k, (ζ (p + 1) - ζ p) * (h' (p + 1) - h (p + 1)) ^ 2 +
          ∑ p ∈ Finset.range k, (ζ (p + 1) - ζ p) * h (p + 1) ^ 2 -
            ∑ p ∈ Finset.range k, (ζ (p + 1) - ζ p) * h' (p + 1) ^ 2) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    simp only [Finset.mul_sum, Finset.sum_div, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun p _ => by ring
  linarith

end IsOrderedStepPathVariation

end SpinGlasses
