/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.TeacherUpperTailsFormula
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.ChangeOfVariables
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.CorrelatedAbsoluteValues
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.TeacherShellActivation
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.TeacherParisiFormula
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.TeacherOverlapSlice
import Mathlib.Algebra.Order.Floor.Semifield
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# The conditions at the overlaps `1` and `-1` in the Parisi formula with a teacher

The theorem `tendsto_integral_abs_freeEnergy_sub_of_le` gives the limit of the free energy per spin
of a perceptron with a teacher as the largest of three numbers: the supremum of the variational
value `teacherParisiValue ν f α s` over the overlaps `s ∈ (-1, 1)`, and the values
`α 𝔼 f θ z (± z) - log 2` of the two configurations `± τ`. It assumes that `f θ z` is continuous at
`± z`. This file gives two examples:

* The last two numbers cannot be left out. They can be larger than the supremum, by as much as we
  like.
* The continuity at `± z` cannot be left out. Without it the free energy per spin can be larger than
  all three numbers, by as much as we like, with a probability that tends to one along a sequence of
  values of `N`.

Both examples are functions `shellActivation`. Let `d = ||y| - |z||` be the distance between the
absolute values of the fields of the student and of the teacher. A pattern has the type `j ∈ ℕ` with
a probability of the order `w j = δ j ^ 10`. Its energy is `-C / w j` if `r j ≤ d ≤ u j`, it is `-L`
if `d = 0`, and it is zero otherwise. Here `r j` is a multiple of `δ (j + 1) ^ 4`, `u j` is a
multiple of `δ j`, and the numbers `δ j` decrease very fast to zero.

At an overlap `s` with `δ (j + 1) ^ 4 < √(1 - s ^ 2) ≤ δ j ^ 4` nearly all patterns of type `j` have
the energy `-C / w j`. This makes the variational value small. For `L = 0` the configurations `± τ`
have the energy zero, which is the first example. For `L > 0` they have a low energy, and `f` is not
continuous at `± z`. But for `N` near `δ (j + 1) ^ (-9)` there is a much better configuration:
change one spin of `τ`. Its distances `d` are of the order `N ^ (-1/2)`, which is much smaller than
`r j`, and they are not zero. No pattern has a type larger than `j`, with a probability close to
one. So the energy of this configuration is zero.

## Main results

* `SpinGlasses.exists_teacherParisiValue_le_and_tendsto_freeEnergy`: the first example.
* `SpinGlasses.exists_teacherParisiValue_le_and_tendsto_measureReal_freeEnergy`: the second example.
* `SpinGlasses.exists_not_tendsto_integral_abs_freeEnergy_sub`: the Parisi formula with a teacher is
  false without the continuity at `± z`.

## References

* No source is known for these examples.
-/

public section

open MeasureTheory ProbabilityTheory Filter Function Set Topology
open scoped Matrix NNReal ENNReal

namespace SpinGlasses

open scoped IsingPerturbation

variable {δ : ℕ → ℝ} {C L s t α : ℝ} {j : ℕ}

/-- The activation function `f` at the overlap `s` with the teacher. The type is the pair `(θ, z)`
of the type of the pattern and the field of the teacher. -/
local notation "atOverlap[" f ", " s "]" => fun (θ : ℕ × ℝ) (y : ℝ) =>
  f (Prod.fst θ) (Prod.snd θ) (s * Prod.snd θ + √(1 - s ^ 2) * y)

/-- The law of the type, the field of the teacher and an independent standard Gaussian variable. -/
local notation "teacherLaw[" ν "]" =>
  Measure.prod (Measure.prod ν (gaussianReal 0 1)) (gaussianReal 0 1)

/-- The shell activation of the examples: the energy `-C / δ j ^ 10` on the shell with the radii
`exp (-C) δ (j + 1) ^ 4 / 2` and `(1 + √(2 C)) δ j`. -/
local notation "shells[" C ", " δ ", " L "]" => shellActivation (fun j => C / δ j ^ 10)
  (fun j => Real.exp (-C) * δ (j + 1) ^ 4 / 2) (fun j => (1 + √(2 * C)) * δ j) L

/-! ### The scales -/

/-- The conditions on the scales `δ j` of the examples: they start at `1` and are positive, each is
at most half of the one before, and `δ (j + 1) ^ 4 ≤ w exp (-C / w)` for `w = δ j ^ 10`. -/
private structure IsShellScale (C : ℝ) (δ : ℕ → ℝ) : Prop where
  zero : δ 0 = 1
  pos (j : ℕ) : 0 < δ j
  succ_le (j : ℕ) : δ (j + 1) ≤ δ j / 2
  pow_succ_le (j : ℕ) : δ (j + 1) ^ 4 ≤ δ j ^ 10 * Real.exp (-(C / δ j ^ 10))

private theorem exists_isShellScale (hC : 0 ≤ C) : ∃ δ, IsShellScale C δ := by
  let g (x : ℝ) : ℝ := x ^ 10 * Real.exp (-(C / x ^ 10)) / 2
  have hg {x : ℝ} (h0 : 0 < x) (h1 : x ≤ 1) : 0 < g x ∧ g x ≤ x / 2 ∧ g x ≤ 1 := by
    have h2 : x ^ 10 * Real.exp (-(C / x ^ 10)) ≤ x :=
      (mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.2
        (neg_nonpos.2 (by positivity)))).trans (pow_le_of_le_one h0.le h1 (by norm_num))
    exact ⟨by positivity, div_le_div_of_nonneg_right h2 zero_le_two, by simp only [g]; linarith⟩
  let δ : ℕ → ℝ := fun j => g^[j] 1
  have hs (j : ℕ) : δ (j + 1) = g (δ j) := iterate_succ_apply' g j 1
  have h (j : ℕ) : 0 < δ j ∧ δ j ≤ 1 := by
    induction j with
    | zero => exact ⟨one_pos, le_rfl⟩
    | succ j ih =>
      rw [hs]
      exact ⟨(hg ih.1 ih.2).1, (hg ih.1 ih.2).2.2⟩
  refine ⟨δ, rfl, fun j => (h j).1, fun j => ?_, fun j => ?_⟩
  · rw [hs]
    exact (hg (h j).1 (h j).2).2.1
  · refine (pow_le_of_le_one (h (j + 1)).1.le (h (j + 1)).2 (by norm_num)).trans ?_
    rw [hs]
    exact half_le_self (mul_nonneg (pow_nonneg (h j).1.le _) (Real.exp_pos _).le)

namespace IsShellScale

private theorem add_le (h : IsShellScale C δ) (j k : ℕ) : δ (j + k) ≤ δ j * (1 / 2) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    refine (h.succ_le (j + k)).trans ?_
    rw [pow_succ]
    linarith

private theorem antitone (h : IsShellScale C δ) : Antitone δ :=
  antitone_nat_of_succ_le fun j => (h.succ_le j).trans (half_le_self (h.pos j).le)

private theorem le_half_pow (h : IsShellScale C δ) (j : ℕ) : δ j ≤ (1 / 2) ^ j := by
  simpa [h.zero] using h.add_le 0 j

private theorem le_one (h : IsShellScale C δ) (j : ℕ) : δ j ≤ 1 :=
  (h.antitone (Nat.zero_le j)).trans_eq h.zero

private theorem tendsto_zero (h : IsShellScale C δ) : Tendsto δ atTop (𝓝 0) :=
  squeeze_zero (fun j => (h.pos j).le) h.le_half_pow
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))

private theorem summable (h : IsShellScale C δ) : Summable δ :=
  summable_geometric_two.of_nonneg_of_le (fun j => (h.pos j).le) h.le_half_pow

/-- Every number in `(0, 1]` is between two consecutive scales, to the fourth power. -/
private theorem exists_pow_lt_le (h : IsShellScale C δ) {x : ℝ} (h0 : 0 < x) (h1 : x ≤ 1) :
    ∃ j, δ (j + 1) ^ 4 < x ∧ x ≤ δ j ^ 4 := by
  by_contra! hn
  have hle (j : ℕ) : x ≤ δ j ^ 4 := by
    induction j with
    | zero => simpa [h.zero] using h1
    | succ j ih => exact not_lt.1 fun h2 => (hn j h2).not_ge ih
  exact h0.not_ge (ge_of_tendsto' (by simpa using h.tendsto_zero.pow 4) hle)

/-- A law of the types with probabilities of the order `δ j ^ 10`. -/
private theorem exists_typeLaw (h : IsShellScale C δ) : ∃ ν : Measure ℕ, IsProbabilityMeasure ν ∧
    ∀ j, δ j ^ 10 / 2 ≤ ν.real {j} ∧ ν.real {j} ≤ δ j ^ 10 := by
  have h0 (j : ℕ) : 0 ≤ δ j ^ 10 := pow_nonneg (h.pos j).le _
  have hle (j : ℕ) : δ j ^ 10 ≤ (1 / 2) ^ j :=
    (pow_le_of_le_one (h.pos j).le (h.le_one j) (by norm_num)).trans (h.le_half_pow j)
  have hsum : Summable fun j => δ j ^ 10 := summable_geometric_two.of_nonneg_of_le h0 hle
  set S := ∑' j, δ j ^ 10
  have hS1 : 1 ≤ S := by simpa [h.zero] using hsum.le_tsum 0 fun j _ => h0 j
  have hS2 : S ≤ 2 := (hsum.tsum_le_tsum hle summable_geometric_two).trans_eq tsum_geometric_two
  have hS0 : 0 < S := one_pos.trans_le hS1
  have hw (j : ℕ) : 0 ≤ δ j ^ 10 / S := div_nonneg (h0 j) hS0.le
  refine ⟨Measure.sum fun j => ENNReal.ofReal (δ j ^ 10 / S) • Measure.dirac j,
    HasSum.isProbabilityMeasure_sum_dirac hw (by
      rw [← div_self hS0.ne']
      exact hsum.hasSum.div_const S), fun j => ?_⟩
  rw [measureReal_def, Measure.sum_smul_dirac_singleton, ENNReal.toReal_ofReal (hw j)]
  exact ⟨div_le_div_of_nonneg_left (h0 j) hS0 hS2, div_le_self (h0 j) hS1⟩

/-- The probability of a type larger than `j`. -/
private theorem measureReal_Ioi_le (h : IsShellScale C δ) {ν : Measure ℕ} [IsProbabilityMeasure ν]
    (hν : ∀ j, ν.real {j} ≤ δ j ^ 10) (j : ℕ) : ν.real (Ioi j) ≤ 2 * δ (j + 1) ^ 10 := by
  have h0 := pow_nonneg (h.pos (j + 1)).le 10
  have hsub : Ioi j ⊆ ⋃ k, {j + 1 + k} := fun i hi =>
    mem_iUnion.2 ⟨i - (j + 1), (Nat.add_sub_cancel' (Nat.succ_le_of_lt hi)).symm⟩
  have hle (k : ℕ) : ν {j + 1 + k} ≤ ENNReal.ofReal (δ (j + 1) ^ 10 * (1 / 2) ^ k) := by
    rw [← ofReal_measureReal]
    refine ENNReal.ofReal_le_ofReal ((hν _).trans ?_)
    refine (pow_le_pow_left₀ (h.pos _).le (h.add_le (j + 1) k) 10).trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left
      (pow_le_of_le_one (by positivity) (pow_le_one₀ (by norm_num) (by norm_num)) (by norm_num)) h0
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
  calc ν (Ioi j) ≤ ∑' k, ν {j + 1 + k} := (measure_mono hsub).trans (measure_iUnion_le _)
    _ ≤ ∑' k, ENNReal.ofReal (δ (j + 1) ^ 10 * (1 / 2) ^ k) := tsum_le_tsum hle
    _ = ENNReal.ofReal (2 * δ (j + 1) ^ 10) := by
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity)
          (summable_geometric_two.mul_left _), tsum_mul_left, tsum_geometric_two, mul_comm]

/-! ### The variational value -/

private theorem integrable_shells (h : IsShellScale C δ) (hC : 0 ≤ C) {ν : Measure ℕ}
    [IsProbabilityMeasure ν] (hν : ∀ j, ν.real {j} ≤ δ j ^ 10) (L : ℝ) :
    ∀ s ∈ Icc (-1 : ℝ) 1, Integrable (uncurry atOverlap[shells[C, δ, L], s]) teacherLaw[ν] := by
  have hδ := h.pos
  refine fun s hs => integrable_shellActivation (fun j => by have := hδ j; positivity)
    (fun j => by have := hδ (j + 1); positivity) (fun j => by have := hδ j; positivity) ?_ hs
  refine (h.summable.mul_left (C * (1 + √(2 * C)))).of_nonneg_of_le (fun j => ?_) fun j => ?_
  · have := hδ j
    positivity
  · have h0 := hδ j
    calc _ ≤ δ j ^ 10 * (C / δ j ^ 10) * ((1 + √(2 * C)) * δ j) := by
          gcongr
          exact hν j
      _ = C * (1 + √(2 * C)) * δ j := by field_simp

/-- **The type and the temperature for an overlap.** Write `x = √(1 - s ^ 2)`. For `x ∈ (0, 1]`
there are a type `j` and an inverse temperature `t` (the larger of `δ j ^ 10` and `x`) such that the
shell `j` satisfies the conditions of `teacherParisiValue_shellActivation_le`. -/
private theorem exists_type_temperature (h : IsShellScale C δ) (hC : 0 ≤ C) {x : ℝ} (hx : 0 < x)
    (hx1 : x ≤ 1) : ∃ j t, δ j ^ 10 ≤ t ∧ x ≤ t ∧ t ≤ 1 ∧
      Real.exp (-C) * δ (j + 1) ^ 4 / 2 / x ≤ Real.exp (-(t * (C / δ j ^ 10))) / 2 ∧
      x ^ 2 + x * √(2 * (t * (C / δ j ^ 10))) ≤ (1 + √(2 * C)) * δ j := by
  obtain ⟨j, hj1, hj2⟩ := h.exists_pow_lt_le hx hx1
  have hd := h.pos j
  have hd1 := h.le_one j
  set w := δ j ^ 10 with hw
  have hw0 : 0 < w := pow_pos hd _
  have htd : max w x ≤ δ j ^ 4 := max_le (pow_le_pow_of_le_one hd.le hd1 (by norm_num)) hj2
  have ht0 : 0 < max w x := hw0.trans_le (le_max_left _ _)
  refine ⟨j, max w x, le_max_left _ _, le_max_right _ _, htd.trans (pow_le_one₀ hd.le hd1), ?_, ?_⟩
  · rw [div_right_comm]
    refine div_le_div_of_nonneg_right ((div_le_iff₀ hx).2 ?_) zero_le_two
    rcases le_total x w with hxw | hxw
    · rw [max_eq_left hxw, mul_div_cancel₀ _ hw0.ne']
      gcongr
    · rw [max_eq_right hxw]
      have h1 : x * (C / w) ≤ C / w := mul_le_of_le_one_left (by positivity) hx1
      calc _ ≤ 1 * (w * Real.exp (-(C / w))) := mul_le_mul
            (Real.exp_le_one_iff.2 (neg_nonpos.2 hC)) (h.pow_succ_le j)
              (pow_nonneg (h.pos _).le _) zero_le_one
        _ ≤ Real.exp (-(x * (C / w))) * x := by
          rw [one_mul, mul_comm]
          gcongr
  · have h1 : x * √(2 * (max w x * (C / w))) ≤ √(2 * C) * δ j := by
      refine le_of_sq_le_sq ?_ (by positivity)
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
      calc x ^ 2 * (2 * (max w x * (C / w))) ≤ (δ j ^ 4) ^ 2 * (2 * (δ j ^ 4 * (C / w))) := by
            gcongr
        _ = 2 * C * δ j ^ 2 := by
          rw [hw]
          field_simp
    have h2 : x ^ 2 ≤ δ j := calc
      x ^ 2 ≤ (δ j ^ 4) ^ 2 := by gcongr
      _ = δ j ^ 8 := by ring
      _ ≤ δ j := pow_le_of_le_one hd.le hd1 (by norm_num)
    linarith

/-- **The variational value of the examples** is at most
`α (log 4 - C) ℙ(|z| ≤ 1) / 2 + 1 - log 2` at every overlap in `(-1, 1)`. -/
private theorem teacherParisiValue_shells_le (h : IsShellScale C δ) (hC : Real.log 4 ≤ C)
    {ν : Measure ℕ} [IsProbabilityMeasure ν]
    (hν : ∀ j, δ j ^ 10 / 2 ≤ ν.real {j} ∧ ν.real {j} ≤ δ j ^ 10) (hL : 0 ≤ L) (hα : 0 < α)
    (hs : s ∈ Ioo (-1) 1) :
    teacherParisiValue ν shells[C, δ, L] α s ≤
      α * ((gaussianReal 0 1).real (Icc (-1) 1) * ((Real.log 4 - C) / 2)) + 1 - Real.log 2 := by
  have h4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have hC0 := h4.trans hC
  have hx0 : 0 < 1 - s ^ 2 := sub_pos.2 ((sq_lt_one_iff_abs_lt_one s).2 (abs_lt.2 hs))
  have hx := Real.sqrt_pos.2 hx0
  obtain ⟨j, t, hwt, hxt, ht1, hr, hu⟩ := h.exists_type_temperature hC0 hx
    (Real.sqrt_le_one.2 (sub_le_self 1 (sq_nonneg s)))
  rw [Real.sq_sqrt hx0.le] at hu
  have hd := h.pos j
  have hw0 : 0 < δ j ^ 10 := pow_pos hd _
  have ht0 : 0 < t := hx.trans_le hxt
  have htC : C ≤ t * (C / δ j ^ 10) := by
    rw [mul_div_assoc', le_div_iff₀ hw0, mul_comm]
    exact mul_le_mul_of_nonneg_right hwt hC0
  refine (teacherParisiValue_shellActivation_le (fun j => by have := h.pos j; positivity) hL
    (by have := h.pos (j + 1); positivity) (h.integrable_shells hC0 (fun j => (hν j).2) L) hα hs
      hxt ht1 hr hu).trans ?_
  have h5 : ν.real {j} * (Real.log 4 - t * (C / δ j ^ 10)) / t ≤ (Real.log 4 - C) / 2 := calc
    _ ≤ δ j ^ 10 / 2 * (Real.log 4 - t * (C / δ j ^ 10)) / t :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonpos_right (hν j).1 (by linarith)) ht0.le
    _ = (δ j ^ 10 / t * Real.log 4 - C) / 2 := by field_simp
    _ ≤ _ := by linarith [mul_le_of_le_one_left h4 ((div_le_one ht0).2 hwt)]
  have h6 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h5
    (measureReal_nonneg (μ := gaussianReal 0 1) (s := Icc (-1) 1))) hα.le
  calc _ = α * ((gaussianReal 0 1).real (Icc (-1) 1) *
        (ν.real {j} * (Real.log 4 - t * (C / δ j ^ 10)) / t)) + 1 - Real.log 2 := by ring
    _ ≤ _ := by linarith

end IsShellScale

/-- **The examples with a small variational value.** For every `α > 0` and `K` there are scales and
a law of the types such that the variational value is at most `-K - log 2` at every overlap in
`(-1, 1)`, for all `L ≥ 0`. -/
private theorem exists_shells_teacherParisiValue_le (hα : 0 < α) (K : ℝ) :
    ∃ (C : ℝ) (δ : ℕ → ℝ) (ν : Measure ℕ), 0 ≤ C ∧ IsShellScale C δ ∧ IsProbabilityMeasure ν ∧
      (∀ j, ν.real {j} ≤ δ j ^ 10) ∧ ∀ L ≥ 0, ∀ s ∈ Ioo (-1 : ℝ) 1,
        teacherParisiValue ν shells[C, δ, L] α s ≤ -K - Real.log 2 := by
  have h4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have hq : 0 < (gaussianReal 0 1).real (Icc (-1) 1) :=
    ENNReal.toReal_pos (Measure.measure_pos_of_nonempty_interior _
      (by rw [interior_Icc, nonempty_Ioo]; norm_num)).ne' (measure_ne_top _ _)
  set q := (gaussianReal 0 1).real (Icc (-1) 1)
  set C := Real.log 4 + 2 * (|K| + 1) / (α * q) with hC
  have hC4 : Real.log 4 ≤ C := le_add_of_nonneg_right (by positivity)
  obtain ⟨δ, h⟩ := exists_isShellScale (h4.trans hC4)
  obtain ⟨ν, hν0, hν⟩ := h.exists_typeLaw
  refine ⟨C, δ, ν, h4.trans hC4, h, hν0, fun j => (hν j).2, fun L hL s hs => ?_⟩
  refine (h.teacherParisiValue_shells_le hC4 hν hL hα hs).trans ?_
  have h1 : α * (q * ((Real.log 4 - C) / 2)) = -(|K| + 1) := by
    rw [hC]
    field_simp
    ring
  linarith [le_abs_self K]

/-- **The values at the overlaps `± 1` are needed.** For every load `α > 0` and every number `K`
there are a law `ν` of the types and an activation function `f ≤ 0` with these properties:

* `f` is integrable at every overlap in `[-1, 1]`, and `f j z` is continuous at `z` and at `-z`;
* the variational value `teacherParisiValue ν f α s` is at most `-K - log 2` for every overlap
  `s ∈ (-1, 1)`;
* if `M N / N → α`, then the free energy per spin converges to `-log 2` in `L¹`.

So the limit in `tendsto_integral_abs_freeEnergy_sub_of_le` is not the supremum over the overlaps in
`(-1, 1)`: only the two configurations `± τ` contribute. -/
theorem exists_teacherParisiValue_le_and_tendsto_freeEnergy (hα : 0 < α) (K : ℝ) :
    ∃ (ν : Measure ℕ) (f : ℕ → ℝ → ℝ → ℝ), IsProbabilityMeasure ν ∧
      Measurable (fun x : ℕ × ℝ × ℝ => f x.1 x.2.1 x.2.2) ∧ (∀ j z y, f j z y ≤ 0) ∧
      (∀ s ∈ Icc (-1 : ℝ) 1, Integrable (uncurry atOverlap[f, s]) teacherLaw[ν]) ∧
      (∀ j z, ContinuousAt (f j z) z ∧ ContinuousAt (f j z) (-z)) ∧
      (∀ s ∈ Ioo (-1 : ℝ) 1, teacherParisiValue ν f α s ≤ -K - Real.log 2) ∧
      ∀ M : ℕ → ℕ, Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α) → ∀ τ : ∀ N, Fin N → ℤˣ,
        Tendsto (fun N : ℕ => ∫ x, |(N : ℝ)⁻¹ * isingPatternFreeEnergy teacherEnergy[N, f, τ N] x -
          -Real.log 2| ∂Measure.pi fun _ : Fin (M N) => typedPatternLaw[ν, N]) atTop (𝓝 0) := by
  obtain ⟨C, δ, ν, hC, h, hν0, hν, hP⟩ := exists_shells_teacherParisiValue_le hα |K|
  have hr (j : ℕ) : 0 < Real.exp (-C) * δ (j + 1) ^ 4 / 2 := by have := h.pos (j + 1); positivity
  have hm := measurable_shellActivation (fun j => C / δ j ^ 10)
    (fun j => Real.exp (-C) * δ (j + 1) ^ 4 / 2) (fun j => (1 + √(2 * C)) * δ j) 0
  have h0 (j : ℕ) (z y : ℝ) : shells[C, δ, 0] j z y ≤ 0 :=
    shellActivation_nonpos (by have := h.pos j; positivity) le_rfl z y
  have hi := h.integrable_shells hC hν 0
  have hc (j : ℕ) (z : ℝ) :
      ContinuousAt (shells[C, δ, 0] j z) z ∧ ContinuousAt (shells[C, δ, 0] j z) (-z) :=
    ⟨continuousAt_const.congr (shellActivation_zero_eventuallyEq (hr j) rfl).symm,
      continuousAt_const.congr (shellActivation_zero_eventuallyEq (hr j) (abs_neg z)).symm⟩
  refine ⟨ν, shells[C, δ, 0], hν0, hm, h0, hi, hc, fun s hs =>
    (hP 0 le_rfl s hs).trans (by linarith [le_abs_self K]), fun M hM τ => ?_⟩
  have h1 (j : ℕ) (z : ℝ) : shells[C, δ, 0] j z z = -0 := shellActivation_of_abs_eq (hr j) rfl
  have h2 (j : ℕ) (z : ℝ) : shells[C, δ, 0] j z (-z) = -0 :=
    shellActivation_of_abs_eq (hr j) (abs_neg z)
  have hsup : ⨆ s : Ioo (-1 : ℝ) 1, teacherParisiValue ν shells[C, δ, 0] α s ≤ -Real.log 2 := by
    have : Nonempty (Ioo (-1 : ℝ) 1) := ⟨0, by norm_num⟩
    exact ciSup_le fun s => (hP 0 le_rfl s s.property).trans (by linarith [abs_nonneg K])
  have h3 := tendsto_integral_abs_freeEnergy_sub_of_le (a := 0) hm measurable_zero
    (integrable_zero _ _ _) h0 hi (ae_of_all _ fun θ => hc _ _) hα hM τ
  simp only [h1, h2, neg_zero, integral_zero, mul_zero, zero_sub, max_self,
    max_eq_right hsup] at h3
  exact h3

/-! ### One changed spin -/

/-- **The energy of one pattern at an overlap very close to `1` is probably zero.** It is not zero
only if the type is larger than `j`, or if the distance is at least the inner radius of the shell
`j`, or if the distance is zero. -/
private theorem IsShellScale.measureReal_shells_ne_zero_le (h : IsShellScale C δ) {ν : Measure ℕ}
    [IsProbabilityMeasure ν] (hν : ∀ j, ν.real {j} ≤ δ j ^ 10) (hs : s ^ 2 < 1) (ht : 0 ≤ t)
    (hst : 2 * √(1 - s ^ 2) * t ≤ Real.exp (-C) * δ (j + 1) ^ 4 / 2) :
    teacherLaw[ν].real {y | shells[C, δ, L] y.1.1 y.1.2 (s * y.1.2 + √(1 - s ^ 2) * y.2) ∈
      ({0} : Set ℝ)ᶜ} ≤ 2 * δ (j + 1) ^ 10 + 4 * Real.exp (-t ^ 2 / 2) := by
  set ρ := Real.exp (-C) * δ (j + 1) ^ 4 / 2 with hρ
  have hρ0 : 0 < ρ := by have := h.pos (j + 1); positivity
  have hs1 : |s| ≤ 1 := (sq_le_one_iff_abs_le_one s).1 hs.le
  have hst' : (1 - |s| + |√(1 - s ^ 2)|) * t ≤ ρ := by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ ht) hst
    have h1 : 1 - |s| ≤ √(1 - s ^ 2) := Real.le_sqrt_of_sq_le (by
      nlinarith only [abs_nonneg s, hs1, sq_abs s])
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    linarith
  -- the type, and the pair of the field of the teacher and the independent variable
  have hT1 : MeasurePreserving (fun y : (ℕ × ℝ) × ℝ => y.1.1) teacherLaw[ν] ν :=
    measurePreserving_fst.comp measurePreserving_fst
  have hT2 : MeasurePreserving (fun y : (ℕ × ℝ) × ℝ => (y.1.2, y.2)) teacherLaw[ν]
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) :=
    (measurePreserving_snd (μ := ν)).prod (.id _)
  set B : Set (ℝ × ℝ) := {x | ρ ≤ |(|s * x.1 + √(1 - s ^ 2) * x.2| - |x.1|)|}
  have hB : MeasurableSet B := measurableSet_le (by fun_prop) (by fun_prop)
  have hsub : {y : (ℕ × ℝ) × ℝ | shells[C, δ, L] y.1.1 y.1.2 (s * y.1.2 + √(1 - s ^ 2) * y.2) ∈
      ({0} : Set ℝ)ᶜ} ≤ᵐ[teacherLaw[ν]] ((fun y : (ℕ × ℝ) × ℝ => y.1.1) ⁻¹' Ioi j ∪
        (fun y : (ℕ × ℝ) × ℝ => (y.1.2, y.2)) ⁻¹' B : Set ((ℕ × ℝ) × ℝ)) := by
    filter_upwards [hT2.quasiMeasurePreserving.ae (ae_abs_mul_add_mul_ne_abs _ s
      (Real.sqrt_pos.2 (sub_pos.2 hs)).ne')] with y hy hne
    by_contra hn
    simp only [mem_union, mem_preimage, mem_Ioi, mem_ofPred_eq, not_or, not_lt, not_le, B] at hn
    refine hne (shellActivation_of_lt (fun h0 => hy (sub_eq_zero.1 (abs_eq_zero.1 h0)))
      (hn.2.trans_le ?_))
    rw [hρ]
    have := h.antitone (Nat.succ_le_succ hn.1)
    have := h.pos (j + 1)
    gcongr
  calc _ ≤ _ := ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hsub)
    _ ≤ _ := measureReal_union_le _ _
    _ = ν.real (Ioi j) + ((gaussianReal 0 1).prod (gaussianReal 0 1)).real B := by
        rw [hT1.measureReal_preimage measurableSet_Ioi.nullMeasurableSet,
          hT2.measureReal_preimage hB.nullMeasurableSet]
    _ ≤ _ := add_le_add (h.measureReal_Ioi_le hν j)
        ((measureReal_prod_le_abs_abs_mul_add_mul_sub_abs_le hs1 ht hρ0 hst').trans
          (by gcongr; norm_num))

/-- **The free energy is probably not small.** For `N ≈ δ (j + 1) ^ (-9)` the free energy per spin
is less than `-log 2` with a probability that is small for large `j`. -/
private theorem IsShellScale.measureReal_freeEnergy_lt_le (h : IsShellScale C δ) {ν : Measure ℕ}
    [IsProbabilityMeasure ν] (hν : ∀ j, ν.real {j} ≤ δ j ^ 10) {N : ℕ}
    (hN1 : (δ (j + 1) ^ 9)⁻¹ ≤ N) (hN2 : N ≤ 2 * (δ (j + 1) ^ 9)⁻¹) (M : ℕ) (τ : Fin N → ℤˣ) :
    (Measure.pi fun _ : Fin M => typedPatternLaw[ν, N]).real
      {x | (N : ℝ)⁻¹ * isingPatternFreeEnergy teacherEnergy[N, shells[C, δ, L], τ] x <
        -Real.log 2} ≤ (M : ℝ) / N * (4 * δ (j + 1) +
          8 * ((δ (j + 1))⁻¹ ^ 9 * Real.exp (-(Real.exp (-C) ^ 2 / 128 * (δ (j + 1))⁻¹)))) := by
  set e := δ (j + 1)
  have he : 0 < e := h.pos _
  have he2 : e ≤ 1 / 2 := (h.succ_le j).trans (by linarith [h.le_one j])
  have hN0 : (0 : ℝ) < N := (inv_pos.2 (pow_pos he 9)).trans_le hN1
  have hN : N ≠ 0 := by rintro rfl; simp at hN0
  have hNe : 1 ≤ (N : ℝ) * e ^ 9 := (inv_le_iff_one_le_mul₀ (pow_pos he 9)).1 hN1
  have hN3 : (N : ℝ)⁻¹ ≤ e ^ 9 := (inv_le_iff_one_le_mul₀' hN0).2 hNe
  have hN4 : (N : ℝ)⁻¹ ≤ 1 / 2 :=
    hN3.trans ((pow_le_of_le_one he.le (by linarith) (by norm_num)).trans he2)
  have hNi : 0 < (N : ℝ)⁻¹ := inv_pos.2 hN0
  obtain ⟨σ, hσ⟩ := exists_overlap_eq_one_sub_two_div hN τ
  set s : ℝ := 1 - 2 / N with hs
  have hs1 : 1 - s ^ 2 = 4 * (N : ℝ)⁻¹ * (1 - (N : ℝ)⁻¹) := by rw [hs, div_eq_mul_inv]; ring
  have hs2 : s ^ 2 < 1 := by
    have : 0 < 4 * (N : ℝ)⁻¹ * (1 - (N : ℝ)⁻¹) := mul_pos (by positivity) (by linarith)
    linarith
  have he0 : 0 < √e := Real.sqrt_pos.2 he
  have hsqrt : √(1 - s ^ 2) ≤ 2 * e ^ 4 * √e := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    calc 1 - s ^ 2 ≤ 4 * (N : ℝ)⁻¹ := by
          rw [hs1]
          exact mul_le_of_le_one_right (by positivity) (by linarith)
      _ ≤ 4 * e ^ 9 := by gcongr
      _ = (2 * e ^ 4 * √e) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt he.le]
          ring
  set t := Real.exp (-C) / (8 * √e) with ht
  have h1 := h.measureReal_shells_ne_zero_le (L := L) hν hs2 (by positivity : 0 ≤ t) (j := j) (by
    calc 2 * √(1 - s ^ 2) * t ≤ 2 * (2 * e ^ 4 * √e) * t := by gcongr
      _ = Real.exp (-C) * e ^ 4 / 2 := by
        rw [ht]
        field_simp
        norm_num)
  have h2 : -t ^ 2 / 2 = -(Real.exp (-C) ^ 2 / 128 * e⁻¹) := by
    rw [ht, div_pow, mul_pow, Real.sq_sqrt he.le]
    field_simp
    norm_num
  have h3 := measureReal_freeEnergy_lt_neg_log_two_le (ν := ν)
    (measurable_shellActivation (fun j => C / δ j ^ 10)
      (fun j => Real.exp (-C) * δ (j + 1) ^ 4 / 2) (fun j => (1 + √(2 * C)) * δ j) L) hN M τ σ
  rw [hσ] at h3
  rw [h2] at h1
  set E := Real.exp (-(Real.exp (-C) ^ 2 / 128 * e⁻¹))
  calc _ ≤ (M : ℝ) * (2 * e ^ 10 + 4 * E) := h3.trans (by gcongr)
    _ = (M : ℝ) / N * (N * (2 * e ^ 10 + 4 * E)) := by field_simp
    _ ≤ (M : ℝ) / N * (2 * (e ^ 9)⁻¹ * (2 * e ^ 10 + 4 * E)) := by gcongr
    _ = _ := by
      field_simp
      ring

/-- **The Parisi formula with a teacher needs the continuity at `± z`: a quantitative form.** For
every load `α > 0` and every number `K ≥ 0` there are a law `ν` of the types, an activation function
`f ≤ 0` and a sequence `φ j → ∞` of numbers of spins with these properties:

* `f` is integrable at every overlap in `[-1, 1]`;
* `f j z z = f j z (-z) = - K / α`, so the configurations `± τ` have the value `-K - log 2`;
* the variational value `teacherParisiValue ν f α s` is at most `-K - log 2` for every overlap
  `s ∈ (-1, 1)`;
* if `M N / N → α`, then the free energy per spin of the system with `N = φ j` spins is at least
  `-log 2` with a probability that tends to one as `j → ∞`.

So `f` satisfies all conditions of `tendsto_integral_abs_freeEnergy_sub_of_le` except the continuity
of `f j z` at `± z`, and the free energy is not close to the limit in that theorem. -/
theorem exists_teacherParisiValue_le_and_tendsto_measureReal_freeEnergy (hα : 0 < α) {K : ℝ}
    (hK : 0 ≤ K) :
    ∃ (ν : Measure ℕ) (f : ℕ → ℝ → ℝ → ℝ) (φ : ℕ → ℕ), IsProbabilityMeasure ν ∧
      Measurable (fun x : ℕ × ℝ × ℝ => f x.1 x.2.1 x.2.2) ∧ (∀ j z y, f j z y ≤ 0) ∧
      (∀ s ∈ Icc (-1 : ℝ) 1, Integrable (uncurry atOverlap[f, s]) teacherLaw[ν]) ∧
      (∀ j z, f j z z = -(K / α) ∧ f j z (-z) = -(K / α)) ∧
      (∀ s ∈ Ioo (-1 : ℝ) 1, teacherParisiValue ν f α s ≤ -K - Real.log 2) ∧
      Tendsto φ atTop atTop ∧
      ∀ M : ℕ → ℕ, Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α) → ∀ τ : ∀ N, Fin N → ℤˣ,
        Tendsto (fun j => (Measure.pi fun _ : Fin (M (φ j)) => typedPatternLaw[ν, φ j]).real
          {x | -Real.log 2 ≤
            (φ j : ℝ)⁻¹ * isingPatternFreeEnergy teacherEnergy[φ j, f, τ (φ j)] x})
          atTop (𝓝 1) := by
  obtain ⟨C, δ, ν, hC, h, hν0, hν, hP⟩ := exists_shells_teacherParisiValue_le hα K
  have hr (j : ℕ) : 0 < Real.exp (-C) * δ (j + 1) ^ 4 / 2 := by have := h.pos (j + 1); positivity
  have hL : 0 ≤ K / α := by positivity
  have hm := measurable_shellActivation (fun j => C / δ j ^ 10)
    (fun j => Real.exp (-C) * δ (j + 1) ^ 4 / 2) (fun j => (1 + √(2 * C)) * δ j) (K / α)
  have hinv : Tendsto (fun j => (δ (j + 1))⁻¹) atTop atTop :=
    (tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.2
      ⟨h.tendsto_zero, .of_forall h.pos⟩)).comp (tendsto_add_atTop_nat 1)
  have hφ : Tendsto (fun j => ⌈(δ (j + 1) ^ 9)⁻¹⌉₊) atTop atTop := by
    refine tendsto_nat_ceil_atTop.comp ?_
    simpa only [comp_def, inv_pow] using (tendsto_pow_atTop (by norm_num : 9 ≠ 0)).comp hinv
  refine ⟨ν, shells[C, δ, K / α], fun j => ⌈(δ (j + 1) ^ 9)⁻¹⌉₊, hν0, hm, fun j z y =>
    shellActivation_nonpos (by have := h.pos j; positivity) hL z y, h.integrable_shells hC hν _,
    fun j z => ⟨shellActivation_of_abs_eq (hr j) rfl,
      shellActivation_of_abs_eq (hr j) (abs_neg z)⟩, hP _ hL, hφ, fun M hM τ => ?_⟩
  -- the bound for the probability of a small free energy tends to zero
  have hc : 0 < Real.exp (-C) ^ 2 / 128 := by positivity
  have h1 : Tendsto (fun j => (δ (j + 1))⁻¹ ^ 9 *
      Real.exp (-(Real.exp (-C) ^ 2 / 128 * (δ (j + 1))⁻¹))) atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 9 _ hc).comp hinv
  have h2 := (hM.comp hφ).mul (((h.tendsto_zero.comp (tendsto_add_atTop_nat 1)).const_mul 4).add
    (h1.const_mul 8))
  simp only [mul_zero, add_zero] at h2
  have h5 := h2.const_sub 1
  rw [sub_zero] at h5
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le h5
    tendsto_const_nhds (fun j => ?_) fun j => measureReal_le_one
  have he := h.pos (j + 1)
  have hge : 1 ≤ (δ (j + 1) ^ 9)⁻¹ :=
    (one_le_inv₀ (pow_pos he 9)).2 (pow_le_one₀ he.le (h.le_one _))
  have h3 := h.measureReal_freeEnergy_lt_le (L := K / α) hν (Nat.le_ceil _)
    (by linarith [Nat.ceil_lt_add_one (zero_le_one.trans hge)])
    (M ⌈(δ (j + 1) ^ 9)⁻¹⌉₊) (τ ⌈(δ (j + 1) ^ 9)⁻¹⌉₊)
  have hS : MeasurableSet {x | (⌈(δ (j + 1) ^ 9)⁻¹⌉₊ : ℝ)⁻¹ * isingPatternFreeEnergy
      teacherEnergy[⌈(δ (j + 1) ^ 9)⁻¹⌉₊, shells[C, δ, K / α], τ ⌈(δ (j + 1) ^ 9)⁻¹⌉₊]
        (M := M ⌈(δ (j + 1) ^ 9)⁻¹⌉₊) x < -Real.log 2} :=
    measurableSet_lt ((measurable_isingPatternFreeEnergy
      (measurable_teacherEnergy hm _)).const_mul _) measurable_const
  have h4 := probReal_compl_eq_one_sub (μ := Measure.pi fun _ : Fin (M ⌈(δ (j + 1) ^ 9)⁻¹⌉₊) =>
    typedPatternLaw[ν, ⌈(δ (j + 1) ^ 9)⁻¹⌉₊]) hS
  simp only [compl_ofPred, not_lt] at h4
  rw [h4]
  exact sub_le_sub_left h3 1

/-- **The Parisi formula with a teacher is false without the continuity at `± z`.** For every load
`α > 0` there are a law `ν` of the types and an activation function `f ≤ 0` that is integrable at
every overlap in `[-1, 1]`, such that the conclusion of `tendsto_integral_abs_freeEnergy_sub_of_le`
is false for all teachers `τ N` and all numbers `M N` of patterns with `M N / N → α`. -/
theorem exists_not_tendsto_integral_abs_freeEnergy_sub (hα : 0 < α) :
    ∃ (ν : Measure ℕ) (f : ℕ → ℝ → ℝ → ℝ), IsProbabilityMeasure ν ∧
      Measurable (fun x : ℕ × ℝ × ℝ => f x.1 x.2.1 x.2.2) ∧ (∀ j z y, f j z y ≤ 0) ∧
      (∀ s ∈ Icc (-1 : ℝ) 1, Integrable (uncurry atOverlap[f, s]) teacherLaw[ν]) ∧
      ∀ M : ℕ → ℕ, Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α) → ∀ τ : ∀ N, Fin N → ℤˣ,
        ¬ Tendsto (fun N : ℕ => ∫ x,
          |(N : ℝ)⁻¹ * isingPatternFreeEnergy teacherEnergy[N, f, τ N] x -
          max (⨆ s : Ioo (-1 : ℝ) 1, teacherParisiValue ν f α s)
            (max (α * ∫ θ, f θ.1 θ.2 θ.2 ∂ν.prod (gaussianReal 0 1) - Real.log 2)
              (α * ∫ θ, f θ.1 θ.2 (-θ.2) ∂ν.prod (gaussianReal 0 1) - Real.log 2))|
          ∂(Measure.pi fun _ : Fin (M N) => typedPatternLaw[ν, N])) atTop (𝓝 0) := by
  obtain ⟨ν, f, φ, hν, hm, h0, hi, hz, hP, hφ, hlim⟩ :=
    exists_teacherParisiValue_le_and_tendsto_measureReal_freeEnergy hα zero_le_one
  refine ⟨ν, f, hν, hm, h0, hi, fun M hM τ hcon => ?_⟩
  have : Nonempty (Ioo (-1 : ℝ) 1) := ⟨0, by norm_num⟩
  have hsup : ⨆ s : Ioo (-1 : ℝ) 1, teacherParisiValue ν f α s ≤ -1 - Real.log 2 :=
    ciSup_le fun s => hP s s.property
  have hval : α * -(1 / α) - Real.log 2 = -1 - Real.log 2 := by field_simp
  simp only [(hz _ _).1, (hz _ _).2, integral_const, probReal_univ, one_smul, hval, max_self,
    max_eq_right hsup] at hcon
  refine absurd (le_of_tendsto_of_tendsto (hlim M hM τ) (hcon.comp hφ) ?_) one_pos.not_ge
  filter_upwards [hφ.eventually_ne_atTop 0] with j hj
  have hF := ((integrable_isingPatternFreeEnergy_teacher hm hi hj (M (φ j)) (τ (φ j))).const_mul
    (φ j : ℝ)⁻¹).sub (integrable_const (-1 - Real.log 2))
  have h1 := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun x => abs_nonneg _) hF.abs 1
  rw [one_mul] at h1
  refine (measureReal_mono fun x hx => ?_).trans h1
  have hx' : -Real.log 2 ≤ (φ j : ℝ)⁻¹ * isingPatternFreeEnergy teacherEnergy[φ j, f, τ (φ j)] x :=
    hx
  rw [mem_ofPred_eq, Pi.sub_apply]
  exact le_abs.2 (Or.inl (by linarith))

end SpinGlasses
