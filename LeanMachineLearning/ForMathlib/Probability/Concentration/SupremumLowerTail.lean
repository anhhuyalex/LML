/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Moments.Variance
public import TauCeti.Probability.Moments.SubGamma
import LeanMachineLearning.ForMathlib.MeasureTheory.Order.MeasurableArg
import LeanMachineLearning.ForMathlib.Order.ConditionallyCompleteLattice.RealSupBounds
import LeanMachineLearning.ForMathlib.Probability.Concentration.OneSidedIncrements
import LeanMachineLearning.ForMathlib.Probability.Moments.CountableSupremum
import LeanMachineLearning.ForMathlib.Probability.Moments.SubGammaVariance
import TauCeti.Analysis.SpecialFunctions.Exp.QuadraticBound
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Samson's bound for the lower tail of the supremum of a process

Let `Z = ⨆ s, ∑ i, X s i (x i)` for independent variables `x i`, which need not have the same law,
and a countable set of indices `s`. Let each `X s i` have its values in an interval of length `b`.
The interval may depend on `s` and `i`, and the functions need not be centered. Let `S` be the mean
of the supremum over `s` of `∑ i, ∫ (X s i (x i) - X s i y)₊² ∂P i`. Then for `l ≥ 0`

  `log E exp (-l (Z - E Z)) ≤ (exp (b l) - b l - 1) / b² S`.

The lower tail of `Z` is therefore sub-gamma with the variance proxy `S` and the scale `b / 3`. In
contrast to the bound of Klein and Rio (`BoundedProcessTails.lean`), the constants are those of
Bennett's inequality for a sum, but `S` contains a supremum inside the mean.

## Main results

* `ProbabilityTheory.mgf_iSup_sum_sub_integral_neg_le`: the exponential moments.
* `ProbabilityTheory.hasSubgammaMGF_integral_sub_iSup_sum_of_mem_Icc`: the lower tail is sub-gamma.
* `ProbabilityTheory.measureReal_iSup_sum_le_integral_sub_le_of_mem_Icc`: the tail bound.
* `ProbabilityTheory.variance_iSup_sum_le_integral_iSup_sq_max`: the variance is at most `S`.
* `ProbabilityTheory.integral_iSup_sum_integral_sq_max_le`: a bound for `S`, for centered functions.

## References

* P.-M. Samson, *Infimum-convolution description of concentration properties of product probability
  measures, with applications*, Ann. Inst. H. Poincaré Probab. Statist. 43 (2007), 321–338,
  Corollary 3.6 (2).
* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities*, Oxford University Press
  (2013), Theorem 12.11.
-/

public section

open Filter MeasureTheory Real Set TauCeti Topology
open scoped NNReal

namespace ProbabilityTheory

variable {ι T : Type*} [Fintype ι] {β : ι → Type*} [∀ i, MeasurableSpace (β i)]
  {P : ∀ i, Measure (β i)} [∀ i, IsProbabilityMeasure (P i)] {X : T → ∀ i, β i → ℝ}
  {m : T → ι → ℝ} {b l : ℝ}

/-- The mean squared positive increments of one of the sums, at the point `x`. -/
local notation "incr[" X ", " s ", " x "]" =>
  ∑ i, ∫ y, max (X s i (x i) - X s i y) 0 ^ 2 ∂P i

omit [Fintype ι] [∀ i, MeasurableSpace (β i)] in
private lemma sub_le_of_mem_Icc (hX : ∀ s i y, X s i y ∈ Icc (m s i) (m s i + b)) (s : T) (i : ι)
    (y z : β i) : X s i y - X s i z ≤ b := by
  linarith [(hX s i y).2, (hX s i z).1]

private lemma measurable_incr (hXm : ∀ s i, Measurable (X s i)) (s : T) :
    Measurable fun x : ∀ i, β i ↦ incr[X, s, x] := by
  refine Finset.measurable_fun_sum _ fun i _ ↦ ?_
  have h : Measurable fun z : β i × β i ↦ max (X s i z.1 - X s i z.2) 0 ^ 2 := by fun_prop
  exact h.stronglyMeasurable.integral_prod_right'.measurable.comp (measurable_pi_apply i)

private lemma incr_mem_Icc (hb : 0 < b) (hX : ∀ s i y, X s i y ∈ Icc (m s i) (m s i + b)) (s : T)
    (x : ∀ i, β i) : incr[X, s, x] ∈ Icc 0 (Fintype.card ι * b ^ 2) := by
  refine ⟨Finset.sum_nonneg fun i _ ↦ integral_nonneg fun y ↦ sq_nonneg _, ?_⟩
  refine (Finset.sum_le_sum (g := fun _ ↦ b ^ 2) fun i _ ↦ ?_).trans (by simp)
  have h := norm_integral_le_of_norm_le_const (μ := P i) (C := b ^ 2)
    (f := fun y ↦ max (X s i (x i) - X s i y) 0 ^ 2) (.of_forall fun y ↦ by
      rw [norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (le_max_right _ _) (max_le (sub_le_of_mem_Icc hX s i _ _) hb.le) 2)
  simpa using (le_abs_self _).trans h

section Finite

variable [Finite T] [Nonempty T]

omit [Fintype ι] [∀ i, MeasurableSpace (β i)] [Nonempty T] in
private lemma exists_forall_abs_le_of_mem_Icc [Finite ι] (hb : 0 < b)
    (hX : ∀ s i y, X s i y ∈ Icc (m s i) (m s i + b)) : ∃ c, ∀ s i y, |X s i y| ≤ c := by
  have := Fintype.ofFinite T
  have := Fintype.ofFinite ι
  refine ⟨∑ s, ∑ i, (|m s i| + b), fun s i y ↦ ?_⟩
  have h1 : |X s i y| ≤ |m s i| + b := abs_le.2 ⟨by linarith [(hX s i y).1, neg_abs_le (m s i)],
    by linarith [(hX s i y).2, le_abs_self (m s i)]⟩
  have h2 (s : T) : ∀ i ∈ Finset.univ, 0 ≤ |m s i| + b := fun i _ ↦ by positivity
  exact h1.trans ((Finset.single_le_sum (h2 s) (Finset.mem_univ i)).trans
    (Finset.single_le_sum (f := fun s ↦ ∑ i, (|m s i| + b))
      (fun s _ ↦ Finset.sum_nonneg (h2 s)) (Finset.mem_univ s)))

/-- The exponential moments for finitely many sums. -/
private theorem mul_integral_iSup_sum_add_log_le (hb : 0 < b) (hl : 0 ≤ l)
    (hXm : ∀ s i, Measurable (X s i)) (hX : ∀ s i y, X s i y ∈ Icc (m s i) (m s i + b)) :
    l * ∫ x, ⨆ s, ∑ i, X s i (x i) ∂Measure.pi P +
        log (∫ x, exp (-l * ⨆ s, ∑ i, X s i (x i)) ∂Measure.pi P) ≤
      (exp (b * l) - b * l - 1) / b ^ 2 * ∫ x, ⨆ s, incr[X, s, x] ∂Measure.pi P := by
  have := Fintype.ofFinite T
  let _ : MeasurableSpace T := ⊤
  have hk : 0 ≤ (exp (b * l) - b * l - 1) / b ^ 2 :=
    div_nonneg (by linarith [add_one_le_exp (b * l)]) (sq_nonneg b)
  obtain ⟨c, hc⟩ := exists_forall_abs_le_of_mem_Icc hb hX
  set τ : (∀ i, β i) → T := fun x ↦ argmax fun s ↦ ∑ i, X s i (x i) with hτ
  have hτm : Measurable τ := measurable_argmax.comp (Measurable.of_eval fun s ↦ by fun_prop)
  have hZ (x : ∀ i, β i) : ⨆ s, ∑ i, X s i (x i) = ∑ i, X (τ x) i (x i) := by
    rw [hτ, argmax_spec fun s ↦ ∑ i, X s i (x i)]
    simp only [Function.max, Finset.sup'_univ_eq_ciSup]
  have hle (x : ∀ i, β i) (s : T) : ∑ i, X s i (x i) ≤ ⨆ s, ∑ i, X s i (x i) :=
    le_ciSup (f := fun s ↦ ∑ i, X s i (x i)) (finite_range _).bddAbove s
  have hXu (i : ι) : Measurable fun z : T × β i ↦ X z.1 i z.2 :=
    measurable_from_prod_countable_right fun s ↦ hXm s i
  have hZm : Measurable fun x : ∀ i, β i ↦ ⨆ s, ∑ i, X s i (x i) := .iSup fun s ↦ by fun_prop
  have hZC (x : ∀ i, β i) : |⨆ s, ∑ i, X s i (x i)| ≤ (Fintype.card ι + 2) * |c| := by
    rw [hZ]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ ↦
      (hc (τ x) i (x i)).trans (le_abs_self c)).trans ?_)
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    nlinarith [abs_nonneg c]
  refine (mul_integral_add_log_integral_exp_neg_pi_le (P := P) (C := (Fintype.card ι + 2) * |c|)
    (r := fun i x y ↦ X (τ x) i (x i) - X (τ x) i y) hb hl hZm hZm (fun i ↦ ?_) hZC hZC
    (fun i x y ↦ ?_) (fun i x ↦ (sub_self _).le) (fun i x y ↦ sub_le_of_mem_Icc hX _ i _ _)
    fun x y ↦ ?_).trans (mul_le_mul_of_nonneg_left ?_ hk)
  · exact ((hXu i).comp ((hτm.comp measurable_fst).prodMk (by fun_prop))).sub
      ((hXu i).comp ((hτm.comp measurable_fst).prodMk measurable_snd))
  · refine (abs_sub _ _).trans ((add_le_add (hc _ _ _) (hc _ _ _)).trans ?_)
    nlinarith [abs_nonneg c, le_abs_self c, (Fintype.card ι).cast_nonneg (α := ℝ)]
  · simp only [Finset.sum_sub_distrib]
    linarith [hZ x, hle y (τ x)]
  · have hmem (s : T) (x : ∀ i, β i) := incr_mem_Icc (P := P) hb hX s x
    have hi {g : (∀ i, β i) → ℝ} (hg : Measurable g)
        (hgb : ∀ x, g x ∈ Icc 0 (Fintype.card ι * b ^ 2)) : Integrable g (Measure.pi P) :=
      .of_bound hg.aestronglyMeasurable (Fintype.card ι * b ^ 2) (.of_forall fun x ↦ by
        rw [norm_of_nonneg (hgb x).1]
        exact (hgb x).2)
    refine integral_mono (hi ?_ fun x ↦ hmem (τ x) x) (hi (.iSup fun s ↦ measurable_incr hXm s)
      fun x ↦ ⟨Real.iSup_nonneg fun s ↦ (hmem s x).1, ciSup_le fun s ↦ (hmem s x).2⟩) fun x ↦
      le_ciSup (f := fun s ↦ incr[X, s, x]) (finite_range _).bddAbove (τ x)
    have h : Measurable fun z : T × (∀ i, β i) ↦ incr[X, z.1, z.2] :=
      measurable_from_prod_countable_right fun s ↦ measurable_incr hXm s
    -- elaborated before it is unified with the goal, which is much cheaper
    have h' := h.comp (hτm.prodMk measurable_id)
    exact h'

end Finite

section Countable

variable [Countable T] [Nonempty T]

private lemma integrable_iSup_incr (hb : 0 < b) (hXm : ∀ s i, Measurable (X s i))
    (hX : ∀ s i y, X s i y ∈ Icc (m s i) (m s i + b)) :
    Integrable (fun x ↦ ⨆ s, incr[X, s, x]) (Measure.pi P) := by
  refine .of_bound (Measurable.iSup fun s ↦ measurable_incr hXm s).aestronglyMeasurable
    (Fintype.card ι * b ^ 2) (.of_forall fun x ↦ ?_)
  rw [norm_of_nonneg (Real.iSup_nonneg fun s ↦ (incr_mem_Icc hb hX s x).1)]
  exact ciSup_le fun s ↦ (incr_mem_Icc hb hX s x).2

omit [∀ i, MeasurableSpace (β i)] [Countable T] [Nonempty T] in
/-- The supremum is bounded: either the sums are bounded above at every point, or at no point and
then the supremum of real numbers is zero. -/
private lemma exists_sum_le_or_forall_not_bddAbove
    (hX : ∀ s i y, X s i y ∈ Icc (m s i) (m s i + b)) :
    (∃ C, ∀ s (x : ∀ i, β i), ∑ i, X s i (x i) ≤ C) ∨
      ∀ x : ∀ i, β i, ¬BddAbove (range fun s ↦ ∑ i, X s i (x i)) := by
  by_cases h : ∃ x₀ : ∀ i, β i, BddAbove (range fun s ↦ ∑ i, X s i (x₀ i))
  · obtain ⟨x₀, M, hM⟩ := h
    refine .inl ⟨M + Fintype.card ι * b, fun s x ↦ ?_⟩
    have h1 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ sub_le_of_mem_Icc hX s i (x i) (x₀ i)
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h1
    linarith [hM ⟨s, rfl⟩]
  · exact .inr fun x hx ↦ h ⟨x, hx⟩

/-- The exponential moments for finitely many sums, as a bound for the moment generating
function. -/
private lemma mgf_iSup_sum_sub_integral_neg_le_of_finite [Finite T] (hb : 0 < b) (hl : 0 ≤ l)
    (hXm : ∀ s i, Measurable (X s i)) (hX : ∀ s i y, X s i y ∈ Icc (m s i) (m s i + b)) :
    mgf (fun x ↦ (⨆ s, ∑ i, X s i (x i)) - ∫ x, ⨆ s, ∑ i, X s i (x i) ∂Measure.pi P)
        (Measure.pi P) (-l) ≤
      exp ((exp (b * l) - b * l - 1) / b ^ 2 * ∫ x, ⨆ s, incr[X, s, x] ∂Measure.pi P) := by
  obtain ⟨c, hc⟩ := exists_forall_abs_le_of_mem_Icc hb hX
  have hi : Integrable (fun x ↦ exp (-l * ⨆ s, ∑ i, X s i (x i))) (Measure.pi P) := by
    refine integrable_exp_mul_of_mem_Icc (a := -(Fintype.card ι * c)) (b := Fintype.card ι * c)
      (Measurable.iSup fun s ↦ by fun_prop).aemeasurable (.of_forall fun x ↦ abs_le.1 ?_)
    refine abs_iSup_le fun s ↦ (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum fun i _ ↦ hc s i (x i)).trans (by simp))
  have h := exp_le_exp.2 (mul_integral_iSup_sum_add_log_le (P := P) hb hl hXm hX)
  rw [exp_add, exp_log (integral_exp_pos hi), ← integral_const_mul] at h
  refine (le_of_eq ?_).trans h
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  simp only [← exp_add]
  ring_nf

private theorem mgf_iSup_sum_sub_integral_neg_le_of_forall (hb : 0 < b) (hl : 0 ≤ l)
    (hXm : ∀ s i, Measurable (X s i)) (hX : ∀ s i y, X s i y ∈ Icc (m s i) (m s i + b)) :
    mgf (fun x ↦ (⨆ s, ∑ i, X s i (x i)) - ∫ x, ⨆ s, ∑ i, X s i (x i) ∂Measure.pi P)
        (Measure.pi P) (-l) ≤
      exp ((exp (b * l) - b * l - 1) / b ^ 2 * ∫ x, ⨆ s, incr[X, s, x] ∂Measure.pi P) := by
  have hk : 0 ≤ (exp (b * l) - b * l - 1) / b ^ 2 :=
    div_nonneg (by linarith [add_one_le_exp (b * l)]) (sq_nonneg b)
  rcases exists_sum_le_or_forall_not_bddAbove hX with ⟨C, hC⟩ | h
  swap
  · simp only [Real.iSup_of_not_bddAbove (h _), integral_zero, sub_zero, mgf, mul_zero, exp_zero]
    simpa using mul_nonneg hk (integral_nonneg fun x ↦
      Real.iSup_nonneg fun s ↦ (incr_mem_Icc (P := P) hb hX s x).1)
  obtain ⟨e, he⟩ := exists_surjective_nat T
  obtain ⟨c, hc⟩ := exists_forall_abs_le_of_mem_Icc (T := Unit) (X := fun _ ↦ X (e 0))
    (m := fun _ ↦ m (e 0)) hb fun _ ↦ hX (e 0)
  have hc0 (x : ∀ i, β i) : |∑ i, X (e 0) i (x i)| ≤ Fintype.card ι * c :=
    (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ ↦ hc () i (x i)).trans
      (by simp))
  have hlim := tendsto_mgf_iSup_fin_succ_sub_integral (μ := Measure.pi P) (t := -l)
    (F := fun n x ↦ ∑ i, X (e n) i (x i)) (fun n ↦ Measurable.aemeasurable (by fun_prop))
    (.of_bound (Measurable.aestronglyMeasurable (by fun_prop)) _ (.of_forall hc0))
    (.of_forall fun x n ↦ hC (e n) x) fun _ ↦ integrable_exp_mul_of_mem_Icc
      (Measurable.aemeasurable (by fun_prop)) (.of_forall fun x ↦ abs_le.1 (hc0 x))
  have hsup (x : ∀ i, β i) : ⨆ n, ∑ i, X (e n) i (x i) = ⨆ s, ∑ i, X s i (x i) :=
    he.iSup_comp (g := fun s ↦ ∑ i, X s i (x i))
  simp only [hsup] at hlim
  refine le_of_tendsto hlim (.of_forall fun k ↦ ?_)
  refine (mgf_iSup_sum_sub_integral_neg_le_of_finite (X := fun j : Fin (k + 1) ↦ X (e j))
    (m := fun j ↦ m (e j)) hb hl (fun j ↦ hXm _) fun j ↦ hX _).trans ?_
  refine exp_le_exp.2 (mul_le_mul_of_nonneg_left (integral_mono
    (integrable_iSup_incr hb (fun j ↦ hXm _) fun j ↦ hX _) (integrable_iSup_incr hb hXm hX)
    fun x ↦ ?_) hk)
  exact ciSup_le fun j ↦ le_ciSup (f := fun s ↦ incr[X, s, x])
    ⟨_, forall_mem_range.2 fun s ↦ (incr_mem_Icc hb hX s x).2⟩ (e j)

omit [∀ i, MeasurableSpace (β i)] [Countable T] in
private lemma exists_forall_abs_iSup_sum_le (hb : 0 < b)
    (hX : ∀ s i y, X s i y ∈ Icc (m s i) (m s i + b)) :
    ∃ C, ∀ x : ∀ i, β i, |⨆ s, ∑ i, X s i (x i)| ≤ C := by
  rcases exists_sum_le_or_forall_not_bddAbove hX with ⟨C, hC⟩ | h
  swap
  · exact ⟨0, fun x ↦ by simp [Real.iSup_of_not_bddAbove (h x)]⟩
  obtain ⟨s⟩ := ‹Nonempty T›
  obtain ⟨c, hc⟩ := exists_forall_abs_le_of_mem_Icc (T := Unit) (X := fun _ ↦ X s)
    (m := fun _ ↦ m s) hb fun _ ↦ hX s
  refine ⟨max C (Fintype.card ι * c), fun x ↦ abs_le.2 ⟨?_, ?_⟩⟩
  · have h1 : |∑ i, X s i (x i)| ≤ Fintype.card ι * c := (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum fun i _ ↦ hc () i (x i)).trans (by simp))
    have h2 := le_ciSup (f := fun s ↦ ∑ i, X s i (x i)) ⟨C, forall_mem_range.2 fun s ↦ hC s x⟩ s
    linarith [(abs_le.1 h1).1, le_max_right C (Fintype.card ι * c)]
  · exact (ciSup_le fun s ↦ hC s x).trans (le_max_left _ _)

omit [∀ i, IsProbabilityMeasure (P i)] [Nonempty T] in
/-- Functions with values in an interval almost everywhere can be replaced by functions with values
in the interval everywhere. -/
private lemma exists_forall_mem_Icc (hb : 0 < b) (hXm : ∀ s i, Measurable (X s i))
    (hX : ∀ s i, ∀ᵐ y ∂P i, X s i y ∈ Icc (m s i) (m s i + b)) :
    ∃ Y : T → ∀ i, β i → ℝ, (∀ s i, Measurable (Y s i)) ∧
      (∀ s i y, Y s i y ∈ Icc (m s i) (m s i + b)) ∧
      (fun x ↦ ⨆ s, ∑ i, Y s i (x i)) =ᵐ[Measure.pi P] (fun x ↦ ⨆ s, ∑ i, X s i (x i)) ∧
      (fun x ↦ ⨆ s, incr[Y, s, x]) =ᵐ[Measure.pi P] (fun x ↦ ⨆ s, incr[X, s, x]) := by
  have h (s : T) (i : ι) : ∀ᵐ y ∂P i, max (m s i) (min (X s i y) (m s i + b)) = X s i y := by
    filter_upwards [hX s i] with y hy
    rw [min_eq_left hy.2, max_eq_right hy.1]
  have h1 : ∀ᵐ x ∂Measure.pi P, ∀ s i,
      max (m s i) (min (X s i (x i)) (m s i + b)) = X s i (x i) := by
    have h2 := Measure.ae_pi_of_ae fun i ↦ ae_all_iff.2 fun s ↦ h s i
    exact h2.mono fun x hx s i ↦ hx i s
  refine ⟨fun s i y ↦ max (m s i) (min (X s i y) (m s i + b)), fun s i ↦ by fun_prop,
    fun s i y ↦ ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩, ?_, ?_⟩
  · filter_upwards [h1] with x hx
    simp only [hx]
  · filter_upwards [h1] with x hx
    refine iSup_congr fun s ↦ Finset.sum_congr rfl fun i _ ↦ integral_congr_ae ?_
    filter_upwards [h s i] with y hy
    rw [hx, hy]

omit [∀ i, IsProbabilityMeasure (P i)] in
private lemma exists_ae_abs_iSup_sum_le (hb : 0 < b) (hXm : ∀ s i, Measurable (X s i))
    (hX : ∀ s i, ∀ᵐ y ∂P i, X s i y ∈ Icc (m s i) (m s i + b)) :
    ∃ C, ∀ᵐ x ∂Measure.pi P, |⨆ s, ∑ i, X s i (x i)| ≤ C := by
  obtain ⟨Y, -, hY, hZ, -⟩ := exists_forall_mem_Icc hb hXm hX
  obtain ⟨C, hC⟩ := exists_forall_abs_iSup_sum_le hb hY
  exact ⟨C, hZ.mono fun x hx ↦ (congrArg abs hx).symm.trans_le (hC x)⟩

/-- **Samson's bound for the exponential moments of the lower tail of a supremum.** Let
`Z = ⨆ s, ∑ i, X s i (x i)` for independent variables `x i`, where `X s i` has its values in an
interval of length `b`, and let `S` be the mean of `⨆ s, ∑ i, ∫ (X s i (x i) - X s i y)₊² ∂P i`.
Then `E exp (-l (Z - E Z)) ≤ exp ((exp (b l) - b l - 1) / b² S)` for `l ≥ 0`. -/
theorem mgf_iSup_sum_sub_integral_neg_le (hb : 0 < b) (hl : 0 ≤ l)
    (hXm : ∀ s i, Measurable (X s i))
    (hX : ∀ s i, ∀ᵐ y ∂P i, X s i y ∈ Icc (m s i) (m s i + b)) :
    mgf (fun x ↦ (⨆ s, ∑ i, X s i (x i)) - ∫ x, ⨆ s, ∑ i, X s i (x i) ∂Measure.pi P)
        (Measure.pi P) (-l) ≤
      exp ((exp (b * l) - b * l - 1) / b ^ 2 *
        ∫ x, ⨆ s, ∑ i, ∫ y, max (X s i (x i) - X s i y) 0 ^ 2 ∂P i ∂Measure.pi P) := by
  obtain ⟨Y, hYm, hY, hZ, hS⟩ := exists_forall_mem_Icc hb hXm hX
  have h := mgf_iSup_sum_sub_integral_neg_le_of_forall (P := P) hb hl hYm hY
  rw [integral_congr_ae hZ, integral_congr_ae hS] at h
  exact (mgf_congr (hZ.mono fun x hx ↦ congrArg (· - _) hx.symm)).trans_le h

/-- **The lower tail of a supremum is sub-gamma**, with the mean `S` of
`⨆ s, ∑ i, ∫ (X s i (x i) - X s i y)₊² ∂P i` as the variance proxy and the scale `b / 3`, if every
`X s i` has its values in an interval of length `b`. -/
theorem hasSubgammaMGF_integral_sub_iSup_sum_of_mem_Icc {b : ℝ≥0} (hb : 0 < b)
    (hXm : ∀ s i, Measurable (X s i))
    (hX : ∀ s i, ∀ᵐ y ∂P i, X s i y ∈ Icc (m s i) (m s i + b)) :
    HasSubgammaMGF (fun x ↦ ∫ x, ⨆ s, ∑ i, X s i (x i) ∂Measure.pi P - ⨆ s, ∑ i, X s i (x i))
      (∫ x, ⨆ s, ∑ i, ∫ y, max (X s i (x i) - X s i y) 0 ^ 2 ∂P i ∂Measure.pi P).toNNReal (b / 3)
      (Measure.pi P) := by
  have hb' : (0 : ℝ) < b := hb
  have hS : 0 ≤ ∫ x, ⨆ s, incr[X, s, x] ∂Measure.pi P := integral_nonneg fun x ↦
    Real.iSup_nonneg fun s ↦ Finset.sum_nonneg fun i _ ↦ integral_nonneg fun y ↦ sq_nonneg _
  have hneg (t : ℝ) (x : ∀ i, β i) : t * (∫ x, ⨆ s, ∑ i, X s i (x i) ∂Measure.pi P -
      ⨆ s, ∑ i, X s i (x i)) = -t * ((⨆ s, ∑ i, X s i (x i)) -
        ∫ x, ⨆ s, ∑ i, X s i (x i) ∂Measure.pi P) := by ring
  refine ⟨fun t _ _ ↦ ?_, fun t ht ht1 ↦ ?_⟩
  · obtain ⟨C, hC⟩ := exists_ae_abs_iSup_sum_le hb' hXm hX
    have hm : AEMeasurable (fun x : ∀ i, β i ↦ ⨆ s, ∑ i, X s i (x i)) (Measure.pi P) :=
      (Measurable.iSup fun s ↦ by fun_prop).aemeasurable
    have h := integrable_exp_mul_of_mem_Icc (t := -t) hm (hC.mono fun x hx ↦ abs_le.1 hx)
    simpa only [hneg, mul_sub, exp_sub] using h.div_const _
  · rw [NNReal.coe_div, NNReal.coe_ofNat] at ht1 ⊢
    have h := mgf_iSup_sum_sub_integral_neg_le hb' ht hXm hX
    simp only [mgf, hneg]
    refine h.trans (exp_le_exp.2 ?_)
    rw [coe_toNNReal _ hS, mul_comm, mul_div_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hS
    have h1 := exp_le_one_add_add_sq_div_of_le (le_refl (b * t)) (by linarith)
    have h2 : (b : ℝ) * t / 3 = b / 3 * t := by ring
    rw [div_le_iff₀ (by positivity), ← h2]
    refine (sub_le_iff_le_add'.2 (sub_le_iff_le_add'.2 (h1.trans_eq ?_)))
    ring

/-- **Samson's bound for the lower tail of a supremum**:
`P (Z ≤ E Z - u) ≤ exp (-u² / (2 (S + b u / 3)))` for `u ≥ 0`, where every `X s i` has its values in
an interval of length `b` and `S` is the mean of `⨆ s, ∑ i, ∫ (X s i (x i) - X s i y)₊² ∂P i`. -/
theorem measureReal_iSup_sum_le_integral_sub_le_of_mem_Icc (hb : 0 < b)
    (hXm : ∀ s i, Measurable (X s i))
    (hX : ∀ s i, ∀ᵐ y ∂P i, X s i y ∈ Icc (m s i) (m s i + b)) {u : ℝ} (hu : 0 ≤ u) :
    (Measure.pi P).real {x | (⨆ s, ∑ i, X s i (x i)) ≤
        ∫ x, ⨆ s, ∑ i, X s i (x i) ∂Measure.pi P - u} ≤
      exp (-(u ^ 2 / (2 * (∫ x, ⨆ s, ∑ i, ∫ y, max (X s i (x i) - X s i y) 0 ^ 2 ∂P i
        ∂Measure.pi P + b * u / 3)))) := by
  lift b to ℝ≥0 using hb.le
  have hS : 0 ≤ ∫ x, ⨆ s, incr[X, s, x] ∂Measure.pi P := integral_nonneg fun x ↦
    Real.iSup_nonneg fun s ↦ Finset.sum_nonneg fun i _ ↦ integral_nonneg fun y ↦ sq_nonneg _
  have h := (hasSubgammaMGF_integral_sub_iSup_sum_of_mem_Icc hb hXm hX).measureReal_ge_le hu
  rw [coe_toNNReal _ hS, NNReal.coe_div, NNReal.coe_ofNat, div_mul_eq_mul_div] at h
  simpa only [le_sub_comm] using h

/-- **The variance of a supremum** is at most the mean of
`⨆ s, ∑ i, ∫ (X s i (x i) - X s i y)₊² ∂P i`, if the functions `X s i` have their values in
intervals of a common length. The length does not enter. -/
theorem variance_iSup_sum_le_integral_iSup_sq_max (hb : 0 < b)
    (hXm : ∀ s i, Measurable (X s i))
    (hX : ∀ s i, ∀ᵐ y ∂P i, X s i y ∈ Icc (m s i) (m s i + b)) :
    Var[fun x ↦ ⨆ s, ∑ i, X s i (x i); Measure.pi P] ≤
      ∫ x, ⨆ s, ∑ i, ∫ y, max (X s i (x i) - X s i y) 0 ^ 2 ∂P i ∂Measure.pi P := by
  obtain ⟨C, hC⟩ := exists_ae_abs_iSup_sum_le hb hXm hX
  have hm : Measurable fun x : ∀ i, β i ↦ ⨆ s, ∑ i, X s i (x i) := .iSup fun s ↦ by fun_prop
  have hi : Integrable (fun x ↦ ⨆ s, ∑ i, X s i (x i)) (Measure.pi P) :=
    .of_bound hm.aestronglyMeasurable C hC
  lift b to ℝ≥0 using hb.le
  have hS : 0 ≤ ∫ x, ⨆ s, incr[X, s, x] ∂Measure.pi P := integral_nonneg fun x ↦
    Real.iSup_nonneg fun s ↦ Finset.sum_nonneg fun i _ ↦ integral_nonneg fun y ↦ sq_nonneg _
  have h := ((hasSubgammaMGF_integral_sub_iSup_sum_of_mem_Icc hb hXm hX).memLp_two_and_variance_le
    ((integrable_const _).sub hi) (by rw [integral_sub (integrable_const _) hi]; simp)).2
  rwa [coe_toNNReal _ hS, variance_const_sub hi.aestronglyMeasurable] at h

/-- **The variance proxy for centered functions**: the mean of
`⨆ s, ∑ i, ∫ (X s i (x i) - X s i y)₊² ∂P i` is at most the mean of `⨆ s, ∑ i, X s i (x i)²` plus
the largest variance of the sums, if the functions `X s i` are centered and bounded. -/
theorem integral_iSup_sum_integral_sq_max_le {c V : ℝ} (hXm : ∀ s i, Measurable (X s i))
    (hX : ∀ s i, ∀ᵐ y ∂P i, |X s i y| ≤ c) (hmean : ∀ s i, ∫ y, X s i y ∂P i = 0)
    (hV : ∀ s, ∑ i, ∫ y, X s i y ^ 2 ∂P i ≤ V) :
    ∫ x, ⨆ s, ∑ i, ∫ y, max (X s i (x i) - X s i y) 0 ^ 2 ∂P i ∂Measure.pi P ≤
      ∫ x, ⨆ s, ∑ i, X s i (x i) ^ 2 ∂Measure.pi P + V := by
  have hV0 : 0 ≤ V := (Finset.sum_nonneg fun i _ ↦ integral_nonneg fun y ↦ sq_nonneg _).trans
    (hV (Classical.arbitrary T))
  have hone (s : T) (i : ι) (u : ℝ) :
      ∫ y, max (u - X s i y) 0 ^ 2 ∂P i ≤ u ^ 2 + ∫ y, X s i y ^ 2 ∂P i := by
    have h2 : MemLp (X s i) 2 (P i) := .of_bound (hXm s i).aestronglyMeasurable c (hX s i)
    have h3 : Integrable (fun y ↦ u ^ 2 - 2 * u * X s i y) (P i) :=
      (integrable_const _).sub ((h2.integrable one_le_two).const_mul _)
    have h4 : ∫ y, (u ^ 2 - 2 * u * X s i y + X s i y ^ 2) ∂P i =
        u ^ 2 + ∫ y, X s i y ^ 2 ∂P i := by
      rw [integral_add h3 h2.integrable_sq, integral_sub (integrable_const _)
        ((h2.integrable one_le_two).const_mul _), integral_const_mul, hmean]
      simp
    refine (integral_mono_of_nonneg (.of_forall fun y ↦ sq_nonneg _) (h3.add h2.integrable_sq)
      (.of_forall fun y ↦ ?_)).trans_eq h4
    rcases max_choice (u - X s i y) 0 with h | h <;> simp only [h, Pi.add_apply] <;>
      nlinarith [sq_nonneg (u - X s i y)]
  have hbd : ∀ᵐ x ∂Measure.pi P, ∀ s, ∑ i, X s i (x i) ^ 2 ≤ Fintype.card ι * c ^ 2 := by
    have h := Measure.ae_pi_of_ae fun i ↦ ae_all_iff.2 fun s ↦ hX s i
    filter_upwards [h] with x hx s
    exact (Finset.sum_le_sum fun i _ ↦ sq_le_sq.2 ((hx i s).trans (le_abs_self c))).trans (by simp)
  have hi : Integrable (fun x ↦ ⨆ s, ∑ i, X s i (x i) ^ 2) (Measure.pi P) := by
    refine .of_bound (Measurable.iSup fun s ↦ by fun_prop).aestronglyMeasurable
      (Fintype.card ι * c ^ 2) (hbd.mono fun x hx ↦ ?_)
    rw [norm_of_nonneg (Real.iSup_nonneg fun s ↦ Finset.sum_nonneg fun i _ ↦ sq_nonneg _)]
    exact Real.iSup_le hx (by positivity)
  refine (integral_mono_of_nonneg (.of_forall fun x ↦ Real.iSup_nonneg fun s ↦
    Finset.sum_nonneg fun i _ ↦ integral_nonneg fun y ↦ sq_nonneg _) (hi.add (integrable_const V))
    (hbd.mono fun x hx ↦ ?_)).trans_eq (by rw [integral_add' hi (integrable_const V)]; simp)
  refine Real.iSup_le (fun s ↦ ?_) (add_nonneg (Real.iSup_nonneg fun s ↦
    Finset.sum_nonneg fun i _ ↦ sq_nonneg _) hV0)
  refine (Finset.sum_le_sum fun i _ ↦ hone s i (X s i (x i))).trans ?_
  rw [Finset.sum_add_distrib]
  exact add_le_add (le_ciSup (f := fun s ↦ ∑ i, X s i (x i) ^ 2)
    ⟨_, forall_mem_range.2 hx⟩ s) (hV s)

end Countable

end ProbabilityTheory

end
