/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.Tanh
import LeanMachineLearning.SpinGlasses.Panchenko.ParisiFormula.TerminalSecondMomentBound
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.FieldFunctionalConcavity
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.FieldOverlapPath
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.MonotonePathWeights
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.StepPathRefinement
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.TwoValuePath
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.FieldFunctionalVariation
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.MonotonePath
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.PartitionInvariantVariation
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.VariationalFormula

/-!
# Minimizers of the variational problem stay below one

The variational problem of the Ising perceptron is the infimum of `V(q) + S(q)` over the monotone
paths `q : (0, 1) → [0, 1]`, where `S` is the Ising entropy. This file proves that all minimizers
are at most a number `v < 1`, if `V` is Lipschitz in `L¹`. The number `v` depends only on the
Lipschitz constant.

The entropy is a supremum over field paths `h`. A field path with values at most `K` has second
moments at most `1 - exp (-K) < 1`. So at the points with `q > v = 1 - exp (-K)` it is best to take
`h ≥ K`. Hence the entropy decreases by at least `(K / 2) ∫ (q - v)⁺` if `q` is replaced by
`min q v`. For large `K` this is more than the change of `V`.

## Main results

* `SpinGlasses.IsStepPathVariation.stepPathConjugate_min_add_le`: the growth of the conjugate of a
  functional of step paths, in general.
* `SpinGlasses.fieldDerivSecondMoment_le_one_sub_exp_neg`: the bound of the second moments.
* `SpinGlasses.isingEntropy_min_add_le`: the growth of the entropy near `1`.
* `SpinGlasses.exists_lt_one_forall_ae_le_of_isMinimizer`: the bound of the minimizers.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set

namespace SpinGlasses

variable {L : ℕ → (ℕ → ℝ) → (ℕ → ℝ) → ℝ} {ρ : ℕ → (ℕ → ℝ) → (ℕ → ℝ) → ℕ → ℝ} {k : ℕ}
  {ζ h h' : ℕ → ℝ} {K T v : ℝ} {q : ℝ → ℝ}

/-- **The coefficient of a level decreases if the later values of the path increase.** The paths `h`
and `h'` are equal up to the level `p + 1`, and `h ≤ h'` at the later levels. -/
theorem IsOrderedStepPathVariation.le_of_forall_le {L : (ℕ → ℝ) → ℝ} {ρ : (ℕ → ℝ) → ℕ → ℝ}
    (H : IsOrderedStepPathVariation k ζ K L ρ) (hh : IsStepPath k ζ h) (hh' : IsStepPath k ζ h')
    (hK : h' k ≤ K)
    {p : ℕ} (hp : p < k) (heq : ∀ i, i ∉ Ioc (p + 1) k → h' i = h i) (hle : ∀ i, h i ≤ h' i) :
    ρ h' (p + 1) ≤ ρ h (p + 1) := by
  -- the values at the levels larger than `n` are replaced
  have hg (n : ℕ) : IsStepPath k ζ fun i => if i ≤ n then h i else h' i :=
    { weight_zero := hh.weight_zero
      weight_last := hh.weight_last
      strictMonoOn_weight := hh.strictMonoOn_weight
      value_zero := by simp [hh.value_zero]
      monotoneOn_value := fun i hi j hj hij => by
        have h1 := hh.monotoneOn_value hi hj hij
        have h2 := hh'.monotoneOn_value hi hj hij
        dsimp only
        split_ifs
        exacts [h1, h1.trans (hle j), by omega, h2] }
  have hgK (n : ℕ) : (if k ≤ n then h k else h' k) ≤ K := by
    split_ifs
    exacts [(hle k).trans hK, hK]
  have hstep (n : ℕ) (hn : p + 1 + n ≤ k) : ρ h' (p + 1) ≤
      ρ (fun i => if i ≤ p + 1 + n then h i else h' i) (p + 1) := by
    induction n with
    | zero =>
      refine le_of_eq (congrArg (ρ · (p + 1)) (funext fun i => ?_))
      split_ifs with hi
      exacts [heq i fun h => absurd h.1 (not_lt.2 hi), rfl]
    | succ n ih =>
      refine (ih (by omega)).trans (H.le_of_eq_off (hg _) (hg _) (hgK _) hn
        (fun i hi => ?_) ?_ (by omega))
      · simp only [show i ≤ p + 1 + n ↔ i ≤ p + 1 + (n + 1) by omega]
      · simp only [le_refl, ite_true, show ¬p + 1 + (n + 1) ≤ p + 1 + n by omega, ite_false, hle]
  refine (hstep (k - (p + 1)) (by omega)).trans_eq (congrArg (ρ · (p + 1)) (funext fun i => ?_))
  split_ifs with hi
  exacts [rfl, heq i fun h => hi (by have := h.2; omega)]

/-- A step path can be replaced by its maximum with `K ≥ 0` to the right of a point `x`. -/
theorem exists_isStepPath_eq_ite_max (hh : IsStepPath k ζ h) (hK : 0 ≤ K) (x : ℝ) :
    ∃ (N : ℕ) (ξ g : ℕ → ℝ), IsStepPath N ξ g ∧ ∀ u ∈ Ico (0 : ℝ) 1,
      stepPath N ξ g u = if x ≤ u then max (stepPath k ζ h u) K else stepPath k ζ h u := by
  obtain ⟨k', ζ', b', hb', hbu⟩ := exists_isStepPath_eq_ite_le hK x
  obtain ⟨N, ξ, a, b, ha, hb, -, -, he, he'⟩ := exists_common_refinement hh hb'
  refine ⟨N, ξ, _, ha.max hb, fun u hu => ?_⟩
  obtain ⟨i, hi, hui⟩ := ha.exists_mem_Ico hu
  have h1 := ha.stepPath_of_mem_Ico hi hui
  have h2 := hb.stepPath_of_mem_Ico hi hui
  rw [he u hu] at h1
  rw [he' u hu, hbu u hu] at h2
  rw [(ha.max hb).stepPath_of_mem_Ico hi hui, ← h1, ← h2]
  split_ifs
  exacts [rfl, max_eq_left (hh.stepPath_nonneg u)]

/-- **The growth of the conjugate above a bound of the first variation.** Suppose that the
coefficients of the first variation of `L` are at most `v` at all levels at which the path is at
most `K`. Then the conjugate decreases by at least `(K / 2) ∫ (q - v)⁺` if `q` is replaced by
`min q v`. -/
theorem IsStepPathVariation.stepPathConjugate_min_add_le (H : IsStepPathVariation L ρ) (hK : 0 ≤ K)
    (hv : ∀ {k : ℕ} {ζ h : ℕ → ℝ}, IsStepPath k ζ h → ∀ p < k, h (p + 1) ≤ K →
      ρ k ζ h (p + 1) ≤ v) (hq : IsMonotonePath T q) :
    stepPathConjugate L (fun u => min (q u) v) +
        ((K / 2 * ∫ u in (0 : ℝ)..1, max (q u - v) 0 : ℝ) : EReal) ≤ stepPathConjugate L q := by
  have hqi := hq.intervalIntegrable
  have hc (c : ℝ) : IntervalIntegrable (fun _ => c) volume 0 1 := intervalIntegrable_const
  have hqv : IntervalIntegrable (fun u => min (q u) v) volume 0 1 :=
    ⟨hqi.1.inf (integrable_const v), hqi.2.inf (integrable_const v)⟩
  have hqs := hqi.sub (hc v)
  have hqp : IntervalIntegrable (fun u => max (q u - v) 0) volume 0 1 :=
    ⟨hqs.1.sup (integrable_const 0), hqs.2.sup (integrable_const 0)⟩
  refine (EReal.le_sub_iff_add_le (.inl (EReal.coe_ne_bot _)) (.inl (EReal.coe_ne_top _))).1
    (iSup₂_le fun k ζ => iSup₂_le fun h hh =>
      (EReal.le_sub_iff_add_le (.inl (EReal.coe_ne_bot _)) (.inl (EReal.coe_ne_top _))).2 ?_)
  obtain ⟨N, ξ, g, hg, hgu⟩ := exists_isStepPath_eq_ite_max hh hK
    (((volume.restrict (Ioo 0 1)).map q).real (Iic v))
  rw [← EReal.coe_add]
  refine (EReal.coe_le_coe_iff.2 ?_).trans (le_stepPathConjugate L q hg)
  have h1 := H.le_sub_integral hg hh
  have hi := (H.intervalIntegrable_mul hg hh).sub (H.intervalIntegrable_mul hg hg)
  simp only [← sub_mul] at hi
  have hl := ((hh.intervalIntegrable_mul hqv).add (hqp.const_mul K)).sub
    (hg.intervalIntegrable_mul hqi)
  have h2 : ∫ u in (0 : ℝ)..1, (stepPath k ζ h u * min (q u) v + K * max (q u - v) 0 -
      stepPath N ξ g u * q u) ≤
      ∫ u in (0 : ℝ)..1, (stepPath k ζ h u - stepPath N ξ g u) * stepPathVariation ρ N ξ g u := by
    refine intervalIntegral.integral_mono_ae_restrict zero_le_one hl hi ?_
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
    filter_upwards [hq.ae_measureReal_Iic_le_iff v, ae_restrict_mem measurableSet_Ioo] with u hxu hu
    have hu' : u ∈ Ico (0 : ℝ) 1 := ⟨hu.1.le, hu.2⟩
    by_cases hvu : v < q u
    · obtain ⟨i, hi, hui⟩ := hg.exists_mem_Ico hu'
      have hgv := hgu u hu'
      rw [ite_eq_left (hxu.2 hvu)] at hgv
      rw [H.stepPathVariation_of_mem_Ico hg hi hui, min_eq_right hvu.le,
        max_eq_left (sub_nonneg.2 hvu.le)]
      have h3 := mul_le_mul_of_nonneg_right (hgv.symm ▸ le_max_right _ _ : K ≤ stepPath N ξ g u)
        (sub_nonneg.2 hvu.le)
      have h4 : (stepPath N ξ g u - stepPath k ζ h u) * ρ N ξ g (i + 1) ≤
          (stepPath N ξ g u - stepPath k ζ h u) * v := by
        rcases le_total K (stepPath k ζ h u) with hKh | hKh
        · simp [hgv, max_eq_left hKh]
        · rw [max_eq_right hKh] at hgv
          refine mul_le_mul_of_nonneg_left (hv hg i hi ?_) (by rw [hgv]; exact sub_nonneg.2 hKh)
          rw [← hg.stepPath_of_mem_Ico hi hui, hgv]
      linarith
    · rw [hgu u hu', ite_eq_right (hxu.not.2 hvu), min_eq_left (not_lt.1 hvu),
        max_eq_right (sub_nonpos.2 (not_lt.1 hvu))]
      simp
  rw [intervalIntegral.integral_sub ((hh.intervalIntegrable_mul hqv).add (hqp.const_mul K))
    (hg.intervalIntegrable_mul hqi), intervalIntegral.integral_add (hh.intervalIntegrable_mul hqv)
      (hqp.const_mul K), intervalIntegral.integral_const_mul] at h2
  linarith

/-- The second moment of the field recursion at the last level. -/
private theorem fieldDerivSecondMoment_last_le (hh : IsStepPath k ζ h) :
    fieldDerivSecondMoment k ζ h k ≤ 1 - Real.exp (-h k) := by
  have hL := Real.lipschitzWith_log_cosh
  have h1 := parisiDerivSecondMoment_log_cosh_le 0 (fun p => √(h (p + 1) - h p))
    (fun p hp => ⟨hh.weight_nonneg hp.le, hh.weight_le_one hp.le⟩) 0
  have h2 : ∑ p ∈ Finset.range k, √(h (p + 1) - h p) ^ 2 = h k := by
    rw [Finset.sum_congr rfl fun p hp => Real.sq_sqrt (sub_nonneg.2 (hh.monotoneOn_value
      (mem_Iic.2 (Finset.mem_range.1 hp).le) (mem_Iic.2 (Finset.mem_range.1 hp)) p.le_succ)),
      Finset.sum_range_sub, hh.value_zero, sub_zero]
  have h3 (x : ℝ) : Real.log (2 * Real.cosh (x + 0)) = Real.log (Real.cosh x) + Real.log 2 := by
    rw [add_zero, Real.log_mul two_ne_zero (Real.cosh_pos x).ne', add_comm]
  simp only [h3, parisiDerivSecondMoment_add_const hL.continuous.measurable hL.isBigO_one_add_abs]
    at h1
  simpa [h2, fieldDerivSecondMoment_def] using h1

/-- **The second moments of the field recursion at the levels with a field at most `K`** are at most
`1 - exp (-K)`, whatever the field is at the later levels. -/
theorem fieldDerivSecondMoment_le_one_sub_exp_neg (hh : IsStepPath k ζ h) {p : ℕ} (hp : p < k)
    (hK : h (p + 1) ≤ K) : fieldDerivSecondMoment k ζ h (p + 1) ≤ 1 - Real.exp (-K) := by
  -- the field at the later levels is replaced by its value at the level `p + 1`
  set g : ℕ → ℝ := fun i => if i ≤ k then min (h i) (h (p + 1)) else h i with hgd
  have hgk (i : ℕ) (hi : i ≤ k) : g i = min (h i) (h (p + 1)) := ite_eq_left hi
  have hp1 : p + 1 ∈ Iic k := hp
  have hg : IsStepPath k ζ g :=
    { weight_zero := hh.weight_zero
      weight_last := hh.weight_last
      strictMonoOn_weight := hh.strictMonoOn_weight
      value_zero := by
        rw [hgk 0 k.zero_le, hh.value_zero, min_eq_left (hh.value_nonneg hp)]
      monotoneOn_value := fun i hi j hj hij => by
        rw [hgk i hi, hgk j hj]
        exact min_le_min_right _ (hh.monotoneOn_value hi hj hij) }
  have hgT : g k = h (p + 1) :=
    (hgk k le_rfl).trans (min_eq_right (hh.monotoneOn_value hp1 self_mem_Iic hp))
  have h1 := (isOrderedStepPathVariation_isingFieldFunctional k ζ (h k)).le_of_forall_le hg hh
    le_rfl hp (fun i hi => ?_) fun i => ?_
  · have h2 := (isStepPathVariation_isingFieldFunctional.isStepPath hg).monotoneOn_value hp1
      self_mem_Iic hp
    simp only [p.succ_ne_zero, (Nat.zero_lt_of_lt hp).ne', ite_false] at h2
    refine h1.trans (h2.trans ((fieldDerivSecondMoment_last_le hg).trans ?_))
    rw [hgT]
    exact sub_le_sub_left (Real.exp_le_exp.2 (neg_le_neg hK)) 1
  · dsimp only [g]
    split_ifs with hik
    · exact (min_eq_left (hh.monotoneOn_value hik hp1 (by
        by_contra hip; exact hi ⟨not_le.1 hip, hik⟩))).symm
    · rfl
  · dsimp only [g]
    split_ifs
    exacts [min_le_left _ _, le_rfl]

/-- **The growth of the entropy near one.** If the path `q` is replaced by `min q v` with
`v = 1 - exp (-K)`, then the entropy decreases by at least `(K / 2) ∫ (q - v)⁺`. -/
theorem isingEntropy_min_add_le (hK : 0 ≤ K) (hq : IsMonotonePath T q) :
    isingEntropy (fun u => min (q u) (1 - Real.exp (-K))) +
        ((K / 2 * ∫ u in (0 : ℝ)..1, max (q u - (1 - Real.exp (-K))) 0 : ℝ) : EReal) ≤
      isingEntropy q :=
  isStepPathVariation_isingFieldFunctional.stepPathConjugate_min_add_le hK
    (fun hh _ hp hpK => fieldDerivSecondMoment_le_one_sub_exp_neg hh hp hpK) hq

/-- **All minimizers stay below a number** `v < 1`. The functional `V` of monotone paths is
Lipschitz in `L¹` with the constant `C`, and `v` depends only on `C`. If `V + S` attains its minimum
over the monotone paths `(0, 1) → [0, 1]` at `p`, then `p ≤ v` almost everywhere. -/
theorem exists_lt_one_forall_ae_le_of_isMinimizer {C : ℝ} (hC : 0 ≤ C) : ∃ v ∈ Ico (0 : ℝ) 1,
    ∀ {V : (ℝ → ℝ) → ℝ} {p : ℝ → ℝ}, (∀ q q', IsMonotonePath 1 q → IsMonotonePath 1 q' →
      |V q' - V q| ≤ C * ∫ u in (0 : ℝ)..1, |q' u - q u|) → IsMonotonePath 1 p →
      (∀ q, IsMonotonePath 1 q → (V p : EReal) + isingEntropy p ≤ V q + isingEntropy q) →
        ∀ᵐ u ∂volume.restrict (Ioo 0 1), p u ≤ v := by
  set K := 2 * C + 2 with hK
  have hK0 : 0 < K := by positivity
  have hv0 : 0 ≤ 1 - Real.exp (-K) := sub_nonneg.2 (Real.exp_le_one_iff.2 (neg_nonpos.2 hK0.le))
  refine ⟨1 - Real.exp (-K), ⟨hv0, sub_lt_self _ (Real.exp_pos _)⟩, fun {V p} hV hp hmin => ?_⟩
  have hm : IsMonotonePath 1 fun u => min (p u) (1 - Real.exp (-K)) :=
    ⟨fun u hu w hw huw => min_le_min_right _ (hp.monotoneOn hu hw huw), fun u hu =>
      ⟨le_min (hp.mem_Icc u hu).1 hv0, (min_le_left _ _).trans (hp.mem_Icc u hu).2⟩⟩
  have hS := isingEntropy_min_add_le hK0.le hp
  have hSp : isingEntropy p ≠ ⊤ := fun htop => by
    have h0 := hmin (fun _ => 0) ⟨monotoneOn_const, fun _ _ => ⟨le_rfl, zero_le_one⟩⟩
    rw [htop, isingEntropy_zero, add_zero, EReal.coe_add_top] at h0
    exact EReal.coe_ne_top _ (top_le_iff.1 h0)
  have h1 := hmin _ hm
  have h2 := hV _ _ hp hm
  have hpos (u : ℝ) :
      |min (p u) (1 - Real.exp (-K)) - p u| = max (p u - (1 - Real.exp (-K))) 0 := by
    rcases le_total (p u) (1 - Real.exp (-K)) with h | h
    · rw [min_eq_left h, sub_self, abs_zero, max_eq_right (sub_nonpos.2 h)]
    · rw [min_eq_right h, max_eq_left (sub_nonneg.2 h), abs_sub_comm, abs_of_nonneg
        (sub_nonneg.2 h)]
  simp only [hpos] at h2
  have hint : IntervalIntegrable (fun u => max (p u - (1 - Real.exp (-K))) 0) volume 0 1 := by
    have h := hp.intervalIntegrable.sub (intervalIntegrable_const (c := 1 - Real.exp (-K)))
    exact ⟨h.1.sup (integrable_const 0), h.2.sup (integrable_const 0)⟩
  set I := ∫ u in (0 : ℝ)..1, max (p u - (1 - Real.exp (-K))) 0 with hI
  -- the integral of the part above `v` is zero
  have hI0 : I ≤ 0 := by
    have h3 := ne_bot_of_le_ne_bot EReal.zero_ne_bot (isingEntropy_nonneg p)
    have h4 := ne_bot_of_le_ne_bot EReal.zero_ne_bot
      (isingEntropy_nonneg fun u => min (p u) (1 - Real.exp (-K)))
    have h5 : isingEntropy (fun u => min (p u) (1 - Real.exp (-K))) ≠ ⊤ := fun htop => by
      rw [htop, EReal.top_add_coe] at hS
      exact hSp (top_le_iff.1 hS)
    lift isingEntropy p to ℝ using ⟨hSp, h3⟩ with a
    lift isingEntropy (fun u => min (p u) (1 - Real.exp (-K))) to ℝ using ⟨h5, h4⟩ with b
    norm_cast at hS h1
    have := (abs_le.1 h2).2
    rw [hK] at hS
    linarith
  have h6 : (fun u => max (p u - (1 - Real.exp (-K))) 0) =ᵐ[volume.restrict (Ioo 0 1)] 0 := by
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo] at hI
    refine (integral_eq_zero_iff_of_nonneg (fun u => le_max_right _ _) ?_).1
      (hI ▸ hI0.antisymm (hI ▸ integral_nonneg fun u => le_max_right _ _))
    exact hint.1.mono_set Ioo_subset_Ioc_self
  exact h6.mono fun u hu => sub_nonpos.1 ((le_max_left _ _).trans_eq hu)

end SpinGlasses
