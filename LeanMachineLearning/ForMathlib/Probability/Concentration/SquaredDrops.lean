/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.Pi
public import TauCeti.Probability.Moments.SubGamma
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Function.EssSup
import LeanMachineLearning.ForMathlib.Probability.OneSidedEfronStein
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Integral.Pi
import TauCeti.Probability.Concentration.EntropyMethod.BoundedDifferences

/-!
# The upper tail under a bound for the squared drops

Let `f` be a function of independent variables. Replace the variables one at a time, `x i` by `y i`,
and let the squares of the drops of `f` add up to at most `v` for almost all `x` and `y`. Then the
upper tail of `f` is sub-Gaussian with variance proxy `v`.

`TauCeti.hasSubgammaMGF_of_sum_sq_le` has this conclusion if the drops are measured from measurable
functions `g i ≤ f` that do not depend on the coordinate `i`. We apply it to the essential infimum
of `f` over the coordinate `i`. So `f` only has to be measurable, and nothing has to be chosen.

## Main results

* `ProbabilityTheory.hasSubgammaMGF_sub_integral_pi_of_sum_sq_max_le`: the exponential moments.
* `ProbabilityTheory.measureReal_integral_add_le_of_sum_sq_max_le`: the tail bound.

## References

* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities*, Oxford University Press
  (2013), Theorem 6.7.
-/

open Function MeasureTheory Set
open scoped NNReal

public section

/-- The essential infimum of a measurable family of functions is a measurable function of the
parameter. -/
theorem Measurable.essInf_prodMk_left {X Y β : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [CompleteLinearOrder β] [TopologicalSpace β] [OrderTopology β] [SecondCountableTopology β]
    [MeasurableSpace β] [BorelSpace β] {f : X × Y → β} (hf : Measurable f) (ν : Measure Y)
    [SFinite ν] : Measurable fun x ↦ essInf (fun y ↦ f (x, y)) ν := by
  refine measurable_of_Ici fun c ↦ ?_
  have h : (fun x ↦ essInf (fun y ↦ f (x, y)) ν) ⁻¹' Ici c =
      {x | ν (Prod.mk x ⁻¹' (f ⁻¹' Iio c)) = 0} := by
    ext x
    have hae : ν (Prod.mk x ⁻¹' (f ⁻¹' Iio c)) = 0 ↔ ∀ᵐ y ∂ν, c ≤ f (x, y) := by
      simp only [ae_iff, not_le]
      rfl
    refine Iff.trans ⟨fun h ↦ ?_, fun h ↦ le_essInf_of_ae_le c h⟩ hae.symm
    filter_upwards [ae_essInf_le (f := fun y ↦ f (x, y)) (μ := ν)] with y hy using le_trans h hy
  rw [h]
  exact measurable_measure_prodMk_left (hf measurableSet_Iio) (measurableSet_singleton 0)

namespace ProbabilityTheory

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*} [∀ i, MeasurableSpace (α i)]
  {P : ∀ i, Measure (α i)} [∀ i, IsProbabilityMeasure (P i)] {f : (∀ i, α i) → ℝ} {v : ℝ≥0}

/-- A predicate holds almost everywhere if it holds along almost every section that varies one
coordinate. -/
private theorem ae_pi_of_ae_ae_update (i : ι) {p : (∀ i, α i) → Prop}
    (hp : MeasurableSet {x | p x})
    (h : ∀ᵐ x ∂Measure.pi P, ∀ᵐ t ∂P i, p (update x i t)) : ∀ᵐ x ∂Measure.pi P, p x := by
  have hu := TauCeti.measurePreserving_update_prod_pi P i
  rw [← hu.map_eq, ae_map_iff hu.aemeasurable hp]
  exact (Measure.ae_prod_iff_ae_ae (hu.measurable hp)).2 h

omit [DecidableEq ι] in
/-- Bounds for the drops towards almost every point pass to the essential infima. -/
private theorem sum_sq_sub_le_of_forall_lt {a c : ℝ} {e : ι → ℝ} {F : ∀ i, α i → ℝ}
    (he : ∀ i, e i ≤ a) (hF : ∀ i, ∀ ε > 0, P i {t | F i t < e i + ε} ≠ 0)
    (h : ∀ᵐ y ∂Measure.pi P, ∑ i, max (a - F i (y i)) 0 ^ 2 ≤ c) : ∑ i, (a - e i) ^ 2 ≤ c := by
  have key (ε : ℝ) (hε : 0 < ε) : ∑ i, max (a - (e i + ε)) 0 ^ 2 ≤ c := by
    have hpos : Measure.pi P (univ.pi fun i ↦ {t | F i t < e i + ε}) ≠ 0 := by
      rw [Measure.pi_pi]
      exact Finset.prod_ne_zero_iff.2 fun i _ ↦ hF i ε hε
    obtain ⟨y, hy, hyc⟩ := ((frequently_ae_mem_iff.2 hpos).and_eventually h).exists
    refine le_trans (Finset.sum_le_sum fun i _ ↦ ?_) hyc
    have hi : F i (y i) < e i + ε := hy i (mem_univ i)
    exact pow_le_pow_left₀ (le_max_right _ _) (max_le_max_right 0 (by linarith)) 2
  have hlim : Filter.Tendsto (fun ε : ℝ ↦ ∑ i, max (a - (e i + ε)) 0 ^ 2)
      (nhdsWithin 0 (Ioi 0)) (nhds (∑ i, max (a - (e i + 0)) 0 ^ 2)) :=
    (Continuous.tendsto (by fun_prop) 0).mono_left nhdsWithin_le_nhds
  have h0 := le_of_tendsto hlim (eventually_mem_nhdsWithin.mono key)
  simpa [max_eq_left (sub_nonneg.2 (he _))] using h0

/-- **The upper tail under a bound for the squared drops** (Boucheron, Lugosi and Massart, Theorem
6.7, where the drop is measured from the infimum over the coordinate). Let the squares of the drops
of `f`, when the coordinate `x i` is replaced by `y i`, add up to at most `v` for almost all `x` and
`y`. Then `E exp (t (f - E f)) ≤ exp (v t² / 2)` for `t ≥ 0`. -/
theorem hasSubgammaMGF_sub_integral_pi_of_sum_sq_max_le (hf : Measurable f)
    (h : ∀ᵐ x ∂Measure.pi P, ∀ᵐ y ∂Measure.pi P,
      ∑ i, max (f x - f (update x i (y i))) 0 ^ 2 ≤ v) :
    TauCeti.HasSubgammaMGF (fun x ↦ f x - ∫ y, f y ∂Measure.pi P) v 0 (Measure.pi P) := by
  have hfi : Integrable f (Measure.pi P) := by
    have h2 := memLp_and_variance_pi_le_integral_of_sum_sq_max_le hf (integrable_const (v : ℝ)) h
    exact h2.1.integrable one_le_two
  set e : ι → (∀ i, α i) → EReal := fun i x ↦ essInf (fun t ↦ (f (update x i t) : EReal)) (P i)
    with he
  have hem (i : ι) : Measurable (e i) := by
    refine Measurable.essInf_prodMk_left
      (f := fun q : (∀ i, α i) × α i ↦ (f (update q.1 i q.2) : EReal)) ?_ (P i)
    exact measurable_coe_real_ereal.comp (hf.comp measurable_update')
  have hei (i : ι) (x : ∀ i, α i) (y : α i) : e i (update x i y) = e i x := by
    simp only [he, update_idem]
  -- the essential infimum is a lower bound of `f`
  have hle : ∀ᵐ x ∂Measure.pi P, ∀ i, e i x ≤ f x := by
    refine ae_all_iff.2 fun i ↦ ae_pi_of_ae_ae_update i
      (measurableSet_le (hem i) (measurable_coe_real_ereal.comp hf)) (.of_forall fun x ↦ ?_)
    simp only [hei]
    exact ae_essInf_le
  -- it is finite, as the drops are bounded
  have hge : ∀ᵐ x ∂Measure.pi P, ∀ i, ((f x - √v : ℝ) : EReal) ≤ e i x := by
    filter_upwards [h] with x hx i
    have h1 : ∀ᵐ y ∂Measure.pi P, f x - √v ≤ f (update x i (y i)) := hx.mono fun y hy ↦ by
      have h2 := (Finset.single_le_sum (f := fun i ↦ max (f x - f (update x i (y i))) 0 ^ 2)
        (fun i _ ↦ sq_nonneg _) (Finset.mem_univ i)).trans hy
      linarith [le_max_left (f x - f (update x i (y i))) 0, Real.le_sqrt_of_sq_le h2]
    have hs : MeasurableSet {t | f x - √v ≤ f (update x i t)} :=
      measurableSet_le measurable_const (hf.comp (measurable_update x))
    refine le_essInf_of_ae_le _ ?_
    have hev := measurePreserving_eval P i
    rw [Filter.EventuallyLE, ← hev.map_eq]
    simp only [EReal.coe_le_coe_iff]
    exact (ae_map_iff hev.aemeasurable hs).2 h1
  have hreal : ∀ᵐ x ∂Measure.pi P, ∀ i, ((e i x).toReal : EReal) = e i x := by
    filter_upwards [hle, hge] with x h1 h2 i
    exact EReal.coe_toReal (ne_top_of_le_ne_top (EReal.coe_ne_top _) (h1 i))
      (ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) (h2 i))
  have hle' : ∀ᵐ x ∂Measure.pi P, ∀ i, (e i x).toReal ≤ f x := by
    filter_upwards [hle, hreal] with x h1 h2 i
    exact EReal.coe_le_coe_iff.1 ((h2 i).le.trans (h1 i))
  refine TauCeti.hasSubgammaMGF_of_sum_sq_le hfi (g := fun i x ↦ (e i x).toReal)
    (fun i ↦ (hem i).ereal_toReal) (fun i x y ↦ by rw [hei]) hle' ?_
  filter_upwards [h, hle', hreal] with x hx h1 h2
  refine sum_sq_sub_le_of_forall_lt (F := fun i t ↦ f (update x i t)) h1 (fun i ε hε h0 ↦ ?_) hx
  have h3 : (((e i x).toReal + ε : ℝ) : EReal) ≤ e i x := by
    refine le_essInf_of_ae_le _ ?_
    simp only [Filter.EventuallyLE, EReal.coe_le_coe_iff, ae_iff, not_le]
    exact h0
  have h4 := EReal.coe_le_coe_iff.1 (h3.trans (h2 i).ge)
  linarith

/-- **The upper tail under a bound for the squared drops** (Boucheron, Lugosi and Massart, Theorem
6.7): `P (f ≥ E f + t) ≤ exp (-t² / (2 v))` for `t ≥ 0`. -/
theorem measureReal_integral_add_le_of_sum_sq_max_le (hf : Measurable f)
    (h : ∀ᵐ x ∂Measure.pi P, ∀ᵐ y ∂Measure.pi P,
      ∑ i, max (f x - f (update x i (y i))) 0 ^ 2 ≤ v) {t : ℝ} (ht : 0 ≤ t) :
    (Measure.pi P).real {x | ∫ y, f y ∂Measure.pi P + t ≤ f x} ≤ Real.exp (-t ^ 2 / (2 * v)) := by
  simpa [le_sub_iff_add_le', neg_div] using
    (hasSubgammaMGF_sub_integral_pi_of_sum_sq_max_le hf h).measureReal_ge_le ht

end ProbabilityTheory

end
