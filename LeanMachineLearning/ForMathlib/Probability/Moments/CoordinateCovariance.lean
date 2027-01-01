/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.InformationTheory.Hamming
public import Mathlib.Probability.Moments.Covariance
import LeanMachineLearning.ForMathlib.MeasureTheory.Constructions.PiExchangeCoordinate
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.PiUpdate
import LeanMachineLearning.ForMathlib.Order.ConditionallyCompleteLattice.RealSupBounds

/-!
# The covariance of two functions of independent variables

Let `f` and `g` be functions on a product of probability spaces, and let `g` change by at most `c i`
when the coordinate `i` is changed. Then `|Cov (f, g)|` is at most half the sum over `i` of `c i`
times the mean change of `f` when the coordinate `i` is resampled. So the changes of `f` only need
to be small on average.

The proof replaces the coordinates of the argument of `g` by those of an independent point, one
after the other. Each step changes its sign if the two points exchange the coordinate `i`.

If `f` is the indicator of a set `A` and `g` is the distance to `A`, the product `f g` vanishes.
This gives an upper bound for the mean distance to `A` in terms of the influences.

## Main results

* `MeasureTheory.abs_covariance_pi_le_half_sum`: the bound for the covariance.
* `MeasureTheory.measureReal_mul_integral_le_half_sum`: the mean distance to a set.
* `abs_iInf_hammingDist_sub_update_le`: the Hamming distance to a set satisfies the hypothesis with
  `c i = 1`.

## References

* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities*, Oxford University Press
  (2013), Exercise 9.12.
* M. Talagrand, *Concentration and influences*, Israel J. Math. 111 (1999), 275--284.
-/

public section

open Finset Function MeasureTheory ProbabilityTheory

namespace MeasureTheory

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {X : ι → Type*} [∀ i, MeasurableSpace (X i)]
  (P : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (P i)]

variable {f g : (∀ i, X i) → ℝ} {c : ι → ℝ}

/-- The mean change of `f` when the coordinate `i` is resampled, as an integral over two independent
points. -/
private theorem integral_prod_abs_sub_update (hf : Integrable f (Measure.pi P)) (i : ι) :
    Integrable (fun z : (∀ i, X i) × (∀ i, X i) ↦ |f z.1 - f (update z.1 i (z.2 i))|)
        ((Measure.pi P).prod (Measure.pi P)) ∧
      ∫ z : (∀ i, X i) × (∀ i, X i), |f z.1 - f (update z.1 i (z.2 i))|
          ∂(Measure.pi P).prod (Measure.pi P) =
        ∫ x, ∫ t, |f x - f (update x i t)| ∂P i ∂Measure.pi P := by
  have h1 : Integrable (fun p : (∀ i, X i) × X i ↦ |f p.1 - f (update p.1 i p.2)|)
      ((Measure.pi P).prod (P i)) :=
    ((hf.comp_fst (P i)).sub (integrable_update_pi P i hf)).abs
  have h2 : MeasurePreserving (Prod.map id (eval i))
      ((Measure.pi P).prod (Measure.pi P)) ((Measure.pi P).prod (P i)) :=
    (MeasurePreserving.id _).prod (measurePreserving_eval P i)
  refine ⟨h2.integrable_comp_of_integrable h1, ?_⟩
  rw [← integral_prod _ h1, ← h2.map_eq, integral_map h2.aemeasurable
    (h2.map_eq ▸ h1.aestronglyMeasurable)]
  rfl

omit [Fintype ι] [∀ i, MeasurableSpace (X i)] in
/-- Exchanging the coordinate `i` of two points exchanges the two mixed points which differ in this
coordinate. -/
private theorem piecewise_update_update {i : ι} {s : Finset ι} (hi : i ∉ s) (x y : ∀ i, X i) :
    s.piecewise (update y i (x i)) (update x i (y i)) = (insert i s).piecewise y x ∧
      (insert i s).piecewise (update y i (x i)) (update x i (y i)) = s.piecewise y x := by
  constructor <;> funext j <;> rcases eq_or_ne j i with rfl | hj
  · simp [Finset.piecewise, hi]
  · simp [Finset.piecewise, hj]
  · simp [Finset.piecewise, hi]
  · simp [Finset.piecewise, hj]

/-- One step of the exchange: a difference `D` that changes its sign when the coordinate `i` of the
two points is exchanged. -/
private theorem abs_integral_mul_le_of_update_update (hf : Integrable f (Measure.pi P)) {i : ι}
    {a : ℝ} {D : (∀ i, X i) × (∀ i, X i) → ℝ}
    (hDm : AEStronglyMeasurable D ((Measure.pi P).prod (Measure.pi P))) (hD : ∀ z, |D z| ≤ a)
    (hswap : ∀ z, D (update z.1 i (z.2 i), update z.2 i (z.1 i)) = -D z) :
    |∫ z, f z.1 * D z ∂(Measure.pi P).prod (Measure.pi P)| ≤
      a * (∫ x, ∫ t, |f x - f (update x i t)| ∂P i ∂Measure.pi P) / 2 := by
  set Q := (Measure.pi P).prod (Measure.pi P)
  have hσ := measurePreserving_exchange_coordinate P i
  have h1 : Integrable (fun z : (∀ i, X i) × (∀ i, X i) ↦ f z.1 * D z) Q :=
    (hf.comp_fst _).mul_bdd hDm (.of_forall hD)
  obtain ⟨h2, h3⟩ := integral_prod_abs_sub_update P hf i
  have h4 : ∫ z, f z.1 * D z ∂Q = -∫ z, f (update z.1 i (z.2 i)) * D z ∂Q := by
    rw [← integral_neg]
    have h := integral_map (f := fun z ↦ f z.1 * D z) hσ.aemeasurable
      (by rw [hσ.map_eq]; exact h1.aestronglyMeasurable)
    rw [hσ.map_eq] at h
    refine h.trans (integral_congr_ae (.of_forall fun z ↦ by simp only [hswap, mul_neg]))
  have h5 : Integrable (fun z : (∀ i, X i) × (∀ i, X i) ↦ f (update z.1 i (z.2 i)) * D z) Q := by
    refine (hσ.integrable_comp_of_integrable h1).neg.congr (.of_forall fun z ↦ ?_)
    simp only [Pi.neg_apply, comp_def, hswap, mul_neg, neg_neg]
  have h6 : 2 * ∫ z, f z.1 * D z ∂Q = ∫ z, (f z.1 - f (update z.1 i (z.2 i))) * D z ∂Q := by
    simp only [sub_mul]
    rw [integral_sub h1 h5]
    linarith
  have h7 : |∫ z, (f z.1 - f (update z.1 i (z.2 i))) * D z ∂Q| ≤
      a * ∫ x, ∫ t, |f x - f (update x i t)| ∂P i ∂Measure.pi P := by
    rw [← h3, ← integral_const_mul]
    refine abs_integral_le_integral_abs.trans (integral_mono_of_nonneg
      (.of_forall fun z ↦ abs_nonneg _) (h2.const_mul _) (.of_forall fun z ↦ ?_))
    simp only [abs_mul]
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (hD z) (abs_nonneg _)
  rw [← h6, abs_mul, abs_two] at h7
  linarith

/-- The coordinates in `s` are replaced one after the other. -/
private theorem abs_integral_mul_sub_piecewise_le (hf : Integrable f (Measure.pi P))
    (hg : AEStronglyMeasurable g (Measure.pi P))
    (hc : ∀ i x t, |g x - g (update x i t)| ≤ c i) (s : Finset ι) :
    AEStronglyMeasurable (fun z : (∀ i, X i) × (∀ i, X i) ↦ g (s.piecewise z.2 z.1))
        ((Measure.pi P).prod (Measure.pi P)) ∧
      (∀ x y, |g x - g (s.piecewise y x)| ≤ ∑ i ∈ s, c i) ∧
      |∫ z, f z.1 * (g z.1 - g (s.piecewise z.2 z.1)) ∂(Measure.pi P).prod (Measure.pi P)| ≤
        (∑ i ∈ s, c i * ∫ x, ∫ t, |f x - f (update x i t)| ∂P i ∂Measure.pi P) / 2 := by
  set Q := (Measure.pi P).prod (Measure.pi P)
  have hg1 : AEStronglyMeasurable (fun z : (∀ i, X i) × (∀ i, X i) ↦ g z.1) Q := hg.comp_fst
  have hf1 : Integrable (fun z : (∀ i, X i) × (∀ i, X i) ↦ f z.1) Q := hf.comp_fst _
  induction s using Finset.induction_on with
  | empty => simpa using hg1
  | insert i s hi ih =>
    obtain ⟨hm, hb, hle⟩ := ih
    have hm' : AEStronglyMeasurable
        (fun z : (∀ i, X i) × (∀ i, X i) ↦ g ((insert i s).piecewise z.2 z.1)) Q := by
      have := hm.comp_measurePreserving (measurePreserving_exchange_coordinate P i)
      simpa only [comp_def, (piecewise_update_update hi _ _).1] using this
    have hD (x y : ∀ i, X i) : |g (s.piecewise y x) - g ((insert i s).piecewise y x)| ≤ c i := by
      rw [Finset.piecewise_insert]
      exact hc i _ _
    refine ⟨hm', fun x y ↦ ?_, ?_⟩
    · rw [sum_insert hi, add_comm]
      exact (abs_sub_le _ _ _).trans (add_le_add (hb x y) (hD x y))
    have h1 := abs_integral_mul_le_of_update_update P hf (i := i)
      (D := fun z ↦ g (s.piecewise z.2 z.1) - g ((insert i s).piecewise z.2 z.1)) (hm.sub hm')
      (fun z ↦ hD _ _) fun z ↦ by
        simp only [(piecewise_update_update hi _ _).1, (piecewise_update_update hi _ _).2, neg_sub]
    have h2 : ∫ z, f z.1 * (g z.1 - g ((insert i s).piecewise z.2 z.1)) ∂Q =
        ∫ z, f z.1 * (g z.1 - g (s.piecewise z.2 z.1)) ∂Q +
          ∫ z, f z.1 * (g (s.piecewise z.2 z.1) - g ((insert i s).piecewise z.2 z.1)) ∂Q := by
      refine Eq.trans ?_ (integral_add (hf1.mul_bdd (hg1.sub hm) (.of_forall fun z ↦ hb _ _))
        (hf1.mul_bdd (hm.sub hm') (.of_forall fun z ↦ hD _ _)))
      exact integral_congr_ae (.of_forall fun z ↦ by ring)
    rw [h2, sum_insert hi]
    refine (abs_add_le _ _).trans ((add_le_add hle h1).trans_eq ?_)
    ring

/-- **The covariance under a product measure**: let the values of `g` change by at most `c i` when
the coordinate `i` is changed. Then the covariance of `f` and `g` is at most half the sum over `i`
of `c i` times the mean change of `f` when the coordinate `i` is resampled. -/
theorem abs_covariance_pi_le_half_sum (hf : Integrable f (Measure.pi P))
    (hg : AEStronglyMeasurable g (Measure.pi P))
    (hc : ∀ i x t, |g x - g (update x i t)| ≤ c i) :
    |cov[f, g; Measure.pi P]| ≤
      (∑ i, c i * ∫ x, ∫ t, |f x - f (update x i t)| ∂P i ∂Measure.pi P) / 2 := by
  obtain ⟨-, hb, h⟩ := abs_integral_mul_sub_piecewise_le P hf hg hc univ
  simp only [piecewise_univ] at hb h
  have hne : Nonempty (∀ i, X i) := nonempty_of_isProbabilityMeasure (Measure.pi P)
  have hgb (x : ∀ i, X i) : ‖g x‖ ≤ ∑ i, c i + |g (Classical.arbitrary _)| := by
    have := abs_sub_abs_le_abs_sub (g x) (g (Classical.arbitrary _))
    rw [Real.norm_eq_abs]
    linarith [hb x (Classical.arbitrary _)]
  have hgi : Integrable g (Measure.pi P) := .of_bound hg _ (.of_forall hgb)
  have hfg : Integrable (fun x ↦ f x * g x) (Measure.pi P) := hf.mul_bdd hg (.of_forall hgb)
  have h1 : ∫ z : (∀ i, X i) × (∀ i, X i), f z.1 * (g z.1 - g z.2)
      ∂(Measure.pi P).prod (Measure.pi P) = cov[f, g; Measure.pi P] := by
    simp only [mul_sub]
    rw [integral_sub (hfg.comp_fst _) (hf.mul_prod hgi), integral_prod_mul,
      integral_fun_fst (fun x ↦ f x * g x)]
    simp only [covariance, probReal_univ, one_smul]
    have h2 : ∀ x, (f x - ∫ y, f y ∂Measure.pi P) * (g x - ∫ y, g y ∂Measure.pi P) =
        f x * g x - (∫ y, g y ∂Measure.pi P) * f x - (∫ y, f y ∂Measure.pi P) * g x +
          (∫ y, f y ∂Measure.pi P) * ∫ y, g y ∂Measure.pi P := fun x ↦ by ring
    have h3 := hf.const_mul (∫ y, g y ∂Measure.pi P)
    have h4 := hgi.const_mul (∫ y, f y ∂Measure.pi P)
    simp only [h2]
    rw [integral_add (by exact (hfg.sub h3).sub h4) (integrable_const _),
      integral_sub (by exact hfg.sub h3) h4, integral_sub hfg h3]
    simp only [integral_const_mul, integral_const, probReal_univ, one_smul]
    ring
  rwa [h1] at h

/-- **The mean distance to a set** (Boucheron, Lugosi and Massart, Exercise 9.12, there for the cube
and with twice the constant): let `d` vanish on `A` and change by at most `c i` when the coordinate
`i` is changed. Then the mean of `d` times the probability of `A` is at most half the sum over `i`
of `c i` times the probability that resampling the coordinate `i` leads into `A` or out of `A`. -/
theorem measureReal_mul_integral_le_half_sum {A : Set (∀ i, X i)}
    (hA : NullMeasurableSet A (Measure.pi P)) {d : (∀ i, X i) → ℝ}
    (hd : AEStronglyMeasurable d (Measure.pi P)) (hdA : ∀ x ∈ A, d x = 0)
    (hc : ∀ i x t, |d x - d (update x i t)| ≤ c i) :
    (Measure.pi P).real A * ∫ x, d x ∂Measure.pi P ≤
      (∑ i, c i * ∫ x, ∫ t, |A.indicator 1 x - A.indicator (1 : (∀ i, X i) → ℝ) (update x i t)|
        ∂P i ∂Measure.pi P) / 2 := by
  have hAi : Integrable (A.indicator (1 : (∀ i, X i) → ℝ)) (Measure.pi P) :=
    (integrable_const (1 : ℝ)).indicator₀ hA
  refine le_trans ?_ (abs_covariance_pi_le_half_sum P hAi hd hc)
  have hne : Nonempty (∀ i, X i) := nonempty_of_isProbabilityMeasure (Measure.pi P)
  have hb := (abs_integral_mul_sub_piecewise_le P hAi hd hc univ).2.1
  simp only [piecewise_univ] at hb
  have hdb (x : ∀ i, X i) : ‖d x‖ ≤ ∑ i, c i + |d (Classical.arbitrary _)| := by
    have := abs_sub_abs_le_abs_sub (d x) (d (Classical.arbitrary _))
    rw [Real.norm_eq_abs]
    linarith [hb x (Classical.arbitrary _)]
  have h0 : ∫ x, (A.indicator (1 : (∀ i, X i) → ℝ) * d) x ∂Measure.pi P = 0 := by
    refine integral_eq_zero_of_ae (.of_forall fun x ↦ ?_)
    by_cases hx : x ∈ A <;> simp [hx, hdA]
  rw [covariance_eq_sub (.of_bound hAi.aestronglyMeasurable 1 (.of_forall fun x ↦ by
    by_cases hx : x ∈ A <;> simp [hx]))
    (.of_bound hd _ (.of_forall hdb)), h0, zero_sub, abs_neg]
  have h1 : ∫ x, A.indicator (1 : (∀ i, X i) → ℝ) x ∂Measure.pi P = (Measure.pi P).real A := by
    rw [integral_indicator₀ hA]
    simp
  rw [h1]
  exact le_abs_self _

/-- The Hamming distance to a nonempty set changes by at most `1` when one coordinate is changed. -/
theorem _root_.abs_iInf_hammingDist_sub_update_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X : ι → Type*} [∀ i, DecidableEq (X i)] {A : Set (∀ i, X i)} (hA : A.Nonempty)
    (x : ∀ i, X i) (i : ι) (t : X i) :
    |(⨅ y : A, (hammingDist x y : ℝ)) - ⨅ y : A, (hammingDist (update x i t) y : ℝ)| ≤ 1 := by
  have := hA.to_subtype
  have h : hammingDist x (update x i t) ≤ 1 := by
    refine (Finset.card_le_card fun j hj ↦ ?_).trans (Finset.card_singleton i).le
    by_contra hji
    exact (Finset.mem_filter.1 hj).2 (update_of_ne (by simpa using hji) t x).symm
  have h1 (y : ∀ i, X i) : hammingDist x y ≤ hammingDist (update x i t) y + 1 := by
    have := hammingDist_triangle x (update x i t) y
    omega
  have h2 (y : ∀ i, X i) : hammingDist (update x i t) y ≤ hammingDist x y + 1 := by
    have := hammingDist_triangle (update x i t) x y
    rw [hammingDist_comm _ x] at this
    omega
  refine abs_iInf_sub_iInf_le fun y ↦ abs_sub_le_iff.2 ⟨?_, ?_⟩
  · exact sub_le_iff_le_add'.2 (mod_cast h1 y)
  · exact sub_le_iff_le_add'.2 (mod_cast h2 y)

end MeasureTheory
