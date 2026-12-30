/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Probability.Moments.Variance
public import TauCeti.MeasureTheory.Integral.Entropy.Basic
import LeanMachineLearning.ForMathlib.Algebra.Order.Clamp
import LeanMachineLearning.ForMathlib.Probability.Moments.EVarianceLowerSemicontinuity
import TauCeti.MeasureTheory.Integral.Pi
import TauCeti.Probability.Concentration.EfronStein
import TauCeti.Probability.Concentration.EntropyMethod.ExponentialEfronStein

/-!
# One-sided Efron-Stein inequalities

Let `f` be a function of independent coordinates, and replace the coordinate `x i` by an independent
copy `y`. The Efron-Stein inequality bounds `Var f` by half the sum over `i` of the mean squared
change of `f`. The change has a symmetric law, so its positive and its negative part have the same
second moment, and it is enough to control the drops `max (f x - f (update x i y)) 0`.

This is useful if `f` can only be bounded from below near `x`, as for a convex function, or for a
supremum, where a maximizer at `x` is still available at the new point.

## Main results

* `ProbabilityTheory.evariance_pi_le_sum_lintegral_sq_max`: the one-sided inequality, without an
  integrability assumption.
* `ProbabilityTheory.evariance_pi_le_sum_lintegral_sub_sq`: the Efron-Stein inequality with
  functions `a i` of the other coordinates. The versions
  `ProbabilityTheory.evariance_pi_le_lintegral_of_sum_lintegral_le` and
  `ProbabilityTheory.evariance_pi_le_lintegral_of_sum_sq_le` have a bound for the sums.
* `ProbabilityTheory.memLp_and_variance_pi_le_integral_of_sum_lintegral_le`: if the sum of the mean
  squared drops of `f` at `x` is at most `V x`, then `f` is square integrable and `Var f ≤ E V`.
* `ProbabilityTheory.memLp_and_variance_pi_le_integral_of_sum_sq_max_le`: the same for a bound that
  holds for almost every new point.
* `ProbabilityTheory.memLp_and_variance_pi_le_integral_of_sum_sq_sub_le`: the same for functions
  `a i` that do not depend on the coordinate `i`, if `∑ i, (f - a i)² ≤ V`.
* `ProbabilityTheory.entropy_exp_pi_le_of_sum_sq_max_le`: then also
  `Ent(exp (s f)) ≤ s² E[V exp (s f)]` for `s ≥ 0`.

## References

* R. van Handel, *Probability in High Dimension*, Corollary 2.4 and Lemma 3.16.
* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities*, Oxford University Press
  (2013), Theorem 3.1.
-/

open MeasureTheory ProbabilityTheory Function Filter Set
open scoped ENNReal Topology

public section

namespace ProbabilityTheory

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*} [∀ i, MeasurableSpace (α i)]
  {P : ∀ i, Measure (α i)} [∀ i, IsProbabilityMeasure (P i)] {f V : (∀ i, α i) → ℝ}

/-- The one-sided inequality for a square integrable function. -/
private theorem evariance_pi_le_sum_lintegral_of_memLp (hf : Measurable f)
    (hL : MemLp f 2 (Measure.pi P)) :
    evariance f (Measure.pi P) ≤ ∑ i, ∫⁻ x, ∫⁻ y,
      ENNReal.ofReal (max (f x - f (update x i y)) 0 ^ 2) ∂(P i) ∂(Measure.pi P) := by
  refine (TauCeti.Probability.efronStein P hf hL).trans_eq (Finset.sum_congr rfl fun i _ ↦ ?_)
  have hu : Measurable fun q : (∀ j, α j) × α i ↦ f (update q.1 i q.2) := hf.comp measurable_update'
  have hK : Measurable (uncurry fun x y ↦ ENNReal.ofReal ((f x - f (update x i y)) ^ 2)) := by
    simp only [uncurry_def]
    fun_prop
  have hM : Measurable (uncurry fun x y ↦
      ENNReal.ofReal (max (f x - f (update x i y)) 0 ^ 2)) := by
    simp only [uncurry_def]
    fun_prop
  refine (ENNReal.mul_right_inj two_ne_zero ENNReal.ofNat_ne_top).1 ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofNat_ne_top,
    ← lintegral_const_mul' _ _ ENNReal.ofNat_ne_top]
  calc ∫⁻ x, 2 * evariance (fun y ↦ f (update x i y)) (P i) ∂Measure.pi P
      = ∫⁻ x, ∫⁻ y, ∫⁻ z, ENNReal.ofReal ((f (update x i y) - f (update x i z)) ^ 2)
          ∂P i ∂P i ∂Measure.pi P := by
        refine lintegral_congr fun x ↦ ?_
        have hx : Measurable fun y ↦ f (update x i y) := hf.comp (measurable_update x)
        rw [← lintegral_prod_sq_sub_eq_two_mul_evariance hx.aemeasurable,
          lintegral_prod _ (by fun_prop)]
    _ = ∫⁻ x, ∫⁻ z, ENNReal.ofReal ((f x - f (update x i z)) ^ 2) ∂P i ∂Measure.pi P := by
        rw [← TauCeti.lintegral_pi_update P hK.lintegral_prod_right i]
        simp only [update_idem]
    _ = ∫⁻ x, ∫⁻ y, 2 * ENNReal.ofReal (max (f x - f (update x i y)) 0 ^ 2)
          ∂P i ∂Measure.pi P := by
        refine TauCeti.lintegral_lintegral_update_eq_of_add_eq P i hK (hM.const_mul 2) fun x z ↦ ?_
        simp only [update_idem, update_eq_self]
        rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul zero_le_two,
          ← ENNReal.ofReal_mul zero_le_two]
        rw [← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        rcases le_total (f x) (f (update x i z)) with h | h
        · rw [max_eq_right (sub_nonpos.2 h), max_eq_left (sub_nonneg.2 h)]
          ring
        · rw [max_eq_left (sub_nonneg.2 h), max_eq_right (sub_nonpos.2 h)]
          ring
    _ = ∫⁻ x, 2 * ∫⁻ y, ENNReal.ofReal (max (f x - f (update x i y)) 0 ^ 2)
          ∂P i ∂Measure.pi P :=
        lintegral_congr fun x ↦ lintegral_const_mul' _ _ ENNReal.ofNat_ne_top

/-- **The one-sided Efron-Stein inequality.** The variance of a function of independent coordinates
is at most the sum over the coordinates of the mean squared drop of the function when the coordinate
is replaced by an independent copy. Both sides may be infinite. -/
theorem evariance_pi_le_sum_lintegral_sq_max (hf : Measurable f) :
    evariance f (Measure.pi P) ≤ ∑ i, ∫⁻ x, ∫⁻ y,
      ENNReal.ofReal (max (f x - f (update x i y)) 0 ^ 2) ∂(P i) ∂(Measure.pi P) := by
  refine evariance_le_of_forall_truncation_le hf.aemeasurable fun n ↦ ?_
  have hg : Measurable fun x ↦ max (-(n : ℝ)) (min n (f x)) := by fun_prop
  refine (evariance_pi_le_sum_lintegral_of_memLp hg ?_).trans
    (Finset.sum_le_sum fun i _ ↦ lintegral_mono fun x ↦ lintegral_mono fun y ↦ ?_)
  · exact MemLp.of_bound hg.aestronglyMeasurable n
      (ae_of_all _ fun x ↦ abs_max_neg_min_left_le n.cast_nonneg _)
  · refine ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (le_max_right _ _) ?_ 2)
    grind

/-- **The Efron-Stein inequality with functions of the other coordinates.** If `a i` does not depend
on the coordinate `i`, then the variance of `f` is at most the sum of the means of `(f - a i) ^ 2`.
Both sides may be infinite. -/
theorem evariance_pi_le_sum_lintegral_sub_sq (hf : Measurable f) {a : ι → (∀ i, α i) → ℝ}
    (ha : ∀ i, Measurable (a i)) (hai : ∀ i x y, a i (update x i y) = a i x) :
    evariance f (Measure.pi P) ≤
      ∑ i, ∫⁻ x, ENNReal.ofReal ((f x - a i x) ^ 2) ∂Measure.pi P := by
  refine evariance_le_of_forall_truncation_le hf.aemeasurable fun k ↦ ?_
  have hT : Measurable fun x ↦ max (-(k : ℝ)) (min k (f x)) := by fun_prop
  refine (TauCeti.Probability.efronStein P hT (MemLp.of_bound hT.aestronglyMeasurable k
    (ae_of_all _ fun x ↦ abs_max_neg_min_left_le k.cast_nonneg _))).trans
      (Finset.sum_le_sum fun i _ ↦ ?_)
  have hK : Measurable fun x ↦ ENNReal.ofReal ((f x - a i x) ^ 2) :=
    ((hf.sub (ha i)).pow_const 2).ennreal_ofReal
  rw [← TauCeti.lintegral_pi_update P hK i]
  refine lintegral_mono fun x ↦ (evariance_le_lintegral_eNorm_sub_sq
    (hT.comp (measurable_update x)).aestronglyMeasurable
    (max (-(k : ℝ)) (min k (a i x)))).trans (lintegral_mono fun y ↦ ?_)
  rw [hai, Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
  refine ENNReal.ofReal_le_ofReal (sq_le_sq.2 ?_)
  grind

omit [∀ i, IsProbabilityMeasure (P i)] [DecidableEq ι] in
private theorem sum_lintegral_le_lintegral {h : ι → (∀ i, α i) → ℝ≥0∞} {W : (∀ i, α i) → ℝ≥0∞}
    (hh : ∀ i, Measurable (h i)) (hW : ∀ᵐ x ∂Measure.pi P, ∑ i, h i x ≤ W x) :
    ∑ i, ∫⁻ x, h i x ∂Measure.pi P ≤ ∫⁻ x, W x ∂Measure.pi P := by
  rw [← lintegral_finsetSum _ fun i _ ↦ hh i]
  exact lintegral_mono_ae hW

/-- The one-sided Efron-Stein inequality with an upper bound `W` for the sum of the mean squared
drops. -/
theorem evariance_pi_le_lintegral_of_sum_lintegral_le (hf : Measurable f)
    {W : (∀ i, α i) → ℝ≥0∞} (hW : ∀ᵐ x ∂Measure.pi P,
      ∑ i, ∫⁻ y, ENNReal.ofReal (max (f x - f (update x i y)) 0 ^ 2) ∂P i ≤ W x) :
    evariance f (Measure.pi P) ≤ ∫⁻ x, W x ∂Measure.pi P :=
  (evariance_pi_le_sum_lintegral_sq_max hf).trans <| sum_lintegral_le_lintegral (fun _ ↦
    ((((hf.comp measurable_fst).sub (hf.comp measurable_update')).max
      measurable_const).pow_const 2).ennreal_ofReal.lintegral_prod_right') hW

/-- The Efron-Stein inequality for functions of the other coordinates, with an upper bound `W` for
the sum of the squares. -/
theorem evariance_pi_le_lintegral_of_sum_sq_le (hf : Measurable f) {a : ι → (∀ i, α i) → ℝ}
    (ha : ∀ i, Measurable (a i)) (hai : ∀ i x y, a i (update x i y) = a i x)
    {W : (∀ i, α i) → ℝ≥0∞}
    (hW : ∀ᵐ x ∂Measure.pi P, ENNReal.ofReal (∑ i, (f x - a i x) ^ 2) ≤ W x) :
    evariance f (Measure.pi P) ≤ ∫⁻ x, W x ∂Measure.pi P := by
  refine (evariance_pi_le_sum_lintegral_sub_sq hf ha hai).trans (sum_lintegral_le_lintegral
    (fun i ↦ ((hf.sub (ha i)).pow_const 2).ennreal_ofReal) ?_)
  simpa only [← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ sq_nonneg _] using hW

/-- A finite bound for the extended variance gives square integrability. -/
private theorem memLp_and_variance_le_integral_of_evariance_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsFiniteMeasure μ] {X V : Ω → ℝ} (hX : AEStronglyMeasurable X μ)
    (hV : Integrable V μ) (hV0 : 0 ≤ᵐ[μ] V)
    (h : evariance X μ ≤ ∫⁻ ω, ENNReal.ofReal (V ω) ∂μ) :
    MemLp X 2 μ ∧ Var[X; μ] ≤ ∫ ω, V ω ∂μ := by
  rw [← ofReal_integral_eq_lintegral_ofReal hV hV0] at h
  exact ⟨(evariance_lt_top_iff_memLp hX).1 (h.trans_lt ENNReal.ofReal_lt_top),
    ENNReal.toReal_le_of_le_ofReal (integral_nonneg_of_ae hV0) h⟩

omit [DecidableEq ι] in
/-- A sum of integrals over the coordinates is the integral of the sum over the product space. -/
private theorem sum_lintegral_eq_lintegral_pi {h : ∀ i, α i → ℝ≥0∞} (hh : ∀ i, Measurable (h i)) :
    ∑ i, ∫⁻ y, h i y ∂P i = ∫⁻ y, ∑ i, h i (y i) ∂Measure.pi P := by
  rw [lintegral_finsetSum (f := fun i (y : ∀ i, α i) ↦ h i (y i)) _
    fun i _ ↦ (hh i).comp (measurable_pi_apply i)]
  exact Finset.sum_congr rfl fun i _ ↦
    ((measurePreserving_eval P i).lintegral_comp (hh i)).symm

/-- A bound for the sum of the squared drops of `f` towards a second point `y` bounds the mean drops
under resampling. -/
private theorem sum_lintegral_sq_max_le (hf : Measurable f) {x : ∀ i, α i} {v : ℝ}
    (h : ∀ᵐ y ∂Measure.pi P, ∑ i, max (f x - f (update x i (y i))) 0 ^ 2 ≤ v) :
    ∑ i, ∫⁻ y, ENNReal.ofReal (max (f x - f (update x i y)) 0 ^ 2) ∂(P i) ≤ ENNReal.ofReal v := by
  have hu (i : ι) : Measurable fun y ↦ f (update x i y) := hf.comp (measurable_update x)
  rw [sum_lintegral_eq_lintegral_pi fun i ↦ by have := hu i; fun_prop]
  refine (lintegral_mono_ae (g := fun _ ↦ ENNReal.ofReal v) ?_).trans_eq (by simp)
  filter_upwards [h] with y hy
  rw [← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ sq_nonneg _]
  exact ENNReal.ofReal_le_ofReal hy

/-- **The variance under a bound for the mean squared drops.** Let the sum over the coordinates of
the mean squared drop of `f` under resampling be at most `V`. Then `f` is square integrable and
`Var f ≤ E V`. -/
theorem memLp_and_variance_pi_le_integral_of_sum_lintegral_le (hf : Measurable f)
    (hV : Integrable V (Measure.pi P)) (hV0 : 0 ≤ᵐ[Measure.pi P] V)
    (h : ∀ᵐ x ∂Measure.pi P, ∑ i, ∫⁻ y,
      ENNReal.ofReal (max (f x - f (update x i y)) 0 ^ 2) ∂(P i) ≤ ENNReal.ofReal (V x)) :
    MemLp f 2 (Measure.pi P) ∧ Var[f; Measure.pi P] ≤ ∫ x, V x ∂Measure.pi P :=
  memLp_and_variance_le_integral_of_evariance_le hf.aestronglyMeasurable hV hV0
    (evariance_pi_le_lintegral_of_sum_lintegral_le hf h)

/-- **The variance under a bound for the squared drops.** Let the sum over the coordinates of the
squared drops of `f`, when the coordinate `x i` is replaced by `y i`, be at most `V x` for almost
all `x` and `y`. Then `f` is square integrable and `Var f ≤ E V`. -/
theorem memLp_and_variance_pi_le_integral_of_sum_sq_max_le (hf : Measurable f)
    (hV : Integrable V (Measure.pi P))
    (h : ∀ᵐ x ∂Measure.pi P, ∀ᵐ y ∂Measure.pi P,
      ∑ i, max (f x - f (update x i (y i))) 0 ^ 2 ≤ V x) :
    MemLp f 2 (Measure.pi P) ∧ Var[f; Measure.pi P] ≤ ∫ x, V x ∂Measure.pi P := by
  refine memLp_and_variance_pi_le_integral_of_sum_lintegral_le hf hV ?_
    (h.mono fun x hx ↦ sum_lintegral_sq_max_le hf hx)
  filter_upwards [h] with x hx
  obtain ⟨y, hy⟩ := hx.exists
  exact (Finset.sum_nonneg fun i _ ↦ sq_nonneg _).trans hy

/-- **The variance under a bound for the distances to functions of the other coordinates.** Let
`a i` be a function that does not depend on the coordinate `i`, and let `∑ i, (f - a i)² ≤ V`. Then
`f` is square integrable and `Var f ≤ E V`. -/
theorem memLp_and_variance_pi_le_integral_of_sum_sq_sub_le {a : ι → (∀ i, α i) → ℝ}
    (hf : Measurable f) (hV : Integrable V (Measure.pi P)) (ha : ∀ i, Measurable (a i))
    (hai : ∀ i x y, a i (update x i y) = a i x)
    (hv : ∀ᵐ x ∂Measure.pi P, ∑ i, (f x - a i x) ^ 2 ≤ V x) :
    MemLp f 2 (Measure.pi P) ∧ Var[f; Measure.pi P] ≤ ∫ x, V x ∂Measure.pi P :=
  memLp_and_variance_le_integral_of_evariance_le hf.aestronglyMeasurable hV
    (hv.mono fun _ hx ↦ (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _).trans hx)
    (evariance_pi_le_lintegral_of_sum_sq_le hf ha hai
      (hv.mono fun _ hx ↦ ENNReal.ofReal_le_ofReal hx))

/-- **The entropy under a bound for the squared drops.** Under the assumptions of
`memLp_and_variance_pi_le_integral_of_sum_sq_max_le`, `Ent(exp (s f)) ≤ s² E[V exp (s f)]` for
`s ≥ 0`. -/
theorem entropy_exp_pi_le_of_sum_sq_max_le (hf : Measurable f) {s : ℝ} (hs : 0 ≤ s)
    (hfe : Integrable (fun x ↦ f x * Real.exp (s * f x)) (Measure.pi P))
    (hVe : Integrable (fun x ↦ V x * Real.exp (s * f x)) (Measure.pi P))
    (h : ∀ᵐ x ∂Measure.pi P, ∀ᵐ y ∂Measure.pi P,
      ∑ i, max (f x - f (update x i (y i))) 0 ^ 2 ≤ V x) :
    (Measure.pi P).entropy (fun x ↦ Real.exp (s * f x)) ≤
      s ^ 2 * ∫ x, V x * Real.exp (s * f x) ∂Measure.pi P := by
  refine TauCeti.entropy_exp_le_of_resampling hf hs hfe ?_
    (h.mono fun x hx ↦ sum_lintegral_sq_max_le hf hx) hVe
  filter_upwards [h] with x hx
  obtain ⟨y, hy⟩ := hx.exists
  exact (Finset.sum_nonneg fun i _ ↦ sq_nonneg _).trans hy

end ProbabilityTheory
