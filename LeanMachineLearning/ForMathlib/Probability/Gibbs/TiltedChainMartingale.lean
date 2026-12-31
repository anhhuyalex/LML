/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Gibbs.TiltedChain
public import Mathlib.Probability.Moments.Variance
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.BoundedTilted
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.TiltedMeasurable

/-!
# Level averages along a tilted chain

Let `X j` be the positions of a tilted chain, and let `f 0, …, f n` be bounded functions such that
`f i x` is the mean of `f (i + 1) (x + A i z)` for the tilted law of the step `i`. Then `f j (X j)`
is a martingale. In the Parisi formula the conditional means of the spins given the first `j` levels
have this form.

## Main results

* `ProbabilityTheory.integral_mul_comp_tiltedChainPosition_succ`: the Markov property for functions
  of the position.
* `ProbabilityTheory.integral_mul_levelAverage_eq`: the martingale property.
* `ProbabilityTheory.integral_sq_sub_levelAverage_eq`: the increments are orthogonal.
* `ProbabilityTheory.sum_integral_variance_step_eq`: the variances of the steps add up to the
  increase of the second moment.
-/

public section

open MeasureTheory Function

namespace ProbabilityTheory

variable {n : ℕ} {T : Fin n → Type*} [∀ i, MeasurableSpace (T i)] {ν : ∀ i, Measure (T i)}
  [∀ i, IsProbabilityMeasure (ν i)] {E : Type*} [AddCommMonoid E] [MeasurableSpace E]
  [MeasurableAdd₂ E] {A : ∀ i, T i → E} {ζ : ℕ → ℝ} {V : ℕ → E → ℝ}
  (hA : ∀ i, Measurable (A i)) (hVm : ∀ j ≤ n, Measurable (V j))
  (hi : ∀ (i : Fin n) x, Integrable (fun z => Real.exp (ζ i * V (i + 1) (x + A i z))) (ν i))
  (hV : ∀ (i : Fin n) x, V i x = logMeanExp (fun z => V (i + 1) (x + A i z)) (ν i) (ζ i))

include hA hVm hi hV

/-- The law of a tilted chain is a probability measure. -/
theorem isProbabilityMeasure_tilted_tiltedChainLogDensity {j : ℕ} (hj : j ≤ n) :
    IsProbabilityMeasure ((Measure.pi ν).tilted (tiltedChainLogDensity A ζ V j)) :=
  isProbabilityMeasure_tilted
    (integrable_and_integral_exp_tiltedChainLogDensity hA hVm hi hV hj).1

/-- **The Markov property for functions of the position:** let `G` be bounded and depend only on the
first `i` steps. In the mean of `G * F (X (i + 1))` one can replace `F (X (i + 1))` by its mean over
the step `i`. -/
theorem integral_mul_comp_tiltedChainPosition_succ (i : Fin n) {G : (∀ i, T i) → ℝ}
    (hG : Measurable G) {C : ℝ} (hGC : ∀ y, |G y| ≤ C) (hGi : DependsOn G {k | k.val < i.val})
    {F : E → ℝ} (hF : Measurable F) {D : ℝ} (hFD : ∀ x, |F x| ≤ D) :
    ∫ y, G y * F (tiltedChainPosition A (i + 1) y)
        ∂(Measure.pi ν).tilted (tiltedChainLogDensity A ζ V n) =
      ∫ y, G y * ∫ z, F (tiltedChainPosition A i y + A i z)
          ∂(ν i).tilted (fun z => ζ i * V (i + 1) (tiltedChainPosition A i y + A i z))
        ∂(Measure.pi ν).tilted (tiltedChainLogDensity A ζ V n) := by
  have hm : Measurable fun y => G y * F (tiltedChainPosition A (i + 1) y) :=
    hG.mul (hF.comp (measurable_tiltedChainPosition hA _))
  rw [integral_tiltedChain_step hA hVm hi hV i hm.stronglyMeasurable (C := C * D)
    (fun y => by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hGC y) (hFD _) (abs_nonneg _) ((abs_nonneg _).trans (hGC y)))
    fun y y' h => ?_]
  · refine integral_congr_ae (ae_of_all _ fun y => ?_)
    simp only [tiltedChainPosition_succ_update, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    simp only [hGi fun k (hk : k.val < i.val) => update_of_ne (Fin.ne_of_lt hk) z y]
  · simp only [hGi fun k (hk : k.val < i.val) => h k (hk.trans (Nat.lt_succ_self _)),
      dependsOn_tiltedChainPosition A (i + 1) h]

variable {f : ℕ → E → ℝ} {C : ℝ} (hfm : ∀ j ≤ n, Measurable (f j)) (hfC : ∀ j ≤ n, ∀ x, |f j x| ≤ C)
  (hf : ∀ (i : Fin n) x, f i x =
    ∫ z, f (i + 1) (x + A i z) ∂(ν i).tilted fun z => ζ i * V (i + 1) (x + A i z))

include hfm hfC hf

/-- **Level averages form a martingale:** for a bounded function `G` of the first `i` steps, the
mean of `G * f j (X j)` is the same for all levels `j ≥ i`. -/
theorem integral_mul_levelAverage_eq {i j : ℕ} (hij : i ≤ j) (hj : j ≤ n) {G : (∀ i, T i) → ℝ}
    (hG : Measurable G) {B : ℝ} (hGB : ∀ y, |G y| ≤ B) (hGi : DependsOn G {k | k.val < i}) :
    ∫ y, G y * f j (tiltedChainPosition A j y)
        ∂(Measure.pi ν).tilted (tiltedChainLogDensity A ζ V n) =
      ∫ y, G y * f i (tiltedChainPosition A i y)
        ∂(Measure.pi ν).tilted (tiltedChainLogDensity A ζ V n) := by
  induction j, hij using Nat.le_induction with
  | base => rfl
  | succ j hij ih =>
    rw [← ih (by omega), integral_mul_comp_tiltedChainPosition_succ hA hVm hi hV ⟨j, hj⟩ hG hGB
      (fun y y' h => hGi fun k (hk : k.val < i) => h k (hk.trans_le hij)) (hfm _ hj) (hfC _ hj)]
    simp only [← hf ⟨j, hj⟩]

omit hV hf hi hVm [∀ i, IsProbabilityMeasure (ν i)] in
private theorem measurable_abs_le_level {j : ℕ} (hj : j ≤ n) :
    Measurable (fun y : ∀ i, T i => f j (tiltedChainPosition A j y)) ∧
      ∀ y : ∀ i, T i, |f j (tiltedChainPosition A j y)| ≤ C :=
  ⟨(hfm j hj).comp (measurable_tiltedChainPosition hA _), fun _ => hfC j hj _⟩

/-- **The increments of level averages are orthogonal:** the mean square of `f j (X j) - f i (X i)`
is the difference of the second moments, for `i ≤ j`. -/
theorem integral_sq_sub_levelAverage_eq {i j : ℕ} (hij : i ≤ j) (hj : j ≤ n) :
    ∫ y, (f j (tiltedChainPosition A j y) - f i (tiltedChainPosition A i y)) ^ 2
        ∂(Measure.pi ν).tilted (tiltedChainLogDensity A ζ V n) =
      ∫ y, f j (tiltedChainPosition A j y) ^ 2
        ∂(Measure.pi ν).tilted (tiltedChainLogDensity A ζ V n) -
      ∫ y, f i (tiltedChainPosition A i y) ^ 2
        ∂(Measure.pi ν).tilted (tiltedChainLogDensity A ζ V n) := by
  have := isProbabilityMeasure_tilted_tiltedChainLogDensity hA hVm hi hV le_rfl
  obtain ⟨m1, b1⟩ := measurable_abs_le_level hA hfm hfC (hij.trans hj)
  obtain ⟨m2, b2⟩ := measurable_abs_le_level hA hfm hfC hj
  have h := integral_mul_levelAverage_eq hA hVm hi hV hfm hfC hf hij hj m1 b1
    fun y y' h => congrArg (f i) (dependsOn_tiltedChainPosition A i h)
  have hint {a b : (∀ i, T i) → ℝ} (ha : Measurable a) (hb : Measurable b) (hac : ∀ y, |a y| ≤ C)
      (hbc : ∀ y, |b y| ≤ C) : Integrable (fun y => a y * b y)
        ((Measure.pi ν).tilted (tiltedChainLogDensity A ζ V n)) :=
    .of_bound (ha.mul hb).aestronglyMeasurable (C * C) (ae_of_all _ fun y => by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hac y) (hbc y) (abs_nonneg _) ((abs_nonneg _).trans (hac y)))
  simp only [← pow_two] at h
  have e (y : ∀ i, T i) : (f j (tiltedChainPosition A j y) - f i (tiltedChainPosition A i y)) ^ 2 =
      f j (tiltedChainPosition A j y) * f j (tiltedChainPosition A j y) -
        2 * (f i (tiltedChainPosition A i y) * f j (tiltedChainPosition A j y)) +
        f i (tiltedChainPosition A i y) * f i (tiltedChainPosition A i y) := by ring
  have h3 : Integrable (fun y => f j (tiltedChainPosition A j y) * f j (tiltedChainPosition A j y) -
      2 * (f i (tiltedChainPosition A i y) * f j (tiltedChainPosition A j y)))
      ((Measure.pi ν).tilted (tiltedChainLogDensity A ζ V n)) :=
    (hint m2 m2 b2 b2).sub ((hint m1 m2 b1 b2).const_mul 2)
  simp only [e]
  rw [integral_add h3 (hint m1 m1 b1 b1),
    integral_sub (hint m2 m2 b2 b2) ((hint m1 m2 b1 b2).const_mul 2), integral_const_mul, h]
  simp only [← pow_two]
  ring

omit hV hi hVm hfC [∀ i, IsProbabilityMeasure (ν i)] in
/-- The variance of a step of a level average is its mean squared increment. -/
private theorem variance_step_eq (i : Fin n) (x : E) :
    Var[fun z => f (i + 1) (x + A i z); (ν i).tilted (fun z => ζ i * V (i + 1) (x + A i z))] =
      ∫ z, (f (i + 1) (x + A i z) - f i x) ^ 2
        ∂(ν i).tilted (fun z => ζ i * V (i + 1) (x + A i z)) := by
  have hx : Measurable fun z => f (i + 1) (x + A i z) :=
    (hfm _ i.isLt).comp (measurable_const.add (hA i))
  rw [variance_eq_integral hx.aemeasurable, ← hf]

/-- **The mean variance of a step** of a level average is the increase of its second moment. -/
theorem integral_variance_step_eq (i : Fin n) :
    ∫ y, Var[fun z => f (i + 1) (tiltedChainPosition A i y + A i z);
          (ν i).tilted (fun z => ζ i * V (i + 1) (tiltedChainPosition A i y + A i z))]
        ∂(Measure.pi ν).tilted (tiltedChainLogDensity A ζ V n) =
      ∫ y, f (i + 1) (tiltedChainPosition A (i + 1) y) ^ 2
        ∂(Measure.pi ν).tilted (tiltedChainLogDensity A ζ V n) -
      ∫ y, f i (tiltedChainPosition A i y) ^ 2
        ∂(Measure.pi ν).tilted (tiltedChainLogDensity A ζ V n) := by
  obtain ⟨m1, b1⟩ := measurable_abs_le_level hA hfm hfC i.isLt.le
  obtain ⟨m2, b2⟩ := measurable_abs_le_level hA hfm hfC i.isLt
  have hm : Measurable fun y => (f (i + 1) (tiltedChainPosition A (i + 1) y) -
      f i (tiltedChainPosition A i y)) ^ 2 := (m2.sub m1).pow_const 2
  rw [← integral_sq_sub_levelAverage_eq hA hVm hi hV hfm hfC hf (Nat.le_add_right i 1) i.isLt,
    integral_tiltedChain_step hA hVm hi hV i hm.stronglyMeasurable
      (C := (C + C) ^ 2) (fun y => ?_) fun y y' h => ?_]
  · refine integral_congr_ae (ae_of_all _ fun y => ?_)
    simp only [variance_step_eq hA hfm hf, tiltedChainPosition_succ_update,
      tiltedChainPosition_update_of_le le_rfl]
  · rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans (add_le_add (b2 y) (b1 y))) 2
  · simp only [dependsOn_tiltedChainPosition A (i + 1) h,
      dependsOn_tiltedChainPosition A i fun k (hk : k.val < i.val) =>
        h k (hk.trans (Nat.lt_succ_self _))]

/-- The variance of a step of a level average is integrable. -/
theorem integrable_variance_step (i : Fin n) :
    Integrable (fun y => Var[fun z => f (i + 1) (tiltedChainPosition A i y + A i z);
        (ν i).tilted (fun z => ζ i * V (i + 1) (tiltedChainPosition A i y + A i z))])
      ((Measure.pi ν).tilted (tiltedChainLogDensity A ζ V n)) := by
  have := isProbabilityMeasure_tilted_tiltedChainLogDensity hA hVm hi hV le_rfl
  have hp : Measurable fun p : (∀ i, T i) × T i => tiltedChainPosition A i p.1 + A i p.2 :=
    ((measurable_tiltedChainPosition hA i).comp measurable_fst).add ((hA i).comp measurable_snd)
  have hm : Measurable fun p : (∀ i, T i) × T i => (f (i + 1) (tiltedChainPosition A i p.1 +
      A i p.2) - f i (tiltedChainPosition A i p.1)) ^ 2 :=
    (((hfm _ i.isLt).comp hp).sub ((hfm _ i.isLt.le).comp
      ((measurable_tiltedChainPosition hA i).comp measurable_fst))).pow_const 2
  have hb (x : E) (z : T i) : ‖(f (i + 1) (x + A i z) - f i x) ^ 2‖ ≤ (C + C) ^ 2 := by
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans
      (add_le_add (hfC _ i.isLt _) (hfC _ i.isLt.le _))) 2
  simp only [variance_step_eq hA hfm hf]
  exact .of_bound (stronglyMeasurable_integral_tilted_dep (((hVm _ i.isLt).comp hp).const_mul _)
      hm.stronglyMeasurable).aestronglyMeasurable ((C + C) ^ 2) (ae_of_all _ fun y =>
    norm_integral_tilted_le_of_ae_norm_le (hi i _) (ae_of_all _ (hb _)))

/-- **The variances of the steps** of a level average add up to the increase of its second moment
from the first to the last level. -/
theorem sum_integral_variance_step_eq :
    ∑ i : Fin n, ∫ y, Var[fun z => f (i + 1) (tiltedChainPosition A i y + A i z);
          (ν i).tilted (fun z => ζ i * V (i + 1) (tiltedChainPosition A i y + A i z))]
        ∂(Measure.pi ν).tilted (tiltedChainLogDensity A ζ V n) =
      ∫ y, f n (tiltedChainPosition A n y) ^ 2
        ∂(Measure.pi ν).tilted (tiltedChainLogDensity A ζ V n) - f 0 0 ^ 2 := by
  have := isProbabilityMeasure_tilted_tiltedChainLogDensity hA hVm hi hV le_rfl
  simp only [integral_variance_step_eq hA hVm hi hV hfm hfC hf]
  rw [Fin.sum_univ_eq_sum_range (fun i => ∫ y, f (i + 1) (tiltedChainPosition A (i + 1) y) ^ 2
      ∂(Measure.pi ν).tilted (tiltedChainLogDensity A ζ V n) -
    ∫ y, f i (tiltedChainPosition A i y) ^ 2
      ∂(Measure.pi ν).tilted (tiltedChainLogDensity A ζ V n)) n,
    Finset.sum_range_sub fun i => ∫ y, f i (tiltedChainPosition A i y) ^ 2
      ∂(Measure.pi ν).tilted (tiltedChainLogDensity A ζ V n)]
  simp

end ProbabilityTheory
