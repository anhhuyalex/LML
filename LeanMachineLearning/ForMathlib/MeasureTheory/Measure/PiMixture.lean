/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.ConvexCombination
import LeanMachineLearning.ForMathlib.Probability.RussoFormula
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.Calculus.Deriv.Basic
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Convex

/-!
# Product integrals along a mixture of two laws

How an integral against a product measure changes when the law `Q` of the coordinates is replaced
by the mixture `(1 - ε) Q + ε Q'`: one coordinate at a time, which gives a bound linear in `ε`
and an exact telescoping identity. This is the input of derivatives of functionals of a law along
mixtures.

## Main results

* `MeasureTheory.integral_mixture`: the integral against a mixture;
* `MeasureTheory.integral_pi_update_eq_integral_insertNth`: changing the law of one coordinate
  of a product indexed by `Fin (n + 1)`, integrating over the other `n` coordinates (compare
  `MeasureTheory.integral_pi_update_eq_integral_update`);
* `MeasureTheory.integral_pi_update_mixture_sub`: mixing the law of one coordinate;
* `MeasureTheory.abs_integral_pi_piecewise_sub_le`: the linear bound;
* `MeasureTheory.integral_pi_mixture_sub`: the telescoping identity;
* `MeasureTheory.hasDerivWithinAt_integral_pi_mixture`: the derivative at `ε = 0`, a special case
  of `MeasureTheory.hasDerivWithinAt_integral_pi_convexCombination`.
-/

@[expose] public section

open Finset Set Function
open scoped ENNReal Topology

namespace MeasureTheory

/-- A family that takes its laws from two families of probability measures. -/
theorem isProbabilityMeasure_piecewise {ι : Type*} [DecidableEq ι] {X : ι → Type*}
    [∀ i, MeasurableSpace (X i)] {μ ν : ∀ i, Measure (X i)} [∀ i, IsProbabilityMeasure (μ i)]
    [∀ i, IsProbabilityMeasure (ν i)] (s : Finset ι) (i : ι) :
    IsProbabilityMeasure (s.piecewise μ ν i) :=
  s.piecewise_cases μ ν (fun ρ => IsProbabilityMeasure ρ) inferInstance inferInstance

variable {X : Type*} [MeasurableSpace X] {Q Q' : Measure X} [IsProbabilityMeasure Q]
  [IsProbabilityMeasure Q'] {ε : ℝ}

/-- A convex combination of two probability measures with real coefficients is a probability
measure. For the coefficients `1 - ε` and `ε` see
`TauCeti.MeasureTheory.isProbabilityMeasure_ofReal_smul_add_ofReal_smul`. -/
theorem isProbabilityMeasure_ofReal_smul_add {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) : IsProbabilityMeasure (ENNReal.ofReal a • Q + ENNReal.ofReal b • Q') :=
  TauCeti.MeasureTheory.isProbabilityMeasure_smul_add_smul
    (by rw [← ENNReal.ofReal_add ha hb, hab, ENNReal.ofReal_one]) Q Q'

omit [IsProbabilityMeasure Q] [IsProbabilityMeasure Q'] in
/-- The integral against a mixture of two measures. -/
theorem integral_mixture (hε : ε ∈ Icc (0 : ℝ) 1) {g : X → ℝ} (hg : Integrable g Q)
    (hg' : Integrable g Q') :
    ∫ x, g x ∂(ENNReal.ofReal (1 - ε) • Q + ENNReal.ofReal ε • Q') =
      (∫ x, g x ∂Q) + ε * ((∫ x, g x ∂Q') - ∫ x, g x ∂Q) := by
  rw [integral_ofReal_smul_add_ofReal_smul (sub_nonneg.2 hε.2) hε.1 hg hg']
  simp only [smul_eq_mul]
  ring

/-- Changing the law of one coordinate of a product changes an integral by the average over the
other coordinates of the change of the integral in that coordinate. -/
theorem integral_pi_update_eq_integral_insertNth {n : ℕ} (μ : Fin (n + 1) → Measure X)
    [∀ i, IsProbabilityMeasure (μ i)] (i : Fin (n + 1)) (ν : Measure X) [IsProbabilityMeasure ν]
    {G : (Fin (n + 1) → X) → ℝ} (hG : Measurable G) {B : ℝ} (hB : ∀ y, |G y| ≤ B) :
    ∫ y, G y ∂Measure.pi (update μ i ν) =
      ∫ y, ∫ x, G (i.insertNth x y) ∂ν ∂Measure.pi (fun j => μ (i.succAbove j)) := by
  have : ∀ j, IsProbabilityMeasure (update μ i ν j) := fun j => by
    rcases eq_or_ne j i with rfl | h
    · rw [update_self]
      infer_instance
    · rw [update_of_ne h]
      infer_instance
  have h := (measurePreserving_piFinSuccAbove (update μ i ν) i).symm
  have h1 : update μ i ν i = ν := update_self ..
  have h2 : (fun j => update μ i ν (i.succAbove j)) = fun j => μ (i.succAbove j) :=
    funext fun j => update_of_ne (i.succAbove_ne j) ..
  rw [h1, h2] at h
  rw [← h.integral_comp', integral_prod_symm]
  · rfl
  · refine .of_bound (hG.comp (MeasurableEquiv.measurable _)).aestronglyMeasurable B ?_
    exact ae_of_all _ fun _ => (Real.norm_eq_abs _).trans_le (hB _)

/-- **Mixing the law of one coordinate** of a product: replacing the law `Q` of the coordinate `k`
by `(1 - ε) Q + ε Q'` changes the integral of `G` by `ε` times the average over the other
coordinates of the change from `Q` to `Q'` in the coordinate `k`. -/
theorem integral_pi_update_mixture_sub {n : ℕ} (hε : ε ∈ Icc (0 : ℝ) 1)
    (μ : Fin (n + 1) → Measure X) [∀ i, IsProbabilityMeasure (μ i)] (k : Fin (n + 1))
    {G : (Fin (n + 1) → X) → ℝ} (hG : Measurable G) {B : ℝ} (hB : ∀ y, |G y| ≤ B) :
    (∫ y, G y ∂Measure.pi (update μ k (ENNReal.ofReal (1 - ε) • Q + ENNReal.ofReal ε • Q'))) -
        ∫ y, G y ∂Measure.pi (update μ k Q) =
      ε * ∫ y, ((∫ x, G (k.insertNth x y) ∂Q') - ∫ x, G (k.insertNth x y) ∂Q)
        ∂Measure.pi fun j => μ (k.succAbove j) := by
  have : IsProbabilityMeasure (ENNReal.ofReal (1 - ε) • Q + ENNReal.ofReal ε • Q') :=
    TauCeti.MeasureTheory.isProbabilityMeasure_ofReal_smul_add_ofReal_smul hε.1 hε.2 _ _
  have hjoint : Measurable fun p : (Fin n → X) × X => G (k.insertNth p.2 p.1) :=
    hG.comp ((MeasurableEquiv.piFinSuccAbove (fun _ => X) k).symm.measurable.comp
      measurable_swap)
  have hint : ∀ (ν : Measure X) [IsProbabilityMeasure ν] y,
      Integrable (fun x => G (k.insertNth x y)) ν := fun ν _ y =>
    .of_bound (hjoint.comp measurable_prodMk_left).aestronglyMeasurable B
      (ae_of_all _ fun x => (Real.norm_eq_abs _).trans_le (hB _))
  have hI : ∀ (ν : Measure X) [IsProbabilityMeasure ν],
      Integrable (fun y => ∫ x, G (k.insertNth x y) ∂ν)
        (Measure.pi fun j => μ (k.succAbove j)) := fun ν _ =>
    .of_bound (hjoint.stronglyMeasurable.integral_prod_right' (ν := ν)).aestronglyMeasurable B
      (ae_of_all _ fun y => (norm_integral_le_of_norm_le_const
        (ae_of_all _ fun x => (Real.norm_eq_abs _).trans_le (hB _))).trans_eq (by simp))
  rw [integral_pi_update_eq_integral_insertNth μ k _ hG hB,
    integral_pi_update_eq_integral_insertNth μ k _ hG hB, ← integral_sub (hI _) (hI _),
    ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  dsimp only
  rw [integral_mixture hε (hint Q y) (hint Q' y), add_sub_cancel_left]

/-- **One coordinate at a time.** If changing one coordinate from `Q` to `Q'` changes the integral
of `G` by at most `C`, then mixing in `ε Q'` in the coordinates of `S` changes it by at most
`ε C |S|`. -/
theorem abs_integral_pi_piecewise_sub_le {n : ℕ} (hε : ε ∈ Icc (0 : ℝ) 1)
    {G : (Fin (n + 1) → X) → ℝ} (hG : Measurable G) {B C : ℝ} (hB : ∀ y, |G y| ≤ B)
    (hC : ∀ (i : Fin (n + 1)) y,
      |(∫ x, G (i.insertNth x y) ∂Q') - ∫ x, G (i.insertNth x y) ∂Q| ≤ C)
    (S : Finset (Fin (n + 1))) :
    |(∫ y, G y ∂Measure.pi (S.piecewise
          (fun _ => ENNReal.ofReal (1 - ε) • Q + ENNReal.ofReal ε • Q') fun _ => Q)) -
        ∫ y, G y ∂Measure.pi fun _ => Q| ≤ ε * C * #S := by
  set R := ENNReal.ofReal (1 - ε) • Q + ENNReal.ofReal ε • Q' with hR
  have : IsProbabilityMeasure R :=
    TauCeti.MeasureTheory.isProbabilityMeasure_ofReal_smul_add_ofReal_smul hε.1 hε.2 _ _
  induction S using Finset.induction_on with
  | empty => simp
  | insert k S hk ih =>
    have hprob : ∀ i, IsProbabilityMeasure (S.piecewise (fun _ => R) (fun _ => Q) i) :=
      isProbabilityMeasure_piecewise S
    have h1 : (insert k S).piecewise (fun _ => R) (fun _ => Q) =
        update (S.piecewise (fun _ => R) fun _ => Q) k R := Finset.piecewise_insert ..
    have h2 : update (S.piecewise (fun _ => R) fun _ => Q) k Q =
        S.piecewise (fun _ => R) (fun _ => Q) :=
      update_eq_self_iff.2 (Finset.piecewise_eq_of_notMem S _ (fun _ => Q) hk).symm
    have hstep : |(∫ y, G y ∂Measure.pi ((insert k S).piecewise (fun _ => R) fun _ => Q)) -
        ∫ y, G y ∂Measure.pi (S.piecewise (fun _ => R) fun _ => Q)| ≤ ε * C := by
      have h3 := integral_pi_update_mixture_sub (Q := Q) (Q' := Q') hε
        (S.piecewise (fun _ => R) fun _ => Q) k hG hB
      rw [← hR, ← h1, h2] at h3
      rw [h3, abs_mul, abs_of_nonneg hε.1]
      refine mul_le_mul_of_nonneg_left ?_ hε.1
      simpa using norm_integral_le_of_norm_le_const
        (μ := Measure.pi fun j => S.piecewise (fun _ => R) (fun _ => Q) (k.succAbove j))
        (ae_of_all _ fun y => (Real.norm_eq_abs _).trans_le (hC k y))
    rw [card_insert_of_notMem hk, Nat.cast_add_one, mul_add, mul_one]
    refine (abs_sub_le _ (∫ y, G y ∂Measure.pi (S.piecewise (fun _ => R) fun _ => Q)) _).trans ?_
    rw [add_comm (ε * C * #S)]
    exact add_le_add hstep ih

/-- **The telescoping identity** for a product of mixtures: replacing `Q` by
`(1 - ε) Q + ε Q'` in all coordinates changes the integral of `G` by `ε` times the sum over the
coordinates of the average change in that coordinate, the earlier coordinates being already
mixed. -/
theorem integral_pi_mixture_sub {n : ℕ} (hε : ε ∈ Icc (0 : ℝ) 1) {G : (Fin (n + 1) → X) → ℝ}
    (hG : Measurable G) {B : ℝ} (hB : ∀ y, |G y| ≤ B) :
    (∫ y, G y ∂Measure.pi fun _ => ENNReal.ofReal (1 - ε) • Q + ENNReal.ofReal ε • Q') -
        ∫ y, G y ∂Measure.pi (fun _ => Q) =
      ε * ∑ k : Fin (n + 1), ∫ y, ((∫ x, G (k.insertNth x y) ∂Q') -
          ∫ x, G (k.insertNth x y) ∂Q) ∂Measure.pi (fun j =>
            (Finset.Iio k).piecewise
              (fun _ => ENNReal.ofReal (1 - ε) • Q + ENNReal.ofReal ε • Q') (fun _ => Q)
              (k.succAbove j)) := by
  set R := ENNReal.ofReal (1 - ε) • Q + ENNReal.ofReal ε • Q' with hR
  have : IsProbabilityMeasure R :=
    TauCeti.MeasureTheory.isProbabilityMeasure_ofReal_smul_add_ofReal_smul hε.1 hε.2 _ _
  set S : ℕ → Finset (Fin (n + 1)) := fun m => univ.filter fun j => (j : ℕ) < m with hS
  set I : ℕ → ℝ := fun m => ∫ y, G y ∂Measure.pi ((S m).piecewise (fun _ => R) fun _ => Q)
    with hI
  have hS0 : S 0 = ∅ := by simp [hS]
  have hSn : S (n + 1) = Finset.univ := by
    ext j
    simp [hS, Nat.le_of_lt_succ j.is_lt]
  have h0 : I 0 = ∫ y, G y ∂Measure.pi fun _ => Q := by
    simp only [I]
    rw [hS0, Finset.piecewise_empty]
  have hn : I (n + 1) = ∫ y, G y ∂Measure.pi fun _ => R := by
    simp only [I]
    rw [hSn, Finset.piecewise_univ]
  rw [← h0, ← hn, ← sum_range_sub I, ← Fin.sum_univ_eq_sum_range fun m => I (m + 1) - I m,
    mul_sum]
  refine sum_congr rfl fun k _ => ?_
  have hSk : S k = Finset.Iio k := by
    ext j
    simp [hS]
  have hSk1 : S (k + 1) = insert k (Finset.Iio k) := by
    ext j
    simp only [hS, mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_Iio,
      Fin.ext_iff, Fin.lt_def]
    omega
  have hprob : ∀ i, IsProbabilityMeasure
      ((Finset.Iio k).piecewise (fun _ => R) (fun _ => Q) i) :=
    isProbabilityMeasure_piecewise _
  have h2 : update ((Finset.Iio k).piecewise (fun _ => R) fun _ => Q) k Q =
      (Finset.Iio k).piecewise (fun _ => R) (fun _ => Q) :=
    update_eq_self_iff.2 (Finset.piecewise_eq_of_notMem _ _ (fun _ => Q)
      Finset.notMem_Iio_self).symm
  have h3 := integral_pi_update_mixture_sub (Q := Q) (Q' := Q') hε
    ((Finset.Iio k).piecewise (fun _ => R) fun _ => Q) k hG hB
  rw [← hR, ← Finset.piecewise_insert, h2] at h3
  have hIT (m : ℕ) (T : Finset (Fin (n + 1))) (hT : S m = T) :
      I m = ∫ y, G y ∂Measure.pi (T.piecewise (fun _ => R) fun _ => Q) := by rw [← hT]
  rw [hIT _ _ hSk1, hIT _ _ hSk]
  exact h3

/-- **The derivative of a product integral along a mixture**: at `ε = 0` the derivative of the
integral of `G` against the product of the laws `(1 - ε) Q + ε Q'` is the sum over the coordinates
of the average change when that coordinate gets the law `Q'` instead of `Q`. -/
theorem hasDerivWithinAt_integral_pi_mixture {n : ℕ} {G : (Fin (n + 1) → X) → ℝ}
    (hG : Measurable G) {B : ℝ} (hB : ∀ y, |G y| ≤ B) :
    HasDerivWithinAt (fun ε : ℝ => ∫ y, G y
        ∂Measure.pi fun _ => ENNReal.ofReal (1 - ε) • Q + ENNReal.ofReal ε • Q')
      (∑ k : Fin (n + 1), ∫ y, ((∫ x, G (k.insertNth x y) ∂Q') - ∫ x, G (k.insertNth x y) ∂Q)
        ∂Measure.pi fun _ => Q) (Icc 0 1) 0 := by
  have hint (ν : Fin (n + 1) → Measure X) [∀ i, IsFiniteMeasure (ν i)] :
      Integrable G (Measure.pi ν) :=
    .of_bound hG.aestronglyMeasurable B
      (ae_of_all _ fun y => (Real.norm_eq_abs _).trans_le (hB y))
  have hvertex (q : Fin (n + 1) → Bool) :
      Integrable G (Measure.pi fun i => if q i then Q' else Q) := by
    have (i : Fin (n + 1)) : IsFiniteMeasure (if q i then Q' else Q) := by
      split_ifs <;> infer_instance
    exact hint _
  have hmix (t : ℝ) : t.toNNReal • Q' + (1 - t).toNNReal • Q =
      ENNReal.ofReal (1 - t) • Q + ENNReal.ofReal t • Q' := add_comm _ _
  have h := hasDerivWithinAt_integral_pi_convexCombination (ν₀ := fun _ => Q)
    (ν₁ := fun _ => Q') (p := fun t _ => t) (p' := fun _ => 1) (s := Icc (0 : ℝ) 1) (x := 0)
    (fun _ ht _ => ht) (fun _ => hasDerivWithinAt_id 0 _) hvertex
  have h0 : ENNReal.ofReal (1 - 0) • Q + ENNReal.ofReal 0 • Q' = Q := by simp
  simp only [hmix, h0, one_smul] at h
  refine h.congr_deriv (sum_congr rfl fun k _ => ?_)
  have hface (ν : Measure X) [IsProbabilityMeasure ν] :
      ∫ y, G y ∂Measure.pi (update (fun _ => Q) k ν) =
        ∫ y, ∫ x, G (k.insertNth x y) ∂ν ∂Measure.pi fun _ => Q :=
    integral_pi_update_eq_integral_insertNth _ k ν hG hB
  have hi (ν : Measure X) [IsProbabilityMeasure ν] :
      Integrable (fun y => ∫ x, G (k.insertNth x y) ∂ν) (Measure.pi fun _ : Fin n => Q) := by
    have hjoint : Measurable fun p : (Fin n → X) × X => G (k.insertNth p.2 p.1) :=
      hG.comp ((MeasurableEquiv.piFinSuccAbove (fun _ => X) k).symm.measurable.comp
        measurable_swap)
    refine .of_bound (hjoint.stronglyMeasurable.integral_prod_right' (ν := ν)).aestronglyMeasurable
      B (ae_of_all _ fun y => ?_)
    simpa using norm_integral_le_of_norm_le_const (μ := ν)
      (ae_of_all _ fun x => (Real.norm_eq_abs _).trans_le (hB (k.insertNth x y)))
  rw [hface Q', hface Q, integral_sub (hi Q') (hi Q)]

end MeasureTheory
