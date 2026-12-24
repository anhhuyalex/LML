/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Prod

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
* `MeasureTheory.abs_integral_pi_piecewise_sub_le`: the linear bound;
* `MeasureTheory.integral_pi_mixture_sub`: the telescoping identity.
-/

@[expose] public section

open Finset Set Function
open scoped ENNReal

namespace MeasureTheory

/-- A family that takes its laws from two families of probability measures. -/
theorem isProbabilityMeasure_piecewise {ι : Type*} [DecidableEq ι] {X : ι → Type*}
    [∀ i, MeasurableSpace (X i)] {μ ν : ∀ i, Measure (X i)} [∀ i, IsProbabilityMeasure (μ i)]
    [∀ i, IsProbabilityMeasure (ν i)] (s : Finset ι) (i : ι) :
    IsProbabilityMeasure (s.piecewise μ ν i) :=
  s.piecewise_cases μ ν (fun ρ => IsProbabilityMeasure ρ) inferInstance inferInstance

variable {X : Type*} [MeasurableSpace X] {Q Q' : Measure X} [IsProbabilityMeasure Q]
  [IsProbabilityMeasure Q'] {ε : ℝ}

/-- A mixture of two probability measures is a probability measure. -/
theorem isProbabilityMeasure_mixture (hε : ε ∈ Icc (0 : ℝ) 1) :
    IsProbabilityMeasure (ENNReal.ofReal (1 - ε) • Q + ENNReal.ofReal ε • Q') := by
  refine ⟨?_⟩
  simp [← ENNReal.ofReal_add (sub_nonneg.2 hε.2) hε.1]

/-- A convex combination of two probability measures is a probability measure. This is
`isProbabilityMeasure_mixture` with two coefficients. -/
theorem isProbabilityMeasure_ofReal_smul_add {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) : IsProbabilityMeasure (ENNReal.ofReal a • Q + ENNReal.ofReal b • Q') :=
  eq_sub_of_add_eq hab ▸ isProbabilityMeasure_mixture ⟨hb, by linarith⟩

omit [IsProbabilityMeasure Q] [IsProbabilityMeasure Q'] in
/-- The integral against a mixture of two measures. -/
theorem integral_mixture (hε : ε ∈ Icc (0 : ℝ) 1) {g : X → ℝ} (hg : Integrable g Q)
    (hg' : Integrable g Q') :
    ∫ x, g x ∂(ENNReal.ofReal (1 - ε) • Q + ENNReal.ofReal ε • Q') =
      (∫ x, g x ∂Q) + ε * ((∫ x, g x ∂Q') - ∫ x, g x ∂Q) := by
  rw [integral_add_measure (hg.smul_measure ENNReal.ofReal_ne_top)
      (hg'.smul_measure ENNReal.ofReal_ne_top), integral_smul_measure, integral_smul_measure,
    ENNReal.toReal_ofReal (sub_nonneg.2 hε.2), ENNReal.toReal_ofReal hε.1, smul_eq_mul,
    smul_eq_mul]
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
  have : IsProbabilityMeasure R := isProbabilityMeasure_mixture hε
  induction S using Finset.induction_on with
  | empty => simp
  | insert k S hk ih =>
    have hprob : ∀ i, IsProbabilityMeasure (S.piecewise (fun _ => R) (fun _ => Q) i) :=
      isProbabilityMeasure_piecewise S
    have h1 : (insert k S).piecewise (fun _ => R) (fun _ => Q) =
        update (S.piecewise (fun _ => R) fun _ => Q) k R := Finset.piecewise_insert ..
    have h2 : S.piecewise (fun _ => R) (fun _ => Q) =
        update (S.piecewise (fun _ => R) fun _ => Q) k Q := by
      exact (update_eq_self_iff.2 (Finset.piecewise_eq_of_notMem _ _ _ hk).symm).symm
    have hfib : ∀ y, Measurable fun x => G (k.insertNth x y) := fun y =>
      hG.comp ((MeasurableEquiv.piFinSuccAbove (fun _ => X) k).symm.measurable.comp
        measurable_prodMk_right)
    have hint : ∀ (ν : Measure X) [IsProbabilityMeasure ν] y,
        Integrable (fun x => G (k.insertNth x y)) ν := fun ν _ y =>
      .of_bound (hfib y).aestronglyMeasurable B
        (ae_of_all _ fun x => (Real.norm_eq_abs _).trans_le (hB _))
    have hjoint : Measurable fun p : (Fin n → X) × X => G (k.insertNth p.2 p.1) :=
      hG.comp ((MeasurableEquiv.piFinSuccAbove (fun _ => X) k).symm.measurable.comp
        measurable_swap)
    set ν := Measure.pi fun j => S.piecewise (fun _ => R) (fun _ => Q) (k.succAbove j) with hν
    have : ∀ j, IsProbabilityMeasure (S.piecewise (fun _ => R) (fun _ => Q) (k.succAbove j)) :=
      fun j => hprob _
    have hI : ∀ (κ : Measure X) [IsProbabilityMeasure κ],
        Integrable (fun y => ∫ x, G (k.insertNth x y) ∂κ) ν := fun κ _ =>
      .of_bound (hjoint.stronglyMeasurable.integral_prod_right' (ν := κ)).aestronglyMeasurable B
        (ae_of_all _ fun y => (norm_integral_le_of_norm_le_const
          (ae_of_all _ fun x => (Real.norm_eq_abs _).trans_le (hB _))).trans_eq (by simp))
    have hstep : |(∫ y, G y ∂Measure.pi ((insert k S).piecewise (fun _ => R) fun _ => Q)) -
        ∫ y, G y ∂Measure.pi (S.piecewise (fun _ => R) fun _ => Q)| ≤ ε * C := by
      conv_lhs => rw [h1]; arg 1; arg 2; rw [h2]
      have h3 : update (update (S.piecewise (fun _ => R) fun _ => Q) k Q) k R =
          update (S.piecewise (fun _ => R) fun _ => Q) k R := update_idem ..
      rw [integral_pi_update_eq_integral_insertNth _ k R hG hB,
        integral_pi_update_eq_integral_insertNth _ k Q hG hB, ← hν, ← integral_sub (hI R) (hI Q)]
      rw [← Real.norm_eq_abs]
      refine (norm_integral_le_of_norm_le_const (μ := ν) (C := ε * C)
        (ae_of_all _ fun y => ?_)).trans_eq (by rw [probReal_univ, mul_one])
      rw [hR, integral_mixture hε (hint Q y) (hint Q' y), add_sub_cancel_left, Real.norm_eq_abs,
        abs_mul, abs_of_nonneg hε.1]
      exact mul_le_mul_of_nonneg_left (hC k y) hε.1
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
  have : IsProbabilityMeasure R := isProbabilityMeasure_mixture hε
  set S : ℕ → Finset (Fin (n + 1)) := fun m => univ.filter fun j => (j : ℕ) < m with hS
  set I : ℕ → ℝ := fun m => ∫ y, G y ∂Measure.pi ((S m).piecewise (fun _ => R) fun _ => Q)
    with hI
  have hS0 : S 0 = ∅ := by simp [hS]
  have hSn : S (n + 1) = Finset.univ := by
    ext j
    simp [hS, Nat.le_of_lt_succ j.is_lt]
  have h0 : I 0 = ∫ y, G y ∂Measure.pi fun _ => Q := by
    change ∫ y, G y ∂Measure.pi ((S 0).piecewise (fun _ => R) fun _ => Q) = _
    rw [hS0, Finset.piecewise_empty]
  have hn : I (n + 1) = ∫ y, G y ∂Measure.pi fun _ => R := by
    change ∫ y, G y ∂Measure.pi ((S (n + 1)).piecewise (fun _ => R) fun _ => Q) = _
    rw [hSn, Finset.piecewise_univ]
  rw [← h0, ← hn, ← sum_range_sub I, ← Fin.sum_univ_eq_sum_range fun m => I (m + 1) - I m,
    mul_sum]
  refine sum_congr rfl fun k _ => ?_
  have hSk : S k = Finset.Iio k := by
    ext j
    simp [hS]
  have hSk1 : S (k + 1) = insert k (Finset.Iio k) := by
    ext j
    simp only [hS, mem_filter, Finset.mem_univ, true_and]
    rw [Finset.mem_insert, Finset.mem_Iio, or_comm, ← le_iff_lt_or_eq, Nat.lt_succ_iff]
    rfl
  have hprob : ∀ i, IsProbabilityMeasure
      ((Finset.Iio k).piecewise (fun _ => R) (fun _ => Q) i) :=
    isProbabilityMeasure_piecewise _
  have h2 : (Finset.Iio k).piecewise (fun _ => R) (fun _ => Q) =
      update ((Finset.Iio k).piecewise (fun _ => R) fun _ => Q) k Q := by
    exact (update_eq_self_iff.2 (Finset.piecewise_eq_of_notMem _ _ _ (by simp)).symm).symm
  have hjoint : Measurable fun p : (Fin n → X) × X => G (k.insertNth p.2 p.1) :=
    hG.comp ((MeasurableEquiv.piFinSuccAbove (fun _ => X) k).symm.measurable.comp
      measurable_swap)
  have hint : ∀ (ν : Measure X) [IsProbabilityMeasure ν] y,
      Integrable (fun x => G (k.insertNth x y)) ν := fun ν _ y =>
    .of_bound (hjoint.comp measurable_prodMk_left).aestronglyMeasurable B
      (ae_of_all _ fun x => (Real.norm_eq_abs _).trans_le (hB _))
  set ν := Measure.pi fun j => (Finset.Iio k).piecewise (fun _ => R) (fun _ => Q) (k.succAbove j)
    with hν
  have : ∀ j, IsProbabilityMeasure
      ((Finset.Iio k).piecewise (fun _ => R) (fun _ => Q) (k.succAbove j)) := fun j => hprob _
  have hIi : ∀ (κ : Measure X) [IsProbabilityMeasure κ],
      Integrable (fun y => ∫ x, G (k.insertNth x y) ∂κ) ν := fun κ _ =>
    .of_bound (hjoint.stronglyMeasurable.integral_prod_right' (ν := κ)).aestronglyMeasurable B
      (ae_of_all _ fun y => (norm_integral_le_of_norm_le_const
        (ae_of_all _ fun x => (Real.norm_eq_abs _).trans_le (hB _))).trans_eq (by simp))
  have e1 : I (k + 1) = ∫ y, ∫ x, G (k.insertNth x y) ∂R ∂ν := by
    change ∫ y, G y ∂Measure.pi ((S (k + 1)).piecewise (fun _ => R) fun _ => Q) = _
    rw [hSk1, Finset.piecewise_insert]
    exact integral_pi_update_eq_integral_insertNth _ k R hG hB
  have e0 : I k = ∫ y, ∫ x, G (k.insertNth x y) ∂Q ∂ν := by
    change ∫ y, G y ∂Measure.pi ((S k).piecewise (fun _ => R) fun _ => Q) = _
    rw [hSk, hν, ← integral_pi_update_eq_integral_insertNth _ k Q hG hB, ← h2]
  rw [e1, e0, ← integral_sub (hIi R) (hIi Q), ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  simp only [hR]
  rw [integral_mixture hε (hint Q y) (hint Q' y), add_sub_cancel_left]

end MeasureTheory
