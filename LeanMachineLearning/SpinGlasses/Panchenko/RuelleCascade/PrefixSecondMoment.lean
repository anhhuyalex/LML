/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Data.Fin.CommonPrefix
public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.FiniteProduct
public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.InfinitePi
public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.IteratedBound
public import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Constructions
public import LeanMachineLearning.SpinGlasses.Panchenko.RuelleCascade.CascadeLaw
public import LeanMachineLearning.SpinGlasses.Panchenko.RuelleCascade.PathLabel
public import Mathlib.Analysis.Convex.Integral

/-!
# Restored Gaussian pattern moments on Ruelle cascades (OpenAI, Proposition 6.2)

This file provides the prefix conditional second moments used in Proposition 6.2
(`prefixCondMean`, `prefixSecondMoment`), over an arbitrary probability space `(E, τ)`. For any
bounded measurable `h : (Fin r → E) → ℝ`, the sequence `i ↦ prefixSecondMoment τ r h i`
(`i : Fin (r + 1)`) is nondecreasing, nonnegative, bounded by `‖h‖_∞^2`, equals `∫ h^2 dτ^r` at
`i = Fin.last r` (so it is at most the mean of any `k ≥ h²`,
`prefixSecondMoment_le_integral_of_sq_le`), and gives the exact expectation of
`h (label α) * h (label β)` under i.i.d. tree-edge labels when `prefixOverlap α β = i`. For two
independent components (`ι = Fin 2`) the product expectation is its square.
`exists_integral_pathMark_mul_eq_prefixSecondMoment` transfers this to marks generated along the
paths from i.i.d. labels, such as the tilted marks after a change of density (`DensityWeight.lean`).

The atom-preserving grid rounding of overlap laws (`roundedCascadeMeasure`), the other ingredient
of Proposition 6.2, is in `OverlapLawRounding.lean`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Function

namespace SpinGlasses

section PrefixMoments

variable {E : Type*} [MeasurableSpace E] (τ : Measure E) [IsProbabilityMeasure τ]

/-- Join a prefix `u : Fin i → α` and a suffix `v : Fin (r - i) → α` into a vector of length `r`. -/
def joinPrefixSuffix {α : Type*} (r : ℕ) (i : Fin (r + 1)) (u : Fin i.val → α)
    (v : Fin (r - i.val) → α) : Fin r → α :=
  fun j => if hj : j.val < i.val then u ⟨j.val, hj⟩ else v ⟨j.val - i.val, by omega⟩

/-- Conditional mean of `h : (Fin r → E) → ℝ` given the first `i` coordinates under `τ^r`. -/
noncomputable def prefixCondMean (r : ℕ) (h : (Fin r → E) → ℝ) (i : Fin (r + 1))
    (u : Fin i.val → E) : ℝ :=
  ∫ v : Fin (r - i.val) → E, h (joinPrefixSuffix r i u v) ∂(Measure.pi fun _ => τ)

/-- Second moment of the conditional mean of `h` given the first `i` coordinates under `τ^r`. -/
noncomputable def prefixSecondMoment (r : ℕ) (h : (Fin r → E) → ℝ) (i : Fin (r + 1)) : ℝ :=
  ∫ u : Fin i.val → E, (prefixCondMean τ r h i u) ^ 2 ∂(Measure.pi fun _ => τ)

private lemma measurable_joinPrefixSuffix (r : ℕ) (i : Fin (r + 1)) :
    Measurable fun p : (Fin i.val → E) × (Fin (r - i.val) → E) =>
      joinPrefixSuffix r i p.1 p.2 := by
  refine measurable_pi_iff.2 fun j => ?_
  dsimp only [joinPrefixSuffix]
  split_ifs <;> fun_prop

private lemma measurable_prefixCondMean {r : ℕ} {h : (Fin r → E) → ℝ} (hh : Measurable h)
    (i : Fin (r + 1)) : Measurable (prefixCondMean τ r h i) :=
  (StronglyMeasurable.integral_prod_right
    (f := fun u v => h (joinPrefixSuffix r i u v))
    (hh.comp (measurable_joinPrefixSuffix r i)).stronglyMeasurable).measurable

private lemma abs_prefixCondMean_le {r : ℕ} {h : (Fin r → E) → ℝ} {M : ℝ}
    (hM : ∀ x, |h x| ≤ M) (i : Fin (r + 1)) (u : Fin i.val → E) :
    |prefixCondMean τ r h i u| ≤ M :=
  abs_integral_le_of_forall_abs_le _ fun _ => hM _

private lemma sq_prefixCondMean_le {r : ℕ} {h : (Fin r → E) → ℝ} {M : ℝ}
    (hM : ∀ x, |h x| ≤ M) (i : Fin (r + 1)) (u : Fin i.val → E) :
    ‖prefixCondMean τ r h i u ^ 2‖ ≤ M ^ 2 := by
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact sq_le_sq.2 ((abs_prefixCondMean_le τ hM i u).trans (le_abs_self M))

omit [IsProbabilityMeasure τ] in
theorem prefixSecondMoment_nonneg (r : ℕ) (h : (Fin r → E) → ℝ) (i : Fin (r + 1)) :
    0 ≤ prefixSecondMoment τ r h i :=
  integral_nonneg fun _ => sq_nonneg _

theorem prefixSecondMoment_le {r : ℕ} {h : (Fin r → E) → ℝ} {M : ℝ}
    (hM : ∀ x, |h x| ≤ M) (i : Fin (r + 1)) :
    prefixSecondMoment τ r h i ≤ M ^ 2 := by
  calc prefixSecondMoment τ r h i
      ≤ ∫ _u : Fin i.val → E, M ^ 2 ∂(Measure.pi fun _ => τ) :=
        integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _) (integrable_const _)
          (ae_of_all _ fun u => (Real.le_norm_self _).trans (sq_prefixCondMean_le τ hM i u))
    _ = M ^ 2 := by simp

/-- Conditioning on all coordinates does not change the function. -/
theorem prefixCondMean_last (r : ℕ) (h : (Fin r → E) → ℝ)
    (u : Fin r → E) : prefixCondMean τ r h (Fin.last r) u = h u := by
  have heq : ∀ v : Fin (r - r) → E, joinPrefixSuffix r (Fin.last r) u v = u := fun v =>
    funext fun j => by simp [joinPrefixSuffix, j.isLt]
  change ∫ v : Fin (r - r) → E, h (joinPrefixSuffix r (Fin.last r) u v)
    ∂(Measure.pi fun _ => τ) = _
  simp_rw [heq]
  simp

theorem prefixSecondMoment_last (r : ℕ) (h : (Fin r → E) → ℝ) :
    prefixSecondMoment τ r h (Fin.last r) =
      ∫ u : Fin r → E, (h u) ^ 2 ∂(Measure.pi fun _ => τ) :=
  integral_congr_ae (ae_of_all _ fun u => congrArg (· ^ 2) (prefixCondMean_last τ r h u))

/-- **Tower property of the prefix means**: conditioning on `k` coordinates is the average over
coordinate `k` of conditioning on `k + 1` coordinates. -/
theorem prefixCondMean_eq_integral_snoc {r : ℕ} {h : (Fin r → E) → ℝ} (hh : Measurable h)
    {M : ℝ} (hM : ∀ x, |h x| ≤ M) {k : ℕ} (hk : k < r) (u : Fin k → E) :
    prefixCondMean τ r h ⟨k, by omega⟩ u =
      ∫ t : E, prefixCondMean τ r h ⟨k + 1, by omega⟩ (Fin.snoc u t) ∂τ := by
  have hsub : r - k = (r - (k + 1)) + 1 := by omega
  let e : E × (Fin (r - (k + 1)) → E) ≃ᵐ (Fin (r - k) → E) :=
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin ((r - (k + 1)) + 1) => E) 0).symm.trans
      (MeasurableEquiv.piCongrLeft (fun _ => E) (finCongr hsub.symm))
  have hmp : MeasurePreserving e (τ.prod (Measure.pi fun _ : Fin (r - (k + 1)) => τ))
      (Measure.pi fun _ : Fin (r - k) => τ) :=
    (measurePreserving_piCongrLeft (fun _ => τ) (finCongr hsub.symm)).comp
      (measurePreserving_piFinSuccAbove (fun _ : Fin ((r - (k + 1)) + 1) => τ) 0).symm
  have hjoin : ∀ (u : Fin k → E) (t : E) (v' : Fin (r - (k + 1)) → E),
      joinPrefixSuffix r ⟨k, by omega⟩ u (e (t, v')) =
        joinPrefixSuffix r ⟨k + 1, by omega⟩ (Fin.snoc u t) v' := fun u t v' => by
    funext j
    dsimp only [joinPrefixSuffix]
    by_cases h1 : j.val < k
    · have h2 : j.val < k + 1 := by omega
      simp only [h1, ↓reduceDIte, h2]
      have hcast : (⟨j.val, h2⟩ : Fin (k + 1)) = (⟨j.val, h1⟩ : Fin k).castSucc := rfl
      rw [hcast, Fin.snoc_castSucc]
    · by_cases h2 : j.val = k
      · have h3 : j.val < k + 1 := by omega
        simp only [h1, ↓reduceDIte, h3]
        have hlast : (⟨j.val, h3⟩ : Fin (k + 1)) = Fin.last k := Fin.ext h2
        rw [hlast, Fin.snoc_last]
        have hidx : (finCongr hsub.symm).symm ⟨j.val - k, by omega⟩ =
            (0 : Fin ((r - (k + 1)) + 1)) := Fin.ext (by simp [h2])
        change (MeasurableEquiv.piFinSuccAbove (fun _ : Fin ((r - (k + 1)) + 1) => E) 0).symm
          (t, v') ((finCongr hsub.symm).symm ⟨j.val - k, by omega⟩) = t
        rw [hidx, MeasurableEquiv.piFinSuccAbove_symm_apply]
        simp
      · have h3 : ¬ j.val < k + 1 := by omega
        simp only [h1, ↓reduceDIte, h3]
        have hidx : (finCongr hsub.symm).symm ⟨j.val - k, by omega⟩ =
            (⟨j.val - (k + 1), by omega⟩ : Fin (r - (k + 1))).succ := by
          apply Fin.ext
          change j.val - k = (j.val - (k + 1)) + 1
          omega
        change (MeasurableEquiv.piFinSuccAbove (fun _ : Fin ((r - (k + 1)) + 1) => E) 0).symm
          (t, v') ((finCongr hsub.symm).symm ⟨j.val - k, by omega⟩) = v' ⟨j.val - (k + 1), by omega⟩
        rw [hidx, MeasurableEquiv.piFinSuccAbove_symm_apply]
        exact Fin.insertNth_apply_succAbove (α := fun _ => E) 0 t v'
          ⟨j.val - (k + 1), by omega⟩
  change ∫ v, h (joinPrefixSuffix r ⟨k, by omega⟩ u v) ∂(Measure.pi fun _ => τ) = _
  rw [← hmp.integral_comp' (g := fun v => h (joinPrefixSuffix r ⟨k, by omega⟩ u v))]
  simp_rw [hjoin]
  have hint : Integrable (fun p : E × (Fin (r - (k + 1)) → E) =>
      h (joinPrefixSuffix r ⟨k + 1, by omega⟩ (Fin.snoc u p.1) p.2))
      (τ.prod (Measure.pi fun _ : Fin (r - (k + 1)) => τ)) :=
    .of_bound ((hh.comp (measurable_joinPrefixSuffix r ⟨k + 1, by omega⟩)).comp
      (((measurable_fin_snoc_pair (α := fun _ => E)).comp
        (measurable_const.prodMk measurable_fst)).prodMk
        measurable_snd)).aestronglyMeasurable M
      (ae_of_all _ fun p => by rw [Real.norm_eq_abs]; exact hM _)
  exact integral_prod _ hint

private lemma prefixSecondMoment_le_succ {r : ℕ} {h : (Fin r → E) → ℝ} (hh : Measurable h)
    {M : ℝ} (hM : ∀ x, |h x| ≤ M) {k : ℕ} (hk : k < r) :
    prefixSecondMoment τ r h ⟨k, by omega⟩ ≤ prefixSecondMoment τ r h ⟨k + 1, by omega⟩ := by
  let esnoc : (Fin k → E) × E ≃ᵐ (Fin (k + 1) → E) :=
    MeasurableEquiv.prodComm.trans
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => E) (Fin.last k)).symm
  have hmp_snoc : MeasurePreserving esnoc ((Measure.pi fun _ : Fin k => τ).prod τ)
      (Measure.pi fun _ : Fin (k + 1) => τ) :=
    (measurePreserving_piFinSuccAbove
      (fun _ : Fin (k + 1) => τ) (Fin.last k)).symm.comp Measure.measurePreserving_swap
  have hsnoc_eq : ∀ u t, esnoc (u, t) = Fin.snoc u t := fun u t => by
    funext j
    change (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => E) (Fin.last k)).symm
      (t, u) j = Fin.snoc (α := fun _ => E) u t j
    rw [MeasurableEquiv.piFinSuccAbove_symm_apply]
    cases j using Fin.lastCases with
    | last => simp
    | cast j' =>
      rw [Fin.snoc_castSucc]
      change (Fin.last k).insertNth (α := fun _ => E) t u j'.castSucc = u j'
      have h := Fin.insertNth_apply_succAbove (α := fun _ => E) (Fin.last k) t u j'
      rwa [Fin.succAbove_last] at h
  have hsq_le : ∀ u : Fin k → E,
      (prefixCondMean τ r h ⟨k, by omega⟩ u) ^ 2 ≤
        ∫ t : E, (prefixCondMean τ r h ⟨k + 1, by omega⟩ (Fin.snoc u t)) ^ 2 ∂τ := fun u => by
    rw [prefixCondMean_eq_integral_snoc τ hh hM hk u]
    have hfm : Measurable fun t : E => prefixCondMean τ r h ⟨k + 1, by omega⟩ (Fin.snoc u t) :=
      (measurable_prefixCondMean τ hh ⟨k + 1, by omega⟩).comp
        ((measurable_fin_snoc_pair (α := fun _ => E)).comp measurable_prodMk_left)
    have hi1 : Integrable (fun t : E =>
        prefixCondMean τ r h ⟨k + 1, by omega⟩ (Fin.snoc u t)) τ :=
      .of_bound hfm.aestronglyMeasurable M (ae_of_all _ fun t => by
        rw [Real.norm_eq_abs]; exact abs_prefixCondMean_le τ hM ⟨k + 1, by omega⟩ _)
    have hi2 : Integrable (fun t : E =>
        (prefixCondMean τ r h ⟨k + 1, by omega⟩ (Fin.snoc u t)) ^ 2) τ :=
      .of_bound (hfm.pow_const 2).aestronglyMeasurable (M ^ 2)
        (ae_of_all _ fun t => sq_prefixCondMean_le τ hM _ _)
    exact (even_two.convexOn_pow).map_integral_le (continuous_pow 2).continuousOn isClosed_univ
      (ae_of_all _ fun _ => mem_univ _) hi1 hi2
  have hi_l : Integrable (fun u : Fin k → E => (prefixCondMean τ r h ⟨k, by omega⟩ u) ^ 2)
      (Measure.pi fun _ => τ) :=
    .of_bound ((measurable_prefixCondMean τ hh ⟨k, by omega⟩).pow_const 2).aestronglyMeasurable
      (M ^ 2) (ae_of_all _ fun u => sq_prefixCondMean_le τ hM ⟨k, by omega⟩ u)
  have hi_r : Integrable (fun p : (Fin k → E) × E =>
      (prefixCondMean τ r h ⟨k + 1, by omega⟩ (Fin.snoc p.1 p.2)) ^ 2)
      ((Measure.pi fun _ : Fin k => τ).prod τ) := by
    have hcm_m : Measurable fun p : (Fin k → E) × E =>
        (prefixCondMean τ r h ⟨k + 1, by omega⟩ (Fin.snoc p.1 p.2)) ^ 2 :=
      ((measurable_prefixCondMean τ hh ⟨k + 1, by omega⟩).pow_const 2).comp
        (measurable_fin_snoc_pair (α := fun _ => E))
    exact .of_bound hcm_m.aestronglyMeasurable (M ^ 2)
      (ae_of_all _ fun p => sq_prefixCondMean_le τ hM _ _)
  calc prefixSecondMoment τ r h ⟨k, by omega⟩
      ≤ ∫ u, ∫ t, (prefixCondMean τ r h ⟨k + 1, by omega⟩ (Fin.snoc u t)) ^ 2 ∂τ
          ∂(Measure.pi fun _ : Fin k => τ) :=
        integral_mono hi_l hi_r.integral_prod_left hsq_le
    _ = ∫ p : (Fin k → E) × E, (prefixCondMean τ r h ⟨k + 1, by omega⟩ (esnoc p)) ^ 2
          ∂((Measure.pi fun _ : Fin k => τ).prod τ) := by
        rw [← integral_prod _ hi_r]; simp_rw [hsnoc_eq]
    _ = prefixSecondMoment τ r h ⟨k + 1, by omega⟩ :=
        hmp_snoc.integral_comp' (g := fun u => (prefixCondMean τ r h ⟨k + 1, by omega⟩ u) ^ 2)

theorem monotone_prefixSecondMoment {r : ℕ} {h : (Fin r → E) → ℝ} (hh : Measurable h)
    {M : ℝ} (hM : ∀ x, |h x| ≤ M) : Monotone (prefixSecondMoment τ r h) := by
  intro i j hij
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Fin.le_def.1 hij)
  induction d generalizing j with
  | zero =>
    have : i = j := Fin.ext (by omega)
    rw [this]
  | succ d ih =>
    have hj : i.val + d < r := by omega
    have hprev := ih (j := ⟨i.val + d, by omega⟩) (Fin.le_def.2 (Nat.le_add_right _ _)) rfl
    have hstep := prefixSecondMoment_le_succ τ hh hM hj
    have heq : (⟨i.val + d + 1, by omega⟩ : Fin (r + 1)) = j := Fin.ext hd.symm
    rw [heq] at hstep
    exact hprev.trans hstep

/-- The prefix second moments of `h` are at most the mean of any function `k ≥ h²`. In
Proposition 6.2 of the paper, `h` is the mean of `f′` and `k` the mean of `f′²` over the final
residual, so that `h² ≤ k` is Jensen's inequality and this is the bound `d_i ≤ d_d`. -/
theorem prefixSecondMoment_le_integral_of_sq_le {r : ℕ} {h k : (Fin r → E) → ℝ}
    (hh : Measurable h) {M : ℝ} (hM : ∀ x, |h x| ≤ M)
    (hk : Integrable k (Measure.pi fun _ => τ)) (hhk : ∀ x, h x ^ 2 ≤ k x) (i : Fin (r + 1)) :
    prefixSecondMoment τ r h i ≤ ∫ x, k x ∂(Measure.pi fun _ => τ) := by
  refine (monotone_prefixSecondMoment τ hh hM (Fin.le_last i)).trans ?_
  rw [prefixSecondMoment_last]
  refine integral_mono (hk.mono' (hh.pow_const 2).aestronglyMeasurable (ae_of_all _ fun x => ?_))
    hk hhk
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact hhk x

/-- Prepending a fixed coordinate `t` to a tuple is measurable. -/
private lemma measurable_fin_cons_const {r : ℕ} (t : E) :
    Measurable fun v : Fin r → E => (Fin.cons t v : Fin (r + 1) → E) :=
  (measurable_fin_cons_pair (α := fun _ => E)).comp (measurable_const.prodMk measurable_id)

/-- **Conditional means after adding a root coordinate.** Conditioning `h (t, ·)` on its first `k`
coordinates `u` is conditioning `h` on its first `k + 1` coordinates `(t, u)`. -/
private lemma prefixCondMean_cons {r : ℕ} (h : (Fin (r + 1) → E) → ℝ) (k : Fin (r + 1)) (t : E)
    (u : Fin k.val → E) :
    prefixCondMean τ r (fun v => h (Fin.cons t v)) k u =
      prefixCondMean τ (r + 1) h k.succ (Fin.cons t u) := by
  dsimp only [prefixCondMean]
  have heq_sub : r - k.val = r + 1 - k.succ.val := by simp [Fin.val_succ]
  let esub := MeasurableEquiv.piCongrLeft (fun _ : Fin (r + 1 - k.succ.val) => E)
    (finCongr heq_sub)
  have hmp_sub : MeasurePreserving esub (Measure.pi fun _ : Fin (r - k.val) => τ)
      (Measure.pi fun _ : Fin (r + 1 - k.succ.val) => τ) :=
    measurePreserving_piCongrLeft (fun _ => τ) (finCongr heq_sub)
  rw [← hmp_sub.integral_comp'
    (g := fun v => h (joinPrefixSuffix (r + 1) k.succ (Fin.cons t u) v))]
  refine integral_congr_ae (ae_of_all _ fun v => congrArg h (funext fun j => ?_))
  cases j using Fin.cases with
  | zero => simp [joinPrefixSuffix]
  | succ j' =>
    rw [Fin.cons_succ]
    change (if h : j'.val < k.val then u ⟨j'.val, h⟩ else v ⟨j'.val - k.val, by omega⟩) =
      (if h : j'.val + 1 < k.val + 1 then (Fin.cons t u : Fin (k.val + 1) → E) ⟨j'.val + 1, h⟩
        else esub v ⟨j'.val + 1 - (k.val + 1), by omega⟩)
    by_cases hj : j'.val < k.val
    · rw [dite_eq_left hj, dite_eq_left (by omega)]
      exact (Fin.cons_succ (α := fun _ => E) t u ⟨j'.val, hj⟩).symm
    · rw [dite_eq_right hj, dite_eq_right (by omega)]
      exact congrArg v (Fin.ext (by
        change j'.val - k.val = j'.val + 1 - (k.val + 1); omega))

private lemma measurable_prefixSecondMoment_cons {r : ℕ} {h : (Fin (r + 1) → E) → ℝ}
    (hh : Measurable h) (k : Fin (r + 1)) :
    Measurable fun t : E => prefixSecondMoment τ r (fun v => h (Fin.cons t v)) k := by
  have hcm : Measurable fun p : E × (Fin k.val → E) =>
      prefixCondMean τ r (fun v => h (Fin.cons p.1 v)) k p.2 :=
    (StronglyMeasurable.integral_prod_right
      (f := fun (p : E × (Fin k.val → E)) (v : Fin (r - k.val) → E) =>
        h (Fin.cons p.1 (joinPrefixSuffix r k p.2 v)))
      (hh.comp ((measurable_fin_cons_pair (α := fun _ => E)).comp (measurable_fst.fst.prodMk
        ((measurable_joinPrefixSuffix r k).comp
          (measurable_fst.snd.prodMk measurable_snd))))).stronglyMeasurable).measurable
  exact (StronglyMeasurable.integral_prod_right
    (f := fun t u => (prefixCondMean τ r (fun v => h (Fin.cons t v)) k u) ^ 2)
    (hcm.pow_const 2).stronglyMeasurable).measurable

/-- **Averaging over a root coordinate raises the prefix level by one**:
`∫ m_k(h(t, ·)) dτ(t) = m_{k+1}(h)`. -/
private lemma integral_prefixSecondMoment_cons {r : ℕ} {h : (Fin (r + 1) → E) → ℝ}
    (hh : Measurable h) {M : ℝ} (hM : ∀ x, |h x| ≤ M) (k : Fin (r + 1)) :
    ∫ t, prefixSecondMoment τ r (fun v => h (Fin.cons t v)) k ∂τ =
      prefixSecondMoment τ (r + 1) h k.succ := by
  let econs : E × (Fin k.val → E) ≃ᵐ (Fin (k.val + 1) → E) :=
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k.val + 1) => E) 0).symm
  have hecons : ∀ p, econs p = Fin.cons p.1 p.2 := fun p => by
    simp [econs, MeasurableEquiv.piFinSuccAbove_symm_apply]
  have hi : Integrable (fun p : E × (Fin k.val → E) =>
      (prefixCondMean τ (r + 1) h k.succ (econs p)) ^ 2)
      (τ.prod (Measure.pi fun _ : Fin k.val => τ)) :=
    .of_bound (((measurable_prefixCondMean τ hh k.succ).pow_const 2).comp
      econs.measurable).aestronglyMeasurable (M ^ 2)
        (ae_of_all _ fun p => sq_prefixCondMean_le τ hM _ _)
  calc ∫ t, prefixSecondMoment τ r (fun v => h (Fin.cons t v)) k ∂τ
      = ∫ t, ∫ u, (prefixCondMean τ (r + 1) h k.succ (econs (t, u))) ^ 2
          ∂(Measure.pi fun _ : Fin k.val => τ) ∂τ :=
        integral_congr_ae (ae_of_all _ fun t => integral_congr_ae (ae_of_all _ fun u => by
          simp only [hecons, prefixCondMean_cons]))
    _ = ∫ p, (prefixCondMean τ (r + 1) h k.succ (econs p)) ^ 2
          ∂(τ.prod (Measure.pi fun _ : Fin k.val => τ)) := (integral_prod _ hi).symm
    _ = prefixSecondMoment τ (r + 1) h k.succ :=
        (measurePreserving_piFinSuccAbove (fun _ : Fin (k.val + 1) => τ) 0).symm.integral_comp'
          (g := fun u => (prefixCondMean τ (r + 1) h k.succ u) ^ 2)

/-- **The prefix moment at level `0`** is the square of the mean:
`(∫ t, ∫ v, h(t, v) dτ^r(v) dτ(t))² = m_0(h)`. -/
private lemma sq_integral_integral_cons_eq_prefixSecondMoment_zero {r : ℕ}
    {h : (Fin (r + 1) → E) → ℝ} (hh : Measurable h) {M : ℝ} (hM : ∀ x, |h x| ≤ M) :
    (∫ t, ∫ v : Fin r → E, h (Fin.cons t v) ∂(Measure.pi fun _ => τ) ∂τ) ^ 2 =
      prefixSecondMoment τ (r + 1) h 0 := by
  change _ = ∫ u : Fin 0 → E, (prefixCondMean τ (r + 1) h 0 u) ^ 2 ∂(Measure.pi fun _ => τ)
  rw [show (fun u : Fin 0 → E => (prefixCondMean τ (r + 1) h 0 u) ^ 2) =
      fun _ => (prefixCondMean τ (r + 1) h 0 Fin.elim0) ^ 2 from
    funext fun u => by rw [Subsingleton.elim u Fin.elim0], integral_const, probReal_univ,
    one_smul]
  congr 1
  have hint : Integrable (fun p : E × (Fin r → E) => h (Fin.cons p.1 p.2))
      (τ.prod (Measure.pi fun _ : Fin r => τ)) :=
    .of_bound (hh.comp (measurable_fin_cons_pair (α := fun _ => E))).aestronglyMeasurable M
      (ae_of_all _ fun p => by rw [Real.norm_eq_abs]; exact hM _)
  rw [← integral_prod _ hint]
  have hjoin0 : ∀ p : E × (Fin r → E), (Fin.cons p.1 p.2 : Fin (r + 1) → E) =
      joinPrefixSuffix (r + 1) 0 Fin.elim0
        ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (r + 1) => E) 0).symm p) := fun p => by
    funext j
    cases j using Fin.cases with
    | zero => simp [joinPrefixSuffix, MeasurableEquiv.piFinSuccAbove_symm_apply]
    | succ j' => simp [joinPrefixSuffix, MeasurableEquiv.piFinSuccAbove_symm_apply]; rfl
  simp_rw [hjoin0]
  exact (measurePreserving_piFinSuccAbove (fun _ : Fin (r + 1) => τ) 0).symm.integral_comp'
    (g := fun v => h (joinPrefixSuffix (r + 1) 0 Fin.elim0 v))

/-- For a single leaf `α`, `h (label α)` has expectation `∫ u, h u dτ^r`. -/
theorem integral_leafLabel_eq {r : ℕ} {h : (Fin r → E) → ℝ} (hh : Measurable h)
    (α : Fin r → ℕ) :
    ∫ s, h (fun p => leafLabel s α p) ∂labelLaw(fun _ => τ) =
      ∫ u : Fin r → E, h u ∂(Measure.pi fun _ => τ) :=
  (hasLaw_leafLabel (τ := fun _ => τ) HasLaw.id α).integral_comp hh.aestronglyMeasurable

/-- **Root decomposition of two leaf labels.** The labels on the paths to the leaves `(n, α')` and
`(m, β')` are the root labels `x n`, `x m` followed by the labels on the paths to `α'`, `β'` in the
independent subtrees `y n`, `y m` below the root's children. -/
private lemma integral_leafLabel_cons_mul {r : ℕ} {h : (Fin (r + 1) → E) → ℝ} (hh : Measurable h)
    {M : ℝ} (hM : ∀ x, |h x| ≤ M) (n m : ℕ) (α' β' : Fin r → ℕ) :
    ∫ s, h (fun p => leafLabel s (Fin.cons n α') p) * h (fun p => leafLabel s (Fin.cons m β') p)
        ∂labelLaw(fun _ => τ) =
      ∫ x, ∫ y, h (Fin.cons (x n) (leafLabel (y n) α')) * h (Fin.cons (x m) (leafLabel (y m) β'))
        ∂(Measure.infinitePi fun _ : ℕ => labelLaw(fun _ => τ))
        ∂(Measure.infinitePi fun _ : ℕ => τ) := by
  let F : (ℕ → E) × (ℕ → (Σ p : ℕ, Fin p → ℕ) → ℕ → E) → ℝ := fun p =>
    h (Fin.cons (p.1 n) (leafLabel (p.2 n) α')) * h (Fin.cons (p.1 m) (leafLabel (p.2 m) β'))
  have hlab : ∀ (k : ℕ) (γ : Fin r → ℕ), Measurable fun p : (ℕ → E) ×
      (ℕ → (Σ p : ℕ, Fin p → ℕ) → ℕ → E) => h (Fin.cons (p.1 k) (leafLabel (p.2 k) γ)) :=
    fun k γ => hh.comp ((measurable_fin_cons_pair (α := fun _ => E)).comp
      (f := fun p : (ℕ → E) × (ℕ → (Σ p : ℕ, Fin p → ℕ) → ℕ → E) =>
        (p.1 k, leafLabel (p.2 k) γ))
      (((measurable_pi_apply k).comp measurable_fst).prodMk
        ((measurable_leafLabel measurable_id γ).comp
          ((measurable_pi_apply k).comp measurable_snd))))
  have hF_m : Measurable F := (hlab n α').mul (hlab m β')
  have hF_int : Integrable F ((Measure.infinitePi fun _ : ℕ => τ).prod
      (Measure.infinitePi fun _ : ℕ => labelLaw(fun _ => τ))) :=
    .of_bound hF_m.aestronglyMeasurable (M ^ 2) (ae_of_all _ fun p => by
      rw [Real.norm_eq_abs, abs_mul, sq]
      have h1 := hM (Fin.cons (p.1 n) (leafLabel (p.2 n) α'))
      exact mul_le_mul h1 (hM _) (abs_nonneg _) ((abs_nonneg _).trans h1))
  rw [← integral_prod F hF_int, ← (measurePreserving_root_subtrees (V := ℕ)
    fun _ => Measure.infinitePi fun _ : ℕ => τ).hasLaw.integral_comp hF_m.aestronglyMeasurable]
  refine integral_congr_ae (ae_of_all _ fun s => ?_)
  simp only [Function.comp_apply, F, leafLabel_cons]

/-- For any two leaves `α, β : Fin r → ℕ` with `Fin.prefixOverlap α β = i`, the expectation of
`h (label α) * h (label β)` under i.i.d. vertex-child labels of law `τ` is
`prefixSecondMoment τ r h i`. -/
theorem integral_leafLabel_mul_eq_prefixSecondMoment {r : ℕ} {h : (Fin r → E) → ℝ}
    (hh : Measurable h) {M : ℝ} (hM : ∀ x, |h x| ≤ M) (α β : Fin r → ℕ) :
    ∫ s, h (fun p => leafLabel s α p) * h (fun p => leafLabel s β p)
        ∂labelLaw(fun _ => τ) =
      prefixSecondMoment τ r h (Fin.prefixOverlap α β) := by
  induction r with
  | zero =>
    have h0 : Fin.prefixOverlap α β = Fin.last 0 := Fin.ext (by omega)
    rw [h0, prefixSecondMoment_last]
    have heq'' : ∀ u : Fin 0 → E, u = Fin.elim0 := fun u => Subsingleton.elim u Fin.elim0
    simp [heq'', sq]
  | succ r ih =>
    obtain ⟨n, α', rfl⟩ : ∃ n α', α = Fin.cons n α' := ⟨_, _, (Fin.cons_self_tail α).symm⟩
    obtain ⟨m, β', rfl⟩ : ∃ m β', β = Fin.cons m β' := ⟨_, _, (Fin.cons_self_tail β).symm⟩
    have hpo : Fin.prefixOverlap (Fin.cons n α' : Fin (r + 1) → ℕ) (Fin.cons m β') =
        if n = m then (Fin.prefixOverlap α' β').succ else 0 := Fin.ext (by
      rw [Fin.prefixOverlap_cons]
      split_ifs <;> rfl)
    rw [integral_leafLabel_cons_mul τ hh hM, hpo]
    by_cases hnm : n = m
    · -- same child: the induction hypothesis below it, then average over the root label
      subst hnm
      simp only [↓reduceIte]
      have hinner : ∀ x : ℕ → E,
          ∫ y, h (Fin.cons (x n) (leafLabel (y n) α')) * h (Fin.cons (x n) (leafLabel (y n) β'))
              ∂(Measure.infinitePi fun _ : ℕ => labelLaw(fun _ => τ)) =
            prefixSecondMoment τ r (fun v => h (Fin.cons (x n) v)) (Fin.prefixOverlap α' β') :=
        fun x => by
          have hcons_x := measurable_fin_cons_const (E := E) (r := r) (x n)
          rw [← ih (h := fun v => h (Fin.cons (x n) v)) (hh.comp hcons_x) (fun v => hM _) α' β']
          exact (measurePreserving_eval_infinitePi (fun _ : ℕ => labelLaw(fun _ => τ))
            n).integral_comp_of_aestronglyMeasurable
            (g := fun s =>
              h (Fin.cons (x n) (leafLabel s α')) * h (Fin.cons (x n) (leafLabel s β')))
            ((hh.comp (hcons_x.comp (measurable_leafLabel measurable_id α'))).mul
              (hh.comp (hcons_x.comp (measurable_leafLabel measurable_id β')))).aestronglyMeasurable
      simp_rw [hinner]
      rw [(measurePreserving_eval_infinitePi (fun _ : ℕ => τ)
          n).integral_comp_of_aestronglyMeasurable
        (g := fun t => prefixSecondMoment τ r (fun v => h (Fin.cons t v)) (Fin.prefixOverlap α' β'))
        (measurable_prefixSecondMoment_cons τ hh _).aestronglyMeasurable]
      exact integral_prefixSecondMoment_cons τ hh hM _
    · -- different children: the two factors are independent
      simp only [hnm, ↓reduceIte]
      have hinner : ∀ x : ℕ → E,
          ∫ y, h (Fin.cons (x n) (leafLabel (y n) α')) * h (Fin.cons (x m) (leafLabel (y m) β'))
              ∂(Measure.infinitePi fun _ : ℕ => labelLaw(fun _ => τ)) =
            (∫ v : Fin r → E, h (Fin.cons (x n) v) ∂(Measure.pi fun _ => τ)) *
            (∫ v : Fin r → E, h (Fin.cons (x m) v) ∂(Measure.pi fun _ => τ)) := fun x => by
        rw [← integral_leafLabel_eq τ (h := fun v => h (Fin.cons (x n) v))
            (hh.comp (measurable_fin_cons_const (x n))) α',
          ← integral_leafLabel_eq τ (h := fun v => h (Fin.cons (x m) v))
            (hh.comp (measurable_fin_cons_const (x m))) β']
        exact integral_infinitePi_mul_of_ne (fun _ : ℕ => labelLaw(fun _ => τ)) hnm
          (g := fun s => h (Fin.cons (x n) (leafLabel s α')))
          (g' := fun s => h (Fin.cons (x m) (leafLabel s β')))
          (hh.comp ((measurable_fin_cons_const (x n)).comp
            (measurable_leafLabel measurable_id α'))).aestronglyMeasurable
          (hh.comp ((measurable_fin_cons_const (x m)).comp
            (measurable_leafLabel measurable_id β'))).aestronglyMeasurable
      simp_rw [hinner]
      have hgm : Measurable fun t : E =>
          ∫ v : Fin r → E, h (Fin.cons t v) ∂(Measure.pi fun _ => τ) :=
        (StronglyMeasurable.integral_prod_right (f := fun t v => h (Fin.cons t v))
          (hh.comp (measurable_fin_cons_pair (α := fun _ => E))).stronglyMeasurable).measurable
      rw [integral_infinitePi_mul_of_ne (fun _ : ℕ => τ) hnm hgm.aestronglyMeasurable
        hgm.aestronglyMeasurable, ← sq]
      exact sq_integral_integral_cons_eq_prefixSecondMoment_zero τ hh hM

/-- Transposing each label vector gives independently labelled trees, one for each component. -/
theorem hasLaw_labelLaw_pi {ι : Type*} [Fintype ι] :
    HasLaw (fun (s : (Σ p : ℕ, Fin p → ℕ) → ℕ → ι → E) i v n => s v n i)
      (Measure.pi fun _ : ι => labelLaw(fun _ => τ))
      labelLaw(fun _ => Measure.pi fun _ : ι => τ) := by
  refine ⟨(Measurable.aemeasurable (by fun_prop)), ?_⟩
  have h := Measure.infinitePi_map_pi
    (fun _ : Σ p : ℕ, Fin p → ℕ => Measure.infinitePi fun _ : ℕ => Measure.pi fun _ : ι => τ)
    (f := fun _ (x : ℕ → ι → E) i n => x n i) fun _ => by fun_prop
  simp only [Measure.infinitePi_pi_map_transpose] at h
  rw [← Measure.infinitePi_pi_map_transpose (fun _ : Σ p : ℕ, Fin p → ℕ =>
      Measure.infinitePi fun _ : ℕ => τ), ← h, Measure.map_map (by fun_prop) (by fun_prop)]
  rfl

/-- A product over a finite set `t` of observables of distinct independent labelled trees has the
product of their means. -/
theorem integral_labelLaw_pi_prod {ι : Type*} [Fintype ι] (t : Finset ι)
    {g : ι → (((Σ p : ℕ, Fin p → ℕ) → ℕ → E) → ℝ)} (hg : ∀ i, Measurable (g i)) :
    ∫ s, ∏ i ∈ t, g i (fun v n => s v n i) ∂labelLaw(fun _ => Measure.pi fun _ : ι => τ) =
      ∏ i ∈ t, ∫ s, g i s ∂labelLaw(fun _ => τ) := by
  have hm : Measurable (fun s : ι → (Σ p : ℕ, Fin p → ℕ) → ℕ → E => ∏ i ∈ t, g i (s i)) :=
    Finset.measurable_fun_prod _ fun i _ => (hg i).comp (measurable_pi_apply i)
  exact ((hasLaw_labelLaw_pi τ).integral_comp hm.aestronglyMeasurable).trans
    (integral_finset_prod_pi _ t g)

/-- Averaging a product over independent labelled trees commutes with sampling a state from any
finite measure. Each factor may depend on the same sampled state, and the product runs over any
finite set `t` of the components. -/
theorem integral_integral_labelLaw_pi_prod {ι S : Type*} [Fintype ι] [MeasurableSpace S]
    (μ : Measure S) [IsFiniteMeasure μ] (t : Finset ι) {D : S → ℝ} (hD : Measurable D) {C : ℝ}
    (hC : ∀ s, |D s| ≤ C)
    {g : ι → S → ((Σ p : ℕ, Fin p → ℕ) → ℕ → E) → ℝ}
    (hg : ∀ i, Measurable (uncurry (g i))) {M : ι → ℝ} (hM : ∀ i s x, |g i s x| ≤ M i) :
    ∫ x, ∫ s, D s * ∏ i ∈ t, g i s (fun v n => x v n i) ∂μ
        ∂labelLaw(fun _ => Measure.pi fun _ : ι => τ) =
      ∫ s, D s * ∏ i ∈ t, ∫ x, g i s x ∂labelLaw(fun _ => τ) ∂μ := by
  have hmeas : Measurable (fun p : ((Σ p : ℕ, Fin p → ℕ) → ℕ → ι → E) × S =>
      D p.2 * ∏ i ∈ t, g i p.2 (fun v n => p.1 v n i)) :=
    (hD.comp measurable_snd).mul (Finset.measurable_fun_prod _ fun i _ =>
      (hg i).comp (f := fun p : ((Σ p : ℕ, Fin p → ℕ) → ℕ → ι → E) × S =>
        (p.2, fun v n => p.1 v n i)) (by fun_prop))
  have hint : Integrable (fun p : ((Σ p : ℕ, Fin p → ℕ) → ℕ → ι → E) × S =>
      D p.2 * ∏ i ∈ t, g i p.2 (fun v n => p.1 v n i))
      ((labelLaw(fun _ => Measure.pi fun _ : ι => τ)).prod μ) := by
    refine Integrable.of_bound hmeas.aestronglyMeasurable (C * ∏ i ∈ t, M i)
      (.of_forall fun p => ?_)
    simp only [Real.norm_eq_abs, abs_mul, Finset.abs_prod]
    exact mul_le_mul (hC p.2) (Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _)
      fun i _ => hM i _ _) (Finset.prod_nonneg fun _ _ => abs_nonneg _)
      ((abs_nonneg _).trans (hC p.2))
  rw [integral_integral_swap hint]
  refine integral_congr_ae (.of_forall fun s => ?_)
  dsimp only
  rw [integral_const_mul, integral_labelLaw_pi_prod τ t (g := fun i => g i s)
    (fun i => (hg i).comp (measurable_const.prodMk measurable_id))]

omit [MeasurableSpace E] in
private theorem leafLabel_component {ι : Type*} {r : ℕ}
    (x : (Σ p : ℕ, Fin p → ℕ) → ℕ → ι → E) (α : Fin r → ℕ) (i : ι) :
    leafLabel (fun v n => x v n i) α = fun p => leafLabel x α p i := by
  ext p
  simp only [leafLabel_def]

private theorem measurable_leafLabel_comp {S : Type*} [MeasurableSpace S] {r : ℕ}
    {a : S → Fin r → ℕ} (ha : Measurable a) :
    Measurable fun p : S × ((Σ p : ℕ, Fin p → ℕ) → ℕ → E) => leafLabel p.2 (a p.1) :=
  (measurable_from_prod_countable_right
    (f := fun p : (Fin r → ℕ) × ((Σ p : ℕ, Fin p → ℕ) → ℕ → E) => leafLabel p.2 p.1)
    (measurable_leafLabel measurable_id)).comp ((ha.comp measurable_fst).prodMk measurable_snd)

/-- For independently labelled components, a weighted pair of visits to sampled leaves has the
product of the corresponding prefix second moments. The replica law is any finite measure, and
the weight may depend on all the sampled leaves. -/
theorem integral_integral_labelLaw_pi_pair_eq_prefixSecondMoment {ι S : Type*}
    [Fintype ι] [MeasurableSpace S] {r : ℕ} (μ : Measure S) [IsFiniteMeasure μ]
    (t : Finset ι) {a b : S → Fin r → ℕ} (ha : Measurable a) (hb : Measurable b)
    {D : S → ℝ} (hD : Measurable D) {C : ℝ} (hC : ∀ σ, |D σ| ≤ C)
    {h : ι → (Fin r → E) → ℝ} (hh : ∀ i, Measurable (h i))
    {M : ι → ℝ} (hM : ∀ i x, |h i x| ≤ M i) :
    ∫ x, ∫ σ, D σ * ∏ i ∈ t, (h i (fun p => leafLabel x (a σ) p i) *
        h i (fun p => leafLabel x (b σ) p i)) ∂μ
        ∂labelLaw(fun _ => Measure.pi fun _ : ι => τ) =
      ∫ σ, D σ * ∏ i ∈ t, prefixSecondMoment τ r (h i) (Fin.prefixOverlap (a σ) (b σ)) ∂μ := by
  have hg (i : ι) : Measurable (uncurry fun (σ : S) x =>
      h i (leafLabel x (a σ)) * h i (leafLabel x (b σ))) :=
    ((hh i).comp (measurable_leafLabel_comp ha)).mul
      ((hh i).comp (measurable_leafLabel_comp hb))
  simp_rw [← leafLabel_component]
  have hbound (i : ι) (σ : S) (x : (Σ p : ℕ, Fin p → ℕ) → ℕ → E) :
      |h i (leafLabel x (a σ)) * h i (leafLabel x (b σ))| ≤ M i * M i :=
    (abs_mul _ _).trans_le (mul_le_mul (hM i (leafLabel x (a σ))) (hM i (leafLabel x (b σ)))
      (abs_nonneg _) ((abs_nonneg _).trans (hM i (leafLabel x (a σ)))))
  rw [integral_integral_labelLaw_pi_prod τ μ t hD hC hg hbound]
  simp_rw [integral_leafLabel_mul_eq_prefixSecondMoment τ (hh _) (hM _)]

/-- The mean of a single visit is independent of the sampled leaf. For independent labelled
components the single-visit means multiply, even under a weight depending on the sampled leaves. -/
theorem integral_integral_labelLaw_pi_visit_eq_prod_integral {ι S : Type*}
    [Fintype ι] [MeasurableSpace S] {r : ℕ} (μ : Measure S) [IsFiniteMeasure μ]
    (t : Finset ι) {a : S → Fin r → ℕ} (ha : Measurable a)
    {D : S → ℝ} (hD : Measurable D) {C : ℝ} (hC : ∀ σ, |D σ| ≤ C)
    {h : ι → (Fin r → E) → ℝ} (hh : ∀ i, Measurable (h i))
    {M : ι → ℝ} (hM : ∀ i x, |h i x| ≤ M i) :
    ∫ x, ∫ σ, D σ * ∏ i ∈ t, h i (fun p => leafLabel x (a σ) p i) ∂μ
        ∂labelLaw(fun _ => Measure.pi fun _ : ι => τ) =
      (∫ σ, D σ ∂μ) * ∏ i ∈ t, ∫ y, h i y ∂Measure.pi (fun _ : Fin r => τ) := by
  have hg (i : ι) : Measurable (uncurry fun (σ : S) x => h i (leafLabel x (a σ))) :=
    (hh i).comp (measurable_leafLabel_comp ha)
  simp_rw [← leafLabel_component]
  rw [integral_integral_labelLaw_pi_prod τ μ t hD hC hg
    (fun i _ _ => hM i _)]
  simp_rw [integral_leafLabel_eq τ (hh _)]
  exact integral_mul_const _ _

/-- The two components `c = 0, 1` of `labelLaw(fun _ => τ^Fin 2)` are independent copies of
`labelLaw(fun _ => τ)`. -/
theorem hasLaw_labelLaw_pi_two_prod :
    HasLaw
      (fun s : (Σ p : ℕ, Fin p → ℕ) → ℕ → Fin 2 → E =>
        ((fun v n => s v n 0), (fun v n => s v n 1)))
      (labelLaw(fun _ => τ).prod labelLaw(fun _ => τ))
      labelLaw(fun _ => Measure.pi fun _ : Fin 2 => τ) := by
  refine ⟨by fun_prop, ?_⟩
  rw [← (measurePreserving_finTwoArrow (labelLaw(fun _ => τ))).map_eq,
    ← (hasLaw_labelLaw_pi (ι := Fin 2) τ).map_eq, Measure.map_map (by fun_prop) (by fun_prop)]
  rfl

/-- For two independent components (`ι = Fin 2`) and any two leaves `α, β`, the product
expectation factors as `(prefixSecondMoment τ r h (Fin.prefixOverlap α β)) ^ 2`. -/
theorem integral_leafLabel_pi_two_mul_eq_sq {r : ℕ} {h : (Fin r → E) → ℝ}
    (hh : Measurable h) {M : ℝ} (hM : ∀ x, |h x| ≤ M) (α β : Fin r → ℕ) :
    ∫ s, (h (fun p => leafLabel s α p 0) * h (fun p => leafLabel s β p 0)) *
        (h (fun p => leafLabel s α p 1) * h (fun p => leafLabel s β p 1))
        ∂labelLaw(fun _ => Measure.pi fun _ : Fin 2 => τ) =
      (prefixSecondMoment τ r h (Fin.prefixOverlap α β)) ^ 2 := by
  have hgm := (hh.comp (measurable_leafLabel measurable_id α)).mul
    (hh.comp (measurable_leafLabel measurable_id β))
  have hprod := integral_labelLaw_pi_prod τ Finset.univ
    (g := fun (_ : Fin 2) s => h (leafLabel s α) * h (leafLabel s β)) (fun _ => hgm)
  simpa only [leafLabel_component, Fin.prod_univ_two, ← sq,
    integral_leafLabel_mul_eq_prefixSecondMoment τ hh hM] using hprod

/-- For two independent components (`ι = Fin 2`) and a single leaf `α`, the product expectation
factors as `(∫ u, h u dτ^r) ^ 2`. -/
theorem integral_leafLabel_pi_two_eq_sq {r : ℕ} {h : (Fin r → E) → ℝ} (hh : Measurable h)
    (α : Fin r → ℕ) :
    ∫ s, h (fun p => leafLabel s α p 0) * h (fun p => leafLabel s α p 1)
        ∂labelLaw(fun _ => Measure.pi fun _ : Fin 2 => τ) =
      (∫ u : Fin r → E, h u ∂(Measure.pi fun _ => τ)) ^ 2 := by
  have hprod := integral_labelLaw_pi_prod τ Finset.univ
    (g := fun (_ : Fin 2) s => h (leafLabel s α))
    (fun _ => hh.comp (measurable_leafLabel measurable_id α))
  simpa only [leafLabel_component, Fin.prod_univ_two, ← sq,
    integral_leafLabel_eq τ hh] using hprod

end PrefixMoments

/-- **Moments of marks generated along the paths** (OpenAI, proof of Proposition 6.2). Let the
marks of a tree be generated from the root by measurable functions `F p` of the marks above and of
i.i.d. labels of law `τ`. For a bounded measurable `h` of the marks on a path, there is a bounded
measurable `g` of the labels such that `𝔼[h(marks to α) h(marks to β)]` is the prefix second
moment of `g` at the number of common vertices of `α` and `β`. With `monotone_prefixSecondMoment`,
`prefixSecondMoment_le` and `prefixSecondMoment_last` this gives the paper's `d_i = 𝔼 M_i²`,
nondecreasing in the level and at most `‖h‖²_∞`. For two independent families of marks generated
by the same functions, the product of the two pair observables has mean `d_i²`. At a single leaf
the mean of `h` is `∫ g dτ^r`, the same for every leaf, and the product over two independent
families has mean its square; these are the paper's one-visit means `d_d`, `e` and their squares
(the final residual of each visit is integrated into `h`). It applies to the
marks after a change of density (`integral_cascade_densityWeight`), which are generated by new
functions `F'` from uniform labels on `[0, 1]` (`exists_measurable_transition_density`). -/
theorem exists_integral_pathMark_mul_eq_prefixSecondMoment {T X : Type*} [MeasurableSpace T]
    [MeasurableSpace X] (τ : Measure T) [IsProbabilityMeasure τ]
    {F : (p : ℕ) → (Fin p → X) → T → X} (hF : ∀ p, Measurable (uncurry (F p))) {r : ℕ}
    {h : (Fin r → X) → ℝ} (hh : Measurable h) {M : ℝ} (hM : ∀ x, |h x| ≤ M) :
    ∃ g : (Fin r → T) → ℝ, Measurable g ∧ (∀ y, |g y| ≤ M) ∧ (∀ α β : Fin r → ℕ,
      ∫ s, h (pathMark(F, s) α) * h (pathMark(F, s) β) ∂labelLaw(fun _ => τ) =
        prefixSecondMoment τ r g (Fin.prefixOverlap α β)) ∧ (∀ α β : Fin r → ℕ,
      ∫ s, (h (pathMark(F, fun v n => s v n 0) α) * h (pathMark(F, fun v n => s v n 0) β)) *
          (h (pathMark(F, fun v n => s v n 1) α) * h (pathMark(F, fun v n => s v n 1) β))
          ∂labelLaw(fun _ => Measure.pi fun _ : Fin 2 => τ) =
        prefixSecondMoment τ r g (Fin.prefixOverlap α β) ^ 2) ∧ (∀ α : Fin r → ℕ,
      ∫ s, h (pathMark(F, s) α) ∂labelLaw(fun _ => τ) = ∫ y, g y ∂(Measure.pi fun _ => τ)) ∧
    ∀ α : Fin r → ℕ,
      ∫ s, h (pathMark(F, fun v n => s v n 0) α) * h (pathMark(F, fun v n => s v n 1) α)
          ∂labelLaw(fun _ => Measure.pi fun _ : Fin 2 => τ) =
        (∫ y, g y ∂(Measure.pi fun _ => τ)) ^ 2 := by
  obtain ⟨Θ, hΘ, -, hΘeq⟩ := exists_measurable_pathMark_eq (A := Unit) (T := T) (E := X)
    (F := fun p _ x t => F p x t) fun p => (hF p).comp (by fun_prop)
  have hg : Measurable fun y => h (Θ r () y) :=
    hh.comp ((hΘ r).comp (f := fun y : Fin r → T => ((), y)) (by fun_prop))
  -- the marks on a path are `Θ` of the labels on the path
  have hΘ' {V : Type} (v : (Σ p : ℕ, Fin p → V) → V → T) (α : Fin r → V) :
      pathMark(F, v) α = Θ r () (leafLabel v α) := by simpa only using hΘeq r () v α
  refine ⟨fun y => h (Θ r () y), hg, fun y => hM _, fun α β => ?_, fun α β => ?_, fun α => ?_,
    fun α => ?_⟩
  · rw [← integral_leafLabel_mul_eq_prefixSecondMoment τ hg (fun y => hM _) α β]
    simp only [hΘ']
  · rw [← integral_leafLabel_pi_two_mul_eq_sq τ hg (fun y => hM _) α β]
    simp only [hΘ']
    rfl
  · rw [← integral_leafLabel_eq τ hg α]
    simp only [hΘ']
  · rw [← integral_leafLabel_pi_two_eq_sq τ hg α]
    simp only [hΘ']
    rfl

end SpinGlasses
