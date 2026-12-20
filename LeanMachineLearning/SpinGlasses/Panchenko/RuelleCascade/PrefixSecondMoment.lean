/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.BoundedReweighting
public import LeanMachineLearning.SpinGlasses.Panchenko.ParisiFormula.OverlapLawFunctional
public import LeanMachineLearning.SpinGlasses.Panchenko.SpinDistributions.GaussianCascadeDensity
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.CascadeStepPath

/-!
# Restored Gaussian pattern moments on Ruelle cascades (OpenAI, Proposition 6.2)

This file provides two general ingredients for Proposition 6.2:

1. **Prefix conditional second moments (`prefixCondMean`, `prefixSecondMoment`)** over an
   arbitrary probability space `(E, τ)`. For any bounded measurable `h : (Fin r → E) → ℝ`, the
   sequence `i ↦ prefixSecondMoment τ r h i` (`i : Fin (r + 1)`) is nondecreasing, nonnegative,
   bounded by `‖h‖_∞^2`, equals `∫ h^2 dτ^r` at `i = Fin.last r`, and gives the exact expectation
   of `h (label α) * h (label β)` under i.i.d. tree-edge labels when `prefixOverlap α β = i`.
   For two independent components (`ι = Fin 2`) the product expectation is its square.

2. **Atom-preserving monotone grid rounding (`roundGrid`, `roundedCascadeMeasure`)**: for any
   probability measure `μ` on `[0, 1]`, the rounded probability measures converge weakly to `μ`,
   are exact overlap laws of finite Ruelle cascades with `0 < ζ 0 < … < ζ (r - 1) < 1` and
   `0 = q 0 < … < q r = 1`, and never split atoms of `μ`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Set Function
open scoped ENNReal NNReal BoundedContinuousFunction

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
    |prefixCondMean τ r h i u| ≤ M := by
  change |∫ v, h (joinPrefixSuffix r i u v) ∂(Measure.pi fun _ => τ)| ≤ M
  rw [← Real.norm_eq_abs]
  have := norm_integral_le_of_norm_le_const
    (μ := Measure.pi fun _ : Fin (r - i.val) => τ)
    (f := fun v => h (joinPrefixSuffix r i u v))
    (ae_of_all _ fun v => by rw [Real.norm_eq_abs]; exact hM _)
  simpa only [probReal_univ, mul_one] using this

omit [IsProbabilityMeasure τ] in
theorem prefixSecondMoment_nonneg (r : ℕ) (h : (Fin r → E) → ℝ) (i : Fin (r + 1)) :
    0 ≤ prefixSecondMoment τ r h i :=
  integral_nonneg fun _ => sq_nonneg _

theorem prefixSecondMoment_le {r : ℕ} {h : (Fin r → E) → ℝ} {M : ℝ}
    (hM0 : 0 ≤ M) (hM : ∀ x, |h x| ≤ M) (i : Fin (r + 1)) :
    prefixSecondMoment τ r h i ≤ M ^ 2 := by
  calc prefixSecondMoment τ r h i
      ≤ ∫ _u : Fin i.val → E, M ^ 2 ∂(Measure.pi fun _ => τ) :=
        integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _) (integrable_const _)
          (ae_of_all _ fun u => sq_le_sq.2 (by
            rw [abs_of_nonneg hM0]; exact abs_prefixCondMean_le τ hM i u))
    _ = M ^ 2 := by simp

theorem prefixSecondMoment_last (r : ℕ) (h : (Fin r → E) → ℝ) :
    prefixSecondMoment τ r h (Fin.last r) =
      ∫ u : Fin r → E, (h u) ^ 2 ∂(Measure.pi fun _ => τ) := by
  change ∫ u : Fin r → E,
    (∫ v : Fin (r - r) → E, h (joinPrefixSuffix r (Fin.last r) u v)
      ∂(Measure.pi fun _ => τ)) ^ 2 ∂(Measure.pi fun _ => τ) = _
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  have heq : ∀ v : Fin (r - r) → E, joinPrefixSuffix r (Fin.last r) u v = u := fun v =>
    funext fun j => by simp [joinPrefixSuffix, j.isLt]
  simp_rw [heq]
  simp

private lemma prefixSecondMoment_le_succ {r : ℕ} {h : (Fin r → E) → ℝ} (hh : Measurable h)
    {M : ℝ} (hM : ∀ x, |h x| ≤ M) {k : ℕ} (hk : k < r) :
    prefixSecondMoment τ r h ⟨k, by omega⟩ ≤ prefixSecondMoment τ r h ⟨k + 1, by omega⟩ := by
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
  have hsnoc_m : Measurable fun p : (Fin k → E) × E => (Fin.snoc p.1 p.2 : Fin (k + 1) → E) :=
    measurable_pi_iff.2 fun j => by
      cases j using Fin.lastCases with
      | last => simp only [Fin.snoc_last]; exact measurable_snd
      | cast j' => simp only [Fin.snoc_castSucc]; exact (measurable_pi_apply j').comp measurable_fst
  have hcm_eq : ∀ u : Fin k → E,
      prefixCondMean τ r h ⟨k, by omega⟩ u =
        ∫ t : E, prefixCondMean τ r h ⟨k + 1, by omega⟩ (Fin.snoc u t) ∂τ := fun u => by
    change ∫ v, h (joinPrefixSuffix r ⟨k, by omega⟩ u v) ∂(Measure.pi fun _ => τ) = _
    rw [← hmp.integral_comp' (g := fun v => h (joinPrefixSuffix r ⟨k, by omega⟩ u v))]
    simp_rw [hjoin]
    have hint : Integrable (fun p : E × (Fin (r - (k + 1)) → E) =>
        h (joinPrefixSuffix r ⟨k + 1, by omega⟩ (Fin.snoc u p.1) p.2))
        (τ.prod (Measure.pi fun _ : Fin (r - (k + 1)) => τ)) :=
      .of_bound ((hh.comp (measurable_joinPrefixSuffix r ⟨k + 1, by omega⟩)).comp
        ((hsnoc_m.comp (measurable_const.prodMk measurable_fst)).prodMk
          measurable_snd)).aestronglyMeasurable M
        (ae_of_all _ fun p => by rw [Real.norm_eq_abs]; exact hM _)
    exact integral_prod _ hint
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
    rw [hcm_eq u]
    have hfm : Measurable fun t : E => prefixCondMean τ r h ⟨k + 1, by omega⟩ (Fin.snoc u t) :=
      (measurable_prefixCondMean τ hh ⟨k + 1, by omega⟩).comp
        (hsnoc_m.comp measurable_prodMk_left)
    have hbd_u : ∀ t, |prefixCondMean τ r h ⟨k + 1, by omega⟩ (Fin.snoc u t)| ≤ M :=
      fun t => abs_prefixCondMean_le τ hM ⟨k + 1, by omega⟩ _
    have hi1 : Integrable (fun t : E =>
        prefixCondMean τ r h ⟨k + 1, by omega⟩ (Fin.snoc u t)) τ :=
      .of_bound hfm.aestronglyMeasurable M (ae_of_all _ fun t => by
        rw [Real.norm_eq_abs]; exact hbd_u t)
    have hi2 : Integrable (fun t : E =>
        (prefixCondMean τ r h ⟨k + 1, by omega⟩ (Fin.snoc u t)) ^ 2) τ :=
      .of_bound (hfm.pow_const 2).aestronglyMeasurable (M ^ 2) (ae_of_all _ fun t => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact sq_le_sq.2 (by rw [abs_of_nonneg ((abs_nonneg _).trans (hbd_u t))]; exact hbd_u t))
    exact (even_two.convexOn_pow).map_integral_le (continuous_pow 2).continuousOn isClosed_univ
      (ae_of_all _ fun _ => mem_univ _) hi1 hi2
  have hi_l : Integrable (fun u : Fin k → E => (prefixCondMean τ r h ⟨k, by omega⟩ u) ^ 2)
      (Measure.pi fun _ => τ) :=
    .of_bound ((measurable_prefixCondMean τ hh ⟨k, by omega⟩).pow_const 2).aestronglyMeasurable
      (M ^ 2) (ae_of_all _ fun u => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        have hbd := abs_prefixCondMean_le τ hM ⟨k, by omega⟩ u
        exact sq_le_sq.2 (by rw [abs_of_nonneg ((abs_nonneg _).trans hbd)]; exact hbd))
  have hi_r : Integrable (fun p : (Fin k → E) × E =>
      (prefixCondMean τ r h ⟨k + 1, by omega⟩ (Fin.snoc p.1 p.2)) ^ 2)
      ((Measure.pi fun _ : Fin k => τ).prod τ) := by
    have hcm_m : Measurable fun p : (Fin k → E) × E =>
        (prefixCondMean τ r h ⟨k + 1, by omega⟩ (Fin.snoc p.1 p.2)) ^ 2 :=
      ((measurable_prefixCondMean τ hh ⟨k + 1, by omega⟩).pow_const 2).comp hsnoc_m
    refine .of_bound hcm_m.aestronglyMeasurable (M ^ 2) (ae_of_all _ fun p => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      have hbd := abs_prefixCondMean_le τ hM ⟨k + 1, by omega⟩ (Fin.snoc p.1 p.2)
      exact sq_le_sq.2 (by rw [abs_of_nonneg ((abs_nonneg _).trans hbd)]; exact hbd))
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
    let 𝔡 : ℕ → Measure (ℕ → E) := fun _ => Measure.infinitePi fun _ : ℕ => τ
    have hmp := measurePreserving_root_subtrees (V := ℕ) 𝔡
    have hcons_eq : ∀ (t : E) (v : Fin r → E),
        (Fin.cons t v : Fin (r + 1) → E) =
          joinPrefixSuffix (r + 1) ⟨1, by omega⟩ (fun _ => t) v := fun t v => by
      funext j
      cases j using Fin.cases with
      | zero => simp [joinPrefixSuffix]
      | succ j' => simp [joinPrefixSuffix]; rfl
    -- Re-express `labelLaw` via the root labels and the subtrees below each child
    have hmp' : MeasurePreserving
        (fun s : (Σ p : ℕ, Fin p → ℕ) → ℕ → E =>
          (s ⟨0, Fin.elim0⟩, fun k v => s ⟨v.1 + 1, Fin.cons k v.2⟩))
        labelLaw(fun _ => τ)
        ((Measure.infinitePi fun _ : ℕ => τ).prod
          (Measure.infinitePi fun _ : ℕ => labelLaw(fun _ => τ))) := hmp
    let F : (ℕ → E) × (ℕ → (Σ p : ℕ, Fin p → ℕ) → ℕ → E) → ℝ := fun p =>
      h (Fin.cons (p.1 n) (leafLabel (p.2 n) α')) *
      h (Fin.cons (p.1 m) (leafLabel (p.2 m) β'))
    have hF_m : Measurable F := by
      have hcons : Measurable fun p : E × (Fin r → E) => (Fin.cons p.1 p.2 : Fin (r + 1) → E) :=
        measurable_pi_iff.2 fun j => by
          cases j using Fin.cases with
          | zero => simp only [Fin.cons_zero]; exact measurable_fst
          | succ j' => simp only [Fin.cons_succ]; exact (measurable_pi_apply j').comp measurable_snd
      have hm1 : Measurable fun p : (ℕ → E) × (ℕ → (Σ p : ℕ, Fin p → ℕ) → ℕ → E) =>
          (Fin.cons (p.1 n) (leafLabel (p.2 n) α') : Fin (r + 1) → E) :=
        hcons.comp (f := fun p : (ℕ → E) × (ℕ → (Σ p : ℕ, Fin p → ℕ) → ℕ → E) =>
            (p.1 n, leafLabel (p.2 n) α'))
          (((measurable_pi_apply n).comp measurable_fst).prodMk
            ((measurable_leafLabel measurable_id α').comp
              ((measurable_pi_apply n).comp measurable_snd)))
      have hm2 : Measurable fun p : (ℕ → E) × (ℕ → (Σ p : ℕ, Fin p → ℕ) → ℕ → E) =>
          (Fin.cons (p.1 m) (leafLabel (p.2 m) β') : Fin (r + 1) → E) :=
        hcons.comp (f := fun p : (ℕ → E) × (ℕ → (Σ p : ℕ, Fin p → ℕ) → ℕ → E) =>
            (p.1 m, leafLabel (p.2 m) β'))
          (((measurable_pi_apply m).comp measurable_fst).prodMk
            ((measurable_leafLabel measurable_id β').comp
              ((measurable_pi_apply m).comp measurable_snd)))
      exact (hh.comp hm1).mul (hh.comp hm2)
    have hF_int : Integrable F
        ((Measure.infinitePi fun _ : ℕ => τ).prod
          (Measure.infinitePi fun _ : ℕ => labelLaw(fun _ => τ))) :=
      .of_bound hF_m.aestronglyMeasurable (M ^ 2) (ae_of_all _ fun p => by
        rw [Real.norm_eq_abs, abs_mul, sq]
        have h1 := hM (Fin.cons (p.1 n) (leafLabel (p.2 n) α'))
        exact mul_le_mul h1 (hM _) (abs_nonneg _) ((abs_nonneg _).trans h1))
    have hrew : ∫ s, h (fun p => leafLabel s (Fin.cons n α') p) *
          h (fun p => leafLabel s (Fin.cons m β') p) ∂labelLaw(fun _ => τ) =
        ∫ p, F p ∂((Measure.infinitePi fun _ : ℕ => τ).prod
          (Measure.infinitePi fun _ : ℕ => labelLaw(fun _ => τ))) := by
      rw [← hmp'.hasLaw.integral_comp hF_m.aestronglyMeasurable]
      refine integral_congr_ae (ae_of_all _ fun s => ?_)
      simp only [Function.comp_apply, F, leafLabel_cons]
    have hpo : Fin.prefixOverlap (Fin.cons n α' : Fin (r + 1) → ℕ) (Fin.cons m β') =
        if n = m then (Fin.prefixOverlap α' β').succ else 0 := Fin.ext (by
      rw [Fin.prefixOverlap_cons]
      split_ifs <;> rfl)
    rw [hrew, integral_prod F hF_int, hpo]
    by_cases hnm : n = m
    · subst hnm
      simp only [↓reduceIte]
      have hroot := measurePreserving_eval_infinitePi (fun _ : ℕ => τ) n
      have hsub := measurePreserving_eval_infinitePi (fun _ : ℕ => labelLaw(fun _ => τ)) n
      have hinner : ∀ x : ℕ → E,
          ∫ y, F (x, y) ∂(Measure.infinitePi fun _ : ℕ => labelLaw(fun _ => τ)) =
            prefixSecondMoment τ r (fun v => h (Fin.cons (x n) v)) (Fin.prefixOverlap α' β') :=
        fun x => by
          dsimp only [F]
          have hcons_x : Measurable fun v : Fin r → E => (Fin.cons (x n) v : Fin (r + 1) → E) :=
            measurable_pi_iff.2 fun j => by
              cases j using Fin.cases with
              | zero => simp only [Fin.cons_zero]; exact measurable_const
              | succ j' => simp only [Fin.cons_succ]; exact measurable_pi_apply j'
          have hsm : AEStronglyMeasurable
              (fun s => h (Fin.cons (x n) (leafLabel s α')) * h (Fin.cons (x n) (leafLabel s β')))
              labelLaw(fun _ => τ) :=
            ((hh.comp (hcons_x.comp (measurable_leafLabel measurable_id α'))).mul
              (hh.comp (hcons_x.comp (measurable_leafLabel measurable_id β')))).aestronglyMeasurable
          have hsub_i := hsub.hasLaw.integral_comp hsm
          dsimp only [Function.comp_def, eval] at hsub_i
          rw [hsub_i]
          exact ih (hh.comp hcons_x) (fun v => hM _) α' β'
      simp_rw [hinner]
      have hpsm_m : Measurable fun t : E =>
          prefixSecondMoment τ r (fun v => h (Fin.cons t v)) (Fin.prefixOverlap α' β') := by
        set k := Fin.prefixOverlap α' β'
        have hcons_m : Measurable fun p : E × (Fin r → E) => (Fin.cons p.1 p.2 : Fin (r + 1) → E) :=
          measurable_pi_iff.2 fun j => by
            cases j using Fin.cases with
            | zero => simp only [Fin.cons_zero]; exact measurable_fst
            | succ j' =>
              simp only [Fin.cons_succ]
              exact (measurable_pi_apply j').comp measurable_snd
        have hcm_m : Measurable fun p : E × (Fin k.val → E) =>
            prefixCondMean τ r (fun v => h (Fin.cons p.1 v)) k p.2 :=
          (StronglyMeasurable.integral_prod_right
            (f := fun (p : E × (Fin k.val → E)) (v : Fin (r - k.val) → E) =>
              h (Fin.cons p.1 (joinPrefixSuffix r k p.2 v)))
            (hh.comp (hcons_m.comp (measurable_fst.fst.prodMk
              ((measurable_joinPrefixSuffix r k).comp
                (measurable_fst.snd.prodMk measurable_snd))))).stronglyMeasurable).measurable
        exact (StronglyMeasurable.integral_prod_right
          (f := fun t u => (prefixCondMean τ r (fun v => h (Fin.cons t v)) k u) ^ 2)
          (hcm_m.pow_const 2).stronglyMeasurable).measurable
      have hroot_i := hroot.hasLaw.integral_comp hpsm_m.aestronglyMeasurable
      dsimp only [Function.comp_def, eval] at hroot_i
      rw [hroot_i]
      -- Split `Fin (k + 1)` into head `t` and tail `u`
      set k := Fin.prefixOverlap α' β'
      let econs : E × (Fin k.val → E) ≃ᵐ (Fin (k.val + 1) → E) :=
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k.val + 1) => E) 0).symm
      have hmp_cons : MeasurePreserving econs (τ.prod (Measure.pi fun _ : Fin k.val => τ))
          (Measure.pi fun _ : Fin (k.val + 1) => τ) :=
        (measurePreserving_piFinSuccAbove (fun _ : Fin (k.val + 1) => τ) 0).symm
      have hcm_cons : ∀ (t : E) (u : Fin k.val → E),
          prefixCondMean τ r (fun v => h (Fin.cons t v)) k u =
            prefixCondMean τ (r + 1) h k.succ (econs (t, u)) := fun t u => by
        dsimp only [prefixCondMean]
        have heq_sub : r - k.val = r + 1 - k.succ.val := by simp [Fin.val_succ]
        let esub := MeasurableEquiv.piCongrLeft (fun _ : Fin (r + 1 - k.succ.val) => E)
          (finCongr heq_sub)
        have hmp_sub : MeasurePreserving esub
            (Measure.pi fun _ : Fin (r - k.val) => τ)
            (Measure.pi fun _ : Fin (r + 1 - k.succ.val) => τ) :=
          measurePreserving_piCongrLeft (fun _ => τ) (finCongr heq_sub)
        rw [← hmp_sub.integral_comp'
          (g := fun v => h (joinPrefixSuffix (r + 1) k.succ (econs (t, u)) v))]
        refine integral_congr_ae (ae_of_all _ fun v => congrArg h ?_)
        funext j
        cases j using Fin.cases with
        | zero =>
          simp [joinPrefixSuffix, econs, MeasurableEquiv.piFinSuccAbove_symm_apply]
        | succ j' =>
          rw [Fin.cons_succ]
          change (if h : j'.val < k.val then u ⟨j'.val, h⟩ else v ⟨j'.val - k.val, by omega⟩) =
            (if h : j'.succ.val < k.succ.val then econs (t, u) ⟨j'.succ.val, h⟩
              else esub v ⟨j'.succ.val - k.succ.val, by omega⟩)
          by_cases hj : j'.val < k.val
          · have hj' : j'.val + 1 < k.val + 1 := by omega
            have hj'' : j'.succ.val < k.succ.val := by simpa [Fin.val_succ] using hj'
            rw [dite_eq_left hj, dite_eq_left hj'']
            change u ⟨j'.val, hj⟩ =
              (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k.val + 1) => E) 0).symm
                (t, u) (⟨j'.val, hj⟩ : Fin k.val).succ
            rw [MeasurableEquiv.piFinSuccAbove_symm_apply]
            exact (Fin.insertNth_apply_succAbove (α := fun _ => E) 0 t u ⟨j'.val, hj⟩).symm
          · have hj' : ¬ j'.val + 1 < k.val + 1 := by omega
            have hj'' : ¬ j'.succ.val < k.succ.val := by simpa [Fin.val_succ] using hj'
            rw [dite_eq_right hj, dite_eq_right hj'']
            change v ⟨j'.val - k.val, by omega⟩ =
              esub v ⟨j'.succ.val - k.succ.val, by omega⟩
            dsimp only [esub, MeasurableEquiv.piCongrLeft, MeasurableEquiv.coe_mk,
              Equiv.piCongrLeft_apply]
            exact congrArg v (Fin.ext (by
              change j'.val - k.val = j'.val + 1 - (k.val + 1); omega))
      have hi_cm : Integrable (fun p : E × (Fin k.val → E) =>
          (prefixCondMean τ (r + 1) h k.succ (econs p)) ^ 2)
          (τ.prod (Measure.pi fun _ : Fin k.val => τ)) :=
        .of_bound (((measurable_prefixCondMean τ hh k.succ).pow_const 2).comp
          econs.measurable).aestronglyMeasurable (M ^ 2) (ae_of_all _ fun p => by
            rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
            have hbd := abs_prefixCondMean_le τ hM k.succ (econs p)
            exact sq_le_sq.2 (by rw [abs_of_nonneg ((abs_nonneg _).trans hbd)]; exact hbd))
      calc ∫ t, prefixSecondMoment τ r (fun v => h (Fin.cons t v)) k ∂τ
          = ∫ t, ∫ u, (prefixCondMean τ (r + 1) h k.succ (econs (t, u))) ^ 2
              ∂(Measure.pi fun _ : Fin k.val => τ) ∂τ :=
            integral_congr_ae (ae_of_all _ fun t => integral_congr_ae (ae_of_all _ fun u =>
              congrArg (· ^ 2) (hcm_cons t u)))
        _ = ∫ p, (prefixCondMean τ (r + 1) h k.succ (econs p)) ^ 2
              ∂(τ.prod (Measure.pi fun _ : Fin k.val => τ)) := (integral_prod _ hi_cm).symm
        _ = prefixSecondMoment τ (r + 1) h k.succ :=
            hmp_cons.integral_comp' (g := fun u => (prefixCondMean τ (r + 1) h k.succ u) ^ 2)
    · simp only [hnm, ↓reduceIte]
      have hind_root : IndepFun (fun x : ℕ → E => x n) (fun x : ℕ → E => x m)
          (Measure.infinitePi fun _ : ℕ => τ) :=
        (iIndepFun_infinitePi (X := fun _ t => t) fun _ => measurable_id).indepFun hnm
      have hind_sub : IndepFun
          (fun y : ℕ → (Σ p : ℕ, Fin p → ℕ) → ℕ → E => y n)
          (fun y : ℕ → (Σ p : ℕ, Fin p → ℕ) → ℕ → E => y m)
          (Measure.infinitePi fun _ : ℕ => labelLaw(fun _ => τ)) :=
        (iIndepFun_infinitePi (X := fun _ t => t) fun _ => measurable_id).indepFun hnm
      have hroot_n := measurePreserving_eval_infinitePi (fun _ : ℕ => τ) n
      have hroot_m := measurePreserving_eval_infinitePi (fun _ : ℕ => τ) m
      have hsub_n := measurePreserving_eval_infinitePi (fun _ : ℕ => labelLaw(fun _ => τ)) n
      have hsub_m := measurePreserving_eval_infinitePi (fun _ : ℕ => labelLaw(fun _ => τ)) m
      have hinner : ∀ x : ℕ → E,
          ∫ y, F (x, y) ∂(Measure.infinitePi fun _ : ℕ => labelLaw(fun _ => τ)) =
            (∫ v : Fin r → E, h (Fin.cons (x n) v) ∂(Measure.pi fun _ => τ)) *
            (∫ v : Fin r → E, h (Fin.cons (x m) v) ∂(Measure.pi fun _ => τ)) := fun x => by
          have hcons_x : ∀ t : E,
              Measurable fun v : Fin r → E => (Fin.cons t v : Fin (r + 1) → E) :=
            fun t => measurable_pi_iff.2 fun j => by
              cases j using Fin.cases with
              | zero => simp only [Fin.cons_zero]; exact measurable_const
              | succ j' => simp only [Fin.cons_succ]; exact measurable_pi_apply j'
          have hf1 : Measurable fun s => h (Fin.cons (x n) (leafLabel s α')) :=
            hh.comp ((hcons_x (x n)).comp (measurable_leafLabel measurable_id α'))
          have hf2 : Measurable fun s => h (Fin.cons (x m) (leafLabel s β')) :=
            hh.comp ((hcons_x (x m)).comp (measurable_leafLabel measurable_id β'))
          have hmul_sub := (hind_sub.comp hf1 hf2).integral_mul_eq_mul_integral
            (hf1.comp (measurable_pi_apply n)).aestronglyMeasurable
            (hf2.comp (measurable_pi_apply m)).aestronglyMeasurable
          dsimp only [Function.comp_def, Pi.mul_apply] at hmul_sub
          have hi1 := hsub_n.hasLaw.integral_comp hf1.aestronglyMeasurable
          have hi2 := hsub_m.hasLaw.integral_comp hf2.aestronglyMeasurable
          dsimp only [Function.comp_def, eval] at hi1 hi2
          rw [show (fun y => F (x, y)) = fun y =>
              h (Fin.cons (x n) (leafLabel (y n) α')) * h (Fin.cons (x m) (leafLabel (y m) β'))
              from rfl]
          refine hmul_sub.trans ?_
          rw [hi1, hi2]
          congr 1
          · exact (hasLaw_leafLabel (τ := fun _ => τ) HasLaw.id α').integral_comp
              (hh.comp (hcons_x (x n))).aestronglyMeasurable
          · exact (hasLaw_leafLabel (τ := fun _ => τ) HasLaw.id β').integral_comp
              (hh.comp (hcons_x (x m))).aestronglyMeasurable
      simp_rw [hinner]
      have hcons_m : Measurable fun p : E × (Fin r → E) => (Fin.cons p.1 p.2 : Fin (r + 1) → E) :=
        measurable_pi_iff.2 fun j => by
          cases j using Fin.cases with
          | zero => simp only [Fin.cons_zero]; exact measurable_fst
          | succ j' => simp only [Fin.cons_succ]; exact (measurable_pi_apply j').comp measurable_snd
      have hgm : Measurable fun t : E =>
          ∫ v : Fin r → E, h (Fin.cons t v) ∂(Measure.pi fun _ => τ) :=
        (StronglyMeasurable.integral_prod_right
          (f := fun t v => h (Fin.cons t v))
          (hh.comp hcons_m).stronglyMeasurable).measurable
      have hmul_rt := (hind_root.comp hgm hgm).integral_mul_eq_mul_integral
        (hgm.comp (measurable_pi_apply n)).aestronglyMeasurable
        (hgm.comp (measurable_pi_apply m)).aestronglyMeasurable
      dsimp only [Function.comp_def, Pi.mul_apply] at hmul_rt
      have hr1 := hroot_n.hasLaw.integral_comp hgm.aestronglyMeasurable
      have hr2 := hroot_m.hasLaw.integral_comp hgm.aestronglyMeasurable
      dsimp only [Function.comp_def, eval] at hr1 hr2
      rw [hmul_rt, hr1, hr2, ← sq]
      -- Identify `(∫ t, ∫ v, h (cons t v))^2` with `prefixSecondMoment τ (r+1) h 0`
      change _ = ∫ u : Fin 0 → E, (prefixCondMean τ (r + 1) h 0 u) ^ 2 ∂(Measure.pi fun _ => τ)
      have hconst_0 : (∫ u : Fin 0 → E, (prefixCondMean τ (r + 1) h 0 u) ^ 2
          ∂(Measure.pi fun _ => τ)) = (prefixCondMean τ (r + 1) h 0 Fin.elim0) ^ 2 := by
        have : ∀ u : Fin 0 → E,
            (prefixCondMean τ (r + 1) h 0 u) ^ 2 = (prefixCondMean τ (r + 1) h 0 Fin.elim0) ^ 2 :=
          fun u => by rw [show u = Fin.elim0 from Subsingleton.elim u Fin.elim0]
        simp_rw [this]
        rw [MeasureTheory.integral_const, probReal_univ, one_smul]
      rw [hconst_0]
      congr 1
      let econs : E × (Fin r → E) ≃ᵐ (Fin (r + 1) → E) :=
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (r + 1) => E) 0).symm
      have hmp_cons : MeasurePreserving econs (τ.prod (Measure.pi fun _ : Fin r => τ))
          (Measure.pi fun _ : Fin (r + 1) => τ) :=
        (measurePreserving_piFinSuccAbove (fun _ : Fin (r + 1) => τ) 0).symm
      have hint : Integrable (fun p : E × (Fin r → E) => h (Fin.cons p.1 p.2))
          (τ.prod (Measure.pi fun _ : Fin r => τ)) :=
        .of_bound (hh.comp hcons_m).aestronglyMeasurable M
          (ae_of_all _ fun p => by rw [Real.norm_eq_abs]; exact hM _)
      rw [← integral_prod _ hint]
      have hjoin0 : ∀ (p : E × (Fin r → E)),
          Fin.cons p.1 p.2 = joinPrefixSuffix (r + 1) 0 Fin.elim0 (econs p) := fun p => by
        funext j
        cases j using Fin.cases with
        | zero => simp [joinPrefixSuffix, econs, MeasurableEquiv.piFinSuccAbove_symm_apply]
        | succ j' => simp [joinPrefixSuffix, econs, MeasurableEquiv.piFinSuccAbove_symm_apply]; rfl
      simp_rw [hjoin0]
      exact hmp_cons.integral_comp' (g := fun v => h (joinPrefixSuffix (r + 1) 0 Fin.elim0 v))

/-- For a single leaf `α`, `h (label α)` has expectation `∫ u, h u dτ^r`. -/
theorem integral_leafLabel_eq {r : ℕ} {h : (Fin r → E) → ℝ} (hh : Measurable h)
    (α : Fin r → ℕ) :
    ∫ s, h (fun p => leafLabel s α p) ∂labelLaw(fun _ => τ) =
      ∫ u : Fin r → E, h u ∂(Measure.pi fun _ => τ) :=
  (hasLaw_leafLabel (τ := fun _ => τ) HasLaw.id α).integral_comp hh.aestronglyMeasurable

/-- The two components `c = 0, 1` of `labelLaw(fun _ => τ^Fin 2)` are independent copies of
`labelLaw(fun _ => τ)`. -/
theorem hasLaw_labelLaw_pi_two_prod :
    HasLaw
      (fun s : (Σ p : ℕ, Fin p → ℕ) → ℕ → Fin 2 → E =>
        ((fun v n => s v n 0), (fun v n => s v n 1)))
      (labelLaw(fun _ => τ).prod labelLaw(fun _ => τ))
      labelLaw(fun _ => Measure.pi fun _ : Fin 2 => τ) := by
  have hm : ∀ c : Fin 2, Measurable fun (s : (Σ p : ℕ, Fin p → ℕ) → ℕ → Fin 2 → E) v n =>
      s v n c := fun c => by fun_prop
  have hlaw : ∀ c : Fin 2,
      HasLaw (fun (s : (Σ p : ℕ, Fin p → ℕ) → ℕ → Fin 2 → E) v n => s v n c)
        labelLaw(fun _ => τ) labelLaw(fun _ => Measure.pi fun _ : Fin 2 => τ) := fun c => by
    refine ⟨(hm c).aemeasurable, ?_⟩
    have h1 := Measure.infinitePi_map_pi
      (fun _ : Σ p : ℕ, Fin p → ℕ => Measure.infinitePi fun _ : ℕ => Measure.pi fun _ : Fin 2 => τ)
      (f := fun _ (x : ℕ → Fin 2 → E) n => x n c) (fun _ => by fun_prop)
    have h2 : (Measure.infinitePi fun _ : ℕ => Measure.pi fun _ : Fin 2 => τ).map
        (fun (x : ℕ → Fin 2 → E) n => x n c) = Measure.infinitePi fun _ : ℕ => τ := by
      have h3 := Measure.infinitePi_map_pi (fun _ : ℕ => Measure.pi fun _ : Fin 2 => τ)
        (f := fun _ (x : Fin 2 → E) => x c) (fun _ => measurable_pi_apply c)
      simpa only [(measurePreserving_eval (fun _ : Fin 2 => τ) c).map_eq] using h3
    simpa only [h2] using h1
  have hind : IndepFun
      (fun (s : (Σ p : ℕ, Fin p → ℕ) → ℕ → Fin 2 → E) v n => s v n 0)
      (fun (s : (Σ p : ℕ, Fin p → ℕ) → ℕ → Fin 2 → E) v n => s v n 1)
      labelLaw(fun _ => Measure.pi fun _ : Fin 2 => τ) := by
      have hpair : ∀ v : Σ p : ℕ, Fin p → ℕ,
          IndepFun (fun (x : ℕ → Fin 2 → E) n => x n 0) (fun (x : ℕ → Fin 2 → E) n => x n 1)
            (Measure.infinitePi fun _ : ℕ => Measure.pi fun _ : Fin 2 => τ) := fun v => by
        have hm0 : Measurable fun (x : ℕ → Fin 2 → E) n => x n 0 := by fun_prop
        have hm1 : Measurable fun (x : ℕ → Fin 2 → E) n => x n 1 := by fun_prop
        rw [indepFun_iff_map_prod_eq_prod_map_map hm0.aemeasurable hm1.aemeasurable]
        have hm_n : ∀ c : Fin 2, Measurable fun (x : Fin 2 → E) => x c :=
          fun c => measurable_pi_apply c
        have h01 : IndepFun (fun x : Fin 2 → E => x 0) (fun x : Fin 2 → E => x 1)
            (Measure.pi fun _ : Fin 2 => τ) :=
          (iIndepFun_pi (X := fun _ x => x) fun _ => aemeasurable_id).indepFun (by decide)
        have heq_m := (indepFun_iff_map_prod_eq_prod_map_map (hm_n 0).aemeasurable
          (hm_n 1).aemeasurable).1 h01
        simp only [(measurePreserving_eval (fun _ : Fin 2 => τ) 0).map_eq,
          (measurePreserving_eval (fun _ : Fin 2 => τ) 1).map_eq] at heq_m
        have hmp_p := Measure.infinitePi_map_pi (fun _ : ℕ => Measure.pi fun _ : Fin 2 => τ)
          (f := fun _ (x : Fin 2 → E) => (x 0, x 1)) (fun _ => by fun_prop)
        have hz := Measure.infinitePi_prod_map_zip (fun _ : ℕ => τ) (fun _ : ℕ => τ)
        have hinv : (Measure.infinitePi fun _ : ℕ => τ.prod τ).map
              (fun g : ℕ → E × E => (fun n => (g n).1, fun n => (g n).2)) =
            (Measure.infinitePi fun _ : ℕ => τ).prod (Measure.infinitePi fun _ : ℕ => τ) := by
          rw [← hz, Measure.map_map (by fun_prop) (by fun_prop)]
          exact Measure.map_id
        have h1 := Measure.map_map
          (μ := Measure.infinitePi fun _ : ℕ => Measure.pi fun _ : Fin 2 => τ)
          (g := fun g : ℕ → E × E => (fun n => (g n).1, fun n => (g n).2))
          (f := fun (x : ℕ → Fin 2 → E) n => (x n 0, x n 1))
          (by fun_prop) (by fun_prop)
        change (Measure.infinitePi fun _ : ℕ => Measure.pi fun _ : Fin 2 => τ).map
          ((fun g : ℕ → E × E => (fun n => (g n).1, fun n => (g n).2)) ∘
            (fun (x : ℕ → Fin 2 → E) n => (x n 0, x n 1))) = _
        rw [h1.symm, hmp_p, heq_m, hinv]
        have h0' := Measure.infinitePi_map_pi (fun _ : ℕ => Measure.pi fun _ : Fin 2 => τ)
          (f := fun _ (x : Fin 2 → E) => x 0) (fun _ => hm_n 0)
        have h1' := Measure.infinitePi_map_pi (fun _ : ℕ => Measure.pi fun _ : Fin 2 => τ)
          (f := fun _ (x : Fin 2 → E) => x 1) (fun _ => hm_n 1)
        simp only [(measurePreserving_eval (fun _ : Fin 2 => τ) 0).map_eq] at h0'
        simp only [(measurePreserving_eval (fun _ : Fin 2 => τ) 1).map_eq] at h1'
        rw [h0', h1']
      rw [indepFun_iff_map_prod_eq_prod_map_map (hm 0).aemeasurable (hm 1).aemeasurable]
      rw [(hlaw 0).map_eq, (hlaw 1).map_eq]
      have hzip := Measure.infinitePi_prod_map_zip
        (fun _ : Σ p : ℕ, Fin p → ℕ => Measure.infinitePi fun _ : ℕ => τ)
        (fun _ : Σ p : ℕ, Fin p → ℕ => Measure.infinitePi fun _ : ℕ => τ)
      have hinv : (Measure.infinitePi fun _ : Σ p : ℕ, Fin p → ℕ =>
            (Measure.infinitePi fun _ : ℕ => τ).prod (Measure.infinitePi fun _ : ℕ => τ)).map
            (fun g => (fun v => (g v).1, fun v => (g v).2)) =
          labelLaw(fun _ => τ).prod labelLaw(fun _ => τ) := by
        rw [← hzip, Measure.map_map (by fun_prop) (by fun_prop)]
        exact Measure.map_id
      rw [← hinv]
      have hmp_v := Measure.infinitePi_map_pi
        (fun _ : Σ p : ℕ, Fin p → ℕ =>
          Measure.infinitePi fun _ : ℕ => Measure.pi fun _ : Fin 2 => τ)
        (f := fun _ (x : ℕ → Fin 2 → E) => ((fun n => x n 0), (fun n => x n 1)))
        (fun _ => by fun_prop)
      have heq_v : (Measure.infinitePi fun _ : ℕ => Measure.pi fun _ : Fin 2 => τ).map
          (fun x : ℕ → Fin 2 → E => ((fun n => x n 0), (fun n => x n 1))) =
          (Measure.infinitePi fun _ : ℕ => τ).prod (Measure.infinitePi fun _ : ℕ => τ) := by
        have hm0 : Measurable fun (x : ℕ → Fin 2 → E) n => x n 0 := by fun_prop
        have hm1 : Measurable fun (x : ℕ → Fin 2 → E) n => x n 1 := by fun_prop
        have hp := (indepFun_iff_map_prod_eq_prod_map_map hm0.aemeasurable hm1.aemeasurable).1
          (hpair ⟨0, Fin.elim0⟩)
        have h0' := Measure.infinitePi_map_pi (fun _ : ℕ => Measure.pi fun _ : Fin 2 => τ)
          (f := fun _ (x : Fin 2 → E) => x 0) (fun _ => measurable_pi_apply 0)
        have h1' := Measure.infinitePi_map_pi (fun _ : ℕ => Measure.pi fun _ : Fin 2 => τ)
          (f := fun _ (x : Fin 2 → E) => x 1) (fun _ => measurable_pi_apply 1)
        simp only [(measurePreserving_eval (fun _ : Fin 2 => τ) 0).map_eq] at h0'
        simp only [(measurePreserving_eval (fun _ : Fin 2 => τ) 1).map_eq] at h1'
        rw [h0', h1'] at hp
        exact hp
      have hmp_v' := hmp_v
      simp_rw [heq_v] at hmp_v'
      rw [← hmp_v', Measure.map_map (by fun_prop) (by fun_prop)]
      rfl
  exact (indepFun_iff_hasLaw_prodMk_prod (hlaw 0) (hlaw 1)).1 hind

/-- For two independent components (`ι = Fin 2`) and any two leaves `α, β`, the product
expectation factors as `(prefixSecondMoment τ r h (Fin.prefixOverlap α β)) ^ 2`. -/
theorem integral_leafLabel_pi_two_mul_eq_sq {r : ℕ} {h : (Fin r → E) → ℝ}
    (hh : Measurable h) {M : ℝ} (hM : ∀ x, |h x| ≤ M) (α β : Fin r → ℕ) :
    ∫ s, (h (fun p => leafLabel s α p 0) * h (fun p => leafLabel s β p 0)) *
        (h (fun p => leafLabel s α p 1) * h (fun p => leafLabel s β p 1))
        ∂labelLaw(fun _ => Measure.pi fun _ : Fin 2 => τ) =
      (prefixSecondMoment τ r h (Fin.prefixOverlap α β)) ^ 2 := by
  let g : ((Σ p : ℕ, Fin p → ℕ) → ℕ → E) → ℝ :=
    fun s => h (fun p => leafLabel s α p) * h (fun p => leafLabel s β p)
  have hgm : Measurable g :=
    (hh.comp (measurable_leafLabel measurable_id α)).mul
      (hh.comp (measurable_leafLabel measurable_id β))
  have h1 := (hasLaw_labelLaw_pi_two_prod τ).integral_comp
    (f := fun p => g p.1 * g p.2)
    ((hgm.comp measurable_fst).mul (hgm.comp measurable_snd)).aestronglyMeasurable
  change ∫ s, ((fun p => g p.1 * g p.2) ∘ fun s => (fun v n => s v n 0, fun v n => s v n 1)) s
    ∂labelLaw(fun _ => Measure.pi fun _ : Fin 2 => τ) = _
  rw [h1, MeasureTheory.integral_prod_mul, ← sq,
    integral_leafLabel_mul_eq_prefixSecondMoment τ hh hM α β]

/-- For two independent components (`ι = Fin 2`) and a single leaf `α`, the product expectation
factors as `(∫ u, h u dτ^r) ^ 2`. -/
theorem integral_leafLabel_pi_two_eq_sq {r : ℕ} {h : (Fin r → E) → ℝ} (hh : Measurable h)
    (α : Fin r → ℕ) :
    ∫ s, h (fun p => leafLabel s α p 0) * h (fun p => leafLabel s α p 1)
        ∂labelLaw(fun _ => Measure.pi fun _ : Fin 2 => τ) =
      (∫ u : Fin r → E, h u ∂(Measure.pi fun _ => τ)) ^ 2 := by
  let g : ((Σ p : ℕ, Fin p → ℕ) → ℕ → E) → ℝ := fun s => h (fun p => leafLabel s α p)
  have hgm : Measurable g := hh.comp (measurable_leafLabel measurable_id α)
  have h1 := (hasLaw_labelLaw_pi_two_prod τ).integral_comp
    (f := fun p => g p.1 * g p.2)
    ((hgm.comp measurable_fst).mul (hgm.comp measurable_snd)).aestronglyMeasurable
  change ∫ s, ((fun p => g p.1 * g p.2) ∘ fun s => (fun v n => s v n 0, fun v n => s v n 1)) s
    ∂labelLaw(fun _ => Measure.pi fun _ : Fin 2 => τ) = _
  rw [h1, MeasureTheory.integral_prod_mul, ← sq, integral_leafLabel_eq τ hh α]

end PrefixMoments

end SpinGlasses
