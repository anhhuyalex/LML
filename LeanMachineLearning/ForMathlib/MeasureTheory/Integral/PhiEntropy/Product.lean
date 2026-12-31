/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.PhiEntropy.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.AddConst
import TauCeti.Analysis.Convex.Integral
import TauCeti.MeasureTheory.Function.StronglyMeasurable.ContinuousOn
import TauCeti.MeasureTheory.Integral.Pi

/-!
# Subadditivity of the `Φ`-entropy on product spaces

Let `Φ` be a convex function with a jointly convex Bregman divergence. On a product of probability
spaces the `Φ`-entropy of a function is at most the sum of the mean `Φ`-entropies in the single
coordinates. For `Φ x = ‖x‖ ^ 2` this is the Efron–Stein inequality, for `Φ x = x * log x` it is the
subadditivity of the entropy.

## Main results

* `HasJointlyConvexBregman.integral_comp_integral_add_le`: for two independent variables,
  `E Φ(E[f | x]) + E Φ(E[f | y]) ≤ E Φ(f) + Φ(E f)`.
* `HasJointlyConvexBregman.phiEntropy_integral_le`: averaging over an independent variable
  decreases the `Φ`-entropy.
* `HasJointlyConvexBregman.phiEntropy_pi_le_sum_integral`: subadditivity on a finite product.

The passage from two factors to a finite product (splitting off one coordinate, then reindexing by
`Fin n`) follows `TauCeti.entropy_pi_le_sum_integral`, which is the case `Φ x = x * log x`.

## References

* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities*, Oxford University Press
  (2013), Theorem 14.1.
-/

public section

open Set Filter Topology MeasureTheory TauCeti

namespace HasJointlyConvexBregman

variable {α β E : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} {ν : Measure β}
  [NormedAddCommGroup E] [NormedSpace ℝ E] {Φ : E → ℝ} {s : Set E}
  [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [CompleteSpace E]

/-- The mean over one variable is in `s`, and `Φ` of it is integrable. -/
theorem integrable_comp_integral_prod_left (h : HasJointlyConvexBregman Φ s) {f : α × β → E}
    (hf : Integrable f (μ.prod ν)) (hfs : ∀ᵐ p ∂μ.prod ν, f p ∈ s)
    (hΦf : Integrable (fun p => Φ (f p)) (μ.prod ν)) :
    (∀ᵐ a ∂μ, ∫ b, f (a, b) ∂ν ∈ s) ∧ Integrable (fun a => Φ (∫ b, f (a, b) ∂ν)) μ := by
  obtain ⟨c, hc⟩ := h.nonempty_interior
  have hmem : ∀ᵐ a ∂μ, ∫ b, f (a, b) ∂ν ∈ s := by
    filter_upwards [Measure.ae_ae_of_ae_prod hfs, hf.prod_right_ae] with a ha hai
    exact h.convexOn.1.integral_mem h.isClosed ha hai
  have hA : Integrable (fun a => ∫ b, f (a, b) ∂ν) μ := hf.integral_prod_left
  refine ⟨hmem, integrable_of_le_of_le (h.continuousOn.comp_aestronglyMeasurable hA.1 hmem)
    (g₁ := fun a => Φ c + fderiv ℝ Φ c (∫ b, f (a, b) ∂ν - c))
    (g₂ := fun a => ∫ b, Φ (f (a, b)) ∂ν) ?_ ?_ ((integrable_const _).add
      ((fderiv ℝ Φ c).integrable_comp (hA.sub (integrable_const c)))) hΦf.integral_prod_left⟩
  · filter_upwards [hmem] with a ha
    have := h.bregmanDiv_nonneg ha hc
    rw [bregmanDiv_def] at this
    linarith
  · filter_upwards [Measure.ae_ae_of_ae_prod hfs, hf.prod_right_ae, hΦf.prod_right_ae]
      with a ha hai hΦa
    exact h.convexOn.map_integral_le h.continuousOn h.isClosed ha hai hΦa

/-- `integrable_comp_integral_prod_left` for the other variable. -/
theorem integrable_comp_integral_prod_right (h : HasJointlyConvexBregman Φ s) {f : α × β → E}
    (hf : Integrable f (μ.prod ν)) (hfs : ∀ᵐ p ∂μ.prod ν, f p ∈ s)
    (hΦf : Integrable (fun p => Φ (f p)) (μ.prod ν)) :
    (∀ᵐ b ∂ν, ∫ a, f (a, b) ∂μ ∈ s) ∧ Integrable (fun b => Φ (∫ a, f (a, b) ∂μ)) ν :=
  h.integrable_comp_integral_prod_left (f := fun p => f p.swap) hf.swap
    (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hfs) hΦf.swap

/-- The divergence between `f` and its mean over the first variable. -/
private theorem integrable_bregmanDiv_mean (h : HasJointlyConvexBregman Φ s) {f : α × β → E}
    (hf : Integrable f (μ.prod ν)) (hfs : ∀ᵐ p ∂μ.prod ν, f p ∈ interior s)
    (hΦf : Integrable (fun p => Φ (f p)) (μ.prod ν)) :
    Integrable (fun p : α × β => bregmanDiv Φ (f p) (∫ a, f (a, p.2) ∂μ)) (μ.prod ν) ∧
      ∫ p, bregmanDiv Φ (f p) (∫ a, f (a, p.2) ∂μ) ∂μ.prod ν =
        ∫ p, Φ (f p) ∂μ.prod ν - ∫ b, Φ (∫ a, f (a, b) ∂μ) ∂ν := by
  have hfs' : ∀ᵐ b ∂ν, ∀ᵐ a ∂μ, f (a, b) ∈ interior s :=
    Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hfs)
  have hg : Integrable (fun b => ∫ a, f (a, b) ∂μ) ν := hf.integral_prod_right
  have hgs : ∀ᵐ b ∂ν, ∫ a, f (a, b) ∂μ ∈ interior s := by
    filter_upwards [hfs', hf.prod_left_ae] with b hb hbi
    exact h.convexOn.1.interior.integral_mem_of_isOpen isOpen_interior hb hbi
  have hgs' : ∀ᵐ p ∂μ.prod ν, ∫ a, f (a, p.2) ∂μ ∈ interior s :=
    Measure.quasiMeasurePreserving_snd.ae hgs
  have hΦg := (h.integrable_comp_integral_prod_right hf
    (hfs.mono fun _ hp => interior_subset hp) hΦf).2
  have hsec : ∀ᵐ b ∂ν, ∫ a, bregmanDiv Φ (f (a, b)) (∫ a, f (a, b) ∂μ) ∂μ =
      ∫ a, Φ (f (a, b)) ∂μ - Φ (∫ a, f (a, b) ∂μ) := by
    filter_upwards [hf.prod_left_ae, hΦf.prod_left_ae] with b hb hΦb
    rw [integral_bregmanDiv_integral hb hΦb, phiEntropy_def]
  have hD : Integrable (fun p : α × β => bregmanDiv Φ (f p) (∫ a, f (a, p.2) ∂μ))
      (μ.prod ν) := by
    have hm : AEStronglyMeasurable (fun p : α × β => bregmanDiv Φ (f p) (∫ a, f (a, p.2) ∂μ))
        (μ.prod ν) :=
      h.continuousOn_bregmanDiv.comp_aestronglyMeasurable
        (hf.1.prodMk hg.1.comp_snd) (by
          filter_upwards [hfs, hgs'] with p hp hq using ⟨interior_subset hp, hq⟩)
    refine (integrable_prod_iff' hm).2 ⟨?_, ?_⟩
    · filter_upwards [hf.prod_left_ae, hΦf.prod_left_ae] with b hb hΦb
      exact integrable_bregmanDiv hb hΦb _
    · refine (hΦf.integral_prod_right.sub hΦg).congr ?_
      filter_upwards [hsec, hfs', hgs] with b hb hb' hgb
      rw [Pi.sub_apply, ← hb]
      refine integral_congr_ae (hb'.mono fun a ha => ?_)
      exact (Real.norm_of_nonneg (h.bregmanDiv_nonneg (interior_subset ha) hgb)).symm
  refine ⟨hD, ?_⟩
  rw [integral_prod_symm _ hD, integral_prod_symm _ hΦf,
    ← integral_sub hΦf.integral_prod_right hΦg]
  exact integral_congr_ae hsec

/-- The inequality for functions with values in the interior. -/
private theorem integral_comp_integral_add_le_of_interior (h : HasJointlyConvexBregman Φ s)
    {f : α × β → E} (hf : Integrable f (μ.prod ν)) (hfs : ∀ᵐ p ∂μ.prod ν, f p ∈ interior s)
    (hΦf : Integrable (fun p => Φ (f p)) (μ.prod ν)) :
    ∫ a, Φ (∫ b, f (a, b) ∂ν) ∂μ + ∫ b, Φ (∫ a, f (a, b) ∂μ) ∂ν ≤
      ∫ p, Φ (f p) ∂μ.prod ν + Φ (∫ p, f p ∂μ.prod ν) := by
  obtain ⟨hD, hDe⟩ := h.integrable_bregmanDiv_mean hf hfs hΦf
  have hfs' : ∀ᵐ p ∂μ.prod ν, f p ∈ s := hfs.mono fun _ hp => interior_subset hp
  have hA : Integrable (fun a => ∫ b, f (a, b) ∂ν) μ := hf.integral_prod_left
  have hΦA := (h.integrable_comp_integral_prod_left hf hfs' hΦf).2
  have hg : Integrable (fun b => ∫ a, f (a, b) ∂μ) ν := hf.integral_prod_right
  have hgs : ∀ᵐ b ∂ν, ∫ a, f (a, b) ∂μ ∈ interior s := by
    filter_upwards [Measure.ae_ae_of_ae_prod
      (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hfs), hf.prod_left_ae] with b hb hbi
    exact h.convexOn.1.interior.integral_mem_of_isOpen isOpen_interior hb hbi
  have hmg : ∫ b, ∫ a, f (a, b) ∂μ ∂ν = ∫ p, f p ∂μ.prod ν := (integral_prod_symm _ hf).symm
  have hmA : ∫ a, ∫ b, f (a, b) ∂ν ∂μ = ∫ p, f p ∂μ.prod ν := (integral_prod _ hf).symm
  -- Jensen's inequality for the divergence, in the second variable.
  have key : ∫ a, bregmanDiv Φ (∫ b, f (a, b) ∂ν) (∫ p, f p ∂μ.prod ν) ∂μ ≤
      ∫ a, ∫ b, bregmanDiv Φ (f (a, b)) (∫ a, f (a, b) ∂μ) ∂ν ∂μ := by
    refine integral_mono_ae (integrable_bregmanDiv hA hΦA _) hD.integral_prod_left ?_
    filter_upwards [hf.prod_right_ae, Measure.ae_ae_of_ae_prod hfs', hD.prod_right_ae]
      with a ha has haD
    have := h.bregmanDiv_integral_le ha has hg hgs haD
    rwa [hmg] at this
  rw [← integral_prod _ hD, hDe, integral_bregmanDiv hA hΦA, hmA] at key
  simp only [sub_self, map_zero] at key
  linarith

private theorem integral_combo_const {g : β → E} (hg : Integrable g ν)
    (c : E) (t : ℝ) : ∫ x, ((1 - t) • g x + t • c) ∂ν = (1 - t) • ∫ x, g x ∂ν + t • c := by
  rw [integral_add_const_of_isProbabilityMeasure ν _ _ (hg.fun_smul (1 - t)), integral_smul]

/-- **The two-variable inequality** (Boucheron, Lugosi and Massart, (14.1)): for independent `x`
and `y`, `E Φ(E[f | x]) + E Φ(E[f | y]) ≤ E Φ(f) + Φ(E f)`. -/
theorem integral_comp_integral_add_le (h : HasJointlyConvexBregman Φ s) {f : α × β → E}
    (hf : Integrable f (μ.prod ν)) (hfs : ∀ᵐ p ∂μ.prod ν, f p ∈ s)
    (hΦf : Integrable (fun p => Φ (f p)) (μ.prod ν)) :
    ∫ a, Φ (∫ b, f (a, b) ∂ν) ∂μ + ∫ b, Φ (∫ a, f (a, b) ∂μ) ∂ν ≤
      ∫ p, Φ (f p) ∂μ.prod ν + Φ (∫ p, f p ∂μ.prod ν) := by
  obtain ⟨c, hc⟩ := h.nonempty_interior
  obtain ⟨hAs, hΦA⟩ := h.integrable_comp_integral_prod_left hf hfs hΦf
  obtain ⟨hgs, hΦg⟩ := h.integrable_comp_integral_prod_right hf hfs hΦf
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioc (0 : ℝ) 1 := Ioc_mem_nhdsGT one_pos
  -- Move the values of `f` towards an interior point `c`.
  refine le_of_tendsto_of_tendsto
    ((h.tendsto_integral_comp_combo hf.integral_prod_left hAs hΦA hc).add
      (h.tendsto_integral_comp_combo hf.integral_prod_right hgs hΦg hc))
    ((h.tendsto_integral_comp_combo hf hfs hΦf hc).add
      (h.tendsto_comp_combo (h.convexOn.1.integral_mem h.isClosed hfs hf) hc))
    (hev.mono fun t ht => ?_)
  have hft : Integrable (fun p => (1 - t) • f p + t • c) (μ.prod ν) :=
    (hf.smul _).add (integrable_const _)
  have hmain := h.integral_comp_integral_add_le_of_interior hft
    (hfs.mono fun _ hp => h.combo_mem_interior hp hc ht) (h.integrable_comp_combo hf hfs hΦf hc ht)
  rw [integral_combo_const hf] at hmain
  refine (add_le_add (integral_congr_ae ?_).le (integral_congr_ae ?_).le).trans hmain
  · filter_upwards [hf.prod_right_ae] with a ha
    exact congrArg Φ (integral_combo_const ha c t).symm
  · filter_upwards [hf.prod_left_ae] with b hb
    exact congrArg Φ (integral_combo_const hb c t).symm

/-- **Averaging over an independent variable decreases the `Φ`-entropy.** -/
theorem phiEntropy_integral_le (h : HasJointlyConvexBregman Φ s) {f : α × β → E}
    (hf : Integrable f (μ.prod ν)) (hfs : ∀ᵐ p ∂μ.prod ν, f p ∈ s)
    (hΦf : Integrable (fun p => Φ (f p)) (μ.prod ν)) :
    phiEntropy Φ ν (fun b => ∫ a, f (a, b) ∂μ) ≤ ∫ a, phiEntropy Φ ν (fun b => f (a, b)) ∂μ := by
  have := h.integral_comp_integral_add_le hf hfs hΦf
  simp only [phiEntropy_def]
  rw [integral_sub hΦf.integral_prod_left (h.integrable_comp_integral_prod_left hf hfs hΦf).2,
    ← integral_prod _ hΦf, ← integral_prod_symm _ hf]
  linarith

/-- The mean `Φ`-entropy in one variable is integrable in the other one. -/
theorem integrable_phiEntropy_prod_left (h : HasJointlyConvexBregman Φ s) {f : α × β → E}
    (hf : Integrable f (μ.prod ν)) (hfs : ∀ᵐ p ∂μ.prod ν, f p ∈ s)
    (hΦf : Integrable (fun p => Φ (f p)) (μ.prod ν)) :
    Integrable (fun a => phiEntropy Φ ν fun b => f (a, b)) μ := by
  simp only [phiEntropy_def]
  exact hΦf.integral_prod_left.sub (h.integrable_comp_integral_prod_left hf hfs hΦf).2

/-- Subadditivity of the `Φ`-entropy for two independent variables. -/
theorem phiEntropy_prod_le (h : HasJointlyConvexBregman Φ s) {f : α × β → E}
    (hf : Integrable f (μ.prod ν)) (hfs : ∀ᵐ p ∂μ.prod ν, f p ∈ s)
    (hΦf : Integrable (fun p => Φ (f p)) (μ.prod ν)) :
    phiEntropy Φ (μ.prod ν) f ≤
      ∫ a, phiEntropy Φ ν (fun b => f (a, b)) ∂μ + ∫ b, phiEntropy Φ μ (fun a => f (a, b)) ∂ν := by
  have := h.integral_comp_integral_add_le hf hfs hΦf
  simp only [phiEntropy_def]
  rw [integral_sub hΦf.integral_prod_left (h.integrable_comp_integral_prod_left hf hfs hΦf).2,
    integral_sub hΦf.integral_prod_right (h.integrable_comp_integral_prod_right hf hfs hΦf).2,
    ← integral_prod _ hΦf, ← integral_prod_symm _ hΦf]
  linarith

/-! ### Finite products -/

section Pi

universe u

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {X : ι → Type u} [∀ i, MeasurableSpace (X i)]

/-- The `Φ`-entropy in one coordinate is integrable over the other coordinates. -/
theorem integrable_phiEntropy_update (h : HasJointlyConvexBregman Φ s) (μ : ∀ i, Measure (X i))
    [∀ i, IsProbabilityMeasure (μ i)] {f : (∀ i, X i) → E} (hf : Integrable f (Measure.pi μ))
    (hfs : ∀ᵐ x ∂Measure.pi μ, f x ∈ s) (hΦf : Integrable (fun x => Φ (f x)) (Measure.pi μ))
    (i : ι) :
    Integrable (fun x => phiEntropy Φ (μ i) fun y => f (Function.update x i y)) (Measure.pi μ) :=
  h.integrable_phiEntropy_prod_left (f := fun q => f (Function.update q.1 i q.2))
    (integrable_comp_update_prod μ i hf)
    ((measurePreserving_update_prod_pi μ i).quasiMeasurePreserving.ae hfs)
    (integrable_comp_update_prod μ i hΦf)

omit [CompleteSpace E] in
/-- The mean `Φ`-entropy in coordinate zero is an integral over the other coordinates. -/
private theorem integral_phiEntropy_update_zero {n : ℕ} {Y : Fin (n + 1) → Type u}
    [∀ j, MeasurableSpace (Y j)] (ρ : ∀ j, Measure (Y j)) [∀ j, IsProbabilityMeasure (ρ j)]
    (f : (∀ j, Y j) → E) :
    ∫ w, phiEntropy Φ (ρ 0) (fun a => f ((MeasurableEquiv.piFinSuccAbove Y 0).symm (a, w)))
        ∂Measure.pi (fun j => ρ (Fin.succAbove 0 j)) =
      ∫ x, phiEntropy Φ (ρ 0) (fun y => f (Function.update x 0 y)) ∂Measure.pi ρ := by
  have hmp := (measurePreserving_piFinSuccAbove ρ 0).symm (MeasurableEquiv.piFinSuccAbove Y 0)
  rw [← hmp.integral_comp' fun x => phiEntropy Φ (ρ 0) fun y => f (Function.update x 0 y)]
  simp only [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_apply,
    Fin.update_insertNth]
  rw [integral_fun_snd fun w => phiEntropy Φ (ρ 0) fun a => f (Fin.insertNth 0 a w),
    probReal_univ, one_smul]

/-- Subadditivity for products indexed by `Fin n`, by induction on `n`. -/
private theorem phiEntropy_pi_fin_le (h : HasJointlyConvexBregman Φ s) :
    ∀ {n : ℕ} {Y : Fin n → Type u} [∀ j, MeasurableSpace (Y j)] (ρ : ∀ j, Measure (Y j))
      [∀ j, IsProbabilityMeasure (ρ j)] {f : (∀ j, Y j) → E}, Integrable f (Measure.pi ρ) →
      (∀ᵐ x ∂Measure.pi ρ, f x ∈ s) → Integrable (fun x => Φ (f x)) (Measure.pi ρ) →
      phiEntropy Φ (Measure.pi ρ) f ≤
        ∑ j, ∫ x, phiEntropy Φ (ρ j) (fun y => f (Function.update x j y)) ∂Measure.pi ρ
  | 0, _, _, ρ, _, f, _, _, _ => by
    have hc : f = fun _ => f default := funext fun x => congrArg f (Subsingleton.elim _ _)
    rw [hc, phiEntropy_const, Fin.sum_univ_zero]
  | n + 1, Y, _, ρ, _, f, hf, hfs, hΦf => by
    let e := MeasurableEquiv.piFinSuccAbove Y 0
    let ρ' := Measure.pi fun j => ρ (Fin.succAbove 0 j)
    have hmp : MeasurePreserving e.symm ((ρ 0).prod ρ') (Measure.pi ρ) :=
      (measurePreserving_piFinSuccAbove ρ 0).symm e
    let F : Y 0 × (∀ j, Y (Fin.succAbove 0 j)) → E := fun p => f (e.symm p)
    have hF : Integrable F ((ρ 0).prod ρ') := hmp.integrable_comp_of_integrable hf
    have hFs : ∀ᵐ p ∂(ρ 0).prod ρ', F p ∈ s := hmp.quasiMeasurePreserving.ae hfs
    have hΦF : Integrable (fun p => Φ (F p)) ((ρ 0).prod ρ') :=
      hmp.integrable_comp_of_integrable hΦf
    let G (j : Fin n) (x : ∀ j, Y j) : ℝ :=
      phiEntropy Φ (ρ (Fin.succAbove 0 j)) fun y => f (Function.update x (Fin.succAbove 0 j) y)
    have hsec (j : Fin n) (a : Y 0) (w : ∀ j, Y (Fin.succAbove 0 j)) :
        phiEntropy Φ (ρ (Fin.succAbove 0 j)) (fun y => F (a, Function.update w j y)) =
          G j (e.symm (a, w)) := by
      simp only [F, G, e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_apply,
        Fin.insertNth_update]
    have hG (j : Fin n) : Integrable (fun p => G j (e.symm p)) ((ρ 0).prod ρ') :=
      hmp.integrable_comp_of_integrable (h.integrable_phiEntropy_update ρ hf hfs hΦf _)
    -- The induction hypothesis for almost every value of coordinate zero.
    have htail : ∫ a, phiEntropy Φ ρ' (fun w => F (a, w)) ∂ρ 0 ≤
        ∑ j, ∫ x, G j x ∂Measure.pi ρ := by
      refine (integral_mono_ae (h.integrable_phiEntropy_prod_left hF hFs hΦF)
        (integrable_finsetSum Finset.univ fun j _ => (hG j).integral_prod_left) ?_).trans_eq ?_
      · filter_upwards [Measure.ae_ae_of_ae_prod hFs, hF.prod_right_ae, hΦF.prod_right_ae]
          with a ha hai hΦa
        simpa only [hsec] using
          h.phiEntropy_pi_fin_le (fun j => ρ (Fin.succAbove 0 j)) hai ha hΦa
      · rw [integral_finsetSum _ fun j _ => (hG j).integral_prod_left]
        exact Finset.sum_congr rfl fun j _ =>
          (integral_prod _ (hG j)).symm.trans (hmp.integral_comp' (G j))
    refine (hmp.phiEntropy_comp Φ f).symm.trans_le ((h.phiEntropy_prod_le hF hFs hΦF).trans ?_)
    rw [Fin.sum_univ_succAbove (fun j => ∫ x, phiEntropy Φ (ρ j) (fun y =>
      f (Function.update x j y)) ∂Measure.pi ρ) 0, add_comm]
    exact add_le_add (integral_phiEntropy_update_zero ρ f).le htail

/-- **Subadditivity of the `Φ`-entropy** (Boucheron, Lugosi and Massart, Theorem 14.1): on a finite
product of probability spaces the `Φ`-entropy is at most the sum of the mean `Φ`-entropies in the
single coordinates. -/
theorem phiEntropy_pi_le_sum_integral (h : HasJointlyConvexBregman Φ s) (μ : ∀ i, Measure (X i))
    [∀ i, IsProbabilityMeasure (μ i)] {f : (∀ i, X i) → E} (hf : Integrable f (Measure.pi μ))
    (hfs : ∀ᵐ x ∂Measure.pi μ, f x ∈ s) (hΦf : Integrable (fun x => Φ (f x)) (Measure.pi μ)) :
    phiEntropy Φ (Measure.pi μ) f ≤
      ∑ i, ∫ x, phiEntropy Φ (μ i) (fun y => f (Function.update x i y)) ∂Measure.pi μ := by
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  let T := MeasurableEquiv.piCongrLeft X e
  have hmp : MeasurePreserving T (Measure.pi fun k => μ (e k)) (Measure.pi μ) :=
    measurePreserving_piCongrLeft μ e
  rw [← hmp.phiEntropy_comp Φ f, ← Equiv.sum_comp e]
  refine (h.phiEntropy_pi_fin_le (fun k => μ (e k)) (hmp.integrable_comp_of_integrable hf)
    (hmp.quasiMeasurePreserving.ae hfs) (hmp.integrable_comp_of_integrable hΦf)).trans_eq
    (Finset.sum_congr rfl fun k _ => ?_)
  rw [← hmp.integral_comp' fun x => phiEntropy Φ (μ (e k)) fun y => f (Function.update x (e k) y)]
  simp only [Function.comp_apply, T, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft,
    Function.piCongrLeft'_symm_update]
  rfl

end Pi

end HasJointlyConvexBregman
