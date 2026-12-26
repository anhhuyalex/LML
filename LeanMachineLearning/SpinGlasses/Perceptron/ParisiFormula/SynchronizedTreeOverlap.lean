/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Exchangeable.GhirlandaGuerra.Synchronization
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.FreshPattern
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.StepPathRefinement

/-!
# Block averages of the quantile path from synchronized overlaps

For a joint overlap array `(R, T)` with the Ghirlanda–Guerra identities, `R 0 1` and `T 0 1` are
nondecreasing functions of the same uniform variable. If `T 0 1` has the finitely many values
`(i + 1) / (r + 1)` of the overlap of a tree, then the mean of `R 0 1` on the event
`T 0 1 ≥ (j + 1) / (r + 1)` is an integral of the quantile path of `R 0 1`.

## Main declarations

* `SpinGlasses.IsStepPath.le_stepPath_iff`: the superlevel sets of a step path with strictly
  increasing values.
* `SpinGlasses.IsStepPath.setIntegral_mul_ite_le_stepPath`: the integral of a function over such a
  set.
* `SpinGlasses.integral_spin_mul_indicator_tree_ge_eq_tail_integral`: the identity behind (5.20).

## References

* OpenAI, *The free energy of the Ising random perceptron*, 2026, Section 5.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace SpinGlasses

/-- The superlevel sets of a step path with strictly increasing values are the intervals that start
at the points of the partition. -/
theorem IsStepPath.le_stepPath_iff {k : ℕ} {ζ q : ℕ → ℝ} (h : IsStepPath k ζ q) (hq : StrictMono q)
    {j : ℕ} (hj : j ≤ k) {u : ℝ} (hu : u ∈ Set.Ico (0 : ℝ) 1) :
    q (j + 1) ≤ stepPath k ζ q u ↔ ζ j ≤ u := by
  obtain ⟨i, hi, hui⟩ := h.exists_mem_Ico hu
  rw [h.stepPath_of_mem_Ico hi hui, hq.le_iff_le, Nat.succ_le_succ_iff]
  refine ⟨fun hji => (h.strictMonoOn_weight.monotoneOn (Set.mem_Iic.2 hj) (Set.mem_Iic.2 hi.le)
    hji).trans hui.1, fun hju => Nat.lt_succ_iff.1 ?_⟩
  exact (h.strictMonoOn_weight.lt_iff_lt (Set.mem_Iic.2 hj) (Set.mem_Iic.2 hi)).1
    (hju.trans_lt hui.2)

/-- The integral of a function over a superlevel set of a step path with strictly increasing
values. -/
theorem IsStepPath.setIntegral_mul_ite_le_stepPath {k : ℕ} {ζ q : ℕ → ℝ} (h : IsStepPath k ζ q)
    (hq : StrictMono q) (p : ℝ → ℝ) {j : ℕ} (hj : j ≤ k) :
    ∫ u in Set.Ioo (0 : ℝ) 1, p u * (if q (j + 1) ≤ stepPath k ζ q u then 1 else 0) =
      ∫ u in ζ j..1, p u := by
  have hind : ∀ u ∈ Set.Ico (0 : ℝ) 1, p u * (if q (j + 1) ≤ stepPath k ζ q u then 1 else 0) =
      (Set.Ici (ζ j)).indicator p u := fun u hu => by
    simp only [h.le_stepPath_iff hq hj hu, Set.indicator_apply, Set.mem_Ici, mul_ite, mul_one,
      mul_zero]
  rw [← integral_Ico_eq_integral_Ioo, setIntegral_congr_fun measurableSet_Ico hind,
    setIntegral_indicator measurableSet_Ici]
  rw [Set.Ico_inter_Ici, sup_of_le_right (h.weight_nonneg hj)]
  rw [integral_Ico_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (h.weight_le_one hj)]

/-- **Synchronization of spin and tree overlaps gives the block averages of the quantile**
(OpenAI, Section 5.3, the identity behind (5.20)): let `μ` be an exchangeable probability law on
joint arrays `(R, T)` in `ℝ × ℝ` satisfying the joint Ghirlanda–Guerra identities, where `R` and
`T` are almost surely positive semidefinite with diagonal at most `1`. Suppose that `T 0 1` has
the law of the step function (the paper's (5.5), proved for the full cascade in the paper and
taken here as the hypothesis `hT`)
`t(u) = (i + 1) / (r + 1)` on `[ζ_i, ζ_{i+1})` for a partition `0 = ζ_0 < … < ζ_{r+1} = 1`, and
`p` is the quantile path of `R 0 1`. Then for every `j ≤ r + 1`,
`∫ B, (B 0 1).1 * 1{(B 0 1).2 ≥ (j + 1) / (r + 1)} ∂μ = ∫ u in ζ j..1, p u`. -/
theorem integral_spin_mul_indicator_tree_ge_eq_tail_integral {r : ℕ} {ζ : ℕ → ℝ}
    (hζ0 : ζ 0 = 0) (hζlast : ζ (r + 1) = 1) (hζmono : StrictMonoOn ζ (Set.Iic (r + 1)))
    {μ : Measure (ℕ → ℕ → ℝ × ℝ)} [IsProbabilityMeasure μ]
    (hgg : GhirlandaGuerra μ)
    (hexch : ∀ e : Equiv.Perm ℕ, {l | e l ≠ l}.Finite →
      μ.map (fun B l l' => B (e l) (e l')) = μ)
    (hpsd : ∀ᵐ B ∂μ, (Matrix.of fun l l' => (B l l').1).PosSemidef ∧
      (Matrix.of fun l l' => (B l l').2).PosSemidef)
    (hdiag : ∀ᵐ B ∂μ, (B 0 0).1 ≤ 1 ∧ (B 0 0).2 ≤ 1)
    {p : ℝ → ℝ} (hp : IsQuantilePath (μ.map fun B l l' => (B l l').1) p)
    (hT : (volume.restrict (Set.Ioo (0 : ℝ) 1)).map
      (stepPath (r + 1) ζ fun i => (i : ℝ) / (r + 1 : ℝ)) =
      μ.map fun B => (B 0 1).2) (j : ℕ) (hj : j ≤ r + 1) :
    ∫ B, (B 0 1).1 * (if ((j + 1 : ℕ) : ℝ) / (r + 1 : ℝ) ≤ (B 0 1).2 then 1 else 0) ∂μ =
      ∫ u in ζ j..1, p u := by
  have hq : StrictMono fun i : ℕ => (i : ℝ) / (r + 1 : ℝ) := fun a b hab =>
    div_lt_div_of_pos_right (Nat.cast_lt.2 hab) (by positivity)
  have hstepT := isStepPath_natCast_div (d := (r + 1 : ℝ)) hζ0 hζlast hζmono (by positivity)
  have hpm : AEMeasurable p (volume.restrict (Set.Ioo (0 : ℝ) 1)) := hp.isMonotonePath.aemeasurable
  have hsync := hgg.map_prodMk_eq_of_monotoneOn hexch hpsd hdiag hpm
    (measurable_stepPath (r + 1) ζ _).aemeasurable (ae_restrict_mem measurableSet_Ioo)
    hp.isMonotonePath.monotoneOn (hstepT.monotone_stepPath.monotoneOn _)
    (by rw [hp.map_eq, Measure.map_map (by fun_prop) (by fun_prop)]; rfl) hT
  -- Push the integral along `hsync : (volume.restrict Ioo 0 1).map (p, stepPath) = μ.map (B 0 1)`.
  have hgm : Measurable fun z : ℝ × ℝ =>
      z.1 * if ((j + 1 : ℕ) : ℝ) / (r + 1 : ℝ) ≤ z.2 then 1 else 0 :=
    measurable_fst.mul (measurable_const.ite (measurableSet_le measurable_const measurable_snd)
      measurable_const)
  rw [← hstepT.setIntegral_mul_ite_le_stepPath hq p hj,
    ← integral_map (φ := fun B : ℕ → ℕ → ℝ × ℝ => B 0 1) (Measurable.aemeasurable (by fun_prop))
      hgm.aestronglyMeasurable, ← hsync]
  exact integral_map (hpm.prodMk (measurable_stepPath (r + 1) ζ _).aemeasurable)
    hgm.aestronglyMeasurable

end SpinGlasses
