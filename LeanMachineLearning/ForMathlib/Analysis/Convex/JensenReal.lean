/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.AddConst
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.AeEqIntegral
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.Analysis.Convex.Continuous
import TauCeti.Analysis.Convex.Subdifferential.Nonempty

/-!
# Jensen's inequality on the real line without regularity

The mean of a real random variable with values in a convex set `s` is in `s`, and Jensen's
inequality holds for every convex function on `s`. The set `s` need not be closed or open and the
function need not be continuous: if the mean is an endpoint of `s`, then the variable is constant.

## Main results

* `Convex.integral_mem_of_real`: the mean is in `s`.
* `ConvexOn.map_integral_le_of_real`, `ConcaveOn.le_map_integral_of_real`: Jensen's inequality.
-/

public section

open Set Filter Topology MeasureTheory

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {s : Set ℝ}
  {f : Ω → ℝ} {g : ℝ → ℝ}

/-- The mean of a real function with values in a convex set is in the set. -/
theorem Convex.integral_mem_of_real (hs : Convex ℝ s) (hfs : ∀ᵐ x ∂μ, f x ∈ s)
    (hf : Integrable f μ) : ∫ x, f x ∂μ ∈ s := by
  obtain ⟨x, hx, hxm⟩ := exists_notMem_null_le_integral hf (ae_iff.1 hfs)
  obtain ⟨y, hy, hym⟩ := exists_notMem_null_integral_le hf (ae_iff.1 hfs)
  exact hs.ordConnected.out (not_not.1 hx) (not_not.1 hy) ⟨hxm, hym⟩

/-- **Jensen's inequality** for a concave function on any convex set of real numbers. -/
theorem ConcaveOn.le_map_integral_of_real (hg : ConcaveOn ℝ s g) (hfs : ∀ᵐ x ∂μ, f x ∈ s)
    (hf : Integrable f μ) (hgf : Integrable (fun x => g (f x)) μ) :
    ∫ x, g (f x) ∂μ ≤ g (∫ x, f x ∂μ) := by
  set m := ∫ x, f x ∂μ with hm
  have hconst (h : f =ᵐ[μ] fun _ => m) : ∫ x, g (f x) ∂μ ≤ g m := by
    rw [integral_congr_ae (h.mono fun x hx => congrArg g hx)]
    simp
  by_cases ha : ∃ a ∈ s, a < m
  · by_cases hb : ∃ b ∈ s, m < b
    · obtain ⟨a, ha, ham⟩ := ha
      obtain ⟨b, hb, hmb⟩ := hb
      obtain ⟨l, hl⟩ := hg.exists_continuousLinearMap_le_add
        (mem_of_superset (Icc_mem_nhds ham hmb) (hg.1.ordConnected.out ha hb))
        (hg.continuousOn_interior.continuousAt (interior_mem_nhds.2
          (mem_of_superset (Icc_mem_nhds ham hmb) (hg.1.ordConnected.out ha hb))))
      have hfm : Integrable (fun x => l (f x - m)) μ :=
        l.integrable_comp (hf.sub (integrable_const m))
      calc ∫ x, g (f x) ∂μ ≤ ∫ x, (g m + l (f x - m)) ∂μ :=
            integral_mono_ae hgf ((integrable_const _).add hfm) (hfs.mono fun x hx => hl _ hx)
        _ = g m := by
          rw [integral_const_add_of_isProbabilityMeasure μ _ _ hfm,
            l.integral_comp_comm (φ := fun x => f x - m) (hf.sub (integrable_const m)),
            integral_sub_const_of_isProbabilityMeasure μ f m hf, ← hm]
          simp
    · push Not at hb
      exact hconst (ae_eq_integral_of_ae_le_integral hf (hfs.mono fun x hx => hb _ hx))
  · push Not at ha
    exact hconst (ae_eq_integral_of_ae_integral_le hf (hfs.mono fun x hx => ha _ hx))

/-- **Jensen's inequality** for a convex function on any convex set of real numbers. -/
theorem ConvexOn.map_integral_le_of_real (hg : ConvexOn ℝ s g) (hfs : ∀ᵐ x ∂μ, f x ∈ s)
    (hf : Integrable f μ) (hgf : Integrable (fun x => g (f x)) μ) :
    g (∫ x, f x ∂μ) ≤ ∫ x, g (f x) ∂μ := by
  have h := (neg_concaveOn_iff.2 hg).le_map_integral_of_real hfs hf hgf.neg
  simp only [Pi.neg_apply, integral_neg] at h
  exact neg_le_neg_iff.1 h
