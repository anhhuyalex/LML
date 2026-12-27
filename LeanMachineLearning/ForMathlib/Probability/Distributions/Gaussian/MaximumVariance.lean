/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
import LeanMachineLearning.ForMathlib.MeasureTheory.Function.LpNormInterpolation
import LeanMachineLearning.ForMathlib.Probability.OrnsteinUhlenbeck.L1L2Inequality
import TauCeti.Probability.Distributions.Gaussian.NullSets

/-!
# The variance of the maximum of independent Gaussian variables

The maximum of `n` independent standard Gaussian variables has a variance of order at most
`1 / log n`, although the Poincaré inequality only gives the bound `1`. The partial derivative of
the maximum along the `i`-th coordinate is the indicator of the event that `i` is the maximizer.
This event has the small probability `1 / n`, and the `L¹`–`L²` inequality gains a factor `log n`.

## Main results

* `ProbabilityTheory.variance_iSup_stdGaussian_le`: `Var (maxᵢ Xᵢ) ≤ 4 / (2 + log n)`.

## References

* R. van Handel, *Probability in High Dimension*, Example 8.20.
-/

public section

open MeasureTheory Real Set Filter
open scoped NNReal ENNReal Topology

namespace ProbabilityTheory

variable {ι : Type*} [Fintype ι]

/-- The vectors whose strict maximum is at the coordinate `i`. -/
private def strictMaxAt (i : ι) : Set (EuclideanSpace ℝ ι) := {x | ∀ j ≠ i, x j < x i}

omit [Fintype ι] in
private theorem isOpen_strictMaxAt [Finite ι] (i : ι) : IsOpen (strictMaxAt i) := by
  have h : strictMaxAt i = ⋂ j, {x : EuclideanSpace ℝ ι | j ≠ i → x j < x i} := by
    ext x
    simp [strictMaxAt]
  rw [h]
  refine isOpen_iInter_of_finite fun j ↦ ?_
  by_cases hj : j = i
  · simp [hj]
  · simpa [hj] using isOpen_lt (by fun_prop) (by fun_prop)

omit [Fintype ι] in
private theorem disjoint_strictMaxAt {i j : ι} (hij : i ≠ j) :
    Disjoint (strictMaxAt i) (strictMaxAt j) :=
  Set.disjoint_left.2 fun _ hi hj ↦ (hi j hij.symm).not_gt (hj i hij)

/-- Almost every vector has a strict maximum. -/
private theorem ae_exists_mem_strictMaxAt [Nonempty ι] :
    ∀ᵐ x ∂stdGaussian (EuclideanSpace ℝ ι), ∃ i, x ∈ strictMaxAt i := by
  classical
  have h : ∀ i j : ι, i ≠ j → ∀ᵐ x ∂stdGaussian (EuclideanSpace ℝ ι), x i ≠ x j := by
    intro i j hij
    refine TauCeti.Probability.stdGaussian_absolutelyContinuous_volume.ae_le ?_
    set L := (EuclideanSpace.proj i : EuclideanSpace ℝ ι →L[ℝ] ℝ) - EuclideanSpace.proj j with hL
    have hker : L.toLinearMap.ker ≠ ⊤ := fun h ↦ by
      have h1 : L (EuclideanSpace.single i 1) = 0 := by
        have : EuclideanSpace.single i (1 : ℝ) ∈ L.toLinearMap.ker := h ▸ Submodule.mem_top
        simpa using this
      simp [hL, hij.symm] at h1
    refine measure_mono_null (fun x hx ↦ ?_) (Measure.addHaar_submodule volume _ hker)
    simpa [hL, sub_eq_zero] using hx
  have h' : ∀ᵐ x ∂stdGaussian (EuclideanSpace ℝ ι), ∀ i j : ι, i ≠ j → x i ≠ x j := by
    simpa only [ae_all_iff] using h
  filter_upwards [h'] with x hx
  obtain ⟨i, hi⟩ := Finite.exists_max fun i ↦ x i
  exact ⟨i, fun j hj ↦ (hi j).lt_of_ne (hx j i hj)⟩

/-- Each coordinate is the strict maximum with probability `1 / n`. -/
private theorem measureReal_strictMaxAt [Nonempty ι] (i : ι) :
    (stdGaussian (EuclideanSpace ℝ ι)).real (strictMaxAt i) = (Fintype.card ι : ℝ)⁻¹ := by
  classical
  have hsymm (j : ι) : (stdGaussian (EuclideanSpace ℝ ι)).real (strictMaxAt j) =
      (stdGaussian (EuclideanSpace ℝ ι)).real (strictMaxAt i) := by
    set e := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap i j) with he
    conv_lhs => rw [← stdGaussian_map e]
    rw [map_measureReal_apply e.continuous.measurable (isOpen_strictMaxAt j).measurableSet]
    congr 1
    ext x
    refine ⟨fun h k hk ↦ ?_, fun h k hk ↦ ?_⟩
    · have := h (Equiv.swap i j k) (fun h ↦ hk (by simpa using congrArg (Equiv.swap i j) h))
      simpa [he] using this
    · have := h (Equiv.swap i j k) (fun h ↦ hk (by simpa using congrArg (Equiv.swap i j) h))
      simpa [he] using this
  have hsum : ∑ j, (stdGaussian (EuclideanSpace ℝ ι)).real (strictMaxAt j) = 1 := by
    rw [← measureReal_iUnion_fintype (fun _ _ ↦ disjoint_strictMaxAt)
      fun j ↦ (isOpen_strictMaxAt j).measurableSet, measureReal_def]
    rw [(mem_ae_iff_prob_eq_one (isOpen_iUnion isOpen_strictMaxAt).measurableSet).1
      (ae_exists_mem_strictMaxAt.mono fun _ ↦ mem_iUnion.2), ENNReal.toReal_one]
  simp only [hsymm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
  exact eq_inv_of_mul_eq_one_right hsum

/-- The maximum of the coordinates is `1`-Lipschitz. -/
private theorem lipschitzWith_iSup_coord [Nonempty ι] :
    LipschitzWith 1 fun x : EuclideanSpace ℝ ι ↦ ⨆ i, x i := by
  refine LipschitzWith.of_le_add_mul 1 fun x y ↦ ciSup_le fun i ↦ ?_
  have h1 : x i - y i ≤ dist x y := by
    simpa [dist_eq_norm] using (le_abs_self _).trans (PiLp.norm_apply_le (x - y) i)
  have h2 := le_ciSup (Finite.bddAbove_range fun i ↦ y i) i
  rw [NNReal.coe_one, one_mul]
  linarith

/-- Almost everywhere, the partial derivative of the maximum along the `i`-th coordinate is the
indicator of the event that `i` is the maximizer. -/
private theorem fderiv_iSup_coord_ae_eq [Nonempty ι] [DecidableEq ι] (j : ι) :
    (fun x : EuclideanSpace ℝ ι ↦
        fderiv ℝ (fun x : EuclideanSpace ℝ ι ↦ ⨆ i, x i) x (EuclideanSpace.single j 1))
      =ᵐ[stdGaussian (EuclideanSpace ℝ ι)] (strictMaxAt j).indicator fun _ ↦ 1 := by
  filter_upwards [ae_exists_mem_strictMaxAt] with x ⟨i, hi⟩
  have h : (fun x : EuclideanSpace ℝ ι ↦ ⨆ i, x i) =ᶠ[𝓝 x]
      (EuclideanSpace.proj i : EuclideanSpace ℝ ι →L[ℝ] ℝ) := by
    filter_upwards [(isOpen_strictMaxAt i).mem_nhds hi] with y hy
    refine le_antisymm (ciSup_le fun k ↦ ?_) (le_ciSup (Finite.bddAbove_range fun i ↦ y i) i)
    obtain rfl | hk := eq_or_ne k i
    · exact le_rfl
    · exact (hy k hk).le
  rw [h.fderiv_eq, ContinuousLinearMap.fderiv]
  obtain rfl | hij := eq_or_ne i j
  · simp [hi]
  · simp [Set.disjoint_left.1 (disjoint_strictMaxAt hij) hi, hij]

/-- **The variance of the maximum of Gaussian variables** (van Handel, Example 8.20): the maximum of
`n` independent standard Gaussian variables has variance at most `4 / (2 + log n)`. -/
theorem variance_iSup_stdGaussian_le [Nonempty ι] :
    Var[fun x ↦ ⨆ i, x i; stdGaussian (EuclideanSpace ℝ ι)] ≤
      4 / (2 + log (Fintype.card ι)) := by
  classical
  set γ := stdGaussian (EuclideanSpace ℝ ι) with hγ
  set n : ℝ := (Fintype.card ι : ℝ) with hn
  have hn1 : 1 ≤ n := Nat.one_le_cast.2 Fintype.card_pos
  have hn0 : 0 < n := one_pos.trans_le hn1
  have hm (j : ι) : AEStronglyMeasurable ((strictMaxAt j).indicator fun _ ↦ (1 : ℝ)) γ :=
    (stronglyMeasurable_const.indicator (isOpen_strictMaxAt j).measurableSet).aestronglyMeasurable
  have hint (j : ι) : ∫ x, (strictMaxAt j).indicator (fun _ ↦ (1 : ℝ)) x ∂γ = n⁻¹ := by
    rw [integral_indicator_const _ (isOpen_strictMaxAt j).measurableSet, measureReal_strictMaxAt]
    simp [hn]
  have h2 (j : ι) : lpNorm ((strictMaxAt j).indicator fun _ ↦ (1 : ℝ)) 2 γ ^ 2 = n⁻¹ := by
    rw [sq_lpNorm_two_eq_integral_norm_sq (hm j), ← hint j]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    by_cases hx : x ∈ strictMaxAt j <;> simp [hx]
  have h1 (j : ι) : lpNorm ((strictMaxAt j).indicator fun _ ↦ (1 : ℝ)) 1 γ = n⁻¹ := by
    rw [lpNorm_one_eq_integral_norm (hm j), ← hint j]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    by_cases hx : x ∈ strictMaxAt j <;> simp [hx]
  have hlog (j : ι) : log (lpNorm ((strictMaxAt j).indicator fun _ ↦ (1 : ℝ)) 2 γ / n⁻¹) =
      log n / 2 := by
    rw [← Real.sqrt_sq (lpNorm_nonneg (f := (strictMaxAt j).indicator fun _ ↦ (1 : ℝ))), h2,
      log_div (by positivity) (by positivity), log_sqrt (by positivity)]
    simp only [log_inv]
    ring
  refine (variance_stdGaussian_le_sum_lpNorm_sq_div_log lipschitzWith_iSup_coord).trans_eq ?_
  have hc (j : ι) (p : ℝ≥0∞) := congrArg ENNReal.toReal
    (eLpNorm_congr_ae (p := p) (fderiv_iSup_coord_ae_eq j))
  simp only [toReal_eLpNorm] at hc
  simp only [hc]
  simp only [← hγ, h2, h1, hlog, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← hn]
  have : 0 ≤ log n := log_nonneg hn1
  field_simp
  ring

end ProbabilityTheory
