/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Probability.RandomSums.Symmetry
public import TauCeti.Statistics.Learning.Risk.Basic
import LeanMachineLearning.ForMathlib.Probability.Moments.RademacherContraction
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.ConvexIntegrable

/-!
# The contraction principle for independent symmetric coefficients

The joint law of independent symmetric variables `Y i` does not change if each variable is
multiplied by a fixed sign. Hence an inequality for averages over signs holds for means over the
`Y i`. Applied to the contraction principle for Rademacher processes, this gives a contraction
principle for the processes `∑ i, Y i * v t i`, for example with Gaussian coefficients `Y i`.

## Main results

* `ProbabilityTheory.iIndepFun.integral_comp_le_of_sum_labelSign_mul_le`: from averages over signs
  to means over independent symmetric variables.
* `ProbabilityTheory.iIndepFun.integral_comp_iSup_abs_sum_mul_le`: the contraction principle.

## References

* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities*, Oxford University Press
  (2013), Exercise 11.11.
* M. Ledoux and M. Talagrand, *Probability in Banach Spaces*, Springer (1991), Corollary 3.17.
-/

open MeasureTheory Set TauCeti

public section

namespace ProbabilityTheory

variable {T ι : Type*} {Φ : ℝ → ℝ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {Y : ι → Ω → ℝ}

/-- A function of independent symmetric variables keeps its mean and its integrability if the
variables are multiplied by fixed signs. -/
theorem iIndepFun.integral_comp_labelSign_mul [Finite ι] (hY : iIndepFun Y P)
    (hs : ∀ i, SymmetricLaw ℝ (Y i) P) (σ : ι → Bool) {G : (ι → ℝ) → ℝ} (hG : Measurable G) :
    ∫ ω, G (fun i => labelSign (σ i) * Y i ω) ∂P = ∫ ω, G (fun i => Y i ω) ∂P ∧
      (Integrable (fun ω => G fun i => labelSign (σ i) * Y i ω) P ↔
        Integrable (fun ω => G fun i => Y i ω) P) := by
  have := Fintype.ofFinite ι
  have h := (hY.identDistrib_smul_of_symmetricLaw hs (fun i => labelSign (σ i))
    fun i => by simp).comp hG
  exact ⟨h.integral_eq, h.integrable_iff⟩

/-- **Averaging over signs**: an inequality between functions of independent symmetric variables
holds in the mean, if it holds after averaging over the signs of the variables. -/
theorem iIndepFun.integral_comp_le_of_sum_labelSign_mul_le [Fintype ι] [DecidableEq ι]
    (hY : iIndepFun Y P) (hs : ∀ i, SymmetricLaw ℝ (Y i) P) {G H : (ι → ℝ) → ℝ}
    (hG : Measurable G) (hH : Measurable H) (hGi : Integrable (fun ω => G fun i => Y i ω) P)
    (hHi : Integrable (fun ω => H fun i => Y i ω) P)
    (h : ∀ y : ι → ℝ, ∑ σ : ι → Bool, G (fun i => labelSign (σ i) * y i) ≤
      ∑ σ : ι → Bool, H fun i => labelSign (σ i) * y i) :
    ∫ ω, G (fun i => Y i ω) ∂P ≤ ∫ ω, H (fun i => Y i ω) ∂P := by
  have hG' σ := hY.integral_comp_labelSign_mul hs σ hG
  have hH' σ := hY.integral_comp_labelSign_mul hs σ hH
  have h1 := integral_mono (integrable_finsetSum Finset.univ fun σ _ => (hG' σ).2.2 hGi)
    (integrable_finsetSum Finset.univ fun σ _ => (hH' σ).2.2 hHi) fun ω => h fun i => Y i ω
  rw [integral_finsetSum _ fun σ _ => (hG' σ).2.2 hGi,
    integral_finsetSum _ fun σ _ => (hH' σ).2.2 hHi] at h1
  simp only [fun σ => (hG' σ).1, fun σ => (hH' σ).1, Finset.sum_const, nsmul_eq_mul] at h1
  exact le_of_mul_le_mul_left h1 (Nat.cast_pos.2 (Finset.card_pos.2 Finset.univ_nonempty))

/-- **The contraction principle for independent symmetric coefficients** (Boucheron, Lugosi and
Massart, Exercise 11.11, for standard Gaussian coefficients): if `|u s i - u t i| ≤ |v s i - v t i|`
and `|u t i| ≤ |v t i|`, then the mean of `Φ (2⁻¹ * ⨆ t, |∑ i, Y i * u t i|)` is at most the mean of
`Φ (⨆ t, |∑ i, Y i * v t i|)`. The typical case is `u t i = φ i (v t i)` with `1`-Lipschitz
functions `φ i` that vanish at `0`. -/
theorem iIndepFun.integral_comp_iSup_abs_sum_mul_le [Fintype ι] [Countable T] [Nonempty T]
    (hY : iIndepFun Y P) (hs : ∀ i, SymmetricLaw ℝ (Y i) P)
    (hc : ConvexOn ℝ univ Φ) (hm : Monotone Φ) {u v : T → ι → ℝ}
    (hv : ∀ i, BddAbove (range fun t => |v t i|))
    (h : ∀ i s t, |u s i - u t i| ≤ |v s i - v t i|) (h0 : ∀ i t, |u t i| ≤ |v t i|)
    (hi : Integrable (fun ω => Φ (⨆ t, |∑ i, Y i ω * v t i|)) P) :
    ∫ ω, Φ (2⁻¹ * ⨆ t, |∑ i, Y i ω * u t i|) ∂P ≤ ∫ ω, Φ (⨆ t, |∑ i, Y i ω * v t i|) ∂P := by
  classical
  have := hY.isProbabilityMeasure
  set G : (ι → ℝ) → ℝ := fun y => Φ (2⁻¹ * ⨆ t, |∑ i, y i * u t i|)
  set H : (ι → ℝ) → ℝ := fun y => Φ (⨆ t, |∑ i, y i * v t i|)
  have hmeas (w : T → ι → ℝ) : Measurable fun y : ι → ℝ => ⨆ t, |∑ i, y i * w t i| :=
    .iSup fun t => by fun_prop
  have hG : Measurable G := hm.measurable.comp ((hmeas u).const_mul _)
  have hH : Measurable H := hm.measurable.comp (hmeas v)
  -- the contraction principle for the coefficients `y i * u t i` and `y i * v t i`
  have hsum (y : ι → ℝ) : ∑ σ : ι → Bool, G (fun i => labelSign (σ i) * y i) ≤
      ∑ σ : ι → Bool, H fun i => labelSign (σ i) * y i := by
    simp only [G, H, mul_assoc]
    refine hc.sum_comp_iSup_abs_sum_labelSign_mul_le hm (u := fun t i => y i * u t i)
      (v := fun t i => y i * v t i) (fun i => ?_) (fun i s t => ?_) fun i t => ?_
    · obtain ⟨V, hV⟩ := hv i
      refine ⟨|y i| * V, forall_mem_range.2 fun t => ?_⟩
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hV ⟨t, rfl⟩) (abs_nonneg _)
    · simp only [← mul_sub, abs_mul]
      exact mul_le_mul_of_nonneg_left (h i s t) (abs_nonneg _)
    · simp only [abs_mul]
      exact mul_le_mul_of_nonneg_left (h0 i t) (abs_nonneg _)
  have hG0 (y : ι → ℝ) : Φ 0 ≤ G y :=
    hm (mul_nonneg (by norm_num) (Real.iSup_nonneg fun t => abs_nonneg _))
  refine hY.integral_comp_le_of_sum_labelSign_mul_le hs hG hH ?_ hi hsum
  -- each term of the sum over the signs is at least `Φ 0`, so one term is bounded by the sum
  refine integrable_of_le_of_le (hG.comp_aemeasurable
    (.of_eval fun i => (hs i).aemeasurable)).aestronglyMeasurable
    (ae_of_all _ fun ω => hG0 _) (ae_of_all _ fun ω => ?_) (integrable_const (Φ 0))
    ((integrable_finsetSum Finset.univ fun σ _ =>
      (hY.integral_comp_labelSign_mul hs σ hH).2.2 hi).sub
        (integrable_const (((Finset.univ.erase fun _ : ι => true).card : ℝ) * Φ 0)))
  have h1 := hsum fun i => Y i ω
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ fun _ : ι => true)] at h1
  have h2 := Finset.card_nsmul_le_sum (Finset.univ.erase fun _ : ι => true)
    (fun σ => G fun i => labelSign (σ i) * Y i ω) (Φ 0) fun σ _ => hG0 _
  simp only [labelSign_true, one_mul, nsmul_eq_mul] at h1 h2
  simp only [Pi.sub_apply]
  linarith

end ProbabilityTheory
