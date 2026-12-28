/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Probability.Moments.SubGaussian
import LeanMachineLearning.ForMathlib.MeasureTheory.ConditionalExpectation.EfronStein
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz
import TauCeti.Probability.Distributions.Rademacher.Basic
import TauCeti.Probability.McDiarmid.Independent
import TauCeti.Probability.Moments.Sample.Mean

/-!
# Concentration of the norm of a sum of independent random vectors

Let `S = ∑ X i` be a sum of independent random vectors in a normed group, and let `F` be an
`L`-Lipschitz function, such as the norm. If one summand changes, `F S` changes by at most `L` times
the norm of the change. The Efron-Stein inequality and the bounded differences inequality therefore
control the variance and the exponential moments of `F S`, although no structure of the space is
used. The mean of `‖S‖` depends on the space. In a Hilbert space the summands are orthogonal if they
are centered, so `E ‖S‖ ≤ √(∑ E ‖X i‖²)`. Together this gives Hoeffding's inequality for vectors,
without a factor for the dimension.

## Main results

* `ProbabilityTheory.iIndepFun.variance_comp_sum_le`: `Var F(S) ≤ L² ∑ E ‖X i - m i‖²`.
* `ProbabilityTheory.iIndepFun.hasSubgaussianMGF_comp_sum`: `F(S)` is sub-Gaussian with variance
  proxy `L² ∑ (C i)²` if `‖X i - m i‖ ≤ C i`.
* `ProbabilityTheory.integral_norm_sum_le_sqrt_of_pairwise_indepFun`: `E ‖S‖ ≤ √(∑ E ‖X i‖²)` in a
  Hilbert space, for centered summands.
* `ProbabilityTheory.iIndepFun.measureReal_add_le_norm_sum_le`,
  `ProbabilityTheory.iIndepFun.measureReal_le_norm_sum_le`,
  `ProbabilityTheory.iIndepFun.measureReal_le_norm_sum_le_two_mul`: Hoeffding's inequality in a
  Hilbert space.
* `ProbabilityTheory.exists_exp_neg_lt_measureReal_le_norm`: the second of these bounds fails for
  small levels.

## References

* R. van Handel, *Probability in High Dimension*, Problems 2.1 and 3.9.
-/

open MeasureTheory Function
open scoped NNReal RealInnerProductSpace

public section

namespace ProbabilityTheory

variable {Ω ι : Type*} [Fintype ι] {mΩ : MeasurableSpace Ω} {P : Measure Ω}

section Normed

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E] {X : ι → Ω → E} {F : E → ℝ} {L : ℝ≥0}

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
/-- A Lipschitz function of a sum changes by at most `L ‖x i - y i‖` if one summand changes. -/
private theorem abs_comp_sum_sub_le (hF : LipschitzWith L F) {x y : ι → E} {i : ι}
    (h : ∀ j, j ≠ i → x j = y j) : |F (∑ j, x j) - F (∑ j, y j)| ≤ L * ‖x i - y i‖ := by
  have h1 := hF.norm_sub_le (∑ j, x j) (∑ j, y j)
  have h2 : ∑ j, x j - ∑ j, y j = x i - y i := by
    rw [← Finset.sum_sub_distrib]
    exact Fintype.sum_eq_single i fun j hj ↦ by rw [h j hj, sub_self]
  rwa [h2, Real.norm_eq_abs] at h1

/-- **The variance of a Lipschitz function of a sum of independent vectors.** For independent square
integrable `X i` in a normed group and any centers `m i`, `Var F(∑ X i) ≤ L² ∑ E ‖X i - m i‖²` if
`F` is `L`-Lipschitz. For `F = ‖·‖` this bounds the variance of the norm of the sum. -/
theorem iIndepFun.variance_comp_sum_le (h : iIndepFun X P) (hX : ∀ i, MemLp (X i) 2 P)
    (hF : LipschitzWith L F) (m : ι → E) :
    Var[fun ω ↦ F (∑ i, X i ω); P] ≤ L ^ 2 * ∑ i, ∫ ω, ‖X i ω - m i‖ ^ 2 ∂P := by
  classical
  have := h.isProbabilityMeasure
  have hXm (i : ι) : AEMeasurable (X i) P := (hX i).aemeasurable
  have hprob (i : ι) : IsProbabilityMeasure (P.map (X i)) :=
    (Measure.isProbabilityMeasure_map_iff (hXm i)).2 inferInstance
  have hlaw := h.hasLaw_pi fun i ↦ hasLaw_map (hXm i)
  have hFm : Measurable fun x : ι → E ↦ F (∑ i, x i) := by
    have := hF.continuous.measurable
    fun_prop
  have hbm (i : ι) : Measurable fun x : ι → E ↦ L * ‖x i - m i‖ := by fun_prop
  have hb (i : ι) : MemLp (fun x : ι → E ↦ L * ‖x i - m i‖) 2 (Measure.pi fun i ↦ P.map (X i)) := by
    rw [← hlaw.map_eq]
    refine (memLp_map_measure_iff (hbm i).aestronglyMeasurable hlaw.aemeasurable).2 ?_
    exact ((hX i).sub (memLp_const (m i))).norm.const_mul _
  have key := variance_pi_le_sum_integral_sq_of_abs_sub_le (fun i ↦ P.map (X i)) hFm
    (ψ := fun i x ↦ F (∑ j, update x i (m i) j)) (fun i ↦ hFm.comp measurable_update_left)
    (fun i x c ↦ by simp only [update_idem]) hb fun i ↦ ae_of_all _ fun x ↦ by
      simpa using abs_comp_sum_sub_le hF (x := x) (y := update x i (m i)) (i := i)
        fun j hj ↦ (update_of_ne hj _ _).symm
  rw [← hlaw.map_eq, variance_map hFm.aemeasurable hlaw.aemeasurable] at key
  refine key.trans_eq ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_map hlaw.aemeasurable ((hbm i).pow_const 2).aestronglyMeasurable,
    ← integral_const_mul]
  simp only [mul_pow]

/-- **Concentration of a Lipschitz function of a sum of independent bounded vectors.** If `X i` is
almost surely in the closed ball of radius `C i` about `m i`, in any normed group, then `F(∑ X i)`
is sub-Gaussian about its mean with variance proxy `L² ∑ (C i)²`. -/
theorem iIndepFun.hasSubgaussianMGF_comp_sum (h : iIndepFun X P) (hXm : ∀ i, AEMeasurable (X i) P)
    {m : ι → E} {C : ι → ℝ≥0} (hC : ∀ i, ∀ᵐ ω ∂P, ‖X i ω - m i‖ ≤ C i) (hF : LipschitzWith L F) :
    HasSubgaussianMGF (fun ω ↦ F (∑ i, X i ω) - ∫ ω', F (∑ i, X i ω') ∂P)
      (L ^ 2 * ∑ i, C i ^ 2) P := by
  classical
  have := h.isProbabilityMeasure
  -- Replace `X i` by `m i` on the null event where the bound fails.
  let T (i : ι) (x : E) : E := if ‖x - m i‖ ≤ C i then x else m i
  have hT (i : ι) : Measurable (T i) :=
    Measurable.ite (measurableSet_le (by fun_prop) measurable_const) measurable_id measurable_const
  have hTC (i : ι) (x : E) : ‖T i x - m i‖ ≤ C i := by
    by_cases hx : ‖x - m i‖ ≤ C i
    · simpa only [T, ite_eq_left hx] using hx
    · simp only [T, ite_eq_right hx, sub_self, norm_zero, NNReal.coe_nonneg]
  have hFm : Measurable fun x : ι → E ↦ F (∑ i, T i (x i)) := by
    have := hF.continuous.measurable
    fun_prop
  have hae : (fun ω ↦ F (∑ i, T i (X i ω))) =ᵐ[P] fun ω ↦ F (∑ i, X i ω) := by
    filter_upwards [ae_all_iff.2 hC] with ω hω
    simp only [T, ite_eq_left (hω _)]
  have key := h.hasSubgaussianMGF_of_bounded_differences hXm _ hFm (fun i ↦ L * (2 * C i))
    fun i x y hxy ↦ ?_
  · rw [integral_congr_ae hae] at key
    have hc : ∑ i, (L * (2 * C i)) ^ 2 / 4 = L ^ 2 * ∑ i, C i ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [div_eq_iff (by norm_num)]
      ring
    rw [hc] at key
    exact key.congr (hae.mono fun ω hω ↦ by simp only [hω])
  · refine (abs_comp_sum_sub_le hF (x := fun j ↦ T j (x j)) (y := fun j ↦ T j (y j)) (i := i)
      fun j hj ↦ by simp only [hxy j hj]).trans ?_
    push_cast
    refine mul_le_mul_of_nonneg_left ?_ L.coe_nonneg
    calc ‖T i (x i) - T i (y i)‖ = ‖(T i (x i) - m i) - (T i (y i) - m i)‖ := by
          rw [sub_sub_sub_cancel_right]
      _ ≤ ‖T i (x i) - m i‖ + ‖T i (y i) - m i‖ := norm_sub_le _ _
      _ ≤ 2 * C i := by linarith [hTC i (x i), hTC i (y i)]

end Normed

section Hilbert

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E] {X : ι → Ω → E}

omit [Fintype ι] [SecondCountableTopology E] in
/-- **Mean of the norm of a sum of independent centered vectors** in a Hilbert space. The vectors
may have different second moments, unlike in `TauCeti.integral_norm_sum_le_of_pairwise_indepFun`. -/
theorem integral_norm_sum_le_sqrt_of_pairwise_indepFun [IsProbabilityMeasure P] {s : Finset ι}
    (h : Set.Pairwise ↑s fun i j ↦ X i ⟂ᵢ[P] X j) (hX : ∀ i ∈ s, MemLp (X i) 2 P)
    (h0 : ∀ i ∈ s, ∫ ω, X i ω ∂P = 0) :
    ∫ ω, ‖∑ i ∈ s, X i ω‖ ∂P ≤ √(∑ i ∈ s, ∫ ω, ‖X i ω‖ ^ 2 ∂P) := by
  rw [← TauCeti.integral_norm_sum_sq_of_pairwise_indepFun hX h0 h]
  exact (le_of_abs_le ((memLp_finsetSum s hX).norm.integrable_sq.abs_integral_le_sqrt_integral_sq
    prob_le_one))

/-- **Hoeffding's inequality in a Hilbert space.** For independent centered vectors with
`‖X i‖ ≤ C i` and `σ² = ∑ (C i)²`, `P(‖∑ X i‖ ≥ σ + t) ≤ exp (-t² / (2 σ²))` for `t ≥ 0`. -/
theorem iIndepFun.measureReal_add_le_norm_sum_le (h : iIndepFun X P)
    (hXm : ∀ i, AEMeasurable (X i) P) {C : ι → ℝ≥0} (hC : ∀ i, ∀ᵐ ω ∂P, ‖X i ω‖ ≤ C i)
    (h0 : ∀ i, ∫ ω, X i ω ∂P = 0) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | √(∑ i, (C i : ℝ) ^ 2) + t ≤ ‖∑ i, X i ω‖} ≤
      Real.exp (-t ^ 2 / (2 * ∑ i, (C i : ℝ) ^ 2)) := by
  have := h.isProbabilityMeasure
  have hX (i : ι) : MemLp (X i) 2 P := MemLp.of_bound (hXm i).aestronglyMeasurable (C i) (hC i)
  have hmean : ∫ ω, ‖∑ i, X i ω‖ ∂P ≤ √(∑ i, (C i : ℝ) ^ 2) := by
    refine (integral_norm_sum_le_sqrt_of_pairwise_indepFun (fun i _ j _ hij ↦ h.indepFun hij)
      (fun i _ ↦ hX i) fun i _ ↦ h0 i).trans (Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ ?_))
    refine (integral_mono_ae (hX i).norm.integrable_sq (integrable_const ((C i : ℝ) ^ 2))
      ((hC i).mono fun ω hω ↦ ?_)).trans_eq (by simp)
    exact pow_le_pow_left₀ (norm_nonneg _) hω 2
  have hsub := h.hasSubgaussianMGF_comp_sum hXm (m := 0) (C := C) (by simpa using hC)
    (F := fun x ↦ ‖x‖) (L := 1) lipschitzWith_one_norm
  refine (measureReal_mono fun ω hω ↦ ?_).trans ((hsub.measure_ge_le ht).trans_eq ?_)
  · simp only [Set.mem_ofPred_eq] at hω ⊢
    linarith
  · push_cast
    rw [one_pow, one_mul]

/-- **Hoeffding's inequality in a Hilbert space, large levels.** For independent centered vectors
with `‖X i‖ ≤ C i`, `P(‖∑ X i‖ ≥ t) ≤ exp (-t² / (8 ∑ (C i)²))` for `t ≥ 2 √(∑ (C i)²)`. -/
theorem iIndepFun.measureReal_le_norm_sum_le (h : iIndepFun X P)
    (hXm : ∀ i, AEMeasurable (X i) P) {C : ι → ℝ≥0} (hC : ∀ i, ∀ᵐ ω ∂P, ‖X i ω‖ ≤ C i)
    (h0 : ∀ i, ∫ ω, X i ω ∂P = 0) {t : ℝ} (ht : 2 * √(∑ i, (C i : ℝ) ^ 2) ≤ t) :
    P.real {ω | t ≤ ‖∑ i, X i ω‖} ≤ Real.exp (-t ^ 2 / (8 * ∑ i, (C i : ℝ) ^ 2)) := by
  set σ := √(∑ i, (C i : ℝ) ^ 2) with hσ
  have hσ0 : 0 ≤ σ := Real.sqrt_nonneg _
  have hs : 0 ≤ ∑ i, (C i : ℝ) ^ 2 := Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  have h1 := h.measureReal_add_le_norm_sum_le hXm hC h0 (t := t - σ) (by linarith)
  rw [← hσ, add_sub_cancel] at h1
  refine h1.trans (Real.exp_le_exp.2 ?_)
  rw [show -t ^ 2 / (8 * ∑ i, (C i : ℝ) ^ 2) = -(t / 2) ^ 2 / (2 * ∑ i, (C i : ℝ) ^ 2) by
    rw [← div_div_div_cancel_right₀ (c := (4 : ℝ)) (by norm_num)]; congr 1 <;> ring]
  refine div_le_div_of_nonneg_right (neg_le_neg (pow_le_pow_left₀ ?_ ?_ 2)) (by positivity) <;>
    linarith

/-- **Hoeffding's inequality in a Hilbert space, every level.** For independent centered vectors
with `‖X i‖ ≤ C i`, `P(‖∑ X i‖ ≥ t) ≤ 2 exp (-t² / (8 ∑ (C i)²))` for `t ≥ 0`. -/
theorem iIndepFun.measureReal_le_norm_sum_le_two_mul (h : iIndepFun X P)
    (hXm : ∀ i, AEMeasurable (X i) P) {C : ι → ℝ≥0} (hC : ∀ i, ∀ᵐ ω ∂P, ‖X i ω‖ ≤ C i)
    (h0 : ∀ i, ∫ ω, X i ω ∂P = 0) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | t ≤ ‖∑ i, X i ω‖} ≤ 2 * Real.exp (-t ^ 2 / (8 * ∑ i, (C i : ℝ) ^ 2)) := by
  have := h.isProbabilityMeasure
  rcases le_total (2 * √(∑ i, (C i : ℝ) ^ 2)) t with h2 | h2
  · exact (h.measureReal_le_norm_sum_le hXm hC h0 h2).trans
      (le_mul_of_one_le_left (Real.exp_pos _).le one_le_two)
  · have hs : 0 ≤ ∑ i, (C i : ℝ) ^ 2 := Finset.sum_nonneg fun i _ ↦ sq_nonneg _
    have h3 : t ^ 2 ≤ 4 * ∑ i, (C i : ℝ) ^ 2 := by
      refine (pow_le_pow_left₀ ht h2 2).trans_eq ?_
      rw [mul_pow, Real.sq_sqrt hs]
      norm_num
    have h4 : -(1 / 2) ≤ -t ^ 2 / (8 * ∑ i, (C i : ℝ) ^ 2) := by
      rcases hs.eq_or_lt with h5 | h5
      · simp [← h5]
      · rw [le_div_iff₀ (by positivity)]
        linarith
    have h6 := (Real.add_one_le_exp (-(1 / 2 : ℝ))).trans (Real.exp_le_exp.2 h4)
    linarith [measureReal_le_one (μ := P) (s := {ω | t ≤ ‖∑ i, X i ω‖})]

end Hilbert

/-- **The restriction to large levels is needed.** For one random sign and the level `t = 1`, the
bound `exp (-t² / (8 ∑ (C i)²))` of `iIndepFun.measureReal_le_norm_sum_le` fails: the sign satisfies
`|x| ≥ 1` almost surely. Here `t = √(∑ (C i)²)`. -/
theorem exists_exp_neg_lt_measureReal_le_norm :
    ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ (∀ᵐ x ∂μ, ‖x‖ ≤ 1) ∧ ∫ x, x ∂μ = 0 ∧
      Real.exp (-1 ^ 2 / (8 * 1 ^ 2)) < μ.real {x | 1 ≤ ‖x‖} := by
  have h : ∀ᵐ x ∂TauCeti.Probability.rademacherMeasure, ‖x‖ = 1 :=
    HasLaw.id.ae_norm_eq_one_of_rademacherMeasure
  refine ⟨TauCeti.Probability.rademacherMeasure, inferInstance, h.mono fun x hx ↦ hx.le, ?_, ?_⟩
  · simp
  · rw [measureReal_congr (Filter.eventuallyEqSet_univ.2 (h.mono fun x hx ↦ hx.ge)), probReal_univ,
      Real.exp_lt_one_iff]
    norm_num

end ProbabilityTheory
