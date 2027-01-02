/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Variance
public import TauCeti.Probability.Distributions.Uniform.Basic
import LeanMachineLearning.ForMathlib.Analysis.InnerProductSpace.BallSupremum
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Moment.SqrtCauchySchwarz
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.IntegrableISup
import LeanMachineLearning.ForMathlib.Probability.Concentration.ConvexLipschitz
import LeanMachineLearning.ForMathlib.Probability.Moments.IndependentSum.NormSumConcentration
import LeanMachineLearning.ForMathlib.Probability.Moments.SignSum.MarcinkiewiczFirstMoment
import LeanMachineLearning.ForMathlib.Probability.SquareRootVariance
import Mathlib.Probability.Independence.Integration
import TauCeti.Analysis.Real.Sqrt

/-!
# The Euclidean norm of a vector with independent coordinates

Let `X i` be independent. The variance of `(∑ i, ‖X i‖ ^ 2) ^ (1 / 2)` is at most the mean of
`max_i ‖X i‖ ^ 2`. So the mean is close to `(∑ i, 𝔼 ‖X i‖ ^ 2) ^ (1 / 2)`. For centered variables
in a Hilbert space, this bounds the norm in `L²` of a sum by its norm in `L¹` and the largest
summand.

## Main results

* `ProbabilityTheory.memLp_and_variance_sqrt_sum_sq_pi_le`,
  `ProbabilityTheory.iIndepFun.memLp_and_variance_sqrt_sum_norm_sq_le`: the variance.
* `ProbabilityTheory.iIndepFun.sqrt_sum_integral_sq_sub_le_integral_sqrt`: the mean.
* `ProbabilityTheory.iIndepFun.sqrt_sum_integral_norm_sq_le`: the first two moments of a sum.
* `ProbabilityTheory.iIndepFun.le_integral_norm_sum_of_integral_iSup_le`: a lower bound for the mean
  norm of a sum. The upper bound is `integral_norm_sum_le_sqrt_of_pairwise_indepFun`.
* `ProbabilityTheory.iIndepFun.integral_iSup_inner_sum_mem_Icc`: the mean supremum over a ball.
* `ProbabilityTheory.measureReal_le_sqrt_sum_sq_sub_integral_le`: the upper tail of the norm, for
  bounded coordinates.
* `ProbabilityTheory.integral_sqrt_sum_sq_pi_uniformMeasure_bounds`: uniform points of a cube.

## References

* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities*, Oxford University Press
  (2013), Exercises 11.20 and 13.19.
-/

open MeasureTheory

public section

namespace ProbabilityTheory

section Product

variable {ι : Type*} [Fintype ι] {α : ι → Type*} [∀ i, MeasurableSpace (α i)]
  {P : ∀ i, Measure (α i)} [∀ i, IsProbabilityMeasure (P i)] {g : ∀ i, α i → ℝ}

/-- **The variance of a square function** of independent variables is at most the mean of the
largest square. The proof removes one square at a time: for `q = ∑ i, a i ^ 2` the sum of the
squared decreases of `q` is `∑ i, a i ^ 4`, which is at most `q * max_i a i ^ 2`. -/
theorem memLp_and_variance_sqrt_sum_sq_pi_le (hgm : ∀ i, Measurable (g i))
    (hg : ∀ i, MemLp (g i) 2 (P i)) :
    MemLp (fun x ↦ √(∑ i, g i (x i) ^ 2)) 2 (Measure.pi P) ∧
      Var[fun x ↦ √(∑ i, g i (x i) ^ 2); Measure.pi P] ≤
        ∫ x, ⨆ i, g i (x i) ^ 2 ∂Measure.pi P := by
  classical
  have hm (i : ι) : Measurable fun x : ∀ i, α i ↦ g i (x i) ^ 2 :=
    ((hgm i).comp (measurable_pi_apply i)).pow_const 2
  refine memLp_and_variance_sqrt_pi_le_integral
    (g := fun i x ↦ ∑ j ∈ Finset.univ.erase i, g j (x j) ^ 2)
    (Finset.measurable_fun_sum _ fun i _ ↦ hm i)
    (ae_of_all _ fun x ↦ Finset.sum_nonneg fun i _ ↦ sq_nonneg _) (fun i x y ↦ ?_)
    (ae_of_all _ fun x i ↦ Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
      fun _ _ _ ↦ sq_nonneg _) ?_
    (ae_of_all _ fun x ↦ Real.iSup_nonneg fun i ↦ sq_nonneg _) (ae_of_all _ fun x ↦ ?_)
  · refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  · refine integrable_iSup_of_abs_le (fun i ↦ (hm i).aemeasurable)
      (integrable_finsetSum Finset.univ fun i _ ↦
        integrable_comp_eval (f := fun y ↦ g i y ^ 2) (hg i).integrable_sq)
      (ae_of_all _ fun x i ↦ ?_)
    rw [abs_of_nonneg (sq_nonneg _)]
    exact Finset.single_le_sum (f := fun i ↦ g i (x i) ^ 2) (fun _ _ ↦ sq_nonneg _)
      (Finset.mem_univ i)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), add_sub_cancel_right, sq (g i (x i) ^ 2)]
  exact mul_le_mul_of_nonneg_right (le_ciSup (f := fun i ↦ g i (x i) ^ 2)
    (Set.finite_range _).bddAbove i) (sq_nonneg _)

end Product

variable {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [Fintype ι]

section Blocks

variable {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)] [∀ i, MeasurableSpace (E i)]
  [∀ i, OpensMeasurableSpace (E i)] {X : ∀ i, Ω → E i}

/-- **The variance of the norm of a vector with independent blocks** is at most the mean of the
largest squared norm of a block. -/
theorem iIndepFun.memLp_and_variance_sqrt_sum_norm_sq_le (hind : iIndepFun X μ)
    (hX : ∀ i, MemLp (X i) 2 μ) (hXm : ∀ i, AEMeasurable (X i) μ) :
    MemLp (fun ω ↦ √(∑ i, ‖X i ω‖ ^ 2)) 2 μ ∧
      Var[fun ω ↦ √(∑ i, ‖X i ω‖ ^ 2); μ] ≤ ∫ ω, ⨆ i, ‖X i ω‖ ^ 2 ∂μ := by
  have := hind.isProbabilityMeasure
  have hN (i : ι) : AEMeasurable (fun ω ↦ ‖X i ω‖) μ := (hXm i).norm
  have hP (i : ι) := (Measure.isProbabilityMeasure_map_iff (hN i)).2 (inferInstanceAs
    (IsProbabilityMeasure μ))
  have hlaw : μ.map (fun ω i ↦ ‖X i ω‖) = Measure.pi fun i ↦ μ.map fun ω ↦ ‖X i ω‖ :=
    (iIndepFun_iff_map_fun_eq_pi_map hN).1 (hind.comp _ fun _ ↦ measurable_norm)
  have hNm := AEMeasurable.of_eval hN
  have h := memLp_and_variance_sqrt_sum_sq_pi_le (P := fun i ↦ μ.map fun ω ↦ ‖X i ω‖)
    (g := fun _ y ↦ y) (fun _ ↦ measurable_id) fun i ↦
      (memLp_map_measure_iff aestronglyMeasurable_id (hN i)).2 (hX i).norm
  have hs : Measurable fun y : ι → ℝ ↦ √(∑ i, y i ^ 2) :=
    (Finset.measurable_fun_sum _ fun i _ ↦ (measurable_pi_apply i).pow_const 2).sqrt
  rw [← hlaw, memLp_map_measure_iff hs.aestronglyMeasurable hNm,
    variance_map hs.aemeasurable hNm,
    integral_map hNm (Measurable.iSup fun i ↦ by fun_prop).aestronglyMeasurable] at h
  exact h

/-- **The mean norm of a vector with independent blocks** is at most the square root of
`m = ∑ i, 𝔼 ‖X i‖ ^ 2`, and the difference is at most the square root of `𝔼 max_i ‖X i‖ ^ 2`. -/
theorem iIndepFun.sqrt_sum_integral_sq_sub_le_integral_sqrt (hind : iIndepFun X μ)
    (hX : ∀ i, MemLp (X i) 2 μ) (hXm : ∀ i, AEMeasurable (X i) μ) :
    √(∑ i, ∫ ω, ‖X i ω‖ ^ 2 ∂μ) - √(∫ ω, ⨆ i, ‖X i ω‖ ^ 2 ∂μ) ≤ ∫ ω, √(∑ i, ‖X i ω‖ ^ 2) ∂μ ∧
      ∫ ω, √(∑ i, ‖X i ω‖ ^ 2) ∂μ ≤ √(∑ i, ∫ ω, ‖X i ω‖ ^ 2 ∂μ) := by
  have := hind.isProbabilityMeasure
  obtain ⟨hL, hvar⟩ := hind.memLp_and_variance_sqrt_sum_norm_sq_le hX hXm
  have hi (i : ι) : Integrable (fun ω ↦ ‖X i ω‖ ^ 2) μ := (hX i).norm.integrable_sq
  have h0 (ω : Ω) : 0 ≤ ∑ i, ‖X i ω‖ ^ 2 := Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  have hm : ∫ ω, ∑ i, ‖X i ω‖ ^ 2 ∂μ = ∑ i, ∫ ω, ‖X i ω‖ ^ 2 ∂μ :=
    integral_finsetSum _ fun i _ ↦ hi i
  rw [variance_eq_sub hL] at hvar
  simp only [Pi.pow_apply, Real.sq_sqrt (h0 _), hm] at hvar
  constructor
  · rw [sub_le_iff_le_add, ← Real.sqrt_sq (integral_nonneg fun ω ↦ Real.sqrt_nonneg _)]
    exact (Real.sqrt_le_sqrt (sub_le_iff_le_add'.1 hvar)).trans (Real.sqrt_add_le_add_sqrt _ _)
  · rw [← hm]
    exact integral_sqrt_le_sqrt_integral_of_integrable (integrable_finsetSum _ fun i _ ↦ hi i)
      (ae_of_all _ h0)

end Blocks

/-- **The second moment and the first moment of a sum** of independent centered variables `Y i` in a
Hilbert space: `(∑ i, 𝔼 ‖Y i‖ ^ 2) ^ (1 / 2)`, which is the norm of `∑ i, Y i` in `L²`, is at most
`2 √2 𝔼 ‖∑ i, Y i‖ + (𝔼 max_i ‖Y i‖ ^ 2) ^ (1 / 2)`. -/
theorem iIndepFun.sqrt_sum_integral_norm_sq_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [MeasurableSpace H] [BorelSpace H] [MeasurableAdd₂ H]
    {Y : ι → Ω → H} (hind : iIndepFun Y μ) (hY : ∀ i, MemLp (Y i) 2 μ)
    (h0 : ∀ i, ∫ ω, Y i ω ∂μ = 0) :
    √(∑ i, ∫ ω, ‖Y i ω‖ ^ 2 ∂μ) ≤
      2 * √2 * ∫ ω, ‖∑ i, Y i ω‖ ∂μ + √(∫ ω, ⨆ i, ‖Y i ω‖ ^ 2 ∂μ) := by
  have := hind.isProbabilityMeasure
  have h1 := (hind.sqrt_sum_integral_sq_sub_le_integral_sqrt hY
    fun i ↦ (hY i).aestronglyMeasurable.aemeasurable).1
  have h2 := integral_norm_toLp_two_le_of_iIndepFun hind (fun i ↦ (hY i).integrable one_le_two) h0
  simp only [PiLp.norm_eq_of_L2] at h2
  linarith

/-- **The mean norm of a sum, lower bound.** Let `Y i` be independent, centered and square
integrable in a Hilbert space, and let `V = ∑ i, 𝔼 ‖Y i‖ ^ 2`. If `𝔼 max_i ‖Y i‖ ^ 2 ≤ V / K ^ 2`
with `K > 0`, then `𝔼 ‖∑ i, Y i‖` is at least `(1 - 1 / K) * √V / (2 * √2)`. -/
theorem iIndepFun.le_integral_norm_sum_of_integral_iSup_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [MeasurableSpace H] [BorelSpace H] [MeasurableAdd₂ H]
    {Y : ι → Ω → H} (hind : iIndepFun Y μ) (hY : ∀ i, MemLp (Y i) 2 μ)
    (h0 : ∀ i, ∫ ω, Y i ω ∂μ = 0) {K : ℝ} (hK : 0 < K)
    (hmax : ∫ ω, ⨆ i, ‖Y i ω‖ ^ 2 ∂μ ≤ (∑ i, ∫ ω, ‖Y i ω‖ ^ 2 ∂μ) / K ^ 2) :
    (1 - 1 / K) * √(∑ i, ∫ ω, ‖Y i ω‖ ^ 2 ∂μ) / (2 * √2) ≤ ∫ ω, ‖∑ i, Y i ω‖ ∂μ := by
  have h1 := hind.sqrt_sum_integral_norm_sq_le hY h0
  have h2 := Real.sqrt_le_sqrt hmax
  rw [Real.sqrt_div' _ (sq_nonneg K), Real.sqrt_sq hK.le] at h2
  rw [div_le_iff₀' (by positivity), sub_mul, one_mul, one_div_mul_eq_div]
  linarith

open scoped RealInnerProductSpace in
/-- **The mean supremum over a ball of a Hilbert space, two-sided bounds** (Boucheron, Lugosi and
Massart, Exercise 13.19, with a corrected lower bound). Let `Y i` be independent, centered and
square integrable, and let `V = ∑ i, 𝔼 ‖Y i‖ ^ 2`. For `0 ≤ R`, the mean of the supremum of
`⟪a, ∑ i, Y i⟫` over `‖a‖ ≤ R` is at most `R * √V`. If `𝔼 max_i ‖Y i‖ ^ 2 ≤ V / K ^ 2` with `K > 0`,
then it is at least `R * ((1 - 1 / K) * √V / (2 * √2))`. -/
theorem iIndepFun.integral_iSup_inner_sum_mem_Icc {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [MeasurableSpace H] [BorelSpace H] [MeasurableAdd₂ H]
    {Y : ι → Ω → H} (hind : iIndepFun Y μ) (hY : ∀ i, MemLp (Y i) 2 μ)
    (h0 : ∀ i, ∫ ω, Y i ω ∂μ = 0) {R K : ℝ} (hR : 0 ≤ R) (hK : 0 < K)
    (hmax : ∫ ω, ⨆ i, ‖Y i ω‖ ^ 2 ∂μ ≤ (∑ i, ∫ ω, ‖Y i ω‖ ^ 2 ∂μ) / K ^ 2) :
    ∫ ω, ⨆ a : {a : H // ‖a‖ ≤ R}, ⟪a.val, ∑ i, Y i ω⟫ ∂μ ∈
      Set.Icc (R * ((1 - 1 / K) * √(∑ i, ∫ ω, ‖Y i ω‖ ^ 2 ∂μ) / (2 * √2)))
        (R * √(∑ i, ∫ ω, ‖Y i ω‖ ^ 2 ∂μ)) := by
  have := hind.isProbabilityMeasure
  simp only [iSup_real_inner_eq_mul_norm hR, integral_const_mul]
  exact ⟨mul_le_mul_of_nonneg_left (hind.le_integral_norm_sum_of_integral_iSup_le hY h0 hK hmax) hR,
    mul_le_mul_of_nonneg_left (integral_norm_sum_le_sqrt_of_pairwise_indepFun
      (fun _ _ _ _ hij ↦ hind.indepFun hij) (fun i _ ↦ hY i) fun i _ ↦ h0 i) hR⟩

/-- **The upper tail of the Euclidean norm** of a vector with independent coordinates in `[-b, b]`
(Boucheron, Lugosi and Massart, Exercise 11.20). -/
theorem measureReal_le_sqrt_sum_sq_sub_integral_le {P : ι → Measure ℝ} {b : ℝ}
    [∀ i, IsProbabilityMeasure (P i)] (hb : 0 ≤ b) (hP : ∀ i, ∀ᵐ x ∂P i, |x| ≤ b) {s : ℝ}
    (hs : 0 ≤ s) :
    (Measure.pi P).real {x | s ≤ √(∑ i, x i ^ 2) - ∫ y, √(∑ i, y i ^ 2) ∂Measure.pi P} ≤
      Real.exp (-s ^ 2 / (8 * b ^ 2)) := by
  have h := ConvexOn.hasSubgaussianMGF_sub_integral_pi_of_lipschitzWith (P := P)
    (a := fun _ ↦ -b) (b := fun _ ↦ b) (w := Real.toNNReal (2 * b))
    (fun i ↦ (hP i).mono fun x hx ↦ abs_le.1 hx)
    (fun _ ↦ by rw [Real.coe_toNNReal _ (by positivity), sub_neg_eq_add, two_mul])
    (convexOn_norm convex_univ) (lipschitzWith_one_norm (E := EuclideanSpace ℝ ι))
  have h1 := h.measure_ge_le hs
  simp only [EuclideanSpace.norm_eq, Real.norm_eq_abs, sq_abs] at h1
  refine h1.trans_eq (congrArg _ ?_)
  rw [NNReal.coe_pow, NNReal.coe_mul, Real.coe_toNNReal _ (by positivity)]
  simp only [NNReal.coe_one, mul_one]
  ring

/-- **The norm of a uniform point of the cube `[-1, 1]ⁿ`** (Boucheron, Lugosi and Massart,
Exercise 11.20). -/
theorem integral_sqrt_sum_sq_pi_uniformMeasure_bounds :
    √(Fintype.card ι / 3) - 1 ≤
        ∫ x, √(∑ i, x i ^ 2) ∂(Measure.pi fun _ : ι ↦ TauCeti.Probability.uniformMeasure (-1) 1) ∧
      ∫ x, √(∑ i, x i ^ 2) ∂(Measure.pi fun _ : ι ↦ TauCeti.Probability.uniformMeasure (-1) 1) ≤
        √(Fintype.card ι / 3) := by
  have hU : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure (-1) 1) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by norm_num)
  have h2 : ∫ x, x ^ 2 ∂TauCeti.Probability.uniformMeasure (-1) 1 = 1 / 3 := by
    rw [TauCeti.Probability.integral_uniformMeasure (by norm_num), integral_pow]
    norm_num
  have hb : ∀ᵐ x ∂TauCeti.Probability.uniformMeasure (-1) 1, ‖x‖ ≤ 1 :=
    TauCeti.Probability.ae_mem_Ioc_uniformMeasure.mono fun x hx ↦ abs_le.2 ⟨hx.1.le, hx.2⟩
  have hb' (i : ι) := (measurePreserving_eval (fun _ : ι ↦
    TauCeti.Probability.uniformMeasure (-1) 1) i).quasiMeasurePreserving.ae hb
  have h := (iIndepFun_pi (μ := fun _ : ι ↦ TauCeti.Probability.uniformMeasure (-1) 1)
    (X := fun _ (x : ℝ) ↦ x) fun _ ↦ aemeasurable_id).sqrt_sum_integral_sq_sub_le_integral_sqrt
      (fun i ↦ .of_bound (measurable_pi_apply i).aestronglyMeasurable 1 (hb' i))
      fun i ↦ (measurable_pi_apply i).aemeasurable
  have hM : √(∫ x : ι → ℝ, ⨆ i, ‖x i‖ ^ 2
      ∂(Measure.pi fun _ : ι ↦ TauCeti.Probability.uniformMeasure (-1) 1)) ≤ 1 := by
    refine Real.sqrt_le_one.2 ((integral_mono_of_nonneg
      (ae_of_all _ fun x ↦ Real.iSup_nonneg fun i ↦ sq_nonneg _) (integrable_const 1)
      ((ae_all_iff.2 hb').mono fun x hx ↦ ?_)).trans_eq (by simp))
    exact Real.iSup_le (fun i ↦ pow_le_one₀ (norm_nonneg _) (hx i)) zero_le_one
  have h3 (i : ι) : ∫ x : ι → ℝ, x i ^ 2
      ∂(Measure.pi fun _ : ι ↦ TauCeti.Probability.uniformMeasure (-1) 1) = 1 / 3 :=
    (integral_comp_eval (μ := fun _ : ι ↦ TauCeti.Probability.uniformMeasure (-1) 1) (i := i)
      (f := fun x ↦ x ^ 2) (by fun_prop)).trans h2
  simp only [Real.norm_eq_abs, sq_abs, h3, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_one_div] at h hM
  exact ⟨by linarith [h.1], h.2⟩

end ProbabilityTheory
