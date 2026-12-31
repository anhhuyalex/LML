/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Probability.Moments.SubGaussian
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.UnionBound
import LeanMachineLearning.ForMathlib.Probability.Moments.SubGaussian.Square
import TauCeti.MeasureTheory.Measure.Typeclasses.Probability
import TauCeti.Probability.Independence.Matrix
import TauCeti.Probability.Moments.SubGaussian.Basic
import TauCeti.Probability.Moments.SubGaussian.LinearForms

/-!
# Random projections with independent isotropic sub-Gaussian rows

Let `X i`, `i ∈ κ`, be independent random vectors in a real inner product space `E`. Suppose that
for every unit vector `x` the variable `⟪X i, x⟫` is sub-Gaussian with parameter `c` and has second
moment `1`. The linear map `x ↦ (⟪X i, x⟫)ᵢ / √d`, with `d = |κ|`, then nearly preserves squared
lengths, and the distances in a set of `n` points if `d ≥ 72 c² ε⁻² log (n / √δ)`. The space may
have infinite dimension, and the coordinates of one row may be dependent.

## Main results

* `ProbabilityTheory.measureReal_abs_average_inner_sq_sub_one_ge_le`: one unit vector.
* `ProbabilityTheory.one_sub_le_measureReal_forall_abs_average_inner_sq_sub_le`: the
  **Johnson–Lindenstrauss lemma** for a finite family of points.
* `ProbabilityTheory.one_sub_le_measureReal_forall_abs_average_mulVec_sq_sub_le`: its case of a
  matrix with independent sub-Gaussian entries.

## References

* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities*, Oxford University Press
  (2013), Theorem 2.13, with the constant `100` and independent identically distributed entries.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace NNReal

namespace ProbabilityTheory

variable {Ω κ ι E : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [Fintype κ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [OpensMeasurableSpace E]
  {X : κ → Ω → E} {c : ℝ≥0}

/-- **A random projection nearly preserves the length of a unit vector.** For independent rows
`X i`, `i ∈ κ`, such that `⟪X i, x⟫` is sub-Gaussian with parameter `c` and has second moment `1`,
and for `0 ≤ ε ≤ 1`, the mean of `⟪X i, x⟫ ^ 2` over the rows differs from `1` by at least `ε` with
probability at most `2 exp (-|κ| ε² / (36 c²))`. -/
theorem measureReal_abs_average_inner_sq_sub_one_ge_le (hX : iIndepFun X μ) {x : E}
    (hsub : ∀ i, HasSubgaussianMGF (fun ω ↦ ⟪X i ω, x⟫) c μ)
    (hiso : ∀ i, ∫ ω, ⟪X i ω, x⟫ ^ 2 ∂μ = 1) {ε : ℝ} (hε : 0 ≤ ε) (hε1 : ε ≤ 1) :
    μ.real {ω | ε ≤ |(Fintype.card κ : ℝ)⁻¹ * ∑ i, ⟪X i ω, x⟫ ^ 2 - 1|} ≤
      2 * Real.exp (-(Fintype.card κ * ε ^ 2 / (36 * c ^ 2))) := by
  have := hX.isProbabilityMeasure
  rcases isEmpty_or_nonempty κ with hκ | ⟨⟨i₀⟩⟩
  · simpa using (measureReal_le_one (μ := μ)).trans one_le_two
  have hd : (0 : ℝ) < Fintype.card κ := by
    exact_mod_cast Fintype.card_pos_iff.2 ⟨i₀⟩
  have hc : (1 : ℝ) ≤ c := (hiso i₀).symm.trans_le (hsub i₀).integral_sq_le
  have hind : iIndepFun (fun i ω ↦ ⟪X i ω, x⟫) μ :=
    hX.comp (fun _ y ↦ ⟪y, x⟫) fun _ ↦ (continuous_id.inner continuous_const).measurable
  have key := HasSubgaussianMGF.measureReal_abs_sum_sq_sub_integral_ge_le_exp hind
    (J := Finset.univ) (fun i _ ↦ hsub i) (fun _ _ ↦ le_rfl) (mul_nonneg hd.le hε)
  simp only [hiso, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_one] at key
  have hset (ω : Ω) : ε ≤ |(Fintype.card κ : ℝ)⁻¹ * ∑ i, ⟪X i ω, x⟫ ^ 2 - 1| ↔
      Fintype.card κ * ε ≤ |∑ i, ⟪X i ω, x⟫ ^ 2 - Fintype.card κ| := by
    have h : ∑ i, ⟪X i ω, x⟫ ^ 2 - Fintype.card κ =
        Fintype.card κ * ((Fintype.card κ : ℝ)⁻¹ * ∑ i, ⟪X i ω, x⟫ ^ 2 - 1) := by
      rw [mul_sub, mul_inv_cancel_left₀ hd.ne', mul_one]
    rw [h, abs_mul, abs_of_pos hd, mul_le_mul_iff_right₀ hd]
  simp only [hset]
  refine key.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg ?_)) zero_le_two)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h1 : ε ≤ c := hε1.trans hc
  nlinarith [mul_nonneg (mul_nonneg (sq_nonneg (Fintype.card κ * ε)) (c.coe_nonneg))
    (sub_nonneg.2 h1)]

/-- The squared length of the projection of `x` is off by more than `ε ‖x‖ ^ 2` with the probability
of `measureReal_abs_average_inner_sq_sub_one_ge_le`. -/
private theorem measureReal_lt_abs_average_inner_sq_sub_le (hX : iIndepFun X μ)
    (hsub : ∀ i x, ‖x‖ = 1 → HasSubgaussianMGF (fun ω ↦ ⟪X i ω, x⟫) c μ)
    (hiso : ∀ i x, ‖x‖ = 1 → ∫ ω, ⟪X i ω, x⟫ ^ 2 ∂μ = 1) {ε : ℝ} (hε : 0 ≤ ε) (hε1 : ε ≤ 1)
    (x : E) :
    μ.real {ω | ε * ‖x‖ ^ 2 < |(Fintype.card κ : ℝ)⁻¹ * ∑ i, ⟪X i ω, x⟫ ^ 2 - ‖x‖ ^ 2|} ≤
      2 * Real.exp (-(Fintype.card κ * ε ^ 2 / (36 * c ^ 2))) := by
  have := hX.isProbabilityMeasure
  rcases eq_or_ne x 0 with rfl | hx
  · simp [Real.exp_nonneg]
  have hx0 : 0 < ‖x‖ := norm_pos_iff.2 hx
  have hu : ‖(‖x‖⁻¹ • x : E)‖ = 1 := norm_smul_inv_norm hx
  refine (measureReal_mono (Set.ofPred_subset_ofPred.2 fun ω hω ↦ ?_)).trans
    (measureReal_abs_average_inner_sq_sub_one_ge_le hX (fun i ↦ hsub i _ hu)
      (fun i ↦ hiso i _ hu) hε hε1)
  have h1 : (Fintype.card κ : ℝ)⁻¹ * ∑ i, ⟪X i ω, x⟫ ^ 2 - ‖x‖ ^ 2 =
      ((Fintype.card κ : ℝ)⁻¹ * ∑ i, ⟪X i ω, ‖x‖⁻¹ • x⟫ ^ 2 - 1) * ‖x‖ ^ 2 := by
    simp only [inner_smul_right, mul_pow, ← Finset.mul_sum]
    field_simp
  rw [h1, abs_mul, abs_of_pos (pow_pos hx0 2)] at hω
  exact (lt_of_mul_lt_mul_right hω (sq_nonneg _)).le

/-- **The Johnson–Lindenstrauss lemma for independent isotropic sub-Gaussian rows** (Boucheron,
Lugosi and Massart, Theorem 2.13). Let `X i`, `i ∈ κ`, be independent random vectors such that
`⟪X i, x⟫` is sub-Gaussian with parameter `c` and has second moment `1` for every unit vector `x`.
Let `y j`, `j ∈ ι`, be points, `0 < ε ≤ 1` and `|κ| ≥ 72 c² ε⁻² log (|ι| / √δ)`. With probability at
least `1 - δ` the map `x ↦ (⟪X i, x⟫)ᵢ / √|κ|` changes all squared distances of the points by a
factor between `1 - ε` and `1 + ε`. -/
theorem one_sub_le_measureReal_forall_abs_average_inner_sq_sub_le [Fintype ι]
    (hX : iIndepFun X μ) (hc : c ≠ 0)
    (hsub : ∀ i x, ‖x‖ = 1 → HasSubgaussianMGF (fun ω ↦ ⟪X i ω, x⟫) c μ)
    (hiso : ∀ i x, ‖x‖ = 1 → ∫ ω, ⟪X i ω, x⟫ ^ 2 ∂μ = 1) (y : ι → E) {ε δ : ℝ} (hε : 0 < ε)
    (hε1 : ε ≤ 1) (hδ : 0 < δ)
    (hd : 72 * c ^ 2 / ε ^ 2 * Real.log (Fintype.card ι / √δ) ≤ Fintype.card κ) :
    1 - δ ≤ μ.real {ω | ∀ j k, |(Fintype.card κ : ℝ)⁻¹ * ∑ i, ⟪X i ω, y j - y k⟫ ^ 2 -
      ‖y j - y k‖ ^ 2| ≤ ε * ‖y j - y k‖ ^ 2} := by
  have := hX.isProbabilityMeasure
  have hc0 : (0 : ℝ) < c := by positivity
  set G := {ω | ∀ j k, |(Fintype.card κ : ℝ)⁻¹ * ∑ i, ⟪X i ω, y j - y k⟫ ^ 2 -
    ‖y j - y k‖ ^ 2| ≤ ε * ‖y j - y k‖ ^ 2}
  let t (j k : ι) : Set Ω := {ω | ε * ‖y j - y k‖ ^ 2 <
    |(Fintype.card κ : ℝ)⁻¹ * ∑ i, ⟪X i ω, y j - y k⟫ ^ 2 - ‖y j - y k‖ ^ 2|}
  have hG : Gᶜ = {ω | ∃ j k, ω ∈ t j k} := by
    ext ω
    simp [G, t]
  have hbad : μ.real Gᶜ ≤ (Fintype.card ι).choose 2 *
      (2 * Real.exp (-(Fintype.card κ * ε ^ 2 / (36 * c ^ 2)))) := by
    rw [hG]
    refine measureReal_exists_exists_le_choose_two_mul (fun j k ω hω ↦ ?_) (fun j ↦ by simp [t])
      fun j k ↦ measureReal_lt_abs_average_inner_sq_sub_le hX hsub hiso hε.le hε1 _
    simpa only [t, Set.mem_ofPred_eq, ← neg_sub (y k) (y j), inner_neg_right, neg_sq, norm_neg]
      using hω
  suffices h : (Fintype.card ι).choose 2 *
      (2 * Real.exp (-(Fintype.card κ * ε ^ 2 / (36 * c ^ 2)))) ≤ δ by
    linarith [Measure.one_sub_measureReal_compl_le μ G]
  rcases Nat.eq_zero_or_pos (Fintype.card ι) with h0 | hn
  · simpa [h0] using hδ.le
  have hn' : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 hn
  have hexp : Real.exp (-(Fintype.card κ * ε ^ 2 / (36 * c ^ 2))) ≤
      δ / (Fintype.card ι : ℝ) ^ 2 := by
    rw [← Real.le_log_iff_exp_le (by positivity), Real.log_div hδ.ne' (by positivity),
      Real.log_pow]
    rw [Real.log_div hn'.ne' (by positivity), Real.log_sqrt hδ.le, div_mul_eq_mul_div,
      div_le_iff₀ (by positivity)] at hd
    rw [neg_le, le_div_iff₀ (by positivity)]
    push_cast
    linarith
  calc ((Fintype.card ι).choose 2 : ℝ) * (2 * Real.exp (-(Fintype.card κ * ε ^ 2 / (36 * c ^ 2))))
      ≤ (Fintype.card ι : ℝ) ^ 2 / 2 * (2 * (δ / (Fintype.card ι : ℝ) ^ 2)) := by
        gcongr
        exact_mod_cast Nat.choose_le_pow_div 2 (Fintype.card ι)
    _ = δ := by field_simp

/-- The inner product in a Euclidean space as a dot product. -/
theorem inner_toLp_eq_dotProduct {n : Type*} [Fintype n] (v : n → ℝ) (x : EuclideanSpace ℝ n) :
    ⟪(WithLp.toLp 2 v : EuclideanSpace ℝ n), x⟫ = v ⬝ᵥ x := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]

omit [Fintype κ] in
/-- **The rows of a matrix with independent sub-Gaussian entries** of second moment `1` are
independent and isotropic, and their linear forms are sub-Gaussian with the parameter of the
entries. -/
theorem isotropic_rows_of_iIndepFun_entries {n : Type*} [Fintype n] {A : Ω → Matrix κ n ℝ}
    (hA : iIndepFun (fun ij : κ × n ↦ fun ω ↦ A ω ij.1 ij.2) μ)
    (hsub : ∀ i j, HasSubgaussianMGF (fun ω ↦ A ω i j) c μ)
    (hvar : ∀ i j, ∫ ω, A ω i j ^ 2 ∂μ = 1) :
    iIndepFun (fun i ω ↦ (WithLp.toLp 2 (A ω i) : EuclideanSpace ℝ n)) μ ∧
      (∀ i (x : EuclideanSpace ℝ n), ‖x‖ = 1 →
        HasSubgaussianMGF (fun ω ↦ ⟪(WithLp.toLp 2 (A ω i) : EuclideanSpace ℝ n), x⟫) c μ) ∧
      ∀ i (x : EuclideanSpace ℝ n), ‖x‖ = 1 →
        ∫ ω, ⟪(WithLp.toLp 2 (A ω i) : EuclideanSpace ℝ n), x⟫ ^ 2 ∂μ = 1 := by
  have := hA.isProbabilityMeasure
  have hrows : iIndepFun (fun i ω ↦ A ω i) μ := by
    simpa only [Matrix.row_def] using hA.matrix_row fun i j ↦ (hsub i j).aemeasurable
  simp only [inner_toLp_eq_dotProduct]
  refine ⟨hrows.comp (fun _ ↦ WithLp.toLp 2) fun _ ↦ by fun_prop,
    fun i x hx ↦ hA.hasSubgaussianMGF_matrix_dotProduct i (hsub i) hx, fun i x hx ↦ ?_⟩
  rw [hA.integral_matrix_dotProduct_sq i (fun j ↦ (hsub i j).memLp 2)
    (fun j ↦ (hsub i j).integral_eq_zero)]
  simp only [hvar, mul_one, ← EuclideanSpace.real_norm_sq_eq, hx, one_pow]

/-- **The Johnson–Lindenstrauss lemma for a matrix with independent sub-Gaussian entries**
(Boucheron, Lugosi and Massart, Theorem 2.13). The entries of the matrix `A` have second moment `1`
and are sub-Gaussian with parameter `c`; they need not have the same law. -/
theorem one_sub_le_measureReal_forall_abs_average_mulVec_sq_sub_le {n : Type*} [Fintype n]
    [Fintype ι] {A : Ω → Matrix κ n ℝ}
    (hA : iIndepFun (fun ij : κ × n ↦ fun ω ↦ A ω ij.1 ij.2) μ) (hc : c ≠ 0)
    (hsub : ∀ i j, HasSubgaussianMGF (fun ω ↦ A ω i j) c μ) (hvar : ∀ i j, ∫ ω, A ω i j ^ 2 ∂μ = 1)
    (y : ι → EuclideanSpace ℝ n) {ε δ : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hδ : 0 < δ)
    (hd : 72 * c ^ 2 / ε ^ 2 * Real.log (Fintype.card ι / √δ) ≤ Fintype.card κ) :
    1 - δ ≤ μ.real {ω | ∀ j k, |(Fintype.card κ : ℝ)⁻¹ * ∑ i, (A ω i ⬝ᵥ (y j - y k)) ^ 2 -
      ‖y j - y k‖ ^ 2| ≤ ε * ‖y j - y k‖ ^ 2} := by
  obtain ⟨h1, h2, h3⟩ := isotropic_rows_of_iIndepFun_entries hA hsub hvar
  simpa only [inner_toLp_eq_dotProduct, WithLp.ofLp_sub] using
    one_sub_le_measureReal_forall_abs_average_inner_sq_sub_le h1 hc h2 h3 y hε hε1 hδ hd

end ProbabilityTheory
