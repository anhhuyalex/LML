/-
Copyright (c) 2026 Anh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anh Nguyen
-/
module

public import LeanMachineLearning.ForMathlib.LinearAlgebra.Matrix.Householder
public import LeanMachineLearning.ForMathlib.LinearAlgebra.Matrix.RidgeResolvent
public import LeanMachineLearning.ForMathlib.Probability.Moments.IndependentSum.QuadraticFormVariance
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.StandardVector.InnerPowMoments

/-!
# Quadratic forms of orthogonally invariant random matrices

A random matrix `A` is *orthogonally invariant* if `Q A Qᵀ` has the same law as `A` for every
orthogonal `Q`. Its quadratic form at a fixed vector `x` then behaves like the one at a random
direction, hence concentrates around `|x|² tr A / n`. No Haar measure is needed: a reflection moves
`x` to an independent Gaussian direction, and Fubini reduces the statement to Gaussian quadratic
forms.

## Main results

* `ProbabilityTheory.measure_le_abs_quadForm_div_sub_trace_pi`: a contraction at a Gaussian direction.
* `ProbabilityTheory.measureReal_le_abs_quadForm_sub_trace`: Chebyshev for a Gaussian quadratic
  form.
* `ProbabilityTheory.measure_le_abs_quadForm_div_sub_trace_of_orthogonalInvariant`: an
  orthogonally invariant random contraction at a fixed vector.
-/

public section

open MeasureTheory Matrix
open scoped ENNReal
open scoped Matrix.Norms.L2Operator

namespace ProbabilityTheory

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

local notation "γ" => Measure.pi fun _ : ι => gaussianReal 0 1

omit [DecidableEq ι] in
/-- Chebyshev's inequality for a Gaussian quadratic form around its mean. -/
theorem measureReal_le_abs_quadForm_sub_trace (C : Matrix ι ι ℝ) {δ : ℝ} (hδ : 0 < δ) :
    (γ).real {g | δ ≤ |g ⬝ᵥ (C *ᵥ g) - C.trace|} ≤ 2 * (∑ i, ∑ j, C i j ^ 2) / δ ^ 2 := by
  classical
  have h4 (i : ι) : MemLp (fun y => y) 4 (gaussianReal 0 1) := memLp_id_gaussianReal 4
  have e (g : ι → ℝ) : g ⬝ᵥ (C *ᵥ g) - C.trace =
      ∑ p : ι × ι, C p.1 p.2 * (g p.1 * g p.2 - if p.1 = p.2 then 1 else 0) := by
    simp only [Fintype.sum_prod_type, dotProduct, mulVec, mul_sub, Finset.sum_sub_distrib,
      Finset.mul_sum, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
      trace, diag_apply]
    congr 1
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hbound := integral_sq_quadForm_sub_trace_le_pi (ν := fun _ : ι => gaussianReal 0 1)
    (fun _ => integral_id_gaussianReal)
    (fun _ => by
      have h := variance_id_gaussianReal (μ := 0) (v := 1)
      rw [variance_of_integral_eq_zero aemeasurable_id integral_id_gaussianReal] at h
      simpa using h) h4 le_rfl
    (fun _ => by rw [integral_pow_four_gaussianReal_zero_one, add_zero]) C
  rw [add_zero] at hbound
  have hmem : MemLp (fun g : ι → ℝ => g ⬝ᵥ (C *ᵥ g) - C.trace) 2 γ := by
    have hco (i : ι) : MemLp (fun g : ι → ℝ => g i) 4 γ :=
      (h4 i).comp_measurePreserving (measurePreserving_eval (fun _ : ι => gaussianReal 0 1) i)
    refine MemLp.sub ?_ (memLp_const _)
    refine memLp_finsetSum _ fun i _ => ?_
    simp only [mulVec, dotProduct, Finset.mul_sum]
    refine memLp_finsetSum _ fun j _ => ?_
    have h22 : (4 : ℝ≥0∞)⁻¹ + 4⁻¹ = 2⁻¹ := by
      rw [← two_mul, show (4 : ℝ≥0∞) = 2 * 2 by norm_num,
        ENNReal.mul_inv (.inl two_ne_zero) (.inl ENNReal.ofNat_ne_top)]
      exact ENNReal.mul_inv_cancel_left two_ne_zero ENNReal.ofNat_ne_top
    have h := (hco j).mul (hco i) (r := 2) (hpqr := ⟨h22⟩)
    refine MemLp.ae_eq (.of_forall fun g => ?_) (h.const_mul (C i j))
    simp only [Pi.mul_apply]
    ring
  have hcheb := mul_meas_ge_le_integral_of_nonneg (μ := γ)
    (.of_forall fun g => sq_nonneg (g ⬝ᵥ (C *ᵥ g) - C.trace)) hmem.integrable_sq (δ ^ 2)
  have hset : {g : ι → ℝ | δ ≤ |g ⬝ᵥ (C *ᵥ g) - C.trace|} =
      {g | δ ^ 2 ≤ (g ⬝ᵥ (C *ᵥ g) - C.trace) ^ 2} := by
    ext g
    exact (by rw [sq_le_sq, abs_of_pos hδ] :
      δ ^ 2 ≤ (g ⬝ᵥ (C *ᵥ g) - C.trace) ^ 2 ↔ δ ≤ |g ⬝ᵥ (C *ᵥ g) - C.trace|).symm
  rw [hset, le_div_iff₀' (pow_pos hδ 2)]
  refine hcheb.trans ?_
  simp only [e]
  exact hbound

/-- Centring a contraction by its normalised trace gives a traceless matrix whose squared Frobenius
norm is at most the dimension. -/
private lemma trace_eq_zero_and_sum_sq_le_of_centered [Nonempty ι] {A : Matrix ι ι ℝ}
    (hA : ‖A‖ ≤ 1) :
    (A - (A.trace / Fintype.card ι) • (1 : Matrix ι ι ℝ)).trace = 0 ∧
      ∑ i, ∑ j, (A - (A.trace / Fintype.card ι) • (1 : Matrix ι ι ℝ)) i j ^ 2 ≤
        Fintype.card ι := by
  have hn : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 Fintype.card_pos
  set n : ℝ := (Fintype.card ι : ℝ) with hndef
  set t := A.trace / n with ht
  set B := A - t • (1 : Matrix ι ι ℝ) with hB
  have htn : t * n = A.trace := by rw [ht, div_mul_cancel₀ _ hn.ne']
  refine ⟨?_, ?_⟩
  · simp only [hB, trace_sub, trace_smul, trace_one, smul_eq_mul, ← hndef, htn, sub_self]
  have hA2 : ∑ i, ∑ j, A i j ^ 2 ≤ n := by
    refine (sum_sq_apply_le_card_mul_sq_norm A).trans ?_
    exact mul_le_of_le_one_right hn.le (pow_le_one₀ (norm_nonneg _) hA)
  have h1 (i j : ι) : B i j ^ 2 = A i j ^ 2 - if i = j then 2 * t * A i i - t ^ 2 else 0 := by
    simp only [hB, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    split_ifs with h
    · subst h
      ring
    · ring
  have e : ∑ i, ∑ j, B i j ^ 2 = (∑ i, ∑ j, A i j ^ 2) - t ^ 2 * n := by
    simp only [h1, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [← Finset.mul_sum, Finset.sum_const, Finset.card_univ]
    rw [nsmul_eq_mul, ← hndef]
    change _ - (2 * t * A.trace - n * t ^ 2) = _
    rw [← htn]
    ring
  rw [e]
  exact (sub_le_self _ (mul_nonneg (sq_nonneg t) hn.le)).trans hA2

/-- **A contraction at a Gaussian direction**: `gᵀ A g / |g|²` is close to the
normalised trace of `A`. -/
theorem measure_le_abs_quadForm_div_sub_trace_pi [Nonempty ι] {A : Matrix ι ι ℝ} (hA : ‖A‖ ≤ 1)
    {ε : ℝ} (hε : 0 < ε) :
    (γ).real {g | ε ≤ |g ⬝ᵥ (A *ᵥ g) / (g ⬝ᵥ g) - A.trace / Fintype.card ι|} ≤
      (8 / ε ^ 2 + 8) / Fintype.card ι := by
  have hn : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 Fintype.card_pos
  set n : ℝ := (Fintype.card ι : ℝ) with hndef
  set t := A.trace / n with ht
  set B := A - t • (1 : Matrix ι ι ℝ) with hB
  obtain ⟨htr, hsq⟩ := trace_eq_zero_and_sum_sq_le_of_centered hA
  rw [← hndef, ← ht, ← hB] at htr hsq
  have h1 := measureReal_le_abs_quadForm_sub_trace B (div_pos (mul_pos hε hn) two_pos)
  have h2 := measureReal_le_abs_quadForm_sub_trace (1 : Matrix ι ι ℝ) (half_pos hn)
  simp only [htr, sub_zero] at h1
  simp only [one_mulVec, trace_one, ← hndef] at h2
  have hone : ∑ i : ι, ∑ j : ι, (1 : Matrix ι ι ℝ) i j ^ 2 = n := by
    simp [Matrix.one_apply, ite_pow, hndef]
  rw [hone] at h2
  have hsub : {g : ι → ℝ | ε ≤ |g ⬝ᵥ (A *ᵥ g) / (g ⬝ᵥ g) - t|} ⊆
      {g | ε * n / 2 ≤ |g ⬝ᵥ (B *ᵥ g)|} ∪ {g | n / 2 ≤ |g ⬝ᵥ g - n|} := by
    intro g hg
    by_contra hcon
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at hcon hg
    obtain ⟨hq, hnorm⟩ := hcon
    have hgg : n / 2 < g ⬝ᵥ g := by linarith [(abs_lt.1 hnorm).1]
    have hgg0 : 0 < g ⬝ᵥ g := (half_pos hn).trans hgg
    have e : g ⬝ᵥ (A *ᵥ g) / (g ⬝ᵥ g) - t = g ⬝ᵥ (B *ᵥ g) / (g ⬝ᵥ g) := by
      rw [hB, sub_mulVec, smul_mulVec, one_mulVec]
      rw [dotProduct_sub, dotProduct_smul, smul_eq_mul, sub_div]
      rw [mul_div_assoc, div_self hgg0.ne', mul_one]
    rw [e, abs_div, abs_of_pos hgg0, le_div_iff₀ hgg0] at hg
    exact hg.not_gt (hq.trans_le
      (by rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left hgg.le hε.le))
  refine (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans ?_)
  have b1 : 2 * (∑ i, ∑ j, B i j ^ 2) / (ε * n / 2) ^ 2 ≤ 8 / ε ^ 2 / n := by
    refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsq two_pos.le)
      (sq_nonneg _)).trans_eq ?_
    field_simp
    ring
  have b2 : 2 * n / (n / 2) ^ 2 = 8 / n := by
    field_simp
    ring
  rw [add_div]
  exact add_le_add (h1.trans b1) (h2.trans_eq b2)

/-- **Invariance moves the vector**: the deviation events at two nonzero vectors have the same
probability. -/
private lemma measure_preimage_quadForm_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {A : Ω → ι → ι → ℝ} (hAm : Measurable A)
    (hinv : ∀ Q : Matrix ι ι ℝ, Qᵀ * Q = 1 →
      μ.map (fun ω i j => (Q * Matrix.of (A ω) * Qᵀ) i j) = μ.map A)
    {ε : ℝ} (hSm : ∀ y : ι → ℝ, MeasurableSet {M : ι → ι → ℝ | ε ≤
      |y ⬝ᵥ (Matrix.of M *ᵥ y) / (y ⬝ᵥ y) - (Matrix.of M).trace / Fintype.card ι|})
    {x g : ι → ℝ} (hx : x ≠ 0) (hg : g ≠ 0) :
    μ (A ⁻¹' {M | ε ≤ |x ⬝ᵥ (Matrix.of M *ᵥ x) / (x ⬝ᵥ x) -
        (Matrix.of M).trace / Fintype.card ι|}) =
      μ (A ⁻¹' {M | ε ≤ |g ⬝ᵥ (Matrix.of M *ᵥ g) / (g ⬝ᵥ g) -
        (Matrix.of M).trace / Fintype.card ι|}) := by
  have hpos {y : ι → ℝ} (hy : y ≠ 0) : 0 < y ⬝ᵥ y :=
    (Finset.sum_nonneg fun i _ => mul_self_nonneg (y i)).lt_of_ne'
      fun h => hy (dotProduct_self_eq_zero.1 h)
  set c := √((x ⬝ᵥ x) / (g ⬝ᵥ g)) with hc
  have hc0 : c ≠ 0 := (Real.sqrt_pos.2 (div_pos (hpos hx) (hpos hg))).ne'
  have hnorm : x ⬝ᵥ x = (c • g) ⬝ᵥ (c • g) := by
    rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    rw [← mul_assoc, hc, Real.mul_self_sqrt (div_pos (hpos hx) (hpos hg)).le,
      div_mul_cancel₀ _ (hpos hg).ne']
  obtain ⟨Q, -, hQ, hQx⟩ := exists_orthogonal_mulVec_eq x (c • g) hnorm
  have hQg : (c • g) ⬝ᵥ (c • g) ≠ 0 := hnorm ▸ (hpos hx).ne'
  have hform (M : Matrix ι ι ℝ) : x ⬝ᵥ ((Qᵀ * M * Qᵀᵀ) *ᵥ x) = (c • g) ⬝ᵥ (M *ᵥ (c • g)) := by
    rw [transpose_transpose, ← mulVec_mulVec, ← mulVec_mulVec]
    rw [dotProduct_mulVec, vecMul_transpose, hQx]
  have htr (M : Matrix ι ι ℝ) : (Qᵀ * M * Qᵀᵀ).trace = M.trace := by
    rw [transpose_transpose, trace_mul_cycle, mul_eq_one_comm.1 hQ, Matrix.one_mul]
  have hscale (M : Matrix ι ι ℝ) : (c • g) ⬝ᵥ (M *ᵥ (c • g)) / ((c • g) ⬝ᵥ (c • g)) =
      g ⬝ᵥ (M *ᵥ g) / (g ⬝ᵥ g) := by
    simp only [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, ← mul_assoc]
    exact mul_div_mul_left _ _ (mul_ne_zero hc0 hc0)
  have hmQ : Measurable fun ω (i j : ι) => (Qᵀ * Matrix.of (A ω) * Qᵀᵀ) i j := by
    refine measurable_pi_iff.2 fun i => measurable_pi_iff.2 fun j => ?_
    simp only [Matrix.mul_apply, Matrix.of_apply]
    fun_prop
  have h := congrFun (congrArg DFunLike.coe (hinv Qᵀ (by
    rw [transpose_transpose]
    exact mul_eq_one_comm.1 hQ))) {M | ε ≤ |x ⬝ᵥ (Matrix.of M *ᵥ x) / (x ⬝ᵥ x) -
      (Matrix.of M).trace / Fintype.card ι|}
  rw [Measure.map_apply hmQ (hSm x), Measure.map_apply hAm (hSm x)] at h
  rw [← h]
  congr 1
  ext ω
  change ε ≤ |x ⬝ᵥ ((Qᵀ * Matrix.of (A ω) * Qᵀᵀ) *ᵥ x) / (x ⬝ᵥ x) -
    (Qᵀ * Matrix.of (A ω) * Qᵀᵀ).trace / Fintype.card ι| ↔ _
  rw [hform, htr, hnorm, hscale]
  rfl

/-- **The quadratic form of an orthogonally invariant random matrix at a fixed vector.** If the
random contraction `A` has the same law as `Q A Qᵀ` for every orthogonal `Q`, then for
every `x ≠ 0` the form `xᵀ A x / |x|²` is close to the normalised trace of `A`. -/
theorem measure_le_abs_quadForm_div_sub_trace_of_orthogonalInvariant [Nonempty ι] {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {A : Ω → ι → ι → ℝ}
    (hAm : Measurable A) (hA : ∀ ω, ‖Matrix.of (A ω)‖ ≤ 1)
    (hinv : ∀ Q : Matrix ι ι ℝ, Qᵀ * Q = 1 →
      μ.map (fun ω i j => (Q * Matrix.of (A ω) * Qᵀ) i j) = μ.map A)
    {x : ι → ℝ} (hx : x ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    μ.real {ω | ε ≤ |x ⬝ᵥ (Matrix.of (A ω) *ᵥ x) / (x ⬝ᵥ x) -
      (Matrix.of (A ω)).trace / Fintype.card ι|} ≤ (8 / ε ^ 2 + 8) / Fintype.card ι := by
  set S : (ι → ℝ) → Set (ι → ι → ℝ) := fun y => {M | ε ≤
    |y ⬝ᵥ (Matrix.of M *ᵥ y) / (y ⬝ᵥ y) - (Matrix.of M).trace / Fintype.card ι|} with hS
  have hf : Measurable fun q : (ι → ι → ℝ) × (ι → ℝ) =>
      |q.2 ⬝ᵥ (Matrix.of q.1 *ᵥ q.2) / (q.2 ⬝ᵥ q.2) -
        (Matrix.of q.1).trace / Fintype.card ι| := by
    simp only [dotProduct, mulVec, Matrix.of_apply, trace, diag_apply]
    fun_prop
  have hjoint : MeasurableSet {q : (ι → ι → ℝ) × (ι → ℝ) | q.1 ∈ S q.2} :=
    measurableSet_le measurable_const hf
  have hSm (y : ι → ℝ) : MeasurableSet (S y) := hjoint.preimage measurable_prodMk_right
  have hrot : ∀ᵐ g ∂γ, μ (A ⁻¹' S x) = μ (A ⁻¹' S g) := by
    have h0 : ∀ᵐ g : ι → ℝ ∂γ, g ≠ 0 := by
      refine ae_iff.2 ?_
      simp only [ne_eq, not_not, Set.ofPred_eq_eq_singleton]
      have := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
      exact measure_singleton _
    exact h0.mono fun g hg => measure_preimage_quadForm_eq hAm hinv hSm hx hg
  have hprod : μ (A ⁻¹' S x) =
      ((μ.map A).prod γ) {q : (ι → ι → ℝ) × (ι → ℝ) | q.1 ∈ S q.2} := by
    have : IsProbabilityMeasure (μ.map A) :=
      (Measure.isProbabilityMeasure_map_iff hAm.aemeasurable).2 inferInstance
    rw [Measure.prod_apply_symm hjoint]
    have h (g : ι → ℝ) : (μ.map A) ((fun M => (M, g)) ⁻¹'
        {q : (ι → ι → ℝ) × (ι → ℝ) | q.1 ∈ S q.2}) = μ (A ⁻¹' S g) :=
      Measure.map_apply hAm (hSm g)
    simp only [h]
    rw [← lintegral_congr_ae hrot, lintegral_const, measure_univ, mul_one]
  have hb : (0 : ℝ) ≤ (8 / ε ^ 2 + 8) / Fintype.card ι := by positivity
  refine ENNReal.toReal_le_of_le_ofReal hb ?_
  change μ (A ⁻¹' S x) ≤ _
  have : IsProbabilityMeasure (μ.map A) :=
    (Measure.isProbabilityMeasure_map_iff hAm.aemeasurable).2 inferInstance
  rw [hprod, Measure.prod_apply hjoint]
  refine (lintegral_mono_ae (g := fun _ => ENNReal.ofReal ((8 / ε ^ 2 + 8) / Fintype.card ι))
    ?_).trans_eq (by rw [lintegral_const, measure_univ, mul_one])
  refine (ae_map_iff hAm.aemeasurable ?_).2 (.of_forall fun ω => ?_)
  · exact measurableSet_le (measurable_measure_prodMk_left hjoint) measurable_const
  · exact (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) hb).2
      (measure_le_abs_quadForm_div_sub_trace_pi (hA ω) hε)

end ProbabilityTheory
