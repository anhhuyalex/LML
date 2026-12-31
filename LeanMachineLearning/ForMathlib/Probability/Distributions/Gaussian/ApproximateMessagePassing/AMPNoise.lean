/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.ApproximateMessagePassing.AMPSecondMoment
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.ApproximateMessagePassing.AMPStability
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Matrix.GaussianMatrixNorm
import LeanMachineLearning.ForMathlib.MeasureTheory.Constructions.Pi
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.ApproximateMessagePassing.AMPIteration

/-!
# Good events for approximate message passing

The high probability events on which the approximate message passing iteration is controlled: the
operator norm of the noise matrix is of order `√N` and the side information is bounded.

## Main results

* `ProbabilityTheory.norm_goeAction_sub_le`: the noise map is Lipschitz if the noise matrix has
  operator norm of order `√N`.
* `ProbabilityTheory.exists_tendsto_measureReal_opNorm_gt`: the noise matrix has operator norm of
  order `√N` with high probability.
* `ProbabilityTheory.measureReal_prod_le_of_subset_union₄`: union bound for a set covered by four
  events outside a null set.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Finset Filter Topology
open scoped RealInnerProductSpace NNReal Matrix Matrix.Norms.L2Operator

namespace ProbabilityTheory

/-! ### The operator norm of the noise -/

section Noise

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The symmetrised matrix of `G` has operator norm at most `√2` times that of `G`. -/
private theorem norm_goeMul_le (G : EuclideanSpace ℝ (ι × ι)) (q : EuclideanSpace ℝ ι) :
    ‖goeMul G q‖ ≤ √2 * ‖Matrix.of fun i j => G (i, j)‖ * ‖q‖ := by
  set A : Matrix ι ι ℝ := Matrix.of fun i j => G (i, j) with hA
  have h : goeMul G q = (√2)⁻¹ • (WithLp.toLp 2 (A *ᵥ q.ofLp) +
      WithLp.toLp 2 (Aᴴ *ᵥ q.ofLp) : EuclideanSpace ℝ ι) := by
    ext i
    simp only [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
      Matrix.conjTranspose_apply, star_trivial, hA, Matrix.of_apply, ← sum_add_distrib,
      ← add_mul, div_eq_inv_mul]
  have h1 : ‖(WithLp.toLp 2 (A *ᵥ q.ofLp) : EuclideanSpace ℝ ι)‖ ≤ ‖A‖ * ‖q‖ :=
    Matrix.l2_opNorm_mulVec A q
  have h2 : ‖(WithLp.toLp 2 (Aᴴ *ᵥ q.ofLp) : EuclideanSpace ℝ ι)‖ ≤ ‖A‖ * ‖q‖ :=
    (Matrix.l2_opNorm_mulVec Aᴴ q).trans_eq (by rw [Matrix.l2_opNorm_conjTranspose])
  have hs : (√2)⁻¹ * 2 = √2 := by rw [inv_mul_eq_div, Real.div_sqrt]
  rw [h, norm_smul, Real.norm_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add h1 h2))
    (by positivity)).trans_eq ?_
  linear_combination (‖A‖ * ‖q‖) * hs

/-- The noise map is Lipschitz if the noise matrix has operator norm of order `√N`. -/
theorem norm_goeAction_sub_le {L : ℝ} (hL : 0 ≤ L) {G : EuclideanSpace ℝ (ι × ι)}
    (hG : ‖Matrix.of fun i j => G (i, j)‖ ≤ L * √(Fintype.card ι))
    (m m' : ℕ → EuclideanSpace ℝ ι) (k : ℕ) :
    ‖goeAction G k m - goeAction G k m'‖ ≤ √2 * L * ‖m k - m' k‖ := by
  have hsub : goeMul G (m k) - goeMul G (m' k) = goeMul G (m k - m' k) := by
    ext i
    simp only [PiLp.sub_apply, div_sub_div_same, ← sum_sub_distrib, mul_sub]
  rw [finrank_euclideanSpace, ← smul_sub, hsub, norm_smul,
    Real.norm_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_left ((norm_goeMul_le G _).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hG (by positivity))
      (norm_nonneg _))) (by positivity)).trans ?_
  have h : (√(Fintype.card ι : ℝ))⁻¹ * √(Fintype.card ι) ≤ 1 := inv_mul_le_one_of_le₀ le_rfl
    (Real.sqrt_nonneg _)
  refine le_trans (le_of_eq (by ring)) (mul_le_of_le_one_right
    (show 0 ≤ √2 * L * ‖m k - m' k‖ by positivity) h)

end Noise

/-- The operator norm of the noise matrix is of order `√N` with high probability. -/
theorem exists_tendsto_measureReal_opNorm_gt {ι : ℕ → Type*} [∀ n, Fintype (ι n)]
    [∀ n, DecidableEq (ι n)] (hι : Tendsto (fun n => Fintype.card (ι n)) atTop atTop) :
    ∃ L : ℝ, 0 < L ∧ Tendsto (fun n => (stdGaussian (EuclideanSpace ℝ (ι n × ι n))).real
      {G | L * √(Fintype.card (ι n)) < ‖Matrix.of fun i j => G (i, j)‖}) atTop (𝓝 0) := by
  obtain ⟨L, hL0, hL⟩ := exists_measureReal_l2_opNorm_gaussian_gt_le_exp 1
  refine ⟨L, hL0, squeeze_zero (fun _ => measureReal_nonneg) (fun n => ?_)
    (show Tendsto (fun n => L * Real.exp (-(Fintype.card (ι n) : ℝ))) atTop (𝓝 0) by
      simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (tendsto_natCast_atTop_atTop.comp hι)).const_mul L)⟩
  have h1 : MeasurePreserving (MeasurableEquiv.toLp 2 (ι n × ι n → ℝ))
      (Measure.pi fun _ => gaussianReal 0 1) (stdGaussian (EuclideanSpace ℝ (ι n × ι n))) :=
    ⟨(MeasurableEquiv.toLp 2 _).measurable, map_pi_eq_stdGaussian⟩
  have h2 := h1.comp (measurePreserving_curry_symm fun (_ : ι n) (_ : ι n) => gaussianReal 0 1)
  rw [measureReal_def, ← h2.measure_preimage_emb
    ((MeasurableEquiv.curry (ι n) (ι n) ℝ).symm.trans
      (MeasurableEquiv.toLp 2 _)).measurableEmbedding, ← measureReal_def]
  exact hL (ι n) (ι n) (by rw [one_mul])

/-! ### Events on a product space -/

/-- The signals of all coordinates are bounded, almost surely. -/
theorem ae_forall_abs_signal_le {J S ι Ω : Type*} [MeasurableSpace S] [MeasurableSpace Ω]
    [Fintype ι] {ν : J → Measure S} [∀ j, IsProbabilityMeasure (ν j)] {σ : S → ℝ} {R : ℝ}
    {b : ι → J} {γ : Measure Ω} (hR : ∀ j, ∀ᵐ s ∂ν j, |σ s| ≤ R) :
    ∀ᵐ p ∂(Measure.pi fun i => ν (b i)).prod γ, ∀ i, |σ (p.1 i)| ≤ R :=
  Measure.quasiMeasurePreserving_fst.ae (eventually_all.2 fun i =>
    (Measure.quasiMeasurePreserving_eval _ i).ae (hR (b i)))

/-- A set covered by four events, the first depending on the noise only, outside a null set. -/
theorem measureReal_prod_le_of_subset_union₄ {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {μ : Measure α} [IsProbabilityMeasure μ] {ν : Measure β}
    [IsProbabilityMeasure ν] {s : Set (α × β)} {t : Set β} {u v w : Set (α × β)}
    {P : α × β → Prop} (h : ∀ p ∈ s, p.2 ∉ t → p ∉ u → p ∉ v → p ∉ w → P p → False)
    (hP : ∀ᵐ p ∂μ.prod ν, P p) :
    (μ.prod ν).real s ≤ ν.real t + (μ.prod ν).real u + (μ.prod ν).real v +
      (μ.prod ν).real w := by
  have h1 : (μ.prod ν).real (Set.univ ×ˢ t) = ν.real t := by
    rw [measureReal_prod_prod, probReal_univ, one_mul]
  have h2 : (μ.prod ν).real {p | ¬P p} = 0 := by rw [measureReal_def, ae_iff.1 hP]; rfl
  have h3 : s ⊆ Set.univ ×ˢ t ∪ u ∪ v ∪ w ∪ {p | ¬P p} := by
    intro p hp
    by_contra hc
    simp only [Set.mem_union, Set.mem_prod, Set.mem_univ, true_and, Set.mem_ofPred_eq, not_or,
      not_not] at hc
    exact h p hp hc.1.1.1.1 hc.1.1.1.2 hc.1.1.2 hc.1.2 hc.2
  have h4 := measureReal_mono (μ := μ.prod ν) h3
  have h5 := measureReal_union_le (μ := μ.prod ν) (Set.univ ×ˢ t ∪ u ∪ v ∪ w) {p | ¬P p}
  have h6 := measureReal_union_le (μ := μ.prod ν) (Set.univ ×ˢ t ∪ u ∪ v) w
  have h7 := measureReal_union_le (μ := μ.prod ν) (Set.univ ×ˢ t ∪ u) v
  have h8 := measureReal_union_le (μ := μ.prod ν) (Set.univ ×ˢ t) u
  linarith

end ProbabilityTheory
