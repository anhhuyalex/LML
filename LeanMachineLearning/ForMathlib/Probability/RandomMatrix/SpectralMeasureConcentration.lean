/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import TauCeti.Analysis.Matrix.SpectralMeasure.Basic
public import TauCeti.Probability.Concentration.Poincare.Herbst
public import TauCeti.Probability.RandomMatrices.GaussianEnsemble.Basic
public import Mathlib.Probability.Moments.SubGaussian
import LeanMachineLearning.ForMathlib.Probability.Moments.SubGaussian.BoundedLipschitzDistance
import LeanMachineLearning.ForMathlib.Topology.MetricSpace.LipschitzSupremum
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Analysis.Matrix.HoffmanWielandt
import TauCeti.Probability.Concentration.Poincare.Gaussian.LogSobolev.Multivariate
import TauCeti.Probability.Distributions.Chi.Gaussian

/-!
# Concentration of the spectral measure in the bounded Lipschitz distance

Let `A x` be a Hermitian matrix of size `n` that depends on a point `x` of a normed space, with the
Lipschitz constant `L` for the Frobenius norm. If `x` has a law `μ` with a logarithmic Sobolev
inequality with constant `C`, then the integrals of `K`-Lipschitz functions against the spectral
measure of `A x` concentrate uniformly: their largest deviation from given centres is sub-Gaussian
with the variance proxy `C K² L² / n`. The mean of the bounded Lipschitz distance between the
spectral measure and its mean is at most `(8 + 4 E ‖A‖ / √n) (C L² / n) ^ (1 / 4)`.

For the Gaussian orthogonal and unitary ensembles `L = √2 / √n`. So the mean distance is at most
`28 / √n`, and the fluctuations have the order `1 / n`.

## Main results

* `LipschitzWith.integral_spectralMeasure`, `LipschitzWith.iSup_abs_integral_spectralMeasure_sub`:
  one integral and the largest deviation are Lipschitz functions of the matrix.
* `MeasureTheory.Measure.LogSobolevInequality.hasSubgaussianMGF_iSup_abs_integral_spectralMeasure`:
  the largest deviation is sub-Gaussian.
* `MeasureTheory.Measure.LogSobolevInequality.integral_iSup_abs_integral_spectralMeasure_sub_le`:
  the mean of the bounded Lipschitz distance.
* `TauCeti.Probability.integral_iSup_abs_integral_spectralMeasure_gaussianEnsemble_sub_le`,
  `TauCeti.Probability.measureReal_iSup_abs_integral_spectralMeasure_gaussianEnsemble_ge_le`: the
  Gaussian ensembles.

## References

* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities*, Oxford University Press
  (2013), Exercise 5.34.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

variable {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [Nonempty n] [RCLike 𝕜]

open scoped Matrix.Norms.L2Operator in
private theorem Matrix.integral_norm_spectralMeasure_zero :
    ∫ z : ℝ, ‖z‖ ∂((0 : Matrix n n 𝕜).spectralMeasure Matrix.isHermitian_zero : Measure ℝ) = 0 := by
  refine integral_eq_zero_of_ae ?_
  filter_upwards [(Matrix.isHermitian_zero (n := n) (α := 𝕜)).ae_norm_le_l2_opNorm_spectralMeasure]
    with z hz
  exact le_antisymm (hz.trans_eq norm_zero) (norm_nonneg z)

open scoped Matrix.Norms.Frobenius

/-- The integral of a `K`-Lipschitz function against the spectral measure of a Hermitian matrix is a
Lipschitz function of the matrix, for the Frobenius norm. -/
theorem LipschitzWith.integral_spectralMeasure {E F : Type*} [PseudoMetricSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {A : E → Matrix n n 𝕜}
    (hA : ∀ x, (A x).IsHermitian) {K L : ℝ≥0} (hL : LipschitzWith L A) {f : ℝ → F}
    (hf : LipschitzWith K f) :
    LipschitzWith (K * L / NNReal.sqrt (Fintype.card n)) fun x ↦
      ∫ z, f z ∂((A x).spectralMeasure (hA x) : Measure ℝ) := by
  refine .of_dist_le_mul fun x y ↦ ?_
  have h := hL.dist_le_mul x y
  rw [dist_eq_norm] at h ⊢
  refine (Matrix.norm_integral_spectralMeasure_sub_integral_spectralMeasure_le (hA x) (hA y)
    hf).trans ?_
  push_cast
  rw [div_mul_eq_mul_div, mul_assoc]
  gcongr

/-- The largest deviation of the integrals of `K`-Lipschitz functions against the spectral measure
of a Hermitian matrix is a Lipschitz function of the matrix. -/
theorem LipschitzWith.iSup_abs_integral_spectralMeasure_sub {E ι : Type*} [PseudoMetricSpace E]
    {A : E → Matrix n n 𝕜} (hA : ∀ x, (A x).IsHermitian) {K L : ℝ≥0} (hL : LipschitzWith L A)
    {f : ι → ℝ → ℝ} (hf : ∀ i, LipschitzWith K (f i)) (m : ι → ℝ) :
    LipschitzWith (K * L / NNReal.sqrt (Fintype.card n)) fun x ↦
      ⨆ i, |∫ z, f i z ∂((A x).spectralMeasure (hA x) : Measure ℝ) - m i| := by
  refine .iSup_real fun i ↦ .of_dist_le_mul fun x y ↦ ?_
  refine le_trans ?_ ((hL.integral_spectralMeasure hA (hf i)).dist_le_mul x y)
  rw [Real.dist_eq, Real.dist_eq]
  exact (abs_abs_sub_abs_le_abs_sub _ _).trans_eq (by rw [sub_sub_sub_cancel_right])

/-- The first absolute moment of the spectral measure is at most `‖A‖ / √n`, for the Frobenius
norm. -/
theorem Matrix.IsHermitian.integral_abs_spectralMeasure_le {A : Matrix n n 𝕜}
    (hA : A.IsHermitian) :
    ∫ z, |z| ∂(A.spectralMeasure hA : Measure ℝ) ≤ ‖A‖ / √(Fintype.card n) := by
  have h := Matrix.norm_integral_spectralMeasure_sub_integral_spectralMeasure_le hA
    (Matrix.isHermitian_zero (n := n) (α := 𝕜)) (f := fun z : ℝ ↦ ‖z‖)
    (lipschitzWith_one_norm (E := ℝ))
  simp only [Matrix.integral_norm_spectralMeasure_zero, sub_zero, NNReal.coe_one, one_mul] at h
  exact (le_abs_self _).trans h

namespace MeasureTheory.Measure.LogSobolevInequality

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [IsProbabilityMeasure μ] {C : ℝ}
  {A : E → Matrix n n 𝕜}

/-- **Uniform concentration of the spectral measure:** under a logarithmic Sobolev inequality the
largest deviation of the integrals of `K`-Lipschitz functions against the spectral measure is
sub-Gaussian. -/
theorem hasSubgaussianMGF_iSup_abs_integral_spectralMeasure (hμ : μ.LogSobolevInequality C)
    (hA : ∀ x, (A x).IsHermitian) {K L : ℝ≥0} (hL : LipschitzWith L A) {ι : Type*}
    {f : ι → ℝ → ℝ} (hf : ∀ i, LipschitzWith K (f i)) (m : ι → ℝ) :
    HasSubgaussianMGF (fun x ↦
        (⨆ i, |∫ z, f i z ∂((A x).spectralMeasure (hA x) : Measure ℝ) - m i|) -
          ∫ y, ⨆ i, |∫ z, f i z ∂((A y).spectralMeasure (hA y) : Measure ℝ) - m i| ∂μ)
      (C.toNNReal * (K * L / NNReal.sqrt (Fintype.card n)) ^ 2) μ :=
  hμ.hasSubgaussianMGF_of_lipschitzWith (.iSup_abs_integral_spectralMeasure_sub hA hL hf m)

/-- **The mean bounded Lipschitz distance of the spectral measure to its mean** under a logarithmic
Sobolev inequality with constant `C`: if `C L² / n ≤ s ^ 4`, it is at most
`(8 + 4 E ‖A‖ / √n) s`. -/
theorem integral_iSup_abs_integral_spectralMeasure_sub_le (hμ : μ.LogSobolevInequality C)
    (hA : ∀ x, (A x).IsHermitian) {L : ℝ≥0} (hL : LipschitzWith L A) {s : ℝ} (hs : 0 < s)
    (hCs : C * L ^ 2 / Fintype.card n ≤ s ^ 4) :
    ∫ x, ⨆ f : {f : ℝ → ℝ // LipschitzWith 1 f ∧ ∀ z, |f z| ≤ 1},
        |∫ z, f.val z ∂((A x).spectralMeasure (hA x) : Measure ℝ) -
          ∫ y, ∫ z, f.val z ∂((A y).spectralMeasure (hA y) : Measure ℝ) ∂μ| ∂μ ≤
      (8 + 4 * ((∫ x, ‖A x‖ ∂μ) / √(Fintype.card n))) * s := by
  have hm : Measurable fun x ↦ ((A x).spectralMeasure (hA x) : Measure ℝ) :=
    measurable_subtypeVal.comp
      (Matrix.measurable_spectralMeasure.comp ((Measurable.of_eval_matrix A fun i j ↦
        (hL.continuous.matrix_elem i j).measurable).subtype_mk (h := hA)))
  let κ : Kernel E ℝ := ⟨fun x ↦ ((A x).spectralMeasure (hA x) : Measure ℝ), hm⟩
  have hκ : IsMarkovKernel κ := ⟨fun x ↦ inferInstanceAs
    (IsProbabilityMeasure ((A x).spectralMeasure (hA x) : Measure ℝ))⟩
  have hAi : Integrable (fun x ↦ ‖A x‖) μ := by
    have h := (hμ.hasSubgaussianMGF_of_lipschitzWith (lipschitzWith_one_norm.comp hL)).integrable
    exact (h.add (integrable_const (∫ y, ‖A y‖ ∂μ))).congr (.of_forall fun x ↦ sub_add_cancel _ _)
  have hi : Integrable (fun z ↦ z) (κ ∘ₘ μ) := by
    refine (Measure.integrable_comp_iff measurable_id.aestronglyMeasurable).2
      ⟨.of_forall fun x ↦ ?_, hAi.div_const (√(Fintype.card n)) |>.mono'
        measurable_norm.stronglyMeasurable.integral_kernel.aestronglyMeasurable
        (.of_forall fun x ↦ ?_)⟩
    · exact Matrix.integrable_spectralMeasure _ _ _
    · exact (Real.norm_of_nonneg (integral_nonneg fun z ↦ norm_nonneg _)).trans_le
        (hA x).integral_abs_spectralMeasure_le
  have hc : ((C.toNNReal * (1 * L / NNReal.sqrt (Fintype.card n)) ^ 2 : ℝ≥0) : ℝ) ≤ s ^ 4 := by
    push_cast
    have h1 : √(Fintype.card n : ℝ) ^ 2 = Fintype.card n := Real.sq_sqrt (Nat.cast_nonneg _)
    simp only [one_mul, div_pow, h1, Real.coe_toNNReal', ← mul_div_assoc]
    rcases le_total C 0 with h | h
    · rw [max_eq_right h, zero_mul, zero_div]
      positivity
    · rwa [max_eq_left h]
  refine (integral_iSup_abs_integral_sub_le_of_hasSubgaussianMGF (κ := κ) hs hc hi fun f hf _ ↦
    hμ.hasSubgaussianMGF_of_lipschitzWith (hL.integral_spectralMeasure hA hf)).trans ?_
  have hM : ∫ x, ∫ z, |z| ∂κ x ∂μ ≤ (∫ x, ‖A x‖ ∂μ) / √(Fintype.card n) := by
    rw [← integral_div]
    exact integral_mono_of_nonneg (.of_forall fun x ↦ integral_nonneg fun z ↦ abs_nonneg z)
      (hAi.div_const _) (.of_forall fun x ↦ (hA x).integral_abs_spectralMeasure_le)
  gcongr

end MeasureTheory.Measure.LogSobolevInequality

namespace TauCeti.Probability

open scoped ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {β N : ℕ} [NeZero N]
  {G : Ω → Fin N × Fin N → ℝ}

/-- **Uniform concentration of the spectral measure of the Gaussian ensembles:** for the Gaussian
orthogonal ensemble (`β = 1`) and the Gaussian unitary ensemble (`β = 2`) of size `N` the largest
deviation of the integrals of `K`-Lipschitz functions from given centres exceeds its mean by `t`
with probability at most `exp (-N² t² / (4 K²))`. -/
theorem measureReal_iSup_abs_integral_spectralMeasure_gaussianEnsemble_ge_le
    (hG : HasLaw G (Measure.pi fun _ ↦ gaussianReal 0 1) P) {ι : Type*} {K : ℝ≥0}
    {f : ι → ℝ → ℝ} (hf : ∀ i, LipschitzWith K (f i)) (m : ι → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    let Z ω := ⨆ i, |∫ z, f i z ∂((gaussianEnsemble β N (G ω)).spectralMeasure
      (isHermitian_gaussianEnsemble β N (G ω)) : Measure ℝ) - m i|
    P.real {ω | ∫ ω', Z ω' ∂P + t ≤ Z ω} ≤ Real.exp (-(N ^ 2 * t ^ 2) / (4 * K ^ 2)) := by
  intro Z
  have := hG.isProbabilityMeasure
  have hY := hG.toLp_stdGaussian
  have hL := LipschitzWith.iSup_abs_integral_spectralMeasure_sub
    (fun x : EuclideanSpace ℝ (Fin N × Fin N) ↦ isHermitian_gaussianEnsemble β N x.ofLp)
    (lipschitzWith_gaussianEnsemble β N) hf m
  have h := (logSobolevInequality_stdGaussian _).hasSubgaussianMGF_of_lipschitzWith hL
  have hmean := hY.integral_comp hL.continuous.aestronglyMeasurable
  rw [← hmean, ← hY.map_eq] at h
  refine le_trans (measureReal_mono fun ω hω ↦ ?_)
    (((HasSubgaussianMGF.of_map hY.aemeasurable h).measure_ge_le ht).trans_eq ?_)
  · exact le_sub_iff_add_le'.2 hω
  · have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N)
    congr 1
    push_cast
    have h1 : √(N : ℝ) ^ 2 = N := Real.sq_sqrt (Nat.cast_nonneg N)
    have h2 : √(2 : ℝ) ^ 2 = 2 := Real.sq_sqrt zero_le_two
    simp only [Fintype.card_fin, Real.toNNReal_one, NNReal.coe_one, one_mul, div_pow, mul_pow, h1,
      h2]
    rcases eq_or_ne K 0 with rfl | hK
    · simp
    · field_simp
      ring

omit [NeZero N] in
/-- The mean Frobenius norm of a matrix of the Gaussian ensembles is at most `√2 √N`. -/
private theorem integral_norm_gaussianEnsemble_div_sqrt_le :
    (∫ x : EuclideanSpace ℝ (Fin N × Fin N), ‖gaussianEnsemble β N x.ofLp‖ ∂stdGaussian _) /
      √(Fintype.card (Fin N)) ≤ √2 := by
  have h1 (x : EuclideanSpace ℝ (Fin N × Fin N)) :
      ‖gaussianEnsemble β N x.ofLp‖ ≤ √2 / √N * ‖x‖ := by
    have h := (lipschitzWith_gaussianEnsemble β N).dist_le_mul x 0
    rw [WithLp.ofLp_zero, gaussianEnsemble_zero, dist_zero_right, dist_zero_right] at h
    simpa using h
  have h2 : ∫ x, ‖x‖ ∂stdGaussian (EuclideanSpace ℝ (Fin N × Fin N)) ≤ N := by
    refine (integral_norm_stdGaussian_le _).trans_eq ?_
    simp only [finrank_euclideanSpace, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul,
      Real.sqrt_mul_self N.cast_nonneg]
  have h3 := (integral_mono_of_nonneg (.of_forall fun x ↦ norm_nonneg _)
    ((IsGaussian.integrable_fun_id (μ := stdGaussian _)).norm.const_mul (√2 / √N))
    (.of_forall h1)).trans_eq (integral_const_mul _ _)
  rw [Fintype.card_fin]
  refine div_le_of_le_mul₀ (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) (h3.trans ?_)
  calc √2 / √N * ∫ x, ‖x‖ ∂stdGaussian (EuclideanSpace ℝ (Fin N × Fin N)) ≤ √2 / √N * N := by
        gcongr
    _ = √2 * √N := by rw [div_mul_eq_mul_div, mul_div_assoc, Real.div_sqrt]

/-- **The mean bounded Lipschitz distance of the spectral measure of the Gaussian ensembles to its
mean** is at most `28 / √N`, for the Gaussian orthogonal ensemble (`β = 1`) and the Gaussian unitary
ensemble (`β = 2`) of size `N`. -/
theorem integral_iSup_abs_integral_spectralMeasure_gaussianEnsemble_sub_le
    (hG : HasLaw G (Measure.pi fun _ ↦ gaussianReal 0 1) P) :
    ∫ ω, ⨆ f : {f : ℝ → ℝ // LipschitzWith 1 f ∧ ∀ z, |f z| ≤ 1},
        |∫ z, f.val z ∂((gaussianEnsemble β N (G ω)).spectralMeasure
            (isHermitian_gaussianEnsemble β N (G ω)) : Measure ℝ) -
          ∫ ω', ∫ z, f.val z ∂((gaussianEnsemble β N (G ω')).spectralMeasure
            (isHermitian_gaussianEnsemble β N (G ω')) : Measure ℝ) ∂P| ∂P ≤ 28 / √N := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.2 (NeZero.pos N)
  have hY := hG.toLp_stdGaussian
  let A (x : EuclideanSpace ℝ (Fin N × Fin N)) := gaussianEnsemble β N x.ofLp
  have hA (x) : (A x).IsHermitian := isHermitian_gaussianEnsemble β N x.ofLp
  have hL : LipschitzWith (NNReal.sqrt 2 / NNReal.sqrt N) A := lipschitzWith_gaussianEnsemble β N
  have hmean {f : ℝ → ℝ} (hf : LipschitzWith 1 f) :
      ∫ ω, ∫ z, f z ∂((gaussianEnsemble β N (G ω)).spectralMeasure
        (isHermitian_gaussianEnsemble β N (G ω)) : Measure ℝ) ∂P =
      ∫ x, ∫ z, f z ∂((A x).spectralMeasure (hA x) : Measure ℝ) ∂stdGaussian _ :=
    hY.integral_comp (f := fun x ↦ ∫ z, f z ∂((A x).spectralMeasure (hA x) : Measure ℝ))
      (hL.integral_spectralMeasure hA hf).continuous.aestronglyMeasurable
  have h := (logSobolevInequality_stdGaussian (EuclideanSpace ℝ (Fin N × Fin N))
    ).integral_iSup_abs_integral_spectralMeasure_sub_le hA hL (s := 2 / √N) (by positivity) (by
      have h2 : √(N : ℝ) ^ 2 = N := Real.sq_sqrt hN.le
      have h3 : √(2 : ℝ) ^ 2 = 2 := Real.sq_sqrt zero_le_two
      have h4 : √(N : ℝ) ^ 4 = N ^ 2 := by rw [pow_mul (√(N : ℝ)) 2 2, h2]
      push_cast
      simp only [Fintype.card_fin, div_pow, h2, h3, h4, one_mul, div_div, ← sq]
      gcongr
      norm_num)
  have hcont := (LipschitzWith.iSup_abs_integral_spectralMeasure_sub hA hL
    (f := fun f : {f : ℝ → ℝ // LipschitzWith 1 f ∧ ∀ z, |f z| ≤ 1} ↦ f.val)
    (fun f ↦ f.property.left) fun f ↦ ∫ y, ∫ z, f.val z ∂((A y).spectralMeasure (hA y) : Measure ℝ)
      ∂stdGaussian _).continuous
  rw [← hY.integral_comp hcont.aestronglyMeasurable] at h
  calc _ = _ := integral_congr_ae (.of_forall fun ω ↦ iSup_congr fun f ↦ by
          rw [hmean f.property.left])
    _ ≤ _ := h
    _ ≤ (8 + 4 * 1.5) * (2 / √N) := by
        gcongr
        exact integral_norm_gaussianEnsemble_div_sqrt_le.trans
          (Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩)
    _ = 28 / √N := by ring

end TauCeti.Probability
