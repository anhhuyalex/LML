/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Probability.Moments.SubGaussian
public import TauCeti.Probability.RandomMatrix.Concentration.LaplaceTransform
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.SqrtAddSq
import LeanMachineLearning.ForMathlib.Probability.Moments.ConvexDomination
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import TauCeti.Analysis.Matrix.Exponential.Trace
import TauCeti.Analysis.Matrix.PosDef

/-!
# Series of fixed Hermitian matrices with independent sub-Gaussian coefficients

Let `A i` be fixed Hermitian `d × d` matrices and let `ξ i` be independent sub-Gaussian variables
with the variance proxies `c i`, for example Gaussian variables or random signs. With
`v = ‖∑ i, c i A i²‖`, the operator norm of `S = ∑ i, ξ i A i` satisfies

`𝔼 exp (θ ‖S‖) ≤ 2 d exp (θ² v / 2)` for all real `θ`,

as for the maximum of `2 d` sub-Gaussian variables with the variance proxy `v`. The matrix
`log 𝔼 exp (ξ i A i)` is a function of `A i`, so it is at most `c i A i² / 2` because of the
scalar bound for the cumulant generating function of `ξ i`. The matrix cumulants of independent
summands are subadditive under the trace exponential, by Lieb's theorem.

## Main results

* `ProbabilityTheory.HasSubgaussianMGF.cfc_log_integral_exp_smul_le`: the matrix cumulant of one
  summand.
* `ProbabilityTheory.integral_exp_mul_norm_sum_smul_le`: the exponential moments of the norm.
* `ProbabilityTheory.integral_norm_sum_smul_le_sqrt`: **Rudelson's inequality**
  `𝔼 ‖S‖ ≤ √(2 v log (2 d))`.
* `ProbabilityTheory.measureReal_le_norm_sum_smul_le`: the tail bound
  `ℙ(‖S‖ ≥ t) ≤ 2 d exp (-t² / (2 v))`.
* `ProbabilityTheory.lintegral_norm_sum_smul_sq_le`: `𝔼 ‖S‖² ≤ 2 v (1 + log (2 d))`.

## References

* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities*, Oxford University Press
  (2013), Theorem 13.8.
* J. A. Tropp, *User-friendly tail bounds for sums of random matrices*, Foundations of
  Computational Mathematics **12** (2012), 389–434, Theorem 4.1.
-/

public section

open MeasureTheory
open scoped NNReal ENNReal ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace ProbabilityTheory

variable {Ω ι n : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [Fintype n] [DecidableEq n]
  {A : Matrix n n ℂ}

private theorem exp_smul_eq_cfc (hA : A.IsHermitian) (t : ℝ) :
    NormedSpace.exp (t • A) = cfc (fun a : ℝ ↦ Real.exp (t * a)) A := by
  have hsa := hA.isSelfAdjoint
  rw [← CFC.real_exp_eq_normedSpace_exp ((IsSelfAdjoint.all t).smul hsa),
    ← cfc_comp_smul t Real.exp A]
  rfl

/-- A function of a matrix is a linear combination of spectral projections. -/
private theorem exists_forall_cfc_eq_sum (A : Matrix n n ℂ) :
    ∃ (s : Finset ℝ) (P : ℝ → Matrix n n ℂ), ∀ f : ℝ → ℝ, cfc f A = ∑ a ∈ s, f a • P a := by
  have hfin : (spectrum ℝ A).Finite := Matrix.finite_real_spectrum
  let δ (a : ℝ) : ℝ → ℝ := Pi.single a 1
  refine ⟨hfin.toFinset, fun a ↦ cfc (δ a) A, fun f ↦ ?_⟩
  have h (a : ℝ) : f a • cfc (δ a) A = cfc (fun x ↦ f a * δ a x) A :=
    (cfc_const_mul _ _ _ (hfin.continuousOn _)).symm
  simp only [h]
  rw [← cfc_sum _ _ _ fun _ _ ↦ hfin.continuousOn _]
  refine cfc_congr fun x hx ↦ ?_
  simp [δ, Finset.sum_apply, Pi.single_apply, hx]

private theorem integrable_cfc_and_integral_cfc (A : Matrix n n ℂ) {f : Ω → ℝ → ℝ}
    (hf : ∀ a, Integrable (f · a) μ) : Integrable (fun ω ↦ cfc (f ω) A) μ ∧
      ∫ ω, cfc (f ω) A ∂μ = cfc (fun a ↦ ∫ ω, f ω a ∂μ) A := by
  obtain ⟨s, P, hP⟩ := exists_forall_cfc_eq_sum A
  simp only [hP]
  refine ⟨integrable_finsetSum _ fun a _ ↦ (hf a).smul_const _, ?_⟩
  rw [integral_finsetSum _ fun a _ ↦ (hf a).smul_const _]
  exact Finset.sum_congr rfl fun a _ ↦ integral_smul_const _ _

namespace HasSubgaussianMGF

variable {ξ : Ω → ℝ} {c : ℝ≥0}

/-- For a sub-Gaussian variable `ξ` and a fixed Hermitian matrix `A`, the matrix `exp (ξ A)` is
integrable. -/
theorem integrable_exp_smul (h : HasSubgaussianMGF ξ c μ) (hA : A.IsHermitian) :
    Integrable (fun ω ↦ NormedSpace.exp (ξ ω • A)) μ := by
  simp only [exp_smul_eq_cfc hA]
  exact (integrable_cfc_and_integral_cfc A fun a ↦ by
    simpa only [mul_comm] using h.integrable_exp_mul a).1

/-- **The matrix cumulant of a fixed matrix with a sub-Gaussian coefficient.** If `ξ` is
sub-Gaussian with the variance proxy `c`, then `log 𝔼 exp (ξ A) ≤ c A² / 2` in the Loewner order for
every Hermitian matrix `A`. -/
theorem cfc_log_integral_exp_smul_le (h : HasSubgaussianMGF ξ c μ) (hA : A.IsHermitian) :
    cfc Real.log (∫ ω, NormedSpace.exp (ξ ω • A) ∂μ) ≤ (c / 2 : ℝ) • (A * A) := by
  have hsa := hA.isSelfAdjoint
  have hfin : (spectrum ℝ A).Finite := Matrix.finite_real_spectrum
  have hcont (f : ℝ → ℝ) : ContinuousOn f (spectrum ℝ A) := hfin.continuousOn f
  have h1 : ∫ ω, NormedSpace.exp (ξ ω • A) ∂μ = cfc (fun a ↦ mgf ξ μ a) A := by
    simp only [exp_smul_eq_cfc hA]
    rw [(integrable_cfc_and_integral_cfc A fun a ↦ by
      simpa only [mul_comm] using h.integrable_exp_mul a).2]
    simp only [mgf, mul_comm]
  rw [h1, ← cfc_comp' Real.log (fun a ↦ mgf ξ μ a) A ((hfin.image _).continuousOn _) (hcont _)]
  calc cfc (fun a ↦ Real.log (mgf ξ μ a)) A ≤ cfc (fun a ↦ (c / 2 : ℝ) * (a * a)) A :=
        cfc_mono (fun a _ ↦ (h.cgf_le a).trans_eq (by ring)) (hcont _) (hcont _)
    _ = (c / 2 : ℝ) • (A * A) := by
        rw [cfc_const_mul _ _ _ (hcont _), cfc_mul _ _ _ (hcont _) (hcont _), cfc_id' ℝ A]

end HasSubgaussianMGF

/-- The exponential of the norm of a Hermitian matrix is at most the sum of two trace
exponentials. -/
private theorem exp_mul_norm_le [Nonempty n] (hA : A.IsHermitian) (θ : ℝ) :
    Real.exp (θ * ‖A‖) ≤ RCLike.re (NormedSpace.exp (θ • A)).trace +
      RCLike.re (NormedSpace.exp ((-θ) • A)).trace := by
  have hs (t : ℝ) : (t • A).IsHermitian := Matrix.IsHermitian.smul hA (IsSelfAdjoint.all t)
  have hmem {x : ℝ} (hx : x ∈ spectrum ℝ A) (t : ℝ) : t * x ∈ spectrum ℝ (t • A) := by
    rw [← cfc_const_mul_id t A hA.isSelfAdjoint,
      cfc_map_spectrum (R := ℝ) _ A (ha := hA.isSelfAdjoint)]
    exact ⟨x, hx, rfl⟩
  rcases CStarAlgebra.norm_or_neg_norm_mem_spectrum A hA.isSelfAdjoint with h | h
  · exact ((hs θ).exp_le_re_trace_exp (hmem h θ)).trans
      (le_add_of_nonneg_right (hs (-θ)).re_trace_exp_nonneg)
  · have := (hs (-θ)).exp_le_re_trace_exp (hmem h (-θ))
    rw [neg_mul_neg] at this
    exact this.trans (le_add_of_nonneg_left (hs θ).re_trace_exp_nonneg)

variable {ξ : ι → Ω → ℝ} {c : ι → ℝ≥0} {A : ι → Matrix n n ℂ} {s : Finset ι} {v : ℝ}

/-- The trace exponential of a series with sub-Gaussian coefficients. -/
private theorem integral_re_trace_exp_smul_sum_le (hind : iIndepFun ξ μ)
    (hξ : ∀ i, HasSubgaussianMGF (ξ i) (c i) μ) (hA : ∀ i, (A i).IsHermitian)
    (hv : ‖∑ i ∈ s, (c i : ℝ) • (A i * A i)‖ ≤ v) (θ : ℝ) :
    Integrable (fun ω ↦ RCLike.re (NormedSpace.exp (θ • ∑ i ∈ s, ξ i ω • A i)).trace) μ ∧
      ∫ ω, RCLike.re (NormedSpace.exp (θ • ∑ i ∈ s, ξ i ω • A i)).trace ∂μ ≤
        Fintype.card n * Real.exp (θ ^ 2 * v / 2) := by
  have := hind.isProbabilityMeasure
  have hθ i : HasSubgaussianMGF (fun ω ↦ θ * ξ i ω) (⟨θ ^ 2, sq_nonneg θ⟩ * c i) μ :=
    (hξ i).const_mul θ
  have hind' : iIndepFun (fun i ω ↦ (θ * ξ i ω) • A i) μ :=
    hind.comp (fun i x ↦ (θ * x) • A i) fun i ↦ by fun_prop
  have hm i : AEMeasurable (fun ω ↦ (θ * ξ i ω) • A i) μ := (hθ i).aemeasurable.smul_const _
  have hH i : ∀ᵐ ω ∂μ, ((θ * ξ i ω) • A i).IsHermitian :=
    ae_of_all _ fun ω ↦ Matrix.IsHermitian.smul (hA i) (IsSelfAdjoint.all _)
  have hexp i := (hθ i).integrable_exp_smul (hA i)
  have hsum ω : θ • ∑ i ∈ s, ξ i ω • A i = 0 + ∑ i ∈ s, (θ * ξ i ω) • A i := by
    simp only [zero_add, Finset.smul_sum, smul_smul]
  simp only [hsum]
  refine ⟨hind'.integrable_re_trace_exp_add_sum hm hH hexp Matrix.isHermitian_zero s,
    (hind'.integral_re_trace_exp_add_sum_le hm hH hexp Matrix.isHermitian_zero s).trans ?_⟩
  rw [zero_add]
  have hsa : IsSelfAdjoint (∑ i ∈ s, (c i : ℝ) • (A i * A i)) :=
    isSelfAdjoint_sum s fun i _ ↦ (IsSelfAdjoint.all _).smul
      (by rw [IsSelfAdjoint, star_mul, (hA i).isSelfAdjoint.star_eq])
  have hle : ∑ i ∈ s, cfc Real.log (∫ ω, NormedSpace.exp ((θ * ξ i ω) • A i) ∂μ) ≤
      algebraMap ℝ (Matrix n n ℂ) (θ ^ 2 * v / 2) := by
    calc ∑ i ∈ s, cfc Real.log (∫ ω, NormedSpace.exp ((θ * ξ i ω) • A i) ∂μ)
        ≤ ∑ i ∈ s, (θ ^ 2 / 2) • ((c i : ℝ) • (A i * A i)) :=
          Finset.sum_le_sum fun i _ ↦ ((hθ i).cfc_log_integral_exp_smul_le (hA i)).trans_eq (by
            change (θ ^ 2 * c i / 2 : ℝ) • (A i * A i) = _
            rw [smul_smul]
            ring_nf)
      _ = (θ ^ 2 / 2) • ∑ i ∈ s, (c i : ℝ) • (A i * A i) := Finset.smul_sum.symm
      _ ≤ (θ ^ 2 / 2) • algebraMap ℝ (Matrix n n ℂ) v := by
          gcongr
          exact hsa.le_algebraMap_norm_self.trans (algebraMap_mono _ hv)
      _ = _ := by
          rw [← algebraMap_smul (Matrix n n ℂ) (θ ^ 2 / 2 : ℝ), smul_eq_mul, ← map_mul]
          ring_nf
  have hsa' : (∑ i ∈ s, cfc Real.log
      (∫ ω, NormedSpace.exp ((θ * ξ i ω) • A i) ∂μ)).IsHermitian :=
    Matrix.isHermitian_iff_isSelfAdjoint.2 (isSelfAdjoint_sum s fun i _ ↦ cfc_predicate Real.log _)
  exact hsa'.re_trace_exp_le_card_mul_exp ((le_algebraMap_iff_spectrum_le hsa'.isSelfAdjoint).1 hle)

omit [Fintype n] [DecidableEq n] in
private theorem isHermitian_sum_smul (hA : ∀ i, (A i).IsHermitian) (x : ι → ℝ) :
    (∑ i ∈ s, x i • A i).IsHermitian :=
  Matrix.isHermitian_iff_isSelfAdjoint.2 (isSelfAdjoint_sum s fun i _ ↦
    (IsSelfAdjoint.all _).smul (Matrix.isHermitian_iff_isSelfAdjoint.1 (hA i)))

/-- **Exponential moments of a matrix series.** Let `ξ i` be independent and sub-Gaussian with the
variance proxies `c i`, let `A i` be fixed Hermitian `d × d` matrices and let
`‖∑ i, c i A i²‖ ≤ v`. Then `𝔼 exp (θ ‖∑ i, ξ i A i‖) ≤ 2 d exp (θ² v / 2)` for all
real `θ`. -/
theorem integral_exp_mul_norm_sum_smul_le [Nonempty n] (hind : iIndepFun ξ μ)
    (hξ : ∀ i, HasSubgaussianMGF (ξ i) (c i) μ) (hA : ∀ i, (A i).IsHermitian)
    (hv : ‖∑ i ∈ s, (c i : ℝ) • (A i * A i)‖ ≤ v) (θ : ℝ) :
    Integrable (fun ω ↦ Real.exp (θ * ‖∑ i ∈ s, ξ i ω • A i‖)) μ ∧
      ∫ ω, Real.exp (θ * ‖∑ i ∈ s, ξ i ω • A i‖) ∂μ ≤
        2 * Fintype.card n * Real.exp (θ ^ 2 * v / 2) := by
  obtain ⟨hi1, h1⟩ := integral_re_trace_exp_smul_sum_le hind hξ hA hv θ
  obtain ⟨hi2, h2⟩ := integral_re_trace_exp_smul_sum_le hind hξ hA hv (-θ)
  have hle ω := exp_mul_norm_le (isHermitian_sum_smul (s := s) hA (ξ · ω)) θ
  have hm : AEStronglyMeasurable (fun ω ↦ Real.exp (θ * ‖∑ i ∈ s, ξ i ω • A i‖)) μ := by
    have hS : AEMeasurable (fun ω ↦ ∑ i ∈ s, ξ i ω • A i) μ :=
      Finset.aemeasurable_fun_sum s fun i _ ↦ (hξ i).aemeasurable.smul_const _
    exact ((hS.norm.const_mul θ).exp).aestronglyMeasurable
  have hint : Integrable (fun ω ↦ Real.exp (θ * ‖∑ i ∈ s, ξ i ω • A i‖)) μ :=
    (hi1.add hi2).mono' hm (ae_of_all _ fun ω ↦ by
      rw [Real.norm_eq_abs, Real.abs_exp]
      exact hle ω)
  refine ⟨hint, (integral_mono hint (hi1.add hi2) hle).trans ?_⟩
  rw [integral_add' hi1 hi2]
  rw [neg_sq] at h2
  linarith

/-- **The tail of a matrix series.** Under the hypotheses of `integral_exp_mul_norm_sum_smul_le`,
`ℙ(‖∑ i, ξ i A i‖ ≥ t) ≤ 2 d exp (-t² / (2 v))` for `t ≥ 0`. -/
theorem measureReal_le_norm_sum_smul_le [Nonempty n] (hind : iIndepFun ξ μ)
    (hξ : ∀ i, HasSubgaussianMGF (ξ i) (c i) μ) (hA : ∀ i, (A i).IsHermitian)
    (hv : ‖∑ i ∈ s, (c i : ℝ) • (A i * A i)‖ ≤ v) {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | t ≤ ‖∑ i ∈ s, ξ i ω • A i‖} ≤
      2 * Fintype.card n * Real.exp (-t ^ 2 / (2 * v)) := by
  have := hind.isProbabilityMeasure
  have hv0 : 0 ≤ v := (norm_nonneg _).trans hv
  have hθ : 0 ≤ t / v := by positivity
  obtain ⟨hint, hle⟩ := integral_exp_mul_norm_sum_smul_le hind hξ hA hv (t / v)
  refine (measure_ge_le_exp_mul_mgf t hθ hint).trans
    ((mul_le_mul_of_nonneg_left hle (Real.exp_pos _).le).trans_eq ?_)
  rw [mul_left_comm, ← Real.exp_add]
  congr 2
  rcases hv0.eq_or_lt with rfl | hv0
  · simp
  · field_simp
    ring

omit [DecidableEq n] in
private theorem log_two_mul_card_pos [Nonempty n] : 0 < Real.log (2 * Fintype.card n) := by
  have : (1 : ℝ) ≤ Fintype.card n := by exact_mod_cast Fintype.card_pos
  exact Real.log_pos (by linarith)

/-- **Rudelson's inequality** for sub-Gaussian coefficients. Under the hypotheses of
`integral_exp_mul_norm_sum_smul_le`, `𝔼 ‖∑ i, ξ i A i‖ ≤ √(2 v log (2 d))`. -/
theorem integral_norm_sum_smul_le_sqrt [Nonempty n] (hind : iIndepFun ξ μ)
    (hξ : ∀ i, HasSubgaussianMGF (ξ i) (c i) μ) (hA : ∀ i, (A i).IsHermitian)
    (hv : ‖∑ i ∈ s, (c i : ℝ) • (A i * A i)‖ ≤ v) :
    ∫ ω, ‖∑ i ∈ s, ξ i ω • A i‖ ∂μ ≤ √(2 * v * Real.log (2 * Fintype.card n)) := by
  have := hind.isProbabilityMeasure
  have hv0 : 0 ≤ v := (norm_nonneg _).trans hv
  set L := Real.log (2 * Fintype.card n)
  have hL : 0 < L := log_two_mul_card_pos
  have hS : Integrable (fun ω ↦ ‖∑ i ∈ s, ξ i ω • A i‖) μ :=
    (integrable_finsetSum s fun i _ ↦ (hξ i).integrable.smul_const (A i)).norm
  refine le_sqrt_of_forall_pos_le_half_mul_add_inv (by positivity) fun θ hθ ↦ ?_
  have hη : 0 < 2 * L * θ := by positivity
  obtain ⟨hint, hle⟩ := integral_exp_mul_norm_sum_smul_le hind hξ hA hv (2 * L * θ)
  have h1 := (convexOn_exp.map_integral_le Real.continuous_exp.continuousOn isClosed_univ
    (ae_of_all _ fun _ ↦ Set.mem_univ _) (hS.const_mul (2 * L * θ)) hint).trans hle
  rw [integral_const_mul, ← Real.exp_log (show (0 : ℝ) < 2 * Fintype.card n by positivity),
    ← Real.exp_add, Real.exp_le_exp] at h1
  refine le_of_mul_le_mul_left (h1.trans_eq ?_) hη
  change L + (2 * L * θ) ^ 2 * v / 2 = _
  field_simp
  ring

/-- **The second moment of a matrix series.** Under the hypotheses of
`integral_exp_mul_norm_sum_smul_le`, `𝔼 ‖∑ i, ξ i A i‖² ≤ 2 v (1 + log (2 d))`. -/
theorem lintegral_norm_sum_smul_sq_le [Nonempty n] (hind : iIndepFun ξ μ)
    (hξ : ∀ i, HasSubgaussianMGF (ξ i) (c i) μ) (hA : ∀ i, (A i).IsHermitian)
    (hv : ‖∑ i ∈ s, (c i : ℝ) • (A i * A i)‖ ≤ v) :
    ∫⁻ ω, ENNReal.ofReal (‖∑ i ∈ s, ξ i ω • A i‖ ^ 2) ∂μ ≤
      ENNReal.ofReal (2 * v * (1 + Real.log (2 * Fintype.card n))) := by
  have := hind.isProbabilityMeasure
  -- for `v = 0` let positive bounds tend to `0`
  have key {w : ℝ} (hw : 0 < w) (hvw : v ≤ w) :
      ∫⁻ ω, ENNReal.ofReal (‖∑ i ∈ s, ξ i ω • A i‖ ^ 2) ∂μ ≤
        ENNReal.ofReal (2 * w * (1 + Real.log (2 * Fintype.card n))) := by
    refine lintegral_ofReal_le_mul_one_add_log ?_ (by positivity) fun r hr ↦ ?_
    · have : (1 : ℝ) ≤ Fintype.card n := by exact_mod_cast Fintype.card_pos
      linarith
    · have h := measureReal_le_norm_sum_smul_le hind hξ hA (hv.trans hvw) (Real.sqrt_nonneg r)
      rw [Real.sq_sqrt hr] at h
      refine (measure_mono fun ω hω ↦ ?_).trans
        ((ofReal_measureReal (μ := μ)).symm.trans_le (ENNReal.ofReal_le_ofReal h))
      exact Real.sqrt_le_iff.2 ⟨norm_nonneg _, le_of_lt hω⟩
  have hlim : Filter.Tendsto
      (fun w ↦ ENNReal.ofReal (2 * w * (1 + Real.log (2 * Fintype.card n))))
      (nhdsWithin v (Set.Ioi v))
      (nhds (ENNReal.ofReal (2 * v * (1 + Real.log (2 * Fintype.card n))))) :=
    ((ENNReal.continuous_ofReal.comp (by fun_prop)).tendsto v).mono_left nhdsWithin_le_nhds
  exact ge_of_tendsto hlim (eventually_nhdsWithin_of_forall fun w hw ↦
    key (((norm_nonneg _).trans hv).trans_lt hw) (le_of_lt hw))

end ProbabilityTheory
