/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.RandomMatrix.MarchenkoPasturConvergence
public import TauCeti.Probability.RandomMatrix.SampleCovariance.Concentration
-- The blueprint entry of this file names `marchenkoPastur_ae`, so the root module must import it.
public import TauCeti.Probability.RandomMatrix.SampleCovariance.MarchenkoPastur -- shake: keep

/-!
# The Marchenko--Pastur law almost surely, for entries with different laws

Tau Ceti's `TauCeti.Probability.marchenkoPastur_ae` proves almost sure convergence for the corners
of one infinite array of independent entries with a common law, real or complex, with two moments.
This file treats real entries whose laws may differ, with bounded fourth moments, and matrices of
different sizes that are related in any way.

For independent rows, Tau Ceti's concentration of the spectral distribution function
(`TauCeti.Probability.ae_tendsto_spectralMeasure_sampleCovariance_iff_tendsto_expected`) reduces
almost sure convergence to convergence of the expected spectral measures. The latter follows from
the convergence in mean of `MarchenkoPasturConvergence`.

## Main results

* `ProbabilityTheory.tendsto_expectedCovarianceSpectralMeasure_of_tendsto_integral_norm`
* `ProbabilityTheory.toFiniteMeasure_spectralMeasure_sampleCovariance_ofReal`
* `ProbabilityTheory.ae_tendsto_empiricalFiniteMeasure_marchenkoPastur`

## References

* F. Krzakala and L. Zdeborová, *Statistical Physics Methods in Optimization and Machine
  Learning*, Exercise 3.1.
* Z. Bai and J. Silverstein, *Spectral analysis of large dimensional random matrices*, 2010,
  Chapter 3.
-/

@[expose] public section

open TauCeti.Probability
open MeasureTheory Filter Matrix
open scoped NNReal Topology Matrix BoundedContinuousFunction

namespace ProbabilityTheory

/-- If every bounded continuous spectral statistic of sample covariance matrices converges in mean
to its integral against `μ`, then the expected spectral measures converge weakly to `μ`. -/
theorem tendsto_expectedCovarianceSpectralMeasure_of_tendsto_integral_norm {K 𝕜 : Type*}
    [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] {l : Filter K} {Ω m n : K → Type*}
    [∀ k, MeasurableSpace (Ω k)] {P : ∀ k, Measure (Ω k)} [∀ k, IsProbabilityMeasure (P k)]
    [∀ k, Fintype (m k)] [∀ k, DecidableEq (m k)] [∀ k, Nonempty (m k)] [∀ k, Fintype (n k)]
    {X : ∀ k, Ω k → Matrix (m k) (n k) 𝕜} (hX : ∀ k, AEMeasurable (X k) (P k))
    {μ : ProbabilityMeasure ℝ}
    (h : ∀ f : ℝ →ᵇ ℝ, Tendsto (fun k => ∫ ω, ‖∫ x, f x ∂((X k ω).sampleCovariance.spectralMeasure
      (isHermitian_sampleCovariance _) : Measure ℝ) - ∫ x, f x ∂(μ : Measure ℝ)‖ ∂P k) l (𝓝 0)) :
    Tendsto (fun k => expectedCovarianceSpectralMeasure (hX k)) l (𝓝 μ) := by
  refine ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.2 fun f =>
    tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _) (fun k => ?_) (h f))
  have hi := integral_sub (integrable_integral_spectralMeasure_sampleCovariance (hX k) f)
    (integrable_const (μ := P k) (∫ x, f x ∂(μ : Measure ℝ)))
  rw [integral_const, probReal_univ, one_smul] at hi
  rw [integral_expectedCovarianceSpectralMeasure (hX k) (f.integrable _), ← hi]
  exact norm_integral_le_integral_norm _

/-- For a real data matrix `y`, seen as a complex one, Tau Ceti's spectral measure of the sample
covariance matrix is the empirical measure of the eigenvalues of `y yᵀ / N`. -/
theorem toFiniteMeasure_spectralMeasure_sampleCovariance_ofReal {m n : Type*} [Fintype m]
    [DecidableEq m] [Nonempty m] [Fintype n] (y : m × n → ℝ) :
    ((Matrix.of fun i j => (y (i, j) : ℂ)).sampleCovariance.spectralMeasure
      (isHermitian_sampleCovariance _)).toFiniteMeasure =
        empiricalFiniteMeasure
          (isHermitian_smul_mul_transpose_ofReal ((Fintype.card n : ℝ)⁻¹) y).eigenvalues := by
  have hstar : (Matrix.of fun i j => (y (i, j) : ℂ))ᴴ = (Matrix.of fun i j => (y (i, j) : ℂ))ᵀ := by
    ext i j
    simp
  have hA : (Matrix.of fun i j => (y (i, j) : ℂ)).sampleCovariance =
      (((Fintype.card n : ℝ)⁻¹ : ℝ) : ℂ) • ((Matrix.of fun i j => (y (i, j) : ℂ)) *
        (Matrix.of fun i j => (y (i, j) : ℂ))ᵀ) := by
    rw [sampleCovariance_def, hstar, one_div, Complex.coe_smul]
  rw [spectralMeasure_def, toFiniteMeasure_empiricalMeasureOfFintype]
  congr 2

variable {m n : ℕ → Type*} [∀ k, Fintype (m k)] [∀ k, DecidableEq (m k)] [∀ k, Fintype (n k)]

/-- If `N_k` grows fast enough for `∑ exp (-a N_k)` to converge for every `a > 0` and `M_k / N_k`
has a positive limit, then `∑ exp (-a M_k)` converges as well. -/
private theorem summable_exp_neg_mul_of_tendsto_div {M N : ℕ → ℝ} {α : ℝ} (hα : 0 < α)
    (hN : ∀ k, 0 ≤ N k) (hsum : ∀ a : ℝ, 0 < a → Summable fun k => Real.exp (-a * N k))
    (hratio : Tendsto (fun k => M k / N k) atTop (𝓝 α)) {a : ℝ} (ha : 0 < a) :
    Summable fun k => Real.exp (-a * M k) := by
  refine (hsum (a * (α / 2)) (by positivity)).of_norm_bounded_eventually_nat ?_
  filter_upwards [hratio.eventually (lt_mem_nhds (half_lt_self hα))] with k hk
  have hN0 : 0 < N k := (hN k).lt_of_ne fun h => by
    rw [← h, div_zero] at hk
    linarith
  rw [Real.norm_of_nonneg (Real.exp_nonneg _), Real.exp_le_exp]
  nlinarith [(lt_div_iff₀ hN0).1 hk]

/-- **The Marchenko--Pastur law, almost surely** (Krzakala--Zdeborová, Exercise 3.1): with
probability one, the empirical spectral measures of `X Xᵀ / N` converge weakly to the
Marchenko--Pastur law of ratio `α`. The entries of each matrix are independent, but their laws may
differ, and the matrices of different sizes may depend on each other in any way. -/
theorem ae_tendsto_empiricalFiniteMeasure_marchenkoPastur {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : (k : ℕ) → Ω → m k × n k → ℝ}
    {ν : (k : ℕ) → m k × n k → Measure ℝ} [∀ k q, IsProbabilityMeasure (ν k q)]
    (h1 : ∀ k q, ∫ y, y ∂ν k q = 0) (h2 : ∀ k q, ∫ y, y ^ 2 ∂ν k q = 1)
    (h4 : ∀ k q, MemLp (fun y => y) 4 (ν k q)) {κ : ℝ} (hκ : 0 ≤ κ)
    (hmom : ∀ k q, ∫ y, y ^ 4 ∂ν k q ≤ 3 + κ) (hlaw : ∀ k, HasLaw (X k) (Measure.pi (ν k)) P)
    {α : ℝ≥0} (hα : 0 < α)
    (hsum : ∀ a : ℝ, 0 < a → Summable fun k => Real.exp (-a * Fintype.card (n k)))
    (hratio : Tendsto (fun k => (Fintype.card (m k) : ℝ) / Fintype.card (n k)) atTop
      (𝓝 (α : ℝ))) :
    ∀ᵐ ω ∂P, Tendsto (fun k => empiricalFiniteMeasure
      (isHermitian_smul_mul_transpose_ofReal ((Fintype.card (n k) : ℝ)⁻¹) (X k ω)).eigenvalues)
      atTop (𝓝 (marchenkoPastur α).toProbabilityMeasure.toFiniteMeasure) := by
  have : IsProbabilityMeasure P := (hlaw 0).isProbabilityMeasure
  have hα0 : (0 : ℝ) < α := hα
  have hN : Tendsto (fun k => Fintype.card (n k)) atTop atTop := by
    have he := Real.tendsto_exp_comp_nhds_zero.mp ((hsum 1 one_pos).tendsto_atTop_zero)
    apply (tendsto_natCast_atTop_iff (R := ℝ)).mp
    simpa only [neg_one_mul, tendsto_neg_atBot_iff] using he
  -- drop the finitely many matrices without rows
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.1 (hratio.eventually (lt_mem_nhds hα0))
  have hne (k : ℕ) : Nonempty (m (k + k₀)) := Fintype.card_pos_iff.1 <|
    Nat.pos_of_ne_zero fun h => by simpa [h] using hk₀ (k + k₀) (Nat.le_add_left _ _)
  let C (k : ℕ) (y : m (k + k₀) × n (k + k₀) → ℝ) : Matrix (m (k + k₀)) (n (k + k₀)) ℂ :=
    Matrix.of fun i j => (y (i, j) : ℂ)
  have hC (k : ℕ) : Measurable (C k) := .of_eval_matrix _ fun i j => by
    simp only [C, Matrix.of_apply]
    fun_prop
  have hmeas (k : ℕ) : AEMeasurable (fun ω => C k (X (k + k₀) ω)) P :=
    (hC k).comp_aemeasurable (hlaw _).aemeasurable
  have hrows (k : ℕ) : iIndepFun (fun i ω => (C k (X (k + k₀) ω)).row i) P :=
    (((hasLaw_pi_iff.1 (hlaw (k + k₀))).1).comp (fun _ y => (y : ℂ))
      fun _ => Complex.measurable_ofReal).matrix_row fun i j =>
        Complex.measurable_ofReal.comp_aemeasurable
          ((hasLaw_pi_iff.1 (hlaw (k + k₀))).2 (i, j)).aemeasurable
  have hexp := tendsto_expectedCovarianceSpectralMeasure_of_tendsto_integral_norm hmeas
    (μ := (marchenkoPastur α).toProbabilityMeasure) fun f => by
      have h := (tendsto_add_atTop_iff_nat k₀).2
        (tendsto_integral_norm_integral_eigenvalues_sub_marchenkoPastur h1 h2 h4 hκ hmom hα hN
          hratio f.continuous f.norm_coe_le_norm)
      refine h.congr fun k => ?_
      simp only [← toFiniteMeasure_spectralMeasure_sampleCovariance_ofReal]
      refine ((hlaw (k + k₀)).integral_comp ?_).symm
      exact ((aestronglyMeasurable_integral_spectralMeasure_sampleCovariance (hC k).aemeasurable
        f).sub aestronglyMeasurable_const).norm
  have hae := (ae_tendsto_spectralMeasure_sampleCovariance_iff_tendsto_expected hmeas hrows
    fun a ha => (summable_nat_add_iff k₀).2 (summable_exp_neg_mul_of_tendsto_div hα0
      (fun _ => Nat.cast_nonneg _) hsum hratio ha)).2 hexp
  filter_upwards [hae] with ω hω
  refine (tendsto_add_atTop_iff_nat k₀).1 ?_
  simpa only [Function.comp_def, C, toFiniteMeasure_spectralMeasure_sampleCovariance_ofReal] using
    (ProbabilityMeasure.tendsto_nhds_iff_toFiniteMeasure_tendsto_nhds atTop).1 hω

end ProbabilityTheory
