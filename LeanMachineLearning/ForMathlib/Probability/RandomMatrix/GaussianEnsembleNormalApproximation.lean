/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.RandomMatrix.GaussianTraceNormalApproximation
public import TauCeti.Probability.RandomMatrices.GaussianEnsemble.Basic
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.ChangeOfVariables
import LeanMachineLearning.ForMathlib.Probability.Moments.EVarianceLowerSemicontinuity
import LeanMachineLearning.ForMathlib.Probability.Moments.Variance
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Series.Dilated
import TauCeti.Probability.Distributions.Gaussian.Integrable
import TauCeti.Probability.Distributions.Gaussian.Pi
import TauCeti.Probability.RandomMatrices.GaussianEnsemble.LinearStatistic.Basic
import TauCeti.Probability.RandomMatrices.GaussianEnsemble.LinearStatistic.CentralLimit

/-!
# The rate in the central limit theorem for eigenvalue statistics of the GOE and the GUE

Let `X` be the matrix of the Gaussian orthogonal (`β = 1`) or unitary (`β = 2`) ensemble of
dimension `N`, with entries of variance of order `1 / N`, and let `p` be a real polynomial which is
not constant. The standardized law of `tr p(X)` is at Wasserstein distance at most `C / N` from the
normal law, where `C` depends on `p` only.

The second order Poincaré inequality gives a bound of order `1 / (N V)`, where `V` is the variance
of `tr p(X)`. So `V` must be bounded below, for polynomials whose coefficients may have different
signs. In the limit `N → ∞`, the central limit theorem of Tau Ceti identifies the variance as
`(2β)⁻¹ ∑ k aₖ²`, where `aₖ` are the coefficients of `p(2 cos θ)` as a cosine polynomial, and this
is positive. The variance is lower semicontinuous under convergence in distribution, so `V` is
bounded below for large `N`; for each fixed `N` it is positive, because `tr p(t I)` is not constant.

## Main results

* `ProbabilityTheory.exists_pos_le_variance_re_trace_aeval_gaussianEnsemble`: the variances are
  bounded below.
* `ProbabilityTheory.exists_wassersteinEDist_re_trace_aeval_gaussianEnsemble_le`: the rate `C / N`.

## References

* S. Chatterjee, *Fluctuations of eigenvalues and second order Poincaré inequalities*, Probability
  Theory and Related Fields 143 (2009), 1–40.
* R. van Handel, *Probability in High Dimension*, version of December 2016, Example 9.24 and
  Proposition 9.25, for the monomials `X ^ q`.
-/

public section

open MeasureTheory Polynomial TauCeti TauCeti.Probability Finset Filter
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-- The limiting variance `(2β)⁻¹ ∑ k aₖ²` of the central limit theorem is positive. -/
private lemma sum_mul_chebyshevCoeff_sq_pos {p : ℝ[X]} (hd : p.natDegree ≠ 0) :
    0 < ∑ k ∈ Icc 1 p.natDegree, (k : ℝ) * chebyshevCoeff (fun x => p.eval (2 * x)) k ^ 2 := by
  refine (sum_nonneg fun k _ => by positivity).lt_of_ne' fun h => hd ?_
  rw [sum_eq_zero_iff_of_nonneg fun k _ => by positivity] at h
  rw [eq_C_add_sum_chebyshevC p le_rfl, sum_eq_zero fun k hk => ?_, add_zero, natDegree_C]
  have := h (k + 1) (by grind)
  have hk0 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  rw [mul_eq_zero, or_iff_right hk0, sq_eq_zero_iff] at this
  rw [this, zero_div, zero_smul]

/-- The array whose Gaussian ensemble is a multiple of the identity matrix. -/
private lemma gaussianEnsemble_diagonal {β : ℕ} (n : ℕ) (t : ℝ) :
    ∃ g : Fin (n + 1) × Fin (n + 1) → ℝ,
      gaussianEnsemble β (n + 1) g = algebraMap ℝ (Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) t := by
  refine ⟨fun ij => if ij.1 = ij.2 then √(n + 1) * (if β = 1 then (√2)⁻¹ else 1) * t else 0, ?_⟩
  have h1 : ((√(n + 1 : ℝ) : ℝ) : ℂ) ≠ 0 := by
    rw [Complex.ofReal_ne_zero]
    positivity
  have h2 : ((√2 : ℝ) : ℂ) ≠ 0 := by simp
  ext i j
  rw [gaussianEnsemble_apply, Matrix.algebraMap_matrix_apply]
  by_cases hij : i = j <;> by_cases hβ : β = 1 <;>
    simp [hij, hβ, eq_comm] <;> field_simp

private lemma variance_re_trace_aeval_gaussianEnsemble_pos {β : ℕ} (n : ℕ) {p : ℝ[X]}
    (hd : p.natDegree ≠ 0) :
    0 < Var[fun g => (aeval (gaussianEnsemble β (n + 1) g) p).trace.re;
      Measure.pi fun _ => gaussianReal 0 1] := by
  have hF := hasTemperateGrowth_re_trace_aeval_gaussianEnsemble (β := β) (n := n + 1) p
  obtain ⟨t, ht⟩ : ∃ t, p.eval t ≠ p.eval 0 := by
    by_contra! h
    exact hd (natDegree_eq_zero.2 ⟨p.eval 0, Polynomial.funext fun t => by simp [h t]⟩)
  obtain ⟨g, hg⟩ := gaussianEnsemble_diagonal (β := β) n t
  obtain ⟨g', hg'⟩ := gaussianEnsemble_diagonal (β := β) n 0
  refine variance_pos_of_continuous hF.1.continuous
    (hF.memLp_of_isGaussian _ ENNReal.ofNat_ne_top) (x := g) (y := g') ?_
  have hN : ((n : ℝ) + 1) ≠ 0 := by positivity
  simp only [hg, hg',
    aeval_algebraMap_apply, Matrix.trace, Matrix.diag, Matrix.algebraMap_matrix_apply]
  simpa [hN] using ht

/-- **The variances of a linear statistic of the GOE and the GUE are bounded below.** For
`β ∈ {1, 2}` and a real polynomial `p` which is not constant, there is `c > 0` such that the
variance of `tr p(X)` is at least `c` for the matrix `X` of the Gaussian ensemble of every dimension
`N ≥ 1`. The coefficients of `p` may have different signs. -/
theorem exists_pos_le_variance_re_trace_aeval_gaussianEnsemble {β : ℕ} (hβ : β = 1 ∨ β = 2)
    {p : ℝ[X]} (hd : p.natDegree ≠ 0) :
    ∃ c > 0, ∀ n : ℕ, c ≤ Var[fun g => (aeval (gaussianEnsemble β (n + 1) g) p).trace.re;
      Measure.pi fun _ => gaussianReal 0 1] := by
  let P (n : ℕ) := Measure.pi fun _ : Fin (n + 1) × Fin (n + 1) => gaussianReal 0 1
  let Z (n : ℕ) := fun g => (aeval (gaussianEnsemble β (n + 1) g) p).trace.re
  have hZ (n : ℕ) : MemLp (Z n) 2 (P n) :=
    (hasTemperateGrowth_re_trace_aeval_gaussianEnsemble p).memLp_of_isGaussian _
      ENNReal.ofNat_ne_top
  -- the variance `v` of the limit law
  let v := (2 * β : ℝ)⁻¹ * ∑ k ∈ Icc 1 p.natDegree,
    (k : ℝ) * chebyshevCoeff (fun x => p.eval (2 * x)) k ^ 2
  have hv : 0 < v := mul_pos (by rcases hβ with rfl | rfl <;> norm_num)
    (sum_mul_chebyshevCoeff_sq_pos hd)
  have h : TendstoInDistribution (fun n g => Z n g - ∫ g', Z n g' ∂P n) atTop id P
      (gaussianReal 0 v.toNNReal) := by
    have h := gaussianEnsemble_linear_statistic_clt β hβ p P (fun _ => id) fun _ => HasLaw.id
    have hZe (n : ℕ) (g : Fin (n + 1) × Fin (n + 1) → ℝ) : Z n g =
        ∑ i, p.eval ((isHermitian_gaussianEnsemble β (n + 1) g).eigenvalues i) := by
      simp only [Z, trace_aeval_gaussianEnsemble, Complex.ofReal_re]
    have hc (k : ℕ) (hk : k ∈ Icc 1 p.natDegree) : chebyshevCoeff (fun x => p.eval (2 * x)) k =
        2 / Real.pi * ∫ θ in (0 : ℝ)..Real.pi, p.eval (2 * Real.cos θ) * Real.cos (k * θ) := by
      rw [chebyshevCoeff_of_ne_zero _ (by grind)]
      simp only [smul_eq_mul, mul_comm (Real.cos (k * _))]
    simp only [hZe]
    convert h using 3
    exact congrArg _ (sum_congr rfl fun k hk => by rw [hc k hk])
  -- by lower semicontinuity the variances are eventually larger than `v / 2`
  have hlt : ENNReal.ofReal (v / 2) <
      liminf (fun n => evariance (fun g => Z n g - ∫ g', Z n g' ∂P n) (P n)) atTop := by
    refine lt_of_lt_of_le ?_ h.evariance_le_liminf
    rw [← (memLp_id_gaussianReal 2).ofReal_variance_eq, variance_id_gaussianReal,
      Real.coe_toNNReal _ hv.le]
    exact ENNReal.ofReal_lt_ofReal_iff hv |>.2 (half_lt_self hv)
  have hev : ∀ᶠ n in atTop, (Var[Z n; P n])⁻¹ ≤ (v / 2)⁻¹ := by
    filter_upwards [eventually_lt_of_lt_liminf hlt] with n hn
    have hn' := (hZ n).sub (memLp_const (∫ g, Z n g ∂P n))
    replace hn := hn.trans_eq (MemLp.ofReal_variance_eq hn').symm
    refine inv_anti₀ (half_pos hv) ?_
    exact ((ENNReal.ofReal_le_ofReal_iff (variance_nonneg _ _)).1 hn.le).trans_eq
      (variance_sub_const (hZ n).aestronglyMeasurable _)
  -- the remaining finitely many variances are positive
  obtain ⟨C, hC⟩ := IsBoundedUnder.bddAbove_range ⟨(v / 2)⁻¹, eventually_map.2 hev⟩
  have hpos (n : ℕ) : 0 < Var[Z n; P n] := variance_re_trace_aeval_gaussianEnsemble_pos n hd
  have hC' (n : ℕ) : (Var[Z n; P n])⁻¹ ≤ C := hC ⟨n, rfl⟩
  have hC0 : 0 < C := (inv_pos.2 (hpos 0)).trans_le (hC' 0)
  exact ⟨C⁻¹, inv_pos.2 hC0, fun n => inv_le_of_inv_le₀ (hpos n) (hC' n)⟩

/-- **The central limit theorem for eigenvalue statistics of the GOE and the GUE, with rate
`1 / N`.** Let `β ∈ {1, 2}` and let `p` be a real polynomial which is not constant. There is a
constant `C` such that, for every `N ≥ 1`, the standardized law of `tr p(X)`, for the matrix `X` of
the Gaussian ensemble of dimension `N`, is at Wasserstein distance at most `C / N` from
`N(0, 1)`. -/
theorem exists_wassersteinEDist_re_trace_aeval_gaussianEnsemble_le {β : ℕ} (hβ : β = 1 ∨ β = 2)
    {p : ℝ[X]} (hd : p.natDegree ≠ 0) :
    ∃ C : ℝ≥0, ∀ n : ℕ,
      let Z := fun g => (aeval (gaussianEnsemble β (n + 1) g) p).trace.re
      let P := Measure.pi fun _ : Fin (n + 1) × Fin (n + 1) => gaussianReal 0 1
      wassersteinEDist 1 (P.map fun g => (√Var[Z; P])⁻¹ * (Z g - ∫ g', Z g' ∂P))
        (gaussianReal 0 1) ≤ C / (n + 1) := by
  obtain ⟨c, hc, hV⟩ := exists_pos_le_variance_re_trace_aeval_gaussianEnsemble hβ hd
  lift c to ℝ≥0 using hc.le
  obtain ⟨C, hC⟩ :=
    exists_wassersteinEDist_map_standardize_re_trace_aeval_pi_le ℂ p (NNReal.sqrt 2)
  refine ⟨C / c, fun n => ?_⟩
  intro Z P
  let A := (gaussianEnsembleCLM β (n + 1)).toLinearMap
  have hA (g : Fin (n + 1) × Fin (n + 1) → ℝ) : A g = gaussianEnsemble β (n + 1) g :=
    congrFun (coe_gaussianEnsembleCLM β (n + 1)) g
  have hS (g : Fin (n + 1) × Fin (n + 1) → ℝ) : (open scoped Matrix.Norms.Frobenius in ‖A g‖) ≤
      NNReal.sqrt 2 / √(Fintype.card (Fin (n + 1))) * √(∑ i, g i ^ 2) := by
    rw [hA]
    refine le_of_sq_le_sq ?_ (by positivity)
    refine (frobenius_norm_gaussianEnsemble_sq_le g).trans_eq ?_
    rw [mul_pow, div_pow, Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)]
    simp [Real.sq_sqrt (show (0 : ℝ) ≤ n + 1 by positivity)]
  have hc0 : c ≠ 0 := (NNReal.coe_pos.1 hc).ne'
  have h := hC (Fin (n + 1)) _ A c hS hc0
  simp only [hA, Fintype.card_fin, Nat.cast_add_one] at h
  refine (h (hV n)).trans_eq ?_
  rw [ENNReal.coe_div hc0]

end ProbabilityTheory
