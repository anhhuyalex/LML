/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Algebra.Order.BigOperators.MonomialBound
import LeanMachineLearning.ForMathlib.Analysis.Normed.Group.SummableNormConvergence
import LeanMachineLearning.ForMathlib.Probability.Exchangeable.GhirlandaGuerra.MomentConvergence
import LeanMachineLearning.ForMathlib.Probability.Exchangeable.GhirlandaGuerra.RandomMeasure
import LeanMachineLearning.ForMathlib.Probability.Gibbs.AnnealedReplicaSymmetry
import LeanMachineLearning.SpinGlasses.Panchenko.ParisiFormula.ConcentrationAtDifferentiability
public import LeanMachineLearning.SpinGlasses.Panchenko.ParisiFormula.ParisiDifferentiability
public import LeanMachineLearning.SpinGlasses.Panchenko.ParisiFormula.ParisiFunctionalOfLaw
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.FiniteTilted
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Units
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.IntegrationByParts.GaussianVector
public import LeanMachineLearning.ForMathlib.Probability.Exchangeable.GhirlandaGuerra.MomentCriterion
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
import LeanMachineLearning.ForMathlib.Analysis.Calculus.SeriesWithinSet
import LeanMachineLearning.ForMathlib.Analysis.Cesaro
import LeanMachineLearning.ForMathlib.LinearAlgebra.Matrix.PosSemidef
import LeanMachineLearning.ForMathlib.LinearAlgebra.Matrix.PosSemidefPowerSeries
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Replica.FiniteReplicaTilted
import LeanMachineLearning.ForMathlib.Probability.Exchangeable.GramArrayLaw
import LeanMachineLearning.ForMathlib.Probability.Gibbs.Gaussian.CovarianceDependence
import LeanMachineLearning.ForMathlib.Probability.Gibbs.Gaussian.FreeEnergyComparison
import LeanMachineLearning.SpinGlasses.Basic
import LeanMachineLearning.SpinGlasses.Panchenko.ParisiFormula.ParisiFormula
import LeanMachineLearning.SpinGlasses.Panchenko.ParisiFormula.WeightedSetInterpolation
import LeanMachineLearning.SpinGlasses.Panchenko.RuelleCascade.OverlapLawExistence

/-!
# Generic mixed `p`-spin models

Consider the mixed `p`-spin models with the covariances `N ∑ₚ c p R^p`. The Parisi formula is
differentiable in every coefficient. So, without any perturbation of the Hamiltonian, the moment
`𝔼⟨R₁₂^p⟩` converges and the Ghirlanda–Guerra identities with the function `x^p` hold in the limit,
for every `p` with `c p ≠ 0`. The model is called generic if the constants and these functions `x^p`
have a dense span in `C([-1, 1], ℝ)`. Then the law of the overlap array converges, and the Parisi
formula is the value of the Parisi functional at the limit law of one overlap.

The coefficients may depend on `N`, if they converge to `c`. This covers the Hamiltonian `H_N` of
the model and the Hamiltonian `H'_N` of the cavity method with one proof.

## Main declarations

* `SpinGlasses.tendsto_inv_mul_integral_log_sum_exp_parisiInfimum_of_tendsto`: the Parisi formula
  for coefficients that depend on `N`.
* `SpinGlasses.tendsto_integral_overlap_pow_and_defect`: the moments of the overlap (Corollary 3.1)
  and the Ghirlanda–Guerra identities (Corollary 3.2).
* `SpinGlasses.tendsto_div_sqrt_integral_integral_abs_sub_mixed_pSpin`: the terms of the energy are
  concentrated (Theorem 3.8).
* `SpinGlasses.exists_tendsto_overlap_array`: the overlap arrays converge (Corollary 3.3, Lemma
  3.6).
* `SpinGlasses.parisiFunctionalOfLaw_eq_parisiInfimum_of_tendsto_overlap_array`: the value of the
  Parisi functional at the limit law (Corollary 3.4).
* `SpinGlasses.exists_overlap_law_tendsto_and_parisiFunctionalOfLaw_eq_parisiInfimum`: all the
  properties of a generic model together.
* `SpinGlasses.dense_span_monomials_of_forall_ne_zero`: a model with `c p ≠ 0` for all `p ≥ 1` is
  generic.

## References

* [D. Panchenko, *The Sherrington-Kirkpatrick Model*, Springer, 2013], Section 3.7.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set Topology

namespace SpinGlasses

open scoped IsingPerturbation

/-- If `∑ₚ |a N p - c p| → 0` and `c p ≠ 0`, then `a N p / c p → 1`. -/
theorem tendsto_div_of_tendsto_tsum_abs_sub {c : ℕ → ℝ} {a : ℕ → ℕ → ℝ}
    (hs : ∀ N, Summable fun q => |a N q - c q|)
    (hlim : Tendsto (fun N => ∑' p, |a N p - c p|) atTop (𝓝 0)) {p : ℕ} (hcp : c p ≠ 0) :
    Tendsto (fun N => a N p / c p) atTop (𝓝 1) := by
  have h : Tendsto (fun N => a N p) atTop (𝓝 (c p)) :=
    tendsto_apply_of_tendsto_tsum_norm_sub (f := a) (g := c) hs hlim p
  simpa [hcp] using h.div_const (c p)

/-- Let `∑ₚ |a N p - c p| → 0` and `c p > 0`. Then, for large `N`, the terms of order `q ≠ p` of the
power series with the coefficients `N a N q` have a sum of at most
`2 (∑ |c q| + 1) N (a N p / c p)` on `[-1, 1]`. -/
theorem eventually_natCast_mul_tsum_update_zero_le {c : ℕ → ℝ} {a : ℕ → ℕ → ℝ}
    (hcs : Summable c) (ha : ∀ N, Summable (a N))
    (hlim : Tendsto (fun N => ∑' p, |a N p - c p|) atTop (𝓝 0)) {p : ℕ} (hcp : 0 < c p) :
    ∀ᶠ N : ℕ in atTop, ∀ x ∈ Icc (-1 : ℝ) 1,
      N * ∑' q, Function.update (a N) p 0 q * x ^ q ≤
        2 * (∑' q, |c q| + 1) * (N * (a N p / c p)) := by
  have hs : ∀ N, Summable fun q => |a N q - c q| := fun N => ((ha N).sub hcs).abs
  have h1 := tendsto_div_of_tendsto_tsum_abs_sub hs hlim hcp.ne'
  filter_upwards [h1.eventually_const_lt (u := 1 / 2) (by norm_num),
    hlim.eventually_le_const one_pos] with N h1 h2 x hx
  have h3 : ∑' q, |a N q| ≤ ∑' q, |c q| + 1 :=
    (tsum_norm_le_tsum_norm_add_tsum_norm_sub (f := a N) (g := c) hcs.abs (hs N)).trans
      (add_le_add_right h2 _)
  have h4 : |∑' q, Function.update (a N) p 0 q * x ^ q| ≤ ∑' q, |a N q| :=
    abs_tsum_mul_pow_le _ (ha N).abs (fun q => by
      rcases eq_or_ne q p with rfl | hq
      · simp
      · simp [hq]) hx
  have h5 : 0 ≤ ∑' q, |c q| := tsum_nonneg fun _ => abs_nonneg _
  have h6 : ∑' q, |c q| + 1 ≤ (∑' q, |c q| + 1) * (2 * (a N p / c p)) :=
    le_mul_of_one_le_right (by linarith) (by linarith)
  calc (N : ℝ) * ∑' q, Function.update (a N) p 0 q * x ^ q
      ≤ N * ((∑' q, |c q| + 1) * (2 * (a N p / c p))) :=
        mul_le_mul_of_nonneg_left ((le_abs_self _).trans (h4.trans (h3.trans h6))) N.cast_nonneg
    _ = 2 * (∑' q, |c q| + 1) * (N * (a N p / c p)) := by ring

section Limit

variable {c : ℕ → ℝ} (hc0 : ∀ p, 0 ≤ c p) (hc00 : c 0 = 0) (hc : Summable fun p : ℕ => p * c p)

include hc0 hc00 hc

variable {cN : ℕ → ℕ → ℝ} (hcN : ∀ N, Summable (cN N))
  (hlim : Tendsto (fun N => ∑' p, |cN N p - c p|) atTop (𝓝 0))

include hcN hlim

/-- **The Parisi formula for models with coefficients that depend on the size.** Let the
coefficients `cN N p` converge to `c p`, in the sense `∑ₚ |cN N p - c p| → 0`. If `H N` are centered
Gaussian Hamiltonians on `{-1, 1}^N` with the covariances `N ∑ₚ cN N p R^p`, then the free energy
converges to the Parisi formula with the coefficients `c p`. -/
theorem tendsto_inv_mul_integral_log_sum_exp_parisiInfimum_of_tendsto {Ω : ℕ → Type*}
    [∀ N, MeasurableSpace (Ω N)] {μ : ∀ N, Measure (Ω N)} {H : ∀ N, Ω N → (Fin N → ℤˣ) → ℝ}
    (hH : ∀ᶠ N in atTop, HasGaussianLaw (fun ω σ => H N ω σ) (μ N))
    (hH0 : ∀ᶠ N in atTop, ∀ σ, ∫ ω, H N ω σ ∂μ N = 0)
    (hHc : ∀ᶠ N : ℕ in atTop, ∀ σ τ, ∫ ω, H N ω σ * H N ω τ ∂μ N =
      N * ∑' p, cN N p * overlap[N, σ, τ] ^ p) :
    Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * ∫ ω, Real.log (∑ σ, Real.exp (H N ω σ)) ∂μ N) atTop
      (𝓝 parisiInfimum[c]) := by
  have hcs : Summable c := summable_of_summable_natCast_mul hc0 hc
  obtain ⟨C, hC, hCe⟩ : ∃ C : ∀ N : ℕ, Matrix (Fin N → ℤˣ) (Fin N → ℤˣ) ℝ,
      (∀ N, (C N).PosSemidef) ∧ ∀ N σ τ, C N σ τ = N * ∑' p, c p * overlap[N, σ, τ] ^ p :=
    ⟨_, posSemidef_natCast_mul_tsum_overlap hc0 hcs, fun _ _ _ => rfl⟩
  have key := tendsto_inv_mul_integral_log_sum_exp_parisiInfimum_of_tsum hc0 hc00 hc
    (Ω := fun N => EuclideanSpace ℝ (Fin N → ℤˣ)) (H := fun N ω σ => ω σ)
    (fun N _ => hasGaussianLaw_ofLp_multivariateGaussian (C N))
    (fun N _ => TauCeti.Probability.integral_eval_multivariateGaussian 0 _)
    fun N _ σ τ => (integral_mul_eval_multivariateGaussian (hC N) σ τ).trans (hCe N σ τ)
  rw [← tendsto_sub_nhds_zero_iff] at key
  rw [← tendsto_sub_nhds_zero_iff]
  have hdiff := squeeze_zero_norm' (t₀ := atTop) (f := fun N : ℕ =>
    (N : ℝ)⁻¹ * ∫ ω, Real.log (∑ σ, Real.exp (H N ω σ)) ∂μ N -
      (N : ℝ)⁻¹ * ∫ ω, Real.log (∑ σ, Real.exp (ω σ)) ∂multivariateGaussian 0 (C N)) ?_ hlim
  · simpa only [sub_add_sub_cancel, add_zero] using hdiff.add key
  filter_upwards [hH, hH0, hHc, eventually_gt_atTop 0] with N hH hH0 hHc hN
  have h := abs_integral_log_sum_exp_sub_le_of_covariance (δ := N * ∑' p, |cN N p - c p|)
    (Y := fun σ ω => H N ω σ)
    (hasGaussianLaw_ofLp_multivariateGaussian _) hH
    (TauCeti.Probability.integral_eval_multivariateGaussian 0 _) hH0
    (fun σ τ => by
      have hsum {b : ℕ → ℝ} (hb : Summable b) :=
        summable_mul_pow_of_mem_Icc hb.abs (overlap_mem_Icc σ τ) fun p => p
      rw [integral_mul_eval_multivariateGaussian (hC N), hHc, hCe, ← mul_sub]
      simp only [abs_mul, Nat.abs_cast, ← (hsum (hcN N)).tsum_sub (hsum hcs), ← sub_mul]
      exact mul_le_mul_of_nonneg_left (abs_tsum_mul_pow_le _ ((hcN N).sub hcs).abs
        (fun p => le_rfl) (overlap_mem_Icc σ τ)) N.cast_nonneg) 0
  simp only [Pi.zero_apply, add_zero] at h
  rw [← mul_sub, norm_mul, norm_inv, Real.norm_natCast]
  exact (inv_mul_le_iff₀ (by positivity)).2 h

variable (hcN0 : ∀ N p, 0 ≤ cN N p)

include hcN0

omit hcN0 in
/-- The Parisi formula for the models in which the coefficient of order `p` is multiplied by
`x² / c p`, normalized by `N cN N p / c p`. -/
private lemma tendsto_integral_log_sum_exp_update_sq_div {p : ℕ} (hp : p ≠ 0) (hcp : c p ≠ 0)
    (x : ℝ) {K : ∀ N : ℕ, Matrix (Fin N → ℤˣ) (Fin N → ℤˣ) ℝ}
    (hK : ∀ᶠ N in atTop, (K N).PosSemidef) (hKc : ∀ᶠ N in atTop, ∀ σ τ, K N σ τ =
      N * ∑' q, Function.update (cN N) p (x ^ 2 * (cN N p / c p)) q * overlap[N, σ, τ] ^ q) :
    Tendsto (fun N : ℕ => (∫ ω, Real.log (∑ σ, Real.exp (ω σ)) ∂multivariateGaussian 0 (K N)) /
      (N * (cN N p / c p))) atTop (𝓝 parisiInfimum[Function.update c p (x ^ 2)]) := by
  have hs : ∀ N, Summable fun q => |cN N q - c q| := fun N =>
    ((hcN N).sub (summable_of_summable_natCast_mul hc0 hc)).abs
  have hcNp := tendsto_div_of_tendsto_tsum_abs_sub hs hlim hcp
  have key := tendsto_inv_mul_integral_log_sum_exp_parisiInfimum_of_tendsto
    (c := Function.update c p (x ^ 2))
    (cN := fun N => Function.update (cN N) p (x ^ 2 * (cN N p / c p)))
    ((Function.forall_update_iff c fun _ y => 0 ≤ y).2 ⟨sq_nonneg x, fun q _ => hc0 q⟩)
    (by rw [Function.update_of_ne hp.symm, hc00])
    (by
      simp only [Function.apply_update (fun (q : ℕ) y => (q : ℝ) * y) c p]
      exact hc.update p _) (fun N => (hcN N).update p _)
    (tendsto_tsum_norm_update_sub_update (f := cN) (g := c) hs hlim
      (by simpa using hcNp.const_mul (x ^ 2)) p)
    (Ω := fun N => EuclideanSpace ℝ (Fin N → ℤˣ)) (H := fun N ω σ => ω σ)
    (.of_forall fun N => hasGaussianLaw_ofLp_multivariateGaussian (K N))
    (.of_forall fun N => TauCeti.Probability.integral_eval_multivariateGaussian 0 _)
    ((hK.and hKc).mono fun N hN σ τ =>
      (integral_mul_eval_multivariateGaussian hN.1 σ τ).trans (hN.2 σ τ))
  have h := key.mul (hcNp.inv₀ one_ne_zero)
  rw [inv_one, mul_one] at h
  refine h.congr fun N => ?_
  simp only [div_eq_mul_inv, mul_inv]
  ring

/-- **The moments of the overlap and the Ghirlanda–Guerra identities without a perturbation**
(Panchenko, Corollaries 3.1 and 3.2, and Lemma 3.6). Let `H N` be centered Gaussian Hamiltonians on
`{-1, 1}^N` with the covariances `N ∑ₚ cN N p R^p`, where `∑ₚ |cN N p - c p| → 0`. Let `p ≥ 1` with
`c p ≠ 0`. Then `𝔼⟨R₁₂^p⟩` converges, and the limit depends only on `p` and on the coefficients
`c`: it is `1 - P' / √(c p)`, where `P'` is the derivative of the Parisi formula in the parameter
`√(c p)`. The Ghirlanda–Guerra identities with the function `x^p` hold asymptotically, for all
functions `Φ N` of the replicas with `|Φ N| ≤ 1`. -/
theorem tendsto_integral_overlap_pow_and_defect {p : ℕ} (hp : p ≠ 0) (hcp : c p ≠ 0)
    {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)] {μ : ∀ N, Measure (Ω N)}
    {H : ∀ N, Ω N → (Fin N → ℤˣ) → ℝ}
    (hH : ∀ᶠ N in atTop, HasGaussianLaw (fun ω σ => H N ω σ) (μ N))
    (hH0 : ∀ᶠ N in atTop, ∀ σ, ∫ ω, H N ω σ ∂μ N = 0)
    (hHc : ∀ᶠ N : ℕ in atTop, ∀ σ τ, ∫ ω, H N ω σ * H N ω τ ∂μ N =
      N * ∑' p, cN N p * overlap[N, σ, τ] ^ p) :
    Tendsto (fun N => ∫ ω, ∫ σ, overlap[N, σ 0, σ 1] ^ p
      ∂(Measure.pi fun _ : Fin 2 => Measure.count.tilted (H N ω)) ∂μ N) atTop
      (𝓝 (1 - deriv (fun t : ℝ => parisiInfimum[Function.update c p (t ^ 2)]) √(c p) / √(c p))) ∧
    ∀ {R : Type*} [Fintype R] [DecidableEq R] (r₀ : R) {Φ : ∀ N, (R → Fin N → ℤˣ) → ℝ},
      (∀ N σ, |Φ N σ| ≤ 1) → Tendsto (fun N =>
        (∫ ω, ∫ σ, Φ N (fun r => σ (some r)) *
          (∑ r ∈ Finset.univ.erase r₀, overlap[N, σ (some r₀), σ (some r)] ^ p -
            Fintype.card R * overlap[N, σ (some r₀), σ none] ^ p)
              ∂(Measure.pi fun _ : Option R => Measure.count.tilted (H N ω)) ∂μ N) +
        (∫ ω, ∫ σ, Φ N σ ∂(Measure.pi fun _ : R => Measure.count.tilted (H N ω)) ∂μ N) *
          ∫ ω, ∫ σ, overlap[N, σ 0, σ 1] ^ p
            ∂(Measure.pi fun _ : Fin 2 => Measure.count.tilted (H N ω)) ∂μ N) atTop (𝓝 0) := by
  have hcp0 : 0 < c p := (hc0 p).lt_of_ne' hcp
  have ht : 0 < √(c p) := Real.sqrt_pos.2 hcp0
  have hcs : Summable c := summable_of_summable_natCast_mul hc0 hc
  have hs : ∀ N, Summable fun q => |cN N q - c q| := fun N => ((hcN N).sub hcs).abs
  have hcNp := tendsto_div_of_tendsto_tsum_abs_sub hs hlim hcp
  let n : ℕ → ℝ := fun N => N * (cN N p / c p)
  have hn : Tendsto n atTop atTop := tendsto_natCast_atTop_atTop.atTop_mul_pos one_pos hcNp
  -- the other terms of the energy, and the kernel of the term of order `p`
  let D : ∀ N : ℕ, Matrix (Fin N → ℤˣ) (Fin N → ℤˣ) ℝ := fun N => Matrix.of fun σ τ =>
    (N : ℝ) * ∑' q, Function.update (cN N) p 0 q * overlap[N, σ, τ] ^ q
  let C : ∀ N : ℕ, Matrix (Fin N → ℤˣ) (Fin N → ℤˣ) ℝ := fun N =>
    Matrix.of fun σ τ => overlap[N, σ, τ] ^ p
  have hD : ∀ N, (D N).PosSemidef := fun N => posSemidef_natCast_mul_tsum_overlap
    ((Function.forall_update_iff (cN N) fun _ y => 0 ≤ y).2 ⟨le_rfl, fun q _ => hcN0 N q⟩)
    ((hcN N).update p 0) N
  have hC : ∀ N, (C N).PosSemidef := fun N =>
    (Matrix.posSemidef_of_const_mul_dotProduct (fun (σ : Fin N → ℤˣ) i => ((σ i : ℤ) : ℝ))
      (c := (N : ℝ)⁻¹) (by positivity)).map_pow p
  have hC1 : ∀ᶠ N in atTop, ∀ σ, C N σ σ = 1 := (eventually_gt_atTop 0).mono fun N hN σ => by
    exact (congrArg (· ^ p) (inv_mul_units_dotProduct_self (by simp) (by positivity) σ)).trans
      (one_pow p)
  -- the covariance of the model in which the coefficient of order `p` is multiplied by `x²/c p`
  have hcov : ∀ (x : ℝ) N σ τ, D N σ τ + x ^ 2 * n N * C N σ τ =
      N * ∑' q, Function.update (cN N) p (x ^ 2 * (cN N p / c p)) q * overlap[N, σ, τ] ^ q :=
    fun x N σ τ => by
      rw [← tsum_update_zero_mul_pow_add
        (summable_mul_pow_of_mem_Icc (hcN N).abs (overlap_mem_Icc σ τ) id), mul_add]
      exact congrArg _ (by simp only [n, C, Matrix.of_apply]; ring)
  have hPx := fun x : ℝ => tendsto_integral_log_sum_exp_update_sq_div hc0 hc00 hc hcN hlim hp hcp x
    (K := fun N => D N + (x ^ 2 * n N) • C N) ((hn.eventually_ge_atTop 0).mono fun N hN =>
      (hD N).add ((hC N).smul (by positivity))) (.of_forall (hcov x))
  have hκ : ∀ᶠ N in atTop, ∀ σ, D N σ σ ≤ 2 * (∑' q, |c q| + 1) * n N :=
    (eventually_natCast_mul_tsum_update_zero_le hcs hcN hlim hcp0).mono fun N h σ =>
      h _ (overlap_mem_Icc σ σ)
  have hHc' : ∀ᶠ N in atTop, ∀ σ τ, ∫ ω, H N ω σ * H N ω τ ∂μ N =
      D N σ τ + √(c p) ^ 2 * n N * C N σ τ := hHc.mono fun N h σ τ => (h σ τ).trans <| by
    rw [hcov, Real.sq_sqrt hcp0.le, mul_div_cancel₀ _ hcp, Function.update_eq_self]
  have hd := differentiable_parisiInfimum_update_sq hc0 hc00 hc hp √(c p)
  refine ⟨?_, fun {R} _ _ r₀ Φ hΦ => tendsto_gibbs_replica_defect_of_differentiableAt hD hC hC1 hκ
    hn hPx ht hd hH hH0 hHc' r₀ hΦ⟩
  have h := ((tendsto_mul_integral_covariance_sub_deriv hD hC (hn.eventually_gt_atTop 0) hPx hd hH
    hH0 hHc').div_const √(c p)).const_sub 1
  refine h.congr' ?_
  filter_upwards [hC1, hH] with N h1 hH
  rw [mul_div_cancel_left₀ _ ht.ne']
  simp only [h1]
  have := hH.isProbabilityMeasure
  rw [integral_integral_const_sub_pi_count_tilted (fun σ => (hH.eval σ).aemeasurable) 1
    fun σ : Fin 2 → Fin N → ℤˣ => C N (σ 0) (σ 1), sub_sub_cancel]
  rfl

/-- The statement of `exists_tendsto_overlap_array` for Hamiltonians that are measurable. -/
private theorem exists_tendsto_overlap_array_of_measurable (hG : Dense (Submodule.span ℝ
      monomials[{p : ℕ | p = 0 ∨ c p ≠ 0}] : Set C(Icc (-1 : ℝ) 1, ℝ)))
    {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)] {μ : ∀ N, Measure (Ω N)}
    {H : ∀ N, Ω N → (Fin N → ℤˣ) → ℝ} (hHm : ∀ᶠ N in atTop, ∀ σ, Measurable fun ω => H N ω σ)
    (hH : ∀ᶠ N in atTop, HasGaussianLaw (fun ω σ => H N ω σ) (μ N))
    (hH0 : ∀ᶠ N in atTop, ∀ σ, ∫ ω, H N ω σ ∂μ N = 0)
    (hHc : ∀ᶠ N : ℕ in atTop, ∀ σ τ, ∫ ω, H N ω σ * H N ω τ ∂μ N =
      N * ∑' p, cN N p * overlap[N, σ, τ] ^ p) {Λ : ℕ → ProbabilityMeasure (ℕ → ℕ → ℝ)}
    (hΛ : ∀ᶠ N in atTop, (Λ N).toMeasure = ((μ N).bind fun ω => Measure.infinitePi fun _ : ℕ =>
      Measure.count.tilted (H N ω)).map fun σ k k' => overlap[N, σ k, σ k']) :
    ∃ Γ : ProbabilityMeasure (ℕ → ℕ → ℝ), IsGhirlandaGuerraOverlapLaw 1 Γ.toMeasure ∧
      Tendsto Λ atTop (𝓝 Γ) ∧ ∀ p ≠ 0, c p ≠ 0 → ∫ R, R 0 1 ^ p ∂Γ.toMeasure =
        1 - deriv (fun t : ℝ => parisiInfimum[Function.update c p (t ^ 2)]) √(c p) / √(c p) := by
  have hgram : ∀ᶠ N in atTop, IsProbabilityMeasure (Λ N).toMeasure ∧
      (∀ᵐ A ∂(Λ N).toMeasure, (Matrix.of A).PosSemidef ∧ ∀ k, A k k ∈ ({1} : Set ℝ)) ∧
      ∀ e : ℕ → ℕ, Function.Injective e →
        (Λ N).toMeasure.map (fun A k k' => A (e k) (e k')) = (Λ N).toMeasure := by
    filter_upwards [hHm, hH, hΛ, eventually_gt_atTop 0] with N hHm hH hΛ hN
    have := hH.isProbabilityMeasure
    exact annealed_gram_array (measurable_count_tilted _ hHm)
      (c := fun σ τ => overlap[N, σ, τ]) (measurable_of_finite _)
      (Matrix.posSemidef_of_const_mul_dotProduct _ (by positivity)) (measurableSet_singleton 1)
      (inv_mul_units_dotProduct_self (by simp) (by positivity)) hΛ
  have hpow : ∀ (p : ℕ) {N : ℕ} (σ τ : Fin N → ℤˣ), |overlap[N, σ, τ] ^ p| ≤ 1 :=
    fun p N σ τ => by
      rw [abs_pow]
      exact pow_le_one₀ (abs_nonneg _) (abs_le.2 (overlap_mem_Icc σ τ))
  have key := fun {p : ℕ} (hp : p ≠ 0) (hcp : c p ≠ 0) =>
    tendsto_integral_overlap_pow_and_defect hc0 hc00 hc hcN hlim hcN0 hp hcp hH hH0 hHc
  refine Exists.imp (fun Γ h => ⟨h.1, h.2.1, fun p hp hcp => h.2.2 p (.inr hcp) hp⟩)
    (exists_tendsto_isGhirlandaGuerraOverlapLaw (hgram.mono fun N h => h.2.1)
      (hgram.mono fun N h => h.2.2) hG (M := fun p => 1 - deriv (fun t : ℝ =>
        parisiInfimum[Function.update c p (t ^ 2)]) √(c p) / √(c p)) (fun p hp hp0 => ?_)
          fun n j m p hp hp0 => ?_)
  · refine (key hp0 (hp.resolve_left hp0)).1.congr' ?_
    filter_upwards [hHm, hH, hΛ] with N hHm hH hΛ
    have := hH.isProbabilityMeasure
    exact (integral_map_bind_infinitePi (measurable_count_tilted _ hHm)
      (measurable_of_finite (Function.uncurry fun σ τ => overlap[N, σ, τ])) hΛ (m := 2)
      (g := fun R => R 0 1 ^ p) (Measurable.stronglyMeasurable (by fun_prop)) (C := 1)
      fun σ => hpow p _ _).symm
  · have hprod : ∀ N (σ : Fin n → Fin N → ℤˣ),
        |∏ q, overlap[N, σ q.val.1, σ q.val.2] ^ m q| ≤ 1 := fun N σ =>
      Finset.abs_prod_pow_le_one _ (fun q _ => abs_le.2 (overlap_mem_Icc _ _)) _
    have h := ((key hp0 (hp.resolve_left hp0)).2 j
      (Φ := fun N σ => ∏ q, overlap[N, σ q.val.1, σ q.val.2] ^ m q) hprod).neg
    rw [neg_zero] at h
    refine h.congr' ?_
    filter_upwards [hHm, hH, hΛ] with N hHm hH hΛ
    have := hH.isProbabilityMeasure
    have e := integral_pi_ghirlandaGuerra_defect_eq (measurable_count_tilted _ hHm)
      (measurable_of_finite (Function.uncurry fun σ τ => overlap[N, σ, τ])) hΛ j
      (f := fun R => ∏ q, R q ^ m q) (ψ := fun r => r ^ p) (by fun_prop) (by fun_prop) (C := 1)
      (D := 1) (hprod N) fun σ τ => hpow p σ τ
    simp only [Fintype.card_fin]
    rw [e, neg_neg]

/-- **The overlap arrays of a generic model converge** (Panchenko, Corollaries 3.1 and 3.3, and
Lemma 3.6). Suppose that the constants and the functions `x^p` with `c p ≠ 0` have a dense span in
`C([-1, 1], ℝ)`. Let `H N` be centered Gaussian Hamiltonians on `{-1, 1}^N` with the covariances
`N ∑ₚ cN N p R^p`, where `∑ₚ |cN N p - c p| → 0`. Then the laws `Λ N` of the overlap arrays of
samples from the Gibbs measures converge to the law of an array with the Ghirlanda–Guerra
identities. The moments of one overlap are given by the derivatives of the Parisi formula. -/
theorem exists_tendsto_overlap_array (hG : Dense (Submodule.span ℝ
      monomials[{p : ℕ | p = 0 ∨ c p ≠ 0}] : Set C(Icc (-1 : ℝ) 1, ℝ)))
    {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)] {μ : ∀ N, Measure (Ω N)}
    {H : ∀ N, Ω N → (Fin N → ℤˣ) → ℝ}
    (hH : ∀ᶠ N in atTop, HasGaussianLaw (fun ω σ => H N ω σ) (μ N))
    (hH0 : ∀ᶠ N in atTop, ∀ σ, ∫ ω, H N ω σ ∂μ N = 0)
    (hHc : ∀ᶠ N : ℕ in atTop, ∀ σ τ, ∫ ω, H N ω σ * H N ω τ ∂μ N =
      N * ∑' p, cN N p * overlap[N, σ, τ] ^ p) {Λ : ℕ → ProbabilityMeasure (ℕ → ℕ → ℝ)}
    (hΛ : ∀ᶠ N in atTop, (Λ N).toMeasure = ((μ N).bind fun ω => Measure.infinitePi fun _ : ℕ =>
      Measure.count.tilted (H N ω)).map fun σ k k' => overlap[N, σ k, σ k']) :
    ∃ Γ : ProbabilityMeasure (ℕ → ℕ → ℝ), IsGhirlandaGuerraOverlapLaw 1 Γ.toMeasure ∧
      Tendsto Λ atTop (𝓝 Γ) ∧ ∀ p ≠ 0, c p ≠ 0 → ∫ R, R 0 1 ^ p ∂Γ.toMeasure =
        1 - deriv (fun t : ℝ => parisiInfimum[Function.update c p (t ^ 2)]) √(c p) / √(c p) := by
  -- the laws of the overlap arrays depend only on the laws of the Hamiltonians
  refine exists_tendsto_overlap_array_of_measurable hc0 hc00 hc hcN hlim hcN0 hG
    (Ω := fun N => (Fin N → ℤˣ) → ℝ) (μ := fun N => (μ N).map (H N)) (H := fun N h σ => h σ)
    (.of_forall fun N σ => measurable_pi_apply σ) (hH.mono fun N h => ?_) ?_ ?_ ?_
  · exact ⟨aemeasurable_id, Measure.map_id.symm ▸ h.isGaussian_map⟩
  · filter_upwards [hH, hH0] with N h h0 σ
    rw [integral_map h.aemeasurable (measurable_pi_apply σ).aestronglyMeasurable, h0]
  · filter_upwards [hH, hHc] with N h h0 σ τ
    rw [integral_map h.aemeasurable (Measurable.aestronglyMeasurable (by fun_prop)), h0]
  · filter_upwards [hH, hΛ] with N h h0
    rw [h0, Measure.bind_infinitePi_count_tilted_eq_map_bind h.aemeasurable]

end Limit

/-- **One term of a mixed `p`-spin energy as an independent field.** Let `X` be a centered Gaussian
field on `{-1, 1}^N` with the covariance `N ∑_{q ≠ p} c q R^q`, and let `g` be an independent
centered Gaussian field with the covariance `R^p`. Then `X + x √N g` is a mixed `p`-spin energy with
the coefficient `x²` of order `p` and the coefficients `c q` of the orders `q ≠ p`. -/
theorem hasGaussianLaw_add_mul_sqrt_mul {c : ℕ → ℝ} (hc : Summable c) {p N : ℕ} {Ω₀ Ω : Type*}
    [MeasurableSpace Ω₀] [MeasurableSpace Ω] {P₀ : Measure Ω₀} {P : Measure Ω}
    {X : Ω₀ → (Fin N → ℤˣ) → ℝ} {g : Ω → (Fin N → ℤˣ) → ℝ}
    (hX : HasGaussianLaw (fun ω σ => X ω σ) P₀)
    (hX0 : ∀ σ, ∫ ω, X ω σ ∂P₀ = 0) (hXc : ∀ σ τ, ∫ ω, X ω σ * X ω τ ∂P₀ =
      N * ∑' q, Function.update c p 0 q * overlap[N, σ, τ] ^ q)
    (hg : HasGaussianLaw (fun ω σ => g ω σ) P) (hg0 : ∀ σ, ∫ ω, g ω σ ∂P = 0)
    (hgc : ∀ σ τ, ∫ ω, g ω σ * g ω τ ∂P = overlap[N, σ, τ] ^ p) (x : ℝ) :
    HasGaussianLaw (fun (ω : Ω₀ × Ω) σ => X ω.1 σ + x * (√N * g ω.2 σ)) (P₀.prod P) ∧
      (∀ σ, ∫ ω, (X ω.1 σ + x * (√N * g ω.2 σ)) ∂P₀.prod P = 0) ∧
      ∀ σ τ, ∫ ω, (X ω.1 σ + x * (√N * g ω.2 σ)) * (X ω.1 τ + x * (√N * g ω.2 τ)) ∂P₀.prod P =
        N * ∑' q, Function.update c p (x ^ 2) q * overlap[N, σ, τ] ^ q := by
  obtain ⟨h1, h2, h3⟩ := HasGaussianLaw.add_mul_sqrt_mul_prod (X := fun σ ω => X ω σ)
    (g := fun σ ω => g ω σ) hX hg hX0 hg0 x N.cast_nonneg
  refine ⟨h1, h2, fun σ τ => (h3 σ τ).trans ?_⟩
  rw [hgc, hXc]
  have h := tsum_update_zero_mul_pow_add
    (summable_mul_pow_of_mem_Icc hc.abs (overlap_mem_Icc σ τ) id) p (x ^ 2)
  rw [← h]
  ring

section Concentration

variable {c : ℕ → ℝ} (hc0 : ∀ p, 0 ≤ c p) (hc00 : c 0 = 0) (hc : Summable fun p : ℕ => p * c p)

include hc0 hc00 hc

/-- **The Parisi formula as a function of one coefficient.** Let `X N` be centered Gaussian fields
on `{-1, 1}^N` with the covariances `N ∑_{q ≠ p} c q R^q`, and let `g N` be independent centered
Gaussian fields with the covariances `R^p`, where `p ≥ 1`. For every real number `x` the free energy
of `X N + x √N g N` converges to the Parisi formula with the coefficient `x²` of order `p`. -/
theorem tendsto_inv_mul_integral_log_sum_exp_add_mul_sqrt_mul {p : ℕ} (hp : p ≠ 0)
    {Ω₀ Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω₀ N)] [∀ N, MeasurableSpace (Ω N)]
    {P₀ : ∀ N, Measure (Ω₀ N)} {P : ∀ N, Measure (Ω N)} {X : ∀ N, Ω₀ N → (Fin N → ℤˣ) → ℝ}
    {g : ∀ N, Ω N → (Fin N → ℤˣ) → ℝ}
    (hX : ∀ᶠ N in atTop, HasGaussianLaw (fun ω σ => X N ω σ) (P₀ N))
    (hX0 : ∀ᶠ N in atTop, ∀ σ, ∫ ω, X N ω σ ∂P₀ N = 0)
    (hXc : ∀ᶠ N : ℕ in atTop, ∀ σ τ, ∫ ω, X N ω σ * X N ω τ ∂P₀ N =
      N * ∑' q, Function.update c p 0 q * overlap[N, σ, τ] ^ q)
    (hg : ∀ᶠ N in atTop, HasGaussianLaw (fun ω σ => g N ω σ) (P N))
    (hg0 : ∀ᶠ N in atTop, ∀ σ, ∫ ω, g N ω σ ∂P N = 0)
    (hgc : ∀ᶠ N : ℕ in atTop, ∀ σ τ, ∫ ω, g N ω σ * g N ω τ ∂P N = overlap[N, σ, τ] ^ p)
    (x : ℝ) : Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * ∫ ω, Real.log (∑ σ,
      Real.exp (X N ω.1 σ + x * (√N * g N ω.2 σ))) ∂(P₀ N).prod (P N)) atTop
        (𝓝 parisiInfimum[Function.update c p (x ^ 2)]) := by
  have hcs : Summable c := summable_of_summable_natCast_mul hc0 hc
  have h := ((hX.and (hX0.and hXc)).and (hg.and (hg0.and hgc))).mono fun N h =>
    hasGaussianLaw_add_mul_sqrt_mul hcs h.1.1 h.1.2.1 h.1.2.2 h.2.1 h.2.2.1 h.2.2.2 x
  exact tendsto_inv_mul_integral_log_sum_exp_parisiInfimum_of_tendsto
    (c := Function.update c p (x ^ 2)) (cN := fun _ => Function.update c p (x ^ 2))
    ((Function.forall_update_iff c fun _ y => 0 ≤ y).2 ⟨sq_nonneg x, fun q _ => hc0 q⟩)
    (by rw [Function.update_of_ne hp.symm, hc00])
    (by
      simp only [Function.apply_update (fun (q : ℕ) y => (q : ℝ) * y) c p]
      exact hc.update p _) (fun _ => hcs.update p _) (by simp)
    (Ω := fun N => Ω₀ N × Ω N) (μ := fun N => (P₀ N).prod (P N))
    (H := fun N ω σ => X N ω.1 σ + x * (√N * g N ω.2 σ))
    (h.mono fun N h => h.1) (h.mono fun N h => h.2.1) (h.mono fun N h => h.2.2)

/-- **The terms of the energy of a mixed `p`-spin model are concentrated** (Panchenko, Theorem 3.8,
Eq. (3.100)). On `{-1, 1}^N` let `X N` be a centered Gaussian field with the covariance
`N ∑_{q ≠ p} c q R^q`, and let `g N` be an independent centered Gaussian field with the covariance
`R^p`, for some `p ≥ 1`. For every real number `t`, consider the Gibbs measure for the mixed
`p`-spin energy `X N + t √N g N`. Then `𝔼⟨|g N - 𝔼⟨g N⟩|⟩ = o(√N)`. The book's term of order `p` is
`H_{N, p} = √N g N`, so `𝔼⟨|H_{N, p} - 𝔼⟨H_{N, p}⟩|⟩ = o(N)`. -/
theorem tendsto_div_sqrt_integral_integral_abs_sub_mixed_pSpin {p : ℕ} (hp : p ≠ 0)
    {Ω₀ Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω₀ N)] [∀ N, MeasurableSpace (Ω N)]
    {P₀ : ∀ N, Measure (Ω₀ N)} [∀ N, IsProbabilityMeasure (P₀ N)] {P : ∀ N, Measure (Ω N)}
    [∀ N, IsProbabilityMeasure (P N)] {X : ∀ N, Ω₀ N → (Fin N → ℤˣ) → ℝ}
    {g : ∀ N, Ω N → (Fin N → ℤˣ) → ℝ}
    (hX : ∀ᶠ N in atTop, HasGaussianLaw (fun ω σ => X N ω σ) (P₀ N))
    (hX0 : ∀ᶠ N in atTop, ∀ σ, ∫ ω, X N ω σ ∂P₀ N = 0)
    (hXc : ∀ᶠ N : ℕ in atTop, ∀ σ τ, ∫ ω, X N ω σ * X N ω τ ∂P₀ N =
      N * ∑' q, Function.update c p 0 q * overlap[N, σ, τ] ^ q)
    (hg : ∀ᶠ N in atTop, HasGaussianLaw (fun ω σ => g N ω σ) (P N))
    (hg0 : ∀ᶠ N in atTop, ∀ σ, ∫ ω, g N ω σ ∂P N = 0)
    (hgc : ∀ᶠ N : ℕ in atTop, ∀ σ τ, ∫ ω, g N ω σ * g N ω τ ∂P N = overlap[N, σ, τ] ^ p)
    (t : ℝ) {m : ℕ → ℝ} (hm : ∀ N : ℕ, m N = ∫ ω, ∫ σ, g N ω.2 σ
      ∂(Measure.count.tilted fun τ => X N ω.1 τ + t * (√N * g N ω.2 τ)) ∂(P₀ N).prod (P N)) :
    Tendsto (fun N : ℕ => (∫ ω, ∫ σ, |g N ω.2 σ - m N|
      ∂(Measure.count.tilted fun τ => X N ω.1 τ + t * (√N * g N ω.2 τ)) ∂(P₀ N).prod (P N)) / √N)
        atTop (𝓝 0) := by
  have hcs : Summable c := summable_of_summable_natCast_mul hc0 hc
  have hdiag : ∀ {N : ℕ}, 0 < N → ∀ σ : Fin N → ℤˣ, overlap[N, σ, σ] = 1 := fun hN σ =>
    inv_mul_units_dotProduct_self (by simp) (by positivity) σ
  refine tendsto_div_sqrt_integral_integral_abs_sub_gaussian (n := fun N : ℕ => (N : ℝ))
    (κ := ∑' q, Function.update c p 0 q) (g := fun N σ ω => g N ω σ)
    (p := fun x => parisiInfimum[Function.update c p (x ^ 2)]) hX ?_ hg hg0 ?_
    tendsto_natCast_atTop_atTop (.of_forall fun x => ?_)
    (differentiable_parisiInfimum_update_sq hc0 hc00 hc hp t) hm
  · filter_upwards [hXc, eventually_gt_atTop 0] with N h hN σ
    simp only [sq]
    rw [h, hdiag hN]
    simp only [one_pow, mul_one]
    exact (mul_comm _ _).le
  · filter_upwards [hgc, eventually_gt_atTop 0] with N h hN σ
    simp only [sq]
    rw [h, hdiag hN, one_pow]
  -- the energy `X N + x √N g N` is the mixed `p`-spin model with the coefficient `x²` of order `p`
  · simp only [div_eq_inv_mul]
    exact tendsto_inv_mul_integral_log_sum_exp_add_mul_sqrt_mul hc0 hc00 hc hp hX hX0 hXc hg hg0 hgc
      x

end Concentration

/-- The Hamiltonian `H'_N` of the cavity method is a mixed `p`-spin Hamiltonian with the
coefficients `a p (N / (N + 1))^(p - 1)` (Panchenko, Eq. (3.113)). They converge to the coefficients
`a p`. -/
theorem cavity_covariance_eq_and_tendsto {a : ℕ → ℝ} (ha : ∀ p, 0 ≤ a p) (ha0 : a 0 = 0)
    (hs : Summable fun p : ℕ => p * a p) :
    (∀ (N : ℕ) (x : ℝ), ((N : ℝ) + 1) * ∑' p, a p * (N * x / (N + 1)) ^ p =
      N * ∑' p, a p * (N / (N + 1)) ^ (p - 1) * x ^ p) ∧
    (∀ N p : ℕ, 0 ≤ a p * ((N : ℝ) / (N + 1)) ^ (p - 1)) ∧
    (∀ N : ℕ, Summable fun p : ℕ => a p * ((N : ℝ) / (N + 1)) ^ (p - 1)) ∧
    Tendsto (fun N : ℕ => ∑' p : ℕ, |a p * ((N : ℝ) / (N + 1)) ^ (p - 1) - a p|) atTop (𝓝 0) := by
  have hsa := summable_of_summable_natCast_mul ha hs
  have hu0 : ∀ N : ℕ, 0 ≤ (N : ℝ) / (N + 1) := fun N => by positivity
  have hu1 : ∀ N : ℕ, (N : ℝ) / (N + 1) ≤ 1 := fun N => (div_le_one (by positivity)).2 (by linarith)
  refine ⟨fun N x => ?_, fun N p => mul_nonneg (ha p) (pow_nonneg (hu0 N) _), fun N =>
    .of_nonneg_of_le (fun p => mul_nonneg (ha p) (pow_nonneg (hu0 N) _)) (fun p =>
      mul_le_of_le_one_right (ha p) (pow_le_one₀ (hu0 N) (hu1 N))) hsa, ?_⟩
  · simp only [← tsum_mul_left]
    refine tsum_congr fun p => ?_
    rcases p with _ | p
    · simp [ha0]
    · rw [Nat.add_sub_cancel, mul_div_right_comm, mul_pow, pow_succ (_ / _)]
      field_simp
  · -- Bernoulli's inequality
    have hle : ∀ N p : ℕ, |a p * ((N : ℝ) / (N + 1)) ^ (p - 1) - a p| ≤ p * a p * (1 / (N + 1)) :=
      fun N p => by
        have h := one_add_mul_le_pow (a := (N : ℝ) / (N + 1) - 1) (by linarith [hu0 N]) (p - 1)
        rw [add_sub_cancel] at h
        have e : (N : ℝ) / (N + 1) - 1 = -(1 / (N + 1)) := by field_simp; ring
        have hp : ((p - 1 : ℕ) : ℝ) * (1 / ((N : ℝ) + 1)) ≤ p * (1 / (N + 1)) := by
          gcongr
          exact p.sub_le 1
        rw [e] at h
        calc |a p * ((N : ℝ) / (N + 1)) ^ (p - 1) - a p|
            = a p * (1 - ((N : ℝ) / (N + 1)) ^ (p - 1)) := by
              rw [abs_sub_comm, ← mul_one_sub, abs_of_nonneg
                (mul_nonneg (ha p) (sub_nonneg.2 (pow_le_one₀ (hu0 N) (hu1 N))))]
          _ ≤ a p * (p * (1 / (N + 1))) := mul_le_mul_of_nonneg_left (by linarith) (ha p)
          _ = p * a p * (1 / (N + 1)) := by ring
    have hs1 := fun N : ℕ => hs.mul_right (1 / ((N : ℝ) + 1))
    refine squeeze_zero (fun N => tsum_nonneg fun p => abs_nonneg _) (fun N =>
      Summable.tsum_le_tsum (hle N) (.of_nonneg_of_le (fun _ => abs_nonneg _) (hle N) (hs1 N))
        (hs1 N)) ?_
    simpa only [tsum_mul_right, mul_zero] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (∑' p : ℕ, (p : ℝ) * a p)

/-- **The Parisi formula at the limit of the overlap laws** (Panchenko, Corollary 3.4). Let
`ξ(x) = ∑ₚ a p x^p` with `a p ≥ 0`, `a 0 = 0` and `∑ₚ p a p < ∞`. Let `Λ N` be the law of the
overlap array for the Hamiltonian of the cavity method, which has the covariance
`(N + 1) ξ(N R / (N + 1))`. Suppose that `Λ N` converges to a law `Γ` that satisfies the
Ghirlanda–Guerra identities. Then the infimum of the Parisi functional is its value at the law of
one overlap under `Γ`. -/
theorem parisiFunctionalOfLaw_eq_parisiInfimum_of_tendsto_overlap_array {a : ℕ → ℝ}
    (ha : ∀ p, 0 ≤ a p) (ha0 : a 0 = 0) (hs : Summable fun p : ℕ => p * a p)
    {Λ : ℕ → ProbabilityMeasure (ℕ → ℕ → ℝ)} (hΛ : ∀ᶠ N : ℕ in atTop, (Λ N).toMeasure =
      ((multivariateGaussian 0 (Matrix.of fun σ τ : Fin N → ℤˣ =>
        ((N : ℝ) + 1) * ∑' p, a p * (N * overlap[N, σ, τ] / (N + 1)) ^ p)).bind fun ω =>
          Measure.infinitePi fun _ : ℕ => Measure.count.tilted fun σ => ω σ).map
            fun σ k k' => overlap[N, σ k, σ k'])
    {Γ : ProbabilityMeasure (ℕ → ℕ → ℝ)}
    (hΓ : IsGhirlandaGuerraOverlapLaw 1 (Γ : Measure (ℕ → ℕ → ℝ))) (hlim : Tendsto Λ atTop (𝓝 Γ))
    {μ : ProbabilityMeasure (Icc (0 : ℝ) 1)}
    (hμ : (μ : Measure (Icc (0 : ℝ) 1)).map (↑) =
      (Γ : Measure (ℕ → ℕ → ℝ)).map fun R => R 0 1) :
    parisiFunctionalOfLaw (fun x => Real.log (2 * Real.cosh x))
      (fun x => ∑' p : ℕ, p * a p * x ^ (p - 1))
      (fun x => x * (∑' p : ℕ, p * a p * x ^ (p - 1)) - ∑' p, a p * x ^ p) μ =
    parisiInfimum (fun x => ∑' p : ℕ, p * a p * x ^ (p - 1))
      fun x => x * (∑' p : ℕ, p * a p * x ^ (p - 1)) - ∑' p, a p * x ^ p := by
  have hs' : Summable fun p : ℕ => (p : ℝ) * |a p| := by simpa only [abs_of_nonneg (ha _)] using hs
  have hsa := summable_of_summable_natCast_mul ha hs
  have hpsd := posSemidef_cavity_covariances ha ha0 hs
  obtain ⟨hξ', hθ, hξm, hθm, hξ0, hθ0⟩ := continuousOn_and_monotoneOn_mixed_pSpin ha ha0 hs
  obtain ⟨Φ, hΦ, hΦ'⟩ := exists_continuousMap_eq_parisiFunctional hξ' hθ hξm hθm hξ0 hθ0
  refine (parisiFunctionalOfLaw_eq_of_map_apply_zero_one_eq (hξ'.mono (Icc_subset_Icc_left (by
    simp))) (hθ.mono (Icc_subset_Icc_left (by simp))) hξm hξ0 hΦ' hΓ hμ).trans ?_
  obtain ⟨C, hC, hCe⟩ : ∃ C : ∀ N : ℕ, Matrix (Fin N → ℤˣ) (Fin N → ℤˣ) ℝ,
      (∀ N, (C N).PosSemidef) ∧ ∀ N σ τ, C N σ τ = N * ∑' p, a p * overlap[N, σ, τ] ^ p :=
    ⟨_, posSemidef_natCast_mul_tsum_overlap ha hsa, fun _ _ _ => rfl⟩
  have hCc := fun (N : ℕ) σ τ =>
    (integral_mul_eval_multivariateGaussian (hC N) σ τ).trans (hCe N σ τ)
  have hinc := tendsto_integral_log_sum_exp_increment_sub
    (P := fun N => multivariateGaussian 0 (C N))
    (H := fun N σ (ω : EuclideanSpace ℝ (Fin N → ℤˣ)) => ω σ)
    (fun x hx => hasDerivWithinAt_tsum_mul_pow hs' hx) hξ'
    (fun N _ => hasGaussianLaw_ofLp_multivariateGaussian _)
    (fun N => hasGaussianLaw_ofLp_multivariateGaussian _)
    (fun N => hasGaussianLaw_ofLp_multivariateGaussian _)
    (fun N => hasGaussianLaw_ofLp_multivariateGaussian _)
    (fun N _ => TauCeti.Probability.integral_eval_multivariateGaussian 0 _)
    (fun N => TauCeti.Probability.integral_eval_multivariateGaussian 0 _)
    (fun N => TauCeti.Probability.integral_eval_multivariateGaussian 0 _)
    (fun N => TauCeti.Probability.integral_eval_multivariateGaussian 0 _) (fun N _ => hCc N)
    (fun N => integral_mul_eval_multivariateGaussian (hpsd N).1)
    (fun N => integral_mul_eval_multivariateGaussian (hpsd N).2.1)
    fun N => integral_mul_eval_multivariateGaussian (hpsd N).2.2
  have hΦlim := zero_add (Φ Γ) ▸ hinc.add ((Φ.continuous.tendsto Γ).comp hlim)
  refine tendsto_nhds_unique (Tendsto.div_natCast_of_tendsto_sub (u := fun N => ∫ ω, Real.log
    (∑ σ, Real.exp (ω σ)) ∂multivariateGaussian 0 (C N)) (hΦlim.congr' ?_)) ?_
  · filter_upwards [hΛ, eventually_gt_atTop 0] with N hΛ hN
    have hm : Measurable (Function.uncurry fun (σ : Fin N → ℤˣ)
        (ω : EuclideanSpace ℝ (Fin N → ℤˣ)) => ω σ) :=
      measurable_from_prod_countable_right fun σ => by simp only [Function.uncurry]; fun_prop
    have h := hΦ (Fin N → ℤˣ) (fun σ τ => overlap[N, σ, τ]) (measurable_of_finite _)
      overlap_mem_Icc (inv_mul_units_dotProduct_self (by simp) (by positivity)) _ _
      (fun ω : EuclideanSpace ℝ (Fin N → ℤˣ) => Measure.count.tilted fun σ => ω σ)
      (measurable_count_tilted _ fun σ => by fun_prop)
      (EuclideanSpace ℝ (Fin N → ℤˣ)) _ (fun σ ω => ω σ) (EuclideanSpace ℝ (Fin N → ℤˣ)) _
      (fun σ ω => ω σ) hm (hasGaussianLaw_ofLp_multivariateGaussian _).isGaussianProcess
      (TauCeti.Probability.integral_eval_multivariateGaussian 0 _)
      (integral_mul_eval_multivariateGaussian (hpsd N).2.1) hm
      (hasGaussianLaw_ofLp_multivariateGaussian _).isGaussianProcess
      (TauCeti.Probability.integral_eval_multivariateGaussian 0 _)
      (integral_mul_eval_multivariateGaussian (hpsd N).2.2) (Λ N) hΛ
    exact (congrArg (_ + ·) h).trans (sub_add_cancel _ _)
  · simp only [div_eq_inv_mul]
    exact tendsto_inv_mul_integral_log_sum_exp_parisiInfimum_of_tsum ha ha0 hs
      (fun N _ => hasGaussianLaw_ofLp_multivariateGaussian (C N))
      (fun N _ => TauCeti.Probability.integral_eval_multivariateGaussian 0 _) fun N _ => hCc N

section Generic

variable {c : ℕ → ℝ} (hc0 : ∀ p, 0 ≤ c p) (hc00 : c 0 = 0) (hc : Summable fun p : ℕ => p * c p)

include hc0 hc00 hc

/-- **The Parisi formula for a generic model is the value of the Parisi functional at the limit law
of the overlap** (Panchenko, Section 3.7, properties (i), (ii) and (iii), and Lemma 3.6). Suppose
that the constants and the functions `x^p` with `c p ≠ 0` have a dense span in `C([-1, 1], ℝ)`. Then
there are a law `ζ` on `[0, 1]` and a law `Γ` of arrays with the marginal `ζ` that satisfies the
Ghirlanda–Guerra identities, with the following properties.

* For all centered Gaussian Hamiltonians `H N` on `{-1, 1}^N` with the covariances
  `N ∑ₚ cN N p R^p`, where `∑ₚ |cN N p - c p| → 0`, the law of the overlap array converges to `Γ`.
  In particular, the limit is the same for the Hamiltonian `H_N`, with `cN N p = c p`, and for the
  Hamiltonian `H'_N` of the cavity method, by `cavity_covariance_eq_and_tendsto`.
* The infimum of the Parisi functional, which is the limit of the free energy, is the value of the
  Parisi functional at `ζ`. -/
theorem exists_overlap_law_tendsto_and_parisiFunctionalOfLaw_eq_parisiInfimum
    (hG : Dense (Submodule.span ℝ
      monomials[{p : ℕ | p = 0 ∨ c p ≠ 0}] : Set C(Icc (-1 : ℝ) 1, ℝ))) :
    ∃ (ζ : ProbabilityMeasure (Icc (0 : ℝ) 1)) (Γ : ProbabilityMeasure (ℕ → ℕ → ℝ)),
      IsGhirlandaGuerraOverlapLaw 1 Γ.toMeasure ∧
      ζ.toMeasure.map (↑) = Γ.toMeasure.map (fun R => R 0 1) ∧
      (∀ {cN : ℕ → ℕ → ℝ}, (∀ N p, 0 ≤ cN N p) → (∀ N, Summable (cN N)) →
        Tendsto (fun N => ∑' p, |cN N p - c p|) atTop (𝓝 0) →
        ∀ {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)] {μ : ∀ N, Measure (Ω N)}
          {H : ∀ N, Ω N → (Fin N → ℤˣ) → ℝ},
        (∀ᶠ N in atTop, HasGaussianLaw (fun ω σ => H N ω σ) (μ N)) →
        (∀ᶠ N in atTop, ∀ σ, ∫ ω, H N ω σ ∂μ N = 0) →
        (∀ᶠ N : ℕ in atTop, ∀ σ τ, ∫ ω, H N ω σ * H N ω τ ∂μ N =
          N * ∑' p, cN N p * overlap[N, σ, τ] ^ p) →
        ∀ {Λ : ℕ → ProbabilityMeasure (ℕ → ℕ → ℝ)},
        (∀ᶠ N in atTop, (Λ N).toMeasure = ((μ N).bind fun ω => Measure.infinitePi fun _ : ℕ =>
          Measure.count.tilted (H N ω)).map fun σ k k' => overlap[N, σ k, σ k']) →
        Tendsto Λ atTop (𝓝 Γ)) ∧
      parisiFunctionalOfLaw (fun x => Real.log (2 * Real.cosh x))
        (fun x => ∑' p : ℕ, p * c p * x ^ (p - 1))
        (fun x => x * (∑' p : ℕ, p * c p * x ^ (p - 1)) - ∑' p, c p * x ^ p) ζ =
          parisiInfimum[c] := by
  -- the limit law of the overlap arrays for the Hamiltonian `H'_N`
  obtain ⟨e, h1, h2, h3⟩ := cavity_covariance_eq_and_tendsto hc0 hc00 hc
  have hpsd := fun N => (posSemidef_cavity_covariances hc0 hc00 hc N).1
  let Λ₀ : ℕ → ProbabilityMeasure (ℕ → ℕ → ℝ) := fun N =>
    ⟨_, isProbabilityMeasure_of_eq_map_bind (P := multivariateGaussian 0 (Matrix.of fun
      σ τ : Fin N → ℤˣ => ((N : ℝ) + 1) * ∑' p, c p * (N * overlap[N, σ, τ] / (N + 1)) ^ p))
      (measurable_count_tilted (fun (ω : EuclideanSpace ℝ (Fin N → ℤˣ)) σ => ω σ)
        fun σ => by fun_prop) (K := fun σ τ => overlap[N, σ, τ]) rfl⟩
  obtain ⟨Γ, hΓ, hlim, hM⟩ := exists_tendsto_overlap_array hc0 hc00 hc h2 h3 h1 hG
    (Ω := fun N => EuclideanSpace ℝ (Fin N → ℤˣ)) (H := fun N ω σ => ω σ) (Λ := Λ₀)
    (.of_forall fun N => hasGaussianLaw_ofLp_multivariateGaussian _)
    (.of_forall fun N => TauCeti.Probability.integral_eval_multivariateGaussian 0 _)
    (.of_forall fun N σ τ => (integral_mul_eval_multivariateGaussian (hpsd N) σ τ).trans (e N _))
    (.of_forall fun _ => rfl)
  obtain ⟨Ψ, hΨ⟩ := exists_homeomorph_isGhirlandaGuerraOverlapLaw 1
  have hζ : (Ψ.symm ⟨Γ, hΓ⟩).toMeasure.map (↑) = Γ.toMeasure.map (fun R => R 0 1) := by
    have h := congrArg ProbabilityMeasure.toMeasure (hΨ (Ψ.symm ⟨Γ, hΓ⟩))
    rw [Ψ.apply_symm_apply] at h
    exact h.symm
  refine ⟨Ψ.symm ⟨Γ, hΓ⟩, Γ, hΓ, hζ, fun {cN} hcN0 hcN hcNlim {Ω _ μ H} hH hH0 hHc {Λ} hΛ => ?_,
    parisiFunctionalOfLaw_eq_parisiInfimum_of_tendsto_overlap_array hc0 hc00 hc (Λ := Λ₀)
      (.of_forall fun _ => rfl) hΓ hlim hζ⟩
  -- the moments determine the limit law
  obtain ⟨Γ', hΓ', h, hM'⟩ :=
    exists_tendsto_overlap_array hc0 hc00 hc hcN hcNlim hcN0 hG hH hH0 hHc hΛ
  rwa [ProbabilityMeasure.toMeasure_injective (hΓ.eq_of_integral_pow_eq hΓ' hG fun p hp hp0 => ?_)]
  rw [hM p hp0 (hp.resolve_left hp0), hM' p hp0 (hp.resolve_left hp0)]

end Generic

/-- **Examples of generic models.** If all coefficients `c p`, `p ≥ 1`, are different from zero,
then the constants and the functions `x^p` with `c p ≠ 0` have a dense span in `C([-1, 1], ℝ)`, by
the theorem of Weierstrass. -/
theorem dense_span_monomials_of_forall_ne_zero {c : ℕ → ℝ} (hc : ∀ p ≠ 0, c p ≠ 0) :
    Dense (Submodule.span ℝ monomials[{p : ℕ | p = 0 ∨ c p ≠ 0}] :
      Set C(Icc (-1 : ℝ) 1, ℝ)) := by
  rw [show {p : ℕ | p = 0 ∨ c p ≠ 0} = univ from
    eq_univ_of_forall fun p => (eq_or_ne p 0).imp_right (hc p), image_univ]
  exact Polynomial.dense_span_range_toContinuousMapOn_X_pow _ _

end SpinGlasses
