/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.OverlapNotation
import LeanMachineLearning.SpinGlasses.Panchenko.AizenmanSimsStarr.AizenmanSimsStarr
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Replica.FiniteReplicaTilted
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.GramApproximation.BoundedContinuous
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.FiniteTilted
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Units
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.IntegrationByParts.GaussianVector
public import Mathlib.MeasureTheory.Measure.Tilted
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Def
import LeanMachineLearning.ForMathlib.Analysis.Cesaro
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.GramApproximation.Countable
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.GramApproximation.LogAverageTruncation
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Moments.GaussianExp
import LeanMachineLearning.SpinGlasses.Basic

/-!
# The Aizenman–Sims–Starr increment: bounds and approximation by functions of the overlaps

The increment `A_N = 𝔼 log Z_{N+1} - 𝔼 log Z_N` of the Sherrington–Kirkpatrick model is the average
over the disorder `u` of `𝔼_ζ log ⟨2 cosh (β z)⟩' - 𝔼_v log ⟨exp (β y)⟩'`
(`SpinGlasses.integrable_and_eq_aizenman_sims_starr`), where `⟨·⟩'` is the Gibbs average of the
auxiliary Hamiltonian `H'(σ) = (√(N+1))⁻¹ σ ⬝ (u σ)` and the cavity fields `β z`, `β y` are centered
Gaussian families with covariances `2 β² a_N R(σ, τ)` and `β² a_N R(σ, τ)²`. Here `a_N = N/(N+1)`
and `R(σ, τ) = N⁻¹ σ ⬝ τ` ([Panchenko, 2013, Eq. (1.59)]). Two consequences follow from the general
estimates in `ForMathlib/Probability/Distributions/Gaussian/GramApproximation/`.

* `SpinGlasses.sk_increment_bounds`: the bounds `log 2 - β²/2 ≤ A_N ≤ log 2 + β²` (Jensen). They
  remove the boundedness hypothesis from the Cesàro bound:
  `SpinGlasses.sk_liminf_increment_le_liminf_free_energy` says `liminf A_N ≤ liminf F_N`.
* `SpinGlasses.exists_boundedContinuousFunction_increment_approx` (Eq. (1.73)): for every `ε > 0`
  there is a bounded continuous function `F` of the overlaps of finitely many replicas such that
  `A_N` is within `ε` of the average `𝔼 ⟨F(R)⟩'` for all large `N`. The function does not depend on
  `N`.

The covariances depend on `N` through the factor `a_N`. The approximation theorem is applied with
the pair `(a_N, R(σ, τ))` in place of the overlap, which gives one function of the pairs for all `N`
(`SpinGlasses.exists_boundedContinuousFunction_increment_approx_prod`). The factor `a_N` is then
replaced by its limit `1`, since the function is uniformly continuous on compact sets.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Finset Function Topology
open scoped NNReal Matrix BoundedContinuousFunction

namespace SpinGlasses

open scoped IsingPerturbation

section Cavity

local notation "γ[" K "]" => Measure.pi fun _ : K => gaussianReal 0 1
local notation "𝒢[" N "]" =>
  Measure.pi fun _ : Fin N => Measure.pi fun _ : Fin N => gaussianReal 0 1
/-- The energy `β H'(σ) = β (√(N+1))⁻¹ σ ⬝ (u σ)` of the auxiliary Hamiltonian. -/
local notation "energy'[" β ", " N ", " u "]" => fun σ : Fin N → ℤˣ =>
  β * ((Real.sqrt ((N : ℝ) + 1))⁻¹ * ((fun i => ((σ i : ℤ) : ℝ)) ⬝ᵥ
    (Matrix.of (fun i j => u (i, j)) *ᵥ fun i => ((σ i : ℤ) : ℝ))))
/-- The cavity field `β z(σ) = β (√(N+1))⁻¹ ∑ᵢ (ζ (inl (i+1)) + ζ (inr i)) σᵢ`. -/
local notation "cavityZ[" β ", " N "]" => fun (σ : Fin N → ℤˣ) (ζ : Fin (N + 1) ⊕ Fin N → ℝ) =>
  β * ((Real.sqrt ((N : ℝ) + 1))⁻¹ *
    ∑ i, (ζ (Sum.inl (Fin.succ i)) + ζ (Sum.inr i)) * ((σ i : ℤ) : ℝ))
/-- The cavity field `β y(σ) = β (√(N(N+1)))⁻¹ σ ⬝ (v σ)`. -/
local notation "cavityY[" β ", " N "]" => fun (σ : Fin N → ℤˣ) (v : Fin N × Fin N → ℝ) =>
  β * ((Real.sqrt ((N : ℝ) * ((N : ℝ) + 1)))⁻¹ * ((fun i => ((σ i : ℤ) : ℝ)) ⬝ᵥ
    (Matrix.of (fun i j => v (i, j)) *ᵥ fun i => ((σ i : ℤ) : ℝ))))

variable {N : ℕ}

/-- **The cavity field `β z`** is a centered Gaussian process with covariance
`β² (2 a_N) R(σ, τ)`, `a_N = N/(N+1)` (Eq. (1.59)). Its variances are at most `2 β²`. -/
theorem sk_cavity_z (β : ℝ) (hN : 0 < N) :
    IsGaussianProcess cavityZ[β, N] (γ[Fin (N + 1) ⊕ Fin N]) ∧
      (∀ σ, ∫ ζ, cavityZ[β, N] σ ζ ∂(γ[Fin (N + 1) ⊕ Fin N]) = 0) ∧
      (∀ σ, ∫ ζ, cavityZ[β, N] σ ζ ^ 2 ∂(γ[Fin (N + 1) ⊕ Fin N]) ≤ 2 * β ^ 2) ∧
      ∀ σ τ, ∫ ζ, cavityZ[β, N] σ ζ * cavityZ[β, N] τ ζ ∂(γ[Fin (N + 1) ⊕ Fin N]) =
        β ^ 2 * (2 * ((N : ℝ) / ((N : ℝ) + 1))) * overlap[N, σ, τ] := by
  have hcov : ∀ σ τ : Fin N → ℤˣ, ∫ ζ, cavityZ[β, N] σ ζ * cavityZ[β, N] τ ζ
      ∂(γ[Fin (N + 1) ⊕ Fin N]) =
        β ^ 2 * (2 * ((N : ℝ) / ((N : ℝ) + 1))) * overlap[N, σ, τ] := fun σ τ => by
    have := integral_cavity_z_mul_z hN (fun i => ((σ i : ℤ) : ℝ)) (fun i => ((τ i : ℤ) : ℝ))
    simp_rw [mul_mul_mul_comm β, integral_const_mul, this]
    ring
  refine ⟨(hasGaussianLaw_cavity_z N β fun (σ : Fin N → ℤˣ) i => ((σ i : ℤ) : ℝ)).isGaussianProcess,
    fun σ => integral_cavity_z_eq_zero N β _, fun σ => ?_, hcov⟩
  simp_rw [sq (β * _), hcov, inv_mul_units_dotProduct_self (ι := Fin N) (by simp)
    (Nat.cast_pos.2 hN).ne']
  have : (N : ℝ) / ((N : ℝ) + 1) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
  nlinarith [sq_nonneg β]

/-- **The cavity field `β y`** is a centered Gaussian process with covariance `β² a_N R(σ, τ)²`,
`a_N = N/(N+1)` (Eq. (1.59)). Its variances are at most `β²`. -/
theorem sk_cavity_y (β : ℝ) (hN : 0 < N) :
    IsGaussianProcess cavityY[β, N] (γ[Fin N × Fin N]) ∧
      (∀ σ, ∫ v, cavityY[β, N] σ v ∂(γ[Fin N × Fin N]) = 0) ∧
      (∀ σ, ∫ v, cavityY[β, N] σ v ^ 2 ∂(γ[Fin N × Fin N]) ≤ β ^ 2) ∧
      ∀ σ τ, ∫ v, cavityY[β, N] σ v * cavityY[β, N] τ v ∂(γ[Fin N × Fin N]) =
        β ^ 2 * ((N : ℝ) / ((N : ℝ) + 1)) * overlap[N, σ, τ] ^ 2 := by
  have hcov : ∀ σ τ : Fin N → ℤˣ, ∫ v, cavityY[β, N] σ v * cavityY[β, N] τ v
      ∂(γ[Fin N × Fin N]) =
        β ^ 2 * ((N : ℝ) / ((N : ℝ) + 1)) * overlap[N, σ, τ] ^ 2 := fun σ τ => by
    have := integral_cavity_y_mul_y hN (fun i => ((σ i : ℤ) : ℝ)) (fun i => ((τ i : ℤ) : ℝ))
    simp_rw [mul_mul_mul_comm β, integral_const_mul, this]
    ring
  refine ⟨HasGaussianLaw.isGaussianProcess ?_, fun σ => ?_, fun σ => ?_, hcov⟩
  · simpa only [mul_assoc] using hasGaussianLaw_cavity_y N
      (β * (Real.sqrt ((N : ℝ) * ((N : ℝ) + 1)))⁻¹) fun (σ : Fin N → ℤˣ) i => ((σ i : ℤ) : ℝ)
  · simp only [← mul_assoc]
    exact integral_cavity_y_eq_zero N _ _
  simp_rw [sq (β * _), hcov, inv_mul_units_dotProduct_self (ι := Fin N) (by simp)
    (Nat.cast_pos.2 hN).ne']
  have : (N : ℝ) / ((N : ℝ) + 1) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
  nlinarith [sq_nonneg β]

section Bounds

variable (H : ∀ N : ℕ, (Fin N → Fin N → ℝ) → (Fin N → ℤˣ) → ℝ)
  (hH : ∀ N G σ, H N G σ = (Real.sqrt N)⁻¹ *
    ((fun i => ((σ i : ℤ) : ℝ)) ⬝ᵥ (Matrix.of G *ᵥ fun i => ((σ i : ℤ) : ℝ))))

include hH

/-- **A priori bounds for the Aizenman–Sims–Starr increment** (Panchenko, §1.3).  For every
`N ≥ 1`, `log 2 - β²/2 ≤ A_N ≤ log 2 + β²`, where `A_N = 𝔼 log Z_{N+1} - 𝔼 log Z_N`.  By
Eq. (1.58), `A_N` is the `u`-average of `𝔼_ζ log ⟨2 cosh (β z)⟩' - 𝔼_v log ⟨exp (β y)⟩'`, and by
Jensen's inequality `log 2 ≤ 𝔼 log ⟨2 cosh (β z)⟩' ≤ log 2 + β²` and
`0 ≤ 𝔼 log ⟨exp (β y)⟩' ≤ β² / 2`. -/
theorem sk_increment_bounds {β : ℝ} (hN : 0 < N) :
    Real.log 2 - β ^ 2 / 2 ≤ (∫ G, Real.log (∑ ρ, Real.exp (β * H (N + 1) G ρ)) ∂𝒢[N + 1]) -
        ∫ G, Real.log (∑ σ, Real.exp (β * H N G σ)) ∂𝒢[N] ∧
      (∫ G, Real.log (∑ ρ, Real.exp (β * H (N + 1) G ρ)) ∂𝒢[N + 1]) -
        ∫ G, Real.log (∑ σ, Real.exp (β * H N G σ)) ∂𝒢[N] ≤ Real.log 2 + β ^ 2 := by
  obtain ⟨hz, hz0, hzv, -⟩ := sk_cavity_z β hN
  obtain ⟨hy, hy0, hyv, -⟩ := sk_cavity_y β hN
  have hsz := fun σ => (hz.hasGaussianLaw_eval σ).hasSubgaussianMGF_of_integral_sq_le
    (hz0 σ) (hzv σ)
  have hsy := fun σ => (hy.hasGaussianLaw_eval σ).hasSubgaussianMGF_of_integral_sq_le
    (hy0 σ) (hyv σ)
  obtain ⟨hFi, hFeq⟩ := integrable_and_eq_aizenman_sims_starr H hH (β := β) hN _ fun _ => rfl
  have hpt : ∀ u : Fin N × Fin N → ℝ, _ := fun u =>
    have hzm := aemeasurable_uncurry_of_countable (G := Measure.count.tilted energy'[β, N, u])
      hz.aemeasurable
    have hym := aemeasurable_uncurry_of_countable (G := Measure.count.tilted energy'[β, N, u])
      hy.aemeasurable
    And.intro
      (sub_le_sub (log_two_le_integral_log_integral_two_cosh hzm hsz)
        (integral_log_integral_exp_le hym hsy))
      (sub_le_sub (integral_log_integral_two_cosh_le hzm hsz)
        (integral_log_integral_exp_nonneg hym hsy hy0))
  rw [hFeq]
  have h2 : ((2 * β ^ 2).toNNReal : ℝ) = 2 * β ^ 2 := Real.coe_toNNReal _ (by positivity)
  have h3 : ((β ^ 2).toNNReal : ℝ) = β ^ 2 := Real.coe_toNNReal _ (by positivity)
  constructor
  · refine le_of_eq_of_le ?_ (integral_mono (integrable_const _) hFi fun u => (hpt u).1)
    simp [h3]
  · refine (integral_mono hFi (integrable_const _) fun u => (hpt u).2).trans_eq ?_
    simp [h2]

/-- **The Cesàro bound without boundedness hypotheses** (`liminf_N A_N ≤ liminf_N F_N`): the
increments `A_N` are bounded by `sk_increment_bounds`. -/
theorem sk_liminf_increment_le_liminf_free_energy {β : ℝ} :
    liminf (fun N : ℕ => (∫ G, Real.log (∑ σ, Real.exp (β * H (N + 1) G σ)) ∂𝒢[N + 1]) -
        ∫ G, Real.log (∑ σ, Real.exp (β * H N G σ)) ∂𝒢[N]) atTop ≤
      liminf (fun N : ℕ => (N : ℝ)⁻¹ * ∫ G, Real.log (∑ σ, Real.exp (β * H N G σ)) ∂𝒢[N])
        atTop :=
  liminf_sub_le_liminf_inv_mul (u := fun N => ∫ G, Real.log (∑ σ, Real.exp (β * H N G σ)) ∂𝒢[N])
    (isBoundedUnder_of_eventually_le (a := Real.log 2 + β ^ 2)
      ((eventually_ge_atTop 1).mono fun _ hN => (sk_increment_bounds H hH hN).2))
    (isBoundedUnder_of_eventually_ge (a := Real.log 2 - β ^ 2 / 2)
      ((eventually_ge_atTop 1).mono fun _ hN => (sk_increment_bounds H hH hN).1))

end Bounds

section Approximation

/-- The average over the disorder `u` of a Gibbs average over `m` replicas of a bounded continuous
function of finitely many quantities that depend only on the replicas is an average of an integrable
function. -/
theorem integrable_integral_pi_energy' (β : ℝ) {m : ℕ} {M : ℝ} (f : (Fin m → Fin N → ℤˣ) → ℝ)
    (hf : ∀ σ, ‖f σ‖ ≤ M) :
    Integrable (fun u : Fin N × Fin N → ℝ => ∫ σ : Fin m → Fin N → ℤˣ, f σ
      ∂(Measure.pi fun _ => Measure.count.tilted energy'[β, N, u])) (γ[Fin N × Fin N]) :=
  integrable_integral_pi_count_tilted_of_bound _ (fun σ => by
    simp only [dotProduct]
    fun_prop) (fun _ => f) (fun _ => measurable_const) M fun _ => hf

variable (H : ∀ N : ℕ, (Fin N → Fin N → ℝ) → (Fin N → ℤˣ) → ℝ)
  (hH : ∀ N G σ, H N G σ = (Real.sqrt N)⁻¹ *
    ((fun i => ((σ i : ℤ) : ℝ)) ⬝ᵥ (Matrix.of G *ᵥ fun i => ((σ i : ℤ) : ℝ))))

include hH

/-- **The increments are averages of one bounded continuous function of `a_N` and the overlaps.**
For every `ε > 0` there are `m` and a bounded continuous function `F` of arrays of pairs of real
numbers such that, for all `N ≥ 1`, `|A_N - 𝔼_u ⟨F((a_N, R(σ^l, σ^l'))_{l, l'})⟩'| ≤ ε`, where
`⟨·⟩'` is the average over `m` replicas with the Gibbs measure of the auxiliary Hamiltonian and
`a_N = N/(N+1)`. This is Theorem 1.3 of the book for the cavity fields, with the pair `(a_N, R)` in
place of the overlap. -/
theorem exists_boundedContinuousFunction_increment_approx_prod (β : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (m : ℕ) (F : (Fin m → Fin m → ℝ × ℝ) →ᵇ ℝ), ∀ N : ℕ, 0 < N →
      |((∫ G, Real.log (∑ ρ, Real.exp (β * H (N + 1) G ρ)) ∂𝒢[N + 1]) -
          ∫ G, Real.log (∑ σ, Real.exp (β * H N G σ)) ∂𝒢[N]) -
        ∫ u : Fin N × Fin N → ℝ, ∫ σ : Fin m → Fin N → ℤˣ,
          F (fun l l' => ((N : ℝ) / ((N : ℝ) + 1), overlap[N, σ l, σ l']))
            ∂(Measure.pi fun _ => Measure.count.tilted energy'[β, N, u]) ∂(γ[Fin N × Fin N])| ≤
        ε := by
  obtain ⟨m, F, h⟩ := exists_boundedContinuousFunction_gram_approx_two_cosh_exp_measure.{0, 0}
    (X := ℝ × ℝ) (Cz := fun x => β ^ 2 * (2 * x.1) * x.2) (Cy := fun x => β ^ 2 * x.1 * x.2 ^ 2)
    (by fun_prop) (by fun_prop) (2 * β ^ 2).toNNReal (β ^ 2).toNNReal hε
  refine ⟨m, F, fun N hN => ?_⟩
  obtain ⟨hz, hz0, hzv, hzc⟩ := sk_cavity_z β hN
  obtain ⟨hy, hy0, hyv, hyc⟩ := sk_cavity_y β hN
  obtain ⟨hFi, hFeq⟩ := integrable_and_eq_aizenman_sims_starr H hH (β := β) hN _ fun _ => rfl
  rw [hFeq, ← integral_sub hFi (integrable_integral_pi_energy' β _ fun σ => F.norm_coe_le_norm _),
    ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le_const (C := ε) (ae_of_all _ fun u => ?_)).trans (by simp)
  exact h (Fin N → ℤˣ) (Measure.count.tilted energy'[β, N, u])
    (fun σ τ => ((N : ℝ) / ((N : ℝ) + 1), overlap[N, σ, τ])) _ _ _ _ _ _
    (aemeasurable_uncurry_of_countable hz.aemeasurable) hz hz0
    (fun σ => (hzv σ).trans (Real.le_coe_toNNReal _)) hzc
    (aemeasurable_uncurry_of_countable hy.aemeasurable) hy hy0
    (fun σ => (hyv σ).trans (Real.le_coe_toNNReal _)) hyc

/-- **The increments are averages of functions of finitely many overlaps (Panchenko Eq. (1.73)).**
For every `ε > 0` there are `m` and a bounded continuous function `F` of `m × m` matrices, which do
not depend on `N`, such that `|A_N - 𝔼_u ⟨F((R(σ^l, σ^l'))_{l, l'})⟩'| ≤ ε` for all large `N`. Here
`A_N = 𝔼 log Z_{N+1} - 𝔼 log Z_N`, and `⟨·⟩'` is the average over `m` replicas with the Gibbs
measure of the auxiliary Hamiltonian `H'(σ) = (√(N+1))⁻¹ σ ⬝ (u σ)`. -/
theorem exists_boundedContinuousFunction_increment_approx (β : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (m : ℕ) (F : (Fin m → Fin m → ℝ) →ᵇ ℝ), ∀ᶠ N : ℕ in atTop,
      |((∫ G, Real.log (∑ ρ, Real.exp (β * H (N + 1) G ρ)) ∂𝒢[N + 1]) -
          ∫ G, Real.log (∑ σ, Real.exp (β * H N G σ)) ∂𝒢[N]) -
        ∫ u : Fin N × Fin N → ℝ, ∫ σ : Fin m → Fin N → ℤˣ,
          F (fun l l' => overlap[N, σ l, σ l'])
            ∂(Measure.pi fun _ => Measure.count.tilted energy'[β, N, u]) ∂(γ[Fin N × Fin N])| ≤
        ε := by
  obtain ⟨m, F, h⟩ := exists_boundedContinuousFunction_increment_approx_prod H hH β (half_pos hε)
  refine ⟨m, F.compContinuous ⟨fun Q l l' => (1, Q l l'), by fun_prop⟩, ?_⟩
  -- `F` is uniformly continuous on the compact set of overlap arrays
  have hunif := Continuous.tendstoUniformly
    (fun (a : ℝ) (Q : Fin m → Fin m → Set.Icc (-1 : ℝ) 1) => F fun l l' => (a, (Q l l' : ℝ)))
    (F.continuous.comp (by fun_prop)) 1
  have ha := tendsto_natCast_div_add_atTop (1 : ℝ)
  filter_upwards [ha.eventually (Metric.tendstoUniformly_iff.1 hunif (ε / 2) (half_pos hε)),
    eventually_gt_atTop 0] with N hN hN0
  refine (abs_sub_le _ _ _).trans ((add_le_add (h N hN0) ?_).trans_eq (add_halves ε))
  rw [← integral_sub (integrable_integral_pi_energy' β _ fun σ => F.norm_coe_le_norm _)
    (integrable_integral_pi_energy' β _ fun σ => BoundedContinuousFunction.norm_coe_le_norm _ _),
    ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le_const (C := ε / 2) (ae_of_all _ fun u => ?_)).trans (by simp)
  rw [← integral_sub .of_finite .of_finite]
  refine (norm_integral_le_of_norm_le_const (C := ε / 2) (ae_of_all _ fun σ => ?_)).trans (by simp)
  have := (hN fun l l' => ⟨_, overlap_mem_Icc (σ l) (σ l')⟩).le
  rwa [dist_comm, Real.dist_eq] at this

end Approximation

end Cavity

end SpinGlasses
