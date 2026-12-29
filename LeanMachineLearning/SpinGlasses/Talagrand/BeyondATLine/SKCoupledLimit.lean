/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.NormIntegralLe
public import Mathlib.Analysis.Convex.FunctionTopology
import LeanMachineLearning.ForMathlib.Analysis.Convex.PointwiseLimitKink
import LeanMachineLearning.ForMathlib.Probability.Gibbs.Gaussian.TypeRestrictedLimit
import LeanMachineLearning.SpinGlasses.Talagrand.BeyondATLine.SKCoupledSeparation
import LeanMachineLearning.SpinGlasses.Talagrand.GuerraReplicaSymmetric.SKRandomField
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.StandardVector.GaussianPiLinearForm
public import LeanMachineLearning.SpinGlasses.Talagrand.BeyondATLine.SKCoupledFreeEnergy
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Def
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.LogSumExp
import LeanMachineLearning.ForMathlib.Data.Int.Order.Units
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.GaussianGram
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.LogMeanExp.GaussianLogSumExp
import LeanMachineLearning.SpinGlasses.Basic
import LeanMachineLearning.SpinGlasses.Panchenko.Foundations.GuerraToninelli
import LeanMachineLearning.SpinGlasses.Talagrand.DecoupledSystems.SKFirstMoment

/-!
# The limit of the coupled free energy (Talagrand, Theorem 1.9.6)

The coupled free energy `ψ_N(λ)` belongs to two copies of the SK model with the same disorder that
interact through `λ ∑ i, σ i τ i`.  This file proves both halves of Theorem 1.9.6.

*Existence of the limit, for all `β` and `h`.*  The book refers to Guerra and Toninelli for it.  For
two copies the variance of the energy depends on the overlap of the copies, and the free energy is
not known to be superadditive.  It is superadditive after restriction to pairs with a given overlap,
if the two blocks have the same overlap per site.  There are at most `2 N + 1` overlaps, so by
Gaussian concentration one of them carries the free energy up to `o(N)`.  The general theorem is
`ProbabilityTheory.exists_tendsto_inv_mul_integral_log_sum_exp_of_type`; here we compute the
covariances.

*The limit has a corner at `0` beyond the AT line.*  The functions `ψ_N` are convex
(`convexOn_skCoupledFreeEnergy`) with derivative `𝔼 ⟨R₁,₂⟩_λ` (`hasDerivAt_skCoupledFreeEnergy`),
and the derivatives at `λ` and `-λ` stay a fixed distance apart for large `N`
(`sk_coupled_derivative_separation`).  Hence the limit is not differentiable at `0`.

## Main declarations

* `SpinGlasses.exists_tendsto_inv_mul_integral_log_skCoupledPartition` and
  `SpinGlasses.exists_tendsto_skCoupledFreeEnergy`: existence of the limit.
* `SpinGlasses.sk_coupled_limit_not_differentiableAt`: a limit is not differentiable at `0`.
* `SpinGlasses.exists_sk_coupled_limit_not_differentiableAt`: Theorem 1.9.6.

## References

* M. Talagrand, *Spin Glasses: A Challenge for Mathematicians*, Vol. I, Theorem 1.9.6.
* F. Guerra, F. L. Toninelli, *The infinite volume limit in generalized mean field disordered
  models*, Markov Process. Related Fields 9, 2003.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Matrix Topology NNReal

namespace SpinGlasses

section Corner

/-- **Every limit of the coupled free energy has a corner at `0`** (the second half of
Theorem 1.9.6).  Let `q` be a fixed point (1.74) with the tanh-fourth-moment `q̂`, and
assume `β² (1 - 2q + q̂) > 1`.  If `ψ_{N+1}(λ) = skCoupledFreeEnergy (N + 1) β h λ` converges to
`ψ λ` for every `λ` in a neighbourhood `(-r, r)` of `0`, then `ψ` is not differentiable at `0`. -/
theorem sk_coupled_limit_not_differentiableAt (β h q qhat : ℝ)
    (hfix : ∫ z : ℝ, Real.tanh (β * Real.sqrt q * z + h) ^ 2 ∂(gaussianReal 0 1) = q)
    (hqhat : ∫ z : ℝ, Real.tanh (β * Real.sqrt q * z + h) ^ 4 ∂(gaussianReal 0 1) = qhat)
    (hAT : 1 < β ^ 2 * (1 - 2 * q + qhat)) {r : ℝ} (hr : 0 < r) {ψ : ℝ → ℝ}
    (hlim : ∀ lam ∈ Ioo (-r) r,
      Tendsto (fun N : ℕ => skCoupledFreeEnergy (N + 1) β h lam) atTop (𝓝 (ψ lam))) :
    ¬ DifferentiableAt ℝ ψ 0 := by
  obtain ⟨δ', hδ', hsep⟩ := sk_coupled_derivative_separation β h q qhat hfix hqhat hAT
  refine not_differentiableAt_of_convexOn_tendsto_of_derivative_gap (c := δ' / 2) hr
    (by positivity) (.of_forall fun N => (convexOn_skCoupledFreeEnergy (N + 1) β h).subset
      (subset_univ _) (convex_Ioo _ _))
    (.of_forall fun N x _ => hasDerivAt_skCoupledFreeEnergy (N + 1) β h x) hlim ?_
  intro lam hlam
  obtain ⟨N₀, hN₀⟩ := hsep lam hlam.1
  filter_upwards [eventually_ge_atTop N₀] with N hN
  exact (hN₀ N hN).le

end Corner

section Lipschitz

/-- The mean overlap of the coupled system lies in `[-1, 1]`: `|ψ_M'(λ)| ≤ 1`. -/
theorem abs_skCoupledOverlapMean_le (M : ℕ) (β h lam : ℝ) :
    |skCoupledOverlapMean M β h lam| ≤ 1 := by
  by_cases hM : M = 0
  · subst hM
    simp [skCoupledOverlapMean]
  have hMpos : (0 : ℝ) < M := by exact_mod_cast Nat.pos_of_ne_zero hM
  simp only [skCoupledOverlapMean_def]
  have hbound : ∀ g : FinPairs M → ℝ, ‖(∑ σ : Fin M → ℤˣ, ∑ τ : Fin M → ℤˣ,
      (∑ i, ((σ i : ℤ) : ℝ) * ((τ i : ℤ) : ℝ)) * Real.exp (skGibbsEnergy M β h g σ +
        skGibbsEnergy M β h g τ + lam * ∑ i, ((σ i : ℤ) : ℝ) * ((τ i : ℤ) : ℝ))) /
      skCoupledPartition M β h lam g‖ ≤ M := by
    intro g
    have hZ := skCoupledPartition_pos M β h lam g
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hZ, div_le_iff₀ hZ]
    calc |∑ σ : Fin M → ℤˣ, ∑ τ : Fin M → ℤˣ,
          (∑ i, ((σ i : ℤ) : ℝ) * ((τ i : ℤ) : ℝ)) * Real.exp (skGibbsEnergy M β h g σ +
            skGibbsEnergy M β h g τ + lam * ∑ i, ((σ i : ℤ) : ℝ) * ((τ i : ℤ) : ℝ))|
        ≤ ∑ σ : Fin M → ℤˣ, ∑ τ : Fin M → ℤˣ, |(∑ i, ((σ i : ℤ) : ℝ) * ((τ i : ℤ) : ℝ)) *
            Real.exp (skGibbsEnergy M β h g σ + skGibbsEnergy M β h g τ +
              lam * ∑ i, ((σ i : ℤ) : ℝ) * ((τ i : ℤ) : ℝ))| :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun σ _ =>
            Finset.abs_sum_le_sum_abs _ _)
      _ ≤ ∑ σ : Fin M → ℤˣ, ∑ τ : Fin M → ℤˣ, (M : ℝ) * Real.exp (skGibbsEnergy M β h g σ +
            skGibbsEnergy M β h g τ + lam * ∑ i, ((σ i : ℤ) : ℝ) * ((τ i : ℤ) : ℝ)) := by
          refine Finset.sum_le_sum fun σ _ => Finset.sum_le_sum fun τ _ => ?_
          rw [abs_mul, abs_of_pos (Real.exp_pos _)]
          refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
          refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
          calc ∑ i, |((σ i : ℤ) : ℝ) * ((τ i : ℤ) : ℝ)| ≤ ∑ _i : Fin M, (1 : ℝ) :=
                Finset.sum_le_sum fun i _ => by
                  rw [abs_mul, abs_unit_intCast, abs_unit_intCast, mul_one]
            _ = M := by simp
      _ = M * skCoupledPartition M β h lam g := by
          simp only [skCoupledPartition, Finset.mul_sum]
  have hint := norm_integral_le_of_ae_norm_le (μ := Measure.pi fun _ : FinPairs M =>
    gaussianReal 0 1) (ae_of_all _ hbound)
  rw [Real.norm_eq_abs] at hint
  rw [abs_mul, abs_of_pos (inv_pos.2 hMpos), inv_mul_le_iff₀ hMpos, mul_one]
  exact hint

/-- The coupled free energy is `1`-Lipschitz in the coupling. -/
theorem lipschitzWith_skCoupledFreeEnergy (M : ℕ) (β h : ℝ) :
    LipschitzWith 1 (skCoupledFreeEnergy M β h) := by
  refine lipschitzWith_of_nnNorm_deriv_le (fun x => (hasDerivAt_skCoupledFreeEnergy M β h x)
    |>.differentiableAt) fun x => ?_
  rw [(hasDerivAt_skCoupledFreeEnergy M β h x).deriv]
  have := abs_skCoupledOverlapMean_le M β h x
  rw [← NNReal.coe_le_coe]
  simpa [Real.norm_eq_abs] using this

end Lipschitz

section Existence

/-- The unnormalized overlap `∑ i, σ i τ i` of two configurations, as a real number. -/
local notation "⟪" σ ", " τ "⟫ₛ" => (fun i => ((σ i : ℤ) : ℝ)) ⬝ᵥ fun i => ((τ i : ℤ) : ℝ)

/-- **The covariance of the pair field of two copies with the same disorder.**  For the field
`H(σ) + H(τ)`, where `H` is the pair field of the SK model, the covariance at `(σ, τ)` and
`(σ', τ')` is `β² / 2` times the sum of `S² / N - 1` over the four scalar products `S` of `σ` or `τ`
with `σ'` or `τ'`. -/
theorem integral_sk_pair_field_two_copies_mul {N : ℕ} (hN : 0 < N) (β : ℝ)
    (σ τ σ' τ' : Fin N → ℤˣ) :
    ∫ g : FinPairs N → ℝ,
      ((√N)⁻¹ * β * ∑ r : FinPairs N, g r * ((σ r.val.1 : ℤ) : ℝ) * ((σ r.val.2 : ℤ) : ℝ) +
        (√N)⁻¹ * β * ∑ r : FinPairs N, g r * ((τ r.val.1 : ℤ) : ℝ) * ((τ r.val.2 : ℤ) : ℝ)) *
      ((√N)⁻¹ * β * ∑ r : FinPairs N, g r * ((σ' r.val.1 : ℤ) : ℝ) * ((σ' r.val.2 : ℤ) : ℝ) +
        (√N)⁻¹ * β * ∑ r : FinPairs N, g r * ((τ' r.val.1 : ℤ) : ℝ) * ((τ' r.val.2 : ℤ) : ℝ))
      ∂(Measure.pi fun _ : FinPairs N => gaussianReal 0 1) =
    β ^ 2 / 2 * ((⟪σ, σ'⟫ₛ ^ 2 + ⟪σ, τ'⟫ₛ ^ 2 + ⟪τ, σ'⟫ₛ ^ 2 + ⟪τ, τ'⟫ₛ ^ 2) / N - 4) := by
  have h (σ τ : Fin N → ℤˣ) := integral_sk_pair_field_mul_eq_overlap hN β σ τ
  simp only [← dotProduct_const_pair_spin, ← add_dotProduct,
    integral_dotProduct_mul_dotProduct_pi_gaussianReal, dotProduct_add] at h ⊢
  simp only [add_dotProduct, h]
  have hN' : (N : ℝ) ≠ 0 := (Nat.cast_pos.2 hN).ne'
  field_simp
  ring

/-- The variance of the pair field of two copies is at most `2 β² N`. -/
theorem integral_sk_pair_field_two_copies_sq_le {N : ℕ} (hN : 0 < N) (β : ℝ)
    (σ τ : Fin N → ℤˣ) :
    ∫ g : FinPairs N → ℝ,
      ((√N)⁻¹ * β * ∑ r : FinPairs N, g r * ((σ r.val.1 : ℤ) : ℝ) * ((σ r.val.2 : ℤ) : ℝ) +
        (√N)⁻¹ * β * ∑ r : FinPairs N, g r * ((τ r.val.1 : ℤ) : ℝ) * ((τ r.val.2 : ℤ) : ℝ)) ^ 2
      ∂(Measure.pi fun _ : FinPairs N => gaussianReal 0 1) ≤ N * (2 * β ^ 2) := by
  have h1 : ⟪σ, τ⟫ₛ ^ 2 ≤ (N : ℝ) ^ 2 := by
    have h := abs_le.1 (Int.abs_sum_units_mul_units_le (R := ℝ) σ τ)
    rw [Fintype.card_fin] at h
    exact sq_le_sq' h.1 h.2
  simp only [sq (_ + _), integral_sk_pair_field_two_copies_mul hN, dotProduct_units_cast_self,
    Fintype.card_fin, dotProduct_comm (fun i => ((τ i : ℤ) : ℝ)) fun i => ((σ i : ℤ) : ℝ)]
  have h2 : ((N : ℝ) ^ 2 + ⟪σ, τ⟫ₛ ^ 2 + ⟪σ, τ⟫ₛ ^ 2 + N ^ 2) / N ≤ 4 * N := by
    rw [div_le_iff₀ (Nat.cast_pos.2 hN)]
    linarith
  calc _ ≤ β ^ 2 / 2 * (4 * N) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = N * (2 * β ^ 2) := by ring

/-- The field and the coupling of two copies are at most `N (2 |h| + |λ|)`. -/
theorem abs_sk_two_copies_bias_le (N : ℕ) (h lam : ℝ) (σ τ : Fin N → ℤˣ) :
    |h * ∑ i, ((σ i : ℤ) : ℝ) + h * ∑ i, ((τ i : ℤ) : ℝ) +
      lam * ∑ i, ((σ i : ℤ) : ℝ) * ((τ i : ℤ) : ℝ)| ≤ N * (2 * |h| + |lam|) := by
  have h1 := Int.abs_sum_units_cast_le (R := ℝ) σ
  have h2 := Int.abs_sum_units_cast_le (R := ℝ) τ
  have h3 := Int.abs_sum_units_mul_units_le (R := ℝ) σ τ
  rw [Fintype.card_fin] at h1 h2 h3
  refine (abs_add_three _ _ _).trans ?_
  rw [abs_mul, abs_mul, abs_mul]
  linarith [mul_le_mul_of_nonneg_left h1 (abs_nonneg h),
    mul_le_mul_of_nonneg_left h2 (abs_nonneg h), mul_le_mul_of_nonneg_left h3 (abs_nonneg lam)]

/-- The convexity defect of `x ↦ x²` for blocks of sizes `n` and `m` with unnormalized overlaps `x`
and `y`. -/
theorem sq_div_add_sq_div_sub_sq_div {n m : ℝ} (hn : 0 < n) (hm : 0 < m) (x y : ℝ) :
    x ^ 2 / n + y ^ 2 / m - (x + y) ^ 2 / (n + m) =
      (m * x - n * y) ^ 2 / (n * m * (n + m)) := by
  field_simp
  ring

/-- The convexity defect is at most `4 m` if `|x| ≤ n` and `|y| ≤ m`. -/
theorem sq_mul_sub_mul_div_le {n m x y : ℝ} (hn : 0 < n) (hm : 0 < m) (hx : |x| ≤ n)
    (hy : |y| ≤ m) : (m * x - n * y) ^ 2 / (n * m * (n + m)) ≤ 4 * m := by
  have h1 : |m * x - n * y| ≤ 2 * (n * m) := by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_pos hn, abs_of_pos hm]
    linarith [mul_le_mul_of_nonneg_left hx hm.le, mul_le_mul_of_nonneg_left hy hn.le]
  have h2 := sq_le_sq' (abs_le.1 h1).1 (abs_le.1 h1).2
  have h3 : 0 ≤ n * m ^ 3 := by positivity
  rw [div_le_iff₀ (by positivity)]
  linarith

/-- **The covariance defect of two blocks, for two copies.**  Let `X n` be the pair field of two
copies of the SK model with `n` spins, and let `D(p, q)` be the covariance of the independent sum of
the fields of blocks of `N` and `M` spins, minus the covariance of the field of the concatenated
system.  Then `D(p, p) - D(p, q)` is at most `β²` times the convexity defect of the overlaps
`∑ i, σ i τ i` of the two copies of `p` in the two blocks.  This bound vanishes if the two blocks
have the same overlap per site. -/
theorem sk_two_copies_covariance_defect_sub_le {N M : ℕ} (hN : 0 < N) (hM : 0 < M) (β : ℝ)
    {X : ∀ n : ℕ, (Fin n → ℤˣ) × (Fin n → ℤˣ) → (FinPairs n → ℝ) → ℝ}
    (hX : ∀ n p g, X n p g =
      (√n)⁻¹ * β * ∑ r : FinPairs n, g r * ((p.1 r.val.1 : ℤ) : ℝ) * ((p.1 r.val.2 : ℤ) : ℝ) +
        (√n)⁻¹ * β * ∑ r : FinPairs n, g r * ((p.2 r.val.1 : ℤ) : ℝ) * ((p.2 r.val.2 : ℤ) : ℝ))
    (p q : ((Fin N → ℤˣ) × (Fin N → ℤˣ)) × ((Fin M → ℤˣ) × (Fin M → ℤˣ))) :
    (∫ g, X N p.1 g * X N p.1 g ∂(Measure.pi fun _ => gaussianReal 0 1) +
        ∫ g, X M p.2 g * X M p.2 g ∂(Measure.pi fun _ => gaussianReal 0 1) -
        ∫ g, X (N + M) (Fin.append p.1.1 p.2.1, Fin.append p.1.2 p.2.2) g *
          X (N + M) (Fin.append p.1.1 p.2.1, Fin.append p.1.2 p.2.2) g
          ∂(Measure.pi fun _ => gaussianReal 0 1)) -
      (∫ g, X N p.1 g * X N q.1 g ∂(Measure.pi fun _ => gaussianReal 0 1) +
        ∫ g, X M p.2 g * X M q.2 g ∂(Measure.pi fun _ => gaussianReal 0 1) -
        ∫ g, X (N + M) (Fin.append p.1.1 p.2.1, Fin.append p.1.2 p.2.2) g *
          X (N + M) (Fin.append q.1.1 q.2.1, Fin.append q.1.2 q.2.2) g
          ∂(Measure.pi fun _ => gaussianReal 0 1)) ≤
      β ^ 2 * ((M * ⟪p.1.1, p.1.2⟫ₛ - N * ⟪p.2.1, p.2.2⟫ₛ) ^ 2 / (N * M * (N + M))) := by
  have hNr : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have hMr : (0 : ℝ) < M := Nat.cast_pos.2 hM
  simp only [hX, integral_sk_pair_field_two_copies_mul hN, integral_sk_pair_field_two_copies_mul hM,
    integral_sk_pair_field_two_copies_mul (add_pos hN hM), dotProduct_cast_append,
    dotProduct_units_cast_self, Fintype.card_fin,
    dotProduct_comm (fun i => ((p.1.2 i : ℤ) : ℝ)) fun i => ((p.1.1 i : ℤ) : ℝ),
    dotProduct_comm (fun i => ((p.2.2 i : ℤ) : ℝ)) fun i => ((p.2.1 i : ℤ) : ℝ)]
  push_cast
  have hd := sq_div_add_sq_div_sub_sq_div hNr hMr
  have hd0 (x y : ℝ) : 0 ≤ β ^ 2 / 2 * (x ^ 2 / N + y ^ 2 / M - (x + y) ^ 2 / (N + M)) := by
    rw [hd]
    positivity
  rw [← hd]
  have h1 := hd0 ⟪p.1.1, q.1.1⟫ₛ ⟪p.2.1, q.2.1⟫ₛ
  have h2 := hd0 ⟪p.1.1, q.1.2⟫ₛ ⟪p.2.1, q.2.2⟫ₛ
  have h3 := hd0 ⟪p.1.2, q.1.1⟫ₛ ⟪p.2.2, q.2.1⟫ₛ
  have h4 := hd0 ⟪p.1.2, q.1.2⟫ₛ ⟪p.2.2, q.2.2⟫ₛ
  have h5 : (N : ℝ) ^ 2 / N + M ^ 2 / M - (N + M) ^ 2 / (N + M) = 0 := by
    field_simp
    ring
  linear_combination h1 + h2 + h3 + h4 + β ^ 2 * h5

/-- The overlap of two configurations of `N` spins takes at most `2 N + 1` values, and
`log (2 N + 1) = o(N)`. -/
theorem tendsto_log_card_range_overlap_div :
    Tendsto (fun N : ℕ => Real.log (Nat.card (Set.range
      fun p : (Fin N → ℤˣ) × (Fin N → ℤˣ) => ∑ i, (p.1 i : ℤ) * (p.2 i : ℤ))) / N) atTop (𝓝 0) := by
  have hcard (N : ℕ) : Nat.card (Set.range
      fun p : (Fin N → ℤˣ) × (Fin N → ℤˣ) => ∑ i, (p.1 i : ℤ) * (p.2 i : ℤ)) ≤ 2 * N + 1 := by
    have hsub : (Set.range fun p : (Fin N → ℤˣ) × (Fin N → ℤˣ) => ∑ i, (p.1 i : ℤ) * (p.2 i : ℤ)) ⊆
        (Finset.Icc (-N : ℤ) N : Set ℤ) := by
      rintro _ ⟨p, rfl⟩
      simpa [abs_le] using Int.abs_sum_units_mul_units_le (R := ℤ) p.1 p.2
    refine (Nat.card_mono (Finset.finite_toSet _) hsub).trans_eq ?_
    simp
    omega
  have hlim : Tendsto (fun N : ℕ => Real.log (2 * N + 1) / N) atTop (𝓝 0) := by
    have h := (Real.tendsto_pow_log_div_mul_add_atTop (1 / 2) (-(1 / 2)) 1 (by norm_num)).comp
      (tendsto_atTop_add_const_right atTop (1 : ℝ)
        (tendsto_natCast_atTop_atTop.const_mul_atTop (two_pos (α := ℝ))))
    refine h.congr fun N => ?_
    simp only [Function.comp_apply, pow_one]
    congr 1
    ring
  refine squeeze_zero (fun N => div_nonneg (Real.log_natCast_nonneg _) (Nat.cast_nonneg N))
    (fun N => ?_) hlim
  have : 0 < Nat.card (Set.range
      fun p : (Fin N → ℤˣ) × (Fin N → ℤˣ) => ∑ i, (p.1 i : ℤ) * (p.2 i : ℤ)) := Nat.card_pos
  gcongr
  exact_mod_cast hcard N

/-- The pair field of two copies of the SK model with the same disorder. -/
local notation "𝖧[" N ", " β "]" => fun (p : (Fin N → ℤˣ) × (Fin N → ℤˣ)) (g : FinPairs N → ℝ) =>
  (√(N : ℝ))⁻¹ * β * ∑ r : FinPairs N, g r * ((Prod.fst p (Prod.fst (Subtype.val r)) : ℤ) : ℝ) *
      ((Prod.fst p (Prod.snd (Subtype.val r)) : ℤ) : ℝ) +
    (√(N : ℝ))⁻¹ * β * ∑ r : FinPairs N, g r * ((Prod.snd p (Prod.fst (Subtype.val r)) : ℤ) : ℝ) *
      ((Prod.snd p (Prod.snd (Subtype.val r)) : ℤ) : ℝ)

/-- The fields `h` of the two copies and their coupling. -/
local notation "𝖻[" N ", " h ", " lam "]" => fun (p : (Fin N → ℤˣ) × (Fin N → ℤˣ)) =>
  h * ∑ i, ((Prod.fst p i : ℤ) : ℝ) + h * ∑ i, ((Prod.snd p i : ℤ) : ℝ) +
    lam * ∑ i, ((Prod.fst p i : ℤ) : ℝ) * ((Prod.snd p i : ℤ) : ℝ)

/-- The coupled partition function in terms of the pair field of two copies. -/
theorem skCoupledPartition_eq_sum_exp_pair_field (N : ℕ) (β h lam : ℝ) (g : FinPairs N → ℝ) :
    skCoupledPartition N β h lam g = ∑ p, Real.exp (𝖧[N, β] p g + 𝖻[N, h, lam] p) := by
  rw [skCoupledPartition_def, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun τ _ => congrArg Real.exp ?_
  simp only [skGibbsEnergy_def]
  ring

/-- The pair field of two copies is a centered Gaussian field. -/
theorem hasGaussianLaw_sk_pair_field_two_copies (N : ℕ) (β : ℝ) :
    HasGaussianLaw (fun g p => 𝖧[N, β] p g) (Measure.pi fun _ : FinPairs N => gaussianReal 0 1) ∧
      ∀ p, ∫ g, 𝖧[N, β] p g ∂(Measure.pi fun _ : FinPairs N => gaussianReal 0 1) = 0 := by
  simp only [← dotProduct_const_pair_spin, ← add_dotProduct]
  exact ⟨hasGaussianLaw_dotProduct_family fun (p : (Fin N → ℤˣ) × (Fin N → ℤˣ)) =>
    (fun r : FinPairs N => (√N)⁻¹ * β * ((p.1 r.val.1 : ℤ) : ℝ) * ((p.1 r.val.2 : ℤ) : ℝ)) +
      fun r : FinPairs N => (√N)⁻¹ * β * ((p.2 r.val.1 : ℤ) : ℝ) * ((p.2 r.val.2 : ℤ) : ℝ),
    fun p => integral_dotProduct_pi_gaussianReal _⟩

/-- The coupled log-partition function is at most linear in the number of spins. -/
theorem integral_log_skCoupledPartition_le {N : ℕ} (hN : 0 < N) (β h lam : ℝ) :
    ∫ g, Real.log (skCoupledPartition N β h lam g)
        ∂(Measure.pi fun _ : FinPairs N => gaussianReal 0 1) ≤
      N * (2 * Real.log 2 + (2 * |h| + |lam|) + β ^ 2) := by
  obtain ⟨hG, h0⟩ := hasGaussianLaw_sk_pair_field_two_copies N β
  have h1 := integral_log_sum_exp_add_le_of_integral_sq_le (fun p => hG.eval p) h0
    (fun p => integral_sk_pair_field_two_copies_sq_le hN β p.1 p.2) 𝖻[N, h, lam]
  have h2 := (le_abs_self _).trans (abs_log_sum_exp_le_of_forall 𝖻[N, h, lam] fun p =>
    abs_sk_two_copies_bias_le N h lam p.1 p.2)
  have h3 : Real.log (Fintype.card ((Fin N → ℤˣ) × (Fin N → ℤˣ))) = N * (2 * Real.log 2) := by
    rw [Fintype.card_prod, card_spin_configurations, Fintype.card_fin, ← pow_add]
    push_cast
    rw [Real.log_pow]
    push_cast
    ring
  simp only [skCoupledPartition_eq_sum_exp_pair_field]
  rw [h3] at h2
  linarith

/-- Two pairs of configurations are determined by the pair of the concatenated configurations. -/
theorem injective_append_prod_append {α : Type*} (N M : ℕ) : Function.Injective
    fun p : ((Fin N → α) × (Fin N → α)) × ((Fin M → α) × (Fin M → α)) =>
      (Fin.append p.1.1 p.2.1, Fin.append p.1.2 p.2.2) :=
  ((Fin.appendEquiv N M).injective.prodMap (Fin.appendEquiv N M).injective).comp
    (Equiv.prodProdProdComm _ _ _ _).injective

/-- **The coupled log-partition function has a limit per site**, for all `β`, `h` and `λ`.  This is
the general limit theorem `exists_tendsto_inv_mul_integral_log_sum_exp_of_type`, with the overlap
`∑ i, σ i τ i` as the type of the pair `(σ, τ)`. -/
theorem exists_tendsto_inv_mul_integral_log_skCoupledPartition (β h lam : ℝ) :
    ∃ L : ℝ, Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * ∫ g, Real.log (skCoupledPartition N β h lam g)
      ∂(Measure.pi fun _ : FinPairs N => gaussianReal 0 1)) atTop (𝓝 L) := by
  let c : ∀ N : ℕ, (Fin N → ℤˣ) × (Fin N → ℤˣ) → ℤ := fun N p => ∑ i, (p.1 i : ℤ) * (p.2 i : ℤ)
  have hcr (N : ℕ) (p : (Fin N → ℤˣ) × (Fin N → ℤˣ)) : ⟪p.1, p.2⟫ₛ = c N p := by
    simp [c, dotProduct]
  have hcN (N : ℕ) (p : (Fin N → ℤˣ) × (Fin N → ℤˣ)) : |(c N p : ℝ)| ≤ N := by
    rw [← hcr]
    simpa [dotProduct] using Int.abs_sum_units_mul_units_le (R := ℝ) p.1 p.2
  simp only [skCoupledPartition_eq_sum_exp_pair_field]
  refine exists_tendsto_inv_mul_integral_log_sum_exp_of_type
    (A := fun N => (Fin N → ℤˣ) × (Fin N → ℤˣ)) (Ω := fun N => FinPairs N → ℝ)
    (H := fun N => 𝖧[N, β]) (b := fun N => 𝖻[N, h, lam])
    (c := c) (K := 4 * β ^ 2) (V := 2 * β ^ 2)
    (C := 2 * Real.log 2 + (2 * |h| + |lam|) + β ^ 2)
    (fun N M p => (Fin.append p.1.1 p.2.1, Fin.append p.1.2 p.2.2)) injective_append_prod_append
    (fun N _ => (hasGaussianLaw_sk_pair_field_two_copies N β).1)
    (fun N _ => (hasGaussianLaw_sk_pair_field_two_copies N β).2)
    (fun N hN p => integral_sk_pair_field_two_copies_sq_le hN β p.1 p.2) (fun N M p => ?_)
    (fun N M p => ?_) tendsto_log_card_range_overlap_div (fun N M hN hM p q hp _ => ?_)
    (fun N M hN hM p q => ?_) fun N hN => ?_
  · simp only [Fin.sum_univ_add, Fin.append_left, Fin.append_right]
    ring
  · simp only [c, Fin.sum_univ_add, Fin.append_left, Fin.append_right]
  · have hdef := sk_two_copies_covariance_defect_sub_le hN hM β (X := fun N => 𝖧[N, β])
      (fun _ _ _ => rfl) p q
    have hz : (M : ℝ) * c N p.1 - N * c M p.2 = 0 := by
      simp only [nsmul_eq_mul] at hp
      exact sub_eq_zero.2 (by exact_mod_cast hp)
    rw [hcr, hcr, hz] at hdef
    simpa using hdef
  · refine (sk_two_copies_covariance_defect_sub_le hN hM β (X := fun N => 𝖧[N, β])
      (fun _ _ _ => rfl) p q).trans ?_
    rw [hcr, hcr]
    refine (mul_le_mul_of_nonneg_left (sq_mul_sub_mul_div_le (Nat.cast_pos.2 hN)
      (Nat.cast_pos.2 hM) (hcN N p.1) (hcN M p.2)) (sq_nonneg β)).trans_eq ?_
    ring
  · simpa only [skCoupledPartition_eq_sum_exp_pair_field] using
      integral_log_skCoupledPartition_le hN β h lam

/-- **The limit of the coupled free energy exists** (the first half of Theorem 1.9.6): for all `β`
and `h` there is a function `ψ` with `ψ_N(λ) → ψ(λ)` for every real `λ`.  The limit is convex and
`1`-Lipschitz, and it vanishes at `0`. -/
theorem exists_tendsto_skCoupledFreeEnergy (β h : ℝ) :
    ∃ ψ : ℝ → ℝ, (∀ lam, Tendsto (fun N => skCoupledFreeEnergy N β h lam) atTop (𝓝 (ψ lam))) ∧
      ConvexOn ℝ Set.univ ψ ∧ LipschitzWith 1 ψ ∧ ψ 0 = 0 := by
  choose L hL using exists_tendsto_inv_mul_integral_log_skCoupledPartition β h
  have hψ (lam : ℝ) : Tendsto (fun N => skCoupledFreeEnergy N β h lam) atTop
      (𝓝 (L lam - L 0)) := by
    simpa only [skCoupledFreeEnergy_def, mul_sub] using (hL lam).sub (hL 0)
  have hpt := tendsto_pi_nhds.2 hψ
  exact ⟨fun lam => L lam - L 0, hψ,
    isClosed_setOfPred_convexOn.mem_of_tendsto hpt (.of_forall fun N =>
      convexOn_skCoupledFreeEnergy N β h),
    (isClosed_setOfPred_lipschitzWith 1).mem_of_tendsto hpt (.of_forall fun N =>
      lipschitzWith_skCoupledFreeEnergy N β h), sub_self _⟩

/-- **Theorem 1.9.6.**  Let `q` be a fixed point (1.74) with the tanh-fourth-moment
`q̂`, and assume `β² (1 - 2q + q̂) > 1`.  Then `ψ_N(λ)` converges for every `λ` to a limit `ψ(λ)`,
and `ψ` is not differentiable at `0`.  The convergence holds for all `β` and `h`
(`exists_tendsto_skCoupledFreeEnergy`). -/
theorem exists_sk_coupled_limit_not_differentiableAt (β h q qhat : ℝ)
    (hfix : ∫ z : ℝ, Real.tanh (β * √q * z + h) ^ 2 ∂(gaussianReal 0 1) = q)
    (hqhat : ∫ z : ℝ, Real.tanh (β * √q * z + h) ^ 4 ∂(gaussianReal 0 1) = qhat)
    (hAT : 1 < β ^ 2 * (1 - 2 * q + qhat)) :
    ∃ ψ : ℝ → ℝ, (∀ lam, Tendsto (fun N => skCoupledFreeEnergy N β h lam) atTop (𝓝 (ψ lam))) ∧
      ¬ DifferentiableAt ℝ ψ 0 := by
  obtain ⟨ψ, hψ, -⟩ := exists_tendsto_skCoupledFreeEnergy β h
  exact ⟨ψ, hψ, sk_coupled_limit_not_differentiableAt β h q qhat hfix hqhat hAT one_pos
    fun lam _ => (hψ lam).comp (tendsto_add_atTop_nat 1)⟩

end Existence

end SpinGlasses
