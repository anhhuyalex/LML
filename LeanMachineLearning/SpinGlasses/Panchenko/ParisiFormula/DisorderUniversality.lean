/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Moment.MomentHolder
import LeanMachineLearning.ForMathlib.Probability.Moments.LogMeanExp.LogPartitionUniversality
import LeanMachineLearning.SpinGlasses.Panchenko.ParisiFormula.ParisiFormula
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.SqrtSub
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.StandardVector.GaussianPiLinearForm
public import LeanMachineLearning.SpinGlasses.OverlapNotation
public import LeanMachineLearning.SpinGlasses.Panchenko.ParisiFormula.OverlapLawFunctional
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.GaussianGram
import LeanMachineLearning.SpinGlasses.Panchenko.Foundations.MixedPSpin

/-!
# Universality in the disorder

The free energies of the Ising spin glasses do not depend on the law of the disorder in the limit
`N → ∞`. The disorder variables must be independent, with mean zero, variance one and bounded third
absolute moments. They need not have the same law. In particular, the Parisi formula holds for every
such disorder, for example for random signs.

The general theorems are about Hamiltonians `H(σ) = ∑ₖ X k a k(σ)` with `|a k| ≤ A k`. If the `X k`
are replaced by standard Gaussian variables, then the free energy `N⁻¹ 𝔼 log ∑_σ exp H(σ)` changes
by at most `M / 2 N⁻¹ ∑ₖ A k ^ 3`, where `M` is a bound on the third moments.

## Main declarations

* `SpinGlasses.abs_inv_mul_integral_log_sum_exp_sub_gaussian_le`: the comparison with the Gaussian
  disorder for general coefficients.
* `SpinGlasses.tendsto_inv_mul_integral_log_sum_exp_parisiInfimum_of_iIndepFun`: the Parisi formula
  for general coefficients and a general disorder.
* `SpinGlasses.mixedPSpin_abs_free_energy_sub_gaussian_le` and
  `SpinGlasses.mixedPSpin_tendsto_parisiInfimum_of_iIndepFun`: these results for finite mixtures of
  `p`-spin interactions.
* `SpinGlasses.sk_abs_free_energy_sub_gaussian_le` (Carmona–Hu) and
  `SpinGlasses.sk_tendsto_parisiInfimum_of_iIndepFun`: these results for the
  Sherrington–Kirkpatrick model.

## References

* [P. Carmona, Y. Hu, *Universality in Sherrington-Kirkpatrick's spin glass model*, Ann. Inst. H.
  Poincaré Probab. Statist. 42, 2006].
* [D. Panchenko, *The Sherrington-Kirkpatrick Model*, Springer, 2013], Section 3.8.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Function
open scoped Matrix

namespace SpinGlasses

open scoped IsingPerturbation

/-- **Comparison of a general disorder with the Gaussian disorder.** Let `H(σ) = ∑ₖ X k a k(σ)` with
`|a k| ≤ A k`. The variables `X k` are independent, with mean zero, variance one and third absolute
moments at most `M`. If they are replaced by independent standard Gaussian variables, then
`c 𝔼 log ∑_σ exp H(σ)` changes by at most `M / 2 c ∑ₖ A k ^ 3`. In the applications, `c = N⁻¹`. -/
theorem abs_inv_mul_integral_log_sum_exp_sub_gaussian_le {S K : Type*} [Fintype S] [Nonempty S]
    [Fintype K] {a : K → S → ℝ} {A : K → ℝ} (hA : ∀ k σ, |a k σ| ≤ A k) {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {X : K → Ω → ℝ} (hX : iIndepFun X P)
    (hXm : ∀ k, AEMeasurable (X k) P) (hX3 : ∀ k, Integrable (fun ω => |X k ω| ^ 3) P)
    (h1 : ∀ k, ∫ ω, X k ω ∂P = 0) (h2 : ∀ k, ∫ ω, X k ω ^ 2 ∂P = 1) {M : ℝ}
    (hM : ∀ k, ∫ ω, |X k ω| ^ 3 ∂P ≤ M) {c : ℝ} (hc : 0 ≤ c) :
    |c * (∫ ω, Real.log (∑ σ, Real.exp (∑ k, X k ω * a k σ)) ∂P) -
      c * ∫ g, Real.log (∑ σ, Real.exp (∑ k, g k * a k σ))
        ∂(Measure.pi fun _ : K => gaussianReal 0 1)| ≤ M / 2 * (c * ∑ k, A k ^ 3) := by
  have := hX.isProbabilityMeasure
  let _ : MeasurableSpace S := ⊤
  have h := abs_integral_log_integral_exp_sum_mul_sub_gaussian_le (η := (Measure.count : Measure S))
    (a := a) (A := A) (fun k => measurable_from_top.aemeasurable) (fun k => ae_of_all _ (hA k)) hX
    hXm hX3 h1 h2
  simp only [integral_count] at h
  rw [← mul_sub, abs_mul, abs_of_nonneg hc]
  refine (mul_le_mul_of_nonneg_left h hc).trans ?_
  simp only [Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  have hA0 : 0 ≤ A k := (abs_nonneg _).trans (hA k (Classical.arbitrary S))
  have h3 := one_le_integral_abs_pow_of_integral_sq_eq_one (by norm_num) (hX3 k) (h2 k)
  calc _ ≤ c * (A k ^ 3 / 6 * (M + 2 * M)) := by
        have := hM k
        gcongr
        linarith
    _ = _ := by ring

/-- **The Parisi formula for a general disorder.** Let `H_N(σ) = ∑ₖ X k a k(σ)`, where the
coefficients are such that a Gaussian disorder has the covariance `N ξ(R)` with
`ξ(x) = ∑ₚ c p x^p`. If `|a k| ≤ A k` and `N⁻¹ ∑ₖ A k ^ 3 → 0`, then the Parisi formula holds for
all independent variables `X k` with mean zero, variance one and bounded third absolute moments. -/
theorem tendsto_inv_mul_integral_log_sum_exp_parisiInfimum_of_iIndepFun {c : ℕ → ℝ}
    (hc : ∀ p, 0 ≤ c p) (hc0 : c 0 = 0) (hs : Summable fun p : ℕ => p * c p) {K : ℕ → Type*}
    [∀ N, Fintype (K N)] {a : ∀ N, K N → (Fin N → ℤˣ) → ℝ}
    (hcov : ∀ N, 0 < N → ∀ σ τ, ∑ k, a N k σ * a N k τ = N * ∑' p, c p * overlap[N, σ, τ] ^ p)
    {A : ∀ N, K N → ℝ} (hA : ∀ N k σ, |a N k σ| ≤ A N k)
    (hlim : Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * ∑ k, A N k ^ 3) atTop (𝓝 0)) {Ω : ℕ → Type*}
    [∀ N, MeasurableSpace (Ω N)] {P : ∀ N, Measure (Ω N)} {X : ∀ N, K N → Ω N → ℝ}
    (hX : ∀ N, iIndepFun (X N) (P N)) (hXm : ∀ N k, AEMeasurable (X N k) (P N))
    (hX3 : ∀ N k, Integrable (fun ω => |X N k ω| ^ 3) (P N)) (h1 : ∀ N k, ∫ ω, X N k ω ∂P N = 0)
    (h2 : ∀ N k, ∫ ω, X N k ω ^ 2 ∂P N = 1) {M : ℝ} (hM : ∀ N k, ∫ ω, |X N k ω| ^ 3 ∂P N ≤ M) :
    Tendsto (fun N : ℕ => (N : ℝ)⁻¹ *
        ∫ ω, Real.log (∑ σ, Real.exp (∑ k, X N k ω * a N k σ)) ∂P N) atTop
      (𝓝 (parisiInfimum (fun x => ∑' p : ℕ, p * c p * x ^ (p - 1))
        fun x => x * (∑' p : ℕ, p * c p * x ^ (p - 1)) - ∑' p, c p * x ^ p)) := by
  have hG := tendsto_inv_mul_integral_log_sum_exp_parisiInfimum_of_tsum hc hc0 hs
    (μ := fun N => Measure.pi fun _ : K N => gaussianReal 0 1)
    (H := fun N g σ => (fun k => a N k σ) ⬝ᵥ g)
    (fun N _ => hasGaussianLaw_dotProduct_family fun σ k => a N k σ)
    (fun N _ σ => integral_dotProduct_pi_gaussianReal _)
    (fun N hN σ τ => (integral_dotProduct_mul_dotProduct_pi_gaussianReal _ _).trans (hcov N hN σ τ))
  refine hG.congr_dist (squeeze_zero (fun _ => dist_nonneg) (fun N => ?_)
    (by simpa using hlim.const_mul (M / 2)))
  rw [dist_comm, Real.dist_eq]
  have := abs_inv_mul_integral_log_sum_exp_sub_gaussian_le (hA N) (hX N) (hXm N) (hX3 N) (h1 N)
    (h2 N) (hM N) (c := (N : ℝ)⁻¹) (by positivity)
  simpa only [dotProduct, mul_comm (a N _ _)] using this

section MixedPSpin

variable {s : Finset ℕ} {β : ℕ → ℝ} {N : ℕ}

/-- The coefficients of the mixed `p`-spin Hamiltonian in the disorder. -/
private theorem mixedPSpin_eq_sum_sigma {H : ((Σ p : s, Fin p → Fin N) → ℝ) → (Fin N → ℤˣ) → ℝ}
    (hH : ∀ x σ, H x σ = ∑ p : s, β p * ((√N)⁻¹ ^ ((p : ℕ) - 1) *
      ∑ idx, x ⟨p, idx⟩ * ∏ k, ((σ (idx k) : ℤ) : ℝ)))
    (x : (Σ p : s, Fin p → Fin N) → ℝ) (σ : Fin N → ℤˣ) :
    H x σ = ∑ k, x k * (β k.1 * ((√N)⁻¹ ^ ((k.1 : ℕ) - 1) * ∏ j, ((σ (k.2 j) : ℤ) : ℝ))) := by
  rw [hH, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun idx _ => by ring

private theorem abs_mixedPSpin_coeff_le (k : Σ p : s, Fin p → Fin N) (σ : Fin N → ℤˣ) :
    |β k.1 * ((√N)⁻¹ ^ ((k.1 : ℕ) - 1) * ∏ j, ((σ (k.2 j) : ℤ) : ℝ))| ≤
      |β k.1| * (√N)⁻¹ ^ ((k.1 : ℕ) - 1) := by
  have h : 0 ≤ (√(N : ℝ))⁻¹ ^ ((k.1 : ℕ) - 1) := by positivity
  rw [abs_mul, abs_mul, Finset.abs_prod, abs_of_nonneg h]
  simp only [abs_unit_intCast, Finset.prod_const_one, mul_one, le_refl]

/-- The sum of the cubes of the coefficients, divided by `N`. -/
private theorem inv_mul_sum_mixedPSpin_coeff_pow_three (hs : ∀ p ∈ s, 1 ≤ p) (hN : 0 < N) :
    (N : ℝ)⁻¹ * ∑ k : Σ p : s, Fin p → Fin N, (|β k.1| * (√N)⁻¹ ^ ((k.1 : ℕ) - 1)) ^ 3 =
      ∑ p ∈ s, |β p| ^ 3 * (√N)⁻¹ ^ (p - 1) := by
  have h : 0 < √(N : ℝ) := by positivity
  have hr : (N : ℝ) = √N ^ 2 := (Real.sq_sqrt N.cast_nonneg).symm
  rw [Fintype.sum_sigma, Finset.mul_sum, ← Finset.sum_coe_sort s]
  refine Finset.sum_congr rfl fun p _ => ?_
  obtain ⟨q, hq⟩ := Nat.exists_eq_add_of_le' (hs p p.property)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_pow, hq, Nat.add_sub_cancel]
  generalize √(N : ℝ) = r at h hr
  rw [hr]
  simp only [inv_pow]
  field_simp
  ring

/-- **Universality for finite mixtures of `p`-spin interactions.** Replace the disorder of the
Hamiltonian `∑_{p ∈ s} β p N^{-(p - 1) / 2} ∑ x_{i₁ … i_p} σ_{i₁} ⋯ σ_{i_p}` by a Gaussian disorder.
Then the free energy changes by at most `M / 2 ∑_{p ∈ s} |β p|³ N^{-(p - 1) / 2}`. The term with `p = 1`
does not tend to zero: the free energy depends on the law of a random external field. -/
theorem mixedPSpin_abs_free_energy_sub_gaussian_le (hs : ∀ p ∈ s, 1 ≤ p) (hN : 0 < N)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : (Σ p : s, Fin p → Fin N) → Ω → ℝ}
    (hX : iIndepFun X P) (hXm : ∀ k, AEMeasurable (X k) P)
    (hX3 : ∀ k, Integrable (fun ω => |X k ω| ^ 3) P) (h1 : ∀ k, ∫ ω, X k ω ∂P = 0)
    (h2 : ∀ k, ∫ ω, X k ω ^ 2 ∂P = 1) {M : ℝ} (hM : ∀ k, ∫ ω, |X k ω| ^ 3 ∂P ≤ M)
    {H : ((Σ p : s, Fin p → Fin N) → ℝ) → (Fin N → ℤˣ) → ℝ}
    (hH : ∀ x σ, H x σ = ∑ p : s, β p * ((√N)⁻¹ ^ ((p : ℕ) - 1) *
      ∑ idx, x ⟨p, idx⟩ * ∏ k, ((σ (idx k) : ℤ) : ℝ))) :
    |(N : ℝ)⁻¹ * (∫ ω, Real.log (∑ σ, Real.exp (H (fun k => X k ω) σ)) ∂P) -
      (N : ℝ)⁻¹ * ∫ g, Real.log (∑ σ, Real.exp (H g σ))
        ∂(Measure.pi fun _ => gaussianReal 0 1)| ≤
      M / 2 * ∑ p ∈ s, |β p| ^ 3 * (√N)⁻¹ ^ (p - 1) := by
  simp only [mixedPSpin_eq_sum_sigma hH]
  exact (abs_inv_mul_integral_log_sum_exp_sub_gaussian_le abs_mixedPSpin_coeff_le hX hXm hX3 h1 h2
    hM (by positivity)).trans_eq (by rw [inv_mul_sum_mixedPSpin_coeff_pow_three hs hN])

/-- **The Parisi formula for finite mixtures of `p`-spin interactions with a general disorder.** All
the interactions have `p ≥ 2`. -/
theorem mixedPSpin_tendsto_parisiInfimum_of_iIndepFun (hs : ∀ p ∈ s, 2 ≤ p) {Ω : ℕ → Type*}
    [∀ N, MeasurableSpace (Ω N)] {P : ∀ N, Measure (Ω N)}
    {X : ∀ N, (Σ p : s, Fin p → Fin N) → Ω N → ℝ}
    (hX : ∀ N, iIndepFun (X N) (P N)) (hXm : ∀ N k, AEMeasurable (X N k) (P N))
    (hX3 : ∀ N k, Integrable (fun ω => |X N k ω| ^ 3) (P N)) (h1 : ∀ N k, ∫ ω, X N k ω ∂P N = 0)
    (h2 : ∀ N k, ∫ ω, X N k ω ^ 2 ∂P N = 1) {M : ℝ} (hM : ∀ N k, ∫ ω, |X N k ω| ^ 3 ∂P N ≤ M)
    {H : ∀ N, ((Σ p : s, Fin p → Fin N) → ℝ) → (Fin N → ℤˣ) → ℝ}
    (hH : ∀ N x σ, H N x σ = ∑ p : s, β p * ((√N)⁻¹ ^ ((p : ℕ) - 1) *
      ∑ idx, x ⟨p, idx⟩ * ∏ k, ((σ (idx k) : ℤ) : ℝ))) :
    Tendsto (fun N : ℕ => (N : ℝ)⁻¹ *
        ∫ ω, Real.log (∑ σ, Real.exp (H N (fun k => X N k ω) σ)) ∂P N) atTop
      (𝓝 (parisiInfimum (fun x => ∑ p ∈ s, p * β p ^ 2 * x ^ (p - 1))
        fun x => x * (∑ p ∈ s, p * β p ^ 2 * x ^ (p - 1)) - ∑ p ∈ s, β p ^ 2 * x ^ p)) := by
  have hc : ∀ f : ℕ → ℝ, ∑' p, (if p ∈ s then f p else 0) = ∑ p ∈ s, f p := fun f => by
    rw [tsum_eq_sum (s := s) fun p hp => by simp [hp]]
    exact Finset.sum_congr rfl fun p hp => by simp [hp]
  have hsum : ∀ f : ℕ → ℝ, Summable fun p => if p ∈ s then f p else 0 := fun f =>
    summable_of_ne_finset_zero (s := s) fun p hp => by simp [hp]
  have key := tendsto_inv_mul_integral_log_sum_exp_parisiInfimum_of_iIndepFun
    (c := fun p => if p ∈ s then β p ^ 2 else 0) (fun p => by positivity)
    (by simpa using fun h => absurd (hs 0 h) (by norm_num))
    (by simpa only [mul_ite, mul_zero] using hsum _) (fun N hN σ τ => ?_)
    (fun N => abs_mixedPSpin_coeff_le (s := s) (β := β) (N := N)) ?_ hX hXm hX3 h1 h2 hM
  · simp only [fun N => mixedPSpin_eq_sum_sigma (hH N)]
    simpa only [mul_ite, ite_mul, mul_zero, zero_mul, hc] using key
  · have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
    simp only [ite_mul, zero_mul, hc]
    rw [Fintype.sum_sigma, Finset.mul_sum, ← Finset.sum_coe_sort s]
    refine Finset.sum_congr rfl fun p _ => ?_
    have h := pureCoeff_dotProduct_pureCoeff (ι := Fin N) ((one_le_two).trans (hs p p.property))
      (fun i => ((σ i : ℤ) : ℝ)) fun i => ((τ i : ℤ) : ℝ)
    simp only [Fintype.card_fin, dotProduct] at h ⊢
    rw [mul_left_comm, ← h, Finset.mul_sum]
    exact Finset.sum_congr rfl fun idx _ => by ring
  · have h0 : Tendsto (fun N : ℕ => (√(N : ℝ))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    have : Tendsto (fun N : ℕ => ∑ p ∈ s, |β p| ^ 3 * (√(N : ℝ))⁻¹ ^ (p - 1)) atTop (𝓝 0) := by
      rw [← Finset.sum_const_zero (s := s)]
      refine tendsto_finsetSum _ fun p hp => ?_
      simpa [zero_pow (Nat.sub_ne_zero_of_lt (hs p hp))] using
        (h0.pow (p - 1)).const_mul (|β p| ^ 3)
    refine this.congr' ((eventually_gt_atTop 0).mono fun N hN => ?_)
    exact (inv_mul_sum_mixedPSpin_coeff_pow_three (fun p hp => one_le_two.trans (hs p hp)) hN).symm

end MixedPSpin

section SK

variable {N : ℕ}

/-- The coefficients of the Hamiltonian of the SK model in the disorder. -/
private theorem mul_sk_eq_sum_prod (β : ℝ) {H : (Fin N × Fin N → ℝ) → (Fin N → ℤˣ) → ℝ}
    (hH : ∀ x σ, H x σ = (√N)⁻¹ * ∑ i, ∑ j, x (i, j) * ((σ i : ℤ) : ℝ) * ((σ j : ℤ) : ℝ))
    (x : Fin N × Fin N → ℝ) (σ : Fin N → ℤˣ) :
    β * H x σ = ∑ k, x k * (β * (√N)⁻¹ * (((σ k.1 : ℤ) : ℝ) * ((σ k.2 : ℤ) : ℝ))) := by
  rw [hH, Fintype.sum_prod_type, ← mul_assoc, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

private theorem abs_sk_coeff_le (β : ℝ) (k : Fin N × Fin N) (σ : Fin N → ℤˣ) :
    |β * (√N)⁻¹ * (((σ k.1 : ℤ) : ℝ) * ((σ k.2 : ℤ) : ℝ))| ≤ |β| * (√N)⁻¹ := by
  simp only [abs_mul, abs_unit_intCast, abs_of_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _)),
    mul_one, le_refl]

/-- The sum of the cubes of the coefficients, divided by `N`. -/
private theorem inv_mul_sum_sk_coeff_pow_three (N : ℕ) (β : ℝ) :
    (N : ℝ)⁻¹ * ∑ _k : Fin N × Fin N, (|β| * (√N)⁻¹) ^ 3 = |β| ^ 3 / √N := by
  rcases N.eq_zero_or_pos with rfl | hN
  · simp
  have h : 0 < √(N : ℝ) := by positivity
  have hr : (N : ℝ) = √N ^ 2 := (Real.sq_sqrt N.cast_nonneg).symm
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_mul]
  generalize √(N : ℝ) = r at h hr
  rw [hr]
  field_simp

/-- **Universality in the disorder** (Carmona–Hu). In the Sherrington–Kirkpatrick model, replace the
independent variables `x_{ij}` with mean zero, variance one and third absolute moments at most `M`
by standard Gaussian variables. Then the free energy changes by at most `|β|³ M / (2 √N)`. -/
theorem sk_abs_free_energy_sub_gaussian_le (β : ℝ) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Fin N × Fin N → Ω → ℝ} (hX : iIndepFun X P)
    (hXm : ∀ k, AEMeasurable (X k) P) (hX3 : ∀ k, Integrable (fun ω => |X k ω| ^ 3) P)
    (h1 : ∀ k, ∫ ω, X k ω ∂P = 0) (h2 : ∀ k, ∫ ω, X k ω ^ 2 ∂P = 1) {M : ℝ}
    (hM : ∀ k, ∫ ω, |X k ω| ^ 3 ∂P ≤ M) {H : (Fin N × Fin N → ℝ) → (Fin N → ℤˣ) → ℝ}
    (hH : ∀ x σ, H x σ = (√N)⁻¹ * ∑ i, ∑ j, x (i, j) * ((σ i : ℤ) : ℝ) * ((σ j : ℤ) : ℝ)) :
    |(N : ℝ)⁻¹ * (∫ ω, Real.log (∑ σ, Real.exp (β * H (fun k => X k ω) σ)) ∂P) -
      (N : ℝ)⁻¹ * ∫ g, Real.log (∑ σ, Real.exp (β * H g σ))
        ∂(Measure.pi fun _ => gaussianReal 0 1)| ≤ |β| ^ 3 * M / (2 * √N) := by
  simp only [mul_sk_eq_sum_prod β hH]
  refine (abs_inv_mul_integral_log_sum_exp_sub_gaussian_le (abs_sk_coeff_le β) hX hXm hX3 h1 h2 hM
    (inv_nonneg.2 N.cast_nonneg)).trans_eq ?_
  rw [inv_mul_sum_sk_coeff_pow_three]
  ring

/-- **The Parisi formula for the Sherrington–Kirkpatrick model with a general disorder.** -/
theorem sk_tendsto_parisiInfimum_of_iIndepFun (β : ℝ) {Ω : ℕ → Type*}
    [∀ N, MeasurableSpace (Ω N)] {P : ∀ N, Measure (Ω N)} {X : ∀ N, Fin N × Fin N → Ω N → ℝ}
    (hX : ∀ N, iIndepFun (X N) (P N)) (hXm : ∀ N k, AEMeasurable (X N k) (P N))
    (hX3 : ∀ N k, Integrable (fun ω => |X N k ω| ^ 3) (P N)) (h1 : ∀ N k, ∫ ω, X N k ω ∂P N = 0)
    (h2 : ∀ N k, ∫ ω, X N k ω ^ 2 ∂P N = 1) {M : ℝ} (hM : ∀ N k, ∫ ω, |X N k ω| ^ 3 ∂P N ≤ M)
    {H : ∀ N, (Fin N × Fin N → ℝ) → (Fin N → ℤˣ) → ℝ}
    (hH : ∀ N x σ, H N x σ = (√N)⁻¹ * ∑ i, ∑ j, x (i, j) * ((σ i : ℤ) : ℝ) * ((σ j : ℤ) : ℝ)) :
    Tendsto (fun N : ℕ => (N : ℝ)⁻¹ *
        ∫ ω, Real.log (∑ σ, Real.exp (β * H N (fun k => X N k ω) σ)) ∂P N) atTop
      (𝓝 (parisiInfimum (fun x => 2 * β ^ 2 * x) fun x => β ^ 2 * x ^ 2)) := by
  have hc : ∀ f : ℕ → ℝ → ℝ, (∀ p, f p 0 = 0) →
      ∑' p, f p (Pi.single (M := fun _ => ℝ) 2 (β ^ 2) p) = f 2 (β ^ 2) := fun f hf => by
    rw [tsum_eq_single 2 fun p hp => by rw [Pi.single_eq_of_ne hp, hf]]
    simp
  have key := tendsto_inv_mul_integral_log_sum_exp_parisiInfimum_of_iIndepFun
    (c := Pi.single 2 (β ^ 2)) (Pi.single_nonneg.2 (sq_nonneg β) : (0 : ℕ → ℝ) ≤ _) (by simp)
    (summable_of_ne_finset_zero (s := {2}) fun p hp => by
      rw [Pi.single_eq_of_ne (by simpa using hp), mul_zero]) (fun N hN σ τ => ?_)
    (fun N => abs_sk_coeff_le β) ?_ hX hXm hX3 h1 h2 hM
  · have e1 : ∀ x : ℝ, ∑' p : ℕ, p * (Pi.single 2 (β ^ 2) : ℕ → ℝ) p * x ^ (p - 1) =
        2 * β ^ 2 * x := fun x => by
      rw [hc (fun p u => p * u * x ^ (p - 1)) (by simp)]; norm_num
    have e2 : ∀ x : ℝ, ∑' p : ℕ, (Pi.single 2 (β ^ 2) : ℕ → ℝ) p * x ^ p = β ^ 2 * x ^ 2 :=
      fun x => hc (fun p u => u * x ^ p) (by simp)
    simp only [fun N => mul_sk_eq_sum_prod β (hH N)]
    simp only [e1, e2] at key
    convert key using 4
    ring
  · rw [hc (fun p u => u * overlap[N, σ, τ] ^ p) (by simp)]
    have hr : (√(N : ℝ))⁻¹ * (√N)⁻¹ = (N : ℝ)⁻¹ := Real.inv_sqrt_mul_self N.cast_nonneg
    have hN' : (N : ℝ) ≠ 0 := by positivity
    calc _ = β ^ 2 * (N : ℝ)⁻¹ * ((∑ i, ((σ i : ℤ) : ℝ) * ((τ i : ℤ) : ℝ)) *
          ∑ j, ((σ j : ℤ) : ℝ) * ((τ j : ℤ) : ℝ)) := by
          rw [Fintype.sum_prod_type, Finset.sum_mul_sum, Finset.mul_sum, ← hr]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => by ring
      _ = _ := by simp only [dotProduct]; field_simp
  · simp only [inv_mul_sum_sk_coeff_pow_three]
    exact tendsto_const_nhds.div_atTop
      (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)

/-- **The Parisi formula for random signs.** The independent disorder variables have the values `1`
and `-1` with probability one half each. -/
theorem sk_tendsto_parisiInfimum_of_random_signs (β : ℝ) {Ω : ℕ → Type*}
    [∀ N, MeasurableSpace (Ω N)] {P : ∀ N, Measure (Ω N)} {X : ∀ N, Fin N × Fin N → Ω N → ℝ}
    (hX : ∀ N, iIndepFun (X N) (P N)) (hXm : ∀ N k, AEMeasurable (X N k) (P N))
    (hX1 : ∀ N k, ∀ᵐ ω ∂P N, |X N k ω| = 1) (h1 : ∀ N k, ∫ ω, X N k ω ∂P N = 0)
    {H : ∀ N, (Fin N × Fin N → ℝ) → (Fin N → ℤˣ) → ℝ}
    (hH : ∀ N x σ, H N x σ = (√N)⁻¹ * ∑ i, ∑ j, x (i, j) * ((σ i : ℤ) : ℝ) * ((σ j : ℤ) : ℝ)) :
    Tendsto (fun N : ℕ => (N : ℝ)⁻¹ *
        ∫ ω, Real.log (∑ σ, Real.exp (β * H N (fun k => X N k ω) σ)) ∂P N) atTop
      (𝓝 (parisiInfimum (fun x => 2 * β ^ 2 * x) fun x => β ^ 2 * x ^ 2)) := by
  have := fun N => (hX N).isProbabilityMeasure
  have e3 : ∀ N k, (fun ω => |X N k ω| ^ 3) =ᵐ[P N] fun _ => 1 := fun N k =>
    (hX1 N k).mono fun ω hω => by simp [hω]
  have e2 : ∀ N k, (fun ω => X N k ω ^ 2) =ᵐ[P N] fun _ => 1 := fun N k =>
    (hX1 N k).mono fun ω hω => by simp [← sq_abs (X N k ω), hω]
  exact sk_tendsto_parisiInfimum_of_iIndepFun β hX hXm
    (fun N k => (integrable_congr (e3 N k)).2 (integrable_const _)) h1
    (fun N k => by simp [integral_congr_ae (e2 N k)]) (M := 1)
    (fun N k => by simp [integral_congr_ae (e3 N k)]) hH

end SK

end SpinGlasses
