/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.SqrtSub
public import LeanMachineLearning.SpinGlasses.Talagrand.BeyondATLine.GaussianTiltedFreeEnergy
public import LeanMachineLearning.SpinGlasses.Talagrand.GaussianFluctuation.SKGaussianFluctuation
public import LeanMachineLearning.SpinGlasses.Talagrand.GuerraReplicaSymmetric.SKSmartPathProfile
public import LeanMachineLearning.SpinGlasses.Talagrand.GuerraReplicaSymmetric.SKSmartPath
public import LeanMachineLearning.SpinGlasses.Talagrand.OverlapConcentration.SKOverlapConcentration
public import LeanMachineLearning.SpinGlasses.Talagrand.GuerraReplicaSymmetric.SKReplicaSymmetricBound
public import LeanMachineLearning.SpinGlasses.Talagrand.GuerraReplicaSymmetric.SKFixedPointRS
public import LeanMachineLearning.SpinGlasses.Talagrand.OverlapConcentration.SKPathOverlapMoments
public import LeanMachineLearning.ForMathlib.Probability.Moments.SubGaussian
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.IntegrationByParts.GaussianVector
public import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.SinCosEndpoint
public import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.AddPowEstimates

/-!
# Moments of the free-energy fluctuation of the SK model (Talagrand, Lemma 1.4.12)

For the SK model put `A_N = N⁻¹ log Z_N` and `p_N = 𝔼 A_N`.  The free energy `log Z_N` is a
log-sum-exp of a Gaussian family, hence sub-Gaussian with a parameter given by the variances of
the family (`hasSubgaussianMGF_log_sum_exp_of_variance_le`), and this gives Eq. (1.113) of the
book: `𝔼 |A_N - p_N|^k ≤ K_k / N^{k/2}`.  The book allows Gaussian site fields `hᵢ`, not
necessarily centered; then the energy `∑ i, hᵢ σᵢ + (couplings)` is still a Gaussian family
(`HasGaussianLaw.add_dotProduct_pi`), its variances are at most `(β² / 2 + Var h) N`, and
`K_k = 2 k! exp (β² / 2 + Var h)`.  The mean of the field does not enter.  A constant field `h`
is the Dirac case, `Var h = 0`.  The same holds along the smart path
`H_s = cos s · SK + sin s · cavity + ∑ i, hᵢ σᵢ` with `(3/2) β²` in place of `β² / 2`.

## Main declarations

* `SpinGlasses.integral_pow_abs_free_energy_sub_le_random_field`: Lemma 1.4.12 for Gaussian
  fields; `SpinGlasses.integral_pow_abs_free_energy_sub_le` is the constant-field case.
* `SpinGlasses.integral_pow_abs_smart_path_free_energy_sub_le_random_field` and its constant-field
  case `SpinGlasses.integral_pow_abs_smart_path_free_energy_sub_le`: the same along the path.
* `SpinGlasses.integral_pow_abs_smart_path_V_le`: moments of the path free energy around the
  replica-symmetric value.

## References

* M. Talagrand, *Spin Glasses: A Challenge for Mathematicians*, Vol. I, Lemma 1.4.12.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset
open scoped BigOperators Matrix NNReal

namespace SpinGlasses

/-- **Lemma 1.4.12 (Talagrand, Eq. (1.113)) for Gaussian random fields.**  Let the site fields
`h_i` be i.i.d. with a Gaussian law `μ` (not necessarily centered), independent of the couplings.
Then the free energy `A_N = N⁻¹ log Z_N` satisfies
`(√N)^k 𝔼 |A_N - 𝔼 A_N|^k ≤ 2 k! exp (β² / 2 + Var h)` for all `β` and `N > 0`.  The constant
depends only on `β` and the variance of the field, as stated in the book.  The energy
`∑ i, hᵢ σᵢ + (couplings)` is a Gaussian family (`HasGaussianLaw.add_dotProduct_pi`) with
variances at most `(β² / 2 + Var h) N` (`variance_add_dotProduct_pi`). -/
theorem integral_pow_abs_free_energy_sub_le_random_field (β : ℝ) (μ : Measure ℝ) [IsGaussian μ]
    (k : ℕ) {N : ℕ} (hN : 0 < N) :
    Integrable (fun ω : (Fin N → ℝ) × (FinPairs N → ℝ) =>
      |(N : ℝ)⁻¹ * Real.log (∑ σ : Fin N → ℤˣ, Real.exp ((√N)⁻¹ * β *
          ∑ p : FinPairs N, ω.2 p * ((σ p.val.1 : ℤ) : ℝ) * ((σ p.val.2 : ℤ) : ℝ) +
            ∑ i, ω.1 i * ((σ i : ℤ) : ℝ))) -
        (N : ℝ)⁻¹ * ∫ ω', Real.log (∑ σ : Fin N → ℤˣ, Real.exp ((√N)⁻¹ * β *
          ∑ p : FinPairs N, ω'.2 p * ((σ p.val.1 : ℤ) : ℝ) * ((σ p.val.2 : ℤ) : ℝ) +
            ∑ i, ω'.1 i * ((σ i : ℤ) : ℝ)))
          ∂((Measure.pi fun _ : Fin N => μ).prod
            (Measure.pi fun _ : FinPairs N => gaussianReal 0 1))| ^ k)
      ((Measure.pi fun _ : Fin N => μ).prod
        (Measure.pi fun _ : FinPairs N => gaussianReal 0 1)) ∧
    √N ^ k * ∫ ω : (Fin N → ℝ) × (FinPairs N → ℝ),
      |(N : ℝ)⁻¹ * Real.log (∑ σ : Fin N → ℤˣ, Real.exp ((√N)⁻¹ * β *
          ∑ p : FinPairs N, ω.2 p * ((σ p.val.1 : ℤ) : ℝ) * ((σ p.val.2 : ℤ) : ℝ) +
            ∑ i, ω.1 i * ((σ i : ℤ) : ℝ))) -
        (N : ℝ)⁻¹ * ∫ ω', Real.log (∑ σ : Fin N → ℤˣ, Real.exp ((√N)⁻¹ * β *
          ∑ p : FinPairs N, ω'.2 p * ((σ p.val.1 : ℤ) : ℝ) * ((σ p.val.2 : ℤ) : ℝ) +
            ∑ i, ω'.1 i * ((σ i : ℤ) : ℝ)))
          ∂((Measure.pi fun _ : Fin N => μ).prod
            (Measure.pi fun _ : FinPairs N => gaussianReal 0 1))| ^ k
      ∂((Measure.pi fun _ : Fin N => μ).prod
        (Measure.pi fun _ : FinPairs N => gaussianReal 0 1)) ≤
      2 * Nat.factorial k * Real.exp (β ^ 2 / 2 + Var[id; μ]) := by
  have : Nonempty (Fin N → ℤˣ) := ⟨fun _ => 1⟩
  obtain ⟨a, ha, hv⟩ := exists_sk_linear_data N β 0
  set Pg : Measure (FinPairs N → ℝ) := Measure.pi fun _ => gaussianReal 0 1
  have hg := (hasGaussianLaw_dotProduct_family a).add_dotProduct_pi
    (μ := fun _ : Fin N => μ) fun σ i => ((σ i : ℤ) : ℝ)
  have hvar : ∀ σ : Fin N → ℤˣ, Var[fun ω : (Fin N → ℝ) × (FinPairs N → ℝ) =>
      a σ ⬝ᵥ ω.2 + (fun i => ((σ i : ℤ) : ℝ)) ⬝ᵥ ω.1; (Measure.pi fun _ => μ).prod Pg] ≤
      (β ^ 2 / 2 + Var[id; μ]) * N := fun σ => by
    rw [variance_add_dotProduct_pi (memLp_dotProduct_pi_gaussianReal (a σ))
      (fun _ => IsGaussian.memLp_two_id)]
    have h1 : Var[fun ω => a σ ⬝ᵥ ω; Pg] ≤ β ^ 2 * N / 2 := by
      refine (variance_le_expectation_sq (by fun_prop)).trans (le_of_eq_of_le ?_ (hv σ))
      simp only [Pi.pow_apply, sq]
      exact integral_dotProduct_mul_dotProduct_pi_gaussianReal _ _
    have h2 : ∑ i, ((σ i : ℤ) : ℝ) ^ 2 * Var[id; μ] = N * Var[id; μ] := by
      simp [← Int.cast_pow, ← Units.val_pow_eq_pow_val, Int.units_sq]
    rw [h2]
    linarith
  have hkey := integral_pow_abs_sub_integral_log_sum_exp_le hg hvar (fun _ => 0) k
    (Nat.cast_pos.2 hN)
  have heq : ∀ (ω : (Fin N → ℝ) × (FinPairs N → ℝ)) (σ : Fin N → ℤˣ),
      a σ ⬝ᵥ ω.2 + (fun i => ((σ i : ℤ) : ℝ)) ⬝ᵥ ω.1 + 0 = (√N)⁻¹ * β *
        ∑ p : FinPairs N, ω.2 p * ((σ p.val.1 : ℤ) : ℝ) * ((σ p.val.2 : ℤ) : ℝ) +
          ∑ i, ω.1 i * ((σ i : ℤ) : ℝ) := fun ω σ => by
    have := ha σ ω.2
    simp only [skGibbsEnergy_def, zero_mul, add_zero] at this
    rw [← this, dotProduct_comm _ ω.1, add_zero]
    rfl
  simp only [heq] at hkey
  rwa [mul_div_cancel_right₀ _ (Nat.cast_pos.2 hN).ne'] at hkey

/-- **Lemma 1.4.12 (Talagrand, Eq. (1.113) with deterministic field).**  The free energy
`A_N = N⁻¹ log Z_N` of the SK model has moments of every order `k` concentrated at scale
`N^{-1/2}`: `(√N)^k 𝔼 |A_N - 𝔼 A_N|^k ≤ 2 k! exp (β² / 2)` for all `β`, `h` and `N > 0`, and
`|A_N - 𝔼 A_N|^k` is integrable.  The constant does not depend on `h` or `N`. -/
theorem integral_pow_abs_free_energy_sub_le (β h : ℝ) (k : ℕ) {N : ℕ} (hN : 0 < N) :
    Integrable (fun g : FinPairs N → ℝ => |(N : ℝ)⁻¹ * Real.log (∑ σ : Fin N → ℤˣ,
        Real.exp (skGibbsEnergy N β h g σ)) - (N : ℝ)⁻¹ * ∫ g', Real.log (∑ σ : Fin N → ℤˣ,
        Real.exp (skGibbsEnergy N β h g' σ)) ∂(Measure.pi fun _ : FinPairs N => gaussianReal 0 1)|
        ^ k) (Measure.pi fun _ : FinPairs N => gaussianReal 0 1) ∧
    Real.sqrt N ^ k * ∫ g : FinPairs N → ℝ, |(N : ℝ)⁻¹ * Real.log (∑ σ : Fin N → ℤˣ,
        Real.exp (skGibbsEnergy N β h g σ)) - (N : ℝ)⁻¹ * ∫ g', Real.log (∑ σ : Fin N → ℤˣ,
        Real.exp (skGibbsEnergy N β h g' σ)) ∂(Measure.pi fun _ : FinPairs N => gaussianReal 0 1)|
        ^ k ∂(Measure.pi fun _ : FinPairs N => gaussianReal 0 1) ≤
      2 * Nat.factorial k * Real.exp (β ^ 2 / 2) := by
  have := integral_pow_abs_free_energy_sub_le_random_field β (Measure.dirac h) k hN
  rw [Measure.pi_dirac (fun _ : Fin N => h), integrable_dirac_prod_iff, integral_dirac_prod,
    integral_dirac_prod, variance_dirac, add_zero] at this
  simpa only [skGibbsEnergy_def, ← Finset.mul_sum] using this

/-- **Variance bound for the smart path field of a fixed configuration.**
`𝔼 (cos s F_σ + sin s G_σ)² ≤ β² N` uniformly in `s`, for the independent jointly Gaussian
fields `F` (the SK couplings) and `G` (the cavity field) of `exists_sk_smart_path_fields`. -/
theorem integral_smart_path_field_sq_le {N : ℕ} (hN : 0 < N) (β q : ℝ)
    (hq : 0 ≤ q) (hq1 : q ≤ 1) (s : ℝ) (σ : Fin N → ℤˣ)
    {P : Measure ((FinPairs N → ℝ) × (Fin N → ℝ))}
    (hP : P = (Measure.pi fun _ : FinPairs N => gaussianReal 0 1).prod
      (Measure.pi fun _ : Fin N => gaussianReal 0 1))
    (F : (FinPairs N → ℝ) → (Fin N → ℤˣ) → ℝ)
    (G : (Fin N → ℝ) → (Fin N → ℤˣ) → ℝ)
    (hF : ∀ g σ, F g σ = (Real.sqrt N)⁻¹ * β *
      ∑ p : FinPairs N, g p * ((σ p.val.1 : ℤ) : ℝ) * ((σ p.val.2 : ℤ) : ℝ))
    (hG : ∀ z σ, G z σ = β * Real.sqrt q * ∑ i, z i * ((σ i : ℤ) : ℝ))
    (hXY : HasGaussianLaw (fun (ω : (FinPairs N → ℝ) × (Fin N → ℝ))
        (t : (Fin N → ℤˣ) ⊕ (Fin N → ℤˣ)) =>
      Sum.elim (fun σ (ω : (FinPairs N → ℝ) × (Fin N → ℝ)) => F ω.1 σ)
        (fun σ ω => G ω.2 σ) t ω) P)
    (h0 : ∀ σ τ, ∫ ω, F ω.1 σ * G ω.2 τ ∂P = 0) :
    ∫ ω, (Real.cos s * F ω.1 σ + Real.sin s * G ω.2 σ) ^ 2 ∂P ≤ β ^ 2 * N := by
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  have hlin := integral_lincomb_mul_lincomb (fun i => (hXY.eval i).memLp_two)
      h0 (Real.cos s) (Real.sin s)
    (Real.cos s) (Real.sin s) σ σ
  refine le_of_eq_of_le (by simpa only [sq] using hlin) ?_
  subst hP
  set Pg : Measure (FinPairs N → ℝ) := Measure.pi fun _ => gaussianReal 0 1
  set Pz : Measure (Fin N → ℝ) := Measure.pi fun _ => gaussianReal 0 1
  set P := Pg.prod Pz
  have : IsProbabilityMeasure Pg := inferInstance
  have : IsProbabilityMeasure Pz := inferInstance
  have hF_sq : ∫ ω, F ω.1 σ * F ω.1 σ ∂P ≤ β ^ 2 * N / 2 := by
    rw [integral_fun_fst (fun g => F g σ * F g σ), probReal_univ, one_smul]
    simp_rw [hF]
    rw [integral_sk_pair_field_mul_eq_overlap hN β σ σ]
    have h1 : (((N : ℝ)⁻¹ * ((fun i => ((σ i : ℤ) : ℝ)) ⬝ᵥ fun i => ((σ i : ℤ) : ℝ))) ^ 2 -
        (N : ℝ)⁻¹) = 1 - (N : ℝ)⁻¹ := by
      rw [inv_mul_units_dotProduct_self (by simp) (by positivity), one_pow]
    rw [h1]
    have hN1 : (1 : ℝ) ≤ N := Nat.one_le_cast.2 hN
    have hinv_nonneg : 0 ≤ (N : ℝ)⁻¹ := by positivity
    have hle1 : 1 - (N : ℝ)⁻¹ ≤ 1 := by linarith
    have hpos : 0 ≤ (N : ℝ) * β ^ 2 / 2 := by positivity
    calc (N : ℝ) * β ^ 2 / 2 * (1 - (N : ℝ)⁻¹)
        ≤ (N : ℝ) * β ^ 2 / 2 * 1 := mul_le_mul_of_nonneg_left hle1 hpos
      _ = β ^ 2 * N / 2 := by ring
  have hG_sq : ∫ ω, G ω.2 σ * G ω.2 σ ∂P ≤ β ^ 2 * N := by
    rw [integral_fun_snd (fun z => G z σ * G z σ), probReal_univ, one_smul]
    simp_rw [hG]
    rw [integral_decoupled_gaussian_field_mul β q hq
      (fun i => ((σ i : ℤ) : ℝ)) (fun i => ((σ i : ℤ) : ℝ))]
    have hdot : ((fun i => ((σ i : ℤ) : ℝ)) ⬝ᵥ fun i => ((σ i : ℤ) : ℝ)) = N := by
      rw [dotProduct_units_cast_self, Fintype.card_fin]
    rw [hdot]
    have hN_nonneg : 0 ≤ (N : ℝ) := Nat.cast_nonneg N
    have hqN : q * N ≤ 1 * N := mul_le_mul_of_nonneg_right hq1 hN_nonneg
    have hbeta : 0 ≤ β ^ 2 := sq_nonneg β
    calc β ^ 2 * q * N = β ^ 2 * (q * N) := by ring
      _ ≤ β ^ 2 * (1 * N) := mul_le_mul_of_nonneg_left hqN hbeta
      _ = β ^ 2 * N := by ring
  calc Real.cos s * Real.cos s * (∫ ω, F ω.1 σ * F ω.1 σ ∂P) +
        Real.sin s * Real.sin s * (∫ ω, G ω.2 σ * G ω.2 σ ∂P)
      ≤ Real.cos s * Real.cos s * (β ^ 2 * N) + Real.sin s * Real.sin s * (β ^ 2 * N) := by
        refine add_le_add (mul_le_mul_of_nonneg_left (hF_sq.trans ?_) (mul_self_nonneg _))
          (mul_le_mul_of_nonneg_left hG_sq (mul_self_nonneg _))
        have : 0 ≤ β ^ 2 * N := by positivity
        linarith
    _ = β ^ 2 * N := by
        rw [← add_mul, ← sq, ← sq, add_comm, Real.sin_sq_add_cos_sq, one_mul]

/-- **Lemma 1.4.12 along the smart path, for Gaussian random fields.**  For i.i.d. site fields
with a Gaussian law `μ`, independent of the couplings `ω.2.1` and of the cavity field `ω.2.2`,
the free energy `A_N(s)` of `cos s · SK + sin s · cavity + ∑ i, hᵢ σᵢ` satisfies
`(√N)^k 𝔼 |A_N(s) - 𝔼 A_N(s)|^k ≤ 2 k! exp ((3/2) β² + Var h)` uniformly in `s`. -/
theorem integral_pow_abs_smart_path_free_energy_sub_le_random_field {N : ℕ} (hN : 0 < N)
    (β q : ℝ) (hq : 0 ≤ q) (hq1 : q ≤ 1) (s : ℝ) (μ : Measure ℝ) [IsGaussian μ] (k : ℕ) :
    Integrable (fun ω : (Fin N → ℝ) × ((FinPairs N → ℝ) × (Fin N → ℝ)) =>
      |(N : ℝ)⁻¹ * Real.log (∑ σ : Fin N → ℤˣ, Real.exp (Real.cos s * ((√N)⁻¹ * β *
          ∑ p : FinPairs N, ω.2.1 p * ((σ p.val.1 : ℤ) : ℝ) * ((σ p.val.2 : ℤ) : ℝ)) +
          Real.sin s * (β * √q * ∑ i, ω.2.2 i * ((σ i : ℤ) : ℝ)) +
            ∑ i, ω.1 i * ((σ i : ℤ) : ℝ))) -
        ∫ ω', (N : ℝ)⁻¹ * Real.log (∑ σ : Fin N → ℤˣ, Real.exp (Real.cos s * ((√N)⁻¹ * β *
          ∑ p : FinPairs N, ω'.2.1 p * ((σ p.val.1 : ℤ) : ℝ) * ((σ p.val.2 : ℤ) : ℝ)) +
          Real.sin s * (β * √q * ∑ i, ω'.2.2 i * ((σ i : ℤ) : ℝ)) +
            ∑ i, ω'.1 i * ((σ i : ℤ) : ℝ)))
          ∂((Measure.pi fun _ : Fin N => μ).prod
            ((Measure.pi fun _ : FinPairs N => gaussianReal 0 1).prod
              (Measure.pi fun _ : Fin N => gaussianReal 0 1)))| ^ k)
      ((Measure.pi fun _ : Fin N => μ).prod
        ((Measure.pi fun _ : FinPairs N => gaussianReal 0 1).prod
          (Measure.pi fun _ : Fin N => gaussianReal 0 1))) ∧
    √N ^ k * ∫ ω : (Fin N → ℝ) × ((FinPairs N → ℝ) × (Fin N → ℝ)),
      |(N : ℝ)⁻¹ * Real.log (∑ σ : Fin N → ℤˣ, Real.exp (Real.cos s * ((√N)⁻¹ * β *
          ∑ p : FinPairs N, ω.2.1 p * ((σ p.val.1 : ℤ) : ℝ) * ((σ p.val.2 : ℤ) : ℝ)) +
          Real.sin s * (β * √q * ∑ i, ω.2.2 i * ((σ i : ℤ) : ℝ)) +
            ∑ i, ω.1 i * ((σ i : ℤ) : ℝ))) -
        ∫ ω', (N : ℝ)⁻¹ * Real.log (∑ σ : Fin N → ℤˣ, Real.exp (Real.cos s * ((√N)⁻¹ * β *
          ∑ p : FinPairs N, ω'.2.1 p * ((σ p.val.1 : ℤ) : ℝ) * ((σ p.val.2 : ℤ) : ℝ)) +
          Real.sin s * (β * √q * ∑ i, ω'.2.2 i * ((σ i : ℤ) : ℝ)) +
            ∑ i, ω'.1 i * ((σ i : ℤ) : ℝ)))
          ∂((Measure.pi fun _ : Fin N => μ).prod
            ((Measure.pi fun _ : FinPairs N => gaussianReal 0 1).prod
              (Measure.pi fun _ : Fin N => gaussianReal 0 1)))| ^ k
      ∂((Measure.pi fun _ : Fin N => μ).prod
        ((Measure.pi fun _ : FinPairs N => gaussianReal 0 1).prod
          (Measure.pi fun _ : Fin N => gaussianReal 0 1))) ≤
      2 * Nat.factorial k * Real.exp (3 / 2 * β ^ 2 + Var[id; μ]) := by
  have : Nonempty (Fin N → ℤˣ) := ⟨fun _ => 1⟩
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  set P := (Measure.pi fun _ : FinPairs N => gaussianReal 0 1).prod
    (Measure.pi fun _ : Fin N => gaussianReal 0 1)
  obtain ⟨F, G, hF, hG, -, -, hXG', -, -, h0, -⟩ :=
    exists_sk_smart_path_fields hN β q hq (P := P) rfl
  have hg := (hXG'.cos_sin_combination s).add_dotProduct_pi
    (μ := fun _ : Fin N => μ) fun σ i => ((σ i : ℤ) : ℝ)
  have hvar : ∀ σ : Fin N → ℤˣ, Var[fun ω : (Fin N → ℝ) × ((FinPairs N → ℝ) × (Fin N → ℝ)) =>
      Real.cos s * F ω.2.1 σ + Real.sin s * G ω.2.2 σ + (fun i => ((σ i : ℤ) : ℝ)) ⬝ᵥ ω.1;
      (Measure.pi fun _ => μ).prod P] ≤ (3 / 2 * β ^ 2 + Var[id; μ]) * N := fun σ => by
    rw [variance_add_dotProduct_pi (((hXG'.cos_sin_combination s).eval σ).memLp_two)
      (fun _ => IsGaussian.memLp_two_id)]
    have h1 := (variance_le_expectation_sq
      ((hXG'.cos_sin_combination s).eval σ).aemeasurable.aestronglyMeasurable).trans
      (integral_smart_path_field_sq_le hN β q hq hq1 s σ rfl F G hF hG hXG' h0)
    have h2 : ∑ i, ((σ i : ℤ) : ℝ) ^ 2 * Var[id; μ] = N * Var[id; μ] := by
      simp [← Int.cast_pow, ← Units.val_pow_eq_pow_val, Int.units_sq]
    rw [h2]
    nlinarith [sq_nonneg β, Nat.cast_nonneg (α := ℝ) N]
  have hkey := integral_pow_abs_sub_integral_log_sum_exp_le hg hvar (fun _ => 0) k
    (Nat.cast_pos.2 hN)
  simp only [hF, hG, add_zero, dotProduct_comm _ (Prod.fst _)] at hkey
  rw [mul_div_cancel_right₀ _ (Nat.cast_pos.2 hN).ne'] at hkey
  simp only [integral_const_mul]
  exact hkey

/-- **Lemma 1.4.12 along the smart path (Talagrand, Eq. (1.113) along the path).**
The free energy `A_N(s) = N⁻¹ log Z_N(s)` along the smart path has moments of every order `k`
concentrated at scale `N^{-1/2}` uniformly in `s ∈ ℝ`:
`(√N)^k 𝔼 |A_N(s) - 𝔼 A_N(s)|^k ≤ 2 k! exp ((3/2) β²)`, and `|A_N(s) - 𝔼 A_N(s)|^k` is integrable.
The constant is independent of `s`, `h`, `q` and `N`. -/
theorem integral_pow_abs_smart_path_free_energy_sub_le {N : ℕ} (hN : 0 < N) (β h q : ℝ)
    (hq : 0 ≤ q) (hq1 : q ≤ 1) (s : ℝ) (k : ℕ) :
    let P := (Measure.pi fun _ : FinPairs N => gaussianReal 0 1).prod
             (Measure.pi fun _ : Fin N => gaussianReal 0 1)
    let energy : ((FinPairs N → ℝ) × (Fin N → ℝ)) → (Fin N → ℤˣ) → ℝ := fun ω σ =>
      Real.cos s * ((Real.sqrt N)⁻¹ * β *
        ∑ p : FinPairs N, ω.1 p * ((σ p.val.1 : ℤ) : ℝ) * ((σ p.val.2 : ℤ) : ℝ)) +
      Real.sin s * (β * Real.sqrt q * ∑ i, ω.2 i * ((σ i : ℤ) : ℝ)) +
      h * ∑ i, ((σ i : ℤ) : ℝ)
    let A_s : ((FinPairs N → ℝ) × (Fin N → ℝ)) → ℝ := fun ω =>
      (N : ℝ)⁻¹ * Real.log (∑ σ : Fin N → ℤˣ, Real.exp (energy ω σ))
    Integrable (fun ω => |A_s ω - ∫ ω', A_s ω' ∂P| ^ k) P ∧
    Real.sqrt N ^ k * ∫ ω, |A_s ω - ∫ ω', A_s ω' ∂P| ^ k ∂P ≤
      2 * Nat.factorial k * Real.exp (3 / 2 * β ^ 2) := by
  have := integral_pow_abs_smart_path_free_energy_sub_le_random_field hN β q hq hq1 s
    (Measure.dirac h) k
  rw [Measure.pi_dirac (fun _ : Fin N => h), integrable_dirac_prod_iff, integral_dirac_prod,
    integral_dirac_prod, variance_dirac, add_zero] at this
  simpa only [← Finset.mul_sum] using this

/-- **Replica-symmetric free energy along the smart path.**  For a law `μ` of the external field,
`skPathRS β μ q s = log 2 + 𝔼 log cosh (β √q z + h) + (β² / 4) (1 - q)² cos² s` with `h ∼ μ` and
`z ∼ 𝒩(0, 1)` independent.  At `s = 0` it is the replica-symmetric value of the free energy
(`rsFunctional β h q` for `μ = δ_h`); at `s = π/2` it is the decoupled free energy. -/
noncomputable def skPathRS (β : ℝ) (μ : Measure ℝ) (q s : ℝ) : ℝ :=
  Real.log 2 + ∫ p : ℝ × ℝ, Real.log (Real.cosh (β * √q * p.2 + p.1))
      ∂(μ.prod (gaussianReal 0 1)) +
    β ^ 2 / 4 * (1 - q) ^ 2 * Real.cos s ^ 2

@[simp] theorem skPathRS_pi_div_two (β : ℝ) (μ : Measure ℝ) (q : ℝ) :
    skPathRS β μ q (Real.pi / 2) = Real.log 2 + ∫ p : ℝ × ℝ,
      Real.log (Real.cosh (β * √q * p.2 + p.1)) ∂(μ.prod (gaussianReal 0 1)) := by
  simp only [skPathRS, Real.cos_pi_div_two, sq, mul_zero, add_zero]

theorem hasDerivAt_skPathRS (β : ℝ) (μ : Measure ℝ) (q s : ℝ) :
    HasDerivAt (skPathRS β μ q)
      (-(β ^ 2 / 2 * (1 - q) ^ 2 * Real.sin s * Real.cos s)) s := by
  refine (((Real.hasDerivAt_cos_sq s).const_mul (β ^ 2 / 4 * (1 - q) ^ 2)).const_add
    (Real.log 2 + ∫ p : ℝ × ℝ, Real.log (Real.cosh (β * √q * p.2 + p.1))
      ∂(μ.prod (gaussianReal 0 1)))).congr_deriv ?_
  ring

/-- **Deterministic bound on the expected smart path free energy.**
For `β² < 1/4`, a fixed point `q = 𝔼 tanh² (β √q z + h)` with `h ∼ μ`, and `s ∈ [0, π/2]`, a
function `φ` with the derivative of the expected smart-path free energy and the decoupled value
at `π/2` satisfies `|φ(s) - skPathRS β μ q s| ≤ (β² / 4) K₁ / N`, where
`K₁ = (1/2 - 2β²)^{-1/2} / (1/4 - β²)`. -/
theorem sk_smart_path_free_energy_sub_rs_le {N : ℕ} (hN : 0 < N) (β q : ℝ) {μ : Measure ℝ}
    [IsProbabilityMeasure μ]
    (hfix : ∫ p : ℝ × ℝ, Real.tanh (β * √q * p.2 + p.1) ^ 2 ∂(μ.prod (gaussianReal 0 1)) = q)
    (hβ : β ^ 2 < 1 / 4) {s : ℝ} (hs : s ∈ Set.Icc 0 (Real.pi / 2))
    {φ A : ℝ → ℝ}
    (hpi : φ (Real.pi / 2) = Real.log 2 + ∫ p : ℝ × ℝ,
      Real.log (Real.cosh (β * √q * p.2 + p.1)) ∂(μ.prod (gaussianReal 0 1)))
    (hderiv : ∀ t, HasDerivAt φ (β ^ 2 / 2 * Real.sin t * Real.cos t * (A t - (1 - q) ^ 2)) t)
    (hA : ∀ t ∈ Set.Icc 0 (Real.pi / 2),
      A t = ∫ ω : (Fin N → ℝ) × ((FinPairs N → ℝ) × (Fin N → ℝ)), ∫ σ : Fin 2 → (Fin N → ℤˣ),
        (((N : ℝ)⁻¹ * ((fun i => ((σ 0 i : ℤ) : ℝ)) ⬝ᵥ fun i => ((σ 1 i : ℤ) : ℝ))) - q) ^ 2
        ∂(Measure.pi fun _ : Fin 2 => Measure.count.tilted fun a =>
          Real.cos t * ((√N)⁻¹ * β *
            ∑ p : FinPairs N, ω.2.1 p * ((a p.val.1 : ℤ) : ℝ) * ((a p.val.2 : ℤ) : ℝ)) +
          Real.sin t * (β * √q * ∑ i, ω.2.2 i * ((a i : ℤ) : ℝ)) +
          ∑ i, ω.1 i * ((a i : ℤ) : ℝ))
        ∂((Measure.pi fun _ : Fin N => μ).prod
          ((Measure.pi fun _ : FinPairs N => gaussianReal 0 1).prod
            (Measure.pi fun _ : Fin N => gaussianReal 0 1)))) :
    |φ s - skPathRS β μ q s| ≤
      β ^ 2 / 4 * ((√(1 / 2 - 2 * β ^ 2))⁻¹ / (1 / 4 - β ^ 2)) / N := by
  set K1 : ℝ := (√(1 / 2 - 2 * β ^ 2))⁻¹ / (1 / 4 - β ^ 2) with hK1
  have hA_le : ∀ t ∈ Set.Icc 0 (Real.pi / 2), |A t| ≤ K1 / N := fun t ht => by
    have hpow := sk_path_expected_pow_overlap_le_random_field hN β q hfix hβ 1 ht
    rw [show 2 * 1 = 2 from rfl] at hpow
    have hAeq := hA t ht
    have hAnn : 0 ≤ A t := by
      rw [hAeq]
      exact integral_nonneg fun _ => integral_nonneg fun _ => sq_nonneg _
    have hK1' : (Nat.factorial 1 : ℝ) * (√(1 / 2 - 2 * β ^ 2))⁻¹ /
        ((1 / 4 - β ^ 2) ^ 1 * (N : ℝ) ^ 1) = K1 / N := by
      simp only [Nat.factorial_one, Nat.cast_one, one_mul, pow_one, K1, div_div]
    rw [hK1'] at hpow
    rw [abs_of_nonneg hAnn, hAeq]
    exact hpow
  set K := β ^ 2 / 2 * K1 / N
  have hhd : ∀ t, ∃ D, HasDerivAt (fun x => φ x - skPathRS β μ q x)
      (Real.sin t * Real.cos t * D) t ∧ (t ∈ Set.Icc 0 (Real.pi / 2) → |D| ≤ K) := fun t => by
    refine ⟨β ^ 2 / 2 * A t, ?_, fun ht => ?_⟩
    · exact ((hderiv t).sub (hasDerivAt_skPathRS β μ q t)).congr_deriv (by ring)
    · have hpos : 0 ≤ β ^ 2 / 2 := by positivity
      calc |β ^ 2 / 2 * A t| = β ^ 2 / 2 * |A t| := by
            rw [abs_mul, abs_of_nonneg hpos]
        _ ≤ β ^ 2 / 2 * (K1 / N) := mul_le_mul_of_nonneg_left (hA_le t ht) hpos
        _ = K := by ring
  have hpi_sub : φ (Real.pi / 2) - skPathRS β μ q (Real.pi / 2) = 0 := by
    rw [hpi, skPathRS_pi_div_two, sub_self]
  have hsub := Real.abs_sub_le_of_exists_hasDerivAt_Icc hhd hs.1 hs.2 le_rfl
  rw [hpi_sub, zero_sub, abs_neg] at hsub
  refine hsub.trans ?_
  have hsin : Real.sin (Real.pi / 2) ^ 2 - Real.sin s ^ 2 ≤ 1 := by
    rw [Real.sin_pi_div_two, one_pow]
    linarith [sq_nonneg (Real.sin s)]
  calc K / 2 * (Real.sin (Real.pi / 2) ^ 2 - Real.sin s ^ 2)
      ≤ K / 2 * 1 := mul_le_mul_of_nonneg_left hsin (by positivity)
    _ = β ^ 2 / 4 * K1 / N := by ring

/-- **Moments of the smart-path free energy around the RS value, for Gaussian fields.**
For `β² < 1/4`, i.i.d. fields `hᵢ ∼ μ` with `μ` Gaussian, a fixed point
`q = 𝔼 tanh² (β √q z + h)` and `s ∈ [0, π/2]`, `V(s) = A_N(s) - skPathRS β μ q s` satisfies
`√N^k 𝔼 |V(s)|^k ≤ 2^{k-1} (2 k! exp ((3/2) β² + Var h) + ((β² / 4) K₁)^k)` with
`K₁ = (1/2 - 2β²)^{-1/2} / (1/4 - β²)`. -/
theorem integral_pow_abs_smart_path_V_le {N : ℕ} (hN : 0 < N) (β q : ℝ) (μ : Measure ℝ)
    [IsGaussian μ]
    (hfix : ∫ p : ℝ × ℝ, Real.tanh (β * √q * p.2 + p.1) ^ 2 ∂(μ.prod (gaussianReal 0 1)) = q)
    (hβ : β ^ 2 < 1 / 4) {s : ℝ} (hs : s ∈ Set.Icc 0 (Real.pi / 2)) (k : ℕ) :
    Integrable (fun ω : (Fin N → ℝ) × ((FinPairs N → ℝ) × (Fin N → ℝ)) =>
      |(N : ℝ)⁻¹ * Real.log (∑ σ : Fin N → ℤˣ, Real.exp (Real.cos s * ((√N)⁻¹ * β *
          ∑ p : FinPairs N, ω.2.1 p * ((σ p.val.1 : ℤ) : ℝ) * ((σ p.val.2 : ℤ) : ℝ)) +
          Real.sin s * (β * √q * ∑ i, ω.2.2 i * ((σ i : ℤ) : ℝ)) +
            ∑ i, ω.1 i * ((σ i : ℤ) : ℝ))) - skPathRS β μ q s| ^ k)
      ((Measure.pi fun _ : Fin N => μ).prod
        ((Measure.pi fun _ : FinPairs N => gaussianReal 0 1).prod
          (Measure.pi fun _ : Fin N => gaussianReal 0 1))) ∧
    √N ^ k * ∫ ω : (Fin N → ℝ) × ((FinPairs N → ℝ) × (Fin N → ℝ)),
      |(N : ℝ)⁻¹ * Real.log (∑ σ : Fin N → ℤˣ, Real.exp (Real.cos s * ((√N)⁻¹ * β *
          ∑ p : FinPairs N, ω.2.1 p * ((σ p.val.1 : ℤ) : ℝ) * ((σ p.val.2 : ℤ) : ℝ)) +
          Real.sin s * (β * √q * ∑ i, ω.2.2 i * ((σ i : ℤ) : ℝ)) +
            ∑ i, ω.1 i * ((σ i : ℤ) : ℝ))) - skPathRS β μ q s| ^ k
      ∂((Measure.pi fun _ : Fin N => μ).prod
        ((Measure.pi fun _ : FinPairs N => gaussianReal 0 1).prod
          (Measure.pi fun _ : Fin N => gaussianReal 0 1))) ≤
      2 ^ (k - 1) * (2 * Nat.factorial k * Real.exp (3 / 2 * β ^ 2 + Var[id; μ]) +
        (β ^ 2 / 4 * ((√(1 / 2 - 2 * β ^ 2))⁻¹ / (1 / 4 - β ^ 2))) ^ k) := by
  have hq_mem : q ∈ Set.Icc (0 : ℝ) 1 := hfix ▸ integral_tanh_sq_mem_Icc _
  set K1 : ℝ := (√(1 / 2 - 2 * β ^ 2))⁻¹ / (1 / 4 - β ^ 2) with hK1
  set P := (Measure.pi fun _ : Fin N => μ).prod
    ((Measure.pi fun _ : FinPairs N => gaussianReal 0 1).prod
      (Measure.pi fun _ : Fin N => gaussianReal 0 1)) with hP
  have : IsProbabilityMeasure P := by rw [hP]; infer_instance
  obtain ⟨A_s, hA_s⟩ : ∃ A_s : (Fin N → ℝ) × ((FinPairs N → ℝ) × (Fin N → ℝ)) → ℝ,
      ∀ ω, A_s ω = (N : ℝ)⁻¹ * Real.log (∑ σ : Fin N → ℤˣ, Real.exp (Real.cos s *
        ((√N)⁻¹ * β * ∑ p : FinPairs N, ω.2.1 p * ((σ p.val.1 : ℤ) : ℝ) * ((σ p.val.2 : ℤ) : ℝ)) +
          Real.sin s * (β * √q * ∑ i, ω.2.2 i * ((σ i : ℤ) : ℝ)) +
            ∑ i, ω.1 i * ((σ i : ℤ) : ℝ))) := ⟨_, fun _ => rfl⟩
  obtain ⟨hint_cent, hmom_cent⟩ :=
    integral_pow_abs_smart_path_free_energy_sub_le_random_field hN β q hq_mem.1 hq_mem.2 s μ k
  simp only [← hA_s] at hint_cent hmom_cent
  obtain ⟨φ, A, -, hpi, hderiv, -, hA, hφ⟩ :=
    exists_sk_smart_path_profile_random_field hN β q hq_mem.1 (μ := μ) IsGaussian.integrable_id
  have hsub := sk_smart_path_free_energy_sub_rs_le hN β q hfix hβ hs hpi hderiv (fun t _ => hA t)
  have hmean_sub : |∫ ω, A_s ω ∂P - skPathRS β μ q s| ≤ β ^ 2 / 4 * K1 / N := by
    simp only [hA_s]
    rw [integral_const_mul, ← hφ s]
    exact hsub
  simp only [← hA_s]
  set X := fun ω => A_s ω - ∫ ω', A_s ω' ∂P
  set c := ∫ ω', A_s ω' ∂P - skPathRS β μ q s
  have hpoint : ∀ ω, |A_s ω - skPathRS β μ q s| ^ k ≤ 2 ^ (k - 1) * (|X ω| ^ k + |c| ^ k) :=
    fun ω => by
    rw [show A_s ω - skPathRS β μ q s = X ω + c by ring]
    exact abs_add_pow_le (X ω) c k
  have hint_sum : Integrable (fun ω => 2 ^ (k - 1) * (|X ω| ^ k + |c| ^ k)) P :=
    (hint_cent.add (integrable_const (|c| ^ k))).const_mul (2 ^ (k - 1))
  have hmeas : AEStronglyMeasurable (fun ω => |A_s ω - skPathRS β μ q s| ^ k) P := by
    refine ((Continuous.measurable (by fun_prop : Continuous fun x : ℝ =>
      |x - skPathRS β μ q s| ^ k)).comp ?_).aestronglyMeasurable
    rw [show A_s = _ from funext hA_s]
    exact (Real.measurable_log.comp (Finset.measurable_sum _ fun σ _ =>
      Real.measurable_exp.comp (by fun_prop))).const_mul _
  have hint_V : Integrable (fun ω => |A_s ω - skPathRS β μ q s| ^ k) P :=
    hint_sum.mono' hmeas (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact hpoint ω)
  refine ⟨hint_V, ?_⟩
  have h_int_le : ∫ ω, |A_s ω - skPathRS β μ q s| ^ k ∂P ≤
      2 ^ (k - 1) * (∫ ω, |X ω| ^ k ∂P + |c| ^ k) := by
    have h1 := integral_mono hint_V hint_sum hpoint
    rw [integral_const_mul, integral_add hint_cent (integrable_const _), integral_const,
      probReal_univ, one_smul] at h1
    exact h1
  have hc_le : √N * |c| ≤ β ^ 2 / 4 * K1 := by
    calc √N * |c| ≤ √N * (β ^ 2 / 4 * K1 / N) :=
          mul_le_mul_of_nonneg_left hmean_sub (Real.sqrt_nonneg _)
      _ = (β ^ 2 / 4 * K1) * (√N / N) := by ring
      _ ≤ (β ^ 2 / 4 * K1) * 1 := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have hN1 : (1 : ℝ) ≤ N := Nat.one_le_cast.2 hN
        have hle : √N ≤ N := Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith⟩
        exact div_le_one_of_le₀ hle (by positivity)
      _ = β ^ 2 / 4 * K1 := mul_one _
  have hpow_c_le : √N ^ k * |c| ^ k ≤ (β ^ 2 / 4 * K1) ^ k := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) hc_le k
  calc √N ^ k * ∫ ω, |A_s ω - skPathRS β μ q s| ^ k ∂P
      ≤ √N ^ k * (2 ^ (k - 1) * (∫ ω, |X ω| ^ k ∂P + |c| ^ k)) :=
        mul_le_mul_of_nonneg_left h_int_le (by positivity)
    _ = 2 ^ (k - 1) * (√N ^ k * ∫ ω, |X ω| ^ k ∂P + √N ^ k * |c| ^ k) := by ring
    _ ≤ 2 ^ (k - 1) * (2 * Nat.factorial k * Real.exp (3 / 2 * β ^ 2 + Var[id; μ]) +
        (β ^ 2 / 4 * K1) ^ k) :=
      mul_le_mul_of_nonneg_left (add_le_add hmom_cent hpow_c_le) (by positivity)

end SpinGlasses
