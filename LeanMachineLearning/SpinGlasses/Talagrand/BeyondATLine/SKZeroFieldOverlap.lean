/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Analysis.Convex.DerivConvergence
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.VanishingSecondMoment
import LeanMachineLearning.ForMathlib.Probability.Gibbs.IndependentReplicaSymmetry
import LeanMachineLearning.SpinGlasses.Panchenko.ParisiFormula.OverlapMomentsOfParisiMeasure
import LeanMachineLearning.SpinGlasses.Talagrand.ATLine.ReplicaSymmetryBreaking
import LeanMachineLearning.SpinGlasses.Talagrand.SKModel.HamiltonianBridge
import LeanMachineLearning.SpinGlasses.Talagrand.SKModel.ReplicaAverage
import LeanMachineLearning.ForMathlib.MeasureTheory.Constructions.Pi
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Units
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.ChangeOfVariables
public import LeanMachineLearning.SpinGlasses.Panchenko.ParisiFormula.ParisiFunctionalOfLaw
public import LeanMachineLearning.SpinGlasses.Talagrand.SKModel.Energy
public import LeanMachineLearning.SpinGlasses.Talagrand.SKModel.Notation
import LeanMachineLearning.SpinGlasses.Basic
import LeanMachineLearning.SpinGlasses.Panchenko.Foundations.SKModel
import LeanMachineLearning.SpinGlasses.Panchenko.ParisiFormula.ReplicaSymmetryBreaking
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic

/-!
# The overlap of the SK model without an external field at low temperature

Without a field the law of the overlap `R₁₂` is symmetric, and the mean of `R₁₂` is `0`. For
`β² > 1` the overlap does not concentrate at `0`: the mean of `|R₁₂ - x|` has a lower bound `c > 0`
that does not depend on the center `x ≥ 0` or on the number of spins.

The proof uses the Parisi formula. The mean of `R₁₂²` converges to `∫ x² dμ`, where `μ` is a
minimizer of the Parisi functional. For `β² > 1` the point mass at `0` is not a minimizer, by
Toninelli's theorem, and hence the integral is positive.

## Main results

* `SpinGlasses.hasDerivAt_parisiInfimum_sk`: the derivative in `β` of the minimum of the Parisi
  functional.
* `SpinGlasses.tendsto_integral_sq_of_parisiFunctionalOfLaw_sk_eq`: the second moment of the Parisi
  measure is continuous in `β`.
* `SpinGlasses.integral_sq_pos_iff_of_parisiFunctionalOfLaw_sk_eq`: the second moment of a Parisi
  measure is positive if and only if `β² > 1`.
* `SpinGlasses.tendsto_integral_sq_sk_overlap_zero_field`: the limit of the mean of `R₁₂²`.
* `SpinGlasses.exists_pos_forall_le_integral_sq_sk_overlap_zero_field`: a positive lower bound of
  the mean of `R₁₂²` for all numbers of spins, if `β² > 1`.
* `SpinGlasses.max_le_sk_mean_abs_overlap_sub_zero_field`: the mean of `|R₁₂ - x|` is at least `x`
  and at least the mean of `|R₁₂|`.
* `SpinGlasses.exists_pos_forall_le_sk_mean_abs_overlap_sub_zero_field`: the uniform lower bound for
  all centers `x`.

## References

* M. Talagrand, *Mean Field Models for Spin Glasses*, Volume I, Section 1.9, and Volume II,
  Theorem 14.11.6 and (14.417).
* [D. Panchenko, *The Sherrington-Kirkpatrick Model*, Springer, 2013], Theorem 3.7.
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped Matrix

namespace SpinGlasses

variable {β : ℝ}

/-! ### The Parisi measures of the SK model without a field -/

/-- If `β² > 1`, then the second moment of every Parisi measure of the SK model without a field is
positive. -/
theorem integral_sq_pos_of_parisiFunctionalOfLaw_sk_eq (hβ : 1 < β ^ 2)
    {μ : Measure (Icc (0 : ℝ) 1)} [IsProbabilityMeasure μ]
    (hμ : parisiFunctionalOfLaw (fun x => Real.log (2 * Real.cosh x)) (fun x => β ^ 2 * x)
      (fun x => x * (β ^ 2 * x) - β ^ 2 / 2 * x ^ 2) μ =
        parisiInfimum (fun x => β ^ 2 * x) fun x => x * (β ^ 2 * x) - β ^ 2 / 2 * x ^ 2) :
    0 < ∫ x, (x : ℝ) ^ 2 ∂μ := by
  refine (integral_nonneg fun x : Icc (0 : ℝ) 1 => sq_nonneg (x : ℝ)).lt_of_ne' fun h0 => ?_
  have hc : Continuous fun x : Icc (0 : ℝ) 1 => (x : ℝ) ^ 2 := by fun_prop
  have hae : (id : Icc (0 : ℝ) 1 → _) =ᵐ[μ] fun _ => ⟨0, left_mem_Icc.2 zero_le_one⟩ := by
    filter_upwards [(integral_sq_nonpos_iff
      (hc.integrable_of_hasCompactSupport (.of_compactSpace _))).1 h0.le] with x hx
    exact Subtype.ext hx
  have hd : μ.map id = Measure.dirac _ := (hasLaw_dirac_of_ae_eq hae).map_eq
  rw [Measure.map_id] at hd
  refine hβ.not_ge (parisiInfimum_sk_eq_iff.1 ?_)
  have h := integral_parisiFunctionalOfLaw_log_cosh_dirac (ν := Measure.dirac 0)
    (ξ := fun x => β ^ 2 / 2 * x ^ 2) (ξ' := fun x => β ^ 2 * x) (integrable_dirac (by simp))
    (fun x _ y _ h => mul_le_mul_of_nonneg_left h (sq_nonneg β)) (by simp) (by fun_prop)
    ⟨0, left_mem_Icc.2 zero_le_one⟩
  simp only [integral_dirac, integral_dirac_prod, add_zero, mul_zero, Real.sqrt_zero, zero_mul,
    Real.cosh_zero, Real.log_one, integral_zero] at h
  rw [← hμ, hd, h]
  ring

/-- The covariance function `t² x²` with `t = β / √2` is the one of the SK model at the inverse
temperature `β`. Both functions that enter the Parisi functional are given in the two forms. -/
private theorem pSpin_two_covariance_eq (β : ℝ) :
    (fun x : ℝ => (β / √2) ^ 2 * ((2 : ℕ) * x ^ (2 - 1))) = (fun x => β ^ 2 * x) ∧
      (fun x : ℝ => (β / √2) ^ 2 * (((2 : ℕ) - 1) * x ^ 2)) =
        fun x => x * (β ^ 2 * x) - β ^ 2 / 2 * x ^ 2 := by
  have ht : (β / √2) ^ 2 = β ^ 2 / 2 := by rw [div_pow, Real.sq_sqrt zero_le_two]
  constructor <;> funext x <;> rw [ht] <;> push_cast <;> ring

/-- **The derivative of the Parisi value of the SK model without a field** in the inverse
temperature `β` is `β / 2 * (1 - ∫ x² dμ)` for every Parisi measure `μ`. -/
theorem hasDerivAt_parisiInfimum_sk {β : ℝ} {μ : Measure (Icc (0 : ℝ) 1)}
    [IsProbabilityMeasure μ]
    (hμ : parisiFunctionalOfLaw (fun x => Real.log (2 * Real.cosh x)) (fun x => β ^ 2 * x)
      (fun x => x * (β ^ 2 * x) - β ^ 2 / 2 * x ^ 2) μ =
        parisiInfimum (fun x => β ^ 2 * x) fun x => x * (β ^ 2 * x) - β ^ 2 / 2 * x ^ 2) :
    HasDerivAt (fun β : ℝ => parisiInfimum (fun x => β ^ 2 * x)
      fun x => x * (β ^ 2 * x) - β ^ 2 / 2 * x ^ 2) (β / 2 * (1 - ∫ x, (x : ℝ) ^ 2 ∂μ)) β := by
  have h1 := (differentiable_parisiInfimum_pow two_ne_zero (β / √2)).hasDerivAt
  rw [deriv_parisiInfimum_pow_eq le_rfl (μ := μ) (by
    rw [(pSpin_two_covariance_eq β).1, (pSpin_two_covariance_eq β).2]
    exact fun ν => hμ.trans_le ((isLeast_parisiInfimum_sk β).2 ⟨ν, rfl⟩))] at h1
  have h2 := h1.comp β ((hasDerivAt_id β).div_const √2)
  simp only [Function.comp_def, id, (pSpin_two_covariance_eq _).1,
    (pSpin_two_covariance_eq _).2] at h2
  refine h2.congr_deriv ?_
  have h3 : √2 * √2 = (2 : ℝ) := Real.mul_self_sqrt zero_le_two
  field_simp
  rw [pow_two, h3]
  ring

/-- **The second moment of the Parisi measure of the SK model without a field is continuous** in the
inverse temperature `β` at every `β ≠ 0`. -/
theorem tendsto_integral_sq_of_parisiFunctionalOfLaw_sk_eq {ι : Type*} {l : Filter ι} {b : ι → ℝ}
    {β : ℝ} (hβ : β ≠ 0) (hb : Tendsto b l (𝓝 β)) {ν : ι → Measure (Icc (0 : ℝ) 1)}
    [∀ i, IsProbabilityMeasure (ν i)]
    (hν : ∀ i, parisiFunctionalOfLaw (fun x => Real.log (2 * Real.cosh x)) (fun x => b i ^ 2 * x)
      (fun x => x * (b i ^ 2 * x) - b i ^ 2 / 2 * x ^ 2) (ν i) =
        parisiInfimum (fun x => b i ^ 2 * x) fun x => x * (b i ^ 2 * x) - b i ^ 2 / 2 * x ^ 2)
    {μ : Measure (Icc (0 : ℝ) 1)} [IsProbabilityMeasure μ]
    (hμ : parisiFunctionalOfLaw (fun x => Real.log (2 * Real.cosh x)) (fun x => β ^ 2 * x)
      (fun x => x * (β ^ 2 * x) - β ^ 2 / 2 * x ^ 2) μ =
        parisiInfimum (fun x => β ^ 2 * x) fun x => x * (β ^ 2 * x) - β ^ 2 / 2 * x ^ 2) :
    Tendsto (fun i => ∫ x, (x : ℝ) ^ 2 ∂ν i) l (𝓝 (∫ x, (x : ℝ) ^ 2 ∂μ)) := by
  have hconv : ConvexOn ℝ univ fun β : ℝ => parisiInfimum (fun x => β ^ 2 * x)
      fun x => x * (β ^ 2 * x) - β ^ 2 / 2 * x ^ 2 := by
    refine ((convexOn_and_differentiable_parisiInfimum_pow two_ne_zero).1.comp_linearMap
      ((√2)⁻¹ • LinearMap.id)).congr fun β _ => ?_
    have h := pSpin_two_covariance_eq β
    simp only [Function.comp_apply, LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul,
      ← div_eq_inv_mul, h.1, h.2]
  have hd (β : ℝ) : DifferentiableAt ℝ (fun β : ℝ => parisiInfimum (fun x => β ^ 2 * x)
      fun x => x * (β ^ 2 * x) - β ^ 2 / 2 * x ^ 2) β := by
    obtain ⟨μ, hμ⟩ := (isLeast_parisiInfimum_sk β).1
    exact (hasDerivAt_parisiInfimum_sk hμ).differentiableAt
  have h := ((hconv.continuousAt_deriv univ_mem (.of_forall hd)).tendsto.comp hb)
  rw [(hasDerivAt_parisiInfimum_sk hμ).deriv] at h
  have h1 := ((hb.inv₀ hβ).const_mul 2).mul h |>.const_sub 1
  have hβ' {β : ℝ} (hβ : β ≠ 0) (x : ℝ) : 1 - 2 * β⁻¹ * (β / 2 * (1 - x)) = x := by
    field_simp
    ring
  rw [hβ' hβ] at h1
  refine h1.congr' ?_
  filter_upwards [hb.eventually_ne hβ] with i hi
  rw [Function.comp_apply, (hasDerivAt_parisiInfimum_sk (hν i)).deriv, hβ' hi]

/-- The second moment of a Parisi measure of the SK model without a field is positive if and only if
`β² > 1`. The case `β = 0` is excluded because every law is then a Parisi measure. -/
theorem integral_sq_pos_iff_of_parisiFunctionalOfLaw_sk_eq {β : ℝ} (hβ : β ≠ 0)
    {μ : Measure (Icc (0 : ℝ) 1)} [IsProbabilityMeasure μ]
    (hμ : parisiFunctionalOfLaw (fun x => Real.log (2 * Real.cosh x)) (fun x => β ^ 2 * x)
      (fun x => x * (β ^ 2 * x) - β ^ 2 / 2 * x ^ 2) μ =
        parisiInfimum (fun x => β ^ 2 * x) fun x => x * (β ^ 2 * x) - β ^ 2 / 2 * x ^ 2) :
    0 < ∫ x, (x : ℝ) ^ 2 ∂μ ↔ 1 < β ^ 2 := by
  refine ⟨fun h => not_le.1 fun hle => h.ne' ?_, fun h =>
    integral_sq_pos_of_parisiFunctionalOfLaw_sk_eq h hμ⟩
  have hm : β ∈ Icc (-1 : ℝ) 1 := abs_le.1 ((sq_le_one_iff_abs_le_one β).1 hle)
  -- on `[-1, 1]` the minimum is `log 2 + b² / 4`, with derivative `b / 2`
  have h1 : HasDerivWithinAt (fun b : ℝ => Real.log 2 + b ^ 2 / 4) (β / 2) (Icc (-1) 1) β :=
    ((((hasDerivAt_pow 2 β).div_const 4).const_add _).congr_deriv (by
      push_cast; ring)).hasDerivWithinAt
  have h2 := (hasDerivAt_parisiInfimum_sk hμ).hasDerivWithinAt (s := Icc (-1) 1)
  have h3 := (uniqueDiffOn_Icc (by norm_num) β hm).eq_deriv _ h2 (h1.congr_of_mem (fun b hb =>
    parisiInfimum_sk_eq_iff.2 ((sq_le_one_iff_abs_le_one b).2 (abs_le.2 hb))) hm)
  have h4 : β / 2 * ∫ x, (x : ℝ) ^ 2 ∂μ = 0 := by linear_combination -h3
  exact (mul_eq_zero.1 h4).resolve_left (div_ne_zero hβ two_ne_zero)

/-- **The second moment of the overlap of the SK model without a field** converges to the second
moment of every Parisi measure of the model. -/
theorem tendsto_integral_sq_sk_overlap_zero_field (hβ : β ≠ 0)
    {μ : Measure (Icc (0 : ℝ) 1)} [IsProbabilityMeasure μ]
    (hμ : parisiFunctionalOfLaw (fun x => Real.log (2 * Real.cosh x)) (fun x => β ^ 2 * x)
      (fun x => x * (β ^ 2 * x) - β ^ 2 / 2 * x ^ 2) μ =
        parisiInfimum (fun x => β ^ 2 * x) fun x => x * (β ^ 2 * x) - β ^ 2 / 2 * x ^ 2) :
    Tendsto (fun N : ℕ => ∫ g : FinPairs N → ℝ, ∫ σ : Fin 2 → Fin N → ℤˣ,
      ((N : ℝ)⁻¹ * ((fun i => ((σ 0 i : ℤ) : ℝ)) ⬝ᵥ fun i => ((σ 1 i : ℤ) : ℝ))) ^ 2
        ∂(Measure.pi fun _ : Fin 2 => Measure.count.tilted (skGibbsEnergy N β 0 g))
          ∂(Measure.pi fun _ : FinPairs N => gaussianReal 0 1)) atTop
      (𝓝 (∫ x, (x : ℝ) ^ 2 ∂μ)) := by
  have h2 : (√2 : ℝ) ≠ 0 := by positivity
  let H (N : ℕ) (G : Fin N → Fin N → ℝ) (σ : Fin N → ℤˣ) : ℝ :=
    (√(Fintype.card (Fin N)))⁻¹ * ((fun i => ((σ i : ℤ) : ℝ)) ⬝ᵥ
      (Matrix.of G *ᵥ fun i => ((σ i : ℤ) : ℝ)))
  have h := tendsto_integral_overlap_pow_integral_parisiMeasure (p := 2) (t := β / √2) le_rfl
    (div_ne_zero hβ h2) (μ := μ) (by
      rw [(pSpin_two_covariance_eq β).1, (pSpin_two_covariance_eq β).2]
      exact fun ν => hμ.trans_le ((isLeast_parisiInfimum_sk β).2 ⟨ν, rfl⟩))
    (P := fun N => Measure.pi fun _ : Fin N => Measure.pi fun _ : Fin N => gaussianReal 0 1)
    (H := fun N G σ => β / √2 * H N G σ)
    (fun N _ => (hasGaussianLaw_skHamiltonian (H N) fun _ _ => rfl).map_fun
      ((β / √2) • ContinuousLinearMap.id ℝ _))
    (fun N _ σ => by
      rw [integral_const_mul, integral_skHamiltonian_eq_zero (H N) fun _ _ => rfl, mul_zero])
    fun N hN σ τ => by
      have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
      have h := integral_skHamiltonian_mul_skHamiltonian_units (H N) (fun _ _ => rfl) σ τ
      rw [Fintype.card_fin] at h
      simp only [mul_mul_mul_comm (β / √2), integral_const_mul, h]
      ring
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with N hN
  have h := integral_gibbs_skHamiltonian_eq_pair (H N) (fun _ _ => rfl) hN 2 (β / √2) 0
    fun σ => ((N : ℝ)⁻¹ * ((fun i => ((σ 0 i : ℤ) : ℝ)) ⬝ᵥ fun i => ((σ 1 i : ℤ) : ℝ))) ^ 2
  simpa only [zero_mul, add_zero, mul_div_cancel₀ β h2] using h

/-! ### Lower bounds for all numbers of spins -/

section ReplicaAverage

variable {N : ℕ} {ν : ((Fin 2 → Fin (N + 1) → ℤˣ) → ℝ) → ℝ}

/-- For every number of spins the mean of `R₁₂²` is positive. -/
private theorem sk_mean_sq_overlap_pos {h : ℝ} (hν : skReplicaAverage% N β h ν 2) :
    0 < ν fun σ => ((N + 1 : ℝ)⁻¹ * ((fun i => ((σ 0 i : ℤ) : ℝ)) ⬝ᵥ
      fun i => ((σ 1 i : ℤ) : ℝ))) ^ 2 := by
  refine (sk_avg_nonneg N β h 2 ν hν _ fun σ => sq_nonneg _).lt_of_ne' fun h0 => ?_
  rw [hν, integral_eq_zero_iff_of_nonneg (fun g => integral_nonneg fun σ => sq_nonneg _)
    (integrable_integral_sk_replica N 2 β h _)] at h0
  obtain ⟨g, hg⟩ := h0.exists
  rw [Pi.zero_apply, integral_eq_zero_iff_of_nonneg (fun σ => sq_nonneg _) .of_finite] at hg
  -- the overlap of two equal replicas is `1`
  have h1 := ae_pi_count_tilted_iff.1 hg fun _ => 1
  have hN : ((N : ℝ) + 1) ≠ 0 := by positivity
  simp [dotProduct, hN] at h1

/-- **The mean of `R₁₂²` has a positive lower bound** for `β² > 1` and `h = 0`, and the bound does
not depend on the number of spins. -/
theorem exists_pos_forall_le_integral_sq_sk_overlap_zero_field (hβ : 1 < β ^ 2) :
    ∃ c : ℝ, 0 < c ∧ ∀ (N : ℕ) (ν : ((Fin 2 → Fin (N + 1) → ℤˣ) → ℝ) → ℝ),
      skReplicaAverage% N β 0 ν 2 → c ≤ ν fun σ => ((N + 1 : ℝ)⁻¹ *
        ((fun i => ((σ 0 i : ℤ) : ℝ)) ⬝ᵥ fun i => ((σ 1 i : ℤ) : ℝ))) ^ 2 := by
  obtain ⟨μ, hμ⟩ := (isLeast_parisiInfimum (Cz := fun x => β ^ 2 * x)
    (Cy := fun x => x * (β ^ 2 * x) - β ^ 2 / 2 * x ^ 2) (by fun_prop) (by fun_prop)
    (fun x _ y _ h => mul_le_mul_of_nonneg_left h (sq_nonneg β)) (by simp)).1
  have hpos := integral_sq_pos_of_parisiFunctionalOfLaw_sk_eq hβ hμ
  have hlim := (tendsto_add_atTop_iff_nat 1).2 (tendsto_integral_sq_sk_overlap_zero_field
    (by rintro rfl; norm_num at hβ) hμ)
  have hE (N : ℕ) (g : FinPairs (N + 1) → ℝ) : skGibbsEnergy (N + 1) β 0 g =
      (skEnergy% N β 0) g := funext fun a => by simp only [skGibbsEnergy_def, Nat.cast_add_one]
  simp only [hE, Nat.cast_add_one] at hlim
  obtain ⟨M, hM⟩ := (hlim.inv₀ hpos.ne').bddAbove_range
  have hle (N : ℕ) (ν : ((Fin 2 → Fin (N + 1) → ℤˣ) → ℝ) → ℝ) (hν : skReplicaAverage% N β 0 ν 2) :
      (ν fun σ => ((N + 1 : ℝ)⁻¹ * ((fun i => ((σ 0 i : ℤ) : ℝ)) ⬝ᵥ
        fun i => ((σ 1 i : ℤ) : ℝ))) ^ 2)⁻¹ ≤ M := by
    rw [hν]
    exact hM ⟨N, rfl⟩
  have hM0 : 0 < M := (inv_pos.2 (sk_mean_sq_overlap_pos fun _ => rfl)).trans_le
    (hle 0 _ fun _ => rfl)
  exact ⟨M⁻¹, inv_pos.2 hM0, fun N ν hν =>
    inv_le_of_inv_le₀ (sk_mean_sq_overlap_pos hν) (hle N ν hν)⟩

/-- **The law of the overlap is symmetric without a field:** a function of `R₁₂` and the same
function of `-R₁₂` have the same mean. -/
theorem sk_mean_comp_neg_overlap_zero_field (hν : skReplicaAverage% N β 0 ν 2) (F : ℝ → ℝ) :
    ν (fun σ => F (-((N + 1 : ℝ)⁻¹ * ((fun i => ((σ 0 i : ℤ) : ℝ)) ⬝ᵥ
        fun i => ((σ 1 i : ℤ) : ℝ))))) =
      ν fun σ => F ((N + 1 : ℝ)⁻¹ * ((fun i => ((σ 0 i : ℤ) : ℝ)) ⬝ᵥ
        fun i => ((σ 1 i : ℤ) : ℝ))) := by
  rw [hν, hν]
  refine integral_congr_ae (ae_of_all _ fun g => ?_)
  have h := integral_pi_count_tilted_comp_of_forall_eq (α := Fin (N + 1) → ℤˣ) (R := Fin 2)
    (E := (skEnergy% N β 0) g)
    (T := fun r => if r = 0 then Equiv.neg _ else Equiv.refl _)
    (fun r a => by split_ifs <;> simp)
    fun σ => F ((N + 1 : ℝ)⁻¹ * ((fun i => ((σ 0 i : ℤ) : ℝ)) ⬝ᵥ fun i => ((σ 1 i : ℤ) : ℝ)))
  simpa [dotProduct] using h

/-- **A lower bound of the mean of `|R₁₂ - x|` without a field:** it is at least `x`, and at least
the mean of `|R₁₂|`. -/
theorem max_le_sk_mean_abs_overlap_sub_zero_field (hν : skReplicaAverage% N β 0 ν 2) (x : ℝ) :
    max x (ν fun σ => |(N + 1 : ℝ)⁻¹ * ((fun i => ((σ 0 i : ℤ) : ℝ)) ⬝ᵥ
        fun i => ((σ 1 i : ℤ) : ℝ))|) ≤
      ν fun σ => |(N + 1 : ℝ)⁻¹ * ((fun i => ((σ 0 i : ℤ) : ℝ)) ⬝ᵥ
        fun i => ((σ 1 i : ℤ) : ℝ)) - x| := by
  obtain ⟨hadd, hsmul, hmono, hconst⟩ := sk_replica_avg_calculus N 2 β 0 ν hν
  have hs := sk_mean_comp_neg_overlap_zero_field hν fun r => |r - x|
  have h1 := hmono (fun _ => 2 * x) _ fun σ => (by
    have := neg_abs_le ((N + 1 : ℝ)⁻¹ * ((fun i => ((σ 0 i : ℤ) : ℝ)) ⬝ᵥ
      fun i => ((σ 1 i : ℤ) : ℝ)) - x)
    have := neg_abs_le (-((N + 1 : ℝ)⁻¹ * ((fun i => ((σ 0 i : ℤ) : ℝ)) ⬝ᵥ
      fun i => ((σ 1 i : ℤ) : ℝ))) - x)
    linarith :
    2 * x ≤ |(N + 1 : ℝ)⁻¹ * ((fun i => ((σ 0 i : ℤ) : ℝ)) ⬝ᵥ fun i => ((σ 1 i : ℤ) : ℝ)) - x| +
      |-((N + 1 : ℝ)⁻¹ * ((fun i => ((σ 0 i : ℤ) : ℝ)) ⬝ᵥ fun i => ((σ 1 i : ℤ) : ℝ))) - x|)
  have h2 := hmono (fun σ => 2 * |(N + 1 : ℝ)⁻¹ * ((fun i => ((σ 0 i : ℤ) : ℝ)) ⬝ᵥ
      fun i => ((σ 1 i : ℤ) : ℝ))|) _ fun σ => (by
    generalize (N + 1 : ℝ)⁻¹ * ((fun i => ((σ 0 i : ℤ) : ℝ)) ⬝ᵥ fun i => ((σ 1 i : ℤ) : ℝ)) = r
    calc 2 * |r| = |(r - x) - (-r - x)| := by
          rw [← abs_two, ← abs_mul]
          congr 1
          ring
      _ ≤ |r - x| + |-r - x| := abs_sub _ _ :
    2 * |(N + 1 : ℝ)⁻¹ * ((fun i => ((σ 0 i : ℤ) : ℝ)) ⬝ᵥ fun i => ((σ 1 i : ℤ) : ℝ))| ≤
      |(N + 1 : ℝ)⁻¹ * ((fun i => ((σ 0 i : ℤ) : ℝ)) ⬝ᵥ fun i => ((σ 1 i : ℤ) : ℝ)) - x| +
      |-((N + 1 : ℝ)⁻¹ * ((fun i => ((σ 0 i : ℤ) : ℝ)) ⬝ᵥ fun i => ((σ 1 i : ℤ) : ℝ))) - x|)
  rw [hconst, hadd, hs] at h1
  rw [hsmul, hadd, hs] at h2
  exact max_le (by linarith) (by linarith)

end ReplicaAverage

/-- **The overlap does not concentrate at any `x ≥ 0`** for `β² > 1` and `h = 0`: the mean of
`|R₁₂ - x|` has a positive lower bound that does not depend on `x` or on the number of spins. -/
theorem exists_pos_forall_le_sk_mean_abs_overlap_sub_zero_field (hβ : 1 < β ^ 2) :
    ∃ c : ℝ, 0 < c ∧ ∀ (N : ℕ) (ν : ((Fin 2 → Fin (N + 1) → ℤˣ) → ℝ) → ℝ),
      skReplicaAverage% N β 0 ν 2 → ∀ x : ℝ, c ≤ ν fun σ => |(N + 1 : ℝ)⁻¹ *
        ((fun i => ((σ 0 i : ℤ) : ℝ)) ⬝ᵥ fun i => ((σ 1 i : ℤ) : ℝ)) - x| := by
  obtain ⟨c, hc, h⟩ := exists_pos_forall_le_integral_sq_sk_overlap_zero_field hβ
  refine ⟨c, hc, fun N ν hν x => ((h N ν hν).trans ?_).trans
    ((le_max_right _ _).trans (max_le_sk_mean_abs_overlap_sub_zero_field hν x))⟩
  refine sk_replica_avg_mono N 2 β 0 ν hν _ _ fun σ => ?_
  rw [← sq_abs]
  exact pow_le_of_le_one (abs_nonneg _)
    (abs_inv_mul_units_dotProduct_le_one (c := (N : ℝ) + 1) (by simp) (σ 0) (σ 1)) two_ne_zero

end SpinGlasses
