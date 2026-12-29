/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Probability.Gibbs.Gaussian.InterpolationReplica
import LeanMachineLearning.SpinGlasses.Talagrand.DecoupledSystems.SKDecoupled
import LeanMachineLearning.SpinGlasses.Talagrand.SKModel.FixedPoint
import LeanMachineLearning.SpinGlasses.Talagrand.OverlapConcentration.SKLatalaCompensated
import LeanMachineLearning.SpinGlasses.Talagrand.DecoupledSystems.SKFirstMoment
import LeanMachineLearning.ForMathlib.Probability.Moments.SignSum.TwoPointHoeffding
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Moments.ExpSq
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.IntegrationByParts.GaussianStein
import LeanMachineLearning.ForMathlib.Algebra.BigOperators.HypercubeProduct
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Moment.SqSub
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.FiniteTilted
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Units
public import Mathlib.MeasureTheory.Measure.Tilted
public import Mathlib.Probability.Distributions.Gaussian.Real
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Replica.FiniteReplicaTilted
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.StandardVector.GaussianPiExp
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# The base case of Latała's argument (Talagrand, Proposition 1.4.8)

The decoupled model (`t = 0` in Talagrand's parametrization, `s = π / 2` here) has exactly
sub-Gaussian overlap: `𝔼⟨exp (u N (R₁,₂ - q))⟩ ≤ exp (N u² / 2)`.  This module turns such a
sub-Gaussian moment generating function bound into the bound
`𝔼⟨exp (λ N (R₁,₂ - q)²)⟩ ≤ (1 - 2 λ)^{-1/2}` by the Gaussian linearization
`exp (θ x² / 2) = 𝔼_g exp (√θ g x)`.

## Main declarations

* `SpinGlasses.integral_exp_sq_le_of_mgf_le`: the Gaussian linearization trick for
  replica averages of Gibbs measures with disorder.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset

namespace SpinGlasses

variable {α R : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
  {Z : Type*} [MeasurableSpace Z]

/-- **Gaussian linearization of a sub-Gaussian replica observable.**  Let `X` be an observable of
`n` replicas and `f z` a Gibbs energy depending measurably on a parameter `z`.  If
`𝔼_z ⟨exp (u X)⟩_z ≤ exp (c u² / 2)` for all real `u`, then for `0 ≤ θ` with `θ c < 1`,
`𝔼_z ⟨exp (θ X² / 2)⟩_z ≤ (1 - θ c)^{-1/2}`.
(Write `exp (θ x² / 2) = 𝔼_g exp (√θ g x)` for a standard Gaussian `g`, exchange the integrals and
apply the hypothesis with `u = √θ g`.) -/
theorem integral_exp_sq_le_of_mgf_le [Finite α] [Fintype R]
    {P : Measure Z} [IsProbabilityMeasure P] {f : Z → α → ℝ}
    (hf : ∀ a, AEMeasurable (fun z => f z a) P) (X : (R → α) → ℝ) {c θ : ℝ} (hθ : 0 ≤ θ)
    (hθc : θ * c < 1)
    (hmgf : ∀ u : ℝ, ∫ z, ∫ σ, Real.exp (u * X σ)
        ∂(Measure.pi fun _ : R => Measure.count.tilted (f z)) ∂P ≤ Real.exp (c * u ^ 2 / 2)) :
    ∫ z, ∫ σ, Real.exp (θ / 2 * X σ ^ 2)
        ∂(Measure.pi fun _ : R => Measure.count.tilted (f z)) ∂P ≤
      (Real.sqrt (1 - θ * c))⁻¹ := by
  have := Fintype.ofFinite (R → α)
  set m : Z → Measure (R → α) := fun z => Measure.pi fun _ : R => Measure.count.tilted (f z)
    with hm
  -- the two averages together are one weighted sum over the configurations of the replicas
  have hw (Φ : (R → α) → ℝ) :
      ∫ z, ∫ σ, Φ σ ∂m z ∂P = ∑ σ, (∫ z, (m z).real {σ} ∂P) * Φ σ := by
    have hi (σ : R → α) : Integrable (fun z => (m z).real {σ}) P := by
      simpa only [integral_indicator_one (measurableSet_singleton σ)] using
        integrable_integral_pi_count_tilted_det (P := P) (R := R) (g := fun a z => f z a) hf
          (Set.indicator {σ} 1)
    calc ∫ z, ∫ σ, Φ σ ∂m z ∂P = ∫ z, ∑ σ, (m z).real {σ} * Φ σ ∂P :=
          integral_congr_ae (ae_of_all _ fun z => integral_fintype Integrable.of_finite)
      _ = _ := by
          rw [integral_finsetSum _ fun σ _ => (hi σ).mul_const _]
          simp only [integral_mul_const]
  have hexp (x : ℝ) : Real.exp (θ / 2 * x ^ 2) =
      ∫ g, Real.exp (Real.sqrt θ * x * g) ∂gaussianReal 0 1 := by
    rw [integral_exp_mul_gaussianReal_zero_one, mul_pow, Real.sq_sqrt hθ, div_mul_eq_mul_div]
  have hle : θ * c / 2 < 1 / 2 := by linarith only [hθc]
  calc ∫ z, ∫ σ, Real.exp (θ / 2 * X σ ^ 2) ∂m z ∂P
      = ∫ g, ∑ σ, (∫ z, (m z).real {σ} ∂P) * Real.exp (Real.sqrt θ * X σ * g)
          ∂gaussianReal 0 1 := by
        rw [hw, integral_finsetSum _ fun σ _ => (integrable_exp_mul_gaussianReal _).const_mul _]
        simp only [integral_const_mul, hexp]
    _ ≤ ∫ g, Real.exp (θ * c / 2 * g ^ 2) ∂gaussianReal 0 1 := by
        refine integral_mono (integrable_finsetSum _ fun σ _ =>
          (integrable_exp_mul_gaussianReal _).const_mul _)
          (integrable_exp_mul_sq_gaussianReal hle) fun g => ?_
        have h := hmgf (Real.sqrt θ * g)
        rw [hw, mul_pow, Real.sq_sqrt hθ] at h
        convert h using 1
        · simp only [mul_right_comm]
        · congr 1
          ring
    _ = (Real.sqrt (1 - θ * c))⁻¹ := by
        rw [integral_exp_mul_sq_gaussianReal hle, mul_div_cancel₀ _ two_ne_zero]

/-- The two-replica, one-site factor of the decoupled model:
`∑_{s,t = ±1} e^{s y + t y + u (s t - q)} = 4 cosh² y · e^{-u q} (cosh u + tanh² y sinh u)`. -/
theorem sum_sum_exp_overlap_site (y u q : ℝ) :
    (∑ s : ℤˣ, ∑ t : ℤˣ, Real.exp (((s : ℤ) : ℝ) * y) * (Real.exp (((t : ℤ) : ℝ) * y) *
      Real.exp (u * (((s : ℤ) : ℝ) * ((t : ℤ) : ℝ) - q)))) =
    4 * Real.cosh y ^ 2 *
      (Real.exp (-(u * q)) * (Real.cosh u + Real.tanh y ^ 2 * Real.sinh u)) := by
  simp only [sum_units_int, Units.val_one, Units.val_neg, Int.cast_one, Int.cast_neg, one_mul,
    neg_mul, mul_one, mul_neg, neg_neg]
  rw [Real.tanh_eq_sinh_div_cosh]
  simp only [Real.cosh_eq, Real.sinh_eq]
  have h1 : Real.exp (u * (1 - q)) = Real.exp u * Real.exp (-(u * q)) := by
    rw [← Real.exp_add]; congr 1; ring
  have h2 : Real.exp (u * (-1 - q)) = Real.exp (-u) * Real.exp (-(u * q)) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [h1, h2]
  simp only [Real.exp_neg]
  have := Real.exp_pos y
  have := Real.exp_pos u
  field_simp
  ring

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **The pair of replicas factorizes over the sites of the decoupled model.** -/
theorem sum_sum_decoupled_overlap_exp (y : ι → ℝ) (u q : ℝ) :
    ∑ a : ι → ℤˣ, ∑ b : ι → ℤˣ, Real.exp (∑ i, ((a i : ℤ) : ℝ) * y i) *
      (Real.exp (∑ i, ((b i : ℤ) : ℝ) * y i) *
        Real.exp (u * ∑ i, (((a i : ℤ) : ℝ) * ((b i : ℤ) : ℝ) - q))) =
      ∏ i, (4 * Real.cosh (y i) ^ 2 *
        (Real.exp (-(u * q)) * (Real.cosh u + Real.tanh (y i) ^ 2 * Real.sinh u))) := by
  simp_rw [Finset.mul_sum, Real.exp_sum]
  simp_rw [← Finset.prod_mul_distrib]
  have h : ∀ a : ι → ℤˣ, ∑ b : ι → ℤˣ, ∏ i, (Real.exp (((a i : ℤ) : ℝ) * y i) *
      (Real.exp (((b i : ℤ) : ℝ) * y i) *
        Real.exp (u * (((a i : ℤ) : ℝ) * ((b i : ℤ) : ℝ) - q)))) =
      ∏ i, ∑ t : ℤˣ, Real.exp (((a i : ℤ) : ℝ) * y i) *
        (Real.exp (((t : ℤ) : ℝ) * y i) * Real.exp (u * (((a i : ℤ) : ℝ) * ((t : ℤ) : ℝ) - q))) :=
    fun a => by
      rw [hypercube_sum_prod_eq_prod_add (fun i t => Real.exp (((a i : ℤ) : ℝ) * y i) *
        (Real.exp (((t : ℤ) : ℝ) * y i) * Real.exp (u * (((a i : ℤ) : ℝ) * ((t : ℤ) : ℝ) - q))))]
      exact Finset.prod_congr rfl fun i _ => by rw [sum_units_int]
  simp_rw [h]
  rw [hypercube_sum_prod_eq_prod_add (fun i s => ∑ t : ℤˣ, Real.exp (((s : ℤ) : ℝ) * y i) *
    (Real.exp (((t : ℤ) : ℝ) * y i) * Real.exp (u * (((s : ℤ) : ℝ) * ((t : ℤ) : ℝ) - q))))]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← sum_sum_exp_overlap_site]
  simp only [sum_units_int]

omit [DecidableEq ι] in
/-- **The exponential overlap moment of the decoupled model.**  For two independent replicas of
the Gibbs measure of non-interacting spins in the fields `Y i`,
`⟨exp (u ∑ᵢ (σ¹ᵢ σ²ᵢ - q))⟩ = ∏ᵢ e^{-u q} (cosh u + tanh² Yᵢ sinh u)`. -/
theorem integral_decoupled_pair_exp (Y : ι → ℝ) (u q : ℝ) :
    ∫ σ : Fin 2 → (ι → ℤˣ),
        Real.exp (u * ∑ i, (((σ 0 i : ℤ) : ℝ) * ((σ 1 i : ℤ) : ℝ) - q))
          ∂(Measure.pi fun _ : Fin 2 =>
            Measure.count.tilted fun a => ∑ i, ((a i : ℤ) : ℝ) * Y i) =
      ∏ i, (Real.exp (-(u * q)) * (Real.cosh u + Real.tanh (Y i) ^ 2 * Real.sinh u)) := by
  classical
  rw [integral_pi_fin_two_count_tilted _ (fun a b : ι → ℤˣ =>
    Real.exp (u * ∑ i, (((a i : ℤ) : ℝ) * ((b i : ℤ) : ℝ) - q)))]
  have hZ := decoupled_partition_function_eq Y
  have key : ∀ G : (ι → ℤˣ) → (ι → ℤˣ) → ℝ,
      ∑ a : ι → ℤˣ, ∑ b : ι → ℤˣ, Real.exp (∑ i, ((a i : ℤ) : ℝ) * Y i) /
          (∑ b : ι → ℤˣ, Real.exp (∑ i, ((b i : ℤ) : ℝ) * Y i)) *
        (Real.exp (∑ i, ((b i : ℤ) : ℝ) * Y i) /
          ∑ b : ι → ℤˣ, Real.exp (∑ i, ((b i : ℤ) : ℝ) * Y i)) * G a b =
      ((∑ b : ι → ℤˣ, Real.exp (∑ i, ((b i : ℤ) : ℝ) * Y i))⁻¹) ^ 2 *
        ∑ a : ι → ℤˣ, ∑ b : ι → ℤˣ, Real.exp (∑ i, ((a i : ℤ) : ℝ) * Y i) *
          (Real.exp (∑ i, ((b i : ℤ) : ℝ) * Y i) * G a b) := fun G => by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    ring
  rw [key (fun a b => Real.exp (u * ∑ i, (((a i : ℤ) : ℝ) * ((b i : ℤ) : ℝ) - q))),
    sum_sum_decoupled_overlap_exp, hZ, Finset.prod_mul_distrib]
  have h4 : ∏ i, (4 * Real.cosh (Y i) ^ 2) =
      ((2 : ℝ) ^ Fintype.card ι * ∏ i, Real.cosh (Y i)) ^ 2 := by
    have h2 : (4 : ℝ) ^ Fintype.card ι = (2 ^ Fintype.card ι) ^ 2 := by
      rw [← pow_mul, mul_comm, pow_mul]
      norm_num
    simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Finset.prod_pow,
      mul_pow, h2]
  rw [h4]
  field_simp
  simp_rw [mul_comm (Real.sinh u)]

section Decoupled

open scoped Real Matrix

/-- **Sub-Gaussian overlap of a decoupled model with i.i.d. site fields.**  If the site fields
`Y_i` are independent with law `ρ` and `q = 𝔼 tanh² Y`, then
`𝔼 ⟨exp (u ∑ᵢ (σ¹ᵢ σ²ᵢ - q))⟩ ≤ exp (N u² / 2)` for every real `u`. -/
theorem integral_decoupled_pair_exp_le_of_law {N : ℕ} {ρ : Measure ℝ} [IsProbabilityMeasure ρ]
    {q : ℝ} (hfix : ∫ y, Real.tanh y ^ 2 ∂ρ = q) (u : ℝ) :
    ∫ Y : Fin N → ℝ, ∫ σ : Fin 2 → (Fin N → ℤˣ),
        Real.exp (u * ∑ i, (((σ 0 i : ℤ) : ℝ) * ((σ 1 i : ℤ) : ℝ) - q))
          ∂(Measure.pi fun _ : Fin 2 => Measure.count.tilted fun a => ∑ i, ((a i : ℤ) : ℝ) * Y i)
        ∂(Measure.pi fun _ : Fin N => ρ) ≤ Real.exp (N * u ^ 2 / 2) := by
  have hqI : q ∈ Set.Icc (0 : ℝ) 1 := hfix ▸ integral_tanh_sq_mem_Icc _
  simp_rw [integral_decoupled_pair_exp]
  rw [integral_fintype_prod_eq_prod (E := fun _ : Fin N => ℝ) (μ := fun _ : Fin N => ρ)
    (fun _ y => Real.exp (-(u * q)) * (Real.cosh u + Real.tanh y ^ 2 * Real.sinh u))]
  have hone : ∫ y, Real.exp (-(u * q)) * (Real.cosh u + Real.tanh y ^ 2 * Real.sinh u) ∂ρ =
      (Real.cosh u + q * Real.sinh u) * Real.exp (-(q * u)) := by
    rw [integral_const_mul, integral_add (integrable_const _)
      ((integrable_tanh_sq (fun y => y) aemeasurable_id').mul_const _)]
    simp only [integral_const, integral_mul_const, hfix, probReal_univ, smul_eq_mul, one_mul]
    rw [mul_comm u q, mul_comm]
  simp_rw [hone]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    show Real.exp (N * u ^ 2 / 2) = Real.exp (u ^ 2 / 2) ^ N by
      rw [← Real.exp_natCast_mul]; ring_nf]
  have hq : |q| ≤ 1 := abs_le.2 ⟨by linarith [hqI.1], hqI.2⟩
  exact pow_le_pow_left₀ (mul_nonneg (cosh_add_mul_sinh_nonneg q hq u) (Real.exp_pos _).le)
    (cosh_add_mul_sinh_mul_exp_neg_le q hq u) N

/-- **Proposition 1.4.8 for i.i.d. site fields.**  If the site fields are independent with law `ρ`
and `q = 𝔼 tanh² Y`, then for `0 ≤ λ < 1 / 2` the decoupled model satisfies
`𝔼 ⟨exp (λ N (R₁,₂ - q)²)⟩ ≤ (1 - 2 λ)^{-1/2}`. -/
theorem integral_decoupled_exp_overlap_sq_le_of_law {N : ℕ} (hN : 0 < N) {ρ : Measure ℝ}
    [IsProbabilityMeasure ρ] {q : ℝ} (hfix : ∫ y, Real.tanh y ^ 2 ∂ρ = q) {lam : ℝ}
    (hlam0 : 0 ≤ lam) (hlam : lam < 1 / 2) :
    ∫ Y : Fin N → ℝ, ∫ σ : Fin 2 → (Fin N → ℤˣ),
        Real.exp ((N * lam) * (((N : ℝ)⁻¹ *
          ((fun i => ((σ 0 i : ℤ) : ℝ)) ⬝ᵥ fun i => ((σ 1 i : ℤ) : ℝ))) - q) ^ 2)
          ∂(Measure.pi fun _ : Fin 2 => Measure.count.tilted fun a => ∑ i, ((a i : ℤ) : ℝ) * Y i)
        ∂(Measure.pi fun _ : Fin N => ρ) ≤ (Real.sqrt (1 - 2 * lam))⁻¹ := by
  have hN0 : (N : ℝ) ≠ 0 := by positivity
  have hmain := integral_exp_sq_le_of_mgf_le (α := Fin N → ℤˣ) (R := Fin 2)
    (P := Measure.pi fun _ : Fin N => ρ)
    (f := fun (Y : Fin N → ℝ) (a : Fin N → ℤˣ) => ∑ i, ((a i : ℤ) : ℝ) * Y i)
    (fun a => (by fun_prop : Measurable fun Y : Fin N → ℝ =>
      ∑ i, ((a i : ℤ) : ℝ) * Y i).aemeasurable)
    (fun σ => ∑ i, (((σ 0 i : ℤ) : ℝ) * ((σ 1 i : ℤ) : ℝ) - q)) (c := N) (θ := 2 * lam / N)
    (by positivity) (by field_simp; linarith)
    (fun u => integral_decoupled_pair_exp_le_of_law hfix u)
  refine le_of_eq_of_le (integral_congr_ae (ae_of_all _ fun z => ?_)) (hmain.trans_eq ?_)
  · refine integral_congr_ae (ae_of_all _ fun σ => ?_)
    simp only
    congr 1
    have e : ∑ i, (((σ 0 i : ℤ) : ℝ) * ((σ 1 i : ℤ) : ℝ) - q) =
        N * ((N : ℝ)⁻¹ * ((fun i => ((σ 0 i : ℤ) : ℝ)) ⬝ᵥ fun i => ((σ 1 i : ℤ) : ℝ)) - q) := by
      simp only [dotProduct, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      field_simp
    rw [e]
    field_simp
  · rw [div_mul_cancel₀ _ hN0]

/-- **Transport of a decoupled replica average to the site-field law.**  For i.i.d. data `x_i`
of law `ν` and site fields `Y_i = φ (x_i)`, an average of `Θ` under the decoupled Gibbs measures
with fields `Y` equals the same average with `Y` of law `φ_* ν`, i.i.d. -/
theorem integral_decoupled_map {N : ℕ} {X : Type*} [MeasurableSpace X] {ν : Measure X}
    [IsProbabilityMeasure ν] {φ : X → ℝ} (hφ : Measurable φ) {R : Type*} [Fintype R]
    (Θ : (R → Fin N → ℤˣ) → ℝ) :
    ∫ x : Fin N → X, ∫ σ : R → (Fin N → ℤˣ), Θ σ
        ∂(Measure.pi fun _ : R => Measure.count.tilted fun a => ∑ i, ((a i : ℤ) : ℝ) * φ (x i))
        ∂(Measure.pi fun _ : Fin N => ν) =
      ∫ Y : Fin N → ℝ, ∫ σ : R → (Fin N → ℤˣ), Θ σ
        ∂(Measure.pi fun _ : R => Measure.count.tilted fun a => ∑ i, ((a i : ℤ) : ℝ) * Y i)
        ∂(Measure.pi fun _ : Fin N => ν.map φ) := by
  have hm : Measurable fun (x : Fin N → X) (i : Fin N) => φ (x i) := by fun_prop
  have hF := measurable_integral_pi_count_tilted (R := R)
    (g := fun (Y : Fin N → ℝ) a => ∑ i, ((a i : ℤ) : ℝ) * Y i) (Θ := fun _ σ => Θ σ)
    (fun a => by fun_prop) fun σ => measurable_const
  rw [← Measure.pi_map_pi (fun _ => hφ.aemeasurable),
    integral_map hm.aemeasurable hF.aestronglyMeasurable]

/-- **Sub-Gaussian overlap of the decoupled model (Talagrand Eq. (1.105)).**  At the fixed point
`q = 𝔼 tanh² (β √q z + h)` of the self-consistency equation,
`𝔼 ⟨exp (u ∑ᵢ (σ¹ᵢ σ²ᵢ - q))⟩ ≤ exp (N u² / 2)` for every real `u`.  This is the case of the site
fields `β √q z_i + h` of `integral_decoupled_pair_exp_le_of_law`. -/
theorem integral_decoupled_pair_exp_le {N : ℕ} (β h q : ℝ)
    (hfix : ∫ x : ℝ, Real.tanh (β * Real.sqrt q * x + h) ^ 2 ∂(gaussianReal 0 1) = q) (u : ℝ) :
    ∫ z : Fin N → ℝ, ∫ σ : Fin 2 → (Fin N → ℤˣ),
        Real.exp (u * ∑ i, (((σ 0 i : ℤ) : ℝ) * ((σ 1 i : ℤ) : ℝ) - q))
          ∂(Measure.pi fun _ : Fin 2 => Measure.count.tilted fun a =>
            β * Real.sqrt q * (∑ i, z i * ((a i : ℤ) : ℝ)) + h * ∑ i, ((a i : ℤ) : ℝ))
        ∂(Measure.pi fun _ : Fin N => gaussianReal 0 1) ≤ Real.exp (N * u ^ 2 / 2) := by
  have hφ : Measurable fun x : ℝ => β * Real.sqrt q * x + h := by fun_prop
  simp_rw [decoupled_field_eq β h q]
  refine (integral_decoupled_map (φ := fun x : ℝ => β * Real.sqrt q * x + h) hφ _).trans_le ?_
  refine integral_decoupled_pair_exp_le_of_law ?_ u
  rw [integral_map hφ.aemeasurable (by fun_prop)]
  exact hfix

/-- **Proposition 1.4.8 (base case at `t = 0`).**  At the fixed point `q = 𝔼 tanh² (β √q z + h)`,
for `0 ≤ λ < 1 / 2` the decoupled model satisfies
`𝔼 ⟨exp (λ N (R₁,₂ - q)²)⟩ ≤ (1 - 2 λ)^{-1/2}`.  This is the case of the site fields
`β √q z_i + h` of `integral_decoupled_exp_overlap_sq_le_of_law`. -/
theorem integral_decoupled_exp_overlap_sq_le {N : ℕ} (hN : 0 < N) (β h q lam : ℝ)
    (hfix : ∫ x : ℝ, Real.tanh (β * Real.sqrt q * x + h) ^ 2 ∂(gaussianReal 0 1) = q)
    (hlam0 : 0 ≤ lam) (hlam : lam < 1 / 2) :
    ∫ z : Fin N → ℝ, ∫ σ : Fin 2 → (Fin N → ℤˣ),
        Real.exp ((N * lam) * (((N : ℝ)⁻¹ *
          ((fun i => ((σ 0 i : ℤ) : ℝ)) ⬝ᵥ fun i => ((σ 1 i : ℤ) : ℝ))) - q) ^ 2)
          ∂(Measure.pi fun _ : Fin 2 => Measure.count.tilted fun a =>
            β * Real.sqrt q * (∑ i, z i * ((a i : ℤ) : ℝ)) + h * ∑ i, ((a i : ℤ) : ℝ))
        ∂(Measure.pi fun _ : Fin N => gaussianReal 0 1) ≤ (Real.sqrt (1 - 2 * lam))⁻¹ := by
  have hφ : Measurable fun x : ℝ => β * Real.sqrt q * x + h := by fun_prop
  simp_rw [decoupled_field_eq β h q]
  refine (integral_decoupled_map (φ := fun x : ℝ => β * Real.sqrt q * x + h) hφ _).trans_le ?_
  refine integral_decoupled_exp_overlap_sq_le_of_law hN ?_ hlam0 hlam
  rw [integral_map hφ.aemeasurable (by fun_prop)]
  exact hfix

/-- **Transport of a decoupled replica average with a random field.**  For a random field
`η` with i.i.d. coordinates of law `μ`, independent of `z` with i.i.d. coordinates of law `ν`, the
average of `Θ` under the decoupled Gibbs measures with site fields `c zᵢ + ηᵢ` equals the same
average with i.i.d. site fields of law `(c z + η)_* (μ ⊗ ν)`. -/
theorem integral_decoupled_random_field_map {N : ℕ} {μ ν : Measure ℝ} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (c : ℝ) {R : Type*} [Fintype R] (Θ : (R → Fin N → ℤˣ) → ℝ) :
    ∫ ω : (Fin N → ℝ) × (Fin N → ℝ), ∫ σ : R → (Fin N → ℤˣ), Θ σ
        ∂(Measure.pi fun _ : R => Measure.count.tilted fun a =>
          c * (∑ i, ω.2 i * ((a i : ℤ) : ℝ)) + ∑ i, ω.1 i * ((a i : ℤ) : ℝ))
        ∂((Measure.pi fun _ : Fin N => μ).prod (Measure.pi fun _ : Fin N => ν)) =
      ∫ Y : Fin N → ℝ, ∫ σ : R → (Fin N → ℤˣ), Θ σ
        ∂(Measure.pi fun _ : R => Measure.count.tilted fun a => ∑ i, ((a i : ℤ) : ℝ) * Y i)
        ∂(Measure.pi fun _ : Fin N => (μ.prod ν).map fun p => c * p.2 + p.1) := by
  have hφ : Measurable fun p : ℝ × ℝ => c * p.2 + p.1 := by fun_prop
  have e (ω : (Fin N → ℝ) × (Fin N → ℝ)) (a : Fin N → ℤˣ) :
      c * (∑ i, ω.2 i * ((a i : ℤ) : ℝ)) + ∑ i, ω.1 i * ((a i : ℤ) : ℝ) =
        ∑ i, ((a i : ℤ) : ℝ) * (c * ω.2 i + ω.1 i) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  simp_rw [e]
  rw [← (measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin N) (fun _ => μ)
    (fun _ => ν)).integral_comp']
  exact integral_decoupled_map (ν := μ.prod ν) (φ := fun p => c * p.2 + p.1) hφ Θ

/-- **Proposition 1.4.8 for a random external field.**  If the field `h` has law `μ` and
`q = 𝔼 tanh² (β √q z + h)` with `z` standard Gaussian independent of `h`, then for `0 ≤ λ < 1 / 2`
the decoupled model with i.i.d. site fields `β √q zᵢ + hᵢ` satisfies
`𝔼 ⟨exp (λ N (R₁,₂ - q)²)⟩ ≤ (1 - 2 λ)^{-1/2}`. -/
theorem integral_decoupled_exp_overlap_sq_le_random_field {N : ℕ} (hN : 0 < N) (β q : ℝ)
    {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hfix : ∫ p : ℝ × ℝ, Real.tanh (β * √q * p.2 + p.1) ^ 2 ∂(μ.prod (gaussianReal 0 1)) = q)
    {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam : lam < 1 / 2) :
    ∫ ω : (Fin N → ℝ) × (Fin N → ℝ), ∫ σ : Fin 2 → (Fin N → ℤˣ),
        Real.exp ((N * lam) * (((N : ℝ)⁻¹ *
          ((fun i => ((σ 0 i : ℤ) : ℝ)) ⬝ᵥ fun i => ((σ 1 i : ℤ) : ℝ))) - q) ^ 2)
          ∂(Measure.pi fun _ : Fin 2 => Measure.count.tilted fun a =>
            β * √q * (∑ i, ω.2 i * ((a i : ℤ) : ℝ)) + ∑ i, ω.1 i * ((a i : ℤ) : ℝ))
        ∂((Measure.pi fun _ : Fin N => μ).prod (Measure.pi fun _ : Fin N => gaussianReal 0 1)) ≤
      (√(1 - 2 * lam))⁻¹ := by
  rw [integral_decoupled_random_field_map]
  refine integral_decoupled_exp_overlap_sq_le_of_law hN ?_ hlam0 hlam
  rw [integral_map (by fun_prop) (by fun_prop)]
  exact hfix

end Decoupled

end SpinGlasses
