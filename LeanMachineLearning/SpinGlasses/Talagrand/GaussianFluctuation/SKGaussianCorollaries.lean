/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Talagrand.GaussianFluctuation.SKGaussianFluctuation
public import LeanMachineLearning.ForMathlib.Analysis.RatioBound
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.StandardVector.GaussianPiExp
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.IntegrationByParts.GaussianStein
public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.FiniteHyperbolic
public import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.Hyperbolic
public import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.AddPowEstimates

/-!
# Corollaries of the General Gaussian Fluctuation Bound

This file contains Corollaries 1.7.13 and 1.7.15 of Talagrand's *Spin Glasses:
A Challenge for Mathematicians*, Vol. I, Section 1.7.
-/

namespace SpinGlasses

public section

open MeasureTheory ProbabilityTheory
open scoped BigOperators ContDiff Matrix

attribute [local instance] Fintype.ofFinite

theorem integral_exp_scaled_gaussianReal_zero_one (c v : ℝ) :
    ∫ t, Real.exp (c * (v * t)) ∂(gaussianReal 0 1) = Real.exp (c ^ 2 * v ^ 2 / 2) := by
  have heq : (fun t => Real.exp (c * (v * t))) = fun t => Real.exp ((c * v) * t) := by
    ext t; ring_nf
  rw [heq, integral_exp_mul_gaussianReal_zero_one]
  ring_nf

theorem integral_id_mul_exp_scaled_gaussianReal_zero_one (c v : ℝ) :
    ∫ t, (v * t) * Real.exp (c * (v * t)) ∂(gaussianReal 0 1) =
      c * v ^ 2 * Real.exp (c ^ 2 * v ^ 2 / 2) := by
  have heq : (fun t => (v * t) * Real.exp (c * (v * t))) =
      fun t => v * (t * Real.exp ((c * v) * t)) := by
    ext t; ring_nf
  rw [heq, integral_const_mul, integral_id_mul_exp_mul_gaussianReal_zero_one]
  ring_nf

theorem dotProduct_ising_split (N : ℕ) (β ε : ℝ) (y : Fin N → ℝ)
    (a : Fin N → ℤˣ) (m : Fin N → ℝ) :
    ε * β * ((fun i => (Real.sqrt N)⁻¹ * (((a i : ℤ) : ℝ) - m i)) ⬝ᵥ y) +
      ((fun i => (Real.sqrt N)⁻¹ * (ε * β * m i)) ⬝ᵥ y) =
    (fun i => (Real.sqrt N)⁻¹ * (ε * β * ((a i : ℤ) : ℝ))) ⬝ᵥ y := by
  simp only [dotProduct]
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => by ring

theorem exp_dotProduct_ising_split (N : ℕ) (β ε : ℝ) (y : Fin N → ℝ)
    (a : Fin N → ℤˣ) (m : Fin N → ℝ) :
    Real.exp (ε * β * ((fun i => (Real.sqrt N)⁻¹ * (((a i : ℤ) : ℝ) - m i)) ⬝ᵥ y)) *
      Real.exp (((fun i => (Real.sqrt N)⁻¹ * (ε * β * m i)) ⬝ᵥ y)) =
    Real.exp ((fun i => (Real.sqrt N)⁻¹ * (ε * β * ((a i : ℤ) : ℝ))) ⬝ᵥ y) := by
  rw [← Real.exp_add, dotProduct_ising_split]

theorem id_mul_exp_dotProduct_ising_split (N : ℕ) (β ε : ℝ) (y : Fin N → ℝ)
    (a : Fin N → ℤˣ) (m : Fin N → ℝ) :
    (((fun i => (Real.sqrt N)⁻¹ * (((a i : ℤ) : ℝ) - m i)) ⬝ᵥ y) *
      Real.exp (ε * β * ((fun i => (Real.sqrt N)⁻¹ * (((a i : ℤ) : ℝ) - m i)) ⬝ᵥ y))) *
      Real.exp (((fun i => (Real.sqrt N)⁻¹ * (ε * β * m i)) ⬝ᵥ y)) =
    ((fun i => (Real.sqrt N)⁻¹ * (((a i : ℤ) : ℝ) - m i)) ⬝ᵥ y) *
      Real.exp ((fun i => (Real.sqrt N)⁻¹ * (ε * β * ((a i : ℤ) : ℝ))) ⬝ᵥ y) := by
  rw [mul_assoc, ← Real.exp_add, dotProduct_ising_split]

/-- Factor the mean of `exp(εβ N^{-1/2} ∑ yᵢσᵢ)` into a centered part and a thermal-mean part. -/
theorem integral_exp_dotProduct_ising_eq (N : ℕ) (β ε : ℝ) (y m : Fin N → ℝ)
    (μ : Measure (Fin N → ℤˣ)) :
    ∫ a, Real.exp ((fun i => (Real.sqrt N)⁻¹ * (ε * β * ((a i : ℤ) : ℝ))) ⬝ᵥ y) ∂μ =
    (∫ a, Real.exp (ε * β * ((fun i => (Real.sqrt N)⁻¹ * (((a i : ℤ) : ℝ) - m i)) ⬝ᵥ y)) ∂μ) *
      Real.exp ((fun i => (Real.sqrt N)⁻¹ * (ε * β * m i)) ⬝ᵥ y) := by
  simp_rw [← exp_dotProduct_ising_split N β ε y _ m, integral_mul_const]

/-- The analogue of `integral_exp_dotProduct_ising_eq` with the extra centered factor. -/
theorem integral_id_mul_exp_dotProduct_ising_eq (N : ℕ) (β ε : ℝ) (y m : Fin N → ℝ)
    (μ : Measure (Fin N → ℤˣ)) :
    ∫ a, ((fun i => (Real.sqrt N)⁻¹ * (((a i : ℤ) : ℝ) - m i)) ⬝ᵥ y) *
        Real.exp ((fun i => (Real.sqrt N)⁻¹ * (ε * β * ((a i : ℤ) : ℝ))) ⬝ᵥ y) ∂μ =
    (∫ a, ((fun i => (Real.sqrt N)⁻¹ * (((a i : ℤ) : ℝ) - m i)) ⬝ᵥ y) *
        Real.exp (ε * β * ((fun i => (Real.sqrt N)⁻¹ * (((a i : ℤ) : ℝ) - m i)) ⬝ᵥ y)) ∂μ) *
      Real.exp ((fun i => (Real.sqrt N)⁻¹ * (ε * β * m i)) ⬝ᵥ y) := by
  simp_rw [← id_mul_exp_dotProduct_ising_split N β ε y _ m, integral_mul_const]

/-- A factor `ε` in a linear form of the last-spin field can be taken out. -/
theorem dotProduct_ising_mul_left (N : ℕ) (β ε : ℝ) (y v : Fin N → ℝ) :
    ((fun i => (Real.sqrt N)⁻¹ * (ε * β * v i)) ⬝ᵥ y) =
      ε * ((fun i => (Real.sqrt N)⁻¹ * (β * v i)) ⬝ᵥ y) := by
  simp only [dotProduct, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- For a sign `ε`, the fluctuation of `exp (ε β Ṡ)` times the thermal-mean factor is the error in
replacing `⟨exp (ε X)⟩` by `exp (β² (1 - q) / 2) exp (ε ⟨X⟩)`, where `X = β N^{-1/2} ∑ yᵢσᵢ`. -/
theorem fluctuation_exp_mul_exp_eq (N : ℕ) {β ε q : ℝ} (hε : ε ^ 2 = 1) (hq : q ≤ 1)
    (y m : Fin N → ℝ) (μ : Measure (Fin N → ℤˣ)) :
    ((∫ a, Real.exp (ε * β * ((fun i => (Real.sqrt N)⁻¹ * (((a i : ℤ) : ℝ) - m i)) ⬝ᵥ y)) ∂μ) -
        ∫ s, Real.exp (ε * β * (Real.sqrt (1 - q) * s)) ∂(gaussianReal 0 1)) *
        Real.exp ((fun i => (Real.sqrt N)⁻¹ * (ε * β * m i)) ⬝ᵥ y) =
      (∫ a, Real.exp (ε * ((fun i => (Real.sqrt N)⁻¹ * (β * ((a i : ℤ) : ℝ))) ⬝ᵥ y)) ∂μ) -
        Real.exp (β ^ 2 * (1 - q) / 2) *
          Real.exp (ε * ((fun i => (Real.sqrt N)⁻¹ * (β * m i)) ⬝ᵥ y)) := by
  rw [sub_mul, ← integral_exp_dotProduct_ising_eq, integral_exp_scaled_gaussianReal_zero_one,
    Real.sq_sqrt (by linarith), mul_pow, hε, one_mul]
  simp only [dotProduct_ising_mul_left]

/-- The analogue of `fluctuation_exp_mul_exp_eq` with the extra centered factor `Ṡ`. -/
theorem fluctuation_id_mul_exp_mul_exp_eq (N : ℕ) {β ε q : ℝ} (hε : ε ^ 2 = 1) (hq : q ≤ 1)
    (y m : Fin N → ℝ) (μ : Measure (Fin N → ℤˣ)) :
    ((∫ a, ((fun i => (Real.sqrt N)⁻¹ * (((a i : ℤ) : ℝ) - m i)) ⬝ᵥ y) *
          Real.exp (ε * β * ((fun i => (Real.sqrt N)⁻¹ * (((a i : ℤ) : ℝ) - m i)) ⬝ᵥ y)) ∂μ) -
        ∫ s, (Real.sqrt (1 - q) * s) * Real.exp (ε * β * (Real.sqrt (1 - q) * s))
          ∂(gaussianReal 0 1)) *
        Real.exp ((fun i => (Real.sqrt N)⁻¹ * (ε * β * m i)) ⬝ᵥ y) =
      (∫ a, ((fun i => (Real.sqrt N)⁻¹ * (((a i : ℤ) : ℝ) - m i)) ⬝ᵥ y) *
          Real.exp (ε * ((fun i => (Real.sqrt N)⁻¹ * (β * ((a i : ℤ) : ℝ))) ⬝ᵥ y)) ∂μ) -
        ε * β * (1 - q) * Real.exp (β ^ 2 * (1 - q) / 2) *
          Real.exp (ε * ((fun i => (Real.sqrt N)⁻¹ * (β * m i)) ⬝ᵥ y)) := by
  rw [sub_mul, ← integral_id_mul_exp_dotProduct_ising_eq,
    integral_id_mul_exp_scaled_gaussianReal_zero_one, Real.sq_sqrt (by linarith), mul_pow, hε,
    one_mul]
  simp only [dotProduct_ising_mul_left]

theorem integrable_prod_derivProd_zero {m N : ℕ} (hm : 0 < m)
    {V : ℝ → ℝ} (hV : ExpTame V) (u : Fin m → Fin N → ℝ) :
    Integrable (fun y : Fin N → ℝ => ∏ l, V (u l ⬝ᵥ y))
      (Measure.pi fun _ : Fin N => gaussianReal 0 1) := by
  have hint := hV.integrable_derivProd_projPath hm u 0 (Real.pi / 2) 0
  have hpath : (fun (w : (Fin m → ℝ) × (Fin N → ℝ)) =>
      ∏ ℓ, deriv^[(0 : Fin m → ℕ) ℓ] V (Real.cos (Real.pi / 2) * (0 * w.1 ℓ) +
        Real.sin (Real.pi / 2) * (u ℓ ⬝ᵥ w.2))) =
      fun w => ∏ l, V (u l ⬝ᵥ w.2) := by
    ext w
    simp only [Real.cos_pi_div_two, Real.sin_pi_div_two, zero_mul, one_mul, zero_add,
      Pi.zero_apply, Function.iterate_zero, id]
  rw [hpath] at hint
  exact hint.of_comp_snd (NeZero.ne _)

/-- The `n`-th power of the thermal-mean factor is again an exponential of a linear form. -/
theorem pow_exp_dotProduct_ising (N : ℕ) (β ε : ℝ) (y m : Fin N → ℝ) (n : ℕ) :
    Real.exp ((fun i => (Real.sqrt N)⁻¹ * (ε * β * m i)) ⬝ᵥ y) ^ n =
      Real.exp ((n : ℝ) * (ε * β) * ((fun i => (Real.sqrt N)⁻¹ * m i) ⬝ᵥ y)) := by
  rw [← Real.exp_natCast_mul]
  congr 1
  simp only [dotProduct]
  rw [Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- The `n`-th power of a centered Gibbs average of an exponentially tame function of
`N^{-1/2} ∑ yᵢ σ̇ᵢ` is integrable in the Gaussian variables `y`. -/
theorem integrable_integral_gibbs_pow (N n : ℕ) (hn : 0 < n) {V : ℝ → ℝ} (hV : ExpTame V)
    (f : (Fin N → ℤˣ) → ℝ) (m : Fin N → ℝ) :
    Integrable (fun y : Fin N → ℝ =>
      (∫ a, V ((fun i => (Real.sqrt N)⁻¹ * (((a i : ℤ) : ℝ) - m i)) ⬝ᵥ y)
        ∂(Measure.count.tilted f)) ^ n) (Measure.pi fun _ : Fin N => gaussianReal 0 1) := by
  set μ := Measure.count.tilted f with hμ
  set c : (Fin N → ℤˣ) → Fin N → ℝ :=
    fun a i => (Real.sqrt N)⁻¹ * (((a i : ℤ) : ℝ) - m i)
  have hint : ∀ σ : Fin n → (Fin N → ℤˣ),
      Integrable (fun y => ∏ l, V (c (σ l) ⬝ᵥ y)) (Measure.pi fun _ : Fin N => gaussianReal 0 1) :=
    fun σ => integrable_prod_derivProd_zero hn hV (fun l => c (σ l))
  have h_sum : Integrable (fun y => ∑ σ : Fin n → (Fin N → ℤˣ),
      (∏ i, Real.exp (f (σ i)) / ∑ b, Real.exp (f b)) * ∏ l, V (c (σ l) ⬝ᵥ y))
      (Measure.pi fun _ : Fin N => gaussianReal 0 1) :=
    integrable_finsetSum _ fun σ _ => (hint σ).const_mul _
  have heq : (fun y : Fin N → ℝ => (∫ a, V (c a ⬝ᵥ y) ∂μ) ^ n) = fun y =>
      ∑ σ : Fin n → (Fin N → ℤˣ),
        (∏ i, Real.exp (f (σ i)) / ∑ b, Real.exp (f b)) * ∏ l, V (c (σ l) ⬝ᵥ y) := by
    ext y
    have hprod : (∫ a, V (c a ⬝ᵥ y) ∂μ) ^ n =
        ∫ σ : Fin n → (Fin N → ℤˣ), ∏ l, V (c (σ l) ⬝ᵥ y)
          ∂(Measure.pi fun _ : Fin n => Measure.count.tilted f) := by
      rw [hμ, integral_fintype_prod_eq_prod (fun (_ : Fin n) (a : Fin N → ℤˣ) =>
        V (c a ⬝ᵥ y))]
      simp
    rw [hprod, integral_pi_count_tilted f]
  rw [heq]
  exact h_sum

/-- **The master upper bound kernel for the general Gaussian fluctuation principle
with multiplier.**
Constructs an explicit integrable dominating function `Upper` pointwise bounding
the $2k$-th moment
of the fluctuation product, with double integral bounded by `((C₂ * K' + M) / 2) / N^k`. -/
lemma sk_gaussian_fluctuation_upper_bound (β₀ : ℝ) (hβ₀ : 4 * β₀ ^ 2 < 1) {k : ℕ} (hk : 1 ≤ k)
    (Cb : ℕ → ℝ) (cU : ℝ) (hCnn : ∀ j ≤ 2 * (2 * (2 * k)), 0 ≤ Cb j) (hcU : 0 ≤ cU) :
    ∃ C₂ M K' : ℝ, 0 ≤ C₂ ∧ 0 < M ∧ 0 < K' ∧
      ∀ (β h q ε : ℝ) (U : ℝ → ℝ),
      (∫ x : ℝ, Real.tanh (β * Real.sqrt q * x + h) ^ 2 ∂(gaussianReal 0 1) = q) →
      β ^ 2 ≤ β₀ ^ 2 → ε ^ 2 = 1 → ExpTame U →
      (∀ j ≤ 2 * (2 * (2 * k)), ∀ x, |deriv^[j] U x| ≤ Cb j * Real.exp (cU * |x|)) →
      ∀ N : ℕ, 0 < N →
        ∃ (Upper : (FinPairs N → ℝ) → (Fin N → ℝ) → ℝ)
          (Bnd : (FinPairs N → ℝ) → ℝ),
          (∀ g y, (((∫ a, U ((fun i => (Real.sqrt N)⁻¹ *
              (((a i : ℤ) : ℝ) -
              ∫ b, ((b i : ℤ) : ℝ) ∂(Measure.count.tilted (skGibbsEnergy N β h g)))) ⬝ᵥ y)
            ∂(Measure.count.tilted (skGibbsEnergy N β h g))) -
            ∫ s, U (Real.sqrt (1 - q) * s) ∂(gaussianReal 0 1)) *
            Real.exp ((fun i => (Real.sqrt N)⁻¹ *
              (ε * β * ∫ b, ((b i : ℤ) : ℝ)
                ∂(Measure.count.tilted (skGibbsEnergy N β h g)))) ⬝ᵥ y)) ^ (2 * k) ≤ Upper g y) ∧
          (∀ g, Integrable (Upper g) (Measure.pi fun _ : Fin N => gaussianReal 0 1)) ∧
          (∀ g, ∫ y, Upper g y ∂(Measure.pi fun _ : Fin N => gaussianReal 0 1) ≤ Bnd g) ∧
          (Integrable Bnd (Measure.pi fun _ : FinPairs N => gaussianReal 0 1)) ∧
          (∫ g, Bnd g ∂(Measure.pi fun _ : FinPairs N => gaussianReal 0 1) ≤
            ((C₂ * K' + M) / 2) / (N : ℝ) ^ k) := by
  set K₀ : ℝ := 2 * Cb 0 * Real.exp (cU ^ 2 / 2) with hK₀def
  have hCb0 : 0 ≤ Cb 0 := hCnn 0 (Nat.zero_le _)
  obtain ⟨C, hC0, hC⟩ := exists_gibbs_fluctuation_pow_le (k := 2 * k) (by omega)
    (fun j => Cb j + K₀) cU
  obtain ⟨K', hK'0, hK'u⟩ := sk_overlap_moment_le_of_exp_unif β₀ hβ₀ (2 * k)
  set C₂ : ℝ := C with hC₂
  have hC₂0 : 0 ≤ C₂ := hC0
  set M : ℝ := Real.exp (8 * (k : ℝ) ^ 2 * β₀ ^ 2) with hM
  have hM0 : 0 < M := Real.exp_pos _
  refine ⟨C₂, M, K', hC₂0, hM0, hK'0, fun β h q ε U hfix hββ hε hU hbdU N hN => ?_⟩
  have hq := fixedPoint_mem_Icc hfix
  set v : ℝ := Real.sqrt (1 - q) with hvdef
  have hv : v ^ 2 = 1 - q := Real.sq_sqrt (by linarith [hq.2])
  set c₀ : ℝ := ∫ s, U (v * s) ∂(gaussianReal 0 1) with hc₀
  have hV : ExpTame (fun x => U x - c₀) := hU.sub_const c₀
  have hV0 : ∫ t, (fun x => U x - c₀) (v * t) ∂(gaussianReal 0 1) = 0 :=
    hU.integral_sub_const_mul_gaussianReal v
  have hc₀K : |c₀| ≤ K₀ := by
    rw [← Real.norm_eq_abs, hc₀]
    refine (norm_integral_comp_mul_gaussianReal_le (U := U) hCb0 hcU
      (fun x => by simpa using hbdU 0 (Nat.zero_le _) x) v).trans ?_
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by nlinarith [sq_nonneg cU, hq.1]))
      (by positivity)
  have hbdV := abs_iterate_deriv_sub_const_le hc₀K hbdU hcU
  have hK' := hK'u β h q hfix hββ
  have hNk : (0 : ℝ) < (N : ℝ) ^ k := by positivity
  set ξ : Fin N → (Fin N → ℤˣ) → ℝ := fun i a => ((a i : ℤ) : ℝ) with hξ
  have hξ_sq : ∀ i a, ξ i a ^ 2 = 1 := fun i a => Int.units_cast_sq (a i)
  set P : Measure (FinPairs N → ℝ) := Measure.pi fun _ : FinPairs N => gaussianReal 0 1 with hP
  set Q : Measure (Fin N → ℝ) := Measure.pi fun _ : Fin N => gaussianReal 0 1 with hQ
  set J : (FinPairs N → ℝ) → ℝ := fun g =>
    overlapMoment ξ (skGibbsEnergy N β h g) q (2 * k) with hJ
  have hJint : Integrable J P := by
    refine integrable_integral_pi_count_tilted_det (P := P) (R := Fin 2)
      (g := fun a g => skGibbsEnergy N β h g a)
      (fun a => (measurable_skGibbsEnergy N β h a).aemeasurable)
      (fun τ => ((N : ℝ)⁻¹ * ∑ i, ξ i (τ 0) * ξ i (τ 1) - q) ^ (2 * (2 * k)))
  have hJmom : ∫ g, J g ∂P ≤ K' / ((N : ℝ) ^ k) ^ 2 := by
    have h1 := hK' N hN
    have h2 : ((N : ℝ) ^ (2 * k)) = ((N : ℝ) ^ k) ^ 2 := by
      rw [← pow_mul]; congr 1; ring
    rwa [h2] at h1
  set Upper : (FinPairs N → ℝ) → (Fin N → ℝ) → ℝ := fun g y =>
    let f := skGibbsEnergy N β h g
    let μ := Measure.count.tilted f
    let m : Fin N → ℝ := fun i => ∫ b, ((b i : ℤ) : ℝ) ∂μ
    let A := (∫ a, U ((fun i => (Real.sqrt N)⁻¹ * (((a i : ℤ) : ℝ) - m i)) ⬝ᵥ y) ∂μ) - c₀
    let B := Real.exp ((fun i => (Real.sqrt N)⁻¹ * (ε * β * m i)) ⬝ᵥ y)
    ((N : ℝ) ^ k * A ^ (4 * k) + (N : ℝ) ^ (- (k : ℝ)) * B ^ (4 * k)) / 2 with hUpper
  set Bnd : (FinPairs N → ℝ) → ℝ := fun g =>
    (C₂ * (N : ℝ) ^ k * J g + (N : ℝ) ^ (- (k : ℝ)) * M) / 2 with hBnd
  have h_bound_int : Integrable Bnd P := by
    have h1 : Integrable (fun g => C₂ * (N : ℝ) ^ k * J g / 2) P :=
      (hJint.const_mul (C₂ * (N : ℝ) ^ k)).div_const 2
    have h2 : Integrable (fun _ : FinPairs N → ℝ => (N : ℝ) ^ (- (k : ℝ)) * M / 2) P :=
      integrable_const _
    have heq : Bnd = fun g => C₂ * (N : ℝ) ^ k * J g / 2 + (N : ℝ) ^ (- (k : ℝ)) * M / 2 := by
      ext g; ring
    rw [heq]
    exact h1.add h2
  have h_split_outer : ∫ g, Bnd g ∂P =
      (C₂ * (N : ℝ) ^ k * (∫ g, J g ∂P) + (N : ℝ) ^ (- (k : ℝ)) * M) / 2 := by
    have h1 : Integrable (fun g => C₂ * (N : ℝ) ^ k * J g / 2) P :=
      (hJint.const_mul (C₂ * (N : ℝ) ^ k)).div_const 2
    have h2 : Integrable (fun _ : FinPairs N → ℝ => (N : ℝ) ^ (- (k : ℝ)) * M / 2) P :=
      integrable_const _
    have heq : Bnd = fun g => C₂ * (N : ℝ) ^ k * J g / 2 + (N : ℝ) ^ (- (k : ℝ)) * M / 2 := by
      ext g; ring
    rw [heq, integral_add h1 h2]
    simp only [integral_div, integral_const_mul, integral_const, probReal_univ, one_smul]
    ring_nf
  have h_calc : (C₂ * (N : ℝ) ^ k * (∫ g, J g ∂P) + (N : ℝ) ^ (- (k : ℝ)) * M) / 2 ≤
      ((C₂ * K' + M) / 2) / (N : ℝ) ^ k := by
    have hJ_le : C₂ * (N : ℝ) ^ k * (∫ g, J g ∂P) ≤ C₂ * K' / (N : ℝ) ^ k := by
      have h1 : C₂ * (N : ℝ) ^ k * (∫ g, J g ∂P) ≤
          C₂ * (N : ℝ) ^ k * (K' / ((N : ℝ) ^ k) ^ 2) :=
        mul_le_mul_of_nonneg_left hJmom (by positivity)
      refine h1.trans (le_of_eq ?_)
      have hNk_ne : (N : ℝ) ^ k ≠ 0 := hNk.ne'
      field_simp
    have hM_le : (N : ℝ) ^ (- (k : ℝ)) * M = M / (N : ℝ) ^ k := by
      rw [Real.rpow_neg (by positivity), Real.rpow_natCast]
      ring
    rw [hM_le]
    calc (C₂ * (N : ℝ) ^ k * (∫ g, J g ∂P) + M / (N : ℝ) ^ k) / 2
      _ ≤ (C₂ * K' / (N : ℝ) ^ k + M / (N : ℝ) ^ k) / 2 := by gcongr
      _ = ((C₂ * K' + M) / 2) / (N : ℝ) ^ k := by ring
  have h_calc_final : ∫ g, Bnd g ∂P ≤ ((C₂ * K' + M) / 2) / (N : ℝ) ^ k := by
    rw [h_split_outer]
    exact h_calc
  refine ⟨Upper, Bnd, fun g y => ?_, fun g => ?_, fun g => ?_, h_bound_int, h_calc_final⟩
  · set f := skGibbsEnergy N β h g
    set μ := Measure.count.tilted f
    set m : Fin N → ℝ := fun i => ∫ b, ((b i : ℤ) : ℝ) ∂μ
    set A : (Fin N → ℝ) → ℝ := fun y =>
      (∫ a, U ((fun i => (Real.sqrt N)⁻¹ * (((a i : ℤ) : ℝ) - m i)) ⬝ᵥ y) ∂μ) - c₀
    set B : (Fin N → ℝ) → ℝ := fun y =>
      Real.exp ((fun i => (Real.sqrt N)⁻¹ * (ε * β * m i)) ⬝ᵥ y)
    rw [mul_pow]
    have h_amgm := mul_le_half_mul_add_inv_mul (t := (N : ℝ) ^ k) hNk
      (a := A y ^ (2 * k)) (b := B y ^ (2 * k))
    have hA4 : (A y ^ (2 * k)) ^ 2 = A y ^ (4 * k) := by rw [← pow_mul]; congr 1; ring
    have hB4 : (B y ^ (2 * k)) ^ 2 = B y ^ (4 * k) := by rw [← pow_mul]; congr 1; ring
    rw [hA4, hB4] at h_amgm
    have h_inv : ((N : ℝ) ^ k)⁻¹ = (N : ℝ) ^ (- (k : ℝ)) := by
      rw [Real.rpow_neg (by positivity), Real.rpow_natCast]
    rw [h_inv] at h_amgm
    exact h_amgm
  · set f := skGibbsEnergy N β h g
    set μ := Measure.count.tilted f with hμ
    set m : Fin N → ℝ := fun i => ∫ b, ((b i : ℤ) : ℝ) ∂μ
    set A : (Fin N → ℝ) → ℝ := fun y =>
      (∫ a, U ((fun i => (Real.sqrt N)⁻¹ * (((a i : ℤ) : ℝ) - m i)) ⬝ᵥ y) ∂μ) - c₀
    set B : (Fin N → ℝ) → ℝ := fun y =>
      Real.exp ((fun i => (Real.sqrt N)⁻¹ * (ε * β * m i)) ⬝ᵥ y)
    have hB_integrable : Integrable (fun y => B y ^ (4 * k)) Q := by
      simp only [B, pow_exp_dotProduct_ising]
      exact integrable_exp_const_mul_dotProduct_gaussianReal _ _
    have hrew : ∀ y : Fin N → ℝ, A y =
        ∫ a, (U ((fun i => (Real.sqrt N)⁻¹ * (((a i : ℤ) : ℝ) - m i)) ⬝ᵥ y) - c₀) ∂μ :=
      fun y => sub_integral_count_tilted_eq f _ c₀
    have hA_integrable : Integrable (fun y => A y ^ (4 * k)) Q := by
      simp_rw [hrew]
      exact integrable_integral_gibbs_pow N (4 * k) (by omega) hV f m
    have hg₁ : Integrable (fun y => (N : ℝ) ^ k * A y ^ (4 * k) / 2) Q :=
      (hA_integrable.const_mul ((N : ℝ) ^ k)).div_const 2
    have hg₂_div : Integrable (fun y => (N : ℝ) ^ (- (k : ℝ)) * B y ^ (4 * k) / 2) Q :=
      (hB_integrable.const_mul ((N : ℝ) ^ (- (k : ℝ)))).div_const 2
    have heq : (fun y => Upper g y) =
        (fun y => (N : ℝ) ^ k * A y ^ (4 * k) / 2 + (N : ℝ) ^ (- (k : ℝ)) * B y ^ (4 * k) / 2) := by
      ext y; ring
    change Integrable (fun y => Upper g y) Q
    rw [heq]
    exact hg₁.add hg₂_div
  · set f := skGibbsEnergy N β h g
    set μ := Measure.count.tilted f with hμ
    set m : Fin N → ℝ := fun i => ∫ b, ((b i : ℤ) : ℝ) ∂μ
    have hm_le : ∀ i, |m i| ≤ 1 := fun i => abs_integral_units_cast_le μ _
    set A : (Fin N → ℝ) → ℝ := fun y =>
      (∫ a, U ((fun i => (Real.sqrt N)⁻¹ * (((a i : ℤ) : ℝ) - m i)) ⬝ᵥ y) ∂μ) - c₀
    set B : (Fin N → ℝ) → ℝ := fun y =>
      Real.exp ((fun i => (Real.sqrt N)⁻¹ * (ε * β * m i)) ⬝ᵥ y)
    have hrew : ∀ y : Fin N → ℝ, A y =
        ∫ a, (U ((fun i => (Real.sqrt N)⁻¹ * (((a i : ℤ) : ℝ) - m i)) ⬝ᵥ y) - c₀) ∂μ :=
      fun y => sub_integral_count_tilted_eq f _ c₀
    have hA_int : ∫ y, A y ^ (4 * k) ∂Q ≤ C₂ * J g := by
      simp_rw [hrew]
      rw [show 4 * k = 2 * (2 * k) by ring]
      exact hC (fun x => U x - c₀) hV hbdV q v hq.1 hv hV0 N hN (Fin N → ℤˣ) ξ hξ_sq f
        (fun a i => (Real.sqrt N)⁻¹ * (ξ i a - ∫ b, ξ i b ∂(Measure.count.tilted f)))
        fun a j => rfl
    have hB_int : ∫ y, B y ^ (4 * k) ∂Q ≤ M := by
      have heq : (fun y => B y ^ (4 * k)) =
          fun y => Real.exp (4 * (k : ℝ) * (ε * β) * ((fun i => (Real.sqrt N)⁻¹ * m i) ⬝ᵥ y)) := by
        ext y
        simp only [B, pow_exp_dotProduct_ising]
        push_cast
        rfl
      rw [heq]
      have h_mom := integral_exp_sum_ising_moment_le (4 * (k : ℝ) * (ε * β)) m hm_le
      have h_pow : (4 * (k : ℝ) * (ε * β)) ^ 2 / 2 = 8 * (k : ℝ) ^ 2 * β ^ 2 := by
        calc (4 * (k : ℝ) * (ε * β)) ^ 2 / 2
          _ = (16 * (k : ℝ) ^ 2 * (ε ^ 2 * β ^ 2)) / 2 := by ring
          _ = (16 * (k : ℝ) ^ 2 * β ^ 2) / 2 := by rw [hε, one_mul]
          _ = 8 * (k : ℝ) ^ 2 * β ^ 2 := by ring
      rw [h_pow] at h_mom
      exact h_mom.trans (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hββ (by positivity)))
    have hB_integrable : Integrable (fun y => B y ^ (4 * k)) Q := by
      simp only [B, pow_exp_dotProduct_ising]
      exact integrable_exp_const_mul_dotProduct_gaussianReal _ _
    have hA_integrable : Integrable (fun y => A y ^ (4 * k)) Q := by
      simp_rw [hrew]
      exact integrable_integral_gibbs_pow N (4 * k) (by omega) hV f m
    have hg₁ : Integrable (fun y => (N : ℝ) ^ k * A y ^ (4 * k) / 2) Q :=
      (hA_integrable.const_mul ((N : ℝ) ^ k)).div_const 2
    have hg₂_div : Integrable (fun y => (N : ℝ) ^ (- (k : ℝ)) * B y ^ (4 * k) / 2) Q :=
      (hB_integrable.const_mul ((N : ℝ) ^ (- (k : ℝ)))).div_const 2
    have h_split_int : ∫ y, Upper g y ∂Q =
        ((N : ℝ) ^ k * (∫ y, A y ^ (4 * k) ∂Q) +
          (N : ℝ) ^ (- (k : ℝ)) * (∫ y, B y ^ (4 * k) ∂Q)) / 2 := by
      have heq : (fun y => Upper g y) =
          (fun y => (N : ℝ) ^ k * A y ^ (4 * k) / 2 +
            (N : ℝ) ^ (- (k : ℝ)) * B y ^ (4 * k) / 2) := by
        ext y; ring
      rw [heq, integral_add hg₁ hg₂_div]
      simp only [integral_div, integral_const_mul]
      ring_nf
    rw [h_split_int]
    refine div_le_div_of_nonneg_right (add_le_add ?_ ?_) (by norm_num)
    · calc (N : ℝ) ^ k * (∫ y, A y ^ (4 * k) ∂Q) ≤ (N : ℝ) ^ k * (C₂ * J g) :=
           mul_le_mul_of_nonneg_left hA_int (by positivity)
        _ = C₂ * (N : ℝ) ^ k * J g := by ring
    · exact mul_le_mul_of_nonneg_left hB_int (by positivity)

/-- **The general Gaussian fluctuation principle with multiplier
(generalizes (1.206) and (1.207)).** -/
theorem sk_gaussian_fluctuation_mul_exp (β₀ : ℝ) (hβ₀ : 4 * β₀ ^ 2 < 1) {k : ℕ} (hk : 1 ≤ k)
    (Cb : ℕ → ℝ) (cU : ℝ) (hCnn : ∀ j ≤ 2 * (2 * (2 * k)), 0 ≤ Cb j) (hcU : 0 ≤ cU) :
    ∃ K : ℝ, 0 < K ∧ ∀ (β h q ε : ℝ) (U : ℝ → ℝ),
      (∫ x : ℝ, Real.tanh (β * Real.sqrt q * x + h) ^ 2 ∂(gaussianReal 0 1) = q) →
      β ^ 2 ≤ β₀ ^ 2 → ε ^ 2 = 1 → ExpTame U →
      (∀ j ≤ 2 * (2 * (2 * k)), ∀ x, |deriv^[j] U x| ≤ Cb j * Real.exp (cU * |x|)) →
      ∀ N : ℕ, 0 < N →
      ∫ g : FinPairs N → ℝ, ∫ y : Fin N → ℝ,
        (((∫ a, U ((fun i => (Real.sqrt N)⁻¹ *
              (((a i : ℤ) : ℝ) -
              ∫ b, ((b i : ℤ) : ℝ) ∂(Measure.count.tilted (skGibbsEnergy N β h g)))) ⬝ᵥ y)
            ∂(Measure.count.tilted (skGibbsEnergy N β h g))) -
          ∫ s, U (Real.sqrt (1 - q) * s) ∂(gaussianReal 0 1)) *
          Real.exp ((fun i => (Real.sqrt N)⁻¹ *
            (ε * β * ∫ b, ((b i : ℤ) : ℝ)
              ∂(Measure.count.tilted (skGibbsEnergy N β h g)))) ⬝ᵥ y)) ^ (2 * k)
        ∂(Measure.pi fun _ : Fin N => gaussianReal 0 1)
      ∂(Measure.pi fun _ : FinPairs N => gaussianReal 0 1) ≤ K / (N : ℝ) ^ k := by
  obtain ⟨C₂, M, K', hC₂, hM, hK', h_bound⟩ :=
    sk_gaussian_fluctuation_upper_bound β₀ hβ₀ hk Cb cU hCnn hcU
  refine ⟨(C₂ * K' + M) / 2 + 1, by positivity,
    fun β h q ε U hfix hββ hε hU hbdU N hN => ?_⟩
  obtain ⟨Upper, Bnd, h_le, h_int_inner, h_upper_bnd, h_bnd_int, h_bnd_le⟩ :=
    h_bound β h q ε U hfix hββ hε hU hbdU N hN
  refine (double_integral_le_of_dominated _ _ h_le
    (fun g y => Even.pow_nonneg ⟨k, by ring⟩ _) h_int_inner h_upper_bnd h_bnd_int h_bnd_le).trans ?_
  gcongr
  linarith

/-- **Talagrand Corollary 1.7.13, Eq. (1.206): Exponential observable.** -/
theorem sk_gaussian_fluctuation_exp (β₀ : ℝ) (hβ₀ : 0 ≤ β₀) (hβ₀' : 4 * β₀ ^ 2 < 1) {k : ℕ}
    (hk : 1 ≤ k) :
    ∃ K : ℝ, 0 < K ∧ ∀ (β h q ε : ℝ),
      (∫ x : ℝ, Real.tanh (β * Real.sqrt q * x + h) ^ 2 ∂(gaussianReal 0 1) = q) →
      |β| ≤ β₀ → ε ^ 2 = 1 → ∀ N : ℕ, 0 < N →
      ∫ g : FinPairs N → ℝ, ∫ y : Fin N → ℝ,
        ((∫ a, Real.exp ((fun i => (Real.sqrt N)⁻¹ * (ε * β * ((a i : ℤ) : ℝ))) ⬝ᵥ y)
            ∂(Measure.count.tilted (skGibbsEnergy N β h g))) -
          Real.exp (β ^ 2 * (1 - q) / 2) *
            Real.exp ((fun i => (Real.sqrt N)⁻¹ *
              (ε * β * ∫ b, ((b i : ℤ) : ℝ)
                ∂(Measure.count.tilted (skGibbsEnergy N β h g)))) ⬝ᵥ y)) ^ (2 * k)
          ∂(Measure.pi fun _ : Fin N => gaussianReal 0 1)
        ∂(Measure.pi fun _ : FinPairs N => gaussianReal 0 1) ≤ K / (N : ℝ) ^ k := by
  obtain ⟨K, hK0, hK⟩ := sk_gaussian_fluctuation_mul_exp β₀ hβ₀' hk (fun j => β₀ ^ j) β₀
    (fun j _ => pow_nonneg hβ₀ j) hβ₀
  refine ⟨K, hK0, fun β h q ε hfix hβabs hε N hN => ?_⟩
  have hββ : β ^ 2 ≤ β₀ ^ 2 := by
    rw [← sq_abs β]; exact pow_le_pow_left₀ (abs_nonneg _) hβabs 2
  have hε1 : |ε| = 1 := (pow_eq_one_iff_of_nonneg (abs_nonneg ε) two_ne_zero).1 (by rw [sq_abs, hε])
  have hU : ExpTame (fun x => Real.exp (ε * β * x)) := expTame_exp (ε * β)
  have hbd : ∀ j ≤ 2 * (2 * (2 * k)), ∀ x,
      |deriv^[j] (fun x => Real.exp (ε * β * x)) x| ≤ β₀ ^ j * Real.exp (β₀ * |x|) :=
    fun j _ x => abs_iterate_deriv_exp_le (by rw [abs_mul, hε1, one_mul]; exact hβabs) j x
  have h_bound := hK β h q ε _ hfix hββ hε hU hbd N hN
  simp only [fluctuation_exp_mul_exp_eq N hε (fixedPoint_mem_Icc hfix).2] at h_bound
  simpa only [dotProduct_ising_mul_left] using h_bound

/-- **Talagrand Corollary 1.7.13, Eq. (1.207): Derivative/id-mul-exp observable.** -/
theorem sk_gaussian_fluctuation_id_mul_exp (β₀ : ℝ) (hβ₀ : 0 ≤ β₀) (hβ₀' : 4 * β₀ ^ 2 < 1)
    {k : ℕ} (hk : 1 ≤ k) :
    ∃ K : ℝ, 0 < K ∧ ∀ (β h q ε : ℝ),
      (∫ x : ℝ, Real.tanh (β * Real.sqrt q * x + h) ^ 2 ∂(gaussianReal 0 1) = q) →
      |β| ≤ β₀ → ε ^ 2 = 1 → ∀ N : ℕ, 0 < N →
      ∫ g : FinPairs N → ℝ, ∫ y : Fin N → ℝ,
        ((∫ a, ((fun i => (Real.sqrt N)⁻¹ *
              (((a i : ℤ) : ℝ) -
              ∫ b, ((b i : ℤ) : ℝ) ∂(Measure.count.tilted (skGibbsEnergy N β h g)))) ⬝ᵥ y) *
            Real.exp ((fun i => (Real.sqrt N)⁻¹ * (ε * β * ((a i : ℤ) : ℝ))) ⬝ᵥ y)
            ∂(Measure.count.tilted (skGibbsEnergy N β h g))) -
          ε * β * (1 - q) * Real.exp (β ^ 2 * (1 - q) / 2) *
            Real.exp ((fun i => (Real.sqrt N)⁻¹ *
              (ε * β * ∫ b, ((b i : ℤ) : ℝ)
                ∂(Measure.count.tilted (skGibbsEnergy N β h g)))) ⬝ᵥ y)) ^ (2 * k)
          ∂(Measure.pi fun _ : Fin N => gaussianReal 0 1)
        ∂(Measure.pi fun _ : FinPairs N => gaussianReal 0 1) ≤ K / (N : ℝ) ^ k := by
  obtain ⟨K, hK0, hK⟩ := sk_gaussian_fluctuation_mul_exp β₀ hβ₀' hk
    (fun j => 2 * ((j : ℝ) * β₀ ^ (j - 1) + β₀ ^ j)) (β₀ + 1) (fun j _ => by positivity)
    (by positivity)
  refine ⟨K, hK0, fun β h q ε hfix hβabs hε N hN => ?_⟩
  have hββ : β ^ 2 ≤ β₀ ^ 2 := by
    rw [← sq_abs β]; exact pow_le_pow_left₀ (abs_nonneg _) hβabs 2
  have hε1 : |ε| = 1 := (pow_eq_one_iff_of_nonneg (abs_nonneg ε) two_ne_zero).1 (by rw [sq_abs, hε])
  have hU : ExpTame (fun x => x * Real.exp (ε * β * x)) := expTame_id_mul_exp (ε * β)
  have hbd : ∀ j ≤ 2 * (2 * (2 * k)), ∀ x,
      |deriv^[j] (fun x => x * Real.exp (ε * β * x)) x| ≤
        2 * ((j : ℝ) * β₀ ^ (j - 1) + β₀ ^ j) * Real.exp ((β₀ + 1) * |x|) :=
    fun j _ x => abs_iterate_deriv_id_mul_exp_le (by rw [abs_mul, hε1, one_mul]; exact hβabs) j x
  have h_bound := hK β h q ε _ hfix hββ hε hU hbd N hN
  simp only [fluctuation_id_mul_exp_mul_exp_eq N hε (fixedPoint_mem_Icc hfix).2] at h_bound
  simpa only [dotProduct_ising_mul_left] using h_bound

lemma abs_beta_one_sub_q_le {β q : ℝ} (hβ : 4 * β ^ 2 < 1) (hq : q ∈ Set.Icc (0 : ℝ) 1) :
    |β * (1 - q)| ≤ 1 := by
  have h1 : 0 ≤ 1 - q := by linarith [hq.2]
  have h2 : 1 - q ≤ 1 := by linarith [hq.1]
  have h4 : |β| ≤ 1 := by
    have hsq : β ^ 2 < (1 : ℝ) ^ 2 := by linarith [hβ]
    have h_lt : |β| < |(1 : ℝ)| := sq_lt_sq.mp hsq
    rw [abs_one] at h_lt
    exact h_lt.le
  calc |β * (1 - q)| = |β| * (1 - q) := by rw [abs_mul, abs_of_nonneg h1]
    _ ≤ 1 * 1 := mul_le_mul h4 h2 h1 zero_le_one
    _ = 1 := by norm_num

/-- **Talagrand Corollary 1.7.15, Eq. (1.209): Cavity field tanh approximation.** -/
theorem sk_cavity_field_tanh_approx (β₀ : ℝ) (hβ₀ : 0 ≤ β₀) (hβ₀' : 4 * β₀ ^ 2 < 1) (h : ℝ)
    {k : ℕ} (hk : 1 ≤ k) :
    ∃ K : ℝ, 0 < K ∧ ∀ (β q : ℝ),
      (∫ x : ℝ, Real.tanh (β * Real.sqrt q * x + h) ^ 2 ∂(gaussianReal 0 1) = q) →
      |β| ≤ β₀ → ∀ N : ℕ, 0 < N →
      ∫ g : FinPairs N → ℝ, ∫ y : Fin N → ℝ,
        (((∫ a, Real.sinh (((fun i => (Real.sqrt N)⁻¹ * (β * ((a i : ℤ) : ℝ))) ⬝ᵥ y) + h)
            ∂(Measure.count.tilted (skGibbsEnergy N β h g))) /
          (∫ a, Real.cosh (((fun i => (Real.sqrt N)⁻¹ * (β * ((a i : ℤ) : ℝ))) ⬝ᵥ y) + h)
            ∂(Measure.count.tilted (skGibbsEnergy N β h g)))) -
          Real.tanh (((fun i => (Real.sqrt N)⁻¹ *
            (β *
            ∫ b, ((b i : ℤ) : ℝ)
                ∂(Measure.count.tilted (skGibbsEnergy N β h g)))) ⬝ᵥ y) + h)) ^ (2 * k)
        ∂(Measure.pi fun _ : Fin N => gaussianReal 0 1)
      ∂(Measure.pi fun _ : FinPairs N => gaussianReal 0 1) ≤ K / (N : ℝ) ^ k := by
  obtain ⟨C₂, M, K', hC₂, hM, hK', h_bound⟩ :=
    sk_gaussian_fluctuation_upper_bound β₀ hβ₀' hk (fun j => β₀ ^ j) β₀
      (fun j _ => pow_nonneg hβ₀ j) hβ₀
  have hcosh := Real.cosh_pos h
  refine ⟨(2 * Real.cosh h) ^ (2 * k) * (Fintype.card ℤˣ : ℝ) ^ (2 * k - 1) *
    ∑ _s : ℤˣ, (C₂ * K' + M) / 2, mul_pos (by positivity)
      (Finset.sum_pos (fun _ _ => by positivity) Finset.univ_nonempty),
    fun β q hfix hβabs N hN => ?_⟩
  have hbd (s : ℤˣ) : ∀ j ≤ 2 * (2 * (2 * k)), ∀ x,
      |deriv^[j] (fun x => Real.exp ((s : ℝ) * β * x)) x| ≤ β₀ ^ j * Real.exp (β₀ * |x|) :=
    fun j _ x => abs_iterate_deriv_exp_le
      (by rw [abs_mul, abs_unit_intCast, one_mul]; exact hβabs) j x
  choose Upper Bnd h_le h_int h_upper h_bnd h_bnd_le using fun s : ℤˣ =>
    h_bound β h q s _ hfix (sq_le_sq' (neg_le_of_abs_le hβabs) (le_of_abs_le hβabs))
      (Int.units_cast_sq s) (expTame_exp ((s : ℝ) * β)) (hbd s) N hN
  refine (double_integral_pow_two_mul_le_of_abs_le_sum _ _
    (mul_pos two_pos hcosh).le (by omega) (fun g y => ?_) h_le h_int h_upper h_bnd
    h_bnd_le).trans_eq ?_
  · simp only [fluctuation_exp_mul_exp_eq N (Int.units_cast_sq _) (fixedPoint_mem_Icc hfix).2,
      sum_units_int, Units.val_one, Units.val_neg, Int.cast_one, Int.cast_neg, one_mul, neg_mul]
    exact abs_integral_sinh_div_integral_cosh_sub_tanh_le
      (Measure.count.tilted (skGibbsEnergy N β h g)) .of_finite .of_finite _ _ h
  · simp only [Finset.sum_const, nsmul_eq_mul]
    ring

/-- **Talagrand Corollary 1.7.15, Eq. (1.210): Cavity field reaction term approximation.** -/
theorem sk_cavity_field_reaction_approx (β₀ : ℝ) (hβ₀ : 0 ≤ β₀) (hβ₀' : 4 * β₀ ^ 2 < 1)
    (h : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    ∃ K : ℝ, 0 < K ∧ ∀ (β q : ℝ),
      (∫ x : ℝ, Real.tanh (β * Real.sqrt q * x + h) ^ 2 ∂(gaussianReal 0 1) = q) →
      |β| ≤ β₀ → ∀ N : ℕ, 0 < N →
      ∫ g : FinPairs N → ℝ, ∫ y : Fin N → ℝ,
        (((∫ a, ((fun i => (Real.sqrt N)⁻¹ *
              (((a i : ℤ) : ℝ) -
              ∫ b, ((b i : ℤ) : ℝ) ∂(Measure.count.tilted (skGibbsEnergy N β h g)))) ⬝ᵥ y) *
            Real.cosh (((fun i => (Real.sqrt N)⁻¹ * (β * ((a i : ℤ) : ℝ))) ⬝ᵥ y) + h)
            ∂(Measure.count.tilted (skGibbsEnergy N β h g))) /
          (∫ a, Real.cosh (((fun i => (Real.sqrt N)⁻¹ * (β * ((a i : ℤ) : ℝ))) ⬝ᵥ y) + h)
            ∂(Measure.count.tilted (skGibbsEnergy N β h g)))) -
          β * (1 - q) *
            ((∫ a, Real.sinh (((fun i => (Real.sqrt N)⁻¹ * (β * ((a i : ℤ) : ℝ))) ⬝ᵥ y) + h)
                ∂(Measure.count.tilted (skGibbsEnergy N β h g))) /
              (∫ a, Real.cosh (((fun i => (Real.sqrt N)⁻¹ * (β * ((a i : ℤ) : ℝ))) ⬝ᵥ y) + h)
                ∂(Measure.count.tilted (skGibbsEnergy N β h g))))) ^ (2 * k)
        ∂(Measure.pi fun _ : Fin N => gaussianReal 0 1)
      ∂(Measure.pi fun _ : FinPairs N => gaussianReal 0 1) ≤ K / (N : ℝ) ^ k := by
  obtain ⟨C₂, M, K', hC₂, hM, hK', h_bound⟩ :=
    sk_gaussian_fluctuation_upper_bound β₀ hβ₀' hk
      (fun j => β₀ ^ j + 2 * ((j : ℝ) * β₀ ^ (j - 1) + β₀ ^ j)) (β₀ + 1)
      (fun j _ => by positivity) (by positivity)
  have hcosh := Real.cosh_pos h
  refine ⟨Real.cosh h ^ (2 * k) * (Fintype.card (ℤˣ ⊕ ℤˣ) : ℝ) ^ (2 * k - 1) *
    ∑ _s : ℤˣ ⊕ ℤˣ, (C₂ * K' + M) / 2, by positivity, fun β q hfix hβabs N hN => ?_⟩
  have hsβ (s : ℤˣ) : |(s : ℝ) * β| ≤ β₀ := by
    rw [abs_mul, abs_unit_intCast, one_mul]; exact hβabs
  set U : ℤˣ ⊕ ℤˣ → ℝ → ℝ := Sum.elim (fun s x => Real.exp ((s : ℝ) * β * x))
    fun s x => x * Real.exp ((s : ℝ) * β * x) with hUdef
  have hU (i : ℤˣ ⊕ ℤˣ) : ExpTame (U i) := by
    rcases i with s | s
    exacts [expTame_exp _, expTame_id_mul_exp _]
  have hbd (i : ℤˣ ⊕ ℤˣ) : ∀ j ≤ 2 * (2 * (2 * k)), ∀ x, |deriv^[j] (U i) x| ≤
      (β₀ ^ j + 2 * ((j : ℝ) * β₀ ^ (j - 1) + β₀ ^ j)) * Real.exp ((β₀ + 1) * |x|) := by
    intro j _ x
    rcases i with s | s
    · refine (abs_iterate_deriv_exp_le (hsβ s) j x).trans (mul_le_mul
        (le_add_of_nonneg_right (by positivity)) (Real.exp_le_exp.2 ?_) (by positivity)
        (by positivity))
      exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg x)
    · exact (abs_iterate_deriv_id_mul_exp_le (hsβ s) j x).trans (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_left (by positivity)) (by positivity))
  choose Upper Bnd h_le h_int h_upper h_bnd h_bnd_le using fun i : ℤˣ ⊕ ℤˣ =>
    h_bound β h q ((Sum.elim id id i : ℤˣ) : ℝ) (U i) hfix
      (sq_le_sq' (neg_le_of_abs_le hβabs) (le_of_abs_le hβabs)) (Int.units_cast_sq _) (hU i)
      (hbd i) N hN
  have hq := fixedPoint_mem_Icc hfix
  have hβ : 4 * β ^ 2 < 1 := by
    linarith [sq_le_sq' (neg_le_of_abs_le hβabs) (le_of_abs_le hβabs)]
  refine (double_integral_pow_two_mul_le_of_abs_le_sum _ _ hcosh.le (by omega)
    (fun g y => ?_) h_le h_int h_upper h_bnd h_bnd_le).trans_eq ?_
  · simp only [Fintype.sum_sum_type, hUdef, Sum.elim_inl, Sum.elim_inr, id,
      fluctuation_exp_mul_exp_eq N (Int.units_cast_sq _) hq.2,
      fluctuation_id_mul_exp_mul_exp_eq N (Int.units_cast_sq _) hq.2,
      sum_units_int, Units.val_one, Units.val_neg, Int.cast_one, Int.cast_neg, one_mul, neg_mul,
      sub_neg_eq_add]
    exact abs_integral_mul_cosh_div_integral_cosh_sub_le
      (Measure.count.tilted (skGibbsEnergy N β h g)) .of_finite .of_finite .of_finite .of_finite
      (abs_beta_one_sub_q_le hβ hq) _ _ h
  · simp only [Finset.sum_const, nsmul_eq_mul]
    ring

/-- Algebra behind the book form of (1.210): subtracting `c ∑ y_i m_i` turns `S_i / D` into
`(S_i - m_i D) / D`. -/
theorem reaction_form_alg {N : ℕ} (c b D sh : ℝ) (S m y : Fin N → ℝ) (hD : D ≠ 0) :
    c * ∑ i, y i * (S i / D) - b * (sh / D) - c * ∑ i, y i * m i =
      (c * ∑ i, y i * (S i - m i * D)) / D - b * (sh / D) := by
  have h1 : ∀ i, y i * (S i / D) - y i * m i = y i * (S i - m i * D) / D := fun i => by
    field_simp
  have h2 : ∑ i, y i * (S i / D) - ∑ i, y i * m i = ∑ i, y i * (S i - m i * D) / D := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ => h1 i
  rw [mul_div_assoc, Finset.sum_div, ← h2]; ring

/-- **Gibbs covariance of a linear statistic.**  For a finite measure `μ` the `μ`-mean of
`((c (ξ_i - ⟨ξ_i⟩))_i ⬝ᵥ y) · w` is `c ∑ y_i (⟨ξ_i w⟩ - ⟨ξ_i⟩⟨w⟩)`. -/
theorem integral_dotProduct_centered_mul {α : Type*} [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {N : ℕ} (μ : Measure α) [IsFiniteMeasure μ]
    (ξ : Fin N → α → ℝ) (c : ℝ) (y : Fin N → ℝ) (w : α → ℝ) :
    ∫ a, ((fun i => c * (ξ i a - ∫ b, ξ i b ∂μ)) ⬝ᵥ y) * w a ∂μ =
      c * ∑ i, y i * (∫ a, ξ i a * w a ∂μ - (∫ b, ξ i b ∂μ) * ∫ a, w a ∂μ) := by
  have h1 : ∀ a, ((fun i => c * (ξ i a - ∫ b, ξ i b ∂μ)) ⬝ᵥ y) * w a =
      ∑ i, c * y i * (ξ i a * w a - (∫ b, ξ i b ∂μ) * w a) := fun a => by
    simp only [dotProduct, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  simp_rw [h1]
  rw [integral_finsetSum _ fun i _ => Integrable.of_finite, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_const_mul, integral_sub Integrable.of_finite Integrable.of_finite,
    integral_const_mul]
  ring

/-- **Talagrand (1.210), book form.**  The cavity reaction bound with the centred field written
as `N^{-1/2} ∑ y_i (⟨σ_i cosh L⟩ / ⟨cosh L⟩ - ⟨σ_i⟩)`; it is
`sk_cavity_field_reaction_approx` after expanding the Gibbs covariance. -/
theorem sk_cavity_field_reaction_approx_cosh_ratios (β₀ : ℝ) (hβ₀ : 0 ≤ β₀) (hβ₀' : 4 * β₀ ^ 2 < 1)
    (h : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    ∃ K : ℝ, 0 < K ∧ ∀ (β q : ℝ),
      (∫ x : ℝ, Real.tanh (β * Real.sqrt q * x + h) ^ 2 ∂(gaussianReal 0 1) = q) →
      |β| ≤ β₀ → ∀ N : ℕ, 0 < N →
      ∫ g : FinPairs N → ℝ, ∫ y : Fin N → ℝ,
        ((Real.sqrt N)⁻¹ * ∑ i : Fin N, y i *
            ((∫ a, ((a i : ℤ) : ℝ) *
                Real.cosh (((fun i => (Real.sqrt N)⁻¹ * (β * ((a i : ℤ) : ℝ))) ⬝ᵥ y) + h)
                ∂(Measure.count.tilted (skGibbsEnergy N β h g))) /
              (∫ a, Real.cosh (((fun i => (Real.sqrt N)⁻¹ * (β * ((a i : ℤ) : ℝ))) ⬝ᵥ y) + h)
                ∂(Measure.count.tilted (skGibbsEnergy N β h g)))) -
          β * (1 - q) *
            ((∫ a, Real.sinh (((fun i => (Real.sqrt N)⁻¹ * (β * ((a i : ℤ) : ℝ))) ⬝ᵥ y) + h)
                ∂(Measure.count.tilted (skGibbsEnergy N β h g))) /
              (∫ a, Real.cosh (((fun i => (Real.sqrt N)⁻¹ * (β * ((a i : ℤ) : ℝ))) ⬝ᵥ y) + h)
                ∂(Measure.count.tilted (skGibbsEnergy N β h g)))) -
          (Real.sqrt N)⁻¹ * ∑ i : Fin N, y i *
            ∫ b, ((b i : ℤ) : ℝ) ∂(Measure.count.tilted (skGibbsEnergy N β h g))) ^ (2 * k)
        ∂(Measure.pi fun _ : Fin N => gaussianReal 0 1)
      ∂(Measure.pi fun _ : FinPairs N => gaussianReal 0 1) ≤ K / (N : ℝ) ^ k := by
  obtain ⟨K, hK0, hK⟩ := sk_cavity_field_reaction_approx β₀ hβ₀ hβ₀' h hk
  refine ⟨K, hK0, fun β q hq hβ N hN => (le_of_eq ?_).trans (hK β q hq hβ N hN)⟩
  refine integral_congr_ae (ae_of_all _ fun g => integral_congr_ae (ae_of_all _ fun y => ?_))
  have hD : 1 ≤ ∫ a, Real.cosh (((fun i => (Real.sqrt N)⁻¹ * (β * ((a i : ℤ) : ℝ))) ⬝ᵥ y) + h)
      ∂(Measure.count.tilted (skGibbsEnergy N β h g)) := one_le_integral_cosh _ _
  have key := integral_dotProduct_centered_mul (Measure.count.tilted (skGibbsEnergy N β h g))
    (fun (i : Fin N) (a : Fin N → ℤˣ) => ((a i : ℤ) : ℝ)) (Real.sqrt N)⁻¹ y
    (fun a => Real.cosh (((fun i => (Real.sqrt N)⁻¹ * (β * ((a i : ℤ) : ℝ))) ⬝ᵥ y) + h))
  beta_reduce at key
  beta_reduce
  rw [key]
  congr 1
  exact reaction_form_alg _ _ _ _ (fun i => ∫ a, ((a i : ℤ) : ℝ) *
      Real.cosh (((fun i => (Real.sqrt N)⁻¹ * (β * ((a i : ℤ) : ℝ))) ⬝ᵥ y) + h)
      ∂(Measure.count.tilted (skGibbsEnergy N β h g)))
    (fun i => ∫ b, ((b i : ℤ) : ℝ) ∂(Measure.count.tilted (skGibbsEnergy N β h g))) y
    (ne_of_gt (lt_of_lt_of_le one_pos hD))

end
end SpinGlasses
