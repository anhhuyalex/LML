/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Embedding
import LeanMachineLearning.ForMathlib.Probability.Gibbs.NestedReplicaPair
import LeanMachineLearning.SpinGlasses.Talagrand.CavityMethod.SKCavityGaussian
import LeanMachineLearning.SpinGlasses.Talagrand.CavityMethod.SKCavityInterpolation
import LeanMachineLearning.SpinGlasses.Talagrand.CavityMethod.SKCavityCoshEstimate
import LeanMachineLearning.SpinGlasses.Talagrand.CavityMethod.SKCavityFreeEnergy
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Iterated.IteratedBound
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.FiniteTilted
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Units
public import LeanMachineLearning.SpinGlasses.Talagrand.SKModel.FinPairs
public import Mathlib.MeasureTheory.Measure.Tilted
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.FiniteHyperbolic
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Pi.FiniteProduct
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.GaussianGram
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.StandardVector.GaussianPiExp
import LeanMachineLearning.ForMathlib.Probability.Gibbs.FiniteGibbsMeasure

/-!
# The last cavity step of the pair-perturbation estimate (Talagrand Eq. 1.182)

At the coupled endpoint the `(N+1)`-spin system at coefficient `β / √N` has the first `N` spins
distributed as an `N`-spin SK system perturbed by the cavity factor `cosh`; averaging the
cavity couplings bounds its overlap average by `cosh(2h) exp(2β²)` times the `N`-spin one.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset
open scoped BigOperators Real Matrix

namespace SpinGlasses

/-- **Two-replica cavity identity on the last spin of `Fin (N+1) → ℤˣ`.**  For an observable
of the first `N` coordinates of two replicas, summing out the last spins gives the
`N`-spin two-replica average weighted by `cosh (L ρ) cosh (L ρ') / ⟨cosh L⟩²`. -/
theorem integral_prod_count_tilted_fin_snoc_cavity_units (N : ℕ)
    (A L : (Fin N → ℤˣ) → ℝ) (g : (Fin N → ℤˣ) → (Fin N → ℤˣ) → ℝ) :
    ∫ p : (Fin (N + 1) → ℤˣ) × (Fin (N + 1) → ℤˣ),
        g (fun i => p.1 i.castSucc) (fun i => p.2 i.castSucc)
      ∂((Measure.count.tilted fun σ : Fin (N + 1) → ℤˣ =>
          A (fun i => σ i.castSucc) + (σ (Fin.last N) : ℝ) * L (fun i => σ i.castSucc)).prod
        (Measure.count.tilted fun σ : Fin (N + 1) → ℤˣ =>
          A (fun i => σ i.castSucc) + (σ (Fin.last N) : ℝ) * L (fun i => σ i.castSucc))) =
      (∫ p : (Fin N → ℤˣ) × (Fin N → ℤˣ),
          g p.1 p.2 * Real.cosh (L p.1) * Real.cosh (L p.2)
        ∂((Measure.count.tilted A).prod (Measure.count.tilted A))) /
        (∫ ρ, Real.cosh (L ρ) ∂Measure.count.tilted A) ^ 2 := by
  let e : ((Fin N → ℤˣ) × ℤˣ) ≃ (Fin (N + 1) → ℤˣ) :=
    (MeasurableEquiv.finSuccProd ℤˣ N).symm.toEquiv
  rw [integral_prod_count_tilted_equiv e _ (fun σ τ =>
    g (fun i => σ i.castSucc) (fun i => τ i.castSucc))]
  simp only [e, MeasurableEquiv.coe_toEquiv, MeasurableEquiv.finSuccProd_symm_apply,
    Fin.snoc_castSucc, Fin.snoc_last]
  exact integral_prod_count_tilted_units A L g

/-- The cavity average of a nonnegative observable is dominated by the `cosh`-weighted
`N`-spin average, since `⟨cosh L⟩ ≥ 1`. -/
theorem integral_prod_count_tilted_fin_snoc_cavity_units_le (N : ℕ)
    (A L : (Fin N → ℤˣ) → ℝ) (g : (Fin N → ℤˣ) → (Fin N → ℤˣ) → ℝ) (hg : ∀ a b, 0 ≤ g a b) :
    ∫ p : (Fin (N + 1) → ℤˣ) × (Fin (N + 1) → ℤˣ),
        g (fun i => p.1 i.castSucc) (fun i => p.2 i.castSucc)
      ∂((Measure.count.tilted fun σ : Fin (N + 1) → ℤˣ =>
          A (fun i => σ i.castSucc) + (σ (Fin.last N) : ℝ) * L (fun i => σ i.castSucc)).prod
        (Measure.count.tilted fun σ : Fin (N + 1) → ℤˣ =>
          A (fun i => σ i.castSucc) + (σ (Fin.last N) : ℝ) * L (fun i => σ i.castSucc))) ≤
      ∫ p : (Fin N → ℤˣ) × (Fin N → ℤˣ),
          g p.1 p.2 * Real.cosh (L p.1) * Real.cosh (L p.2)
        ∂((Measure.count.tilted A).prod (Measure.count.tilted A)) := by
  rw [integral_prod_count_tilted_fin_snoc_cavity_units]
  have hnum : 0 ≤ ∫ p : (Fin N → ℤˣ) × (Fin N → ℤˣ),
      g p.1 p.2 * Real.cosh (L p.1) * Real.cosh (L p.2)
      ∂((Measure.count.tilted A).prod (Measure.count.tilted A)) :=
    integral_nonneg fun p => by
      have := Real.cosh_pos (L p.1); have := Real.cosh_pos (L p.2); have := hg p.1 p.2
      positivity
  have hcosh : 1 ≤ ∫ a, Real.cosh (L a) ∂Measure.count.tilted A := one_le_integral_cosh _ L
  exact div_le_self hnum (by nlinarith)

/-- Product formula for the two cavity `cosh` factors as a sum of two Gaussian `cosh` forms. -/
theorem cosh_mul_cosh_sk_cavity_eq (N : ℕ) (β h : ℝ) (σ τ : Fin N → ℤˣ) (w : Fin N → ℝ) :
    Real.cosh ((Real.sqrt (N : ℝ))⁻¹ * β * ∑ i : Fin N, w i * (σ i : ℝ) + h) *
        Real.cosh ((Real.sqrt (N : ℝ))⁻¹ * β * ∑ i : Fin N, w i * (τ i : ℝ) + h) =
      (Real.cosh (∑ i : Fin N, ((Real.sqrt (N : ℝ))⁻¹ * β * ((σ i : ℝ) + 1 * (τ i : ℝ))) * w i +
          2 * h) +
        Real.cosh (∑ i : Fin N, ((Real.sqrt (N : ℝ))⁻¹ * β * ((σ i : ℝ) + (-1) * (τ i : ℝ))) *
          w i + 0)) / 2 := by
  rw [cosh_mul_cosh_sum_mul_eq ((Real.sqrt (N : ℝ))⁻¹ * β) h (fun i => (σ i : ℝ))
    (fun i => (τ i : ℝ)) w]
  simp only [one_mul, neg_mul, ← sub_eq_add_neg]

/-- The two cavity `cosh` factors are Gaussian-integrable. -/
theorem integrable_cosh_mul_cosh_sk_cavity (N : ℕ) (β h : ℝ) (σ τ : Fin N → ℤˣ) :
    Integrable (fun w : Fin N → ℝ =>
        Real.cosh ((Real.sqrt (N : ℝ))⁻¹ * β * ∑ i : Fin N, w i * (σ i : ℝ) + h) *
        Real.cosh ((Real.sqrt (N : ℝ))⁻¹ * β * ∑ i : Fin N, w i * (τ i : ℝ) + h))
      (Measure.pi fun _ : Fin N => gaussianReal 0 1) :=
  integrable_cosh_mul_cosh_sum_mul_gaussianReal ((Real.sqrt (N : ℝ))⁻¹ * β) h
    (fun i => (σ i : ℝ)) fun i => (τ i : ℝ)

/-- Gaussian `cosh` product moment: `𝔼 cosh(x_σ + h) cosh(x_τ + h) ≤ cosh(2h) exp(2β²)` for
the N-spin cavity field `x_σ = β N^{-1/2} ∑ gᵢ σᵢ`. -/
theorem integral_cosh_mul_cosh_sk_cavity_le (N : ℕ) (hN : 0 < N) (β h : ℝ)
    (σ τ : Fin N → ℤˣ) :
    ∫ w : Fin N → ℝ,
        Real.cosh ((Real.sqrt (N : ℝ))⁻¹ * β * ∑ i : Fin N, w i * (σ i : ℝ) + h) *
        Real.cosh ((Real.sqrt (N : ℝ))⁻¹ * β * ∑ i : Fin N, w i * (τ i : ℝ) + h)
      ∂(Measure.pi fun _ : Fin N => gaussianReal 0 1) ≤
      Real.cosh (2 * h) * Real.exp (2 * β ^ 2) := by
  simp_rw [cosh_mul_cosh_sk_cavity_eq]
  rw [integral_div, integral_add (integrable_cosh_sum_mul_gaussianReal _ _)
    (integrable_cosh_sum_mul_gaussianReal _ _)]
  simp only [integral_cosh_sum_mul_gaussianReal, Real.cosh_zero]
  have hq : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hv1 := sum_sq_sk_cavity_linear_combo_le N hN β 0 0 hq σ τ 1 (Or.inl rfl)
  have hv2 := sum_sq_sk_cavity_linear_combo_le N hN β 0 0 hq σ τ (-1) (Or.inr rfl)
  simp only [Real.cos_zero, Real.sin_zero, one_mul, zero_mul, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, add_zero] at hv1 hv2
  have e1 : Real.exp (∑ i : Fin N, ((Real.sqrt (N : ℝ))⁻¹ * β * ((σ i : ℝ) + 1 * (τ i : ℝ))) ^ 2 /
      2) ≤ Real.exp (2 * β ^ 2) := Real.exp_le_exp.2 (by
    rw [← Finset.sum_div]; simp only [one_mul]; linarith)
  have e2 : Real.exp (∑ i : Fin N, ((Real.sqrt (N : ℝ))⁻¹ * β *
      ((σ i : ℝ) + (-1) * (τ i : ℝ))) ^ 2 / 2) ≤ Real.exp (2 * β ^ 2) := Real.exp_le_exp.2 (by
    rw [← Finset.sum_div]; linarith)
  have hc := Real.one_le_cosh (2 * h)
  have hp := Real.cosh_pos (2 * h)
  nlinarith [mul_le_mul_of_nonneg_left e1 hp.le, mul_le_mul_of_nonneg_right hc (Real.exp_pos
    (2 * β ^ 2)).le, mul_le_mul_of_nonneg_left e2 (zero_le_one : (0:ℝ) ≤ 1)]

/-- **Averaging over the cavity couplings, at a fixed energy of the old spins.**  For a nonnegative
observable of the first `N` spins of two replicas, the Gibbs average with the cavity spin, averaged
over the cavity couplings, is at most `cosh(2h) exp(2β²)` times the average without it. -/
theorem integral_integral_fin_snoc_cavity_le (N : ℕ) (hN : 0 < N) (β h : ℝ)
    (A : (Fin N → ℤˣ) → ℝ) {f : (Fin N → ℤˣ) → (Fin N → ℤˣ) → ℝ} (hf : ∀ a b, 0 ≤ f a b) :
    ∫ w : Fin N → ℝ, ∫ p : (Fin (N + 1) → ℤˣ) × (Fin (N + 1) → ℤˣ),
        f (fun i => p.1 i.castSucc) (fun i => p.2 i.castSucc)
      ∂((Measure.count.tilted fun σ : Fin (N + 1) → ℤˣ => A (fun i => σ i.castSucc) +
          (σ (Fin.last N) : ℝ) * ((Real.sqrt (N : ℝ))⁻¹ * β * ∑ i, w i * (σ i.castSucc : ℝ) +
            h)).prod
        (Measure.count.tilted fun σ : Fin (N + 1) → ℤˣ => A (fun i => σ i.castSucc) +
          (σ (Fin.last N) : ℝ) * ((Real.sqrt (N : ℝ))⁻¹ * β * ∑ i, w i * (σ i.castSucc : ℝ) + h)))
      ∂(Measure.pi fun _ : Fin N => gaussianReal 0 1) ≤
    Real.cosh (2 * h) * Real.exp (2 * β ^ 2) * ∫ p : (Fin N → ℤˣ) × (Fin N → ℤˣ),
      f p.1 p.2 ∂((Measure.count.tilted A).prod (Measure.count.tilted A)) := by
  let L : (Fin N → ℝ) → (Fin N → ℤˣ) → ℝ := fun w ρ =>
    (Real.sqrt (N : ℝ))⁻¹ * β * ∑ i, w i * (ρ i : ℝ) + h
  let E : (Fin N → ℝ) → (Fin (N + 1) → ℤˣ) → ℝ := fun w σ =>
    A (fun i => σ i.castSucc) + (σ (Fin.last N) : ℝ) * L w (fun i => σ i.castSucc)
  have hE (σ : Fin (N + 1) → ℤˣ) : Measurable fun w => E w σ := by
    simp only [E, L]
    fun_prop
  have hm := integral_prod_count_tilted_mul_le (Measure.pi fun _ : Fin N => gaussianReal 0 1) A f
    (fun a b w => Real.cosh (L w a) * Real.cosh (L w b)) _
    (integrable_cosh_mul_cosh_sk_cavity N β h) (integral_cosh_mul_cosh_sk_cavity_le N hN β h)
  simp only [abs_of_nonneg (hf _ _)] at hm
  have h1 : Integrable (fun w => ∫ p : (Fin (N + 1) → ℤˣ) × (Fin (N + 1) → ℤˣ),
      f (fun i => p.1 i.castSucc) (fun i => p.2 i.castSucc)
      ∂((Measure.count.tilted (E w)).prod (Measure.count.tilted (E w))))
      (Measure.pi fun _ : Fin N => gaussianReal 0 1) :=
    integrable_integral_prod_count_tilted_det _ hE
      fun a b => f (fun i => a i.castSucc) fun i => b i.castSucc
  refine (integral_mono h1 (integrable_integral_of_finite _ fun p : (Fin N → ℤˣ) × (Fin N → ℤˣ) =>
    (integrable_cosh_mul_cosh_sk_cavity N β h p.1 p.2).const_mul (f p.1 p.2)) fun w => ?_).trans hm
  have h2 := integral_prod_count_tilted_fin_snoc_cavity_units_le N A (L w) f hf
  simp only [mul_assoc (f _ _)] at h2
  exact h2

/-- **Final cavity step of Eq. (1.182).**  The overlap average of the first `N` coordinates of
the `(N+1)`-spin SK system at coefficient `β / √N` is at most `cosh(2h) exp(2β²)` times the
overlap average of the `N`-spin SK system at `β`. -/
theorem integral_sk_pair_perturb_cavity_le (N : ℕ) (hN : 0 < N) (β h q : ℝ) :
    (∫ g : FinPairs (N + 1) → ℝ, ∫ p : (Fin (N + 1) → ℤˣ) × (Fin (N + 1) → ℤˣ),
        |(N : ℝ)⁻¹ * ∑ i : Fin N, (p.1 i.castSucc : ℝ) * (p.2 i.castSucc : ℝ) - q|
        ∂((Measure.count.tilted fun σ : Fin (N + 1) → ℤˣ => (Real.sqrt (N : ℝ))⁻¹ * β *
            (∑ p : FinPairs (N + 1), g p * (σ p.val.1 : ℝ) * (σ p.val.2 : ℝ)) +
            h * ∑ i, (σ i : ℝ)).prod
          (Measure.count.tilted fun σ : Fin (N + 1) → ℤˣ => (Real.sqrt (N : ℝ))⁻¹ * β *
            (∑ p : FinPairs (N + 1), g p * (σ p.val.1 : ℝ) * (σ p.val.2 : ℝ)) +
            h * ∑ i, (σ i : ℝ)))
      ∂(Measure.pi fun _ : FinPairs (N + 1) => gaussianReal 0 1)) ≤
    Real.cosh (2 * h) * Real.exp (2 * β ^ 2) *
      ∫ g' : FinPairs N → ℝ, ∫ p : (Fin N → ℤˣ) × (Fin N → ℤˣ),
        |(N : ℝ)⁻¹ * ∑ i : Fin N, (p.1 i : ℝ) * (p.2 i : ℝ) - q|
        ∂((Measure.count.tilted fun ρ : Fin N → ℤˣ => (Real.sqrt (N : ℝ))⁻¹ * β *
            (∑ p : FinPairs N, g' p * (ρ p.val.1 : ℝ) * (ρ p.val.2 : ℝ)) +
            h * ∑ i, (ρ i : ℝ)).prod
          (Measure.count.tilted fun ρ : Fin N → ℤˣ => (Real.sqrt (N : ℝ))⁻¹ * β *
            (∑ p : FinPairs N, g' p * (ρ p.val.1 : ℝ) * (ρ p.val.2 : ℝ)) +
            h * ∑ i, (ρ i : ℝ)))
      ∂(Measure.pi fun _ : FinPairs N => gaussianReal 0 1) := by
  let A : (FinPairs N → ℝ) → (Fin N → ℤˣ) → ℝ := fun g' ρ => (Real.sqrt (N : ℝ))⁻¹ * β *
    (∑ p : FinPairs N, g' p * (ρ p.val.1 : ℝ) * (ρ p.val.2 : ℝ)) + h * ∑ i, (ρ i : ℝ)
  let f : (Fin N → ℤˣ) → (Fin N → ℤˣ) → ℝ := fun a b =>
    |(N : ℝ)⁻¹ * ∑ i : Fin N, (a i : ℝ) * (b i : ℝ) - q|
  let E : (FinPairs N → ℝ) × (Fin N → ℝ) → (Fin (N + 1) → ℤˣ) → ℝ := fun x σ =>
    A x.1 (fun i => σ i.castSucc) + (σ (Fin.last N) : ℝ) *
      ((Real.sqrt (N : ℝ))⁻¹ * β * ∑ i, x.2 i * (σ i.castSucc : ℝ) + h)
  let F : (FinPairs N → ℝ) × (Fin N → ℝ) → ℝ := fun x =>
    ∫ p : (Fin (N + 1) → ℤˣ) × (Fin (N + 1) → ℤˣ),
      f (fun i => p.1 i.castSucc) (fun i => p.2 i.castSucc)
      ∂((Measure.count.tilted (E x)).prod (Measure.count.tilted (E x)))
  have hF : Integrable F ((Measure.pi fun _ : FinPairs N => gaussianReal 0 1).prod
      (Measure.pi fun _ : Fin N => gaussianReal 0 1)) :=
    integrable_integral_prod_count_tilted_det _ (A := E) (fun σ => by simp only [E, A]; fun_prop)
      fun a b => f (fun i => a i.castSucc) fun i => b i.castSucc
  calc _ = ∫ x, F x ∂((Measure.pi fun _ : FinPairs N => gaussianReal 0 1).prod
        (Measure.pi fun _ : Fin N => gaussianReal 0 1)) := by
        rw [← integral_comp_sk_cavity_disorder N F]
        refine integral_congr_ae (ae_of_all _ fun g => ?_)
        have hE : (fun σ : Fin (N + 1) → ℤˣ => (Real.sqrt (N : ℝ))⁻¹ * β *
            (∑ p : FinPairs (N + 1), g p * (σ p.val.1 : ℝ) * (σ p.val.2 : ℝ)) +
            h * ∑ i, (σ i : ℝ)) = E (fun p => g ⟨(p.val.1.castSucc, p.val.2.castSucc),
              Fin.castSucc_lt_castSucc_iff.mpr p.property⟩,
            fun i => g ⟨(i.castSucc, Fin.last N), Fin.castSucc_lt_last i⟩) := funext fun σ => by
          simp only [E, A]
          rw [sum_sk_pairs_succ_cavity, Fin.sum_univ_castSucc]
          ring
        simp only [F, f, hE]
    _ = ∫ g', ∫ w, F (g', w) ∂(Measure.pi fun _ : Fin N => gaussianReal 0 1)
        ∂(Measure.pi fun _ : FinPairs N => gaussianReal 0 1) := integral_prod _ hF
    _ ≤ ∫ g', (Real.cosh (2 * h) * Real.exp (2 * β ^ 2)) * ∫ p : (Fin N → ℤˣ) × (Fin N → ℤˣ),
        f p.1 p.2 ∂((Measure.count.tilted (A g')).prod (Measure.count.tilted (A g')))
        ∂(Measure.pi fun _ : FinPairs N => gaussianReal 0 1) :=
        integral_mono hF.integral_prod_left ((integrable_integral_prod_count_tilted_det _
          (A := A) (fun ρ => by simp only [A]; fun_prop) f).const_mul _) fun g' =>
            integral_integral_fin_snoc_cavity_le N hN β h (A g') fun _ _ => abs_nonneg _
    _ = _ := integral_const_mul _ _

/-- **Talagrand Eq. (1.174) for the overlap average.**  The two-block endpoint average at
`s = 0` of the pair-perturbation path (old pairs with coefficient `β / √(N+1)` and an independent
pair block with coefficient `β / √(N (N+1))`) equals the `(N+1)`-spin average at the single
coefficient `β / √N = β₊ / √(N+1)`. -/
theorem integral_sk_pair_perturb_endpoint_transport (N : ℕ) (hN : 0 < N) (β h q : ℝ) :
    (∫ η : FinPairs (N + 1) → ℝ, ∫ ω : (FinPairs (N + 1) → ℝ) × ℝ,
      ∫ p : (Fin (N + 1) → ℤˣ) × (Fin (N + 1) → ℤˣ),
        |(N : ℝ)⁻¹ * ∑ i : Fin N, (p.1 i.castSucc : ℝ) * (p.2 i.castSucc : ℝ) - q|
        ∂((Measure.count.tilted fun a : Fin (N + 1) → ℤˣ =>
            (β * (Real.sqrt ((N : ℝ) * (N + 1)))⁻¹ *
              ∑ p : FinPairs (N + 1), ω.1 p * (a p.val.1 : ℝ) * (a p.val.2 : ℝ)) +
            ((Real.sqrt (N + 1 : ℝ))⁻¹ * β *
              (∑ p : FinPairs (N + 1), η p * (a p.val.1 : ℝ) * (a p.val.2 : ℝ)) +
              h * ∑ i, (a i : ℝ))).prod
          (Measure.count.tilted fun a : Fin (N + 1) → ℤˣ =>
            (β * (Real.sqrt ((N : ℝ) * (N + 1)))⁻¹ *
              ∑ p : FinPairs (N + 1), ω.1 p * (a p.val.1 : ℝ) * (a p.val.2 : ℝ)) +
            ((Real.sqrt (N + 1 : ℝ))⁻¹ * β *
              (∑ p : FinPairs (N + 1), η p * (a p.val.1 : ℝ) * (a p.val.2 : ℝ)) +
              h * ∑ i, (a i : ℝ))))
      ∂((Measure.pi fun _ : FinPairs (N + 1) => gaussianReal 0 1).prod (gaussianReal 0 1))
      ∂(Measure.pi fun _ : FinPairs (N + 1) => gaussianReal 0 1)) =
    ∫ g : FinPairs (N + 1) → ℝ, ∫ p : (Fin (N + 1) → ℤˣ) × (Fin (N + 1) → ℤˣ),
        |(N : ℝ)⁻¹ * ∑ i : Fin N, (p.1 i.castSucc : ℝ) * (p.2 i.castSucc : ℝ) - q|
        ∂((Measure.count.tilted fun σ : Fin (N + 1) → ℤˣ => (Real.sqrt (N : ℝ))⁻¹ * β *
            (∑ p : FinPairs (N + 1), g p * (σ p.val.1 : ℝ) * (σ p.val.2 : ℝ)) +
            h * ∑ i, (σ i : ℝ)).prod
          (Measure.count.tilted fun σ : Fin (N + 1) → ℤˣ => (Real.sqrt (N : ℝ))⁻¹ * β *
            (∑ p : FinPairs (N + 1), g p * (σ p.val.1 : ℝ) * (σ p.val.2 : ℝ)) +
            h * ∑ i, (σ i : ℝ)))
      ∂(Measure.pi fun _ : FinPairs (N + 1) => gaussianReal 0 1) := by
  have _ : Nonempty (Fin (N + 1) → ℤˣ) := ⟨fun _ => 1⟩
  let fR : (Fin (N + 1) → ℤˣ) → (Fin (N + 1) → ℤˣ) → ℝ := fun a b =>
    |(N : ℝ)⁻¹ * ∑ i : Fin N, (a i.castSucc : ℝ) * (b i.castSucc : ℝ) - q|
  let Eg : (FinPairs (N + 1) → ℝ) → (Fin (N + 1) → ℤˣ) → ℝ := fun G σ =>
    (∑ p : FinPairs (N + 1), G p * (σ p.val.1 : ℝ) * (σ p.val.2 : ℝ)) + h * ∑ i, (σ i : ℝ)
  let f : (FinPairs (N + 1) → ℝ) → ℝ := fun G =>
    ∫ p : (Fin (N + 1) → ℤˣ) × (Fin (N + 1) → ℤˣ), fR p.1 p.2
      ∂((Measure.count.tilted (Eg G)).prod (Measure.count.tilted (Eg G)))
  have hEg : ∀ a, Measurable fun G : FinPairs (N + 1) → ℝ => Eg G a := fun a => by
    simp only [Eg]; fun_prop
  have hf : Measurable f := measurable_integral_prod_count_tilted (g := fun G a => Eg G a) hEg
    (Θ := fun _ a b => fR a b) (fun _ _ => measurable_const)
  have hlin (c : ℝ) (G : FinPairs (N + 1) → ℝ) : (fun σ : Fin (N + 1) → ℤˣ =>
      c * (∑ p : FinPairs (N + 1), G p * (σ p.val.1 : ℝ) * (σ p.val.2 : ℝ)) +
        h * ∑ i, (σ i : ℝ)) = Eg fun p => c * G p := funext fun σ => by
    simp only [Eg, Finset.mul_sum, mul_assoc]
  simp only [hlin ((Real.sqrt (N : ℝ))⁻¹ * β)]
  refine Eq.trans ?_ (integral_pi_gaussianReal_scale_eq_prod_linear_combo
    ((Real.sqrt (N + 1 : ℝ))⁻¹ * β) (β * (Real.sqrt ((N : ℝ) * (N + 1)))⁻¹)
    ((Real.sqrt (N : ℝ))⁻¹ * β) (sk_beta_plus_variance N β hN).symm hf).symm
  have hfint : Integrable (fun q : (FinPairs (N + 1) → ℝ) × (FinPairs (N + 1) → ℝ) =>
      f (fun i => (Real.sqrt (N + 1 : ℝ))⁻¹ * β * q.1 i +
        β * (Real.sqrt ((N : ℝ) * (N + 1)))⁻¹ * q.2 i))
      ((Measure.pi fun _ : FinPairs (N + 1) => gaussianReal 0 1).prod
        (Measure.pi fun _ : FinPairs (N + 1) => gaussianReal 0 1)) :=
    integrable_integral_prod_count_tilted_det _
      (A := fun (q : (FinPairs (N + 1) → ℝ) × (FinPairs (N + 1) → ℝ)) => Eg fun i =>
        (Real.sqrt (N + 1 : ℝ))⁻¹ * β * q.1 i + β * (Real.sqrt ((N : ℝ) * (N + 1)))⁻¹ * q.2 i)
      (fun σ => by simp only [Eg]; fun_prop) fR
  rw [integral_prod _ hfint]
  refine integral_congr_ae (ae_of_all _ fun η => ?_)
  have hen : ∀ u : FinPairs (N + 1) → ℝ, (fun a : Fin (N + 1) → ℤˣ =>
      (β * (Real.sqrt ((N : ℝ) * (N + 1)))⁻¹ *
        ∑ p : FinPairs (N + 1), u p * (a p.val.1 : ℝ) * (a p.val.2 : ℝ)) +
      ((Real.sqrt (N + 1 : ℝ))⁻¹ * β *
        (∑ p : FinPairs (N + 1), η p * (a p.val.1 : ℝ) * (a p.val.2 : ℝ)) +
        h * ∑ i, (a i : ℝ))) =
      Eg (fun i => (Real.sqrt (N + 1 : ℝ))⁻¹ * β * η i +
        β * (Real.sqrt ((N : ℝ) * (N + 1)))⁻¹ * u i) := fun u => funext fun a => by
    simp only [Eg, Finset.mul_sum, add_mul, Finset.sum_add_distrib]
    ring_nf
  simp only [hen]
  exact integral_prod_fun_fst_of_isProbabilityMeasure (Measure.pi fun _ : FinPairs (N + 1) =>
    gaussianReal 0 1) (gaussianReal 0 1) (fun u => f (fun i =>
      (Real.sqrt (N + 1 : ℝ))⁻¹ * β * η i + β * (Real.sqrt ((N : ℝ) * (N + 1)))⁻¹ * u i))

end SpinGlasses
