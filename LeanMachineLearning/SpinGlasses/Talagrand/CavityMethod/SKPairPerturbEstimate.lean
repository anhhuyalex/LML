/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.SpinGlasses.Talagrand.CavityMethod.SKPairPerturbGaussian
import LeanMachineLearning.ForMathlib.Probability.Gibbs.NestedReplicaPair
import LeanMachineLearning.ForMathlib.Probability.Gibbs.Gaussian.InterpolationConditional
import LeanMachineLearning.SpinGlasses.Talagrand.CavityMethod.SKCavityFreeEnergy
import LeanMachineLearning.SpinGlasses.Talagrand.CavityMethod.SKCavityCoshEstimate
import LeanMachineLearning.SpinGlasses.Talagrand.CavityMethod.SKCavityBounds
import LeanMachineLearning.SpinGlasses.Talagrand.CavityMethod.SKCavityDomination
import LeanMachineLearning.SpinGlasses.Talagrand.CavityMethod.SKPairPerturbCavity
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Iterated.IteratedBound
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.FiniteTilted
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Units
public import LeanMachineLearning.SpinGlasses.Talagrand.SKModel.FinPairs
public import Mathlib.MeasureTheory.Measure.Tilted
import LeanMachineLearning.ForMathlib.Probability.Gibbs.FiniteGibbsMeasure
import LeanMachineLearning.ForMathlib.Probability.Gibbs.Gaussian.InterpolationReplica

/-!
# The pair-perturbation estimate (Talagrand Eq. 1.182)

The path `s ↦ 𝔼 log ⟨exp(cos s u + sin s v)⟩` between the pair-perturbed `(N+1)`-spin system
(`s = 0`) and the decoupled scalar Gaussian (`s = π / 2`) has a derivative within
`β² 𝔼⟨|R_{1,2} - q|⟩_s + 2β² / (N+1)` of `-(β²/2)(1 - q²)`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset
open scoped BigOperators Real Matrix

namespace SpinGlasses

/-- **Derivative of the pair-perturbation path (Talagrand Eqs. 1.178, 1.182).**  For any
measurable family of base energies `B η` with integrable coordinates, the path
`s ↦ 𝔼 log ∑ₐ exp(cos s u_a + sin s v + B η a)` has derivative `sin t cos t D` at every `t`,
where `D` is within `β² ν_t(|R - q|) + 2β²/(N+1)` of `-(β²/2)(1 - q²)`, `ν_t` the average of the
two-replica tilted measure at time `t`. -/
theorem exists_hasDerivAt_sk_pair_perturb_path
    {Ω₀ : Type*} [MeasurableSpace Ω₀] (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀]
    (N : ℕ) (hN : 0 < N) (β q : ℝ) (hq : q ∈ Set.Icc (0 : ℝ) 1)
    (B : Ω₀ → (Fin (N + 1) → ℤˣ) → ℝ) (hB : ∀ a, Measurable fun η => B η a)
    (hBi : ∀ a, Integrable (fun η => B η a) P₀) (t : ℝ) :
    ∃ D : ℝ, HasDerivAt (fun s => ∫ η, ∫ ω : (FinPairs (N + 1) → ℝ) × ℝ,
        Real.log (∑ a : Fin (N + 1) → ℤˣ, Real.exp (Real.cos s *
          (β * (Real.sqrt ((N : ℝ) * (N + 1)))⁻¹ *
            ∑ p : FinPairs (N + 1), ω.1 p * (a p.val.1 : ℝ) * (a p.val.2 : ℝ)) +
          Real.sin s * (β * (Real.sqrt 2)⁻¹ * q * ω.2) + B η a))
        ∂((Measure.pi fun _ : FinPairs (N + 1) => gaussianReal 0 1).prod (gaussianReal 0 1))
        ∂P₀) (Real.sin t * Real.cos t * D) t ∧
      |D - (-(β ^ 2 / 2) * (1 - q ^ 2))| ≤
        β ^ 2 * (∫ η, ∫ ω : (FinPairs (N + 1) → ℝ) × ℝ,
          ∫ p : (Fin (N + 1) → ℤˣ) × (Fin (N + 1) → ℤˣ),
            |(N : ℝ)⁻¹ * ∑ i : Fin N, (p.1 i.castSucc : ℝ) * (p.2 i.castSucc : ℝ) - q|
            ∂((Measure.count.tilted fun a => Real.cos t *
                (β * (Real.sqrt ((N : ℝ) * (N + 1)))⁻¹ *
                  ∑ p : FinPairs (N + 1), ω.1 p * (a p.val.1 : ℝ) * (a p.val.2 : ℝ)) +
                Real.sin t * (β * (Real.sqrt 2)⁻¹ * q * ω.2) + B η a).prod
              (Measure.count.tilted fun a => Real.cos t *
                (β * (Real.sqrt ((N : ℝ) * (N + 1)))⁻¹ *
                  ∑ p : FinPairs (N + 1), ω.1 p * (a p.val.1 : ℝ) * (a p.val.2 : ℝ)) +
                Real.sin t * (β * (Real.sqrt 2)⁻¹ * q * ω.2) + B η a))
          ∂((Measure.pi fun _ : FinPairs (N + 1) => gaussianReal 0 1).prod (gaussianReal 0 1))
          ∂P₀) + 2 * β ^ 2 / ((N : ℝ) + 1) := by
  let P : Measure ((FinPairs (N + 1) → ℝ) × ℝ) :=
    (Measure.pi fun _ : FinPairs (N + 1) => gaussianReal 0 1).prod (gaussianReal 0 1)
  let X : (Fin (N + 1) → ℤˣ) → (FinPairs (N + 1) → ℝ) × ℝ → ℝ := fun a ω =>
    β * (Real.sqrt ((N : ℝ) * (N + 1)))⁻¹ *
      ∑ p : FinPairs (N + 1), ω.1 p * (a p.val.1 : ℝ) * (a p.val.2 : ℝ)
  let Y : (Fin (N + 1) → ℤˣ) → (FinPairs (N + 1) → ℝ) × ℝ → ℝ := fun _ ω =>
    β * (Real.sqrt 2)⁻¹ * q * ω.2
  let Z : (Fin (N + 1) → ℤˣ) → (Fin (N + 1) → ℤˣ) → ℝ := fun a b =>
    ((∑ i, (a i : ℝ) * (b i : ℝ)) ^ 2 - (N + 1 : ℝ)) / ((N : ℝ) * (N + 1))
  let R : (Fin (N + 1) → ℤˣ) → (Fin (N + 1) → ℤˣ) → ℝ := fun a b =>
    (N : ℝ)⁻¹ * ∑ i : Fin N, (a i.castSucc : ℝ) * (b i.castSucc : ℝ)
  let E : Ω₀ → (FinPairs (N + 1) → ℝ) × ℝ → (Fin (N + 1) → ℤˣ) → ℝ := fun η ω a =>
    Real.cos t * X a ω + Real.sin t * Y a ω + B η a
  have hE (a : Fin (N + 1) → ℤˣ) :
      Measurable fun x : Ω₀ × ((FinPairs (N + 1) → ℝ) × ℝ) => E x.1 x.2 a :=
    .add (by simp only [X, Y]; fun_prop) ((hB a).comp measurable_fst)
  have hXY : HasGaussianLaw (fun ω s => Sum.elim X Y s ω) P := by
    convert hasGaussianLaw_sk_pair_perturb_fields N β q using 1
    ext ω (σ | σ) <;> rfl
  have hder := hasDerivAt_integral_conditional_log_sum_exp_trig P₀ (X := X) (Y := Y) hXY
    (integral_sk_pair_perturb_edge_field_eq_zero N β)
    (fun _ => integral_sk_pair_perturb_scalar_field_eq_zero N β q)
    (fun a _ => integral_sk_pair_perturb_edge_mul_scalar_eq_zero N β q a) B hBi t
  let V : ℝ := ∫ η, ∫ ω, ∫ p : (Fin (N + 1) → ℤˣ) × (Fin (N + 1) → ℤˣ), (Z p.1 p.2 - q ^ 2)
    ∂((Measure.count.tilted (E η ω)).prod (Measure.count.tilted (E η ω))) ∂P ∂P₀
  refine ⟨-(β ^ 2 / 2) * (1 - q ^ 2) + β ^ 2 / 2 * V, hder.congr_deriv ?_, ?_⟩
  · have hbr (a b : Fin (N + 1) → ℤˣ) : Real.sin t * Real.cos t *
        ((∫ ω', Y a ω' * Y a ω' ∂P - ∫ ω', X a ω' * X a ω' ∂P) -
          (∫ ω', Y a ω' * Y b ω' ∂P - ∫ ω', X a ω' * X b ω' ∂P)) =
        (Real.sin t * Real.cos t * (β ^ 2 / 2)) * (Z a b - q ^ 2) +
          Real.sin t * Real.cos t * (-(β ^ 2 / 2) * (1 - q ^ 2)) := by
      rw [sk_pair_perturb_bracket_eq N hN β q a b P rfl X Y (fun _ _ => rfl) fun _ _ => rfl]
      ring
    simp only [hbr]
    refine (integral_nested_prod_gibbs_affine P₀ P E hE (fun a b => Z a b - q ^ 2) _ _).trans ?_
    ring
  · have hV := (abs_integral_nested_prod_gibbs_le P₀ P E hE
      fun a b => abs_sk_pair_perturb_Z_sub_le N hN q hq a b).trans
        (integral_nested_prod_gibbs_affine P₀ P E hE (fun a b => |R a b - q|) _ _).le
    rw [add_sub_cancel_left, abs_mul, abs_of_nonneg (by positivity : 0 ≤ β ^ 2 / 2)]
    exact (mul_le_mul_of_nonneg_left hV (by positivity)).trans_eq (by ring)

/-- **Comparison of the overlap average along the pair-perturbation path (Talagrand,
Eq. 1.182 and the bound `|ψ'| ≤ K ψ`).**  The path average of `|R_{1,2} - q|` at any angle is
at most `exp (10 β²)` times its value at the coupled endpoint `s = 0`. -/
theorem sk_pair_perturb_overlap_path_le
    {Ω₀ : Type*} [MeasurableSpace Ω₀] (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀]
    (N : ℕ) (hN : 0 < N) (β q : ℝ) (hq : q ∈ Set.Icc (0 : ℝ) 1)
    (B : Ω₀ → (Fin (N + 1) → ℤˣ) → ℝ) (hB : ∀ a, Measurable fun η => B η a)
    {s : ℝ} (hs : s ∈ Set.Icc 0 (Real.pi / 2)) :
    (∫ η, ∫ ω : (FinPairs (N + 1) → ℝ) × ℝ,
      ∫ p : (Fin (N + 1) → ℤˣ) × (Fin (N + 1) → ℤˣ),
        |(N : ℝ)⁻¹ * ∑ i : Fin N, (p.1 i.castSucc : ℝ) * (p.2 i.castSucc : ℝ) - q|
        ∂((Measure.count.tilted fun a => Real.cos s *
            (β * (Real.sqrt ((N : ℝ) * (N + 1)))⁻¹ *
              ∑ p : FinPairs (N + 1), ω.1 p * (a p.val.1 : ℝ) * (a p.val.2 : ℝ)) +
            Real.sin s * (β * (Real.sqrt 2)⁻¹ * q * ω.2) + B η a).prod
          (Measure.count.tilted fun a => Real.cos s *
            (β * (Real.sqrt ((N : ℝ) * (N + 1)))⁻¹ *
              ∑ p : FinPairs (N + 1), ω.1 p * (a p.val.1 : ℝ) * (a p.val.2 : ℝ)) +
            Real.sin s * (β * (Real.sqrt 2)⁻¹ * q * ω.2) + B η a))
      ∂((Measure.pi fun _ : FinPairs (N + 1) => gaussianReal 0 1).prod (gaussianReal 0 1))
      ∂P₀) ≤
    Real.exp (10 * β ^ 2) * ∫ η, ∫ ω : (FinPairs (N + 1) → ℝ) × ℝ,
      ∫ p : (Fin (N + 1) → ℤˣ) × (Fin (N + 1) → ℤˣ),
        |(N : ℝ)⁻¹ * ∑ i : Fin N, (p.1 i.castSucc : ℝ) * (p.2 i.castSucc : ℝ) - q|
        ∂((Measure.count.tilted fun a => (β * (Real.sqrt ((N : ℝ) * (N + 1)))⁻¹ *
              ∑ p : FinPairs (N + 1), ω.1 p * (a p.val.1 : ℝ) * (a p.val.2 : ℝ)) + B η a).prod
          (Measure.count.tilted fun a => (β * (Real.sqrt ((N : ℝ) * (N + 1)))⁻¹ *
              ∑ p : FinPairs (N + 1), ω.1 p * (a p.val.1 : ℝ) * (a p.val.2 : ℝ)) + B η a))
      ∂((Measure.pi fun _ : FinPairs (N + 1) => gaussianReal 0 1).prod (gaussianReal 0 1))
      ∂P₀ := by
  have hXY := hasGaussianLaw_sk_pair_perturb_fields N β q
  have hcov (a b : Fin (N + 1) → ℤˣ) : |β ^ 2 / 2 * (q ^ 2 -
      ((∑ i, (a i : ℝ) * (b i : ℝ)) ^ 2 - (N + 1 : ℝ)) / ((N : ℝ) * (N + 1)))| ≤ β ^ 2 := by
    have hz := abs_le.1 (abs_sk_pair_perturb_Z_le_one N hN a b)
    have hq2 : q ^ 2 ≤ 1 := pow_le_one₀ hq.1 hq.2
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ β ^ 2 / 2)]
    calc β ^ 2 / 2 * _ ≤ β ^ 2 / 2 * 2 := by
          gcongr
          exact abs_le.2 ⟨by linarith [hz.2, sq_nonneg q], by linarith [hz.1]⟩
      _ = β ^ 2 := by ring
  have h := integral_conditional_replica_trig_le (R := Fin 2) P₀
    (X := fun (a : Fin (N + 1) → ℤˣ) (ω : (FinPairs (N + 1) → ℝ) × ℝ) =>
      β * (Real.sqrt ((N : ℝ) * (N + 1)))⁻¹ *
        ∑ p : FinPairs (N + 1), ω.1 p * (a p.val.1 : ℝ) * (a p.val.2 : ℝ))
    (Y := fun _ ω => β * (Real.sqrt 2)⁻¹ * q * ω.2)
    (by convert hXY using 1; ext ω (σ | σ) <;> rfl)
    (integral_sk_pair_perturb_edge_field_eq_zero N β)
    (fun _ => integral_sk_pair_perturb_scalar_field_eq_zero N β q)
    (fun a _ => integral_sk_pair_perturb_edge_mul_scalar_eq_zero N β q a)
    (fun a b => (congrArg abs (sk_pair_perturb_covariance_difference N hN β q a b)).symm.trans_le
      (hcov a b)) B (fun a => (hB a).aemeasurable)
    (Φ := fun σ => |(N : ℝ)⁻¹ * ∑ i : Fin N,
      (σ 0 i.castSucc : ℝ) * (σ 1 i.castSucc : ℝ) - q|) (fun _ => abs_nonneg _) hs
  have hpair (E : (Fin (N + 1) → ℤˣ) → ℝ) (f : (Fin (N + 1) → ℤˣ) → (Fin (N + 1) → ℤˣ) → ℝ) :
      ∫ σ : Fin 2 → Fin (N + 1) → ℤˣ, f (σ 0) (σ 1)
        ∂(Measure.pi fun _ : Fin 2 => Measure.count.tilted E) =
      ∫ p, f p.1 p.2 ∂((Measure.count.tilted E).prod (Measure.count.tilted E)) :=
    (integral_pi_fin_two_count_tilted E f).trans (integral_prod_count_tilted E f).symm
  simp only [hpair _ fun a b => |(N : ℝ)⁻¹ * ∑ i : Fin N,
    (a i.castSucc : ℝ) * (b i.castSucc : ℝ) - q|] at h
  refine h.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_)
    (integral_nonneg fun _ => integral_nonneg fun _ => integral_nonneg fun _ => abs_nonneg _))
  simp only [Fintype.card_fin]
  push_cast
  linarith [mul_le_mul_of_nonneg_left (Real.sin_sq_le_one s) (sq_nonneg β)]

/-- At the angle `π / 2` a trigonometric path of energies reduces to the base energy, if the second
field is common to all configurations and centered. -/
theorem integral_integral_log_sum_exp_trig_pi_div_two {Ω₀ Ω α : Type*} [MeasurableSpace Ω₀]
    [MeasurableSpace Ω] [Fintype α] [Nonempty α] (P₀ : Measure Ω₀) (P : Measure Ω)
    [IsProbabilityMeasure P] (X : α → Ω → ℝ) {Y : Ω → ℝ} (hY : Integrable Y P)
    (hY0 : ∫ ω, Y ω ∂P = 0) (B : Ω₀ → α → ℝ) :
    ∫ η, ∫ ω, Real.log (∑ a, Real.exp (Real.cos (Real.pi / 2) * X a ω +
        Real.sin (Real.pi / 2) * Y ω + B η a)) ∂P ∂P₀ =
      ∫ η, Real.log (∑ a, Real.exp (B η a)) ∂P₀ := by
  have h (η : Ω₀) (ω : Ω) : Real.log (∑ a, Real.exp (Real.cos (Real.pi / 2) * X a ω +
      Real.sin (Real.pi / 2) * Y ω + B η a)) = Y ω + Real.log (∑ a, Real.exp (B η a)) := by
    simp only [Real.cos_pi_div_two, Real.sin_pi_div_two, zero_mul, one_mul, zero_add,
      Real.exp_add]
    rw [← Finset.mul_sum, Real.log_mul (Real.exp_pos _).ne'
      (Finset.sum_pos (fun a _ => Real.exp_pos _) Finset.univ_nonempty).ne', Real.log_exp]
  simp_rw [h, integral_add hY (integrable_const _), hY0]
  simp

/-- At the angle `0` the pair-perturbation path is the free energy of the unperturbed system plus
the logarithm of the Gibbs average of the perturbation (Talagrand, Eq. (1.175)). -/
theorem integral_integral_log_sum_exp_sk_pair_trig_zero (N : ℕ) (a b c h : ℝ) :
    ∫ η, ∫ ω : (FinPairs (N + 1) → ℝ) × ℝ, Real.log (∑ σ : Fin (N + 1) → ℤˣ, Real.exp (Real.cos 0 *
        (b * ∑ p : FinPairs (N + 1), ω.1 p * (σ p.val.1 : ℝ) * (σ p.val.2 : ℝ)) +
        Real.sin 0 * (c * ω.2) + (a * (∑ p : FinPairs (N + 1),
          η p * (σ p.val.1 : ℝ) * (σ p.val.2 : ℝ)) + h * ∑ i, (σ i : ℝ))))
        ∂((Measure.pi fun _ : FinPairs (N + 1) => gaussianReal 0 1).prod (gaussianReal 0 1))
        ∂(Measure.pi fun _ : FinPairs (N + 1) => gaussianReal 0 1) =
      (∫ g : FinPairs (N + 1) → ℝ, Real.log (∑ σ : Fin (N + 1) → ℤˣ,
        Real.exp (a * (∑ p : FinPairs (N + 1), g p * (σ p.val.1 : ℝ) * (σ p.val.2 : ℝ)) +
          h * ∑ i, (σ i : ℝ))) ∂(Measure.pi fun _ : FinPairs (N + 1) => gaussianReal 0 1)) +
      ∫ q : (FinPairs (N + 1) → ℝ) × (FinPairs (N + 1) → ℝ), Real.log (∫ σ : Fin (N + 1) → ℤˣ,
          Real.exp (b * ∑ p : FinPairs (N + 1), q.2 p * (σ p.val.1 : ℝ) * (σ p.val.2 : ℝ))
          ∂Measure.count.tilted (fun σ => a * (∑ p : FinPairs (N + 1),
            q.1 p * (σ p.val.1 : ℝ) * (σ p.val.2 : ℝ)) + h * ∑ i, (σ i : ℝ)))
        ∂((Measure.pi fun _ : FinPairs (N + 1) => gaussianReal 0 1).prod
          (Measure.pi fun _ : FinPairs (N + 1) => gaussianReal 0 1)) := by
  rw [← integral_log_partition_sk_pair_perturb N a b h,
    integral_prod _ (integrable_log_partition_sk_pair N a b h)]
  refine integral_congr_ae (ae_of_all _ fun η => ?_)
  simp only [Real.cos_zero, Real.sin_zero, one_mul, zero_mul, add_zero]
  refine (integral_prod_fun_fst_of_isProbabilityMeasure _ _ fun u : FinPairs (N + 1) → ℝ =>
    Real.log (∑ σ : Fin (N + 1) → ℤˣ, Real.exp (b * ∑ p : FinPairs (N + 1),
      u p * (σ p.val.1 : ℝ) * (σ p.val.2 : ℝ) + (a * (∑ p : FinPairs (N + 1),
        η p * (σ p.val.1 : ℝ) * (σ p.val.2 : ℝ)) + h * ∑ i, (σ i : ℝ))))).trans ?_
  simp only [add_comm (b * _)]

/-- **Talagrand's Eq. (1.182), with explicit constants.**  The expected log Gibbs average of the
independent pair perturbation `exp(β (N(N+1))^{-1/2} ∑ g''_{ij} σᵢσⱼ)` in the `(N+1)`-spin system
at coefficient `β / √(N+1)` is within `β² / N + β² cosh(2h) exp(12β²) ν` of
`(β²/4)(1 - q²)`, where `ν` is the `N`-spin two-replica average of `|R_{1,2} - q|`.  This is the
hypothesis `h_perturb` of `sk_cavity_free_energy_increment_le`, with the constants that the
interpolation actually gives. -/
theorem sk_pair_perturb_estimate (N : ℕ) (hN : 0 < N) (β h q : ℝ)
    (hq : q ∈ Set.Icc (0 : ℝ) 1) :
    |(∫ qdis : (FinPairs (N + 1) → ℝ) × (FinPairs (N + 1) → ℝ),
      Real.log (∫ σ : Fin (N + 1) → ℤˣ,
        Real.exp (β * (Real.sqrt ((N : ℝ) * (N + 1)))⁻¹ *
          ∑ p : FinPairs (N + 1), qdis.2 p * (σ p.val.1 : ℝ) * (σ p.val.2 : ℝ))
        ∂Measure.count.tilted (fun σ =>
          (Real.sqrt (N + 1 : ℝ))⁻¹ * β *
            (∑ p : FinPairs (N + 1), qdis.1 p * (σ p.val.1 : ℝ) * (σ p.val.2 : ℝ)) +
            h * ∑ i, (σ i : ℝ)))
      ∂((Measure.pi fun _ : FinPairs (N + 1) => gaussianReal 0 1).prod
        (Measure.pi fun _ : FinPairs (N + 1) => gaussianReal 0 1))) -
      β ^ 2 / 4 * (1 - q ^ 2)| ≤
    β ^ 2 / (N : ℝ) +
      (β ^ 2 * Real.cosh (2 * h) * Real.exp (12 * β ^ 2)) *
        ∫ g' : FinPairs N → ℝ,
          ∫ p : (Fin N → ℤˣ) × (Fin N → ℤˣ),
            |(N : ℝ)⁻¹ * ∑ i : Fin N, (p.1 i : ℝ) * (p.2 i : ℝ) - q|
            ∂((Measure.count.tilted (fun ρ =>
              (Real.sqrt (N : ℝ))⁻¹ * β *
                (∑ p : FinPairs N, g' p * (ρ p.val.1 : ℝ) * (ρ p.val.2 : ℝ)) +
                h * ∑ i, (ρ i : ℝ))).prod
              (Measure.count.tilted (fun ρ =>
                (Real.sqrt (N : ℝ))⁻¹ * β *
                  (∑ p : FinPairs N, g' p * (ρ p.val.1 : ℝ) * (ρ p.val.2 : ℝ)) +
                  h * ∑ i, (ρ i : ℝ))))
          ∂(Measure.pi fun _ : FinPairs N => gaussianReal 0 1) := by
  set P₀ : Measure (FinPairs (N + 1) → ℝ) := Measure.pi fun _ : FinPairs (N + 1) => gaussianReal 0 1
    with hP₀
  let P : Measure ((FinPairs (N + 1) → ℝ) × ℝ) := P₀.prod (gaussianReal 0 1)
  let B : (FinPairs (N + 1) → ℝ) → (Fin (N + 1) → ℤˣ) → ℝ := fun η a =>
    (Real.sqrt (N + 1 : ℝ))⁻¹ * β *
      (∑ p : FinPairs (N + 1), η p * (a p.val.1 : ℝ) * (a p.val.2 : ℝ)) + h * ∑ i, (a i : ℝ)
  have hB : ∀ a, Measurable fun η => B η a := fun a => by simp only [B]; fun_prop
  have hid : Integrable (id : ℝ → ℝ) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal 1).integrable le_rfl
  have hBi : ∀ a, Integrable (fun η => B η a) P₀ := fun a =>
    ((integrable_finsetSum _ fun p _ =>
      ((integrable_eval (μ := fun _ : FinPairs (N + 1) => gaussianReal 0 1) hid).mul_const
        _).mul_const _).const_mul _).add (integrable_const _)
  let ψ : ℝ → ℝ := fun s => (∫ η, ∫ ω : (FinPairs (N + 1) → ℝ) × ℝ,
    Real.log (∑ a : Fin (N + 1) → ℤˣ, Real.exp (Real.cos s *
      (β * (Real.sqrt ((N : ℝ) * (N + 1)))⁻¹ *
        ∑ p : FinPairs (N + 1), ω.1 p * (a p.val.1 : ℝ) * (a p.val.2 : ℝ)) +
      Real.sin s * (β * (Real.sqrt 2)⁻¹ * q * ω.2) + B η a)) ∂P ∂P₀) -
    ∫ η, Real.log (∑ a : Fin (N + 1) → ℤˣ, Real.exp (B η a)) ∂P₀
  have h0 := integral_integral_log_sum_exp_sk_pair_trig_zero N ((Real.sqrt (N + 1 : ℝ))⁻¹ * β)
    (β * (Real.sqrt ((N : ℝ) * (N + 1)))⁻¹) (β * (Real.sqrt 2)⁻¹ * q) h
  have hpi := integral_integral_log_sum_exp_trig_pi_div_two P₀ P
    (fun (a : Fin (N + 1) → ℤˣ) ω => β * (Real.sqrt ((N : ℝ) * (N + 1)))⁻¹ *
      ∑ p : FinPairs (N + 1), ω.1 p * (a p.val.1 : ℝ) * (a p.val.2 : ℝ))
    ((hid.comp_snd P₀).const_mul _) (integral_sk_pair_perturb_scalar_field_eq_zero N β q) B
  refine sk_pair_perturb_estimate_of_deriv_bound β q N _ _ (β ^ 2)
    (β ^ 2 * Real.cosh (2 * h) * Real.exp (12 * β ^ 2)) ψ (sub_eq_iff_eq_add'.2 h0)
    (sub_eq_zero.2 hpi) fun s => ?_
  obtain ⟨D, hD, hDb⟩ := exists_hasDerivAt_sk_pair_perturb_path P₀ N hN β q hq B hB hBi s
  refine ⟨D, hD.sub_const _, fun hs => ?_⟩
  have h1 := sk_pair_perturb_overlap_path_le P₀ N hN β q hq B hB hs
  have h2 := integral_sk_pair_perturb_cavity_le N hN β h q
  have h3 : 2 * β ^ 2 / ((N : ℝ) + 1) ≤ 2 * (β ^ 2 / (N : ℝ)) :=
    (div_le_div_of_nonneg_left (by positivity) (by exact_mod_cast hN) (by linarith)).trans_eq
      (mul_div_assoc _ _ _)
  have h4 := mul_nonneg (mul_nonneg (sq_nonneg β) (Real.exp_nonneg (10 * β ^ 2)))
    (le_trans (integral_nonneg fun _ => integral_nonneg fun _ => abs_nonneg _) h2)
  rw [← integral_sk_pair_perturb_endpoint_transport N hN β h q] at h2
  have h5 := mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left h2
    (Real.exp_nonneg _))) (sq_nonneg β)
  rw [show -β ^ 2 / 2 = -(β ^ 2 / 2) by ring, show 12 * β ^ 2 = 10 * β ^ 2 + 2 * β ^ 2 by ring,
    Real.exp_add]
  refine hDb.trans ((add_le_add h5 h3).trans ?_)
  linarith

end SpinGlasses
