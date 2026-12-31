/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.SpinGlasses.Talagrand.SKModel.Notation
import LeanMachineLearning.ForMathlib.Probability.Moments.SecondMoment
import LeanMachineLearning.SpinGlasses.Talagrand.OverlapCLT.GibbsMoments.SKOverlapCLTGibbsPolynomials
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Moments.GaussianOverlapCovariance
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.FiniteTilted
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Units
public import LeanMachineLearning.SpinGlasses.Talagrand.OverlapCLT.ReplicaSymmetricParameters
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Def
import LeanMachineLearning.ForMathlib.Analysis.RatioBound
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Replica.ReplicaOverlaps
import LeanMachineLearning.SpinGlasses.Talagrand.OverlapCLT.Single.SKOverlapCLTSingleFinal
import LeanMachineLearning.SpinGlasses.Talagrand.SKModel.FixedPoint

/-!
# Conditional polynomial moments of Gibbs-centered overlaps

The exact centering identity (1.295) and the pair/single polynomial theorem give
Talagrand's consequences immediately after (1.295), with explicit uniform errors.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset
open scoped BigOperators Real ENNReal

universe u v

namespace SpinGlasses

/-- The explicit SK Gaussian reference in the paragraph after (1.295), including
the covariance cases, under the strict de Almeida–Thouless condition. The statement is independent
of the system size. -/
theorem sk_centered_overlap_gaussian_reference {β h q qhat : ℝ}
    (hfix : ∫ t : ℝ, Real.tanh (β * Real.sqrt q * t + h) ^ 2 ∂gaussianReal 0 1 = q)
    (hqhat : ∫ t : ℝ, Real.tanh (β * t * Real.sqrt q + h) ^ 4 ∂gaussianReal 0 1 = qhat)
    (hAT : β ^ 2 * ∫ t : ℝ, (1 - Real.tanh (β * Real.sqrt q * t + h) ^ 2) ^ 2 ∂gaussianReal 0 1 < 1)
    {R : Type u} [Fintype R] [LinearOrder R] {G : R × R → ((R × R) ⊕ R → ℝ) → ℝ}
    (hG : ∀ p z, G p z = √(skPairLimitVariance β q qhat) * z (.inl p) +
      √(skSingleLimitVariance β q qhat) * z (.inr p.1) +
        √(skSingleLimitVariance β q qhat) * z (.inr p.2))
    {P : Measure ((R × R) ⊕ R → ℝ)} (hP : P = Measure.pi fun _ => gaussianReal 0 1) :
    HasGaussianLaw (fun z p => G p z) P ∧
      (∀ p, ∫ z, G p z ∂P = 0) ∧ ∀ p q', p.1 < p.2 → q'.1 < q'.2 →
        (∫ z, G p z * G q' z ∂P) =
          if p = q' then skPairLimitVariance β q qhat + 2 * skSingleLimitVariance β q qhat else
          if (({p.1, p.2} : Finset R) ∩ {q'.1, q'.2}).Nonempty then
            skSingleLimitVariance β q qhat else 0 := by
  obtain rfl : G = _ := funext₂ hG
  subst hP
  have hD : 0 < 1 - β ^ 2 * (qhat - 2 * q + 1) := by
    rw [integral_one_sub_tanh_sq_sq_eq, hfix, ← integral_tanh_pow_mul_z_sqrt_eq, hqhat] at hAT
    linarith only [hAT]
  have hbd := (inv_inv (1 - β ^ 2 * (qhat - 2 * q + 1))).le
  have ha : 0 ≤ skPairLimitVariance β q qhat := (div_mem_Icc_of_inv_le (inv_pos.2 hD) hbd
    (hqhat ▸ tanh_fourth_sub_two_mul_add_one_mem_Icc_of_fixedPoint hfix)).1
  have hb := (sk_single_variance_coefficient_bounds (inv_pos.2 hD) hfix hqhat.symm hbd).2.2.1
  have hg := gaussian_overlap_reference (R := R) ha hb
  exact ⟨hg.1, hg.2.1, fun p q hp hq => gaussian_overlap_covariance_of_lt ha hb p q hp hq⟩

/-- **The polynomial consequence after Talagrand (1.295).** The normalized conditional
moment of Gibbs-centered overlaps has a deterministic Gaussian reference and small
variance over the disorder. Repeated factors are allowed. -/
theorem sk_centered_overlap_gibbs_moments_uniform
    {Θ : Set (ℝ × ℝ × ℝ)} (hΘ : IsUniformlyReplicaSymmetric Θ)
    {R : Type u} [Fintype R] [LinearOrder R] (r s : R) (hrs : r ≠ s)
    {K : Type v} [Fintype K] (x y : K → R)
    (hxy : ∀ j, x j < y j) :
    ∃ C : ℝ, 0 < C ∧ ∀ (β h q qhat : ℝ), (β, h, q) ∈ Θ →
      ∫ t : ℝ, Real.tanh (β * t * Real.sqrt q + h) ^ 4 ∂gaussianReal 0 1 = qhat → ∀ (N : ℕ)
      (E : (FinPairs (N + 1) → ℝ) → (Fin (N + 1) → ℤˣ) → ℝ), E = skEnergy% N β h →
      ∀ qbar : (FinPairs (N + 1) → ℝ) → ℝ, (∀ g, qbar g = ∫ ρ : R → Fin (N + 1) → ℤˣ,
        (N + 1 : ℝ)⁻¹ * ∑ i, (ρ r i : ℝ) * (ρ s i : ℝ)
        ∂(Measure.pi fun _ : R => Measure.count.tilted (E g))) →
      ∀ W : (FinPairs (N + 1) → ℝ) → ℝ, (∀ g, W g = ((N : ℝ) + 1) ^ ((Fintype.card K : ℝ) / 2) *
        ∫ ρ : R → Fin (N + 1) → ℤˣ,
          ∏ j, (((N + 1 : ℝ)⁻¹ * ∑ i, (ρ (x j) i : ℝ) * (ρ (y j) i : ℝ)) - qbar g)
        ∂(Measure.pi fun _ : R => Measure.count.tilted (E g))) →
      ∀ G : ℝ, G = ∫ z : (R × R) ⊕ R → ℝ,
        ∏ j, (√(skPairLimitVariance β q qhat) * z (.inl (x j, y j)) +
          √(skSingleLimitVariance β q qhat) * z (.inr (x j)) +
            √(skSingleLimitVariance β q qhat) * z (.inr (y j)))
        ∂(Measure.pi fun _ : (R × R) ⊕ R => gaussianReal 0 1) →
      ∀ P : Measure (FinPairs (N + 1) → ℝ), P = Measure.pi (fun _ => gaussianReal 0 1) →
      MemLp W 2 P ∧ |(∫ g, W g ∂P) - G| ≤ C / Real.sqrt ((N : ℝ) + 1) ∧
        (∫ g, (W g - G) ^ 2 ∂P) ≤ C / Real.sqrt ((N : ℝ) + 1) ∧
        (∫ g, (W g - ∫ g', W g' ∂P) ^ 2 ∂P) ≤ C / Real.sqrt ((N : ℝ) + 1) := by
  let S : K → Option Bool → Bool := fun _ m => m.isNone
  let a : K → Option Bool → R := fun j m =>
    match m with | some true => y j | _ => x j
  let b : K → Option Bool → R := fun j _ => y j
  have hsum (F : Option Bool → ℝ) :
      (∑ m, F m) = F none + F (some false) + F (some true) := by
    rw [Fintype.sum_option, Fintype.sum_bool]
    ring
  have ho : ∀ j m, S j m = true → a j m < b j m := by
    intro j m
    cases m with
    | none => intro _; exact hxy j
    | some c => cases c <;> simp [S]
  obtain ⟨C, hCpos, hCs⟩ := sk_T_lincomb_gibbs_moments_uniform hΘ S a b (fun _ _ => 1) ho
  refine ⟨C, hCpos, fun β h q qhat hx hqhat N E hE qbar hqbar W hW G hG P hP => ?_⟩
  refine hCs β h q qhat hx hqhat N E hE
    (fun g i => ∫ σ : Fin (N + 1) → ℤˣ, (σ i : ℝ) ∂(Measure.count.tilted (E g)))
    (fun _ _ => rfl) W (fun g => ?_) G ?_ P hP
  · rw [hW, hqbar]
    refine congrArg (_ * ·) (integral_congr_ae (ae_of_all _ fun ρ => prod_congr rfl fun j _ => ?_))
    refine (integral_pi_overlap_centered_decomp (Measure.count.tilted (E g))
      (fun (σ : Fin (N + 1) → ℤˣ) i => (σ i : ℝ)) _ (fun _ => rfl) (N + 1 : ℝ)⁻¹ hrs
      (x j) (y j) ρ).trans ?_
    simp only [one_mul]
    rw [hsum]
    rfl
  · rw [hG]
    refine integral_congr_ae (ae_of_all _ fun z => prod_congr rfl fun j _ => ?_)
    simp only [one_mul]
    rw [hsum]
    rfl

end SpinGlasses
