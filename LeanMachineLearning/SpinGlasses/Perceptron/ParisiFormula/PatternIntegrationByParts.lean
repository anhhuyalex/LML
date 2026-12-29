/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.Portmanteau
import LeanMachineLearning.ForMathlib.Probability.ExchangeableMixture
import LeanMachineLearning.ForMathlib.Probability.Gibbs.Gaussian.IntegrationByPartsNonlinearEnergy
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.FiniteFreeEnergy
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.PatternRestoration
import LeanMachineLearning.ForMathlib.Data.Finset.SumBound
import LeanMachineLearning.ForMathlib.MeasureTheory.Function.AEStronglyMeasurableDeriv
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.FiniteTilted
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.StandardVector.GaussianPiLinearForm
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Replica.FiniteReplicaTilted
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.DotProduct
import LeanMachineLearning.ForMathlib.Probability.Gibbs.SingleReplica
import LeanMachineLearning.ForMathlib.Topology.Metrizable.PiCountable

/-!
# Gaussian integration by parts in the patterns of the perceptron

The field `b(σ) = N^{-1/2} σ · x` of a pattern `x` is a centred Gaussian field whose covariance is
the overlap `R(σ, σ')`. Gaussian integration by parts
(`ProbabilityTheory.IsTypedGaussianField.integral_integral_pi_mul_deriv_eq`) therefore gives, for
the Gibbs measure of `u(b(σ)) + H(σ)` with `H` independent of the pattern,
`𝔼⟨b u'(b)⟩ = 𝔼⟨u''(b) + u'(b)²⟩ - 𝔼⟨R₁₂ u'(b(σ¹)) u'(b(σ²))⟩`.

This is the last step of the proof of Proposition 6.2 of OpenAI's paper: summed over the patterns
and divided by `N`, it is the exact finite-size identity `𝔼⟨C_N(σ¹) + B_N(σ¹, σ¹)⟩ =
𝔼⟨R₁₂ B_N(σ¹, σ²)⟩` behind (6.14). The statements are for general patterns, whose energy
`u (θ x) (g s x)` depends on a random type `θ x` and on an independent Gaussian field `g s x` with a
covariance `q` that is `1` on the diagonal. In the paper `q` is the overlap and there is one type.

## Main declarations

* `SpinGlasses.integral_patternCorrection_add_patternCovariance_eq`: the identity
  `𝔼⟨C_N(σ¹) + B_N(σ¹, σ¹)⟩ = 𝔼⟨R₁₂ B_N(σ¹, σ²)⟩`.
* `SpinGlasses.integral_patternArray_correction_add_covariance_eq_of_tendsto`: the identity in the
  limit of the sampled arrays.

## References

* OpenAI, *The free energy of the Ising random perceptron*, 2026, proof of Proposition 6.2.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Function Filter
open scoped Topology

namespace SpinGlasses

/-- The sampled arrays of Proposition 6.2 of the paper, for patterns `x` with the types `θ (x b)`
and the fields `g s (x b)`, and for the replicas `σ`: the two-replica array of the covariances
`q (σᵏ, σᵏ')` of the fields and of the empirical covariances
`B_N(σᵏ, σᵏ') = N⁻¹ ∑_b u'(b_b(σᵏ)) u'(b_b(σᵏ'))`, and the one-replica array of the corrections
`C_N(σᵏ) = N⁻¹ ∑_b (u''(b_b(σᵏ)) - b_b(σᵏ) u'(b_b(σᵏ)))`. Here `b_b(s) = g s (x b)`, the functions
`u'` and `u''` also depend on the type `θ (x b)`, and `u` is the function `f` of the paper. -/
scoped notation "typedArray[" N ", " q ", " θ ", " g ", " u' ", " u'' ", " x ", " σ "]" =>
  (((fun k k' => (q (σ k) (σ k'), ((N : ℕ) : ℝ)⁻¹ *
      ∑ b, u' (θ (x b)) (g (σ k) (x b)) * u' (θ (x b)) (g (σ k') (x b)))),
    fun k => ((N : ℕ) : ℝ)⁻¹ * ∑ b, (u'' (θ (x b)) (g (σ k) (x b)) -
      g (σ k) (x b) * u' (θ (x b)) (g (σ k) (x b)))) : (ℕ → ℕ → ℝ × ℝ) × (ℕ → ℝ))

/-- The empirical covariance of two configurations is at most `N⁻¹ |I| D₁²` in absolute value. -/
private theorem abs_patternCovariance_le {I : Type*} [Fintype I] {v v' : I → ℝ} {D₁ : ℝ} (N : ℕ)
    (hv : ∀ b, |v b| ≤ D₁) (hv' : ∀ b, |v' b| ≤ D₁) :
    |(N : ℝ)⁻¹ * ∑ b, v b * v' b| ≤ (N : ℝ)⁻¹ * Fintype.card I * (D₁ * D₁) := by
  simpa using Finset.abs_mul_sum_le_mul_card_mul_of_abs_le (c := (N : ℝ)⁻¹) (by positivity)
    Finset.univ (fun b => v b * v' b) fun b _ => by
      rw [abs_mul]
      exact mul_le_mul (hv _) (hv' _) (abs_nonneg _) ((abs_nonneg _).trans (hv b))

/-- The one-replica observable `C_N(σ) + B_N(σ, σ)` is at most `N⁻¹ |I| (D₂ + D₃) + N⁻¹ |I| D₁²` in
absolute value. -/
private theorem abs_patternCorrection_add_le {I : Type*} [Fintype I] {y v w : I → ℝ}
    {D₁ D₂ D₃ : ℝ} (N : ℕ) (hv : ∀ b, |v b| ≤ D₁) (hw : ∀ b, |w b| ≤ D₂)
    (hyv : ∀ b, |y b * v b| ≤ D₃) :
    |(N : ℝ)⁻¹ * ∑ b, (w b - y b * v b) + (N : ℝ)⁻¹ * ∑ b, v b * v b| ≤
      (N : ℝ)⁻¹ * Fintype.card I * (D₂ + D₃) + (N : ℝ)⁻¹ * Fintype.card I * (D₁ * D₁) := by
  refine (abs_add_le _ _).trans (add_le_add ?_ (abs_patternCovariance_le N hv hv))
  simpa using Finset.abs_mul_sum_le_mul_card_mul_of_abs_le (c := (N : ℝ)⁻¹) (by positivity)
    Finset.univ (fun b => w b - y b * v b) fun b _ =>
      (abs_sub _ _).trans (add_le_add (hw _) (hyv _))

/-- The two-replica observable `R₁₂ B_N(σ¹, σ²)` is at most `N⁻¹ |I| D₁²` in absolute value. -/
private theorem abs_mul_patternCovariance_le {I : Type*} [Fintype I] {v v' : I → ℝ} {r D₁ : ℝ}
    (N : ℕ) (hr : |r| ≤ 1) (hv : ∀ b, |v b| ≤ D₁) (hv' : ∀ b, |v' b| ≤ D₁) :
    |r * ((N : ℝ)⁻¹ * ∑ b, v b * v' b)| ≤ (N : ℝ)⁻¹ * Fintype.card I * (D₁ * D₁) := by
  rw [abs_mul]
  exact (mul_le_mul hr (abs_patternCovariance_le N hv hv') (abs_nonneg _)
    zero_le_one).trans_eq (one_mul _)

/-- The one-replica observable `C_N(σ) + B_N(σ, σ)` is one multiple of a sum over the patterns. -/
private theorem patternCorrection_add_eq {I : Type*} [Fintype I] (c : ℝ) (y v w : I → ℝ) :
    c * ∑ b, (w b - y b * v b) + c * ∑ b, v b * v b =
      c * ∑ b, ((w b + v b ^ 2) - y b * v b) := by
  rw [← mul_add, ← Finset.sum_add_distrib]
  exact congrArg _ (Finset.sum_congr rfl fun b _ => by ring)

section FiniteSystem

variable {Θ X S Ω I : Type*} [MeasurableSpace Θ] [MeasurableSpace X] [Finite S] [Nonempty S]
  [MeasurableSpace S] [DiscreteMeasurableSpace S] [MeasurableSpace Ω] [Fintype I] {κ : Measure X}
  {ν : Measure Θ} {θ : X → Θ} {g : S → X → ℝ} {q : S → S → ℝ} {Q : Measure Ω}
  [IsProbabilityMeasure Q] {H : Ω → S → ℝ} {u u' u'' : Θ → ℝ → ℝ} {D₁ D₂ D₃ : ℝ}

/-- **The finite-size identity behind (6.14)** (OpenAI, proof of Proposition 6.2). For the Gibbs
measure of `∑ b, u(b_b(σ)) + H(z, σ)`, let `B_N(σ, σ') = N⁻¹ ∑ b, u'(b_b(σ)) u'(b_b(σ'))` and
`C_N(σ) = N⁻¹ ∑ b, (u''(b_b(σ)) - b_b(σ) u'(b_b(σ)))` (the paper's (6.4) and (6.5), with `u = f`).
Then `𝔼⟨C_N(σ¹) + B_N(σ¹, σ¹)⟩ = 𝔼⟨R₁₂ B_N(σ¹, σ²)⟩`: sum the one-pattern identity over the
patterns. -/
theorem integral_patternCorrection_add_patternCovariance_eq
    (hg : IsTypedGaussianField κ ν θ g q) (hq : ∀ s, q s s = 1)
    (hH : ∀ s, Measurable fun z => H z s) (hum : Measurable (uncurry u))
    (hu : ∀ t x, HasDerivAt (u t) (u' t x) x) (hu' : ∀ t x, HasDerivAt (u' t) (u'' t x) x)
    (hu'b : ∀ t x, |u' t x| ≤ D₁) (hu''b : ∀ t x, |u'' t x| ≤ D₂) (N : ℕ) :
    ∫ ω, ∫ s, ((N : ℝ)⁻¹ * ∑ b, (u'' (θ (ω.1 b)) (g s (ω.1 b)) -
        g s (ω.1 b) * u' (θ (ω.1 b)) (g s (ω.1 b))) +
        (N : ℝ)⁻¹ * ∑ b, u' (θ (ω.1 b)) (g s (ω.1 b)) * u' (θ (ω.1 b)) (g s (ω.1 b)))
        ∂typedGibbs[u, θ, g, H, ω] ∂((Measure.pi fun _ : I => κ).prod Q) =
      ∫ ω, ∫ τ : Fin 2 → S, q (τ 0) (τ 1) * ((N : ℝ)⁻¹ *
        ∑ b, u' (θ (ω.1 b)) (g (τ 0) (ω.1 b)) * u' (θ (ω.1 b)) (g (τ 1) (ω.1 b)))
        ∂Measure.pi (fun _ => typedGibbs[u, θ, g, H, ω])
        ∂((Measure.pi fun _ : I => κ).prod Q) := by
  have := hg.isProbabilityMeasure
  have hu'm := (stronglyMeasurable_uncurry_of_hasDerivAt hum.stronglyMeasurable hu).measurable
  have hu''m := (stronglyMeasurable_uncurry_of_hasDerivAt hu'm.stronglyMeasurable hu').measurable
  have hθ := hg.measurable_type
  have hgm := hg.measurable_field
  have hc {w : Θ → ℝ → ℝ} (hw : Measurable (uncurry w)) (b : I) (s : S) :
      Measurable fun ω : (I → X) × Ω => w (θ (ω.1 b)) (g s (ω.1 b)) :=
    hw.comp (by fun_prop : Measurable fun ω : (I → X) × Ω => (θ (ω.1 b), g s (ω.1 b)))
  have hE (s : S) : Measurable fun ω : (I → X) × Ω =>
      ∑ b, u (θ (ω.1 b)) (g s (ω.1 b)) + H ω.2 s :=
    (Finset.measurable_fun_sum _ fun b _ => hc hum b s).add ((hH s).comp measurable_snd)
  -- the Gibbs averages of one pattern are integrable in the disorder
  have key (b : I) := hg.integral_integral_pi_mul_deriv_eq (Q := Q) hH hum hu hu' hu'b hu''b b
  have hA (b : I) : Integrable (fun ω : (I → X) × Ω => ∫ s, (u'' (θ (ω.1 b)) (g s (ω.1 b)) +
      u' (θ (ω.1 b)) (g s (ω.1 b)) ^ 2) ∂typedGibbs[u, θ, g, H, ω])
      ((Measure.pi fun _ => κ).prod Q) :=
    integrable_integral_tilted_of_abs_le (measurable_from_prod_countable_left hE)
      (measurable_from_prod_countable_left fun s => (hc hu''m b s).add ((hc hu'm b s).pow_const 2))
      (M := D₂ + D₁ ^ 2) fun ω s => (abs_add_le _ _).trans (add_le_add (hu''b _ _) (by
        rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hu'b _ _) 2))
  have hY (b : I) : Integrable (fun ω : (I → X) × Ω => ∫ τ : Fin 2 → S, q (τ 0) (τ 1) *
      u' (θ (ω.1 b)) (g (τ 0) (ω.1 b)) * u' (θ (ω.1 b)) (g (τ 1) (ω.1 b)) ∂Measure.pi fun _ =>
        typedGibbs[u, θ, g, H, ω]) ((Measure.pi fun _ => κ).prod Q) :=
    integrable_integral_pi_count_tilted_of_bound _ hE _
      (fun τ => ((hc hu'm b _).const_mul _).mul (hc hu'm b _)) (1 * D₁ * D₁) fun ω τ => by
        have hD := (abs_nonneg _).trans (hu'b (θ (ω.1 b)) 0)
        rw [abs_mul, abs_mul]
        gcongr
        exacts [hg.abs_covariance_le_one hq _ _, hu'b _ _, hu'b _ _]
  -- both sides are `N⁻¹` times a sum over the patterns of Gibbs averages
  have hR (ω : (I → X) × Ω) (τ : Fin 2 → S) : q (τ 0) (τ 1) * ((N : ℝ)⁻¹ *
        ∑ b, u' (θ (ω.1 b)) (g (τ 0) (ω.1 b)) * u' (θ (ω.1 b)) (g (τ 1) (ω.1 b))) =
      (N : ℝ)⁻¹ * ∑ b, q (τ 0) (τ 1) * u' (θ (ω.1 b)) (g (τ 0) (ω.1 b)) *
        u' (θ (ω.1 b)) (g (τ 1) (ω.1 b)) := by
    rw [mul_left_comm, Finset.mul_sum]
    simp only [mul_assoc]
  simp only [patternCorrection_add_eq, hR, integral_const_mul,
    integral_finsetSum _ fun _ _ => Integrable.of_finite,
    integral_sub Integrable.of_finite Integrable.of_finite]
  refine congrArg _ ((integral_finsetSum _ fun b _ => (hA b).sub (key b).1).trans
    ((Finset.sum_congr rfl fun b _ => ?_).trans (integral_finsetSum _ fun b _ => hY b).symm))
  have h := (key b).2
  simp only [hq, one_mul] at h
  rw [integral_sub (hA b) (hY b)] at h
  simp only [Pi.sub_apply]
  rw [integral_sub (hA b) (key b).1, h, sub_sub_cancel]

omit [Nonempty S] [Fintype I] in
/-- A function of the type and of the field of one pattern at one replica is jointly measurable in
the disorder and the replicas. -/
private theorem measurable_comp_typedField {J : Type*} (hθ : Measurable θ)
    (hgm : ∀ s, Measurable (g s)) {w : Θ → ℝ → ℝ} (hw : Measurable (uncurry w)) (b : I) (k : J) :
    Measurable fun p : ((I → X) × Ω) × (J → S) => w (θ (p.1.1 b)) (g (p.2 k) (p.1.1 b)) := by
  have hf : Measurable fun p : ((I → X) × Ω) × (J → S) => g (p.2 k) (p.1.1 b) :=
    (measurable_from_prod_countable_right hgm : Measurable (uncurry g)).comp
      (by fun_prop : Measurable fun p : ((I → X) × Ω) × (J → S) => (p.2 k, p.1.1 b))
  exact hw.comp ((hθ.comp ((measurable_pi_apply b).comp measurable_fst.fst)).prodMk hf)

omit [Nonempty S] in
/-- The covariance `q (σᵏ, σᵏ')` of the fields and the empirical covariance `B_N(σᵏ, σᵏ')` are
jointly measurable in the disorder and the replicas. -/
private theorem measurable_typedCovariance {J : Type*} (hθ : Measurable θ)
    (hgm : ∀ s, Measurable (g s)) (q : S → S → ℝ) (hu'm : Measurable (uncurry u')) (N : ℕ)
    (k k' : J) : Measurable fun p : ((I → X) × Ω) × (J → S) => (q (p.2 k) (p.2 k'), (N : ℝ)⁻¹ *
      ∑ b, u' (θ (p.1.1 b)) (g (p.2 k) (p.1.1 b)) * u' (θ (p.1.1 b)) (g (p.2 k') (p.1.1 b))) :=
  ((measurable_of_countable fun p : S × S => q p.1 p.2).comp (by fun_prop :
    Measurable fun p : ((I → X) × Ω) × (J → S) => (p.2 k, p.2 k'))).prodMk
      ((Finset.measurable_fun_sum _ fun b _ => (measurable_comp_typedField hθ hgm hu'm b k).mul
        (measurable_comp_typedField hθ hgm hu'm b k')).const_mul _)

omit [Nonempty S] in
/-- The correction `C_N(σᵏ)` is jointly measurable in the disorder and the replicas. -/
private theorem measurable_typedCorrection {J : Type*} (hθ : Measurable θ)
    (hgm : ∀ s, Measurable (g s)) (hu'm : Measurable (uncurry u'))
    (hu''m : Measurable (uncurry u'')) (N : ℕ) (k : J) :
    Measurable fun p : ((I → X) × Ω) × (J → S) => (N : ℝ)⁻¹ *
      ∑ b, (u'' (θ (p.1.1 b)) (g (p.2 k) (p.1.1 b)) -
        g (p.2 k) (p.1.1 b) * u' (θ (p.1.1 b)) (g (p.2 k) (p.1.1 b))) :=
  (Finset.measurable_fun_sum _ fun b _ => (measurable_comp_typedField hθ hgm hu''m b k).sub
    ((measurable_comp_typedField hθ hgm (w := fun _ x => x) measurable_snd b k).mul
      (measurable_comp_typedField hθ hgm hu'm b k))).const_mul _

omit [Nonempty S] in
/-- The sampled arrays are jointly measurable in the disorder and the replicas. -/
theorem measurable_typedArray (hθ : Measurable θ) (hgm : ∀ s, Measurable (g s)) (q : S → S → ℝ)
    (hu'm : Measurable (uncurry u')) (hu''m : Measurable (uncurry u'')) (N : ℕ) :
    Measurable (uncurry fun (ω : (I → X) × Ω) (σ : ℕ → S) =>
      typedArray[N, q, θ, g, u', u'', ω.1, σ]) :=
  (measurable_pi_iff.2 fun k => measurable_pi_iff.2 fun k' =>
    measurable_typedCovariance hθ hgm q hu'm N k k').prodMk
      (measurable_pi_iff.2 fun k => measurable_typedCorrection hθ hgm hu'm hu''m N k)

/-- **The exact identity behind (6.14), for the law of the sampled arrays.** Let `Λ` be the law of
the sampled arrays for the energy `∑_b u(b_b(σ)) + H(z, σ)` and infinitely many replicas. Then
`𝔼[C₁ + B₁₁] = 𝔼[R₁₂ B₁₂]` under `Λ`: this is
`integral_patternCorrection_add_patternCovariance_eq`, read on the arrays. Besides its
hypotheses, `x u'(x)` is bounded, which holds when `u'` has compact support. -/
theorem integral_patternArray_correction_add_covariance_eq
    (hg : IsTypedGaussianField κ ν θ g q) (hq : ∀ s, q s s = 1)
    (hH : ∀ s, Measurable fun z => H z s) (hum : Measurable (uncurry u))
    (hu : ∀ t x, HasDerivAt (u t) (u' t x) x) (hu' : ∀ t x, HasDerivAt (u' t) (u'' t x) x)
    (hu'b : ∀ t x, |u' t x| ≤ D₁) (hu''b : ∀ t x, |u'' t x| ≤ D₂)
    (hxu' : ∀ t x, |x * u' t x| ≤ D₃) (N : ℕ) :
    ∫ X, (X.2 0 + (X.1 0 0).2) ∂(((Measure.pi fun _ : I => κ).prod Q).bind fun ω =>
      (Measure.infinitePi fun _ : ℕ => typedGibbs[u, θ, g, H, ω]).map fun σ =>
        typedArray[N, q, θ, g, u', u'', ω.1, σ]) =
      ∫ X, (X.1 0 1).1 * (X.1 0 1).2 ∂(((Measure.pi fun _ : I => κ).prod Q).bind fun ω =>
        (Measure.infinitePi fun _ : ℕ => typedGibbs[u, θ, g, H, ω]).map fun σ =>
          typedArray[N, q, θ, g, u', u'', ω.1, σ]) := by
  have := hg.isProbabilityMeasure
  have hu'm := (stronglyMeasurable_uncurry_of_hasDerivAt hum.stronglyMeasurable hu).measurable
  have hu''m := (stronglyMeasurable_uncurry_of_hasDerivAt hu'm.stronglyMeasurable hu').measurable
  have hG := measurable_typedGibbs (I := I) hum hg.measurable_type hg.measurable_field hH
  have hΦ := measurable_typedArray (Ω := Ω) (I := I) hg.measurable_type hg.measurable_field q hu'm
    hu''m N
  have hC := measurable_typedCorrection (Ω := Ω) (I := I) hg.measurable_type hg.measurable_field
    hu'm hu''m N (0 : Fin 2)
  have hB := measurable_typedCovariance (Ω := Ω) (I := I) hg.measurable_type hg.measurable_field q
    hu'm N (0 : Fin 2)
  rw [Measure.integral_bind_map_infinitePi_comp hG (S := Fin 2) (e := Fin.val) Fin.val_injective
      hΦ (h := fun X : (ℕ → ℕ → ℝ × ℝ) × (ℕ → ℝ) => X.2 0 + (X.1 0 0).2)
      (by fun_prop : Measurable _).stronglyMeasurable
      (g := fun ω τ => (N : ℝ)⁻¹ * ∑ b, (u'' (θ (ω.1 b)) (g (τ 0) (ω.1 b)) -
          g (τ 0) (ω.1 b) * u' (θ (ω.1 b)) (g (τ 0) (ω.1 b))) +
        (N : ℝ)⁻¹ * ∑ b, u' (θ (ω.1 b)) (g (τ 0) (ω.1 b)) * u' (θ (ω.1 b)) (g (τ 0) (ω.1 b)))
      (hC.add (hB 0).snd).stronglyMeasurable (fun _ _ => rfl)
      fun ω τ => abs_patternCorrection_add_le N (fun _ => hu'b _ _) (fun _ => hu''b _ _)
        fun _ => hxu' _ _,
    Measure.integral_bind_map_infinitePi_comp hG (S := Fin 2) (e := Fin.val) Fin.val_injective
      hΦ (h := fun X : (ℕ → ℕ → ℝ × ℝ) × (ℕ → ℝ) => (X.1 0 1).1 * (X.1 0 1).2)
      (by fun_prop : Measurable _).stronglyMeasurable
      (g := fun ω τ => q (τ 0) (τ 1) * ((N : ℝ)⁻¹ *
        ∑ b, u' (θ (ω.1 b)) (g (τ 0) (ω.1 b)) * u' (θ (ω.1 b)) (g (τ 1) (ω.1 b))))
      ((hB 1).fst.mul (hB 1).snd).stronglyMeasurable (fun _ _ => rfl)
      fun ω τ => abs_mul_patternCovariance_le N (hg.abs_covariance_le_one hq _ _)
        (fun _ => hu'b _ _) fun _ => hu'b _ _,
    ← integral_patternCorrection_add_patternCovariance_eq hg hq hH hum hu hu' hu'b hu''b]
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  exact integral_comp_eval (X := fun _ : Fin 2 => S) (μ := fun _ => _) (i := 0)
    (f := fun s : S => (N : ℝ)⁻¹ * ∑ b, (u'' (θ (ω.1 b)) (g s (ω.1 b)) -
          g s (ω.1 b) * u' (θ (ω.1 b)) (g s (ω.1 b))) +
        (N : ℝ)⁻¹ * ∑ b, u' (θ (ω.1 b)) (g s (ω.1 b)) * u' (θ (ω.1 b)) (g s (ω.1 b)))
    (measurable_of_countable _).aestronglyMeasurable

end FiniteSystem

/-- **The identity behind (6.14) in the array limit.** Along a filter, let `Λ i` be the laws of the
sampled arrays of systems of size `N i` with `M i` patterns, with `M i / N i` eventually bounded,
and let `Λ i → Λ'` weakly. Then `𝔼[C₁ + B₁₁] = 𝔼[R₁₂ B₁₂]` under `Λ'`. This is the hypothesis on
`C + B_d` of `ProbabilityTheory.ae_eq_of_moments_and_add_eq_integral`. -/
theorem integral_patternArray_correction_add_covariance_eq_of_tendsto {ι Θ : Type*}
    [MeasurableSpace Θ] {l : Filter ι} [l.NeBot] {X S Ω : ι → Type*} [∀ i, MeasurableSpace (X i)]
    [∀ i, Finite (S i)] [∀ i, Nonempty (S i)] [∀ i, MeasurableSpace (S i)]
    [∀ i, DiscreteMeasurableSpace (S i)] [∀ i, MeasurableSpace (Ω i)] {κ : ∀ i, Measure (X i)}
    {ν : ι → Measure Θ} {θ : ∀ i, X i → Θ} {g : ∀ i, S i → X i → ℝ} {q : ∀ i, S i → S i → ℝ}
    (hg : ∀ i, IsTypedGaussianField (κ i) (ν i) (θ i) (g i) (q i))
    (hq : ∀ᶠ i in l, ∀ s, q i s s = 1) {Q : ∀ i, Measure (Ω i)}
    [∀ i, IsProbabilityMeasure (Q i)] {N M : ι → ℕ} {H : ∀ i, Ω i → S i → ℝ}
    (hH : ∀ i s, Measurable fun z => H i z s) {u u' u'' : Θ → ℝ → ℝ} (hum : Measurable (uncurry u))
    (hu : ∀ t x, HasDerivAt (u t) (u' t x) x) (hu' : ∀ t x, HasDerivAt (u' t) (u'' t x) x)
    {D₁ D₂ D₃ : ℝ} (hu'b : ∀ t x, |u' t x| ≤ D₁) (hu''b : ∀ t x, |u'' t x| ≤ D₂)
    (hxu' : ∀ t x, |x * u' t x| ≤ D₃) {A : ℝ} (hMN : ∀ᶠ i in l, (M i : ℝ) / N i ≤ A)
    {Λ : ι → ProbabilityMeasure ((ℕ → ℕ → ℝ × ℝ) × (ℕ → ℝ))}
    {Λ' : ProbabilityMeasure ((ℕ → ℕ → ℝ × ℝ) × (ℕ → ℝ))}
    (hΛ : ∀ i, (Λ i : Measure ((ℕ → ℕ → ℝ × ℝ) × (ℕ → ℝ))) =
      ((Measure.pi fun _ : Fin (M i) => κ i).prod (Q i)).bind fun ω =>
        (Measure.infinitePi fun _ : ℕ => typedGibbs[u, θ i, g i, H i, ω]).map fun σ =>
          typedArray[N i, q i, θ i, g i, u', u'', ω.1, σ])
    (hlim : Tendsto Λ l (𝓝 Λ')) :
    ∫ X, (X.2 0 + (X.1 0 0).2) ∂(Λ' : Measure ((ℕ → ℕ → ℝ × ℝ) × (ℕ → ℝ))) =
      ∫ X, (X.1 0 1).1 * (X.1 0 1).2 ∂(Λ' : Measure ((ℕ → ℕ → ℝ × ℝ) × (ℕ → ℝ))) := by
  have hu'm := (stronglyMeasurable_uncurry_of_hasDerivAt hum.stronglyMeasurable hu).measurable
  have hu''m := (stronglyMeasurable_uncurry_of_hasDerivAt hu'm.stronglyMeasurable hu').measurable
  obtain ⟨i₀⟩ := l.nonempty_of_neBot
  have := (hg i₀).isProbabilityMeasure_type
  obtain ⟨t₀⟩ := (ν i₀).nonempty_of_neZero
  have hD₁ : 0 ≤ D₁ * D₁ := mul_self_nonneg _
  have hD₂₃ : 0 ≤ D₂ + D₃ := add_nonneg ((abs_nonneg _).trans (hu''b t₀ 0))
    ((abs_nonneg _).trans (hxu' t₀ 0))
  -- `N⁻¹ M c ≤ A c` for `c ≥ 0`, eventually
  have hle {c : ℝ} (hc : 0 ≤ c) :
      ∀ᶠ i in l, ((N i : ℝ))⁻¹ * Fintype.card (Fin (M i)) * c ≤ A * c :=
    hMN.mono fun i hi => mul_le_mul_of_nonneg_right (by
      rwa [Fintype.card_fin, inv_mul_eq_div]) hc
  -- almost sure bounds of the two observables under `Λ i`, from bounds at every sample
  have hae (i : ι) {h : (ℕ → ℕ → ℝ × ℝ) × (ℕ → ℝ) → ℝ} (hh : Continuous h) {K : ℝ}
      (hK : ∀ (ω : (Fin (M i) → X i) × Ω i) (σ : ℕ → S i),
        |h typedArray[N i, q i, θ i, g i, u', u'', ω.1, σ]| ≤ K) :
      ∀ᵐ X ∂(Λ i : Measure ((ℕ → ℕ → ℝ × ℝ) × (ℕ → ℝ))), |h X| ≤ K := by
    rw [hΛ i]
    exact (Measure.ae_bind_map_iff (Measure.measurable_infinitePi_const (measurable_typedGibbs hum
        (hg i).measurable_type (hg i).measurable_field (hH i)))
      (measurable_typedArray (hg i).measurable_type (hg i).measurable_field _ hu'm hu''m _)
      (measurableSet_le hh.abs.measurable measurable_const)).2
        (.of_forall fun ω => .of_forall (hK ω))
  refine ProbabilityMeasure.integral_eq_of_tendsto_integral_sub hlim (by fun_prop) (by fun_prop)
    ((hle hD₂₃).and (hle hD₁) |>.mono fun i hi => (hae i (by fun_prop) fun ω σ =>
      abs_patternCorrection_add_le _ (fun _ => hu'b _ _) (fun _ => hu''b _ _)
        fun _ => hxu' _ _).mono fun X hX => hX.trans (add_le_add hi.1 hi.2))
    ((hle hD₁).and hq |>.mono fun i hi => (hae i (by fun_prop) fun ω σ =>
      abs_mul_patternCovariance_le _ ((hg i).abs_covariance_le_one hi.2 _ _)
        (fun _ => hu'b _ _) fun _ => hu'b _ _).mono fun X hX => hX.trans hi.1) ?_
  refine tendsto_const_nhds.congr' (hq.mono fun i hqi => ?_)
  dsimp only
  rw [hΛ i, integral_patternArray_correction_add_covariance_eq (hg i) hqi (hH i) hum hu hu' hu'b
    hu''b hxu', sub_self]

/-! ### The perceptron with one activation -/

open scoped Matrix IsingPerturbation

/-- The fields of a standard Gaussian pattern at the configurations of `N` Ising spins are a
Gaussian field whose covariance is the overlap. There is one type. -/
theorem isTypedGaussianField_patternField (N : ℕ) :
    IsTypedGaussianField (Measure.pi fun _ : Fin N => gaussianReal 0 1) (Measure.dirac ())
      (fun _ => ()) (fun (σ : Fin N → ℤˣ) x => patternField[N, σ, x])
      fun σ σ' => overlap[N, σ, σ'] :=
  isTypedGaussianField_const (fun σ => by fun_prop) (isGaussianProcess_patternField N)
    (fun σ => integral_dotProduct_pi_gaussianReal _) integral_patternField_mul_patternField ()

/-- The sampled arrays of Proposition 6.2 of the paper for the perceptron with one activation, for
the patterns `x` and the replicas `σ`: the two-replica array of the overlaps `R(σᵏ, σᵏ')` and of the
empirical covariances `B_N(σᵏ, σᵏ') = N⁻¹ ∑_a u'(b_a(σᵏ)) u'(b_a(σᵏ'))`, and the one-replica array
of the corrections `C_N(σᵏ) = N⁻¹ ∑_a (u''(b_a(σᵏ)) - b_a(σᵏ) u'(b_a(σᵏ)))`, with `u = f` in the
paper. It is the array `typedArray` for the field of `isTypedGaussianField_patternField`. -/
scoped notation "patternArray[" N ", " u' ", " u'' ", " x ", " σ "]" =>
  (((fun k k' => (overlap[N, σ k, σ k'], ((N : ℕ) : ℝ)⁻¹ *
      ∑ a, u' patternField[N, σ k, x a] * u' patternField[N, σ k', x a])),
    fun k => ((N : ℕ) : ℝ)⁻¹ * ∑ a, (u'' patternField[N, σ k, x a] -
      patternField[N, σ k, x a] * u' patternField[N, σ k, x a])) : (ℕ → ℕ → ℝ × ℝ) × (ℕ → ℝ))

end SpinGlasses
