/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Units
public import LeanMachineLearning.SpinGlasses.Panchenko.ParisiFormula.ParisiFunctionalOfLaw
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Tilted
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import LeanMachineLearning.ForMathlib.Analysis.Convex.DerivConvergence
import LeanMachineLearning.ForMathlib.LinearAlgebra.Matrix.PosSemidef
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Replica.FiniteReplicaTilted
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.GaussianGram
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.IntegrationByParts.GaussianVector
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.StandardVector.GaussianPiLinearForm
import LeanMachineLearning.ForMathlib.Probability.Gibbs.Gaussian.CovarianceDependence
import LeanMachineLearning.SpinGlasses.EdwardsAnderson.CompleteGraph
import LeanMachineLearning.SpinGlasses.EdwardsAnderson.LinkOverlap
import LeanMachineLearning.SpinGlasses.EdwardsAnderson.LongRange
import LeanMachineLearning.SpinGlasses.Talagrand.ATLine.ReplicaSymmetryBreaking
import LeanMachineLearning.SpinGlasses.Talagrand.BeyondATLine.SKZeroFieldOverlap
import TauCeti.Algebra.Ring.Int.Units
import TauCeti.Analysis.Convex.Function.Topology
import TauCeti.LinearAlgebra.Matrix.PosSemidef
import TauCeti.Probability.Distributions.Gaussian.Multivariate

/-!
# The overlap of a spin glass with spread-out couplings and a weak mean-field term

Consider spin glasses with the variances `β² w` of the couplings, as in
`LeanMachineLearning.SpinGlasses.EdwardsAnderson.LongRange`: for example the Edwards–Anderson model
on graphs of large degree, or power-law couplings. The free energy converges to that of the
Sherrington–Kirkpatrick model, but this does not determine the overlap `R` of two replicas. We add
to the energy an independent Sherrington–Kirkpatrick energy of the strength `λ ≠ 0`. Then the mean
of `R²` converges to the second moment of the Parisi measure of the Sherrington–Kirkpatrick model at
the inverse temperature `√(β² + λ²)`. If afterwards `λ → 0`, then this limit converges to the second
moment at `β`, which is positive if and only if `β² > 1`.

The order of the limits matters: nothing is proved here about the model with `λ = 0`.

## Main results

* `SpinGlasses.tendsto_integral_sq_overlap_of_tendsto_sum_sq`: the limit of the mean of `R²`.
* `SpinGlasses.tendsto_integral_sq_overlap_couplings`: the same for explicit couplings.
* `SpinGlasses.tendsto_integral_sq_parisiMeasure_sk`: the second moment of the Parisi measure of the
  Sherrington–Kirkpatrick model is continuous in the inverse temperature.
* `SpinGlasses.tendsto_integral_sq_parisiMeasure_sk_add_sq`: the limit `λ → 0`.

## References

* [E. Marinari, J.-C. Mourrat, G. Parisi, *The Edwards-Anderson model in large dimension*,
  arXiv:2612.39737, 2026], for the free energy without the additional term.
* [D. Panchenko, *The Sherrington-Kirkpatrick Model*, Springer, 2013], Section 3.7, for the
  derivative of the free energy in the strength of a term.
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology Set

namespace SpinGlasses

/-- The Parisi value of the Sherrington–Kirkpatrick model at the inverse temperature `β`. -/
local notation "𝓟[" β "]" =>
  parisiInfimum (fun x => β ^ 2 * x) fun x => x * (β ^ 2 * x) - β ^ 2 / 2 * x ^ 2

/-- The value of the Parisi functional of the Sherrington–Kirkpatrick model at the law `μ`. -/
local notation "𝓟[" β ", " μ "]" => parisiFunctionalOfLaw (fun x => Real.log (2 * Real.cosh x))
  (fun x => β ^ 2 * x) (fun x => x * (β ^ 2 * x) - β ^ 2 / 2 * x ^ 2) μ

section Variances

variable {V : Type*} [Fintype V]

/-- The mixture of the variances `w` with the constant variances `1 / N` inherits the assumptions on
`w`, and the sums of the squares of its rows are not larger. -/
private theorem mixture_with_constant_variances [Nonempty V] {w : V → V → ℝ}
    (hsymm : ∀ a b, w a b = w b a) (h0 : ∀ a b, 0 ≤ w a b) (h1 : ∀ a, ∑ b, w a b = 1)
    (htr : ∀ a b, ∃ π : Equiv.Perm V, π a = b ∧ ∀ c d, w (π c) (π d) = w c d) {s : ℝ}
    (hs : ∀ a, ∑ b, w a b ^ 2 ≤ s) {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) {w' : V → V → ℝ}
    (hw' : ∀ a b, w' a b = p * w a b + (1 - p) * (Fintype.card V : ℝ)⁻¹) :
    (∀ a b, w' a b = w' b a) ∧ (∀ a b, 0 ≤ w' a b) ∧ (∀ a, ∑ b, w' a b = 1) ∧
      (∀ a b, ∃ π : Equiv.Perm V, π a = b ∧ ∀ c d, w' (π c) (π d) = w' c d) ∧
        ∀ a, ∑ b, w' a b ^ 2 ≤ s := by
  have hN : (0 : ℝ) < Fintype.card V := by positivity
  have hp' : 0 ≤ 1 - p := sub_nonneg.2 hp.2
  refine ⟨fun a b => by rw [hw', hw', hsymm], fun a b => ?_, fun a => ?_, fun a b => ?_,
    fun a => ?_⟩
  · rw [hw']
    exact add_nonneg (mul_nonneg hp.1 (h0 a b)) (mul_nonneg hp' (by positivity))
  · simp only [hw', Finset.sum_add_distrib, ← Finset.mul_sum, h1, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀ hN.ne']
    ring
  · obtain ⟨π, hπ, h⟩ := htr a b
    exact ⟨π, hπ, fun c d => by rw [hw', hw', h]⟩
  · -- the square is convex, and `1 / N ≤ s`
    have h2 : (Fintype.card V : ℝ)⁻¹ ≤ s :=
      (inv_le_iff_one_le_mul₀' hN).2 (one_le_card_mul_of_sum_sq_le (h1 a) (hs a))
    have h3 (b : V) : w' a b ^ 2 ≤ p * w a b ^ 2 + (1 - p) * (Fintype.card V : ℝ)⁻¹ ^ 2 := by
      rw [hw']
      simpa only [smul_eq_mul] using (even_two.convexOn_pow (𝕜 := ℝ)).2 (mem_univ (w a b))
        (mem_univ (Fintype.card V : ℝ)⁻¹) hp.1 hp' (add_sub_cancel _ _)
    refine (Finset.sum_le_sum fun b _ => h3 b).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have h4 : (Fintype.card V : ℝ) * ((1 - p) * (Fintype.card V : ℝ)⁻¹ ^ 2) =
        (1 - p) * (Fintype.card V : ℝ)⁻¹ := by field_simp
    rw [h4]
    linarith [mul_le_mul_of_nonneg_left (hs a) hp.1, mul_le_mul_of_nonneg_left h2 hp']

/-- The covariance of an energy with nonnegative variances of the couplings is positive
semidefinite. -/
private theorem posSemidef_sum_sum_mul_spins {m : V → V → ℝ}
    (hm : ∀ a b, 0 ≤ m a b) {c : ℝ} (hc : 0 ≤ c) :
    (Matrix.of fun σ τ : V → ℤˣ => c + ∑ a, ∑ b, m a b * (((σ a : ℤ) : ℝ) * ((σ b : ℤ) : ℝ) *
      ((τ a : ℤ) : ℝ) * ((τ b : ℤ) : ℝ))).PosSemidef := by
  have h := (Matrix.posSemidef_of_const_mul_dotProduct (fun (_ : V → ℤˣ) (_ : Unit) => (1 : ℝ))
    hc).add (Matrix.posSemidef_of_const_mul_dotProduct (fun (σ : V → ℤˣ) (p : V × V) =>
      √(m p.1 p.2) * (((σ p.1 : ℤ) : ℝ) * ((σ p.2 : ℤ) : ℝ))) zero_le_one)
  convert h using 1
  ext σ τ
  simp only [Matrix.of_apply, Matrix.add_apply, dotProduct, Fintype.sum_prod_type, one_mul,
    Finset.univ_unique, Finset.sum_const, Finset.card_singleton, one_smul, mul_one]
  refine congrArg (c + ·) (Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_)
  linear_combination -(((σ a : ℤ) : ℝ) * ((σ b : ℤ) : ℝ) * ((τ a : ℤ) : ℝ) * ((τ b : ℤ) : ℝ)) *
    Real.mul_self_sqrt (hm a b)

/-- The square of the overlap as a double sum. -/
private theorem card_mul_sq_overlap_eq [Nonempty V] (σ τ : V → ℤˣ) :
    (Fintype.card V : ℝ) * ((Fintype.card V : ℝ)⁻¹ *
      ∑ a, ((σ a : ℤ) : ℝ) * ((τ a : ℤ) : ℝ)) ^ 2 =
        ∑ a, ∑ b, (Fintype.card V : ℝ)⁻¹ * (((σ a : ℤ) : ℝ) * ((σ b : ℤ) : ℝ) *
          ((τ a : ℤ) : ℝ) * ((τ b : ℤ) : ℝ)) := by
  have hN : (Fintype.card V : ℝ) ≠ 0 := by positivity
  have h : (∑ a, ((σ a : ℤ) : ℝ) * ((τ a : ℤ) : ℝ)) ^ 2 = ∑ a, ∑ b, ((σ a : ℤ) : ℝ) *
      ((σ b : ℤ) : ℝ) * ((τ a : ℤ) : ℝ) * ((τ b : ℤ) : ℝ) := by
    rw [sq, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  simp only [← Finset.mul_sum, ← h]
  field_simp

end Variances

/-- The derivative of the Parisi value at `√(β² + Λ²)` in the strength `Λ` of the additional term.
-/
private theorem hasDerivAt_parisiInfimum_sk_sqrt_add_sq {β Λ : ℝ} (hΛ : Λ ≠ 0)
    {μ : Measure (Icc (0 : ℝ) 1)} [IsProbabilityMeasure μ]
    (hμ : 𝓟[√(β ^ 2 + Λ ^ 2), μ] = 𝓟[√(β ^ 2 + Λ ^ 2)]) :
    HasDerivAt (fun x : ℝ => 𝓟[√(β ^ 2 + x ^ 2)]) (Λ / 2 * (1 - ∫ x, (x : ℝ) ^ 2 ∂μ)) Λ := by
  have hb : 0 < β ^ 2 + Λ ^ 2 := by positivity
  have h := ((hasDerivAt_pow 2 Λ).const_add (β ^ 2)).sqrt hb.ne'
  refine ((hasDerivAt_parisiInfimum_sk hμ).comp Λ h).congr_deriv ?_
  have : √(β ^ 2 + Λ ^ 2) ≠ 0 := by positivity
  field_simp
  norm_num
  ring

/-- The free energy with the additional mean-field term, in the form in which the derivative in the
strength `x` of the term is taken. -/
private theorem tendsto_integral_log_sum_exp_add_meanField {ι : Type*} {l : Filter ι}
    {W : ι → Type*} [∀ i, Fintype (W i)] [∀ i, DecidableEq (W i)] [∀ i, Nonempty (W i)]
    {w : ∀ i, W i → W i → ℝ} {s : ι → ℝ} {β : ℝ}
    (hw : ∀ᶠ i in l, (∀ a b, w i a b = w i b a) ∧ (∀ a b, 0 ≤ w i a b) ∧
      (∀ a, ∑ b, w i a b = 1) ∧
      (∀ a b, ∃ π : Equiv.Perm (W i), π a = b ∧ ∀ c d, w i (π c) (π d) = w i c d) ∧
        ∀ a, ∑ b, w i a b ^ 2 ≤ s i) (hs0 : Tendsto s l (𝓝 0)) {c : ι → ℝ}
    {D C : ∀ i, Matrix (W i → ℤˣ) (W i → ℤˣ) ℝ} (hD : ∀ i, (D i).PosSemidef)
    (hC : ∀ i, (C i).PosSemidef)
    (hDe : ∀ᶠ i in l, ∀ σ τ, D i σ τ = c i + β ^ 2 / 2 * ∑ a, ∑ b, w i a b *
      (((σ a : ℤ) : ℝ) * ((σ b : ℤ) : ℝ) * ((τ a : ℤ) : ℝ) * ((τ b : ℤ) : ℝ)))
    (hCe : ∀ i σ τ, C i σ τ = 2⁻¹ * ((Fintype.card (W i) : ℝ)⁻¹ *
      ∑ a, ((σ a : ℤ) : ℝ) * ((τ a : ℤ) : ℝ)) ^ 2) (x : ℝ) :
    Tendsto (fun i => (∫ ω, Real.log (∑ σ, Real.exp (ω σ))
      ∂multivariateGaussian 0 (D i + (x ^ 2 * Fintype.card (W i)) • C i)) / Fintype.card (W i)) l
        (𝓝 𝓟[√(β ^ 2 + x ^ 2)]) := by
  have hb : √(β ^ 2 + x ^ 2) ^ 2 = β ^ 2 + x ^ 2 := Real.sq_sqrt (by positivity)
  obtain ⟨p, hp, hpβ, hpx⟩ : ∃ p ∈ Icc (0 : ℝ) 1, (β ^ 2 + x ^ 2) * p = β ^ 2 ∧
      (β ^ 2 + x ^ 2) * (1 - p) = x ^ 2 := by
    rcases eq_or_ne (β ^ 2 + x ^ 2) 0 with h | h
    · have h1 : β ^ 2 = 0 := by linarith [sq_nonneg β, sq_nonneg x]
      have h2 : x ^ 2 = 0 := by linarith [sq_nonneg β, sq_nonneg x]
      exact ⟨1, right_mem_Icc.2 zero_le_one, by rw [h, h1, zero_mul], by rw [h, h2, zero_mul]⟩
    · refine ⟨β ^ 2 / (β ^ 2 + x ^ 2), ⟨by positivity, div_le_one_of_le₀ (by linarith [sq_nonneg x])
        (by positivity)⟩, mul_div_cancel₀ _ h, ?_⟩
      rw [mul_sub, mul_div_cancel₀ _ h]
      ring
  set w' : ∀ i, W i → W i → ℝ := fun i a b => p * w i a b + (1 - p) * (Fintype.card (W i) : ℝ)⁻¹
  have hw' : ∀ᶠ i in l, _ := hw.mono fun i h => mixture_with_constant_variances h.1 h.2.1 h.2.2.1
    h.2.2.2.1 h.2.2.2.2 hp (w' := w' i) fun _ _ => rfl
  have hPS (i : ι) : (D i + (x ^ 2 * Fintype.card (W i)) • C i).PosSemidef :=
    (hD i).add ((hC i).smul (by positivity))
  have key := tendsto_integral_log_sum_exp_of_tendsto_sum_sq (β := √(β ^ 2 + x ^ 2)) (c := c)
    (hw'.mono fun i h => h.1) (hw'.mono fun i h => h.2.1) (hw'.mono fun i h => h.2.2.1)
    (hw'.mono fun i h => h.2.2.2.1) (hw'.mono fun i h => h.2.2.2.2) hs0
    (P := fun i => multivariateGaussian 0 (D i + (x ^ 2 * Fintype.card (W i)) • C i))
    (H := fun i ω σ => ω σ) (.of_forall fun i => hasGaussianLaw_ofLp_multivariateGaussian _)
    (.of_forall fun i => TauCeti.Probability.integral_eval_multivariateGaussian 0 _) ?_
  · simpa only [div_eq_inv_mul] using key
  filter_upwards [hDe] with i hDe σ τ
  rw [integral_mul_eval_multivariateGaussian (hPS i), Matrix.add_apply, Matrix.smul_apply,
    smul_eq_mul, hDe, hCe, hb]
  have h := card_mul_sq_overlap_eq σ τ
  have h2 : ∑ a, ∑ b, w' i a b * (((σ a : ℤ) : ℝ) * ((σ b : ℤ) : ℝ) * ((τ a : ℤ) : ℝ) *
      ((τ b : ℤ) : ℝ)) = p * ∑ a, ∑ b, w i a b * (((σ a : ℤ) : ℝ) * ((σ b : ℤ) : ℝ) *
        ((τ a : ℤ) : ℝ) * ((τ b : ℤ) : ℝ)) + (1 - p) * ∑ a, ∑ b, (Fintype.card (W i) : ℝ)⁻¹ *
          (((σ a : ℤ) : ℝ) * ((σ b : ℤ) : ℝ) * ((τ a : ℤ) : ℝ) * ((τ b : ℤ) : ℝ)) := by
    simp only [w', add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
  rw [h2, ← h]
  linear_combination -(2⁻¹ * ∑ a, ∑ b, w i a b * (((σ a : ℤ) : ℝ) * ((σ b : ℤ) : ℝ) *
    ((τ a : ℤ) : ℝ) * ((τ b : ℤ) : ℝ))) * hpβ - (2⁻¹ * (Fintype.card (W i) *
      ((Fintype.card (W i) : ℝ)⁻¹ * ∑ a, ((σ a : ℤ) : ℝ) * ((τ a : ℤ) : ℝ)) ^ 2)) * hpx

/-- **The overlap with an additional mean-field term.** For each `i` let `w i ≥ 0` be a symmetric
matrix with rows of sum `1` that is preserved by a transitive group of permutations, and let the
sums of the squares of the rows tend to `0`. Let `H i` be a centred Gaussian energy with the
covariance `c i + β² / 2 ∑ w i a b σ_a σ_b τ_a τ_b + λ² N R(σ, τ)² / 2`, where `R` is the overlap:
the last term belongs to an independent Sherrington–Kirkpatrick energy of the strength `λ`. If
`λ ≠ 0`, then the mean of the square of the overlap of two replicas converges to the second moment
of the Parisi measure `μ` of the Sherrington–Kirkpatrick model at the inverse temperature
`√(β² + λ²)`. -/
theorem tendsto_integral_sq_overlap_of_tendsto_sum_sq {ι : Type*} {l : Filter ι} {W : ι → Type*}
    [∀ i, Fintype (W i)] [∀ i, Nonempty (W i)] {w : ∀ i, W i → W i → ℝ}
    {s c : ι → ℝ} {β Λ : ℝ} (hΛ : Λ ≠ 0)
    (hsymm : ∀ᶠ i in l, ∀ a b, w i a b = w i b a) (h0 : ∀ᶠ i in l, ∀ a b, 0 ≤ w i a b)
    (h1 : ∀ᶠ i in l, ∀ a, ∑ b, w i a b = 1)
    (htr : ∀ᶠ i in l, ∀ a b, ∃ π : Equiv.Perm (W i), π a = b ∧ ∀ c d, w i (π c) (π d) = w i c d)
    (hs : ∀ᶠ i in l, ∀ a, ∑ b, w i a b ^ 2 ≤ s i) (hs0 : Tendsto s l (𝓝 0))
    (hc : ∀ᶠ i in l, 0 ≤ c i) {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    {P : ∀ i, Measure (Ω i)} {H : ∀ i, Ω i → (W i → ℤˣ) → ℝ}
    (hH : ∀ᶠ i in l, HasGaussianLaw (fun ω σ => H i ω σ) (P i))
    (hH0 : ∀ᶠ i in l, ∀ σ, ∫ ω, H i ω σ ∂P i = 0)
    (hHc : ∀ᶠ i in l, ∀ σ τ, ∫ ω, H i ω σ * H i ω τ ∂P i = c i + β ^ 2 / 2 *
      (∑ a, ∑ b, w i a b * (((σ a : ℤ) : ℝ) * ((σ b : ℤ) : ℝ) * ((τ a : ℤ) : ℝ) *
        ((τ b : ℤ) : ℝ))) + Λ ^ 2 / 2 * (Fintype.card (W i) * ((Fintype.card (W i) : ℝ)⁻¹ *
          ∑ a, ((σ a : ℤ) : ℝ) * ((τ a : ℤ) : ℝ)) ^ 2))
    {μ : Measure (Icc (0 : ℝ) 1)} [IsProbabilityMeasure μ]
    (hμ : 𝓟[√(β ^ 2 + Λ ^ 2), μ] = 𝓟[√(β ^ 2 + Λ ^ 2)]) :
    Tendsto (fun i => ∫ ω, ∫ x : Fin 2 → W i → ℤˣ, ((Fintype.card (W i) : ℝ)⁻¹ *
      ∑ a, ((x 0 a : ℤ) : ℝ) * ((x 1 a : ℤ) : ℝ)) ^ 2
        ∂(Measure.pi fun _ : Fin 2 => Measure.count.tilted (H i ω)) ∂P i) l
          (𝓝 (∫ x, (x : ℝ) ^ 2 ∂μ)) := by
  classical
  -- the covariances of the two parts of the energy
  obtain ⟨D, hD, hDe⟩ : ∃ D : ∀ i, Matrix (W i → ℤˣ) (W i → ℤˣ) ℝ, (∀ i, (D i).PosSemidef) ∧
      ∀ i σ τ, D i σ τ = |c i| + ∑ a, ∑ b, β ^ 2 / 2 * |w i a b| *
        (((σ a : ℤ) : ℝ) * ((σ b : ℤ) : ℝ) * ((τ a : ℤ) : ℝ) * ((τ b : ℤ) : ℝ)) :=
    ⟨_, fun i => posSemidef_sum_sum_mul_spins (fun a b => by positivity) (abs_nonneg _),
      fun _ _ _ => rfl⟩
  obtain ⟨C, hC, hCe⟩ : ∃ C : ∀ i, Matrix (W i → ℤˣ) (W i → ℤˣ) ℝ, (∀ i, (C i).PosSemidef) ∧
      ∀ i σ τ, C i σ τ = 2⁻¹ * ((Fintype.card (W i) : ℝ)⁻¹ *
        ∑ a, ((σ a : ℤ) : ℝ) * ((τ a : ℤ) : ℝ)) ^ 2 :=
    ⟨_, fun i => ((Matrix.posSemidef_of_const_mul_dotProduct (fun (σ : W i → ℤˣ) a =>
      ((σ a : ℤ) : ℝ)) (c := (Fintype.card (W i) : ℝ)⁻¹) (by positivity)).hadamard_pow 2).smul
        (by positivity : (0 : ℝ) ≤ 2⁻¹), fun _ _ _ => rfl⟩
  have hDe' : ∀ᶠ i in l, ∀ σ τ, D i σ τ = c i + β ^ 2 / 2 * ∑ a, ∑ b, w i a b *
      (((σ a : ℤ) : ℝ) * ((σ b : ℤ) : ℝ) * ((τ a : ℤ) : ℝ) * ((τ b : ℤ) : ℝ)) := by
    filter_upwards [h0, hc] with i h0 hc σ τ
    simp only [hDe, abs_of_nonneg hc, abs_of_nonneg (h0 _ _), Finset.mul_sum, mul_assoc]
  have hw := hsymm.and (h0.and (h1.and (htr.and hs)))
  have hd := hasDerivAt_parisiInfimum_sk_sqrt_add_sq hΛ hμ
  have key := tendsto_mul_integral_covariance_sub_deriv hD hC
    (n := fun i => (Fintype.card (W i) : ℝ)) (.of_forall fun i => by positivity)
    (tendsto_integral_log_sum_exp_add_meanField hw hs0 hD hC hDe' hCe) hd.differentiableAt hH hH0
    (by
      filter_upwards [hHc, hDe'] with i hHc hDe σ τ
      rw [hHc, hDe, hCe]
      ring)
  rw [hd.deriv] at key
  have h2 := (key.const_mul (2 / Λ)).const_sub 1
  have e1 : 1 - 2 / Λ * (Λ / 2 * (1 - ∫ x, (x : ℝ) ^ 2 ∂μ)) = ∫ x, (x : ℝ) ^ 2 ∂μ := by
    field_simp
    ring
  rw [e1] at h2
  refine h2.congr' ?_
  filter_upwards [hH] with i hH
  have := hH.isProbabilityMeasure
  have hN : (Fintype.card (W i) : ℝ) ≠ 0 := by positivity
  have hdiag (σ : W i → ℤˣ) : C i σ σ = 2⁻¹ := by
    simp only [hCe, Int.cast_units_mul_self, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_one, inv_mul_cancel₀ hN, one_pow]
  simp only [hdiag]
  rw [integral_integral_const_sub_pi_count_tilted (fun σ => (hH.eval σ).aemeasurable)]
  simp only [hCe, integral_const_mul]
  field_simp
  ring

/-- **The overlap with an additional mean-field term, for explicit couplings.** The energy is
`β ∑ √(w a b / 2) g a b σ_a σ_b + Λ ∑ (2 N) ^ (-1/2) g' a b σ_a σ_b`, with sums over the ordered
pairs of spins and independent standard Gaussian numbers `g a b` and `g' a b`. The assumptions on
`w` and the limit are those of `SpinGlasses.tendsto_integral_sq_overlap_of_tendsto_sum_sq`. -/
theorem tendsto_integral_sq_overlap_couplings {ι : Type*} {l : Filter ι} {W : ι → Type*}
    [∀ i, Fintype (W i)] [∀ i, Nonempty (W i)] {w : ∀ i, W i → W i → ℝ} {s : ι → ℝ} {β Λ : ℝ}
    (hΛ : Λ ≠ 0) (hsymm : ∀ᶠ i in l, ∀ a b, w i a b = w i b a)
    (h0 : ∀ᶠ i in l, ∀ a b, 0 ≤ w i a b) (h1 : ∀ᶠ i in l, ∀ a, ∑ b, w i a b = 1)
    (htr : ∀ᶠ i in l, ∀ a b, ∃ π : Equiv.Perm (W i), π a = b ∧ ∀ c d, w i (π c) (π d) = w i c d)
    (hs : ∀ᶠ i in l, ∀ a, ∑ b, w i a b ^ 2 ≤ s i) (hs0 : Tendsto s l (𝓝 0))
    {μ : Measure (Icc (0 : ℝ) 1)} [IsProbabilityMeasure μ]
    (hμ : 𝓟[√(β ^ 2 + Λ ^ 2), μ] = 𝓟[√(β ^ 2 + Λ ^ 2)]) :
    Tendsto (fun i => ∫ g : W i × W i ⊕ W i × W i → ℝ, ∫ x : Fin 2 → W i → ℤˣ,
      ((Fintype.card (W i) : ℝ)⁻¹ * ∑ a, ((x 0 a : ℤ) : ℝ) * ((x 1 a : ℤ) : ℝ)) ^ 2
        ∂(Measure.pi fun _ : Fin 2 => Measure.count.tilted fun σ =>
          β * ∑ p : W i × W i, √(w i p.1 p.2 / 2) * g (.inl p) * ((σ p.1 : ℤ) : ℝ) *
              ((σ p.2 : ℤ) : ℝ) +
            Λ * ∑ p : W i × W i, √((Fintype.card (W i) : ℝ)⁻¹ / 2) * g (.inr p) *
              ((σ p.1 : ℤ) : ℝ) * ((σ p.2 : ℤ) : ℝ))
        ∂Measure.pi fun _ => gaussianReal 0 1) l (𝓝 (∫ x, (x : ℝ) ^ 2 ∂μ)) := by
  set a : ∀ i, (W i → ℤˣ) → W i × W i ⊕ W i × W i → ℝ := fun i σ => Sum.elim
    (fun p => β * (√(w i p.1 p.2 / 2) * ((σ p.1 : ℤ) : ℝ) * ((σ p.2 : ℤ) : ℝ)))
    (fun p => Λ * (√((Fintype.card (W i) : ℝ)⁻¹ / 2) * ((σ p.1 : ℤ) : ℝ) * ((σ p.2 : ℤ) : ℝ)))
    with ha
  have hE (i : ι) (g : W i × W i ⊕ W i × W i → ℝ) (σ : W i → ℤˣ) :
      β * ∑ p : W i × W i, √(w i p.1 p.2 / 2) * g (.inl p) * ((σ p.1 : ℤ) : ℝ) *
          ((σ p.2 : ℤ) : ℝ) +
        Λ * ∑ p : W i × W i, √((Fintype.card (W i) : ℝ)⁻¹ / 2) * g (.inr p) *
          ((σ p.1 : ℤ) : ℝ) * ((σ p.2 : ℤ) : ℝ) = a i σ ⬝ᵥ g := by
    simp only [ha, dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Finset.mul_sum]
    exact congrArg₂ _ (Finset.sum_congr rfl fun p _ => by ring)
      (Finset.sum_congr rfl fun p _ => by ring)
  simp only [hE]
  refine tendsto_integral_sq_overlap_of_tendsto_sum_sq (c := fun _ => 0) (β := β) hΛ hsymm h0 h1 htr
    hs hs0 (.of_forall fun _ => le_rfl)
    (.of_forall fun i => hasGaussianLaw_dotProduct_family (a i))
    (.of_forall fun i σ => integral_dotProduct_pi_gaussianReal (a i σ)) ?_ hμ
  filter_upwards [h0] with i h0 σ τ
  -- one sum over the ordered pairs
  have hsum {m : W i → W i → ℝ} (hm : ∀ a b, 0 ≤ m a b) (t : ℝ) :
      ∑ p : W i × W i, t * (√(m p.1 p.2 / 2) * ((σ p.1 : ℤ) : ℝ) * ((σ p.2 : ℤ) : ℝ)) *
        (t * (√(m p.1 p.2 / 2) * ((τ p.1 : ℤ) : ℝ) * ((τ p.2 : ℤ) : ℝ))) =
      t ^ 2 / 2 * ∑ a, ∑ b, m a b * (((σ a : ℤ) : ℝ) * ((σ b : ℤ) : ℝ) * ((τ a : ℤ) : ℝ) *
        ((τ b : ℤ) : ℝ)) := by
    rw [Fintype.sum_prod_type, Finset.mul_sum]
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    linear_combination t ^ 2 * (((σ a : ℤ) : ℝ) * ((σ b : ℤ) : ℝ) * ((τ a : ℤ) : ℝ) *
      ((τ b : ℤ) : ℝ)) * Real.mul_self_sqrt (div_nonneg (hm a b) zero_le_two)
  rw [integral_dotProduct_mul_dotProduct_pi_gaussianReal, zero_add, dotProduct,
    Fintype.sum_sum_type, card_mul_sq_overlap_eq]
  simp only [ha, Sum.elim_inl, Sum.elim_inr]
  rw [hsum h0, hsum (m := fun _ _ => (Fintype.card (W i) : ℝ)⁻¹) fun _ _ => by positivity]

/-- **The second moment of the Parisi measure is continuous in the temperature.** For each `b` let
`μ b` be the Parisi measure of the Sherrington–Kirkpatrick model without a field at the inverse
temperature `b`. Then the second moment of `μ b` is continuous at every `β ≠ 0`. -/
theorem tendsto_integral_sq_parisiMeasure_sk {β : ℝ} (hβ : β ≠ 0)
    {μ : ℝ → Measure (Icc (0 : ℝ) 1)} [∀ b, IsProbabilityMeasure (μ b)]
    (hμ : ∀ b, 𝓟[b, μ b] = 𝓟[b]) :
    Tendsto (fun b => ∫ x, (x : ℝ) ^ 2 ∂μ b) (𝓝 β) (𝓝 (∫ x, (x : ℝ) ^ 2 ∂μ β)) := by
  have hconv : ConvexOn ℝ univ fun b : ℝ => 𝓟[b] := by
    have hlim : Tendsto (fun (N : ℕ) (b : ℝ) => -edwardsAndersonFreeEnergy
        (⊤ : SimpleGraph (Fin N)) (gaussianReal 0 1) (b / √N)) atTop (𝓝 fun b => 𝓟[b]) :=
      tendsto_pi_nhds.2 fun b => by
        simpa using (tendsto_edwardsAndersonFreeEnergy_top_parisiInfimum b).neg
    refine isClosed_setOfPred_convexOn.mem_of_tendsto hlim (.of_forall fun N => ?_)
    have h := (concaveOn_edwardsAndersonFreeEnergy_and_hasDerivAt
      (G := (⊤ : SimpleGraph (Fin N)))).1.neg.comp_linearMap ((√N)⁻¹ • LinearMap.id)
    rw [Set.mem_ofPred_eq]
    exact (h.subset (subset_univ _) convex_univ).congr fun b _ => by simp [div_eq_inv_mul]
  have hd (b : ℝ) := hasDerivAt_parisiInfimum_sk (hμ b)
  have key := tendsto_deriv_of_convexOn_tendsto_of_mem_Ioo (a := β - 1) (b := β + 1) (x := β)
    (l := 𝓝 β) (f := fun b y => 𝓟[y + (b - β)])
    (d := fun b => b / 2 * (1 - ∫ x, (x : ℝ) ^ 2 ∂μ b)) ⟨by linarith, by linarith⟩
    (.of_forall fun b => ?_) (.of_forall fun b => ?_) (fun y _ => ?_) (hd β).differentiableAt
  · rw [(hd β).deriv] at key
    have h := ((key.mul (tendsto_inv₀ hβ)).const_mul 2).const_sub 1
    have e : 1 - 2 * (β / 2 * (1 - ∫ x, (x : ℝ) ^ 2 ∂μ β) * β⁻¹) = ∫ x, (x : ℝ) ^ 2 ∂μ β := by
      field_simp
      ring
    rw [e] at h
    refine h.congr' ?_
    filter_upwards [isOpen_ne.mem_nhds hβ] with b hb
    have hb : b ≠ 0 := hb
    field_simp
    ring
  · have h := hconv.comp_affineMap (AffineMap.id ℝ ℝ + AffineMap.const ℝ ℝ (b - β))
    exact h.subset (subset_univ _) (convex_Ioo _ _)
  · exact HasDerivAt.comp_add_const β (b - β) (by rw [add_sub_cancel]; exact hd b)
  · have h := (hd y).continuousAt.tendsto.comp
      (((continuous_const.add (continuous_id.sub continuous_const)).tendsto' β y (by simp)) :
        Tendsto (fun b => y + (b - β)) (𝓝 β) (𝓝 y))
    exact h

/-- **The limit of a vanishing mean-field term.** The limits of
`SpinGlasses.tendsto_integral_sq_overlap_of_tendsto_sum_sq` converge for `λ → 0` to the second
moment of the Parisi measure of the Sherrington–Kirkpatrick model at the inverse temperature
`β ≠ 0`. This number is positive if and only if `β² > 1`. -/
theorem tendsto_integral_sq_parisiMeasure_sk_add_sq {β : ℝ} (hβ : β ≠ 0)
    {μ : ℝ → Measure (Icc (0 : ℝ) 1)} [∀ b, IsProbabilityMeasure (μ b)]
    (hμ : ∀ b, 𝓟[b, μ b] = 𝓟[b]) :
    Tendsto (fun Λ : ℝ => ∫ x, (x : ℝ) ^ 2 ∂μ √(β ^ 2 + Λ ^ 2)) (𝓝 0)
      (𝓝 (∫ x, (x : ℝ) ^ 2 ∂μ |β|)) ∧ (0 < ∫ x, (x : ℝ) ^ 2 ∂μ |β| ↔ 1 < β ^ 2) := by
  have h : Tendsto (fun Λ : ℝ => √(β ^ 2 + Λ ^ 2)) (𝓝 0) (𝓝 |β|) :=
    Continuous.tendsto' (by fun_prop) _ _ (by simp [Real.sqrt_sq_eq_abs])
  refine ⟨(tendsto_integral_sq_parisiMeasure_sk (abs_ne_zero.2 hβ) hμ).comp h, ?_⟩
  rw [integral_sq_pos_iff_of_parisiFunctionalOfLaw_sk_eq (abs_ne_zero.2 hβ) (hμ _), sq_abs]

end SpinGlasses
