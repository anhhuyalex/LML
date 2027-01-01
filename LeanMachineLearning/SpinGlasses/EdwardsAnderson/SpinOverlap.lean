/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Gibbs.CharacterEnergy
public import LeanMachineLearning.ForMathlib.Probability.Gibbs.IsingEnergy
public import LeanMachineLearning.SpinGlasses.Panchenko.ParisiFormula.ParisiFunctionalOfLaw
public import Mathlib.MeasureTheory.Measure.Tilted
public import Mathlib.Probability.Distributions.Gaussian.Real
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.IntegrationByParts.GaussianVector
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.LogSumExp
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.LogSumExpMax
import LeanMachineLearning.ForMathlib.Algebra.BigOperators.Sym2Sum
import LeanMachineLearning.ForMathlib.Algebra.BigOperators.Weights
import LeanMachineLearning.ForMathlib.LinearAlgebra.Matrix.PosSemidef
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Replica.FiniteReplicaTilted
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Units
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.GaussianGram
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.StandardVector.GaussianPiLinearForm
import LeanMachineLearning.ForMathlib.Probability.Gibbs.Gaussian.CovarianceDependence
import LeanMachineLearning.ForMathlib.Probability.Gibbs.Gaussian.FreeEnergyComparison
import LeanMachineLearning.SpinGlasses.EdwardsAnderson.LongRange
import LeanMachineLearning.SpinGlasses.Talagrand.ATLine.ReplicaSymmetryBreaking
import LeanMachineLearning.SpinGlasses.Talagrand.BeyondATLine.SKZeroFieldOverlap
import TauCeti.Algebra.Ring.Int.Units
import TauCeti.Probability.Distributions.Uniform.Finite.Basic

/-!
# The spin overlap of spin glasses with many small variances

We consider spin glasses with independent centred Gaussian couplings of the variances `β² w e`, one
for each unordered pair `e` of spins, where the matrix `w` is symmetric and stochastic, has a
transitive symmetry group, and has rows with small sums of squares. Examples are the
Edwards–Anderson model on graphs of large degree and models with power-law couplings. The free
energy converges to the Parisi formula of the Sherrington–Kirkpatrick model.

The free energy at different `β` gives only the mean of `∑ e, w e x_e y_e`, the link overlap. To
reach the overlap `R = |V|⁻¹ ∑ v, x v * y v` of two configurations, we add a weak
Sherrington–Kirkpatrick interaction: the variances are `β² w e + λ² / |V|` with `λ ≠ 0`. The
derivative of the free energy in `λ` is then `λ / 2 (1 - 𝔼 ⟨R²⟩)`. Since the Parisi formula is
differentiable, `𝔼 ⟨R²⟩` converges to the second moment of the Parisi measure at the inverse
temperature `√(β² + λ²)`. This limit is continuous in `λ`, and at `λ = 0` it is positive if and only
if `β² > 1`.

The order of the limits matters: first the variances become small, and then `λ` tends to `0`. The
results say nothing about the overlap for `λ = 0`.

## Main results

* `SpinGlasses.tendsto_inv_card_mul_integral_log_add_sk_parisiInfimum`: the limit of the free energy
  with the weak interaction.
* `SpinGlasses.tendsto_integral_sq_overlap_add_sk`: the limit of `𝔼 ⟨R²⟩`.
* `SpinGlasses.exists_tendsto_integral_sq_overlap_add_sk`: the limit as a function of `λ`, with its
  own limit for `λ → 0`.

## References

* [E. Marinari, J.-C. Mourrat, G. Parisi, *The Edwards-Anderson model in large dimension*,
  arXiv:2612.39737, 2026], for the comparison of the free energies. The results about the overlap
  are not stated there; they follow by convexity.
* [A. Aronow, P. Lopatto, E. Marinari, G. Parisi, *The local overlap law for the Edwards–Anderson
  model in high dimension*, arXiv:2612.47098, 2026], Theorem 3.1, for the limit of the free energy
  under weaker assumptions. They also find the law of the overlaps in windows, in a Gaussian random
  field and without an additional interaction.
* [D. Panchenko, *The Sherrington-Kirkpatrick Model*, Springer, 2013], Theorem 3.7, for the
  derivative of the Parisi formula.
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped Matrix
open SimpleGraph (edgeCharacter)

namespace SpinGlasses

/-- The energy of the spin glass with the variances `v e`, one for each unordered pair. -/
local notation "𝐇[" v "]" => fun (z : Sym2 _ → ℝ) x =>
  characterEnergy edgeCharacter x fun e => Real.sqrt (v e) * z e

/-- The spin overlap of two configurations. -/
local notation "𝐑[" V ", " x ", " y "]" =>
  (Fintype.card V : ℝ)⁻¹ * ∑ v, ((x v : ℤ) : ℝ) * ((y v : ℤ) : ℝ)

section Energy

variable {V : Type*} [Fintype V]

/-- The energy is a linear form in the couplings. -/
private theorem characterEnergy_sqrt_mul_eq_dotProduct (v : Sym2 V → ℝ) (z : Sym2 V → ℝ)
    (x : V → ℤˣ) : 𝐇[v] z x = (fun e => √(v e) * ((edgeCharacter e x : ℤ) : ℝ)) ⬝ᵥ z := by
  simp only [characterEnergy_apply, dotProduct]
  exact Finset.sum_congr rfl fun e _ => by ring

/-- The energies are a centred Gaussian field with the covariance `∑ e, v e x_e y_e`. -/
private theorem hasGaussianLaw_characterEnergy_sqrt_mul {v : Sym2 V → ℝ} (hv : ∀ e, 0 ≤ v e) :
    HasGaussianLaw (fun z x => 𝐇[v] z x) (Measure.pi fun _ : Sym2 V => gaussianReal 0 1) ∧
      (∀ x, ∫ z, 𝐇[v] z x ∂(Measure.pi fun _ : Sym2 V => gaussianReal 0 1) = 0) ∧
      ∀ x y, ∫ z, 𝐇[v] z x * 𝐇[v] z y ∂(Measure.pi fun _ : Sym2 V => gaussianReal 0 1) =
        ∑ e, v e * (((edgeCharacter e x : ℤ) : ℝ) * ((edgeCharacter e y : ℤ) : ℝ)) := by
  simp only [characterEnergy_sqrt_mul_eq_dotProduct]
  refine ⟨hasGaussianLaw_dotProduct_family _, fun x => integral_dotProduct_pi_gaussianReal _,
    fun x y => (integral_dotProduct_mul_dotProduct_pi_gaussianReal _ _).trans ?_⟩
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [mul_mul_mul_comm, Real.mul_self_sqrt (hv e)]

/-- The partition function as a sum over the configurations. -/
private theorem inv_card_mul_integral_log_sum_eq [DecidableEq V] [Nonempty V] {v : Sym2 V → ℝ}
    (hv : ∀ e, 0 ≤ v e) :
    (Fintype.card V : ℝ)⁻¹ * ∫ z, Real.log (∑ x, Real.exp (𝐇[v] z x))
        ∂(Measure.pi fun _ : Sym2 V => gaussianReal 0 1) =
      (Fintype.card V : ℝ)⁻¹ * ∫ z, Real.log (∫ x, Real.exp (𝐇[v] z x)
        ∂uniformOn (Set.univ : Set (V → ℤˣ))) ∂(Measure.pi fun _ : Sym2 V => gaussianReal 0 1) +
          Real.log 2 := by
  have hN : (Fintype.card V : ℝ) ≠ 0 := by positivity
  have hi : Integrable (fun z => Real.log (∑ x, Real.exp (𝐇[v] z x)))
      (Measure.pi fun _ : Sym2 V => gaussianReal 0 1) :=
    integrable_log_sum_exp fun x =>
      ((hasGaussianLaw_characterEnergy_sqrt_mul hv).1.eval x).integrable
  have h (z : Sym2 V → ℝ) : Real.log (∫ x, Real.exp (𝐇[v] z x)
      ∂uniformOn (Set.univ : Set (V → ℤˣ))) =
        Real.log (∑ x, Real.exp (𝐇[v] z x)) - Fintype.card V * Real.log 2 := by
    have h2 : Real.log (Fintype.card (V → ℤˣ)) = Fintype.card V * Real.log 2 := by simp
    rw [TauCeti.Probability.integral_uniformOn_univ, smul_eq_mul]
    rw [Real.log_mul (by positivity)
      (Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty).ne', Real.log_inv, h2]
    ring
  simp only [h]
  rw [integral_sub hi (integrable_const _), integral_const, probReal_univ, one_smul]
  rw [mul_sub, inv_mul_cancel_left₀ hN, sub_add_cancel]

/-- The covariance of the Sherrington–Kirkpatrick model is a function of the overlap. -/
private theorem sum_edgeCharacter_mul_eq [Nonempty V] (x y : V → ℤˣ) :
    (fun e : Sym2 V => (Fintype.card V : ℝ)⁻¹ * ((edgeCharacter e x : ℤ) : ℝ)) ⬝ᵥ
      (fun e => (Fintype.card V : ℝ)⁻¹ * ((edgeCharacter e y : ℤ) : ℝ)) =
        (𝐑[V, x, y] ^ 2 + (Fintype.card V : ℝ)⁻¹) / 2 := by
  have hN : (Fintype.card V : ℝ) ≠ 0 := by positivity
  have h := Sym2.two_nsmul_sum_eq fun e : Sym2 V =>
    ((edgeCharacter e x : ℤ) : ℝ) * ((edgeCharacter e y : ℤ) : ℝ)
  have h1 (a b : V) : ((edgeCharacter s(a, b) x : ℤ) : ℝ) * ((edgeCharacter s(a, b) y : ℤ) : ℝ) =
      ((x a : ℤ) : ℝ) * ((y a : ℤ) : ℝ) * (((x b : ℤ) : ℝ) * ((y b : ℤ) : ℝ)) := by
    simp only [edgeCharacter, Sym2.lift_mk, mul_apply, Pi.evalMonoidHom_apply,
      Units.val_mul, Int.cast_mul]
    ring
  have h2 (a : V) :
      ((x a : ℤ) : ℝ) * ((y a : ℤ) : ℝ) * (((x a : ℤ) : ℝ) * ((y a : ℤ) : ℝ)) = 1 := by
    rw [mul_mul_mul_comm, Int.cast_units_mul_self, Int.cast_units_mul_self, one_mul]
  simp only [h1, h2, ← Finset.mul_sum, ← Finset.sum_mul, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, Nat.cast_ofNat, mul_one] at h
  simp only [dotProduct, mul_mul_mul_comm _ ((edgeCharacter _ x : ℤ) : ℝ), ← Finset.mul_sum]
  rw [eq_div_iff two_ne_zero, mul_assoc, mul_comm _ (2 : ℝ), h]
  field_simp

/-- The covariance with the additional variances `r² / |V|` is `D + r² |V| C`, where `C` is a
function of the overlap. -/
private theorem exists_covariance_eq_add [Nonempty V] (w : Sym2 V → ℝ) (β : ℝ) :
    ∃ D C : Matrix (V → ℤˣ) (V → ℤˣ) ℝ, D.PosSemidef ∧ C.PosSemidef ∧
      ((∀ e, 0 ≤ w e) → ∀ (r : ℝ) (x y : V → ℤˣ),
        ∑ e, (β ^ 2 * w e + r ^ 2 * (Fintype.card V : ℝ)⁻¹) *
          (((edgeCharacter e x : ℤ) : ℝ) * ((edgeCharacter e y : ℤ) : ℝ)) =
            D x y + r ^ 2 * Fintype.card V * C x y) ∧
      ∀ x y, C x x - C x y = 2⁻¹ * (1 - 𝐑[V, x, y] ^ 2) := by
  have hN : (Fintype.card V : ℝ) ≠ 0 := by positivity
  refine ⟨_, _, Matrix.posSemidef_of_const_mul_dotProduct (fun x (e : Sym2 V) =>
    √(β ^ 2 * w e) * ((edgeCharacter e x : ℤ) : ℝ)) zero_le_one,
    Matrix.posSemidef_of_const_mul_dotProduct (fun x (e : Sym2 V) =>
      (Fintype.card V : ℝ)⁻¹ * ((edgeCharacter e x : ℤ) : ℝ)) zero_le_one,
    fun h0 r x y => ?_, fun x y => ?_⟩
  · simp only [Matrix.of_apply, dotProduct, one_mul, Finset.mul_sum]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [mul_mul_mul_comm √_, Real.mul_self_sqrt (mul_nonneg (sq_nonneg β) (h0 e))]
    field_simp
  · simp only [Matrix.of_apply, one_mul, sum_edgeCharacter_mul_eq, Int.cast_units_mul_self,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, inv_mul_cancel₀ hN]
    ring

end Energy

variable {κ : Type*} {l : Filter κ} {V : κ → Type*} [∀ i, Fintype (V i)] [∀ i, Nonempty (V i)]
  {w : ∀ i, Sym2 (V i) → ℝ} (h0 : ∀ᶠ i in l, ∀ e, 0 ≤ w i e)
  (h1 : ∀ᶠ i in l, ∀ x, ∑ y, w i s(x, y) = 1)
  (htr : ∀ᶠ i in l, ∀ x y, ∃ π : Equiv.Perm (V i), π x = y ∧ ∀ e, w i (e.map π) = w i e)
  {s : κ → ℝ} (hs : ∀ᶠ i in l, ∀ x, ∑ y, w i s(x, y) ^ 2 ≤ s i) (hs0 : Tendsto s l (𝓝 0))

include h0 h1 htr hs hs0

/-- **The free energy with a weak Sherrington–Kirkpatrick interaction.** For every `i` consider
independent centred Gaussian couplings on the finite set `V i`, one for each unordered pair, with
the variances `β² w i e + t² / |V i|`. Suppose that, eventually along the filter `l`, `w i ≥ 0`, the
rows of the matrix `w i` have the sum `1`, the permutations that preserve `w i` act transitively,
and the sums of the squares of the rows are at most `s i`, where `s i` tends to `0`. Then, for all
`β` and `t`, the mean of the logarithm of the partition function per spin, for the uniform
probability measure on the configurations, converges to the minimum of the Parisi functional of the
Sherrington–Kirkpatrick model at `√(β² + t²)`, minus `log 2`. -/
theorem tendsto_inv_card_mul_integral_log_add_sk_parisiInfimum (β t : ℝ) :
    Tendsto (fun i => (Fintype.card (V i) : ℝ)⁻¹ * ∫ z, Real.log (∫ x, Real.exp
      (𝐇[fun e => β ^ 2 * w i e + t ^ 2 * (Fintype.card (V i) : ℝ)⁻¹] z x)
        ∂uniformOn (Set.univ : Set (V i → ℤˣ))) ∂Measure.pi fun _ => gaussianReal 0 1) l
      (𝓝 (parisiInfimum (fun x => √(β ^ 2 + t ^ 2) ^ 2 * x)
        (fun x => x * (√(β ^ 2 + t ^ 2) ^ 2 * x) - √(β ^ 2 + t ^ 2) ^ 2 / 2 * x ^ 2) -
          Real.log 2)) := by
  have hb : √(β ^ 2 + t ^ 2) ^ 2 = β ^ 2 + t ^ 2 := Real.sq_sqrt (by positivity)
  -- the variances are `(β² + t²) (θ w + (1 - θ) / |V|)`
  obtain ⟨θ, hθ0, hθ1, hθβ, hθt⟩ : ∃ θ : ℝ, 0 ≤ θ ∧ θ ≤ 1 ∧ (β ^ 2 + t ^ 2) * θ = β ^ 2 ∧
      (β ^ 2 + t ^ 2) * (1 - θ) = t ^ 2 := by
    rcases (by positivity : 0 ≤ β ^ 2 + t ^ 2).eq_or_lt with h | h
    · exact ⟨0, le_rfl, zero_le_one, by nlinarith [sq_nonneg β, sq_nonneg t],
        by nlinarith [sq_nonneg β, sq_nonneg t]⟩
    · refine ⟨β ^ 2 / (β ^ 2 + t ^ 2), by positivity,
        div_le_one_of_le₀ (le_add_of_nonneg_right (sq_nonneg t)) h.le, mul_div_cancel₀ _ h.ne', ?_⟩
      rw [mul_sub, mul_div_cancel₀ _ h.ne']
      ring
  have key := tendsto_inv_card_mul_integral_log_parisiInfimum (l := l)
    (w := fun i e => θ * w i e + (1 - θ) * (Fintype.card (V i) : ℝ)⁻¹) (s := s) ?_ ?_ ?_ ?_ hs0
      √(β ^ 2 + t ^ 2)
  · refine key.congr fun i => ?_
    have h (e : Sym2 (V i)) : √(β ^ 2 + t ^ 2) ^ 2 *
        (θ * w i e + (1 - θ) * (Fintype.card (V i) : ℝ)⁻¹) =
          β ^ 2 * w i e + t ^ 2 * (Fintype.card (V i) : ℝ)⁻¹ := by
      rw [hb]
      linear_combination w i e * hθβ + (Fintype.card (V i) : ℝ)⁻¹ * hθt
    simp only [h]
  · filter_upwards [h0] with i h0 e
    exact add_nonneg (mul_nonneg hθ0 (h0 e)) (mul_nonneg (sub_nonneg.2 hθ1) (by positivity))
  · filter_upwards [h1] with i h1 x
    have hN : (Fintype.card (V i) : ℝ) ≠ 0 := by positivity
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, h1, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul]
    field_simp
    ring
  · filter_upwards [htr] with i htr x y
    obtain ⟨π, hπ, hw⟩ := htr x y
    exact ⟨π, hπ, fun e => by rw [hw]⟩
  · filter_upwards [h1, hs] with i h1 hs x
    have h2 := Weights.inv_card_le_sum_sq (h1 x)
    calc ∑ y, (θ * w i s(x, y) + (1 - θ) * (Fintype.card (V i) : ℝ)⁻¹) ^ 2
        ≤ ∑ y, (θ * w i s(x, y) ^ 2 + (1 - θ) * (Fintype.card (V i) : ℝ)⁻¹ ^ 2) :=
          Finset.sum_le_sum fun y _ => (even_two.convexOn_pow (𝕜 := ℝ)).2 (mem_univ _)
            (mem_univ _) hθ0 (sub_nonneg.2 hθ1) (add_sub_cancel _ _)
      _ = θ * ∑ y, w i s(x, y) ^ 2 + (1 - θ) * (Fintype.card (V i) : ℝ)⁻¹ := by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
            Finset.card_univ, nsmul_eq_mul]
          field_simp
      _ ≤ θ * s i + (1 - θ) * s i := add_le_add (mul_le_mul_of_nonneg_left (hs x) hθ0)
          (mul_le_mul_of_nonneg_left (h2.trans (hs x)) (sub_nonneg.2 hθ1))
      _ = s i := by ring

/-- **The spin overlap with a weak Sherrington–Kirkpatrick interaction.** Consider the models of
`SpinGlasses.tendsto_inv_card_mul_integral_log_add_sk_parisiInfimum`, with the variances
`β² w i e + t² / |V i|` and `t ≠ 0`. Then the mean of the square of the overlap of two independent
configurations of the same Gibbs measure converges to the second moment of every Parisi measure `μ`
of the Sherrington–Kirkpatrick model at the inverse temperature `√(β² + t²)`. -/
theorem tendsto_integral_sq_overlap_add_sk (β : ℝ) {t : ℝ} (ht : t ≠ 0)
    {μ : Measure (Icc (0 : ℝ) 1)} [IsProbabilityMeasure μ]
    (hμ : parisiFunctionalOfLaw (fun x => Real.log (2 * Real.cosh x))
      (fun x => √(β ^ 2 + t ^ 2) ^ 2 * x)
      (fun x => x * (√(β ^ 2 + t ^ 2) ^ 2 * x) - √(β ^ 2 + t ^ 2) ^ 2 / 2 * x ^ 2) μ =
        parisiInfimum (fun x => √(β ^ 2 + t ^ 2) ^ 2 * x)
          fun x => x * (√(β ^ 2 + t ^ 2) ^ 2 * x) - √(β ^ 2 + t ^ 2) ^ 2 / 2 * x ^ 2) :
    Tendsto (fun i => ∫ z, ∫ x : Fin 2 → V i → ℤˣ, 𝐑[V i, x 0, x 1] ^ 2
      ∂(Measure.pi fun _ : Fin 2 => Measure.count.tilted
        (𝐇[fun e => β ^ 2 * w i e + t ^ 2 * (Fintype.card (V i) : ℝ)⁻¹] z))
          ∂Measure.pi fun _ => gaussianReal 0 1) l (𝓝 (∫ x, (x : ℝ) ^ 2 ∂μ)) := by
  classical
  have hv (r : ℝ) : ∀ᶠ i in l, ∀ e, 0 ≤ β ^ 2 * w i e + r ^ 2 * (Fintype.card (V i) : ℝ)⁻¹ :=
    h0.mono fun i h0 e => add_nonneg (mul_nonneg (sq_nonneg β) (h0 e)) (by positivity)
  choose D C hDp hCp hcov hdiff using fun i => exists_covariance_eq_add (w i) β
  -- the free energies converge for every strength `r` of the interaction
  have hlim (r : ℝ) : Tendsto (fun i => (∫ ω, Real.log (∑ x, Real.exp (ω x))
      ∂multivariateGaussian 0 (D i + (r ^ 2 * Fintype.card (V i)) • C i)) / Fintype.card (V i)) l
      (𝓝 (parisiInfimum (fun x => √(β ^ 2 + r ^ 2) ^ 2 * x)
        fun x => x * (√(β ^ 2 + r ^ 2) ^ 2 * x) - √(β ^ 2 + r ^ 2) ^ 2 / 2 * x ^ 2)) := by
    have h := (tendsto_inv_card_mul_integral_log_add_sk_parisiInfimum h0 h1 htr hs hs0
      β r).add_const (Real.log 2)
    rw [sub_add_cancel] at h
    refine h.congr' ?_
    filter_upwards [hv r, h0] with i hv h0
    obtain ⟨g1, g2, g3⟩ := hasGaussianLaw_characterEnergy_sqrt_mul hv
    rw [← inv_card_mul_integral_log_sum_eq hv, div_eq_inv_mul,
      integral_log_sum_exp_multivariateGaussian_eq ((hDp i).add ((hCp i).smul (by positivity)))
        (X := fun x z => 𝐇[fun e => β ^ 2 * w i e + r ^ 2 * (Fintype.card (V i) : ℝ)⁻¹] z x) g1 g2
          fun x y => (g3 x y).trans (hcov i h0 r x y)]
  have hpos : 0 < β ^ 2 + t ^ 2 := by positivity
  have hderiv : HasDerivAt (fun r : ℝ => parisiInfimum (fun x => √(β ^ 2 + r ^ 2) ^ 2 * x)
      fun x => x * (√(β ^ 2 + r ^ 2) ^ 2 * x) - √(β ^ 2 + r ^ 2) ^ 2 / 2 * x ^ 2)
        (t * ((1 - ∫ x, (x : ℝ) ^ 2 ∂μ) / 2)) t := by
    have h := (hasDerivAt_parisiInfimum_sk hμ).comp t
      (((hasDerivAt_pow 2 t).const_add (β ^ 2)).sqrt hpos.ne')
    refine h.congr_deriv ?_
    have : √(β ^ 2 + t ^ 2) ≠ 0 := by positivity
    push_cast
    field_simp
  have key := tendsto_mul_integral_covariance_sub_deriv hDp hCp (.of_forall fun i => by positivity)
    hlim hderiv.differentiableAt
    (H := fun i => 𝐇[fun e => β ^ 2 * w i e + t ^ 2 * (Fintype.card (V i) : ℝ)⁻¹])
    ((hv t).mono fun i hv => (hasGaussianLaw_characterEnergy_sqrt_mul hv).1)
    ((hv t).mono fun i hv => (hasGaussianLaw_characterEnergy_sqrt_mul hv).2.1)
    (((hv t).and h0).mono fun i h x y =>
      ((hasGaussianLaw_characterEnergy_sqrt_mul h.1).2.2 x y).trans (hcov i h.2 t x y))
  rw [hderiv.deriv] at key
  have h2 := ((key.const_mul t⁻¹).const_mul 2).const_sub 1
  have hcancel (m : ℝ) : 1 - 2 * (t⁻¹ * (t * ((1 - m) / 2))) = m := by field_simp; ring
  rw [hcancel] at h2
  refine h2.congr' ?_
  filter_upwards [hv t] with i hv
  simp only [hdiff, integral_const_mul]
  rw [integral_integral_const_sub_pi_count_tilted fun x =>
    ((hasGaussianLaw_characterEnergy_sqrt_mul hv).1.eval x).aemeasurable]
  exact (congrArg (fun a => 1 - 2 * (t⁻¹ * (t * a))) (inv_mul_eq_div _ _)).trans (hcancel _)

/-- **The spin overlap with a vanishing Sherrington–Kirkpatrick interaction.** For the models of
`SpinGlasses.tendsto_inv_card_mul_integral_log_add_sk_parisiInfimum` with `β ≠ 0` there is a
function `q` such that for every `t ≠ 0` the mean of the squared overlap converges to `q t`, along
the filter `l`. As `t` tends to `0`, `q t` converges to the second moment of every Parisi measure
`μ` of the Sherrington–Kirkpatrick model at `β`. By
`SpinGlasses.integral_sq_pos_iff_of_parisiFunctionalOfLaw_sk_eq` this number is positive if and only
if `β² > 1`. -/
theorem exists_tendsto_integral_sq_overlap_add_sk {β : ℝ} (hβ : β ≠ 0)
    {μ : Measure (Icc (0 : ℝ) 1)} [IsProbabilityMeasure μ]
    (hμ : parisiFunctionalOfLaw (fun x => Real.log (2 * Real.cosh x)) (fun x => β ^ 2 * x)
      (fun x => x * (β ^ 2 * x) - β ^ 2 / 2 * x ^ 2) μ =
        parisiInfimum (fun x => β ^ 2 * x) fun x => x * (β ^ 2 * x) - β ^ 2 / 2 * x ^ 2) :
    ∃ q : ℝ → ℝ, (∀ t ≠ 0, Tendsto (fun i => ∫ z, ∫ x : Fin 2 → V i → ℤˣ, 𝐑[V i, x 0, x 1] ^ 2
      ∂(Measure.pi fun _ : Fin 2 => Measure.count.tilted
        (𝐇[fun e => β ^ 2 * w i e + t ^ 2 * (Fintype.card (V i) : ℝ)⁻¹] z))
          ∂Measure.pi fun _ => gaussianReal 0 1) l (𝓝 (q t))) ∧
      Tendsto q (𝓝 0) (𝓝 (∫ x, (x : ℝ) ^ 2 ∂μ)) := by
  choose ν hν using fun t : ℝ => (isLeast_parisiInfimum_sk √(β ^ 2 + t ^ 2)).1
  refine ⟨fun t => ∫ x, (x : ℝ) ^ 2 ∂(ν t : Measure (Icc (0 : ℝ) 1)),
    fun t ht => tendsto_integral_sq_overlap_add_sk h0 h1 htr hs hs0 β ht (hν t), ?_⟩
  -- the Parisi functional depends only on `β²`
  have h := tendsto_integral_sq_of_parisiFunctionalOfLaw_sk_eq (β := |β|) (abs_ne_zero.2 hβ)
    (b := fun t => √(β ^ 2 + t ^ 2)) (l := 𝓝 0) ?_ hν (μ := μ) (by simpa only [sq_abs] using hμ)
  · exact h
  · have h : Continuous fun t : ℝ => √(β ^ 2 + t ^ 2) := by fun_prop
    simpa [Real.sqrt_sq_eq_abs] using h.tendsto 0

end SpinGlasses
