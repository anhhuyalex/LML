/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Gibbs.CharacterEnergy
public import LeanMachineLearning.SpinGlasses.EdwardsAnderson.FreeEnergy
public import LeanMachineLearning.SpinGlasses.Panchenko.ParisiFormula.OverlapLawFunctional
import LeanMachineLearning.ForMathlib.Algebra.BigOperators.Sym2Sum
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.LogSumExpMax
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Units
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.GaussianGram
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.StandardVector.GaussianPiLinearForm
import LeanMachineLearning.ForMathlib.Probability.Gibbs.Gaussian.FreeEnergyComparison
import LeanMachineLearning.SpinGlasses.EdwardsAnderson.CompleteGraphComparison
import LeanMachineLearning.SpinGlasses.EdwardsAnderson.LongRange
import LeanMachineLearning.SpinGlasses.EdwardsAnderson.VarianceComparison
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import TauCeti.Algebra.Ring.Int.Units
import TauCeti.Probability.Distributions.Gaussian.Symmetry
import TauCeti.Probability.Distributions.Uniform.Finite.Basic

/-!
# Gaussian energies with many small variances

Let `H` be a centred Gaussian energy on the configurations of Ising spins with the covariance
`c + 1/2 ∑ a, ∑ b, w {a, b} σ_a σ_b τ_a τ_b`. The constant `c` and the diagonal of `w` do not change
the mean of `log ∑ exp H`, because this mean depends only on the variances of the increments of `H`.
So it is the one of the model with independent couplings of the variances `w e`, and the results for
that model hold for `H`, however `H` is constructed.

## Main results

* `SpinGlasses.integral_log_sum_exp_eq_characterEnergy_add`: the comparison with the model with
  independent couplings.
* `SpinGlasses.abs_integral_log_sum_exp_add_card_mul_le`: the distance to the
  Sherrington–Kirkpatrick model with the same number of spins.
* `SpinGlasses.tendsto_inv_card_mul_integral_log_sum_exp_parisiInfimum`: the Parisi formula when the
  variances become small.

## References

* [A. Aronow, P. Lopatto, E. Marinari, G. Parisi, *The local overlap law for the Edwards–Anderson
  model in high dimension*, arXiv:2612.47098, 2026], Theorem 3.1, for the limit of the free energy
  without a rate, under weaker assumptions on the variances.
* [E. Marinari, J.-C. Mourrat, G. Parisi, *The Edwards-Anderson model in large dimension*,
  arXiv:2612.39737, 2026], for the method.
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology
open SimpleGraph (edgeCharacter)

namespace SpinGlasses

/-- The covariance `∑ a, ∑ b, w {a, b} σ_a σ_b τ_a τ_b` of two configurations. -/
local notation "𝐂[" w ", " σ ", " τ "]" => ∑ a, ∑ b, w s(a, b) *
  (((σ a : ℤˣ) : ℤ) * ((σ b : ℤˣ) : ℤ) * (((τ a : ℤˣ) : ℤ) * ((τ b : ℤˣ) : ℤ)) : ℝ)

section Comparison

variable {V : Type*} [Fintype V] {w : Sym2 V → ℝ}

/-- The sum over the unordered pairs of `w e (1 - χ_e(σ) χ_e(τ))` as a sum over ordered pairs. The
diagonal does not contribute. -/
private theorem two_mul_sum_mul_one_sub_eq (σ τ : V → ℤˣ) :
    2 * ∑ e, w e * (1 - ((edgeCharacter e σ : ℤ) : ℝ) * ((edgeCharacter e τ : ℤ) : ℝ)) =
      𝐂[w, σ, σ] - 𝐂[w, σ, τ] := by
  have h := Sym2.two_nsmul_sum_eq fun e => w e *
    (1 - ((edgeCharacter e σ : ℤ) : ℝ) * ((edgeCharacter e τ : ℤ) : ℝ))
  have h0 : ∑ a, w s(a, a) * (1 - ((edgeCharacter s(a, a) σ : ℤ) : ℝ) *
      ((edgeCharacter s(a, a) τ : ℤ) : ℝ)) = 0 :=
    Finset.sum_eq_zero fun a _ => by simp [edgeCharacter]
  rw [nsmul_eq_mul, Nat.cast_ofNat, h0, add_zero] at h
  simp only [h, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  have h1 := Int.cast_units_mul_self (R := ℝ) (σ a * σ b)
  simp only [edgeCharacter, Sym2.lift_mk, mul_apply, Pi.evalMonoidHom_apply,
    Units.val_mul, Int.cast_mul] at h1 ⊢
  linear_combination -w s(a, b) * h1

/-- **A Gaussian energy and the model with independent couplings.** Let `H` be a centred Gaussian
energy on the configurations with the covariance `c + 1/2 ∑ a, ∑ b, w {a, b} σ_a σ_b τ_a τ_b`, where
`w ≥ 0`. The mean of `log ∑ exp H` is the one of the model with independent couplings of the
variances `w e`, one for each unordered pair. The term `|V| log 2` appears because that model is
normalized by the uniform probability measure. -/
theorem integral_log_sum_exp_eq_characterEnergy_add [DecidableEq V] (hw : ∀ e, 0 ≤ w e) {c : ℝ}
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {H : Ω → (V → ℤˣ) → ℝ}
    (hH : HasGaussianLaw (fun ω σ => H ω σ) P) (hH0 : ∀ σ, ∫ ω, H ω σ ∂P = 0)
    (hHc : ∀ σ τ, ∫ ω, H ω σ * H ω τ ∂P = c + 2⁻¹ * 𝐂[w, σ, τ]) :
    ∫ ω, Real.log (∑ σ, Real.exp (H ω σ)) ∂P =
      (∫ z, Real.log (∫ x, Real.exp (characterEnergy edgeCharacter x fun e => √(w e) * z e)
        ∂uniformOn (Set.univ : Set (V → ℤˣ))) ∂(Measure.pi fun _ : Sym2 V => gaussianReal 0 1)) +
          Fintype.card V * Real.log 2 := by
  set a : (V → ℤˣ) → Sym2 V → ℝ :=
    fun σ e => ((edgeCharacter e σ : ℤ) : ℝ) * √(w e) with ha
  have hZ (σ : V → ℤˣ) (z : Sym2 V → ℝ) :
      characterEnergy edgeCharacter σ (fun e => √(w e) * z e) = a σ ⬝ᵥ z := by
    simp only [characterEnergy_apply, dotProduct, ha, mul_assoc]
  have hZg := hasGaussianLaw_dotProduct_family a
  have hsum (z : Sym2 V → ℝ) : ∑ σ, Real.exp (a σ ⬝ᵥ z) ≠ 0 :=
    (Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty).ne'
  have hlog (z : Sym2 V → ℝ) : Real.log (∫ x, Real.exp (characterEnergy edgeCharacter x
      fun e => √(w e) * z e) ∂uniformOn (Set.univ : Set (V → ℤˣ))) =
      Real.log (∑ σ, Real.exp (a σ ⬝ᵥ z)) - Fintype.card V * Real.log 2 := by
    simp only [hZ, TauCeti.Probability.integral_uniformOn_univ, smul_eq_mul]
    rw [Real.log_mul (by positivity) (hsum z), Real.log_inv]
    simp
    ring
  have hi : Integrable (fun z : Sym2 V → ℝ => Real.log (∑ σ, Real.exp (a σ ⬝ᵥ z)))
      (Measure.pi fun _ => gaussianReal 0 1) :=
    integrable_log_sum_exp fun σ => (hZg.eval σ).integrable
  simp only [hlog]
  rw [integral_sub hi (integrable_const _)]
  simp only [integral_const, probReal_univ, one_smul, sub_add_cancel]
  -- the covariances have the same increments
  have key := integral_log_sum_exp_eq_of_covariance_sub_eq (X := fun σ z => a σ ⬝ᵥ z)
    (Y := fun σ ω => H ω σ) hZg hH (fun σ => integral_dotProduct_pi_gaussianReal (a σ)) hH0
    (fun σ τ => ?_) fun _ => 0
  · simpa only [add_zero] using key
  simp only [integral_dotProduct_mul_dotProduct_pi_gaussianReal, hHc]
  have h1 : a σ ⬝ᵥ a σ - a σ ⬝ᵥ a τ =
      ∑ e, w e * (1 - ((edgeCharacter e σ : ℤ) : ℝ) * ((edgeCharacter e τ : ℤ) : ℝ)) := by
    simp only [dotProduct, ha, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    linear_combination (((edgeCharacter e σ : ℤ) : ℝ) * ((edgeCharacter e σ : ℤ) : ℝ) -
      ((edgeCharacter e σ : ℤ) : ℝ) * ((edgeCharacter e τ : ℤ) : ℝ)) * Real.mul_self_sqrt (hw e) +
        w e * Int.cast_units_mul_self (R := ℝ) (edgeCharacter e σ)
  rw [h1]
  linarith [two_mul_sum_mul_one_sub_eq (w := w) σ τ]

/-- **The distance to the Sherrington–Kirkpatrick model.** Let `H` be a centred Gaussian energy on
the configurations of `N` spins with the covariance `c + β²/2 ∑ a, ∑ b, w {a, b} σ_a σ_b τ_a τ_b`.
Let `w ≥ 0` have rows of sum `1`, and let the permutations that preserve `w` act transitively. If
the squares of the entries of each row have a sum of at most `s`, then the mean of `log ∑ exp H`
differs from the one of the Sherrington–Kirkpatrick model at `β` with the same number of spins by at
most `N (1 + 4 β²) s ^ (1 / 5)`. -/
theorem abs_integral_log_sum_exp_add_card_mul_le [DecidableEq V] [Nonempty V]
    (h0 : ∀ e, 0 ≤ w e) (h1 : ∀ a, ∑ b, w s(a, b) = 1)
    (htr : ∀ a b, ∃ π : Equiv.Perm V, π a = b ∧ ∀ e, w (e.map π) = w e) {s : ℝ}
    (hs : ∀ a, ∑ b, w s(a, b) ^ 2 ≤ s) {β c : ℝ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {H : Ω → (V → ℤˣ) → ℝ} (hH : HasGaussianLaw (fun ω σ => H ω σ) P)
    (hH0 : ∀ σ, ∫ ω, H ω σ ∂P = 0)
    (hHc : ∀ σ τ, ∫ ω, H ω σ * H ω τ ∂P = c + β ^ 2 / 2 * 𝐂[w, σ, τ]) :
    |(∫ ω, Real.log (∑ σ, Real.exp (H ω σ)) ∂P) + Fintype.card V *
      edwardsAndersonFreeEnergy (⊤ : SimpleGraph V) (gaussianReal 0 1) (β / √(Fintype.card V))| ≤
        Fintype.card V * ((1 + 4 * β ^ 2) * s ^ (1 / 5 : ℝ)) := by
  wlog hβ : 0 ≤ β generalizing β
  · simpa only [neg_div, edwardsAndersonFreeEnergy_neg, neg_sq] using
      this (β := -β) (by simpa only [neg_sq] using hHc) (by linarith)
  have key := abs_integral_log_sub_le_rpow_sum_sq h0 h1 htr β hs
  rw [integral_log_eq_edwardsAndersonFreeEnergy (G := (⊤ : SimpleGraph V))
    (w := fun _ => β ^ 2 * (Fintype.card V : ℝ)⁻¹) (t := β / √(Fintype.card V)) (by positivity)
    fun a b hab => by simp [hab, div_eq_mul_inv, mul_pow]] at key
  rw [integral_log_sum_exp_eq_characterEnergy_add (w := fun e => β ^ 2 * w e)
    (fun e => mul_nonneg (sq_nonneg β) (h0 e)) hH hH0 fun σ τ => by
      simp only [hHc, mul_assoc (β ^ 2), ← Finset.mul_sum]; ring]
  refine le_of_eq_of_le (congrArg _ ?_) key
  ring

end Comparison

/-- **The Parisi formula for Gaussian energies with many small variances.** For every `i` let `H i`
be a centred Gaussian energy on the configurations of the finite set `V i` with the covariance
`c i + β²/2 ∑ a, ∑ b, w i {a, b} σ_a σ_b τ_a τ_b`. Suppose that, eventually along the filter `l`,
`w i ≥ 0`, the rows of `w i` have the sum `1`, the permutations that preserve `w i` act
transitively, and the sums of the squares of the rows are at most `s i`, where `s i` tends to `0`.
Then the mean of `log ∑ exp (H i)` per spin converges to the minimum of the Parisi functional of the
Sherrington–Kirkpatrick model at `β`. -/
theorem tendsto_inv_card_mul_integral_log_sum_exp_parisiInfimum {κ : Type*} {l : Filter κ}
    {V : κ → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)] [∀ i, Nonempty (V i)]
    {w : ∀ i, Sym2 (V i) → ℝ} (h0 : ∀ᶠ i in l, ∀ e, 0 ≤ w i e)
    (h1 : ∀ᶠ i in l, ∀ a, ∑ b, w i s(a, b) = 1)
    (htr : ∀ᶠ i in l, ∀ a b, ∃ π : Equiv.Perm (V i), π a = b ∧ ∀ e, w i (e.map π) = w i e)
    {s : κ → ℝ} (hs : ∀ᶠ i in l, ∀ a, ∑ b, w i s(a, b) ^ 2 ≤ s i) (hs0 : Tendsto s l (𝓝 0))
    {β : ℝ} {c : κ → ℝ} {Ω : κ → Type*} [∀ i, MeasurableSpace (Ω i)] {P : ∀ i, Measure (Ω i)}
    {H : ∀ i, Ω i → (V i → ℤˣ) → ℝ}
    (hH : ∀ᶠ i in l, HasGaussianLaw (fun ω σ => H i ω σ) (P i))
    (hH0 : ∀ᶠ i in l, ∀ σ, ∫ ω, H i ω σ ∂P i = 0)
    (hHc : ∀ᶠ i in l, ∀ σ τ, ∫ ω, H i ω σ * H i ω τ ∂P i = c i + β ^ 2 / 2 * 𝐂[w i, σ, τ]) :
    Tendsto (fun i => (Fintype.card (V i) : ℝ)⁻¹ *
      ∫ ω, Real.log (∑ σ, Real.exp (H i ω σ)) ∂P i) l
        (𝓝 (parisiInfimum (fun x => β ^ 2 * x) fun x => x * (β ^ 2 * x) - β ^ 2 / 2 * x ^ 2)) := by
  have key := (tendsto_inv_card_mul_integral_log_parisiInfimum h0 h1 htr hs hs0 β).add_const
    (Real.log 2)
  rw [sub_add_cancel] at key
  refine key.congr' ?_
  filter_upwards [h0, hH, hH0, hHc] with i h0 hH hH0 hHc
  have hN : (Fintype.card (V i) : ℝ) ≠ 0 := by positivity
  rw [integral_log_sum_exp_eq_characterEnergy_add (w := fun e => β ^ 2 * w i e)
    (fun e => mul_nonneg (sq_nonneg β) (h0 e)) hH hH0 fun σ τ => by
      simp only [hHc, mul_assoc (β ^ 2), ← Finset.mul_sum]; ring, mul_add,
    inv_mul_cancel_left₀ hN]

end SpinGlasses
