/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.EdwardsAnderson.FreeEnergy
public import LeanMachineLearning.SpinGlasses.Panchenko.ParisiFormula.ParisiFunctionalOfLaw
public import Mathlib.Data.ZMod.ValMinAbs
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import LeanMachineLearning.ForMathlib.Algebra.BigOperators.Sym2Sum
import LeanMachineLearning.ForMathlib.Analysis.TorusPowerSum
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.LogSumExpMax
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Units
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.GaussianGram
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.StandardVector.GaussianPiLinearForm
import LeanMachineLearning.ForMathlib.Probability.Gibbs.Gaussian.FreeEnergyComparison
import LeanMachineLearning.SpinGlasses.EdwardsAnderson.CompleteGraph
import LeanMachineLearning.SpinGlasses.EdwardsAnderson.CompleteGraphComparison
import LeanMachineLearning.SpinGlasses.EdwardsAnderson.Superadditivity
import LeanMachineLearning.SpinGlasses.EdwardsAnderson.VarianceComparison
import Mathlib.Algebra.Order.Chebyshev
import TauCeti.Algebra.Ring.Int.Units
import TauCeti.Probability.Distributions.Gaussian.Symmetry
import TauCeti.Probability.Distributions.Uniform.Finite.Basic

/-!
# Spin glasses with long-range couplings have the free energy of the Sherrington–Kirkpatrick model

We consider `±1` spins with independent centred Gaussian couplings. The variances of the couplings
form a symmetric matrix `β² w`, where the rows of `w ≥ 0` have the sum `1` and a transitive group of
permutations preserves `w`. If the sums `∑ b, w a b ^ 2` tend to `0`, then the free energy per spin
converges to that of the Sherrington–Kirkpatrick model at the inverse temperature `β`, for every
`β`.

The main example is a power law on the discrete torus of side `L` in dimension `d`: the variance of
the coupling of `x` and `y` is proportional to `|x - y| ^ (-α)`. For `0 ≤ α ≤ d` the limit `L → ∞`
is the Parisi formula. This was conjectured by Mori for `α < d`; the value `α = d` is included here.
Okuyama and Ohzeki proved it on the Nishimori line, where the couplings have a positive mean. For
centred couplings they proved it at high temperature and in dimension one. The limit in every
dimension also follows from Theorem 3.1 of Aronow, Lopatto, Marinari and Parisi, which allows more
general variances and gives no rate. Here we prove a bound for each `L`, uniformly in `α ≤ d`.

## Main results

* `SpinGlasses.abs_integral_log_sum_exp_add_card_mul_le`: the distance to the
  Sherrington–Kirkpatrick model with the same number of spins.
* `SpinGlasses.tendsto_integral_log_sum_exp_of_tendsto_sum_sq`: the limit for general variances.
* `SpinGlasses.abs_integral_log_sum_exp_kernel_add_card_mul_le` and
  `SpinGlasses.tendsto_integral_log_sum_exp_kernel`: variances that are given by a kernel on a
  finite group.
* `SpinGlasses.abs_integral_log_sum_exp_torus_add_card_mul_le` and
  `SpinGlasses.tendsto_integral_log_sum_exp_torus`: power laws on the torus.

## References

* [T. Mori, *Instability of the mean-field states and generalization of phase separation in
  long-range interacting systems*, Phys. Rev. E 84, 031128, 2011], Section VI, for the conjecture.
* [M. Okuyama, M. Ohzeki, *Mean-field theory is exact for Ising spin glass models with Kac potential
  in non-additive limit on Nishimori line*, arXiv:2301.13051, 2023].
* [A. Aronow, P. Lopatto, E. Marinari, G. Parisi, *The local overlap law for the Edwards–Anderson
  model in high dimension*, arXiv:2612.47098, 2026], Theorem 3.1, for more general variances.
* [E. Marinari, J.-C. Mourrat, G. Parisi, *The Edwards-Anderson model in large dimension*,
  arXiv:2612.39737, 2026], for the method of the comparison.
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology
open SimpleGraph (edgeCharacter)

namespace SpinGlasses

section Comparison

variable {V : Type*} [Fintype V] {w : V → V → ℝ}

/-- The covariance of the energy with one coupling for each unordered pair, up to its value on the
diagonal. -/
private theorem sum_sym2_mul_one_sub_eq {v : Sym2 V → ℝ} (hv : ∀ a b, v s(a, b) = w a b)
    (σ τ : V → ℤˣ) :
    ∑ e, v e * (1 - ((edgeCharacter e σ : ℤ) : ℝ) * ((edgeCharacter e τ : ℤ) : ℝ)) =
      2⁻¹ * ∑ a, ∑ b, w a b * (1 - ((σ a : ℤ) : ℝ) * ((σ b : ℤ) : ℝ) * ((τ a : ℤ) : ℝ) *
        ((τ b : ℤ) : ℝ)) := by
  have h := Sym2.sum_sum_mk_eq_two_nsmul_sum (f := fun e => v e *
    (1 - ((edgeCharacter e σ : ℤ) : ℝ) * ((edgeCharacter e τ : ℤ) : ℝ)))
    fun a => by simp [edgeCharacter]
  rw [nsmul_eq_mul, Nat.cast_ofNat] at h
  rw [eq_inv_mul_iff_mul_eq₀ two_ne_zero, ← h]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  simp [edgeCharacter, hv, mul_assoc]

/-- **The mean log-partition function depends only on the covariance, up to an additive constant.**
The energy `H` has the covariance `c + β² / 2 ∑ w a b σ_a σ_b τ_a τ_b`. Its mean log-partition
function is the one of the model with a coupling of the variance `β² v e` for each unordered pair,
plus `|V| log 2`, because that model is normalized by the uniform probability measure. -/
private theorem integral_log_sum_exp_eq_add [DecidableEq V] {v : Sym2 V → ℝ}
    (hv : ∀ a b, v s(a, b) = w a b)
    (hv0 : ∀ e, 0 ≤ v e) {β c : ℝ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {H : Ω → (V → ℤˣ) → ℝ} (hH : HasGaussianLaw (fun ω σ => H ω σ) P)
    (hH0 : ∀ σ, ∫ ω, H ω σ ∂P = 0) (hHc : ∀ σ τ, ∫ ω, H ω σ * H ω τ ∂P =
      c + β ^ 2 / 2 * ∑ a, ∑ b, w a b * (((σ a : ℤ) : ℝ) * ((σ b : ℤ) : ℝ) * ((τ a : ℤ) : ℝ) *
        ((τ b : ℤ) : ℝ))) :
    ∫ ω, Real.log (∑ σ, Real.exp (H ω σ)) ∂P =
      ∫ z, Real.log (∫ x, Real.exp (characterEnergy edgeCharacter x fun e => √(β ^ 2 * v e) * z e)
        ∂uniformOn (Set.univ : Set (V → ℤˣ))) ∂(Measure.pi fun _ : Sym2 V => gaussianReal 0 1) +
          Fintype.card V * Real.log 2 := by
  set a : (V → ℤˣ) → Sym2 V → ℝ :=
    fun σ e => ((edgeCharacter e σ : ℤ) : ℝ) * √(β ^ 2 * v e) with ha
  have hZ (σ : V → ℤˣ) (z : Sym2 V → ℝ) :
      characterEnergy edgeCharacter σ (fun e => √(β ^ 2 * v e) * z e) = a σ ⬝ᵥ z := by
    simp only [characterEnergy_apply, dotProduct, ha, mul_assoc]
  have hZg := hasGaussianLaw_dotProduct_family a
  have hsum (z : Sym2 V → ℝ) : ∑ σ, Real.exp (a σ ⬝ᵥ z) ≠ 0 :=
    (Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty).ne'
  have hlog (z : Sym2 V → ℝ) : Real.log (∫ x, Real.exp (characterEnergy edgeCharacter x
      fun e => √(β ^ 2 * v e) * z e) ∂uniformOn (Set.univ : Set (V → ℤˣ))) =
      Real.log (∑ σ, Real.exp (a σ ⬝ᵥ z)) - Fintype.card V * Real.log 2 := by
    simp only [hZ, TauCeti.Probability.integral_uniformOn_univ, smul_eq_mul]
    rw [Real.log_mul (by positivity) (hsum z), Real.log_inv]
    simp
    ring
  have hi : Integrable (fun z : Sym2 V → ℝ => Real.log (∑ σ, Real.exp (a σ ⬝ᵥ z)))
      (Measure.pi fun _ => gaussianReal 0 1) :=
    integrable_log_sum_exp fun σ => (hZg.eval σ).integrable
  simp only [hlog]
  rw [integral_sub hi (integrable_const _), integral_const, probReal_univ, one_smul, sub_add_cancel]
  -- the two covariances differ by a constant
  have hcov (σ τ : V → ℤˣ) : a σ ⬝ᵥ a σ - a σ ⬝ᵥ a τ =
      ∫ ω, H ω σ * H ω σ ∂P - ∫ ω, H ω σ * H ω τ ∂P := by
    have h1 : a σ ⬝ᵥ a σ - a σ ⬝ᵥ a τ = β ^ 2 * ∑ e, v e *
        (1 - ((edgeCharacter e σ : ℤ) : ℝ) * ((edgeCharacter e τ : ℤ) : ℝ)) := by
      simp only [dotProduct, ha, ← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun e _ => ?_
      have h2 := Real.mul_self_sqrt (mul_nonneg (sq_nonneg β) (hv0 e))
      have h3 := Int.cast_units_mul_self (R := ℝ) (edgeCharacter e σ)
      linear_combination (((edgeCharacter e σ : ℤ) : ℝ) * ((edgeCharacter e σ : ℤ) : ℝ) -
        ((edgeCharacter e σ : ℤ) : ℝ) * ((edgeCharacter e τ : ℤ) : ℝ)) * h2 + β ^ 2 * v e * h3
    have h4 (b d : V) : ((σ b : ℤ) : ℝ) * ((σ d : ℤ) : ℝ) * ((σ b : ℤ) : ℝ) * ((σ d : ℤ) : ℝ) =
        1 := by
      linear_combination ((σ d : ℤ) : ℝ) * ((σ d : ℤ) : ℝ) *
        Int.cast_units_mul_self (R := ℝ) (σ b) + Int.cast_units_mul_self (R := ℝ) (σ d)
    rw [h1, sum_sym2_mul_one_sub_eq hv, hHc, hHc]
    simp only [h4, mul_sub, Finset.sum_sub_distrib]
    ring
  have hG0 (σ : V → ℤˣ) := integral_dotProduct_pi_gaussianReal (a σ)
  have h1 := integral_log_sum_exp_sub_le_half_of_covariance (X := fun σ ω => H ω σ)
    (Y := fun σ z => a σ ⬝ᵥ z) (δ := 0) hH hZg hH0 hG0 (fun σ τ => by
      simp only [integral_dotProduct_mul_dotProduct_pi_gaussianReal]
      linarith [hcov σ τ]) fun _ => 0
  have h2 := integral_log_sum_exp_sub_le_half_of_covariance (X := fun σ z => a σ ⬝ᵥ z)
    (Y := fun σ ω => H ω σ) (δ := 0) hZg hH hG0 hH0 (fun σ τ => by
      simp only [integral_dotProduct_mul_dotProduct_pi_gaussianReal]
      linarith [hcov σ τ]) fun _ => 0
  simp only [add_zero, zero_div] at h1 h2
  linarith

/-- **The distance to the Sherrington–Kirkpatrick model.** Let `H` be a centred Gaussian energy on
the configurations of `N` spins with the covariance `c + β² / 2 ∑ w a b σ_a σ_b τ_a τ_b`. Let
`w ≥ 0` be symmetric with rows of sum `1`, and let the permutations that preserve `w` act
transitively. If the squares of the entries of a row have a sum of at most `s`, then the mean of
`log ∑ exp H` differs from that of the Sherrington–Kirkpatrick model at `β` with the same number of
spins by at most `N (1 + 4 β²) s ^ (1 / 5)`. -/
theorem abs_integral_log_sum_exp_add_card_mul_le [DecidableEq V] [Nonempty V]
    (hsymm : ∀ a b, w a b = w b a) (h0 : ∀ a b, 0 ≤ w a b) (h1 : ∀ a, ∑ b, w a b = 1)
    (htr : ∀ a b, ∃ π : Equiv.Perm V, π a = b ∧ ∀ c d, w (π c) (π d) = w c d) {s : ℝ}
    (hs : ∀ a, ∑ b, w a b ^ 2 ≤ s) {β c : ℝ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {H : Ω → (V → ℤˣ) → ℝ} (hH : HasGaussianLaw (fun ω σ => H ω σ) P)
    (hH0 : ∀ σ, ∫ ω, H ω σ ∂P = 0) (hHc : ∀ σ τ, ∫ ω, H ω σ * H ω τ ∂P =
      c + β ^ 2 / 2 * ∑ a, ∑ b, w a b * (((σ a : ℤ) : ℝ) * ((σ b : ℤ) : ℝ) * ((τ a : ℤ) : ℝ) *
        ((τ b : ℤ) : ℝ))) :
    |∫ ω, Real.log (∑ σ, Real.exp (H ω σ)) ∂P + Fintype.card V *
      edwardsAndersonFreeEnergy (⊤ : SimpleGraph V) (gaussianReal 0 1) (β / √(Fintype.card V))| ≤
        Fintype.card V * ((1 + 4 * β ^ 2) * s ^ (1 / 5 : ℝ)) := by
  set v : Sym2 V → ℝ := Sym2.lift ⟨w, hsymm⟩
  have hv (a b : V) : v s(a, b) = w a b := rfl
  have hv0 (e : Sym2 V) : 0 ≤ v e := e.ind h0
  have key := abs_integral_log_sub_le_rpow_sum_sq hv0 h1 (fun a b => by
    obtain ⟨π, hπ, h⟩ := htr a b
    exact ⟨π, hπ, fun e => e.ind h⟩) hs β
  have hSK := integral_log_eq_edwardsAndersonFreeEnergy (G := (⊤ : SimpleGraph V))
    (w := fun _ => β ^ 2 * (Fintype.card V : ℝ)⁻¹) (t := |β| / √(Fintype.card V)) (by positivity)
    fun a b hab => by simp [hab, div_eq_mul_inv, mul_pow]
  have hβ : edwardsAndersonFreeEnergy (⊤ : SimpleGraph V) (gaussianReal 0 1)
      (|β| / √(Fintype.card V)) = edwardsAndersonFreeEnergy (⊤ : SimpleGraph V) (gaussianReal 0 1)
        (β / √(Fintype.card V)) := by
    rcases abs_choice β with h | h <;> rw [h]
    rw [neg_div, edwardsAndersonFreeEnergy_neg]
  rw [hSK, hβ] at key
  rw [integral_log_sum_exp_eq_add hv hv0 hH hH0 hHc]
  refine le_of_eq_of_le (congrArg _ ?_) key
  ring

end Comparison

section Limit

/-- If the values of a function on `N` points have the sum `1` and their squares have a sum of at
most `s`, then `1 ≤ N s`. -/
theorem one_le_card_mul_of_sum_sq_le {V : Type*} [Fintype V] {f : V → ℝ} (h1 : ∑ a, f a = 1) {s : ℝ}
    (hs : ∑ a, f a ^ 2 ≤ s) : 1 ≤ Fintype.card V * s := by
  simpa [h1] using (sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := f)).trans
    (mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg _))

variable {ι : Type*} {l : Filter ι}

/-- The limit in the comparison with the Sherrington–Kirkpatrick model. Because `1 ≤ N s`, the
number `N` of spins tends to infinity if `s → 0`. -/
private theorem tendsto_inv_card_mul_of_abs_add_card_mul_le {W : ι → Type*} [∀ i, Fintype (W i)]
    [∀ i, DecidableEq (W i)] [∀ i, Nonempty (W i)] {E s : ι → ℝ} {β : ℝ}
    (hs0 : Tendsto s l (𝓝 0)) (hN : ∀ᶠ i in l, 1 ≤ Fintype.card (W i) * s i)
    (hE : ∀ᶠ i in l, |E i + Fintype.card (W i) * edwardsAndersonFreeEnergy
      (⊤ : SimpleGraph (W i)) (gaussianReal 0 1) (β / √(Fintype.card (W i)))| ≤
        Fintype.card (W i) * ((1 + 4 * β ^ 2) * s i ^ (1 / 5 : ℝ))) :
    Tendsto (fun i => (Fintype.card (W i) : ℝ)⁻¹ * E i) l
        (𝓝 (parisiInfimum (fun x => β ^ 2 * x) fun x => x * (β ^ 2 * x) - β ^ 2 / 2 * x ^ 2)) := by
  replace hN : ∀ᶠ i in l, 0 < s i ∧ (s i)⁻¹ ≤ Fintype.card (W i) := hN.mono fun i h => by
    have hs0 : 0 < s i := pos_of_mul_pos_right (zero_lt_one.trans_le h) (Nat.cast_nonneg _)
    exact ⟨hs0, (inv_le_iff_one_le_mul₀ hs0).2 h⟩
  have hcard : Tendsto (fun i => Fintype.card (W i)) l atTop :=
    tendsto_natCast_atTop_iff.1 (tendsto_atTop_mono' l (hN.mono fun _ h => h.2)
      (tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.2 ⟨hs0, hN.mono fun _ h => h.1⟩)))
  have hlim := ((tendsto_edwardsAndersonFreeEnergy_top_parisiInfimum β).comp hcard).neg
  rw [neg_neg] at hlim
  have herr : Tendsto (fun i => (1 + 4 * β ^ 2) * s i ^ (1 / 5 : ℝ)) l (𝓝 0) := by
    simpa using (hs0.rpow_const (p := 1 / 5) (.inr (by norm_num))).const_mul (1 + 4 * β ^ 2)
  refine (hlim.add (squeeze_zero_norm' (a := fun i => (1 + 4 * β ^ 2) * s i ^ (1 / 5 : ℝ))
    (f := fun i => (Fintype.card (W i) : ℝ)⁻¹ * E i +
      edwardsAndersonFreeEnergy (⊤ : SimpleGraph (Fin (Fintype.card (W i)))) (gaussianReal 0 1)
        (β / √(Fintype.card (W i)))) ?_ herr)).congr' ?_ |>.trans_eq (by rw [add_zero])
  · filter_upwards [hE] with i h
    have hN0 : (0 : ℝ) < Fintype.card (W i) := by positivity
    rw [edwardsAndersonFreeEnergy_congr (H := (⊤ : SimpleGraph (W i)))
      (SimpleGraph.Iso.completeGraph (Fintype.equivFin (W i))), Real.norm_eq_abs]
    refine le_of_mul_le_mul_left (le_of_eq_of_le ?_ h) hN0
    rw [← abs_of_pos hN0, ← abs_mul, abs_of_pos hN0, mul_add, mul_inv_cancel_left₀ hN0.ne']
  · exact .of_forall fun i => by simp

/-- **Spin glasses with spread-out couplings have the free energy of the Sherrington–Kirkpatrick
model.** For each `i` let `w i ≥ 0` be a symmetric matrix with rows of sum `1` that is preserved by
a transitive group of permutations, and let `H i` be a centred Gaussian energy with the covariance
`c i + β² / 2 ∑ w i a b σ_a σ_b τ_a τ_b`. If the sums of the squares of the rows of `w i` tend to
`0`, then the free energy per spin converges to the minimum of the Parisi functional of the
Sherrington–Kirkpatrick model at the inverse temperature `β`. -/
theorem tendsto_integral_log_sum_exp_of_tendsto_sum_sq {W : ι → Type*} [∀ i, Fintype (W i)]
    [∀ i, DecidableEq (W i)] [∀ i, Nonempty (W i)] {w : ∀ i, W i → W i → ℝ} {s c : ι → ℝ} {β : ℝ}
    (hsymm : ∀ᶠ i in l, ∀ a b, w i a b = w i b a) (h0 : ∀ᶠ i in l, ∀ a b, 0 ≤ w i a b)
    (h1 : ∀ᶠ i in l, ∀ a, ∑ b, w i a b = 1)
    (htr : ∀ᶠ i in l, ∀ a b, ∃ π : Equiv.Perm (W i), π a = b ∧ ∀ c d, w i (π c) (π d) = w i c d)
    (hs : ∀ᶠ i in l, ∀ a, ∑ b, w i a b ^ 2 ≤ s i) (hs0 : Tendsto s l (𝓝 0))
    {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)] {P : ∀ i, Measure (Ω i)}
    {H : ∀ i, Ω i → (W i → ℤˣ) → ℝ} (hH : ∀ᶠ i in l, HasGaussianLaw (fun ω σ => H i ω σ) (P i))
    (hH0 : ∀ᶠ i in l, ∀ σ, ∫ ω, H i ω σ ∂P i = 0)
    (hHc : ∀ᶠ i in l, ∀ σ τ, ∫ ω, H i ω σ * H i ω τ ∂P i = c i + β ^ 2 / 2 *
      ∑ a, ∑ b, w i a b * (((σ a : ℤ) : ℝ) * ((σ b : ℤ) : ℝ) * ((τ a : ℤ) : ℝ) *
        ((τ b : ℤ) : ℝ))) :
    Tendsto (fun i => (Fintype.card (W i) : ℝ)⁻¹ *
      ∫ ω, Real.log (∑ σ, Real.exp (H i ω σ)) ∂P i) l
        (𝓝 (parisiInfimum (fun x => β ^ 2 * x) fun x => x * (β ^ 2 * x) - β ^ 2 / 2 * x ^ 2)) := by
  refine tendsto_inv_card_mul_of_abs_add_card_mul_le hs0 ?_ ?_
  · filter_upwards [h1, hs] with i h1 hs
    obtain ⟨a⟩ := ‹∀ i, Nonempty (W i)› i
    exact one_le_card_mul_of_sum_sq_le (h1 a) (hs a)
  · filter_upwards [hsymm, h0, h1, htr, hs, hH, hH0, hHc] with i hsymm h0 h1 htr hs hH hH0 hHc
    exact abs_integral_log_sum_exp_add_card_mul_le hsymm h0 h1 htr hs hH hH0 hHc

/-- **Couplings given by a kernel on a finite group.** Let `K ≥ 0` be an even function on a finite
group with `N` elements. The spins sit at the elements of the group, and the coupling of the ordered
pair `(x, y)` has the variance `K (x - y) / 2`, divided by the sum of the values of `K`. The mean of
the logarithm of the partition function at the inverse temperature `β` differs from that of the
Sherrington–Kirkpatrick model with `N` spins by at most `N (1 + 4 β²) (∑ K² / (∑ K)²) ^ (1 / 5)`.
The terms with `x = y` do not depend on the spins. -/
theorem abs_integral_log_sum_exp_kernel_add_card_mul_le {A : Type*} [AddGroup A] [Fintype A]
    [DecidableEq A] {K : A → ℝ} (hK0 : ∀ x, 0 ≤ K x) (hKs : ∀ x, K (-x) = K x)
    (hKpos : 0 < ∑ x, K x) (β : ℝ) :
    |∫ g : A × A → ℝ, Real.log (∑ σ : A → ℤˣ, Real.exp (β * ∑ p : A × A,
        √(K (p.1 - p.2) / (2 * ∑ x, K x)) * g p * ((σ p.1 : ℤ) : ℝ) * ((σ p.2 : ℤ) : ℝ)))
          ∂Measure.pi (fun _ => gaussianReal 0 1) + Fintype.card A *
      edwardsAndersonFreeEnergy (⊤ : SimpleGraph A) (gaussianReal 0 1) (β / √(Fintype.card A))| ≤
        Fintype.card A * ((1 + 4 * β ^ 2) * ((∑ x, K x ^ 2) / (∑ x, K x) ^ 2) ^ (1 / 5 : ℝ)) := by
  set a : (A → ℤˣ) → A × A → ℝ := fun σ p => β * (√(K (p.1 - p.2) /
    (2 * ∑ x, K x)) * ((σ p.1 : ℤ) : ℝ) * ((σ p.2 : ℤ) : ℝ)) with ha
  have hE (σ : A → ℤˣ) (g : A × A → ℝ) : β * ∑ p : A × A,
      √(K (p.1 - p.2) / (2 * ∑ x, K x)) * g p * ((σ p.1 : ℤ) : ℝ) * ((σ p.2 : ℤ) : ℝ) =
        a σ ⬝ᵥ g := by
    simp only [ha, dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun p _ => by ring
  simp only [hE]
  refine abs_integral_log_sum_exp_add_card_mul_le (c := 0) (w := fun x y => K (x - y) / ∑ x, K x)
    (fun x y => by rw [← hKs, neg_sub]) (fun x y => div_nonneg (hK0 _) hKpos.le) (fun x => ?_)
    (fun x y => ⟨Equiv.addRight (-x + y), by simp, fun c d => ?_⟩) (fun x => ?_)
    (hasGaussianLaw_dotProduct_family a) (fun σ => integral_dotProduct_pi_gaussianReal (a σ))
    fun σ τ => ?_
  · rw [← Finset.sum_div]
    exact (congrArg (· / _) ((Equiv.subLeft x).sum_comp K)).trans (div_self hKpos.ne')
  · simp only [Equiv.coe_addRight, add_sub_add_right_eq_sub]
  · simp only [div_pow, ← Finset.sum_div]
    exact (congrArg (· / _) ((Equiv.subLeft x).sum_comp fun y => K y ^ 2)).le
  · rw [integral_dotProduct_mul_dotProduct_pi_gaussianReal, zero_add, dotProduct,
      Fintype.sum_prod_type]
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    have h2 := Real.mul_self_sqrt (div_nonneg (hK0 (x - y)) (mul_pos two_pos hKpos).le)
    simp only [ha]
    rw [mul_comm (2 : ℝ), ← div_div] at h2 ⊢
    linear_combination β ^ 2 * (((σ x : ℤ) : ℝ) * ((σ y : ℤ) : ℝ) * ((τ x : ℤ) : ℝ) *
      ((τ y : ℤ) : ℝ)) * h2

/-- **The limit for couplings given by kernels on finite groups.** If the sum of the squares of the
values of `K i` is small compared with the square of their sum, then the free energy per spin of the
models of `SpinGlasses.abs_integral_log_sum_exp_kernel_add_card_mul_le` converges to the minimum of
the Parisi functional of the Sherrington–Kirkpatrick model at the inverse temperature `β`. -/
theorem tendsto_integral_log_sum_exp_kernel {A : ι → Type*} [∀ i, AddGroup (A i)]
    [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)] {K : ∀ i, A i → ℝ}
    (hK0 : ∀ᶠ i in l, ∀ x, 0 ≤ K i x)
    (hKs : ∀ᶠ i in l, ∀ x, K i (-x) = K i x) (hKpos : ∀ᶠ i in l, 0 < ∑ x, K i x)
    (hK : Tendsto (fun i => (∑ x, K i x ^ 2) / (∑ x, K i x) ^ 2) l (𝓝 0)) (β : ℝ) :
    Tendsto (fun i => (Fintype.card (A i) : ℝ)⁻¹ * ∫ g : A i × A i → ℝ,
      Real.log (∑ σ : A i → ℤˣ, Real.exp (β * ∑ p : A i × A i,
        √(K i (p.1 - p.2) / (2 * ∑ x, K i x)) * g p * ((σ p.1 : ℤ) : ℝ) * ((σ p.2 : ℤ) : ℝ)))
          ∂Measure.pi fun _ => gaussianReal 0 1) l
        (𝓝 (parisiInfimum (fun x => β ^ 2 * x) fun x => x * (β ^ 2 * x) - β ^ 2 / 2 * x ^ 2)) := by
  refine tendsto_inv_card_mul_of_abs_add_card_mul_le hK (hKpos.mono fun i h => ?_) ?_
  · exact one_le_card_mul_of_sum_sq_le (f := fun x => K i x / ∑ x, K i x)
      (by rw [← Finset.sum_div, div_self h.ne']) (by simp only [div_pow, Finset.sum_div, le_refl])
  · filter_upwards [hK0, hKs, hKpos] with i h0 hs hpos
    exact abs_integral_log_sum_exp_kernel_add_card_mul_le h0 hs hpos β

/-- **Bounded kernels with a divergent sum.** If the kernels `K i ≥ 0` have a common bound and the
sums of their values tend to infinity, then the free energy per spin converges to the minimum of the
Parisi functional of the Sherrington–Kirkpatrick model. -/
theorem tendsto_integral_log_sum_exp_kernel_of_le {A : ι → Type*} [∀ i, AddGroup (A i)]
    [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)] {K : ∀ i, A i → ℝ} {M : ℝ}
    (hK0 : ∀ᶠ i in l, ∀ x, 0 ≤ K i x)
    (hKs : ∀ᶠ i in l, ∀ x, K i (-x) = K i x) (hKM : ∀ᶠ i in l, ∀ x, K i x ≤ M)
    (hK : Tendsto (fun i => ∑ x, K i x) l atTop) (β : ℝ) :
    Tendsto (fun i => (Fintype.card (A i) : ℝ)⁻¹ * ∫ g : A i × A i → ℝ,
      Real.log (∑ σ : A i → ℤˣ, Real.exp (β * ∑ p : A i × A i,
        √(K i (p.1 - p.2) / (2 * ∑ x, K i x)) * g p * ((σ p.1 : ℤ) : ℝ) * ((σ p.2 : ℤ) : ℝ)))
          ∂Measure.pi fun _ => gaussianReal 0 1) l
        (𝓝 (parisiInfimum (fun x => β ^ 2 * x) fun x => x * (β ^ 2 * x) - β ^ 2 / 2 * x ^ 2)) := by
  have hpos := hK.eventually_gt_atTop 0
  refine tendsto_integral_log_sum_exp_kernel hK0 hKs hpos ?_ β
  refine squeeze_zero' (.of_forall fun i => by positivity) ?_ (hK.const_div_atTop M)
  filter_upwards [hK0, hKM, hpos] with i h0 hM hpos
  rw [div_le_div_iff₀ (by positivity) hpos, sq (∑ x, K i x), ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ hpos.le
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun x _ => by
    simpa [sq] using mul_le_mul_of_nonneg_right (hM x) (h0 x)

end Limit

section Torus

variable {d : Type*} [Fintype d]

/-- The Euclidean length of a nonzero point of the torus is at least `1`. -/
private theorem one_le_sqrt_sum_valMinAbs_sq {L : ℕ} {x : d → ZMod L} (hx : x ≠ 0) :
    1 ≤ √(∑ i, ((x i).valMinAbs : ℝ) ^ 2) := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hx
  refine Real.one_le_sqrt.2 (le_trans ?_ (Finset.single_le_sum
    (f := fun i => ((x i).valMinAbs : ℝ) ^ 2) (fun i _ => sq_nonneg _) (Finset.mem_univ i)))
  have h : (1 : ℤ) ≤ (x i).valMinAbs ^ 2 := (one_le_sq_iff_one_le_abs _).2
    (Int.one_le_abs fun h => hi ((ZMod.valMinAbs_eq_zero _).1 h))
  exact_mod_cast h

/-- The Euclidean length is at most `√d` times the largest coordinate. -/
private theorem sqrt_sum_valMinAbs_sq_le {L : ℕ} (x : d → ZMod L) (k : ℕ)
    (hk : ∀ i, (x i).valMinAbs.natAbs ≤ k) :
    √(∑ i, ((x i).valMinAbs : ℝ) ^ 2) ≤ √(Fintype.card d) * k := by
  rw [← Real.sqrt_sq (Nat.cast_nonneg (α := ℝ) k), ← Real.sqrt_mul (Nat.cast_nonneg _)]
  refine Real.sqrt_le_sqrt ((Finset.sum_le_card_nsmul _ _ ((k : ℝ) ^ 2) fun i _ => ?_).trans_eq
    (by simp))
  have h : |(x i).valMinAbs| ≤ (k : ℤ) := by
    rw [Int.abs_eq_natAbs]
    exact_mod_cast hk i
  exact sq_le_sq.2 ((by exact_mod_cast h : |((x i).valMinAbs : ℝ)| ≤ k).trans (le_abs_self _))

variable {α : ℝ}

/-- The power-law kernel is even and has values in `[0, 1]`. -/
private theorem powerLaw_kernel_bounds (hα : 0 ≤ α) {L : ℕ} {K : (d → ZMod L) → ℝ}
    (hK : ∀ x, K x = if x = 0 then 0 else √(∑ i, ((x i).valMinAbs : ℝ) ^ 2) ^ (-α)) :
    (∀ x, 0 ≤ K x) ∧ (∀ x, K (-x) = K x) ∧ ∀ x, K x ≤ 1 := by
  refine ⟨fun x => ?_, fun x => ?_, fun x => ?_⟩
  · rw [hK]
    split_ifs <;> positivity
  · have h (i : d) : ((-x i).valMinAbs : ℝ) ^ 2 = ((x i).valMinAbs : ℝ) ^ 2 := by
      have h := congrArg (fun k : ℕ => (k : ℤ) ^ 2) (ZMod.natAbs_valMinAbs_neg (x i))
      simp only [Int.natAbs_sq] at h
      exact_mod_cast h
    simp only [hK, neg_eq_zero, Pi.neg_apply, h]
  · rw [hK]
    split_ifs with hx
    exacts [zero_le_one, Real.rpow_le_one_of_one_le_of_nonpos (one_le_sqrt_sum_valMinAbs_sq hx)
      (neg_nonpos.2 hα)]

variable [DecidableEq d] [Nonempty d]

/-- **Power-law couplings: a rate for the conjecture of Mori.** Take `±1` spins on the torus
`(ℤ / L) ^ d`, `d ≥ 1`, `L ≥ 3`, and independent centred Gaussian couplings. The variance of the
coupling of two different points `x` and `y` is proportional to `|x - y| ^ (-α)`, where `|x|` is the
Euclidean length of the shortest representative of `x`, and the variances at one site are normalized
to have the sum `β²`. If `0 ≤ α ≤ d`, then the free energy per spin differs from that of the
Sherrington–Kirkpatrick model with the same number of spins by at most
`(1 + 4 β²) (d ^ (d / 2) / log (L / 2)) ^ (1 / 5)`. The bound does not depend on `α`. -/
theorem abs_integral_log_sum_exp_torus_add_card_mul_le (hα : 0 ≤ α) (hαd : α ≤ Fintype.card d)
    {L : ℕ} [NeZero L] (hL : 3 ≤ L) {K : (d → ZMod L) → ℝ}
    (hK : ∀ x, K x = if x = 0 then 0 else √(∑ i, ((x i).valMinAbs : ℝ) ^ 2) ^ (-α)) (β : ℝ) :
    |∫ g : (d → ZMod L) × (d → ZMod L) → ℝ,
        Real.log (∑ σ : (d → ZMod L) → ℤˣ, Real.exp (β * ∑ p,
          √(K (p.1 - p.2) / (2 * ∑ x, K x)) * g p * ((σ p.1 : ℤ) : ℝ) * ((σ p.2 : ℤ) : ℝ)))
            ∂Measure.pi (fun _ => gaussianReal 0 1) +
      Fintype.card (d → ZMod L) * edwardsAndersonFreeEnergy (⊤ : SimpleGraph (d → ZMod L))
        (gaussianReal 0 1) (β / √(Fintype.card (d → ZMod L)))| ≤
      Fintype.card (d → ZMod L) * ((1 + 4 * β ^ 2) *
        (√(Fintype.card d) ^ Fintype.card d / Real.log (L / 2)) ^ (1 / 5 : ℝ)) := by
  obtain ⟨h0, hs, h1⟩ := powerLaw_kernel_bounds hα hK
  have hlog : 0 < Real.log (L / 2) := Real.log_pos (by
    rw [one_lt_div two_pos]
    exact_mod_cast hL)
  have hd : (1 : ℝ) ≤ √(Fintype.card d) :=
    Real.one_le_sqrt.2 (by exact_mod_cast Fintype.card_pos (α := d))
  have hd0 : 0 < √(Fintype.card d : ℝ) ^ Fintype.card d := by positivity
  have hsum : (√(Fintype.card d) ^ Fintype.card d)⁻¹ * Real.log (L / 2) ≤ ∑ x, K x := by
    simp only [hK]
    exact ZMod.inv_pow_mul_log_le_sum_pi_rpow_neg hd hα hαd
      (fun x hx => zero_lt_one.trans_le (one_le_sqrt_sum_valMinAbs_sq hx)) sqrt_sum_valMinAbs_sq_le
  have hpos : 0 < ∑ x, K x := (mul_pos (inv_pos.2 hd0) hlog).trans_le hsum
  refine (abs_integral_log_sum_exp_kernel_add_card_mul_le h0 hs hpos β).trans ?_
  have hle : (∑ x, K x ^ 2) / (∑ x, K x) ^ 2 ≤
      √(Fintype.card d) ^ Fintype.card d / Real.log (L / 2) := by
    calc (∑ x, K x ^ 2) / (∑ x, K x) ^ 2 ≤ (∑ x, K x) / (∑ x, K x) ^ 2 := by
          gcongr with x
          exact pow_le_of_le_one (h0 x) (h1 x) two_ne_zero
      _ = (∑ x, K x)⁻¹ := by rw [sq, div_mul_cancel_left₀ hpos.ne']
      _ ≤ ((√(Fintype.card d) ^ Fintype.card d)⁻¹ * Real.log (L / 2))⁻¹ :=
          inv_anti₀ (by positivity) hsum
      _ = _ := by rw [mul_inv, inv_inv, ← div_eq_mul_inv]
  gcongr

/-- **Power-law couplings: the conjecture of Mori.** For `0 ≤ α ≤ d` the free energy per spin of the
models of `SpinGlasses.abs_integral_log_sum_exp_torus_add_card_mul_le` converges, for
`L = n + 1 → ∞`, to the minimum of the Parisi functional of the Sherrington–Kirkpatrick model at the
inverse temperature `β`, for every `β`. -/
theorem tendsto_integral_log_sum_exp_torus (hα : 0 ≤ α) (hαd : α ≤ Fintype.card d)
    {K : ∀ L : ℕ, (d → ZMod L) → ℝ}
    (hK : ∀ L x, K L x = if x = 0 then 0 else √(∑ i, ((x i).valMinAbs : ℝ) ^ 2) ^ (-α)) (β : ℝ) :
    Tendsto (fun n : ℕ => (Fintype.card (d → ZMod (n + 1)) : ℝ)⁻¹ *
      ∫ g : (d → ZMod (n + 1)) × (d → ZMod (n + 1)) → ℝ,
        Real.log (∑ σ : (d → ZMod (n + 1)) → ℤˣ, Real.exp (β * ∑ p,
          √(K (n + 1) (p.1 - p.2) / (2 * ∑ x, K (n + 1) x)) * g p * ((σ p.1 : ℤ) : ℝ) *
            ((σ p.2 : ℤ) : ℝ))) ∂Measure.pi fun _ => gaussianReal 0 1) atTop
        (𝓝 (parisiInfimum (fun x => β ^ 2 * x) fun x => x * (β ^ 2 * x) - β ^ 2 / 2 * x ^ 2)) := by
  have h (n : ℕ) := powerLaw_kernel_bounds hα (hK (n + 1))
  refine tendsto_integral_log_sum_exp_kernel_of_le (K := fun n : ℕ => K (n + 1)) (M := 1)
    (.of_forall fun n => (h n).1) (.of_forall fun n => (h n).2.1) (.of_forall fun n => (h n).2.2)
    ?_ β
  simp only [hK]
  exact ZMod.tendsto_sum_pi_rpow_neg_atTop (C := √(Fintype.card d)) hα hαd
    (r := fun L x => √(∑ i, ((x i).valMinAbs : ℝ) ^ 2))
    (fun L x hx => zero_lt_one.trans_le (one_le_sqrt_sum_valMinAbs_sq hx))
    fun L => sqrt_sum_valMinAbs_sq_le

end Torus

end SpinGlasses
